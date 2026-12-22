#!/usr/bin/env bash
# Acceptance check for the Lean part. Run from anywhere; needs `lake` and the Mathlib cache.
#
#   check.sh compare  source check, then `lake comparator` and its controls: do the theorems in
#                     Solution.lean prove the statements in Challenge.lean? Needs `bwrap`, and a
#                     machine on which no proof file was built before
#   check.sh build    source check, then build Parsimony/, the controls, Challenge.lean and Solution.lean
#   check.sh verify   source check and its controls, axiom audit, kernel replay, negative controls
#   check.sh          build and verify
#
# Building executes code from the proof files, so whatever ran afterwards on the same machine could
# have been tampered with. GitHub Actions therefore runs `verify` on a second, fresh machine that
# receives only the compiled files. `verify` never builds and never runs code from proof files.
# `lake comparator` builds in a sandbox and exports the statements before it builds a proof file.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-all}"
case "$mode" in
  compare | build | verify | all) ;;
  *) echo "usage: check.sh [compare|build|verify]"; exit 2 ;;
esac

fail() { echo "FAIL: $*"; exit 1; }
source_check() { python3 -I scripts/source_check.py "$@"; }
audit() { lake env lean --run scripts/AxiomAudit.lean "$@"; }
replay() { lake env leanchecker "$@"; }

echo "== source check"
source_check .
tracked=$(git ls-files .lake)
[ -z "$tracked" ] || fail "build output is committed: $tracked"
# Lean files elsewhere in the repository are allowed, but nobody checks them. Say so.
git ls-files --full-name :/ | { grep -E '\.lean$' || true; } | { grep -v '^lean/' || true; } |
  sed 's/^/NOT CHECKED (outside lean\/): /'

mapfile -t modules < <(find Parsimony.lean Parsimony -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
# The source check has made sure that Challenge.lean, Solution.lean and comparator.json exist together.
targets=()
if [ -e Challenge.lean ]; then
  modules+=(Solution)
  names=$(python3 -I scripts/source_check.py --targets .)
  mapfile -t targets <<<"$names"
  echo "Compared theorems: ${targets[*]}"
else
  text="lean/ has no Challenge.lean, so no statement was compared with its proof by lake comparator"
  echo "NOT RUN: $text"
  [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=lake comparator did not run::$text"
fi
echo "Modules: ${modules[*]}"

if [ "$mode" = build ] || [ "$mode" = all ]; then
  echo "== build"
  lake build Parsimony Controls ${targets:+Challenge Solution}
  [ "$mode" = all ] || exit 0
  [ -z "${targets:-}" ] || echo "NOT RUN: lake comparator, this takes a separate call: check.sh compare"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# expect_rejection <text that must appear> <command...>
expect_rejection() {
  local text="$1" out
  shift
  if out=$("$@" 2>&1); then fail "accepted: $*"; fi
  grep -qF -- "$text" <<<"$out" || fail "rejected for the wrong reason: $* -- $out"
  echo "ok, rejected: ${*: -1} ($(grep -F -m1 -- "$text" <<<"$out"))"
}

if [ "$mode" = compare ]; then
  source scripts/compare.sh
  exit 0
fi

# The compiled files may only hold our own modules. A forged `Mathlib/Extra.olean` would be trusted.
own="(Parsimony|Controls)([./]|\$)${targets:+|(Challenge|Solution)\\.[a-z.]+\$}"
alien=$(find .lake/build/lib/lean -mindepth 1 | { grep -vE "^\.lake/build/lib/lean/($own)" || true; })
[ -z "$alien" ] || fail "unexpected compiled files: $alien"

echo "== controls of the source check"
fresh() { rm -rf "$tmp/t"; mkdir "$tmp/t"; cp -r Parsimony.lean Parsimony "$tmp/t/"; }
fresh; source_check "$tmp/t" || fail "the unchanged tree is rejected"
fresh; mkdir "$tmp/hidden"; ln -s ../../hidden "$tmp/t/Parsimony/Sub"
expect_rejection 'Parsimony/Sub: symbolic link' source_check "$tmp/t"
fresh; echo 'theorem gap : False := sorryAx _ false' > "$tmp/t/Extra.lean"
expect_rejection 'Extra.lean: not allowed here' source_check "$tmp/t"
fresh; echo 'import Lake' > "$tmp/t/lakefile.lean"
expect_rejection 'lakefile.lean: not allowed here' source_check "$tmp/t"
fresh; mkdir "$tmp/t/Mathlib"; touch "$tmp/t/Mathlib/Fake.lean"
expect_rejection 'Mathlib/Fake.lean: not allowed here' source_check "$tmp/t"
fresh; echo 'theorem t : True := trivial' >> "$tmp/t/Parsimony.lean"
expect_rejection 'Parsimony.lean: may only contain imports' source_check "$tmp/t"
fresh; cp controls/scan/RewriteCheck.lean "$tmp/t/Parsimony/Io.lean"
expect_rejection 'Parsimony/Io.lean:4: `run_`' source_check "$tmp/t"

expect_rejection 'runs or replaces code' source_check --scan controls/scan/RewriteCheck.lean
expect_rejection 'extends or changes the language' source_check --scan controls/scan/Attribute.lean
expect_rejection 'trusts the compiler' source_check --scan controls/scan/Native.lean
expect_rejection 'option that is not on the list' source_check --scan controls/scan/KernelOption.lean
expect_rejection 'only `import Mathlib' source_check --scan controls/scan/OutsideImport.lean
expect_rejection 'gap in a proof' source_check --scan controls/scan/Gap.lean
# Every control file must be covered by a line above or below.
[ "$(find controls/scan -name '*.lean' | wc -l)" -eq 6 ] || fail "unlisted file in controls/scan"
[ "$(find controls/Controls -name '*.lean' | wc -l)" -eq 15 ] || fail "unlisted file in controls/Controls"

echo "== controls of the source check: module header, Challenge.lean, Solution.lean, comparator.json"
# The smallest admissible project in the new form. Every control breaks one thing in it.
small() {
  rm -rf "$tmp/t"
  mkdir -p "$tmp/t/Parsimony"
  printf 'module\n\npublic import Parsimony.Model\n' > "$tmp/t/Parsimony.lean"
  local open='@[expose] public section' statement='theorem Parsimony.main : 1 + 1 = 2 := by'
  printf '%s\n' module '' 'public import Mathlib' '' '/-! Text. -/' '' "$open" '' \
    'def Parsimony.two : Nat := 2' > "$tmp/t/Parsimony/Model.lean"
  printf '%s\n' module '' 'public import Mathlib' '' "$open" '' "$statement" '  sorry' > "$tmp/t/Challenge.lean"
  printf '%s\n' module '' 'public import Parsimony.Model' '' "$open" '' "$statement" '  rfl' > "$tmp/t/Solution.lean"
  printf '%s\n' '{"challenge_module": "Challenge", "solution_module": "Solution",' \
    '"theorem_names": ["Parsimony.main"], "definition_names": [],' \
    '"permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}' > "$tmp/t/comparator.json"
}
# broken <text that must appear> <file> <sed script that breaks the file>
broken() {
  small
  cp "$tmp/t/$2" "$tmp/before"
  sed -i "$3" "$tmp/t/$2"
  if cmp -s "$tmp/before" "$tmp/t/$2"; then fail "control changes nothing: $2: $3"; fi
  expect_rejection "$1" small_check "$2: $3"
}
small_check() { source_check "$tmp/t"; }
small; source_check "$tmp/t" || fail "the small project in the new form is rejected"
header='module header not in the one admissible form'
broken "$header" Parsimony/Model.lean 's/^public import/import/'
broken "$header" Parsimony/Model.lean 's/^public import/import all/'
broken "$header" Parsimony/Model.lean 's/^public import/public meta import/'
broken "$header" Parsimony/Model.lean '3a import Parsimony.Hidden'
broken "$header" Parsimony/Model.lean '1s/^/ /'
broken "$header" Parsimony/Model.lean '1s/^/\/- text -\/ /'
broken "$header" Parsimony/Model.lean '1s/^/-- text\n/'
# The comment contains a line that looks like the first import, and hides a header with a private import.
broken "$header" Parsimony/Model.lean '1s/^/\/-\nimport Mathlib\n-\/\n/; s/^public import/import/; /^@/d'
broken "$header" Parsimony/Model.lean '1a prelude'
broken "$header" Parsimony/Model.lean 's/^@\[expose\] public/public/'
broken "$header" Parsimony/Model.lean '/^@\[expose\]/d'
broken "$header" Parsimony/Model.lean '5s/.*/theorem early : True := trivial/'
broken "$header" Parsimony.lean '$a \\n@[expose] public section'
broken 'not an admissible import' Parsimony/Model.lean '3a public import Controls.HiddenAxiom'
broken '`import` outside the module header' Parsimony/Model.lean '$a import Parsimony.Other'
broken 'changes what other modules see' Parsimony/Model.lean '$a public def Parsimony.three : Nat := 3'
broken 'changes what other modules see' Parsimony/Model.lean '$a meta def Parsimony.three : Nat := 3'
# No module may import Challenge.lean, and Challenge.lean may import Mathlib only.
broken 'not an admissible import' Parsimony/Model.lean '3a public import Challenge'
broken 'not an admissible import' Solution.lean '3a public import Challenge'
broken 'not an admissible import' Parsimony.lean '3a public import Challenge'
broken 'only `import Mathlib' Parsimony/Model.lean '1,7d; $a import Challenge'
broken 'not an admissible import' Challenge.lean '3a public import Parsimony.Model'
broken 'needs the module header' Challenge.lean '1,2d; s/^public import/import/; /^@/d'
broken 'needs the module header' Solution.lean '1,2d; s/^public import/import/; /^@/d'
# Gaps only as the whole proof of a theorem in Challenge.lean.
broken 'Solution.lean:8: `sorry`: gap in a proof' Solution.lean 's/^  rfl/  sorry/'
broken 'Parsimony/Model.lean:11: `sorry`: gap in a proof' Parsimony/Model.lean '$a theorem gap : 1 = 1 := by\n  sorry'
broken 'Challenge.lean:9: `sorry`: gap in a proof' Challenge.lean '$a def Parsimony.gap : Nat := sorry'
broken 'runs or replaces code' Challenge.lean '$a run_cmd pure ()'
small; rm "$tmp/t/Solution.lean"
expect_rejection 'Challenge.lean, comparator.json: only complete with' source_check "$tmp/t"
small; rm "$tmp/t/Challenge.lean" "$tmp/t/comparator.json"
expect_rejection 'Solution.lean: only complete with' source_check "$tmp/t"
broken 'without other settings' comparator.json 's/"propext"/"propext", "sorryAx"/'
broken 'without other settings' comparator.json 's/"definition_names": \[/&"Parsimony.two"/'
broken 'without other settings' comparator.json 's/^{/{"external_kernels": {},/'
broken 'without other settings' comparator.json 's/"Solution"/"Challenge"/'
broken 'nonempty list' comparator.json 's/"Parsimony.main"//'
broken 'a key occurs twice' comparator.json 's/^{/{"theorem_names": ["Parsimony.other"],/'

echo "== axiom and import audit"
audit "${modules[@]}"
if [ -n "${targets:-}" ]; then
  echo "== statements in Challenge.lean: gaps only in the compared theorems"
  audit --challenge Challenge "${targets[@]}"
fi

echo "== kernel replay"
# `leanchecker Parsimony` would mean "Parsimony and everything below it, all at once". That needs over 7 GB and
# took a GitHub runner down. So replay the submodules one by one; the root contains only imports.
for m in "${modules[@]}"; do
  [ "$m" = Parsimony ] && continue
  replay "$m"
  echo "kernel accepts $m"
done

echo "== inadmissible proofs"
expect_rejection 'bySorry depends on sorryAx' audit "${modules[@]}" Controls.Sorry
expect_rejection 'byHiddenSorry depends on sorryAx' audit "${modules[@]}" Controls.HiddenSorry
expect_rejection 'byNativeDecide depends on' audit "${modules[@]}" Controls.NativeDecide
expect_rejection 'byAxiom depends on Controls.assumed' audit "${modules[@]}" Controls.CustomAxiom
expect_rejection 'UNCHECKED IMPORT: Controls.KernelBypass' audit "${modules[@]}" Controls.OutsideImport
expect_rejection 'Controls.byKernelBypass' replay Controls.KernelBypass

echo "== inadmissible proofs that use the module system"
expect_rejection 'byHiddenAxiom depends on _private.Controls.HiddenAxiom.0.secret' audit Controls.HiddenAxiom
expect_rejection 'UNCHECKED IMPORT: Controls.HiddenAxiom' audit Controls.PrivateImport
expect_rejection 'UNCHECKED IMPORT: Controls.HiddenAxiom' audit Controls.ImportAll
expect_rejection 'byForgedRecord depends on sorryAx' audit Controls.ForgedRecord
# The proofs of a module are in a file of their own. Without that file nobody may accept the module.
mkdir -p "$tmp/lib/Controls"
cp .lake/build/lib/lean/Controls/Statements.olean* "$tmp/lib/Controls/"
rm "$tmp/lib/Controls/Statements.olean.private"
expect_rejection "'$tmp/lib/Controls/Statements.olean.private': No such file" \
  lake env env LEAN_PATH="$tmp/lib" lean --run scripts/AxiomAudit.lean Controls.Statements
cycle=(Controls.CycleAxiom Controls.CycleUse Controls.CycleBack)
expect_rejection 'throughAxiom depends on Controls.cycle' audit "${cycle[@]}"
expect_rejection 'already been declared' replay Controls.CycleBack
expect_rejection "declaration '_private.Controls.HiddenBypass.0.hidden'" replay Controls.HiddenBypass

echo "== inadmissible statements"
both=(Controls.compared Controls.notCompared)
audit --challenge Controls.Statements "${both[@]}" || fail "admissible statements are rejected"
expect_rejection 'notCompared depends on sorryAx' audit --challenge Controls.Statements Controls.compared
expect_rejection 'compared depends on sorryAx' audit Controls.Statements
expect_rejection 'NOT A THEOREM OF THE GIVEN MODULES: Controls.two' \
  audit --challenge Controls.Statements "${both[@]}" Controls.two
expect_rejection 'UNCHECKED IMPORT: Controls.HiddenAxiom' \
  audit --challenge Controls.PrivateImport Controls.byPrivateImport

echo "ALL CHECKS PASSED"
