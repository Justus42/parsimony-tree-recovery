# Lean part

Lean and Mathlib are pinned to v4.37.1 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
The acceptance check is taken from
[sirs-global-stability](https://github.com/Justus42/sirs-global-stability/tree/main/lean) and adapted.

| File | Content |
|---|---|
| `Parsimony/` | the formalization; `Parsimony/Model.lean` holds the definitions |
| `controls/Controls/` | deliberately inadmissible proofs that the check must reject after building them |
| `controls/scan/` | texts that must be rejected before anything is built |
| `scripts/check.sh` | the acceptance check run by GitHub Actions |
| `scripts/source_check.py` | source check, runs before anything is built |
| `scripts/AxiomAudit.lean` | lists the axioms behind every declaration and rejects all but the three standard ones |
| `scripts/compare.sh` | `lake comparator`, once `Challenge.lean`, `Solution.lean` and `comparator.json` exist |

```sh
cd lean
lake exe cache get
scripts/check.sh
```

## What a green check means

- `Parsimony/` has no gap and depends on no axiom except `propext`, `Classical.choice`, `Quot.sound`.
- The Lean kernel accepted every declaration again, on a machine that never ran code from proof files.
- `Parsimony/` imports nothing but itself, Mathlib and Mathlib's dependencies. There are no symbolic links and
  no Lean files that the check would skip inside `lean/`. Lean files elsewhere in the repository are listed as
  `NOT CHECKED`.
- Every deliberately wrong proof in `controls/` was rejected, each for the expected reason. The check fails if
  one of them is accepted.

## What it does not mean

- **It does not say that a statement means what its name suggests.** A reader has to compare them.
- **The check comes from the pull request it checks.** A pull request that changes `.github/workflows/`,
  `scripts/`, `controls/`, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` can weaken the check. No
  script in this repository can prevent that, so such changes have to be read with this question in mind.
- **The source check is a list of forbidden words.** It blocks the known ways to run code during the build.
  If someone finds another one, the second machine still protects the audit itself, but compiled files could
  then differ from the source text.
- Lean, Mathlib and Mathlib's precompiled files are trusted.
