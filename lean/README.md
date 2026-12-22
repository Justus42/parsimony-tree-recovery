# Lean part

Lean and Mathlib are pinned to v4.37.1 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
The acceptance check is taken from
[sirs-global-stability](https://github.com/Justus42/sirs-global-stability/tree/main/lean) and adapted.

| File | Content |
|---|---|
| `Parsimony/Model.lean` | trees, sameness of trees, score, `A_k(T)`, and Fischer's Conjecture 2 as a `Prop` (the statement only) |
| `Parsimony/Score.lean` | the minimum in the score is attained; score 0 means constant; `k = 0` must be excluded |
| `Parsimony/Cherry.lean` | number of vertices, every tree has a cherry, contracting a cherry keeps the score |
| `Parsimony/OneChange.lean` | the known case `k = 1` for every number of leaves (positive control) |
| `Parsimony/Examples.lean` | concrete trees with 4 and 6 leaves, their scores, an example that meets the hypotheses |
| `Parsimony/Flow.lean` | the facts about trees that the counting argument uses, as hypotheses; charges on recolourings; the flow lemma |
| `Parsimony/Balance.lean` | the balance lemma |
| `Parsimony/TableCheck.lean` | a passed test of a table gives the hypotheses of the balance lemma |
| `Parsimony/Tables.lean` | the 24 tables, tested by the kernel |
| `Parsimony/SumCondition.lean` | the numerical condition (L*) for every `k` outside the 18 numbers with a table |
| `Parsimony/Counting.lean` | the counting argument for `n ≥ 5k + 3` |
| `Parsimony/CountingExample.lean` | an example with 8 leaves that meets its hypotheses |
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

## From the paper to Lean

Paper: Fischer, [arXiv:2403.01282v5](https://arxiv.org/abs/2403.01282), Section 2.1 and Conjecture 2.

| Paper | Lean (`Parsimony/Model.lean`) |
|---|---|
| unrooted binary phylogenetic `X`-tree `T = (V, E)` | `PhyloTree X`: a finite graph that is a tree |
| leaves (degree at most 1) bijectively labelled by `X` | `leaf : X → V`, `leaf_injective`, `mem_range_leaf_iff` |
| inner nodes have degree 3 | `binary` |
| `T ≃ T'`, isomorphism that fixes the leaf labels | `T.Same T'` |
| character `f : X → {a, b}` | `Character X`, that is `X → Bool` |
| extension `g` of `f`, changing number `ch(g)` | `IsExtension`, `changes` |
| `l(f, T)`, minimum over all extensions | `score` |
| `A_k(T)`: all `f` with `l(f, T) = k` | `alignment k`, a finite set, so every `f` counts once |
| `l(A, T)`, sum over `A` | `totalScore` |
| `T` is the unique MP tree for `A` | `IsUniqueMPTree`: strictly smaller than every `T'` that is not the same |
| `k ≤ (n - 3) / 3` | the same, in `ℚ`; `le_div_three_iff`: equivalent to `3k + 3 ≤ n` |

Two choices of ours: the paper identifies `X` with the set of leaves, here `leaf` is a map, so that
contracting a cherry can give the new leaf an old label. And `1 ≤ k` is written out, because the statement is
false for `k = 0` (`Examples.quartetA_not_isUniqueMPTree_zero`).

## The counting argument for `n ≥ 5k + 3`

`TwoScores.sum_lt_sum` is Theorem 1 of `schranke-5k/BEWEIS.md` for two scores `t` and `s` on the same finite set of
characters, **under the hypothesis `TwoScores`**. By itself it says nothing about trees: `TwoScores` lists what has
to be proved about two different trees with the same `n` leaves. These are hypotheses, not axioms.

| Hypothesis | Lean (`Parsimony/Flow.lean`) |
|---|---|
| recolouring a leaf twice changes nothing | `TwoScores.flip_flip` |
| recolouring a leaf raises the score by at most 1 | `FlipScore.flip_le` |
| score 0 means constant | `FlipScore.eq_zero_iff` |
| (D), for `x` not constant: `d ≤ 2v` and `n + d ≤ u + 4v` | `FlipScore.down_le`, `FlipScore.card_add_down_le` |
| recolouring lemma: if `v(xⁱ) = v(x) + 1`, then `d(xⁱ) + n ≤ u(x) + 4v(x) + 2` | `FlipScore.down_flip_le` |
| equally many characters of every score on both trees | `TwoScores.card_eq` |
| some `x` has `t(x) = 1` and `s(x) ≥ 2` | `TwoScores.exists_split` |

Recolouring single leaves, the bounds (D) and charges on recolourings are due to The-Anh Vu-Le,
[phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) (commit a657f5f,
Apache 2.0); no Lean code is taken from there.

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
