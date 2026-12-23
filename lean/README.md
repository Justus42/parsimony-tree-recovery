# Lean part

Lean and Mathlib are pinned to v4.37.1 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
The acceptance check is taken from
[sirs-global-stability](https://github.com/Justus42/sirs-global-stability/tree/main/lean) and adapted.

| File | Content |
|---|---|
| `Parsimony/Model.lean` | trees, sameness of trees, score, `A_k(T)`, and Fischer's Conjecture 2 as a `Prop` (the statement only) |
| `Parsimony/Score.lean` | the minimum in the score is attained; score 0 means constant; `k = 0` must be excluded |
| `Parsimony/Cherry.lean` | number of vertices, every tree has a cherry, contracting a cherry keeps the score |
| `Parsimony/OneChange.lean` | the known case `k = 1` for every number `n ≥ 2` of leaves (positive control) |
| `Parsimony/Partial.lean` | leaves without a state, contracting *any* cherry (Fitch's rule), the message that a leaf receives |
| `Parsimony/Flip.lean` | flipping one leaf: `u`, `d`, `z`, the bounds (D) and the flip lemma |
| `Parsimony/Distribution.lean` | equally many characters with score `m` on every tree; score 0; a missing split |
| `Parsimony/Examples.lean` | concrete trees with 4 and 6 leaves, their scores, an example that meets the hypotheses |
| `Parsimony/Flow.lean` | the facts about trees that the counting argument uses, as hypotheses; charges on recolourings; the flow lemma |
| `Parsimony/Balance.lean` | the balance lemma |
| `Parsimony/TableCheck.lean` | a passed test of a table gives the hypotheses of the balance lemma |
| `Parsimony/Tables.lean` | the 24 tables, tested by the kernel |
| `Parsimony/SumCondition.lean` | the numerical condition (L*) for every `k` outside the 18 numbers with a table |
| `Parsimony/Counting.lean` | the counting argument for `n ≥ 5k + 3` |
| `Parsimony/FiveK.lean` | Fischer's Conjecture 2 for `n ≥ 5k + 3`, and two trees with 8 leaves that meet the hypotheses |
| `Parsimony/Gadget.lean` | for large `n`, all but an exponentially small part of the characters have nearly the expected numbers of raising and lowering flips, uniformly for all trees |
| `Parsimony/Layers.lean` | the number of characters with score `v`, and how these numbers grow |
| `Parsimony/Separate.lean` | near every character there is one that has different scores on two different trees |
| `Parsimony/Rare.lean` | the counting argument with rare exceptions and error terms |
| `Parsimony/LargeK.lean` | Fischer's Conjecture 2 for `n ≥ (3 + ε)k` and all large `k` |
| `Parsimony/SplitFamily.lean` | the characters with score at most 1, restricted to a part of the leaves; a leaf and the edge at which it hangs |
| `Parsimony/TreeCount.lean` | at most `(2n)^(2r)` trees lack at most `r` splits of `T` |
| `Parsimony/SampleGrowth.lean` | how many characters with score `k` tell two trees apart, for `n ≥ 16k² + 8k` |
| `Parsimony/Sampling.lean` | random characters from `A_k(T)`: how many suffice, for `n ≥ 16k² + 8k` |
| `Parsimony/Expand.lean` | replacing a leaf by a cherry |
| `Parsimony/SampleOne.lean` | random characters for `k = 1`: the exact probability |
| `Parsimony/SampleLower.lean` | at least `(2n-5)!!` trees; a lower bound for every method |
| `Parsimony/SampleExamples.lean` | the probability as a measure; trees that meet the hypotheses |
| `Parsimony/Drift.lean` | the bound (D) with an additional 1, if `v ≥ 1` and `n > 4v` |
| `Parsimony/FullBalance.lean` | the balance lemma for all pairs of scores at once |
| `Parsimony/FullTableCheck.lean` | a passed test of a table gives the hypotheses of that lemma |
| `Parsimony/FullTablesA.lean`, `B`, `C` | the 31 tables, tested by the kernel |
| `Parsimony/FullCounting.lean` | the counting argument for `4n ≥ 17k + 48`, and for smaller `n` if `k ≤ 27` |
| `Parsimony/SeventeenQuarters.lean` | Fischer's Conjecture 2 for `4n ≥ 17k + 48`, and two trees with 17 leaves that meet the hypotheses |
| `Parsimony/Lossy.lean` | the flow lemma and the balance lemma with a share of characters that is lost |
| `Parsimony/RateTable.lean` | a passed test of a table with integers gives the hypotheses of that lemma |
| `Parsimony/RateTables.lean` | the 6 tables, tested by the kernel |
| `Parsimony/Exceptions.lean` | explicit bounds for the number of characters with few raising or few lowering flips |
| `Parsimony/SeparateMany.lean` | at least one 256th as many characters separate two different trees as have score `m` |
| `Parsimony/LayerBound.lean` | an explicit lower bound for the number of characters with score `v` |
| `Parsimony/RareCounting.lean` | the counting argument with explicit constants: one numerical condition is left |
| `Parsimony/CellCheck.lean` | a passed test in integers gives this condition for all `n`, `k` in a cell |
| `Parsimony/GrowthTablesA.lean`, `B` | the 6 tables for the exceptions, tested by the kernel |
| `Parsimony/Cells.lean` | the 33 cells for the three lines, tested by the kernel |
| `Parsimony/BelowFour.lean` | Fischer's Conjecture 2 for `2n ≥ 7k + 400`, `4n ≥ 15k + 520` and `4n ≥ 13k + 2080` |
| `Parsimony/Sequences.lean` | the recursion of the polynomials in the size of a subtree |
| `Parsimony/Blocks.lean` | common rooted subtrees of two trees (`CommonSubtree`, `ComposedOf`); contracting a common cherry keeps them |
| `Parsimony/BlockSum.lean` | the difference of two scores as a polynomial (`excess`), where a leaf may stand for a subtree |
| `Parsimony/SmallTrees.lean` | a list that contains all trees with few leaves |
| `Parsimony/Smoothed.lean` | the sharpened claim P*, and why common subtrees with at most three leaves suffice for it |
| `Parsimony/Differences.lean` | a polynomial is positive if its iterated differences are |
| `Parsimony/FixedPair.lean` | P* for one polynomial as finitely many linear conditions |
| `Parsimony/Packing.lean` | many integers in one large integer |
| `Parsimony/PackedTest.lean`, `SizeTable.lean`, `StartTable.lean` | the test of P* for many pairs of trees and all sizes, and why it is right |
| `Parsimony/FewBlocks.lean` | from the test to all pairs of trees without a common cherry |
| `Parsimony/SmallBlocks.lean` | Theorem 1 of `kleine-bloecke/BEWEIS.md`; the conjecture for at most six common subtrees; the kernel computes |
| `Parsimony/SmallBlocksExample.lean` | two trees with 9 leaves and six common subtrees that meet the hypotheses for `k = 2` |
| `Parsimony/RegraftCone.lean` | polynomials only: the coefficient that has to be positive for a single regraft is positive |
| `Parsimony/EdgeScore.lean` | the score with an additional demand at an edge, and how it changes when a cherry is contracted |
| `Parsimony/RegraftSum.lean` | sums over all characters along the path from one edge to another |
| `Parsimony/Graft.lean` | hanging a subtree onto an edge: the new tree and its score |
| `Parsimony/Regraft.lean` | `T` beats every tree that arises by moving one subtree, for `n ≥ 3k + 3`; what would be enough for the conjecture |
| `Parsimony/RegraftExamples.lean` | the definition on two trees with 4 leaves, and trees with 6 leaves that meet the hypotheses |
| `Parsimony/Without.lean` | a tree without two of its leaves: it exists, and there is only one |
| `Parsimony/SuitableCherry.lean` | Theorem 1a of `gemeinsame-kirsche/BERICHT.md` from seven common subtrees on, said with splits |
| `Parsimony/CherryStep.lean` | the inequality J\*, and the conjecture as a consequence of it; J\* is a hypothesis and **open** |
| `Parsimony/CherryStepExample.lean` | two trees with 4 leaves that meet the definitions behind J\* |
| `Parsimony/SeriesCone.lean` | the "levels" of power series: coefficients of `(1 − z)(1 + 2z)^r p` that are not negative, and their products |
| `Parsimony/LevelCheck.lean` | a test, evaluated by the kernel, that shows that a polynomial with integer coefficients has a level |
| `Parsimony/ArmCheck.lean`, `ArmTables.lean`, `ArmLevelsA.lean` to `ArmLevelsC.lean`, `ArmLevels.lean` | the 42 inequalities of `j-stern-gleich/BERICHT.md` for one arm: the test, its numbers, its evaluation, and the result for arms of any length |
| `Parsimony/Amalgam.lean` | two trees that differ in one leaf each have a common tree with both leaves |
| `Parsimony/ThreeArmsSum.lean` | sums over all characters of a tree as sums over the three arms between three of its leaves |
| `Parsimony/ThreeArmsForm.lean`, `ThreeArmsCheck.lean`, `ThreeArmsLevel.lean` | the sum over three arms as a trilinear form, its decomposition into 143 terms, and why its coefficients are positive |
| `Parsimony/SameRest.lean` | J\* and the conjecture if `T` and `S` are the same without a cherry of `T`, for every `k` |
| `Parsimony/SameRestExample.lean` | trees that meet the hypotheses of `SameRest.lean`, for every `k` with exactly `3k + 3` leaves |
| `controls/Controls/` | deliberately inadmissible proofs that the check must reject after building them |
| `controls/scan/` | texts that must be rejected before anything is built |
| `scripts/check.sh` | the acceptance check run by GitHub Actions |
| `scripts/source_check.py` | source check, runs before anything is built |
| `scripts/AxiomAudit.lean` | lists the axioms behind every declaration and rejects all but the three standard ones |
| `scripts/make_pairs.py` | prints the lists of pairs in `Parsimony/SmallBlocks.lean`; nobody has to trust it |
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

## Facts about trees for the bound `n ≥ 5k + 3`

`schranke-5k/BEWEIS.md` (pull request 10) uses the following facts about concrete trees, its Sections 2 and 3.
They are theorems here, for the definitions in `Model.lean`, with nothing assumed. `v` is
the score, `n` the number of leaves, `flip f i` is `x^i`. All statements are in `ℕ` and contain no subtraction. The bounds (D) are due to The-Anh Vu-Le,
[phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) (commit a657f5f), the
proofs here are our own.

| Fact | Theorem in `Parsimony.PhyloTree` |
|---|---|
| flipping a leaf twice changes nothing | `Parsimony.flip_flip`, `Parsimony.flip_involutive` |
| a flip changes the score by at most 1 | `score_flip_le`, `score_le_score_flip` |
| `u + d + z = n` | `up_add_down_add_same`, with `up`, `down`, `same` |
| (D): `d ≤ 2v` and `n + d ≤ u + 4v`, if `n ≥ 2` | `down_le`, `card_add_down_le` |
| flip lemma: if `v(x^i) = v(x) + 1`, then `d(x^i) + n ≤ u(x) + 4v(x) + 2` | `down_flip_add_card_le` |
| two trees have equally many characters with score `m` | `card_alignment_eq` |
| `v(x) = 0` exactly if `x` is constant | `score_eq_zero_iff`, `score_eq_zero_iff_const` |
| different trees: some `x` has score 1 on the first and at least 2 on the second, if `n ≥ 2` | `exists_score_one_two_le` |

The paper assumes for (D) that `x` is not constant. Then `n ≥ 2` holds (`two_le_card_of_ne`).

## The theorem for `n ≥ 5k + 3`

`PhyloTree.isUniqueMPTree_of_five_mul_add_three_le` in `Parsimony/FiveK.lean`: for every binary phylogenetic tree `T`
with `n` leaves, every `k ≥ 1` and `n ≥ 5k + 3`, `T` is the unique maximum parsimony tree for `A_k(T)`. Nothing else is
assumed. This is Theorem 1 of `schranke-5k/BEWEIS.md`. The conjecture itself asks for `n ≥ 3k + 3`.

The proof has two parts. The facts about trees are above. The counting argument, `TwoScores.sum_lt_sum` in
`Parsimony/Counting.lean`, is a statement about two scores `t` and `s` on a finite set of characters; it takes these
facts as hypotheses (`FlipScore`, `TwoScores` in `Parsimony/Flow.lean`), and `PhyloTree.twoScores` proves them for
two different trees.

Recolouring single leaves, the bounds (D) and charges on recolourings are due to The-Anh Vu-Le,
[phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) (commit a657f5f,
Apache 2.0); no Lean code is taken from there.

## The theorem for `n ≥ (3 + ε)k` and large `k`

`PhyloTree.exists_isUniqueMPTree` in `Parsimony/LargeK.lean`: for every real `ε > 0` there is a number `K` such that for all
`k ≥ K` and every binary phylogenetic tree `T` with `n ≥ (3 + ε)k` leaves, `T` is the unique maximum parsimony tree for
`A_k(T)`. Nothing else is assumed. This is Theorem A of `schranke-3k-eps/BEWEIS.md` (pull request 21).

What it does not say: `K` is only shown to exist and no value is given, so nothing follows for a concrete `k`. The
conjecture itself asks for `n ≥ 3k + 3` and every `k ≥ 1`. As usual in Lean, `X` ranges over the finite types of one
universe, and `K` is chosen after `ε` and before `X`, `T` and `k`.

The case `n ≥ 5k + 3` is the theorem above. The rest follows the plan of the paper proof, with two steps proved differently:

| Step | Paper proof | Lean |
|---|---|---|
| nearly all characters have about the expected numbers of raising and lowering flips | cutting the tree and decoupling, sections 3 to 5 | exponential moments, by induction over cherries (`PhyloTree.exists_typical`) |
| enough characters separate two different trees | section 8 | contracting common cherries; near every character there is a separating one (`PhyloTree.exists_near_ne`) |
| the two inequalities (U) and (L) with errors | sections 6 and 7 | `upper_rare`, `lower_rare` |
| conclusion | section 9 | `sum_lt_sum_of_errors`, `PhyloTree.exists_isUniqueMPTree` |

Recolouring single leaves and comparing both sums by crossing numbers go back to The-Anh Vu-Le, as above. The number of
characters with a given score is known (Carter et al. 1990, Steel 1993); `Parsimony/Layers.lean` proves what is needed.

## Randomly drawn characters

Theorems 1, 2 and 5 of `stichproben/BEWEIS.md`. `m` characters are drawn independently and uniformly from `A_k(T)`, with
replacement. `samples k m` is the set of all `m`-tuples from `A_k(T)`, `WinsSample` says that every tree that is not the same as
`T` has a larger sum of scores on the tuple, and `winProb k m` is the number of tuples that `T` wins, divided by the number of all.
`measure_winsSample` shows that this is the probability in the sense of measure theory (`Measure.pi` of `uniformOn`).

| Paper | Theorem in `Parsimony.PhyloTree` | Differences |
|---|---|---|
| Theorem 1, exact probability for `k = 1`, `n ≥ 4` | `winProb_one` | none |
| Theorem 1, `m ≥ (2n-3) ln((n-3)/δ)` suffices | `one_sub_le_winProb_one` | every `δ > 0` |
| Theorem 2, `k ≥ 1`, `n ≥ 16k² + 8k`, `m ≥ (32/9) k 4^(k-1) (2n-3) (2 ln(2n) + ln(2/δ))` | `one_sub_le_winProb` | same constant; `δ ≤ 1` instead of `δ ≤ 1/2` |
| Theorem 5, `m ≥ ln((1-δ)(2n-5)!!) / ln(2^n/\|A_k\|)` for every method | `one_sub_mul_le_of_method`, `log_div_log_le_of_method` | assumes `2k ≤ n`, otherwise `A_k(T)` is empty; a method is a function of the sample, without randomness of its own |
| Theorem 5, at least `log₂ n - O(1)` | `card_le_of_method`, `card_le_of_winProb` | explicit: `n ≤ 12 * 2^m`, for `δ ≤ 1/2`, `n ≥ 3`, `2k ≤ n` |

Nothing else is assumed. The number of trees is part of the proofs: `card_close_le` for the upper bound (Lemma 1 of the paper, with
the same number but another proof, by removing leaves of cherries one by one) and `doubleFactorial_le_card_treeSplits` for the
lower bound. Theorems 3 and 4 of the paper are not in Lean.

## The theorem for `n ≥ (17k + 48) / 4`

`PhyloTree.isUniqueMPTree_of_seventeen_mul_add_le` in `Parsimony/SeventeenQuarters.lean`: for every binary phylogenetic tree
`T` with `n` leaves, every `k ≥ 1` and `4n ≥ 17k + 48`, `T` is the unique maximum parsimony tree for `A_k(T)`. Nothing else is
assumed. This is the theorem of `schranke-4-25k/BEWEIS.md` (pull request 43). The conjecture itself asks for `n ≥ 3k + 3`.

`PhyloTree.isUniqueMPTree_of_leafBound_le` is stronger for small `k`. It asks for `n ≥ leafBound k`, which is the number `n_k`
of the paper for `k = 2, …, 27`, 2 for `k = 1`, and `(17k + 48) / 4`, rounded up, for `k ≥ 28`. A third form,
`isUniqueMPTree_of_nine_mul_add_le`, asks for `2n ≥ 9k + 10`.

The proof follows the paper, with two differences:

- The paper checks polynomials of degree 3 in `1/k` with Bernstein coefficients. Here the share `2v / (n + 2 - 2v)` of the
  flow lemma is replaced by a bound that is linear in `k` (`FullTable.lines`), itself checked. Then every condition is linear in
  `k` and is tested at the ends of its range only.
- 30 tables have the numbers from the paper. The table for all `k ≥ 122` was computed anew with a little more room. Nobody has to
  trust how the tables were found.

Recolouring single leaves, the bound (D), also with its additional 1, and charges on recolourings go back to The-Anh Vu-Le,
as above; no Lean code is taken from there.

## The theorems for `n ≥ 3.5k + 200`, `n ≥ 3.75k + 130` and `n ≥ 3.25k + 520`

In `Parsimony/BelowFour.lean`: for every binary phylogenetic tree `T` with `n` leaves and every `k ≥ 1`, `T` is the unique
maximum parsimony tree for `A_k(T)` as soon as one of these holds. Nothing else is assumed.

| Condition | Theorem in `Parsimony.PhyloTree` |
|---|---|
| `2n ≥ 7k + 400` | `isUniqueMPTree_of_seven_mul_add_le` |
| `4n ≥ 15k + 520` | `isUniqueMPTree_of_fifteen_mul_add_le` |
| `4n ≥ 13k + 2080` | `isUniqueMPTree_of_thirteen_mul_add_le` |

These are the theorems of `schranke-3-5k/BEWEIS.md` (pull request 54). The conjecture itself asks for `n ≥ 3k + 3`. For
`k ≤ 236` they say nothing new, because `4n ≥ 17k + 48` is weaker there; that theorem is used for this part.

The proof follows the paper: a flow that loses a small share, a bound for the exceptions, and enough characters that
separate two trees. The tables for the flow and for the exceptions have the numbers from the paper, 6 of 6 and 6 of 21. Differences:

- **Separating characters** (Lemma 2): the constant is 256 instead of 512, and the scores differ by at most 4.
- **Final condition**: `4608 (1 + q^(R+1))^9` instead of `12288 (1 + q^(R+1))^12`, with `R` the field `high` of the table.
- **Final computation**: the paper compares logarithms with many digits along each line. Here the range of
  `(k - 5) / (n - k + 5)` is cut into 33 cells. In each cell all logarithms are bounded by integer multiples of
  `log (65537 / 65536)`, and what is left is linear in `n` and `k`. Nobody has to trust how the cells were found.

Recolouring single leaves, the bound (D) and charges on recolourings go back to The-Anh Vu-Le, as above; no Lean code is
taken from there.

## The theorem for few common subtrees

`PhyloTree.totalScore_lt_of_composedOf_six` in `Parsimony/SmallBlocks.lean`: let `T` and `S` be different binary phylogenetic
trees with the same `n` leaves that are composed of at most six common rooted subtrees. Then `T` has a smaller score on
`A_k(T)` than `S`, for all `k ≥ 1` with `n ≥ 3k + 3`. Nothing else is assumed; the subtrees may have any size. This is the whole
range of the conjecture, but only for such pairs. The conjecture itself asks for all trees `S`.

| Paper | Lean |
|---|---|
| common rooted subtree (*Block*) with the leaf set `B` | `CommonSubtree T S B`: an edge of `T` and an edge of `S` each cut off a part with exactly the leaves in `B`, and a bijection between the parts keeps edges, root and leaf labels |
| `T` and `S` are composed of at most `m` of them | `ComposedOf T S m`: the leaves get numbers below `m`, and the leaves with the same number are always the leaf set of a common rooted subtree |
| `Δ(z)`, where the leaves of the smaller trees stand for blocks | `excess T S t`; the leaf `y` stands for a subtree with `t y + 1` leaves (`coeff_excess_zero`, `excess_contract`) |
| P\*, for all `a ≥ 0`, `k ≥ 1` with `n + 2a ≥ 3k + 3` | `PStar p n` |
| Theorem 1, first part: blocks with at most three leaves suffice | `pStar_of_small` |
| Theorem 1: the conjecture for all pairs | `totalScore_lt_of_pStar` |
| Theorem 3 for up to six blocks (the paper has nine) | `pStar_four`, `pStarFor_five`, `pStarFor_six` |

`totalScore_lt_of_pStar` is a reduction, not a proof of the conjecture: its hypothesis, P\* for every number `m ≥ 5` of blocks with
at most three leaves (`PStarFor m`), is open. In `PStarFor` a block enters through its number of leaves only, because its shape
does not change `Δ`. `PStarFor` is about pairs without a common cherry of blocks. The paper contracts such cherries too, but
the first sentence of its Theorem 1 does not say so.

Differences from the paper proof: the exceptional pair with four blocks of two leaves each is settled with the known case
`k = 1`. The tail of P\* for large `k` is tested with sums of iterated differences as in the paper, but for all pairs of trees at once, packed
into one large number. The kernel evaluates this test (`check_four`, `check_five`, `check_six`); this takes about 40 seconds and 3.5 GB of memory.

The recursion of the numbers of characters goes back to the sources named in `nachbarweg/BEWEIS.md`; no Lean code is taken
from there.

## Moving one subtree, for `n ≥ 3k + 3`

`PhyloTree.IsRegraft.totalScore_lt` in `Parsimony/Regraft.lean`: let `k ≥ 1`, let `T` be a binary phylogenetic tree with
`n ≥ 3k + 3` leaves, and let `S` be a tree that arises from `T` by moving one subtree and is not the same as `T`. Then `S` has
a larger total score on `A_k(T)` than `T`. Nothing else is assumed. This is Theorem A (Satz A) of `umhaengen/BEWEIS.md`, for every `k`
at once and without computed cases.

What it does not say: nothing about trees `S` that are more than one move away from `T`. So it does not prove the
conjecture for any new pair of `n` and `k`.

**Moving one subtree** (`IsRegraft`) is defined by putting trees together, not by cutting:

| In words | Lean |
|---|---|
| the leaves are divided into those of the subtree, `Z` (at least one), and the others, `Y` | `φ : Y ⊕ Z ≃ X`, `Nonempty Z` |
| the rest is a binary tree `R` with leaves `Y` | `R : PhyloTree Y` |
| the subtree with its root; the root counts as one more leaf | `P : PhyloTree (Option Z)`, the root is `P.leaf none` |
| hang the subtree onto the edge `a b` of `R`: remove the edge, join the root to `a` and to `b` | `graft R P hab`, graph `graftGraph` |
| `T` is the result for one edge of `R`, `S` for another or the same edge | `T.Same (…)`, `S.Same (…)` |

This is subtree pruning and regrafting on unrooted trees: cut an edge of `T`, keep one side as subtree with the end of the
edge as root, smooth out the vertex of degree 2 on the other side, and hang the subtree onto an edge there. That each such cut
gives an `R` and a `P` as above is not a theorem here; a reader has to agree with the definition.
`Examples.quartetA_isRegraft_quartetB` tests it on two trees that were written down independently. If both edges are the same, so
are the trees (`graft_same`). If they differ and `n ≥ 6`, then `S` differs from `T` (use `totalScore_lt_of_graft` for `k = 1`).

| Paper, `umhaengen/BEWEIS.md` | Lean |
|---|---|
| (7): `Δ = X_B Φ(d)`, where `d` are the sizes along the path | `PhyloTree.sum_graft` |
| fewer than three parts: `S = T` | in `sum_graft`: three parts or the same edge |
| section 3 and the rest: positive coefficients, with integrals, two estimates and computed cases for `k ≤ 19` | replaced by another proof, `Regraft.coeff_pos` |

`PhyloTree.isUniqueMPTree_of_exists_better` states what would be enough: if every tree `S` that is not the same as `T` can be improved by
moving one subtree, then `T` is the unique maximum parsimony tree. `conjecture_of_exists_better` is the same for Fischer's
Conjecture 2. This hypothesis (Behauptung D in this repository) is **open**, and both theorems have it as a visible
hypothesis. They do not need `IsRegraft.totalScore_lt`.

Going along the path with Fitch's sets and the polynomials `xs` go back to The-Anh Vu-Le, as above, who treats neighbouring trees; no Lean
code is taken from there.

## If removing a cherry never costs too much: J\* implies the conjecture

`conjecture_of_stepForEveryCherry` in `Parsimony/CherryStep.lean`: if J\* holds, then Fischer's Conjecture 2 holds for every `k`. This is
Theorem 1 (Satz 1) of `jede-kirsche/BERICHT.md`. **It is a reduction, not a proof of the conjecture.** J\* is a visible
hypothesis, not an axiom, and it is open. So nothing follows for any new pair of `n` and `k`.

| Paper, `jede-kirsche/BERICHT.md` | Lean |
|---|---|
| `Δ(T, S)`, the sum of `z^t (s − t)` over all `2^n` characters | `lead T S`; its coefficients are differences of total scores: `coeff_lead` |
| `T − ij` | `T.IsWithout i j T'`: `T'` is a binary tree with the other leaves, and its scores are those of `T` if the states of `i`, `j` are free |
| `T − ij` exists and is unique | `exists_isWithout`, `IsWithout.same` |
| J\* for one cherry, all `k ≥ 1`, `a ≥ 0` with `n + 2a ≥ 3k + 3` | `CherryStep T S T' S'`; for `a = 0` see `CherryStep.le` |
| J\*, for all pairs `T ≠ S` and every cherry of `T` | `StepForEveryCherry` |
| the smallest `a` suffices, if one has it for all `k` | `cherryStep_of_smallest` |
| the pair (2,2,2,2) | `FourPairs`: 8 leaves, and every leaf is in a cherry that both trees have |
| P\* for few blocks, except (2,2,2,2) | `pStar_of_composedOf_six` (six blocks; the paper has eight) |
| Theorem 1a: a suitable cherry exists | `exists_suitable_cherry` (from seven blocks on; the paper has nine) |
| Theorem 1 | `conjecture_of_stepForEveryCherry` |

**Less is enough.** `conjecture_of_stepForSomeCherry` needs J\* only for trees with at least 7 leaves that are not composed of at most six
common subtrees, and there only for **one** cherry, chosen so that the two smaller trees are neither the same nor the pair (2,2,2,2)
(`StepForSomeCherry`). This hypothesis is open, too. It follows from J\* (`stepForSomeCherry_of_every`).

Differences from the paper proof: P\* is proved in Lean for at most six blocks only. So the induction starts there, and Theorem 1a is needed
from seven blocks on instead of nine. Its proof is a new one. It does not look at the places where the leaves hang, but combines splits of `S`:
if every cherry of `T` fails, then there are at most 8 leaves and two disjoint common cherries (`composedOf_of_survive`). If some cherries lead to
the pair (2,2,2,2), then there are 10 leaves and four disjoint common cherries (`composedOf_of_survive_or`). In both cases at most six
blocks are left. The pair (2,2,2,2) itself is settled with the known case `k = 1`.

Positive control: J\* holds for all trees with 4 or 5 leaves (`cherryStep_of_card_le_five`), and `Examples.quartet_cherryStep` is a concrete instance.
For larger trees there are only computations without a counterexample (`jede-kirsche/`, `jede-kirsche-gegensuche/`), nothing in Lean; J\* is open.

## J\* if the trees are the same without the cherry

`PhyloTree.lead_pos_of_same_rest` in `Parsimony/SameRest.lean`: let `T` and `S` be binary phylogenetic trees with the same `n` leaves. Let
the leaves `i`, `j` be a cherry of `T`, but not of `S`. Without the leaves `i` and `j`, let `T` and `S` be the same tree. Then for all
`k ≥ 1` and `a ≥ 0` with `n + 2a ≥ 3k + 3`, the coefficient of `z^k` in `(1 + 2z)^a Δ(T, S)` is **positive**.

In other words, `S` comes from `T` by taking out the two leaves of a cherry and putting them back one by one, not as a cherry. Two consequences:

- `cherryStep_of_same_rest`: J\* holds for `T`, `S` and this cherry, for all `k`. The second part of J\* is zero here.
- `totalScore_lt_of_same_rest`: for `k ≥ 1` and `n ≥ 3k + 3`, `S` has a larger total score on `A_k(T)` than `T`. This is Fischer's
  Conjecture 2 for these pairs of trees, including the boundary `n = 3k + 3`.

What it does not say: nothing about trees that still differ without `i` and `j`. So J\* itself stays **open**, and nothing follows for any new
pair of `n` and `k`. It also does not cover trees `S` in which `i`, `j` is a cherry at another place; that is a move of one subtree, for
which `IsRegraft.totalScore_lt` gives the case `a = 0`.

The hypotheses can be met: `Examples.exists_same_rest` gives such trees for every `n ≥ 6`, and `Examples.exists_same_rest_boundary` for every
`k ≥ 1` with exactly `n = 3k + 3` leaves.

| Paper, `j-stern-gleich/BERICHT.md` | Lean |
|---|---|
| `T° = S°` | `T.IsWithout i j T'`, `S.IsWithout i j S'`, `T'.Same S'` |
| section 2, all places of the two leaves | `PhyloTree.exists_common`: one tree `R` with the remaining leaves and `i`, `j`, `p`; `S` is `R` without `p`, and `T` arises if the cherry hangs at `p`. Two applications of `exists_amalgam`, by induction over cherries, without a list of places |
| three arms, at most one of them empty | `Regraft.exists_arms`, `PhyloTree.exists_lead_eq` |
| formula (1) and the trilinear form `h` | not used; the sum over three arms is computed directly (`Series.walk_eq`, `Series.threeSum_eq`), and `2(1 − z)` appears in `Series.lead_ok` |
| the substitution `z = w u³` and "level `p`" | `Series.Lev`, said with the coefficients of `(1 − z)(1 + 2z)^r p` |
| section 4, the 42 expressions for arms of any length | `Series.targets_holds` |
| several arms as one arm | `Series.armOf_append` |
| the decomposition (5) | `Series.lead_ok`, evaluated by the kernel |
| section 5, strictness | `Series.slev_main` |

Differences from the paper proof: section 5 bounds the main term if no arm is empty by its first summand, and does not mention the other three. They are
not negative (`Series.lev_D`), so the argument is right. If all three arms have size 2, the paper computes eight cases; here the main term is enough.

The numbers of the certificate are those of `j-stern-gleich/certificate.json`, written as integers. Lean does not trust them: every inequality and
the decomposition are tested by definitions in this directory that are proved to be right. The kernel evaluates these tests (`decide +kernel`); this takes
about three minutes in total.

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
