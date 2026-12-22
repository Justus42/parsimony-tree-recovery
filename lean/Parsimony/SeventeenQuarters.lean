module

public import Parsimony.Drift
public import Parsimony.FiveK
public import Parsimony.FullCounting

/-!
# Fischer's Conjecture 2 for `4n ≥ 17k + 48`

The facts about trees from `Flip.lean`, `Drift.lean` and `Distribution.lean` fill the hypotheses of the counting
argument in `FullCounting.lean`. The result is the theorem of `schranke-4-25k/BEWEIS.md`.
-/

@[expose] public section

namespace Parsimony

namespace PhyloTree

variable {X : Type*} [Fintype X]

/-- The bound (D) with its additional 1, for trees. -/
theorem sharp [DecidableEq X] (T : PhyloTree X) :
    FlipScore.Sharp (fun i f => flip f i) (fun f : Character X => ∀ x y, f x = f y) T.score :=
  fun _ hf hn => T.card_add_down_add_one_le (fun h0 => hf (score_eq_zero_iff.1 h0)) hn

/-- Let `T` be a binary phylogenetic tree with `n` leaves, `k ≥ 1` and `n ≥ leafBound k`. Then `T` is the unique
maximum parsimony tree for `A_k(T)`: every other tree has a larger score. `leafBound k` is 2, 11, 16, 21, 26, 31, 35, 40,
45, 50, 54, 58, 63, 68, 73, 77, 82, 86, 90, 94, 99, 103, 107, 112, 116, 121, 125 for `k = 1, …, 27` and
`(17k + 48) / 4`, rounded up, for `k ≥ 28`. -/
theorem isUniqueMPTree_of_leafBound_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k) (hn : leafBound k ≤ Fintype.card X) :
    T.IsUniqueMPTree (T.alignment k) := by
  classical
  intro T' h
  have hX : 2 ≤ Fintype.card X := le_trans (leafBound_mono hk) hn
  have := (twoScores hX h).sum_lt_sum_of_leafBound_le T.sharp T'.sharp hk hn
  unfold totalScore alignment
  convert this

/-- **The theorem of `schranke-4-25k/BEWEIS.md`.** Let `T` be a binary phylogenetic tree with `n` leaves, `k ≥ 1` and
`n ≥ (17k + 48) / 4`. Then `T` is the unique maximum parsimony tree for `A_k(T)`: every other tree has a larger score. -/
theorem isUniqueMPTree_of_seventeen_mul_add_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k)
    (hn : 17 * k + 48 ≤ 4 * Fintype.card X) : T.IsUniqueMPTree (T.alignment k) :=
  T.isUniqueMPTree_of_leafBound_le hk (leafBound_le_of_seventeen hk hn)

/-- The same for `n ≥ 9k / 2 + 5`. -/
theorem isUniqueMPTree_of_nine_mul_add_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k)
    (hn : 9 * k + 10 ≤ 2 * Fintype.card X) : T.IsUniqueMPTree (T.alignment k) :=
  T.isUniqueMPTree_of_leafBound_le hk (leafBound_le_of_nine hk hn)

end PhyloTree

namespace Examples

/-- The parents of 17 leaves in a row, `0` and `1` at one end. -/
def longParentA : Fin 32 → Fin 32 :=
  ![17, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 31,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 31]

/-- The same with leaves `1` and `2` exchanged. -/
def longParentB : Fin 32 → Fin 32 :=
  ![17, 18, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 31,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 31]

def longCaterpillarA : PhyloTree (Fin 17) :=
  ofParent (m := 31) (by decide) longParentA (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def longCaterpillarB : PhyloTree (Fin 17) :=
  ofParent (m := 31) (by decide) longParentB (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem longCaterpillarA_not_same_longCaterpillarB : ¬ longCaterpillarA.Same longCaterpillarB := by
  rintro ⟨φ, hφ⟩
  have h0 : longCaterpillarA.graph.Adj (17 : Fin 32) (longCaterpillarA.leaf 0) :=
    show (parentGraph longParentA).Adj (17 : Fin 32) 0 by decide
  have h1 : longCaterpillarA.graph.Adj (17 : Fin 32) (longCaterpillarA.leaf 1) :=
    show (parentGraph longParentA).Adj (17 : Fin 32) 1 by decide
  have h0' := φ.map_adj_iff.2 h0
  have h1' := φ.map_adj_iff.2 h1
  rw [hφ] at h0' h1'
  have key : ∀ p : Fin 32, (parentGraph longParentB).Adj p 0 → ¬ (parentGraph longParentB).Adj p 1 := by decide
  exact key _ h0' h1'

/-- The hypotheses for `4n ≥ 17k + 48` can be met: `k = 1`, `n = 17`, and there is another tree to compare with. -/
theorem longCaterpillarA_lt_longCaterpillarB_one :
    longCaterpillarA.totalScore (longCaterpillarA.alignment 1) <
      longCaterpillarB.totalScore (longCaterpillarA.alignment 1) :=
  longCaterpillarA.isUniqueMPTree_of_seventeen_mul_add_le le_rfl (by decide) longCaterpillarB
    longCaterpillarA_not_same_longCaterpillarB

/-- A case that `n ≥ 5k + 3` does not cover: `k = 3`, `n = 17`. -/
theorem longCaterpillarA_lt_longCaterpillarB_three :
    longCaterpillarA.totalScore (longCaterpillarA.alignment 3) <
      longCaterpillarB.totalScore (longCaterpillarA.alignment 3) :=
  longCaterpillarA.isUniqueMPTree_of_leafBound_le (by decide) (by decide) longCaterpillarB
    longCaterpillarA_not_same_longCaterpillarB

end Examples

end Parsimony
