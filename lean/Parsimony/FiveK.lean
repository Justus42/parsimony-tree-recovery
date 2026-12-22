module

public import Parsimony.Counting
public import Parsimony.Distribution
public import Parsimony.Examples
public import Parsimony.Flip

/-!
# Fischer's Conjecture 2 for `n ≥ 5k + 3`

The facts about trees from `Flip.lean` and `Distribution.lean` fill the hypotheses of the counting argument
in `Counting.lean`. The result is Theorem 1 of `schranke-5k/BEWEIS.md`.
-/

@[expose] public section

namespace Parsimony

namespace PhyloTree

variable {X : Type*} [Fintype X]

/-- The facts about one tree that the counting argument uses. -/
theorem flipScore [DecidableEq X] (hX : 2 ≤ Fintype.card X) (T : PhyloTree X) :
    FlipScore (fun i f => flip f i) (fun f : Character X => ∀ x y, f x = f y) T.score where
  flip_le i f := T.score_flip_le f i
  eq_zero_iff _ := score_eq_zero_iff
  down_le _ _ := T.down_le hX
  card_add_down_le _ _ := T.card_add_down_le hX
  down_flip_le _ _ h := T.down_flip_add_card_le h

/-- The facts about two different trees that the counting argument uses. -/
theorem twoScores [DecidableEq X] (hX : 2 ≤ Fintype.card X) {T T' : PhyloTree X} (h : ¬ T.Same T') :
    TwoScores (fun i f => flip f i) (fun f : Character X => ∀ x y, f x = f y) T.score T'.score where
  flip_flip i f := flip_flip f i
  left := T.flipScore hX
  right := T'.flipScore hX
  card_eq m := by
    have := card_alignment_eq T T' m
    unfold alignment at this
    convert this
  exists_split := exists_score_one_two_le hX h

/-- **Theorem 1.** Let `T` be a binary phylogenetic tree with `n` leaves, `k ≥ 1` and `n ≥ 5k + 3`. Then `T` is the
unique maximum parsimony tree for `A_k(T)`: every other tree has a larger score. -/
theorem isUniqueMPTree_of_five_mul_add_three_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k)
    (hn : 5 * k + 3 ≤ Fintype.card X) : T.IsUniqueMPTree (T.alignment k) := by
  classical
  intro T' h
  have := (twoScores (by omega) h).sum_lt_sum hk hn
  unfold totalScore alignment
  convert this

end PhyloTree

namespace Examples

/-- Eight leaves in a row, `0` and `1` at one end. -/
def caterpillarA : PhyloTree (Fin 8) :=
  ofParent (m := 13) (by decide) ![8, 8, 9, 10, 11, 12, 13, 13, 9, 10, 11, 12, 13, 13] (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same with leaves `1` and `2` exchanged. -/
def caterpillarB : PhyloTree (Fin 8) :=
  ofParent (m := 13) (by decide) ![8, 9, 8, 10, 11, 12, 13, 13, 9, 10, 11, 12, 13, 13] (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem caterpillarA_not_same_caterpillarB : ¬ caterpillarA.Same caterpillarB := by
  rintro ⟨φ, hφ⟩
  have h0 : caterpillarA.graph.Adj (8 : Fin 14) (caterpillarA.leaf 0) :=
    show (parentGraph ![8, 8, 9, 10, 11, 12, 13, 13, 9, 10, 11, 12, 13, 13]).Adj (8 : Fin 14) 0 by decide
  have h1 : caterpillarA.graph.Adj (8 : Fin 14) (caterpillarA.leaf 1) :=
    show (parentGraph ![8, 8, 9, 10, 11, 12, 13, 13, 9, 10, 11, 12, 13, 13]).Adj (8 : Fin 14) 1 by decide
  have h0' := φ.map_adj_iff.2 h0
  have h1' := φ.map_adj_iff.2 h1
  rw [hφ] at h0' h1'
  have key : ∀ p : Fin 14, (parentGraph ![8, 9, 8, 10, 11, 12, 13, 13, 9, 10, 11, 12, 13, 13]).Adj p 0 →
      ¬ (parentGraph ![8, 9, 8, 10, 11, 12, 13, 13, 9, 10, 11, 12, 13, 13]).Adj p 1 := by decide
  exact key _ h0' h1'

/-- The hypotheses of Theorem 1 can be met: `k = 1`, `n = 8`, and there is another tree to compare with. -/
theorem caterpillarA_lt_caterpillarB :
    caterpillarA.totalScore (caterpillarA.alignment 1) < caterpillarB.totalScore (caterpillarA.alignment 1) :=
  caterpillarA.isUniqueMPTree_of_five_mul_add_three_le le_rfl (by decide) caterpillarB
    caterpillarA_not_same_caterpillarB

end Examples

end Parsimony
