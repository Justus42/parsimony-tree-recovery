module

public import Parsimony.Examples
public import Parsimony.Regraft
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Examples for moving one subtree

* `quartetA_isRegraft_quartetB`: the definition gives what one expects on trees that were written down independently of
  it. The tree `02|13` arises from `01|23` by moving the leaf `3`.
* `exists_regraft_six`: with six leaves and `k = 1`, the hypotheses of `IsRegraft.totalScore_lt` can be met.
-/

@[expose] public section

namespace Parsimony.Examples

open PhyloTree

/-- The tree with two leaves, a single edge. One of the leaves is `none`. As a subtree it is a single leaf. -/
def oneLeaf : PhyloTree (Option (Fin 1)) :=
  (ofParent (n := 2) (m := 1) (by decide) ![1, 1] (by decide) (by decide) (by decide) (by decide)).renameLeaves
    (finSuccEquiv 1)

/-- The tree with three leaves `0, 1, 2` and the inner vertex `3`. -/
def tripod : PhyloTree (Fin 3) :=
  ofParent (m := 3) (by decide) ![3, 3, 3, 3] (by decide) (by decide) (by decide) (by decide)

/-- The tree with five leaves in a row: `01` at `5`, `2` at `6`, `34` at `7`. -/
def caterpillar5 : PhyloTree (Fin 5) :=
  ofParent (m := 7) (by decide) ![5, 5, 6, 7, 7, 6, 7, 7] (by decide) (by decide) (by decide) (by decide)

instance {V W : Type} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (r : W) (a b : V) : DecidableRel (graftGraph G H r a b).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ≠ s(a, b)))
  | .inl u, .inr w => inferInstanceAs (Decidable (w = r ∧ (u = a ∨ u = b)))
  | .inr w, .inl u => inferInstanceAs (Decidable (w = r ∧ (u = a ∨ u = b)))
  | .inr w, .inr w' => inferInstanceAs (Decidable (H.Adj w w'))

/-- How the vertices of the quartet trees correspond to those of the construction: `4` is the inner vertex of `tripod`,
`5` is the root of the subtree. -/
def quartetEquiv : Fin 6 ≃ Fin 4 ⊕ Fin 2 where
  toFun := ![.inl 0, .inl 1, .inl 2, .inr 1, .inl 3, .inr 0]
  invFun := Sum.elim ![0, 1, 2, 4] ![5, 3]
  left_inv := by decide
  right_inv := by decide

/-- The leaf `3` is moved from the edge at `2` to the edge at `1`. -/
theorem quartetA_isRegraft_quartetB : quartetA.IsRegraft quartetB := by
  have h2 : tripod.graph.Adj (2 : Fin 4) (3 : Fin 4) :=
    show (parentGraph ![3, 3, 3, 3]).Adj (2 : Fin 4) 3 by decide
  have h1 : tripod.graph.Adj (1 : Fin 4) (3 : Fin 4) :=
    show (parentGraph ![3, 3, 3, 3]).Adj (1 : Fin 4) 3 by decide
  have hA : ∀ u v : Fin 6, (graftGraph (parentGraph ![3, 3, 3, 3]) (parentGraph ![1, 1]) (0 : Fin 2) (2 : Fin 4) 3).Adj
      (quartetEquiv u) (quartetEquiv v) ↔ (parentGraph ![4, 4, 5, 5, 5, 5]).Adj u v := by decide
  have hB : ∀ u v : Fin 6, (graftGraph (parentGraph ![3, 3, 3, 3]) (parentGraph ![1, 1]) (0 : Fin 2) (1 : Fin 4) 3).Adj
      (quartetEquiv u) (quartetEquiv v) ↔ (parentGraph ![4, 5, 4, 5, 5, 5]).Adj u v := by decide
  exact ⟨Fin 3, Fin 1, inferInstance, finSumFinEquiv, tripod, oneLeaf, _, _, _, _, h2, h1,
    ⟨⟨quartetEquiv, fun {u v} => hA u v⟩, fun x => by fin_cases x <;> rfl⟩,
    ⟨⟨quartetEquiv, fun {u v} => hB u v⟩, fun x => by fin_cases x <;> rfl⟩⟩

/-- **The hypotheses of the theorem can be met** with six leaves and `k = 1`. -/
theorem exists_regraft_six : ∃ T S : PhyloTree (Fin 5 ⊕ Fin 1), T.IsRegraft S ∧ ¬ T.Same S ∧
    3 * 1 + 3 ≤ Fintype.card (Fin 5 ⊕ Fin 1) ∧ T.totalScore (T.alignment 1) < S.totalScore (T.alignment 1) := by
  have h1 : caterpillar5.graph.Adj (0 : Fin 8) (5 : Fin 8) :=
    show (parentGraph ![5, 5, 6, 7, 7, 6, 7, 7]).Adj (0 : Fin 8) 5 by decide
  have h2 : caterpillar5.graph.Adj (3 : Fin 8) (7 : Fin 8) :=
    show (parentGraph ![5, 5, 6, 7, 7, 6, 7, 7]).Adj (3 : Fin 8) 7 by decide
  have hn : 3 * 1 + 3 ≤ Fintype.card (Fin 5 ⊕ Fin 1) := by decide
  have hlt := totalScore_lt_of_graft (Equiv.refl (Fin 5 ⊕ Fin 1)) (P := oneLeaf) h1 h2 (Same.refl _) (Same.refl _)
    (show s((0 : Fin 8), (5 : Fin 8)) ≠ s((3 : Fin 8), (7 : Fin 8)) by decide) le_rfl hn
  refine ⟨_, _, ⟨Fin 5, Fin 1, inferInstance, Equiv.refl _, caterpillar5, oneLeaf, _, _, _, _, h1, h2, Same.refl _,
    Same.refl _⟩, fun h => hlt.ne ?_, hn, hlt⟩
  exact Finset.sum_congr rfl fun f _ => h.score_eq f

end Parsimony.Examples
