module

public import Parsimony.OneChange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.FinCases

/-!
# Concrete trees

The definitions are not empty and give the expected numbers.

* `quartetA` and `quartetB` are the trees `01|23` and `02|13`. They are different. The character that
  separates `{0, 1}` from `{2, 3}` has score 1 on the first and score 2 on the second.
* `caterpillar` has six leaves. Together with `k = 1` it satisfies the hypotheses of the conjecture.
-/

@[expose] public section

namespace Parsimony.Examples

open PhyloTree

/-- The graph in which every vertex `v` is joined to `q v`. -/
def parentGraph {m : ℕ} (q : Fin m → Fin m) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ (q u = v ∨ q v = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {m : ℕ} (q : Fin m → Fin m) : DecidableRel (parentGraph q).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (q u = v ∨ q v = u)))

theorem parentGraph_isTree {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (hq : ∀ v, v ≠ Fin.last m → v < q v)
    (hE : (parentGraph q).edgeFinset.card = m) : (parentGraph q).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have key : ∀ v, (parentGraph q).Reachable v (Fin.last m) := fun v => by
      induction v using WellFoundedGT.induction with
      | ind v ih =>
        by_cases hv : v = Fin.last m
        · rw [hv]
        · have h1 : (parentGraph q).Adj v (q v) := ⟨(hq v hv).ne, .inl rfl⟩
          exact h1.reachable.trans (ih _ (hq v hv))
    exact { preconnected := fun u v => (key u).trans (key v).symm, nonempty := ⟨0⟩ }
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hE, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- A tree from a table: the leaves are the vertices `0, …, n - 1`, and `q` lists for every vertex the
neighbour with the larger number. All conditions can be checked by computation. -/
def ofParent {n m : ℕ} (hn : n ≤ m + 1) (q : Fin (m + 1) → Fin (m + 1))
    (hq : ∀ v, v ≠ Fin.last m → v < q v) (hE : (parentGraph q).edgeFinset.card = m)
    (hleaf : ∀ v, (∃ x : Fin n, Fin.castLE hn x = v) ↔ (parentGraph q).degree v ≤ 1)
    (hinner : ∀ v, (¬ ∃ x : Fin n, Fin.castLE hn x = v) → (parentGraph q).degree v = 3) :
    PhyloTree (Fin n) :=
  have hd : ∀ v, ((parentGraph q).neighborSet v).ncard = (parentGraph q).degree v := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  { V := Fin (m + 1)
    finite := inferInstance
    graph := parentGraph q
    isTree := parentGraph_isTree q hq hE
    leaf := Fin.castLE hn
    leaf_injective := Fin.castLE_injective hn
    mem_range_leaf_iff := fun v => by rw [hd]; exact hleaf v
    binary := fun v hv => by rw [hd]; exact hinner v hv }

/-- The tree `01|23`: leaves `0, 1` at the inner vertex `4`, leaves `2, 3` at `5`. -/
def quartetA : PhyloTree (Fin 4) :=
  ofParent (m := 5) (by decide) ![4, 4, 5, 5, 5, 5] (by decide) (by decide) (by decide) (by decide)

/-- The tree `02|13`. -/
def quartetB : PhyloTree (Fin 4) :=
  ofParent (m := 5) (by decide) ![4, 5, 4, 5, 5, 5] (by decide) (by decide) (by decide) (by decide)

/-- The tree with six leaves in a row: `01` at `6`, `2` at `7`, `3` at `8`, `45` at `9`. -/
def caterpillar : PhyloTree (Fin 6) :=
  ofParent (m := 9) (by decide) ![6, 6, 7, 8, 9, 9, 7, 8, 9, 9] (by decide) (by decide) (by decide)
    (by decide)

theorem quartetA_isCherry : quartetA.IsCherry 0 1 (4 : Fin 6) where
  ne := by decide
  left := show (parentGraph ![4, 4, 5, 5, 5, 5]).Adj (4 : Fin 6) 0 by decide
  right := show (parentGraph ![4, 4, 5, 5, 5, 5]).Adj (4 : Fin 6) 1 by decide
  inner := show ¬ ∃ x : Fin 4, Fin.castLE (by decide) x = (4 : Fin 6) by decide

theorem quartetB_not_isCherry (p : quartetB.V) : ¬ quartetB.IsCherry 0 1 p := fun h => by
  have key : ∀ p : Fin 6, (parentGraph ![4, 5, 4, 5, 5, 5]).Adj p 0 →
      ¬ (parentGraph ![4, 5, 4, 5, 5, 5]).Adj p 1 := by decide
  exact key p h.left h.right

/-- The character `aabb`. -/
def aabb : Character (Fin 4) := ![true, true, false, false]

theorem aabb_eq_pair : aabb = pair 0 1 := by
  funext z; fin_cases z <;> simp [aabb, pair]

theorem score_quartetA : quartetA.score aabb = 1 := by
  apply le_antisymm
  · rw [← score_contract quartetA_isCherry (by decide)]
    refine score_single_le ⟨0, by decide⟩ ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab hbb
    simp only [ne_eq, Subtype.mk.injEq] at hab hbb
    revert a b
    decide
  · rw [Nat.one_le_iff_ne_zero, Ne, score_eq_zero_iff]
    decide

theorem score_quartetB : quartetB.score aabb = 2 := by
  apply le_antisymm
  · let g : quartetB.V → Bool := (![true, true, false, false, false, false] : Fin 6 → Bool)
    refine (score_le (g := g) (show ∀ x : Fin 4, _ from by decide)).trans ?_
    have hsub : quartetB.changeSet g ⊆ {s((0 : Fin 6), 4), s((1 : Fin 6), 5)} := by
      rintro _ ⟨u, v, rfl, huv, hne⟩
      have key : ∀ u v : Fin 6, (parentGraph ![4, 5, 4, 5, 5, 5]).Adj u v →
          (![true, true, false, false, false, false] : Fin 6 → Bool) u ≠
            (![true, true, false, false, false, false] : Fin 6 → Bool) v →
          s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) := by decide
      exact key u v huv hne
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
    exact Nat.succ_le_succ (Set.ncard_singleton _).le
  · by_contra hlt
    obtain ⟨p, hp⟩ := exists_isCherry_of_score_pair 1 quartetB (by simp) (x := 0) (y := 1) (by decide)
      (by rw [← aabb_eq_pair]; omega)
    exact quartetB_not_isCherry p hp

/-- The two quartet trees are different, so "every other tree" is not an empty condition. -/
theorem quartetA_not_same_quartetB : ¬ quartetA.Same quartetB := by
  rintro ⟨φ, hφ⟩
  have h := quartetA_isCherry
  refine quartetB_not_isCherry (φ (4 : Fin 6))
    (⟨h.ne, ?_, ?_, ?_⟩ : quartetB.IsCherry 0 1 (φ (4 : Fin 6)))
  · rw [← hφ]; exact φ.map_adj_iff.2 h.left
  · rw [← hφ]; exact φ.map_adj_iff.2 h.right
  · rintro ⟨x, hx⟩
    rw [← hφ] at hx
    exact h.inner ⟨x, φ.injective hx⟩

/-- **The hypotheses of the conjecture can be met**: six leaves and `k = 1`. The conclusion holds there. -/
theorem caterpillar_isUniqueMPTree :
    1 ≤ 1 ∧ ((1 : ℕ) : ℚ) ≤ ((Fintype.card (Fin 6) : ℚ) - 3) / 3 ∧
      caterpillar.IsUniqueMPTree (caterpillar.alignment 1) := by
  have h : ((1 : ℕ) : ℚ) ≤ ((Fintype.card (Fin 6) : ℚ) - 3) / 3 := by
    rw [le_div_three_iff]; decide
  exact ⟨le_rfl, h, conjectureFor_one (Fin 6) caterpillar h⟩

/-- For `k = 0` the conclusion fails, so the condition `1 ≤ k` cannot be dropped. -/
theorem quartetA_not_isUniqueMPTree_zero : ¬ quartetA.IsUniqueMPTree (quartetA.alignment 0) := fun h => by
  have := h quartetB quartetA_not_same_quartetB
  rw [totalScore_alignment_zero, totalScore_alignment_zero] at this
  exact lt_irrefl _ this

end Parsimony.Examples
