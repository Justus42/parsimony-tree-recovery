module

public import Parsimony.SmallBlocks
public import Parsimony.Examples

/-!
# Common subtrees: single leaves, common cherries, and an example

* Every leaf is a common rooted subtree (`commonSubtree_singleton`), and so is every common cherry (`commonSubtree_pair`).
* `nineA_lt_nineB`: two concrete trees with 9 leaves that are composed of six common subtrees, three of them with two leaves.
  They meet the hypotheses of `totalScore_lt_of_composedOf_six` for `k = 2`, at the boundary `n = 3 k + 3`.
-/

@[expose] public section

namespace Parsimony

namespace PhyloTree

variable {X : Type*} {T S : PhyloTree X}

theorem side_leaf {x : X} {q : T.V} (h : T.graph.Adj q (T.leaf x)) : T.side (T.leaf x) q = {T.leaf x} := by
  refine Set.Subset.antisymm (fun w hw => ?_) (by rintro _ rfl; exact self_mem_side)
  refine side_subset (P := (· = T.leaf x)) rfl (fun a b hab hne ha => absurd ?_ hne) w hw
  subst ha
  rw [eq_of_adj_leaf hab.symm h]

/-- A single leaf is a common rooted subtree of any two trees. -/
theorem commonSubtree_singleton [Nontrivial X] (T S : PhyloTree X) (x : X) : T.CommonSubtree S {x} := by
  obtain ⟨q, hq⟩ := T.exists_adj_leaf x
  obtain ⟨q', hq'⟩ := S.exists_adj_leaf x
  refine ⟨_, q, _, q', hq.symm, hq'.symm, ?_, ?_, fun _ => S.leaf x, ?_, ?_, rfl, ?_⟩
  · simp [side_leaf hq, T.leaf_injective.eq_iff]
  · simp [side_leaf hq', S.leaf_injective.eq_iff]
  · rw [side_leaf hq, side_leaf hq']; exact Set.bijOn_singleton.2 rfl
  · rw [side_leaf hq]; rintro _ rfl _ rfl; simp
  · rintro _ rfl; rfl

/-- A cherry is cut off by the third edge at its inner vertex. -/
theorem IsCherry.exists_side {x y : X} {p : T.V} (h : T.IsCherry x y p) :
    ∃ q, T.graph.Adj p q ∧ T.side p q = {p, T.leaf x, T.leaf y} := by
  obtain ⟨q, hq⟩ := h.exists_third
  have hq' : T.graph.Adj p q ∧ ¬ (q = T.leaf x ∨ q = T.leaf y) := by
    simpa [Set.mem_sdiff] using hq.ge rfl
  refine ⟨q, hq'.1, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · refine side_subset (P := (· ∈ ({p, T.leaf x, T.leaf y} : Set T.V))) (.inl rfl) (fun a b hab hne ha => ?_) w hw
    rcases ha with rfl | rfl | rfl
    · by_contra hb
      exact hne (by rw [show b = q from hq.le ⟨hab, fun e => hb (.inr e)⟩])
    · exact .inl (eq_of_adj_leaf hab.symm h.left)
    · exact .inl (eq_of_adj_leaf hab.symm h.right)
  · rintro _ (rfl | rfl | rfl)
    · exact self_mem_side
    · exact mem_side_of_adj self_mem_side h.left (by
        rw [Ne, Sym2.congr_right]; exact fun e => hq'.2 (.inl e.symm))
    · exact mem_side_of_adj self_mem_side h.right (by
        rw [Ne, Sym2.congr_right]; exact fun e => hq'.2 (.inr e.symm))

/-- A common cherry is a common rooted subtree. -/
theorem commonSubtree_pair {x y : X} {p : T.V} {p' : S.V} (h : T.IsCherry x y p) (h' : S.IsCherry x y p') :
    T.CommonSubtree S {x, y} := by
  classical
  obtain ⟨q, hq, hs⟩ := h.exists_side
  obtain ⟨q', hq', hs'⟩ := h'.exists_side
  have n1 := h.leaf_ne x
  have n2 := h.leaf_ne y
  have n3 := h.leaf_ne_leaf
  have m1 := h'.leaf_ne x
  have m2 := h'.leaf_ne y
  have m3 := h'.leaf_ne_leaf
  have a1 : ¬ T.graph.Adj (T.leaf x) (T.leaf y) := fun e => n1 (eq_of_adj_leaf h.right e)
  have a2 : ¬ S.graph.Adj (S.leaf x) (S.leaf y) := fun e => m1 (eq_of_adj_leaf h'.right e)
  let φ : T.V → S.V := fun v => if v = p then p' else if v = T.leaf x then S.leaf x else S.leaf y
  have e0 : φ p = p' := by simp [φ]
  have e1 : φ (T.leaf x) = S.leaf x := by simp [φ, n1.symm]
  have e2 : φ (T.leaf y) = S.leaf y := by simp [φ, n2.symm, n3.symm]
  refine ⟨p, q, p', q', hq, hq', ?_, ?_, φ, ?_, ?_, e0, ?_⟩
  · intro z; simp [hs, T.leaf_injective.eq_iff, (h.leaf_ne z).symm]
  · intro z; simp [hs', S.leaf_injective.eq_iff, (h'.leaf_ne z).symm]
  · rw [hs, hs']
    refine ⟨?_, ?_, ?_⟩
    · rintro _ (rfl | rfl | rfl) <;> simp [e0, e1, e2]
    · rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) e <;> simp_all
    · rintro _ (rfl | rfl | rfl)
      exacts [⟨p, by simp, e0⟩, ⟨T.leaf x, by simp, e1⟩, ⟨T.leaf y, by simp, e2⟩]
  · rw [hs]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;>
      simp [e0, e1, e2, h.left, h.right, h'.left, h'.right, h.left.symm, h.right.symm, h'.left.symm, h'.right.symm, a1, a2,
        mt SimpleGraph.Adj.symm a1, mt SimpleGraph.Adj.symm a2]
  · rintro _ (rfl | rfl)
    exacts [e1, e2]

end PhyloTree

namespace Examples

open PhyloTree

/-- Nine leaves: `01`, `23`, `45`, `6`, `7`, `8` in a row, where `01` stands for a cherry with the leaves 0 and 1. -/
def nineA : PhyloTree (Fin 9) :=
  ofParent (m := 15) (by decide) ![9, 9, 10, 10, 11, 11, 14, 15, 15, 12, 12, 13, 13, 14, 15, 15] (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same six subtrees in the order `01`, `6`, `23`, `7`, `45`, `8`. -/
def nineB : PhyloTree (Fin 9) :=
  ofParent (m := 15) (by decide) ![9, 9, 10, 10, 11, 11, 12, 14, 15, 12, 13, 15, 13, 14, 15, 15] (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem nineA_not_same_nineB : ¬ nineA.Same nineB := by
  rintro ⟨φ, hφ⟩
  have h0 : nineA.graph.Adj (15 : Fin 16) (nineA.leaf 7) :=
    show (parentGraph ![9, 9, 10, 10, 11, 11, 14, 15, 15, 12, 12, 13, 13, 14, 15, 15]).Adj (15 : Fin 16) 7 by decide
  have h1 : nineA.graph.Adj (15 : Fin 16) (nineA.leaf 8) :=
    show (parentGraph ![9, 9, 10, 10, 11, 11, 14, 15, 15, 12, 12, 13, 13, 14, 15, 15]).Adj (15 : Fin 16) 8 by decide
  have h0' := φ.map_adj_iff.2 h0
  have h1' := φ.map_adj_iff.2 h1
  rw [hφ] at h0' h1'
  have key : ∀ p : Fin 16, (parentGraph ![9, 9, 10, 10, 11, 11, 12, 14, 15, 12, 13, 15, 13, 14, 15, 15]).Adj p 7 →
      ¬ (parentGraph ![9, 9, 10, 10, 11, 11, 12, 14, 15, 12, 13, 15, 13, 14, 15, 15]).Adj p 8 := by decide
  exact key _ h0' h1'

theorem nine_isCherry (i : Fin 3) : ∃ (x y : Fin 9) (p p' : Fin 16), x.val = 2 * i.val ∧ y.val = 2 * i.val + 1 ∧
    nineA.IsCherry x y p ∧ nineB.IsCherry x y p' := by
  have key : ∀ i : Fin 3, let x : Fin 9 := ⟨2 * i.val, by omega⟩; let y : Fin 9 := ⟨2 * i.val + 1, by omega⟩
      let p : Fin 16 := ⟨9 + i.val, by omega⟩
      x ≠ y ∧ (¬ ∃ z : Fin 9, Fin.castLE (by decide) z = p) ∧
      (parentGraph ![9, 9, 10, 10, 11, 11, 14, 15, 15, 12, 12, 13, 13, 14, 15, 15]).Adj p (Fin.castLE (by decide) x) ∧
      (parentGraph ![9, 9, 10, 10, 11, 11, 14, 15, 15, 12, 12, 13, 13, 14, 15, 15]).Adj p (Fin.castLE (by decide) y) ∧
      (parentGraph ![9, 9, 10, 10, 11, 11, 12, 14, 15, 12, 13, 15, 13, 14, 15, 15]).Adj p (Fin.castLE (by decide) x) ∧
      (parentGraph ![9, 9, 10, 10, 11, 11, 12, 14, 15, 12, 13, 15, 13, 14, 15, 15]).Adj p (Fin.castLE (by decide) y) := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key i
  exact ⟨_, _, _, _, rfl, rfl, ⟨h1, h3, h4, h2⟩, ⟨h1, h5, h6, h2⟩⟩

/-- The two trees are composed of six common rooted subtrees. -/
theorem nineA_composedOf : nineA.ComposedOf nineB 6 := by
  refine ⟨![0, 0, 1, 1, 2, 2, 3, 4, 5], fun x => ?_⟩
  by_cases hx : x.val < 6
  · obtain ⟨a, b, p, p', ha, hb, h, h'⟩ := nine_isCherry ⟨x.val / 2, by omega⟩
    convert commonSubtree_pair h h' using 1
    ext y
    have key : ∀ x y a b : Fin 9, x.val < 6 → a.val = 2 * (x.val / 2) → b.val = 2 * (x.val / 2) + 1 →
        ((![0, 0, 1, 1, 2, 2, 3, 4, 5] : Fin 9 → Fin 6) y = ![0, 0, 1, 1, 2, 2, 3, 4, 5] x ↔ y = a ∨ y = b) := by
      decide +kernel
    exact key x y a b hx ha hb
  · convert commonSubtree_singleton nineA nineB x using 1
    ext y
    have key : ∀ x y : Fin 9, ¬ x.val < 6 →
        ((![0, 0, 1, 1, 2, 2, 3, 4, 5] : Fin 9 → Fin 6) y = ![0, 0, 1, 1, 2, 2, 3, 4, 5] x ↔ y = x) := by
      decide +kernel
    exact key x y hx

/-- The hypotheses of the theorem can be met at the boundary: `n = 9`, `k = 2`. -/
theorem nineA_lt_nineB : nineA.totalScore (nineA.alignment 2) < nineB.totalScore (nineA.alignment 2) :=
  totalScore_lt_of_composedOf_six (by norm_num) (by simp) nineA_not_same_nineB nineA_composedOf

end Examples

end Parsimony
