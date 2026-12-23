import Lean
import Parsimony.RegraftExamples

/-!
Reviewer's file for pull request 80. Not part of the build; run from `lean/` with
`lake env lean ../pruefungen/pr-080.lean`.

1. Moving one subtree written down as an operation on the edges of `T`, without `graft` and `IsRegraft`.
2. `isRegraft_iff_isSPR`: the definition of the pull request says the same, in both directions.
3. The theorem for the operation, and that every such operation gives a tree.
4. Statement and axioms (own walk through the proof terms, not the stored record).
-/

open Parsimony Parsimony.PhyloTree SimpleGraph

namespace Pr080

universe w

/-! ### 1. The operation -/

section plain
variable {V : Type} (G : SimpleGraph V) (c u v : V)

/-- `G` without the edges `c u` and `c v`. If `c` has the neighbours `r, u, v`, then `c` keeps only the edge to `r`. -/
def cut : SimpleGraph V := G.deleteEdges {s(c, u), s(c, v)}

/-- The vertices of the rest: those that are separated from `c`, so from the subtree behind `c r`. -/
def Rest (a : V) : Prop := ¬ (cut G c u v).Reachable c a

/-- The edges of the rest after the vertex `c` was smoothed out, so with the edge `u v`. -/
def RestAdj (a b : V) : Prop := Rest G c u v a ∧ Rest G c u v b ∧ (G.Adj a b ∨ s(a, b) = s(u, v))

/-- The edges after the move: `c` is taken out between `u` and `v` and put in between `x` and `y`. -/
def Moved (x y a b : V) : Prop :=
  (((cut G c u v).Adj a b ∨ s(a, b) = s(u, v)) ∧ s(a, b) ≠ s(x, y)) ∨ s(a, b) = s(c, x) ∨ s(a, b) = s(c, y)

end plain

/-- `S` arises from `T` like this: cut the edge `c r`, smooth out `c`, choose any edge `x y` of the rest, subdivide it and
join the new vertex (again called `c`) to `r`. -/
def IsSPR {X : Type w} (T S : PhyloTree X) : Prop :=
  ∃ c r u v x y : T.V, r ≠ u ∧ r ≠ v ∧ u ≠ v ∧ T.graph.neighborSet c = {r, u, v} ∧ RestAdj T.graph c u v x y ∧
    ∃ φ : S.V ≃ T.V, (∀ l, φ (S.leaf l) = T.leaf l) ∧ ∀ a b, S.graph.Adj a b ↔ Moved T.graph c u v x y (φ a) (φ b)

/-! ### 2a. Every such operation is an `IsRegraft` -/

section forward
set_option linter.unusedSectionVars false
variable {V : Type} {G : SimpleGraph V} {c r u v : V}

theorem cut_adj {a b : V} : (cut G c u v).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(c, u) ∧ s(a, b) ≠ s(c, v) := by
  simp [cut, deleteEdges_adj]

theorem not_rest_c : ¬ Rest G c u v c := fun h => h (.refl _)

theorem not_rest_adj {a b : V} (h : (cut G c u v).Adj a b) : ¬ Rest G c u v a → ¬ Rest G c u v b := fun ha hb =>
  hb ((not_not.1 ha).trans h.reachable)

variable (hG : G.IsTree) (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v) (hc : G.neighborSet c = {r, u, v})
include hG hc

theorem adj_u : G.Adj c u := by
  have : u ∈ G.neighborSet c := by rw [hc]; simp
  exact this

theorem adj_v : G.Adj c v := by
  have : v ∈ G.neighborSet c := by rw [hc]; simp
  exact this

omit hc in
theorem rest_of_adj {z : V} (hz : G.Adj c z) (hle : cut G c u v ≤ G.deleteEdges {s(c, z)}) : Rest G c u v z := fun h =>
  isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hG.isAcyclic (show s(c, z) ∈ G.edgeSet from hz)) (h.mono hle)

theorem rest_u : Rest G c u v u :=
  rest_of_adj hG (adj_u hG hc) (deleteEdges_anti (by simp))

theorem rest_v : Rest G c u v v :=
  rest_of_adj hG (adj_v hG hc) (deleteEdges_anti (by simp))

/-- Between the rest and the subtree there are only the edges `c u` and `c v`. -/
theorem cross {a b : V} (h : G.Adj a b) (ha : Rest G c u v a) (hb : ¬ Rest G c u v b) : b = c ∧ (a = u ∨ a = v) := by
  have h1 : ¬ (cut G c u v).Adj b a := fun h' => not_rest_adj h' hb ha
  have hac : a ≠ c := by rintro rfl; exact not_rest_c ha
  rw [cut_adj] at h1
  have := h.symm
  simp only [Sym2.eq_iff, ne_eq] at h1
  tauto

/-- The subtree with its root `c`. -/
def GP (G : SimpleGraph V) (c u v : V) : SimpleGraph {a // ¬ Rest G c u v a} := (cut G c u v).comap Subtype.val

/-- The rest. -/
def GR (G : SimpleGraph V) (c u v : V) : SimpleGraph {a // Rest G c u v a} :=
  G.comap Subtype.val ⊔ SimpleGraph.fromRel fun a b => s(a.1, b.1) = s(u, v)

omit hG hc in
include huv in
theorem GR_adj {a b : {a // Rest G c u v a}} : (GR G c u v).Adj a b ↔ G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(u, v) := by
  simp only [GR, sup_adj, comap_adj, fromRel_adj]
  refine or_congr_right ⟨fun h => h.2.elim id fun h => Sym2.eq_swap.trans h, fun h => ⟨?_, .inl h⟩⟩
  rintro rfl
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact huv (by simp_all)

omit hc in
theorem GP_isTree : (GP G c u v).IsTree := by
  have h0 : ∀ a b (p : (cut G c u v).Walk a b) (ha : ¬ Rest G c u v a) (hb : ¬ Rest G c u v b),
      (GP G c u v).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro _ _; exact .refl _
    | cons h _ ih =>
      intro ha hb
      have := not_rest_adj h ha
      exact (Adj.reachable (show (GP G c u v).Adj ⟨_, ha⟩ ⟨_, this⟩ from h)).trans (ih this hb)
  refine ⟨{ preconnected := fun a b => ?_, nonempty := ⟨⟨c, not_rest_c⟩⟩ }, ?_⟩
  · obtain ⟨p⟩ := (not_not.1 a.2).symm.trans (not_not.1 b.2)
    exact h0 _ _ p a.2 b.2
  · exact (hG.isAcyclic.anti (deleteEdges_le _)).comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective

include huv in
theorem GR_isTree : (GR G c u v).IsTree := by
  have hu := rest_u hG hc
  have hv := rest_v hG hc
  have hU : (GR G c u v).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := Adj.reachable ((GR_adj huv).2 (.inr Sym2.eq_swap))
  constructor
  · have h0 : ∀ a b (p : G.Walk a b), b = u → ∀ ha : Rest G c u v a, (GR G c u v).Reachable ⟨a, ha⟩ ⟨u, hu⟩ := by
      intro a b p
      induction p with
      | nil => rintro rfl _; exact .refl _
      | @cons a a' _ h _ ih =>
        intro hb ha
        by_cases h' : Rest G c u v a'
        · exact (Adj.reachable ((GR_adj huv).2 (.inl h) : (GR G c u v).Adj ⟨a, ha⟩ ⟨a', h'⟩)).trans (ih hb h')
        · obtain ⟨-, rfl | rfl⟩ := cross hG hc h ha h'
          · exact .refl _
          · exact hU
    have h1 : ∀ a, (GR G c u v).Reachable a ⟨u, hu⟩ := fun a => by
      obtain ⟨p⟩ := hG.connected.preconnected a.1 u
      exact h0 _ _ p rfl a.2
    exact { preconnected := fun a b => (h1 a).trans (h1 b).symm, nonempty := ⟨⟨u, hu⟩⟩ }
  · have he : GR G c u v = G.comap Subtype.val ⊔ edge ⟨u, hu⟩ ⟨v, hv⟩ := by
      ext a b
      rw [GR_adj huv, sup_adj, comap_adj, edge_adj]
      refine or_congr_right ?_
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨.inl ⟨Subtype.ext h1, Subtype.ext h2⟩, fun h => huv (h1.symm.trans ((congrArg Subtype.val h).trans h2))⟩
        · exact ⟨.inr ⟨Subtype.ext h1, Subtype.ext h2⟩, fun h => huv (h2.symm.trans ((congrArg Subtype.val h).symm.trans h1))⟩
      · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> simp
    rw [he]
    refine IsAcyclic.sup_edge_of_not_reachable (fun hr => ?_) (hG.isAcyclic.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective)
    -- otherwise `u` and `c` are connected over `v` without the edge `c u`
    have hr' : (G.deleteEdges {s(c, u)}).Reachable u v := hr.map
      (⟨Subtype.val, fun {a b} h => deleteEdges_adj.2 ⟨h, fun h' => by
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h') with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact not_rest_c (h1 ▸ a.2)
        · exact not_rest_c (h1 ▸ b.2)⟩⟩ : G.comap (Subtype.val : {a // Rest G c u v a} → V) →g G.deleteEdges {s(c, u)})
    have hcv : (G.deleteEdges {s(c, u)}).Adj c v := deleteEdges_adj.2 ⟨adj_v hG hc, fun h' => by
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h') with ⟨-, h1⟩ | ⟨h1, h2⟩
      · exact huv h1.symm
      · exact huv (h1.symm.trans h2.symm)⟩
    exact isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hG.isAcyclic (show s(c, u) ∈ G.edgeSet from adj_u hG hc))
      (hcv.reachable.trans hr'.symm)

open Classical in
/-- The vertices are those of the rest and those of the subtree. -/
noncomputable def split (G : SimpleGraph V) (c u v : V) : {a // Rest G c u v a} ⊕ {a // ¬ Rest G c u v a} ≃ V :=
  Equiv.sumCompl _

include huv in
/-- Grafting onto `x y` gives exactly the edges after the move. -/
theorem graft_adj {x y : {a // Rest G c u v a}} (p q) :
    (graftGraph (GR G c u v) (GP G c u v) ⟨c, not_rest_c⟩ x y).Adj p q ↔
      Moved G c u v x y (split G c u v p) (split G c u v q) := by
  have hu := rest_u hG hc
  have hv := rest_v hG hc
  have ne : ∀ {a b : V}, Rest G c u v a → ¬ Rest G c u v b → a ≠ b := fun ha hb h => hb (h ▸ ha)
  have hc0 : ¬ Rest G c u v c := not_rest_c
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have key : ∀ {a b : V}, Rest G c u v a → ¬ Rest G c u v b → (Moved G c u v x y a b ↔ b = c ∧ (a = x ∨ a = y)) := by
    intro a b ha hb
    have h1 : ¬ (cut G c u v).Adj a b := fun h => not_rest_adj h.symm hb ha
    have := ne ha hc0
    have := ne hu hb
    have := ne hv hb
    simp only [Moved, h1, Sym2.eq_iff]
    grind
  have symm : ∀ {a b : V}, Moved G c u v x y a b ↔ Moved G c u v x y b a := fun {a b} => by
    simp only [Moved, Sym2.eq_swap (a := a), (cut G c u v).adj_comm a]
  rcases p with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases q with ⟨b, hb⟩ | ⟨b, hb⟩
  · change ((GR G c u v).Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧ s((⟨a, ha⟩ : {a // Rest G c u v a}), ⟨b, hb⟩) ≠ s(⟨x, hx⟩, ⟨y, hy⟩)) ↔
      Moved G c u v x y a b
    have h1 := ne ha hc0
    have h2 := ne hb hc0
    have h3 : ∀ z, s(a, b) ≠ s(c, z) := fun z h => by
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
      exacts [h1 h, h2 h]
    have h4 : s((⟨a, ha⟩ : {a // Rest G c u v a}), ⟨b, hb⟩) = s(⟨x, hx⟩, ⟨y, hy⟩) ↔ s(a, b) = s(x, y) := by
      simp
    rw [GR_adj huv, ne_eq, h4]
    simp only [Moved, cut_adj, ne_eq, h3, not_false_eq_true, and_true, or_false]
  · change (_ = _ ∧ (_ ∨ _)) ↔ Moved G c u v x y a b
    rw [key ha hb]; simp
  · change (_ = _ ∧ (_ ∨ _)) ↔ Moved G c u v x y a b
    rw [symm, key hb ha]; simp
  · change (cut G c u v).Adj a b ↔ Moved G c u v x y a b
    have h : ∀ {d e}, Rest G c u v e → s(a, b) ≠ s(d, e) := fun he h => by
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
      exacts [ne he hb h.symm, ne he ha h.symm]
    simp only [Moved, h hv, h hx, h hy, ne_eq, not_false_eq_true, and_true, or_false]

include hru hrv in
/-- Putting `c` back where it was changes nothing. -/
theorem moved_self (a b : V) : Moved G c u v u v a b ↔ G.Adj a b := by
  have h1 := adj_u hG hc
  have h2 := adj_v hG hc
  have huv' : ¬ G.Adj u v := fun h => by
    have hu := rest_u hG hc
    exact isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hG.isAcyclic (show s(c, u) ∈ G.edgeSet from h1))
      (Reachable.trans (v := v) (Adj.reachable (deleteEdges_adj.2 ⟨h2, by simp [h.ne', h2.ne']⟩))
        (Adj.reachable (deleteEdges_adj.2 ⟨h.symm, by simp [h.ne', h2.ne']⟩)))
  have h3 : ∀ {a b}, s(a, b) = s(u, v) → ¬ G.Adj a b := fun {a b} h h' => by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [huv' h', huv' h'.symm]
  have h4 : ∀ {a b z}, G.Adj c z → s(a, b) = s(c, z) → G.Adj a b := fun {a b z} hz h => by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hz, hz.symm]
  simp only [Moved, cut_adj]
  have := @h3 a b
  have := @h4 a b u h1
  have := @h4 a b v h2
  tauto

end forward

section build
variable {X : Type w} (T : PhyloTree X) {c r u v : T.V} (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
  (hc : T.graph.neighborSet c = {r, u, v})

include hru hrv huv hc

theorem c_not_leaf : ¬ ∃ l, T.leaf l = c := fun h => by
  have := (T.mem_range_leaf_iff c).1 h
  rw [hc, Set.ncard_eq_three.2 ⟨r, u, v, hru, hrv, huv, rfl⟩] at this
  omega

/-- The graph of `T` is the graft at `u v`. -/
theorem deg_eq (p) : ((graftGraph (GR T.graph c u v) (GP T.graph c u v) ⟨c, not_rest_c⟩ ⟨u, rest_u T.isTree hc⟩
    ⟨v, rest_v T.isTree hc⟩).neighborSet p).ncard = (T.graph.neighborSet (split T.graph c u v p)).ncard := by
  rw [← Set.ncard_image_of_injective _ (split T.graph c u v).injective]
  congr 1
  ext b
  obtain ⟨q, rfl⟩ := (split T.graph c u v).surjective b
  rw [(split T.graph c u v).injective.mem_set_image, mem_neighborSet, mem_neighborSet, graft_adj T.isTree huv hc,
    moved_self T.isTree hru hrv hc]

theorem deg_rest (a : {a // Rest T.graph c u v a}) :
    ((GR T.graph c u v).neighborSet a).ncard = (T.graph.neighborSet a.1).ncard := by
  rw [← ncard_graft_inl (H := GP T.graph c u v) (r := ⟨c, not_rest_c⟩) (a := ⟨u, rest_u T.isTree hc⟩)
    (b := ⟨v, rest_v T.isTree hc⟩) ((GR_adj huv).2 (.inr rfl)) a, deg_eq T hru hrv huv hc]
  rfl

theorem deg_sub (a : {a // ¬ Rest T.graph c u v a}) (h : a.1 ≠ c) :
    ((GP T.graph c u v).neighborSet a).ncard = (T.graph.neighborSet a.1).ncard := by
  rw [← ncard_graft_inr (G := GR T.graph c u v) (r := ⟨c, not_rest_c⟩) (a := ⟨u, rest_u T.isTree hc⟩)
    (b := ⟨v, rest_v T.isTree hc⟩) (fun e => h (congrArg Subtype.val e)), deg_eq T hru hrv huv hc]
  rfl

theorem deg_root : ((GP T.graph c u v).neighborSet ⟨c, not_rest_c⟩).ncard = 1 := by
  have := T.finite
  have h := ncard_graft_root (G := GR T.graph c u v) (H := GP T.graph c u v) (r := ⟨c, not_rest_c⟩)
    (a := ⟨u, rest_u T.isTree hc⟩) (b := ⟨v, rest_v T.isTree hc⟩) (fun e => huv (congrArg Subtype.val e))
  rw [deg_eq T hru hrv huv hc] at h
  change (T.graph.neighborSet c).ncard = _ at h
  rw [hc, Set.ncard_eq_three.2 ⟨r, u, v, hru, hrv, huv, rfl⟩] at h
  omega

/-- The rest as a tree. -/
def treeR : PhyloTree {l // Rest T.graph c u v (T.leaf l)} where
  V := {a // Rest T.graph c u v a}
  finite := have := T.finite; inferInstance
  graph := GR T.graph c u v
  isTree := GR_isTree T.isTree huv hc
  leaf l := ⟨T.leaf l.1, l.2⟩
  leaf_injective l l' h := Subtype.ext (T.leaf_injective (congrArg Subtype.val h))
  mem_range_leaf_iff a := by
    rw [deg_rest T hru hrv huv hc, ← T.mem_range_leaf_iff]
    exact ⟨fun ⟨l, h⟩ => ⟨l.1, congrArg Subtype.val h⟩, fun ⟨l, h⟩ => ⟨⟨l, h ▸ a.2⟩, Subtype.ext h⟩⟩
  binary a ha := by
    rw [deg_rest T hru hrv huv hc]
    exact T.binary _ fun ⟨l, h⟩ => ha ⟨⟨l, h ▸ a.2⟩, Subtype.ext h⟩

/-- The subtree as a tree, its root `c` as additional leaf. -/
def treeP : PhyloTree (Option {l // ¬ Rest T.graph c u v (T.leaf l)}) where
  V := {a // ¬ Rest T.graph c u v a}
  finite := have := T.finite; inferInstance
  graph := GP T.graph c u v
  isTree := GP_isTree T.isTree
  leaf o := o.elim ⟨c, not_rest_c⟩ fun l => ⟨T.leaf l.1, l.2⟩
  leaf_injective := by
    have h0 := c_not_leaf T hru hrv huv hc
    rintro (_ | l) (_ | l') h
    · rfl
    · exact (h0 ⟨_, (congrArg Subtype.val h).symm⟩).elim
    · exact (h0 ⟨_, congrArg Subtype.val h⟩).elim
    · exact congrArg some (Subtype.ext (T.leaf_injective (congrArg Subtype.val h)))
  mem_range_leaf_iff a := by
    by_cases h : a.1 = c
    · obtain rfl : a = ⟨c, not_rest_c⟩ := Subtype.ext h
      exact ⟨fun _ => (deg_root T hru hrv huv hc).le, fun _ => ⟨none, rfl⟩⟩
    · rw [deg_sub T hru hrv huv hc a h, ← T.mem_range_leaf_iff]
      constructor
      · rintro ⟨_ | l, h'⟩
        · exact (h (congrArg Subtype.val h').symm).elim
        · exact ⟨l.1, congrArg Subtype.val h'⟩
      · exact fun ⟨l, h'⟩ => ⟨some ⟨l, h' ▸ a.2⟩, Subtype.ext h'⟩
  binary a ha := by
    have h : a.1 ≠ c := fun h => ha ⟨none, Subtype.ext h.symm⟩
    rw [deg_sub T hru hrv huv hc a h]
    exact T.binary _ fun ⟨l, h'⟩ => ha ⟨some ⟨l, h' ▸ a.2⟩, Subtype.ext h'⟩

theorem nonempty_sub : Nonempty {l // ¬ Rest T.graph c u v (T.leaf l)} := by
  classical
  let P := treeP T hru hrv huv hc
  have := P.finite
  have := Fintype.ofFinite P.V
  have hr : (GP T.graph c u v).neighborSet ⟨c, not_rest_c⟩ ≠ ∅ := fun h => by
    have := deg_root T hru hrv huv hc
    rw [h, Set.ncard_empty] at this; omega
  obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.1 hr
  have : Nontrivial P.V := ⟨_, _, (show P.graph.Adj ⟨c, not_rest_c⟩ q from hq).ne⟩
  obtain ⟨a, b, hab, ha, hb⟩ := P.isTree.exists_ne_and_degree_eq_one
  have hl : ∀ a, P.graph.degree a = 1 → a ∈ Set.range P.leaf := fun a h => (P.mem_range_leaf_iff a).2 (by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, P.graph.card_neighborSet_eq_degree, h])
  obtain ⟨_ | l, h1⟩ := hl a ha
  · obtain ⟨_ | l, h2⟩ := hl b hb
    · exact (hab (h1.symm.trans h2)).elim
    · exact ⟨l⟩
  · exact ⟨l⟩

open Classical in
/-- **Every operation gives a tree**, and it is a graft of the pull request. -/
theorem exists_moved {x y : T.V} (hxy : RestAdj T.graph c u v x y) : ∃ S : PhyloTree X, T.IsRegraft S ∧
    ∃ φ : S.V ≃ T.V, (∀ l, φ (S.leaf l) = T.leaf l) ∧ ∀ a b, S.graph.Adj a b ↔ Moved T.graph c u v x y (φ a) (φ b) := by
  have := nonempty_sub T hru hrv huv hc
  let R := treeR T hru hrv huv hc
  let P := treeP T hru hrv huv hc
  have h1 : R.graph.Adj ⟨u, rest_u T.isTree hc⟩ ⟨v, rest_v T.isTree hc⟩ := (GR_adj huv).2 (.inr rfl)
  have h2 : R.graph.Adj ⟨x, hxy.1⟩ ⟨y, hxy.2.1⟩ := (GR_adj huv).2 hxy.2.2
  let σ := Equiv.sumCompl fun l => Rest T.graph c u v (T.leaf l)
  have hl : ∀ {a b : R.V} (h : R.graph.Adj a b) l,
      split T.graph c u v (((graft R P h).renameLeaves σ).leaf l) = T.leaf l := fun h l => by
    obtain ⟨l, rfl⟩ := σ.surjective l
    change split T.graph c u v ((graft R P h).leaf (σ.symm (σ l))) = _
    rw [Equiv.symm_apply_apply]
    rcases l with l | l <;> rfl
  refine ⟨(graft R P h2).renameLeaves σ, ⟨_, _, this, σ, R, P, _, _, _, _, h1, h2, ?_, Same.refl _⟩, split T.graph c u v,
    hl h2, fun a b => graft_adj T.isTree huv hc a b⟩
  refine ⟨⟨(split T.graph c u v).symm, fun {a b} => ?_⟩, fun l => ?_⟩
  · refine (graft_adj T.isTree huv hc _ _).trans ?_
    exact (iff_of_eq (congrArg₂ (Moved T.graph c u v u v) (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))).trans
      (moved_self T.isTree hru hrv hc a b)
  · exact (Equiv.symm_apply_eq _).2 (hl h1 l).symm

end build

theorem IsSPR.isRegraft {X : Type w} {T S : PhyloTree X} (h : IsSPR T S) : T.IsRegraft S := by
  obtain ⟨c, r, u, v, x, y, hru, hrv, huv, hc, hxy, φ, hl, ha⟩ := h
  obtain ⟨S', ⟨Y, Z, hZ, σ, R, P, a, b, a', b', hab, hab', h1, h2⟩, φ', hl', ha'⟩ := exists_moved T hru hrv huv hc hxy
  refine ⟨Y, Z, hZ, σ, R, P, a, b, a', b', hab, hab', h1, Same.trans ⟨⟨φ.trans φ'.symm, fun {p q} => ?_⟩, fun l => ?_⟩ h2⟩
  · rw [ha, ha']; simp
  · simp [hl, ← hl']

/-! ### 2b. Every `IsRegraft` is such an operation -/

/-- The operation can be read off after renaming the vertices of `T`. -/
theorem IsSPR.of_same {X : Type w} {T T' S : PhyloTree X} (ht : T.Same T') (h : IsSPR T' S) : IsSPR T S := by
  obtain ⟨ψ, hψ⟩ := ht
  obtain ⟨c, r, u, v, x, y, hru, hrv, huv, hc, hxy, φ, hl, ha⟩ := h
  obtain ⟨c, rfl⟩ := ψ.surjective c
  obtain ⟨r, rfl⟩ := ψ.surjective r
  obtain ⟨u, rfl⟩ := ψ.surjective u
  obtain ⟨v, rfl⟩ := ψ.surjective v
  obtain ⟨x, rfl⟩ := ψ.surjective x
  obtain ⟨y, rfl⟩ := ψ.surjective y
  have es : ∀ a b a' b', s(ψ a, ψ b) = s(ψ a', ψ b') ↔ s(a, b) = s(a', b') := fun a b a' b' => by simp
  have hcut : ∀ {a b}, (cut T'.graph (ψ c) (ψ u) (ψ v)).Adj (ψ a) (ψ b) ↔ (cut T.graph c u v).Adj a b := fun {a b} => by
    simp only [cut_adj, ne_eq, es, ψ.map_adj_iff]
  let κ : cut T.graph c u v ≃g cut T'.graph (ψ c) (ψ u) (ψ v) := ⟨ψ.toEquiv, hcut⟩
  have hrest : ∀ a, Rest T'.graph (ψ c) (ψ u) (ψ v) (ψ a) ↔ Rest T.graph c u v a := fun a =>
    not_congr (κ.reachable_iff (u := c) (v := a))
  refine ⟨c, r, u, v, x, y, fun h => hru (h ▸ rfl), fun h => hrv (h ▸ rfl), fun h => huv (h ▸ rfl), ?_, ?_,
    φ.trans ψ.symm.toEquiv, fun l => ?_, fun a b => ?_⟩
  · ext a
    have := Set.ext_iff.1 hc (ψ a)
    simp only [mem_neighborSet, ψ.map_adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ψ.injective.eq_iff] at this ⊢
    exact this
  · simpa only [RestAdj, hrest, es, ψ.map_adj_iff] using hxy
  · change ψ.symm (φ (S.leaf l)) = _
    rw [hl, ← hψ]; exact ψ.symm_apply_apply _
  · rw [ha]
    obtain ⟨p, hp⟩ := ψ.surjective (φ a)
    obtain ⟨q, hq⟩ := ψ.surjective (φ b)
    change _ ↔ Moved T.graph c u v x y (ψ.symm (φ a)) (ψ.symm (φ b))
    rw [← hp, ← hq, ψ.symm_apply_apply, ψ.symm_apply_apply]
    simp only [Moved, hcut, es, ne_eq]

theorem isSPR_of_isRegraft {X : Type w} {T S : PhyloTree X} (h : T.IsRegraft S) : IsSPR T S := by
  obtain ⟨Y, Z, hZ, σ, R, P, a, b, a', b', hab, hab', h1, ⟨χ, hχ⟩⟩ := h
  refine IsSPR.of_same h1 ?_
  obtain ⟨q, hq⟩ := P.exists_adj_leaf none
  have hq1 : ∀ w, P.graph.Adj (P.leaf none) w ↔ w = q := fun w =>
    ⟨fun h => eq_of_adj_leaf h.symm hq, by rintro rfl; exact hq.symm⟩
  let G := graftGraph R.graph P.graph (P.leaf none) a b
  let c : R.V ⊕ P.V := .inr (P.leaf none)
  have hcut : ∀ {p p' : R.V ⊕ P.V}, (cut G c (.inl a) (.inl b)).Adj p p' → (p.isRight ↔ p'.isRight) := by
    intro p p' h
    rw [cut_adj] at h
    obtain ⟨h, h2, h3⟩ := h
    rcases p with p | p <;> rcases p' with p' | p' <;> simp
    · obtain ⟨rfl, rfl | rfl⟩ := h
      exacts [h2 Sym2.eq_swap, h3 Sym2.eq_swap]
    · obtain ⟨rfl, rfl | rfl⟩ := h
      exacts [h2 rfl, h3 rfl]
  have hrest : ∀ d : R.V, Rest G c (.inl a) (.inl b) (.inl d) := fun d ⟨p⟩ => by
    have : ∀ {s t} (p : (cut G c (.inl a) (.inl b)).Walk s t), (s.isRight ↔ t.isRight) := fun p => by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hcut h).trans ih
    simpa [c] using this p
  have hK : ∀ {p p'}, (cut G c (.inl a) (.inl b)).Adj p p' ∨ s(p, p') = s(.inl a, .inl b) ↔
      (∃ d d', p = .inl d ∧ p' = .inl d' ∧ R.graph.Adj d d') ∨ ∃ d d', p = .inr d ∧ p' = .inr d' ∧ P.graph.Adj d d' := by
    intro p p'
    rw [cut_adj]
    rcases p with p | p <;> rcases p' with p' | p'
    · change ((R.graph.Adj p p' ∧ s(p, p') ≠ s(a, b)) ∧ _) ∨ _ ↔ _
      have : s(p, p') = s(a, b) → R.graph.Adj p p' := fun h => by
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hab, hab.symm]
      simp only [Sym2.eq_iff, c] at *
      simp
      tauto
    · change ((p' = P.leaf none ∧ (p = a ∨ p = b)) ∧ _) ∨ _ ↔ _
      simp [c]; grind
    · change ((p = P.leaf none ∧ (p' = a ∨ p' = b)) ∧ _) ∨ _ ↔ _
      simp [c]; grind
    · change (P.graph.Adj p p' ∧ _) ∨ _ ↔ _
      simp [c]
  have hN : G.neighborSet c = {.inr q, .inl a, .inl b} := by
    ext p
    rcases p with p | p
    · change (P.leaf none = P.leaf none ∧ (p = a ∨ p = b)) ↔ _
      simp
    · change P.graph.Adj _ _ ↔ _
      rw [hq1]; simp
  have hA : RestAdj G c (.inl a) (.inl b) (.inl a') (.inl b') := by
    refine ⟨hrest _, hrest _, ?_⟩
    by_cases h : s(a', b') = s(a, b)
    · right
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap]
    · exact .inl ⟨hab', h⟩
  have hM : ∀ p p' : R.V ⊕ P.V, (graftGraph R.graph P.graph (P.leaf none) a' b').Adj p p' ↔
      Moved G c (.inl a) (.inl b) (.inl a') (.inl b') p p' := by
    intro p p'
    rw [Moved, hK]
    rcases p with p | p <;> rcases p' with p' | p'
    · change (R.graph.Adj p p' ∧ s(p, p') ≠ s(a', b')) ↔ _
      simp [c]
    · change (p' = P.leaf none ∧ (p = a' ∨ p = b')) ↔ _
      simp [c]; tauto
    · change (p = P.leaf none ∧ (p' = a' ∨ p' = b')) ↔ _
      simp [c]; tauto
    · change P.graph.Adj p p' ↔ _
      simp [c]
  have h1 : (Sum.inr q : R.V ⊕ P.V) ≠ .inl a := by simp
  have h2 : (Sum.inr q : R.V ⊕ P.V) ≠ .inl b := by simp
  have h3 : (Sum.inl a : R.V ⊕ P.V) ≠ .inl b := by simpa using hab.ne
  exact ⟨c, .inr q, .inl a, .inl b, .inl a', .inl b', h1, h2, h3, hN, hA, χ.toEquiv, hχ,
    fun s t => χ.map_adj_iff.symm.trans (hM (χ s) (χ t))⟩

/-- **The definition of the pull request is the usual operation**, in both directions. -/
theorem isRegraft_iff_isSPR {X : Type w} {T S : PhyloTree X} : T.IsRegraft S ↔ IsSPR T S :=
  ⟨isSPR_of_isRegraft, IsSPR.isRegraft⟩

/-! ### 3. The theorem for the operation -/

open Classical in
/-- The theorem of the pull request, with the operation and both sums written out. -/
theorem main {X : Type w} [Fintype X] (T S : PhyloTree X) (h : IsSPR T S) (hne : ¬ T.Same S) (k : ℕ) (hk : 1 ≤ k)
    (hn : 3 * k + 3 ≤ Fintype.card X) : ∑ f with T.score f = k, T.score f < ∑ f with T.score f = k, S.score f := by
  simpa [totalScore, alignment] using h.isRegraft.totalScore_lt hne hk hn

/-- Without the hypothesis that the trees differ it is false, so this hypothesis is not decoration. -/
example {X : Type w} [Fintype X] (T : PhyloTree X) (k : ℕ) : ¬ T.totalScore (T.alignment k) < T.totalScore (T.alignment k) :=
  lt_irrefl _

end Pr080

/-! ### 4. Statements, definitions, axioms -/

section
open Lean

def usedBy (proofs : Bool) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .thmInfo v => if proofs then v.value.getUsedConstants else #[]
    | .inductInfo v => v.ctors.toArray
    | _ => #[]

partial def walk (env : Environment) (proofs : Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: r =>
    if seen.contains n then walk env proofs r seen
    else match env.find? n with
      | none => walk env proofs r (seen.insert (n ++ `MISSING))
      | some c => walk env proofs ((usedBy proofs c).toList ++ r) (seen.insert n)

def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Parsimony
  | none => false

run_meta do
  let env ← getEnv
  for t in [``Parsimony.PhyloTree.IsRegraft.totalScore_lt, ``Parsimony.PhyloTree.isUniqueMPTree_of_exists_better,
      ``Parsimony.conjecture_of_exists_better, ``Pr080.isRegraft_iff_isSPR, ``Pr080.exists_moved, ``Pr080.main] do
    let st := walk env false (env.find? t).get!.type.getUsedConstants.toList {}
    let pf := walk env true [t] {}
    let ax := pf.toList.filter fun n => (env.find? n).any (· matches .axiomInfo _)
    let missing := pf.toList.filter fun n => n.getString! == "MISSING"
    logInfo m!"{t}\nproject constants below the statement: {st.toList.filter fun n => isOurs env n && !n.isInternalDetail}\nconstants below the proof: {pf.size}, {
      ""}of these in the project: {(pf.toList.filter (isOurs env)).length}, axioms: {ax}, missing: {missing}, {
      ""}uses totalScore_lt: {pf.contains ``Parsimony.PhyloTree.IsRegraft.totalScore_lt}"
end

#check @Parsimony.PhyloTree.IsRegraft.totalScore_lt
#check @Parsimony.PhyloTree.isUniqueMPTree_of_exists_better
#check @Parsimony.conjecture_of_exists_better
#print axioms Parsimony.PhyloTree.IsRegraft.totalScore_lt
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_exists_better
#print axioms Parsimony.conjecture_of_exists_better
#print axioms Parsimony.Examples.quartetA_isRegraft_quartetB
#print axioms Parsimony.Examples.exists_regraft_six
#print axioms Pr080.isRegraft_iff_isSPR
#print axioms Pr080.exists_moved
#print axioms Pr080.main
