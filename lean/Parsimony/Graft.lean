module

public import Parsimony.EdgeScore
public import Mathlib.Basic.Finite.Sum

/-!
# Grafting a subtree onto an edge

`graft R P hab` is built from a tree `R` with leaves `Y`, an edge `a b` of `R`, and a subtree with leaves `Z`. The
subtree is given as a tree `P` with one more leaf `none`, its root. The edge `a b` is removed, and the root of `P` is
joined to `a` and to `b`. So the root becomes a new vertex of degree 3 in the middle of the old edge `a b`, and the
subtree hangs from it. If `Z` has one element, `P` is a single edge, and `graft` hangs one leaf onto the edge `a b`.

`score_graft` computes the score of a character on the new tree: first the score of the subtree with free root, then the
score of `R` with the message of the subtree as a demand at the edge `a b`.
-/

@[expose] public section

namespace Parsimony

/-- The graph of `graft`: the edge `a b` of `G` is replaced by a path from `a` over the vertex `r` of `H` to `b`. -/
def graftGraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (a b : V) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ≠ s(a, b)
    | .inl u, .inr w => w = r ∧ (u = a ∨ u = b)
    | .inr w, .inl u => w = r ∧ (u = a ∨ u = b)
    | .inr w, .inr w' => H.Adj w w'
  symm := ⟨by
    rintro (u | u) (v | v) h
    exacts [⟨h.1.symm, fun e => h.2 (Sym2.eq_swap.trans e)⟩, h, h, SimpleGraph.Adj.symm h]⟩
  loopless := ⟨by rintro (u | u) h; exacts [G.loopless.irrefl u h.1, H.loopless.irrefl u h]⟩

section Graph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r : W} {a b : V}

theorem graftGraph_connected (hG : G.Connected) (hH : H.Connected) : (graftGraph G H r a b).Connected := by
  have h1 : ∀ w, (graftGraph G H r a b).Reachable (.inr w) (.inr r) := fun w =>
    (hH.preconnected w r).map (⟨Sum.inr, id⟩ : H →g graftGraph G H r a b)
  have har : (graftGraph G H r a b).Adj (.inl a) (.inr r) := ⟨rfl, .inl rfl⟩
  have hbr : (graftGraph G H r a b).Adj (.inl b) (.inr r) := ⟨rfl, .inr rfl⟩
  have h2 : ∀ u v, G.Adj u v → (graftGraph G H r a b).Reachable (.inl u) (.inl v) := fun u v huv => by
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact har.reachable.trans hbr.reachable.symm
      · exact hbr.reachable.trans har.reachable.symm
    · exact SimpleGraph.Adj.reachable (show (graftGraph G H r a b).Adj (.inl u) (.inl v) from ⟨huv, he⟩)
  have h3 : ∀ u v, (graftGraph G H r a b).Reachable (.inl u) (.inl v) := fun u v => by
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (h2 _ _ h).trans ih
  have h4 : ∀ v, (graftGraph G H r a b).Reachable v (.inr r) := by
    rintro (u | w)
    · exact (h3 u a).trans har.reachable
    · exact h1 w
  exact { preconnected := fun u v => (h4 u).trans (h4 v).symm, nonempty := ⟨.inr r⟩ }

/-- The edges of the new graph. -/
theorem mem_graftGraph_edgeSet {e : Sym2 (V ⊕ W)} : e ∈ (graftGraph G H r a b).edgeSet ↔
    (e ∈ Sym2.map Sum.inl '' (G.edgeSet \ {s(a, b)}) ∨ e ∈ Sym2.map Sum.inr '' H.edgeSet) ∨
      e ∈ ({s(.inl a, .inr r), s(.inl b, .inr r)} : Set (Sym2 (V ⊕ W))) := by
  constructor
  · induction e with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      rcases u with u | u <;> rcases v with v | v
      · exact fun h => .inl (.inl ⟨s(u, v), ⟨h.1, h.2⟩, rfl⟩)
      · rintro ⟨rfl, rfl | rfl⟩ <;> right <;> simp
      · rintro ⟨rfl, rfl | rfl⟩ <;> right <;> simp
      · exact fun h => .inl (.inr ⟨s(u, v), h, rfl⟩)
  · rintro ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | rfl | rfl)
    · induction e with | _ u v => exact ⟨he.1, he.2⟩
    · induction e with | _ u v => exact he
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩

theorem graftGraph_isTree [Finite V] [Finite W] (hG : G.IsTree) (hH : H.IsTree) (hab : G.Adj a b) :
    (graftGraph G H r a b).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨graftGraph_connected hG.connected hH.connected, ?_⟩
  have he : (graftGraph G H r a b).edgeSet = (Sym2.map Sum.inl '' (G.edgeSet \ {s(a, b)}) ∪ Sym2.map Sum.inr '' H.edgeSet) ∪
      {s(.inl a, .inr r), s(.inl b, .inr r)} := Set.ext fun e => mem_graftGraph_edgeSet
  have hd1 : Disjoint (Sym2.map (Sum.inl : V → V ⊕ W) '' (G.edgeSet \ {s(a, b)})) (Sym2.map Sum.inr '' H.edgeSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, h⟩
    induction e with | _ u v => induction e' with | _ u' v' => simp at h
  have hd2 : Disjoint (Sym2.map (Sum.inl : V → V ⊕ W) '' (G.edgeSet \ {s(a, b)}) ∪ Sym2.map Sum.inr '' H.edgeSet)
      {s(.inl a, .inr r), s(.inl b, .inr r)} := by
    rw [Set.disjoint_left]
    rintro _ (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) h <;> induction e with | _ u v => simp at h
  have h1 := hG.ncard_edgeSet_add_one
  have h2 := hH.ncard_edgeSet_add_one
  have h3 := Set.ncard_sdiff_singleton_add_one (s := G.edgeSet) (a := s(a, b)) hab (Set.toFinite _)
  rw [Nat.card_coe_set_eq, he, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective),
    Set.ncard_pair (by simpa using hab.ne), Nat.card_sum]
  omega

/-- The vertices of `G` keep their degree. -/
theorem ncard_graft_inl (hab : G.Adj a b) (u : V) :
    ((graftGraph G H r a b).neighborSet (.inl u)).ncard = (G.neighborSet u).ncard := by
  classical
  let F : V → V ⊕ W := fun v => if s(u, v) = s(a, b) then .inr r else .inl v
  have h0 : ∀ {v}, s(u, v) = s(a, b) → F v = .inr r := fun h => ite_eq_left h
  have h0' : ∀ {v}, s(u, v) ≠ s(a, b) → F v = .inl v := fun h => ite_eq_right h
  have hF : Set.InjOn F (G.neighborSet u) := fun v _ v' _ h => by
    by_cases h1 : s(u, v) = s(a, b) <;> by_cases h2 : s(u, v') = s(a, b)
    · exact Sym2.congr_right.1 (h1.trans h2.symm)
    · rw [h0 h1, h0' h2] at h; exact (Sum.inr_ne_inl h).elim
    · rw [h0' h1, h0 h2] at h; exact (Sum.inl_ne_inr h).elim
    · rw [h0' h1, h0' h2] at h; exact Sum.inl_injective h
  rw [← hF.ncard_image]
  congr 1
  ext v
  constructor
  · rcases v with v | w
    · rintro ⟨h1, h2⟩
      exact ⟨v, h1, ite_eq_right h2⟩
    · rintro ⟨rfl, rfl | rfl⟩
      · exact ⟨b, hab, ite_eq_left rfl⟩
      · exact ⟨a, hab.symm, ite_eq_left Sym2.eq_swap⟩
  · rintro ⟨v, hv, rfl⟩
    by_cases h : s(u, v) = s(a, b)
    · rw [h0 h]
      refine ⟨rfl, ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl rfl, .inr rfl]
    · rw [h0' h]
      exact ⟨hv, h⟩

/-- The vertices of `H` other than `r` keep their degree. -/
theorem ncard_graft_inr {w : W} (hw : w ≠ r) :
    ((graftGraph G H r a b).neighborSet (.inr w)).ncard = (H.neighborSet w).ncard := by
  rw [← Set.ncard_image_of_injective (H.neighborSet w) (Sum.inr_injective (α := V))]
  congr 1
  ext v
  rcases v with u | w'
  · change (w = r ∧ _) ↔ _; simp [hw]
  · change H.Adj w w' ↔ _; simp

/-- The vertex `r` gets two more neighbours. -/
theorem ncard_graft_root [Finite W] (hab : a ≠ b) :
    ((graftGraph G H r a b).neighborSet (.inr r)).ncard = (H.neighborSet r).ncard + 2 := by
  have : (graftGraph G H r a b).neighborSet (.inr r) = Sum.inr '' H.neighborSet r ∪ {.inl a, .inl b} := by
    ext v
    rcases v with u | w'
    · change (r = r ∧ (u = a ∨ u = b)) ↔ _; simp
    · change H.Adj r w' ↔ _; simp
  rw [this, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_pair (by simpa using hab),
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨w, -, rfl⟩ h
  simp at h

end Graph

namespace PhyloTree

universe u

variable {Y Z : Type u}

/-- **Grafting.** The subtree `P` with leaves `Z` and root `P.leaf none` is hung onto the edge `a b` of `R`: the edge is
removed, and the root is joined to `a` and to `b`. -/
def graft [Nonempty Z] (R : PhyloTree Y) (P : PhyloTree (Option Z)) {a b : R.V} (hab : R.graph.Adj a b) :
    PhyloTree (Y ⊕ Z) :=
  have hr : (P.graph.neighborSet (P.leaf none)).ncard = 1 := by
    have := P.finite
    obtain ⟨p, hp⟩ := P.exists_adj_leaf none
    exact le_antisymm (ncard_leaf_le _) ((Set.ncard_pos (Set.toFinite _)).2 ⟨p, hp.symm⟩)
  have hl : ∀ u, (Sum.inl u : R.V ⊕ P.V) ∈ Set.range (Sum.map R.leaf fun z => P.leaf (some z)) ↔
      u ∈ Set.range R.leaf := fun u => by simp
  have hi : ∀ w, (Sum.inr w : R.V ⊕ P.V) ∈ Set.range (Sum.map R.leaf fun z => P.leaf (some z)) ↔
      w ∈ Set.range P.leaf ∧ w ≠ P.leaf none := fun w => by
    constructor
    · rintro ⟨y | z, h⟩
      · simp at h
      · obtain rfl : P.leaf (some z) = w := by simpa using h
        exact ⟨⟨_, rfl⟩, P.leaf_injective.ne (by simp)⟩
    · rintro ⟨⟨_ | z, rfl⟩, h⟩
      · exact (h rfl).elim
      · exact ⟨.inr z, rfl⟩
  { V := R.V ⊕ P.V
    finite := have := R.finite; have := P.finite; inferInstance
    graph := graftGraph R.graph P.graph (P.leaf none) a b
    isTree := have := R.finite; have := P.finite; graftGraph_isTree R.isTree P.isTree hab
    leaf := Sum.map R.leaf fun z => P.leaf (some z)
    leaf_injective := Sum.map_injective.2 ⟨R.leaf_injective, P.leaf_injective.comp (Option.some_injective _)⟩
    mem_range_leaf_iff := by
      have := P.finite
      rintro (u | w)
      · rw [hl, ncard_graft_inl hab, R.mem_range_leaf_iff]
      · rw [hi]
        by_cases hw : w = P.leaf none
        · subst hw
          rw [ncard_graft_root hab.ne, hr]
          simp
        · rw [ncard_graft_inr hw, P.mem_range_leaf_iff]
          simp [hw]
    binary := by
      have := P.finite
      rintro (u | w) h
      · rw [hl] at h
        rw [ncard_graft_inl hab, R.binary u h]
      · rw [hi] at h
        by_cases hw : w = P.leaf none
        · subst hw
          rw [ncard_graft_root hab.ne, hr]
        · rw [ncard_graft_inr hw, P.binary w fun h' => h ⟨h', hw⟩] }

section Score

variable [Nonempty Z] {R : PhyloTree Y} {P : PhyloTree (Option Z)} {a b : R.V} (hab : R.graph.Adj a b)

/-- The changing number on the new tree, split into the edges of `R`, the edges of `P` and the two new edges. -/
theorem changes_graft (g : R.V ⊕ P.V → Bool) :
    (graft R P hab).changes g + (if g (.inl a) = g (.inl b) then 0 else 1) =
      R.changes (fun v => g (.inl v)) + P.changes (fun w => g (.inr w)) +
        (if g (.inl a) = g (.inr (P.leaf none)) then 0 else 1) +
        (if g (.inl b) = g (.inr (P.leaf none)) then 0 else 1) := by
  have := R.finite
  have := P.finite
  let r := P.leaf none
  let E : R.V → Set (Sym2 (R.V ⊕ P.V)) := fun u => {e | e = s(.inl u, .inr r) ∧ g (.inl u) ≠ g (.inr r)}
  have hE : ∀ u, (E u).ncard = if g (.inl u) = g (.inr r) then 0 else 1 := fun u => by
    by_cases hu : g (.inl u) = g (.inr r) <;> simp [E, hu]
  let A : Set (Sym2 (R.V ⊕ P.V)) := Sym2.map Sum.inl '' (R.changeSet (fun v => g (.inl v)) \ {s(a, b)})
  let B : Set (Sym2 (R.V ⊕ P.V)) := Sym2.map Sum.inr '' P.changeSet (fun w => g (.inr w))
  have hU : (graft R P hab).changeSet g = A ∪ B ∪ E a ∪ E b := by
    ext e
    constructor
    · rintro ⟨u, v, rfl, huv, hne⟩
      rcases u with u | u <;> rcases v with v | v
      · exact .inl (.inl (.inl ⟨s(u, v), ⟨mem_changeSet.2 ⟨huv.1, hne⟩, huv.2⟩, rfl⟩))
      · obtain ⟨rfl, rfl | rfl⟩ := huv
        · exact .inl (.inr ⟨rfl, hne⟩)
        · exact .inr ⟨rfl, hne⟩
      · obtain ⟨rfl, rfl | rfl⟩ := huv
        · exact .inl (.inr ⟨Sym2.eq_swap, hne.symm⟩)
        · exact .inr ⟨Sym2.eq_swap, hne.symm⟩
      · exact .inl (.inl (.inr ⟨s(u, v), mem_changeSet.2 ⟨huv, hne⟩, rfl⟩))
    · rintro (((⟨_, ⟨⟨u, v, rfl, huv, hne⟩, h⟩, rfl⟩ | ⟨_, ⟨u, v, rfl, huv, hne⟩, rfl⟩) | ⟨rfl, hne⟩) | ⟨rfl, hne⟩)
      · exact ⟨.inl u, .inl v, rfl, ⟨huv, h⟩, hne⟩
      · exact ⟨.inr u, .inr v, rfl, huv, hne⟩
      · exact ⟨.inl a, .inr r, rfl, ⟨rfl, .inl rfl⟩, hne⟩
      · exact ⟨.inl b, .inr r, rfl, ⟨rfl, .inr rfl⟩, hne⟩
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, h⟩
    induction e with | _ u v => induction e' with | _ u' v' => simp at h
  have hABE : ∀ u, Disjoint (A ∪ B) (E u) := fun u => by
    rw [Set.disjoint_left]
    rintro _ (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) ⟨h, -⟩ <;> induction e with | _ u v => simp at h
  have hEE : Disjoint (E a) (E b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨rfl, -⟩ ⟨he, -⟩
    have := hab.ne
    simp_all
  have hA : A.ncard + (if g (.inl a) = g (.inl b) then 0 else 1) = R.changes (fun v => g (.inl v)) := by
    rw [show A.ncard = _ from Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective), changes]
    by_cases h : g (.inl a) = g (.inl b)
    · rw [Set.sdiff_singleton_eq_self fun hm => (mem_changeSet.1 hm).2 h, ite_eq_left h, add_zero]
    · rw [ite_eq_right h, Set.ncard_sdiff_singleton_add_one (mem_changeSet.2 ⟨hab, h⟩) (Set.toFinite _)]
  have hB : B.ncard = P.changes (fun w => g (.inr w)) :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)
  have h1 : (graft R P hab).changes g = (A ∪ B ∪ E a ∪ E b).ncard := congrArg Set.ncard hU
  have h2 : (A ∪ B ∪ E a ∪ E b).ncard = A.ncard + B.ncard + (E a).ncard + (E b).ncard := by
    rw [Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨hABE b, hEE⟩) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (hABE a) (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq hAB (Set.toFinite _) (Set.toFinite _)]
  rw [hE, hE] at h2
  change _ = _ + _ + (if g (.inl a) = g (.inr r) then 0 else 1) + (if g (.inl b) = g (.inr r) then 0 else 1)
  omega

/-- The states of the subtree; its root is free. -/
def rootFree (f : Character Z) : Option Z → Option Bool := Option.map f

variable [DecidableEq Z]

/-- **The score after grafting.** -/
theorem score_graft (f : Character (Y ⊕ Z)) :
    (graft R P hab).score f = P.partialScore (rootFree fun z => f (.inr z)) +
      R.edgeScore a b (fun y => some (f (.inl y))) (P.message (rootFree fun z => f (.inr z)) none) := by
  set F := rootFree fun z => f (.inr z) with hF
  set m := P.message F none with hm
  have hu : Function.update F none none = F := by
    rw [show (none : Option Bool) = F none from rfl, Function.update_eq_self]
  have hP : ∀ c, P.partialScore (Function.update F none (some c)) = P.partialScore F + clash m (some c) := fun c => by
    rw [partialScore_update, hu]
  apply le_antisymm
  · obtain ⟨g, hg, hgc⟩ := exists_eq_edgeScore a b (fun y => some (f (.inl y))) m
    have hc : ∀ (m : Option Bool) (x y : Bool), ∃ c : Bool, clash m (some c) + (if x = c then 0 else 1) +
        (if y = c then 0 else 1) = gap m x y + if x = y then 0 else 1 := by decide
    obtain ⟨c, hc⟩ := hc m (g a) (g b)
    obtain ⟨g', hg', hgc'⟩ := P.exists_changes_eq_partialScore (Function.update F none (some c))
    have hroot : g' (P.leaf none) = c := hg' none c (by simp)
    have hext : (graft R P hab).IsExtension f (Sum.elim g g') := by
      rintro (y | z)
      · exact hg y _ rfl
      · exact hg' (some z) _ (by rw [Function.update_of_ne (by simp)]; rfl)
    have h1 := score_le hext
    have h2 : (graft R P hab).changes (Sum.elim g g') + (if g a = g b then 0 else 1) = R.changes g + P.changes g' +
        (if g a = c then 0 else 1) + (if g b = c then 0 else 1) := by
      rw [← hroot]; exact changes_graft hab (Sum.elim g g')
    have h3 := hP c
    have h4 : (graft R P hab).score f ≤ (graft R P hab).changes (Sum.elim g g') := h1
    omega
  · obtain ⟨g, hg, hgc⟩ := (graft R P hab).exists_changes_eq_score f
    have h1 : R.Meets (fun y => some (f (.inl y))) fun v => g (.inl v) := fun y c hc =>
      (hg (.inl y)).trans (Option.some.inj hc)
    have h2 : P.Meets (Function.update F none (some (g (.inr (P.leaf none))))) fun w => g (.inr w) := by
      rintro (_ | z) c hc
      · simpa using hc
      · rw [Function.update_of_ne (by simp)] at hc
        exact (hg (.inr z)).trans (Option.some.inj hc)
    have h3 := edgeScore_le (a := a) (b := b) (r := m) h1
    have h4 := partialScore_le h2
    rw [hP] at h4
    have h5 := changes_graft (P := P) hab g
    have hc : ∀ (m : Option Bool) (x y c : Bool), gap m x y + (if x = y then 0 else 1) ≤ clash m (some c) +
        (if x = c then 0 else 1) + (if y = c then 0 else 1) := by decide
    have := hc m (g (.inl a)) (g (.inl b)) (g (.inr (P.leaf none)))
    omega

end Score

end PhyloTree

end Parsimony
