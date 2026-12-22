module

public import Parsimony.Sampling

/-!
# Replacing a leaf by a cherry

The opposite of `contract`. `exists_expand` gives, for a tree with leaves `Y` and one more label `y`, a tree in which
the leaf `c` is replaced by a cherry of `c` and `y`.
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset

universe u v

/-- Give the leaves other names. -/
def renameLeaves {X : Type u} {Y : Type v} (T : PhyloTree Y) (φ : Y ≃ X) : PhyloTree X where
  V := T.V
  finite := T.finite
  graph := T.graph
  isTree := T.isTree
  leaf x := T.leaf (φ.symm x)
  leaf_injective := T.leaf_injective.comp φ.symm.injective
  mem_range_leaf_iff v := by rw [← T.mem_range_leaf_iff, φ.symm.surjective.range_comp T.leaf |>.symm]; rfl
  binary v hv := T.binary v (by rwa [← φ.symm.surjective.range_comp T.leaf])

theorem score_renameLeaves {X : Type u} {Y : Type v} (T : PhyloTree Y) (φ : Y ≃ X) (f : Character X) :
    (T.renameLeaves φ).score f = T.score fun y => f (φ y) := by
  have : ∀ g : T.V → Bool, (T.renameLeaves φ).IsExtension f g ↔ T.IsExtension (fun y => f (φ y)) g := fun g =>
    ⟨fun h y => by have := h (φ y); simpa [renameLeaves] using this, fun h x => by simpa [renameLeaves] using h (φ.symm x)⟩
  unfold score
  congr 1
  ext m
  exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, (this g).1 h1, h2⟩, fun ⟨g, h1, h2⟩ => ⟨g, (this g).2 h1, h2⟩⟩

/-- Two new vertices, both joined to `p`. -/
def forkGraph {V : Type} (G : SimpleGraph V) (p : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr _ => a = p
    | .inr _, .inl b => b = p
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a | a) (b | b) h; exacts [SimpleGraph.Adj.symm h, h, h, h]⟩
  loopless := ⟨by rintro (a | a) h; exacts [G.loopless.irrefl a h, h]⟩

section Fork

variable {V : Type} [Finite V] {G : SimpleGraph V} {p : V}

theorem forkGraph_isTree (hG : G.IsTree) : (forkGraph G p).IsTree := by
  have hinl : Function.Injective (Sum.inl : V → V ⊕ Bool) := Sum.inl_injective
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h1 : ∀ a b, (forkGraph G p).Reachable (.inl a) (.inl b) := fun a b =>
      (hG.connected.preconnected a b).map (⟨Sum.inl, id⟩ : G →g forkGraph G p)
    have h2 : ∀ v, (forkGraph G p).Reachable v (.inl p) := by
      rintro (a | a)
      · exact h1 a p
      · exact SimpleGraph.Adj.reachable (show (forkGraph G p).Adj (.inr a) (.inl p) from rfl)
    exact { preconnected := fun u v => (h2 u).trans (h2 v).symm, nonempty := ⟨.inl p⟩ }
  · have he : (forkGraph G p).edgeSet = Sym2.map Sum.inl '' G.edgeSet ∪ {s(.inl p, .inr false), s(.inl p, .inr true)} := by
      ext e
      induction e with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet]
        constructor
        · rcases u with a | a <;> rcases v with b | b
          · exact fun h => .inl ⟨s(a, b), h, rfl⟩
          · rintro (rfl : a = p); right; cases b <;> simp
          · rintro (rfl : b = p); right; cases a <;> simp
          · exact fun h => h.elim
        · rintro (⟨e, he, h⟩ | h | h)
          · induction e with
            | _ a b =>
              rw [← SimpleGraph.mem_edgeSet, ← h]; exact he
          · rw [← SimpleGraph.mem_edgeSet, h]; exact (rfl : p = p)
          · rw [← SimpleGraph.mem_edgeSet, h]; exact (rfl : p = p)
    have hd : Disjoint (Sym2.map Sum.inl '' G.edgeSet) ({s(.inl p, .inr false), s(.inl p, .inr true)} : Set (Sym2 (V ⊕ Bool))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨e, -, rfl⟩ h
      induction e with
      | _ a b => simp at h
    have hG' := hG.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq, he, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective hinl), Set.ncard_pair (by simp), Nat.card_sum,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega

omit [Finite V] in
theorem ncard_fork_inr (b : Bool) : ((forkGraph G p).neighborSet (.inr b)).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨.inl p, ?_⟩
  ext v
  rcases v with a | a
  · change a = p ↔ _; simp
  · change False ↔ _; simp

omit [Finite V] in
theorem ncard_fork_inl {a : V} (ha : a ≠ p) :
    ((forkGraph G p).neighborSet (.inl a)).ncard = (G.neighborSet a).ncard := by
  rw [← Set.ncard_image_of_injective (G.neighborSet a) (Sum.inl_injective (β := Bool))]
  congr 1
  ext v
  rcases v with b | b
  · change G.Adj a b ↔ _; simp
  · change a = p ↔ _; simp [ha]

theorem ncard_fork_self : ((forkGraph G p).neighborSet (.inl p)).ncard = (G.neighborSet p).ncard + 2 := by
  have : (forkGraph G p).neighborSet (.inl p) = Sum.inl '' G.neighborSet p ∪ {.inr false, .inr true} := by
    ext v
    rcases v with b | b
    · change G.Adj p b ↔ _; simp
    · change p = p ↔ _; cases b <;> simp
  rw [this, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_pair (by simp),
    Set.ncard_image_of_injective _ Sum.inl_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨a, -, rfl⟩ h
  simp at h

end Fork

variable {X : Type u}

open Classical in
/-- Replace the leaf `x` by a cherry of `x` and the new leaf `y`. -/
noncomputable def expand {x y : X} (T : PhyloTree {z : X // z ≠ y}) (hne : x ≠ y)
    (h : (T.graph.neighborSet (T.leaf ⟨x, hne⟩)).ncard = 1) : PhyloTree X :=
  have hr : ∀ v : T.V ⊕ Bool, (v ∈ Set.range fun z : X => if hz : z = y then (.inr true : T.V ⊕ Bool) else
      if z = x then .inr false else .inl (T.leaf ⟨z, hz⟩)) ↔ (∃ b, v = .inr b) ∨ ∃ w, w ≠ ⟨x, hne⟩ ∧ v = .inl (T.leaf w) := by
    intro v
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : z = y
      · exact .inl ⟨true, by simp [hz]⟩
      by_cases hx : z = x
      · exact .inl ⟨false, by simp [hx, hne]⟩
      · exact .inr ⟨⟨z, hz⟩, fun e => hx (congrArg Subtype.val e), by simp [hz, hx]⟩
    · rintro (⟨b, rfl⟩ | ⟨w, hw, rfl⟩)
      · cases b
        · exact ⟨x, by simp [hne]⟩
        · exact ⟨y, by simp⟩
      · have hwx : w.1 ≠ x := fun e => hw (Subtype.ext e)
        exact ⟨w, by simp [w.2, hwx]⟩
  { V := T.V ⊕ Bool
    finite := inferInstance
    graph := forkGraph T.graph (T.leaf ⟨x, hne⟩)
    isTree := forkGraph_isTree T.isTree
    leaf := fun z => if hz : z = y then .inr true else if z = x then .inr false else .inl (T.leaf ⟨z, hz⟩)
    leaf_injective := by
      intro z w hzw
      dsimp only at hzw
      by_cases h1 : z = y <;> by_cases h2 : w = y <;> by_cases h3 : z = x <;> by_cases h4 : w = x <;>
        simp only [h1, h2, h3, h4, hne, hne.symm, dite_true, dite_false, ite_true, ite_false, reduceCtorEq, Sum.inr.injEq,
          Sum.inl.injEq, Bool.true_eq_false, Bool.false_eq_true] at hzw ⊢
      exact congrArg Subtype.val (T.leaf_injective hzw)
    mem_range_leaf_iff := by
      intro v
      rw [hr]
      rcases v with a | b
      · by_cases ha : a = T.leaf ⟨x, hne⟩
        · subst ha
          rw [ncard_fork_self]
          constructor
          · rintro (⟨b, hb⟩ | ⟨w, hw, he⟩)
            · simp at hb
            · exact (hw (T.leaf_injective (Sum.inl_injective he)).symm).elim
          · intro h; omega
        · rw [ncard_fork_inl ha, ← T.mem_range_leaf_iff]
          constructor
          · rintro (⟨b, hb⟩ | ⟨w, hw, he⟩)
            · simp at hb
            · exact ⟨w, (Sum.inl_injective he).symm⟩
          · rintro ⟨w, rfl⟩
            exact .inr ⟨w, fun e => ha (congrArg _ e), rfl⟩
      · rw [ncard_fork_inr]
        exact ⟨fun _ => le_rfl, fun _ => .inl ⟨b, rfl⟩⟩
    binary := by
      intro v hv
      rw [hr] at hv
      rcases v with a | b
      · by_cases ha : a = T.leaf ⟨x, hne⟩
        · subst ha; rw [ncard_fork_self, h]
        · rw [ncard_fork_inl ha]
          refine T.binary _ ?_
          rintro ⟨w, rfl⟩
          exact hv (.inr ⟨w, fun e => ha (congrArg _ e), rfl⟩)
      · exact (hv (.inl ⟨b, rfl⟩)).elim }

section Expand

variable {x y : X} {T : PhyloTree {z : X // z ≠ y}} {hne : x ≠ y} (h : (T.graph.neighborSet (T.leaf ⟨x, hne⟩)).ncard = 1)

theorem expand_isCherry : (T.expand hne h).IsCherry x y (.inl (T.leaf ⟨x, hne⟩) : T.V ⊕ Bool) := by
  have hx : (T.expand hne h).leaf x = (.inr false : T.V ⊕ Bool) := by simp [expand, hne]
  have hy : (T.expand hne h).leaf y = (.inr true : T.V ⊕ Bool) := by simp [expand]
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [hx]; exact (rfl : T.leaf ⟨x, hne⟩ = T.leaf ⟨x, hne⟩)
  · rw [hy]; exact (rfl : T.leaf ⟨x, hne⟩ = T.leaf ⟨x, hne⟩)
  · intro hr
    have h1 := ((T.expand hne h).mem_range_leaf_iff _).1 hr
    have h3 : ((T.expand hne h).graph.neighborSet (.inl (T.leaf ⟨x, hne⟩) : T.V ⊕ Bool)).ncard = 3 := by
      change ((forkGraph T.graph (T.leaf ⟨x, hne⟩)).neighborSet (.inl (T.leaf ⟨x, hne⟩))).ncard = 3
      rw [ncard_fork_self, h]
    exact absurd (h3.symm.trans_le h1) (by norm_num)

theorem score_expand {f : Character X} (hf : f x = f y) : (T.expand hne h).score f = T.score fun z => f z.1 := by
  classical
  have hx : (T.expand hne h).leaf x = (.inr false : T.V ⊕ Bool) := by simp [expand, hne]
  have hy : (T.expand hne h).leaf y = (.inr true : T.V ⊕ Bool) := by simp [expand]
  have hz : ∀ z : {z : X // z ≠ y}, z.1 ≠ x → (T.expand hne h).leaf z = (.inl (T.leaf z) : T.V ⊕ Bool) := fun z hz => by
    simp [expand, hz, z.2]
  rw [← score_contract (expand_isCherry h) hf]
  have hS : T.Same (contract (expand_isCherry h)) := by
    let φ : T.V ≃ (contract (expand_isCherry h)).V :=
      { toFun := fun v => ⟨(.inl v : T.V ⊕ Bool), by rw [hx, hy]; exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩⟩
        invFun := fun v => Sum.elim id (fun _ => T.leaf ⟨x, hne⟩) (show T.V ⊕ Bool from v.1)
        left_inv := fun v => rfl
        right_inv := by
          rintro ⟨v, h1, h2⟩
          rw [hx] at h1
          rw [hy] at h2
          rcases (v : T.V ⊕ Bool) with a | b
          · rfl
          · cases b
            · exact (h1 rfl).elim
            · exact (h2 rfl).elim }
    refine ⟨⟨φ, Iff.rfl⟩, fun z => Subtype.ext ?_⟩
    by_cases hzx : z.1 = x
    · obtain rfl : z = ⟨x, hne⟩ := Subtype.ext hzx
      exact (contract_leaf_self (expand_isCherry h)).symm
    · rw [contract_leaf_of_ne (expand_isCherry h) hzx, hz z hzx]; rfl
  exact (hS.score_eq _).symm

end Expand

/-- **Replacing a leaf by a cherry.** `i` embeds the leaves of `T` into the new leaves, `y` is the only leaf that is not
hit. -/
theorem exists_expand {Y : Type u} [Fintype Y] (hY : 2 ≤ Fintype.card Y) (T : PhyloTree Y) {y : X} (i : Y → X)
    (hi : Function.Injective i) (hy : ∀ z, z ≠ y ↔ ∃ w, i w = z) (c : Y) :
    ∃ (S : PhyloTree X) (p : S.V), S.IsCherry (i c) y p ∧ ∀ f : Character X, f (i c) = f y → S.score f = T.score fun w => f (i w) := by
  let φ : Y ≃ {z : X // z ≠ y} := Equiv.ofBijective (fun w => ⟨i w, (hy _).2 ⟨w, rfl⟩⟩)
    ⟨fun a b e => hi (congrArg Subtype.val e), fun z => let ⟨w, hw⟩ := (hy z).1 z.2; ⟨w, Subtype.ext hw⟩⟩
  have hne : i c ≠ y := (hy _).2 ⟨c, rfl⟩
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 hY
  have hd : ((T.renameLeaves φ).graph.neighborSet ((T.renameLeaves φ).leaf ⟨i c, hne⟩)).ncard = 1 := by
    have e : (T.renameLeaves φ).leaf ⟨i c, hne⟩ = T.leaf c := congrArg T.leaf (φ.symm_apply_apply c)
    rw [e]
    obtain ⟨p, hp⟩ := T.exists_adj_leaf c
    exact le_antisymm (ncard_leaf_le c) ((Set.ncard_pos (Set.toFinite _)).2 ⟨p, hp.symm⟩)
  exact ⟨(T.renameLeaves φ).expand hne hd, _, expand_isCherry hd, fun f hf => by rw [score_expand hd hf, score_renameLeaves]; rfl⟩

end Parsimony.PhyloTree
