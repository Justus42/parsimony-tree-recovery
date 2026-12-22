module

public import Parsimony.Score
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Cherries

A cherry is a pair of leaves `x`, `y` with a common neighbour `p`. Every tree with at least three leaves
has one. Removing the two leaves turns `p` into a leaf, which gets the label `x`. Characters in which `x`
and `y` have the same state keep their score. This is the tool for induction on the number of leaves.
-/

@[expose] public section

namespace Parsimony.PhyloTree

variable {X : Type*} (T : PhyloTree X)

/-- The leaves `x` and `y` form a **cherry** with the inner vertex `p` as common neighbour. -/
structure IsCherry (x y : X) (p : T.V) : Prop where
  ne : x ≠ y
  left : T.graph.Adj p (T.leaf x)
  right : T.graph.Adj p (T.leaf y)
  inner : p ∉ Set.range T.leaf

variable {T}

theorem ncard_leaf_le (x : X) : (T.graph.neighborSet (T.leaf x)).ncard ≤ 1 :=
  (T.mem_range_leaf_iff _).1 ⟨x, rfl⟩

/-- A leaf has only one neighbour. -/
theorem eq_of_adj_leaf {x : X} {p q : T.V} (hp : T.graph.Adj p (T.leaf x))
    (hq : T.graph.Adj q (T.leaf x)) : p = q :=
  (Set.ncard_le_one_iff (Set.toFinite _)).1 (ncard_leaf_le x) hp.symm hq.symm

theorem exists_adj_leaf [Nontrivial X] (x : X) : ∃ p, T.graph.Adj p (T.leaf x) := by
  have : Nontrivial T.V := T.leaf_injective.nontrivial
  obtain ⟨p, hp⟩ := T.isTree.connected.preconnected.exists_adj_of_nontrivial (T.leaf x)
  exact ⟨p, hp.symm⟩

section Count

variable [Fintype X]

/-- A tree with `n ≥ 2` leaves has `2n - 2` vertices. -/
theorem card_vertices (h : 2 ≤ Fintype.card X) : Nat.card T.V + 2 = 2 * Fintype.card X := by
  classical
  have := Fintype.ofFinite T.V
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 h
  have hE := T.isTree.card_edgeFinset
  have hS := T.graph.sum_degrees_eq_twice_card_edges
  have hd : ∀ v, T.graph.degree v = (T.graph.neighborSet v).ncard := fun v => by
    rw [← T.graph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have h3 : ∀ v, T.graph.degree v + (if v ∈ Finset.univ.image T.leaf then 2 else 0) = 3 := fun v => by
    rw [hd]
    by_cases hv : v ∈ Set.range T.leaf
    · obtain ⟨x, rfl⟩ := hv
      obtain ⟨p, hp⟩ := T.exists_adj_leaf x
      have h1 := ncard_leaf_le (T := T) x
      have h0 : 0 < (T.graph.neighborSet (T.leaf x)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨p, hp.symm⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply, ite_true]
      omega
    · rw [T.binary v hv, ite_eq_right (by simpa using hv)]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => h3 v
  rw [Finset.sum_add_distrib, hS, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_image_of_injective _ T.leaf_injective, Finset.card_univ,
    Finset.card_univ] at hsum
  rw [Nat.card_eq_fintype_card]
  simp only [smul_eq_mul] at hsum
  omega

/-- With at least three leaves, the neighbour of a leaf is an inner vertex. -/
theorem inner_of_adj_leaf (h : 3 ≤ Fintype.card X) {x : X} {p : T.V} (hp : T.graph.Adj p (T.leaf x)) :
    p ∉ Set.range T.leaf := by
  classical
  rintro ⟨y, rfl⟩
  have hc : ∀ v, v = T.leaf x ∨ v = T.leaf y := fun v => by
    have := const_of_adj (T := T) (g := fun v => v = T.leaf x ∨ v = T.leaf y) (fun a b hab => by
      have key : ∀ a b, T.graph.Adj a b → (a = T.leaf x ∨ a = T.leaf y) →
          (b = T.leaf x ∨ b = T.leaf y) := by
        rintro a b hab (rfl | rfl)
        · exact .inr (eq_of_adj_leaf hab.symm hp)
        · exact .inl (eq_of_adj_leaf hab.symm hp.symm)
      exact propext ⟨key _ _ hab, key _ _ hab.symm⟩) (T.leaf x) v
    simpa using this
  have h2 : Nat.card T.V ≤ 2 := by
    have : (Set.univ : Set T.V) ⊆ {T.leaf x, T.leaf y} := fun v _ => by simpa using hc v
    calc Nat.card T.V = (Set.univ : Set T.V).ncard := (Set.ncard_univ _).symm
      _ ≤ _ := Set.ncard_le_ncard this
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have := card_vertices (T := T) (by omega)
  omega

/-- The number of inner vertices. -/
theorem card_inner (h : 2 ≤ Fintype.card X) :
    Nat.card {v // v ∉ Set.range T.leaf} + 2 = Fintype.card X := by
  classical
  have := Fintype.ofFinite T.V
  have h1 := card_vertices (T := T) h
  have h2 := Fintype.card_subtype_compl (fun v => v ∈ Set.range T.leaf)
  have h3 : Fintype.card {v // v ∈ Set.range T.leaf} = Fintype.card X :=
    Set.card_range_of_injective T.leaf_injective
  rw [Nat.card_eq_fintype_card] at h1 ⊢
  omega

/-- **Every tree with at least three leaves has a cherry**: there are more leaves than inner vertices. -/
theorem exists_isCherry (h : 3 ≤ Fintype.card X) : ∃ x y p, T.IsCherry x y p := by
  classical
  have := Fintype.ofFinite T.V
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  choose q hq using T.exists_adj_leaf
  have hc := card_inner (T := T) (by omega)
  rw [Nat.card_eq_fintype_card] at hc
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x => (⟨q x, inner_of_adj_leaf h (hq x)⟩ : {v // v ∉ Set.range T.leaf})) (by omega)
  have he : q x = q y := congrArg Subtype.val he
  exact ⟨x, y, q x, hne, hq x, he ▸ hq y, inner_of_adj_leaf h (hq x)⟩

/-- With exactly three leaves, any two of them form a cherry. -/
theorem exists_isCherry_of_card_eq_three (h : Fintype.card X = 3) {x y : X} (hne : x ≠ y) :
    ∃ p, T.IsCherry x y p := by
  classical
  have := Fintype.ofFinite T.V
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hc := card_inner (T := T) (by omega)
  obtain ⟨p, hp⟩ := T.exists_adj_leaf x
  obtain ⟨q, hq⟩ := T.exists_adj_leaf y
  have hp' := inner_of_adj_leaf h.ge hp
  have hq' := inner_of_adj_leaf h.ge hq
  have : Subsingleton {v // v ∉ Set.range T.leaf} := (Nat.card_eq_one_iff_unique.1 (by omega)).1
  have he : p = q := congrArg Subtype.val (Subsingleton.elim (⟨p, hp'⟩ : {v // v ∉ _}) ⟨q, hq'⟩)
  exact ⟨p, hne, hp, he ▸ hq, hp'⟩

end Count

namespace IsCherry

variable {x y : X} {p : T.V} (h : T.IsCherry x y p)
include h

theorem symm : T.IsCherry y x p := ⟨h.ne.symm, h.right, h.left, h.inner⟩

theorem leaf_ne (z : X) : p ≠ T.leaf z := fun e => h.inner ⟨z, e.symm⟩

theorem leaf_ne_leaf : T.leaf x ≠ T.leaf y := T.leaf_injective.ne h.ne

/-- The third neighbour of `p`. -/
theorem exists_third : ∃ q, T.graph.neighborSet p \ {T.leaf x, T.leaf y} = {q} := by
  rw [← Set.ncard_eq_one, Set.ncard_sdiff (by
    rintro _ (rfl | rfl)
    exacts [h.left, h.right]) (Set.toFinite _), T.binary p h.inner, Set.ncard_pair h.leaf_ne_leaf]

end IsCherry

/-- Neighbours after removing `x` and `y`, for `p` itself. -/
theorem IsCherry.ncard_neighborSet_self {x y : X} {p : T.V} (h : T.IsCherry x y p)
    (hp : p ≠ T.leaf x ∧ p ≠ T.leaf y) :
    ((T.graph.comap (Subtype.val : {v : T.V // v ≠ T.leaf x ∧ v ≠ T.leaf y} → T.V)).neighborSet
      ⟨p, hp⟩).ncard = 1 := by
  obtain ⟨q, hq⟩ := h.exists_third
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_singleton q, ← hq]
  congr 1
  ext v
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Subtype.exists,
    Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun ⟨_, hv, ha, e⟩ => e ▸ ⟨ha, hv⟩, fun ⟨ha, hv⟩ => ⟨v, hv, ha, rfl⟩⟩

/-- Neighbours after removing `x` and `y`, for every other vertex. -/
theorem IsCherry.ncard_neighborSet_of_ne {x y : X} {p : T.V} (h : T.IsCherry x y p)
    (v : {v : T.V // v ≠ T.leaf x ∧ v ≠ T.leaf y}) (hv : v.1 ≠ p) :
    ((T.graph.comap (Subtype.val : {v : T.V // v ≠ T.leaf x ∧ v ≠ T.leaf y} → T.V)).neighborSet
      v).ncard = (T.graph.neighborSet v.1).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Subtype.exists]
  refine ⟨fun ⟨_, _, ha, e⟩ => e ▸ ha, fun ha => ⟨w, ⟨?_, ?_⟩, ha, rfl⟩⟩
  · rintro rfl; exact hv (eq_of_adj_leaf ha h.left)
  · rintro rfl; exact hv (eq_of_adj_leaf ha h.right)

/-- **Contracting a cherry.** The leaves `x` and `y` are removed. Their neighbour `p` becomes a leaf and
gets the label `x`. The label `y` is gone. -/
noncomputable def contract {x y : X} {p : T.V} (h : T.IsCherry x y p) : PhyloTree {z : X // z ≠ y} := by
  classical exact
  { V := {v : T.V // v ≠ T.leaf x ∧ v ≠ T.leaf y}
    finite := inferInstance
    graph := T.graph.comap Subtype.val
    isTree := by
      refine
        { connected :=
            { preconnected := fun a b => ?_, nonempty := ⟨⟨p, h.leaf_ne x, h.leaf_ne y⟩⟩ }
          isAcyclic := T.isTree.isAcyclic.comap ⟨Subtype.val, id⟩ Subtype.val_injective }
      let r : T.V → {v : T.V // v ≠ T.leaf x ∧ v ≠ T.leaf y} := fun v =>
        if hv : v ≠ T.leaf x ∧ v ≠ T.leaf y then ⟨v, hv⟩ else ⟨p, h.leaf_ne x, h.leaf_ne y⟩
      have hr : ∀ a : {v : T.V // v ≠ T.leaf x ∧ v ≠ T.leaf y}, r a = a := fun a => by
        simp only [r]; rw [dite_eq_left a.2]
      have hp : r p = ⟨p, h.leaf_ne x, h.leaf_ne y⟩ := hr ⟨p, h.leaf_ne x, h.leaf_ne y⟩
      have hx : r (T.leaf x) = r p := by rw [hp]; simp [r]
      have hy : r (T.leaf y) = r p := by rw [hp]; simp [r]
      have key := const_of_adj (T := T)
        (g := fun v => (T.graph.comap Subtype.val).connectedComponentMk (r v)) (fun u v huv => by
          by_cases hu : u ≠ T.leaf x ∧ u ≠ T.leaf y
          · by_cases hv : v ≠ T.leaf x ∧ v ≠ T.leaf y
            · refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
              rw [hr ⟨u, hu⟩, hr ⟨v, hv⟩]
              exact huv
            · have hv : v = T.leaf x ∨ v = T.leaf y := by tauto
              rcases hv with rfl | rfl
              · rw [eq_of_adj_leaf huv h.left, hx]
              · rw [eq_of_adj_leaf huv h.right, hy]
          · have hu : u = T.leaf x ∨ u = T.leaf y := by tauto
            rcases hu with rfl | rfl
            · rw [eq_of_adj_leaf huv.symm h.left, hx]
            · rw [eq_of_adj_leaf huv.symm h.right, hy]) a b
      simp only [hr] at key
      exact SimpleGraph.ConnectedComponent.exact key
    leaf := fun z => if hz : z.1 = x then ⟨p, h.leaf_ne x, h.leaf_ne y⟩ else
      ⟨T.leaf z.1, T.leaf_injective.ne hz, T.leaf_injective.ne z.2⟩
    leaf_injective := by
      intro z w hzw
      dsimp only at hzw
      split_ifs at hzw with hz hw hw
      · exact Subtype.ext (hz.trans hw.symm)
      · exact (h.leaf_ne _ (congrArg Subtype.val hzw)).elim
      · exact (h.leaf_ne _ (congrArg Subtype.val hzw).symm).elim
      · exact Subtype.ext (T.leaf_injective (congrArg Subtype.val hzw))
    mem_range_leaf_iff := by
      intro v
      by_cases hv : v.1 = p
      · obtain rfl : v = ⟨p, h.leaf_ne x, h.leaf_ne y⟩ := Subtype.ext hv
        exact ⟨fun _ => (h.ncard_neighborSet_self _).le, fun _ => ⟨⟨x, h.ne⟩, by simp⟩⟩
      · rw [h.ncard_neighborSet_of_ne v hv, ← T.mem_range_leaf_iff]
        constructor
        · rintro ⟨z, rfl⟩
          by_cases hz : z.1 = x
          · simp [hz] at hv
          · simp [hz]
        · rintro ⟨z, hz⟩
          have hzx : z ≠ x := fun e => v.2.1 (by rw [← hz, e])
          have hzy : z ≠ y := fun e => v.2.2 (by rw [← hz, e])
          exact ⟨⟨z, hzy⟩, Subtype.ext (by simp [hzx, hz])⟩
    binary := by
      intro v hv
      have hvp : v.1 ≠ p := fun e => hv ⟨⟨x, h.ne⟩, Subtype.ext (by simp [e])⟩
      rw [h.ncard_neighborSet_of_ne v hvp]
      refine T.binary _ ?_
      rintro ⟨z, hz⟩
      have hzx : z ≠ x := fun e => v.2.1 (by rw [← hz, e])
      have hzy : z ≠ y := fun e => v.2.2 (by rw [← hz, e])
      exact hv ⟨⟨z, hzy⟩, Subtype.ext (by simp [hzx, hz])⟩ }

theorem card_ne_add_one {X : Type*} (y : X) [Fintype X] [Fintype {z : X // z ≠ y}] :
    Fintype.card {z : X // z ≠ y} + 1 = Fintype.card X := by
  classical
  have := Fintype.card_subtype_compl (fun z => z = y)
  have h1 : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨y⟩
  simp only [Fintype.card_subtype_eq] at this
  have h2 : Fintype.card {z : X // z ≠ y} = Fintype.card {z : X // ¬ z = y} := Fintype.card_congr (.refl _)
  omega

section Contract

variable {x y : X} {p : T.V} (h : T.IsCherry x y p)
include h

theorem contract_leaf_self : ((contract h).leaf ⟨x, h.ne⟩).1 = p := by simp [contract]

theorem contract_leaf_of_ne {z : {z : X // z ≠ y}} (hz : z.1 ≠ x) :
    ((contract h).leaf z).1 = T.leaf z.1 := by simp [contract, hz]

theorem contract_adj {a b : (contract h).V} : (contract h).graph.Adj a b ↔ T.graph.Adj a.1 b.1 := Iff.rfl

/-- **Contracting a cherry keeps the score** of every character with equal states at `x` and `y`. -/
theorem score_contract {f : Character X} (hf : f x = f y) :
    (contract h).score (fun z => f z.1) = T.score f := by
  classical
  have hval : Function.Injective (Sym2.map (Subtype.val : (contract h).V → T.V)) :=
    Sym2.map.injective Subtype.val_injective
  have hcard : ∀ g, (contract h).changes g =
      (Sym2.map (Subtype.val : (contract h).V → T.V) '' (contract h).changeSet g).ncard :=
    fun g => (Set.ncard_image_of_injective _ hval).symm
  apply le_antisymm
  · obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_score f
    let g' : (contract h).V → Bool := fun v => if v.1 = p then f x else g v.1
    have hg' : (contract h).IsExtension (fun z => f z.1) g' := fun z => by
      by_cases hz : z.1 = x
      · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hz
        simp only [g', contract_leaf_self h, ite_true]
      · simp only [g', contract_leaf_of_ne h hz]
        rw [ite_eq_right (h.leaf_ne _).symm]
        exact hg _
    refine (score_le hg').trans ?_
    rw [← hc, hcard, changes]
    by_cases hp : g p = f x
    · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨_, ⟨a, b, rfl, hab, hne⟩, rfl⟩
      have e : ∀ v : (contract h).V, g' v = g v.1 := fun v => by
        by_cases hv : v.1 = p <;> simp [g', hv, hp]
      exact mem_changeSet.2 ⟨hab, by rwa [← e, ← e]⟩
    · obtain ⟨q, hq⟩ := h.exists_third
      have hsub : ({s(p, T.leaf x), s(p, T.leaf y)} : Set (Sym2 T.V)) ⊆ T.changeSet g := by
        rintro _ (rfl | rfl)
        · exact mem_changeSet.2 ⟨h.left, by rwa [hg]⟩
        · exact mem_changeSet.2 ⟨h.right, by rwa [hg, ← hf]⟩
      have hne2 : s(p, T.leaf x) ≠ s(p, T.leaf y) := fun e => h.leaf_ne_leaf (Sym2.congr_right.1 e)
      have h2 := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
      rw [Set.ncard_pair hne2] at h2
      have hthird : ∀ v : (contract h).V, T.graph.Adj p v.1 → v.1 = q := fun v hv => by
        have : v.1 ∈ T.graph.neighborSet p \ {T.leaf x, T.leaf y} := ⟨hv, by simpa using v.2⟩
        rwa [hq] at this
      have himg : Sym2.map Subtype.val '' (contract h).changeSet g' ⊆
          insert s(p, q) (T.changeSet g \ {s(p, T.leaf x), s(p, T.leaf y)}) := by
        rintro _ ⟨_, ⟨a, b, rfl, hab, hne⟩, rfl⟩
        rw [contract_adj] at hab
        by_cases ha : a.1 = p
        · left
          change s(a.1, b.1) = s(p, q)
          rw [hthird b (ha ▸ hab), ha]
        by_cases hb : b.1 = p
        · left
          change s(a.1, b.1) = s(p, q)
          rw [hthird a (hb ▸ hab.symm), hb, Sym2.eq_swap]
        right
        refine ⟨mem_changeSet.2 ⟨hab, by simpa [g', ha, hb] using hne⟩, ?_⟩
        change ¬ (s(a.1, b.1) = s(p, T.leaf x) ∨ s(a.1, b.1) = s(p, T.leaf y))
        simp only [Sym2.eq_iff]
        tauto
      have := (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      omega
  · obtain ⟨g, hg, hc⟩ := (contract h).exists_changes_eq_score fun z => f z.1
    have hgp := hg ⟨x, h.ne⟩
    let P : (contract h).V := (contract h).leaf ⟨x, h.ne⟩
    let r : T.V → (contract h).V := fun v => if hv : v ≠ T.leaf x ∧ v ≠ T.leaf y then ⟨v, hv⟩ else P
    have hP : P.1 = p := contract_leaf_self h
    have hr : ∀ v : (contract h).V, r v.1 = v := fun a => dite_eq_left (c := a.1 ≠ T.leaf x ∧ a.1 ≠ T.leaf y) a.2
    have hx : r (T.leaf x) = P := by simp [r]
    have hy : r (T.leaf y) = P := by simp [r]
    have hrp : r p = P := (congrArg r hP).symm.trans (hr P)
    have hext : T.IsExtension f fun v => g (r v) := fun z => by
      change g (r (T.leaf z)) = f z
      by_cases hzx : z = x
      · rw [hzx, hx]; exact hgp
      by_cases hzy : z = y
      · rw [hzy, hy, ← hf]; exact hgp
      have := hg ⟨z, hzy⟩
      rw [← hr ((contract h).leaf ⟨z, hzy⟩), contract_leaf_of_ne h (z := ⟨z, hzy⟩) hzx] at this
      exact this
    refine (score_le hext).trans ?_
    rw [← hc, hcard, changes]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    have key : ∀ u v, T.graph.Adj u v → g (r u) ≠ g (r v) → u ≠ T.leaf x ∧ u ≠ T.leaf y := by
      refine fun u v huv hne => ⟨?_, ?_⟩ <;> rintro rfl
      · rw [eq_of_adj_leaf huv.symm h.left, hrp, hx] at hne; exact hne rfl
      · rw [eq_of_adj_leaf huv.symm h.right, hrp, hy] at hne; exact hne rfl
    rintro _ ⟨u, v, rfl, huv, hne⟩
    let a : (contract h).V := ⟨u, key u v huv hne⟩
    let b : (contract h).V := ⟨v, key v u huv.symm hne.symm⟩
    refine ⟨s(a, b), mem_changeSet.2 ⟨huv, ?_⟩, rfl⟩
    rwa [← hr a, ← hr b]

end Contract

end Parsimony.PhyloTree
