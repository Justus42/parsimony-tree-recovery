module

public import Parsimony.Cherry
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Function

/-!
# Common rooted subtrees

`PhyloTree.CommonSubtree` says that two trees have a rooted subtree in common, `PhyloTree.ComposedOf` that they are
composed of at most `m` common rooted subtrees. If such a subtree has two leaves, both trees have a common cherry in it
(`CommonSubtree.exists_isCherry`), and contracting this cherry in both trees keeps the common subtrees
(`CommonSubtree.contract`).
-/

@[expose] public section

namespace Parsimony.PhyloTree

variable {X : Type*}

/-- Remove the edge `u v` from `T`. The **side** of `u` is the part of `T` that is still connected with `u`. -/
def side (T : PhyloTree X) (u v : T.V) : Set T.V :=
  {w | (T.graph.deleteEdges {s(u, v)}).Reachable u w}

/-- `T` and `S` have a **common rooted subtree** with the leaf set `B`: an edge `u v` of `T` cuts off exactly the leaves
in `B`, an edge `u' v'` of `S` does so too, and the two parts that are cut off are the same rooted tree. That is, a map
`φ` from one part onto the other is bijective, keeps adjacency, sends the root `u` to the root `u'` and keeps the labels
of the leaves. A single leaf is allowed. -/
def CommonSubtree (T S : PhyloTree X) (B : Set X) : Prop :=
  ∃ (u v : T.V) (u' v' : S.V), T.graph.Adj u v ∧ S.graph.Adj u' v' ∧
    (∀ x, T.leaf x ∈ T.side u v ↔ x ∈ B) ∧ (∀ x, S.leaf x ∈ S.side u' v' ↔ x ∈ B) ∧
    ∃ φ : T.V → S.V, Set.BijOn φ (T.side u v) (S.side u' v') ∧
      (∀ a ∈ T.side u v, ∀ b ∈ T.side u v, T.graph.Adj a b ↔ S.graph.Adj (φ a) (φ b)) ∧
      φ u = u' ∧ ∀ x ∈ B, φ (T.leaf x) = S.leaf x

/-- `T` and `S` are **composed of at most `m` common rooted subtrees**: the leaves can be given numbers below `m` so that
the leaves with the same number are always the leaf set of a common rooted subtree. -/
def ComposedOf (T S : PhyloTree X) (m : ℕ) : Prop :=
  ∃ c : X → Fin m, ∀ x, T.CommonSubtree S {y | c y = c x}

/-! ## The side of an edge -/

section Side

variable {T : PhyloTree X} {u v : T.V}

theorem self_mem_side : u ∈ T.side u v := SimpleGraph.Reachable.refl _

theorem mem_side_of_adj {a b : T.V} (ha : a ∈ T.side u v) (h : T.graph.Adj a b) (hne : s(a, b) ≠ s(u, v)) :
    b ∈ T.side u v :=
  SimpleGraph.Reachable.trans ha (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨h, by simpa using hne⟩))

theorem not_mem_side (h : T.graph.Adj u v) : v ∉ T.side u v :=
  SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 T.isTree.isAcyclic h)

/-- A set that contains `u` and is closed under the remaining edges contains the side of `u`. -/
theorem side_subset {P : T.V → Prop} (hu : P u)
    (h : ∀ a b, T.graph.Adj a b → s(a, b) ≠ s(u, v) → P a → P b) : ∀ w ∈ T.side u v, P w := by
  rintro w ⟨q⟩
  have key : ∀ {a b : T.V} (_ : (T.graph.deleteEdges {s(u, v)}).Walk a b), P a → P b := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hab _ ih =>
      have := SimpleGraph.deleteEdges_adj.1 hab
      exact fun ha => ih (h _ _ this.1 (by simpa using this.2) ha)
  exact key q hu

/-- The only neighbour of a vertex that is closer to `v`. -/
theorem eq_of_dist_lt {w a b : T.V} (ha : T.graph.Adj w a) (hb : T.graph.Adj w b)
    (ha' : T.graph.dist v a < T.graph.dist v w) (hb' : T.graph.dist v b < T.graph.dist v w) : a = b := by
  classical
  obtain ⟨p, hp, -⟩ := T.isTree.connected.exists_path_of_dist v w
  have key : ∀ a, T.graph.Adj w a → T.graph.dist v a < T.graph.dist v w → a = p.penultimate := fun a ha ha' => by
    obtain ⟨q, hq, hq'⟩ := T.isTree.connected.exists_path_of_dist v a
    refine T.isTree.isAcyclic.eq_penultimate_of_adj_end hp ha
      (T.isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq ha fun hw => ?_)
    have h1 := SimpleGraph.dist_le (q.takeUntil w hw)
    have h2 := q.length_takeUntil_le_length hw
    omega
  rw [key a ha ha', key b hb hb']

/-- A side with two leaves contains a cherry. -/
theorem exists_isCherry_side (huv : T.graph.Adj u v) {x y : X} (hne : x ≠ y) (hx : T.leaf x ∈ T.side u v)
    (hy : T.leaf y ∈ T.side u v) :
    ∃ a b p, T.IsCherry a b p ∧ T.leaf a ∈ T.side u v ∧ T.leaf b ∈ T.side u v ∧ p ∈ T.side u v := by
  classical
  have := Fintype.ofFinite T.V
  have hu : u ∉ Set.range T.leaf := by
    rintro ⟨z, rfl⟩
    have h1 : ∀ w ∈ T.side (T.leaf z) v, w = T.leaf z := side_subset (P := fun w => w = T.leaf z) rfl (by
      rintro a b hab hne rfl
      exact (hne (by rw [eq_of_adj_leaf hab.symm huv.symm])).elim)
    exact hne (T.leaf_injective ((h1 _ hx).trans (h1 _ hy).symm))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun w => w ∈ T.side u v ∧ w ∉ Set.range T.leaf) (fun w => T.graph.dist v w)
    ⟨u, by simpa using ⟨self_mem_side, fun z hz => hu ⟨z, hz⟩⟩⟩
  obtain ⟨hpA, hpi⟩ := (Finset.mem_filter.1 hp).2
  -- the neighbours that are not closer to `v`
  have hfar : ∀ q, T.graph.Adj p q → ¬ T.graph.dist v q < T.graph.dist v p → q ∈ T.side u v ∧ q ∈ Set.range T.leaf := by
    intro q hq hd
    have h1 : T.graph.dist v p < T.graph.dist v q :=
      lt_of_le_of_ne (not_lt.1 hd) (T.isTree.dist_ne_of_adj v hq)
    have h2 : q ∈ T.side u v := mem_side_of_adj hpA hq fun he => by
      rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h, SimpleGraph.dist_self] at h1; omega
      · exact not_mem_side huv (h ▸ hpA)
    refine ⟨h2, ?_⟩
    by_contra h3
    exact absurd (hmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩)) (not_le.2 h1)
  have h3 := T.binary p hpi
  have h4 : ({q ∈ T.graph.neighborSet p | T.graph.dist v q < T.graph.dist v p} : Set T.V).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).2 fun ha hb => eq_of_dist_lt ha.1 hb.1 ha.2 hb.2
  have h5 : 1 < (T.graph.neighborSet p \ {q ∈ T.graph.neighborSet p | T.graph.dist v q < T.graph.dist v p}).ncard := by
    rw [Set.ncard_sdiff (Set.sep_subset _ _) (Set.toFinite _)]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h5
  obtain ⟨ha1, a, rfl⟩ := hfar a ha.1 fun h => ha.2 ⟨ha.1, h⟩
  obtain ⟨hb1, b, rfl⟩ := hfar b hb.1 fun h => hb.2 ⟨hb.1, h⟩
  exact ⟨a, b, p, ⟨fun e => hab (e ▸ rfl), ha.1, hb.1, hpi⟩, ha1, hb1, hpA⟩

end Side

variable {T S : PhyloTree X} {B : Set X}

/-- A common rooted subtree with at least two leaves contains a common cherry. -/
theorem CommonSubtree.exists_isCherry (h : T.CommonSubtree S B) {x y : X} (hne : x ≠ y) (hx : x ∈ B) (hy : y ∈ B) :
    ∃ a b p p', T.IsCherry a b p ∧ S.IsCherry a b p' ∧ a ∈ B ∧ b ∈ B := by
  obtain ⟨u, v, u', v', huv, -, hB, -, φ, -, hadj, -, hleaf⟩ := h
  obtain ⟨a, b, p, hp, ha, hb, hpA⟩ := exists_isCherry_side huv hne ((hB x).2 hx) ((hB y).2 hy)
  have ha' := (hB a).1 ha
  have hb' := (hB b).1 hb
  have h1 : S.graph.Adj (φ p) (S.leaf a) := by rw [← hleaf a ha']; exact (hadj _ hpA _ ha).1 hp.left
  have h2 : S.graph.Adj (φ p) (S.leaf b) := by rw [← hleaf b hb']; exact (hadj _ hpA _ hb).1 hp.right
  refine ⟨a, b, p, φ p, hp, ⟨hp.ne, h1, h2, ?_⟩, ha', hb'⟩
  rintro ⟨z, hz⟩
  rw [← hz] at h1 h2
  exact hp.ne (S.leaf_injective (eq_of_adj_leaf h1.symm h2.symm))

/-! ## Contracting a common cherry -/

section Contract

variable {x y : X} {p : T.V} (h : T.IsCherry x y p) {u v : T.V}
include h

theorem IsCherry.ne_of_side (huv : T.graph.Adj u v) (hxy : T.leaf x ∈ T.side u v ↔ T.leaf y ∈ T.side u v) :
    (u ≠ T.leaf x ∧ u ≠ T.leaf y) ∧ (v ≠ T.leaf x ∧ v ≠ T.leaf y) := by
  have key : ∀ {x y : X}, T.IsCherry x y p → (T.leaf x ∈ T.side u v ↔ T.leaf y ∈ T.side u v) →
      u ≠ T.leaf x ∧ v ≠ T.leaf x := by
    intro x y h hxy
    constructor
    · rintro rfl
      have h1 : ∀ w ∈ T.side (T.leaf x) v, w = T.leaf x := side_subset (P := fun w => w = T.leaf x) rfl (by
        rintro a b hab hne rfl
        exact (hne (by rw [eq_of_adj_leaf hab.symm huv.symm])).elim)
      exact h.leaf_ne_leaf (h1 _ (hxy.1 self_mem_side)).symm
    · rintro rfl
      obtain rfl := eq_of_adj_leaf huv h.left
      have h1 : T.leaf y ∈ T.side u (T.leaf x) := mem_side_of_adj self_mem_side h.right fun he => by
        rcases Sym2.eq_iff.1 he with ⟨-, h'⟩ | ⟨h', -⟩
        · exact h.leaf_ne_leaf h'.symm
        · exact h.leaf_ne x h'
      exact not_mem_side huv (hxy.2 h1)
  have h1 := key h hxy
  have h2 := key h.symm hxy.symm
  exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

theorem IsCherry.mem_side_iff (hu : u ≠ T.leaf x) (hv : v ≠ T.leaf x) : p ∈ T.side u v ↔ T.leaf x ∈ T.side u v := by
  have hne : s(p, T.leaf x) ≠ s(u, v) := fun he => by
    rcases Sym2.eq_iff.1 he with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hv h'.symm
    · exact hu h'.symm
  exact ⟨fun hp => mem_side_of_adj hp h.left hne, fun hx => mem_side_of_adj hx h.left.symm (by rwa [Sym2.eq_swap])⟩

/-- The side of an edge that is still there after contracting. -/
theorem side_contract (hu : u ≠ T.leaf x ∧ u ≠ T.leaf y) (hv : v ≠ T.leaf x ∧ v ≠ T.leaf y) (w : (contract h).V) :
    w ∈ (contract h).side ⟨u, hu⟩ ⟨v, hv⟩ ↔ w.1 ∈ T.side u v := by
  classical
  constructor
  · refine fun hw => side_subset (T := contract h) (P := fun w => w.1 ∈ T.side u v) self_mem_side ?_ w hw
    intro a b hab hne ha
    refine mem_side_of_adj ha hab fun he => hne ?_
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.2 (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
    · exact Sym2.eq_iff.2 (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
  · intro hw
    have hpc : p ≠ T.leaf x ∧ p ≠ T.leaf y := ⟨h.leaf_ne x, h.leaf_ne y⟩
    let P : T.V → Prop := fun w => if hw : w ≠ T.leaf x ∧ w ≠ T.leaf y then
      (⟨w, hw⟩ : (contract h).V) ∈ (contract h).side ⟨u, hu⟩ ⟨v, hv⟩ else
      (⟨p, hpc⟩ : (contract h).V) ∈ (contract h).side ⟨u, hu⟩ ⟨v, hv⟩
    have hP : ∀ {w} (hw : w ≠ T.leaf x ∧ w ≠ T.leaf y), P w ↔
        (⟨w, hw⟩ : (contract h).V) ∈ (contract h).side ⟨u, hu⟩ ⟨v, hv⟩ := fun hw => by simp only [P, dite_eq_left hw]
    have hP' : ∀ {w}, (w = T.leaf x ∨ w = T.leaf y) → (P w ↔ P p) := fun hw => by
      rw [hP hpc]; simp only [P]; rw [dite_eq_right (by tauto)]
    have key := side_subset (T := T) (u := u) (v := v) (P := P) ((hP hu).2 self_mem_side) (by
      intro a b hab hne ha
      by_cases hb : b ≠ T.leaf x ∧ b ≠ T.leaf y
      · by_cases ha' : a ≠ T.leaf x ∧ a ≠ T.leaf y
        · rw [hP ha'] at ha
          rw [hP hb]
          refine mem_side_of_adj ha hab fun he => hne ?_
          rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.2 (.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
          · exact Sym2.eq_iff.2 (.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · have ha' : a = T.leaf x ∨ a = T.leaf y := by tauto
          rw [hP' ha'] at ha
          have : b = p := by
            rcases ha' with rfl | rfl
            · exact eq_of_adj_leaf hab.symm h.left
            · exact eq_of_adj_leaf hab.symm h.right
          rwa [this]
      · have hb : b = T.leaf x ∨ b = T.leaf y := by tauto
        rw [hP' hb]
        have : a = p := by
          rcases hb with rfl | rfl
          · exact eq_of_adj_leaf hab h.left
          · exact eq_of_adj_leaf hab h.right
        rwa [← this]) w.1 hw
    exact (hP w.2).1 key

end Contract

/-- Contracting a common cherry keeps a common rooted subtree that contains both leaves of the cherry or none. -/
theorem CommonSubtree.contract (hc : T.CommonSubtree S B) {x y : X} {p : T.V} {p' : S.V} (h : T.IsCherry x y p)
    (h' : S.IsCherry x y p') (hxy : x ∈ B ↔ y ∈ B) :
    (PhyloTree.contract h).CommonSubtree (PhyloTree.contract h') {z | z.1 ∈ B} := by
  classical
  obtain ⟨u, v, u', v', huv, huv', hB, hB', φ, hφ, hadj, hroot, hleaf⟩ := hc
  obtain ⟨hu, hv⟩ := h.ne_of_side huv ((hB x).trans (hxy.trans (hB y).symm))
  obtain ⟨hu', hv'⟩ := h'.ne_of_side huv' ((hB' x).trans (hxy.trans (hB' y).symm))
  have hs := side_contract h hu hv
  have hs' := side_contract h' hu' hv'
  have hpx := h.mem_side_iff hu.1 hv.1
  have hpx' := h'.mem_side_iff hu'.1 hv'.1
  have hfix : ∀ w ∈ T.side u v, w ≠ T.leaf x ∧ w ≠ T.leaf y → φ w ≠ S.leaf x ∧ φ w ≠ S.leaf y := by
    have : ∀ z, ∀ w ∈ T.side u v, w ≠ T.leaf z → φ w ≠ S.leaf z := fun z w hw hne he => by
      have hz : z ∈ B := (hB' z).1 (he ▸ hφ.mapsTo hw)
      exact hne (hφ.injOn hw ((hB z).2 hz) (he.trans (hleaf z hz).symm))
    exact fun w hw hne => ⟨this x w hw hne.1, this y w hw hne.2⟩
  let ψ : (PhyloTree.contract h).V → (PhyloTree.contract h').V := fun w =>
    if hw : φ w.1 ≠ S.leaf x ∧ φ w.1 ≠ S.leaf y then ⟨φ w.1, hw⟩ else ⟨p', h'.leaf_ne x, h'.leaf_ne y⟩
  have hψ : ∀ w : (PhyloTree.contract h).V, w.1 ∈ T.side u v → (ψ w).1 = φ w.1 := fun w hw =>
    congrArg Subtype.val (dite_eq_left (hfix _ hw w.2))
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨u', hu'⟩, ⟨v', hv'⟩, huv, huv', ?_, ?_, ψ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z
    rw [hs]
    by_cases hz : z.1 = x
    · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hz
      rw [contract_leaf_self, hpx, hB]; rfl
    · rw [contract_leaf_of_ne h hz, hB]; rfl
  · intro z
    rw [hs']
    by_cases hz : z.1 = x
    · obtain rfl : z = ⟨x, h'.ne⟩ := Subtype.ext hz
      rw [contract_leaf_self, hpx', hB']; rfl
    · rw [contract_leaf_of_ne h' hz, hB']; rfl
  · intro w hw
    rw [hs] at hw
    rw [hs', hψ w hw]
    exact hφ.mapsTo hw
  · intro a ha b hb hab
    rw [hs] at ha hb
    have := congrArg Subtype.val hab
    rw [hψ a ha, hψ b hb] at this
    exact Subtype.ext (hφ.injOn ha hb this)
  · intro w hw
    rw [hs'] at hw
    obtain ⟨a, ha, haw⟩ := hφ.surjOn hw
    have ha' : a ≠ T.leaf x ∧ a ≠ T.leaf y := by
      constructor
      · rintro rfl; exact w.2.1 (haw.symm.trans (hleaf x ((hB x).1 ha)))
      · rintro rfl; exact w.2.2 (haw.symm.trans (hleaf y ((hB y).1 ha)))
    exact ⟨⟨a, ha'⟩, (hs _).2 ha, Subtype.ext ((hψ ⟨a, ha'⟩ ha).trans haw)⟩
  · intro a ha b hb
    rw [hs] at ha hb
    rw [contract_adj, contract_adj, hψ a ha, hψ b hb]
    exact hadj _ ha _ hb
  · exact Subtype.ext ((hψ ⟨u, hu⟩ self_mem_side).trans hroot)
  · intro z hz
    have hz : z.1 ∈ B := hz
    apply Subtype.ext
    by_cases hzx : z.1 = x
    · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hzx
      have hxA := (hB x).2 hz
      have hpA := hpx.2 hxA
      rw [hψ _ (by rw [contract_leaf_self]; exact hpA), contract_leaf_self, contract_leaf_self]
      refine eq_of_adj_leaf ?_ h'.left
      rw [← hleaf x hz]
      exact (hadj _ hpA _ hxA).1 h.left
    · have hzA := (hB z).2 hz
      rw [hψ _ (by rw [contract_leaf_of_ne h hzx]; exact hzA), contract_leaf_of_ne h hzx, contract_leaf_of_ne h' hzx]
      exact hleaf _ hz

/-- If there are more leaves than common rooted subtrees, the trees have a common cherry, and after contracting it they
are still composed of `m` common rooted subtrees. -/
theorem ComposedOf.exists_contract [Fintype X] {m : ℕ} (hc : T.ComposedOf S m) (hX : m < Fintype.card X) :
    ∃ (x y : X) (p : T.V) (p' : S.V) (h : T.IsCherry x y p) (h' : S.IsCherry x y p'),
      (PhyloTree.contract h).ComposedOf (PhyloTree.contract h') m := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨a, b, hab, hcab⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simpa using hX)
  obtain ⟨x, y, p, p', h, h', hx, hy⟩ := (hc a).exists_isCherry hab rfl hcab.symm
  refine ⟨x, y, p, p', h, h', fun z => c z.1, fun z => (hc z.1).contract h h' ?_⟩
  have hx : c x = c a := hx
  have hy : c y = c a := hy
  change c x = c z.1 ↔ c y = c z.1
  rw [hx, hy]

end Parsimony.PhyloTree
