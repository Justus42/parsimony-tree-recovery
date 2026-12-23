module

public import Parsimony.Separate

/-!
# The score of a tree with a demand at an edge

Hang something onto the edge between `a` and `b`. If it asks for the state `c` at its root, it costs one more change
exactly if neither `a` nor `b` has the state `c`. `edgeScore a b f r` is the least total cost, for the demand `r` at this
edge and the partial character `f` at the leaves. Cherries away from the edge can be contracted
(`edgeScore_contract`), and an edge at a leaf is read off from `partialScore` (`edgeScore_leaf`).
-/

@[expose] public section

namespace Parsimony

/-- What the demand `r` costs at an edge whose ends have the states `a` and `b`. -/
def gap : Option Bool → Bool → Bool → ℕ
  | none, _, _ => 0
  | some c, a, b => if a = c ∨ b = c then 0 else 1

theorem gap_comm : ∀ r a b, gap r a b = gap r b a := by decide

namespace PhyloTree

variable {X : Type*} (T : PhyloTree X)

/-- The least changing number with an additional demand at the edge between `a` and `b`. -/
noncomputable def edgeScore (a b : T.V) (f : X → Option Bool) (r : Option Bool) : ℕ :=
  sInf {m | ∃ g, T.Meets f g ∧ T.changes g + gap r (g a) (g b) = m}

variable {T}

theorem edgeScore_le {a b : T.V} {f : X → Option Bool} {r : Option Bool} {g : T.V → Bool} (h : T.Meets f g) :
    T.edgeScore a b f r ≤ T.changes g + gap r (g a) (g b) :=
  Nat.sInf_le ⟨g, h, rfl⟩

theorem exists_eq_edgeScore (a b : T.V) (f : X → Option Bool) (r : Option Bool) :
    ∃ g, T.Meets f g ∧ T.changes g + gap r (g a) (g b) = T.edgeScore a b f r :=
  Nat.sInf_mem (s := {m | ∃ g, T.Meets f g ∧ T.changes g + gap r (g a) (g b) = m})
    (let ⟨g, hg, _⟩ := T.exists_changes_eq_partialScore f
     ⟨_, g, hg, rfl⟩)

theorem edgeScore_none (a b : T.V) (f : X → Option Bool) : T.edgeScore a b f none = T.partialScore f := by
  simp [edgeScore, partialScore, gap]

theorem edgeScore_comm (a b : T.V) (f : X → Option Bool) (r : Option Bool) :
    T.edgeScore a b f r = T.edgeScore b a f r := by
  simp only [edgeScore, gap_comm r]

open Classical in
/-- Changing the state of one leaf affects only its edge. -/
theorem changes_update_leaf (g : T.V → Bool) {x : X} {q : T.V} (hq : T.graph.Adj q (T.leaf x)) (c : Bool) :
    T.changes (Function.update g (T.leaf x) c) + (if g q = g (T.leaf x) then 0 else 1) =
      T.changes g + if g q = c then 0 else 1 := by
  have key : ∀ g : T.V → Bool, T.changes g = (T.changeSet g \ {s(q, T.leaf x)}).ncard +
      if g q = g (T.leaf x) then 0 else 1 := fun g => by
    by_cases h : g q = g (T.leaf x)
    · have : s(q, T.leaf x) ∉ T.changeSet g := fun hm => (mem_changeSet.1 hm).2 h
      rw [Set.sdiff_singleton_eq_self this, ite_eq_left h]; rfl
    · have : s(q, T.leaf x) ∈ T.changeSet g := mem_changeSet.2 ⟨hq, h⟩
      rw [ite_eq_right h, Set.ncard_sdiff_singleton_add_one this (Set.toFinite _)]; rfl
  have hs : T.changeSet (Function.update g (T.leaf x) c) \ {s(q, T.leaf x)} =
      T.changeSet g \ {s(q, T.leaf x)} := by
    ext e
    induction e with | _ u v =>
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_changeSet]
    refine and_congr_left fun hne => and_congr_right fun huv => ?_
    have hu : u ≠ T.leaf x := by rintro rfl; exact hne (by rw [eq_of_adj_leaf hq huv.symm, Sym2.eq_swap])
    have hv : v ≠ T.leaf x := by rintro rfl; exact hne (by rw [eq_of_adj_leaf hq huv])
    rw [Function.update_of_ne hu, Function.update_of_ne hv]
  rw [key (Function.update g (T.leaf x) c), key g, hs, Function.update_self,
    Function.update_of_ne hq.ne]
  omega

/-- Changing the state of one leaf costs at most one change, also with a demand at an edge. -/
theorem cost_update_leaf_le (g : T.V → Bool) (x : X) (c : Bool) {a b : T.V} (hab : T.graph.Adj a b) (r : Option Bool) :
    letI := Classical.decEq T.V
    T.changes (Function.update g (T.leaf x) c) +
      gap r (Function.update g (T.leaf x) c a) (Function.update g (T.leaf x) c b) ≤
      T.changes g + gap r (g a) (g b) + 1 := by
  classical
  have h2 : ∀ (r : Option Bool) (c gx gq : Bool), (if gq = c then 0 else 1) + gap r c gq ≤
      (if gq = gx then 0 else 1) + gap r gx gq + 1 := by decide
  by_cases ha : a = T.leaf x
  · subst ha
    have hb : b ≠ T.leaf x := hab.ne'
    have h1 := changes_update_leaf g hab.symm c
    have := h2 r c (g (T.leaf x)) (g b)
    simp only [Function.update_self, Function.update_of_ne hb]
    omega
  by_cases hb : b = T.leaf x
  · subst hb
    have h1 := changes_update_leaf g hab c
    have := h2 r c (g (T.leaf x)) (g a)
    simp only [Function.update_self, Function.update_of_ne ha]
    rw [gap_comm r (g a), gap_comm r (g a)]
    omega
  · have := changes_update_leaf_le g x c
    simp only [Function.update_of_ne ha, Function.update_of_ne hb]
    convert Nat.add_le_add_right this (gap r (g a) (g b)) using 1
    omega

/-- **An edge at a leaf.** The demand is joined to the demand of the leaf. -/
theorem edgeScore_leaf [DecidableEq X] {x : X} {q : T.V} (hq : T.graph.Adj q (T.leaf x)) (f : X → Option Bool)
    (r : Option Bool) :
    T.edgeScore (T.leaf x) q f r = clash (f x) r + T.partialScore (Function.update f x (join (f x) r)) := by
  classical
  have hne : q ≠ T.leaf x := hq.ne
  apply le_antisymm
  · obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore (Function.update f x (join (f x) r))
    have hgx : ∀ d, join (f x) r = some d → g (T.leaf x) = d := fun d hd => hg x d (by simpa using hd)
    let e := (f x).getD (g (T.leaf x))
    have hm : T.Meets f (Function.update g (T.leaf x) e) := fun z d hd => by
      by_cases hz : z = x
      · subst hz; simp [e, hd]
      · rw [Function.update_of_ne (T.leaf_injective.ne hz)]
        exact hg z d (by rwa [Function.update_of_ne hz])
    have h1 := edgeScore_le (a := T.leaf x) (b := q) (r := r) hm
    have h2 := changes_update_leaf g hq e
    rw [Function.update_self, Function.update_of_ne hne] at h1
    have h3 : ∀ (s r : Option Bool) (gx gq : Bool), (∀ d, join s r = some d → gx = d) →
        (if gq = s.getD gx then 0 else 1) + gap r (s.getD gx) gq ≤ clash s r + if gq = gx then 0 else 1 := by decide
    have : (if g q = e then 0 else 1) + gap r e (g q) ≤ clash (f x) r + if g q = g (T.leaf x) then 0 else 1 :=
      h3 (f x) r (g (T.leaf x)) (g q) hgx
    change _ ≤ T.changes (Function.update g (T.leaf x) e) + gap r e (g q) at h1
    omega
  · obtain ⟨g, hg, hc⟩ := exists_eq_edgeScore (T.leaf x) q f r
    let e := (join (f x) r).getD (g q)
    have hm : T.Meets (Function.update f x (join (f x) r)) (Function.update g (T.leaf x) e) := fun z d hd => by
      by_cases hz : z = x
      · subst hz
        rw [Function.update_self] at hd
        simp [e, hd]
      · rw [Function.update_of_ne hz] at hd
        rw [Function.update_of_ne (T.leaf_injective.ne hz)]
        exact hg z d hd
    have h1 := partialScore_le hm
    have h2 := changes_update_leaf g hq e
    have h3 : ∀ (s r : Option Bool) (gx gq : Bool), (∀ d, s = some d → gx = d) →
        (if gq = (join s r).getD gq then 0 else 1) + clash s r ≤ (if gq = gx then 0 else 1) + gap r gx gq := by decide
    have : (if g q = e then 0 else 1) + clash (f x) r ≤
        (if g q = g (T.leaf x) then 0 else 1) + gap r (g (T.leaf x)) (g q) := h3 (f x) r (g (T.leaf x)) (g q) (hg x)
    omega

section Contract

variable {x y : X} {p : T.V} (h : T.IsCherry x y p)
include h

/-- **Fitch's step** for a cherry away from the edge with the demand. -/
theorem edgeScore_contract [DecidableEq X] {a b : (contract h).V} (hab : (contract h).graph.Adj a b)
    (f : X → Option Bool) (r : Option Bool) :
    T.edgeScore a.1 b.1 f r = clash (f x) (f y) + (contract h).edgeScore a b (joinAt f x y) r := by
  classical
  have hP : (contract h).leaf ⟨x, h.ne⟩ = ⟨p, h.leaf_ne x, h.leaf_ne y⟩ :=
    Subtype.ext (contract_leaf_self h)
  have hz : ∀ z : {z : X // z ≠ y}, z.1 ≠ x → ((contract h).leaf z).1 = T.leaf z.1 :=
    fun z hz => contract_leaf_of_ne h hz
  apply le_antisymm
  · obtain ⟨g, hg, hc⟩ := exists_eq_edgeScore a b (joinAt f x y) r
    let c := g ⟨p, h.leaf_ne x, h.leaf_ne y⟩
    let G : T.V → Bool := fun v =>
      if hv : v ≠ T.leaf x ∧ v ≠ T.leaf y then g ⟨v, hv⟩ else
        if v = T.leaf x then (f x).getD c else (f y).getD c
    have hGx : G (T.leaf x) = (f x).getD c := by simp [G]
    have hGy : G (T.leaf y) = (f y).getD c := by simp [G, h.leaf_ne_leaf.symm]
    have hGv : ∀ v : (contract h).V, G v.1 = g v := fun v =>
      dite_eq_left (c := v.1 ≠ T.leaf x ∧ v.1 ≠ T.leaf y) v.2
    have hGp : G p = c := hGv ⟨p, h.leaf_ne x, h.leaf_ne y⟩
    have hG : T.Meets f G := fun z b hb => by
      by_cases hzx : z = x
      · subst hzx; rw [hGx, hb]; rfl
      by_cases hzy : z = y
      · subst hzy; rw [hGy, hb]; rfl
      rw [← hz ⟨z, hzy⟩ hzx, hGv]
      exact hg _ _ (by simpa [joinAt, hzx] using hb)
    have hcj : ∀ b, join (f x) (f y) = some b → c = b := fun b hb => by
      have := hg ⟨x, h.ne⟩ b (by simpa [joinAt] using hb)
      rwa [hP] at this
    have h1 := edgeScore_le (a := a.1) (b := b.1) (r := r) hG
    rw [changes_contract h, funext hGv, hGx, hGy, hGp, hGv, hGv] at h1
    have h2 : ∀ (r s : Option Bool) (c : Bool), (∀ b, join r s = some b → c = b) →
        (if c = r.getD c then 0 else 1) + (if c = s.getD c then 0 else 1) = clash r s := by decide
    have := h2 _ _ _ hcj
    omega
  · obtain ⟨G, hG, hc⟩ := exists_eq_edgeScore a.1 b.1 f r
    rw [changes_contract h] at hc
    have hx := hG x
    have hy := hG y
    by_cases hj : ∀ b, join (f x) (f y) = some b → G p = b
    · have hm : (contract h).Meets (joinAt f x y) fun v => G v.1 := fun z b hb => by
        by_cases hzx : z.1 = x
        · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hzx
          rw [hP]; exact hj b (by simpa [joinAt] using hb)
        · change G ((contract h).leaf z).1 = b
          rw [hz z hzx]; exact hG _ _ (by simpa [joinAt, hzx] using hb)
      have h1 := edgeScore_le (a := a) (b := b) (r := r) hm
      have h2 : ∀ (r s : Option Bool) (c a b : Bool), (∀ d, r = some d → a = d) →
          (∀ d, s = some d → b = d) →
          clash r s ≤ (if c = a then 0 else 1) + (if c = b then 0 else 1) := by decide
      have := h2 _ _ (G p) _ _ hx hy
      omega
    · push Not at hj
      obtain ⟨d, hd, hne⟩ := hj
      have hm : (contract h).Meets (joinAt f x y)
          (Function.update (fun v => G v.1) ((contract h).leaf ⟨x, h.ne⟩) d) := fun z e he => by
        by_cases hzx : z.1 = x
        · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hzx
          rw [Function.update_self]
          exact Option.some.inj (hd.symm.trans (by simpa [joinAt] using he))
        · rw [Function.update_of_ne ((contract h).leaf_injective.ne fun e => hzx (congrArg Subtype.val e))]
          rw [hz z hzx]; exact hG _ _ (by simpa [joinAt, hzx] using he)
      have h1 := (edgeScore_le (a := a) (b := b) (r := r) hm)
      have h3 := cost_update_leaf_le (fun v : (contract h).V => G v.1) ⟨x, h.ne⟩ d hab r
      have h4 := clash_add_one_le hx hy hd hne
      have h5 := h1.trans (by convert h3)
      omega

end Contract

/-- A cherry that does not touch a given edge. -/
theorem exists_isCherry_edge [Fintype X] (hX : 3 ≤ Fintype.card X) {a b : T.V} (hab : T.graph.Adj a b) :
    ∃ x y p, T.IsCherry x y p ∧ (a ≠ T.leaf x ∧ a ≠ T.leaf y) ∧ (b ≠ T.leaf x ∧ b ≠ T.leaf y) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  by_cases ha : a ∈ Set.range T.leaf
  · obtain ⟨t, rfl⟩ := ha
    obtain ⟨x, y, p, h, hx, hy⟩ := exists_isCherry_ne n T hn t
    have hb := inner_of_adj_leaf hX hab.symm
    exact ⟨x, y, p, h, ⟨T.leaf_injective.ne hx.symm, T.leaf_injective.ne hy.symm⟩,
      fun e => hb ⟨_, e.symm⟩, fun e => hb ⟨_, e.symm⟩⟩
  by_cases hb : b ∈ Set.range T.leaf
  · obtain ⟨t, rfl⟩ := hb
    obtain ⟨x, y, p, h, hx, hy⟩ := exists_isCherry_ne n T hn t
    exact ⟨x, y, p, h, ⟨fun e => ha ⟨_, e.symm⟩, fun e => ha ⟨_, e.symm⟩⟩,
      T.leaf_injective.ne hx.symm, T.leaf_injective.ne hy.symm⟩
  obtain ⟨x, y, p, h⟩ := T.exists_isCherry hX
  exact ⟨x, y, p, h, ⟨fun e => ha ⟨_, e.symm⟩, fun e => ha ⟨_, e.symm⟩⟩,
    fun e => hb ⟨_, e.symm⟩, fun e => hb ⟨_, e.symm⟩⟩

end PhyloTree

end Parsimony
