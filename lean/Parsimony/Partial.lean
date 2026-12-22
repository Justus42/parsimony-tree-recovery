module

public import Parsimony.OneChange
public import Mathlib.Data.Fintype.Option

/-!
# Leaves without a state, and the message that a leaf receives

A partial character gives every leaf a state or `none`, "no demand". Its score is the least changing number
of a map that meets all demands. Now *every* cherry can be contracted (`partialScore_contract`): the new leaf
gets the state `join` of the two old ones, and a change is counted if they `clash`. This is Fitch's
algorithm, one step per cherry.

The rest of the tree answers a leaf `j` with a message (`exists_isMessage`): a state that `j` should have in
order not to cost a change, or `none` if both states are equally good.
-/

@[expose] public section

namespace Parsimony

/-- Fitch's rule for the state of a vertex above two subtrees. -/
def join : Option Bool → Option Bool → Option Bool
  | none, s => s
  | some a, none => some a
  | some a, some b => if a = b then some a else none

/-- Fitch's rule for the cost of a vertex above two subtrees: 1 for two different states, otherwise 0. -/
def clash : Option Bool → Option Bool → ℕ
  | some a, some b => if a = b then 0 else 1
  | _, _ => 0

theorem join_comm : ∀ r s, join r s = join s r := by decide

theorem clash_comm : ∀ r s, clash r s = clash s r := by decide

@[simp] theorem clash_none_right : ∀ r, clash r none = 0 := by decide

/-- The three subtrees around a vertex may be joined in any order. -/
theorem clash_join : ∀ m r s, clash r s + clash m (join r s) = clash m s + clash (join m s) r := by decide

/-- A message is determined by what it costs. -/
theorem eq_of_clash_eq : ∀ m m' : Option Bool, (∀ r, clash m r = clash m' r) → m = m' := by decide

/-- If the vertex `c` above the leaves `a`, `b` deviates from Fitch's rule, it costs at least 1 more. -/
theorem clash_add_one_le {r s : Option Bool} {a b c d : Bool} (hr : ∀ e, r = some e → a = e)
    (hs : ∀ e, s = some e → b = e) (hj : join r s = some d) (hc : c ≠ d) :
    clash r s + 1 ≤ (if c = a then 0 else 1) + (if c = b then 0 else 1) := by
  rcases r with _ | r <;> rcases s with _ | s
  · simp [join] at hj
  · obtain rfl := hs s rfl
    obtain rfl : b = d := by simpa [join] using hj
    simp [clash, hc]
  · obtain rfl := hr r rfl
    obtain rfl : a = d := by simpa [join] using hj
    simp [clash, hc]
  · obtain rfl := hs s rfl
    obtain rfl := hr r rfl
    by_cases hab : a = b
    · subst hab
      obtain rfl : a = d := by simpa [join] using hj
      simp [clash, hc]
    · simp [join, hab] at hj

namespace PhyloTree

variable {X : Type*} (T : PhyloTree X)

/-- `g` meets all demands of the partial character `f`. -/
def Meets (f : X → Option Bool) (g : T.V → Bool) : Prop :=
  ∀ x b, f x = some b → g (T.leaf x) = b

/-- The least changing number of a map that meets all demands of `f`. -/
noncomputable def partialScore (f : X → Option Bool) : ℕ :=
  sInf {m | ∃ g, T.Meets f g ∧ T.changes g = m}

variable {T}

theorem partialScore_le {f : X → Option Bool} {g : T.V → Bool} (h : T.Meets f g) :
    T.partialScore f ≤ T.changes g :=
  Nat.sInf_le ⟨g, h, rfl⟩

variable (T)

theorem exists_changes_eq_partialScore (f : X → Option Bool) :
    ∃ g, T.Meets f g ∧ T.changes g = T.partialScore f :=
  Nat.sInf_mem (s := {m | ∃ g, T.Meets f g ∧ T.changes g = m})
    (let ⟨g, hg⟩ := T.exists_isExtension fun x => (f x).getD true
     ⟨_, g, fun x b hb => (hg x).trans (by simp [hb]), rfl⟩)

/-- If every leaf has a state, this is the score. -/
theorem partialScore_some (f : Character X) : T.partialScore (fun x => some (f x)) = T.score f := by
  have : ∀ g, T.Meets (fun x => some (f x)) g ↔ T.IsExtension f g := fun g =>
    ⟨fun h x => h x _ rfl, fun h x b hb => (h x).trans (Option.some.inj hb)⟩
  simp only [partialScore, score, this]

variable {T}

open Classical in
/-- Changing the state of one leaf costs at most one change. -/
theorem changes_update_leaf_le (g : T.V → Bool) (x : X) (c : Bool) :
    T.changes (Function.update g (T.leaf x) c) ≤ T.changes g + 1 := by
  have hsub : T.changeSet (Function.update g (T.leaf x) c) ⊆
      T.changeSet g ∪ {e | ∃ q, T.graph.Adj q (T.leaf x) ∧ e = s(q, T.leaf x)} := by
    rintro _ ⟨u, v, rfl, huv, hne⟩
    by_cases hu : u = T.leaf x
    · subst hu; exact .inr ⟨v, huv.symm, Sym2.eq_swap⟩
    by_cases hv : v = T.leaf x
    · subst hv; exact .inr ⟨u, huv, rfl⟩
    · left
      rw [Function.update_of_ne hu, Function.update_of_ne hv] at hne
      exact mem_changeSet.2 ⟨huv, hne⟩
  have h1 : ({e | ∃ q, T.graph.Adj q (T.leaf x) ∧ e = s(q, T.leaf x)} : Set (Sym2 T.V)).ncard ≤ 1 := by
    refine (Set.ncard_le_one_iff (Set.toFinite _)).2 ?_
    rintro _ _ ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
    rw [eq_of_adj_leaf hq hq']
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  simp only [changes]
  omega

section Contract

variable {x y : X} {p : T.V} (h : T.IsCherry x y p)
include h

/-- The changing number, split into the two edges of a cherry and the rest. -/
theorem changes_contract (g : T.V → Bool) :
    T.changes g = (contract h).changes (fun v => g v.1) +
      (if g p = g (T.leaf x) then 0 else 1) + (if g p = g (T.leaf y) then 0 else 1) := by
  classical
  have hval : Function.Injective (Sym2.map (Subtype.val : (contract h).V → T.V)) :=
    Sym2.map.injective Subtype.val_injective
  let E : X → Set (Sym2 T.V) := fun z => {e | e = s(p, T.leaf z) ∧ g p ≠ g (T.leaf z)}
  have hE : ∀ z, (E z).ncard = if g p = g (T.leaf z) then 0 else 1 := fun z => by
    by_cases hz : g p = g (T.leaf z) <;> simp [E, hz]
  let A := Sym2.map (Subtype.val : (contract h).V → T.V) '' (contract h).changeSet (fun v => g v.1)
  have hA : A.ncard = (contract h).changes (fun v => g v.1) := Set.ncard_image_of_injective _ hval
  have hAE : ∀ z, z = x ∨ z = y → Disjoint A (E z) := fun z hz => by
    rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨he, -⟩
    induction e with | _ a b =>
    have ha := a.2
    have hb := b.2
    change s(a.1, b.1) = s(p, T.leaf z) at he
    rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h2, -⟩ <;> rcases hz with rfl | rfl <;> tauto
  have hEE : Disjoint (E x) (E y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨rfl, -⟩ ⟨he, -⟩
    exact h.leaf_ne_leaf (Sym2.congr_right.1 he)
  have hU : T.changeSet g = A ∪ E x ∪ E y := by
    ext e
    constructor
    · rintro ⟨u, v, rfl, huv, hne⟩
      have key : ∀ u v, T.graph.Adj u v → g u ≠ g v → v = T.leaf x ∨ v = T.leaf y →
          s(u, v) ∈ E x ∪ E y := by
        rintro u v huv hne (rfl | rfl)
        · obtain rfl := eq_of_adj_leaf huv h.left; exact .inl ⟨rfl, hne⟩
        · obtain rfl := eq_of_adj_leaf huv h.right; exact .inr ⟨rfl, hne⟩
      rw [Set.union_assoc]
      by_cases hv : v = T.leaf x ∨ v = T.leaf y
      · exact .inr (key u v huv hne hv)
      by_cases hu : u = T.leaf x ∨ u = T.leaf y
      · exact .inr (Sym2.eq_swap ▸ key v u huv.symm hne.symm hu)
      push Not at hu hv
      exact .inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_changeSet.2 ⟨huv, hne⟩, rfl⟩
    · rintro ((⟨_, ⟨a, b, rfl, hab, hne⟩, rfl⟩ | ⟨rfl, hne⟩) | ⟨rfl, hne⟩)
      · exact mem_changeSet.2 ⟨hab, hne⟩
      · exact mem_changeSet.2 ⟨h.left, hne⟩
      · exact mem_changeSet.2 ⟨h.right, hne⟩
  rw [changes, hU, Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨hAE y (.inr rfl), hEE⟩)
    (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq (hAE x (.inl rfl)) (Set.toFinite _)
    (Set.toFinite _), hA, hE, hE]

omit h in
/-- The states after contracting the cherry `x`, `y`. -/
def joinAt [DecidableEq X] (f : X → Option Bool) (x y : X) (z : {z : X // z ≠ y}) : Option Bool :=
  if z.1 = x then join (f x) (f y) else f z.1

/-- **Fitch's step**: contracting a cherry. -/
theorem partialScore_contract [DecidableEq X] (f : X → Option Bool) :
    T.partialScore f = clash (f x) (f y) + (contract h).partialScore (joinAt f x y) := by
  classical
  have hP : (contract h).leaf ⟨x, h.ne⟩ = ⟨p, h.leaf_ne x, h.leaf_ne y⟩ :=
    Subtype.ext (contract_leaf_self h)
  have hz : ∀ z : {z : X // z ≠ y}, z.1 ≠ x → ((contract h).leaf z).1 = T.leaf z.1 :=
    fun z hz => contract_leaf_of_ne h hz
  apply le_antisymm
  · obtain ⟨g, hg, hc⟩ := (contract h).exists_changes_eq_partialScore (joinAt f x y)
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
    have h1 := partialScore_le hG
    rw [changes_contract h, funext hGv, hc, hGx, hGy, hGp] at h1
    have h2 : ∀ (r s : Option Bool) (c : Bool), (∀ b, join r s = some b → c = b) →
        (if c = r.getD c then 0 else 1) + (if c = s.getD c then 0 else 1) = clash r s := by decide
    have := h2 _ _ _ hcj
    omega
  · obtain ⟨G, hG, hc⟩ := T.exists_changes_eq_partialScore f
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
      have h1 := partialScore_le hm
      have h2 : ∀ (r s : Option Bool) (c a b : Bool), (∀ d, r = some d → a = d) →
          (∀ d, s = some d → b = d) →
          clash r s ≤ (if c = a then 0 else 1) + (if c = b then 0 else 1) := by decide
      have := h2 _ _ (G p) _ _ hx hy
      omega
    · push Not at hj
      obtain ⟨b, hb, hne⟩ := hj
      have hm : (contract h).Meets (joinAt f x y)
          (Function.update (fun v => G v.1) ((contract h).leaf ⟨x, h.ne⟩) b) := fun z d hd => by
        by_cases hzx : z.1 = x
        · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hzx
          rw [Function.update_self]
          exact Option.some.inj (hb.symm.trans (by simpa [joinAt] using hd))
        · rw [Function.update_of_ne ((contract h).leaf_injective.ne fun e => hzx (congrArg Subtype.val e))]
          rw [hz z hzx]; exact hG _ _ (by simpa [joinAt, hzx] using hd)
      have h1 := (partialScore_le hm).trans (changes_update_leaf_le _ _ _)
      have := clash_add_one_le hx hy hb hne
      omega

end Contract

/-- A tree with exactly two leaves is one edge. -/
theorem partialScore_of_card_eq_two [Fintype X] (hX : Fintype.card X = 2) {x y : X} (hne : x ≠ y)
    (f : X → Option Bool) : T.partialScore f = clash (f x) (f y) := by
  classical
  have := Fintype.ofFinite T.V
  have hV := card_vertices (T := T) hX.ge
  rw [Nat.card_eq_fintype_card] at hV
  have hb : Function.Bijective T.leaf :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨T.leaf_injective, by omega⟩
  have hXc : ∀ z, z = x ∨ z = y := fun z => by
    by_contra hcon
    push Not at hcon
    have h3 : ({x, y, z} : Finset X).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hne, hcon.1.symm, hcon.2.symm, rfl⟩
    have := Finset.card_le_univ ({x, y, z} : Finset X)
    omega
  have : Nontrivial X := ⟨x, y, hne⟩
  have hadj : T.graph.Adj (T.leaf x) (T.leaf y) := by
    obtain ⟨w, hw⟩ := T.exists_adj_leaf y
    obtain ⟨z, rfl⟩ := hb.2 w
    rcases hXc z with rfl | rfl
    · exact hw
    · exact (hw.ne rfl).elim
  have hch : ∀ g, T.changes g = if g (T.leaf x) = g (T.leaf y) then 0 else 1 := fun g => by
    have : T.changeSet g = {e | e = s(T.leaf x, T.leaf y) ∧ g (T.leaf x) ≠ g (T.leaf y)} := by
      ext e
      constructor
      · rintro ⟨u, v, rfl, huv, hguv⟩
        obtain ⟨a, rfl⟩ := hb.2 u
        obtain ⟨b, rfl⟩ := hb.2 v
        rcases hXc a with rfl | rfl <;> rcases hXc b with rfl | rfl
        exacts [(hguv rfl).elim, ⟨rfl, hguv⟩, ⟨Sym2.eq_swap, hguv.symm⟩, (hguv rfl).elim]
      · rintro ⟨rfl, hg⟩; exact mem_changeSet.2 ⟨hadj, hg⟩
    rw [changes, this]
    by_cases hz : g (T.leaf x) = g (T.leaf y) <;> simp [hz]
  apply le_antisymm
  · let c := (f x).getD ((f y).getD true)
    obtain ⟨g, hg⟩ := T.exists_isExtension fun z => (f z).getD c
    refine (partialScore_le (g := g) fun z b hb => (hg z).trans (by simp [hb])).trans ?_
    rw [hch, hg, hg]
    have : ∀ r s : Option Bool, (if r.getD (r.getD (s.getD true)) = s.getD (r.getD (s.getD true))
        then 0 else 1) ≤ clash r s := by decide
    exact this _ _
  · obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore f
    rw [← hc, hch]
    have : ∀ (r s : Option Bool) (a b : Bool), (∀ d, r = some d → a = d) → (∀ d, s = some d → b = d) →
        clash r s ≤ if a = b then 0 else 1 := by decide
    exact this _ _ _ _ (hg x) (hg y)

section Message

variable [DecidableEq X]

/-- `m` is the **message** that the leaf `j` receives from the rest of the tree: whatever state `j` has, it
costs one change more than no state exactly if it clashes with `m`. The state of `j` itself plays no role. -/
def IsMessage (T : PhyloTree X) (f : X → Option Bool) (j : X) (m : Option Bool) : Prop :=
  ∀ r, T.partialScore (Function.update f j r) = T.partialScore (Function.update f j none) + clash m r

theorem exists_isMessage (T : PhyloTree X) (f : X → Option Bool) (j : X) : ∃ m, T.IsMessage f j m := by
  classical
  have hle : ∀ r, T.partialScore (Function.update f j none) ≤ T.partialScore (Function.update f j r) :=
    fun r => by
      obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore (Function.update f j r)
      refine hc ▸ partialScore_le fun z b hb => ?_
      by_cases hz : z = j
      · subst hz; simp at hb
      · exact hg z b (by simpa [Function.update_of_ne hz] using hb)
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore (Function.update f j none)
  have hge : ∀ b, T.partialScore (Function.update f j (some b)) ≤
      T.partialScore (Function.update f j none) + if b = g (T.leaf j) then 0 else 1 := fun b => by
    have hm : T.Meets (Function.update f j (some b)) (Function.update g (T.leaf j) b) := fun z d hd => by
      by_cases hz : z = j
      · subst hz; simpa using hd
      · rw [Function.update_of_ne (T.leaf_injective.ne hz)]
        exact hg z d (by simpa [Function.update_of_ne hz] using hd)
    split_ifs with hb
    · subst hb
      rw [Function.update_eq_self] at hm
      exact hc ▸ partialScore_le hm
    · exact hc ▸ (partialScore_le hm).trans (changes_update_leaf_le _ _ _)
  let b := g (T.leaf j)
  have h1 := hge b
  have h2 := hge !b
  have h3 := hle (some b)
  have h4 := hle (some !b)
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right (by simp [b])] at h2
  by_cases h5 : T.partialScore (Function.update f j (some !b)) = T.partialScore (Function.update f j none)
  · refine ⟨none, fun r => ?_⟩
    rcases r with _ | r
    · simp
    rcases eq_or_ne r b with rfl | hr
    · simp only [clash]; omega
    · obtain rfl : r = !b := by revert hr; cases r <;> cases b <;> decide
      simp only [clash]; omega
  · refine ⟨some b, fun r => ?_⟩
    rcases r with _ | r
    · simp
    rcases eq_or_ne r b with rfl | hr
    · simp only [clash, ite_true]; omega
    · obtain rfl : r = !b := by revert hr; cases r <;> cases b <;> decide
      simp only [clash]
      rw [ite_eq_right (by simp)]; omega

/-- The message that the leaf `j` receives. -/
noncomputable def message (T : PhyloTree X) (f : X → Option Bool) (j : X) : Option Bool :=
  (T.exists_isMessage f j).choose

theorem partialScore_update (f : X → Option Bool) (j : X) (r : Option Bool) :
    T.partialScore (Function.update f j r) =
      T.partialScore (Function.update f j none) + clash (T.message f j) r :=
  (T.exists_isMessage f j).choose_spec r

theorem IsMessage.eq {f : X → Option Bool} {j : X} {m : Option Bool} (h : T.IsMessage f j m) :
    T.message f j = m :=
  eq_of_clash_eq _ _ fun r => by
    have h1 := T.partialScore_update f j r
    have h2 := h r
    omega

/-- The state of `j` itself plays no role. -/
theorem message_update_self (f : X → Option Bool) (j : X) (r : Option Bool) :
    T.message (Function.update f j r) j = T.message f j :=
  IsMessage.eq fun s => by
    rw [Function.update_idem, Function.update_idem]; exact T.partialScore_update f j s

section Contract

variable {x y : X} {p : T.V} (h : T.IsCherry x y p)

theorem joinAt_update_of_ne (f : X → Option Bool) {j : X} (hx : j ≠ x) (hy : j ≠ y) (r : Option Bool) :
    joinAt (Function.update f j r) x y = Function.update (joinAt f x y) ⟨j, hy⟩ r := by
  ext1 z
  by_cases hz : z = ⟨j, hy⟩
  · subst hz; simp [joinAt, hx]
  · have hzj : z.1 ≠ j := fun e => hz (Subtype.ext e)
    simp [joinAt, Function.update_of_ne hz, Function.update_of_ne hzj, Function.update_of_ne hx.symm,
      Function.update_of_ne hy.symm]

theorem joinAt_update_left (hne : x ≠ y) (f : X → Option Bool) (r : Option Bool) :
    joinAt (Function.update f x r) x y = Function.update (joinAt f x y) ⟨x, hne⟩ (join r (f y)) := by
  ext1 z
  by_cases hz : z = ⟨x, hne⟩
  · subst hz; simp [joinAt, Function.update_of_ne hne.symm]
  · have hzj : z.1 ≠ x := fun e => hz (Subtype.ext e)
    simp [joinAt, Function.update_of_ne hz, hzj]

theorem joinAt_update_right (hne : x ≠ y) (f : X → Option Bool) (r : Option Bool) :
    joinAt (Function.update f y r) x y = Function.update (joinAt f x y) ⟨x, hne⟩ (join (f x) r) := by
  ext1 z
  by_cases hz : z = ⟨x, hne⟩
  · subst hz; simp [joinAt, Function.update_of_ne hne]
  · have hzj : z.1 ≠ x := fun e => hz (Subtype.ext e)
    simp [joinAt, Function.update_of_ne hz, hzj, Function.update_of_ne z.2]

include h

/-- Leaves outside the cherry receive the same message as before. -/
theorem message_contract (f : X → Option Bool) {j : X} (hx : j ≠ x) (hy : j ≠ y) :
    T.message f j = (contract h).message (joinAt f x y) ⟨j, hy⟩ :=
  IsMessage.eq fun r => by
    rw [partialScore_contract h, partialScore_contract h, joinAt_update_of_ne f hx hy,
      joinAt_update_of_ne f hx hy, partialScore_update, Function.update_of_ne hx.symm,
      Function.update_of_ne hy.symm, Function.update_of_ne hx.symm, Function.update_of_ne hy.symm]
    omega

/-- A leaf of the cherry receives the message to the new leaf, joined with the state of the other one. -/
theorem message_left (f : X → Option Bool) :
    T.message f x = join ((contract h).message (joinAt f x y) ⟨x, h.ne⟩) (f y) :=
  IsMessage.eq fun r => by
    rw [partialScore_contract h, partialScore_contract h, joinAt_update_left h.ne,
      joinAt_update_left h.ne, partialScore_update, partialScore_update (r := join none (f y)),
      Function.update_self, Function.update_self, Function.update_of_ne h.ne.symm,
      Function.update_of_ne h.ne.symm]
    have h1 := clash_join ((contract h).message (joinAt f x y) ⟨x, h.ne⟩) r (f y)
    have h2 := clash_join ((contract h).message (joinAt f x y) ⟨x, h.ne⟩) none (f y)
    simp only [clash_none_right] at h2
    omega

theorem message_right (f : X → Option Bool) :
    T.message f y = join ((contract h).message (joinAt f x y) ⟨x, h.ne⟩) (f x) :=
  IsMessage.eq fun r => by
    rw [partialScore_contract h, partialScore_contract h, joinAt_update_right h.ne,
      joinAt_update_right h.ne, partialScore_update, partialScore_update (r := join (f x) none),
      Function.update_self, Function.update_self, Function.update_of_ne h.ne,
      Function.update_of_ne h.ne]
    have h1 := clash_join ((contract h).message (joinAt f x y) ⟨x, h.ne⟩) r (f x)
    have h2 := clash_join ((contract h).message (joinAt f x y) ⟨x, h.ne⟩) none (f x)
    simp only [clash_none_right] at h2
    rw [join_comm (f x) r, join_comm (f x) none, clash_comm (f x) r, clash_comm (f x) none]
    omega

end Contract

/-- With two leaves, each receives the state of the other. -/
theorem message_of_card_eq_two [Fintype X] (hX : Fintype.card X = 2) {x y : X} (hne : x ≠ y)
    (f : X → Option Bool) : T.message f x = f y :=
  IsMessage.eq fun r => by
    rw [partialScore_of_card_eq_two hX hne, partialScore_of_card_eq_two hX hne, Function.update_self,
      Function.update_self, Function.update_of_ne hne.symm, clash_comm r, clash_comm none]
    simp

end Message

end PhyloTree

end Parsimony
