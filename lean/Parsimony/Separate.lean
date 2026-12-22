module

public import Parsimony.Distribution

/-!
# Near every character there is one that separates two different trees

`Near T r f g`: the characters `f` and `g` differ by a character with score at most `r` on `T`. Then their scores on `T`
differ by at most `r`, and there are few such `g`.

`exists_near_ne`: if the trees `T` and `S` differ, then for every `f` some `g` with `Near S 9 f g` has
different scores on `T` and `S`. Common cherries are contracted. Then `T` has a cherry `x`, `y` that `S` does not have. The
score on `T` stays the same if `x` and `y` exchange their states. On `S` it does not, for suitable states of two
other subtrees. `View` keeps track of how characters on the contracted tree arise from characters on the
original one.
-/

@[expose] public section

namespace Parsimony

/-- Both characters together: the leaves in which they differ. -/
def tog {X : Type*} (f g : Character X) : Character X := fun x => xor (f x) (g x)

theorem tog_tog {X : Type*} (f g : Character X) : tog f (tog f g) = g := by
  ext1 x; simp [tog]

theorem tog_comm {X : Type*} (f g : Character X) : tog f g = tog g f := by
  ext1 x; simp [tog, Bool.xor_comm]

theorem tog_assoc {X : Type*} (f g h : Character X) : tog (tog f g) h = tog f (tog g h) := by
  ext1 x; simp [tog]

namespace PhyloTree

variable {X : Type*}

/-- The score is subadditive. -/
theorem score_tog_le (T : PhyloTree X) (f g : Character X) : T.score (tog f g) ≤ T.score f + T.score g := by
  obtain ⟨F, hF, hF'⟩ := T.exists_changes_eq_score f
  obtain ⟨G, hG, hG'⟩ := T.exists_changes_eq_score g
  have h : T.IsExtension (tog f g) fun v => xor (F v) (G v) := fun x => by simp [tog, hF x, hG x]
  refine (score_le h).trans ?_
  rw [← hF', ← hG']
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rintro _ ⟨u, v, rfl, huv, hne⟩
  by_cases h1 : F u = F v
  · right
    refine mem_changeSet.2 ⟨huv, fun h2 => hne ?_⟩
    simp only [h1, h2]
  · exact .inl (mem_changeSet.2 ⟨huv, h1⟩)

/-- `f` and `g` differ by a character with score at most `r`. -/
def Near (T : PhyloTree X) (r : ℕ) (f g : Character X) : Prop := T.score (tog f g) ≤ r

theorem Near.refl (T : PhyloTree X) (f : Character X) : T.Near 0 f f := by
  have : T.score (tog f f) = 0 := score_eq_zero_iff.2 fun x y => by simp [tog]
  exact this.le

theorem Near.trans {T : PhyloTree X} {r s : ℕ} {f g h : Character X} (h₁ : T.Near r f g) (h₂ : T.Near s g h) :
    T.Near (r + s) f h := by
  have : tog f h = tog (tog f g) (tog g h) := by rw [tog_assoc, tog_tog]
  rw [Near, this]
  exact (T.score_tog_le _ _).trans (Nat.add_le_add h₁ h₂)

theorem Near.mono {T : PhyloTree X} {r s : ℕ} {f g : Character X} (h : T.Near r f g) (hrs : r ≤ s) : T.Near s f g :=
  Nat.le_trans h hrs

theorem Near.score_le {T : PhyloTree X} {r : ℕ} {f g : Character X} (h : T.Near r f g) :
    T.score g ≤ T.score f + r ∧ T.score f ≤ T.score g + r := by
  have h1 := T.score_tog_le f (tog f g)
  have h2 := T.score_tog_le g (tog f g)
  rw [tog_tog] at h1
  rw [tog_comm f g, tog_tog] at h2
  rw [tog_comm g f] at h2
  have : T.score (tog f g) ≤ r := h
  omega

/-! ### Cherries of a contracted tree -/

/-- A cherry of the contracted tree that does not use the new leaf is a cherry of the original tree. -/
theorem IsCherry.of_contract {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p) {c d : {j : X // j ≠ y}}
    {q : (contract h).V} (hq : (contract h).IsCherry c d q) (hc : c.1 ≠ x) (hd : d.1 ≠ x) :
    T.IsCherry c.1 d.1 q.1 where
  ne e := hq.ne (Subtype.ext e)
  left := by have := hq.left; rwa [contract_adj, contract_leaf_of_ne h hc] at this
  right := by have := hq.right; rwa [contract_adj, contract_leaf_of_ne h hd] at this
  inner := by
    rintro ⟨z, hz⟩
    have hzx : z ≠ x := fun e => q.2.1 (by rw [← hz, e])
    have hzy : z ≠ y := fun e => q.2.2 (by rw [← hz, e])
    exact hq.inner ⟨⟨z, hzy⟩, Subtype.ext ((contract_leaf_of_ne h (z := ⟨z, hzy⟩) hzx).trans hz)⟩

/-- A cherry away from `x`, `y` stays a cherry. -/
theorem IsCherry.to_contract {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p) {c d : X} {q : T.V}
    (hq : T.IsCherry c d q) (hcx : c ≠ x) (hcy : c ≠ y) (hdx : d ≠ x) (hdy : d ≠ y) :
    ∃ q', (contract h).IsCherry ⟨c, hcy⟩ ⟨d, hdy⟩ q' := by
  let q' : (contract h).V := ⟨q, hq.leaf_ne x, hq.leaf_ne y⟩
  refine ⟨q', fun e => hq.ne (congrArg Subtype.val e), ?_, ?_, ?_⟩
  · rw [contract_adj, contract_leaf_of_ne h hcx]; exact hq.left
  · rw [contract_adj, contract_leaf_of_ne h hdx]; exact hq.right
  · rintro ⟨z, hz⟩
    have hz' : ((contract h).leaf z).1 = q := congrArg Subtype.val hz
    by_cases hzx : z.1 = x
    · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hzx
      rw [contract_leaf_self] at hz'
      subst hz'
      -- `p` would have the four neighbours `x`, `y`, `c`, `d`
      obtain ⟨r, hr⟩ := h.exists_third
      have e1 : T.leaf c ∈ ({r} : Set T.V) := hr ▸ ⟨hq.left, by
        simp [T.leaf_injective.eq_iff, hcx, hcy]⟩
      have e2 : T.leaf d ∈ ({r} : Set T.V) := hr ▸ ⟨hq.right, by
        simp [T.leaf_injective.eq_iff, hdx, hdy]⟩
      exact hq.leaf_ne_leaf ((Set.mem_singleton_iff.1 e1).trans (Set.mem_singleton_iff.1 e2).symm)
    · rw [contract_leaf_of_ne h hzx] at hz'
      exact hq.inner ⟨_, hz'⟩

/-- **A cherry that avoids a given leaf.** -/
theorem exists_isCherry_ne (n : ℕ) : ∀ {X : Type*} [Fintype X] (T : PhyloTree X), Fintype.card X = n + 3 →
    ∀ x : X, ∃ c d p, T.IsCherry c d p ∧ c ≠ x ∧ d ≠ x := by
  induction n with
  | zero =>
    intro X _ T hX x
    classical
    have h2 : (Finset.univ.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hX]
    obtain ⟨c, d, hne, he⟩ := Finset.card_eq_two.1 h2
    have hc : c ∈ Finset.univ.erase x := he ▸ by simp
    have hd : d ∈ Finset.univ.erase x := he ▸ by simp
    obtain ⟨p, hp⟩ := exists_isCherry_of_card_eq_three (T := T) hX hne
    exact ⟨c, d, p, hp, (Finset.mem_erase.1 hc).1, (Finset.mem_erase.1 hd).1⟩
  | succ n ih =>
    intro X _ T hX x
    classical
    obtain ⟨c, d, p, h⟩ := T.exists_isCherry (by omega)
    have key : ∀ {d : X} {p : T.V}, T.IsCherry x d p → ∃ c d p, T.IsCherry c d p ∧ c ≠ x ∧ d ≠ x := by
      intro d p h
      have := card_ne_add_one d
      obtain ⟨c', d', q, hq, h1, h2⟩ := ih (contract h) (by omega) ⟨x, h.ne⟩
      have h1 : c'.1 ≠ x := fun e => h1 (Subtype.ext e)
      have h2 : d'.1 ≠ x := fun e => h2 (Subtype.ext e)
      exact ⟨_, _, _, h.of_contract hq h1 h2, h1, h2⟩
    by_cases hc : c = x
    · subst hc; exact key h
    by_cases hd : d = x
    · subst hd; exact key h.symm
    exact ⟨c, d, p, h, hc, hd⟩

/-! ### Views -/

section View

variable {X₀ : Type*}

/-- The tree `S` on `X` arises from `S₀` by contracting cherries. A character `g` on the original tree becomes the
partial character `F g`, and `K g` changes are counted already. Changing `g` by `φ j` exchanges the
two states at the new leaf `j`. -/
structure View [DecidableEq X] (S₀ : PhyloTree X₀) (S : PhyloTree X) (F : Character X₀ → X → Option Bool)
    (φ : X → Character X₀) (K : Character X₀ → ℕ) : Prop where
  score_eq : ∀ g, S₀.score g = K g + S.partialScore (F g)
  zero : F (fun _ => false) = fun _ => some false
  F_tog : ∀ g j, F (tog g (φ j)) = Function.update (F g) j ((F g j).map not)
  K_tog : ∀ g j, K (tog g (φ j)) = K g
  color : ∀ g j, ∃ g' c, S₀.Near 1 g g' ∧ F g' = Function.update (F g) j (some c)

theorem View.base [DecidableEq X] (S : PhyloTree X) :
    View S S (fun g x => some (g x)) (fun j x => decide (x = j)) fun _ => 0 where
  score_eq g := by rw [partialScore_some, zero_add]
  zero := rfl
  F_tog g j := by
    ext1 x
    by_cases h : x = j
    · subst h; simp [tog]
    · simp [tog, h]
  K_tog _ _ := rfl
  color g j := ⟨g, g j, (Near.refl S g).mono zero_le_one, by simp⟩

variable [DecidableEq X] {S₀ : PhyloTree X₀} {S : PhyloTree X} {F : Character X₀ → X → Option Bool}
  {φ : X → Character X₀} {K : Character X₀ → ℕ}

theorem View.near_tog (h : View S₀ S F φ K) (g : Character X₀) (j : X) : S₀.Near 1 g (tog g (φ j)) := by
  rw [Near, tog_tog]
  have h0 : S₀.score (fun _ => false) = 0 := score_eq_zero_iff.2 fun _ _ => rfl
  rw [h.score_eq, h.zero] at h0
  have h1 : φ j = tog (fun _ => false) (φ j) := by ext1 x; simp [tog]
  rw [h1, h.score_eq, h.F_tog, h.K_tog, h.zero, partialScore_update]
  have h2 := S.partialScore_update (fun _ => some false) j (some false)
  rw [show Function.update (fun _ : X => some false) j (some false) = fun _ => some false by simp] at h2
  have h3 : ∀ m r, clash m r ≤ 1 := by decide
  have := h3 (S.message (fun _ => some false) j) (Option.map not ((fun _ : X => some false) j))
  omega

/-- Any state can be put at any leaf. -/
theorem View.set (h : View S₀ S F φ K) (g : Character X₀) (j : X) (c : Bool) :
    ∃ g', S₀.Near 2 g g' ∧ F g' = Function.update (F g) j (some c) := by
  obtain ⟨g', c', h1, h2⟩ := h.color g j
  by_cases hc : c' = c
  · exact ⟨g', h1.mono one_le_two, hc ▸ h2⟩
  · refine ⟨tog g' (φ j), h1.trans (h.near_tog g' j), ?_⟩
    obtain rfl : c = !c' := by revert hc; cases c <;> cases c' <;> decide
    rw [h.F_tog, h2]; simp

theorem join_map_not : ∀ r s, join (r.map not) (s.map not) = (join r s).map not := by decide

theorem clash_map_not : ∀ r s, clash (r.map not) (s.map not) = clash r s := by decide

theorem joinAt_update_other (f : X → Option Bool) {x y : X} (hne : x ≠ y) (r s : Option Bool) :
    joinAt (Function.update (Function.update f x r) y s) x y =
      Function.update (joinAt f x y) ⟨x, hne⟩ (join r s) := by
  rw [joinAt_update_right hne, joinAt_update_left hne, Function.update_idem, Function.update_self]

theorem View.contract (h : View S₀ S F φ K) {x y : X} {p : S.V} (hc : S.IsCherry x y p) :
    View S₀ (contract hc) (fun g => joinAt (F g) x y)
      (fun j => if j.1 = x then tog (φ x) (φ y) else φ j.1) fun g => K g + clash (F g x) (F g y) where
  score_eq g := by rw [h.score_eq, partialScore_contract hc, add_assoc]
  zero := by rw [h.zero]; ext1 j; simp [joinAt, join]
  F_tog g j := by
    by_cases hj : j.1 = x
    · obtain rfl : j = ⟨x, hc.ne⟩ := Subtype.ext hj
      simp only [ite_true]
      rw [← tog_assoc, h.F_tog, h.F_tog, Function.update_of_ne hc.ne.symm, joinAt_update_other _ hc.ne, join_map_not]
      simp [joinAt]
    · simp only [hj, ite_false]
      rw [h.F_tog, joinAt_update_of_ne _ hj j.2]
      simp [joinAt, hj]
  K_tog g j := by
    by_cases hj : j.1 = x
    · simp only [hj, ite_true]
      rw [← tog_assoc, h.F_tog, h.F_tog, h.K_tog, h.K_tog, Function.update_self, Function.update_of_ne hc.ne,
        Function.update_self, Function.update_of_ne hc.ne.symm, clash_map_not]
    · simp only [hj, ite_false]
      rw [h.F_tog, h.K_tog, Function.update_of_ne (Ne.symm hj), Function.update_of_ne j.2.symm]
  color g j := by
    by_cases hj : j.1 = x
    · obtain rfl : j = ⟨x, hc.ne⟩ := Subtype.ext hj
      rcases hx : F g x with _ | a
      · -- no state at `x`: take the state of `y`, or put a state at `x`
        rcases hy : F g y with _ | b
        · obtain ⟨g', c, h1, h2⟩ := h.color g x
          refine ⟨g', c, h1, ?_⟩
          rw [h2, joinAt_update_left hc.ne, hy]; rfl
        · refine ⟨g, b, (Near.refl _ g).mono zero_le_one, ?_⟩
          rw [eq_comm, Function.update_eq_self_iff]; simp [joinAt, hx, hy, join]
      · rcases hy : F g y with _ | b
        · refine ⟨g, a, (Near.refl _ g).mono zero_le_one, ?_⟩
          rw [eq_comm, Function.update_eq_self_iff]; simp [joinAt, hx, hy, join]
        · by_cases hab : a = b
          · refine ⟨g, a, (Near.refl _ g).mono zero_le_one, ?_⟩
            rw [eq_comm, Function.update_eq_self_iff]; simp [joinAt, hx, hy, join, hab]
          · refine ⟨tog g (φ y), a, h.near_tog g y, ?_⟩
            rw [h.F_tog, joinAt_update_right hc.ne, hx, hy]
            congr 1
            clear hx hy; revert a b; decide
    · obtain ⟨g', c, h1, h2⟩ := h.color g j.1
      exact ⟨g', c, h1, by rw [h2, joinAt_update_of_ne _ hj j.2]⟩

/-! ### Exchanging the states of two leaves -/

/-- The partial score with the states `r` at `x` and `s` at `y`. -/
noncomputable def two (S : PhyloTree X) (f : X → Option Bool) (x y : X) (r s : Option Bool) : ℕ :=
  S.partialScore (Function.update (Function.update f x r) y s)

/-- A cherry away from `x`, `y` can be contracted. -/
theorem two_contract {c d : X} {p : S.V} (hc : S.IsCherry c d p) (f : X → Option Bool) {x y : X}
    (hxc : x ≠ c) (hxd : x ≠ d) (hyc : y ≠ c) (hyd : y ≠ d) (r s : Option Bool) :
    S.two f x y r s = clash (f c) (f d) + (contract hc).two (joinAt f c d) ⟨x, hxd⟩ ⟨y, hyd⟩ r s := by
  rw [two, partialScore_contract hc, two, joinAt_update_of_ne _ hyc hyd, joinAt_update_of_ne _ hxc hxd,
    Function.update_of_ne hyc.symm, Function.update_of_ne hxc.symm, Function.update_of_ne hyd.symm,
    Function.update_of_ne hxd.symm]

/-- Contracting a cherry that contains `x` but not `y`. -/
theorem two_contract_left {x w : X} {p : S.V} (hc : S.IsCherry x w p) (f : X → Option Bool) {y : X}
    (hyx : y ≠ x) (hyw : y ≠ w) (r s : Option Bool) :
    S.two f x y r s = clash r (f w) + (contract hc).two (joinAt f x w) ⟨x, hc.ne⟩ ⟨y, hyw⟩ (join r (f w)) s := by
  rw [two, partialScore_contract hc, two, joinAt_update_of_ne _ hyx hyw, joinAt_update_left hc.ne,
    Function.update_of_ne hyx.symm, Function.update_self, Function.update_of_ne hyw.symm,
    Function.update_of_ne hc.ne.symm]

theorem two_congr {f f' : X → Option Bool} {x y : X} (h : ∀ z, z ≠ x → z ≠ y → f z = f' z) (r s : Option Bool) :
    S.two f x y r s = S.two f' x y r s := by
  rw [two, two]; congr 1; ext1 z
  by_cases hy : z = y
  · subst hy; simp
  by_cases hx : z = x
  · subst hx; simp [hy]
  simp [hx, hy, h z hx hy]

/-- A state at `x` costs at most one change. -/
theorem two_le (S : PhyloTree X) (f : X → Option Bool) {x y : X} (h : x ≠ y) (r s : Option Bool) :
    S.two f x y r s ≤ S.two f x y none s + 1 := by
  have h3 : ∀ m r, clash m r ≤ 1 := by decide
  rw [two, two, Function.update_comm h, Function.update_comm h, partialScore_update]
  exact Nat.add_le_add_left (h3 _ _) _

/-- The situation that a second subtree has to break. -/
def Tight (S : PhyloTree X) (f : X → Option Bool) (x y : X) : Prop :=
  S.two f x y none (some true) = S.two f x y none (some false) ∧
    S.two f x y (some true) (some false) = S.two f x y none (some true) + 1

theorem exists_not_tight (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] {S : PhyloTree X}
    {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K : Character X₀ → ℕ}, View S₀ S F φ K →
    Fintype.card X = n + 3 → ∀ x y : X, x ≠ y → ∀ g, ∃ g', S₀.Near 2 g g' ∧ ¬ S.Tight (F g') x y := by
  induction n with
  | zero =>
    intro X _ _ S F φ K h hX x y hne g
    obtain ⟨c, d, p, hc, hcy, hdy⟩ := S.exists_isCherry_ne 0 hX y
    have key : ∀ {w p}, S.IsCherry x w p → w ≠ y → ∃ g', S₀.Near 2 g g' ∧ ¬ S.Tight (F g') x y := by
      intro w p hc hwy
      obtain ⟨g', h1, h2⟩ := h.set g w true
      refine ⟨g', h1, fun ⟨h3, h4⟩ => ?_⟩
      have hw : F g' w = some true := by rw [h2, Function.update_self]
      simp only [two_contract_left hc _ hne.symm hwy.symm, hw, join, clash, ite_true] at h3 h4
      omega
    by_cases hcx : c = x
    · subst hcx; exact key hc hdy
    by_cases hdx : d = x
    · subst hdx; exact key hc.symm hcy
    · exfalso
      have h4 : ({x, y, c, d} : Finset X).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hc.ne] <;>
          simp [hne, Ne.symm hcx, Ne.symm hdx, hcy.symm, hdy.symm]
      have := Finset.card_le_univ ({x, y, c, d} : Finset X)
      omega
  | succ n ih =>
    intro X _ _ S F φ K h hX x y hne g
    obtain ⟨c, d, p, hc, hcy, hdy⟩ := S.exists_isCherry_ne (n + 1) hX y
    have key : ∀ {w p}, S.IsCherry x w p → w ≠ y → ∃ g', S₀.Near 2 g g' ∧ ¬ S.Tight (F g') x y := by
      intro w p hc hwy
      obtain ⟨g', h1, h2⟩ := h.set g w true
      refine ⟨g', h1, fun ⟨h3, h4⟩ => ?_⟩
      have hw : F g' w = some true := by rw [h2, Function.update_self]
      simp only [two_contract_left hc _ hne.symm hwy.symm, hw, join, clash, ite_true] at h3 h4
      omega
    by_cases hcx : c = x
    · subst hcx; exact key hc hdy
    by_cases hdx : d = x
    · subst hdx; exact key hc.symm hcy
    · have := card_ne_add_one d
      obtain ⟨g', h1, h2⟩ := ih (h.contract hc) (by omega) ⟨x, Ne.symm hdx⟩ ⟨y, hdy.symm⟩
        (fun e => hne (congrArg Subtype.val e)) g
      refine ⟨g', h1, fun ⟨h3, h4⟩ => h2 ?_⟩
      simp only [two_contract hc _ (Ne.symm hcx) (Ne.symm hdx) hcy.symm hdy.symm] at h3 h4
      exact ⟨by omega, by omega⟩

/-- **If `x` and `y` form no cherry**, exchanging their states changes the score for suitable states elsewhere. -/
theorem exists_two_ne (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] {S : PhyloTree X}
    {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K : Character X₀ → ℕ}, View S₀ S F φ K →
    Fintype.card X = n + 3 → ∀ x y : X, x ≠ y → (∀ p, ¬ S.IsCherry x y p) → ∀ g, ∃ g', S₀.Near 4 g g' ∧
      S.two (F g') x y (some true) (some false) ≠ S.two (F g') x y (some false) (some true) := by
  induction n with
  | zero =>
    intro X _ _ S F φ K h hX x y hne hno
    obtain ⟨p, hp⟩ := exists_isCherry_of_card_eq_three (T := S) hX hne
    exact (hno p hp).elim
  | succ n ih =>
    intro X _ _ S F φ K h hX x y hne hno g
    obtain ⟨c, d, p, hc, hcy, hdy⟩ := S.exists_isCherry_ne (n + 1) hX y
    have key : ∀ {w p}, S.IsCherry x w p → w ≠ y → ∃ g', S₀.Near 4 g g' ∧
        S.two (F g') x y (some true) (some false) ≠ S.two (F g') x y (some false) (some true) := by
      intro w p hc hwy
      have := card_ne_add_one w
      obtain ⟨g', h1, h2⟩ := exists_not_tight n (h.contract hc) (by omega) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩
        (fun e => hne (congrArg Subtype.val e)) g
      by_contra hcon
      push Not at hcon
      obtain ⟨g₁, h3, h4⟩ := h.set g' w true
      obtain ⟨g₂, h5, h6⟩ := h.set g' w false
      have e1 := hcon g₁ (h1.trans h3)
      have e2 := hcon g₂ (h1.trans h5)
      have hw₁ : F g₁ w = some true := by rw [h4, Function.update_self]
      have hw₂ : F g₂ w = some false := by rw [h6, Function.update_self]
      have hj : ∀ {g''} {c : Bool}, F g'' = Function.update (F g') w (some c) → ∀ r s,
          (PhyloTree.contract hc).two (joinAt (F g'') x w) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩ r s =
          (PhyloTree.contract hc).two (joinAt (F g') x w) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩ r s := fun hg r s => by
        refine two_congr (fun z hz _ => ?_) r s
        have hz : z.1 ≠ x := fun e => hz (Subtype.ext e)
        simp [joinAt, hz, hg, z.2]
      simp only [two_contract_left hc _ hne.symm hwy.symm, hw₁, join, clash, ite_true, Bool.false_eq_true,
        ite_false, hj h4] at e1
      simp only [two_contract_left hc _ hne.symm hwy.symm, hw₂, join, clash, ite_true, Bool.true_eq_false,
        ite_false, hj h6] at e2
      have hne' : (⟨x, hc.ne⟩ : {j : X // j ≠ w}) ≠ ⟨y, hwy.symm⟩ := fun e => hne (congrArg Subtype.val e)
      have h7 := two_le (PhyloTree.contract hc) (joinAt (F g') x w) hne' (some true) (some false)
      have h8 := two_le (PhyloTree.contract hc) (joinAt (F g') x w) hne' (some false) (some true)
      exact h2 ⟨by omega, by omega⟩
    by_cases hcx : c = x
    · subst hcx; exact key hc hdy
    by_cases hdx : d = x
    · subst hdx; exact key hc.symm hcy
    · have := card_ne_add_one d
      obtain ⟨g', h1, h2⟩ := ih (h.contract hc) (by omega) ⟨x, Ne.symm hdx⟩ ⟨y, hdy.symm⟩
        (fun e => hne (congrArg Subtype.val e)) (fun q hq => hno _ (hc.of_contract hq (Ne.symm hcx) hcy.symm)) g
      refine ⟨g', h1, fun h3 => h2 ?_⟩
      simp only [two_contract hc _ (Ne.symm hcx) (Ne.symm hdx) hcy.symm hdy.symm] at h3
      omega

/-- **Near every character there is one that separates two different trees**, in a view with common cherries. -/
theorem exists_near_ne_aux (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] {T₀ S₀ : PhyloTree X₀} {T S : PhyloTree X}
    {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K L : Character X₀ → ℕ}, View T₀ T F φ K →
    View S₀ S F φ L → Fintype.card X = n + 2 → ¬ T.Same S → ∀ g, ∃ g', S₀.Near 9 g g' ∧ T₀.score g' ≠ S₀.score g' := by
  induction n with
  | zero => intro X _ _ T₀ S₀ T S F φ K L _ _ hX hne; exact (hne (same_of_card_eq_two hX T S)).elim
  | succ n ih =>
    intro X _ _ T₀ S₀ T S F φ K L hT hS hX hne g
    obtain ⟨x, y, p, hp⟩ := T.exists_isCherry (by omega)
    by_cases hq : ∃ q, S.IsCherry x y q
    · obtain ⟨q, hq⟩ := hq
      have := card_ne_add_one y
      exact ih (hT.contract hp) (hS.contract hq) (by omega) (fun h => hne (same_of_contract hp hq h)) g
    · push Not at hq
      obtain ⟨g₁, h1, h2⟩ := exists_two_ne n hS hX x y hp.ne hq g
      obtain ⟨g₂, h3, h4⟩ := hS.set g₁ x true
      obtain ⟨g₃, h5, h6⟩ := hS.set g₂ y true
      have hF : ∀ r s, Function.update (Function.update (F g₃) x r) y s =
          Function.update (Function.update (F g₁) x r) y s := fun r s => by
        ext1 z
        by_cases hzy : z = y
        · subst hzy; simp
        by_cases hzx : z = x
        · subst hzx; simp [hzy]
        simp [hzy, hzx, h6, h4]
      have hx : F g₃ x = some true := by rw [h6, Function.update_of_ne hp.ne, h4, Function.update_self]
      have hy : F g₃ y = some true := by rw [h6, Function.update_self]
      have ex : F (tog g₃ (φ x)) = Function.update (Function.update (F g₃) x (some false)) y (some true) := by
        rw [hS.F_tog, hx]
        ext1 z
        by_cases hzy : z = y
        · subst hzy; simp [Function.update_of_ne hp.ne.symm, hy]
        · simp [Function.update_of_ne hzy]
      have ey : F (tog g₃ (φ y)) = Function.update (Function.update (F g₃) x (some true)) y (some false) := by
        rw [hS.F_tog, hy]
        ext1 z
        by_cases hzy : z = y
        · subst hzy; simp
        by_cases hzx : z = x
        · subst hzx; simp [hzy, hx]
        · simp [hzy, hzx]
      have hSne : S₀.score (tog g₃ (φ x)) ≠ S₀.score (tog g₃ (φ y)) := by
        rw [hS.score_eq, hS.score_eq, hS.K_tog, hS.K_tog, ex, ey, hF, hF]
        exact fun e => h2 (Nat.add_left_cancel e).symm
      have hTeq : T₀.score (tog g₃ (φ x)) = T₀.score (tog g₃ (φ y)) := by
        rw [hT.score_eq, hT.score_eq, hT.K_tog, hT.K_tog, ex, ey, partialScore_contract hp, partialScore_contract hp,
          joinAt_update_other _ hp.ne, joinAt_update_other _ hp.ne]
        simp [Function.update_of_ne hp.ne, join, clash]
      have hn : ∀ j, S₀.Near 9 g (tog g₃ (φ j)) := fun j => ((h1.trans h3).trans h5).trans (hS.near_tog g₃ j)
      by_cases hx : T₀.score (tog g₃ (φ x)) = S₀.score (tog g₃ (φ x))
      · exact ⟨_, hn y, fun hy => hSne (by rw [← hx, hTeq, hy])⟩
      · exact ⟨_, hn x, hx⟩

end View

/-- **Near every character there is one that separates two different trees.** -/
theorem exists_near_ne [Fintype X] (hX : 2 ≤ Fintype.card X) {T S : PhyloTree X} (h : ¬ T.Same S) (g : Character X) :
    ∃ g', S.Near 9 g g' ∧ T.score g' ≠ S.score g' := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  exact exists_near_ne_aux n (View.base T) (View.base S) hn h g

/-- **Many characters separate two different trees.** -/
theorem card_alignment_le_mul [Fintype X] [DecidableEq X] (hX : 2 ≤ Fintype.card X) {T S : PhyloTree X} (h : ¬ T.Same S) (m : ℕ) :
    (S.alignment m).card ≤ (∑ j ∈ Finset.range 10, (S.alignment j).card) *
      (Finset.univ.filter fun g => T.score g ≠ S.score g ∧ S.score g ≤ m + 9 ∧ m ≤ S.score g + 9).card := by
  classical
  choose G hG hG' using exists_near_ne hX h
  have h1 : (Finset.univ.filter fun ψ => S.score ψ ≤ 9).card ≤ ∑ j ∈ Finset.range 10, (S.alignment j).card := by
    refine (Finset.card_le_card fun ψ hψ => ?_).trans Finset.card_biUnion_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    exact Finset.mem_biUnion.2 ⟨S.score ψ, Finset.mem_range.2 (by omega), by simp⟩
  refine le_trans ?_ (Nat.mul_le_mul_right _ h1)
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun g => (tog g (G g), G g)) (fun g hg => ?_) fun g _ g' _ he => ?_
  · have hg : S.score g = m := by simpa using hg
    have h2 := (hG g).score_le
    have h3 : S.score (tog g (G g)) ≤ 9 := hG g
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h3, hG' g, by omega, by omega⟩
  · have h2 : tog g (G g) = tog g' (G g') := congrArg Prod.fst he
    have h3 : G g = G g' := congrArg Prod.snd he
    rw [← tog_tog (G g) g, tog_comm (G g) g, h2, ← h3, tog_comm g', tog_tog]

end PhyloTree

end Parsimony
