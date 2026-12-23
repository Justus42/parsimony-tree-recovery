module

public import Parsimony.Separate

/-!
# A fixed share of all characters lies next to one that separates two different trees

`card_alignment_le_const_mul`: if the trees `T` and `S` differ, then the number of characters with score `m` is at most
256 times the number of characters that have different scores on `T` and `S` and a score between `m - 4` and `m + 4` on
`S`. The number of leaves does not enter, in contrast to `card_alignment_le_mul`.

The proof follows `exists_near_ne`. In addition it keeps track of how many characters lead to the same one: putting a
state at a leaf of a contracted tree leads at most four characters to the same one (`put_few`). The first step is to
replace a missing state (`Coloring`).
Paper proof: `schranke-3-5k/BEWEIS.md`, section 5, step 2, there with 512 and other bounds for the score.
-/

@[expose] public section

namespace Parsimony

open Finset

/-- At most `c` elements lead to the same one. -/
def Few {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (c : ℕ) (Ψ : Ω → Ω) : Prop := ∀ y, #{x | Ψ x = y} ≤ c

section Few

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {Ψ Φ A B : Ω → Ω} {a b : ℕ}

theorem Few.comp (hΦ : Few a Φ) (hΨ : Few b Ψ) : Few (a * b) fun x => Φ (Ψ x) := fun y => by
  have h1 : #{x | Φ (Ψ x) = y} ≤ b * #{z | Φ z = y} :=
    card_le_mul_card_image_of_maps_to (f := Ψ) (fun x hx => by simpa using hx) b fun z _ =>
      (card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2).trans (hΨ z)
  exact h1.trans ((Nat.mul_le_mul_left _ (hΦ y)).trans (le_of_eq (Nat.mul_comm _ _)))

theorem Few.of_or (hA : Few a A) (hB : Few b B) (h : ∀ x, Ψ x = A x ∨ Ψ x = B x) : Few (a + b) Ψ := fun y => by
  refine (card_le_card (t := univ.filter (fun x => A x = y) ∪ univ.filter fun x => B x = y) fun x hx => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hA y) (hB y)))
  simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
  rcases h x with h | h
  · exact .inl (h ▸ hx)
  · exact .inr (h ▸ hx)

theorem Few.of_injective (h : Function.Injective Ψ) : Few 1 Ψ := fun y =>
  card_le_one.2 fun x hx x' hx' => h (by simp only [mem_filter, mem_univ, true_and] at hx hx'; rw [hx, hx'])

/-- A large set has a large image. -/
theorem Few.card_le (h : Few a Ψ) {p q : Ω → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x → q (Ψ x)) :
    #{x | p x} ≤ a * #{x | q x} :=
  card_le_mul_card_image_of_maps_to (f := Ψ) (fun x hx => by simpa using hpq x (by simpa using hx)) a fun z _ =>
    (card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2).trans (h z)

end Few

namespace PhyloTree

variable {X₀ X : Type*} [DecidableEq X] {S₀ T₀ : PhyloTree X₀} {S T : PhyloTree X}
  {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K L : Character X₀ → ℕ}
  {col : X → Character X₀ → Character X₀}

/-- `col j` gives the leaf `j` of the contracted tree a state if it has none. This saves a change that was counted
already, and no two characters without a state at `j` lead to the same one. -/
structure Coloring (F : Character X₀ → X → Option Bool) (K : Character X₀ → ℕ)
    (col : X → Character X₀ → Character X₀) : Prop where
  col_F : ∀ g j, ∃ c, F (col j g) = Function.update (F g) j (some c)
  col_some : ∀ g j, F g j ≠ none → col j g = g
  col_K : ∀ g j, F g j = none → K (col j g) + 1 = K g
  col_inj : ∀ j g g', F g j = none → F g' j = none → col j g = col j g' → g = g'

omit [DecidableEq X] in
theorem Coloring.base [DecidableEq X] : Coloring (X := X) (fun g x => some (g x)) (fun _ => 0) fun _ g => g where
  col_F g j := ⟨g j, by simp⟩
  col_some _ _ _ := rfl
  col_K _ _ h := by simp at h
  col_inj _ _ _ h := by simp at h

/-- `col` after contracting the cherry `x`, `y`. -/
def colContract (F : Character X₀ → X → Option Bool) (φ : X → Character X₀) (col : X → Character X₀ → Character X₀)
    (x y : X) (j : {j : X // j ≠ y}) (g : Character X₀) : Character X₀ :=
  if j.1 = x then
    if F g x = none ∧ F g y = none then col x g else if join (F g x) (F g y) = none then tog g (φ y) else g
  else col j.1 g

theorem join_eq_none : ∀ r s, join r s = none ↔ r = none ∧ s = none ∨ ∃ a, r = some a ∧ s = some !a := by decide

theorem Coloring.contract (hS : View S₀ S F φ K) (h : Coloring F K col) {x y : X} (hne : x ≠ y) :
    Coloring (fun g => joinAt (F g) x y) (fun g => K g + clash (F g x) (F g y)) (colContract F φ col x y) where
  col_F g j := by
    by_cases hj : j.1 = x
    · obtain rfl : j = ⟨x, hne⟩ := Subtype.ext hj
      simp only [colContract, ite_true]
      split_ifs with h1 h2
      · obtain ⟨c, hc⟩ := h.col_F g x
        exact ⟨c, by rw [hc, joinAt_update_left hne, h1.2]; rfl⟩
      · rcases (join_eq_none _ _).1 h2 with h3 | ⟨a, ha, hb⟩
        · exact (h1 h3).elim
        · refine ⟨a, ?_⟩
          rw [hS.F_tog, joinAt_update_right hne, ha, hb]
          simp [join]
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h2
        refine ⟨c, ?_⟩
        rw [eq_comm, Function.update_eq_self_iff]
        simp [joinAt, hc]
    · obtain ⟨c, hc⟩ := h.col_F g j.1
      refine ⟨c, ?_⟩
      simp only [colContract, hj, ite_false]
      rw [hc, joinAt_update_of_ne _ hj j.2]
  col_some g j hg := by
    by_cases hj : j.1 = x
    · simp only [joinAt, hj, ite_true] at hg
      simp only [colContract, hj, ite_true]
      rw [ite_eq_right (fun h1 => hg (by rw [h1.1, h1.2]; rfl)), ite_eq_right hg]
    · simp only [joinAt, hj, ite_false] at hg
      simp only [colContract, hj, ite_false]
      exact h.col_some g _ hg
  col_K g j hg := by
    by_cases hj : j.1 = x
    · simp only [joinAt, hj, ite_true] at hg
      simp only [colContract, hj, ite_true]
      split_ifs with h1
      · obtain ⟨c, hc⟩ := h.col_F g x
        have := h.col_K g x h1.1
        rw [hc, Function.update_self, Function.update_of_ne hne.symm, h1.1, h1.2]
        simp only [clash]; omega
      · rcases (join_eq_none _ _).1 hg with h3 | ⟨a, ha, hb⟩
        · exact (h1 h3).elim
        · rw [hS.F_tog, hS.K_tog, Function.update_self, Function.update_of_ne hne, ha, hb]
          cases a <;> rfl
    · simp only [joinAt, hj, ite_false] at hg
      simp only [colContract, hj, ite_false]
      obtain ⟨c, hc⟩ := h.col_F g j.1
      have := h.col_K g j.1 hg
      rw [hc, Function.update_of_ne (Ne.symm hj), Function.update_of_ne j.2.symm]
      omega
  col_inj j g g' hg hg' he := by
    by_cases hj : j.1 = x
    · simp only [joinAt, hj, ite_true] at hg hg'
      simp only [colContract, hj, ite_true, hg, hg'] at he
      -- which rule was used can be read off at the leaf `y`
      have key : ∀ g, F g x = none ∧ F g y = none → F (col x g) y = none := fun g h1 => by
        obtain ⟨c, hc⟩ := h.col_F g x
        rw [hc, Function.update_of_ne hne.symm, h1.2]
      have key' : ∀ g, join (F g x) (F g y) = none → ¬ (F g x = none ∧ F g y = none) → F (tog g (φ y)) y ≠ none :=
        fun g h1 h2 => by
          rcases (join_eq_none _ _).1 h1 with h3 | ⟨a, ha, hb⟩
          · exact (h2 h3).elim
          · rw [hS.F_tog, Function.update_self, hb]; simp
      split_ifs at he with h1 h2 h2
      · exact h.col_inj x g g' h1.1 h2.1 he
      · exact (key' g' hg' h2 (he ▸ key g h1)).elim
      · exact (key' g hg h1 (he ▸ key g' h2)).elim
      · rw [← tog_tog (φ y) g, ← tog_tog (φ y) g', tog_comm _ g, tog_comm _ g', he]
    · simp only [joinAt, hj, ite_false] at hg hg'
      simp only [colContract, hj, ite_false] at he
      exact h.col_inj _ _ _ hg hg' he

/-- Put the state `c` at the leaf `j`. -/
def put (F : Character X₀ → X → Option Bool) (φ : X → Character X₀) (col : X → Character X₀ → Character X₀)
    (j : X) (c : Bool) (g : Character X₀) : Character X₀ :=
  if F (col j g) j = some c then col j g else tog (col j g) (φ j)

theorem put_F (hS : View S₀ S F φ K) (h : Coloring F K col) (j : X) (c : Bool) (g : Character X₀) :
    F (put F φ col j c g) = Function.update (F g) j (some c) := by
  obtain ⟨c', hc⟩ := h.col_F g j
  unfold put
  split_ifs with h1
  · rw [hc, Function.update_self] at h1
    rw [hc, h1]
  · have h2 : c = !c' := by
      rw [hc, Function.update_self] at h1
      revert h1; cases c <;> cases c' <;> decide
    rw [hS.F_tog, hc, h2]; simp

theorem put_K (hS : View S₀ S F φ K) (h : Coloring F K col) (j : X) (c : Bool) (g : Character X₀) :
    K (put F φ col j c g) + (if F g j = none then 1 else 0) = K g := by
  have h1 : K (put F φ col j c g) = K (col j g) := by
    unfold put; split_ifs
    · rfl
    · exact hS.K_tog _ _
  rw [h1]
  split_ifs with h2
  · exact h.col_K g j h2
  · rw [h.col_some g j h2, add_zero]

/-- The score changes by at most 1. -/
theorem put_score (hS : View S₀ S F φ K) (h : Coloring F K col) (j : X) (c : Bool) (g : Character X₀) :
    S₀.score g ≤ S₀.score (put F φ col j c g) + 1 ∧ S₀.score (put F φ col j c g) ≤ S₀.score g + 1 := by
  have h1 := put_K hS h j c g
  have h2 : S.partialScore (F g) = S.partialScore (Function.update (F g) j none) + clash (S.message (F g) j) (F g j) := by
    rw [← partialScore_update, Function.update_eq_self]
  have h3 := S.partialScore_update (F g) j (some c)
  have h4 : ∀ m r, clash m r ≤ 1 := by decide
  have h5 := h4 (S.message (F g) j) (some c)
  have h6 := h4 (S.message (F g) j) (F g j)
  rw [hS.score_eq, hS.score_eq, put_F hS h]
  split_ifs at h1 with h7
  · rw [h7, clash_none_right] at h2; omega
  · omega

variable [Fintype X₀] [DecidableEq X₀]

/-- At most four characters lead to the same one, even if the new state depends on the character. -/
theorem put_few (h : Coloring F K col) (j : X) (c : Character X₀ → Bool) :
    Few 4 fun g => put F φ col j (c g) g := by
  have h1 : Few 2 (col j) := fun y => by
    refine (card_le_card (t := {y} ∪ univ.filter fun g => F g j = none ∧ col j g = y) fun g hg => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add (le_of_eq (card_singleton _)) (card_le_one.2 fun g hg g' hg' => ?_)))
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hg ⊢
      by_cases h2 : F g j = none
      · exact .inr ⟨h2, hg⟩
      · rw [h.col_some g j h2] at hg; exact .inl hg
    · simp only [mem_filter, mem_univ, true_and] at hg hg'
      exact h.col_inj j g g' hg.1 hg'.1 (hg.2.trans hg'.2.symm)
  have h2 : Few 1 fun g : Character X₀ => tog g (φ j) := Few.of_injective fun g g' he => by
    have he : tog g (φ j) = tog g' (φ j) := he
    rw [← tog_tog (φ j) g, ← tog_tog (φ j) g', tog_comm _ g, tog_comm _ g', he]
  refine (h1.of_or (h2.comp h1) fun g => ?_ : Few (2 + 1 * 2) _)
  unfold put
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-! ### Two leaves that are no cherry -/

/-- A leaf in a cherry with `x`. -/
theorem exists_few_not_tight_of_isCherry [Fintype X] (h : View S₀ S F φ K) (hcol : Coloring F K col) {x y w : X} {p : S.V}
    (hne : x ≠ y) (hc : S.IsCherry x w p) (hwy : w ≠ y) : ∃ Ψ : Character X₀ → Character X₀, Few 4 Ψ ∧ ∀ g,
      S₀.score g ≤ S₀.score (Ψ g) + 1 ∧ S₀.score (Ψ g) ≤ S₀.score g + 1 ∧ ¬ S.Tight (F (Ψ g)) x y := by
  refine ⟨fun g => put F φ col w true g, put_few hcol w fun _ => true, fun g =>
    ⟨(put_score h hcol w true g).1, (put_score h hcol w true g).2, fun ⟨h3, h4⟩ => ?_⟩⟩
  have hw : F (put F φ col w true g) w = some true := by rw [put_F h hcol, Function.update_self]
  simp only [two_contract_left hc _ hne.symm hwy.symm, hw, join, clash, ite_true] at h3 h4
  omega

theorem exists_few_not_tight (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] {S : PhyloTree X}
    {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K : Character X₀ → ℕ}
    {col : X → Character X₀ → Character X₀}, View S₀ S F φ K → Coloring F K col →
    Fintype.card X = n + 3 → ∀ x y : X, x ≠ y → ∃ Ψ : Character X₀ → Character X₀, Few 4 Ψ ∧ ∀ g,
      S₀.score g ≤ S₀.score (Ψ g) + 1 ∧ S₀.score (Ψ g) ≤ S₀.score g + 1 ∧ ¬ S.Tight (F (Ψ g)) x y := by
  induction n with
  | zero =>
    intro X _ _ S F φ K col h hcol hX x y hne
    obtain ⟨c, d, p, hc, hcy, hdy⟩ := S.exists_isCherry_ne 0 hX y
    by_cases hcx : c = x
    · subst hcx; exact exists_few_not_tight_of_isCherry h hcol hne hc hdy
    by_cases hdx : d = x
    · subst hdx; exact exists_few_not_tight_of_isCherry h hcol hne hc.symm hcy
    · exfalso
      have h4 : ({x, y, c, d} : Finset X).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hc.ne] <;>
          simp [hne, Ne.symm hcx, Ne.symm hdx, hcy.symm, hdy.symm]
      have := Finset.card_le_univ ({x, y, c, d} : Finset X)
      omega
  | succ n ih =>
    intro X _ _ S F φ K col h hcol hX x y hne
    obtain ⟨c, d, p, hc, hcy, hdy⟩ := S.exists_isCherry_ne (n + 1) hX y
    by_cases hcx : c = x
    · subst hcx; exact exists_few_not_tight_of_isCherry h hcol hne hc hdy
    by_cases hdx : d = x
    · subst hdx; exact exists_few_not_tight_of_isCherry h hcol hne hc.symm hcy
    · have := card_ne_add_one d
      obtain ⟨Ψ, hΨ, h1⟩ := ih (h.contract hc) (hcol.contract h hc.ne) (by omega) ⟨x, Ne.symm hdx⟩ ⟨y, hdy.symm⟩
        (fun e => hne (congrArg Subtype.val e))
      refine ⟨Ψ, hΨ, fun g => ⟨(h1 g).1, (h1 g).2.1, fun ⟨h3, h4⟩ => (h1 g).2.2 ?_⟩⟩
      simp only [two_contract hc _ (Ne.symm hcx) (Ne.symm hdx) hcy.symm hdy.symm] at h3 h4
      exact ⟨by omega, by omega⟩

theorem exists_few_two_ne (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] {S : PhyloTree X}
    {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K : Character X₀ → ℕ}
    {col : X → Character X₀ → Character X₀}, View S₀ S F φ K → Coloring F K col →
    Fintype.card X = n + 3 → ∀ x y : X, x ≠ y → (∀ p, ¬ S.IsCherry x y p) →
    ∃ Ψ : Character X₀ → Character X₀, Few 16 Ψ ∧ ∀ g,
      S₀.score g ≤ S₀.score (Ψ g) + 2 ∧ S₀.score (Ψ g) ≤ S₀.score g + 2 ∧
      S.two (F (Ψ g)) x y (some true) (some false) ≠ S.two (F (Ψ g)) x y (some false) (some true) := by
  induction n with
  | zero =>
    intro X _ _ S F φ K col h hcol hX x y hne hno
    obtain ⟨p, hp⟩ := exists_isCherry_of_card_eq_three (T := S) hX hne
    exact (hno p hp).elim
  | succ n ih =>
    intro X _ _ S F φ K col h hcol hX x y hne hno
    obtain ⟨c, d, p, hc, hcy, hdy⟩ := S.exists_isCherry_ne (n + 1) hX y
    have key : ∀ {w p}, S.IsCherry x w p → w ≠ y → ∃ Ψ : Character X₀ → Character X₀, Few 16 Ψ ∧ ∀ g,
        S₀.score g ≤ S₀.score (Ψ g) + 2 ∧ S₀.score (Ψ g) ≤ S₀.score g + 2 ∧
        S.two (F (Ψ g)) x y (some true) (some false) ≠ S.two (F (Ψ g)) x y (some false) (some true) := by
      classical
      intro w p hc hwy
      have := card_ne_add_one w
      obtain ⟨Ψ, hΨ, h1⟩ := exists_few_not_tight n (h.contract hc) (hcol.contract h hc.ne) (by omega) ⟨x, hc.ne⟩
        ⟨y, hwy.symm⟩ (fun e => hne (congrArg Subtype.val e))
      have hor : ∀ g', ¬ (PhyloTree.contract hc).Tight (joinAt (F g') x w) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩ → ∃ c,
          S.two (F (put F φ col w c g')) x y (some true) (some false) ≠
            S.two (F (put F φ col w c g')) x y (some false) (some true) := by
        intro g' h2
        by_contra hcon
        push Not at hcon
        have e1 := hcon true
        have e2 := hcon false
        have hw : ∀ c, F (put F φ col w c g') w = some c := fun c => by rw [put_F h hcol, Function.update_self]
        have hj : ∀ c r s, (PhyloTree.contract hc).two (joinAt (F (put F φ col w c g')) x w) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩ r s =
            (PhyloTree.contract hc).two (joinAt (F g') x w) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩ r s := fun c r s => by
          refine two_congr (fun z hz _ => ?_) r s
          have hz : z.1 ≠ x := fun e => hz (Subtype.ext e)
          simp [joinAt, hz, put_F h hcol, z.2]
        simp only [two_contract_left hc _ hne.symm hwy.symm, hw, join, clash, ite_true, Bool.false_eq_true,
          ite_false, hj] at e1
        simp only [two_contract_left hc _ hne.symm hwy.symm, hw, join, clash, ite_true, Bool.true_eq_false,
          ite_false, hj] at e2
        have hne' : (⟨x, hc.ne⟩ : {j : X // j ≠ w}) ≠ ⟨y, hwy.symm⟩ := fun e => hne (congrArg Subtype.val e)
        have h7 := two_le (PhyloTree.contract hc) (joinAt (F g') x w) hne' (some true) (some false)
        have h8 := two_le (PhyloTree.contract hc) (joinAt (F g') x w) hne' (some false) (some true)
        exact h2 ⟨by omega, by omega⟩
      let γ : Character X₀ → Bool := fun g' =>
        if h2 : ¬ (PhyloTree.contract hc).Tight (joinAt (F g') x w) ⟨x, hc.ne⟩ ⟨y, hwy.symm⟩ then (hor g' h2).choose
        else true
      refine ⟨fun g => put F φ col w (γ (Ψ g)) (Ψ g), (put_few hcol w γ).comp hΨ, fun g => ?_⟩
      have h3 := h1 g
      have h4 := put_score h hcol w (γ (Ψ g)) (Ψ g)
      have h5 : γ (Ψ g) = (hor (Ψ g) h3.2.2).choose := dite_eq_left h3.2.2
      beta_reduce
      refine ⟨by omega, by omega, ?_⟩
      rw [h5]
      exact (hor (Ψ g) h3.2.2).choose_spec
    by_cases hcx : c = x
    · subst hcx; exact key hc hdy
    by_cases hdx : d = x
    · subst hdx; exact key hc.symm hcy
    · have := card_ne_add_one d
      obtain ⟨Ψ, hΨ, h1⟩ := ih (h.contract hc) (hcol.contract h hc.ne) (by omega) ⟨x, Ne.symm hdx⟩ ⟨y, hdy.symm⟩
        (fun e => hne (congrArg Subtype.val e)) (fun q hq => hno _ (hc.of_contract hq (Ne.symm hcx) hcy.symm))
      refine ⟨Ψ, hΨ, fun g => ⟨(h1 g).1, (h1 g).2.1, fun h3 => (h1 g).2.2 ?_⟩⟩
      simp only [two_contract hc _ (Ne.symm hcx) (Ne.symm hdx) hcy.symm hdy.symm] at h3
      omega

/-- **Next to every character there is one that separates two different trees**, and at most 256 characters share it. -/
theorem exists_few_ne_aux (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] {T S : PhyloTree X}
    {F : Character X₀ → X → Option Bool} {φ : X → Character X₀} {K L : Character X₀ → ℕ}
    {col : X → Character X₀ → Character X₀}, View T₀ T F φ K → View S₀ S F φ L → Coloring F K col → Coloring F L col →
    Fintype.card X = n + 2 → ¬ T.Same S → ∃ Ψ : Character X₀ → Character X₀, Few 256 Ψ ∧ ∀ g,
      S₀.score g ≤ S₀.score (Ψ g) + 4 ∧ S₀.score (Ψ g) ≤ S₀.score g + 4 ∧ T₀.score (Ψ g) ≠ S₀.score (Ψ g) := by
  induction n with
  | zero => intro X _ _ T S F φ K L col _ _ _ _ hX hne; exact (hne (same_of_card_eq_two hX T S)).elim
  | succ n ih =>
    intro X _ _ T S F φ K L col hT hS cT cS hX hne
    obtain ⟨x, y, p, hp⟩ := T.exists_isCherry (by omega)
    by_cases hq : ∃ q, S.IsCherry x y q
    · obtain ⟨q, hq⟩ := hq
      have := card_ne_add_one y
      exact ih (hT.contract hp) (hS.contract hq) (cT.contract hT hp.ne) (cS.contract hS hp.ne) (by omega)
        fun h => hne (same_of_contract hp hq h)
    · classical
      push Not at hq
      obtain ⟨Ψ, hΨ, h1⟩ := exists_few_two_ne n hS cS hX x y hp.ne hq
      -- the states `c` at `x` and `!c` at `y`
      let both : Bool → Character X₀ → Character X₀ := fun c g => put F φ col y (!c) (put F φ col x c g)
      have bF : ∀ c g, F (both c g) = Function.update (Function.update (F g) x (some c)) y (some !c) := fun c g => by
        simp only [both]; rw [put_F hS cS, put_F hS cS]
      have bT : ∀ g, T₀.score (both true g) = T₀.score (both false g) := fun g => by
        have k : ∀ c, K (both c g) + (if F g y = none then 1 else 0) + (if F g x = none then 1 else 0) = K g := fun c => by
          have k1 := put_K hT cT y (!c) (put F φ col x c g)
          have k2 := put_K hT cT x c g
          rw [put_F hT cT, Function.update_of_ne hp.ne.symm] at k1
          simp only [both]; omega
        have k1 := k true
        have k2 := k false
        rw [hT.score_eq, hT.score_eq, bF, bF, partialScore_contract hp, partialScore_contract hp,
          joinAt_update_other _ hp.ne, joinAt_update_other _ hp.ne]
        simp only [Function.update_self, Function.update_of_ne hp.ne, join, clash, Bool.not_true, Bool.not_false,
          Bool.true_eq_false, Bool.false_eq_true, ite_false]
        omega
      have bS : ∀ g, S.two (F g) x y (some true) (some false) ≠ S.two (F g) x y (some false) (some true) →
          S₀.score (both true g) ≠ S₀.score (both false g) := fun g hg => by
        have k : ∀ c, L (both c g) + (if F g y = none then 1 else 0) + (if F g x = none then 1 else 0) = L g := fun c => by
          have k1 := put_K hS cS y (!c) (put F φ col x c g)
          have k2 := put_K hS cS x c g
          rw [put_F hS cS, Function.update_of_ne hp.ne.symm] at k1
          simp only [both]; omega
        have k1 := k true
        have k2 := k false
        rw [hS.score_eq, hS.score_eq, bF, bF]
        unfold two at hg
        simp only [Bool.not_true, Bool.not_false]
        omega
      let γ : Character X₀ → Bool := fun g => decide (T₀.score (both true g) ≠ S₀.score (both true g))
      -- the state for `y` can be read off at `x`
      let γ' : Character X₀ → Bool := fun g => decide (F g x = some false)
      have hγ : ∀ g, put F φ col y (γ' (put F φ col x (γ g) g)) (put F φ col x (γ g) g) = both (γ g) g := fun g => by
        simp only [both]
        congr 1
        simp only [γ', put_F hS cS, Function.update_self]
        cases γ g <;> rfl
      refine ⟨fun g => both (γ (Ψ g)) (Ψ g), ?_, fun g => ?_⟩
      · have h2 := ((put_few (φ := φ) cS y γ').comp (put_few (φ := φ) cS x γ)).comp hΨ
        simp only [hγ] at h2
        exact h2
      · obtain ⟨a1, a2, a3⟩ := h1 g
        have a4 := put_score hS cS x (γ (Ψ g)) (Ψ g)
        have a5 := put_score hS cS y (!γ (Ψ g)) (put F φ col x (γ (Ψ g)) (Ψ g))
        beta_reduce
        refine ⟨by simp only [both]; omega, by simp only [both]; omega, ?_⟩
        by_cases h3 : T₀.score (both true (Ψ g)) = S₀.score (both true (Ψ g))
        · have h4 : γ (Ψ g) = false := decide_eq_false (not_not.2 h3)
          rw [h4]
          exact fun h5 => bS _ a3 (by rw [← h3, bT, h5])
        · have h4 : γ (Ψ g) = true := decide_eq_true h3
          rw [h4]; exact h3

/-- **Many characters separate two different trees**, with a constant that does not depend on the number of leaves. -/
theorem card_alignment_le_const_mul (hX : 2 ≤ Fintype.card X₀) (h : ¬ T₀.Same S₀) (m : ℕ) :
    (S₀.alignment m).card ≤
      256 * #{g | T₀.score g ≠ S₀.score g ∧ S₀.score g ≤ m + 4 ∧ m ≤ S₀.score g + 4} := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  obtain ⟨Ψ, hΨ, h1⟩ := exists_few_ne_aux n (View.base T₀) (View.base S₀) Coloring.base Coloring.base hn h
  refine le_trans (card_le_card fun g hg => ?_) (hΨ.card_le (p := fun g => S₀.score g = m) fun g hg => ?_)
  · simpa using hg
  · have := h1 g
    exact ⟨this.2.2, by omega, by omega⟩

end PhyloTree

end Parsimony
