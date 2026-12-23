module

public import Parsimony.ArmLevelsA
public import Parsimony.ArmLevelsB
public import Parsimony.ArmLevelsC
public import Parsimony.RegraftCone
public import Mathlib.Tactic.IntervalCases

/-!
# The levels of the forms for all arms

`targets_holds`: every form in the list `targets` has its level for every arm, that is, for every list of block sizes.
First the kernel checks the certificate; this gives the arms with blocks of size 1 and 2. A block of size `d + 3` reduces to
blocks of size `d + 1` and `d`, because the numbers of characters `xs` and `ys` satisfy
`x (d + 3) = (1 + 2 z) x (d + 1) + 2 z x d`.
-/

@[expose] public section

namespace Parsimony.Series

open PowerSeries V5

theorem chain_holds (a b : ℕ) : ∀ s ∈ chain, HoldsAt s.F s.p (a + 8) b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro s hs
    have h0 := List.all_eq_true.1 chain_ok s hs
    rcases a with _ | _ | a
    · exact s.holds armTab_ok family_ok h0 (by decide) (List.all_eq_true.1 chain_at_eight s hs) b
    · exact s.holds armTab_ok family_ok h0 (by decide) (List.all_eq_true.1 chain_at_nine s hs) b
    · obtain ⟨c, hc⟩ := conesOk_sound chainStep_ok hs
      rw [show a + 1 + 1 + 8 = a + 8 + 2 by ring]
      refine holdsAt_f1 (Cone.sound hc fun G hG => ?_)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hG
      exact ih a (by omega) b t ht

/-- The forms have their levels for all arms with blocks of size 1 and 2. -/
theorem targets_holdsAt (a b : ℕ) : ∀ s ∈ targets, HoldsAt s.F s.p a b := by
  intro s hs
  have h0 := List.all_eq_true.1 targets_ok s hs
  rcases lt_or_ge a 8 with ha | ha
  · have key : s.okAt armTab starts a = true := by
      interval_cases a
      exacts [List.all_eq_true.1 targets_at_zero s hs, List.all_eq_true.1 targets_at_one s hs,
        List.all_eq_true.1 targets_at_two s hs, List.all_eq_true.1 targets_at_three s hs,
        List.all_eq_true.1 targets_at_four s hs, List.all_eq_true.1 targets_at_five s hs,
        List.all_eq_true.1 targets_at_six s hs, List.all_eq_true.1 targets_at_seven s hs]
    exact s.holds armTab_ok family_ok h0 (by simp only [starts, List.length_cons, List.length_nil]; omega) key b
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨C, hC⟩ := conesOk_sound targetsLarge_ok hs
    have := Cone.sound (v := arm X (c + 8) b) (A := c + 8 + 2 * b) hC fun G hG => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hG
      exact chain_holds c b t ht
    simpa [HoldsAt] using this

/-! ### Blocks of any size -/

section Lists

variable {R : Type*} [CommRing R] (z : R) (x y : ℕ → R)

/-- The five values of an arm. -/
def armOf (l : List ℕ) : V5 R := l.foldr (fun d v => blk z (x d) (y d) v) nil

@[simp] theorem armOf_nil : armOf z x y [] = nil := rfl
@[simp] theorem armOf_cons (d : ℕ) (l : List ℕ) : armOf z x y (d :: l) = blk z (x d) (y d) (armOf z x y l) := rfl

/-- The properties of the numbers of characters on a block. -/
structure Sizes : Prop where
  /-- Size 0. -/
  x0 : x 0 = 0
  /-- Size 0. -/
  y0 : y 0 = 1
  /-- Size 1. -/
  x1 : x 1 = 1
  /-- Size 1. -/
  y1 : y 1 = 0
  /-- Size 2. -/
  x2 : x 2 = 1
  /-- Size 2. -/
  y2 : y 2 = 2 * z
  /-- Larger sizes. -/
  x3 : ∀ d, x (d + 3) = (1 + 2 * z) * x (d + 1) + 2 * z * x d
  /-- Larger sizes. -/
  y3 : ∀ d, y (d + 3) = (1 + 2 * z) * y (d + 1) + 2 * z * y d

end Lists

theorem iter_blk (a b : ℕ) (x y : ℚ⟦X⟧) (v : V5 ℚ⟦X⟧) :
    (M2 X)^[b] ((M X)^[a] (blk X x y v)) = blk X x y ((M2 X)^[b] ((M X)^[a] v)) := by
  have h1 : (M X)^[a] (blk X x y v) = blk X x y ((M X)^[a] v) := by
    induction a with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply', ih, M_blk, Function.iterate_succ_apply']
  rw [h1]
  generalize (M X)^[a] v = w
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', ih, M2, blk_blk, ← M2, Function.iterate_succ_apply']

/-- The form has its level after any number of blocks of size 1 and 2 after `v`. -/
def HoldsOn (F : V5 Pl) (p : ℤ) (v : V5 ℚ⟦X⟧) (A : ℕ) : Prop :=
  ∀ a b, Holds F p ((M2 X)^[b] ((M X)^[a] v)) (A + a + 2 * b)

theorem HoldsOn.blk {F : V5 Pl} {p : ℤ} {x y : ℕ → ℚ⟦X⟧} (hxy : Sizes X x y) {v : V5 ℚ⟦X⟧} {A : ℕ} (h : HoldsOn F p v A) (d : ℕ) :
    HoldsOn F p (blk X (x d) (y d) v) (A + d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | _ | d
    · rw [hxy.x0, hxy.y0, show V5.blk (X : ℚ⟦X⟧) 0 1 v = v by ext1 <;> simp [V5.blk]]
      exact h
    · rw [zero_add, hxy.x1, hxy.y1, show V5.blk (X : ℚ⟦X⟧) 1 0 v = M X v by ext1 <;> simp [V5.blk]]
      intro a b
      have := h (a + 1) b
      rw [Function.iterate_succ_apply] at this
      rwa [show A + 1 + a = A + (a + 1) by ring]
    · rw [zero_add, hxy.x2, hxy.y2]
      intro a b
      have := h a (b + 1)
      rw [Function.iterate_succ_apply', M2, ← iter_blk] at this
      rwa [show A + (1 + 1) + a + 2 * b = A + a + 2 * (b + 1) by ring]
    · intro a b
      have h1 := ih (d + 1) (by omega) a b
      have h0 := ih d (by omega) a b
      rw [Holds, iter_blk, val_blk] at h0 h1 ⊢
      rw [show d + 1 + 1 + 1 = d + 3 by ring, hxy.x3, hxy.y3]
      have h2 := (lev_two.mul h1).add ((lev_X_mul.2 (h0.C_mul (c := 2) (by norm_num))).mono
        (M := 2 + (((A + (d + 1) + a + 2 * b : ℕ) : ℚ) - p / 2)) (by push_cast; linarith))
      rw [show (C 2 : ℚ⟦X⟧) = 2 from map_ofNat C 2] at h2
      convert h2 using 1
      · push_cast; ring
      · ring

/-- **The levels for all arms.** -/
theorem targets_holds {x y : ℕ → ℚ⟦X⟧} (hxy : Sizes X x y) {s : Fixed} (hs : s ∈ targets) (l : List ℕ) :
    Holds s.F s.p (armOf X x y l) l.sum := by
  have key : ∀ l : List ℕ, HoldsOn s.F s.p (armOf X x y l) l.sum := by
    intro l
    induction l with
    | nil => intro a b; have := targets_holdsAt a b s hs; simpa [HoldsAt, arm] using this
    | cons d l ih => rw [List.sum_cons, add_comm]; exact ih.blk hxy d
  exact key l 0 0

end Parsimony.Series
