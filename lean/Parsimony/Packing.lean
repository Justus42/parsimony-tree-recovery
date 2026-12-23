module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# Many small numbers in one large number

The kernel is fast with large integers. So many integers `v₀, v₁, …` are packed into `v₀ + B v₁ + B² v₂ + ⋯`
(`packInt`), and many polynomials in the same way (`packPoly`). This file says how to get information back: a polynomial
with small coefficients is known from its value at a large number (`eval_inj`), and one bitwise operation tests whether
all packed integers are nonnegative (`nonneg_of_test`).
-/

@[expose] public section

namespace Parsimony

open Polynomial

/-! ## Packing -/

/-- `v₀ + B v₁ + B² v₂ + ⋯` -/
def packInt (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | v :: l => v + B * packInt B l

/-- `p₀ + B p₁ + B² p₂ + ⋯` -/
noncomputable def packPoly (B : ℤ) : List ℤ[X] → ℤ[X]
  | [] => 0
  | p :: l => p + C B * packPoly B l

theorem coeff_packPoly (B : ℤ) (l : List ℤ[X]) (i : ℕ) : (packPoly B l).coeff i = packInt B (l.map (·.coeff i)) := by
  induction l with
  | nil => simp [packPoly, packInt]
  | cons p l ih => simp [packPoly, packInt, ih]

theorem packPoly_append (B : ℤ) (l l' : List ℤ[X]) :
    packPoly B (l ++ l') = packPoly B l + C (B ^ l.length) * packPoly B l' := by
  induction l with
  | nil => simp [packPoly]
  | cons p l ih => simp only [List.cons_append, packPoly, ih, List.length_cons, pow_succ, C_mul]; ring

section Map

variable {ι : Type*} (B : ℤ) (J : List ι)

theorem packPoly_add_mul (c : ℤ[X]) (g h : ι → ℤ[X]) :
    packPoly B (J.map fun j => g j + c * h j) = packPoly B (J.map g) + c * packPoly B (J.map h) := by
  induction J with
  | nil => simp [packPoly]
  | cons j J ih => simp only [List.map_cons, packPoly, ih]; ring

theorem packInt_add_mul (c : ℤ) (g h : ι → ℤ) :
    packInt B (J.map fun j => g j + c * h j) = packInt B (J.map g) + c * packInt B (J.map h) := by
  induction J with
  | nil => simp [packInt]
  | cons j J ih => simp only [List.map_cons, packInt, ih]; ring

theorem packInt_sub (g h : ι → ℤ) :
    packInt B (J.map fun j => g j - h j) = packInt B (J.map g) - packInt B (J.map h) := by
  have := packInt_add_mul B J (-1) g h
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this

end Map

/-! ## Testing all signs at once -/

/-- `1 + B + ⋯ + B ^ (S - 1)` for `B = 2 ^ W`. -/
def ones (W S : ℕ) : ℕ := (2 ^ (W * S) - 1) / (2 ^ W - 1)

theorem ones_succ {W : ℕ} (hW : 1 ≤ W) (S : ℕ) : ones W (S + 1) = 1 + 2 ^ W * ones W S := by
  have h1 : ∀ S, (2 ^ W - 1) ∣ (2 ^ (W * S) - 1) := fun S => by
    rw [pow_mul]
    zify [Nat.one_le_two_pow (n := W), Nat.one_le_pow S _ (Nat.two_pow_pos W)]
    exact sub_one_dvd_pow_sub_one _ _
  have h0 : 2 ≤ 2 ^ W := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hW
  obtain ⟨c, hc⟩ := h1 S
  have h2 : 2 ^ (W * (S + 1)) - 1 = (2 ^ W - 1) * (1 + 2 ^ W * c) := by
    have h3 : 1 ≤ 2 ^ (W * S) := Nat.one_le_two_pow
    zify [h3, show 1 ≤ 2 ^ (W * (S + 1)) from Nat.one_le_two_pow, show 1 ≤ 2 ^ W by omega] at hc ⊢
    rw [mul_add, pow_add, mul_one]
    linear_combination (2 : ℤ) ^ W * hc
  rw [ones, ones, h2, hc, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

theorem ones_eq_packInt {W : ℕ} (hW : 1 ≤ W) {ι : Type*} (J : List ι) :
    (ones W J.length : ℤ) = packInt (2 ^ W) (J.map fun _ => 1) := by
  induction J with
  | nil => simp [ones, packInt]
  | cons j J ih => rw [List.length_cons, ones_succ hW]; push_cast; rw [ih]; rfl

/-- One bitwise operation tests the signs of all packed numbers: after adding `⟨half, half, …⟩`, all fields must have
their highest bit. -/
theorem nonneg_of_land {W : ℕ} : ∀ (l : List ℤ), (∀ v ∈ l, 2 * |v| < 2 ^ (W + 1)) →
    0 ≤ packInt (2 ^ (W + 1)) l + (2 ^ W * ones (W + 1) l.length : ℕ) ∧
    (Nat.land (packInt (2 ^ (W + 1)) l + (2 ^ W * ones (W + 1) l.length : ℕ)).toNat (2 ^ W * ones (W + 1) l.length) =
      2 ^ W * ones (W + 1) l.length → ∀ v ∈ l, 0 ≤ v)
  | [], _ => by simp [packInt, ones]
  | v :: l, h => by
    obtain ⟨h1, h2⟩ := nonneg_of_land l fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hv := h v List.mem_cons_self
    set p := packInt (2 ^ (W + 1)) l + (2 ^ W * ones (W + 1) l.length : ℕ) with hp
    set o := 2 ^ W * ones (W + 1) l.length with ho
    have hpow : (2 : ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
    have hpowN : (2 : ℕ) ^ (W + 1) = 2 * 2 ^ W := by ring
    have hab := abs_lt.1 (show |v| < 2 ^ W by linarith)
    have e1 : 2 ^ W * ones (W + 1) (v :: l).length = 2 ^ W + 2 ^ (W + 1) * o := by
      rw [List.length_cons, ones_succ (by omega), ho]; ring
    have e2 : packInt (2 ^ (W + 1)) (v :: l) + (2 ^ W * ones (W + 1) (v :: l).length : ℕ) =
        (v + 2 ^ W) + 2 ^ (W + 1) * p := by
      rw [e1, packInt, hp]; push_cast; ring
    have h3 : 0 ≤ v + 2 ^ W := by linarith
    have h4 : 0 ≤ (v + 2 ^ W) + 2 ^ (W + 1) * p := by positivity
    rw [e2]
    refine ⟨h4, fun h5 => ?_⟩
    rw [e1] at h5
    have e3 : ((v + 2 ^ W) + 2 ^ (W + 1) * p).toNat = (v + 2 ^ W).toNat + 2 ^ (W + 1) * p.toNat := by
      zify
      rw [Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h1]
    have h6 : (v + 2 ^ W).toNat < 2 ^ (W + 1) := by zify; rw [Int.toNat_of_nonneg h3]; linarith
    have h7 : 2 ^ W < 2 ^ (W + 1) := by rw [hpowN]; have := Nat.two_pow_pos W; omega
    rw [e3] at h5
    have h5 : ((v + 2 ^ W).toNat + 2 ^ (W + 1) * p.toNat) &&& (2 ^ W + 2 ^ (W + 1) * o) = 2 ^ W + 2 ^ (W + 1) * o := h5
    have h8 : p.toNat &&& o = o := by
      have := congrArg (· / 2 ^ (W + 1)) h5
      simp only [Nat.and_div_two_pow] at this
      rwa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt h6, Nat.div_eq_of_lt h7, Nat.zero_add, Nat.zero_add] at this
    have h9 : (v + 2 ^ W).toNat &&& 2 ^ W = 2 ^ W := by
      have := congrArg (· % 2 ^ (W + 1)) h5
      simp only [Nat.and_mod_two_pow] at this
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7] at this
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · have := Nat.and_le_left (n := (w + 2 ^ W).toNat) (m := 2 ^ W)
      rw [h9] at this
      zify at this
      rw [Int.toNat_of_nonneg h3] at this
      linarith
    · exact h2 h8 w hw

end Parsimony
