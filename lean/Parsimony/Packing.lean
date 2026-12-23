module

public import Parsimony.OneSize
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Positivity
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

theorem packInt_sum {κ : Type*} (S : Finset κ) (c d : κ → ℤ) (g h : κ → ι → ℤ) :
    packInt B (J.map fun j => ∑ i ∈ S, (g i j * c i + h i j * d i)) =
      ∑ i ∈ S, (packInt B (J.map (g i)) * c i + packInt B (J.map (h i)) * d i) := by
  induction J with
  | nil => simp [packInt]
  | cons j J ih =>
    simp only [List.map_cons, packInt, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end Map

theorem abs_packInt_le {B b : ℤ} (hB : 1 ≤ B) (hb : 0 ≤ b) : ∀ l : List ℤ, (∀ v ∈ l, |v| ≤ b) →
    |packInt B l| * (B - 1) ≤ b * (B ^ l.length - 1)
  | [], _ => by simp [packInt]
  | v :: l, h => by
    have h1 := abs_packInt_le hB hb l fun v hv => h v (List.mem_cons_of_mem _ hv)
    have h2 := h v List.mem_cons_self
    have h3 : |packInt B (v :: l)| ≤ |v| + B * |packInt B l| := by
      rw [packInt]
      refine (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ B)])
    have h4 : 0 ≤ B - 1 := by linarith
    calc |packInt B (v :: l)| * (B - 1) ≤ (|v| + B * |packInt B l|) * (B - 1) := mul_le_mul_of_nonneg_right h3 h4
      _ = |v| * (B - 1) + B * (|packInt B l| * (B - 1)) := by ring
      _ ≤ b * (B - 1) + B * (b * (B ^ l.length - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_right h2 h4) (mul_le_mul_of_nonneg_left h1 (by linarith))
      _ = _ := by rw [List.length_cons, pow_succ]; ring

theorem abs_packInt_lt {B b : ℤ} (hb : 0 ≤ b) (hB : 2 * b < B - 1) {l : List ℤ} (h : ∀ v ∈ l, |v| ≤ b) :
    2 * |packInt B l| < B ^ l.length := by
  have h1 := abs_packInt_le (by linarith) hb l h
  have h2 : (1 : ℤ) ≤ B ^ l.length := one_le_pow₀ (by linarith)
  by_contra hcon
  have h3 : B ^ l.length * (B - 1) ≤ 2 * |packInt B l| * (B - 1) := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by linarith)
  nlinarith

/-! ## A polynomial with small coefficients is known from one value -/

theorem eq_zero_of_eval_eq_zero {Z : ℤ} : ∀ (n : ℕ) (p : ℤ[X]), p.natDegree < n → (∀ i, |p.coeff i| < Z) → p.eval Z = 0 →
    p = 0
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, p, hd, hp, h => by
    have h1 := X_mul_divX_add p
    have hZ : 0 < Z := (abs_nonneg _).trans_lt (hp 0)
    have h2 : Z * p.divX.eval Z + p.coeff 0 = 0 := by
      rw [← h1] at h; simpa using h
    have h3 : p.coeff 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-p.divX.eval Z, by linarith⟩ (hp 0)
    have h4 : p.divX.eval Z = 0 := by
      rw [h3, add_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_left hZ.ne'
    have h5 : p.divX = 0 := by
      by_cases h0 : p.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero h0, divX_C]
      · refine eq_zero_of_eval_eq_zero n p.divX ?_ (fun i => by rw [coeff_divX]; exact hp _) h4
        rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    rw [← h1, h5, h3]; simp

theorem eval_inj {Z : ℤ} {p q : ℤ[X]} (hp : ∀ i, 2 * |p.coeff i| < Z) (hq : ∀ i, 2 * |q.coeff i| ≤ Z)
    (h : p.eval Z = q.eval Z) : p = q := by
  refine sub_eq_zero.1 (eq_zero_of_eval_eq_zero _ (p - q) (Nat.lt_succ_self _) (fun i => ?_) (by rw [eval_sub, h, sub_self]))
  rw [coeff_sub]
  have := abs_sub (p.coeff i) (q.coeff i)
  linarith [hp i, hq i]

/-- The polynomial with the coefficients in the list. -/
noncomputable def ofList : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * ofList l

theorem coeff_ofList : ∀ (l : List ℤ) (i : ℕ), (ofList l).coeff i = l.getD i 0
  | [], i => by simp [ofList]
  | a :: l, 0 => by simp [ofList]
  | a :: l, i + 1 => by simp only [ofList, coeff_add, coeff_C_succ, coeff_X_mul, coeff_ofList l i, zero_add, List.getD_cons_succ]

/-- The digits of `P` in base `Z`, between `-Z / 2` and `Z / 2`, and the rest. -/
def digits (Z half : ℤ) : ℕ → ℤ → List ℤ × ℤ
  | 0, P => ([], P)
  | n + 1, P =>
    let s := P + half
    let r := digits Z half n (s / Z)
    ((s % Z - half) :: r.1, r.2)

theorem digits_spec {Z half : ℤ} (hZ : 0 < Z) (hh : 2 * half = Z) : ∀ (n : ℕ) (P : ℤ),
    (digits Z half n P).1.length = n ∧ (∀ v ∈ (digits Z half n P).1, 2 * |v| ≤ Z) ∧
      ((digits Z half n P).2 = 0 → (ofList (digits Z half n P).1).eval Z = P)
  | 0, P => by simp [digits, ofList, eq_comm]
  | n + 1, P => by
    obtain ⟨h1, h2, h3⟩ := digits_spec hZ hh n ((P + half) / Z)
    refine ⟨by simp [digits, h1], ?_, fun h => ?_⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · have := Int.emod_nonneg (P + half) hZ.ne'
        have := Int.emod_lt_of_pos (P + half) hZ
        rcases abs_cases ((P + half) % Z - half) with h | h <;> linarith
      · exact h2 v hv
    · have := h3 h
      simp only [digits, ofList, eval_add, eval_mul, eval_C, eval_X, this]
      linarith [Int.emod_add_mul_ediv (P + half) Z]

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

/-- One bitwise operation: all fields of `V + ⟨half, half, …⟩` have their highest bit. -/
def nonnegTest (H : ℕ) (V : ℤ) : Bool := Nat.beq (Nat.land (V + H).toNat H) H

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

/-- If the test succeeds, all packed numbers are nonnegative. -/
theorem nonneg_of_test {W S : ℕ} {l : List ℤ} (hS : l.length = S) (h : ∀ v ∈ l, 2 * |v| < 2 ^ (W + 1))
    (ht : nonnegTest (2 ^ W * ones (W + 1) S) (packInt (2 ^ (W + 1)) l) = true) : ∀ v ∈ l, 0 ≤ v := by
  subst hS
  exact (nonneg_of_land l h).2 (Nat.eq_of_beq_eq_true ht)

end Parsimony
