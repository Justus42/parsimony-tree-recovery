module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Power series that are nonnegative at a level

For a rational number `r` let `pw r = (1 + 2 z) ^ r`, as a power series in `z` with rational coefficients. For a number `N`
and `k ≥ 0` let `cf N k p` be the coefficient of `z ^ k` in `(1 - z) * (1 + 2 z) ^ ((3 k - 2 - N) / 2) * p`. The series `p` has
**level** `N`, written `Lev N p`, if `cf N k p ≥ 0` for all `k`.

These numbers are the coefficients of `(1 + 2 z) ^ (- N / 2) * p` in powers of `w = z * (1 + 2 z) ^ (- 3 / 2)`; this is why
`Lev M p` and `Lev N q` give `Lev (M + N) (p * q)` (`Lev.mul`). The series `z` has level 3, `1 + 2 z` has level 2, and
`1 + g z + ...` is covered by `lev_linear`. `SLev` is the strict version.
-/

@[expose] public section

namespace Parsimony.Series

open PowerSeries Finset

/-- `(1 + 2 z) ^ r`. -/
noncomputable def pw (r : ℚ) : ℚ⟦X⟧ := rescale 2 (binomialSeries ℚ r)

theorem pw_add (r s : ℚ) : pw (r + s) = pw r * pw s := by simp [pw]

@[simp] theorem pw_zero : pw 0 = 1 := by simp [pw]

theorem pw_one : pw 1 = 1 + 2 * X := by
  have := binomialSeries_nat (R := ℚ) (A := ℚ) 1
  rw [Nat.cast_one, pow_one] at this
  rw [pw, this, map_add, map_one, rescale_X]
  congr 1

theorem pw_nat (n : ℕ) : pw n = (1 + 2 * X) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, pw_add, ih, pw_one, pow_succ]

theorem coeff_pw_zero (r : ℚ) : coeff 0 (pw r) = 1 := by simp [pw, coeff_rescale]

theorem coeff_pw_succ (r : ℚ) (j : ℕ) : ((j : ℚ) + 1) * coeff (j + 1) (pw r) = 2 * (r - j) * coeff j (pw r) := by
  have h : ((j : ℚ) + 1) * Ring.choose r (j + 1) = (r - j) * Ring.choose r j := by
    have h0 := Ring.descPochhammer_eq_factorial_smul_choose r j
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (j + 1)
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, h0] at h1
    have h2 : (Polynomial.X - (j : Polynomial ℤ)).smeval r = r - j := by
      rw [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
    rw [h2, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul] at h1
    push_cast at h1
    have h3 : (j.factorial : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ h3
    linear_combination -h1
  simp only [pw, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one, pow_succ]
  linear_combination 2 ^ j * 2 * h

theorem coeff_pw_nonneg {r : ℚ} : ∀ j : ℕ, (j : ℚ) - 1 ≤ r → 0 ≤ coeff j (pw r)
  | 0, _ => by rw [coeff_pw_zero]; norm_num
  | j + 1, h => by
    push_cast at h
    have h1 := coeff_pw_nonneg j (by linarith)
    have h2 := coeff_pw_succ r j
    have h3 : 0 ≤ ((j : ℚ) + 1) * coeff (j + 1) (pw r) := by
      rw [h2]; exact mul_nonneg (by linarith) h1
    exact nonneg_of_mul_nonneg_right h3 (by positivity)

theorem coeff_pw_pos {r : ℚ} : ∀ j : ℕ, (j : ℚ) - 1 < r → 0 < coeff j (pw r)
  | 0, _ => by rw [coeff_pw_zero]; norm_num
  | j + 1, h => by
    push_cast at h
    have h1 := coeff_pw_pos j (by linarith)
    have h2 := coeff_pw_succ r j
    have h3 : 0 < ((j : ℚ) + 1) * coeff (j + 1) (pw r) := by
      rw [h2]; exact mul_pos (by linarith) h1
    exact pos_of_mul_pos_right h3 (by positivity)

theorem coeff_zero_mul' (p q : ℚ⟦X⟧) : coeff 0 (p * q) = coeff 0 p * coeff 0 q := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul]

/-- The coefficient of `z ^ k` in `(1 - z) * (1 + 2 z) ^ ((3 k - 2 - N) / 2) * p`. -/
noncomputable def cf (N : ℚ) (k : ℕ) (p : ℚ⟦X⟧) : ℚ := coeff k ((1 - X) * pw ((3 * k - 2 - N) / 2) * p)

theorem cf_add (N : ℚ) (k : ℕ) (p q : ℚ⟦X⟧) : cf N k (p + q) = cf N k p + cf N k q := by simp [cf, mul_add]

theorem cf_C_mul (N : ℚ) (k : ℕ) (c : ℚ) (p : ℚ⟦X⟧) : cf N k (C c * p) = c * cf N k p := by
  rw [cf, mul_left_comm, coeff_C_mul, cf]

theorem cf_pw_mul (N r : ℚ) (k : ℕ) (p : ℚ⟦X⟧) : cf N k (pw r * p) = cf (N - 2 * r) k p := by
  rw [cf, cf, show ((3 * k - 2 - (N - 2 * r)) / 2 : ℚ) = (3 * k - 2 - N) / 2 + r by ring, pw_add]
  congr 1; ring

theorem cf_X_mul (N : ℚ) (k : ℕ) (p : ℚ⟦X⟧) : cf N (k + 1) (X * p) = cf (N - 3) k p := by
  rw [cf, cf, show ((3 * (k + 1 : ℕ) - 2 - N) / 2 : ℚ) = (3 * k - 2 - (N - 3)) / 2 by push_cast; ring,
    mul_left_comm, coeff_succ_X_mul]

theorem cf_X_mul_zero (N : ℚ) (p : ℚ⟦X⟧) : cf N 0 (X * p) = 0 := by
  rw [cf, mul_left_comm, coeff_zero_X_mul]

theorem cf_zero (N : ℚ) (p : ℚ⟦X⟧) : cf N 0 p = coeff 0 p := by
  rw [cf, coeff_zero_mul', coeff_zero_mul', coeff_pw_zero]; simp

theorem coeff_one_sub_mul (k : ℕ) (p : ℚ⟦X⟧) : coeff (k + 1) ((1 - X) * p) = coeff (k + 1) p - coeff k p := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

/-- Only the constant term is left for the series `1`. -/
theorem cf_one (k : ℕ) : cf 0 (k + 1) 1 = 0 := by
  rw [cf, mul_one, coeff_one_sub_mul]
  have h := coeff_pw_succ ((3 * (k + 1 : ℕ) - 2 - 0) / 2) k
  have : (0 : ℚ) < k + 1 := by positivity
  push_cast at h ⊢
  have h2 : ((k : ℚ) + 1) * (coeff (k + 1) (pw ((3 * (k + 1) - 2 - 0) / 2)) - coeff k (pw ((3 * (k + 1) - 2 - 0) / 2))) = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left this.ne'

/-- `w = z * (1 + 2 z) ^ (- 3 / 2)`. -/
noncomputable def ww : ℚ⟦X⟧ := X * pw (-(3 / 2))

theorem cf_ww_mul (k : ℕ) (p : ℚ⟦X⟧) : cf 0 (k + 1) (ww * p) = cf 0 k p := by
  rw [ww, mul_assoc, cf_X_mul, cf_pw_mul]; congr 1; ring

theorem cf_ww_mul_zero (p : ℚ⟦X⟧) : cf 0 0 (ww * p) = 0 := by rw [ww, mul_assoc, cf_X_mul_zero]

/-- Every series is its constant term plus a multiple of `w`. -/
theorem exists_ww (p : ℚ⟦X⟧) : ∃ q, p = C (cf 0 0 p) + ww * q := by
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (show constantCoeff (p - C (coeff 0 p)) = 0 by simp)
  refine ⟨pw (3 / 2) * q, ?_⟩
  rw [ww, show X * pw (-(3 / 2)) * (pw (3 / 2) * q) = X * (pw (-(3 / 2) + 3 / 2) * q) by rw [pw_add]; ring,
    neg_add_cancel, pw_zero, one_mul, ← hq, cf_zero]
  ring

/-- The numbers `cf 0 k` behave like coefficients. -/
theorem cf_mul (k : ℕ) : ∀ p q : ℚ⟦X⟧, cf 0 k (p * q) = ∑ i ∈ range (k + 1), cf 0 i p * cf 0 (k - i) q := by
  induction k with
  | zero => intro p q; simp [cf_zero, coeff_zero_mul']
  | succ k ih =>
    intro p q
    obtain ⟨p', hp⟩ := exists_ww p
    have h1 : ∀ i, cf 0 (i + 1) p = cf 0 i p' := fun i => by
      conv_lhs => rw [hp]
      rw [cf_add, cf_ww_mul, ← mul_one (C _), cf_C_mul, cf_one]; ring
    have h2 : cf 0 (k + 1) (p * q) = cf 0 0 p * cf 0 (k + 1) q + cf 0 k (p' * q) := by
      conv_lhs => rw [hp]
      rw [add_mul, cf_add, cf_C_mul, mul_assoc, cf_ww_mul]
    rw [h2, ih, sum_range_succ' _ (k + 1), add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [h1, Nat.succ_sub_succ]

/-! ### Levels -/

/-- `p` has level `N`. -/
def Lev (N : ℚ) (p : ℚ⟦X⟧) : Prop := ∀ k, 0 ≤ cf N k p

/-- `p` strictly has level `N`. -/
def SLev (N : ℚ) (p : ℚ⟦X⟧) : Prop := ∀ k, 0 < cf N k p

theorem cf_eq (N : ℚ) (k : ℕ) (p : ℚ⟦X⟧) : cf N k p = cf 0 k (pw (-(N / 2)) * p) := by
  rw [cf_pw_mul]; congr 1; ring

theorem cf_mul_add (M N : ℚ) (k : ℕ) (p q : ℚ⟦X⟧) :
    cf (M + N) k (p * q) = ∑ i ∈ range (k + 1), cf M i p * cf N (k - i) q := by
  rw [cf_eq, show pw (-((M + N) / 2)) * (p * q) = (pw (-(M / 2)) * p) * (pw (-(N / 2)) * q) by
    rw [show -((M + N) / 2) = -(M / 2) + -(N / 2) by ring, pw_add]; ring, cf_mul]
  exact sum_congr rfl fun i _ => by rw [← cf_eq, ← cf_eq]

theorem Lev.mul {M N : ℚ} {p q : ℚ⟦X⟧} (hp : Lev M p) (hq : Lev N q) : Lev (M + N) (p * q) := fun k => by
  rw [cf_mul_add]; exact sum_nonneg fun i _ => mul_nonneg (hp i) (hq _)

theorem SLev.mul {M N : ℚ} {p q : ℚ⟦X⟧} (hp : SLev M p) (hq : Lev N q) (h0 : 0 < coeff 0 q) : SLev (M + N) (p * q) := fun k => by
  rw [cf_mul_add]
  refine sum_pos' (fun i _ => mul_nonneg (hp i).le (hq _)) ⟨k, self_mem_range_succ k, ?_⟩
  rw [Nat.sub_self, cf_zero]; exact mul_pos (hp k) h0

theorem Lev.add {N : ℚ} {p q : ℚ⟦X⟧} (hp : Lev N p) (hq : Lev N q) : Lev N (p + q) := fun k => by
  rw [cf_add]; exact add_nonneg (hp k) (hq k)

theorem SLev.add {N : ℚ} {p q : ℚ⟦X⟧} (hp : SLev N p) (hq : Lev N q) : SLev N (p + q) := fun k => by
  rw [cf_add]; exact add_pos_of_pos_of_nonneg (hp k) (hq k)

theorem Lev.zero (N : ℚ) : Lev N 0 := fun k => by simp [cf]

theorem Lev.C_mul {N c : ℚ} {p : ℚ⟦X⟧} (hc : 0 ≤ c) (hp : Lev N p) : Lev N (C c * p) := fun k => by
  rw [cf_C_mul]; exact mul_nonneg hc (hp k)

theorem Lev.of_C_mul {N c : ℚ} {p : ℚ⟦X⟧} (hc : 0 < c) (hp : Lev N (C c * p)) : Lev N p := fun k => by
  have := hp k; rw [cf_C_mul] at this; exact nonneg_of_mul_nonneg_right this hc

theorem lev_X_mul {N : ℚ} {p : ℚ⟦X⟧} : Lev (N + 3) (X * p) ↔ Lev N p := by
  constructor
  · intro h k
    have := h (k + 1)
    rwa [cf_X_mul, add_sub_cancel_right] at this
  · rintro h (_ | k)
    · rw [cf_X_mul_zero]
    · rw [cf_X_mul, add_sub_cancel_right]; exact h k

/-- The condition under which `1 + g z` has level `w`. It holds for `w = g` between 0 and 2, and for `w = - 3 c / (1 - c)`
and `g = - c` with `c` between 0 and 1. -/
theorem lev_linear {g w : ℚ} (hw : w ≤ 2) (h1 : w ≤ g)
    (h2 : ∀ k : ℕ, 0 ≤ ((k : ℚ) + 2) * (3 * g - w - w * g) - w * (2 - w)) : Lev w (1 + C g * X) := by
  rintro (_ | _ | k)
  · rw [cf_zero]; simp
  · rw [cf, mul_assoc, coeff_one_sub_mul]
    have h := coeff_pw_succ ((3 * (0 + 1 : ℕ) - 2 - w) / 2) 0
    simp only [mul_add, mul_one, map_add, coeff_pw_zero, coeff_zero_mul'] at h ⊢
    rw [show ∀ p : ℚ⟦X⟧, p * (C g * X) = X * (C g * p) from fun p => by ring, coeff_succ_X_mul, coeff_C_mul,
      coeff_pw_zero, coeff_zero_X]
    push_cast at h ⊢
    linarith
  · rw [cf, mul_assoc, coeff_one_sub_mul]
    set r : ℚ := (3 * (k + 1 + 1 : ℕ) - 2 - w) / 2 with hr
    have e1 := coeff_pw_succ r (k + 1)
    have e0 := coeff_pw_succ r k
    have hp : 0 ≤ coeff k (pw r) := coeff_pw_nonneg k (by rw [hr]; push_cast; linarith)
    simp only [mul_add, mul_one, map_add]
    rw [show pw r * (C g * X) = X * (C g * pw r) by ring, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul]
    set a := coeff k (pw r)
    set b := coeff (k + 1) (pw r)
    set c := coeff (k + 1 + 1) (pw r)
    have hk : (0 : ℚ) < ((k : ℚ) + 1) * (k + 2) := by positivity
    refine nonneg_of_mul_nonneg_right (a := ((k : ℚ) + 1) * (k + 2)) ?_ hk
    have key : ((k : ℚ) + 1) * (k + 2) * (c + g * b - (b + g * a)) = a * (((k : ℚ) + 2) * (3 * g - w - w * g) - w * (2 - w)) := by
      rw [hr] at e0 e1
      push_cast at e0 e1
      linear_combination (k + 1) * e1 + (k + 2 - w + (k + 2) * (g - 1)) * e0
    rw [key]
    exact mul_nonneg hp (h2 k)

theorem lev_pw {r : ℚ} (hr : 0 ≤ r) : Lev 0 (pw r) := by
  intro k
  rw [← mul_one (pw r), cf_pw_mul]
  have := lev_linear (g := 0) (w := 0 - 2 * r) (by linarith) (by linarith)
    (fun k => by have : (0 : ℚ) ≤ k := by positivity
                 nlinarith [mul_nonneg this hr, mul_nonneg hr hr])
  simpa using this k

theorem slev_pw {r : ℚ} (hr : 0 < r) : SLev 0 (pw r) := by
  rintro (_ | _ | k)
  · rw [cf_zero, coeff_pw_zero]; norm_num
  · rw [← mul_one (pw r), cf_pw_mul, cf, mul_one, coeff_one_sub_mul]
    have h := coeff_pw_succ ((3 * (0 + 1 : ℕ) - 2 - (0 - 2 * r)) / 2) 0
    rw [coeff_pw_zero] at h ⊢
    push_cast at h ⊢
    linarith
  · rw [← mul_one (pw r), cf_pw_mul, cf, mul_one, coeff_one_sub_mul]
    set s : ℚ := (3 * (k + 1 + 1 : ℕ) - 2 - (0 - 2 * r)) / 2 with hs
    have e1 := coeff_pw_succ s (k + 1)
    have hp : 0 < coeff (k + 1) (pw s) := coeff_pw_pos (k + 1) (by rw [hs]; push_cast; linarith)
    have hk : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    refine pos_of_mul_pos_right (a := (k : ℚ) + 2) ?_ hk.le
    rw [hs] at e1
    push_cast at e1
    rw [show ((k : ℚ) + 2) * (coeff (k + 1 + 1) (pw s) - coeff (k + 1) (pw s)) = 2 * r * coeff (k + 1) (pw s) by
      rw [hs]; push_cast; linear_combination e1]
    positivity

theorem Lev.mono {M N : ℚ} (h : M ≤ N) {p : ℚ⟦X⟧} (hp : Lev N p) : Lev M p := by
  intro k
  have := (lev_pw (r := (N - M) / 2) (by linarith)).mul hp k
  rw [zero_add, cf_pw_mul] at this
  convert this using 2; ring

theorem Lev.strict {M N : ℚ} (h : M < N) {p : ℚ⟦X⟧} (hp : Lev N p) (h0 : 0 < coeff 0 p) : SLev M p := by
  intro k
  have := (slev_pw (r := (N - M) / 2) (by linarith)).mul hp h0 k
  rw [zero_add, cf_pw_mul] at this
  convert this using 2; ring

theorem Lev.congr {N : ℚ} {p q : ℚ⟦X⟧} (hp : Lev N p) (h : p = q) : Lev N q := h ▸ hp

theorem SLev.congr {N : ℚ} {p q : ℚ⟦X⟧} (hp : SLev N p) (h : p = q) : SLev N q := h ▸ hp

theorem SLev.congr_level {M N : ℚ} {p : ℚ⟦X⟧} (hp : SLev M p) (h : M = N) : SLev N p := h ▸ hp

theorem SLev.lev {N : ℚ} {p : ℚ⟦X⟧} (hp : SLev N p) : Lev N p := fun k => (hp k).le

theorem SLev.mono {M N : ℚ} (h : M ≤ N) {p : ℚ⟦X⟧} (hp : SLev N p) : SLev M p := by
  rcases h.eq_or_lt with rfl | h
  · exact hp
  · exact hp.lev.strict h (by simpa [cf_zero] using hp 0)

theorem lev_one : Lev 0 1 := by simpa using lev_pw le_rfl

theorem lev_X : Lev 3 X := by simpa using lev_X_mul.2 lev_one

end Parsimony.Series
