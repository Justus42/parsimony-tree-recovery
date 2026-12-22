module

public import Parsimony.Layers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A lower bound for the number of characters with a given score

`log_layer_ge`: with `N = n - v` the number `|A_v|` of characters with score `v` is at least
`2 ^ v * p ^ (-v) * (1 - p) ^ (v - N) / (N + 1)`, up to a factor that is close to 1 if `v / N` is close to `p`.
-/

@[expose] public section

namespace Parsimony

open Finset

/-- The largest term of the binomial theorem for `(v + w) ^ (v + w)` is the one with `v` factors `v`. -/
theorem choose_mul_pow_le (v w j : ℕ) (hj : j ≤ v + w) :
    v ^ j * w ^ (v + w - j) * (v + w).choose j ≤ v ^ v * w ^ w * (v + w).choose v := by
  have step : ∀ j < v + w, (v ^ (j + 1) * w ^ (v + w - (j + 1)) * (v + w).choose (j + 1)) * (j + 1) =
      (v ^ j * w ^ (v + w - (j + 1)) * (v + w).choose j) * (v * (v + w - j)) := fun j hj => by
    have := Nat.choose_succ_right_eq (v + w) j
    calc _ = v ^ (j + 1) * w ^ (v + w - (j + 1)) * ((v + w).choose (j + 1) * (j + 1)) := by ring
      _ = _ := by rw [this]; ring
  have eq : ∀ j < v + w, (v ^ j * w ^ (v + w - j) * (v + w).choose j) * (j + 1) =
      (v ^ j * w ^ (v + w - (j + 1)) * (v + w).choose j) * (w * (j + 1)) := fun j hj => by
    rw [show v + w - j = v + w - (j + 1) + 1 by omega, pow_succ]; ring
  have up : ∀ i, v + i ≤ v + w → v ^ (v + i) * w ^ (v + w - (v + i)) * (v + w).choose (v + i) ≤
      v ^ v * w ^ w * (v + w).choose v := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      refine le_trans ?_ (ih (by omega))
      refine Nat.le_of_mul_le_mul_right (c := v + i + 1) ?_ (by omega)
      rw [← add_assoc, step _ (by omega), eq _ (by omega)]
      refine Nat.mul_le_mul_left _ ?_
      rw [Nat.mul_comm w]
      exact Nat.mul_le_mul (by omega) (by omega)
  have down : ∀ i ≤ v, v ^ (v - i) * w ^ (v + w - (v - i)) * (v + w).choose (v - i) ≤
      v ^ v * w ^ w * (v + w).choose v := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      obtain ⟨l, hl⟩ : ∃ l, v - i = l + 1 := ⟨v - i - 1, by omega⟩
      have ih := ih (by omega)
      rw [hl] at ih
      rw [show v - (i + 1) = l by omega]
      refine le_trans (Nat.le_of_mul_le_mul_right (c := l + 1) ?_ (by omega)) ih
      rw [step _ (by omega), eq _ (by omega)]
      refine Nat.mul_le_mul_left _ ?_
      rw [Nat.mul_comm w]
      exact Nat.mul_le_mul (by omega) (by omega)
  rcases le_total v j with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact up i hj
  · have := down (v - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self h] at this

theorem add_pow_self_le (v w : ℕ) : (v + w) ^ (v + w) ≤ (v + w + 1) * (v ^ v * w ^ w * (v + w).choose v) := by
  rw [add_pow]
  refine (sum_le_card_nsmul _ _ _ fun j hj => choose_mul_pow_le v w j (by have := mem_range.1 hj; omega)).trans ?_
  simp

/-- `x log x` lies above its tangents, with the error made there. -/
theorem mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x * Real.log x ≤ x * Real.log y + (x ^ 2 / y - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  have h3 : x * (x / y - 1) = x ^ 2 / y - x := by ring
  linarith

theorem log_choose_ge (v w : ℕ) (h : 0 < v + w) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    -(v * Real.log p) - w * Real.log (1 - p) - (v - (v + w) * p) ^ 2 / ((v + w) * (p * (1 - p))) -
      Real.log (v + w + 1) ≤ Real.log ((v + w).choose v) := by
  have hN : (0 : ℝ) < v + w := by exact_mod_cast h
  have hq : 0 < 1 - p := by linarith
  have hc : (0 : ℝ) < (v + w).choose v := by exact_mod_cast Nat.choose_pos (Nat.le_add_right v w)
  have pw : ∀ a : ℕ, (0 : ℝ) < (a : ℝ) ^ a := fun a => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have : (0 : ℝ) < a := by exact_mod_cast ha
      positivity
  have h1 : ((v : ℝ) + w) ^ (v + w) ≤ (v + w + 1) * ((v : ℝ) ^ v * (w : ℝ) ^ w * (v + w).choose v) := by
    exact_mod_cast add_pow_self_le v w
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (mul_pos (mul_pos (pw v) (pw w)) hc).ne',
    Real.log_mul (mul_pos (pw v) (pw w)).ne' hc.ne', Real.log_mul (pw v).ne' (pw w).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  have h3 := mul_log_le (Nat.cast_nonneg (α := ℝ) v) (mul_pos hN hp)
  have h4 := mul_log_le (Nat.cast_nonneg (α := ℝ) w) (mul_pos hN hq)
  rw [Real.log_mul hN.ne' hp.ne'] at h3
  rw [Real.log_mul hN.ne' hq.ne'] at h4
  have h5 : (v : ℝ) ^ 2 / ((v + w) * p) - v + (w ^ 2 / ((v + w) * (1 - p)) - w) =
      (v - (v + w) * p) ^ 2 / ((v + w) * (p * (1 - p))) := by
    field_simp
    ring
  linarith

/-- **A lower bound for `|A_v|`.** -/
theorem log_layer_ge {n v : ℕ} (hv : 2 * v ≤ n) (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    v * Real.log 2 - v * Real.log p - (n - 2 * v) * Real.log (1 - p) -
      (v - (n - v) * p) ^ 2 / ((n - v) * (p * (1 - p))) - Real.log (n - v + 1) ≤ Real.log (layer n v) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hv
  have h1 := log_choose_ge v w (by omega) hp hp1
  have hc : (0 : ℝ) < (v + w).choose v := by exact_mod_cast Nat.choose_pos (Nat.le_add_right v w)
  have h2 : (2 : ℝ) ^ v * (v + w).choose v ≤ layer (2 * v + w) v := by
    rw [layer, show 2 * v + w - v = v + w by omega]
    push_cast
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) hc.ne', Real.log_pow] at h3
  push_cast
  rw [show (2 * v + w - v : ℝ) = v + w by ring, show (2 * v + w - 2 * v : ℝ) = w by ring]
  linarith

end Parsimony
