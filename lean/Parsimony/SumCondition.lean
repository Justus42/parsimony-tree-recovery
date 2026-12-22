module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The numerical condition (L*)

`ratio k i` is `ρ_(k+i)` for `n = 5k + 3`. The products `ρ_k ⋯ ρ_(k+j)` have to sum to at least `k - 2`, over
levels on which the flow lemma applies. The kernel computes this for `k < 150` with 18 exceptions, for larger
`k` every factor is at least 5/4.

Paper proof: `schranke-5k/BEWEIS.md`, section 6, "(L) über eine Summe".
-/

@[expose] public section

namespace Parsimony

open Finset

def ratio (k i : ℕ) : ℚ := (3 * k + 3 - 2 * i) / (2 * k + 2 * i + 2)

/-- The condition (L*) for `n = 5k + 3`. -/
def SumCondition (k : ℕ) : Prop :=
  ∃ J : ℕ, 4 * J ≤ k + 5 ∧ (k : ℚ) ≤ 2 + ∑ j ∈ range J, ∏ i ∈ range (j + 1), ratio k i

/-- The product of the first `J` ratios, and the sum of the first `J` products. -/
def partialSums (k : ℕ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | J + 1 => ((partialSums k J).1 * ratio k J, (partialSums k J).2 + (partialSums k J).1 * ratio k J)

theorem partialSums_eq (k J : ℕ) :
    partialSums k J = (∏ i ∈ range J, ratio k i, ∑ j ∈ range J, ∏ i ∈ range (j + 1), ratio k i) := by
  induction J with
  | zero => simp [partialSums]
  | succ J ih => rw [partialSums, ih, sum_range_succ, prod_range_succ]

/-- The numbers `k ≥ 2` for which (L*) fails. They need a table. -/
def exceptions : List ℕ := [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26]

theorem partialSums_small : ∀ k < 150, k ∈ exceptions ∨
    (k : ℚ) ≤ 2 + (partialSums k (min ((k + 5) / 4) 15)).2 := by
  decide +kernel

theorem one_le_ratio {k i : ℕ} (h : 4 * i ≤ k + 1) : 1 ≤ ratio k i := by
  have : 4 * (i : ℚ) ≤ k + 1 := by exact_mod_cast h
  rw [ratio, le_div_iff₀ (by positivity)]
  linarith

theorem five_quarters_le_ratio {k i : ℕ} (h : 10 * i ≤ k) : 5 / 4 ≤ ratio k i := by
  have : 10 * (i : ℚ) ≤ k := by exact_mod_cast h
  rw [ratio, le_div_iff₀ (by positivity)]
  linarith

theorem geometric_sum (J : ℕ) : ∑ j ∈ range J, (5 / 4 : ℚ) ^ (j + 1) = 5 * ((5 / 4) ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

theorem geometric_large {m : ℕ} (hm : 15 ≤ m) : (10 * m + 7 : ℚ) ≤ 5 * ((5 / 4) ^ (m + 1) - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : (15 : ℚ) ≤ m := by exact_mod_cast hm
    rw [pow_succ]
    push_cast
    linarith

theorem sumCondition {k : ℕ} (hk : k ∉ exceptions) : SumCondition k := by
  rcases lt_or_ge k 150 with h | h
  · refine ⟨min ((k + 5) / 4) 15, by omega, ?_⟩
    have := (partialSums_small k h).resolve_left hk
    rwa [partialSums_eq] at this
  · refine ⟨k / 10 + 1, by omega, ?_⟩
    have h1 : ∑ j ∈ range (k / 10 + 1), (5 / 4 : ℚ) ^ (j + 1) ≤
        ∑ j ∈ range (k / 10 + 1), ∏ i ∈ range (j + 1), ratio k i := by
      refine sum_le_sum fun j hj => ?_
      have hj := mem_range.1 hj
      calc (5 / 4 : ℚ) ^ (j + 1) = ∏ i ∈ range (j + 1), (5 / 4 : ℚ) := by rw [prod_const, card_range]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i hi =>
          five_quarters_le_ratio (by have := mem_range.1 hi; omega)
    rw [geometric_sum] at h1
    have h2 := geometric_large (m := k / 10) (by omega)
    have h3 : (k : ℚ) ≤ 10 * (k / 10 : ℕ) + 9 := by exact_mod_cast (by omega : k ≤ 10 * (k / 10) + 9)
    linarith

end Parsimony
