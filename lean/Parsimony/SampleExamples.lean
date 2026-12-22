module

public import Parsimony.SampleLower
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The probability as a measure, and examples

* `measure_winsSample`: `winProb` is the probability of the event `WinsSample` for `m` independent characters that are
  uniformly distributed on `A_k(T)`, in the language of measure theory.
* `caterpillar24_winProb`: a tree that meets the hypotheses of `one_sub_le_winProb`.
* `quartetA_winProb`: the exact probability for four leaves.
-/

@[expose] public section

namespace Parsimony

open Finset MeasureTheory ProbabilityTheory

namespace PhyloTree

/-- `winProb` is the measure of the winning samples, if the `m` characters are independent (`Measure.pi`) and uniformly
distributed on `A_k(T)` (`uniformOn`). -/
theorem measure_winsSample {X : Type*} [Fintype X] (T : PhyloTree X) {k : ℕ} (hk : (T.alignment k).Nonempty) (m : ℕ) :
    (Measure.pi fun _ : Fin m => uniformOn (T.alignment k : Set (Character X))).real {x | T.WinsSample x} = T.winProb k m := by
  classical
  have hprob : IsProbabilityMeasure (uniformOn (T.alignment k : Set (Character X))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hk
  have hpt : ∀ f : Character X, (uniformOn (T.alignment k : Set (Character X))).real {f} =
      if f ∈ T.alignment k then (1 : ℝ) / #(T.alignment k) else 0 := by
    intro f
    rw [measureReal_def, uniformOn, cond_apply (Set.toFinite _).measurableSet]
    by_cases hf : f ∈ T.alignment k
    · rw [Set.inter_eq_right.2 (by simpa using hf), Measure.count_singleton, Measure.count_apply_finset]
      simp [hf]
    · rw [Set.inter_singleton_eq_empty.2 (by simpa using hf)]
      simp [hf]
  let W : Finset (Fin m → Character X) := univ.filter fun x => T.WinsSample x
  have hS : {x : Fin m → Character X | T.WinsSample x} = (W : Set (Fin m → Character X)) := by
    ext x; simp [W]
  rw [hS, ← sum_measureReal_singleton]
  have hx : ∀ x : Fin m → Character X, (Measure.pi fun _ : Fin m => uniformOn (T.alignment k : Set (Character X))).real {x} =
      if x ∈ T.samples k m then (1 : ℝ) / #(T.samples k m) else 0 := by
    intro x
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [← measureReal_def, hpt]
    by_cases h : x ∈ T.samples k m
    · rw [ite_eq_left h, prod_congr rfl fun j _ => ite_eq_left (Fintype.mem_piFinset.1 h j), prod_const, card_univ, Fintype.card_fin,
        samples, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      simp
    · rw [ite_eq_right h]
      obtain ⟨j, hj⟩ : ∃ j, x j ∉ T.alignment k := by
        by_contra hcon
        push Not at hcon
        exact h (Fintype.mem_piFinset.2 hcon)
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [sum_congr rfl fun x _ => hx x, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, winProb]
  congr 3
  ext x; simp [W, and_comm]

end PhyloTree

namespace Examples

open PhyloTree

/-- 24 leaves in a row. -/
def caterpillar24 : PhyloTree (Fin 24) :=
  ofParent (m := 45) (by decide)
    ![24, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 45,
      25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 45]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The hypotheses of `one_sub_le_winProb` can be met: `k = 1`, `n = 24`, `δ = 1/2`, `m = 1600`. -/
theorem winProb_24 (T : PhyloTree (Fin 24)) : 1 - 1 / 2 ≤ T.winProb 1 1600 := by
  refine T.one_sub_le_winProb le_rfl (by simp) (by norm_num) (by norm_num) ?_
  have h1 : 2 * Real.log (2 * (Fintype.card (Fin 24) : ℝ)) + Real.log (2 / (1 / 2)) = Real.log 9216 := by
    rw [← Real.log_rpow (by simp), ← Real.log_mul (by simp) (by norm_num)]
    norm_num
  have h2 : Real.log 9216 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this 10)
  rw [h1, Fintype.card_fin]
  norm_num
  linarith

theorem caterpillar24_winProb : 1 - 1 / 2 ≤ caterpillar24.winProb 1 1600 := winProb_24 _

/-- The hypotheses of Theorem 5 can be met as well. -/
theorem bound_24 : Fintype.card (Fin 24) ≤ 12 * 2 ^ 1600 :=
  card_le_of_winProb (by simp) (k := 1) (by simp) le_rfl winProb_24

/-- Four leaves, one change: `T` wins if its only inner split was drawn, with probability `1 - (4/5) ^ m`. -/
theorem quartetA_winProb (m : ℕ) : quartetA.winProb 1 m = 1 - (4 / 5) ^ m := by
  rw [quartetA.winProb_one (by simp) m]
  simp [sum_range_succ]
  norm_num
  ring

end Examples

end Parsimony
