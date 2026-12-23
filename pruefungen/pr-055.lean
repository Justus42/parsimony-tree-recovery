import Parsimony
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Probability.Independence.Basic

/-! Review of pull request 55. Statements written out again by the reviewer; every `example` is closed by the theorem of
the pull request, so a deviation would be a type error. Run in `lean/`: `lake env lean ../pruefungen/pr-055.lean`. -/

open Parsimony Parsimony.PhyloTree Finset MeasureTheory ProbabilityTheory
open scoped Nat

/-! ## Definitions, unfolded -/

example {X : Type} (T : PhyloTree X) {m : ℕ} (x : Fin m → X → Bool) :
    T.WinsSample x ↔ ∀ S : PhyloTree X, (¬ ∃ i : T.graph ≃g S.graph, ∀ a, i (T.leaf a) = S.leaf a) →
      ∑ j, T.score (x j) < ∑ j, S.score (x j) := Iff.rfl

example {X : Type} [Fintype X] (T : PhyloTree X) (k m : ℕ) (x : Fin m → X → Bool) :
    x ∈ T.samples k m ↔ ∀ j, T.score (x j) = k := by simp [samples, Fintype.mem_piFinset]

open Classical in
example {X : Type} [Fintype X] (T : PhyloTree X) (k m : ℕ) :
    T.winProb k m = ((#{x ∈ T.samples k m | T.WinsSample x} : ℕ) : ℝ) / ((#(T.samples k m) : ℕ) : ℝ) := rfl

/-- `winProb` for arbitrary random variables: independent, each uniform on `A_k(T)`, on any probability space. -/
theorem review_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Type} [Fintype X] (T : PhyloTree X) {k m : ℕ} (hk : 2 * k ≤ Fintype.card X) (hX : 2 ≤ Fintype.card X)
    (Z : Fin m → Ω → (X → Bool)) (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z P)
    (hunif : ∀ j, ∀ f : X → Bool, P (Z j ⁻¹' {f}) = if T.score f = k then ((#(T.alignment k) : ℕ) : ENNReal)⁻¹ else 0) :
    P.real {ω | T.WinsSample fun j => Z j ω} = T.winProb k m := by
  classical
  have hne : (T.alignment k).Nonempty := card_pos.1 (by rw [T.card_alignment_eq_layer hX]; exact layer_pos hk)
  have hlaw : ∀ j, P.map (Z j) = uniformOn (T.alignment k : Set (X → Bool)) := fun j => by
    refine Measure.ext_of_singleton fun f => ?_
    rw [Measure.map_apply (hZ j) (measurableSet_singleton f), hunif, uniformOn,
      cond_apply (Set.toFinite _).measurableSet, Measure.count_apply_finset]
    by_cases hf : T.score f = k
    · rw [Set.inter_eq_right.2 (by simpa using hf), Measure.count_singleton]; simp [hf]
    · rw [Set.inter_singleton_eq_empty.2 (by simpa using hf)]; simp [hf]
  rw [← T.measure_winsSample hne m]
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun j => (hZ j).aemeasurable).1 hind
  simp only [hlaw] at h1
  rw [← h1, measureReal_def, measureReal_def, Measure.map_apply (Measurable.of_eval hZ) (Set.toFinite _).measurableSet]
  rfl

/-! ## The statements -/

/-- Theorem 1, formula. -/
example {X : Type} [Fintype X] (T : PhyloTree X) (n m : ℕ) (hn : Fintype.card X = n) (h4 : 4 ≤ n) :
    T.winProb 1 m = ∑ j ∈ range (n - 3 + 1), (-1 : ℝ) ^ j * ((n - 3).choose j : ℝ) * ((1 : ℝ) - (j : ℝ) / (2 * (n : ℝ) - 3)) ^ m := by
  subst hn; exact winProb_one h4 T m

/-- Theorem 1, number of characters. -/
example {X : Type} [Fintype X] (T : PhyloTree X) (n m : ℕ) (hn : Fintype.card X = n) (h4 : 4 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hm : (m : ℝ) ≥ (2 * (n : ℝ) - 3) * Real.log (((n : ℝ) - 3) / δ)) : T.winProb 1 m ≥ 1 - δ := by
  subst hn; exact one_sub_le_winProb_one h4 T hδ hm

/-- Theorem 2. -/
example {X : Type} [Fintype X] (T : PhyloTree X) (n k m : ℕ) (hn : Fintype.card X = n) (hk : 1 ≤ k)
    (h : n ≥ 16 * k ^ 2 + 8 * k) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hm : (m : ℝ) ≥ (32 / 9 : ℝ) * (k : ℝ) * (4 : ℝ) ^ (k - 1) * (2 * (n : ℝ) - 3) *
      (2 * Real.log (2 * (n : ℝ)) + Real.log (2 / δ))) : T.winProb k m ≥ 1 - δ := by
  subst hn; exact T.one_sub_le_winProb hk h hδ (by linarith) hm

open Classical in
/-- Theorem 5, for a rule without randomness of its own. -/
example {X : Type} [Fintype X] (n k m : ℕ) (hn : Fintype.card X = n) (h2 : 2 ≤ n) (hk : 1 ≤ k) (hk' : 2 * k ≤ n)
    (δ : ℝ) (hδ : δ < 1) (A : (Fin m → X → Bool) → PhyloTree X)
    (hA : ∀ T : PhyloTree X, ((#{x ∈ T.samples k m | T.Same (A x)} : ℕ) : ℝ) / ((#(T.samples k m) : ℕ) : ℝ) ≥ 1 - δ)
    (T₀ : PhyloTree X) :
    (m : ℝ) ≥ Real.log ((1 - δ) * ((2 * n - 5)‼ : ℕ)) / Real.log ((2 : ℝ) ^ n / ((#(T₀.alignment k) : ℕ) : ℝ)) := by
  subst hn; rw [T₀.card_alignment_eq_layer h2]; exact log_div_log_le_of_method h2 hk hk' hδ A hA

open Classical in
/-- Theorem 5, second part, as a statement on `m`. -/
example {X : Type} [Fintype X] (n k m : ℕ) (hn : Fintype.card X = n) (h3 : 3 ≤ n) (hk' : 2 * k ≤ n)
    (δ : ℝ) (hδ : δ ≤ 1 / 2) (A : (Fin m → X → Bool) → PhyloTree X)
    (hA : ∀ T : PhyloTree X, ((#{x ∈ T.samples k m | T.Same (A x)} : ℕ) : ℝ) / ((#(T.samples k m) : ℕ) : ℝ) ≥ 1 - δ) :
    (m : ℝ) ≥ Real.logb 2 n - Real.logb 2 12 := by
  subst hn
  have h := card_le_of_method h3 hk' hδ A hA
  have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have h' : (Fintype.card X : ℝ) ≤ 12 * 2 ^ m := by exact_mod_cast h
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h'
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  linarith

/-! ## Examples that meet the hypotheses -/

/-- Theorem 1: four leaves. -/
example (m : ℕ) : Examples.quartetA.winProb 1 m = 1 - (4 / 5 : ℝ) ^ m := Examples.quartetA_winProb m

/-- Theorem 1, second part, and the input for Theorem 5: four leaves, `m = 4`, `δ = 1/2`, every tree. -/
theorem review_four (T : PhyloTree (Fin 4)) : 1 - 1 / 2 ≤ T.winProb 1 4 := by
  refine one_sub_le_winProb_one (by simp) T (by norm_num) ?_
  have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  norm_num; linarith

/-- Theorem 2: 24 leaves, `k = 1`, `δ = 1/2`, `m = 1600`, for a concrete tree. -/
example : 1 - 1 / 2 ≤ Examples.caterpillar24.winProb 1 1600 := Examples.caterpillar24_winProb

open Classical in
/-- Theorem 5: there is a rule that meets the hypotheses for `n = 4`, `k = 1`, `m = 4`, `δ = 1/2`. -/
theorem review_rule : ∃ A : (Fin 4 → Character (Fin 4)) → PhyloTree (Fin 4), ∀ T : PhyloTree (Fin 4),
    (1 : ℝ) - 1 / 2 ≤ (#{x ∈ T.samples 1 4 | T.Same (A x)} : ℝ) / #(T.samples 1 4) := by
  refine ⟨fun x => if h : ∃ T : PhyloTree (Fin 4), T.WinsSample x then h.choose else Examples.quartetA, fun T => ?_⟩
  refine (review_four T).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
  obtain ⟨hx, hw⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨hx, ?_⟩
  have h : ∃ T : PhyloTree (Fin 4), T.WinsSample x := ⟨T, hw⟩
  simp only [h, dite_true]
  by_contra hne
  exact lt_asymm (hw _ hne) (h.choose_spec T fun e => hne e.symm)

#print axioms Parsimony.PhyloTree.winProb_one
#print axioms Parsimony.PhyloTree.one_sub_le_winProb_one
#print axioms Parsimony.PhyloTree.one_sub_le_winProb
#print axioms Parsimony.PhyloTree.one_sub_mul_le_of_method
#print axioms Parsimony.PhyloTree.log_div_log_le_of_method
#print axioms Parsimony.PhyloTree.card_le_of_method
#print axioms Parsimony.PhyloTree.card_le_of_winProb
#print axioms Parsimony.PhyloTree.measure_winsSample
#print axioms Parsimony.Examples.caterpillar24_winProb
#print axioms Parsimony.Examples.quartetA_winProb
#print axioms review_iid
#print axioms review_four
#print axioms review_rule
set_option pp.coercions.types true in
#check @Parsimony.PhyloTree.one_sub_le_winProb
#check @Parsimony.PhyloTree.log_div_log_le_of_method
