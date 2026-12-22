module

public import Parsimony.Counting
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The counting argument with rare exceptions

`Step flip v a q δ m`: a flow from score `m` to score `m + 1`, where a receiver gets at most `q` times what a
sender sends, except for rare characters, whose share is measured by `δ`. `step_of_typical` proves this from
bounds on the numbers of raising and lowering flips that hold for all but a few characters.

`upper_rare` and `lower_rare` are the two inequalities of the counting argument with an error term.
Paper proof: `schranke-3k-eps/BEWEIS.md`, sections 5 to 7.
-/

@[expose] public section

namespace Parsimony

open Finset

section Step

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- **The flow lemma with exceptions**, as an inequality for sums. The amount `f x ≤ A` is sent by the characters with
score `m`, and `φ y` bounds what a sender next to `y` sends. -/
def Step (flip : ι → Ω → Ω) (v : Ω → ℕ) (a : ℕ → ℝ) (q δ : ℝ) (m : ℕ) : Prop :=
  ∀ (f φ : Ω → ℝ) (A : ℝ), 0 ≤ A → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ A) → (∀ y, 0 ≤ φ y) →
    (∀ x i, v x = m → v (flip i x) = m + 1 → f x ≤ φ (flip i x)) →
    ∑ x with v x = m, f x ≤ q * ∑ y with v y = m + 1, φ y + A * δ * a (m + 1)

theorem step_of_typical {flip : ι → Ω → Ω} (hf : ∀ i x, flip i (flip i x) = x) {v : Ω → ℕ} {a : ℕ → ℝ} {q δ : ℝ}
    {m : ℕ} {U V : ℝ} (hU : 0 < U) (hV0 : 0 ≤ V) (hV : V ≤ q * U)
    (hbad : (#{x | v x = m ∧ (up flip v x : ℝ) ≤ U} : ℝ) +
      Fintype.card ι / U * #{y | v y = m + 1 ∧ V ≤ (down flip v y : ℝ)} ≤ δ * a (m + 1)) :
    Step flip v a q δ m := by
  intro f φ A hA hf0 hfA hφ0 hφ
  -- the pairs of a sender and a receiver, counted from both sides
  have h1 : ∑ x with v x = m, (up flip v x : ℝ) * f x =
      ∑ y with v y = m + 1, ∑ i with v (flip i y) + 1 = v y, f (flip i y) := by
    have e1 : ∀ x, (if v x = m then (up flip v x : ℝ) * f x else 0) =
        ∑ i, if v x = m ∧ v (flip i x) = m + 1 then f x else 0 := fun x => by
      split_ifs with h
      · simp only [h, true_and, up]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      · simp [h]
    have e2 : ∀ y, (if v y = m + 1 then ∑ i with v (flip i y) + 1 = v y, f (flip i y) else 0) =
        ∑ i, if v (flip i y) = m ∧ v y = m + 1 then f (flip i y) else 0 := fun y => by
      split_ifs with h
      · rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        simp only [h, and_true, Nat.add_right_cancel_iff]
      · simp [h]
    rw [sum_filter, sum_filter, sum_congr rfl fun x _ => e1 x, sum_congr rfl fun y _ => e2 y, sum_comm,
      sum_comm (s := univ (α := Ω))]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (Function.Involutive.toPerm (flip i) (hf i))]
    refine sum_congr rfl fun y _ => ?_
    change (if v (flip i y) = m ∧ v (flip i (flip i y)) = m + 1 then f (flip i y) else 0) = _
    rw [hf]
  -- what the senders send
  have h2 : U * ∑ x with v x = m, f x ≤ ∑ x with v x = m, (up flip v x : ℝ) * f x +
      U * (A * #{x | v x = m ∧ (up flip v x : ℝ) ≤ U}) := by
    have : ∑ x with v x = m, U * f x ≤ ∑ x with v x = m, ((up flip v x : ℝ) * f x +
        if (up flip v x : ℝ) ≤ U then U * A else 0) := sum_le_sum fun x _ => by
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (hfA x) hU.le
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (up flip v x)) (hf0 x)
        linarith
      · push Not at h
        have := mul_le_mul_of_nonneg_right h.le (hf0 x)
        linarith
    rw [← mul_sum, sum_add_distrib, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul] at this
    linarith
  -- what the receivers receive
  have h3 : ∑ y with v y = m + 1, ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤
      V * ∑ y with v y = m + 1, φ y + A * (Fintype.card ι * #{y | v y = m + 1 ∧ V ≤ (down flip v y : ℝ)}) := by
    have : ∑ y with v y = m + 1, ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤
        ∑ y with v y = m + 1, (V * φ y + if V ≤ (down flip v y : ℝ) then A * Fintype.card ι else 0) :=
      sum_le_sum fun y hy => by
        have hy := (mem_filter.1 hy).2
        have b1 : ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤ down flip v y * φ y := by
          rw [down, ← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun i hi => ?_
          have hi := (mem_filter.1 hi).2
          have := hφ (flip i y) i (by omega) (by rw [hf]; exact hy)
          rwa [hf] at this
        have b2 : ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤ down flip v y * A := by
          rw [down, ← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun i _ => hfA _
        split_ifs with h
        · have b3 : (down flip v y : ℝ) ≤ Fintype.card ι := by
            exact_mod_cast (card_le_univ _ : down flip v y ≤ Fintype.card ι)
          have := mul_le_mul_of_nonneg_right b3 hA
          have := mul_nonneg hV0 (hφ0 y)
          linarith
        · push Not at h
          have := mul_le_mul_of_nonneg_right h.le (hφ0 y)
          linarith
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul] at this
    linarith
  have hS : 0 ≤ ∑ y with v y = m + 1, φ y := sum_nonneg fun y _ => hφ0 y
  have h4 := mul_le_mul_of_nonneg_right hV hS
  have h5 := mul_le_mul_of_nonneg_left hbad (mul_nonneg hA hU.le)
  have h6 : A * U * (Fintype.card ι / U * #{y | v y = m + 1 ∧ V ≤ (down flip v y : ℝ)}) =
      A * (Fintype.card ι * #{y | v y = m + 1 ∧ V ≤ (down flip v y : ℝ)}) := by field_simp
  rw [mul_add, h6] at h5
  refine le_of_mul_le_mul_left ?_ hU
  linarith

end Step

/-! ### The weights for the first inequality -/

section Weights

/-- What a character with `s + 1 = k + j` sends along the first tree. -/
noncomputable def wA (A γ : ℝ) (j : ℕ) : ℝ := min A (γ * ((j - 2 : ℕ) : ℝ))

/-- What it sends along the second tree. -/
noncomputable def wB (A γ q : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max 0 (1 + γ + q * wA A γ (j + 2) + q * wB A γ q j - wA A γ (j + 1))

variable {A γ q : ℝ}

theorem wA_nonneg (hA : 0 ≤ A) (hγ : 0 ≤ γ) (j : ℕ) : 0 ≤ wA A γ j := le_min hA (by positivity)

theorem wB_nonneg (j : ℕ) : 0 ≤ wB A γ q j := by cases j <;> simp [wB]

theorem wA_mono (hγ : 0 ≤ γ) : Monotone (wA A γ) := fun i j h =>
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right h 2) hγ)

theorem wA_add_two (hγ : 0 ≤ γ) (j : ℕ) : wA A γ (j + 2) ≤ wA A γ j + 2 * γ := by
  have h1 : ((j + 2 - 2 : ℕ) : ℝ) ≤ ((j - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : j + 2 - 2 ≤ j - 2 + 2)
  have h2 := mul_le_mul_of_nonneg_left h1 hγ
  rw [wA, wA, ← min_add_add_right]
  exact min_le_min (by linarith) (by linarith)

theorem wA_le (hγ1 : γ ≤ 1) (j : ℕ) : wA A γ (j + 1) ≤ j := by
  have h1 : ((j + 1 - 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : j + 1 - 2 ≤ j)
  exact (min_le_right _ _).trans ((mul_le_of_le_one_left (Nat.cast_nonneg _) hγ1).trans h1)

theorem wA_add_wB_le (hq : 0 ≤ q) (hγ : 0 ≤ γ) (hA : 1 + γ + 2 * q * γ + q * A ≤ A) (j : ℕ) :
    wA A γ j + wB A γ q j ≤ A := by
  induction j with
  | zero => simp [wB, wA]
  | succ j ih =>
    rw [wB]
    rcases max_cases (0 : ℝ) (1 + γ + q * wA A γ (j + 2) + q * wB A γ q j - wA A γ (j + 1)) with h | h
    · rw [h.1, add_zero]; exact min_le_left _ _
    · rw [h.1]
      have := mul_le_mul_of_nonneg_left (wA_add_two (A := A) hγ j) hq
      have := mul_le_mul_of_nonneg_left ih hq
      linarith

/-- The last receivers get at most `s - k`. -/
theorem wA_wB_receive (hA0 : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqγ : q * (1 + 2 * γ) = 1) (j : ℕ) :
    q * wA A γ (j + 2) + q * wB A γ q j ≤ j := by
  have key : ∀ j, q * wA A γ (j + 2) + q * wB A γ q j ≤ j →
      wA A γ (j + 1) + wB A γ q (j + 1) ≤ 1 + γ + j := fun j h => by
    rw [wB]
    rcases max_cases (0 : ℝ) (1 + γ + q * wA A γ (j + 2) + q * wB A γ q j - wA A γ (j + 1)) with h' | h'
    · rw [h'.1]; have := wA_le (A := A) hγ1 j; linarith
    · rw [h'.1]; linarith
  induction j with
  | zero =>
    have : wA A γ 2 ≤ 0 := (min_le_right _ _).trans (by simp)
    have := mul_le_mul_of_nonneg_left this hq
    simp only [zero_add, wB, Nat.cast_zero]
    linarith
  | succ j ih =>
    have h1 := key j ih
    have h2 := mul_le_mul_of_nonneg_left h1 hq
    have h3 := mul_le_mul_of_nonneg_left (wA_add_two (A := A) hγ (j + 1)) hq
    push_cast
    rcases j with _ | j
    · -- here the first weight is smaller
      have h4 : wA A γ (0 + 1 + 2) ≤ γ := (min_le_right _ _).trans (by simp)
      have h5 : wB A γ q 1 ≤ 1 + γ := by
        have := wA_nonneg hA0 hγ 1
        have h6 : wA A γ 1 + wB A γ q 1 ≤ 1 + γ + ((0 : ℕ) : ℝ) := h1
        rw [Nat.cast_zero] at h6
        linarith
      have h4 := mul_le_mul_of_nonneg_left h4 hq
      have h5 := mul_le_mul_of_nonneg_left h5 hq
      simp only [zero_add, Nat.cast_zero] at *
      linarith
    · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hq1 hj
      push_cast at *
      linarith

theorem exists_wB_eq_zero (hq : 0 ≤ q) (hγ : 0 < γ) (hA : 1 + γ + 2 * q * γ + q * A ≤ A) :
    ∃ E, ∀ j, E < j → wB A γ q j = 0 := by
  obtain ⟨E, hE⟩ := exists_nat_ge (A / γ)
  refine ⟨E + 2, fun j hj => le_antisymm ?_ (wB_nonneg j)⟩
  have h1 : wA A γ j = A := by
    refine min_eq_left ?_
    rw [div_le_iff₀ hγ] at hE
    have : (E : ℝ) ≤ ((j - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : E ≤ j - 2)
    have := mul_le_mul_of_nonneg_left this hγ.le
    linarith
  have := wA_add_wB_le hq hγ.le hA j
  linarith

end Weights

/-! ### The two inequalities -/

/-- **The first inequality** with an error term. -/
theorem upper_rare {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) : ∃ γ B : ℝ, ∃ E : ℕ, 0 < γ ∧ 0 ≤ B ∧
    ∀ {Ω ι : Type*} [Fintype Ω] {flip : ι → Ω → Ω} {t s : Ω → ℕ} {a : ℕ → ℝ} {δ : ℝ} {k : ℕ},
      (∀ i x, t (flip i x) ≤ t x + 1) → (∀ i x, s x ≤ s (flip i x) + 1) →
      (∀ m ≤ k, Step flip t a q δ m) → (∀ m, k + 1 ≤ m → m ≤ k + 1 + E → Step flip s a q δ m) →
      (1 + γ) * crossing t s k ≤ ∑ x with t x = k + 1, ((s x - (k + 1) : ℕ) : ℝ) +
        B * δ * (∑ m ∈ range (k + 1), a (m + 1) + ∑ e ∈ range (E + 1), a (k + 1 + e + 1)) := by
  let γ := (1 / q - 1) / 2
  have hq0 : 0 < q := by linarith
  have hγ : 0 < γ := by
    have : 1 < 1 / q := (one_lt_div hq0).2 hq1
    simp only [γ]; linarith
  have hqγ : q * (1 + 2 * γ) = 1 := by simp only [γ]; field_simp; ring
  have hγ1 : γ ≤ 1 := by nlinarith
  let A := (1 + γ + 2 * q * γ) / (1 - q)
  have hA0 : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hA : 1 + γ + 2 * q * γ + q * A ≤ A := by
    have : A * (1 - q) = 1 + γ + 2 * q * γ := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨E, hE⟩ := exists_wB_eq_zero hq0.le hγ hA
  refine ⟨γ, A, E, hγ, hA0, fun {Ω ι} _ {flip t s a δ k} ht hs hT hS => ?_⟩
  -- `e x = s x + 1 - (k + 1)`
  let e : Ω → ℕ := fun x => s x - k
  have he : ∀ i x, e x ≤ e (flip i x) + 1 := fun i x => by have := hs i x; simp only [e]; omega
  have hwB : ∀ j, wB A γ q j ≤ A := fun j => by
    linarith [wA_add_wB_le hq0.le hγ.le hA j, wA_nonneg hA0 hγ.le j]
  -- along the first tree
  have h1 : ∑ m ∈ range (k + 1), ∑ x with t x = m, wA A γ (e x) ≤
      q * ∑ m ∈ range (k + 1), ∑ x with t x = m + 1, wA A γ (e x + 1) + A * δ * ∑ m ∈ range (k + 1), a (m + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    exact hT m (by have := mem_range.1 hm; omega) _ _ A hA0 (fun x => wA_nonneg hA0 hγ.le _) (fun x => min_le_left _ _)
      (fun x => wA_nonneg hA0 hγ.le _) fun x i _ _ => wA_mono hγ.le (he i x)
  -- along the second tree
  have h2 : ∑ j ∈ range (E + 1), ∑ x with s x = k + 1 + j, (if t x ≤ k then wB A γ q (j + 1) else 0) ≤
      q * ∑ j ∈ range (E + 1), ∑ x with s x = k + 1 + j + 1, (if t x ≤ k + 1 then wB A γ q (j + 1) else 0) +
        A * δ * ∑ j ∈ range (E + 1), a (k + 1 + j + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    refine hS (k + 1 + j) (by omega) (by have := mem_range.1 hj; omega)
      (fun x => if t x ≤ k then wB A γ q (j + 1) else 0) (fun x => if t x ≤ k + 1 then wB A γ q (j + 1) else 0)
      A hA0 (fun x => ?_) (fun x => ?_) (fun x => ?_) fun x i _ _ => ?_
    · split_ifs; exacts [wB_nonneg _, le_rfl]
    · split_ifs; exacts [hwB _, hA0]
    · split_ifs; exacts [wB_nonneg _, le_rfl]
    · have := ht i x
      split_ifs
      · exact le_rfl
      · omega
      · exact wB_nonneg _
      · exact le_rfl
  -- the same sums over all characters
  have g1 : ∑ m ∈ range (k + 1), ∑ x with t x = m, wA A γ (e x) = ∑ x, if t x ≤ k then wA A γ (e x) else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq]; simp only [mem_range, Nat.lt_succ_iff]
  have g2 : ∑ m ∈ range (k + 1), ∑ x with t x = m + 1, wA A γ (e x + 1) ≤
      ∑ x, if t x ≤ k + 1 then wA A γ (e x + 1) else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    have hw := wA_nonneg hA0 hγ.le (e x + 1)
    rcases Nat.eq_zero_or_pos (t x) with h0 | h0
    · rw [sum_eq_zero fun m _ => ite_eq_right (by omega)]; split_ifs; exacts [hw, le_rfl]
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' h0
      simp only [hl, Nat.add_right_cancel_iff, sum_ite_eq, mem_range]
      split_ifs <;> first | exact le_rfl | exact hw | omega
  have g3 : ∑ j ∈ range (E + 1), ∑ x with s x = k + 1 + j, (if t x ≤ k then wB A γ q (j + 1) else 0) =
      ∑ x, if t x ≤ k then wB A γ q (e x) else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rcases Nat.lt_or_ge (s x) (k + 1) with h0 | h0
    · rw [sum_eq_zero fun m _ => ite_eq_right (by omega), show e x = 0 by simp only [e]; omega]
      simp [wB]
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h0
      have hel : e x = l + 1 := by simp only [e]; omega
      simp only [hl, Nat.add_left_cancel_iff, sum_ite_eq, mem_range, hel]
      split_ifs with h3
      · rfl
      · rfl
      · rw [hE _ (by omega)]
      · rfl
  have g4 : ∑ j ∈ range (E + 1), ∑ x with s x = k + 1 + j + 1, (if t x ≤ k + 1 then wB A γ q (j + 1) else 0) ≤
      ∑ x, if t x ≤ k + 1 then wB A γ q (e x - 1) else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    have hw := wB_nonneg (A := A) (γ := γ) (q := q) (e x - 1)
    have hw' : (0 : ℝ) ≤ if t x ≤ k + 1 then wB A γ q (e x - 1) else 0 := by split_ifs; exacts [hw, le_rfl]
    rcases Nat.lt_or_ge (s x) (k + 2) with h0 | h0
    · rw [sum_eq_zero fun m _ => ite_eq_right (by omega)]; exact hw'
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h0
      have hel : e x - 1 = l + 1 := by simp only [e]; omega
      have : ∀ j, (s x = k + 1 + j + 1) = (l = j) := fun j => propext (by omega)
      simp only [this, sum_ite_eq]
      rw [hel] at hw' ⊢
      split_ifs at hw' ⊢ <;> first | exact le_rfl | exact hw'
  rw [g1] at h1
  rw [g3] at h2
  have h3 := mul_le_mul_of_nonneg_left g2 hq0.le
  have h4 := mul_le_mul_of_nonneg_left g4 hq0.le
  -- the balance of one character
  have bal : ∀ x, (if t x ≤ k ∧ k + 1 ≤ s x then 1 + γ else 0) +
      (q * (if t x ≤ k + 1 then wA A γ (e x + 1) else 0) + q * (if t x ≤ k + 1 then wB A γ q (e x - 1) else 0)) ≤
      (if t x ≤ k then wA A γ (e x) else 0) + (if t x ≤ k then wB A γ q (e x) else 0) +
        if t x = k + 1 then ((s x - (k + 1) : ℕ) : ℝ) else 0 := by
    intro x
    have w1 : wA A γ 1 = 0 := by simp [wA, hA0]
    have w2 : wA A γ 2 = 0 := by simp [wA, hA0]
    by_cases ht1 : t x ≤ k
    · have ht2 : t x ≤ k + 1 := by omega
      have ht3 : t x ≠ k + 1 := by omega
      simp only [ht1, ht2, ht3, true_and, ite_true, ite_false]
      by_cases hs1 : k + 1 ≤ s x
      · obtain ⟨l, hl⟩ : ∃ l, e x = l + 1 := ⟨s x - (k + 1), by simp only [e]; omega⟩
        rw [ite_eq_left hs1, hl, wB, Nat.add_sub_cancel]
        linarith [le_max_right (0 : ℝ) (1 + γ + q * wA A γ (l + 2) + q * wB A γ q l - wA A γ (l + 1))]
      · have : e x = 0 := by simp only [e]; omega
        rw [ite_eq_right hs1, this, w1]
        have := wA_nonneg hA0 hγ.le 0
        simp [wB]; linarith
    · by_cases ht2 : t x = k + 1
      · simp only [ht2, Nat.not_succ_le_self, false_and, le_refl, ite_true, ite_false, zero_add]
        rcases Nat.lt_or_ge (s x) (k + 1) with h0 | h0
        · have : e x = 0 := by simp only [e]; omega
          rw [this, w1]; simp [wB]
        · obtain ⟨l, hl⟩ : ∃ l, e x = l + 1 := ⟨s x - (k + 1), by simp only [e]; omega⟩
          rw [show s x - (k + 1) = l by simp only [e] at hl; omega, hl, Nat.add_sub_cancel]
          exact wA_wB_receive hA0 hq0.le hq1.le hγ.le hγ1 hqγ l
      · have ht3 : ¬ t x ≤ k + 1 := by omega
        simp [ht1, ht2, ht3]
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => bal x
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sum_filter (p := fun x => t x = k + 1)] at hsum
  rw [crossing]
  linarith

/-- A sum of a falling sequence is at most the weighted sum of its first terms, if the weights are at least 1
and large enough in total. This is `sum_le_weighted_sum` for real numbers. -/
theorem sum_le_weighted_sum_real {a w : ℕ → ℝ} (ha : Antitone a) (ha0 : ∀ j, 0 ≤ a j) {J K : ℕ}
    (hw : ∀ j < J, 1 ≤ w j) (hK : (K : ℝ) ≤ ∑ j ∈ range J, w j) :
    ∑ r ∈ range K, a r ≤ ∑ j ∈ range J, w j * a j := by
  have h1 : ∑ j ∈ range J, a j ≤ ∑ j ∈ range J, w j * a j :=
    sum_le_sum fun j hj => le_mul_of_one_le_left (ha0 j) (hw j (mem_range.1 hj))
  rcases le_total K J with h | h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => ha0 j).trans h1
  · have h2 : ∑ r ∈ range K, a r ≤ ∑ j ∈ range J, a j + (K - J) * a J := by
      rw [← sum_range_add_sum_Ico a h]
      have := sum_le_card_nsmul (Ico J K) a (a J) fun r hr => ha (mem_Ico.1 hr).1
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at this
      linarith
    have h3 : ∑ j ∈ range J, (w j - 1) * a J ≤ ∑ j ∈ range J, (w j - 1) * a j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ha (mem_range.1 hj).le)
        (by have := hw j (mem_range.1 hj); linarith)
    rw [← sum_mul, sum_sub_distrib] at h3
    simp only [sub_mul, one_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h3
    have h4 := mul_le_mul_of_nonneg_right hK (ha0 J)
    linarith

section Lower

variable {Ω ι : Type*} [Fintype Ω] {flip : ι → Ω → Ω} {t s : Ω → ℕ} {a : ℕ → ℝ} {q δ : ℝ} {k : ℕ}

/-- Several steps up along the first tree. -/
theorem steps_up (hs : ∀ i x, s (flip i x) ≤ s x + 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ) (ha : ∀ m, 0 ≤ a m)
    (w : ℕ) : ∀ j, (∀ i < j, Step flip t a q δ (k + i)) →
      (#{x | t x = k ∧ s x ≤ w} : ℝ) ≤ q ^ j * #{x | t x = k + j ∧ s x ≤ w + j} + δ * ∑ i ∈ range j, a (k + i + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h j (by omega) (fun x => if s x ≤ w + j then 1 else 0) (fun x => if s x ≤ w + (j + 1) then 1 else 0) 1
      zero_le_one (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
      (fun x => by split_ifs <;> norm_num) fun x i _ _ => by
        have := hs i x
        split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    simp only [sum_boole, filter_filter, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hq j)
    have h4 : q ^ j * (δ * a (k + j + 1)) ≤ δ * a (k + j + 1) :=
      mul_le_of_le_one_left (mul_nonneg hδ (ha _)) (pow_le_one₀ hq hq1)
    rw [sum_range_succ, mul_add, ← add_assoc k j 1]
    rw [pow_succ]
    linarith

/-- **The second inequality** with an error term. -/
theorem lower_rare (hs : ∀ i x, s (flip i x) ≤ s x + 1) (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ) (ha : ∀ m, 0 ≤ a m)
    {J : ℕ} (hJ : (k : ℝ) ≤ ∑ j ∈ range J, (q⁻¹) ^ (j + 1)) (hstep : ∀ i < J, Step flip t a q δ (k + 1 + i)) :
    ∑ x with t x = k + 1, ((k + 1 - s x : ℕ) : ℝ) ≤ crossing s t k +
      ∑ j ∈ range J, (q⁻¹) ^ (j + 1) * (δ * ∑ i ∈ range (j + 1), a (k + 1 + i + 1)) := by
  let A : ℕ → ℝ := fun r => #{x | t x = k + 1 ∧ s x + r ≤ k}
  let b : ℕ → ℝ := fun j => #{x | t x = k + 1 + j ∧ s x ≤ k}
  have hA : Antitone A := fun r r' h => by
    simp only [A]
    exact_mod_cast card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
  have hqi : 1 ≤ q⁻¹ := (one_le_inv₀ hq).2 hq1
  have h1 : ∑ x with t x = k + 1, ((k + 1 - s x : ℕ) : ℝ) = ∑ r ∈ range (k + 1), A r := by
    have : ∀ x, ((k + 1 - s x : ℕ) : ℝ) = ∑ r ∈ range (k + 1), if s x + r ≤ k then (1 : ℝ) else 0 := fun x => by
      rw [sum_boole]
      congr 1
      rw [← card_range (k + 1 - s x)]
      congr 1
      ext r
      simp only [mem_filter, mem_range]; omega
    rw [sum_congr rfl fun x _ => this x, sum_comm]
    exact sum_congr rfl fun r _ => by simp only [sum_boole, filter_filter, A]
  have h2 : ∑ r ∈ range k, A (r + 1) ≤ ∑ j ∈ range J, (q⁻¹) ^ (j + 1) * A (j + 1) :=
    sum_le_weighted_sum_real (a := fun r => A (r + 1)) (fun i j h => hA (Nat.succ_le_succ h)) (fun j => Nat.cast_nonneg _)
      (fun j _ => one_le_pow₀ hqi) hJ
  have h3 : ∀ j ∈ range J, (q⁻¹) ^ (j + 1) * A (j + 1) ≤
      b (j + 1) + (q⁻¹) ^ (j + 1) * (δ * ∑ i ∈ range (j + 1), a (k + 1 + i + 1)) := fun j hj => by
    have hE : 0 ≤ δ * ∑ i ∈ range (j + 1), a (k + 1 + i + 1) := mul_nonneg hδ (sum_nonneg fun _ _ => ha _)
    have hp : 0 < (q⁻¹) ^ (j + 1) := by positivity
    have : A (j + 1) ≤ q ^ (j + 1) * b (j + 1) + δ * ∑ i ∈ range (j + 1), a (k + 1 + i + 1) := by
      rcases Nat.lt_or_ge k (j + 1) with h | h
      · have h0 : A (j + 1) = 0 := by
          simp only [A, Nat.cast_eq_zero, card_eq_zero]
          exact filter_eq_empty_iff.2 fun x _ => by omega
        rw [h0]; positivity
      · have := steps_up (k := k + 1) (w := k - (j + 1)) hs hq.le hq1 hδ ha (j + 1)
          fun i hi => hstep i (by have := mem_range.1 hj; omega)
        rw [Nat.sub_add_cancel h] at this
        refine le_trans (le_of_eq ?_) this
        simp only [A]
        congr 2
        ext x
        simp only [mem_filter, mem_univ, true_and]; omega
    have := mul_le_mul_of_nonneg_left this hp.le
    rwa [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul] at this
  have h4 : A 0 + ∑ j ∈ range J, b (j + 1) ≤ crossing s t k := by
    classical
    have e0 : A 0 = b 0 := by simp [A, b]
    rw [e0, add_comm, ← sum_range_succ' b J]
    simp only [b, crossing]
    norm_cast
    rw [← card_biUnion]
    · refine card_le_card fun x hx => ?_
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_range] at hx ⊢
      omega
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and] at hx hx'
      omega
  rw [h1, sum_range_succ']
  have h5 := sum_le_sum h3
  rw [sum_add_distrib] at h5
  linarith

end Lower

/-! ### Putting them together -/

section Conclusion

variable {Ω : Type*} [Fintype Ω] {t s : Ω → ℕ}

/-- If both inequalities hold up to errors that are small against the number of separating characters, then
`Σ (k - s)₊ < Σ (s - k)₊` over all characters with `t = k`, for `k = K + 1`. -/
theorem sum_lt_sum_of_errors {K : ℕ} {n γ e e' W a : ℝ} (hK : 20 ≤ K) (hn : 1 ≤ n) (hsn : ∀ x, (s x : ℝ) ≤ n)
    (hcomm : ∀ j, crossing t s j = crossing s t j) (hγ : 0 < γ) (he : 0 ≤ e) (hW : 0 ≤ W)
    (hU : ∀ l ≤ K, (1 + γ) * crossing t s l ≤ ∑ x with t x = l + 1, ((s x - (l + 1) : ℕ) : ℝ) + e)
    (hL : ∑ x with t x = K + 1, ((K + 1 - s x : ℕ) : ℝ) ≤ crossing s t K + e')
    (hsep : a ≤ W * #{x | t x ≠ s x ∧ s x ≤ K ∧ K ≤ s x + 18})
    (hnum : W * (40 * n ^ 20 * (e + e' + γ * (20 * e))) < γ * a) :
    ∑ x with t x = K + 1, ((K + 1 - s x : ℕ) : ℝ) < ∑ x with t x = K + 1, ((s x - (K + 1) : ℕ) : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  have hc0 : ∀ j, (0 : ℝ) ≤ crossing t s j := fun j => Nat.cast_nonneg _
  have h1 : γ * crossing t s K ≤ e + e' := by
    have := hU K le_rfl
    rw [← hcomm] at hL
    linarith
  -- one step of the chain
  have h2 : ∀ l ≤ K, (crossing t s l : ℝ) ≤ n * crossing t s (l + 1) + e := fun l hl => by
    have h3 := hU l hl
    have h4 : ∑ x with t x = l + 1, ((s x - (l + 1) : ℕ) : ℝ) ≤ n * crossing t s (l + 1) := by
      have : ∑ x with t x = l + 1, ((s x - (l + 1) : ℕ) : ℝ) ≤
          ∑ x with t x ≤ l + 1 ∧ l + 1 + 1 ≤ s x, n := by
        rw [sum_filter, sum_filter]
        refine sum_le_sum fun x _ => ?_
        have h5 : ((s x - (l + 1) : ℕ) : ℝ) ≤ n := (Nat.cast_le.2 (Nat.sub_le _ _)).trans (hsn x)
        split_ifs with h6 h7
        · exact h5
        · rw [show s x - (l + 1) = 0 by omega, Nat.cast_zero]
        · linarith
        · exact le_rfl
      rw [sum_const, nsmul_eq_mul, mul_comm] at this
      exact this
    have := mul_nonneg hγ.le (hc0 l)
    linarith
  have h3 : ∀ i ≤ K, (crossing t s (K - i) : ℝ) ≤ n ^ i * (crossing t s K + i * e) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h4 := h2 (K - (i + 1)) (by omega)
      rw [show K - (i + 1) + 1 = K - i by omega] at h4
      have h5 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ n)
      have h6 : e ≤ n ^ (i + 1) * e := le_mul_of_one_le_left he (one_le_pow₀ hn)
      rw [← mul_assoc, ← pow_succ'] at h5
      push_cast
      linarith
  have h4 : ∀ i ∈ range 20, (crossing t s (K - i) : ℝ) ≤ n ^ 20 * (crossing t s K + 20 * e) := fun i hi => by
    have hi := mem_range.1 hi
    refine (h3 i (by omega)).trans ?_
    have h5 : (i : ℝ) ≤ 20 := by exact_mod_cast hi.le
    have h6 := hc0 K
    refine mul_le_mul (pow_le_pow_right₀ hn hi.le) ?_ (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right h5 he
    linarith
  -- separating characters cross some level
  have h5 : (#{x | t x ≠ s x ∧ s x ≤ K ∧ K ≤ s x + 18} : ℝ) ≤ 40 * n ^ 20 * (crossing t s K + 20 * e) := by
    have h6 : #{x | t x ≠ s x ∧ s x ≤ K ∧ K ≤ s x + 18} ≤ ∑ i ∈ range 20, (crossing t s (K - i) + crossing s t (K - i)) := by
      refine (card_le_card (t := (range 20).biUnion fun i => univ.filter (fun x => t x ≤ K - i ∧ K - i + 1 ≤ s x) ∪
        univ.filter fun x => s x ≤ K - i ∧ K - i + 1 ≤ t x) fun x hx => ?_).trans
          (card_biUnion_le.trans (sum_le_sum fun i _ => card_union_le _ _))
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_union] at hx ⊢
      rcases Nat.lt_or_gt_of_ne hx.1 with h | h
      · exact ⟨K - (s x - 1), by omega, by omega⟩
      · exact ⟨K - s x, by omega, by omega⟩
    have h7 : (#{x | t x ≠ s x ∧ s x ≤ K ∧ K ≤ s x + 18} : ℝ) ≤
        ∑ i ∈ range 20, (2 * (n ^ 20 * (crossing t s K + 20 * e))) := by
      refine (Nat.cast_le.2 h6).trans ?_
      push_cast
      refine sum_le_sum fun i hi => ?_
      rw [← hcomm]
      have := h4 i hi
      linarith
    rw [sum_const, card_range, nsmul_eq_mul] at h7
    push_cast at h7
    linarith
  have h6 := mul_le_mul_of_nonneg_left (hsep.trans (mul_le_mul_of_nonneg_left h5 hW)) hγ.le
  have h7 : W * (40 * n ^ 20 * (γ * crossing t s K + γ * (20 * e))) ≤ W * (40 * n ^ 20 * (e + e' + γ * (20 * e))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hW
  linarith

end Conclusion

end Parsimony
