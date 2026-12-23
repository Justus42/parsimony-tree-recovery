module

public import Parsimony.Counting
public import Mathlib.Basic.Real.Basic

/-!
# Flows that shrink by a fixed factor, up to a loss

`Lossy flip v q K Λ`: whatever the characters with a score below `K` send to characters with one change more, the
receivers get at most `q` times what a sender sends, up to `Λ` times the largest amount. `lossy_of_rare` proves this if
few characters have less than `U` raising flips or more than `q U` lowering flips.

Two consequences for two trees: `Lossy.balance` (Lemma 1 of `schranke-3-5k/BEWEIS.md`) and `Lossy.crossing_le`
(step 1 in the proof of Lemma 2).
-/

@[expose] public section

namespace Parsimony

open Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

omit [Fintype ι] in
/-- What is sent along raising flips arrives with at most `q` times the largest amount of a sender, up to a loss. -/
def Lossy (flip : ι → Ω → Ω) (v : Ω → ℕ) (q : ℝ) (K : ℕ) (Λ : ℝ) : Prop :=
  ∀ (f F : Ω → ℝ) (M : ℝ), 0 ≤ M → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ M) → (∀ x, K ≤ v x → f x = 0) → (∀ y, 0 ≤ F y) →
    (∀ i x, v (flip i x) = v x + 1 → f x ≤ F (flip i x)) → ∑ x, f x ≤ q * ∑ y, F y + M * Λ

theorem sum_up_mul {flip : ι → Ω → Ω} (hf : ∀ i x, flip i (flip i x) = x) (v : Ω → ℕ) (f : Ω → ℝ) :
    ∑ x, (up flip v x : ℝ) * f x = ∑ y, ∑ i with v (flip i y) + 1 = v y, f (flip i y) := by
  have e1 : ∀ x, (up flip v x : ℝ) * f x = ∑ i, if v (flip i x) = v x + 1 then f x else 0 := fun x => by
    rw [up, ← sum_filter, sum_const, nsmul_eq_mul]
  have e2 : ∀ y, ∑ i with v (flip i y) + 1 = v y, f (flip i y) =
      ∑ i, if v (flip i y) + 1 = v y then f (flip i y) else 0 := fun y => sum_filter _ _
  rw [sum_congr rfl fun x _ => e1 x, sum_congr rfl fun y _ => e2 y, sum_comm, sum_comm (s := univ (α := Ω))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (flip i) (hf i))]
  refine sum_congr rfl fun y _ => ?_
  change (if v (flip i (flip i y)) = v (flip i y) + 1 then f (flip i y) else 0) = _
  rw [hf]
  simp only [eq_comm]

/-- **The flow lemma with loss.** -/
theorem lossy_of_rare {flip : ι → Ω → Ω} (hf : ∀ i x, flip i (flip i x) = x) {v : Ω → ℕ} {q U Λ : ℝ} {K : ℕ}
    (hq : 0 ≤ q) (hU : 0 < U)
    (hΛ : (#{x | v x < K ∧ (up flip v x : ℝ) < U} : ℝ) +
      Fintype.card ι / U * #{y | v y ≤ K ∧ q * U < (down flip v y : ℝ)} ≤ Λ) : Lossy flip v q K Λ := by
  intro f F M hM hf0 hfM hfK hF0 hF
  have h2 : U * ∑ x, f x ≤ ∑ x, (up flip v x : ℝ) * f x + U * (M * #{x | v x < K ∧ (up flip v x : ℝ) < U}) := by
    have : ∑ x, U * f x ≤ ∑ x, ((up flip v x : ℝ) * f x +
        if v x < K ∧ (up flip v x : ℝ) < U then U * M else 0) := sum_le_sum fun x _ => by
      have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (up flip v x)) (hf0 x)
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (hfM x) hU.le
        linarith
      · rcases Nat.lt_or_ge (v x) K with h1 | h1
        · have := mul_le_mul_of_nonneg_right (not_lt.1 fun h2 => h ⟨h1, h2⟩) (hf0 x)
          linarith
        · simp [hfK x h1]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at this
    linarith
  have h3 : ∑ y, ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤
      q * U * ∑ y, F y + M * (Fintype.card ι * #{y | v y ≤ K ∧ q * U < (down flip v y : ℝ)}) := by
    have : ∑ y, ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤
        ∑ y, (q * U * F y + if v y ≤ K ∧ q * U < (down flip v y : ℝ) then M * Fintype.card ι else 0) :=
      sum_le_sum fun y _ => by
        have b0 := mul_nonneg (mul_nonneg hq hU.le) (hF0 y)
        have b1 : ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤ down flip v y * F y := by
          rw [down, ← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun i hi => ?_
          have := hF i (flip i y) (by rw [hf]; exact (mem_filter.1 hi).2.symm)
          rwa [hf] at this
        have b2 : ∑ i with v (flip i y) + 1 = v y, f (flip i y) ≤ down flip v y * M := by
          rw [down, ← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun i _ => hfM _
        split_ifs with h
        · have b3 : (down flip v y : ℝ) ≤ Fintype.card ι := by
            exact_mod_cast (card_le_univ _ : down flip v y ≤ Fintype.card ι)
          have := mul_le_mul_of_nonneg_right b3 hM
          linarith
        · rcases Nat.lt_or_ge K (v y) with h1 | h1
          · rw [sum_eq_zero fun i hi => hfK _ (by have := (mem_filter.1 hi).2; omega)]
            linarith
          · have := mul_le_mul_of_nonneg_right (not_lt.1 fun h2 => h ⟨h1, h2⟩) (hF0 y)
            linarith
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul] at this
    linarith
  rw [← sum_up_mul hf] at h3
  have h5 := mul_le_mul_of_nonneg_left hΛ (mul_nonneg hM hU.le)
  have h6 : M * U * (Fintype.card ι / U * #{y | v y ≤ K ∧ q * U < (down flip v y : ℝ)}) =
      M * (Fintype.card ι * #{y | v y ≤ K ∧ q * U < (down flip v y : ℝ)}) := by field_simp
  rw [mul_add, h6] at h5
  refine le_of_mul_le_mul_left ?_ hU
  linarith

section Two

variable {flip : ι → Ω → Ω} {t s : Ω → ℕ} {q Λ : ℝ} {k K : ℕ}

omit [Fintype ι] in
/-- **Lemma 1.** A table `f`, `h`, `g` that fulfils `hB` for all classes `i = t - k`, `j = s - k` bounds the sum of
`s - k` over the characters with `t = k` from below. `F` and `H` bound what a sender sends to the class. -/
theorem Lossy.balance (ht : Lossy flip t q K Λ) (hs : Lossy flip s q K Λ)
    (ht1 : ∀ i x, t (flip i x) ≤ t x + 1 ∧ t x ≤ t (flip i x) + 1)
    (hs1 : ∀ i x, s (flip i x) ≤ s x + 1 ∧ s x ≤ s (flip i x) + 1)
    (hcard : ∀ m, #{x | t x = m} = #{x | s x = m}) (hk : 1 ≤ k)
    {f h F H : ℤ → ℤ → ℝ} {g : ℤ → ℝ} {ε σ M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ i j, 0 ≤ f i j) (hh0 : ∀ i j, 0 ≤ h i j) (hF0 : ∀ i j, 0 ≤ F i j) (hH0 : ∀ i j, 0 ≤ H i j)
    (hfM : ∀ i j, -(k : ℤ) ≤ j → f i j ≤ M) (hhM : ∀ i j, -(k : ℤ) ≤ j → h i j ≤ M)
    (hfK : ∀ i j, (K : ℤ) ≤ i + k → f i j = 0) (hhK : ∀ i j, (K : ℤ) ≤ j + k → h i j = 0)
    (hF : ∀ i j e, -1 ≤ e → e ≤ 1 → f (i - 1) (j + e) ≤ F i j)
    (hH : ∀ i j e, -1 ≤ e → e ≤ 1 → h (i + e) (j - 1) ≤ H i j)
    (hB : ∀ i j, q * F i j + q * H i j + (if i < 0 ∧ 0 ≤ j then ε else 0) ≤
      f i j + h i j + g i - g j + if i = 0 then σ * j else 0) :
    ε * crossing t s (k - 1) ≤ σ * ∑ x with t x = k, ((s x : ℝ) - k) + 2 * M * Λ := by
  let i : Ω → ℤ := fun x => (t x : ℤ) - k
  let j : Ω → ℤ := fun x => (s x : ℤ) - k
  have h1 := ht (fun x => f (i x) (j x)) (fun x => F (i x) (j x)) M hM (fun x => hf0 _ _)
    (fun x => hfM _ _ (by simp only [j]; omega)) (fun x hx => hfK _ _ (by simp only [i]; omega)) (fun x => hF0 _ _)
    fun l x hx => by
      have := hF (i (flip l x)) (j (flip l x)) (j x - j (flip l x)) (by have := hs1 l x; simp only [j]; omega)
        (by have := hs1 l x; simp only [j]; omega)
      rwa [show i (flip l x) - 1 = i x by simp only [i]; omega, add_sub_cancel] at this
  have h2 := hs (fun x => h (i x) (j x)) (fun x => H (i x) (j x)) M hM (fun x => hh0 _ _)
    (fun x => hhM _ _ (by simp only [j]; omega)) (fun x hx => hhK _ _ (by simp only [j]; omega)) (fun x => hH0 _ _)
    fun l x hx => by
      have := hH (i (flip l x)) (j (flip l x)) (i x - i (flip l x)) (by have := ht1 l x; simp only [i]; omega)
        (by have := ht1 l x; simp only [i]; omega)
      rwa [show j (flip l x) - 1 = j x by simp only [j]; omega, add_sub_cancel] at this
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => hB (i x) (j x)
  have h4 : ∑ x, g (i x) = ∑ x, g (j x) := by
    classical
    have key : ∀ (v : Ω → ℕ) (N : ℕ), (∀ x, v x < N) → ∑ x, g ((v x : ℤ) - k) =
        ∑ m ∈ range N, (#{x | v x = m} : ℝ) * g ((m : ℤ) - k) := fun v N hN => by
      rw [← sum_fiberwise_of_maps_to (g := v) (t := range N) fun x _ => mem_range.2 (hN x)]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    have hN1 : ∀ x, t x < univ.sup t + univ.sup s + 1 := fun x => by
      have := le_sup (f := t) (mem_univ x); omega
    have hN2 : ∀ x, s x < univ.sup t + univ.sup s + 1 := fun x => by
      have := le_sup (f := s) (mem_univ x); omega
    rw [key t _ hN1, key s _ hN2]
    exact sum_congr rfl fun m _ => by rw [hcard]
  have h5 : ∑ x, (if i x < 0 ∧ 0 ≤ j x then ε else 0) = ε * crossing t s (k - 1) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, crossing]
    congr 3
    ext x
    simp only [i, j, mem_filter, mem_univ, true_and]; omega
  have h6 : ∑ x, (if i x = 0 then σ * (j x : ℝ) else 0) = σ * ∑ x with t x = k, ((s x : ℝ) - k) := by
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun x _ => by simp [j]
    ext x
    simp only [i, mem_filter, mem_univ, true_and]; omega
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h3
  rw [h4, h5, h6] at h3
  linarith

omit [Fintype ι] in
/-- **Neighbouring levels** are crossed by about equally many characters. -/
theorem Lossy.crossing_le (hs : Lossy flip s q K Λ) (ht1 : ∀ i x, t (flip i x) ≤ t x + 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {l R : ℕ} (hl : l + R + 2 ≤ K) :
    (crossing t s l : ℝ) ≤ (1 + q ^ (R + 1)) * crossing t s (l + 1) + Λ := by
  have hp : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have hp1 : ∀ m : ℕ, q ^ m ≤ 1 := fun m => pow_le_one₀ hq hq1
  have h1 := hs (fun x => if t x ≤ l ∧ l + 1 ≤ s x ∧ s x < K then q ^ (s x - (l + 1)) else 0)
    (fun y => if t y ≤ l + 1 ∧ l + 2 ≤ s y ∧ s y ≤ K then q ^ (s y - (l + 2)) else 0) 1 zero_le_one
    (fun x => by split_ifs; exacts [hp _, le_rfl]) (fun x => by split_ifs; exacts [hp1 _, zero_le_one])
    (fun x hx => ite_eq_right (by omega)) (fun x => by split_ifs; exacts [hp _, le_rfl]) fun i x hx => by
      have := ht1 i x
      split_ifs with h2 h3
      · rw [hx, show s x + 1 - (l + 2) = s x - (l + 1) by omega]
      · omega
      · exact hp _
      · exact le_rfl
  have h2 : ∀ x, (if t x ≤ l ∧ l + 1 ≤ s x then (1 : ℝ) else 0) +
      q * (if t x ≤ l + 1 ∧ l + 2 ≤ s x ∧ s x ≤ K then q ^ (s x - (l + 2)) else 0) ≤
      (if t x ≤ l ∧ l + 1 ≤ s x ∧ s x < K then q ^ (s x - (l + 1)) else 0) +
        (1 + q ^ (R + 1)) * if t x ≤ l + 1 ∧ l + 1 + 1 ≤ s x then 1 else 0 := fun x => by
    have hR := hp (R + 1)
    rcases Nat.lt_or_ge (s x) (l + 1) with a1 | a1
    · simp [show ¬ l + 1 ≤ s x by omega, show ¬ l + 2 ≤ s x by omega]
    rcases Nat.lt_or_ge (l + 1) (t x) with a2 | a2
    · simp [show ¬ t x ≤ l by omega, show ¬ t x ≤ l + 1 by omega]
    rcases Nat.eq_or_lt_of_le a1 with a3 | a3
    · have hK : s x < K := by omega
      simp only [← a3, le_refl, Nat.sub_self, pow_zero, show ¬ l + 2 ≤ l + 1 by omega, false_and, and_false,
        ite_false, show l + 1 < K by omega, and_true, mul_zero, add_zero]
    have e1 : q * q ^ (s x - (l + 2)) = q ^ (s x - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    simp only [a1, a2, show l + 2 ≤ s x by omega, true_and, and_true, ite_true, mul_one]
    have b1 := hp1 (s x - (l + 1))
    have b0 := hp (s x - (l + 1))
    rcases Nat.lt_or_ge (s x) K with a4 | a4
    · simp only [a4, a4.le, and_true, ite_true, e1]
      split_ifs <;> linarith
    · simp only [show ¬ s x < K by omega, and_false, ite_false]
      by_cases a5 : s x ≤ K
      · simp only [a5, ite_true, e1]
        have b3 : q ^ (s x - (l + 1)) ≤ q ^ (R + 1) := pow_le_pow_of_le_one hq hq1 (by omega)
        split_ifs <;> linarith
      · simp only [a5, ite_false]
        split_ifs <;> linarith
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => h2 x
  simp only [sum_add_distrib, ← mul_sum, sum_boole] at h3
  rw [crossing, crossing]
  linarith

omit [Fintype ι] in
/-- Several levels further down. -/
theorem Lossy.crossing_sub_le (hs : Lossy flip s q K Λ) (ht1 : ∀ i x, t (flip i x) ≤ t x + 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hΛ : 0 ≤ Λ) {R l : ℕ} (hl : l + R + 1 ≤ K) : ∀ i ≤ l,
    (crossing t s (l - i) : ℝ) ≤ (1 + q ^ (R + 1)) ^ i * (crossing t s l + i * Λ) := by
  have hb : 1 ≤ 1 + q ^ (R + 1) := by have := pow_nonneg hq (R + 1); linarith
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := hs.crossing_le ht1 hq hq1 (l := l - (i + 1)) (R := R) (by omega)
    rw [show l - (i + 1) + 1 = l - i by omega] at h1
    have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ 1 + q ^ (R + 1))
    have h3 : Λ ≤ (1 + q ^ (R + 1)) ^ (i + 1) * Λ := le_mul_of_one_le_left hΛ (one_le_pow₀ hb)
    rw [← mul_assoc, ← pow_succ'] at h2
    push_cast
    linarith

end Two

end Parsimony
