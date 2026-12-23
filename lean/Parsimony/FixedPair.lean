module

public import Parsimony.Differences
public import Parsimony.Smoothed

/-!
# P* for one polynomial is a finite computation

Section 4 of `kleine-bloecke/BEWEIS.md`. For given `n` and `k` only the least `a` with `n + 2 a ≥ 3 k + 3` matters
(`minA`, `pStar_of_minA`). For large `k` the coefficient has the same sign as a polynomial in `b`, where `k = K + 2 b`
(`tailVal`). So P* follows from finitely many linear conditions on the coefficients of `p`. Their weights are written
as lists of natural numbers (`col`), one list for each coefficient, one entry for each condition (`pStar_of_rows`).
-/

@[expose] public section

namespace Parsimony

open Polynomial Finset fwdDiff
open scoped Nat

/-- The least `a` with `n + 2 a ≥ 3 k + 3`. -/
def minA (n k : ℕ) : ℕ := (3 * k + 4 - n) / 2

theorem pStar_of_minA {p : ℤ[X]} {n : ℕ} (h0 : p.coeff 0 = 0)
    (h : ∀ k, 1 ≤ k → 0 < ((1 + 2 * X) ^ minA n k * p).coeff k) : PStar p n := by
  intro a
  induction a with
  | zero =>
    intro k hk hn
    have := h k hk
    rwa [show minA n k = 0 by unfold minA; omega] at this
  | succ a ih =>
    intro k hk hn
    by_cases ha : minA n k = a + 1
    · rw [← ha]; exact h k hk
    have hn' : 3 * k + 3 ≤ n + 2 * a := by unfold minA at ha; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 := ih (k + 1) hk hn'
    have h2 : 0 ≤ ((1 + 2 * X) ^ a * p).coeff k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [mul_coeff_zero, h0, mul_zero]
      · exact (ih k hk0 (by omega)).le
    rw [show (1 + 2 * X) ^ (a + 1) * p = (1 + 2 * X) ^ a * p + 2 * X * ((1 + 2 * X) ^ a * p) by ring, coeff_add,
      coeff_two_X_mul]
    linarith

theorem coeff_pow (a j : ℕ) : ((1 + 2 * X : ℤ[X]) ^ a).coeff j = 2 ^ j * (a.choose j : ℤ) := by
  have : (1 + 2 * X : ℤ[X]) ^ a = ((1 + X) ^ a).comp (C 2 * X) := by
    rw [pow_comp, add_comp, one_comp, X_comp]; rfl
  rw [this, comp_C_mul_X_coeff, coeff_one_add_X_pow]; ring

/-- The coefficient as a sum over the coefficients of `p`, of which only the first `L` are not 0. -/
theorem coeff_pow_mul (p : ℤ[X]) {L : ℕ} (hL : ∀ i, L ≤ i → p.coeff i = 0) (a k : ℕ) :
    ((1 + 2 * X) ^ a * p).coeff k =
      ∑ i ∈ range L, p.coeff i * (if i ≤ k then 2 ^ (k - i) * a.choose (k - i) else 0 : ℕ) := by
  have h1 : ∀ i, p.coeff i * ((if i ≤ k then 2 ^ (k - i) * a.choose (k - i) else 0 : ℕ) : ℤ) =
      if i ≤ k then p.coeff i * ((1 + 2 * X : ℤ[X]) ^ a).coeff (k - i) else 0 := fun i => by
    split_ifs
    · rw [coeff_pow]; push_cast; ring
    · simp
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [h1]
  rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun i => i < L) (s := range k.succ)]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i _ hi
    by_contra hcon
    exact hi (by rw [hL i (by omega), zero_mul])

/-! ## Large `k` -/

/-- Weight of the coefficient `i` at `k = K + 2 b`, `a = k + e + b`. -/
def tw (L K e i b : ℕ) : ℕ :=
  2 ^ (L - i) * (K + 2 * b).descFactorial i * (e + i + 1 + 1 * b).ascFactorial (L - i)

theorem tw_eq {L K e i b : ℕ} (hi : i ≤ L) (hk : i ≤ K + 2 * b) :
    2 ^ (K + 2 * b - i) * (K + 2 * b + (e + b)).choose (K + 2 * b - i) * (2 ^ L * (K + 2 * b)! * (e + b + L)!) =
      tw L K e i b * (2 ^ (K + 2 * b) * (K + 2 * b + (e + b))!) := by
  rw [tw]
  generalize K + 2 * b = k at hk ⊢
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := k + (e + b)) (k := k - i) (by omega)
  have h2 := Nat.factorial_mul_descFactorial hk
  have h3 := Nat.factorial_mul_ascFactorial (e + b + i) (L - i)
  rw [show k + (e + b) - (k - i) = e + b + i by omega] at h1
  rw [show e + b + i + (L - i) = e + b + L by omega] at h3
  have h4 : 2 ^ (k - i) * 2 ^ L = 2 ^ k * 2 ^ (L - i) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [← h1, ← h2, ← h3, show e + i + 1 + 1 * b = e + b + i + 1 by ring]
  calc _ = (2 ^ (k - i) * 2 ^ L) * ((k + (e + b)).choose (k - i) * ((k - i)! * k.descFactorial i) *
      ((e + b + i)! * (e + b + i + 1).ascFactorial (L - i))) := by ring
    _ = _ := by rw [h4]; ring

/-- The polynomial in `b` that has the same sign as the coefficient. -/
def tailVal (L K e : ℕ) (c : ℕ → ℤ) (b : ℕ) : ℤ := ∑ i ∈ range L, c i * tw L K e i b

theorem coeff_tail (p : ℤ[X]) {L K e b : ℕ} (hL : ∀ i, L ≤ i → p.coeff i = 0) (hLK : L ≤ K) :
    ((1 + 2 * X) ^ (K + 2 * b + (e + b)) * p).coeff (K + 2 * b) * ((2 ^ L * (K + 2 * b)! * (e + b + L)! : ℕ) : ℤ) =
      tailVal L K e p.coeff b * ((2 ^ (K + 2 * b) * (K + 2 * b + (e + b))! : ℕ) : ℤ) := by
  rw [coeff_pow_mul p hL, tailVal, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h1 := tw_eq (e := e) (b := b) hi.le (show i ≤ K + 2 * b by omega)
  rw [ite_eq_left (show i ≤ K + 2 * b by omega)]
  have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h2 ⊢
  linear_combination p.coeff i * h2

theorem isPoly_tw {L K e i : ℕ} (hi : i ≤ L) : IsPoly L fun b => (tw L K e i b : ℤ) := by
  have := ((isPoly_const 0 (2 ^ (L - i))).mul (isPoly_descFactorial K 2 i)).mul (isPoly_ascFactorial (e + i + 1) 1 (L - i))
  rw [show 0 + i + (L - i) = L by omega] at this
  convert this using 2 with s
  rw [tw]; push_cast; ring

theorem nn_tw {L K e i : ℕ} (hi : i ≤ K + 1) : NN fun b => (tw L K e i b : ℤ) := by
  have := ((nn_const (c := 2 ^ (L - i)) (by positivity)).mul (nn_descFactorial K 2 i hi)).mul
    (nn_ascFactorial (e + i + 1) 1 (L - i))
  convert this using 2 with s
  rw [tw]; push_cast; ring

theorem isPoly_tailVal (L K e : ℕ) (c : ℕ → ℤ) : IsPoly L (tailVal L K e c) :=
  isPoly_sum _ fun i hi => by
    have := (isPoly_const 0 (c i)).mul (isPoly_tw (K := K) (e := e) (Finset.mem_range.1 hi).le)
    rwa [Nat.zero_add] at this

theorem fwdDiff_iter_tailVal (L K e : ℕ) (c : ℕ → ℤ) (q s : ℕ) : Δ_[1]^[q] (tailVal L K e c) s =
    ∑ i ∈ range L, c i * Δ_[1]^[q] (fun b => (tw L K e i b : ℤ)) s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The conditions as rows -/

/-- The weights in the differences of `tailVal`. -/
def tailCol (L K n i : ℕ) : List ℕ := newt (L + 1) ((List.range (L + 1)).map (tw L K ((K + 4 - n) / 2) i))

/-- The weights of the coefficient `i`: first for `k = 1, …, K - 1`, then for `K + 2 b`, then for `K + 1 + 2 b`. -/
def col (L K n i : ℕ) : List ℕ :=
  (List.range (K - 1)).map (fun j => if i ≤ j + 1 then 2 ^ (j + 1 - i) * (minA n (j + 1)).choose (j + 1 - i) else 0) ++
    (tailCol L K n i ++ tailCol L (K + 1) n i)

/-- 1 where the condition is strict. -/
def strict (L K : ℕ) : List ℕ :=
  List.replicate (K - 1) 1 ++ ((1 :: List.replicate L 0) ++ (1 :: List.replicate L 0))

/-- The number of rows. -/
def numRows (L K : ℕ) : ℕ := (K - 1) + ((L + 1) + (L + 1))

theorem tailCol_spec {L K i : ℕ} (n : ℕ) (hi : i ≤ K + 1) : (tailCol L K n i).length = L + 1 ∧
    ∀ q < L + 1, ((tailCol L K n i).getD q 0 : ℤ) = Δ_[1]^[q] (fun b => (tw L K ((K + 4 - n) / 2) i b : ℤ)) 0 :=
  newt_spec (L + 1) (nn_tw hi) _ (by simp) fun s hs => by rw [getD_map_range _ hs]

theorem length_col {L K i : ℕ} (n : ℕ) (hi : i ≤ K) : (col L K n i).length = numRows L K := by
  rw [col, List.length_append, List.length_append, List.length_map, List.length_range, (tailCol_spec n (by omega)).1,
    (tailCol_spec n (by omega)).1, numRows]

theorem length_strict (L K : ℕ) : (strict L K).length = numRows L K := by
  simp only [strict, numRows, List.length_append, List.length_cons, List.length_replicate]

/-- The value of row `q`. -/
def rowVal (L K n : ℕ) (c : ℕ → ℤ) (q : ℕ) : ℤ := ∑ i ∈ range L, c i * (col L K n i).getD q 0

theorem getD_strict_tail (L q : ℕ) : (1 :: List.replicate L 0).getD q 0 = if q = 0 then 1 else 0 := by
  cases q with
  | zero => rfl
  | succ q => rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_right (Nat.succ_ne_zero q)]; split_ifs <;> rfl

theorem pStar_of_rows (p : ℤ[X]) {L K n : ℕ} (h0 : p.coeff 0 = 0) (hK : 1 ≤ K) (hLK : L ≤ K) (hKn : n ≤ K + 3)
    (hL : p.natDegree < L) (h : ∀ q < numRows L K, 0 ≤ rowVal L K n p.coeff q - (strict L K).getD q 0) : PStar p n := by
  have c0 : ∀ i, L ≤ i → p.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have small : ∀ k, 1 ≤ k → k < K → 0 < ((1 + 2 * X) ^ minA n k * p).coeff k := by
    intro k hk hkK
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 := h j (by rw [numRows]; omega)
    have h2 : rowVal L K n p.coeff j = ((1 + 2 * X) ^ minA n (j + 1) * p).coeff (j + 1) := by
      rw [coeff_pow_mul p c0, rowVal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [col, List.getD_append _ _ _ _ (by simp; omega), getD_map_range _ (by omega)]
    rw [h2, strict, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_left (by omega)] at h1
    simp only [Option.getD_some, Nat.cast_one] at h1
    linarith
  have tail : ∀ K' o, K' = K + o → (∀ i < L, ∀ q < L + 1, (col L K n i).getD ((K - 1) + (o * (L + 1) + q)) 0 =
      (tailCol L K' n i).getD q 0) → (∀ q < L + 1, (strict L K).getD ((K - 1) + (o * (L + 1) + q)) 0 = if q = 0 then 1 else 0) →
      o < 2 → ∀ b, 0 < ((1 + 2 * X) ^ minA n (K' + 2 * b) * p).coeff (K' + 2 * b) := by
    intro K' o hK' hc hs ho b
    have e1 : ∀ q < L + 1, 0 ≤ Δ_[1]^[q] (tailVal L K' ((K' + 4 - n) / 2) p.coeff) 0 - (if q = 0 then 1 else 0 : ℕ) := by
      intro q hq
      have h1 := h ((K - 1) + (o * (L + 1) + q)) (by
        rw [numRows]
        have : o * (L + 1) ≤ 1 * (L + 1) := Nat.mul_le_mul_right _ (by omega)
        omega)
      rw [hs q hq, rowVal, Finset.sum_congr rfl fun i hi => by rw [hc i (Finset.mem_range.1 hi) q hq]] at h1
      rw [fwdDiff_iter_tailVal]
      convert h1 using 2
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(tailCol_spec n (by have := Finset.mem_range.1 hi; omega)).2 q hq]
    have e2 : 0 < tailVal L K' ((K' + 4 - n) / 2) p.coeff b := by
      refine (isPoly_tailVal L K' _ p.coeff).pos ?_ (fun i hi => ?_) b
      · have := e1 0 (by omega)
        simp only [Function.iterate_zero, id, ite_true, Nat.cast_one] at this
        linarith
      · have := e1 i (by omega)
        split_ifs at this <;> push_cast at this <;> linarith
    have e3 := coeff_tail p (e := (K' + 4 - n) / 2) (b := b) c0 (show L ≤ K' by omega)
    rw [show minA n (K' + 2 * b) = K' + 2 * b + ((K' + 4 - n) / 2 + b) by unfold minA; omega]
    have e4 : 0 < tailVal L K' ((K' + 4 - n) / 2) p.coeff b * ((2 ^ (K' + 2 * b) * (K' + 2 * b + ((K' + 4 - n) / 2 + b))! : ℕ) : ℤ) :=
      mul_pos e2 (by positivity)
    rw [← e3] at e4
    exact pos_of_mul_pos_left e4 (by positivity)
  refine pStar_of_minA h0 fun k hk => ?_
  by_cases hkK : k < K
  · exact small k hk hkK
  rcases Nat.even_or_odd' (k - K) with ⟨b, hb | hb⟩
  · have := tail K 0 rfl (fun i hi q hq => ?_) (fun q hq => ?_) (by omega) b
    · rwa [show K + 2 * b = k by omega] at this
    · rw [col, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left,
        zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by rw [(tailCol_spec n (by omega)).1]; exact hq)]
    · rw [strict, List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left, zero_mul,
        Nat.zero_add, List.getD_append _ _ _ _ (by simpa using hq), getD_strict_tail]
  · have := tail (K + 1) 1 rfl (fun i hi q hq => ?_) (fun q hq => ?_) (by omega) b
    · rwa [show K + 1 + 2 * b = k by omega] at this
    · have hl := (tailCol_spec (L := L) (K := K) (i := i) n (by omega)).1
      rw [col, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left,
        one_mul, List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
    · rw [strict, List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left, one_mul,
        List.getD_append_right _ _ _ _ (by simp), List.length_cons, List.length_replicate, Nat.add_sub_cancel_left,
        getD_strict_tail]

end Parsimony
