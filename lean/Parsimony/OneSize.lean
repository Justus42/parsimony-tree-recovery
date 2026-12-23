module

public import Parsimony.Merging
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.ComputeDegree

/-!
# One size

Section 4 of `verschmelzen/BEWEIS.md`. For a function of one size the claim follows from finitely many integers:
the coefficients for `k < N`, and the forward differences at `k = N` of a polynomial in `k` (`bnd`) that has the same sign
as the coefficient of `z ^ k` at the boundary `n = 3 k + 3`.
-/

@[expose] public section

namespace Parsimony

open Polynomial fwdDiff Nat

/-! ## The coefficients of the two basic sequences -/

theorem coeff_seq_add_two (a b : ℤ[X]) (t k : ℕ) :
    (seq (X : ℤ[X]) a b (t + 2)).coeff (k + 1) =
      (seq (X : ℤ[X]) a b (t + 1)).coeff (k + 1) + 2 * (seq (X : ℤ[X]) a b t).coeff k := by
  rw [seq_add_two, coeff_add, smul_eq_mul, show (2 * X * seq (X : ℤ[X]) a b t) = C 2 * (seq (X : ℤ[X]) a b t * X) by
    rw [show (C 2 : ℤ[X]) = 2 from rfl]; ring, coeff_C_mul, coeff_mul_X]

theorem coeff_seq_add_two_zero (a b : ℤ[X]) (t : ℕ) :
    (seq (X : ℤ[X]) a b (t + 2)).coeff 0 = (seq (X : ℤ[X]) a b (t + 1)).coeff 0 := by
  rw [seq_add_two, coeff_add, smul_eq_mul, mul_assoc, mul_coeff_zero, mul_coeff_zero, coeff_X_zero]; ring

/-- `X_t` in the paper proof. -/
noncomputable def polyX (t : ℕ) : ℤ[X] := seq (X : ℤ[X]) 0 1 t

/-- `Y_t` in the paper proof. -/
noncomputable def polyY (t : ℕ) : ℤ[X] := seq (X : ℤ[X]) 1 0 t

theorem polyX_add_two (t : ℕ) : polyX (t + 2) = polyX (t + 1) + 2 * X * polyX t := rfl

theorem polyY_add_two (t : ℕ) : polyY (t + 2) = polyY (t + 1) + 2 * X * polyY t := rfl

theorem coeff_polyX : ∀ s j : ℕ, (polyX (s + 1)).coeff j = 2 ^ j * ((s - j).choose j : ℤ)
  | 0, 0 => by simp [polyX]
  | 0, j + 1 => by simp [polyX, coeff_one]
  | 1, 0 => by simp [polyX, seq_add_two]
  | 1, j + 1 => by
    rw [polyX, show 1 + 1 = 0 + 2 from rfl, coeff_seq_add_two]
    simp [coeff_one]
  | s + 2, 0 => by
    rw [polyX, show s + 2 + 1 = s + 1 + 2 from rfl, coeff_seq_add_two_zero, ← polyX, coeff_polyX (s + 1) 0]; simp
  | s + 2, j + 1 => by
    rw [polyX, show s + 2 + 1 = s + 1 + 2 from rfl, coeff_seq_add_two, ← polyX, ← polyX,
      coeff_polyX (s + 1) (j + 1), coeff_polyX s j]
    rcases Nat.lt_or_ge s j with h | h
    · rw [show s + 2 - (j + 1) = 0 by omega, show s + 1 - (j + 1) = 0 by omega, show s - j = 0 by omega]
      simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega)]
    · rw [show s + 2 - (j + 1) = s - j + 1 by omega, show s + 1 - (j + 1) = s - j by omega, Nat.choose_succ_succ]
      push_cast; ring

theorem polyY_succ (s : ℕ) : polyY (s + 1) = 2 * X * polyX s := by
  induction s using Nat.twoStepInduction with
  | zero => simp [polyX, polyY]
  | one => simp [polyX, polyY, seq_add_two]
  | more s h1 h2 => rw [polyY_add_two, h1, h2, polyX_add_two]; ring

theorem coeff_polyY_zero (s : ℕ) : (polyY (s + 1)).coeff 0 = 0 := by
  rw [polyY_succ, mul_assoc, mul_coeff_zero, mul_coeff_zero, coeff_X_zero]; ring

theorem coeff_polyY (s j : ℕ) :
    (polyY (s + 2)).coeff (j + 1) = 2 ^ (j + 1) * ((s - j).choose j : ℤ) := by
  rw [polyY_succ, show (2 * X * polyX (s + 1)) = C 2 * (polyX (s + 1) * X) by
    rw [show (C 2 : ℤ[X]) = 2 from rfl]; ring, coeff_C_mul, coeff_mul_X, coeff_polyX]
  ring

theorem seq_eq_basic (f0 f1 : ℤ[X]) (t : ℕ) :
    seq (X : ℤ[X]) f0 f1 t = f0 * polyY t + f1 * polyX t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [polyX, polyY]
  | one => simp [polyX, polyY]
  | more t h1 h2 => rw [seq_add_two, h1, h2, polyX_add_two, polyY_add_two]; simp only [smul_eq_mul]; ring

/-- The coefficient as a sum over the coefficients of `f0` and `f1`, of which only the first `I` are not 0. -/
theorem coeff_seq (f0 f1 : ℤ[X]) {I : ℕ} (h0 : ∀ i, I ≤ i → f0.coeff i = 0) (h1 : ∀ i, I ≤ i → f1.coeff i = 0) (t k : ℕ) :
    (seq (X : ℤ[X]) f0 f1 t).coeff k = ∑ i ∈ Finset.range I,
      (f0.coeff i * (if i ≤ k then (polyY t).coeff (k - i) else 0) +
        f1.coeff i * (if i ≤ k then (polyX t).coeff (k - i) else 0)) := by
  have key : ∀ f g : ℤ[X], (∀ i, I ≤ i → f.coeff i = 0) → (f * g).coeff k = ∑ i ∈ Finset.range I,
      f.coeff i * (if i ≤ k then g.coeff (k - i) else 0) := by
    intro f g hf
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e1 : ∀ n, n ≥ k + 1 → ∑ i ∈ Finset.range (k + 1), f.coeff i * g.coeff (k - i) =
        ∑ i ∈ Finset.range n, f.coeff i * (if i ≤ k then g.coeff (k - i) else 0) := fun n hn => by
      rw [← Finset.sum_subset (Finset.range_mono hn)]
      · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)]
      · intro i _ hi
        rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi), mul_zero]
    rw [e1 (max (k + 1) I) (le_max_left _ _)]
    symm
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro i _ hi
    rw [hf i (by simpa using hi), zero_mul]
  rw [seq_eq_basic, coeff_add, key _ _ h0, key _ _ h1, Finset.sum_add_distrib]

/-! ## The boundary `n = 3 k + 3` -/

/-- Weight of the coefficient `i` of `f0` at `k = N + s`. -/
def wy (N I i s : ℕ) : ℕ :=
  2 ^ (I - i) * (N + 3 + 2 * s).ascFactorial i * (N + s).descFactorial (i + 1) * (s + 4 + 2 * i).ascFactorial (2 * (I - i))

/-- Weight of the coefficient `i` of `f1` at `k = N + s`. -/
def wx (N I i s : ℕ) : ℕ :=
  2 ^ (I - i) * (N + 3 + 2 * s).ascFactorial i * (N + s).descFactorial i * (s + 3 + 2 * i).ascFactorial (2 * (I - i) + 1)

/-- The polynomial `p(N + s)` of the paper proof. -/
def bnd (N I : ℕ) (f0 f1 : ℕ → ℤ) (s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range I, (f0 i * wy N I i s + f1 i * wx N I i s)

theorem wx_eq {N I i s : ℕ} (hi : i ≤ I) (hk : i ≤ N + s) :
    2 ^ (N + s - i) * (N + s + s + 2 + i).choose (N + s - i) * (2 ^ I * (N + s)! * (s + 3 + 2 * I)!) =
      wx N I i s * (2 ^ (N + s) * (N + 2 + 2 * s)!) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := N + s + s + 2 + i) (k := N + s - i) (by omega)
  have h2 := Nat.factorial_mul_ascFactorial (N + 2 + 2 * s) i
  have h3 := Nat.factorial_mul_descFactorial hk
  have h4 := Nat.factorial_mul_ascFactorial (s + 2 + 2 * i) (2 * (I - i) + 1)
  rw [show N + s + s + 2 + i - (N + s - i) = s + 2 + 2 * i by omega] at h1
  rw [show N + 2 + 2 * s + 1 = N + 3 + 2 * s by ring, show N + 2 + 2 * s + i = N + s + s + 2 + i by ring] at h2
  rw [show s + 2 + 2 * i + 1 = s + 3 + 2 * i by ring, show s + 2 + 2 * i + (2 * (I - i) + 1) = s + 3 + 2 * I by omega] at h4
  have h5 : 2 ^ (N + s - i) * 2 ^ I = 2 ^ (I - i) * 2 ^ (N + s) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [wx, ← h3, ← h4]
  calc _ = (2 ^ (N + s - i) * 2 ^ I) * ((N + s + s + 2 + i).choose (N + s - i) * (N + s - i)! * (s + 2 + 2 * i)!) *
        (N + s).descFactorial i * (s + 3 + 2 * i).ascFactorial (2 * (I - i) + 1) := by ring
    _ = _ := by rw [h1, ← h2, h5]; ring

theorem wy_eq {N I i s : ℕ} (hi : i ≤ I) (hk : i + 1 ≤ N + s) :
    2 ^ (N + s - i) * (N + s + s + 2 + i).choose (N + s - (i + 1)) * (2 ^ I * (N + s)! * (s + 3 + 2 * I)!) =
      wy N I i s * (2 ^ (N + s) * (N + 2 + 2 * s)!) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := N + s + s + 2 + i) (k := N + s - (i + 1)) (by omega)
  have h2 := Nat.factorial_mul_ascFactorial (N + 2 + 2 * s) i
  have h3 := Nat.factorial_mul_descFactorial hk
  have h4 := Nat.factorial_mul_ascFactorial (s + 3 + 2 * i) (2 * (I - i))
  rw [show N + s + s + 2 + i - (N + s - (i + 1)) = s + 3 + 2 * i by omega] at h1
  rw [show N + 2 + 2 * s + 1 = N + 3 + 2 * s by ring, show N + 2 + 2 * s + i = N + s + s + 2 + i by ring] at h2
  rw [show s + 3 + 2 * i + 1 = s + 4 + 2 * i by ring, show s + 3 + 2 * i + 2 * (I - i) = s + 3 + 2 * I by omega] at h4
  have h5 : 2 ^ (N + s - i) * 2 ^ I = 2 ^ (I - i) * 2 ^ (N + s) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [wy, ← h3, ← h4]
  calc _ = (2 ^ (N + s - i) * 2 ^ I) * ((N + s + s + 2 + i).choose (N + s - (i + 1)) * (N + s - (i + 1))! *
        (s + 3 + 2 * i)!) * (N + s).descFactorial (i + 1) * (s + 4 + 2 * i).ascFactorial (2 * (I - i)) := by ring
    _ = _ := by rw [h1, ← h2, h5]; ring

/-- At the boundary, for `k = N + s`, the coefficient is a positive multiple of `bnd`. -/
theorem coeff_boundary (f0 f1 : ℤ[X]) {I : ℕ} (h0 : ∀ i, I ≤ i → f0.coeff i = 0) (h1 : ∀ i, I ≤ i → f1.coeff i = 0)
    (N s : ℕ) :
    (seq (X : ℤ[X]) f0 f1 (2 * N + 3 * s + 3)).coeff (N + s) * ((2 ^ I * (N + s)! * (s + 3 + 2 * I)! : ℕ) : ℤ) =
      bnd N I f0.coeff f1.coeff s * ((2 ^ (N + s) * (N + 2 + 2 * s)! : ℕ) : ℤ) := by
  rw [coeff_seq f0 f1 h0 h1, bnd, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < I := by simpa using hi
  have ex : (if i ≤ N + s then (polyX (2 * N + 3 * s + 3)).coeff (N + s - i) else 0) *
      ((2 ^ I * (N + s)! * (s + 3 + 2 * I)! : ℕ) : ℤ) = wx N I i s * ((2 ^ (N + s) * (N + 2 + 2 * s)! : ℕ) : ℤ) := by
    split_ifs with h
    · rw [show 2 * N + 3 * s + 3 = 2 * N + 3 * s + 2 + 1 from rfl, coeff_polyX,
        show 2 * N + 3 * s + 2 - (N + s - i) = N + s + s + 2 + i by omega]
      exact_mod_cast wx_eq hi.le h
    · rw [wx, Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 h)]; simp
  have ey : (if i ≤ N + s then (polyY (2 * N + 3 * s + 3)).coeff (N + s - i) else 0) *
      ((2 ^ I * (N + s)! * (s + 3 + 2 * I)! : ℕ) : ℤ) = wy N I i s * ((2 ^ (N + s) * (N + 2 + 2 * s)! : ℕ) : ℤ) := by
    rcases Nat.lt_or_ge i (N + s) with h | h
    · obtain ⟨j, hj⟩ : ∃ j, N + s - i = j + 1 := ⟨N + s - i - 1, by omega⟩
      rw [ite_eq_left h.le, hj, show 2 * N + 3 * s + 3 = 2 * N + 3 * s + 1 + 2 from rfl, coeff_polyY,
        show 2 * N + 3 * s + 1 - j = N + s + s + 2 + i by omega, ← hj, show j = N + s - (i + 1) by omega]
      exact_mod_cast wy_eq hi.le h
    · rw [wy, Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
      split_ifs with h'
      · rw [show N + s - i = 0 by omega, show 2 * N + 3 * s + 3 = 2 * N + 3 * s + 2 + 1 from rfl, coeff_polyY_zero]; simp
      · simp
  linear_combination f0.coeff i * ey + f1.coeff i * ex

/-! ## Forward differences -/

/-- `g` is a polynomial of degree at most `d`. -/
def IsPoly (d : ℕ) (g : ℕ → ℤ) : Prop := ∃ p : ℤ[X], p.natDegree ≤ d ∧ ∀ s : ℕ, g s = p.eval (s : ℤ)

theorem IsPoly.mul {d e : ℕ} {g h : ℕ → ℤ} (hg : IsPoly d g) (hh : IsPoly e h) : IsPoly (d + e) fun s => g s * h s := by
  obtain ⟨p, hp, h1⟩ := hg
  obtain ⟨q, hq, h2⟩ := hh
  exact ⟨p * q, natDegree_mul_le.trans (by omega), fun s => by simp only [eval_mul, h1, h2]⟩

theorem IsPoly.add {d : ℕ} {g h : ℕ → ℤ} (hg : IsPoly d g) (hh : IsPoly d h) : IsPoly d fun s => g s + h s := by
  obtain ⟨p, hp, h1⟩ := hg
  obtain ⟨q, hq, h2⟩ := hh
  exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun s => by simp only [eval_add, h1, h2]⟩

theorem isPoly_const (d : ℕ) (c : ℤ) : IsPoly d fun _ => c := ⟨C c, by simp, fun s => by simp⟩

theorem isPoly_linear (a b : ℤ) : IsPoly 1 fun s => a * s + b := ⟨C a * X + C b, natDegree_linear_le, fun s => by simp⟩

theorem isPoly_sum {ι : Type*} (S : Finset ι) {d : ℕ} {g : ι → ℕ → ℤ} (h : ∀ i ∈ S, IsPoly d (g i)) :
    IsPoly d fun s => ∑ i ∈ S, g i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isPoly_const d 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isPoly_ascFactorial (c e : ℕ) : ∀ i, IsPoly i fun s => ((c + e * s).ascFactorial i : ℤ)
  | 0 => by simpa using isPoly_const 0 1
  | i + 1 => by
    have := (isPoly_linear e (c + i)).mul (isPoly_ascFactorial c e i)
    rw [Nat.add_comm] at this
    convert this using 2 with s
    rw [Nat.ascFactorial_succ]; push_cast; ring

theorem isPoly_descFactorial (N : ℕ) : ∀ i, IsPoly i fun s => ((N + s).descFactorial i : ℤ)
  | 0 => by simpa using isPoly_const 0 1
  | i + 1 => by
    have := (isPoly_linear 1 (N - i)).mul (isPoly_descFactorial N i)
    rw [Nat.add_comm] at this
    convert this using 2 with s
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_or_ge (N + s) i with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
    · push_cast [Nat.cast_sub h]; ring

theorem isPoly_wx {N I i : ℕ} (hi : i ≤ I) : IsPoly (2 * I + 1) fun s => (wx N I i s : ℤ) := by
  have := (((isPoly_const 0 (2 ^ (I - i))).mul (isPoly_ascFactorial (N + 3) 2 i)).mul (isPoly_descFactorial N i)).mul
    (isPoly_ascFactorial (3 + 2 * i) 1 (2 * (I - i) + 1))
  rw [show 0 + i + i + (2 * (I - i) + 1) = 2 * I + 1 by omega] at this
  convert this using 2 with s
  rw [wx, show s + 3 + 2 * i = 3 + 2 * i + 1 * s by ring]; push_cast; ring

theorem isPoly_wy {N I i : ℕ} (hi : i ≤ I) : IsPoly (2 * I + 1) fun s => (wy N I i s : ℤ) := by
  have := (((isPoly_const 0 (2 ^ (I - i))).mul (isPoly_ascFactorial (N + 3) 2 i)).mul (isPoly_descFactorial N (i + 1))).mul
    (isPoly_ascFactorial (4 + 2 * i) 1 (2 * (I - i)))
  rw [show 0 + i + (i + 1) + 2 * (I - i) = 2 * I + 1 by omega] at this
  convert this using 2 with s
  rw [wy, show s + 4 + 2 * i = 4 + 2 * i + 1 * s by ring]; push_cast; ring

theorem isPoly_bnd (N I : ℕ) (f0 f1 : ℕ → ℤ) : IsPoly (2 * I + 1) (bnd N I f0 f1) := by
  refine isPoly_sum _ fun i hi => ?_
  have hi : i ≤ I := by have := Finset.mem_range.1 hi; omega
  have h1 := (isPoly_const 0 (f0 i)).mul (isPoly_wy (N := N) hi)
  have h2 := (isPoly_const 0 (f1 i)).mul (isPoly_wx (N := N) hi)
  rw [Nat.zero_add] at h1 h2
  exact h1.add h2

/-- **Newton's formula**: if no forward difference at 0 is negative, and the value at 0 is positive, all values are
positive. -/
theorem IsPoly.pos {d : ℕ} {g : ℕ → ℤ} (hg : IsPoly d g) (h0 : 0 < g 0) (h : ∀ i ≤ d, 0 ≤ Δ_[1]^[i] g 0) (s : ℕ) :
    0 < g s := by
  obtain ⟨p, hp, h1⟩ := hg
  have h2 : ∀ i, d < i → Δ_[1]^[i] g 0 = 0 := fun i hi => by
    have h3 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := p) (n := i) (by omega)) 0
    rw [fwdDiff_iter_eq_sum_shift] at h3 ⊢
    rw [← h3.trans (Pi.zero_apply _)]
    exact Finset.sum_congr rfl fun j _ => by rw [h1]; simp
  have h3 := shift_eq_sum_fwdDiff_iter (h := 1) g s 0
  rw [show 0 + s • 1 = s by simp] at h3
  rw [h3, Finset.sum_range_succ']
  have h4 : 0 ≤ ∑ k ∈ Finset.range s, s.choose (k + 1) • Δ_[1]^[k + 1] g 0 := Finset.sum_nonneg fun i _ => by
    rcases Nat.lt_or_ge d (i + 1) with hi | hi
    · rw [h2 _ hi, smul_zero]
    · exact nsmul_nonneg (h _ hi) _
  simpa using add_pos_of_nonneg_of_pos h4 h0

/-! ## The claim for one size -/

/-- **Section 4 of the paper proof.** -/
theorem claim_one (f0 f1 : ℤ[X]) {I N : ℕ} (hI0 : ∀ i, I ≤ i → f0.coeff i = 0)
    (hI1 : ∀ i, I ≤ i → f1.coeff i = 0) (h0 : ∀ k, 3 * k + 3 ≤ N → Pos f0 k) (h1 : ∀ k, 3 * k + 3 ≤ N + 1 → Pos f1 k)
    (hs : ∀ k < N, N + 2 ≤ 3 * k + 3 → 0 < (seq (X : ℤ[X]) f0 f1 (3 * k + 3 - N)).coeff k)
    (hb : 0 < bnd N I f0.coeff f1.coeff 0) (hd : ∀ i ≤ 2 * I + 1, 0 ≤ Δ_[1]^[i] (bnd N I f0.coeff f1.coeff) 0) :
    Claim 1 (f0, f1) N := by
  have key : ∀ t k, 3 * k + 3 ≤ N + t → Pos (seq (X : ℤ[X]) f0 f1 t) k := by
    intro t
    induction t using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more t e1 e2 =>
      intro k hk
      rcases Nat.lt_or_ge (3 * k + 3) (N + (t + 2)) with h | h
      · rcases k with _ | k
        · have := (e2 0 (by omega)).1
          exact ⟨by rw [coeff_seq_add_two_zero]; exact this, fun h => absurd h (by omega)⟩
        · have a1 := (e2 (k + 1) (by omega)).2 (by omega)
          have a2 := (e1 k (by omega)).1
          have : 0 < (seq (X : ℤ[X]) f0 f1 (t + 2)).coeff (k + 1) := by rw [coeff_seq_add_two]; linarith
          exact ⟨this.le, fun _ => this⟩
      · have h : t + 2 = 3 * k + 3 - N := by omega
        have : 0 < (seq (X : ℤ[X]) f0 f1 (t + 2)).coeff k := by
          rcases Nat.lt_or_ge k N with hk' | hk'
          · rw [h]; exact hs k hk' (by omega)
          · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk'
            have h3 := coeff_boundary f0 f1 hI0 hI1 N s
            rw [show 2 * N + 3 * s + 3 = t + 2 by omega] at h3
            have h4 := (isPoly_bnd N I f0.coeff f1.coeff).pos hb hd s
            have h5 : 0 < bnd N I f0.coeff f1.coeff s * ((2 ^ (N + s) * (N + 2 + 2 * s)! : ℕ) : ℤ) :=
              mul_pos h4 (by exact_mod_cast Nat.mul_pos (by positivity) (Nat.factorial_pos _))
            rw [← h3] at h5
            exact pos_of_mul_pos_left h5 (by positivity)
        exact ⟨this.le, fun _ => this⟩
  exact fun t k hk => key t k hk

end Parsimony
