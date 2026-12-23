module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# The numerical core of the theorem on a single regraft

Everything here is about integer polynomials in one variable `z`; there are no trees. For a list `l` of sizes with sum
`A`, `Phi l` is the polynomial that the tree part (`RegraftSum.lean`) produces. The result is `coeff_pos`: if `l` has at
least three positive entries, `b ≥ 1`, `k ≥ 1` and `b + A ≥ 3k + 3`, then the coefficient of `xs b * Phi l` at `z ^ k` is
positive.

The idea: give `z` the weight 3 and `u = 1 + 2z` the weight 2. `cone N` consists of the sums of products
`z ^ s * u ^ i` with weight `3s + 2i ≥ N`. For such a product, and hence for everything in `cone N`, multiplication by
`1 - z` leaves nonnegative coefficients up to `z ^ j` with `3j - 2 ≤ N` (`coeff_nonneg`); this is a comparison of two
neighbouring binomial coefficients. It remains to show that `Phi l = 2 z (1 - z) R` with `R` in `cone (A - 6)`. As
a function of one entry `d`, `Phi` satisfies `f d = u * f (d - 2) + 2 z * f (d - 3)`, which respects the weights. So only
the entries 1 and 2 are left, and there `R` is given by an explicit recursion.
-/

@[expose] public section

namespace Parsimony.Regraft

open Polynomial

/-- The second polynomial of weight 2, besides `z = X` of weight 3. -/
noncomputable def u : ℤ[X] := 1 + 2 * X

/-- Sums of products `z ^ s * u ^ i` of weight `3s + 2i ≥ N`. -/
noncomputable def cone (N : ℤ) : AddSubmonoid ℤ[X] :=
  AddSubmonoid.closure {p | ∃ s i : ℕ, N ≤ 3 * s + 2 * i ∧ p = X ^ s * u ^ i}

theorem gen_mem {N : ℤ} (s i : ℕ) (h : N ≤ 3 * s + 2 * i) : (X ^ s * u ^ i : ℤ[X]) ∈ cone N :=
  AddSubmonoid.subset_closure ⟨s, i, h, rfl⟩

theorem cone_mono {M N : ℤ} (h : N ≤ M) {p : ℤ[X]} (hp : p ∈ cone M) : p ∈ cone N :=
  AddSubmonoid.closure_mono (by rintro _ ⟨s, i, h1, h2⟩; exact ⟨s, i, h.trans h1, h2⟩) hp

theorem mul_mem {M N K : ℤ} {p q : ℤ[X]} (hp : p ∈ cone M) (hq : q ∈ cone N) (hK : K ≤ M + N) : p * q ∈ cone K := by
  refine cone_mono hK ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨s, i, h1, rfl⟩ := hp
    induction hq using AddSubmonoid.closure_induction with
    | mem q hq =>
      obtain ⟨t, j, h2, rfl⟩ := hq
      have := gen_mem (N := M + N) (s + t) (i + j) (by push_cast; linarith)
      convert this using 1
      ring
    | zero => rw [mul_zero]; exact zero_mem _
    | add q q' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | zero => rw [zero_mul]; exact zero_mem _
  | add p p' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2

theorem u_mul {N K : ℤ} {p : ℤ[X]} (hp : p ∈ cone N) (hK : K ≤ N + 2) : u * p ∈ cone K :=
  mul_mem (M := 2) (by simpa using gen_mem (N := 2) 0 1 (by norm_num)) hp (by linarith)

theorem z_mul {N K : ℤ} {p : ℤ[X]} (hp : p ∈ cone N) (hK : K ≤ N + 3) : X * p ∈ cone K :=
  mul_mem (M := 3) (by simpa using gen_mem (N := 3) 1 0 (by norm_num)) hp (by linarith)

theorem two_mul_mem {N : ℤ} {p : ℤ[X]} (hp : p ∈ cone N) : 2 * p ∈ cone N := by
  rw [two_mul]; exact add_mem hp hp

theorem one_mem {N : ℤ} (h : N ≤ 0) : (1 : ℤ[X]) ∈ cone N := by simpa using gen_mem (N := N) 0 0 (by simpa using h)

/-! ### Coefficients -/

theorem coeff_u_pow (i : ℕ) : ∀ t, (u ^ i).coeff t = 2 ^ t * (i.choose t : ℤ) := by
  induction i with
  | zero => intro t; cases t <;> simp [coeff_one]
  | succ i ih =>
    intro t
    have : u ^ (i + 1) = u ^ i + C 2 * (X * u ^ i) := by rw [pow_succ, u, show (C 2 : ℤ[X]) = 2 from rfl]; ring
    rw [this, coeff_add, coeff_C_mul]
    cases t with
    | zero => simp [ih]
    | succ t => rw [coeff_X_mul, ih, ih, Nat.choose_succ_succ]; push_cast; ring

/-- The comparison of two neighbouring binomial coefficients. -/
theorem choose_le (i t : ℕ) (h : 3 * (t + 1) ≤ 2 * i + 2) : i.choose t ≤ 2 * i.choose (t + 1) := by
  have h1 := Nat.choose_succ_right_eq i t
  have h2 : t + 1 ≤ 2 * (i - t) := by omega
  have h3 : i.choose t * (t + 1) ≤ 2 * i.choose (t + 1) * (t + 1) := by
    calc i.choose t * (t + 1) ≤ i.choose t * (2 * (i - t)) := Nat.mul_le_mul_left _ h2
      _ = 2 * i.choose (t + 1) * (t + 1) := by rw [mul_assoc, h1]; ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

theorem choose_lt (i t : ℕ) (h : 3 * (t + 1) < 2 * i + 2) : i.choose t < 2 * i.choose (t + 1) := by
  have h1 := Nat.choose_succ_right_eq i t
  have h2 : t + 1 < 2 * (i - t) := by omega
  have h0 : 0 < i.choose t := Nat.choose_pos (by omega)
  have h3 : i.choose t * (t + 1) < 2 * i.choose (t + 1) * (t + 1) := by
    calc i.choose t * (t + 1) < i.choose t * (2 * (i - t)) := Nat.mul_lt_mul_of_pos_left h2 h0
      _ = 2 * i.choose (t + 1) * (t + 1) := by rw [mul_assoc, h1]; ring
  exact Nat.lt_of_mul_lt_mul_right h3

theorem coeff_gen_lt (s i j : ℕ) (h : j < s) : ((1 - X) * (X ^ s * u ^ i) : ℤ[X]).coeff j = 0 := by
  rw [show ((1 - X) * (X ^ s * u ^ i) : ℤ[X]) = X ^ s * ((1 - X) * u ^ i) by ring, coeff_X_pow_mul',
    ite_eq_right (by omega)]

theorem coeff_gen_self (s i : ℕ) : ((1 - X) * (X ^ s * u ^ i) : ℤ[X]).coeff s = 1 := by
  rw [show ((1 - X) * (X ^ s * u ^ i) : ℤ[X]) = X ^ s * (u ^ i - X * u ^ i) by ring, coeff_X_pow_mul',
    ite_eq_left le_rfl, Nat.sub_self, coeff_sub, coeff_u_pow]
  simp

theorem coeff_gen_succ (s i t : ℕ) : ((1 - X) * (X ^ s * u ^ i) : ℤ[X]).coeff (s + (t + 1)) =
    2 ^ t * (2 * (i.choose (t + 1) : ℤ) - i.choose t) := by
  rw [show ((1 - X) * (X ^ s * u ^ i) : ℤ[X]) = X ^ s * (u ^ i - X * u ^ i) by ring, coeff_X_pow_mul',
    ite_eq_left (by omega), Nat.add_sub_cancel_left, coeff_sub, coeff_X_mul, coeff_u_pow, coeff_u_pow]
  ring

theorem coeff_nonneg {N : ℤ} {p : ℤ[X]} (hp : p ∈ cone N) (j : ℕ) (hj : 3 * (j : ℤ) - 2 ≤ N) :
    0 ≤ ((1 - X) * p).coeff j := by
  induction hp using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨s, i, h, rfl⟩ := hp
    rcases lt_trichotomy j s with hs | rfl | hs
    · rw [coeff_gen_lt _ _ _ hs]
    · rw [coeff_gen_self]; norm_num
    · obtain ⟨t, rfl⟩ : ∃ t, j = s + (t + 1) := ⟨j - s - 1, by omega⟩
      rw [coeff_gen_succ]
      have := choose_le i t (by push_cast at hj; omega)
      exact mul_nonneg (by positivity) (by have : (i.choose t : ℤ) ≤ 2 * i.choose (t + 1) := by exact_mod_cast this
                                           linarith)
  | zero => simp
  | add p q _ _ h1 h2 => rw [mul_add, coeff_add]; exact add_nonneg h1 h2

/-- `p` contains the product `z ^ s * u ^ i`, and the rest is still in `cone N`. -/
def Has (N : ℤ) (s i : ℕ) (p : ℤ[X]) : Prop := ∃ r ∈ cone N, p = X ^ s * u ^ i + r

/-- `p` contains a power of `u` of weight at least `N`. -/
def HasU (N : ℤ) (p : ℤ[X]) : Prop := ∃ i : ℕ, N ≤ 2 * i ∧ Has N 0 i p

/-- `p` contains `u ^ i` or `z * u ^ i` with weight at least `N + 1`. -/
def HasD (N : ℤ) (p : ℤ[X]) : Prop := ∃ s i : ℕ, s ≤ 1 ∧ N + 1 ≤ 3 * s + 2 * i ∧ Has N s i p

theorem Has.add {N : ℤ} {s i : ℕ} {p q : ℤ[X]} (h : Has N s i p) (hq : q ∈ cone N) : Has N s i (p + q) :=
  let ⟨r, hr, e⟩ := h
  ⟨r + q, add_mem hr hq, by rw [e, add_assoc]⟩

theorem HasU.add {N : ℤ} {p q : ℤ[X]} (h : HasU N p) (hq : q ∈ cone N) : HasU N (p + q) :=
  let ⟨i, hi, h⟩ := h
  ⟨i, hi, h.add hq⟩

theorem HasD.add {N : ℤ} {p q : ℤ[X]} (h : HasD N p) (hq : q ∈ cone N) : HasD N (p + q) :=
  let ⟨s, i, hs, hi, h⟩ := h
  ⟨s, i, hs, hi, h.add hq⟩

theorem Has.mul {M N : ℤ} {s i j : ℕ} {p q : ℤ[X]} (hp : Has M s i p) (hs : M ≤ 3 * s + 2 * i) (hq : Has N 0 j q)
    (hj : N ≤ 2 * j) : Has (M + N) s (i + j) (p * q) := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨r', hr', rfl⟩ := hq
  refine ⟨X ^ s * u ^ i * r' + r * (X ^ 0 * u ^ j + r'), add_mem (mul_mem (gen_mem s i hs) hr' le_rfl)
    (mul_mem hr (add_mem (gen_mem 0 j (by push_cast; linarith)) hr') le_rfl), by ring⟩

theorem HasU.mul {M N : ℤ} {p q : ℤ[X]} (hp : HasU M p) (hq : HasU N q) : HasU (M + N) (p * q) :=
  let ⟨i, hi, hp⟩ := hp
  let ⟨j, hj, hq⟩ := hq
  ⟨i + j, by push_cast; linarith, hp.mul (by push_cast; linarith) hq hj⟩

theorem HasD.mul {M N : ℤ} {p q : ℤ[X]} (hp : HasD M p) (hq : HasU N q) : HasD (M + N) (p * q) :=
  let ⟨s, i, hs, hi, hp⟩ := hp
  let ⟨j, hj, hq⟩ := hq
  ⟨s, i + j, hs, by push_cast; linarith, hp.mul (by linarith) hq hj⟩

theorem hasU_u : HasU 2 u := ⟨1, by norm_num, 0, zero_mem _, by simp⟩

theorem hasU_one {N : ℤ} (h : N ≤ 0) : HasU N 1 := ⟨0, by simpa using h, 0, zero_mem _, by simp⟩

theorem hasD_one {N : ℤ} (h : N ≤ -1) : HasD N 1 := ⟨0, 0, by norm_num, by push_cast; linarith, 0, zero_mem _, by simp⟩

theorem HasU.cast {M N : ℤ} {p : ℤ[X]} (h : HasU M p) (e : M = N) : HasU N p := e ▸ h

theorem HasD.cast {M N : ℤ} {p : ℤ[X]} (h : HasD M p) (e : M = N) : HasD N p := e ▸ h

theorem HasU.mem {N : ℤ} {p : ℤ[X]} (h : HasU N p) : p ∈ cone N := by
  obtain ⟨i, hi, r, hr, rfl⟩ := h
  exact add_mem (gen_mem _ _ (by push_cast; linarith)) hr

theorem coeff_zero_pos {N : ℤ} {p : ℤ[X]} (hp : HasU N p) (hN : -2 ≤ N) : 0 < ((1 - X) * p).coeff 0 := by
  obtain ⟨i, hi, r, hr, rfl⟩ := hp
  have h1 := coeff_nonneg hr 0 (by simpa using hN)
  have h2 := coeff_gen_self 0 i
  rw [mul_add, coeff_add, h2]
  linarith

theorem coeff_pos_of_hasD {N : ℤ} {p : ℤ[X]} (hu : HasU N p) (hp : HasD N p) (j : ℕ) (hj : 3 * (j : ℤ) - 2 ≤ N) :
    0 < ((1 - X) * p).coeff j := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact coeff_zero_pos hu (by simpa using hj)
  obtain ⟨s, i, hs, hi, r, hr, rfl⟩ := hp
  have h1 := coeff_nonneg hr j hj
  rw [mul_add, coeff_add]
  refine add_pos_of_pos_of_nonneg ?_ h1
  rcases (hs.trans h0).eq_or_lt with rfl | h
  · rw [coeff_gen_self]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, j = s + (t + 1) := ⟨j - s - 1, by omega⟩
    rw [coeff_gen_succ]
    have := choose_lt i t (by push_cast at hj; omega)
    exact mul_pos (by positivity) (by have : (i.choose t : ℤ) < 2 * i.choose (t + 1) := by exact_mod_cast this
                                      linarith)

/-! ### The polynomials for one part -/

/-- `xs d` counts the characters on a rooted tree with `d` leaves that ask for one fixed state at the root, by their
number of changes. -/
noncomputable def xs : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | d + 2 => xs (d + 1) + 2 * X * xs d

/-- The same for the characters without demand at the root. -/
noncomputable def ys : ℕ → ℤ[X]
  | 0 => 1
  | d + 1 => 2 * X * xs d

@[simp] theorem xs_zero : xs 0 = 0 := rfl
@[simp] theorem xs_one : xs 1 = 1 := rfl
theorem xs_add_two (d : ℕ) : xs (d + 2) = xs (d + 1) + 2 * X * xs d := rfl
@[simp] theorem xs_two : xs 2 = 1 := by rw [xs_add_two]; simp
@[simp] theorem ys_zero : ys 0 = 1 := rfl
theorem ys_succ (d : ℕ) : ys (d + 1) = 2 * X * xs d := rfl

theorem xs_add_three (d : ℕ) : xs (d + 3) = u * xs (d + 1) + 2 * (X * xs d) := by
  rw [xs_add_two (d + 1), xs_add_two d, u]; ring

theorem ys_add_three (d : ℕ) : ys (d + 3) = u * ys (d + 1) + 2 * (X * ys d) := by
  cases d with
  | zero => simp [ys_succ]
  | succ d => rw [ys_succ, ys_succ, ys_succ, xs_add_three]; ring

theorem xs_mem (d : ℕ) : xs d ∈ cone (d - 2) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => exact zero_mem _
    | 1 => exact one_mem (by norm_num)
    | 2 => rw [xs_two]; exact one_mem (by norm_num)
    | d + 3 =>
      rw [xs_add_three]
      exact add_mem (u_mul (ih (d + 1) (by omega)) (by push_cast; linarith))
        (two_mul_mem (z_mul (ih d (by omega)) (by push_cast; linarith)))

theorem hasU_xs (d : ℕ) (h : 1 ≤ d) : HasU (d - 2) (xs d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 1 => exact hasU_one (by norm_num)
    | 2 => rw [xs_two]; exact hasU_one (by norm_num)
    | d + 3 =>
      rw [xs_add_three]
      exact ((hasU_u.mul (ih (d + 1) (by omega) (by omega))).cast (by push_cast; ring)).add
        (two_mul_mem (z_mul (xs_mem d) (by push_cast; linarith)))

theorem hasD_xs (d : ℕ) (h : 1 ≤ d) (h2 : d ≠ 2) : HasD (d - 2) (xs d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 1 => exact hasD_one (by norm_num)
    | 4 =>
      refine ⟨1, 0, le_rfl, by norm_num, u + X, add_mem ?_ ?_, ?_⟩
      · simpa using gen_mem (N := ((4 : ℕ) : ℤ) - 2) 0 1 (by norm_num)
      · simpa using gen_mem (N := ((4 : ℕ) : ℤ) - 2) 1 0 (by norm_num)
      · rw [xs_add_three 1, xs_two, xs_one]; ring
    | 3 =>
      refine ⟨0, 1, by norm_num, by norm_num, 0, zero_mem _, ?_⟩
      rw [xs_add_three 0]; simp
    | d + 5 =>
      rw [xs_add_three]
      have := ((ih (d + 3) (by omega) (by omega) (by omega)).mul hasU_u).cast (N := ((d + 5 : ℕ) : ℤ) - 2) (by push_cast; ring)
      rw [mul_comm] at this
      exact this.add (two_mul_mem (z_mul (xs_mem _) (by push_cast; linarith)))

/-! ### Lists of parts -/

/-- `del l + bb l * J` is the product of `ys d + xs d * J` over the entries `d` of `l`, where `J ^ 2 = z`. -/
noncomputable def del : List ℕ → ℤ[X] × ℤ[X]
  | [] => (1, 0)
  | d :: l => (ys d * (del l).1 + X * xs d * (del l).2, xs d * (del l).1 + ys d * (del l).2)

/-- The product of `xs d + ys d = xs (d + 1)`. -/
noncomputable def pis : List ℕ → ℤ[X]
  | [] => 1
  | d :: l => xs (d + 1) * pis l

/-- The polynomial that belongs to a path with parts `l`. -/
noncomputable def Phi (l : List ℕ) : ℤ[X] :=
  xs (l.sum + 1) - 2 * X * xs l.sum - pis l + 2 * X * (del l).2

theorem del_perm {l l' : List ℕ} (h : l.Perm l') : del l = del l' := by
  induction h with
  | nil => rfl
  | cons d _ ih => simp only [del, ih]
  | swap a b l => simp only [del]; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  | trans _ _ h1 h2 => exact h1.trans h2

theorem pis_perm {l l' : List ℕ} (h : l.Perm l') : pis l = pis l' := by
  induction h with
  | nil => rfl
  | cons d _ ih => simp only [pis, ih]
  | swap a b l => simp only [pis]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

theorem Phi_perm {l l' : List ℕ} (h : l.Perm l') : Phi l = Phi l' := by
  rw [Phi, Phi, del_perm h, pis_perm h, h.sum_eq]

theorem Phi_zero_cons (l : List ℕ) : Phi (0 :: l) = Phi l := by simp [Phi, del, pis]

/-- The recursion in one entry. -/
theorem Phi_cons_add_three (d : ℕ) (l : List ℕ) :
    Phi ((d + 3) :: l) = u * Phi ((d + 1) :: l) + 2 * (X * Phi (d :: l)) := by
  have h1 : ((d + 3) :: l).sum = d + l.sum + 3 := by simp; ring
  have h2 : ((d + 1) :: l).sum = d + l.sum + 1 := by simp; ring
  have h3 : (d :: l).sum = d + l.sum := by simp
  rw [Phi, Phi, Phi, h1, h2, h3]
  simp only [del, pis]
  rw [show d + l.sum + 3 + 1 = d + l.sum + 1 + 3 by ring, xs_add_three (d + l.sum + 1), xs_add_three (d + l.sum),
    show d + 3 + 1 = d + 1 + 3 by ring, xs_add_three (d + 1), xs_add_three d, ys_add_three d]
  ring

/-! ### Entries 1 and 2 -/

/-- `del` for `p` entries 2 and `q` entries 1. -/
noncomputable def dd : ℕ → ℕ → ℤ[X] × ℤ[X]
  | 0, 0 => (1, 0)
  | 0, q + 1 => (X * (dd 0 q).2, (dd 0 q).1)
  | p + 1, q => (2 * X * (dd p q).1 + X * (dd p q).2, (dd p q).1 + 2 * X * (dd p q).2)

theorem dd_zero_succ (q : ℕ) : dd 0 (q + 1) = (X * (dd 0 q).2, (dd 0 q).1) := by rw [dd]

theorem dd_succ (p q : ℕ) : dd (p + 1) q =
    (2 * X * (dd p q).1 + X * (dd p q).2, (dd p q).1 + 2 * X * (dd p q).2) := by rw [dd]

theorem dd_mem_zero (q : ℕ) : (dd 0 q).1 ∈ cone q ∧ (dd 0 q).2 ∈ cone (q - 1) := by
  induction q with
  | zero => rw [dd]; exact ⟨one_mem (by norm_num), zero_mem _⟩
  | succ q ih =>
    rw [dd_zero_succ]
    exact ⟨z_mul ih.2 (by push_cast; linarith), cone_mono (by push_cast; linarith) ih.1⟩

/-- The two steps together respect the weights, one alone does not. -/
theorem dd_mem (p q : ℕ) : (dd p q).1 ∈ cone (2 * p + q) ∧ (dd p q).2 ∈ cone (2 * p + q - 2) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    match p with
    | 0 =>
      obtain ⟨h1, h2⟩ := dd_mem_zero q
      exact ⟨cone_mono (by push_cast; linarith) h1, cone_mono (by push_cast; linarith) h2⟩
    | 1 =>
      obtain ⟨h1, h2⟩ := dd_mem_zero q
      rw [dd_succ]
      refine ⟨add_mem ?_ (z_mul h2 (by push_cast; linarith)), add_mem (cone_mono (by push_cast; linarith) h1) ?_⟩
      · rw [mul_assoc]; exact two_mul_mem (z_mul h1 (by push_cast; linarith))
      · rw [mul_assoc]; exact two_mul_mem (z_mul h2 (by push_cast; linarith))
    | p + 2 =>
      obtain ⟨h1, h2⟩ := ih p (by omega)
      rw [dd_succ, dd_succ]
      set a := (dd p q).1
      set b := (dd p q).2
      refine ⟨?_, ?_⟩
      · have e : 2 * X * (2 * X * a + X * b) + X * (a + 2 * X * b) =
            2 * (X * (X * a)) + 2 * (2 * (X * (X * b))) + u * (X * a) := by rw [u]; ring
        dsimp only
        rw [e]
        exact add_mem (add_mem (two_mul_mem (z_mul (z_mul h1 le_rfl) (by push_cast; linarith)))
          (two_mul_mem (two_mul_mem (z_mul (z_mul h2 le_rfl) (by push_cast; linarith)))))
          (u_mul (z_mul h1 le_rfl) (by push_cast; linarith))
      · have e : 2 * X * a + X * b + 2 * X * (a + 2 * X * b) =
            2 * (2 * (X * a)) + 2 * (X * (X * b)) + u * (X * b) := by rw [u]; ring
        dsimp only
        rw [e]
        exact add_mem (add_mem (two_mul_mem (two_mul_mem (z_mul h1 (by push_cast; linarith))))
          (two_mul_mem (z_mul (z_mul h2 le_rfl) (by push_cast; linarith))))
          (u_mul (z_mul h2 le_rfl) (by push_cast; linarith))

/-- The sum over the places at which the regrafted part passes. -/
noncomputable def ss (m p q : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range q, (dd 0 i).1 * xs (q - 1 - i + 2 * p + m) +
    ∑ i ∈ Finset.range p, (dd i q).1 * xs (2 * (p - 1 - i) + m)

theorem ss_mem (m p q : ℕ) : ss m p q ∈ cone (2 * p + q + m - 4) := by
  refine add_mem (sum_mem fun i hi => ?_) (sum_mem fun i hi => ?_)
  · have := Finset.mem_range.1 hi
    exact mul_mem (dd_mem_zero i).1 (xs_mem _) (by omega)
  · have := Finset.mem_range.1 hi
    exact mul_mem (dd_mem i q).1 (xs_mem _) (by omega)

theorem ss_add_two (m p q : ℕ) : ss (m + 2) p q = ss (m + 1) p q + 2 * X * ss m p q := by
  have h : ∀ (c : ℤ[X]) a, c * xs (a + (m + 2)) = c * xs (a + (m + 1)) + 2 * X * (c * xs (a + m)) := fun c a => by
    rw [← add_assoc, xs_add_two]; ring_nf
  simp only [ss, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem ss_succ (m p q : ℕ) : ss m (p + 1) q = ss (m + 2) p q + (dd p q).1 * xs m := by
  rw [ss, ss, Finset.sum_range_succ, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ring
  · congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      congr 2; omega
    · congr 2; omega

theorem ss_zero_succ (m q : ℕ) : ss m 0 (q + 1) = ss (m + 1) 0 q + (dd 0 q).1 * xs m := by
  simp only [ss, Finset.range_zero, Finset.sum_empty, add_zero]
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    congr 2; omega
  · congr 2; omega

theorem ss_closed_zero (q : ℕ) :
    (1 - X) * ss 0 0 q = 2 * xs q - xs (q + 1) + (dd 0 q).1 - (dd 0 q).2 ∧
    (1 - X) * ss 1 0 q = 2 * xs (q + 1) - xs (q + 2) - (dd 0 q).1 + X * (dd 0 q).2 := by
  induction q with
  | zero => constructor
            · simp [ss, dd]
            · simp [ss, dd]; norm_num
  | succ q ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [ss_zero_succ, ss_zero_succ, ss_add_two, dd_zero_succ, xs_one, xs_zero]
    dsimp only
    have e1 := xs_add_two q
    have e2 := xs_add_two (q + 1)
    constructor
    · linear_combination h1
    · rw [show q + 1 + 1 = q + 2 from rfl]
      linear_combination h1 + 2 * X * h0 - 2 * e1 + e2

theorem ss_closed (p q : ℕ) :
    (1 - X) * ss 0 p q = 2 * xs (2 * p + q) - xs (2 * p + q + 1) + (dd p q).1 - (dd p q).2 ∧
    (1 - X) * ss 1 p q = 2 * xs (2 * p + q + 1) - xs (2 * p + q + 2) - (dd p q).1 + X * (dd p q).2 := by
  induction p with
  | zero => simpa using ss_closed_zero q
  | succ p ih =>
    obtain ⟨h0, h1⟩ := ih
    have a0 := ss_add_two 0 p q
    have a1 := ss_add_two 1 p q
    rw [ss_succ, ss_succ, dd_succ, xs_one, xs_zero, show 2 * (p + 1) + q = 2 * p + q + 2 by ring]
    dsimp only
    have e1 := xs_add_two (2 * p + q)
    have e2 := xs_add_two (2 * p + q + 1)
    have e3 := xs_add_two (2 * p + q + 2)
    simp only [zero_add] at a0
    constructor
    · linear_combination (1 - X) * a0 + h1 + 2 * X * h0 - 2 * e1 + e2
    · linear_combination (1 - X) * a1 + (1 - X) * a0 + h1 + 2 * X * h0 + 2 * X * h1 + e3 - e2 - 2 * e1

/-- The sum of `xs 1, …, xs n`. -/
noncomputable def zs : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => zs n + xs (n + 1)

theorem two_mul_zs (n : ℕ) : 2 * X * zs n = xs (n + 2) - 1 := by
  induction n with
  | zero => simp [zs]
  | succ n ih => rw [zs, mul_add, ih, xs_add_two (n + 1)]; ring

/-- `gs n` is twice the sum of `u ^ j` for `j < n / 2`. -/
noncomputable def gs : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 0
  | n + 2 => u * gs n + 2

theorem two_mul_gs (n : ℕ) : X * gs n = u ^ (n / 2) - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [gs]
    | 1 => simp [gs]
    | n + 2 =>
      rw [gs, show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]
      have := ih n (by omega)
      have hu : (u : ℤ[X]) = 1 + 2 * X := rfl
      linear_combination u * this - hu

theorem zs_add_three (n : ℕ) : zs (n + 3) = u * zs (n + 1) + 2 * (X * zs n) + 2 := by
  induction n with
  | zero => simp [zs, xs_add_three 0]; ring
  | succ n ih =>
    rw [show zs (n + 1 + 3) = zs (n + 3) + xs (n + 1 + 3) from rfl, ih, xs_add_three (n + 1),
      show zs (n + 1 + 1) = zs (n + 1) + xs (n + 1 + 1) from rfl, show zs (n + 1) = zs n + xs (n + 1) from rfl]
    ring

/-- Both `zs` and the difference to `gs` respect the weights; each needs the other. -/
theorem zs_mem (n : ℕ) : zs n - gs n ∈ cone (n - 4) ∧ zs n ∈ cone (n - 4) ∧
    (1 ≤ n → HasU (n - 4) (zs n) ∧ HasD (n - 4) (zs n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [zs, gs, zero_mem]
    | 1 =>
      have e : zs 1 = 1 := by simp [zs]
      refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [e, gs, sub_zero]; exact one_mem (by norm_num)
      · rw [e]; exact one_mem (by norm_num)
      · rw [e]; exact hasU_one (by norm_num)
      · rw [e]; exact hasD_one (by norm_num)
    | 2 =>
      have e : zs 2 = 1 + 1 := by simp [zs]
      have h1 : (1 : ℤ[X]) ∈ cone (((2 : ℕ) : ℤ) - 4) := one_mem (by norm_num)
      refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · have : zs 2 - gs 2 = 0 := by rw [e, gs, gs]; ring
        rw [this]; exact zero_mem _
      · rw [e]; exact add_mem h1 h1
      · rw [e]; exact (hasU_one (by norm_num)).add h1
      · rw [e]; exact (hasD_one (by norm_num)).add h1
    | n + 3 =>
      obtain ⟨h1, h2, h3⟩ := ih (n + 1) (by omega)
      obtain ⟨k1, k2, -⟩ := ih n (by omega)
      obtain ⟨hU, hD⟩ := h3 (by omega)
      have e : zs (n + 3) = u * zs (n + 1) + (2 * (X * (zs n - gs n)) + 2 * (X ^ 0 * u ^ (n / 2))) := by
        rw [zs_add_three]
        linear_combination 2 * two_mul_gs n
      have hr : 2 * (X * (zs n - gs n)) + 2 * (X ^ 0 * u ^ (n / 2)) ∈ cone (((n + 3 : ℕ) : ℤ) - 4) :=
        add_mem (two_mul_mem (z_mul k1 (by push_cast; linarith))) (two_mul_mem (gen_mem _ _ (by push_cast; omega)))
      refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · have : zs (n + 3) - gs (n + 3) = u * (zs (n + 1) - gs (n + 1)) + 2 * (X * zs n) := by
          rw [zs_add_three, show gs (n + 3) = u * gs (n + 1) + 2 from by rw [gs]]; ring
        rw [this]
        exact add_mem (u_mul h1 (by push_cast; linarith)) (two_mul_mem (z_mul k2 (by push_cast; linarith)))
      · rw [e]; exact add_mem (u_mul h2 (by push_cast; linarith)) hr
      · rw [e]; exact ((hasU_u.mul hU).cast (by push_cast; ring)).add hr
      · rw [e, mul_comm u]; exact ((hD.mul hasU_u).cast (by push_cast; ring)).add hr

/-- The quotient of `Phi` by `2 z (1 - z)`, for `p` entries 2 and `q` entries 1. -/
noncomputable def rr : ℕ → ℕ → ℤ[X]
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, q + 2 => zs q + X * rr 0 q
  | p + 1, q => u * rr p q + ss 0 p q

/-- The list with `p` entries 2 and `q` entries 1. -/
def ones2 (p q : ℕ) : List ℕ := List.replicate p 2 ++ List.replicate q 1

theorem del_ones2 (p q : ℕ) : del (ones2 p q) = dd p q := by
  induction p with
  | zero =>
    induction q with
    | zero => simp [ones2, del, dd]
    | succ q ih =>
      have : ones2 0 (q + 1) = 1 :: ones2 0 q := by simp [ones2, List.replicate_succ]
      rw [this, del, ih, dd_zero_succ]; simp [ys_succ]
  | succ p ih =>
    have : ones2 (p + 1) q = 2 :: ones2 p q := by simp [ones2, List.replicate_succ]
    rw [this, del, ih, dd_succ]; simp [ys_succ]

theorem pis_ones2 (p q : ℕ) : pis (ones2 p q) = u ^ p := by
  induction p with
  | zero =>
    induction q with
    | zero => simp [ones2, pis]
    | succ q ih =>
      have : ones2 0 (q + 1) = 1 :: ones2 0 q := by simp [ones2, List.replicate_succ]
      rw [this, pis, ih]; simp
  | succ p ih =>
    have : ones2 (p + 1) q = 2 :: ones2 p q := by simp [ones2, List.replicate_succ]
    rw [this, pis, ih, xs_add_three 0]; simp [pow_succ, mul_comm]

theorem sum_ones2 (p q : ℕ) : (ones2 p q).sum = 2 * p + q := by simp [ones2]; ring

theorem Phi_ones2 (p q : ℕ) : Phi (ones2 p q) = 2 * X * (1 - X) * rr p q := by
  rw [Phi, del_ones2, pis_ones2, sum_ones2]
  induction p with
  | zero =>
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      match q with
      | 0 => simp [dd, rr]
      | 1 => simp [dd, rr]
      | q + 2 =>
        have h := ih q (by omega)
        have h2 := two_mul_zs q
        rw [rr, dd_zero_succ, dd_zero_succ]
        simp only [mul_zero, zero_add, pow_zero] at h ⊢
        rw [xs_add_two (q + 1)]
        have e := xs_add_two q
        rw [show q + 1 + 1 = q + 2 from rfl]
        linear_combination X * h - (1 - X) * h2 - X * e
  | succ p ih =>
    obtain ⟨h0, -⟩ := ss_closed p q
    rw [rr, dd_succ, show 2 * (p + 1) + q = 2 * p + q + 2 by ring, pow_succ]
    dsimp only
    have e1 := xs_add_two (2 * p + q)
    have e2 := xs_add_two (2 * p + q + 1)
    have hu : (u : ℤ[X]) = 1 + 2 * X := rfl
    rw [show 2 * p + q + 2 + 1 = 2 * p + q + 1 + 2 by ring, e2, show 2 * p + q + 1 + 1 = 2 * p + q + 2 by ring, e1]
    simp only [hu] at ih ⊢
    linear_combination (1 + 2 * X) * ih - 2 * X * h0

theorem rr_mem (p q : ℕ) : rr p q ∈ cone (2 * p + q - 6) := by
  induction p with
  | zero =>
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      match q with
      | 0 => rw [rr]; exact zero_mem _
      | 1 => rw [rr]; exact zero_mem _
      | q + 2 =>
        rw [rr]
        exact add_mem (cone_mono (by push_cast; linarith) (zs_mem q).2.1) (z_mul (ih q (by omega)) (by push_cast; linarith))
  | succ p ih =>
    rw [rr]
    exact add_mem (u_mul ih (by push_cast; linarith)) (cone_mono (by push_cast; linarith) (ss_mem 0 p q))

theorem rr_has (p q : ℕ) (h : 3 ≤ p + q) :
    HasU (2 * p + q - 6) (rr p q) ∧ (HasD (2 * p + q - 6) (rr p q) ∨ p = 3 ∧ q = 0) := by
  induction p with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
    rw [rr]
    obtain ⟨h1, h2⟩ := (zs_mem (q + 1)).2.2 (by omega)
    have hr : X * rr 0 (q + 1) ∈ cone (2 * ((0 : ℕ) : ℤ) + ((q + 3 : ℕ) : ℤ) - 6) :=
      z_mul (rr_mem _ _) (by push_cast; linarith)
    exact ⟨(h1.cast (by push_cast; ring)).add hr, .inl ((h2.cast (by push_cast; ring)).add hr)⟩
  | succ p ih =>
    have hs := ss_mem 0 p q
    rcases Nat.lt_or_ge (p + q) 3 with hlt | hge
    · have : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have e : rr (0 + 1) 2 = 1 := by simp [rr, zs, ss, Finset.sum_range_succ, dd]
        rw [e]; exact ⟨hasU_one (by norm_num), .inl (hasD_one (by norm_num))⟩
      · have e : rr (1 + 1) 1 = 1 := by simp [rr, ss, dd]
        rw [e]; exact ⟨hasU_one (by norm_num), .inl (hasD_one (by norm_num))⟩
      · have e : rr (2 + 1) 0 = 1 := by simp [rr, ss, Finset.sum_range_succ, dd]
        rw [e]; exact ⟨hasU_one (by norm_num), .inr ⟨rfl, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := ih hge
      have hr : ss 0 p q ∈ cone (2 * ((p + 1 : ℕ) : ℤ) + q - 6) := cone_mono (by push_cast; linarith) hs
      refine ⟨?_, .inl ?_⟩
      · rw [rr]; exact ((hasU_u.mul h1).cast (by push_cast; ring)).add hr
      · rcases h2 with h2 | ⟨rfl, rfl⟩
        · rw [rr, mul_comm u]; exact ((h2.mul hasU_u).cast (by push_cast; ring)).add hr
        · have e : rr (3 + 1) 0 = X ^ 1 * u ^ 0 + (2 * u + 3 * X) := by
            simp [rr, ss, Finset.sum_range_succ, dd, xs_add_two, u]; ring
          refine ⟨1, 0, le_rfl, by norm_num, _, add_mem ?_ ?_, e⟩
          · exact two_mul_mem (by simpa using gen_mem (N := 2 * ((3 + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 6) 0 1 (by norm_num))
          · have := gen_mem (N := 2 * ((3 + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 6) 1 0 (by norm_num)
            have e3 : (3 * X : ℤ[X]) = X ^ 1 * u ^ 0 + (X ^ 1 * u ^ 0 + X ^ 1 * u ^ 0) := by ring
            rw [e3]; exact add_mem this (add_mem this this)

/-- A list of ones and twos. -/
theorem exists_ones2 (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 2) : ∃ p q, l.Perm (ones2 p q) := by
  induction l with
  | nil => exact ⟨0, 0, by simp [ones2]⟩
  | cons d l ih =>
    obtain ⟨p, q, hp⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    rcases h d List.mem_cons_self with rfl | rfl
    · refine ⟨p, q + 1, (hp.cons 1).trans ?_⟩
      rw [ones2, ones2, List.replicate_succ]
      exact List.perm_middle.symm
    · exact ⟨p + 1, q, by rw [ones2, List.replicate_succ]; exact hp.cons 2⟩

/-- **The factorisation**, for every list of positive parts. -/
theorem exists_quotient (n : ℕ) : ∀ l : List ℕ, l.sum = n → (∀ d ∈ l, 1 ≤ d) →
    ∃ R, Phi l = 2 * X * (1 - X) * R ∧ R ∈ cone (n - 6) ∧
      (3 ≤ l.length → HasU (n - 6) R ∧ (HasD (n - 6) R ∨ l = [2, 2, 2])) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hpos
    by_cases h3 : ∃ d ∈ l, 3 ≤ d
    · obtain ⟨d, hd, h3⟩ := h3
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
      have hp := List.perm_cons_erase hd
      set l' := l.erase (d + 3)
      have hs := hp.sum_eq
      rw [List.sum_cons, hl] at hs
      have hpos' : ∀ e ∈ l', 1 ≤ e := fun e he => hpos e (List.mem_of_mem_erase he)
      obtain ⟨R₁, e1, m1, s1⟩ := ih (n - 2) (by omega) ((d + 1) :: l') (by rw [List.sum_cons]; omega)
        (by intro e he; rcases List.mem_cons.1 he with rfl | he; exacts [by omega, hpos' e he])
      have c1 : ((n - 2 : ℕ) : ℤ) = n - 2 := by omega
      have c2 : ((n - 3 : ℕ) : ℤ) = n - 3 := by omega
      rw [c1] at m1 s1
      obtain ⟨R₂, e2, m2, s2⟩ : ∃ R, Phi (d :: l') = 2 * X * (1 - X) * R ∧ R ∈ cone (n - 3 - 6 : ℤ) ∧
          (1 ≤ d → 3 ≤ (d :: l').length → HasU (n - 3 - 6 : ℤ) R) := by
        rcases Nat.eq_zero_or_pos d with rfl | h0
        · obtain ⟨R, h1, h2, -⟩ := ih (n - 3) (by omega) l' (by omega) hpos'
          rw [c2] at h2
          exact ⟨R, by rw [Phi_zero_cons, h1], h2, fun h => absurd h (by omega)⟩
        · obtain ⟨R, h1, h2, h3⟩ := ih (n - 3) (by omega) (d :: l') (by rw [List.sum_cons]; omega)
            (by intro e he; rcases List.mem_cons.1 he with rfl | he; exacts [h0, hpos' e he])
          rw [c2] at h2 h3
          exact ⟨R, h1, h2, fun _ h => (h3 h).1⟩
      have hr : 2 * (X * R₂) ∈ cone (n - 6 : ℤ) := two_mul_mem (z_mul m2 (by linarith))
      refine ⟨u * R₁ + 2 * (X * R₂), ?_, add_mem (u_mul m1 (by linarith)) hr, fun hlen => ?_⟩
      · rw [Phi_perm hp, Phi_cons_add_three, e1, e2]; ring
      have hlen' : 3 ≤ ((d + 1) :: l').length := by rw [hp.length_eq] at hlen; simpa using hlen
      obtain ⟨hU, hD⟩ := s1 hlen'
      refine ⟨((hasU_u.mul hU).cast (by ring)).add hr, .inl ?_⟩
      rcases hD with hD | hD
      · rw [mul_comm]; exact ((hD.mul hasU_u).cast (by ring)).add hr
      · -- the list is `[4, 2, 2]`
        obtain ⟨rfl, hl'⟩ : d = 1 ∧ l' = [2, 2] := by
          have := List.cons.inj hD
          exact ⟨by omega, this.2⟩
        obtain ⟨i, hi, r, hr2, rfl⟩ := s2 le_rfl (by simpa using hlen')
        have hn : n = 8 := by rw [hl'] at hs; simpa using hs
        subst hn
        refine ⟨1, i, le_rfl, by push_cast; linarith [Int.natCast_nonneg i], u * R₁ + (X ^ 1 * u ^ i + 2 * (X * r)), ?_, by ring⟩
        exact add_mem (u_mul m1 (by norm_num)) (add_mem (gen_mem _ _ (by push_cast; linarith [Int.natCast_nonneg i]))
          (two_mul_mem (z_mul hr2 (by norm_num))))
    · push Not at h3
      obtain ⟨p, q, hp⟩ := exists_ones2 l fun d hd => by have := hpos d hd; have := h3 d hd; omega
      have hs := hp.sum_eq
      rw [hl, sum_ones2] at hs
      have hc : (n : ℤ) = 2 * p + q := by exact_mod_cast hs
      refine ⟨rr p q, by rw [Phi_perm hp, Phi_ones2], hc ▸ rr_mem p q, fun hlen => ?_⟩
      have hlen' : p + q = l.length := by rw [hp.length_eq]; simp [ones2]
      obtain ⟨h1, h2⟩ := rr_has p q (by omega)
      refine ⟨hc ▸ h1, h2.imp (fun h => hc ▸ h) ?_⟩
      rintro ⟨rfl, rfl⟩
      have : ones2 3 0 = List.replicate 3 2 := by simp [ones2]
      rw [this] at hp
      exact List.perm_replicate.1 hp

/-- **The numerical core.** Three or more parts of positive sizes with sum `A`, a regrafted part of size `b ≥ 1`, and
`b + A ≥ 3k + 3` with `k ≥ 1`: then the coefficient at `z ^ k` is positive. -/
theorem coeff_pos {l : List ℕ} (hpos : ∀ d ∈ l, 1 ≤ d) (hlen : 3 ≤ l.length) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k)
    (h : 3 * k + 3 ≤ b + l.sum) : 0 < (xs b * Phi l).coeff k := by
  obtain ⟨R, e, -, hR⟩ := exists_quotient l.sum l rfl hpos
  obtain ⟨hU, hD⟩ := hR hlen
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e2 : xs b * Phi l = C 2 * (X * ((1 - X) * (xs b * R))) := by
    rw [e, show (C 2 : ℤ[X]) = 2 from rfl]; ring
  rw [e2, coeff_C_mul, coeff_X_mul]
  have hU2 := (hasU_xs b hb).mul hU
  refine mul_pos two_pos ?_
  have hj : 3 * (j : ℤ) - 2 ≤ (b - 2 : ℤ) + (l.sum - 6) := by omega
  rcases hD with hD | rfl
  · refine coeff_pos_of_hasD hU2 ?_ j hj
    rw [mul_comm]; exact (hD.mul (hasU_xs b hb)).cast (by ring)
  · by_cases h2 : b = 2
    · subst h2
      obtain rfl : j = 0 := by simp at h; omega
      exact coeff_zero_pos hU2 (by simp)
    · exact coeff_pos_of_hasD hU2 ((hasD_xs b hb h2).mul hU) j hj

end Parsimony.Regraft
