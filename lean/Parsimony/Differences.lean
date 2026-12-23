module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Data.List.GetD

/-!
# Iterated differences

A polynomial `g` of degree at most `d` is positive at all natural numbers if `g 0 > 0` and its iterated differences
`Δ^i g 0` are nonnegative for `i ≤ d` (`IsPoly.pos`). `newt` computes the list of these differences for functions whose
differences are all nonnegative (`NN`), so that natural numbers suffice.
-/

@[expose] public section

namespace Parsimony

open Polynomial fwdDiff Nat

/-! ## Polynomials -/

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

theorem isPoly_descFactorial (N e : ℕ) : ∀ i, IsPoly i fun s => ((N + e * s).descFactorial i : ℤ)
  | 0 => by simpa using isPoly_const 0 1
  | i + 1 => by
    have := (isPoly_linear e (N - i)).mul (isPoly_descFactorial N e i)
    rw [Nat.add_comm] at this
    convert this using 2 with s
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_or_ge (N + e * s) i with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
    · push_cast [Nat.cast_sub h]; ring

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

/-! ## Functions whose differences are all nonnegative -/

/-- All iterated differences are nonnegative. -/
def NN (g : ℕ → ℤ) : Prop := ∀ q s, 0 ≤ Δ_[1]^[q] g s

theorem NN.diff {g : ℕ → ℤ} (h : NN g) : NN (Δ_[1] g) := fun q s => by
  have := h (q + 1) s
  rwa [Function.iterate_succ_apply] at this

theorem NN.shift {g : ℕ → ℤ} (h : NN g) : NN fun s => g (s + 1) := by
  have key : ∀ q s, Δ_[1]^[q] (fun s => g (s + 1)) s = Δ_[1]^[q] g (s + 1) := by
    intro q
    induction q with
    | zero => intro s; rfl
    | succ q ih => intro s; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff, ih, ih]
  intro q s
  rw [key]
  exact h q (s + 1)

theorem NN.mul {g h : ℕ → ℤ} (hg : NN g) (hh : NN h) : NN fun s => g s * h s := by
  intro q
  induction q generalizing g h with
  | zero => exact fun s => mul_nonneg (hg 0 s) (hh 0 s)
  | succ q ih =>
    intro s
    have h1 : Δ_[1] (fun s => g s * h s) = (fun s => Δ_[1] g s * h (s + 1)) + fun s => g s * Δ_[1] h s := by
      funext s; simp only [fwdDiff, Pi.add_apply]; ring
    rw [Function.iterate_succ_apply, h1, fwdDiff_iter_add]
    exact add_nonneg (ih hg.diff hh.shift s) (ih hg hh.diff s)

theorem nn_const {c : ℤ} (hc : 0 ≤ c) : NN fun _ => c := fun q s => by
  cases q with
  | zero => exact hc
  | succ q =>
    rw [Function.iterate_succ_apply, show Δ_[1] (fun _ : ℕ => c) = fun _ => 0 by funext s; simp [fwdDiff]]
    have : ∀ q s, Δ_[1]^[q] (fun _ : ℕ => (0 : ℤ)) s = 0 := by
      intro q
      induction q with
      | zero => intro s; rfl
      | succ q ih => intro s; rw [Function.iterate_succ_apply', fwdDiff, ih, ih, sub_zero]
    rw [this]

theorem nn_linear {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : NN fun s => a * s + b := fun q s => by
  cases q with
  | zero => simp only [Function.iterate_zero, id]; positivity
  | succ q =>
    rw [Function.iterate_succ_apply, show Δ_[1] (fun s : ℕ => a * s + b) = fun _ => a by
      funext s; simp only [fwdDiff]; push_cast; ring]
    exact nn_const ha q s

theorem nn_ascFactorial (c e : ℕ) : ∀ i, NN fun s => ((c + e * s).ascFactorial i : ℤ)
  | 0 => by simpa using nn_const (c := 1) (by norm_num)
  | i + 1 => by
    convert (nn_linear (a := e) (b := c + i) (by positivity) (by positivity)).mul (nn_ascFactorial c e i) using 2 with s
    rw [Nat.ascFactorial_succ]; push_cast; ring

theorem nn_descFactorial (N e : ℕ) : ∀ i ≤ N + 1, NN fun s => ((N + e * s).descFactorial i : ℤ)
  | 0, _ => by simpa using nn_const (c := 1) (by norm_num)
  | i + 1, hi => by
    convert (nn_linear (a := e) (b := (N : ℤ) - i) (by positivity) (by omega)).mul (nn_descFactorial N e i (by omega)) using 2
      with s
    rw [Nat.descFactorial_succ]; push_cast [show i ≤ N + e * s by omega]; ring

/-! ## The list of iterated differences at 0 -/

/-- The differences of neighbours in `a :: l`. -/
def diffs (a : ℕ) (l : List ℕ) : List ℕ := List.rec (fun _ => []) (fun b _ ih a => Nat.sub b a :: ih b) l a

/-- The iterated differences at the first entry of `a :: l`. -/
def newt : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: newt n (diffs a l)

theorem diffs_spec {g : ℕ → ℤ} (hg : NN g) : ∀ (n s : ℕ) (a : ℕ) (l : List ℕ), l.length = n → (a : ℤ) = g s →
    (∀ i < n, (l.getD i 0 : ℤ) = g (s + 1 + i)) →
    (diffs a l).length = n ∧ ∀ i < n, ((diffs a l).getD i 0 : ℤ) = Δ_[1] g (s + i)
  | 0, s, a, l, hl, _, _ => by
    rw [List.length_eq_zero_iff.1 hl]; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, s, a, b :: l, hl, ha, h => by
    have hb : (b : ℤ) = g (s + 1) := by simpa using h 0 (by omega)
    obtain ⟨h1, h2⟩ := diffs_spec hg n (s + 1) b l (by simpa using hl) hb fun i hi => by
      have := h (i + 1) (by omega)
      rw [List.getD_cons_succ] at this
      rw [this]; congr 1; ring
    have h3 : 0 ≤ g (s + 1) - g s := hg 1 s
    refine ⟨by change (diffs b l).length + 1 = n + 1; rw [h1], fun i hi => ?_⟩
    change (((Nat.sub b a) :: diffs b l).getD i 0 : ℤ) = _
    cases i with
    | zero =>
      rw [List.getD_cons_zero, Nat.sub_eq, Nat.cast_sub (by zify; rw [ha, hb]; linarith), ha, hb]; rfl
    | succ i => rw [List.getD_cons_succ, h2 i (by omega)]; congr 1; ring

theorem newt_spec : ∀ (n : ℕ) {g : ℕ → ℤ} (_ : NN g) (l : List ℕ), l.length = n → (∀ i < n, (l.getD i 0 : ℤ) = g i) →
    (newt n l).length = n ∧ ∀ i < n, ((newt n l).getD i 0 : ℤ) = Δ_[1]^[i] g 0
  | 0, _, _, _, _, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, g, hg, a :: l, hl, h => by
    have ha : (a : ℤ) = g 0 := by simpa using h 0 (by omega)
    obtain ⟨h1, h2⟩ := diffs_spec hg n 0 a l (by simpa using hl) ha fun i hi => by
      have := h (i + 1) (by omega)
      rw [List.getD_cons_succ] at this
      rw [this]; congr 1; ring
    obtain ⟨h3, h4⟩ := newt_spec n hg.diff (diffs a l) h1 fun i hi => by rw [h2 i hi, Nat.zero_add]
    refine ⟨by rw [newt, List.length_cons, h3], fun i hi => ?_⟩
    rw [newt]
    cases i with
    | zero => rw [List.getD_cons_zero, ha]; rfl
    | succ i => rw [List.getD_cons_succ, h4 i (by omega), Function.iterate_succ_apply]

theorem getD_map_range (g : ℕ → ℕ) {n i : ℕ} (hi : i < n) : ((List.range n).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

end Parsimony
