module

public import Parsimony.Lossy
public import Mathlib.Tactic.LinearCombination

/-!
# Tables for flows that shrink by a fixed factor

A `RateTable` holds the numbers of `Lossy.balance` for the classes `i = t - k`, `j = s - k`. Row 0 stands for `i ≤ -low`,
the last row for `i ≥ high`, the last column for `j ≥ high`. Column 0 belongs to `j = -low`; below that the entries go on
linearly, with the slopes `fSlope`, `hSlope`. All numbers are multiplied by `scale`. The table does not depend on `k` or
on the number of leaves.

`RateTable.ok` is a finite check with integers, for the kernel. `RateTable.eps_mul_crossing_le` is what it gives.
Paper proof: `schranke-3-5k/BEWEIS.md`, section 4.
-/

@[expose] public section

namespace Parsimony

/-- A table for `Lossy.balance`. -/
structure RateTable where
  /-- The factor `q = num / den`. -/
  num : ℕ
  den : ℕ
  low : ℕ
  high : ℕ
  scale : ℕ
  eps : ℕ
  /-- `g` for `i = 0`; it is 0 for `i < 0`. -/
  gZero : ℤ
  /-- `g` for `i > 0`. -/
  gPos : ℤ
  /-- No entry is larger. -/
  top : ℕ
  /-- No slope is larger. -/
  steep : ℕ
  f : List (List ℕ)
  h : List (List ℕ)
  fSlope : List ℕ
  hSlope : List ℕ

namespace RateTable

variable (T : RateTable)

/-- The number of the last row and of the last column. -/
def width : ℕ := T.low + T.high

/-- The row or column for a difference. -/
def index (i : ℤ) : ℕ := min (i + T.low).toNat T.width

/-- How far a difference lies below the first column. -/
def under (j : ℤ) : ℤ := max 0 (-T.low - j)

def fAt (i j : ℤ) : ℤ :=
  ((T.f.getD (T.index i) []).getD (T.index j) 0 : ℕ) + T.under j * (T.fSlope.getD (T.index i) 0 : ℕ)

def hAt (i j : ℤ) : ℤ :=
  ((T.h.getD (T.index i) []).getD (T.index j) 0 : ℕ) + T.under j * (T.hSlope.getD (T.index i) 0 : ℕ)

def g (i : ℤ) : ℤ := if i < 0 then 0 else if i = 0 then T.gZero else T.gPos

/-- What a sender along the first tree sends to the class, at most. -/
def fIn (i j : ℤ) : ℤ := max (max (T.fAt (i - 1) (j - 1)) (T.fAt (i - 1) j)) (T.fAt (i - 1) (j + 1))

/-- What a sender along the second tree sends to the class, at most. -/
def hIn (i j : ℤ) : ℤ := max (max (T.hAt (i - 1) (j - 1)) (T.hAt i (j - 1))) (T.hAt (i + 1) (j - 1))

/-- What is left in a class. -/
def rest (i j : ℤ) : ℤ :=
  T.den * (T.fAt i j + T.hAt i j + T.g i - T.g j + (if i = 0 then T.scale * j else 0) -
    if i < 0 ∧ 0 ≤ j then (T.eps : ℤ) else 0) - T.num * (T.fIn i j + T.hIn i j)

/-- The same for the slopes below the first column. -/
def restSlope (i : ℤ) : ℤ :=
  T.den * ((T.fSlope.getD (T.index i) 0 : ℕ) + (T.hSlope.getD (T.index i) 0 : ℕ) - if i = 0 then (T.scale : ℤ) else 0) -
    T.num * ((T.fSlope.getD (T.index (i - 1)) 0 : ℕ) + max (max ((T.hSlope.getD (T.index (i - 1)) 0 : ℕ) : ℤ)
      (T.hSlope.getD (T.index i) 0 : ℕ)) (T.hSlope.getD (T.index (i + 1)) 0 : ℕ))

/-- The finite check. -/
def ok : Bool :=
  decide (0 < T.den) && decide (0 < T.high) && decide (0 < T.scale) && decide (0 < T.eps) &&
  ((List.range (T.width + 3)).all fun a =>
    decide (0 ≤ T.restSlope (a - T.low - 1)) &&
    (List.range (T.width + 3)).all fun b => decide (0 ≤ T.rest (a - T.low - 1) (b - T.low - 1))) &&
  (T.f.all fun r => r.all fun x => decide (x ≤ T.top)) && (T.h.all fun r => r.all fun x => decide (x ≤ T.top)) &&
  (T.fSlope.all fun x => decide (x ≤ T.steep)) && (T.hSlope.all fun x => decide (x ≤ T.steep)) &&
  ((T.f.getD T.width []).all fun x => decide (x = 0)) && decide (T.fSlope.getD T.width 0 = 0) &&
  T.h.all fun r => decide (r.getD T.width 0 = 0)

variable {T}

theorem getD_le {l : List ℕ} {b : ℕ} (h : l.all (fun x => decide (x ≤ b)) = true) (i : ℕ) : l.getD i 0 ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | x
  · simp
  · simpa using List.all_eq_true.1 h x (List.mem_of_getElem? hi)

theorem getD_getD_le {l : List (List ℕ)} {b : ℕ} (h : (l.all fun r => r.all fun x => decide (x ≤ b)) = true) (i j : ℕ) :
    (l.getD i []).getD j 0 ≤ b := by
  refine getD_le ?_ j
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | r
  · simp
  · simpa using List.all_eq_true.1 h r (List.mem_of_getElem? hi)

theorem under_nonneg (j : ℤ) : 0 ≤ T.under j := le_max_left _ _

theorem fAt_nonneg (i j : ℤ) : 0 ≤ T.fAt i j := by have := T.under_nonneg j; unfold fAt; positivity

theorem hAt_nonneg (i j : ℤ) : 0 ≤ T.hAt i j := by have := T.under_nonneg j; unfold hAt; positivity

/-- The rows from `-low - 1` to `high + 1` stand for all rows, the same for columns. -/
theorem index_clamp (i : ℤ) {i' : ℤ} (h : i' = max (-(T.low : ℤ) - 1) (min i (T.high + 1))) :
    T.index i = T.index i' ∧ T.index (i - 1) = T.index (i' - 1) ∧ T.index (i + 1) = T.index (i' + 1) := by
  unfold index width; omega

theorem rest_clamp_row (hH : 0 < T.high) (i j : ℤ) {i' : ℤ} (h : i' = max (-(T.low : ℤ) - 1) (min i (T.high + 1))) :
    T.rest i j = T.rest i' j ∧ T.restSlope i = T.restSlope i' := by
  obtain ⟨h1, h2, h3⟩ := T.index_clamp i h
  have e1 : (i = 0) = (i' = 0) := propext (by omega)
  have e2 : (i < 0) = (i' < 0) := propext (by omega)
  simp only [rest, restSlope, fIn, hIn, fAt, hAt, g, h1, h2, h3, e1, e2, and_self]

theorem rest_clamp_col (hH : 0 < T.high) (i : ℤ) {j : ℤ} (hj : (T.high : ℤ) + 1 ≤ j) :
    T.rest i (T.high + 1) ≤ T.rest i j := by
  obtain ⟨h1, h2, h3⟩ := T.index_clamp j (i' := T.high + 1) (by omega)
  have u : ∀ a : ℤ, (T.high : ℤ) ≤ a → T.under a = 0 := fun a ha => by unfold under; omega
  have e2 : (0 ≤ j) = (0 ≤ (T.high : ℤ) + 1) := propext (by omega)
  have e3 : T.g j = T.g (T.high + 1) := by
    unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : T.rest i j = T.rest i (T.high + 1) + T.den * (if i = 0 then T.scale * (j - (T.high + 1)) else 0) := by
    simp only [rest, fIn, hIn, fAt, hAt, h1, h2, h3, e2, e3, u j (by omega), u (j - 1) (by omega), u (j + 1) (by omega),
      u (T.high + 1) (by omega), u (T.high + 1 - 1) (by omega), u (T.high + 1 + 1) (by omega)]
    split_ifs <;> ring
  rw [key]
  have : 0 ≤ T.den * (if i = 0 then T.scale * (j - (T.high + 1)) else 0) := by
    split_ifs
    · have : 0 ≤ j - (T.high + 1) := by omega
      positivity
    · simp
  omega

theorem rest_tail (i : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    T.rest i (-T.low - 1) + m * T.restSlope i ≤ T.rest i (-T.low - 1 - m) := by
  have x0 : ∀ a : ℤ, a ≤ -T.low → T.index a = 0 := fun a ha => by unfold index; omega
  have u : ∀ a : ℤ, a ≤ -T.low → T.under a = -T.low - a := fun a ha => by unfold under; omega
  have e1 : ¬ (0 ≤ -(T.low : ℤ) - 1) := by omega
  have e2 : ¬ (0 ≤ -(T.low : ℤ) - 1 - m) := by omega
  have g1 : T.g (-T.low - 1) = 0 := by unfold g; rw [ite_eq_left (by omega)]
  have g2 : T.g (-T.low - 1 - m) = 0 := by unfold g; rw [ite_eq_left (by omega)]
  have hf : ∀ i a, a ≤ -(T.low : ℤ) → T.fAt i (a - m) = T.fAt i a + m * (T.fSlope.getD (T.index i) 0 : ℕ) := fun i a ha => by
    rw [fAt, fAt, x0 _ ha, x0 (a - m) (by omega), u _ ha, u (a - m) (by omega)]; ring
  have hh : ∀ i a, a ≤ -(T.low : ℤ) → T.hAt i (a - m) = T.hAt i a + m * (T.hSlope.getD (T.index i) 0 : ℕ) := fun i a ha => by
    rw [hAt, hAt, x0 _ ha, x0 (a - m) (by omega), u _ ha, u (a - m) (by omega)]; ring
  have k1 : T.fIn i (-T.low - 1 - m) = T.fIn i (-T.low - 1) + m * (T.fSlope.getD (T.index (i - 1)) 0 : ℕ) := by
    rw [fIn, fIn, show -(T.low : ℤ) - 1 - m - 1 = -T.low - 1 - 1 - m by ring,
      show -(T.low : ℤ) - 1 - m + 1 = -T.low - 1 + 1 - m by ring, hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega),
      max_add_add_right, max_add_add_right]
  have k2 : T.hIn i (-T.low - 1 - m) ≤ T.hIn i (-T.low - 1) + m * max (max ((T.hSlope.getD (T.index (i - 1)) 0 : ℕ) : ℤ)
      (T.hSlope.getD (T.index i) 0 : ℕ)) (T.hSlope.getD (T.index (i + 1)) 0 : ℕ) := by
    rw [hIn, hIn, show -(T.low : ℤ) - 1 - m - 1 = -T.low - 1 - 1 - m by ring, hh _ _ (by omega), hh _ _ (by omega),
      hh _ _ (by omega)]
    refine max_le (max_le ?_ ?_) ?_
    · exact add_le_add ((le_max_left _ _).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hm)
    · exact add_le_add ((le_max_right _ _).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hm)
    · exact add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hm)
  have k3 := mul_le_mul_of_nonneg_left k2 (Int.natCast_nonneg T.num)
  rw [rest, rest, restSlope, k1, hf _ _ (by omega), hh _ _ (by omega), g1, g2]
  simp only [e1, e2, and_false, ite_false]
  split_ifs
  · linear_combination k3
  · linear_combination k3

/-- **The finite check is enough** for all classes. -/
theorem rest_nonneg (hH : 0 < T.high) (hslope : ∀ a < T.width + 3, 0 ≤ T.restSlope (a - T.low - 1))
    (hrest : ∀ a < T.width + 3, ∀ b < T.width + 3, 0 ≤ T.rest (a - T.low - 1) (b - T.low - 1)) (i j : ℤ) :
    0 ≤ T.rest i j := by
  obtain ⟨i', hi'⟩ : ∃ i', i' = max (-(T.low : ℤ) - 1) (min i (T.high + 1)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i' + T.low + 1 by omega)
  have ha' : a < T.width + 3 := by unfold width; omega
  rw [(rest_clamp_row hH i j hi').1]
  have hrow := hrest a ha'
  have hs := hslope a ha'
  rw [show (a : ℤ) - T.low - 1 = i' by omega] at hrow hs
  rcases lt_or_ge j (-(T.low : ℤ) - 1) with h | h
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(T.low : ℤ) - 1 - j by omega)
    have h1 := T.rest_tail i' (Int.natCast_nonneg m)
    have h2 := hrow 0 (by omega)
    rw [show ((0 : ℕ) : ℤ) - T.low - 1 = -T.low - 1 by omega] at h2
    rw [show -(T.low : ℤ) - 1 - m = j by omega] at h1
    have := mul_nonneg (Int.natCast_nonneg m) hs
    omega
  rcases lt_or_ge j (T.high + 1) with h' | h'
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + T.low + 1 by omega)
    have := hrow b (by unfold width; omega)
    rwa [show (b : ℤ) - T.low - 1 = j by omega] at this
  · have := hrow (T.width + 2) (by omega)
    rw [show ((T.width + 2 : ℕ) : ℤ) - T.low - 1 = T.high + 1 by unfold width; push_cast; ring] at this
    exact this.trans (rest_clamp_col hH i' h')

theorem fAt_le (h1 : (T.f.all fun r => r.all fun x => decide (x ≤ T.top)) = true)
    (h2 : (T.fSlope.all fun x => decide (x ≤ T.steep)) = true) (i : ℤ) {j : ℤ} {k : ℕ} (hj : -(k : ℤ) ≤ j) :
    T.fAt i j ≤ T.top + k * T.steep := by
  have a1 : ((T.f.getD (T.index i) []).getD (T.index j) 0 : ℤ) ≤ T.top := by exact_mod_cast getD_getD_le h1 _ _
  have a2 : (T.fSlope.getD (T.index i) 0 : ℤ) ≤ T.steep := by exact_mod_cast getD_le h2 _
  have a3 : T.under j ≤ k := by unfold under; omega
  exact add_le_add a1 (mul_le_mul a3 a2 (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem hAt_le (h1 : (T.h.all fun r => r.all fun x => decide (x ≤ T.top)) = true)
    (h2 : (T.hSlope.all fun x => decide (x ≤ T.steep)) = true) (i : ℤ) {j : ℤ} {k : ℕ} (hj : -(k : ℤ) ≤ j) :
    T.hAt i j ≤ T.top + k * T.steep := by
  have a1 : ((T.h.getD (T.index i) []).getD (T.index j) 0 : ℤ) ≤ T.top := by exact_mod_cast getD_getD_le h1 _ _
  have a2 : (T.hSlope.getD (T.index i) 0 : ℤ) ≤ T.steep := by exact_mod_cast getD_le h2 _
  have a3 : T.under j ≤ k := by unfold under; omega
  exact add_le_add a1 (mul_le_mul a3 a2 (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem fAt_eq_zero (h1 : ((T.f.getD T.width []).all fun x => decide (x = 0)) = true)
    (h2 : T.fSlope.getD T.width 0 = 0) {i : ℤ} (hi : (T.high : ℤ) ≤ i) (j : ℤ) : T.fAt i j = 0 := by
  have e : T.index i = T.width := by unfold index width; omega
  have : (T.f.getD T.width []).getD (T.index j) 0 ≤ 0 := getD_le (by simpa using h1) _
  rw [fAt, e, h2, Nat.le_zero.1 this]; simp

theorem hAt_eq_zero (h : (T.h.all fun r => decide (r.getD T.width 0 = 0)) = true) (i : ℤ) {j : ℤ}
    (hj : (T.high : ℤ) ≤ j) : T.hAt i j = 0 := by
  have e : T.index j = T.width := by unfold index width; omega
  have e' : T.under j = 0 := by unfold under; omega
  have : (T.h.getD (T.index i) []).getD T.width 0 = 0 := by
    rw [List.getD_eq_getElem?_getD (l := T.h)]
    rcases hi : T.h[T.index i]? with _ | r
    · simp
    · simpa using List.all_eq_true.1 h r (List.mem_of_getElem? hi)
  rw [hAt, e, e', this]; simp

open Finset in
/-- **What a table gives.** -/
theorem eps_mul_crossing_le (hT : T.ok = true) {Ω ι : Type*} [Fintype Ω] {flip : ι → Ω → Ω} {t s : Ω → ℕ} {Λ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (ht : Lossy flip t (T.num / T.den) (k + T.high) Λ)
    (hs : Lossy flip s (T.num / T.den) (k + T.high) Λ)
    (ht1 : ∀ i x, t (flip i x) ≤ t x + 1 ∧ t x ≤ t (flip i x) + 1)
    (hs1 : ∀ i x, s (flip i x) ≤ s x + 1 ∧ s x ≤ s (flip i x) + 1) (hcard : ∀ m, #{x | t x = m} = #{x | s x = m}) :
    (T.eps : ℝ) * crossing t s (k - 1) ≤
      T.scale * ∑ x with t x = k, ((s x : ℝ) - k) + 2 * (T.top + k * T.steep) * Λ := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, hH⟩, -⟩, -⟩, hall⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hT
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hden' : (0 : ℝ) < T.den := by exact_mod_cast hden
  refine ht.balance hs ht1 hs1 hcard hk (f := fun i j => (T.fAt i j : ℝ)) (h := fun i j => (T.hAt i j : ℝ))
    (F := fun i j => (T.fIn i j : ℝ)) (H := fun i j => (T.hIn i j : ℝ)) (g := fun i => (T.g i : ℝ))
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i j => by exact_mod_cast T.fAt_nonneg i j
  · exact fun i j => by exact_mod_cast T.hAt_nonneg i j
  · exact fun i j => by exact_mod_cast (T.fAt_nonneg _ _).trans (le_max_right _ _)
  · exact fun i j => by exact_mod_cast (T.hAt_nonneg _ _).trans (le_max_right _ _)
  · exact fun i j hj => by exact_mod_cast T.fAt_le h1 h3 i hj
  · exact fun i j hj => by exact_mod_cast T.hAt_le h2 h4 i hj
  · exact fun i j hi => by exact_mod_cast T.fAt_eq_zero h5 h6 (by push_cast at hi; omega) j
  · exact fun i j hj => by exact_mod_cast T.hAt_eq_zero h7 i (by push_cast at hj; omega)
  · intro i j e he he'
    obtain rfl | rfl | rfl : e = -1 ∨ e = 0 ∨ e = 1 := by omega
    · exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    · exact_mod_cast (by rw [add_zero]; exact (le_max_right _ _).trans (le_max_left _ _) :
        T.fAt (i - 1) (j + 0) ≤ T.fIn i j)
    · exact_mod_cast le_max_right _ _
  · intro i j e he he'
    obtain rfl | rfl | rfl : e = -1 ∨ e = 0 ∨ e = 1 := by omega
    · exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    · exact_mod_cast (by rw [add_zero]; exact (le_max_right _ _).trans (le_max_left _ _) :
        T.hAt (i + 0) (j - 1) ≤ T.hIn i j)
    · exact_mod_cast le_max_right _ _
  · intro i j
    have h := T.rest_nonneg hH (fun a ha => (hall a ha).1) (fun a ha => (hall a ha).2) i j
    rw [rest] at h
    have h' : (T.num : ℝ) * (T.fIn i j + T.hIn i j) ≤ T.den * (T.fAt i j + T.hAt i j + T.g i - T.g j +
        (if i = 0 then T.scale * j else 0) - if i < 0 ∧ 0 ≤ j then (T.eps : ℝ) else 0) := by
      have : (T.num : ℤ) * (T.fIn i j + T.hIn i j) ≤ T.den * (T.fAt i j + T.hAt i j + T.g i - T.g j +
        (if i = 0 then T.scale * j else 0) - if i < 0 ∧ 0 ≤ j then (T.eps : ℤ) else 0) := by omega
      exact_mod_cast this
    have h'' : (T.num : ℝ) / T.den * T.fIn i j + T.num / T.den * T.hIn i j ≤ T.fAt i j + T.hAt i j + T.g i - T.g j +
        (if i = 0 then T.scale * j else 0) - if i < 0 ∧ 0 ≤ j then (T.eps : ℝ) else 0 := by
      rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hden', mul_comm _ (T.den : ℝ)]
      exact h'
    split_ifs at h'' ⊢ <;> push_cast at h'' ⊢ <;> linarith

end RateTable

end Parsimony
