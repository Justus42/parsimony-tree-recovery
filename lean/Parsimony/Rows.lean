module

public import Parsimony.OneSize
public import Mathlib.Data.List.GetD

/-!
# The conditions of the case of one size, as rows of natural numbers

`claim_one` has finitely many conditions, each linear in the coefficients of `f0` and `f1`. Here the weights are written
as lists of natural numbers which the kernel can compute (`colY`, `colX`), one list for each coefficient, one entry for
each condition. `claim_one_of_rows` is `claim_one` in this form.
-/

@[expose] public section

namespace Parsimony

open Polynomial Finset
open scoped fwdDiff Nat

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

theorem nn_descFactorial (N : ℕ) : ∀ i ≤ N + 1, NN fun s => ((N + s).descFactorial i : ℤ)
  | 0, _ => by simpa using nn_const (c := 1) (by norm_num)
  | i + 1, hi => by
    convert (nn_linear (a := 1) (b := (N : ℤ) - i) (by norm_num) (by omega)).mul (nn_descFactorial N i (by omega)) using 2
      with s
    rw [Nat.descFactorial_succ]; push_cast [show i ≤ N + s by omega]; ring

theorem nn_wx {N I i : ℕ} (hi : i < I) (hI : I ≤ N) : NN fun s => (wx N I i s : ℤ) := by
  have := (((nn_const (c := 2 ^ (I - i)) (by positivity)).mul (nn_ascFactorial (N + 3) 2 i)).mul
    (nn_descFactorial N i (by omega))).mul (nn_ascFactorial (3 + 2 * i) 1 (2 * (I - i) + 1))
  convert this using 2 with s
  rw [wx, show s + 3 + 2 * i = 3 + 2 * i + 1 * s by ring]; push_cast; ring

theorem nn_wy {N I i : ℕ} (hi : i < I) (hI : I ≤ N) : NN fun s => (wy N I i s : ℤ) := by
  have := (((nn_const (c := 2 ^ (I - i)) (by positivity)).mul (nn_ascFactorial (N + 3) 2 i)).mul
    (nn_descFactorial N (i + 1) (by omega))).mul (nn_ascFactorial (4 + 2 * i) 1 (2 * (I - i)))
  convert this using 2 with s
  rw [wy, show s + 4 + 2 * i = 4 + 2 * i + 1 * s by ring]; push_cast; ring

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

/-! ## The rows -/

/-- The coefficient `j` of `polyY t`. -/
def cY : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, _ => 0
  | _ + 2, 0 => 0
  | t + 2, j + 1 => 2 ^ (j + 1) * (t - j).choose j

/-- The coefficient `j` of `polyX t`. -/
def cX : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, j => 2 ^ j * (t - j).choose j

theorem coeff_polyY_eq : ∀ t j, (polyY t).coeff j = cY t j
  | 0, 0 => by simp [polyY, cY]
  | 0, j + 1 => by simp [polyY, cY, coeff_one]
  | 1, j => by simp [polyY, cY]
  | t + 2, 0 => by rw [coeff_polyY_zero (t + 1)]; rfl
  | t + 2, j + 1 => by rw [coeff_polyY, cY]; push_cast; rfl

theorem coeff_polyX_eq : ∀ t j, (polyX t).coeff j = cX t j
  | 0, j => by simp [polyX, cX]
  | t + 1, j => by rw [coeff_polyX, cX]; push_cast; rfl

/-- The pairs `(t, k)` with `t = 0`, `t = 1` or `k < N`, for which the coefficient `k` at size `t` has to be tested. -/
def smallRows (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N / 3)).map (fun k => (0, k)) ++ (List.range ((N + 1) / 3)).map (fun k => (1, k)) ++
    (List.range (N - (N + 1) / 3)).map fun e => (3 * (e + (N + 1) / 3) + 3 - N, e + (N + 1) / 3)

/-- Weights of the coefficient `i` of `f0`. -/
def colY (N I i : ℕ) : List ℕ :=
  (smallRows N).map (fun p => if i ≤ p.2 then cY p.1 (p.2 - i) else 0) ++
    newt (2 * I + 2) ((List.range (2 * I + 2)).map (wy N I i))

/-- Weights of the coefficient `i` of `f1`. -/
def colX (N I i : ℕ) : List ℕ :=
  (smallRows N).map (fun p => if i ≤ p.2 then cX p.1 (p.2 - i) else 0) ++
    newt (2 * I + 2) ((List.range (2 * I + 2)).map (wx N I i))

/-- 1 where the condition is strict. -/
def strict (N I : ℕ) : List ℕ :=
  (smallRows N).map (fun p => if p.2 = 0 then 0 else 1) ++ 1 :: List.replicate (2 * I + 1) 0

/-- The number of rows. -/
def numRows (N I : ℕ) : ℕ := (smallRows N).length + (2 * I + 2)

theorem getD_map_range (g : ℕ → ℕ) {n i : ℕ} (hi : i < n) : ((List.range n).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

theorem newt_wy {N I i : ℕ} (hi : i < I) (hI : I ≤ N) :
    (newt (2 * I + 2) ((List.range (2 * I + 2)).map (wy N I i))).length = 2 * I + 2 ∧
      ∀ q < 2 * I + 2, ((newt (2 * I + 2) ((List.range (2 * I + 2)).map (wy N I i))).getD q 0 : ℤ) =
        Δ_[1]^[q] (fun s => (wy N I i s : ℤ)) 0 := newt_spec (2 * I + 2) (nn_wy hi hI)
  ((List.range (2 * I + 2)).map (wy N I i)) (by simp) fun s hs => by rw [getD_map_range _ hs]

theorem newt_wx {N I i : ℕ} (hi : i < I) (hI : I ≤ N) :
    (newt (2 * I + 2) ((List.range (2 * I + 2)).map (wx N I i))).length = 2 * I + 2 ∧
      ∀ q < 2 * I + 2, ((newt (2 * I + 2) ((List.range (2 * I + 2)).map (wx N I i))).getD q 0 : ℤ) =
        Δ_[1]^[q] (fun s => (wx N I i s : ℤ)) 0 := newt_spec (2 * I + 2) (nn_wx hi hI)
  ((List.range (2 * I + 2)).map (wx N I i)) (by simp) fun s hs => by rw [getD_map_range _ hs]

theorem length_colY {N I i : ℕ} (hi : i < I) (hI : I ≤ N) : (colY N I i).length = numRows N I := by
  rw [colY, List.length_append, List.length_map, (newt_wy hi hI).1, numRows]

theorem length_colX {N I i : ℕ} (hi : i < I) (hI : I ≤ N) : (colX N I i).length = numRows N I := by
  rw [colX, List.length_append, List.length_map, (newt_wx hi hI).1, numRows]

theorem length_strict (N I : ℕ) : (strict N I).length = numRows N I := by
  simp only [strict, List.length_append, List.length_map, List.length_cons, List.length_replicate, numRows]

/-- The value of row `q`. -/
def rowVal (N I : ℕ) (f0 f1 : ℕ → ℤ) (q : ℕ) : ℤ :=
  ∑ i ∈ range I, (f0 i * (colY N I i).getD q 0 + f1 i * (colX N I i).getD q 0)

theorem fwdDiff_iter_bnd (N I : ℕ) (f0 f1 : ℕ → ℤ) (q s : ℕ) : Δ_[1]^[q] (bnd N I f0 f1) s =
    ∑ i ∈ range I, (f0 i * Δ_[1]^[q] (fun s => (wy N I i s : ℤ)) s + f1 i * Δ_[1]^[q] (fun s => (wx N I i s : ℤ)) s) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem claim_one_of_rows (f0 f1 : ℤ[X]) {I N : ℕ} (hN : 2 ≤ N) (hI : I ≤ N) (hI0 : f0.natDegree < I)
    (hI1 : f1.natDegree < I)
    (h : ∀ q < numRows N I, 0 ≤ rowVal N I f0.coeff f1.coeff q - (strict N I).getD q 0) : Claim 1 (f0, f1) N := by
  have c0 : ∀ i, I ≤ i → f0.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have c1 : ∀ i, I ≤ i → f1.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have small : ∀ t k, (t, k) ∈ smallRows N → Pos (seq (X : ℤ[X]) f0 f1 t) k := by
    intro t k hk
    obtain ⟨q, hq, hq'⟩ := List.getElem_of_mem hk
    have h1 := h q (by rw [numRows]; omega)
    have h2 : rowVal N I f0.coeff f1.coeff q = (seq (X : ℤ[X]) f0 f1 t).coeff k := by
      rw [coeff_seq f0 f1 c0 c1, rowVal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [colY, colX, List.getD_append _ _ _ _ (by simpa using hq), List.getD_append _ _ _ _ (by simpa using hq),
        List.getD_eq_getElem _ _ (by simpa using hq), List.getD_eq_getElem _ _ (by simpa using hq),
        List.getElem_map, List.getElem_map, hq', coeff_polyY_eq, coeff_polyX_eq]
      split_ifs <;> simp
    rw [h2, strict, List.getD_append _ _ _ _ (by simpa using hq), List.getD_eq_getElem _ _ (by simpa using hq),
      List.getElem_map, hq'] at h1
    unfold Pos
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true] at h1
      exact ⟨by simpa using h1, fun h => absurd h (by omega)⟩
    · simp only [ite_eq_right hk0] at h1
      push_cast at h1
      exact ⟨by linarith, fun _ => by linarith⟩
  have big : ∀ q < 2 * I + 2, 0 ≤ Δ_[1]^[q] (bnd N I f0.coeff f1.coeff) 0 - (if q = 0 then 1 else 0) := by
    intro q hq
    have h1 := h ((smallRows N).length + q) (by rw [numRows]; omega)
    have h2 : rowVal N I f0.coeff f1.coeff ((smallRows N).length + q) = Δ_[1]^[q] (bnd N I f0.coeff f1.coeff) 0 := by
      rw [fwdDiff_iter_bnd, rowVal]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [colY, colX, List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp),
        List.length_map, List.length_map, Nat.add_sub_cancel_left, (newt_wy hi hI).2 q hq, (newt_wx hi hI).2 q hq]
    rw [h2, strict, List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left] at h1
    cases q with
    | zero => simpa using h1
    | succ q =>
      rw [List.getD_cons_succ] at h1
      have : (List.replicate (2 * I + 1) 0).getD q 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
      rw [this] at h1
      simpa using h1
  refine claim_one f0 f1 c0 c1 (fun k hk => ?_) (fun k hk => ?_) (fun k hk hk' => ?_) ?_ fun i hi => ?_
  · exact small 0 k (by simp only [smallRows, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inl ⟨k, by omega, rfl⟩))
  · exact small 1 k (by simp only [smallRows, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inr ⟨k, by omega, rfl⟩))
  · refine (small (3 * k + 3 - N) k ?_).2 (by omega)
    simp only [smallRows, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨k - (N + 1) / 3, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩
  · have := big 0 (by omega)
    simp only [Function.iterate_zero, id, ite_true] at this
    linarith
  · have := big i (by omega)
    split_ifs at this <;> linarith

end Parsimony
