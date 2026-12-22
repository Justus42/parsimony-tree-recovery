module

public import Parsimony.Gadget
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Cast

/-!
# How many characters have score `v`

`card_alignment` gives the number `|A_v(T)|` for a tree with `n` leaves. The rest of the file is about these numbers:
quotients of neighbours decrease (`Layers.mul_le_mul`), they are bounded (`Layers.succ_mul_le`), and they are larger than
1 by a fixed amount as long as `n ≥ (3 + σ) v` (`Layers.growth`).

The number is due to Carter et al. (1990) and Steel (1993).
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset Polynomial

section Coeff

/-- `ω ^ m`, where `ω ^ 2 = 2 z + ω`. -/
theorem pow_succ_re_im {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    ((⟨0, 1⟩ : QuadraticAlgebra R (2 * z) 1) ^ (m + 1)).re = 2 * z * ((⟨0, 1⟩ : QuadraticAlgebra R (2 * z) 1) ^ m).im ∧
    ((⟨0, 1⟩ : QuadraticAlgebra R (2 * z) 1) ^ (m + 1)).im =
      ((⟨0, 1⟩ : QuadraticAlgebra R (2 * z) 1) ^ m).re + ((⟨0, 1⟩ : QuadraticAlgebra R (2 * z) 1) ^ m).im := by
  rw [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  constructor <;> simp

/-- The `ω`-part of `ω ^ (m + 1)`. -/
noncomputable def imPart (m : ℕ) : ℤ[X] :=
  ((⟨0, 1⟩ : QuadraticAlgebra ℤ[X] (2 * Polynomial.X) 1) ^ (m + 1)).im

theorem imPart_succ_succ (m : ℕ) : imPart (m + 2) = imPart (m + 1) + 2 * Polynomial.X * imPart m := by
  rw [imPart, (pow_succ_re_im _ _).2, (pow_succ_re_im _ _).1, add_comm]; rfl

theorem coeff_imPart (m : ℕ) : ∀ j, (imPart m).coeff j = 2 ^ j * ((m - j).choose j : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro j
    have : imPart 0 = 1 := by simp [imPart]
    rw [this, coeff_one]
    rcases j with _ | j <;> simp
  | one =>
    intro j
    have : imPart 1 = 1 := by rw [imPart, (pow_succ_re_im _ _).2]; simp
    rw [this, coeff_one]
    rcases j with _ | _ | j <;> simp
  | more m ih1 ih2 =>
    intro j
    rw [imPart_succ_succ, coeff_add, ih2, mul_assoc, show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul]
    rcases j with _ | j
    · simp
    · rw [coeff_X_mul, ih1]
      rcases Nat.lt_or_ge m j with h | h
      · rw [show m + 1 - (j + 1) = 0 by omega, show m - j = 0 by omega, show m + 2 - (j + 1) = 0 by omega]
        have : j ≠ 0 := by omega
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
      · rw [show m + 1 - (j + 1) = m - j by omega, show m + 2 - (j + 1) = (m - j) + 1 by omega, Nat.choose_succ_succ]
        push_cast; ring

variable {X : Type*} [Fintype X]

/-- The number of characters with score `v`. -/
theorem card_alignment (T : PhyloTree X) {m : ℕ} (hX : Fintype.card X = m + 2) (v : ℕ) :
    (T.alignment v).card = 2 ^ v * ((m + 1 - v).choose v + (m + 2 - v).choose v) := by
  classical
  have h := T.coeff_weightedSum v
  rw [weightedSum_eq _ m T hX, prod_const, card_univ, hX] at h
  have h1 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ[X] (2 * Polynomial.X) 1) ^ (m + 2)).re +
      2 * ((⟨0, 1⟩ : QuadraticAlgebra ℤ[X] (2 * Polynomial.X) 1) ^ (m + 2)).im = imPart (m + 1) + imPart (m + 2) := by
    have := (pow_succ_re_im (Polynomial.X : ℤ[X]) (m + 2)).2
    rw [imPart, imPart, this]; ring
  rw [h1, coeff_add, coeff_imPart, coeff_imPart] at h
  have : ((T.alignment v).card : ℤ) = (2 ^ v * ((m + 1 - v).choose v + (m + 2 - v).choose v) : ℕ) := by
    rw [← h]; push_cast; ring
  exact_mod_cast this

end Coeff

end Parsimony.PhyloTree

namespace Parsimony

/-- The numbers `|A_v(T)|` for trees with `n` leaves. -/
def layer (n v : ℕ) : ℕ := 2 ^ v * ((n - 1 - v).choose v + (n - v).choose v)

theorem PhyloTree.card_alignment_eq_layer {X : Type*} [Fintype X] (T : PhyloTree X) (hX : 2 ≤ Fintype.card X) (v : ℕ) :
    (T.alignment v).card = layer (Fintype.card X) v := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hX
  rw [T.card_alignment hm, layer, hm]; rfl

theorem layer_eq_zero {n v : ℕ} (hn : 1 ≤ n) (h : n < 2 * v) : layer n v = 0 := by
  rw [layer, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), add_zero,
    mul_zero]

theorem layer_pos {n v : ℕ} (h : 2 * v ≤ n) : 0 < layer n v :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.choose_pos (by omega)))

/-- The number with `w = n - 2v`, without a sum. -/
theorem add_mul_layer (v w : ℕ) (h : 0 < v + w) :
    (v + w) * layer (2 * v + w) v = 2 ^ v * ((v + 2 * w) * (v + w).choose v) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' h
  rw [layer, show 2 * v + w - 1 - v = N by omega, show 2 * v + w - v = N + 1 by omega, hN]
  have h1 := Nat.choose_mul_succ_eq N v
  have h2 : N + 1 - v = w := by omega
  rw [h2] at h1
  calc (N + 1) * (2 ^ v * (N.choose v + (N + 1).choose v)) =
        2 ^ v * (N.choose v * (N + 1) + (N + 1) * (N + 1).choose v) := by ring
    _ = 2 ^ v * (((N + 1) + w) * (N + 1).choose v) := by rw [h1]; ring
    _ = _ := by rw [show N + 1 + w = v + 2 * w by omega]

/-- The quotient of neighbours, as an equation without division. -/
theorem layer_succ_mul (v w : ℕ) :
    layer (2 * v + (w + 2)) (v + 1) * ((v + 1) * (v + w + 1) * (v + 2 * w + 4)) =
      2 * ((v + 2 * w + 1) * (w + 2) * (w + 1)) * layer (2 * v + (w + 2)) v := by
  have h1 := add_mul_layer v (w + 2) (by omega)
  have h2 := add_mul_layer (v + 1) w (by omega)
  rw [show 2 * (v + 1) + w = 2 * v + (w + 2) by ring] at h2
  -- the quotient of the binomial coefficients
  have h3 : (v + 1 + w).choose (v + 1) * ((v + w + 2) * (v + 1)) =
      (v + (w + 2)).choose v * ((w + 2) * (w + 1)) := by
    have e1 := Nat.choose_succ_right_eq (v + 1 + w) v
    have e2 := Nat.choose_mul_succ_eq (v + 1 + w) v
    rw [show v + 1 + w - v = w + 1 by omega] at e1
    rw [show v + 1 + w + 1 - v = w + 2 by omega] at e2
    rw [show v + (w + 2) = v + 1 + w + 1 by ring]
    calc _ = ((v + 1 + w).choose (v + 1) * (v + 1)) * (v + w + 2) := by ring
      _ = ((v + 1 + w).choose v * (v + 1 + w + 1)) * (w + 1) := by rw [e1]; ring
      _ = _ := by rw [e2]; ring
  have h4 : 0 < (v + w + 2) := by omega
  apply Nat.eq_of_mul_eq_mul_left h4
  calc _ = ((v + 1 + w) * layer (2 * v + (w + 2)) (v + 1)) * ((v + w + 2) * (v + 1)) * (v + 2 * w + 4) := by ring
    _ = 2 ^ (v + 1) * (v + 1 + 2 * w) * ((v + 1 + w).choose (v + 1) * ((v + w + 2) * (v + 1))) * (v + 2 * w + 4) := by
        rw [h2]; ring
    _ = 2 * ((v + 2 * w + 1) * (w + 2) * (w + 1)) * (2 ^ v * ((v + 2 * (w + 2)) * (v + (w + 2)).choose v)) := by
        rw [h3]; ring
    _ = _ := by rw [← h1]; ring

/-- `(v + 1) |A_(v+1)| ≤ 2 n |A_v|`. -/
theorem succ_mul_layer_le {n : ℕ} (hn : 1 ≤ n) (v : ℕ) : (v + 1) * layer n (v + 1) ≤ 2 * n * layer n v := by
  rcases Nat.lt_or_ge n (2 * (v + 1)) with h | h
  · rw [layer_eq_zero hn h]; simp
  obtain ⟨w, rfl⟩ : ∃ w, n = 2 * v + (w + 2) := ⟨n - 2 * v - 2, by omega⟩
  have h1 := layer_succ_mul v w
  have h4 : 0 < (v + w + 1) * (v + 2 * w + 4) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h4
  calc _ = layer (2 * v + (w + 2)) (v + 1) * ((v + 1) * (v + w + 1) * (v + 2 * w + 4)) := by ring
    _ = 2 * ((v + 2 * w + 1) * (w + 2) * (w + 1)) * layer (2 * v + (w + 2)) v := h1
    _ ≤ 2 * ((v + 2 * w + 4) * (2 * v + (w + 2)) * (v + w + 1)) * layer (2 * v + (w + 2)) v := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = _ := by ring

/-- The quotient `|A_(v+1)| / |A_v|`. -/
noncomputable def quot (n v : ℕ) : ℝ := layer n (v + 1) / layer n v

theorem quot_eq (v w : ℕ) : quot (2 * v + (w + 2)) v =
    2 * (((v + 2 * w + 1 : ℝ) / (v + 2 * w + 4)) * ((w + 2) / (v + 1)) * ((w + 1) / (v + w + 1))) := by
  have h1 : (layer (2 * v + (w + 2)) (v + 1) : ℝ) * ((v + 1) * (v + w + 1) * (v + 2 * w + 4)) =
      2 * ((v + 2 * w + 1) * (w + 2) * (w + 1)) * layer (2 * v + (w + 2)) v := by exact_mod_cast layer_succ_mul v w
  have h2 : (0 : ℝ) < layer (2 * v + (w + 2)) v := by exact_mod_cast layer_pos (by omega)
  rw [quot, div_eq_iff h2.ne']
  field_simp
  linear_combination h1

theorem quot_nonneg (n v : ℕ) : 0 ≤ quot n v := by unfold quot; positivity

theorem quot_succ_le {n : ℕ} (hn : 1 ≤ n) (v : ℕ) : quot n (v + 1) ≤ quot n v := by
  rcases Nat.lt_or_ge n (2 * (v + 2)) with h | h
  · rw [quot, layer_eq_zero hn (by omega)]; simpa using quot_nonneg n v
  obtain ⟨w, rfl⟩ : ∃ w, n = 2 * v + (w + 2 + 2) := ⟨n - 2 * v - 4, by omega⟩
  rw [quot_eq, show 2 * v + (w + 2 + 2) = 2 * (v + 1) + (w + 2) by ring, quot_eq]
  push_cast
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg hv hw]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg hv hw]

theorem quot_antitone {n : ℕ} (hn : 1 ≤ n) : Antitone (quot n) := antitone_nat_of_succ_le (quot_succ_le hn)

theorem layer_succ_eq {n v : ℕ} (h : 2 * v ≤ n) : (layer n (v + 1) : ℝ) = quot n v * layer n v := by
  have : (0 : ℝ) < layer n v := by exact_mod_cast layer_pos h
  rw [quot, div_mul_cancel₀ _ this.ne']

/-- **Growth.** If `n ≥ (3 + σ) m` and `m` is large, the numbers grow by a factor `1 + σ / 2` up to `m`. -/
theorem growth {σ : ℝ} (hσ : 0 < σ) {n m v : ℕ} (hm : 4 * (1 + σ) ≤ σ * m) (hn : (3 + σ) * m ≤ n) (hv : v ≤ m) :
    (1 + σ / 2) * layer n v ≤ layer n (v + 1) := by
  have hm0 : (0 : ℝ) < m := by
    by_contra hcon
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [this] at hm; linarith
  have hmσ := mul_pos hσ hm0
  have hn' : 3 * m + 4 ≤ n := by
    have : (3 * m + 4 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rw [layer_succ_eq (by omega)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (quot_antitone (by omega) hv)) (Nat.cast_nonneg _)
  obtain ⟨w, rfl⟩ : ∃ w, n = 2 * m + (w + 2) := ⟨n - 2 * m - 2, by omega⟩
  rw [quot_eq]
  push_cast at hn
  set M : ℝ := (m : ℝ)
  have hw : (1 + σ) * M ≤ w + 2 := by linarith
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have f1 : 1 - 1 / M ≤ (M + 2 * w + 1) / (M + 2 * w + 4) := by
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add,
      ← sub_le_iff_le_add', le_div_iff₀ hm0]
    nlinarith
  have f2 : (1 + σ) * (1 - 1 / M) ≤ (w + 2) / (M + 1) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hw
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1 - 1 / M) * (M + 1) = M - 1 / M := by field_simp; ring
    rw [this]
    have : 0 < 1 / M := by positivity
    linarith
  have f3 : 1 / 2 ≤ (w + 1) / (M + w + 1) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hM1 : 1 / M ≤ σ / (4 * (1 + σ)) := by
    rw [div_le_div_iff₀ hm0 (by positivity)]; linarith
  have hM2 : σ / (4 * (1 + σ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx : 0 ≤ 1 - 1 / M := by linarith
  have f4 : (1 - 1 / M) * ((1 + σ) * (1 - 1 / M)) * (1 / 2) ≤
      (M + 2 * w + 1) / (M + 2 * w + 4) * ((w + 2) / (M + 1)) * ((w + 1) / (M + w + 1)) :=
    mul_le_mul (mul_le_mul f1 f2 (by positivity) (by positivity)) f3 (by norm_num) (by positivity)
  have hσ' : (1 + σ) * (σ / (4 * (1 + σ))) = σ / 4 := by field_simp
  have f5 : (1 + σ) * (1 - 2 * (1 / M)) ≤ (1 - 1 / M) * ((1 + σ) * (1 - 1 / M)) := by
    have : 0 ≤ (1 + σ) * (1 / M) ^ 2 := by positivity
    linarith
  have f6 : (1 + σ) * (1 / M) ≤ σ / 4 := hσ' ▸ mul_le_mul_of_nonneg_left hM1 (by positivity)
  linarith

/-- **The peak.** With `z = |A_v| / |A_(v+1)|` no term `|A_j| z ^ j` is larger than the one for `j = v`. -/
theorem layer_mul_pow_le {n v : ℕ} (hv : 2 * (v + 1) ≤ n) (j : ℕ) :
    (layer n j : ℝ) * (layer n v / layer n (v + 1)) ^ j ≤ layer n v * (layer n v / layer n (v + 1)) ^ v := by
  have ha : (0 : ℝ) < layer n v := by exact_mod_cast layer_pos (by omega)
  have hb : (0 : ℝ) < layer n (v + 1) := by exact_mod_cast layer_pos hv
  set z : ℝ := layer n v / layer n (v + 1) with hz
  have hz0 : 0 < z := div_pos ha hb
  have hq : quot n v * z = 1 := by rw [quot, hz]; field_simp
  have up : ∀ i, (layer n (v + i) : ℝ) * z ^ (v + i) ≤ layer n v * z ^ v := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine le_trans ?_ ih
      rcases Nat.lt_or_ge n (2 * (v + i)) with h | h
      · rw [← add_assoc, layer_eq_zero (by omega) (by omega)]; simp; positivity
      · rw [← add_assoc, layer_succ_eq h, pow_succ]
        have h1 := mul_le_mul_of_nonneg_right (quot_antitone (n := n) (by omega) (Nat.le_add_right v i)) hz0.le
        rw [hq] at h1
        have h2 : (0 : ℝ) ≤ layer n (v + i) * z ^ (v + i) := by positivity
        nlinarith
  have down : ∀ i, i ≤ v → (layer n (v - i) : ℝ) * z ^ (v - i) ≤ layer n v * z ^ v := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro hi
      refine le_trans ?_ (ih (by omega))
      obtain ⟨l, hl⟩ : ∃ l, v - i = l + 1 := ⟨v - i - 1, by omega⟩
      rw [show v - (i + 1) = l by omega, hl, layer_succ_eq (by omega), pow_succ]
      have h1 := mul_le_mul_of_nonneg_right (quot_antitone (n := n) (by omega) (show l ≤ v by omega)) hz0.le
      rw [hq] at h1
      have h2 : (0 : ℝ) ≤ layer n l * z ^ l := by positivity
      nlinarith
  rcases le_total v j with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h; exact up i
  · have := down (v - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self h] at this

end Parsimony
