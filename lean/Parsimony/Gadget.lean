module

public import Parsimony.Distribution
public import Parsimony.Flip
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FinCases

/-!
# Exponential moments of sums over leaves

Every leaf `x` carries a function `G x p r` of the message `p` that it receives and of its own state `r`.
`gadgetSum` sums the product of these functions over all partial characters, weighted by `z ^ score`.
Contracting a cherry merges the two functions (`gadgetSum_contract`), so the sum can be estimated by
induction over cherries (`gadgetSum_le`).

The estimate keeps the bound `G p r ≤ (weight of r) * exp (E p r + N - B t ^ q)`. Here `E` has mean 0 for the
stationary message from outside, and `t` measures how much `E` varies. Merging adds up the `N`s, and
`t ≤ 9/10 (t₁ + t₂)`. The error of second order made in one step is paid for by the term `B t ^ q` with `q > 1`.
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset

section Merge

variable (z : ℝ)

/-- Two subtrees with a common root, seen as one: `p` is the message from outside, `r` the state of the root. -/
noncomputable def merge (G H : Option Bool → Option Bool → ℝ) (p r : Option Bool) : ℝ :=
  ∑ s, ∑ s', if join s s' = r then z ^ clash s s' * (G (join p s') s * H (join p s) s') else 0

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- All partial characters, weighted by the functions at the leaves and by the score. -/
noncomputable def gadgetSum (T : PhyloTree X) (G : X → Option Bool → Option Bool → ℝ) : ℝ :=
  ∑ f : X → Option Bool, (∏ x, G x (T.message f x) (f x)) * z ^ T.partialScore f

/-- The functions after contracting a cherry. -/
noncomputable def mergeAt (G : X → Option Bool → Option Bool → ℝ) (x y : X) (j : {j : X // j ≠ y}) :
    Option Bool → Option Bool → ℝ :=
  if j.1 = x then merge z (G x) (G y) else G j.1

/-- Sums over partial characters, sorted by the partial character after contracting a cherry. -/
theorem sum_joinAt {x y : X} (hne : x ≠ y) (Φ : (X → Option Bool) → ℝ) :
    ∑ f, Φ f = ∑ F : {j : X // j ≠ y} → Option Bool, ∑ s, ∑ s', if join s s' = F ⟨x, hne⟩ then
      Φ (fun j => if hj : j = y then s' else if j = x then s else F ⟨j, hj⟩) else 0 := by
  let L : ({j : X // j ≠ y} → Option Bool) → Option Bool → Option Bool → X → Option Bool :=
    fun F s s' j => if hj : j = y then s' else if j = x then s else F ⟨j, hj⟩
  have h1 : ∀ F, ∑ s, ∑ s', (if join s s' = F ⟨x, hne⟩ then Φ (L F s s') else 0) =
      ∑ f with joinAt f x y = F, Φ f := fun F => by
    rw [← sum_product' (f := fun s s' => if join s s' = F ⟨x, hne⟩ then Φ (L F s s') else 0), ← sum_filter]
    refine sum_bij' (fun s _ => L F s.1 s.2) (fun f _ => (f x, f y)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s, s'⟩ hs
      simp only [mem_filter, mem_product, mem_univ, true_and] at hs ⊢
      ext1 j
      by_cases hj : j = ⟨x, hne⟩
      · subst hj; simp [joinAt, L, hne, hs]
      · have : j.1 ≠ x := fun e => hj (Subtype.ext e)
        simp [joinAt, L, this, j.2]
    · intro f hf
      simp only [mem_filter, mem_product, mem_univ, true_and] at hf ⊢
      rw [← hf]; simp [joinAt]
    · rintro ⟨s, s'⟩ _; simp [L, hne]
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      ext1 j
      by_cases hj : j = y
      · subst hj; simp [L]
      by_cases hjx : j = x
      · subst hjx; simp [L, hj]
      · simp [L, hj, hjx, ← hf, joinAt]
    · intro _ _; rfl
  rw [sum_congr rfl fun F _ => h1 F]
  exact (sum_fiberwise _ _ _).symm

theorem prod_split {M : Type*} [CommMonoid M] {x y : X} (hne : x ≠ y) (g : X → M) :
    ∏ j, g j = g x * g y * ∏ j : {j : {j : X // j ≠ y} // j ≠ ⟨x, hne⟩}, g j.1.1 := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ y,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j : {j // j ≠ y} => g j.1) ⟨x, hne⟩, ← mul_assoc,
    mul_comm (g y)]

theorem gadgetSum_contract {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p)
    (G : X → Option Bool → Option Bool → ℝ) :
    T.gadgetSum z G = (contract h).gadgetSum z (mergeAt z G x y) := by
  rw [gadgetSum, sum_joinAt h.ne, gadgetSum]
  refine sum_congr rfl fun F _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ (⟨x, h.ne⟩ : {j : X // j ≠ y})]
  rw [show mergeAt z G x y ⟨x, h.ne⟩ = merge z (G x) (G y) by simp [mergeAt], merge, sum_mul, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun s' _ => ?_
  split_ifs with hs
  swap
  · simp
  set f : X → Option Bool := fun j => if hj : j = y then s' else if j = x then s else F ⟨j, hj⟩ with hf
  have hx : f x = s := by simp [hf, h.ne]
  have hy : f y = s' := by simp [hf]
  have hF : joinAt f x y = F := by
    ext1 j
    by_cases hj : j = ⟨x, h.ne⟩
    · subst hj; simp [joinAt, hx, hy, hs]
    · have : j.1 ≠ x := fun e => hj (Subtype.ext e)
      simp [joinAt, hf, this, j.2]
  rw [prod_split h.ne, message_left h, message_right h, partialScore_contract h, hF, hx, hy, pow_add]
  have : ∀ j : {j : {j : X // j ≠ y} // j ≠ ⟨x, h.ne⟩}, G j.1.1 (T.message f j.1.1) (f j.1.1) =
      mergeAt z G x y j.1 ((contract h).message F j.1) (F j.1) := fun j => by
    have hjx : j.1.1 ≠ x := fun e => j.2 (Subtype.ext e)
    rw [message_contract h f hjx j.1.2, hF]
    simp [mergeAt, hjx, ← hF, joinAt]
  rw [prod_congr rfl fun j _ => this j]
  ring

end Merge

/-! ### One step -/

/-- The exponent of the error term. -/
noncomputable abbrev expo : ℝ := 11 / 10

/-- The second order estimate for three values with mean `m`. -/
theorem sum_exp_le {w₁ w₂ w₃ v₁ v₂ v₃ m lo R : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hm : (w₁ + w₂ + w₃) * m = w₁ * v₁ + w₂ * v₂ + w₃ * v₃) (hW : 0 < w₁ + w₂ + w₃)
    (b₁ : lo ≤ v₁ ∧ v₁ ≤ lo + R) (b₂ : lo ≤ v₂ ∧ v₂ ≤ lo + R) (b₃ : lo ≤ v₃ ∧ v₃ ≤ lo + R) :
    w₁ * Real.exp v₁ + w₂ * Real.exp v₂ + w₃ * Real.exp v₃ ≤
      (w₁ + w₂ + w₃) * Real.exp (m + R ^ expo) := by
  have hR : 0 ≤ R := by linarith [b₁.1, b₁.2]
  have hlo : lo ≤ m := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left b₁.1 h₁, mul_le_mul_of_nonneg_left b₂.1 h₂,
      mul_le_mul_of_nonneg_left b₃.1 h₃, mul_lt_mul_of_pos_left hc hW]
  have hhi : m ≤ lo + R := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left b₁.2 h₁, mul_le_mul_of_nonneg_left b₂.2 h₂,
      mul_le_mul_of_nonneg_left b₃.2 h₃, mul_lt_mul_of_pos_left hc hW]
  have key : ∀ v, lo ≤ v ∧ v ≤ lo + R → Real.exp v ≤
      Real.exp m * ((if R ≤ 1 then v - m else 0) + Real.exp (R ^ expo)) := by
    intro v hv
    have hs : Real.exp v = Real.exp m * Real.exp (v - m) := by rw [← Real.exp_add]; congr 1; ring
    rw [hs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have ha : |v - m| ≤ R := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    split_ifs with h1
    · have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (ha.trans h1))).2
      have h3 : (v - m) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.1 ha).1]) (abs_le.1 ha).2
      have h4 : R ^ 2 ≤ R ^ expo := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge' hR h1 (by norm_num) (by norm_num)
      have h5 := Real.add_one_le_exp (R ^ expo)
      linarith
    · rw [zero_add]
      refine Real.exp_le_exp.2 (((le_abs_self _).trans ha).trans ?_)
      push Not at h1
      calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
        _ ≤ R ^ expo := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
  have k₁ := mul_le_mul_of_nonneg_left (key v₁ b₁) h₁
  have k₂ := mul_le_mul_of_nonneg_left (key v₂ b₂) h₂
  have k₃ := mul_le_mul_of_nonneg_left (key v₃ b₃) h₃
  rw [Real.exp_add]
  refine (add_le_add (add_le_add k₁ k₂) k₃).trans (le_of_eq ?_)
  split_ifs
  · linear_combination (-Real.exp m) * hm
  · ring

/-- The factor in front of the error term. -/
noncomputable def factor : ℝ := 12 ^ expo / ((1 / 2) ^ (1 / 10 : ℝ) - (9 / 10) ^ expo)

theorem gap_pos : 0 < (1 / 2 : ℝ) ^ (1 / 10 : ℝ) - (9 / 10) ^ expo := by
  rw [sub_pos]
  have h1 : ((9 / 10 : ℝ) ^ expo) = ((9 / 10 : ℝ) ^ (11 : ℕ)) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h1]
  exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

theorem factor_pos : 0 < factor := div_pos (by positivity) gap_pos

theorem le_factor : (12 : ℝ) ^ expo ≤ factor := by
  rw [factor, le_div_iff₀ gap_pos]
  have h1 : (1 / 2 : ℝ) ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < (9 / 10) ^ expo := by positivity
  have h3 : (0 : ℝ) < 12 ^ expo := by positivity
  nlinarith

/-- The term `B t ^ q` pays for the error of one step. -/
theorem pay {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    (12 * (t₁ + t₂)) ^ expo + factor * (9 / 10 * (t₁ + t₂)) ^ expo ≤
      factor * t₁ ^ expo + factor * t₂ ^ expo := by
  have h3 : (t₁ + t₂) ^ expo ≤ 2 ^ (expo - 1) * (t₁ ^ expo + t₂ ^ expo) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ (p := expo) (by norm_num)
  have h4 : (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * (t₁ + t₂) ^ expo ≤ t₁ ^ expo + t₂ ^ expo := by
    have h5 : (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * 2 ^ (expo - 1) = 1 := by
      rw [show expo - 1 = 1 / 10 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc _ ≤ (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * (2 ^ (expo - 1) * (t₁ ^ expo + t₂ ^ expo)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [← mul_assoc, h5, one_mul]
  have h6 : factor * ((1 / 2 : ℝ) ^ (1 / 10 : ℝ) - (9 / 10) ^ expo) = 12 ^ expo :=
    div_mul_cancel₀ _ gap_pos.ne'
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity), ← h6]
  nlinarith [mul_le_mul_of_nonneg_left h4 factor_pos.le]

/-- A function of two messages that depends only on whether they are the same state, opposite states, or
missing. -/
def cls (a b g d e : ℝ) : Option Bool → Option Bool → ℝ
  | some p, some r => if p = r then a else b
  | none, some _ => g
  | some _, none => d
  | none, none => e

/-- The invariant of the induction. `y` is the stationary weight of the message `none`. -/
structure Good (z y : ℝ) (c : QuadraticAlgebra ℝ (2 * z) 1) (N : ℝ)
    (G : Option Bool → Option Bool → ℝ) : Prop where
  im_pos : 0 < c.im
  re_nonneg : 0 ≤ c.re
  re_le : c.re ≤ 2 * z * c.im
  nonneg : ∀ p r, 0 ≤ G p r
  exists_bound : ∃ a b g d e t : ℝ, 0 ≤ t ∧ |a - g| ≤ t / 2 ∧ |g - b| ≤ t ∧ |d - e| ≤ t ∧ |g - d| ≤ 5 * t ∧
    2 * c.im * (a + z * b + y * g) + c.re * (2 * d + y * e) = 0 ∧
    ∀ p r, G p r ≤ weight c r * Real.exp (cls a b g d e p r + (N - factor * t ^ expo))

theorem weight_nonneg {z : ℝ} {c : QuadraticAlgebra ℝ (2 * z) 1} (h : 0 < c.im) (h' : 0 ≤ c.re) (r : Option Bool) :
    0 ≤ weight c r := by cases r <;> simp [weight, h.le, h']

/-- How the values of `E` vary after one step. `P, Q, Q'` are the weights of the pairs of messages with result
`some _`, and `zP, zP, S` those of the pairs with result `none`. -/
theorem spread_step {z P Q Q' S a₁ b₁ g₁ d₁ e₁ t₁ a₂ b₂ g₂ d₂ e₂ t₂ a b g d e : ℝ} (hP : 0 < P) (hzP : 0 < z * P)
    (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') (hS : 0 ≤ S) (hQ2 : Q ≤ 2 * P) (hQ2' : Q' ≤ 2 * P) (hS2 : S ≤ 4 * (z * P))
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hA₁ : |a₁ - g₁| ≤ t₁ / 2) (hB₁ : |g₁ - b₁| ≤ t₁) (hC₁ : |d₁ - e₁| ≤ t₁) (hF₁ : |g₁ - d₁| ≤ 5 * t₁)
    (hA₂ : |a₂ - g₂| ≤ t₂ / 2) (hB₂ : |g₂ - b₂| ≤ t₂) (hC₂ : |d₂ - e₂| ≤ t₂) (hF₂ : |g₂ - d₂| ≤ 5 * t₂)
    (ea : (P + Q + Q') * a = P * (a₁ + a₂) + Q * (a₁ + d₂) + Q' * (d₁ + a₂))
    (eb : (P + Q + Q') * b = P * (g₁ + g₂) + Q * (b₁ + e₂) + Q' * (e₁ + b₂))
    (eg : (P + Q + Q') * g = P * (a₁ + a₂) + Q * (g₁ + d₂) + Q' * (d₁ + g₂))
    (ed : (z * P + z * P + S) * d = z * P * (g₁ + b₂) + z * P * (b₁ + g₂) + S * (d₁ + d₂))
    (ee : (z * P + z * P + S) * e = z * P * (b₁ + b₂) + z * P * (b₁ + b₂) + S * (e₁ + e₂)) :
    |a - g| ≤ 9 / 10 * (t₁ + t₂) / 2 ∧ |g - b| ≤ 9 / 10 * (t₁ + t₂) ∧ |d - e| ≤ 9 / 10 * (t₁ + t₂) ∧
      |g - d| ≤ 5 * (9 / 10 * (t₁ + t₂)) := by
  have hD : 0 < P + Q + Q' := by positivity
  have hH : 0 < z * P + z * P + S := by positivity
  rw [abs_le] at hA₁ hB₁ hC₁ hF₁ hA₂ hB₂ hC₂ hF₂
  generalize hR : z * P = R at *
  have m₁ : ∀ {u v : ℝ}, u ≤ v → u * t₁ ≤ v * t₁ := fun h => mul_le_mul_of_nonneg_right h ht₁
  have m₂ : ∀ {u v : ℝ}, u ≤ v → u * t₂ ≤ v * t₂ := fun h => mul_le_mul_of_nonneg_right h ht₂
  have ml : ∀ {w u v : ℝ}, 0 ≤ w → u ≤ v → w * u ≤ w * v := fun h h' => mul_le_mul_of_nonneg_left h' h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hD
    · linarith [ml hQ hA₁.1, ml hQ' hA₂.1, m₁ hQ2, m₂ hQ2', m₁ hQ', m₂ hQ,
        m₁ hP.le, m₂ hP.le]
    · linarith [ml hQ hA₁.2, ml hQ' hA₂.2, m₁ hQ2, m₂ hQ2', m₁ hQ', m₂ hQ,
        m₁ hP.le, m₂ hP.le]
  · rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hD
    · linarith [ml hP.le hA₁.1, ml hP.le hA₂.1, ml hQ hB₁.1, ml hQ' hB₂.1, ml hQ hC₂.1, ml hQ' hC₁.1,
        m₁ hQ2, m₂ hQ2', m₁ hQ2', m₂ hQ2]
    · linarith [ml hP.le hA₁.2, ml hP.le hA₂.2, ml hQ hB₁.2, ml hQ' hB₂.2, ml hQ hC₂.2, ml hQ' hC₁.2,
        m₁ hQ2, m₂ hQ2', m₁ hQ2', m₂ hQ2]
  · rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hH
    · linarith [ml hzP.le hB₁.1, ml hzP.le hB₂.1, ml hS hC₁.1, ml hS hC₂.1, m₁ hS2, m₂ hS2,
        m₁ hzP.le, m₂ hzP.le]
    · linarith [ml hzP.le hB₁.2, ml hzP.le hB₂.2, ml hS hC₁.2, ml hS hC₂.2, m₁ hS2, m₂ hS2,
        m₁ hzP.le, m₂ hzP.le]
  · have e4 : P / (P + Q + Q') + Q / (P + Q + Q') + Q' / (P + Q + Q') = 1 := by
      rw [← add_div, ← add_div]; exact div_self hD.ne'
    have e5 : R / (R + R + S) + R / (R + R + S) + S / (R + R + S) = 1 := by
      rw [← add_div, ← add_div]; exact div_self hH.ne'
    have e2 : g = P / (P + Q + Q') * (a₁ + a₂) + Q / (P + Q + Q') * (g₁ + d₂) + Q' / (P + Q + Q') * (d₁ + g₂) := by
      rw [eq_div_of_mul_eq hD.ne' ((mul_comm _ _).trans eg)]; ring
    have e3 : d = R / (R + R + S) * (g₁ + b₂) + R / (R + R + S) * (b₁ + g₂) + S / (R + R + S) * (d₁ + d₂) := by
      rw [eq_div_of_mul_eq hH.ne' ((mul_comm _ _).trans ed)]; ring
    have f1 : 0 ≤ P / (P + Q + Q') ∧ P / (P + Q + Q') ≤ 1 := ⟨by positivity, (div_le_one hD).2 (by linarith)⟩
    have f2 : 0 ≤ R / (R + R + S) ∧ R / (R + R + S) ≤ 1 / 2 := ⟨by positivity, by rw [div_le_iff₀ hH]; linarith⟩
    have f3 : 0 ≤ S / (R + R + S) ∧ S / (R + R + S) ≤ 2 / 3 := ⟨by positivity, by rw [div_le_iff₀ hH]; linarith⟩
    have f4 : 0 ≤ Q / (P + Q + Q') ∧ Q / (P + Q + Q') ≤ 2 / 3 :=
      ⟨by positivity, by rw [div_le_iff₀ hD]; linarith⟩
    have f5 : 0 ≤ Q' / (P + Q + Q') ∧ Q' / (P + Q + Q') ≤ 2 / 3 :=
      ⟨by positivity, by rw [div_le_iff₀ hD]; linarith⟩
    generalize P / (P + Q + Q') = π at *
    generalize Q / (P + Q + Q') = κ at *
    generalize Q' / (P + Q + Q') = κ' at *
    generalize R / (R + R + S) = ζ at *
    generalize S / (R + R + S) = σ at *
    have e1 : g - d = π * (a₁ - g₁) + π * (a₂ - g₂) + ζ * (g₁ - b₁) + ζ * (g₂ - b₂) +
        (σ - κ') * (g₁ - d₁) + (σ - κ) * (g₂ - d₂) := by
      rw [e2, e3]
      linear_combination (g₁ + g₂) * e4 - (g₁ + g₂) * e5
    have ab : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun {u v U V} hu hv => by
      rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
    have g1 := abs_le.1 (ab (abs_le.2 ⟨by linarith, f1.2⟩) (abs_le.2 hA₁))
    have g2 := abs_le.1 (ab (abs_le.2 ⟨by linarith, f1.2⟩) (abs_le.2 hA₂))
    have g3 := abs_le.1 (ab (abs_le.2 ⟨by linarith, f2.2⟩) (abs_le.2 hB₁))
    have g4 := abs_le.1 (ab (abs_le.2 ⟨by linarith, f2.2⟩) (abs_le.2 hB₂))
    have g5 := abs_le.1 (ab (show |σ - κ'| ≤ 2 / 3 from abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 hF₁))
    have g6 := abs_le.1 (ab (show |σ - κ| ≤ 2 / 3 from abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 hF₂))
    rw [e1, abs_le]
    constructor <;> linarith

/-- The mean for the stationary message from outside adds up. -/
theorem center_step {z y X₁ Y₁ X₂ Y₂ a₁ b₁ g₁ d₁ e₁ a₂ b₂ g₂ d₂ e₂ a b g d e : ℝ} (hy : y ^ 2 + y = 2 * z)
    (hc₁ : 2 * X₁ * (a₁ + z * b₁ + y * g₁) + Y₁ * (2 * d₁ + y * e₁) = 0)
    (hc₂ : 2 * X₂ * (a₂ + z * b₂ + y * g₂) + Y₂ * (2 * d₂ + y * e₂) = 0)
    (ea : (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * a =
      X₁ * X₂ * (a₁ + a₂) + X₁ * Y₂ * (a₁ + d₂) + Y₁ * X₂ * (d₁ + a₂))
    (eb : (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * b =
      X₁ * X₂ * (g₁ + g₂) + X₁ * Y₂ * (b₁ + e₂) + Y₁ * X₂ * (e₁ + b₂))
    (eg : (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * g =
      X₁ * X₂ * (a₁ + a₂) + X₁ * Y₂ * (g₁ + d₂) + Y₁ * X₂ * (d₁ + g₂))
    (ed : (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) * d =
      z * (X₁ * X₂) * (g₁ + b₂) + z * (X₁ * X₂) * (b₁ + g₂) + Y₁ * Y₂ * (d₁ + d₂))
    (ee : (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) * e =
      z * (X₁ * X₂) * (b₁ + b₂) + z * (X₁ * X₂) * (b₁ + b₂) + Y₁ * Y₂ * (e₁ + e₂)) :
    2 * (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * (a + z * b + y * g) +
      (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) * (2 * d + y * e) = 0 := by
  linear_combination (Y₂ + (1 + y) * X₂) * hc₁ + (Y₁ + (1 + y) * X₁) * hc₂ + 2 * ea + 2 * z * eb + 2 * y * eg +
    2 * ed + y * ee -
    (2 * X₁ * X₂ * (g₁ + g₂) + X₁ * Y₂ * e₂ + X₂ * Y₁ * e₁) * hy

/-- All five values lie in an interval of length `12 t`. -/
theorem cls_mem {a b g d e t : ℝ} (ht : 0 ≤ t) (hA : |a - g| ≤ t / 2) (hB : |g - b| ≤ t) (hC : |d - e| ≤ t)
    (hF : |g - d| ≤ 5 * t) (p r : Option Bool) :
    g - 6 * t ≤ cls a b g d e p r ∧ cls a b g d e p r ≤ g + 6 * t := by
  rw [abs_le] at hA hB hC hF
  rcases p with _ | p <;> rcases r with _ | r <;> simp only [cls] <;> try split_ifs
  all_goals constructor <;> linarith

theorem merge_some (z : ℝ) (G H : Option Bool → Option Bool → ℝ) (p : Option Bool) (c : Bool) :
    merge z G H p (some c) = 1 * (G (join p (some c)) (some c) * H (join p (some c)) (some c)) +
      1 * (G p (some c) * H (join p (some c)) none) + 1 * (G (join p (some c)) none * H p (some c)) := by
  rcases p with _ | _ | _ <;> cases c <;> simp [merge, Fintype.sum_option, join, clash] <;> ring

theorem merge_none (z : ℝ) (G H : Option Bool → Option Bool → ℝ) (p : Option Bool) :
    merge z G H p none = z * (G (join p (some false)) (some true) * H (join p (some true)) (some false)) +
      z * (G (join p (some true)) (some false) * H (join p (some false)) (some true)) +
      1 * (G p none * H p none) := by
  rcases p with _ | _ | _ <;> simp [merge, Fintype.sum_option, join, clash] <;> ring

/-- **Merging two subtrees** adds up the numbers `N`. -/
theorem Good.merge {z y : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hy : y ^ 2 + y = 2 * z)
    {c₁ c₂ : QuadraticAlgebra ℝ (2 * z) 1} {N₁ N₂ : ℝ} {G₁ G₂ : Option Bool → Option Bool → ℝ}
    (h₁ : Good z y c₁ N₁ G₁) (h₂ : Good z y c₂ N₂ G₂) :
    Good z y (c₁ * c₂) (N₁ + N₂) (merge z G₁ G₂) := by
  obtain ⟨hX₁, hY₁, hYX₁, hG₁, a₁, b₁, g₁, d₁, e₁, t₁, ht₁, hA₁, hB₁, hC₁, hF₁, hc₁, hb₁⟩ := h₁
  obtain ⟨hX₂, hY₂, hYX₂, hG₂, a₂, b₂, g₂, d₂, e₂, t₂, ht₂, hA₂, hB₂, hC₂, hF₂, hc₂, hb₂⟩ := h₂
  have him : (c₁ * c₂).im = c₁.im * c₂.im + c₁.im * c₂.re + c₁.re * c₂.im := by
    rw [QuadraticAlgebra.im_mul]; ring
  have hre : (c₁ * c₂).re = z * (c₁.im * c₂.im) + z * (c₁.im * c₂.im) + c₁.re * c₂.re := by
    rw [QuadraticAlgebra.re_mul]; ring
  have w₁s : ∀ b, weight c₁ (some b) = c₁.im := fun _ => rfl
  have w₂s : ∀ b, weight c₂ (some b) = c₂.im := fun _ => rfl
  have w₁n : weight c₁ none = c₁.re := rfl
  have w₂n : weight c₂ none = c₂.re := rfl
  have hw₁ := weight_nonneg hX₁ hY₁
  have hw₂ := weight_nonneg hX₂ hY₂
  -- the product of the two bounds
  have hprod : ∀ p s p' s' {w : ℝ}, 0 ≤ w → w * (G₁ p s * G₂ p' s') ≤
      w * (weight c₁ s * weight c₂ s') * Real.exp (cls a₁ b₁ g₁ d₁ e₁ p s + cls a₂ b₂ g₂ d₂ e₂ p' s') *
        Real.exp (N₁ - factor * t₁ ^ expo + (N₂ - factor * t₂ ^ expo)) := by
    intro p s p' s' w hw
    have := mul_le_mul (hb₁ p s) (hb₂ p' s') (hG₂ _ _) (mul_nonneg (hw₁ _) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left this hw).trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  have hr₁ := cls_mem ht₁ hA₁ hB₁ hC₁ hF₁
  have hr₂ := cls_mem ht₂ hA₂ hB₂ hC₂ hF₂
  have hr : ∀ p s p' s', g₁ + g₂ - 6 * (t₁ + t₂) ≤ cls a₁ b₁ g₁ d₁ e₁ p s + cls a₂ b₂ g₂ d₂ e₂ p' s' ∧
      cls a₁ b₁ g₁ d₁ e₁ p s + cls a₂ b₂ g₂ d₂ e₂ p' s' ≤ g₁ + g₂ - 6 * (t₁ + t₂) + 12 * (t₁ + t₂) := by
    intro p s p' s'
    constructor <;> linarith [(hr₁ p s).1, (hr₁ p s).2, (hr₂ p' s').1, (hr₂ p' s').2]
  have hG : ∀ p r, 0 ≤ Parsimony.PhyloTree.merge z G₁ G₂ p r := fun p r =>
    sum_nonneg fun s _ => sum_nonneg fun s' _ => by
      split_ifs
      · exact mul_nonneg (pow_nonneg hz.le _) (mul_nonneg (hG₁ _ _) (hG₂ _ _))
      · exact le_rfl
  have hpay := pay ht₁ ht₂
  generalize c₁.im = X₁ at *
  generalize c₂.im = X₂ at *
  generalize c₁.re = Y₁ at *
  generalize c₂.re = Y₂ at *
  have hP : 0 < X₁ * X₂ := mul_pos hX₁ hX₂
  have hQ : 0 ≤ X₁ * Y₂ := mul_nonneg hX₁.le hY₂
  have hQ' : 0 ≤ Y₁ * X₂ := mul_nonneg hY₁ hX₂.le
  have hS : 0 ≤ Y₁ * Y₂ := mul_nonneg hY₁ hY₂
  have hzP : 0 < z * (X₁ * X₂) := mul_pos hz hP
  have hQz : X₁ * Y₂ ≤ 2 * (z * (X₁ * X₂)) := by linarith [mul_le_mul_of_nonneg_left hYX₂ hX₁.le]
  have hQz' : Y₁ * X₂ ≤ 2 * (z * (X₁ * X₂)) := by linarith [mul_le_mul_of_nonneg_right hYX₁ hX₂.le]
  have hzP' : z * (X₁ * X₂) ≤ X₁ * X₂ := mul_le_of_le_one_left hP.le hz1
  have hSz : Y₁ * Y₂ ≤ 4 * (z * (X₁ * X₂)) := by
    have h3 := mul_le_mul hYX₁ hYX₂ hY₂ (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hz1 hzP.le
    linarith
  have hSz' : Y₁ * Y₂ ≤ 2 * z * (Y₁ * X₂) := by linarith [mul_le_mul_of_nonneg_left hYX₂ hY₁]
  have hD : 0 < X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂ := by positivity
  have hH : 0 < z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂ := by positivity
  obtain ⟨a, ea⟩ : ∃ a, (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * a =
    X₁ * X₂ * (a₁ + a₂) + X₁ * Y₂ * (a₁ + d₂) + Y₁ * X₂ * (d₁ + a₂) := ⟨_, mul_div_cancel₀ _ hD.ne'⟩
  obtain ⟨b, eb⟩ : ∃ b, (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * b =
    X₁ * X₂ * (g₁ + g₂) + X₁ * Y₂ * (b₁ + e₂) + Y₁ * X₂ * (e₁ + b₂) := ⟨_, mul_div_cancel₀ _ hD.ne'⟩
  obtain ⟨g, eg⟩ : ∃ g, (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * g =
    X₁ * X₂ * (a₁ + a₂) + X₁ * Y₂ * (g₁ + d₂) + Y₁ * X₂ * (d₁ + g₂) := ⟨_, mul_div_cancel₀ _ hD.ne'⟩
  obtain ⟨d, ed⟩ : ∃ d, (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) * d =
    z * (X₁ * X₂) * (g₁ + b₂) + z * (X₁ * X₂) * (b₁ + g₂) + Y₁ * Y₂ * (d₁ + d₂) := ⟨_, mul_div_cancel₀ _ hH.ne'⟩
  obtain ⟨e, ee⟩ : ∃ e, (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) * e =
    z * (X₁ * X₂) * (b₁ + b₂) + z * (X₁ * X₂) * (b₁ + b₂) + Y₁ * Y₂ * (e₁ + e₂) := ⟨_, mul_div_cancel₀ _ hH.ne'⟩
  obtain ⟨hA, hB, hC, hF⟩ := spread_step hP hzP hQ hQ' hS (by linarith) (by linarith) hSz ht₁ ht₂
    hA₁ hB₁ hC₁ hF₁ hA₂ hB₂ hC₂ hF₂ ea eb eg ed ee
  refine ⟨by rw [him]; exact hD, by rw [hre]; exact hH.le, ?_, hG,
    a, b, g, d, e, 9 / 10 * (t₁ + t₂), by positivity, hA, hB, hC, hF, ?_, ?_⟩
  · rw [him, hre]
    have := mul_nonneg hz.le hQ
    linarith
  · rw [him, hre]; exact center_step hy hc₁ hc₂ ea eb eg ed ee
  -- from the estimate with the error term to the new invariant
  have hfin : ∀ {M W m : ℝ}, 0 ≤ W → M ≤ W * Real.exp (m + (12 * (t₁ + t₂)) ^ expo) *
      Real.exp (N₁ - factor * t₁ ^ expo + (N₂ - factor * t₂ ^ expo)) →
      M ≤ W * Real.exp (m + (N₁ + N₂ - factor * (9 / 10 * (t₁ + t₂)) ^ expo)) := fun hW hM => by
    refine hM.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hW
  have hsome : ∀ p c m, (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) * m =
      X₁ * X₂ * (cls a₁ b₁ g₁ d₁ e₁ (join p (some c)) (some c) + cls a₂ b₂ g₂ d₂ e₂ (join p (some c)) (some c)) +
      X₁ * Y₂ * (cls a₁ b₁ g₁ d₁ e₁ p (some c) + cls a₂ b₂ g₂ d₂ e₂ (join p (some c)) none) +
      Y₁ * X₂ * (cls a₁ b₁ g₁ d₁ e₁ (join p (some c)) none + cls a₂ b₂ g₂ d₂ e₂ p (some c)) →
      Parsimony.PhyloTree.merge z G₁ G₂ p (some c) ≤ (X₁ * X₂ + X₁ * Y₂ + Y₁ * X₂) *
        Real.exp (m + (N₁ + N₂ - factor * (9 / 10 * (t₁ + t₂)) ^ expo)) := fun p c m hm => by
    refine hfin hD.le ?_
    rw [merge_some]
    have h1 := hprod (join p (some c)) (some c) (join p (some c)) (some c) zero_le_one
    have h2 := hprod p (some c) (join p (some c)) none zero_le_one
    have h3 := hprod (join p (some c)) none p (some c) zero_le_one
    rw [w₁s, w₂s, one_mul (X₁ * X₂)] at h1
    rw [w₁s, w₂n, one_mul (X₁ * Y₂)] at h2
    rw [w₁n, w₂s, one_mul (Y₁ * X₂)] at h3
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (sum_exp_le hP.le hQ hQ' hm hD (hr _ _ _ _) (hr _ _ _ _) (hr _ _ _ _))
      (Real.exp_pos _).le
  have hnone : ∀ p m, (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) * m =
      z * (X₁ * X₂) * (cls a₁ b₁ g₁ d₁ e₁ (join p (some false)) (some true) +
        cls a₂ b₂ g₂ d₂ e₂ (join p (some true)) (some false)) +
      z * (X₁ * X₂) * (cls a₁ b₁ g₁ d₁ e₁ (join p (some true)) (some false) +
        cls a₂ b₂ g₂ d₂ e₂ (join p (some false)) (some true)) +
      Y₁ * Y₂ * (cls a₁ b₁ g₁ d₁ e₁ p none + cls a₂ b₂ g₂ d₂ e₂ p none) →
      Parsimony.PhyloTree.merge z G₁ G₂ p none ≤ (z * (X₁ * X₂) + z * (X₁ * X₂) + Y₁ * Y₂) *
        Real.exp (m + (N₁ + N₂ - factor * (9 / 10 * (t₁ + t₂)) ^ expo)) := fun p m hm => by
    refine hfin hH.le ?_
    rw [merge_none]
    have h1 := hprod (join p (some false)) (some true) (join p (some true)) (some false) hz.le
    have h2 := hprod (join p (some true)) (some false) (join p (some false)) (some true) hz.le
    have h3 := hprod p none p none zero_le_one
    rw [w₁s, w₂s] at h1 h2
    rw [w₁n, w₂n, one_mul (Y₁ * Y₂)] at h3
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (sum_exp_le hzP.le hzP.le hS hm hH (hr _ _ _ _) (hr _ _ _ _) (hr _ _ _ _))
      (Real.exp_pos _).le
  rintro p (_ | c)
  · rw [show weight (c₁ * c₂) none = (c₁ * c₂).re from rfl, hre]
    apply hnone
    rcases p with _ | _ | _ <;> simp only [join, cls, reduceCtorEq, ite_true, ite_false] <;> linarith
  · rw [show weight (c₁ * c₂) (some c) = (c₁ * c₂).im from rfl, him]
    apply hsome
    rcases p with _ | _ | _ <;> cases c <;> simp only [join, cls, reduceCtorEq, ite_true, ite_false] <;> linarith

/-- The values of `E` are not large, because their mean is 0. -/
theorem Good.le {z y : ℝ} (hz : 0 < z) (hy0 : 0 ≤ y) {c : QuadraticAlgebra ℝ (2 * z) 1} {N : ℝ}
    {G : Option Bool → Option Bool → ℝ} (h : Good z y c N G) (p r : Option Bool) :
    G p r ≤ weight c r * Real.exp (N + 1) := by
  obtain ⟨hX, hY, -, -, a, b, g, d, e, t, ht, hA, hB, hC, hF, hc, hb⟩ := h
  refine (hb p r).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (weight_nonneg hX hY r))
  have hr := cls_mem ht hA hB hC hF
  have hg : g - 6 * t ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have ha := (hr (some true) (some true)).1
    have hb := (hr (some true) (some false)).1
    have hg := (hr none (some true)).1
    have hd := (hr (some true) none).1
    have he := (hr none none).1
    simp only [cls, ite_true, Bool.true_eq_false, ite_false] at ha hb hg hd he
    have h1 : 0 < a + z * b + y * g := by
      have := mul_pos hz (hcon.trans_le hb)
      have := mul_nonneg hy0 (hcon.trans_le hg).le
      linarith
    have h2 : 0 ≤ 2 * d + y * e := by
      have := mul_nonneg hy0 (hcon.trans_le he).le
      linarith
    have := mul_pos hX h1
    have := mul_nonneg hY h2
    linarith
  have h1 := (hr p r).2
  have h2 : 12 * t ≤ 1 + factor * t ^ expo := by
    have h3 : (12 * t) ^ expo ≤ factor * t ^ expo := by
      rw [Real.mul_rpow (by norm_num) ht]
      exact mul_le_mul_of_nonneg_right le_factor (Real.rpow_nonneg ht _)
    rcases le_total (12 * t) 1 with h4 | h4
    · have := Real.rpow_nonneg (show 0 ≤ 12 * t by positivity) expo
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h4 (show (1 : ℝ) ≤ expo by norm_num)
      rw [Real.rpow_one] at this
      linarith
  linarith

/-- **The estimate for a whole tree.** -/
theorem gadgetSum_le {z y : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hy0 : 0 ≤ y) (hy : y ^ 2 + y = 2 * z) (n : ℕ) :
    ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X), Fintype.card X = n + 2 →
      ∀ (G : X → Option Bool → Option Bool → ℝ) (c : X → QuadraticAlgebra ℝ (2 * z) 1) (N : X → ℝ),
        (∀ x, Good z y (c x) (N x) (G x)) →
        T.gadgetSum z G ≤ Real.exp (∑ x, N x + 2) * ((∏ x, c x).re + 2 * (∏ x, c x).im) := by
  induction n with
  | zero =>
    intro X _ _ T hX G c N h
    rw [← weightedSum_eq z 0 T hX c, gadgetSum, weightedSum, mul_sum]
    refine sum_le_sum fun f _ => ?_
    have h1 : ∏ x, G x (T.message f x) (f x) ≤ ∏ x, weight (c x) (f x) * Real.exp (N x + 1) :=
      prod_le_prod₀ (fun x _ => (h x).nonneg _ _) fun x _ => (h x).le hz hy0 _ _
    rw [prod_mul_distrib, ← Real.exp_sum, sum_add_distrib] at h1
    rw [show ∑ _x : X, (1 : ℝ) = 2 by simp [hX]] at h1
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 (pow_nonneg hz.le _)
      _ = _ := by ring
  | succ n ih =>
    intro X _ _ T hX G c N h
    obtain ⟨x, y', p, hc⟩ := T.exists_isCherry (by omega)
    have hcard := card_ne_add_one y'
    let N' : {j : X // j ≠ y'} → ℝ := fun j => if j.1 = x then N x + N y' else N j.1
    have := ih (contract hc) (by omega) (mergeAt z G x y') (mulAt z c x y') N' fun j => by
      by_cases hj : j.1 = x
      · simp only [mergeAt, mulAt, N', hj, ite_true]
        exact (h x).merge hz hz1 hy (h y')
      · simp only [mergeAt, mulAt, N', hj, ite_false]
        exact h j.1
    rw [← gadgetSum_contract, prod_mulAt z c hc.ne] at this
    have hN : ∑ j, N' j = ∑ x, N x := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ y',
        Fintype.sum_eq_add_sum_subtype_ne _ (⟨x, hc.ne⟩ : {j // j ≠ y'}),
        Fintype.sum_eq_add_sum_subtype_ne (fun j : {j // j ≠ y'} => N j.1) ⟨x, hc.ne⟩]
      have : ∀ j : {j : {j // j ≠ y'} // j ≠ ⟨x, hc.ne⟩}, N' j.1 = N j.1.1 := fun j =>
        ite_eq_right fun e => j.2 (Subtype.ext e)
      rw [sum_congr rfl fun j _ => this j]
      simp only [N', ite_true]
      ring
    rwa [hN] at this

/-- One leaf. -/
theorem good_leaf {z y a b g s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) (ha : |a| ≤ s) (hb : |b| ≤ s) (hg : |g| ≤ s)
    (hc : a + z * b + y * g = 0) :
    Good z y ⟨0, 1⟩ (factor * (4 * s) ^ expo)
      fun p r => r.elim 0 fun c => Real.exp (cls a b g 0 0 p (some c)) := by
  rw [abs_le] at ha hb hg
  refine ⟨one_pos, le_rfl, by simpa using hz.le, ?_, a, b, g, g, g, 4 * s, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p (_ | c)
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_self, abs_zero]; positivity
  · simp only; linear_combination 2 * hc
  · rintro p (_ | c)
    · simp [weight]
    · rcases p with _ | p <;> simp [weight, cls]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Sums over partial characters in which every leaf needs a state. -/
theorem sum_full {Φ : (X → Option Bool) → ℝ} (h : ∀ f x, f x = none → Φ f = 0) :
    ∑ f, Φ f = ∑ f : Character X, Φ (full f) := by
  have hinj : Function.Injective (full : Character X → X → Option Bool) := fun f g h =>
    funext fun x => Option.some.inj (congrFun h x)
  rw [← sum_image (f := Φ) (g := full) hinj.injOn]
  refine (sum_subset (subset_univ _) fun f _ hf => ?_).symm
  obtain ⟨x, hx⟩ : ∃ x, f x = none := by
    by_contra hcon
    push Not at hcon
    choose g hg using fun x => Option.ne_none_iff_exists'.1 (hcon x)
    exact hf (mem_image.2 ⟨g, mem_univ _, (funext hg).symm⟩)
  exact h f x hx

/-- **Exponential moments.** Every leaf contributes `a`, `b` or `g` if it receives its own state, the other state,
or no state. If these numbers have mean 0 for the stationary message, the exponential moment is
small, uniformly for all trees. -/
theorem sum_exp_cls_le {z y a b g s : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hy0 : 0 ≤ y) (hy : y ^ 2 + y = 2 * z)
    (hs : 0 ≤ s) (ha : |a| ≤ s) (hb : |b| ≤ s) (hg : |g| ≤ s) (hc : a + z * b + y * g = 0)
    (hX : 2 ≤ Fintype.card X) (T : PhyloTree X) :
    ∑ f : Character X, z ^ T.score f * Real.exp (∑ i, cls a b g 0 0 (T.message (full f) i) (some (f i))) ≤
      Real.exp (Fintype.card X * (factor * (4 * s) ^ expo) + 2) * ∑ f : Character X, z ^ T.score f := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have h := gadgetSum_le hz hz1 hy0 hy n T hn _ _ _ fun _ => good_leaf hz hs ha hb hg hc
  rw [← weightedSum_eq z n T hn, sum_const, card_univ, nsmul_eq_mul, gadgetSum, weightedSum,
    sum_full, sum_full] at h
  · refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · refine sum_congr rfl fun f _ => ?_
      rw [Real.exp_sum, partialScore_some]
      simp [mul_comm]
    · congr 1
      refine sum_congr rfl fun f _ => ?_
      rw [partialScore_some]; simp [weight]
  · intro f x hx
    rw [prod_eq_zero (mem_univ x) (by rw [hx]; rfl), zero_mul]
  · intro f x hx
    rw [prod_eq_zero (mem_univ x) (by rw [hx]; rfl), zero_mul]

/-! ### Typical characters -/

theorem exists_scale {η : ℝ} (hη : 0 < η) : ∃ s : ℝ, 0 < s ∧ factor * (4 * s) ^ expo ≤ s * η / 2 := by
  have hf := factor_pos
  let r := (η / (8 * factor)) ^ (10 : ℕ)
  have hr : 0 < r := by positivity
  refine ⟨r / 4, by positivity, ?_⟩
  have h1 : r ^ expo = r * (η / (8 * factor)) := by
    rw [show expo = 1 + 1 / 10 by norm_num, Real.rpow_add hr, Real.rpow_one]
    congr 1
    change ((η / (8 * factor)) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), h1]
  apply le_of_eq
  field_simp
  ring

/-- Markov's inequality for exponential moments. -/
theorem sum_filter_le {Φ w : Character X → ℝ} (hw : ∀ f, 0 ≤ w f) {A B : ℝ} (P : Character X → Prop) [DecidablePred P]
    (hP : ∀ f, P f → A ≤ Φ f) (h : ∑ f, w f * Real.exp (Φ f) ≤ Real.exp B * ∑ f, w f) :
    ∑ f with P f, w f ≤ Real.exp (B - A) * ∑ f, w f := by
  have h1 : Real.exp A * ∑ f with P f, w f ≤ ∑ f, w f * Real.exp (Φ f) := by
    rw [mul_sum]
    refine (sum_le_sum fun f hf => ?_).trans (sum_le_univ_sum_of_nonneg fun f => mul_nonneg (hw f) (Real.exp_pos _).le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hP f (mem_filter.1 hf).2)) (hw f)
  rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1.trans h

/-- **Few characters have few raising flips or many lowering flips.** `1 / (1 + z + y)` is the probability that a
flip raises the score, and `z / (1 + z + y)` the probability that it lowers it. The constant `c`
does not depend on the tree, nor on `z`. -/
theorem exists_typical {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ {z y : ℝ}, 0 < z → z ≤ 1 → 0 ≤ y → y ^ 2 + y = 2 * z →
      ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X), 2 ≤ Fintype.card X →
        (∑ f with (T.up f : ℝ) ≤ (1 / (1 + z + y) - η) * Fintype.card X, z ^ T.score f ≤
          Real.exp (2 - c * Fintype.card X) * ∑ f, z ^ T.score f) ∧
        (∑ f with (z / (1 + z + y) + η) * Fintype.card X ≤ (T.down f : ℝ), z ^ T.score f ≤
          Real.exp (2 - c * Fintype.card X) * ∑ f, z ^ T.score f) := by
  obtain ⟨s, hs, hs'⟩ := exists_scale hη
  refine ⟨s * η / 2, by positivity, fun {z y} hz hz1 hy0 hy X _ _ T hX => ?_⟩
  have hpos : 0 < 1 + z + y := by positivity
  set v := 1 / (1 + z + y) with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hpos]; linarith
  have hve : v * (1 + z + y) = 1 := div_mul_cancel₀ _ hpos.ne'
  have hzv : z / (1 + z + y) = z * v := by rw [hv]; ring
  have hzv0 : 0 ≤ z * v := by positivity
  have hzv1 : z * v ≤ 1 := (mul_le_of_le_one_left hv0.le hz1).trans hv1
  have hn : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  have hexp : ∀ {A : ℝ}, s * η * Fintype.card X ≤ A →
      Real.exp (Fintype.card X * (factor * (4 * s) ^ expo) + 2 - A) ≤ Real.exp (2 - s * η / 2 * Fintype.card X) :=
    fun hA => Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hs' hn])
  have hZ : 0 ≤ ∑ f, z ^ T.score f := sum_nonneg fun f _ => pow_nonneg hz.le _
  constructor
  · have h := sum_exp_cls_le (a := s * (v - 1)) (b := s * v) (g := s * v) hz hz1 hy0 hy hs.le
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (by linear_combination s * hve) hX T
    refine (sum_filter_le (A := s * η * Fintype.card X) (fun f => pow_nonneg hz.le _) _ (fun f hf => ?_) h).trans
      (mul_le_mul_of_nonneg_right (hexp le_rfl) hZ)
    have h1 : ∀ (m : Option Bool) (b : Bool), cls (s * (v - 1)) (s * v) (s * v) 0 0 m (some b) =
        s * (v - 1) + s * ((if m = some b then 0 else 1 : ℤ) : ℝ) := by
      rintro (_ | m) b
      · simp [cls]; ring
      · by_cases h : m = b <;> simp [cls, h]; ring
    rw [sum_congr rfl fun i _ => h1 _ _, sum_add_distrib, ← mul_sum, ← mul_sum, ← Int.cast_sum, ← card_sub_up, sum_const,
      card_univ, nsmul_eq_mul]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hf hs.le]
  · rw [hzv]
    have h := sum_exp_cls_le (a := s * (-(z * v))) (b := s * (1 - z * v)) (g := s * (-(z * v))) hz hz1 hy0 hy hs.le
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (by linear_combination (-(s * z)) * hve) hX T
    refine (sum_filter_le (A := s * η * Fintype.card X) (fun f => pow_nonneg hz.le _) _ (fun f hf => ?_) h).trans
      (mul_le_mul_of_nonneg_right (hexp le_rfl) hZ)
    have h1 : ∀ (m : Option Bool) (b : Bool), cls (s * (-(z * v))) (s * (1 - z * v)) (s * (-(z * v))) 0 0 m (some b) =
        s * (-(z * v)) + s * ((if m = some !b then 1 else 0 : ℤ) : ℝ) := by
      rintro (_ | m) b
      · simp [cls]
      · cases m <;> cases b <;> simp [cls] <;> ring
    rw [sum_congr rfl fun i _ => h1 _ _, sum_add_distrib, ← mul_sum, ← mul_sum, ← Int.cast_sum, ← down_eq_sum, sum_const,
      card_univ, nsmul_eq_mul]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hf hs.le]

end Parsimony.PhyloTree
