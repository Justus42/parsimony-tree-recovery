module

public import Parsimony.FiveK
public import Parsimony.Layers
public import Parsimony.Rare
public import Parsimony.Separate
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Fischer's Conjecture 2 for `n ≥ (3 + ε) k` and large `k`

`PhyloTree.exists_isUniqueMPTree`: for every `ε > 0` there is a number `K` such that for all `k ≥ K` every binary
phylogenetic tree `T` with `n ≥ (3 + ε) k` leaves is the unique maximum parsimony tree for `A_k(T)`. The number `K` is
not computed.

This is Theorem A of `schranke-3k-eps/BEWEIS.md`. The proof follows its sections 5 to 9, but the typical flow
lemma has a different proof, see `Gadget.lean`, and so has the lower bound for separating characters, see
`Separate.lean`.
-/

@[expose] public section

namespace Parsimony

open Finset

universe u

namespace PhyloTree

variable {X : Type*} [Fintype X]

/-- Characters with a score above `n / 2` do not exist. -/
theorem two_mul_score_le (hX : 2 ≤ Fintype.card X) (T : PhyloTree X) (f : Character X) :
    2 * T.score f ≤ Fintype.card X := by
  by_contra hcon
  have h1 := T.card_alignment_eq_layer hX (T.score f)
  rw [layer_eq_zero (by omega) (by omega), card_eq_zero] at h1
  exact (h1 ▸ notMem_empty f) (mem_alignment.2 rfl)

/-- The weighted number of all characters is at most `n + 1` times its largest term. -/
theorem sum_pow_score_le [DecidableEq X] (hX : 2 ≤ Fintype.card X) (T : PhyloTree X) {m : ℕ} (hm : 2 * (m + 1) ≤ Fintype.card X)
    {z : ℝ} (hz : z = layer (Fintype.card X) m / layer (Fintype.card X) (m + 1)) :
    ∑ f : Character X, z ^ T.score f ≤ (Fintype.card X + 1) * (layer (Fintype.card X) m * z ^ m) := by
  classical
  set n := Fintype.card X with hn
  have h1 : ∑ f : Character X, z ^ T.score f = ∑ j ∈ range (n + 1), (layer n j : ℝ) * z ^ j := by
    rw [← sum_fiberwise_of_maps_to (g := T.score) (t := range (n + 1)) fun f _ => mem_range.2 (by
      have := T.two_mul_score_le hX f; omega)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul, hn,
      ← T.card_alignment_eq_layer hX]
    congr 2
    exact congrArg card (by ext; simp)
  rw [h1]
  refine (sum_le_card_nsmul _ _ _ fun j _ => hz ▸ layer_mul_pow_le hm j).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul, hz]; push_cast; ring

/-- **The typical flow lemma.** If `|A_m| ≤ ρ |A_(m+1)|` with a fixed `ρ < 1`, the characters with score `m` can send to
those with score `m + 1`, so that a receiver gets at most `q < 1` times what a sender sends, up to an
exponentially small part. -/
theorem exists_step {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : ∃ q c : ℝ, 1 / 2 ≤ q ∧ q < 1 ∧ 0 < c ∧
    ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X) {m : ℕ}, 2 * (m + 1) ≤ Fintype.card X →
      (layer (Fintype.card X) m : ℝ) ≤ ρ * layer (Fintype.card X) (m + 1) →
      Step (fun i f => flip f i) T.score (fun j => layer (Fintype.card X) j) q
        (5 * (Fintype.card X + 1) * Real.exp (2 - c * Fintype.card X)) m := by
  obtain ⟨c, hc, htyp⟩ := exists_typical (show 0 < (1 - ρ) / 12 by linarith)
  refine ⟨(1 + ρ) / 2, c, by linarith, by linarith, hc, fun {X} _ _ T {m} hm hlay => ?_⟩
  have hX : 2 ≤ Fintype.card X := by omega
  set n := Fintype.card X with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : (0 : ℝ) < layer n m := by exact_mod_cast layer_pos (by omega)
  have hb : (0 : ℝ) < layer n (m + 1) := by exact_mod_cast layer_pos hm
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = layer n m / layer n (m + 1) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ div_pos ha hb
  have hzρ : z ≤ ρ := by rw [hz, div_le_iff₀ hb]; exact hlay
  have hzb : z * layer n (m + 1) = layer n m := by rw [hz]; field_simp
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 + y = 2 * z := by
    refine ⟨(Real.sqrt (1 + 8 * z) - 1) / 2, ?_, ?_⟩
    · have := Real.one_le_sqrt.2 (show 1 ≤ 1 + 8 * z by linarith)
      linarith
    · have := Real.sq_sqrt (show 0 ≤ 1 + 8 * z by linarith)
      linear_combination this / 4
  have hy1 : y ≤ 1 := by nlinarith
  obtain ⟨h1, h2⟩ := htyp hz0 (by linarith) hy0 hy T hX
  have hZ := T.sum_pow_score_le hX hm hz
  rw [← hn] at h1 h2 hZ
  set v := 1 / (1 + z + y) with hv
  have hzv : z / (1 + z + y) = z * v := by rw [hv]; ring
  rw [hzv] at h2
  have hv3 : 1 / 3 ≤ v := one_div_le_one_div_of_le (by linarith) (by linarith)
  set η := (1 - ρ) / 12 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 / 12 := by rw [hη]; linarith
  set δ := Real.exp (2 - c * n) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hzm : 0 < z ^ m := pow_pos hz0 m
  -- from the weighted number of exceptions to their number
  have hcount : ∀ (P : Character X → Prop) [DecidablePred P] (l : ℕ), (layer n m : ℝ) * z ^ m = layer n l * z ^ l →
      ∑ f with P f, z ^ T.score f ≤ δ * ∑ f, z ^ T.score f →
      (#{f | T.score f = l ∧ P f} : ℝ) ≤ δ * (n + 1) * layer n l := fun P _ l hl hP => by
    have h3 : (#{f | T.score f = l ∧ P f} : ℝ) * z ^ l ≤ ∑ f with P f, z ^ T.score f := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine le_trans (le_of_eq (sum_congr rfl fun f hf => ?_)) (sum_le_sum_of_subset_of_nonneg
        (f := fun f => z ^ T.score f) (fun f hf => ?_) fun f _ _ => pow_nonneg hz0.le _)
      · rw [(mem_filter.1 hf).2.1]
      · simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.2
    have h4 := h3.trans (hP.trans (mul_le_mul_of_nonneg_left hZ hδ0.le))
    rw [hl] at h4
    refine le_of_mul_le_mul_right (h4.trans (le_of_eq ?_)) (pow_pos hz0 l)
    ring
  have b1 := hcount _ m rfl h1
  have b2 := hcount _ (m + 1) (by rw [pow_succ, ← hzb]; ring) h2
  have hU : 0 < (v - η) * n := mul_pos (by linarith) hn0
  refine step_of_typical (fun i f => flip_flip f i) (U := (v - η) * n) (V := (z * v + η) * n) hU
    (by positivity) ?_ ?_
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hn0.le
    have h5 : z * v ≤ ρ * v := mul_le_mul_of_nonneg_right hzρ (by linarith)
    have h6 : (1 - ρ) / 2 * (1 / 3) ≤ (1 - ρ) / 2 * v := mul_le_mul_of_nonneg_left hv3 (by linarith)
    have h7 : (1 + ρ) / 2 * η ≤ η := mul_le_of_le_one_left hη0.le (by linarith)
    linarith
  · have h5 : (n : ℝ) / ((v - η) * n) ≤ 4 := by
      rw [div_le_iff₀ hU, ← mul_assoc]
      exact le_mul_of_one_le_left hn0.le (by linarith)
    have h6 : δ * (n + 1) * layer n m ≤ δ * (n + 1) * layer n (m + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hzb]
      exact mul_le_of_le_one_left hb.le (by linarith)
    have h7 := mul_le_mul h5 b2 (Nat.cast_nonneg _) (by norm_num)
    have h8 : ∀ {A B : ℝ}, A ≤ δ * (n + 1) * layer n (m + 1) → B ≤ 4 * (δ * (n + 1) * layer n (m + 1)) →
        A + B ≤ 5 * (n + 1) * δ * layer n (m + 1) := fun hA hB => by linarith
    exact h8 (b1.trans h6) h7

end PhyloTree

/-! ### The size of the error terms -/

theorem exists_mul_exp_lt {C γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (R : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (2 * (n : ℝ)) ^ R * Real.exp (-(c * n)) < γ := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero R
  have h2 : Filter.Tendsto (fun n : ℕ => c * (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h3 := (h1.comp h2).const_mul (C * (2 / c) ^ R)
  rw [mul_zero] at h3
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h3.eventually_lt_const hγ)
  refine ⟨N, fun n hn => lt_of_eq_of_lt ?_ (hN n hn)⟩
  simp only [Function.comp]
  have h4 : (2 * (n : ℝ)) ^ R = (2 / c) ^ R * (c * n) ^ R := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h4]; ring

theorem exists_le_pow_floor {b θ : ℝ} (hb : 1 < b) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ k ≥ N, (k : ℝ) ≤ b ^ ⌊θ * k⌋₊ := by
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul (2 / θ)
  rw [mul_zero] at h1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (h1.eventually_lt_const one_pos)
  obtain ⟨N, hN⟩ := exists_nat_ge ((m + 1) / θ)
  refine ⟨N, fun k hk => ?_⟩
  have h2 : (m + 1 : ℝ) ≤ θ * k := by
    rw [div_le_iff₀ hθ] at hN
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left this hθ.le
    linarith
  have h3 : m + 1 ≤ ⌊θ * k⌋₊ := Nat.le_floor (by push_cast; exact h2)
  have h4 := hm _ (by omega : m ≤ ⌊θ * k⌋₊)
  have h5 : θ * k < ⌊θ * k⌋₊ + 1 := Nat.lt_floor_add_one _
  have h6 : (1 : ℝ) ≤ ⌊θ * k⌋₊ := by exact_mod_cast (by omega : 1 ≤ ⌊θ * k⌋₊)
  have hp : 0 < b ^ ⌊θ * k⌋₊ := by positivity
  rw [pow_one, ← mul_div_assoc, div_lt_one hp, div_mul_eq_mul_div, div_lt_iff₀ hθ] at h4
  have h7 : (k : ℝ) * θ ≤ b ^ ⌊θ * k⌋₊ * θ := by linarith
  exact le_of_mul_le_mul_right h7 hθ

/-- The number of flow steps in the second inequality: large enough for `k`, but with small powers. -/
theorem exists_steps {b θ : ℝ} (hb : 1 < b) (hb2 : b ≤ 2) {k : ℕ} (hk : 2 ≤ k) (h : (k : ℝ) ≤ b ^ ⌊θ * k⌋₊) :
    ∃ J : ℕ, J ≤ ⌊θ * k⌋₊ ∧ (k : ℝ) ≤ b ^ J ∧ b ^ J ≤ 2 * k := by
  classical
  have hex : ∃ J : ℕ, (k : ℝ) ≤ b ^ J := ⟨_, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, pow_zero]; linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h0
    have h1 := Nat.find_min hex (show j < Nat.find hex by omega)
    push Not at h1
    rw [hj, pow_succ]
    have : 0 < b ^ j := by positivity
    nlinarith

section Bounds

variable {n k : ℕ}

theorem layer_add_le (hn : 1 ≤ n) (m i : ℕ) : (layer n (m + i) : ℝ) ≤ (2 * n) ^ i * layer n m := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := succ_mul_layer_le hn (m + i)
    have h2 : layer n (m + i + 1) ≤ 2 * n * layer n (m + i) := (Nat.le_mul_of_pos_left _ (by omega)).trans h1
    have h3 : (layer n (m + i + 1) : ℝ) ≤ 2 * n * layer n (m + i) := by exact_mod_cast h2
    rw [← add_assoc, pow_succ]
    refine h3.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (le_of_eq (by ring)))

theorem layer_add_le_const (hn : 1 ≤ n) (hk : 1 ≤ k) (hnk : n ≤ 7 * k) (i : ℕ) :
    (layer n (k + i) : ℝ) ≤ 14 ^ i * layer n k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := succ_mul_layer_le hn (k + i)
    have h2 : (k + i + 1) * layer n (k + i + 1) ≤ (k + i + 1) * (14 * layer n (k + i)) := by
      refine h1.trans ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (layer n (k + i + 1) : ℝ) ≤ 14 * layer n (k + i) := by
      exact_mod_cast Nat.le_of_mul_le_mul_left h2 (by omega)
    rw [← add_assoc, pow_succ]
    refine h3.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans (le_of_eq (by ring)))

theorem sum_layer_le (hn : 5 ≤ n) : ∑ j ∈ range 10, (layer n j : ℝ) ≤ (2 * n) ^ 11 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : layer n 0 = 2 := by simp [layer]
  have h1 : ∀ j ∈ range 10, (layer n j : ℝ) ≤ (2 * n) ^ 10 := fun j hj => by
    have h2 := layer_add_le (show 1 ≤ n by omega) 0 j
    rw [zero_add, h0] at h2
    have h3 : (2 * n : ℝ) ^ (j + 1) ≤ (2 * n) ^ 10 :=
      pow_le_pow_right₀ (by linarith) (by have := mem_range.1 hj; omega)
    rw [pow_succ] at h3
    have h4 : (2 * n : ℝ) ^ j * 2 ≤ (2 * n) ^ j * (2 * n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast at h2
    linarith
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [card_range, nsmul_eq_mul, pow_succ (2 * (n : ℝ)) 10, mul_comm]
  exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)

end Bounds

/-- The error of the first inequality. -/
theorem upper_error {n k E l : ℕ} {B δ : ℝ} (hn : 1 ≤ n) (hBδ : 0 ≤ B * δ) (hl : l + 1 ≤ k) (hkE : k + E + 1 ≤ 2 * n)
    (hmono : ∀ j ≤ k, (layer n j : ℝ) ≤ layer n k) :
    B * δ * (∑ m ∈ range (l + 1), (layer n (m + 1) : ℝ) + ∑ e ∈ range (E + 1), (layer n (l + 1 + e + 1) : ℝ)) ≤
      B * δ * ((2 * n) ^ (E + 2) * layer n k) := by
  have hn' : (1 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have ha : (0 : ℝ) ≤ layer n k := Nat.cast_nonneg _
  have hpow : ∀ i ≤ E + 1, ((2 * n : ℝ)) ^ i * layer n k ≤ (2 * n) ^ (E + 1) * layer n k := fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' hi) ha
  have h1 : ∀ j ≤ k + E + 1, (layer n j : ℝ) ≤ (2 * n) ^ (E + 1) * layer n k := fun j hj => by
    rcases le_total j k with h | h
    · refine (hmono j h).trans ?_
      simpa using hpow 0 (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (layer_add_le hn k i).trans (hpow i (by omega))
  have h2 := sum_le_card_nsmul (range (l + 1)) (fun m => (layer n (m + 1) : ℝ)) _
    fun m hm => h1 (m + 1) (by have := mem_range.1 hm; omega)
  have h3 := sum_le_card_nsmul (range (E + 1)) (fun e => (layer n (l + 1 + e + 1) : ℝ)) _
    fun e he => h1 (l + 1 + e + 1) (by have := mem_range.1 he; omega)
  rw [card_range, nsmul_eq_mul] at h2 h3
  refine mul_le_mul_of_nonneg_left ((add_le_add h2 h3).trans ?_) hBδ
  rw [← add_mul, pow_succ (2 * (n : ℝ)) (E + 1), mul_comm ((2 * (n : ℝ)) ^ (E + 1)) (2 * n), mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l + 1 + (E + 1) ≤ 2 * n)) (by positivity)

/-- The error of the second inequality. -/
theorem lower_error {n k p J : ℕ} {b δ : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnk : n ≤ 7 * k) (hkn : k ≤ n) (hb : 1 ≤ b)
    (hp : 14 ≤ b ^ p) (hδ : 0 ≤ δ) (hJ : J ≤ 2 * n) (hbJ : b ^ J ≤ 2 * k) :
    ∑ j ∈ range J, b ^ (j + 1) * (δ * ∑ i ∈ range (j + 1), (layer n (k + i + 1) : ℝ)) ≤
      δ * ((2 * n) ^ (p + 3) * layer n k) := by
  have ha : (0 : ℝ) ≤ layer n k := Nat.cast_nonneg _
  have hJ' : (J : ℝ) ≤ 2 * n := by exact_mod_cast hJ
  have hbn : b ^ J ≤ 2 * n := hbJ.trans (by exact_mod_cast (by omega : 2 * k ≤ 2 * n))
  have h1 : ∀ i < J, (layer n (k + i + 1) : ℝ) ≤ (2 * n) ^ p * layer n k := fun i hi => by
    refine (layer_add_le_const hn hk hnk (i + 1)).trans (mul_le_mul_of_nonneg_right ?_ ha)
    calc (14 : ℝ) ^ (i + 1) ≤ 14 ^ J := pow_le_pow_right₀ (by norm_num) hi
      _ ≤ (b ^ p) ^ J := pow_le_pow_left₀ (by norm_num) hp J
      _ = (b ^ J) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 * n) ^ p := pow_le_pow_left₀ (by positivity) hbn p
  have h2 : ∀ j ∈ range J, b ^ (j + 1) * (δ * ∑ i ∈ range (j + 1), (layer n (k + i + 1) : ℝ)) ≤
      2 * n * (δ * (2 * n * ((2 * n) ^ p * layer n k))) := fun j hj => by
    have hj := mem_range.1 hj
    have h3 := sum_le_card_nsmul (range (j + 1)) (fun i => (layer n (k + i + 1) : ℝ)) _
      fun i hi => h1 i (by have := mem_range.1 hi; omega)
    rw [card_range, nsmul_eq_mul] at h3
    have h4 : ((j + 1 : ℕ) : ℝ) ≤ 2 * n := le_trans (by exact_mod_cast hj) hJ'
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
    exact mul_le_mul ((pow_le_pow_right₀ hb hj).trans hbn) (mul_le_mul_of_nonneg_left h5 hδ)
      (mul_nonneg hδ (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hJ' (by positivity)).trans (le_of_eq (by ring))

/-- Both errors together are small against the number of separating characters. -/
theorem errors_lt {n E p : ℕ} {B γ c a : ℝ} (hn : 1 ≤ n) (hB : 0 ≤ B) (hγ : 0 < γ) (ha : 0 < a)
    (h : 200 * Real.exp 2 * (B * (1 + 20 * γ) + 1) * (2 * (n : ℝ)) ^ (47 + E + p) * Real.exp (-(c * n)) < γ) :
    (2 * (n : ℝ)) ^ 21 * (40 * (n : ℝ) ^ 20 * (B * (5 * (n + 1) * Real.exp (2 - c * n)) * ((2 * n) ^ (E + 2) * a) +
      5 * (n + 1) * Real.exp (2 - c * n) * ((2 * n) ^ (p + 3) * a) +
      γ * (20 * (B * (5 * (n + 1) * Real.exp (2 - c * n)) * ((2 * n) ^ (E + 2) * a))))) < γ * a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ 2 * n := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * n := ⟨_, rfl⟩
  rw [← hN] at h hn2 ⊢
  have hexp : Real.exp (2 - c * n) = Real.exp 2 * Real.exp (-(c * n)) := by rw [← Real.exp_add, sub_eq_add_neg]
  rw [hexp]
  have hx : 0 < Real.exp 2 * Real.exp (-(c * n)) := by positivity
  obtain ⟨x, hx'⟩ : ∃ x, x = Real.exp 2 * Real.exp (-(c * n)) := ⟨_, rfl⟩
  rw [← hx'] at hx ⊢
  have hδ : 5 * ((n : ℝ) + 1) * x ≤ 5 * N * x := by gcongr; linarith
  have h1 : N ^ (E + 2) ≤ N ^ (E + p + 5) := pow_le_pow_right₀ hn2 (by omega)
  have h2 : N ^ (p + 3) ≤ N ^ (E + p + 5) := pow_le_pow_right₀ hn2 (by omega)
  have h3 : (n : ℝ) ^ 20 ≤ N ^ 20 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hN0 : 0 < N := by linarith
  calc _ = N ^ 21 * (40 * (n : ℝ) ^ 20 * (5 * ((n : ℝ) + 1) * x * (B * (1 + 20 * γ) * N ^ (E + 2) + N ^ (p + 3)) * a)) := by
        ring
    _ ≤ N ^ 21 * (40 * N ^ 20 * (5 * N * x * (B * (1 + 20 * γ) * N ^ (E + p + 5) + N ^ (E + p + 5)) * a)) := by
        gcongr
    _ = 200 * Real.exp 2 * (B * (1 + 20 * γ) + 1) * N ^ (47 + E + p) * Real.exp (-(c * n)) * a := by
        rw [hx']; ring
    _ < γ * a := mul_lt_mul_of_pos_right h ha

/-- **Theorem A.** For every `ε > 0` there is a number `K` with the following property. Let `k ≥ K`, and let `T` be a binary
phylogenetic tree with `n ≥ (3 + ε) k` leaves. Then `T` is the unique maximum parsimony tree for `A_k(T)`: every
other tree has a larger score. -/
theorem PhyloTree.exists_isUniqueMPTree {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, ∀ {X : Type u} [Fintype X]
    (T : PhyloTree X), (3 + ε) * k ≤ Fintype.card X → T.IsUniqueMPTree (T.alignment k) := by
  -- the constants
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ε / 2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = σ / (3 + σ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθσ : (3 + σ) * θ = σ := by rw [hθ]; field_simp
  have hρ1 : 1 / (1 + σ / 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨q, c, hq, hq1, hc, hstep⟩ := PhyloTree.exists_step.{u} (show 0 < 1 / (1 + σ / 2) by positivity) hρ1
  obtain ⟨γ, B, E, hγ, hB, hupper⟩ := upper_rare.{u, u} hq hq1
  have hq0 : 0 < q := by linarith
  have hb1 : 1 < q⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hb2 : q⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num) hq
    norm_num at this
    exact this
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt 14 hb1
  obtain ⟨N₁, hN₁⟩ := exists_mul_exp_lt (C := 200 * Real.exp 2 * (B * (1 + 20 * γ) + 1)) hγ hc (47 + E + p)
  obtain ⟨N₂, hN₂⟩ := exists_le_pow_floor hb1 hθ0
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (4 * (1 + σ) / σ)
  obtain ⟨N₄, hN₄⟩ := exists_nat_ge ((E + 1) / θ)
  refine ⟨N₁ + N₂ + N₃ + N₄ + E + 30, fun k hk X _ T hn T' hT => ?_⟩
  classical
  -- the case that is known
  rcases Nat.lt_or_ge (Fintype.card X) (5 * k + 3) with hnk | hnk
  swap
  · exact T.isUniqueMPTree_of_five_mul_add_three_le (by omega) hnk T' hT
  -- sizes
  have hk0 : (30 : ℝ) ≤ k := by exact_mod_cast (by omega : 30 ≤ k)
  have h3k : 3 * k ≤ Fintype.card X := by
    have : (3 * k : ℝ) ≤ Fintype.card X := by nlinarith
    exact_mod_cast this
  have hstepT := fun m => hstep T (m := m)
  have hstepT' := fun m => hstep T' (m := m)
  have hcT := fun m => T.card_alignment_eq_layer (by omega) m
  have hcT' := fun m => T'.card_alignment_eq_layer (by omega) m
  have hsn := T'.two_mul_score_le (by omega)
  have hsepT := card_alignment_le_mul (by omega) hT (k - 10)
  have hcard : ∀ m, #{x | T.score x = m} = #{x | T'.score x = m} := (PhyloTree.twoScores (by omega) hT).card_eq
  generalize Fintype.card X = n at *
  set r := ⌊θ * k⌋₊ with hr
  have hrθ : (r : ℝ) ≤ θ * k := Nat.floor_le (by positivity)
  have hEr : E + 1 ≤ r := Nat.le_floor (by
    have h1 : (N₄ : ℝ) ≤ k := by exact_mod_cast (by omega : N₄ ≤ k)
    have h2 := (div_le_iff₀ hθ0).1 (hN₄.trans h1)
    push_cast; linarith)
  have hM : (3 + σ) * ((k + r : ℕ) : ℝ) ≤ n := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hrθ (show 0 ≤ 3 + σ by linarith)
    have h2 : (3 + σ) * (θ * k) = σ * k := by rw [← mul_assoc, hθσ]
    have h3 : ε * k = 2 * σ * k := by rw [hσ]; ring
    linarith
  have hM3 : 3 * (k + r) ≤ n := by
    have : (3 * ((k + r : ℕ) : ℝ)) ≤ n := by
      have : 0 ≤ σ * ((k + r : ℕ) : ℝ) := by positivity
      linarith
    exact_mod_cast this
  have hMσ : 4 * (1 + σ) ≤ σ * ((k + r : ℕ) : ℝ) := by
    have h1 : (N₃ : ℝ) ≤ ((k + r : ℕ) : ℝ) := by exact_mod_cast (by omega : N₃ ≤ k + r)
    have h2 := (div_le_iff₀ hσ0).1 (hN₃.trans h1)
    linarith
  have hgrow : ∀ v ≤ k + r, (1 + σ / 2) * (layer n v : ℝ) ≤ layer n (v + 1) := fun v hv => growth hσ0 hMσ hM hv
  have hratio : ∀ v ≤ k + r, (layer n v : ℝ) ≤ 1 / (1 + σ / 2) * layer n (v + 1) := fun v hv => by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith [hgrow v hv]
  have hup : ∀ v ≤ k + r, (layer n v : ℝ) ≤ layer n (v + 1) := fun v hv => by
    have h1 := hgrow v hv
    have h2 : 0 ≤ σ / 2 * (layer n v : ℝ) := by positivity
    linarith
  have hmono' : ∀ i v, v + i ≤ k → (layer n v : ℝ) ≤ layer n (v + i) := fun i v => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun h => (ih (by omega)).trans (hup (v + i) (by omega))
  have hmono : ∀ j ≤ k, (layer n j : ℝ) ≤ layer n k := fun j hj => by
    have := hmono' (k - j) j (by omega)
    rwa [Nat.add_sub_cancel' hj] at this
  have hS : ∀ m ≤ k + r, Step (fun i f => flip f i) T.score (fun j => layer n j) q
      (5 * (n + 1) * Real.exp (2 - c * n)) m := fun m hm => hstepT m (by omega) (hratio m hm)
  have hS' : ∀ m ≤ k + r, Step (fun i f => flip f i) T'.score (fun j => layer n j) q
      (5 * (n + 1) * Real.exp (2 - c * n)) m := fun m hm => hstepT' m (by omega) (hratio m hm)
  have hδ : 0 ≤ 5 * ((n : ℝ) + 1) * Real.exp (2 - c * n) := by positivity
  have ha : (0 : ℝ) < layer n k := by exact_mod_cast layer_pos (by omega)
  obtain ⟨J, hJr, hJk, hJ2⟩ := exists_steps hb1 hb2 (by omega) (hN₂ k (by omega))
  obtain ⟨K₀, rfl⟩ : ∃ K₀, k = K₀ + 1 := ⟨k - 1, by omega⟩
  have key := sum_lt_sum_of_errors (t := T.score) (s := T'.score) (K := K₀) (n := n) (γ := γ)
    (e := B * (5 * (n + 1) * Real.exp (2 - c * n)) * ((2 * n) ^ (E + 2) * layer n (K₀ + 1)))
    (e' := 5 * (n + 1) * Real.exp (2 - c * n) * ((2 * n) ^ (p + 3) * layer n (K₀ + 1)))
    (W := (2 * n) ^ 21) (a := layer n (K₀ + 1)) (by omega) (by exact_mod_cast (by omega : 1 ≤ n))
    (fun x => by exact_mod_cast (by have := hsn x; omega : T'.score x ≤ n)) (crossing_comm hcard) hγ
    (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · have key' : ∑ x with T.score x = K₀ + 1, (K₀ + 1 - T'.score x) < ∑ x with T.score x = K₀ + 1, (T'.score x - (K₀ + 1)) := by
      exact_mod_cast key
    have h1 : ∑ x with T.score x = K₀ + 1, (T'.score x + (K₀ + 1 - T'.score x)) =
        ∑ x with T.score x = K₀ + 1, (T.score x + (T'.score x - (K₀ + 1))) :=
      sum_congr rfl fun x hx => by have := (mem_filter.1 hx).2; omega
    rw [sum_add_distrib, sum_add_distrib] at h1
    have h2 : ∑ x with T.score x = K₀ + 1, T.score x < ∑ x with T.score x = K₀ + 1, T'.score x := by omega
    unfold PhyloTree.totalScore PhyloTree.alignment
    convert h2
  · intro l hl
    refine (hupper (flip := fun i f => flip f i) (a := fun j => layer n j) (k := l) (fun i f => T.score_flip_le f i)
      (fun i f => T'.score_le_score_flip f i) (fun m hm => hS m (by omega)) (fun m _ hm => hS' m (by omega))).trans ?_
    exact add_le_add le_rfl (upper_error (by omega) (mul_nonneg hB hδ) (by omega) (by omega) hmono)
  · refine (lower_rare (flip := fun i f => flip f i) (a := fun j => layer n j) (J := J)
      (fun i f => T'.score_flip_le f i) hq0 hq1.le hδ (fun _ => Nat.cast_nonneg _) ?_
      (fun i hi => hS _ (by omega))).trans ?_
    · have hJ0 : J ≠ 0 := by rintro rfl; rw [pow_zero] at hJk; linarith
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
      have h1 := single_le_sum (f := fun j => (q⁻¹) ^ (j + 1)) (fun i _ => by positivity) (self_mem_range_succ j)
      refine le_trans ?_ (hJk.trans h1)
      push_cast; linarith
    · exact add_le_add le_rfl (lower_error (by omega) (by omega) (by omega) (by omega) hb1.le hp.le hδ (by omega) hJ2)
  · obtain ⟨m, rfl⟩ : ∃ m, K₀ = m + 9 := ⟨K₀ - 9, by omega⟩
    rw [show m + 9 + 1 - 10 = m by omega, hcT', sum_congr rfl fun j _ => hcT' j] at hsepT
    have h1 : (layer n m : ℝ) ≤ (∑ j ∈ range 10, (layer n j : ℝ)) *
        #{g | T.score g ≠ T'.score g ∧ T'.score g ≤ m + 9 ∧ m ≤ T'.score g + 9} := by exact_mod_cast hsepT
    have h2 : #{g | T.score g ≠ T'.score g ∧ T'.score g ≤ m + 9 ∧ m ≤ T'.score g + 9} =
        #{g | T.score g ≠ T'.score g ∧ T'.score g ≤ m + 9 ∧ m + 9 ≤ T'.score g + 18} :=
      congrArg card (filter_congr fun g _ => by omega)
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_right (sum_layer_le (by omega)) (Nat.cast_nonneg _))
    have h4 := (layer_add_le (by omega) m 10).trans (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 * n) ^ 10))
    rw [← mul_assoc, ← pow_add] at h4
    exact h4
  · exact errors_lt (by omega) hB hγ ha (hN₁ n (by omega))

end Parsimony
