module

public import Parsimony.Exceptions
public import Parsimony.FiveK
public import Parsimony.LayerBound
public import Parsimony.RateTable
public import Parsimony.SeparateMany

/-!
# The counting argument with a table and rare exceptions

`PhyloTree.isUniqueMPTree_of_rare`: a `RateTable`, together with bounds for the number of characters with few raising or
many lowering flips that hold for all trees, gives the conjecture for `k` if the exceptions are few against
`|A_(k-5)|`. Paper proof: `schranke-3-5k/BEWEIS.md`, sections 4 to 6. The constant is 4608 here instead of 12288, and the
exponent of `1 + q ^ (R + 1)` is 9 instead of 12, because `SeparateMany.lean` has better bounds than the paper.
-/

@[expose] public section

namespace Parsimony

open Finset

variable {X : Type*} [Fintype X]

/-- Characters with different scores cross a level. -/
theorem card_ne_le_sum_crossing {Ω : Type*} [Fintype Ω] (t s : Ω → ℕ) {K : ℕ} (hK : 9 ≤ K) :
    #{x | t x ≠ s x ∧ s x ≤ K ∧ K ≤ s x + 8} ≤
      ∑ i ∈ range 9, (crossing t s (K - (i + 1)) + crossing s t (K - i)) := by
  classical
  refine (card_le_card (t := (range 9).biUnion fun i => univ.filter (fun x => t x ≤ K - (i + 1) ∧ K - (i + 1) + 1 ≤ s x) ∪
    univ.filter fun x => s x ≤ K - i ∧ K - i + 1 ≤ t x) fun x hx => ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun i _ => card_union_le _ _))
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_union] at hx ⊢
  refine ⟨K - s x, by omega, ?_⟩
  omega

namespace PhyloTree

/-- **The counting argument with rare exceptions.** -/
theorem isUniqueMPTree_of_rare [DecidableEq X] (T : PhyloTree X) {k : ℕ} (hk : 10 ≤ k) (hX : 2 ≤ Fintype.card X)
    {R : RateTable} (hR : R.ok = true) (hq : R.num ≤ R.den) {A Bu Bd : ℝ} (hA : 0 < A) (hBu : 0 ≤ Bu) (hBd : 0 ≤ Bd)
    (hu : ∀ S : PhyloTree X, (#{f | S.score f < k + R.high ∧ (S.up f : ℝ) < A * Fintype.card X} : ℝ) ≤ Bu)
    (hd : ∀ S : PhyloTree X, (#{f | S.score f ≤ k + R.high ∧
      (R.num / R.den : ℝ) * (A * Fintype.card X) < (S.down f : ℝ)} : ℝ) ≤ Bd)
    (hlayer : 4608 * (1 + (R.num / R.den : ℝ) ^ (R.high + 1)) ^ 9 * (2 * (R.top + k * R.steep) / R.eps + 9) *
      (Bu + Bd / A) < layer (Fintype.card X) (k - 5)) : T.IsUniqueMPTree (T.alignment k) := by
  classical
  intro T' hT
  have hok := hR
  simp only [RateTable.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hden : (0 : ℝ) < R.den := by exact_mod_cast hok.1.1.1.1.1.1.1.1.1.1.1
  have hscale : (0 : ℝ) < R.scale := by exact_mod_cast hok.1.1.1.1.1.1.1.1.1.2
  have heps : (0 : ℝ) < R.eps := by exact_mod_cast hok.1.1.1.1.1.1.1.1.2
  clear hok
  set q : ℝ := R.num / R.den with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hden).2 (by exact_mod_cast hq)
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Bu + Bd / A := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hloss : ∀ S : PhyloTree X, Lossy (fun i f => flip f i) S.score q (k + R.high) Λ := fun S => by
    refine lossy_of_rare (fun i f => flip_flip f i) hq0 (mul_pos hA hn) ?_
    rw [hΛ]
    refine add_le_add (hu S) ?_
    have : (Fintype.card X : ℝ) / (A * Fintype.card X) = 1 / A := by field_simp
    rw [this, one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hd S) (by positivity)
  have hcard : ∀ m, #{x | T.score x = m} = #{x | T'.score x = m} := (twoScores hX hT).card_eq
  have h1 : ∀ S : PhyloTree X, ∀ (i : X) (f : Character X), S.score (flip f i) ≤ S.score f + 1 ∧
      S.score f ≤ S.score (flip f i) + 1 := fun S i f => ⟨S.score_flip_le f i, S.score_le_score_flip f i⟩
  have hbal := R.eps_mul_crossing_le hR (by omega : 1 ≤ k) (hloss T) (hloss T') (h1 T) (h1 T') hcard
  -- otherwise few characters cross the level
  by_contra hcon
  have hsum : ∑ f with T.score f = k, ((T'.score f : ℝ) - k) ≤ 0 := by
    have h2 : T'.totalScore (T.alignment k) ≤ T.totalScore (T.alignment k) := not_lt.1 hcon
    have h3 : ∑ f with T.score f = k, T'.score f ≤ ∑ f with T.score f = k, T.score f := by
      unfold totalScore alignment at h2
      convert h2
    have h4 : (∑ f with T.score f = k, (T'.score f : ℝ)) ≤ ∑ f with T.score f = k, (T.score f : ℝ) := by
      exact_mod_cast h3
    rw [sum_sub_distrib, sub_nonpos]
    refine h4.trans (le_of_eq (sum_congr rfl fun f hf => ?_))
    rw [(mem_filter.1 hf).2]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = crossing T.score T'.score (k - 1) := ⟨_, rfl⟩
  have hc1 : c ≤ 2 * (R.top + k * R.steep) / R.eps * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heps, hc]
    have := mul_nonpos_of_nonneg_of_nonpos hscale.le hsum
    linarith
  -- but many separate the two trees
  set Γ : ℝ := (1 + q ^ (R.high + 1)) ^ 9 with hΓ
  have hb : 1 ≤ 1 + q ^ (R.high + 1) := by have := pow_nonneg hq0 (R.high + 1); linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hlevel : ∀ i ≤ 9, (crossing T.score T'.score (k - 1 - i) : ℝ) ≤ Γ * (c + 9 * Λ) := fun i hi => by
    refine ((hloss T').crossing_sub_le (R := R.high) (fun i f => (h1 T i f).1) hq0 hq1 hΛ0 (l := k - 1) (by omega) i
      (by omega)).trans ?_
    rw [← hc]
    have : (i : ℝ) ≤ 9 := by exact_mod_cast hi
    exact mul_le_mul (pow_le_pow_right₀ hb hi) (add_le_add le_rfl (mul_le_mul_of_nonneg_right this hΛ0)) (by positivity)
      (by positivity)
  have hsep := card_alignment_le_const_mul hX hT (k - 5)
  rw [T'.card_alignment_eq_layer hX] at hsep
  have h5 : #{g | T.score g ≠ T'.score g ∧ T'.score g ≤ k - 5 + 4 ∧ k - 5 ≤ T'.score g + 4} ≤
      ∑ i ∈ range 9, (crossing T.score T'.score (k - 1 - (i + 1)) + crossing T'.score T.score (k - 1 - i)) := by
    refine (card_le_card fun g hg => ?_).trans (card_ne_le_sum_crossing T.score T'.score (K := k - 1) (by omega))
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact ⟨hg.1, by omega, by omega⟩
  have h6 : (#{g | T.score g ≠ T'.score g ∧ T'.score g ≤ k - 5 + 4 ∧ k - 5 ≤ T'.score g + 4} : ℝ) ≤
      18 * (Γ * (c + 9 * Λ)) := by
    refine (Nat.cast_le.2 h5).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ (2 * (Γ * (c + 9 * Λ))) fun i hi => ?_).trans (le_of_eq ?_)
    · have hi := mem_range.1 hi
      have e1 := hlevel (i + 1) (by omega)
      have e2 := hlevel i (by omega)
      rw [crossing_comm hcard] at e2
      linarith
    · rw [card_range, nsmul_eq_mul]; push_cast; ring
  have h7 : (layer (Fintype.card X) (k - 5) : ℝ) ≤
      256 * #{g | T.score g ≠ T'.score g ∧ T'.score g ≤ k - 5 + 4 ∧ k - 5 ≤ T'.score g + 4} := by exact_mod_cast hsep
  have hΓ0 : 0 ≤ Γ := by positivity
  have h8 := mul_le_mul_of_nonneg_left hc1 hΓ0
  rw [← hΛ] at hlayer
  linarith

end PhyloTree

end Parsimony
