module

public import Mathlib.Algebra.BigOperators.Intervals
public import Parsimony.SumCondition
public import Parsimony.Tables

/-!
# The counting argument for `n ≥ 5k + 3`

`TwoScores.sum_lt_sum`: whenever two scores `t`, `s` on the same characters satisfy the facts listed in
`TwoScores`, then the sum of `s` over all characters with `t = k` is larger than the sum of `t`, for every
`k ≥ 1` and `n ≥ 5k + 3`. The facts about trees are a hypothesis here.

Paper proof: `schranke-5k/BEWEIS.md`, sections 4 and 6. The idea to compare both sums with the number of
characters that lie below a level on one tree and above it on the other is developed from The-Anh Vu-Le,
https://github.com/vltanh/phylogenetics-open-questions, commit a657f5f (Apache 2.0).
-/

@[expose] public section

namespace Parsimony

open Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {flip : ι → Ω → Ω} {IsConst : Ω → Prop} {t s : Ω → ℕ}

/-- `c_j`: the number of characters with `t ≤ j` and `s ≥ j + 1`. -/
def crossing (t s : Ω → ℕ) (j : ℕ) : ℕ := #{x | t x ≤ j ∧ j + 1 ≤ s x}

/-- Equation (1): as both trees have equally many characters of every score, `t` and `s` may be exchanged. -/
theorem crossing_comm (h : ∀ m, #{x | t x = m} = #{x | s x = m}) (j : ℕ) :
    crossing t s j = crossing s t j := by
  have key : ∀ v : Ω → ℕ, #{x | v x ≤ j} = ∑ m ∈ range (j + 1), #{x | v x = m} := by
    intro v
    rw [card_eq_sum_card_fiberwise (f := v) (t := range (j + 1))
      (fun x hx => by have := (mem_filter.1 hx).2; exact mem_coe.2 (mem_range.2 (by omega)))]
    refine sum_congr rfl fun m hm => ?_
    have := mem_range.1 hm
    rw [filter_filter]
    exact congrArg card (filter_congr fun x _ => by omega)
  have h1 : #{x | t x ≤ j} = #{x | s x ≤ j} := by rw [key, key]; exact sum_congr rfl fun m _ => h m
  have split : ∀ v w : Ω → ℕ, #{x | v x ≤ j} = #{x | v x ≤ j ∧ w x ≤ j} + crossing v w j := by
    intro v w
    rw [← card_filter_add_card_filter_not (s := {x | v x ≤ j}) (fun x => w x ≤ j), filter_filter,
      filter_filter, crossing]
    exact congrArg _ (congrArg card (filter_congr fun x _ => by omega))
  have h2 := split t s
  have h3 := split s t
  have h4 : #{x | s x ≤ j ∧ t x ≤ j} = #{x | t x ≤ j ∧ s x ≤ j} :=
    congrArg card (filter_congr fun x _ => and_comm)
  omega

/-- (U): a table gives `D * c_(k-1) ≤ P_k`, with everything multiplied by the scale of the table. -/
theorem upper_of_table {T : Table} {k : ℕ} (hT : T.ValidAt k) (hlow : T.low = false) (hk : 2 ≤ k)
    (hn : 5 * k + 3 ≤ Fintype.card ι) (hf : ∀ i x, flip i (flip i x) = x) (ht : FlipScore flip IsConst t)
    (hs : FlipScore flip IsConst s) :
    T.factor * crossing t s (k - 1) ≤ T.scale * ∑ x with t x = k, ((s x - k : ℕ) : ℤ) := by
  have h := hT.sum_cap_nonneg hk hn hf ht hs
  have hshift : T.shift = 0 := by simp [Table.shift, hlow]
  rw [hshift] at h
  have h1 : ∑ x with t x + 0 ≤ k ∧ k ≤ s x, T.cap (k - 0 - t x) (s x - k) =
      ∑ x, ((if t x = k then T.scale * ((s x - k : ℕ) : ℤ) else 0) -
        if t x ≤ k - 1 ∧ k - 1 + 1 ≤ s x then T.factor else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [Table.cap, hlow]
    rcases lt_trichotomy (t x) k with h2 | h2 | h2
    · by_cases h3 : k ≤ s x
      · simp [h3, h2.le, h2.ne, show k - t x ≠ 0 by omega, show t x ≤ k - 1 by omega,
          show k - 1 + 1 ≤ s x by omega]
      · simp [h3, h2.ne, show ¬ k - 1 + 1 ≤ s x by omega]
    · by_cases h3 : k ≤ s x
      · simp [h3, h2, show ¬ k ≤ k - 1 by omega]
      · simp [h3, h2, show ¬ k ≤ k - 1 by omega, show s x - k = 0 by omega]
    · simp [show ¬ t x ≤ k by omega, show ¬ t x ≤ k - 1 by omega, h2.ne']
  rw [h1, sum_sub_distrib, ← sum_filter, ← sum_filter, ← mul_sum, sum_const, nsmul_eq_mul, ← crossing] at h
  linarith

/-- (L'): what remains of (L) after equation (1). -/
def LowerCondition (t s : Ω → ℕ) (k : ℕ) : Prop :=
  ∑ x with t x = k, (k - 1 - s x) ≤ #{x | k + 1 ≤ t x ∧ s x + 1 ≤ k}

/-- (L') from a table; the roles of the two trees are exchanged. -/
theorem lower_of_table {T : Table} {k : ℕ} (hT : T.ValidAt k) (hlow : T.low = true) (hscale : 0 < T.scale)
    (hk : 2 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι) (hf : ∀ i x, flip i (flip i x) = x)
    (ht : FlipScore flip IsConst t) (hs : FlipScore flip IsConst s) : LowerCondition t s k := by
  have h := hT.sum_cap_nonneg hk hn hf hs ht
  have hshift : T.shift = 1 := by simp [Table.shift, hlow]
  rw [hshift] at h
  have h1 : ∑ x with s x + 1 ≤ k ∧ k ≤ t x, T.cap (k - 1 - s x) (t x - k) =
      ∑ x, ((if k + 1 ≤ t x ∧ s x + 1 ≤ k then T.scale else 0) -
        if t x = k then T.scale * ((k - 1 - s x : ℕ) : ℤ) else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [Table.cap, hlow]
    rcases lt_trichotomy (t x) k with h2 | h2 | h2
    · simp [show ¬ k ≤ t x by omega, h2.ne, show ¬ k + 1 ≤ t x by omega]
    · by_cases h3 : s x + 1 ≤ k
      · simp [h3, h2]
      · simp [h3, h2, show k - 1 - s x = 0 by omega]
    · by_cases h3 : s x + 1 ≤ k
      · simp [h3, h2.le, h2.ne', show t x - k ≠ 0 by omega, show k + 1 ≤ t x by omega]
      · simp [h3, h2.ne']
  rw [h1, sum_sub_distrib, ← sum_filter, ← sum_filter, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have h2 : T.scale * ((∑ x with t x = k, (k - 1 - s x) : ℕ) : ℤ) ≤
      T.scale * (#{x | k + 1 ≤ t x ∧ s x + 1 ≤ k} : ℤ) := by push_cast; linarith
  exact_mod_cast le_of_mul_le_mul_left h2 hscale

/-- The flow lemma for sets of characters: one step up on the first tree, at most one on the second. -/
theorem flow_step (hf : ∀ i x, flip i (flip i x) = x) (ht : FlipScore flip IsConst t)
    (hs : FlipScore flip IsConst s) {w c d : ℕ} (hw : 1 ≤ w) (hn : 4 * w + 2 ≤ Fintype.card ι) :
    (#{x | t x = w ∧ s x + c ≤ d} : ℚ) * ((Fintype.card ι - 2 * w) / (2 * w + 2)) ≤
      #{x | t x = w + 1 ∧ s x + c ≤ d + 1} := by
  set g : Ω → ℚ := fun x => if t x = w ∧ s x + c ≤ d then 1 else 0 with hg
  have h1 := ht.sum_received hf g fun x hx => by
    have : t x = w ∧ s x + c ≤ d := by by_contra h; exact hx (by simp [hg, h])
    omega
  have hn' : 4 * (w : ℚ) + 2 ≤ Fintype.card ι := by exact_mod_cast hn
  have hw' : (0 : ℚ) ≤ w := Nat.cast_nonneg _
  have h2 : ∀ y, received flip t g y ≤
      if t y = w + 1 ∧ s y + c ≤ d + 1 then (2 * w + 2 : ℚ) / (Fintype.card ι - 2 * w) else 0 := by
    intro y
    split_ifs with hy
    · have := ht.received_le hf (g := g) (y := y) zero_le_one
        (fun i _ => by simp only [hg]; split_ifs <;> norm_num) (by omega) (by omega)
      refine this.trans (le_of_eq ?_)
      rw [hy.1]; push_cast; congr 1 <;> ring
    · refine le_of_eq (sum_eq_zero fun i hi => ?_)
      have hi := (mem_filter.1 hi).2
      have h3 := hs.le_flip hf i y
      have : ¬ (t (flip i y) = w ∧ s (flip i y) + c ≤ d) := by omega
      simp [hg, this]
  have h3 := sum_le_sum fun y (_ : y ∈ univ) => h2 y
  have h4 : ∑ x, g x = #{x | t x = w ∧ s x + c ≤ d} := by simp only [hg, sum_boole]
  rw [h1, h4, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (by linarith)] at h3
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  exact h3

/-- A sum of a falling sequence is at most the weighted sum of its first terms, if the weights are at least 1
and large enough in total. -/
theorem sum_le_weighted_sum {a w : ℕ → ℚ} (ha : Antitone a) (ha0 : ∀ j, 0 ≤ a j) {J K : ℕ}
    (hw : ∀ j < J, 1 ≤ w j) (hK : (K : ℚ) ≤ ∑ j ∈ range J, w j) :
    ∑ r ∈ range K, a r ≤ ∑ j ∈ range J, w j * a j := by
  have h1 : ∑ j ∈ range J, a j ≤ ∑ j ∈ range J, w j * a j :=
    sum_le_sum fun j hj => le_mul_of_one_le_left (ha0 j) (hw j (mem_range.1 hj))
  rcases le_total K J with h | h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => ha0 j).trans h1
  · have h2 : ∑ r ∈ range K, a r ≤ ∑ j ∈ range J, a j + (K - J) * a J := by
      rw [← sum_range_add_sum_Ico a h]
      have := sum_le_card_nsmul (Ico J K) a (a J) fun r hr => ha (mem_Ico.1 hr).1
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at this
      linarith
    have h3 : ∑ j ∈ range J, (w j - 1) * a J ≤ ∑ j ∈ range J, (w j - 1) * a j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ha (mem_range.1 hj).le)
        (by have := hw j (mem_range.1 hj); linarith)
    rw [← sum_mul, sum_sub_distrib] at h3
    simp only [sub_mul, one_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h3
    have h4 := mul_le_mul_of_nonneg_right hK (ha0 J)
    linarith

/-- (L') from the numerical condition (L*). -/
theorem lower_of_sumCondition {k : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι)
    (hf : ∀ i x, flip i (flip i x) = x) (ht : FlipScore flip IsConst t) (hs : FlipScore flip IsConst s)
    (hsum : SumCondition k) : LowerCondition t s k := by
  classical
  obtain ⟨J, hJ, hsum⟩ := hsum
  have hn' : 5 * (k : ℚ) + 3 ≤ Fintype.card ι := by exact_mod_cast hn
  -- `a r` is `a_(r+1)` in the paper
  set a : ℕ → ℚ := fun r => #{x | t x = k ∧ s x + (r + 2) ≤ k} with ha
  -- `j` steps of the flow lemma
  have hchain : ∀ c j, j ≤ J → (#{x | t x = k ∧ s x + c ≤ k} : ℚ) * ∏ i ∈ range j, ratio k i ≤
      #{x | t x = k + j ∧ s x + c ≤ k + j} := by
    intro c j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := flow_step hf ht hs (w := k + j) (c := c) (d := k + j) (by omega) (by omega)
      have h3 := one_le_ratio (show 4 * j ≤ k + 1 by omega)
      have h4 : ratio k j ≤ (Fintype.card ι - 2 * ((k + j : ℕ) : ℚ)) / (2 * ((k + j : ℕ) : ℚ) + 2) := by
        rw [ratio]
        push_cast
        rw [show (2 * (k : ℚ) + 2 * j + 2) = 2 * (k + j) + 2 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [prod_range_succ, ← mul_assoc]
      calc _ ≤ (#{x | t x = k + j ∧ s x + c ≤ k + j} : ℚ) * ratio k j :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
        _ ≤ _ := h2
  have hb : ∀ j < J, (∏ i ∈ range (j + 1), ratio k i) * a j ≤ #{x | t x = k + (j + 1) ∧ s x + 1 ≤ k} := by
    intro j hj
    rw [mul_comm]
    refine (hchain (j + 2) (j + 1) hj).trans (le_of_eq ?_)
    exact congrArg _ (congrArg card (filter_congr fun x _ => by omega))
  have hanti : Antitone a := fun r r' h => by
    simp only [ha]
    exact_mod_cast card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      omega
  have hw : ∀ j < J, 1 ≤ ∏ i ∈ range (j + 1), ratio k i := fun j hj => by
    refine Finset.prod_induction _ (fun q : ℚ => 1 ≤ q) (fun p q hp hq => ?_) le_rfl fun i hi => ?_
    · exact one_le_mul_of_one_le_of_one_le hp hq
    · exact one_le_ratio (by have := mem_range.1 hi; omega)
  have h1 := sum_le_weighted_sum hanti (fun _ => Nat.cast_nonneg _) (K := k - 2) hw
    (by rw [Nat.cast_sub hk]; push_cast; linarith)
  have h2 := h1.trans (sum_le_sum fun j hj => hb j (mem_range.1 hj))
  -- both sides count what they should
  have h3 : ∑ x with t x = k, (k - 1 - s x) = ∑ r ∈ range (k - 2), #{x | t x = k ∧ s x + (r + 2) ≤ k} := by
    simp only [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have hpos : s x ≠ 0 := fun h0 => by
        have := (ht.eq_zero_iff x).2 ((hs.eq_zero_iff x).1 h0)
        omega
      rw [← card_filter]
      have : (range (k - 2)).filter (fun r => t x = k ∧ s x + (r + 2) ≤ k) = range (k - 1 - s x) := by
        ext r
        simp only [mem_filter, mem_range]
        omega
      rw [this, card_range]
    · simp [hx]
  have h4 : ∑ j ∈ range J, #{x | t x = k + (j + 1) ∧ s x + 1 ≤ k} ≤ #{x | k + 1 ≤ t x ∧ s x + 1 ≤ k} := by
    rw [← card_biUnion]
    · refine card_le_card fun x hx => ?_
      simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hx ⊢
      omega
    · intro i _ j _ hij
      refine disjoint_left.2 fun x hx hx' => hij ?_
      simp only [mem_filter, mem_univ, true_and] at hx hx'
      omega
  rw [LowerCondition, h3]
  refine le_trans ?_ h4
  simp only [ha] at h2
  exact_mod_cast h2

/-- (L) in the form (L') for all `k ≥ 2`. -/
theorem lowerCondition {k : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι)
    (hf : ∀ i x, flip i (flip i x) = x) (ht : FlipScore flip IsConst t) (hs : FlipScore flip IsConst s) :
    LowerCondition t s k := by
  by_cases h : k ∈ exceptions
  · have key : ∀ {T : Table}, T.okAt k = true → T.low = true → 0 < T.scale → LowerCondition t s k :=
      fun h1 h2 h3 => lower_of_table (Table.validAt_of_okAt h1) h2 h3 hk hn hf ht hs
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact key Tables.lower6_ok rfl (by decide)
    · exact key Tables.lower8_ok rfl (by decide)
    · exact key Tables.lower9_ok rfl (by decide)
    · exact key Tables.lower10_ok rfl (by decide)
    · exact key Tables.lower11_ok rfl (by decide)
    · exact key Tables.lower12_ok rfl (by decide)
    · exact key Tables.lower13_ok rfl (by decide)
    · exact key Tables.lower14_ok rfl (by decide)
    · exact key Tables.lower15_ok rfl (by decide)
    · exact key Tables.lower16_ok rfl (by decide)
    · exact key Tables.lower17_ok rfl (by decide)
    · exact key Tables.lower18_ok rfl (by decide)
    · exact key Tables.lower19_ok rfl (by decide)
    · exact key Tables.lower20_ok rfl (by decide)
    · exact key Tables.lower21_ok rfl (by decide)
    · exact key Tables.lower22_ok rfl (by decide)
    · exact key Tables.lower25_ok rfl (by decide)
    · exact key Tables.lower26_ok rfl (by decide)
  · exact lower_of_sumCondition hk hn hf ht hs (sumCondition h)

/-- (U) for all `k ≥ 2`: if some character crosses the level `k - 1`, then `c_(k-1) < P_k`. -/
theorem crossing_lt {k : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι)
    (hf : ∀ i x, flip i (flip i x) = x) (ht : FlipScore flip IsConst t) (hs : FlipScore flip IsConst s)
    (hc : 0 < crossing t s (k - 1)) : crossing t s (k - 1) < ∑ x with t x = k, (s x - k) := by
  have key : ∀ {T : Table}, T.ValidAt k → T.low = false → 0 < T.scale → T.scale < T.factor →
      crossing t s (k - 1) < ∑ x with t x = k, (s x - k) := by
    intro T h1 h2 h3 h4
    have h5 := upper_of_table h1 h2 hk hn hf ht hs
    have h6 : (0 : ℤ) < crossing t s (k - 1) := by exact_mod_cast hc
    have h7 := lt_of_lt_of_le (mul_lt_mul_of_pos_right h4 h6) h5
    exact_mod_cast lt_of_mul_lt_mul_left h7 h3.le
  rcases le_or_gt 7 k with h | h
  · exact key (Table.validAt_of_okFrom Tables.upperAll_ok h) rfl (by decide) (by decide)
  · interval_cases k
    · exact key (Table.validAt_of_okAt Tables.upper2_ok) rfl (by decide) (by decide)
    · exact key (Table.validAt_of_okAt Tables.upper3_ok) rfl (by decide) (by decide)
    · exact key (Table.validAt_of_okAt Tables.upper4_ok) rfl (by decide) (by decide)
    · exact key (Table.validAt_of_okAt Tables.upper5_ok) rfl (by decide) (by decide)
    · exact key (Table.validAt_of_okAt Tables.upper6_ok) rfl (by decide) (by decide)

namespace TwoScores

variable (h : TwoScores flip IsConst t s)
include h

/-- On every level `j` with `1 ≤ j < k` some character crosses. -/
theorem crossing_pos {k : ℕ} (hn : 5 * k + 3 ≤ Fintype.card ι) {j : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) :
    0 < crossing t s j := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨x, h1, h2⟩ := h.exists_split
    exact card_pos.2 ⟨x, by simp [h1, h2]⟩
  | succ j hj ih =>
    have h1 := crossing_lt (k := j + 1) (by omega) (by omega) h.flip_flip h.left h.right (ih (by omega))
    obtain ⟨x, hx, h2⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h1))
    have hx := (mem_filter.1 hx).2
    exact card_pos.2 ⟨x, by simp only [mem_filter, mem_univ, true_and]; omega⟩

/-- (L): `N_k ≤ c_(k-1)`. -/
theorem sum_le_crossing {k : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι) :
    ∑ x with t x = k, (k - s x) ≤ crossing t s (k - 1) := by
  classical
  have h1 := lowerCondition hk hn h.flip_flip h.left h.right
  rw [LowerCondition] at h1
  have h2 : crossing t s (k - 1) = #{x | t x = k ∧ s x + 1 ≤ k} + #{x | k + 1 ≤ t x ∧ s x + 1 ≤ k} := by
    rw [crossing_comm h.card_eq, crossing, ← card_union_of_disjoint]
    · refine congrArg card (ext fun x => ?_)
      simp only [mem_union, mem_filter, mem_univ, true_and]
      omega
    · refine disjoint_left.2 fun x hx hx' => ?_
      simp only [mem_filter, mem_univ, true_and] at hx hx'
      omega
  have h3 : ∑ x with t x = k, (k - s x) =
      #{x | t x = k ∧ s x + 1 ≤ k} + ∑ x with t x = k, (k - 1 - s x) := by
    rw [← filter_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  omega

/-- **Theorem 1 of `schranke-5k/BEWEIS.md`, counting part.** Let `t` and `s` be two scores with the properties in
`TwoScores`, and `n` the number of leaves. For `k ≥ 1` and `n ≥ 5k + 3` the sum of `s` over all characters with
`t = k` is larger than the sum of `t`. -/
theorem sum_lt_sum {k : ℕ} (hk : 1 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι) :
    ∑ x with t x = k, t x < ∑ x with t x = k, s x := by
  have key : ∑ x with t x = k, (k - s x) < ∑ x with t x = k, (s x - k) := by
    rcases hk.eq_or_lt with rfl | hk
    · have h1 : ∑ x with t x = 1, (1 - s x) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hx := (mem_filter.1 hx).2
        have : s x ≠ 0 := fun h0 => by
          have := (h.left.eq_zero_iff x).2 ((h.right.eq_zero_iff x).1 h0)
          omega
        omega
      obtain ⟨x, h2, h3⟩ := h.exists_split
      rw [h1]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, by simp [h2], by omega⟩
    · exact (h.sum_le_crossing hk hn).trans_lt
        (crossing_lt hk hn h.flip_flip h.left h.right (h.crossing_pos hn (by omega) (by omega)))
  have h1 : ∑ x with t x = k, (s x + (k - s x)) = ∑ x with t x = k, (t x + (s x - k)) :=
    sum_congr rfl fun x hx => by have := (mem_filter.1 hx).2; omega
  rw [sum_add_distrib, sum_add_distrib] at h1
  omega

end TwoScores

end Parsimony
