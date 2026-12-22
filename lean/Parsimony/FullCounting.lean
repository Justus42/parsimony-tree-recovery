module

public import Parsimony.Counting
public import Parsimony.FullTablesA
public import Parsimony.FullTablesB
public import Parsimony.FullTablesC

/-!
# The counting argument for `4n ≥ 17k + 48`

`TwoScores.sum_lt_sum_of_leafBound_le`: whenever two scores `t`, `s` on the same characters satisfy the facts listed in
`TwoScores` and the bound (D) with its additional 1, then the sum of `s` over all characters with `t = k` is larger than
the sum of `t`, for every `k ≥ 1` and `n ≥ leafBound k`.

Paper proof: `schranke-4-25k/BEWEIS.md`, section 4.
-/

@[expose] public section

namespace Parsimony

open Finset

/-- The bounds for `k = 0, 1, …, 27`. -/
def smallBounds : List ℕ :=
  [0, 2, 11, 16, 21, 26, 31, 35, 40, 45, 50, 54, 58, 63, 68, 73, 77, 82, 86, 90, 94, 99, 103, 107, 112, 116, 121, 125]

/-- So many leaves are enough: `n_k` for `k ≤ 27`, and `(17k + 48) / 4`, rounded up, for larger `k`. -/
def leafBound (k : ℕ) : ℕ := if k < 28 then smallBounds.getD k 0 else (17 * k + 51) / 4

theorem leafBound_mono : Monotone leafBound := by
  have h1 : ∀ k < 28, ∀ j ≤ k, smallBounds.getD j 0 ≤ smallBounds.getD k 0 := by decide
  have h2 : ∀ k < 28, smallBounds.getD k 0 ≤ 125 := by decide
  intro j k hjk
  unfold leafBound
  split_ifs with h3 h4 h4
  · exact h1 k h4 j hjk
  · have := h2 j h3; omega
  · omega
  · omega

theorem leafBound_le_of_seventeen {k n : ℕ} (hk : 1 ≤ k) (hn : 17 * k + 48 ≤ 4 * n) : leafBound k ≤ n := by
  have h1 : ∀ k < 28, 1 ≤ k → 4 * smallBounds.getD k 0 ≤ 17 * k + 48 := by decide
  unfold leafBound
  split_ifs with h
  · have := h1 k h hk; omega
  · omega

theorem leafBound_le_of_nine {k n : ℕ} (hk : 1 ≤ k) (hn : 9 * k + 10 ≤ 2 * n) : leafBound k ≤ n := by
  have h1 : ∀ k < 28, 1 ≤ k → 2 * smallBounds.getD k 0 ≤ 9 * k + 11 := by decide
  unfold leafBound
  split_ifs with h
  · have := h1 k h hk; omega
  · omega

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {flip : ι → Ω → Ω} {IsConst : Ω → Prop} {t s : Ω → ℕ}

/-- As both trees have equally many characters of every score, a function of the score has the same sum. -/
theorem sum_level_eq (h : ∀ m, #{x | t x = m} = #{x | s x = m}) (g : ℕ → ℤ) : ∑ x, g (t x) = ∑ x, g (s x) := by
  have key : ∀ (v : Ω → ℕ) (N : ℕ), (∀ x, v x < N) → ∑ x, g (v x) = ∑ m ∈ range N, (#{x | v x = m} : ℤ) * g m := by
    intro v N hN
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range N) (g := v) fun x _ => mem_range.2 (hN x)]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  have hle : ∀ (v : Ω → ℕ) x, v x ≤ ∑ y, v y := fun v x =>
    single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [key t (∑ y, t y + ∑ y, s y + 1) fun x => by have := hle t x; omega,
    key s (∑ y, t y + ∑ y, s y + 1) fun x => by have := hle s x; omega]
  exact sum_congr rfl fun m _ => by rw [h m]

/-- A table gives `ε * c_(k-1) ≤ Σ (s - k)`, summed over the characters with `t = k`, multiplied by its scale. -/
theorem FullTable.eps_mul_crossing_le {T : FullTable} (hT : T.ok = true) {k : ℕ} (hk : T.Covers k)
    (hn : T.p * k + T.q ≤ 4 * Fintype.card ι) (h : TwoScores flip IsConst t s) (ht : FlipScore.Sharp flip IsConst t)
    (hs : FlipScore.Sharp flip IsConst s) :
    T.eps * crossing t s (k - 1) ≤ T.scale * ∑ x with t x = k, ((s x : ℤ) - k) := by
  have hk0 : 0 < k := by have := (passed_of_ok hT).first; have := hk.1; omega
  have h1 := (fullValid_of_ok hT hk hn).sum_cap_nonneg h.flip_flip h.left h.right ht hs
  rw [← mul_sum] at h1
  have h2 := nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hk0)
  have h3 : 0 ≤ ∑ x with t x ≠ 0, T.capacity k (t x) (s x) := by exact_mod_cast h2
  have h4 : ∑ x with t x ≠ 0, T.capacity k (t x) (s x) = ∑ x, T.capacity k (t x) (s x) := by
    refine sum_filter_of_ne fun x _ hx h0 => hx ?_
    rw [h0, (h.right.eq_zero_iff x).2 ((h.left.eq_zero_iff x).1 h0)]
    simp [capacity, hk0.ne, hk0.ne']
  rw [h4] at h3
  simp only [capacity, sum_sub_distrib, sum_add_distrib] at h3
  rw [sum_level_eq h.card_eq fun m => T.level (T.index k m), ← sum_filter, ← sum_filter, ← mul_sum, sum_const,
    nsmul_eq_mul] at h3
  have h5 : crossing t s (k - 1) = #{x | t x < k ∧ k ≤ s x} :=
    congrArg card (filter_congr fun x _ => by omega)
  rw [h5]
  linarith

/-- The heart of the counting argument: if some character crosses the level `k - 1`, then the sum of `s` over the
characters with `t = k` is larger than the sum of `t`. -/
theorem sum_sub_pos {k : ℕ} (hk : 2 ≤ k) (hn : leafBound k ≤ Fintype.card ι) (h : TwoScores flip IsConst t s)
    (ht : FlipScore.Sharp flip IsConst t) (hs : FlipScore.Sharp flip IsConst s) (hc : 0 < crossing t s (k - 1)) :
    0 < ∑ x with t x = k, ((s x : ℤ) - k) := by
  have key : ∀ {T : FullTable}, T.ok = true → T.Covers k → T.p * k + T.q ≤ 4 * Fintype.card ι → 0 < T.eps →
      0 < T.scale → 0 < ∑ x with t x = k, ((s x : ℤ) - k) := by
    intro T h1 h2 h3 h4 h5
    have h6 := T.eps_mul_crossing_le h1 h2 h3 h ht hs
    exact pos_of_mul_pos_right ((mul_pos h4 (by exact_mod_cast hc)).trans_le h6) h5.le
  unfold leafBound at hn
  split_ifs at hn with h28
  · interval_cases k
    · exact key FullTables.at2_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at3_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at4_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at5_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at6_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at7_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at8_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at9_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at10_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at11_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at12_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at13_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at14_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at15_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at16_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at17_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at18_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at19_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at20_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at21_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at22_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at23_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at24_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at25_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at26_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
    · exact key FullTables.at27_ok ⟨le_rfl, .inr le_rfl⟩ (Nat.mul_le_mul_left 4 hn) (by decide) (by decide)
  · have h1 : 17 * k + 48 ≤ 4 * Fintype.card ι := by omega
    rcases (by omega : k ≤ 44 ∨ 45 ≤ k ∧ k ≤ 55 ∨ 56 ≤ k ∧ k ≤ 80 ∨ 81 ≤ k ∧ k ≤ 121 ∨ 122 ≤ k) with
      h2 | h2 | h2 | h2 | h2
    · exact key FullTables.from28_ok ⟨not_lt.1 h28, .inr h2⟩ h1 (by decide) (by decide)
    · exact key FullTables.from45_ok ⟨h2.1, .inr h2.2⟩ h1 (by decide) (by decide)
    · exact key FullTables.from56_ok ⟨h2.1, .inr h2.2⟩ h1 (by decide) (by decide)
    · exact key FullTables.from81_ok ⟨h2.1, .inr h2.2⟩ h1 (by decide) (by decide)
    · exact key FullTables.from122_ok ⟨h2, .inl rfl⟩ h1 (by decide) (by decide)

namespace TwoScores

variable (h : TwoScores flip IsConst t s)
include h

/-- On every level `j` with `1 ≤ j < k` some character crosses. -/
theorem crossing_pos_of_leafBound_le (ht : FlipScore.Sharp flip IsConst t) (hs : FlipScore.Sharp flip IsConst s)
    {k : ℕ} (hn : leafBound k ≤ Fintype.card ι) {j : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) : 0 < crossing t s j := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨x, h1, h2⟩ := h.exists_split
    exact card_pos.2 ⟨x, by simp [h1, h2]⟩
  | succ j hj ih =>
    have h1 := sum_sub_pos (k := j + 1) (by omega) ((leafBound_mono (by omega)).trans hn) h ht hs (ih (by omega))
    obtain ⟨x, hx, h2⟩ := exists_lt_of_sum_lt (s := ({x | t x = j + 1} : Finset Ω)) (f := fun _ => (0 : ℤ))
      (g := fun x => (s x : ℤ) - (j + 1 : ℕ)) (by simpa using h1)
    have hx := (mem_filter.1 hx).2
    exact card_pos.2 ⟨x, by simp only [mem_filter, mem_univ, true_and]; omega⟩

/-- **The theorem of `schranke-4-25k/BEWEIS.md`, counting part.** For `k ≥ 1` and `n ≥ leafBound k` the sum of `s` over
all characters with `t = k` is larger than the sum of `t`. -/
theorem sum_lt_sum_of_leafBound_le (ht : FlipScore.Sharp flip IsConst t) (hs : FlipScore.Sharp flip IsConst s)
    {k : ℕ} (hk : 1 ≤ k) (hn : leafBound k ≤ Fintype.card ι) :
    ∑ x with t x = k, t x < ∑ x with t x = k, s x := by
  have key : 0 < ∑ x with t x = k, ((s x : ℤ) - k) := by
    rcases hk.eq_or_lt with rfl | hk
    · obtain ⟨x, h1, h2⟩ := h.exists_split
      refine sum_pos' (fun y hy => ?_) ⟨x, by simp [h1], by push_cast; omega⟩
      have hy := (mem_filter.1 hy).2
      have : s y ≠ 0 := fun h0 => by
        have := (h.left.eq_zero_iff y).2 ((h.right.eq_zero_iff y).1 h0)
        omega
      push_cast; omega
    · exact sum_sub_pos hk hn h ht hs (h.crossing_pos_of_leafBound_le ht hs hn (by omega) (by omega))
  have h1 : ∑ x with t x = k, ((s x : ℤ) - k) = ((∑ x with t x = k, s x : ℕ) : ℤ) - (∑ x with t x = k, t x : ℕ) := by
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  omega

end TwoScores

end Parsimony
