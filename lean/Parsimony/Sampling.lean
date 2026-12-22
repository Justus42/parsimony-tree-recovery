module

public import Parsimony.SampleGrowth
public import Parsimony.TreeCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# How many randomly drawn characters suffice

`m` characters are drawn independently and uniformly from `A_k(T)`, with replacement. So all `m`-tuples of members of
`A_k(T)` are equally likely, and the probability of an event is the number of its tuples divided by the number of all.

`PhyloTree.one_sub_le_winProb` is Theorem 2 of `stichproben/BEWEIS.md`: for `k ≥ 1`, `n ≥ 16k² + 8k` and
`m ≥ (32/9) k 4 ^ (k-1) (2n-3) (2 ln (2n) + ln (2/δ))`, the tree `T` is the unique maximum parsimony tree of the
sample with probability at least `1 - δ`.
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset

universe u

section Defs

variable {X : Type u}

/-- `T` is the unique maximum parsimony tree of the sample `x 0, …, x (m-1)`: every tree that is not the same has a
larger sum of scores. A character that was drawn twice counts twice. -/
def WinsSample (T : PhyloTree X) {m : ℕ} (x : Fin m → Character X) : Prop :=
  ∀ T' : PhyloTree X, ¬ T.Same T' → ∑ j, T.score (x j) < ∑ j, T'.score (x j)

variable [Fintype X]

/-- All possible samples: the `m`-tuples of characters from `A_k(T)`. -/
noncomputable def samples (T : PhyloTree X) (k m : ℕ) : Finset (Fin m → Character X) :=
  Fintype.piFinset fun _ => T.alignment k

open Classical in
/-- The probability that `T` wins, if `m` characters are drawn independently and uniformly from `A_k(T)`: the number of
samples that `T` wins, divided by the number of all samples. -/
noncomputable def winProb (T : PhyloTree X) (k m : ℕ) : ℝ :=
  #{x ∈ T.samples k m | T.WinsSample x} / #(T.samples k m)

end Defs

variable {X : Type u}

/-- The same tree has the same scores. -/
theorem Same.score_le {T S : PhyloTree X} (h : T.Same S) (f : Character X) : S.score f ≤ T.score f := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_score f
  have hext : S.IsExtension f fun v => g (φ.symm v) := fun x => by
    change g (φ.symm (S.leaf x)) = f x
    rw [← hφ, RelIso.symm_apply_apply, hg]
  refine (PhyloTree.score_le hext).trans (hc ▸ ?_)
  rw [changes, changes]
  refine (Set.ncard_le_ncard (t := Sym2.map φ '' T.changeSet g) ?_ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  rintro _ ⟨u, v, rfl, huv, hne⟩
  exact ⟨s(φ.symm u, φ.symm v), mem_changeSet.2 ⟨φ.symm.map_adj_iff.2 huv, hne⟩, by simp⟩

theorem Same.symm {T S : PhyloTree X} (h : T.Same S) : S.Same T := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, fun x => by rw [← hφ, RelIso.symm_apply_apply]⟩

theorem Same.score_eq {T S : PhyloTree X} (h : T.Same S) (f : Character X) : T.score f = S.score f :=
  le_antisymm (h.symm.score_le f) (h.score_le f)

variable [Fintype X]

/-- Trees with the same characters of score at most 1 are the same. -/
theorem same_of_splits_eq (hX : 2 ≤ Fintype.card X) {T S : PhyloTree X} (h : T.splits = S.splits) : T.Same S := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  exact same_of_score_one n T S hn fun f hf => mem_splits.1 (h ▸ mem_splits.2 hf.le)

section Pair

variable [DecidableEq X] (T S : PhyloTree X)

theorem atLeast_one_two : T.atLeast S 1 2 = #(T.splits \ S.splits) := by
  rw [atLeast]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_splits]
  have := score_eq_zero_congr T S f
  omega

variable {T S}

omit [DecidableEq X] in
theorem two_le_card_missing (hX : 2 ≤ Fintype.card X) (h : ¬ T.Same S) : 2 ≤ #(T.splits \ S.splits) := by
  classical
  obtain ⟨f, h1, h2⟩ := exists_score_one_two_le hX h
  have hf : f ∈ T.splits \ S.splits := by simp only [mem_sdiff, mem_splits]; omega
  have hf' : (fun x => !f x) ∈ T.splits \ S.splits := by
    refine mem_sdiff.2 ⟨T.isSplitFamily_splits.not_mem (mem_sdiff.1 hf).1, fun h => (mem_sdiff.1 hf).2 ?_⟩
    simpa using S.isSplitFamily_splits.not_mem h
  have hne : f ≠ fun x => !f x := fun e => by
    obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have := congrFun e x
    simp at this
  rw [← card_pair hne]
  refine card_le_card fun g hg => ?_
  rcases mem_insert.1 hg with rfl | e
  · exact hf
  · rwa [mem_singleton.1 e]

/-- The exponential weight of a character with scores `k` on `T` and `s` on `S`. -/
noncomputable def expWeight (k s : ℕ) : ℝ := Real.exp (-(min ((s : ℝ) - k) 1 / k))

theorem exp_chord {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp u ≤ 1 + 7 / 4 * u ∧ Real.exp (-u) ≤ 1 - 5 / 8 * u := by
  have key : ∀ c : ℝ, Real.exp (u * c) ≤ (1 - u) + u * Real.exp c := fun c => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ c) (by linarith : 0 ≤ 1 - u) h0 (by ring)
    simpa using this
  have h2 := key 1
  have h3 := key (-1)
  have h4 := Real.exp_one_lt_d9
  have h5 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num; linarith
  rw [mul_one] at h2
  rw [mul_neg, mul_one] at h3
  constructor <;> nlinarith

theorem expWeight_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    expWeight k s ≤ 1 - 5 / 8 / k * (if k + 1 ≤ s then 1 else 0) + 7 / 4 / k * ((k - s : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [expWeight]
  rcases Nat.lt_or_ge k s with h | h
  · have h1 : (k : ℝ) + 1 ≤ s := by exact_mod_cast h
    rw [min_eq_right (by linarith), ite_eq_left (Nat.succ_le_of_lt h), Nat.sub_eq_zero_of_le h.le]
    refine (exp_chord (by positivity) ((div_le_one hk0).2 hk1)).2.trans (le_of_eq ?_)
    push_cast; ring
  · have h1 : (s : ℝ) ≤ k := by exact_mod_cast h
    rw [min_eq_left (by linarith), ite_eq_right (by omega), Nat.cast_sub h,
      show -(((s : ℝ) - k) / k) = (k - s) / k by ring]
    refine (exp_chord (div_nonneg (by linarith) hk0.le) ((div_le_one hk0).2 (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))).1.trans
      (le_of_eq ?_)
    ring

/-- **Step (c).** The mean of the exponential weights. -/
theorem sum_expWeight_le {k : ℕ} (hk : 1 ≤ k) (hn : 16 * k ^ 2 + 8 * k ≤ Fintype.card X) :
    ∑ f ∈ T.alignment k, expWeight k (S.score f) ≤ #(T.alignment k) - 3 / 8 / k * T.atLeast S k (k + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := sum_le_sum fun f (_ : f ∈ T.alignment k) => expWeight_le hk (S.score f)
  have h2 : ∑ f ∈ T.alignment k, (if k + 1 ≤ S.score f then (1 : ℝ) else 0) = T.atLeast S k (k + 1) := by
    rw [sum_boole, atLeast]; congr 2; ext f; simp
  have h3 : 7 * ∑ f ∈ T.alignment k, ((k - S.score f : ℕ) : ℝ) ≤ T.atLeast S k (k + 1) := by
    exact_mod_cast T.loss_le S hk hn
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h2, sum_const, nsmul_eq_mul, mul_one] at h1
  refine h1.trans ?_
  have h4 : 7 / 4 / (k : ℝ) * ∑ f ∈ T.alignment k, ((k - S.score f : ℕ) : ℝ) ≤ 1 / 4 / k * T.atLeast S k (k + 1) := by
    rw [show 7 / 4 / (k : ℝ) * ∑ f ∈ T.alignment k, ((k - S.score f : ℕ) : ℝ) =
      1 / 4 / k * (7 * ∑ f ∈ T.alignment k, ((k - S.score f : ℕ) : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 5 / 8 / (k : ℝ) * T.atLeast S k (k + 1) =
      3 / 8 / k * T.atLeast S k (k + 1) + 1 / 4 / k * T.atLeast S k (k + 1) := by ring
  linarith

/-- The exponent for one tree that lacks `r` splits, one character and `n` leaves. -/
noncomputable def rate (n k : ℕ) : ℝ := 9 / (32 * k * 4 ^ (k - 1) * (2 * n - 3))

/-- The mean of the exponential weights, for a tree that misses `q ≥ 2r` characters. -/
theorem sum_expWeight_le_exp {k r : ℕ} (hk : 1 ≤ k) (hn : 16 * k ^ 2 + 8 * k ≤ Fintype.card X)
    (hr : 2 * r ≤ #(T.splits \ S.splits)) :
    ∑ f ∈ T.alignment k, expWeight k (S.score f) ≤ #(T.alignment k) * Real.exp (-(rate (Fintype.card X) k * r)) := by
  have hX : 2 ≤ Fintype.card X := by nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine (sum_expWeight_le hk hn).trans ?_
  have h1 := T.growth_gain S hX (k - 1) (by rw [Nat.sub_add_cancel hk]; nlinarith)
  rw [T.atLeast_one_two, Nat.sub_add_cancel hk, show k - 1 + 2 = k + 1 by omega, ← T.card_alignment_eq_layer hX] at h1
  have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  rw [hc] at h1
  set n := Fintype.card X
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hX
  have hn' : (16 * k ^ 2 + 8 * k : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (3 / 4 : ℝ) ≤ 1 - 4 * ((k : ℝ) ^ 2 - 1) / n := by
    have : 4 * ((k : ℝ) ^ 2 - 1) / n ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h3 : (2 * r : ℝ) ≤ #(T.splits \ S.splits) := by exact_mod_cast hr
  set A : ℝ := (#(T.alignment k) : ℝ)
  set g : ℝ := (T.atLeast S k (k + 1) : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have h4 : 3 / 4 * (2 * r) * A ≤ 4 ^ (k - 1) * g * (2 * (2 * n - 3)) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by linarith)) hA) h1
  have hN : (0 : ℝ) < 2 * n - 3 := by linarith
  have h5 : A * (rate n k * r) ≤ 3 / 8 / k * g := by
    have hP : (0 : ℝ) < 4 ^ (k - 1) := by positivity
    rw [rate, show A * (9 / (32 * k * 4 ^ (k - 1) * (2 * n - 3)) * r) =
      3 / 8 / k * (3 / 4 * (2 * r) * A / (4 ^ (k - 1) * (2 * (2 * n - 3)))) by field_simp; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(rate n k * r))) hA
  linarith

/-- **One other tree.** The number of samples on which `S` is at least as good as `T`. -/
theorem card_samples_le {k r : ℕ} (hk : 1 ≤ k) (hn : 16 * k ^ 2 + 8 * k ≤ Fintype.card X)
    (hr : 2 * r ≤ #(T.splits \ S.splits)) (m : ℕ) :
    (#{x ∈ T.samples k m | ∑ j, S.score (x j) ≤ ∑ j, T.score (x j)} : ℝ) ≤
      #(T.samples k m) * Real.exp (-(m * rate (Fintype.card X) k)) ^ r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (#{x ∈ T.samples k m | ∑ j, S.score (x j) ≤ ∑ j, T.score (x j)} : ℝ) ≤
      ∑ x ∈ T.samples k m, ∏ j, expWeight k (S.score (x j)) := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · have hx' : ∀ j, T.score (x j) = k := fun j => mem_alignment.1 (Fintype.mem_piFinset.1 hx j)
      simp only [expWeight]
      rw [← Real.exp_sum, Real.one_le_exp_iff, sum_neg_distrib, ← Finset.sum_div, neg_nonneg]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hk0.le
      have h2 : ∑ j, ((S.score (x j) : ℝ) - k) ≤ 0 := by
        have : (∑ j, (S.score (x j) : ℝ)) ≤ ∑ j, (T.score (x j) : ℝ) := by exact_mod_cast h
        simp only [hx'] at this
        rw [sum_sub_distrib]; linarith
      exact (sum_le_sum fun j _ => min_le_left _ _).trans h2
    · exact prod_nonneg fun j _ => (Real.exp_pos _).le
  refine h1.trans ?_
  rw [samples, sum_prod_piFinset (T.alignment k) fun _ f => expWeight k (S.score f), prod_const, card_univ, Fintype.card_fin,
    Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ (sum_nonneg fun f _ => (Real.exp_pos _).le) (sum_expWeight_le_exp hk hn hr) m).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  push_cast
  congr 2; ring

end Pair

/-- The number of samples that `T` does not win: sum over all other trees, sorted by the number of missing splits. -/
theorem card_not_wins_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k) (hn : 16 * k ^ 2 + 8 * k ≤ Fintype.card X) (m : ℕ)
    [DecidablePred fun x : Fin m → Character X => T.WinsSample x] {b : ℝ} (hb : b ≤ 1 / 2)
    (h : (2 * Fintype.card X : ℝ) ^ 2 * Real.exp (-(m * rate (Fintype.card X) k)) ≤ b) :
    (#{x ∈ T.samples k m | ¬ T.WinsSample x} : ℝ) ≤ #(T.samples k m) * (2 * b) := by
  classical
  have hX : 2 ≤ Fintype.card X := by nlinarith
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_of_le' hX
  set E := Real.exp (-(m * rate (Fintype.card X) k)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- one representative for every family of splits
  let I : Finset (Finset (Character X)) := univ.filter fun F => ∃ S : PhyloTree X, S.splits = F ∧ ¬ T.Same S
  have hI : ∀ F ∈ I, ∃ S : PhyloTree X, S.splits = F ∧ ¬ T.Same S := fun F hF => (mem_filter.1 hF).2
  have : Nonempty (PhyloTree X) := ⟨T⟩
  choose! S hS hne using hI
  let Bad : Finset (Character X) → Finset (Fin m → Character X) := fun F =>
    (T.samples k m).filter fun x => ∑ j, (S F).score (x j) ≤ ∑ j, T.score (x j)
  let r : Finset (Character X) → ℕ := fun F => #(T.splits \ F) / 2
  have hcover : ((T.samples k m).filter fun x => ¬ T.WinsSample x) ⊆ I.biUnion Bad := by
    intro x hx
    obtain ⟨hx, hw⟩ := mem_filter.1 hx
    simp only [WinsSample, not_forall, not_lt] at hw
    obtain ⟨S', h1, h2⟩ := hw
    have hF : S'.splits ∈ I := mem_filter.2 ⟨mem_univ _, S', rfl, h1⟩
    have hs := same_of_splits_eq hX (hS _ hF)
    refine mem_biUnion.2 ⟨_, hF, mem_filter.2 ⟨hx, ?_⟩⟩
    rwa [sum_congr rfl fun j _ => hs.score_eq (x j)]
  have hBad : ∀ F ∈ I, (#(Bad F) : ℝ) ≤ #(T.samples k m) * E ^ r F := fun F hF =>
    card_samples_le hk hn (by rw [hS F hF]; exact Nat.mul_div_le _ _) m
  have hr : ∀ F ∈ I, r F ∈ Icc 1 (#T.splits) := fun F hF => by
    have h1 := two_le_card_missing hX (hne F hF)
    rw [hS F hF] at h1
    have h2 := card_le_card (sdiff_subset (s := T.splits) (t := F))
    rw [mem_Icc]; simp only [r]; omega
  have hclose : ∀ j, #{F ∈ I | r F = j} ≤ (2 * Fintype.card X) ^ (2 * j) := fun j => by
    refine (card_le_card fun F hF => ?_).trans (T.card_close_le m₀ hm₀ j)
    obtain ⟨hF', rfl⟩ := mem_filter.1 hF
    refine mem_close.2 ⟨hS F hF' ▸ (S F).isSplitFamily_splits, ?_⟩
    have := Nat.lt_div_mul_add (a := #(T.splits \ F)) (b := 2) (by norm_num)
    simp only [r]; omega
  have hb0 : 0 ≤ b := le_trans (by positivity) h
  have h1 : ∑ F ∈ I, E ^ r F ≤ 2 * b := by
    rw [← sum_fiberwise_of_maps_to hr]
    calc ∑ j ∈ Icc 1 (#T.splits), ∑ F ∈ I with r F = j, E ^ r F
        ≤ ∑ j ∈ Icc 1 (#T.splits), b ^ j := sum_le_sum fun j _ => by
          rw [sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2], sum_const, nsmul_eq_mul]
          have h2 : (#{F ∈ I | r F = j} : ℝ) ≤ (2 * Fintype.card X) ^ (2 * j) := by exact_mod_cast hclose j
          calc _ ≤ (2 * Fintype.card X : ℝ) ^ (2 * j) * E ^ j := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = ((2 * Fintype.card X : ℝ) ^ 2 * E) ^ j := by rw [pow_mul, ← mul_pow]
            _ ≤ b ^ j := pow_le_pow_left₀ (by positivity) h j
      _ = b * ∑ i ∈ range (#T.splits), b ^ i := by
          rw [mul_sum, show Icc 1 (#T.splits) = Ico 1 (#T.splits + 1) from rfl, sum_Ico_eq_sum_range]
          exact sum_congr rfl fun i _ => by rw [pow_add, pow_one]
      _ ≤ b * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hb0
          exact (sum_le_sum fun i _ => pow_le_pow_left₀ hb0 hb i).trans (sum_geometric_two_le _)
      _ = 2 * b := by ring
  calc (#{x ∈ T.samples k m | ¬ T.WinsSample x} : ℝ) ≤ ∑ F ∈ I, (#(Bad F) : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ F ∈ I, #(T.samples k m) * E ^ r F := sum_le_sum hBad
    _ = #(T.samples k m) * ∑ F ∈ I, E ^ r F := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- **Theorem 2.** Let `T` be a binary phylogenetic tree with `n` leaves, `k ≥ 1`, `n ≥ 16k² + 8k` and `0 < δ ≤ 1`. If
`m ≥ (32/9) k 4 ^ (k-1) (2n-3) (2 ln (2n) + ln (2/δ))` characters are drawn independently and uniformly from `A_k(T)`,
then `T` is the unique maximum parsimony tree of the sample with probability at least `1 - δ`. -/
theorem one_sub_le_winProb (T : PhyloTree X) {k m : ℕ} {δ : ℝ} (hk : 1 ≤ k)
    (hn : 16 * k ^ 2 + 8 * k ≤ Fintype.card X) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hm : 32 / 9 * k * 4 ^ (k - 1) * (2 * Fintype.card X - 3) * (2 * Real.log (2 * Fintype.card X) + Real.log (2 / δ)) ≤ m) :
    1 - δ ≤ T.winProb k m := by
  classical
  have hX : 2 ≤ Fintype.card X := by nlinarith
  have hn0 : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < 2 * Fintype.card X - 3 := by linarith
  have h1 : 2 * Real.log (2 * Fintype.card X) + Real.log (2 / δ) ≤ m * rate (Fintype.card X) k := by
    rw [rate, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have h2 : (2 * Fintype.card X : ℝ) ^ 2 * Real.exp (-(m * rate (Fintype.card X) k)) ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) (by positivity)).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity), Real.exp_neg, mul_comm (2 : ℝ) (Real.log _),
      Real.exp_mul, Real.exp_log (by positivity)]
    norm_cast
    field_simp
  have h3 := T.card_not_wins_le hk hn m (by linarith) h2
  rw [show 2 * (δ / 2) = δ by ring] at h3
  have h4 : (#{x ∈ T.samples k m | T.WinsSample x} : ℝ) + #{x ∈ T.samples k m | ¬ T.WinsSample x} = #(T.samples k m) := by
    exact_mod_cast card_filter_add_card_filter_not _
  have hpos : (0 : ℝ) < #(T.samples k m) := by
    have : 0 < (T.alignment k).card := by
      rw [T.card_alignment_eq_layer hX]; exact layer_pos (by nlinarith)
    have h5 : 0 < #(T.samples k m) := by
      rw [samples, Fintype.card_piFinset]; exact prod_pos fun _ _ => this
    exact_mod_cast h5
  rw [winProb, le_div_iff₀ hpos]
  linarith

end Parsimony.PhyloTree
