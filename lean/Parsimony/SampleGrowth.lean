module

public import Parsimony.Distribution
public import Parsimony.Flip
public import Parsimony.Layers
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# How many characters with score `k` tell two trees apart, if `n ≥ 16k² + 8k`

`atLeast T S j c` counts the characters with score `j` on `T` and at least `c` on `S`.

* `growth_gain`: the characters with `T.score f = k < S.score f` are at least the fraction
  `(3/4) q / (4 ^ (k-1) * 2 (2n-3))` of `A_k(T)`, where `q` is their number for `k = 1`.
* `loss_le`: what `S` saves on `A_k(T)` is at most a seventh of the number of these characters.

Steps (a) and (b) of the proof of Theorem 2 in `stichproben/BEWEIS.md`, section 4.
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] (T S : PhyloTree X)

/-- Counting the flips that raise the score on `T`, from both ends. -/
theorem card_mul_le_of_flips (hX : 2 ≤ Fintype.card X) {P Q : Finset (Character X)} {j a : ℕ}
    (hP : ∀ f ∈ P, T.score f = j) (hQ : ∀ f ∈ Q, T.score f = j + 1)
    (ha : ∀ f ∈ P, a ≤ #{i | T.score (flip f i) = T.score f + 1 ∧ flip f i ∈ Q}) :
    a * #P ≤ 2 * (j + 1) * #Q := by
  classical
  have := card_mul_le_card_mul (s := P) (t := Q) (m := a) (n := 2 * (j + 1)) (fun f g => ∃ i, flip f i = g)
    (fun f hf => (ha f hf).trans ?_) (fun g hg => ?_)
  · rw [mul_comm a, mul_comm (2 * (j + 1))]; exact this
  · refine card_le_card_of_injOn (flip f) (fun i hi => ?_) (flip_injective f).injOn
    have hi := (mem_filter.1 (mem_coe.1 hi)).2
    exact mem_coe.2 (mem_filter.2 ⟨hi.2, i, rfl⟩)
  · have h1 : #(bipartiteBelow (fun f g => ∃ i, flip f i = g) P g) ≤ T.down g := by
      refine (card_le_card (t := (univ.filter fun i => T.score (flip g i) + 1 = T.score g).image (flip g)) ?_).trans
        card_image_le
      intro f hf
      obtain ⟨hf', i, rfl⟩ := mem_filter.1 hf
      refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, flip_flip f i⟩
      rw [flip_flip, hP f hf', hQ _ hg]
    have h2 := T.down_le (f := g) hX
    rw [hQ g hg] at h2
    exact h1.trans h2

theorem card_not_up_le (hX : 2 ≤ Fintype.card X) (f : Character X) :
    #{i | ¬ T.score (flip f i) = T.score f + 1} ≤ 4 * T.score f := by
  have h1 := T.card_add_down_le (f := f) hX
  have h2 := card_filter_add_card_filter_not (s := univ) fun i => T.score (flip f i) = T.score f + 1
  rw [card_univ] at h2
  rw [up] at h1
  omega

/-- Flips that raise the score on `T` and have a property that few leaves lack. -/
theorem card_le_card_up_and (hX : 2 ≤ Fintype.card X) (f : Character X) (p : X → Prop) [DecidablePred p] {b : ℕ}
    (hp : #{i | ¬ p i} ≤ b) : Fintype.card X ≤ #{i | T.score (flip f i) = T.score f + 1 ∧ p i} + 4 * T.score f + b := by
  have h1 := T.card_not_up_le hX f
  have h2 := card_filter_add_card_filter_not (s := univ) fun i => T.score (flip f i) = T.score f + 1 ∧ p i
  have h3 : #{i | ¬ (T.score (flip f i) = T.score f + 1 ∧ p i)} ≤
      #{i | ¬ T.score (flip f i) = T.score f + 1} + #{i | ¬ p i} := by
    refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    tauto
  rw [card_univ] at h2
  omega

/-- The number of characters with score `j` on `T` and at least `c` on `S`. -/
noncomputable def atLeast (j c : ℕ) : ℕ := #{f : Character X | T.score f = j ∧ c ≤ S.score f}

/-- One change more on both trees. -/
theorem atLeast_raise (hX : 2 ≤ Fintype.card X) (j : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    (Fintype.card X - 4 * j - 4 * c) * T.atLeast S j c ≤ 2 * (j + 1) * T.atLeast S (j + 1) (c + 1) := by
  refine T.card_mul_le_of_flips hX (fun f hf => (mem_filter.1 hf).2.1) (fun f hf => (mem_filter.1 hf).2.1) fun f hf => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hf
  have key : ∀ p : X → Prop, ∀ [DecidablePred p], (∀ i, p i → c + 1 ≤ S.score (flip f i)) → #{i | ¬ p i} ≤ 4 * c →
      Fintype.card X - 4 * j - 4 * c ≤ #{i | T.score (flip f i) = T.score f + 1 ∧
        flip f i ∈ univ.filter fun f => T.score f = j + 1 ∧ c + 1 ≤ S.score f} := by
    intro p _ h3 h4
    have h5 := T.card_le_card_up_and hX f p h4
    have h6 : #{i | T.score (flip f i) = T.score f + 1 ∧ p i} ≤ #{i | T.score (flip f i) = T.score f + 1 ∧
        flip f i ∈ univ.filter fun f => T.score f = j + 1 ∧ c + 1 ≤ S.score f} :=
      card_le_card fun i hi => by
        obtain ⟨-, h7, h8⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨mem_univ _, h7, mem_filter.2 ⟨mem_univ _, by omega, h3 i h8⟩⟩
    omega
  rcases (by omega : S.score f = c ∨ S.score f = c + 1 ∨ c + 2 ≤ S.score f) with h | h | h
  · exact key (fun i => S.score (flip f i) = S.score f + 1) (fun i hi => by omega)
      ((S.card_not_up_le hX f).trans (by omega))
  · refine key (fun i => ¬ S.score (flip f i) + 1 = S.score f) (fun i hi => ?_) ?_
    · have := S.score_le_score_flip f i; omega
    · have := S.down_le (f := f) hX
      simp only [not_not]
      rw [down] at this
      omega
  · refine key (fun _ => True) (fun i _ => ?_) (by simp)
    have := S.score_le_score_flip f i; omega

/-- One change more on `T`, no change less on `S`. -/
theorem atLeast_keep (hX : 2 ≤ Fintype.card X) (j c : ℕ) :
    (Fintype.card X - 4 * j - 2 * c) * T.atLeast S j c ≤ 2 * (j + 1) * T.atLeast S (j + 1) c := by
  refine T.card_mul_le_of_flips hX (fun f hf => (mem_filter.1 hf).2.1) (fun f hf => (mem_filter.1 hf).2.1) fun f hf => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hf
  have key : ∀ p : X → Prop, ∀ [DecidablePred p], (∀ i, p i → c ≤ S.score (flip f i)) → #{i | ¬ p i} ≤ 2 * c →
      Fintype.card X - 4 * j - 2 * c ≤ #{i | T.score (flip f i) = T.score f + 1 ∧
        flip f i ∈ univ.filter fun f => T.score f = j + 1 ∧ c ≤ S.score f} := by
    intro p _ h3 h4
    have h5 := T.card_le_card_up_and hX f p h4
    have h6 : #{i | T.score (flip f i) = T.score f + 1 ∧ p i} ≤ #{i | T.score (flip f i) = T.score f + 1 ∧
        flip f i ∈ univ.filter fun f => T.score f = j + 1 ∧ c ≤ S.score f} :=
      card_le_card fun i hi => by
        obtain ⟨-, h7, h8⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨mem_univ _, h7, mem_filter.2 ⟨mem_univ _, by omega, h3 i h8⟩⟩
    omega
  rcases (by omega : S.score f = c ∨ c + 1 ≤ S.score f) with h | h
  · refine key (fun i => ¬ S.score (flip f i) + 1 = S.score f) (fun i hi => ?_) ?_
    · have := S.score_le_score_flip f i; omega
    · have := S.down_le (f := f) hX
      simp only [not_not]
      rw [down] at this
      omega
  · refine key (fun _ => True) (fun i _ => ?_) (by simp)
    have := S.score_le_score_flip f i; omega

theorem layer_one {n : ℕ} (hn : 2 ≤ n) : (layer n 1 : ℝ) = 2 * (2 * n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : layer (m + 2) 1 = 2 * (2 * m + 1) := by
    simp only [layer, Nat.choose_one_right]; omega
  rw [this]; push_cast; ring

/-- **Step (a).** The gain on `A_k(T)`, compared with `k = 1`. -/
theorem growth_gain (hX : 2 ≤ Fintype.card X) (j : ℕ) (hj : 4 * (j + 1) * (j + 1) ≤ Fintype.card X) :
    (1 - 4 * (((j : ℝ) + 1) ^ 2 - 1) / Fintype.card X) * T.atLeast S 1 2 * layer (Fintype.card X) (j + 1) ≤
      4 ^ j * T.atLeast S (j + 1) (j + 2) * (2 * (2 * Fintype.card X - 3)) := by
  set n := Fintype.card X with hn
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hX
  have hc : (0 : ℝ) < 2 * (2 * n - 3) := by linarith
  induction j with
  | zero => rw [zero_add, layer_one hX]; simp
  | succ j ih =>
    have ih := ih (le_trans (by nlinarith) hj)
    have hj' : (4 * (j + 2) * (j + 2) : ℝ) ≤ n := by exact_mod_cast hj
    have h1 := T.atLeast_raise S hX (j + 1) (c := j + 2) (by omega)
    rw [← hn] at h1
    have h1' : ((n : ℝ) - (8 * j + 12)) * T.atLeast S (j + 1) (j + 2) ≤ 2 * (j + 2) * T.atLeast S (j + 2) (j + 3) := by
      have h2 : n - 4 * (j + 1) - 4 * (j + 2) = n - (8 * j + 12) := by omega
      have h3 : 8 * j + 12 ≤ n := by nlinarith
      rw [h2] at h1
      have h1 : ((n - (8 * j + 12) : ℕ) : ℝ) * T.atLeast S (j + 1) (j + 2) ≤
          2 * (j + 1 + 1) * T.atLeast S (j + 1 + 1) (j + 2 + 1) := by exact_mod_cast h1
      rw [Nat.cast_sub h3] at h1
      push_cast at h1
      linarith
    have h2 : ((j : ℝ) + 2) * layer n (j + 2) ≤ 2 * n * layer n (j + 1) := by
      have := succ_mul_layer_le (n := n) (by omega) (j + 1)
      have : ((j + 1 + 1 : ℕ) : ℝ) * layer n (j + 1 + 1) ≤ 2 * n * layer n (j + 1) := by exact_mod_cast this
      push_cast at this
      linarith
    push_cast
    set q : ℝ := (T.atLeast S 1 2 : ℝ)
    set A : ℝ := (T.atLeast S (j + 1) (j + 2) : ℝ)
    set B : ℝ := (T.atLeast S (j + 1 + 1) (j + 1 + 2) : ℝ) with hB
    set l : ℝ := (layer n (j + 1) : ℝ)
    set l' : ℝ := (layer n (j + 1 + 1) : ℝ)
    have hq : 0 ≤ q := Nat.cast_nonneg _
    have hl : 0 ≤ l := Nat.cast_nonneg _
    have hnp : (0 : ℝ) < n := by linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    set u : ℝ := 1 - 4 * (((j : ℝ) + 1) ^ 2 - 1) / n
    set w : ℝ := 1 - 4 * (((j : ℝ) + 1 + 1) ^ 2 - 1) / n
    have hun : u * n = n - 4 * (((j : ℝ) + 1) ^ 2 - 1) := by simp only [u]; field_simp
    have hwn : w * n = n - 4 * (((j : ℝ) + 1 + 1) ^ 2 - 1) := by simp only [w]; field_simp
    have hw0 : 0 ≤ w := by
      have : 0 ≤ w * n := by rw [hwn]; nlinarith
      exact nonneg_of_mul_nonneg_left this hnp
    -- the losses add up
    have h3 : w * n ≤ u * (n - (8 * j + 12)) := by
      have : 0 ≤ (1 - u) := by
        have : 0 ≤ (1 - u) * n := by rw [sub_mul, hun]; nlinarith
        exact nonneg_of_mul_nonneg_left this hnp
      have h4 : 0 ≤ (1 - u) * (8 * j + 12) := mul_nonneg this (by linarith)
      nlinarith
    have hd : (0 : ℝ) ≤ n - (8 * j + 12) := by nlinarith
    have hP : (0 : ℝ) < 4 ^ j := by positivity
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < j + 2)
    calc (j + 2) * (w * q * l') = w * q * ((j + 2) * l') := by ring
      _ ≤ w * q * (2 * n * l) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw0 hq)
      _ = 2 * (w * n) * (q * l) := by ring
      _ ≤ 2 * (u * (n - (8 * j + 12))) * (q * l) := by gcongr
      _ = 2 * (n - (8 * j + 12)) * (u * q * l) := by ring
      _ ≤ 2 * (n - (8 * j + 12)) * (4 ^ j * A * (2 * (2 * n - 3))) := by gcongr
      _ = 2 * 4 ^ j * (2 * (2 * n - 3)) * ((n - (8 * j + 12)) * A) := by ring
      _ ≤ 2 * 4 ^ j * (2 * (2 * n - 3)) * (2 * (j + 2) * B) := by gcongr
      _ = (j + 2) * (4 ^ (j + 1) * B * (2 * (2 * n - 3))) := by ring

/-- The characters below the threshold on one tree and not on the other are equally many in both directions. -/
theorem card_swap (k : ℕ) : #{f : Character X | k ≤ T.score f ∧ S.score f < k} =
    #{f : Character X | T.score f < k ∧ k ≤ S.score f} := by
  have low : ∀ T : PhyloTree X, #{f : Character X | T.score f < k} = ∑ j ∈ range k, (T.alignment j).card := fun T => by
    rw [← card_biUnion fun a _ b _ hab => disjoint_left.2 fun f h1 h2 => hab ((mem_alignment.1 h1).symm.trans (mem_alignment.1 h2))]
    congr 1; ext f; simp
  have h1 : #{f : Character X | T.score f < k} = #{f : Character X | S.score f < k} := by
    rw [low, low]; exact sum_congr rfl fun j _ => card_alignment_eq T S j
  have h2 := card_filter_add_card_filter_not (s := univ.filter fun f : Character X => T.score f < k) fun f => S.score f < k
  have h3 := card_filter_add_card_filter_not (s := univ.filter fun f : Character X => S.score f < k) fun f => T.score f < k
  simp only [filter_filter, not_lt] at h2 h3
  have h4 : #{f : Character X | T.score f < k ∧ S.score f < k} = #{f : Character X | S.score f < k ∧ T.score f < k} := by
    congr 1; ext f; simp [and_comm]
  have h5 : #{f : Character X | k ≤ T.score f ∧ S.score f < k} = #{f : Character X | S.score f < k ∧ k ≤ T.score f} := by
    congr 1; ext f; simp [and_comm]
  omega

/-- **Step (b).** What `S` saves on `A_k(T)`. -/
theorem loss_le {k : ℕ} (hk : 1 ≤ k) (hn : 16 * k ^ 2 + 8 * k ≤ Fintype.card X) :
    7 * ∑ f ∈ T.alignment k, (k - S.score f) ≤ T.atLeast S k (k + 1) := by
  have hX : 2 ≤ Fintype.card X := by nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set K := m + 1 with hK
  have hK0 : 0 < 2 * K := by omega
  have step : ∀ j, j < m → 8 * K * T.atLeast S j K ≤ T.atLeast S (j + 1) K := fun j hj => by
    have h1 := T.atLeast_keep S hX j K
    have h2 : 16 * K ^ 2 ≤ Fintype.card X - 4 * j - 2 * K := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hK0
    calc 2 * K * (8 * K * T.atLeast S j K) = 16 * K ^ 2 * T.atLeast S j K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h1
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have top : 8 * K * T.atLeast S m K ≤ T.atLeast S K (K + 1) := by
    have h1 := T.atLeast_raise S hX m (c := K) (by omega)
    have h2 : 16 * K ^ 2 ≤ Fintype.card X - 4 * m - 4 * K := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hK0
    calc 2 * K * (8 * K * T.atLeast S m K) = 16 * K ^ 2 * T.atLeast S m K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h1
  have sum : ∀ j, j ≤ m → (8 * K - 1) * ∑ i ∈ range (j + 1), T.atLeast S i K ≤ 8 * K * T.atLeast S j K := by
    intro j
    induction j with
    | zero => intro _; rw [sum_range_one]; exact Nat.mul_le_mul_right _ (by omega)
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := step j (by omega)
      rw [sum_range_succ, mul_add]
      have h3 : (8 * K - 1) * T.atLeast S (j + 1) K + T.atLeast S (j + 1) K = 8 * K * T.atLeast S (j + 1) K := by
        rw [← Nat.succ_mul]; congr 1
      omega
  have h1 : ∑ i ∈ range K, T.atLeast S i K = #{f : Character X | T.score f < K ∧ K ≤ S.score f} := by
    simp only [atLeast]
    rw [← card_biUnion fun a _ b _ hab => disjoint_left.2 fun f h1 h2 => hab
      ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)]
    congr 1; ext f; simp
  have h2 : ∑ f ∈ T.alignment K, (K - S.score f) ≤ K * #{f : Character X | K ≤ T.score f ∧ S.score f < K} := by
    calc ∑ f ∈ T.alignment K, (K - S.score f)
        ≤ ∑ f ∈ T.alignment K, if K ≤ T.score f ∧ S.score f < K then K else 0 := sum_le_sum fun f hf => by
          rw [mem_alignment] at hf
          split_ifs with h
          · omega
          · have : ¬ S.score f < K := fun h' => h ⟨hf.ge, h'⟩
            omega
      _ ≤ ∑ f : Character X, if K ≤ T.score f ∧ S.score f < K then K else 0 := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [T.card_swap S, ← h1] at h2
  have h3 := (sum m le_rfl).trans top
  rw [← hK] at h3
  set M := ∑ i ∈ range K, T.atLeast S i K
  refine Nat.le_of_mul_le_mul_left (?_ : (8 * K - 1) * _ ≤ (8 * K - 1) * _) (by omega)
  calc (8 * K - 1) * (7 * ∑ f ∈ T.alignment K, (K - S.score f)) ≤ (8 * K - 1) * (7 * (K * M)) := by gcongr
    _ = 7 * K * ((8 * K - 1) * M) := by ring
    _ ≤ (8 * K - 1) * T.atLeast S K (K + 1) := Nat.mul_le_mul (by omega) h3

end Parsimony.PhyloTree
