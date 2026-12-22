module

public import Parsimony.Flow

/-!
# One balance for the whole sum

The balance lemma of `schranke-4-25k/BEWEIS.md`, section 4. Every character that is not constant belongs to the
class `(t, s)` of its two scores. A class puts the charge `l + a·Δt + b·Δs` on each recolouring, sends `f` to
characters with larger `t` and `h` to characters with larger `s`. If the inequalities in `FullValid` hold, then the
capacities of all characters that are not constant sum to at least 0.

Unlike `Balance.lean` this uses the bound (D) with the additional 1 of `FlipScore.Sharp`, all classes instead of a
quarter of them, and both flows at once.
-/

@[expose] public section

namespace Parsimony

open Finset

/-- The additional 1 in the bound (D): it is there if `n > 4v`. -/
def bonus (n v : ℕ) : ℚ := if 4 * v < n then 1 else 0

/-- The bound (D) with an additional 1: `u - d ≥ n - 4v + 1` if `n > 4v`. -/
def FlipScore.Sharp {Ω ι : Type*} [Fintype ι] (flip : ι → Ω → Ω) (IsConst : Ω → Prop) (v : Ω → ℕ) : Prop :=
  ∀ x, ¬ IsConst x → 4 * v x < Fintype.card ι → Fintype.card ι + down flip v x + 1 ≤ up flip v x + 4 * v x

/-- The conditions of the balance lemma for `n` leaves. `F` and `H` bound what one sender sends to the class, `φ v`
bounds the share `2v / (n + 2 - 2v)` that arrives. -/
structure FullValid (n : ℕ) (l a b f h cap F H : ℕ → ℕ → ℚ) (φ : ℕ → ℚ) : Prop where
  l_nonpos : ∀ t s, 1 ≤ t → 1 ≤ s → l t s ≤ 0
  a_nonneg : ∀ t s, 1 ≤ t → 1 ≤ s → 0 ≤ a t s
  b_nonneg : ∀ t s, 1 ≤ t → 1 ≤ s → 0 ≤ b t s
  f_nonneg : ∀ t s, 1 ≤ t → 1 ≤ s → 0 ≤ f t s
  h_nonneg : ∀ t s, 1 ≤ t → 1 ≤ s → 0 ≤ h t s
  F_nonneg : ∀ t s, 0 ≤ F t s
  H_nonneg : ∀ t s, 0 ≤ H t s
  /-- (P): there and back carry together at most 0, for the four kinds of steps. -/
  pair_s : ∀ t s, 1 ≤ t → 1 ≤ s → l t s + l t (s + 1) + (b t s - b t (s + 1)) ≤ 0
  pair_t : ∀ t s, 1 ≤ t → 1 ≤ s → l t s + l (t + 1) s + (a t s - a (t + 1) s) ≤ 0
  pair_ts : ∀ t s, 1 ≤ t → 1 ≤ s →
    l t s + l (t + 1) (s + 1) + (a t s - a (t + 1) (s + 1)) + (b t s - b (t + 1) (s + 1)) ≤ 0
  pair_st : ∀ t s, 1 ≤ t → 1 ≤ s →
    l t (s + 1) + l (t + 1) s + (a t (s + 1) - a (t + 1) s) - (b t (s + 1) - b (t + 1) s) ≤ 0
  /-- (F): who sends something has enough receivers. -/
  flow_f : ∀ t s, 1 ≤ t → 1 ≤ s → 0 < f t s → 4 * t + 2 ≤ n
  flow_h : ∀ t s, 1 ≤ t → 1 ≤ s → 0 < h t s → 4 * s + 2 ≤ n
  le_F : ∀ t s s', 1 ≤ t → 1 ≤ s → 1 ≤ s' → s ≤ s' + 1 → s' ≤ s + 1 → f t s' ≤ F (t + 1) s
  le_H : ∀ t t' s, 1 ≤ t → 1 ≤ t' → 1 ≤ s → t ≤ t' + 1 → t' ≤ t + 1 → h t' s ≤ H t (s + 1)
  rate_F : ∀ t s, 1 ≤ t → 1 ≤ s → 0 < F t s → 4 * t ≤ n + 2 ∧ (2 * t : ℚ) ≤ φ t * (n + 2 - 2 * t)
  rate_H : ∀ t s, 1 ≤ t → 1 ≤ s → 0 < H t s → 4 * s ≤ n + 2 ∧ (2 * s : ℚ) ≤ φ s * (n + 2 - 2 * s)
  /-- (B) -/
  balance : ∀ t s, 1 ≤ t → 1 ≤ s →
    0 ≤ cap t s + f t s + h t s + (n * l t s + a t s * (n - 4 * t + bonus n t) + b t s * (n - 4 * s + bonus n s))
      - F t s * φ t - H t s * φ s

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {flip : ι → Ω → Ω} {IsConst : Ω → Prop} {t s : Ω → ℕ}

omit [Fintype Ω] in
/-- The bound (D) with the additional 1, for the sum of all changes. -/
theorem FlipScore.card_sub_add_bonus_le_sum {v : Ω → ℕ} (h : FlipScore flip IsConst v)
    (h' : FlipScore.Sharp flip IsConst v) (hf : ∀ i x, flip i (flip i x) = x) {x : Ω} (hx : v x ≠ 0) :
    (Fintype.card ι : ℚ) - 4 * v x + bonus (Fintype.card ι) (v x) ≤ ∑ i, ((v (flip i x) : ℚ) - v x) := by
  unfold bonus
  split_ifs with hn
  · rw [h.sum_sub hf]
    have := h' x (by rwa [← h.eq_zero_iff]) hn
    have : (Fintype.card ι : ℚ) + down flip v x + 1 ≤ up flip v x + 4 * v x := by exact_mod_cast this
    linarith
  · simpa using h.card_sub_le_sum hf hx

omit [Fintype Ω] in
/-- What a character receives, if its class receives at most `M` from each sender. -/
theorem FlipScore.received_le_rate {v : Ω → ℕ} (h : FlipScore flip IsConst v)
    (hf : ∀ i x, flip i (flip i x) = x) {g : Ω → ℚ} (hg0 : ∀ x, v x = 0 → g x = 0) {y : Ω} (hy : v y ≠ 0) {M φ : ℚ}
    (hM : 0 ≤ M) (hg : ∀ i, v (flip i y) + 1 = v y → g (flip i y) ≤ M)
    (hr : 0 < M → 4 * v y ≤ Fintype.card ι + 2 ∧ (2 * v y : ℚ) ≤ φ * (Fintype.card ι + 2 - 2 * v y)) :
    received flip v g y ≤ M * φ := by
  have hle : ∀ M' : ℚ, (∀ i, v (flip i y) + 1 = v y → g (flip i y) ≤ M') → M' = 0 → received flip v g y ≤ 0 := by
    intro M' h1 h2
    refine sum_nonpos fun i hi => div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
    simpa [h2] using h1 i (mem_filter.1 hi).2
  rcases hM.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact hle M hg h0.symm
  obtain ⟨h1, h2⟩ := hr h0
  have h1' : 4 * (v y : ℚ) ≤ Fintype.card ι + 2 := by exact_mod_cast h1
  have hpos : (1 : ℚ) ≤ v y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
  have hD : (0 : ℚ) < Fintype.card ι + 2 - 2 * v y := by linarith
  have hφ : (2 * v y : ℚ) / (Fintype.card ι + 2 - 2 * v y) ≤ φ := (div_le_iff₀ hD).2 h2
  by_cases h3 : v y = 1
  · refine (hle 0 (fun i hi => (hg0 _ (by omega)).le) rfl).trans (mul_nonneg hM (le_trans ?_ hφ))
    exact div_nonneg (by linarith) hD.le
  · refine (h.received_le hf hM hg (by omega) h1).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hφ hM

/-- The **balance lemma** for all classes. -/
theorem FullValid.sum_cap_nonneg {l a b f h cap F H : ℕ → ℕ → ℚ} {φ : ℕ → ℚ}
    (V : FullValid (Fintype.card ι) l a b f h cap F H φ) (hf : ∀ i x, flip i (flip i x) = x)
    (ht : FlipScore flip IsConst t) (hs : FlipScore flip IsConst s) (ht' : FlipScore.Sharp flip IsConst t)
    (hs' : FlipScore.Sharp flip IsConst s) : 0 ≤ ∑ x with t x ≠ 0, cap (t x) (s x) := by
  have hts : ∀ x, t x = 0 ↔ s x = 0 := fun x => (ht.eq_zero_iff x).trans (hs.eq_zero_iff x).symm
  have hpos : ∀ x, t x ≠ 0 → 1 ≤ t x ∧ 1 ≤ s x := fun x hx => by have := hts x; omega
  -- first sum: the charges
  have hcharge := sum_charge_nonpos hf (fun x => t x ≠ 0)
    (fun x i => l (t x) (s x) + a (t x) (s x) * ((t (flip i x) : ℚ) - t x) +
      b (t x) (s x) * ((s (flip i x) : ℚ) - s x))
    (by
      intro x i hx hy
      obtain ⟨h1, h2⟩ := hpos x hx
      obtain ⟨h3, h4⟩ := hpos _ hy
      have h7 := ht.flip_le i x
      have h8 := ht.le_flip hf i x
      have h9 := hs.flip_le i x
      have h10 := hs.le_flip hf i x
      rw [hf]
      generalize t (flip i x) = t' at *
      generalize s (flip i x) = s' at *
      generalize t x = t at *
      generalize s x = s at *
      rcases (by omega : t' = t ∨ t' = t + 1 ∨ t = t' + 1) with rfl | rfl | rfl <;>
        rcases (by omega : s' = s ∨ s' = s + 1 ∨ s = s' + 1) with rfl | rfl | rfl
      · have := V.l_nonpos t' s' h1 h2; linarith
      · have := V.pair_s t' s h1 h2; push_cast; linarith
      · have := V.pair_s t' s' h1 h4; push_cast; linarith
      · have := V.pair_t t s' h1 h2; push_cast; linarith
      · have := V.pair_ts t s h1 h2; push_cast; linarith
      · have := V.pair_st t s' h1 h4; push_cast; linarith
      · have := V.pair_t t' s' h3 h2; push_cast; linarith
      · have := V.pair_st t' s h3 h2; push_cast; linarith
      · have := V.pair_ts t' s' h3 h4; push_cast; linarith)
    (by
      intro x i hx hy
      obtain ⟨h1, h2⟩ := hpos x hx
      have hy : t (flip i x) = 0 := by simpa using hy
      have hy' := (hts _).1 hy
      have h8 := ht.le_flip hf i x
      have h10 := hs.le_flip hf i x
      rw [hy, hy', show t x = 1 by omega, show s x = 1 by omega]
      have h3 := V.l_nonpos 1 1 le_rfl le_rfl
      have h4 := V.a_nonneg 1 1 le_rfl le_rfl
      have h5 := V.b_nonneg 1 1 le_rfl le_rfl
      push_cast; linarith)
  -- second sum: what is sent and what arrives
  have hflow : ∀ {v : Ω → ℕ} (_ : FlipScore flip IsConst v) (_ : ∀ x, t x = 0 ↔ v x = 0) (q : ℕ → ℕ → ℚ)
      (_ : ∀ x, t x ≠ 0 → q (t x) (s x) ≠ 0 → 4 * v x + 2 ≤ Fintype.card ι),
      ∑ x with t x ≠ 0, q (t x) (s x) =
        ∑ x with t x ≠ 0, received flip v (fun x => if t x ≠ 0 then q (t x) (s x) else 0) x := by
    intro v hv htv q hq
    have h1 := hv.sum_received hf (fun x => if t x ≠ 0 then q (t x) (s x) else 0) fun x hx => by
      have h2 : t x ≠ 0 := fun h => hx (by simp [h])
      have h3 := htv x
      exact ⟨by omega, hq x h2 (by simpa [h2] using hx)⟩
    rw [sum_filter, ← h1, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · refine sum_eq_zero fun i hi => ?_
      have := (mem_filter.1 hi).2
      have := htv y
      omega
  have hflowf := hflow ht (fun _ => Iff.rfl) f fun x hx h0 =>
    V.flow_f _ _ (hpos x hx).1 (hpos x hx).2 ((V.f_nonneg _ _ (hpos x hx).1 (hpos x hx).2).lt_of_ne' h0)
  have hflowh := hflow hs hts h fun x hx h0 =>
    V.flow_h _ _ (hpos x hx).1 (hpos x hx).2 ((V.h_nonneg _ _ (hpos x hx).1 (hpos x hx).2).lt_of_ne' h0)
  -- one character
  have hpoint : ∀ x, t x ≠ 0 → (0 : ℚ) ≤ cap (t x) (s x) + f (t x) (s x) + h (t x) (s x) +
      ∑ i, (l (t x) (s x) + a (t x) (s x) * ((t (flip i x) : ℚ) - t x) +
        b (t x) (s x) * ((s (flip i x) : ℚ) - s x)) -
      received flip t (fun x => if t x ≠ 0 then f (t x) (s x) else 0) x -
      received flip s (fun x => if t x ≠ 0 then h (t x) (s x) else 0) x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos x hx
    have hc1 := mul_le_mul_of_nonneg_left (ht.card_sub_add_bonus_le_sum ht' hf (x := x) hx) (V.a_nonneg _ _ h1 h2)
    have hc2 := mul_le_mul_of_nonneg_left (hs.card_sub_add_bonus_le_sum hs' hf (x := x) (by omega))
      (V.b_nonneg _ _ h1 h2)
    have hr1 := ht.received_le_rate hf (g := fun x => if t x ≠ 0 then f (t x) (s x) else 0)
      (fun x h => by simp [h]) hx (V.F_nonneg (t x) (s x))
      (fun i hi => by
        split_ifs with h3
        · obtain ⟨h4, h5⟩ := hpos _ h3
          have := V.le_F (t (flip i x)) (s x) (s (flip i x)) h4 h2 h5 (hs.le_flip hf i x) (hs.flip_le i x)
          rwa [hi] at this
        · exact V.F_nonneg _ _) (V.rate_F _ _ h1 h2)
    have hr2 := hs.received_le_rate hf (g := fun x => if t x ≠ 0 then h (t x) (s x) else 0)
      (fun x h => by simp [(hts x).2 h]) (y := x) (by omega) (V.H_nonneg (t x) (s x))
      (fun i hi => by
        split_ifs with h3
        · obtain ⟨h4, h5⟩ := hpos _ h3
          have := V.le_H (t x) (t (flip i x)) (s (flip i x)) h1 h4 h5 (ht.le_flip hf i x) (ht.flip_le i x)
          rwa [hi] at this
        · exact V.H_nonneg _ _) (V.rate_H _ _ h1 h2)
    have hb := V.balance _ _ h1 h2
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
    linarith
  have htotal := sum_nonneg fun x (hx : x ∈ ({x | t x ≠ 0} : Finset Ω)) => hpoint x (mem_filter.1 hx).2
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← hflowf,
    ← hflowh] at htotal
  linarith

end Parsimony
