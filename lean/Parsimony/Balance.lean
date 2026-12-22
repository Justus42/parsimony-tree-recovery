module

public import Parsimony.Flow

/-!
# The balance lemma

Characters are sorted by their two scores. In the region `t ≤ κ`, `s ≥ k` with `κ = k - δ` the pair of scores is
written as `r = κ - t` and `e = s - k`. A table gives for every pair `(r, e)` a charge on each recolouring
(`l + a·Δt + b·Δs`), an amount `f` that is sent to characters with larger `s`, and a capacity `cap`. If the
finitely many inequalities in `Valid` hold, then the capacities of all characters in the region sum to at
least 0.

Paper proof: `schranke-5k/BEWEIS.md`, section 5. There the lemma is stated for two regions; here the second
one is the first one with the roles of the two trees exchanged (`δ = 1`). Charges are multiplied by `k`.
-/

@[expose] public section

namespace Parsimony

open Finset

/-- The conditions of the balance lemma for all `n ≥ 5k + 3`. The bound `r + δ + 1 ≤ k` says that `t ≥ 1`. -/
structure Valid (k δ : ℕ) (l a b f m cap : ℕ → ℕ → ℤ) : Prop where
  a_nonneg : ∀ r e, r + δ + 1 ≤ k → 0 ≤ a r e
  b_nonneg : ∀ r e, r + δ + 1 ≤ k → 0 ≤ b r e
  f_nonneg : ∀ r e, r + δ + 1 ≤ k → 0 ≤ f r e
  /-- (M): the conditions become weaker when `n` grows. -/
  mono : ∀ r e, r + δ + 1 ≤ k → 0 ≤ l r e + a r e + b r e
  /-- (P) inside the region: there and back carry together at most 0. -/
  pair : ∀ r r' e e', r + δ + 1 ≤ k → r' + δ + 1 ≤ k → r ≤ r' + 1 → r' ≤ r + 1 → e ≤ e' + 1 → e' ≤ e + 1 →
    l r e + l r' e' + (a r e - a r' e') * ((r : ℤ) - r') + (b r e - b r' e') * ((e' : ℤ) - e) ≤ 0
  /-- (P) for ways out of the region where `t` grows. -/
  out_left : ∀ e, δ + 1 ≤ k → l 0 e + a 0 e + b 0 e ≤ 0
  /-- (P) for ways out of the region where `s` falls. -/
  out_right : ∀ r, r + δ + 1 ≤ k → l r 0 + a r 0 - b r 0 ≤ 0
  /-- (F): who sends something has `t < κ` and `4s + 2 ≤ 5k + 3`. -/
  flow : ∀ r e, r + δ + 1 ≤ k → 0 < f r e → 1 ≤ r ∧ 4 * e ≤ k + 1
  /-- `m` bounds what the possible senders send. -/
  m_nonneg : ∀ r e, 0 ≤ m r e
  le_m : ∀ r r' e, r + δ + 1 ≤ k → r' + δ + 1 ≤ k → r ≤ r' + 1 → r' ≤ r + 1 → f r' e ≤ m r (e + 1)
  m_flow : ∀ r e, r + δ + 1 ≤ k → 0 < m r e → 4 * e ≤ k + 5
  /-- (B) for `n = 5k + 3`. -/
  balance : ∀ r e, r + δ + 1 ≤ k →
    let x := k * cap r e + k * f r e + l r e * (5 * k + 3) + a r e * (k + 3 + 4 * δ + 4 * r)
      + b r e * (k + 3 - 4 * e)
    (m r e = 0 → 0 ≤ x) ∧ (0 < m r e → m r e * k * (2 * k + 2 * e) ≤ x * (3 * k + 5 - 2 * e))

/-- (B) for all `n ≥ 5k + 3`. -/
theorem Valid.balance_of_le {k δ : ℕ} {l a b f m cap : ℕ → ℕ → ℤ} (V : Valid k δ l a b f m cap) {n r e : ℕ}
    (hn : 5 * k + 3 ≤ n) (hr : r + δ + 1 ≤ k) :
    k * m r e * (2 * (k + e : ℚ)) / (n + 2 - 2 * (k + e)) ≤ k * cap r e + k * f r e +
      (n * l r e + a r e * (n - 4 * (k - δ - r)) + b r e * (n - 4 * (k + e))) := by
  obtain ⟨ν, rfl⟩ := Nat.exists_eq_add_of_le hn
  set x : ℚ := k * cap r e + k * f r e + l r e * (5 * k + 3) + a r e * (k + 3 + 4 * δ + 4 * r)
      + b r e * (k + 3 - 4 * e) with hx
  have hM : (0 : ℚ) ≤ l r e + a r e + b r e := by exact_mod_cast V.mono r e hr
  have hν : (0 : ℚ) ≤ ν := Nat.cast_nonneg _
  have h1 : x ≤ k * cap r e + k * f r e + (((5 * k + 3 + ν : ℕ) : ℚ) * l r e +
      a r e * (((5 * k + 3 + ν : ℕ) : ℚ) - 4 * (k - δ - r)) +
      b r e * (((5 * k + 3 + ν : ℕ) : ℚ) - 4 * (k + e))) := by
    push_cast
    have := mul_nonneg hν hM
    rw [hx]; linarith
  refine le_trans ?_ h1
  have hm := V.m_nonneg r e
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have he : (0 : ℚ) ≤ e := Nat.cast_nonneg _
  rcases hm.eq_or_lt with h0 | h0
  · have : (0 : ℚ) ≤ x := by rw [hx]; exact_mod_cast (V.balance r e hr).1 h0.symm
    simpa [← h0] using this
  · have h5 : 4 * (e : ℚ) ≤ k + 5 := by exact_mod_cast V.m_flow r e hr h0
    have h6 : (0 : ℚ) < 3 * k + 5 - 2 * e := by linarith
    have h2 := (V.balance r e hr).2 h0
    have h2' : (m r e : ℚ) * k * (2 * k + 2 * e) ≤ x * (3 * k + 5 - 2 * e) := by
      rw [hx]; exact_mod_cast h2
    have hm' : (0 : ℚ) ≤ m r e := by exact_mod_cast hm
    have h7 : (k * m r e * (2 * (k + e : ℚ))) / (3 * k + 5 - 2 * e) ≤ x := by
      rw [div_le_iff₀ h6]; linarith
    refine le_trans (div_le_div_of_nonneg_left (by positivity) h6 ?_) h7
    push_cast; linarith

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {flip : ι → Ω → Ω} {IsConst : Ω → Prop} {t s : Ω → ℕ}

/-- The **balance lemma**: the capacities of all characters with `t ≤ k - δ` and `s ≥ k` sum to at least 0. -/
theorem Valid.sum_cap_nonneg {k δ : ℕ} {l a b f m cap : ℕ → ℕ → ℤ} (V : Valid k δ l a b f m cap)
    (hk : 2 ≤ k) (hn : 5 * k + 3 ≤ Fintype.card ι) (hf : ∀ i x, flip i (flip i x) = x)
    (ht : FlipScore flip IsConst t) (hs : FlipScore flip IsConst s) :
    0 ≤ ∑ x with t x + δ ≤ k ∧ k ≤ s x, cap (k - δ - t x) (s x - k) := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  -- in the region no character is constant
  have htpos : ∀ x, k ≤ s x → t x ≠ 0 := fun x hx h0 => by
    have := (hs.eq_zero_iff x).2 ((ht.eq_zero_iff x).1 h0)
    omega
  -- first sum: the charges
  have hcharge := sum_charge_nonpos hf (fun x => t x + δ ≤ k ∧ k ≤ s x)
    (fun x i => (l (k - δ - t x) (s x - k) : ℚ) + a (k - δ - t x) (s x - k) * ((t (flip i x) : ℚ) - t x) +
      b (k - δ - t x) (s x - k) * ((s (flip i x) : ℚ) - s x))
    (by
      intro x i ⟨h1, h2⟩ ⟨h3, h4⟩
      have h5 := htpos x h2
      have h6 := htpos _ h4
      have h7 := ht.flip_le i x
      have h8 := ht.le_flip hf i x
      have h9 := hs.flip_le i x
      have h10 := hs.le_flip hf i x
      obtain ⟨r, hr⟩ : ∃ r, k = t x + δ + r := Nat.exists_eq_add_of_le h1
      obtain ⟨r', hr'⟩ : ∃ r, k = t (flip i x) + δ + r := Nat.exists_eq_add_of_le h3
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨e', he'⟩ := Nat.exists_eq_add_of_le h4
      have := V.pair r r' e e' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hq : (l r e : ℚ) + l r' e' + (a r e - a r' e') * ((r : ℚ) - r') +
          (b r e - b r' e') * ((e' : ℚ) - e) ≤ 0 := by exact_mod_cast this
      rw [hf, show k - δ - t x = r by omega, show k - δ - t (flip i x) = r' by omega,
        show s x - k = e by omega, show s (flip i x) - k = e' by omega]
      have e1 : (t (flip i x) : ℚ) - t x = r - r' := by
        have : (t x : ℚ) + δ + r = t (flip i x) + δ + r' := by exact_mod_cast hr.symm.trans hr'
        linarith
      have e2 : (s (flip i x) : ℚ) - s x = e' - e := by rw [he, he']; push_cast; ring
      have e3 : (t x : ℚ) - t (flip i x) = r' - r := by linarith
      have e4 : (s x : ℚ) - s (flip i x) = e - e' := by linarith
      rw [e1, e2, e3, e4]
      linarith)
    (by
      intro x i ⟨h1, h2⟩ h3
      have h5 := htpos x h2
      have h7 := ht.flip_le i x
      have h8 := ht.le_flip hf i x
      have h9 := hs.flip_le i x
      have h10 := hs.le_flip hf i x
      obtain ⟨r, hr⟩ : ∃ r, k = t x + δ + r := Nat.exists_eq_add_of_le h1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
      rw [show k - δ - t x = r by omega, show s x - k = e by omega]
      have ha : (0 : ℚ) ≤ a r e := by exact_mod_cast V.a_nonneg r e (by omega)
      have hb : (0 : ℚ) ≤ b r e := by exact_mod_cast V.b_nonneg r e (by omega)
      have d1 : (t (flip i x) : ℚ) - t x ≤ 1 := by
        have : (t (flip i x) : ℚ) ≤ t x + 1 := by exact_mod_cast h7
        linarith
      have d2 : (s (flip i x) : ℚ) - s x ≤ 1 := by
        have : (s (flip i x) : ℚ) ≤ s x + 1 := by exact_mod_cast h9
        linarith
      have d3 := mul_le_mul_of_nonneg_left d1 ha
      have d4 := mul_le_mul_of_nonneg_left d2 hb
      rcases (by omega : r = 0 ∨ e = 0 ∧ s (flip i x) + 1 = s x) with h0 | ⟨h0, h11⟩
      · subst h0
        have : (l 0 e : ℚ) + a 0 e + b 0 e ≤ 0 := by exact_mod_cast V.out_left e (by omega)
        linarith
      · subst h0
        have : (l r 0 : ℚ) + a r 0 - b r 0 ≤ 0 := by exact_mod_cast V.out_right r (by omega)
        have e2 : (s (flip i x) : ℚ) - s x = -1 := by rw [← h11]; push_cast; ring
        rw [e2] at d4 ⊢
        linarith)
  -- second sum: what is sent and what arrives
  set g : Ω → ℚ := fun x => if t x + δ ≤ k ∧ k ≤ s x then k * f (k - δ - t x) (s x - k) else 0 with hgdef
  have hgflow : ∀ x, g x ≠ 0 → t x + δ + 1 ≤ k ∧ k ≤ s x ∧ 4 * s x ≤ 5 * k + 1 := by
    intro x hx
    simp only [hgdef, ne_eq, ite_eq_right_iff, not_forall] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have h5 := htpos x h2
    have h6 := V.f_nonneg (k - δ - t x) (s x - k) (by omega)
    have h7 : f (k - δ - t x) (s x - k) ≠ 0 := fun h => h3 (by rw [h]; simp)
    have := V.flow (k - δ - t x) (s x - k) (by omega) (by omega)
    omega
  have hsum := hs.sum_received hf g fun x hx => by have := hgflow x hx; omega
  have hflow : ∑ x with t x + δ ≤ k ∧ k ≤ s x, (k * f (k - δ - t x) (s x - k) : ℚ) =
      ∑ x with t x + δ ≤ k ∧ k ≤ s x, received flip s g x := by
    rw [sum_filter, ← hsum, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · refine sum_eq_zero fun i hi => ?_
      have hi := (mem_filter.1 hi).2
      by_cases h0 : g (flip i y) = 0
      · simp [h0]
      · have h1 := hgflow _ h0
        have h2 := ht.le_flip hf i y
        exact absurd ⟨by omega, by omega⟩ hy
  -- one character
  have hpoint : ∀ x, t x + δ ≤ k ∧ k ≤ s x → (0 : ℚ) ≤ k * cap (k - δ - t x) (s x - k) +
      k * f (k - δ - t x) (s x - k) +
      ∑ i, ((l (k - δ - t x) (s x - k) : ℚ) + a (k - δ - t x) (s x - k) * ((t (flip i x) : ℚ) - t x) +
        b (k - δ - t x) (s x - k) * ((s (flip i x) : ℚ) - s x)) - received flip s g x := by
    intro x ⟨h1, h2⟩
    have h5 := htpos x h2
    have hc1 := ht.card_sub_le_sum hf h5
    have hc2 := hs.card_sub_le_sum hf (x := x) (by omega)
    obtain ⟨r, hr⟩ : ∃ r, k = t x + δ + r := Nat.exists_eq_add_of_le h1
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
    have hbal := V.balance_of_le hn (r := r) (e := e) (by omega)
    have hrec : received flip s g x ≤ k * m r e * (2 * (k + e : ℚ)) / (Fintype.card ι + 2 - 2 * (k + e)) := by
      have hsx : (s x : ℚ) = k + e := by exact_mod_cast he
      have hm := V.m_nonneg r e
      -- what a sender sends is at most `k * m`
      have hle : ∀ i, s (flip i x) + 1 = s x → g (flip i x) ≤ k * m r e := by
        intro i hi
        have hm' : (0 : ℚ) ≤ k * m r e := mul_nonneg hk0.le (by exact_mod_cast hm)
        simp only [hgdef]
        split_ifs with hy
        · have h6 := htpos _ hy.2
          have h7 := ht.flip_le i x
          have h8 := ht.le_flip hf i x
          have := V.le_m r (k - δ - t (flip i x)) (s (flip i x) - k) (by omega) (by omega) (by omega) (by omega)
          rw [show s (flip i x) - k + 1 = e by omega] at this
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hk0.le
        · exact hm'
      rcases hm.eq_or_lt with h0 | h0
      · rw [← h0] at hle ⊢
        have : received flip s g x ≤ 0 := by
          refine sum_nonpos fun i hi => div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
          simpa using hle i (mem_filter.1 hi).2
        simpa using this
      · have h6 := V.m_flow r e (by omega) h0
        have := hs.received_le hf (g := g) (y := x) (mul_nonneg hk0.le (by exact_mod_cast hm)) hle
          (by omega) (by omega)
        rwa [hsx] at this
    rw [show k - δ - t x = r by omega, show s x - k = e by omega]
    have ha : (0 : ℚ) ≤ a r e := by exact_mod_cast V.a_nonneg r e (by omega)
    have hb : (0 : ℚ) ≤ b r e := by exact_mod_cast V.b_nonneg r e (by omega)
    have d1 := mul_le_mul_of_nonneg_left hc1 ha
    have d2 := mul_le_mul_of_nonneg_left hc2 hb
    have htx : (t x : ℚ) = k - δ - r := by
      have : (k : ℚ) = t x + δ + r := by exact_mod_cast hr
      linarith
    have hsx : (s x : ℚ) = k + e := by exact_mod_cast he
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
    rw [← htx, ← hsx] at hbal
    rw [← hsx] at hrec
    linarith
  have htotal := sum_nonneg fun x (hx : x ∈ ({x | t x + δ ≤ k ∧ k ≤ s x} : Finset Ω)) =>
    hpoint x (mem_filter.1 hx).2
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, hflow, ← mul_sum] at htotal
  have h1 : (0 : ℚ) ≤ k * ∑ x with t x + δ ≤ k ∧ k ≤ s x, (cap (k - δ - t x) (s x - k) : ℚ) := by linarith
  have h2 := nonneg_of_mul_nonneg_right h1 hk0
  exact_mod_cast h2

end Parsimony
