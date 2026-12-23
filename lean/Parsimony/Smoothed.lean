module

public import Parsimony.BlockSum

/-!
# Common subtrees with at most three leaves suffice

Sections 1 and 2 of `kleine-bloecke/BEWEIS.md`. `PStar p n` is the sharpened claim P* for the polynomial `p = excess T S t`
of a pair of trees with `n` leaves: the coefficient of `z ^ k` in `(1 + 2 z) ^ a * p` is positive whenever `k ≥ 1` and
`n + 2 a ≥ 3 k + 3`. For `a = 0` this is the conjecture for the pair. A common rooted subtree with `d ≥ 4` leaves may be
replaced by the same subtree with `d - 2` and with `d - 3` leaves (`excess_update`), and nothing is lost at the boundary
(`PStar.step`). So sizes up to 3 suffice (`pStar_of_small`).
-/

@[expose] public section

universe u

namespace Parsimony

open Polynomial Finset

/-- The sharpened claim P*. -/
def PStar (p : ℤ[X]) (n : ℕ) : Prop := ∀ a k, 1 ≤ k → 3 * k + 3 ≤ n + 2 * a → 0 < ((1 + 2 * X) ^ a * p).coeff k

theorem coeff_two_X_mul (p : ℤ[X]) (k : ℕ) : (2 * X * p).coeff (k + 1) = 2 * p.coeff k := by
  rw [show (2 * X * p) = C 2 * (p * X) by rw [show (C 2 : ℤ[X]) = 2 from rfl]; ring, coeff_C_mul, coeff_mul_X]

/-- Equation (2) of the paper proof. -/
theorem PStar.step {p q r : ℤ[X]} {n : ℕ} (hp : p = (1 + 2 * X) * q + 2 * X * r) (hq : PStar q (n + 1)) (hr : PStar r n)
    (hr0 : r.coeff 0 = 0) : PStar p (n + 3) := by
  intro a k hk hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := hq (a + 1) (k + 1) hk (by omega)
  have h2 : 0 ≤ ((1 + 2 * X) ^ a * r).coeff k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [mul_coeff_zero, hr0, mul_zero]
    · exact (hr a k h (by omega)).le
  rw [hp, show (1 + 2 * X) ^ a * ((1 + 2 * X) * q + 2 * X * r) = (1 + 2 * X) ^ (a + 1) * q + 2 * X * ((1 + 2 * X) ^ a * r) by
    ring, coeff_add, coeff_two_X_mul]
  linarith

/-- The recursion of the weights, applied twice. -/
theorem msgWeight_add_three (t : ℕ) (s : Option Bool) :
    msgWeight (t + 3) s = (1 + 2 * X) * msgWeight (t + 1) s + 2 * X * msgWeight t s := by
  rw [msgWeight_add_two (t + 1), msgWeight_add_two t]; ring

namespace PhyloTree

variable {X₀ : Type*}

/-- A partial character that costs nothing on one tree costs nothing on every tree. -/
theorem partialScore_eq_zero_of_eq_zero {T : PhyloTree X₀} (S : PhyloTree X₀) {σ : X₀ → Option Bool}
    (h : T.partialScore σ = 0) : S.partialScore σ = 0 := by
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore σ
  rw [h, changes, Set.ncard_eq_zero] at hc
  have hconst := const_of_adj (T := T) (g := g) fun u v huv => by
    by_contra hne
    have := mem_changeSet.2 ⟨huv, hne⟩
    rw [hc] at this
    exact this
  obtain ⟨v₀⟩ : Nonempty T.V := T.isTree.connected.nonempty
  have hm : S.Meets σ fun _ => g v₀ := fun x b hb => (hconst v₀ (T.leaf x)).trans (hg x b hb)
  have h1 := partialScore_le hm
  have h2 : S.changes (fun _ => g v₀) = 0 := by
    rw [changes, Set.ncard_eq_zero]
    ext e
    simp only [changeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, v, -, -, h⟩
    exact h rfl
  omega

variable [Fintype X₀] [DecidableEq X₀]

theorem coeff_zero_excess (T S : PhyloTree X₀) (t : X₀ → ℕ) : (T.excess S t).coeff 0 = 0 := by
  rw [excess, finsetSum_coeff]
  refine sum_eq_zero fun σ _ => ?_
  rw [mul_coeff_zero, mul_coeff_zero]
  by_cases h : T.partialScore σ = 0
  · rw [h, partialScore_eq_zero_of_eq_zero S h]; simp
  · simp [coeff_X_pow, Ne.symm h]

/-- Equation (1) of the paper proof: `Δ(d) = (1 + 2 z) Δ(d - 2) + 2 z Δ(d - 3)` for the size `d = s + 4` of one common
subtree. -/
theorem excess_update (T S : PhyloTree X₀) (t : X₀ → ℕ) (x : X₀) (s : ℕ) :
    T.excess S (Function.update t x (s + 3)) =
      (1 + 2 * X) * T.excess S (Function.update t x (s + 1)) + 2 * X * T.excess S (Function.update t x s) := by
  simp only [excess, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have h : ∀ j, ∏ y, msgWeight (Function.update t x j y) (σ y) =
      msgWeight j (σ x) * ∏ y ∈ univ.erase x, msgWeight (t y) (σ y) := fun j => by
    rw [← mul_prod_erase _ _ (mem_univ x), Function.update_self]
    congr 1
    exact prod_congr rfl fun y hy => by rw [Function.update_of_ne (ne_of_mem_erase hy)]
  rw [h, h, h, msgWeight_add_three]
  ring

/-- **Theorem 1 of the paper proof for one pair of trees**, whose leaves `x` stand for common rooted subtrees with
`t x + 1` leaves. If P* holds for all sizes up to `M + 1`, where `M ≥ 2`, it holds for all sizes. The sizes in `E` are
exceptions, which must not come up in the recursion for larger sizes. -/
theorem pStar_of_small {T S : PhyloTree X₀} {M : ℕ} (hM : 2 ≤ M) (E : (X₀ → ℕ) → Prop)
    (h : ∀ t, (∀ x, t x ≤ M) → ¬ E t → PStar (T.excess S t) (∑ x, (t x + 1)))
    (hE : ∀ t x s, M < s + 3 → ¬ E (Function.update t x (s + 1)) ∧ ¬ E (Function.update t x s)) :
    ∀ t, ¬ E t → PStar (T.excess S t) (∑ x, (t x + 1)) := by
  intro t
  induction hn : ∑ x, (t x + 1) using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    intro ht
    by_cases hs : ∀ x, t x ≤ M
    · rw [← hn]; exact h t hs ht
    · push Not at hs
      obtain ⟨x, hx⟩ := hs
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ t x by omega)
      have hsum : ∀ j, ∑ y, (Function.update t x j y + 1) = (j + 1) + ∑ y ∈ univ.erase x, (t y + 1) := fun j => by
        rw [← add_sum_erase _ _ (mem_univ x), Function.update_self]
        congr 1
        exact sum_congr rfl fun y hy => by rw [Function.update_of_ne (ne_of_mem_erase hy)]
      have h0 := hsum (t x)
      rw [Function.update_eq_self, hn] at h0
      obtain ⟨e1, e2⟩ := hE t x s (by omega)
      have h1 := ih _ (by rw [hsum]; omega) (Function.update t x (s + 1)) rfl e1
      have h2 := ih _ (by rw [hsum]; omega) (Function.update t x s) rfl e2
      have h3 := excess_update T S t x s
      rw [← hs, Function.update_eq_self] at h3
      rw [hsum] at h1 h2
      have := PStar.step (n := s + 1 + ∑ y ∈ univ.erase x, (t y + 1)) h3 (by convert h1 using 1; omega) h2 (coeff_zero_excess _ _ _)
      convert this using 1
      omega

end PhyloTree

end Parsimony
