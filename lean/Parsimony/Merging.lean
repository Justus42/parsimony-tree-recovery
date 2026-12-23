module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Merging two blocks

Sections 1 and 2 of `verschmelzen/BEWEIS.md`. A function of `f` sizes `t₁, …, t_f` that satisfies
`g t = g (t - 1) + 2 z g (t - 2)` in every size is given by its `2 ^ f` values at sizes 0 and 1 (`Table`).
`Claim f F N` says that the coefficient of `z ^ k` in all its values is positive whenever `3 k + 3 ≤ N + t₁ + ⋯ + t_f`,
and `claim_step` is the induction step: two sizes are merged into one.
-/

@[expose] public section

namespace Parsimony

open Polynomial

/-! ## Sequences with `g (t + 2) = g (t + 1) + 2 z g t` -/

section Seq

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The sequence that starts with `a`, `b` and satisfies `g (t + 2) = g (t + 1) + 2 z g t`. -/
def seq (z : R) (a b : M) : ℕ → M
  | 0 => a
  | 1 => b
  | t + 2 => seq z a b (t + 1) + (2 * z) • seq z a b t

variable (z : R) (a b c d : M)

@[simp] theorem seq_zero : seq z a b 0 = a := rfl
@[simp] theorem seq_one : seq z a b 1 = b := rfl
theorem seq_add_two (t : ℕ) : seq z a b (t + 2) = seq z a b (t + 1) + (2 * z) • seq z a b t := rfl

/-- The sequence may be started later. -/
theorem seq_shift (s t : ℕ) : seq z (seq z a b s) (seq z a b (s + 1)) t = seq z a b (s + t) := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t h1 h2 => rw [seq_add_two, h1, h2, ← add_assoc, ← add_assoc, seq_add_two]

theorem seq_add (t : ℕ) : seq z (a + c) (b + d) t = seq z a b t + seq z c d t := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t h1 h2 => rw [seq_add_two, h1, h2, seq_add_two, seq_add_two]; module

theorem seq_smul (r : R) (t : ℕ) : seq z (r • a) (r • b) t = r • seq z a b t := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t h1 h2 => rw [seq_add_two, h1, h2, seq_add_two]; module

/-- A function of two sizes may be evaluated in either order. -/
theorem seq_seq (u v : ℕ) :
    seq z (seq z a b v) (seq z c d v) u = seq z (seq z a c u) (seq z b d u) v := by
  induction v using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more v h1 h2 =>
    rw [seq_add_two, seq_add_two, seq_add, seq_smul, h1, h2, seq_add_two]

/-- The function of two sizes with the values `a`, `b`, `c`, `d` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
def seq₂ (u v : ℕ) : M := seq z (seq z a b v) (seq z c d v) u

theorem seq₂_add_two_left (u v : ℕ) :
    seq₂ z a b c d (u + 2) v = seq₂ z a b c d (u + 1) v + (2 * z) • seq₂ z a b c d u v := rfl

theorem seq₂_add_two_right (u v : ℕ) :
    seq₂ z a b c d u (v + 2) = seq₂ z a b c d u (v + 1) + (2 * z) • seq₂ z a b c d u v := by
  rw [seq₂, seq_seq, seq_add_two, seq₂, seq₂, seq_seq z a b c d u (v + 1), seq_seq z a b c d u v]

/-- A function of two sizes that satisfies the recursion in both and has equal values at `(0, 1)` and `(1, 0)`, and the
right value at `(1, 1)`, depends on the sum only. -/
theorem eq_seq_add {E : ℕ → ℕ → M} (h1 : ∀ u v, E (u + 2) v = E (u + 1) v + (2 * z) • E u v)
    (h2 : ∀ u v, E u (v + 2) = E u (v + 1) + (2 * z) • E u v) (h : E 1 0 = E 0 1)
    (h' : E 1 1 = E 0 1 + (2 * z) • E 0 0) (u v : ℕ) : E u v = seq z (E 0 0) (E 0 1) (u + v) := by
  have h0 : ∀ v, E 0 v = seq z (E 0 0) (E 0 1) v := fun v => by
    induction v using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more v e1 e2 => rw [h2, e1, e2, seq_add_two]
  have h3 : ∀ v, E 1 v = seq z (E 0 0) (E 0 1) (1 + v) := fun v => by
    induction v using Nat.twoStepInduction with
    | zero => exact h
    | one => exact h'
    | more v e1 e2 => rw [h2, e1, e2, ← add_assoc, ← add_assoc, seq_add_two]
  induction u using Nat.twoStepInduction with
  | zero => rw [h0, Nat.zero_add]
  | one => exact h3 v
  | more u e1 e2 =>
    rw [h1, e1, e2, show u + 2 + v = u + v + 2 by omega, show u + 1 + v = u + v + 1 by omega, seq_add_two]

/-- The case `r = 1` of the merging lemma. -/
theorem merge_one (u v : ℕ) :
    seq₂ z a b c d (u + 2) (v + 2) = (4 * z ^ 2) • seq₂ z a b c d u v +
      seq z (seq₂ z a b c d 2 2 - (4 * z ^ 2) • a) (seq₂ z a b c d 2 3 - (4 * z ^ 2) • b) (u + v) := by
  have := eq_seq_add z (E := fun u v => seq₂ z a b c d (u + 2) (v + 2) - (4 * z ^ 2) • seq₂ z a b c d u v)
    (fun u v => by simp only [seq₂_add_two_left]; module)
    (fun u v => by simp only [seq₂_add_two_right]; module)
    (by simp only [seq₂, seq_add_two, seq_zero, seq_one, Nat.zero_add]; module)
    (by simp only [seq₂, seq_add_two, seq_zero, seq_one, Nat.zero_add]; module) u v
  rw [← sub_eq_iff_eq_add']
  exact this

/-- **The merging lemma**, equation (2) of the paper proof. -/
theorem merge_lemma (r u v : ℕ) :
    seq₂ z a b c d (u + 2 * r) (v + 2 * r) = (4 * z ^ 2) ^ r • seq₂ z a b c d u v +
      seq z (seq₂ z a b c d (2 * r) (2 * r) - (4 * z ^ 2) ^ r • a)
        (seq₂ z a b c d (2 * r) (2 * r + 1) - (4 * z ^ 2) ^ r • b) (u + v) := by
  have key : ∃ p q : M, ∀ u v, seq₂ z a b c d (u + 2 * r) (v + 2 * r) =
      (4 * z ^ 2) ^ r • seq₂ z a b c d u v + seq z p q (u + v) := by
    induction r with
    | zero => exact ⟨0, 0, fun u v => by
        have : ∀ t, seq z (0 : M) 0 t = 0 := fun t => by simpa using seq_smul z (0 : M) 0 (0 : R) t
        simp [this]⟩
    | succ r ih =>
      obtain ⟨p, q, h⟩ := ih
      refine ⟨seq z p q 4 + (4 * z ^ 2) ^ r • (seq₂ z a b c d 2 2 - (4 * z ^ 2) • a),
        seq z p q 5 + (4 * z ^ 2) ^ r • (seq₂ z a b c d 2 3 - (4 * z ^ 2) • b), fun u v => ?_⟩
      rw [show u + 2 * (r + 1) = u + 2 + 2 * r by ring, show v + 2 * (r + 1) = v + 2 + 2 * r by ring, h, merge_one,
        seq_add, seq_smul, show seq z p q 5 = seq z p q (4 + 1) from rfl, seq_shift,
        show u + 2 + (v + 2) = 4 + (u + v) by ring]
      module
  obtain ⟨p, q, h⟩ := key
  have hp := h 0 0
  have hq := h 0 1
  simp only [Nat.zero_add, seq_zero, seq_one] at hp hq
  rw [show 1 + 2 * r = 2 * r + 1 by ring] at hq
  have h00 : seq₂ z a b c d 0 0 = a := rfl
  have h01 : seq₂ z a b c d 0 1 = b := rfl
  rw [h, hp, hq, h00, h01, add_sub_cancel_left, add_sub_cancel_left]

end Seq

/-! ## Tables -/

/-- The values of a function of `f` sizes at sizes 0 and 1; the first component belongs to `t₁ = 0`. -/
def Table (R : Type*) : ℕ → Type _
  | 0 => R
  | f + 1 => Table R f × Table R f

namespace Table

instance instAddCommGroup (R : Type*) [CommRing R] : ∀ f, AddCommGroup (Table R f)
  | 0 => inferInstanceAs (AddCommGroup R)
  | f + 1 =>
    letI := instAddCommGroup R f
    inferInstanceAs (AddCommGroup (Table R f × Table R f))

instance instModule (R : Type*) [CommRing R] : ∀ f, Module R (Table R f)
  | 0 => inferInstanceAs (Module R R)
  | f + 1 =>
    letI := instModule R f
    inferInstanceAs (Module R (Table R f × Table R f))

/-- Sequences of tables are taken in both halves. -/
theorem seq_succ {R : Type*} [CommRing R] (z : R) {f : ℕ} (F G : Table R (f + 1)) (t : ℕ) :
    seq z F G t = ((seq z F.1 G.1 t, seq z F.2 G.2 t) : Table R f × Table R f) := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t h1 h2 => rw [seq_add_two, h1, h2]; rfl

end Table

/-- The coefficient of `z ^ k` is positive, for `k = 0` at least 0. -/
def Pos (p : ℤ[X]) (k : ℕ) : Prop := 0 ≤ p.coeff k ∧ (1 ≤ k → 0 < p.coeff k)

/-- `P(g, N)` of the paper proof: for all sizes, the coefficient of `z ^ k` is positive if `3 k + 3 ≤ N + t₁ + ⋯ + t_f`. -/
def Claim : (f : ℕ) → Table ℤ[X] f → ℕ → Prop
  | 0, p, N => ∀ k, 3 * k + 3 ≤ N → Pos p k
  | f + 1, F, N => ∀ t, Claim f (seq (X : ℤ[X]) F.1 F.2 t) (N + t)

theorem coeff_smul_four (r k : ℕ) (p : ℤ[X]) :
    ((4 * (X : ℤ[X]) ^ 2) ^ r * p).coeff k = if 2 * r ≤ k then 4 ^ r * p.coeff (k - 2 * r) else 0 := by
  have : (4 * (X : ℤ[X]) ^ 2) ^ r * p = C (4 ^ r) * (p * X ^ (2 * r)) := by
    rw [mul_pow, ← pow_mul, C_pow, show (C 4 : ℤ[X]) = 4 from rfl]; ring
  rw [this, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

theorem Pos.add {r k : ℕ} {p q : ℤ[X]} (hp : 2 * r ≤ k → Pos p (k - 2 * r)) (hq : Pos q k) :
    Pos ((4 * (X : ℤ[X]) ^ 2) ^ r * p + q) k := by
  have h2 : 0 ≤ ((4 * (X : ℤ[X]) ^ 2) ^ r * p).coeff k := by
    rw [coeff_smul_four]
    split_ifs with h
    · exact mul_nonneg (by positivity) (hp h).1
    · exact le_rfl
  unfold Pos at hq ⊢
  rw [coeff_add]
  exact ⟨by linarith [hq.1], fun hk => by linarith [hq.2 hk]⟩

/-- The part that is split off in the merging lemma has `4 r` leaves and `2 r` changes less. -/
theorem Claim.add (r : ℕ) : ∀ (f : ℕ) {x y : Table ℤ[X] f} {N : ℕ}, Claim f x N → Claim f y (N + 4 * r) →
    Claim f ((4 * (X : ℤ[X]) ^ 2) ^ r • x + y) (N + 4 * r)
  | 0, x, y, N, hx, hy => fun k hk => Pos.add (fun h => hx (k - 2 * r) (by omega)) (hy k hk)
  | f + 1, x, y, N, hx, hy => fun t => by
    have h : seq (X : ℤ[X]) ((4 * (X : ℤ[X]) ^ 2) ^ r • x + y).1 ((4 * (X : ℤ[X]) ^ 2) ^ r • x + y).2 t =
        (4 * (X : ℤ[X]) ^ 2) ^ r • seq (X : ℤ[X]) x.1 x.2 t + seq (X : ℤ[X]) y.1 y.2 t := by
      rw [← seq_smul, ← seq_add]; rfl
    rw [h, show N + 4 * r + t = N + t + 4 * r by ring]
    exact Claim.add r f (hx t) (by rw [show N + t + 4 * r = N + 4 * r + t by ring]; exact hy t)

/-- **The induction step.** `F` has the values `a`, `b`, `c`, `d` at `(t₁, t₂) = (0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
theorem claim_step {f : ℕ} (a b c d : Table ℤ[X] f) (N r : ℕ) (hr : 1 ≤ r)
    (hG : Claim (f + 1) (seq₂ (X : ℤ[X]) a b c d (2 * r) (2 * r) - (4 * (X : ℤ[X]) ^ 2) ^ r • a,
      seq₂ (X : ℤ[X]) a b c d (2 * r) (2 * r + 1) - (4 * (X : ℤ[X]) ^ 2) ^ r • b) (N + 4 * r))
    (h1 : ∀ e < 2 * r, Claim (f + 1) (seq (X : ℤ[X]) a c e, seq (X : ℤ[X]) b d e) (N + e))
    (h2 : ∀ e < 2 * r, Claim (f + 1) (seq (X : ℤ[X]) a b e, seq (X : ℤ[X]) c d e) (N + e)) :
    Claim (f + 2) ((a, b), (c, d)) N := by
  have key : ∀ s u v, u + v = s → Claim f (seq₂ (X : ℤ[X]) a b c d u v) (N + u + v) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro u v hs
      by_cases hu : u < 2 * r
      · have := h1 u hu v
        rwa [seq₂, seq_seq]
      by_cases hv : v < 2 * r
      · have := h2 v hv u
        rwa [show N + v + u = N + u + v by ring] at this
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hu)
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hv)
      rw [merge_lemma, show N + (u + 2 * r) + (v + 2 * r) = N + u + v + 4 * r by ring]
      refine Claim.add r f (ih (u + v) (by omega) u v rfl) ?_
      have := hG (u + v)
      rwa [show N + 4 * r + (u + v) = N + u + v + 4 * r by ring] at this
  intro u v
  have h3 := key _ u v rfl
  have h5 := Table.seq_succ (X : ℤ[X]) (f := f) (a, b) (c, d) u
  have h4 : seq (X : ℤ[X]) (seq (X : ℤ[X]) ((a, b) : Table ℤ[X] (f + 1)) ((c, d) : Table ℤ[X] (f + 1)) u).1
      (seq (X : ℤ[X]) ((a, b) : Table ℤ[X] (f + 1)) ((c, d) : Table ℤ[X] (f + 1)) u).2 v =
      seq₂ (X : ℤ[X]) a b c d u v :=
    (congrArg₂ (fun p q => seq (X : ℤ[X]) p q v) (congrArg Prod.fst h5) (congrArg Prod.snd h5)).trans
      (seq_seq _ a b c d u v).symm
  exact (congrArg (fun p => Claim f p (N + u + v)) h4).mpr h3

end Parsimony
