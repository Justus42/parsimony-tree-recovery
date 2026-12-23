module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The recursion of the sizes

If a leaf stands for a rooted subtree with `t + 1` leaves, the polynomials that count characters satisfy
`g (t + 2) = g (t + 1) + 2 z g t` (`seq`). A function of `f` sizes that satisfies this in every size is given by its
`2 ^ f` values at sizes 0 and 1 (`SizeTable`).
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

end Seq

/-! ## Tables -/

/-- The values of a function of `f` sizes at sizes 0 and 1; the first component belongs to `t₁ = 0`. -/
def SizeTable (R : Type*) : ℕ → Type _
  | 0 => R
  | f + 1 => SizeTable R f × SizeTable R f

namespace SizeTable

instance instAddCommGroup (R : Type*) [CommRing R] : ∀ f, AddCommGroup (SizeTable R f)
  | 0 => inferInstanceAs (AddCommGroup R)
  | f + 1 =>
    letI := instAddCommGroup R f
    inferInstanceAs (AddCommGroup (SizeTable R f × SizeTable R f))

instance instModule (R : Type*) [CommRing R] : ∀ f, Module R (SizeTable R f)
  | 0 => inferInstanceAs (Module R R)
  | f + 1 =>
    letI := instModule R f
    inferInstanceAs (Module R (SizeTable R f × SizeTable R f))

/-- Sequences of tables are taken in both halves. -/
theorem seq_succ {R : Type*} [CommRing R] (z : R) {f : ℕ} (F G : SizeTable R (f + 1)) (t : ℕ) :
    seq z F G t = ((seq z F.1 G.1 t, seq z F.2 G.2 t) : SizeTable R f × SizeTable R f) := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t h1 h2 => rw [seq_add_two, h1, h2]; rfl

end SizeTable

end Parsimony
