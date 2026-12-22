module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Recolouring one leaf: what the counting argument uses about trees

`FlipScore` and `TwoScores` list the facts about one tree and about two trees from which the bound
`n ≥ 5k + 3` is derived. They are hypotheses, not axioms: whoever uses the main theorem has to prove them.
This file then derives the two ways to count over all characters: a charge on every recolouring sums to at
most 0, and the flow lemma.

Paper proof: `schranke-5k/BEWEIS.md`, sections 2, 3 and 5. Recolouring single leaves, the bounds
`down_le` and `card_add_down_le` and charges on recolourings are due to The-Anh Vu-Le,
https://github.com/vltanh/phylogenetics-open-questions, commit a657f5f (Apache 2.0).
-/

@[expose] public section

namespace Parsimony

open Finset

section Defs

variable {Ω ι : Type*} [Fintype ι]

/-- `u(x)`: the number of leaves whose recolouring raises the score `v` by 1. -/
def up (flip : ι → Ω → Ω) (v : Ω → ℕ) (x : Ω) : ℕ := #{i | v (flip i x) = v x + 1}

/-- `d(x)`: the number of leaves whose recolouring lowers the score `v` by 1. -/
def down (flip : ι → Ω → Ω) (v : Ω → ℕ) (x : Ω) : ℕ := #{i | v (flip i x) + 1 = v x}

/-- What is used about **one** tree. `Ω` is the set of characters, `ι` the set of leaves, `flip i x` the
character `x` with leaf `i` recoloured, `IsConst x` says that `x` is constant, `v` is the score. -/
structure FlipScore (flip : ι → Ω → Ω) (IsConst : Ω → Prop) (v : Ω → ℕ) : Prop where
  /-- Recolouring a leaf raises the score by at most 1. As it is an involution, it also lowers it by at
  most 1. -/
  flip_le : ∀ i x, v (flip i x) ≤ v x + 1
  /-- Score 0 means constant. -/
  eq_zero_iff : ∀ x, v x = 0 ↔ IsConst x
  /-- First bound (D): `d ≤ 2v`. -/
  down_le : ∀ x, ¬ IsConst x → down flip v x ≤ 2 * v x
  /-- Second bound (D): `u - d ≥ n - 4v`. -/
  card_add_down_le : ∀ x, ¬ IsConst x → Fintype.card ι + down flip v x ≤ up flip v x + 4 * v x
  /-- The recolouring lemma: if recolouring leaf `i` raises the score, then `d(xⁱ) + n ≤ u(x) + 4v(x) + 2`. -/
  down_flip_le : ∀ i x, v (flip i x) = v x + 1 →
    down flip v (flip i x) + Fintype.card ι ≤ up flip v x + 4 * v x + 2

/-- What is used about **two** different trees with the same leaves; `t` and `s` are their scores. -/
structure TwoScores [Fintype Ω] (flip : ι → Ω → Ω) (IsConst : Ω → Prop) (t s : Ω → ℕ) : Prop where
  /-- Recolouring the same leaf twice changes nothing. -/
  flip_flip : ∀ i x, flip i (flip i x) = x
  /-- The facts about the first tree. -/
  left : FlipScore flip IsConst t
  /-- The facts about the second tree. -/
  right : FlipScore flip IsConst s
  /-- Both trees have equally many characters of every score. -/
  card_eq : ∀ m, #{x | t x = m} = #{x | s x = m}
  /-- Some character has score 1 on the first tree and at least 2 on the second. -/
  exists_split : ∃ x, t x = 1 ∧ 2 ≤ s x

/-- What `y` receives if every character `x` sends the amount `g x` in equal shares to the characters `xⁱ`
with score `v x + 1`. -/
noncomputable def received (flip : ι → Ω → Ω) (v : Ω → ℕ) (g : Ω → ℚ) (y : Ω) : ℚ :=
  ∑ i with v (flip i y) + 1 = v y, g (flip i y) / up flip v (flip i y)

end Defs

variable {Ω ι : Type*} [Fintype ι] {flip : ι → Ω → Ω} {IsConst : Ω → Prop} {v : Ω → ℕ}

/-- Sums over all recolourings `x → xⁱ` may be taken in the opposite direction. -/
theorem sum_flip [Fintype Ω] (hf : ∀ i x, flip i (flip i x) = x) (q : Ω → ι → ℚ) :
    ∑ x, ∑ i, q (flip i x) i = ∑ x, ∑ i, q x i := by
  rw [sum_comm, sum_comm (f := fun x i => q x i)]
  exact sum_congr rfl fun i _ =>
    Equiv.sum_comp (Function.Involutive.toPerm (flip i) (hf i)) fun x => q x i

/-- Charges on recolourings: if there and back carry together at most 0, and ways out of `G` carry at most
0, then all charges on ways that start in `G` sum to at most 0. -/
theorem sum_charge_nonpos [Fintype Ω] (hf : ∀ i x, flip i (flip i x) = x) (G : Ω → Prop) [DecidablePred G]
    (q : Ω → ι → ℚ) (hin : ∀ x i, G x → G (flip i x) → q x i + q (flip i x) i ≤ 0)
    (hout : ∀ x i, G x → ¬ G (flip i x) → q x i ≤ 0) : ∑ x with G x, ∑ i, q x i ≤ 0 := by
  have h1 : ∑ x with G x, ∑ i, q x i = ∑ x, ∑ i, if G x then q x i else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have h2 := sum_flip hf fun x i => if G x then q x i else 0
  have h3 : ∑ x, ∑ i, ((if G x then q x i else 0) + if G (flip i x) then q (flip i x) i else 0) ≤ 0 := by
    refine sum_nonpos fun x _ => sum_nonpos fun i _ => ?_
    by_cases hx : G x <;> by_cases hy : G (flip i x) <;> simp only [hx, hy, ite_true, ite_false]
    · exact hin x i hx hy
    · simpa using hout x i hx hy
    · have := hout (flip i x) i hy (by rwa [hf])
      simpa using this
    · simp
  simp only [sum_add_distrib] at h3
  rw [h1]
  linarith

namespace FlipScore

variable (h : FlipScore flip IsConst v)
include h

theorem le_flip (hf : ∀ i x, flip i (flip i x) = x) (i : ι) (x : Ω) : v x ≤ v (flip i x) + 1 := by
  have := h.flip_le i (flip i x)
  rwa [hf] at this

/-- The changes of the score under all recolourings of `x` sum to `u(x) - d(x)`. -/
theorem sum_sub (hf : ∀ i x, flip i (flip i x) = x) (x : Ω) :
    ∑ i, ((v (flip i x) : ℚ) - v x) = up flip v x - down flip v x := by
  have key : ∀ i, ((v (flip i x) : ℚ) - v x) =
      (if v (flip i x) = v x + 1 then 1 else 0) - if v (flip i x) + 1 = v x then 1 else 0 := by
    intro i
    have h1 := h.flip_le i x
    have h2 := h.le_flip hf i x
    rcases (by omega : v (flip i x) = v x + 1 ∨ v (flip i x) + 1 = v x ∨ v (flip i x) = v x) with e | e | e
    · rw [ite_eq_left e, ite_eq_right (by omega), e]; push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_left e, ← e]; push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), e]; ring
  simp only [key, sum_sub_distrib, sum_boole, up, down]

/-- The bound (D) for the sum of all changes. -/
theorem card_sub_le_sum (hf : ∀ i x, flip i (flip i x) = x) {x : Ω} (hx : v x ≠ 0) :
    (Fintype.card ι : ℚ) - 4 * v x ≤ ∑ i, ((v (flip i x) : ℚ) - v x) := by
  rw [h.sum_sub hf]
  have := h.card_add_down_le x (by rwa [← h.eq_zero_iff])
  have : (Fintype.card ι : ℚ) + down flip v x ≤ up flip v x + 4 * v x := by exact_mod_cast this
  linarith

/-- Everything that is sent arrives. -/
theorem sum_received [Fintype Ω] (hf : ∀ i x, flip i (flip i x) = x) (g : Ω → ℚ)
    (hg : ∀ x, g x ≠ 0 → 1 ≤ v x ∧ 4 * v x + 2 ≤ Fintype.card ι) : ∑ y, received flip v g y = ∑ x, g x := by
  have h1 := sum_flip hf fun x i => if v (flip i x) = v x + 1 then g x / up flip v x else 0
  have h2 : ∀ x, ∑ i, (if v (flip i x) = v x + 1 then g x / up flip v x else 0) = g x := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← up]
    by_cases hx : g x = 0
    · simp [hx]
    · obtain ⟨h3, h4⟩ := hg x hx
      have h5 := h.card_add_down_le x (by rw [← h.eq_zero_iff]; omega)
      have : (up flip v x : ℚ) ≠ 0 := by
        have : up flip v x ≠ 0 := by omega
        exact_mod_cast this
      field_simp
  simp only [h2, hf] at h1
  rw [← h1]
  refine sum_congr rfl fun y _ => ?_
  rw [received, sum_filter]
  exact sum_congr rfl fun i _ => by simp only [eq_comm]

/-- The **flow lemma** for one receiver `y`: if each sender below `y` sends at most `m`, then `y` receives at
most `m / ρ` with `ρ = (n - 2w) / (2w + 2)`, where `w = v y - 1` is the score of the senders. -/
theorem received_le (hf : ∀ i x, flip i (flip i x) = x) {g : Ω → ℚ} {y : Ω} {m : ℚ} (hm : 0 ≤ m)
    (hg : ∀ i, v (flip i y) + 1 = v y → g (flip i y) ≤ m) (hy : 2 ≤ v y)
    (hn : 4 * v y ≤ Fintype.card ι + 2) :
    received flip v g y ≤ m * (2 * v y) / (Fintype.card ι + 2 - 2 * v y) := by
  have hd := h.down_le y (by rw [← h.eq_zero_iff]; omega)
  have hd' : (down flip v y : ℚ) ≤ 2 * v y := by exact_mod_cast hd
  have hn' : 4 * (v y : ℚ) ≤ Fintype.card ι + 2 := by exact_mod_cast hn
  have hy' : (2 : ℚ) ≤ v y := by exact_mod_cast hy
  have hd0 : (0 : ℚ) ≤ down flip v y := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (down flip v y) with h0 | h0
  · have : ({i | v (flip i y) + 1 = v y} : Finset ι) = ∅ := card_eq_zero.1 h0
    rw [received, this, sum_empty]
    apply div_nonneg (by positivity); linarith
  have h0' : (0 : ℚ) < down flip v y := by exact_mod_cast h0
  -- the least possible number of receivers of a sender
  have hb : 0 < (down flip v y : ℚ) + (Fintype.card ι + 2 - 4 * v y) := by linarith
  have h1 : received flip v g y ≤ ∑ i with v (flip i y) + 1 = v y,
      m / ((down flip v y : ℚ) + (Fintype.card ι + 2 - 4 * v y)) := by
    refine sum_le_sum fun i hi => ?_
    have hi := (mem_filter.1 hi).2
    have h2 := h.down_flip_le i (flip i y) (by rw [hf]; exact hi.symm)
    rw [hf] at h2
    have h3 : (down flip v y : ℚ) + Fintype.card ι ≤ up flip v (flip i y) + 4 * v (flip i y) + 2 := by
      exact_mod_cast h2
    have h4 : (v (flip i y) : ℚ) + 1 = v y := by exact_mod_cast hi
    exact div_le_div₀ hm (hg i hi) hb (by linarith)
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul, ← down, ← mul_div_assoc, div_le_div_iff₀ hb (by linarith)]
  have : 0 ≤ m * ((2 * v y - down flip v y) * (Fintype.card ι + 2 - 4 * v y)) :=
    mul_nonneg hm (mul_nonneg (by linarith) (by linarith))
  nlinarith

end FlipScore

end Parsimony
