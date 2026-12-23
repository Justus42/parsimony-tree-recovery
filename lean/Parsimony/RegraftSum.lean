module

public import Parsimony.EdgeScore
public import Parsimony.RegraftCone

/-!
# Counting characters for a single regraft

A partial character is weighted by the product of the elements `om d = ys d + xs d ω` at the leaves, where a leaf stands for
a subtree with `d` leaves (see `Distribution.lean`). The main result is `exists_parts`: hang a demand `c` first on the
edge `a b` of a tree, then on the edge `a' b'`. The weighted sum of `z ^ (first score) * (second score - first score)` is
determined by a list `l` of parts, the sizes of the subtrees along the path from the first edge to the second.
The function `phi1` computes this sum from the list, one part after the other, and `two_mul_phi1` gives its closed form:
the sum over both demands `c` is `Phi l`.
-/

@[expose] public section

namespace Parsimony.Regraft

open Polynomial PhyloTree

/-! ### Elements for subtrees -/

/-- The element of a subtree with `d` leaves. -/
noncomputable def om (d : ℕ) : QuadraticAlgebra ℤ[X] (2 * X) 1 := ⟨ys d, xs d⟩

@[simp] theorem om_zero : om 0 = 1 := by ext <;> simp [om]

theorem xs_succ (d : ℕ) : xs (d + 1) = xs d + ys d := by
  cases d with
  | zero => simp
  | succ d => rw [xs_add_two, ys_succ]

theorem om_succ (d : ℕ) : om (d + 1) = om 1 * om d := by
  ext
  · simp [om, ys_succ]
  · simp [om, ys_succ, xs_succ, add_comm]

theorem om_add (a b : ℕ) : om (a + b) = om a * om b := by
  induction a with
  | zero => simp
  | succ a ih => rw [show a + 1 + b = a + b + 1 by ring, om_succ, ih, om_succ a, mul_assoc]

theorem ys_add (a b : ℕ) : ys (a + b) = ys a * ys b + 2 * X * xs a * xs b := by
  have := congrArg QuadraticAlgebra.re (om_add a b)
  simpa [om, QuadraticAlgebra.re_mul] using this

theorem xs_add (a b : ℕ) : xs (a + b) = ys a * xs b + xs a * ys b + xs a * xs b := by
  have := congrArg QuadraticAlgebra.im (om_add a b)
  simpa [om, QuadraticAlgebra.im_mul] using this

/-- The weight of a state at a subtree with `d` leaves. -/
noncomputable def wt (d : ℕ) (s : Option Bool) : ℤ[X] := weight (om d) s

@[simp] theorem wt_none (d : ℕ) : wt d none = ys d := rfl
@[simp] theorem wt_some (d : ℕ) (b : Bool) : wt d (some b) = xs d := rfl

/-! ### Sums over the parts of a path -/

/-- The characters on the parts `l`, counted by the cost of joining them one after the other to the state `M`. -/
noncomputable def phi0 : List ℕ → Option Bool → ℤ[X]
  | [], _ => 1
  | d :: l, M => ∑ s, wt d s * (X ^ clash M s * phi0 l (join M s))

/-- The same, weighted by the difference of the costs of two trees: the second starts with the state `E` and gets the
demand `c` at the end, the first starts with `M`. -/
noncomputable def phi1 (c : Bool) : List ℕ → Option Bool → Option Bool → ℤ[X]
  | [], E, _ => ((clash E (some c) : ℕ) : ℤ[X])
  | d :: l, E, M => ∑ s, wt d s * (X ^ clash M s *
      (phi1 c l (join E s) (join M s) + (((clash E s : ℕ) : ℤ[X]) - ((clash M s : ℕ) : ℤ[X])) * phi0 l (join M s)))

theorem phi0_eq (l : List ℕ) : phi0 l none = ys l.sum + 2 * xs l.sum ∧
    ∀ b, phi0 l (some b) = ys l.sum + xs l.sum + X * xs l.sum := by
  induction l with
  | nil => simp [phi0]
  | cons d l ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [phi0, Fintype.sum_option, Fintype.sum_bool, List.sum_cons, xs_add, ys_add]
    constructor
    · simp [join, clash, h0, h1]; ring
    · rintro (_ | _) <;> simp [join, clash, h0, h1] <;> ring

/-- The closed forms on the five pairs of states that occur. -/
theorem two_mul_phi1 (c : Bool) (l : List ℕ) :
    2 * phi1 c l none (some c) = ys l.sum + (1 - 2 * X) * xs l.sum - pis l + 2 * X * (del l).2 ∧
    2 * phi1 c l (some c) (some c) = ys l.sum + xs l.sum - pis l ∧
    2 * phi1 c l (some !c) none = 4 * xs l.sum + 2 * (del l).1 ∧
    2 * phi1 c l (some !c) (some !c) = ys l.sum + xs l.sum + pis l ∧
    2 * phi1 c l none none = 2 * xs l.sum := by
  induction l with
  | nil => cases c <;> simp [phi1, clash, pis, del] <;> norm_num
  | cons d l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨p0, p1⟩ := phi0_eq l
    simp only [phi1, Fintype.sum_option, Fintype.sum_bool, List.sum_cons, xs_add, ys_add, pis, del, xs_succ]
    cases c <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 h3 h4 h5 ⊢ <;>
      simp only [join, clash, p0, p1, wt_none, wt_some, reduceCtorEq, ite_true, ite_false, pow_zero, pow_one,
        Nat.cast_zero, Nat.cast_one, Bool.false_eq_true]
    all_goals
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · linear_combination ys d * h1 + xs d * h2 + X * xs d * h3
      · linear_combination (ys d + xs d) * h2 + X * xs d * h5
      · linear_combination ys d * h3 + xs d * (h1 + h4)
      · linear_combination (ys d + xs d) * h4 + X * xs d * h5
      · linear_combination ys d * h5 + xs d * (h2 + h4)

theorem sum_phi1 (l : List ℕ) : ∑ c, phi1 c l none (some c) = Phi l := by
  have h := fun c => (two_mul_phi1 c l).1
  have h2 : (2 : ℤ[X]) * ∑ c, phi1 c l none (some c) = 2 * Phi l := by
    rw [Fintype.sum_bool, mul_add, h, h, Phi, xs_succ]; ring
  exact mul_left_cancel₀ two_ne_zero h2

/-! ### Splitting and contracting sums over partial characters -/

section Sums

open Finset

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]

/-- Summing over the state of one leaf first. -/
theorem sum_split (w : X → Option Bool → R) (v : X)
    (G : Option Bool → ({j : X // j ≠ v} → Option Bool) → R) :
    ∑ f : X → Option Bool, (∏ j, w j (f j)) * G (f v) (fun j => f j.1) =
      ∑ s, w v s * ∑ f : {j : X // j ≠ v} → Option Bool, (∏ j, w j.1 (f j)) * G s f := by
  let e := Equiv.funSplitAt v (Option Bool)
  have ev : ∀ r f, e.symm (r, f) v = r := fun r f => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have en : ∀ r f (j : {j : X // j ≠ v}), e.symm (r, f) j.1 = f j := fun r f j => by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ v, ev, prod_congr rfl fun (j : {j // j ≠ v}) _ => by rw [en],
    show (fun j : {j // j ≠ v} => e.symm (s, f) j.1) = f from funext (en s f), mul_assoc]

/-- Contracting two leaves in a sum, with Fitch's rule. -/
theorem sum_contract (z : R) (c : X → QuadraticAlgebra R (2 * z) 1) {x y : X} (h : x ≠ y)
    {H : (X → Option Bool) → R} {H' : ({j : X // j ≠ y} → Option Bool) → R}
    (hH : ∀ f, H f = z ^ clash (f x) (f y) * H' (joinAt f x y)) :
    ∑ f : X → Option Bool, (∏ j, weight (c j) (f j)) * H f =
      ∑ f : {j : X // j ≠ y} → Option Bool, (∏ j, weight (mulAt z c x y j) (f j)) * H' f := by
  let x' : {j : X // j ≠ y} := ⟨x, h⟩
  let fill (s : Option Bool) (f : {j // j ≠ x'} → Option Bool) (j : {j : X // j ≠ y}) : Option Bool :=
    if hj : j = x' then s else f ⟨j, hj⟩
  have hfill : ∀ (s : Option Bool) (f : {j : X // j ≠ y} → Option Bool),
      (fun j => if j = x' then s else f j) = fill s fun j => f j.1 := fun s f => by
    ext1 j; by_cases hj : j = x' <;> simp [fill, hj]
  have h1 := sum_split (fun j => weight (c j)) y fun r f => z ^ clash (f x') r * H' fun j =>
    if j = x' then join (f x') r else f j
  have h2 := sum_split (fun j => weight (mulAt z c x y j)) x' fun s f => H' (fill s f)
  have h3 : ∀ f : {j : X // j ≠ y} → Option Bool, fill (f x') (fun j => f j.1) = f := fun f => by
    ext1 j; by_cases hj : j = x' <;> simp [fill, hj]
  replace h2 := (sum_congr rfl fun f _ => by rw [h3 f]).symm.trans h2
  have hw : ∀ j : {j // j ≠ x'}, mulAt z c x y j.1 = c j.1.1 := fun j =>
    ite_eq_right fun e => j.2 (Subtype.ext e)
  have hj : ∀ f, joinAt f x y = fun j => if j = x' then join (f x) (f y) else f j.1 := fun f => by
    ext1 j; simp [joinAt, x', Subtype.ext_iff]
  rw [h2, sum_congr rfl fun f _ => by rw [hH, hj]]
  refine h1.trans ?_
  have h4 : ∀ r, ∑ f : {j : X // j ≠ y} → Option Bool, (∏ j, weight (c j.1) (f j)) *
      (z ^ clash (f x') r * H' fun j => if j = x' then join (f x') r else f j) =
      ∑ s, weight (c x) s * ∑ f : {j // j ≠ x'} → Option Bool, (∏ j, weight (c j.1.1) (f j)) *
        (z ^ clash s r * H' (fill (join s r) f)) := fun r => by
    rw [← sum_split (fun j : {j : X // j ≠ y} => weight (c j.1)) x' fun s f =>
      z ^ clash s r * H' (fill (join s r) f)]
    exact sum_congr rfl fun f _ => by rw [hfill]
  rw [sum_congr rfl fun r _ => by rw [h4]]
  simp only [hw, show mulAt z c x y x' = c x * c y from ite_eq_left rfl]
  have h5 := sum_weight_mul z (c x) (c y) fun s =>
    ∑ f : {j // j ≠ x'} → Option Bool, (∏ j, weight (c j.1.1) (f j)) * H' (fill s f)
  rw [← h5]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun f _ => by ring

end Sums

section Tree

open Finset

/-- The sizes after contracting two leaves. -/
def addAt {X : Type*} [DecidableEq X] (m : X → ℕ) (x y : X) (j : {j : X // j ≠ y}) : ℕ :=
  if j.1 = x then m x + m y else m j.1

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem mulAt_om (m : X → ℕ) (x y : X) (j : {j : X // j ≠ y}) :
    mulAt (Polynomial.X : ℤ[X]) (fun j => om (m j)) x y j = om (addAt m x y j) := by
  unfold mulAt addAt
  split_ifs
  · rw [om_add]
  · rfl

theorem sum_addAt (m : X → ℕ) {x y : X} (h : x ≠ y) : ∑ j, addAt m x y j = ∑ j, m j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ y, Fintype.sum_eq_add_sum_subtype_ne _ (⟨x, h⟩ : {j // j ≠ y}),
    Fintype.sum_eq_add_sum_subtype_ne (fun j : {j // j ≠ y} => m j.1) ⟨x, h⟩]
  have : ∀ j : {j : {j // j ≠ y} // j ≠ ⟨x, h⟩}, addAt m x y j.1 = m j.1.1 := fun j =>
    ite_eq_right fun e => j.2 (Subtype.ext e)
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp only [addAt, ite_true]
  ring

/-- Contracting two leaves in a sum weighted by sizes. -/
theorem sum_contract_om (m : X → ℕ) {x y : X} (h : x ≠ y)
    {H : (X → Option Bool) → ℤ[X]} {H' : ({j : X // j ≠ y} → Option Bool) → ℤ[X]}
    (hH : ∀ f, H f = Polynomial.X ^ clash (f x) (f y) * H' (joinAt f x y)) :
    ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * H f =
      ∑ f : {j : X // j ≠ y} → Option Bool, (∏ j, wt (addAt m x y j) (f j)) * H' f := by
  have := sum_contract (Polynomial.X : ℤ[X]) (fun j => om (m j)) h hH
  simp only [mulAt_om] at this
  exact this

/-- A leaf of size 0 has no state. -/
theorem sum_zero (m : X → ℕ) {v : X} (hv : m v = 0) (G : ({j : X // j ≠ v} → Option Bool) → ℤ[X]) :
    ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * G (fun j => f j.1) =
      ∑ f : {j : X // j ≠ v} → Option Bool, (∏ j, wt (m j.1) (f j)) * G f := by
  rw [sum_split (fun j => wt (m j)) v fun _ f => G f]
  simp [Fintype.sum_option, hv]

end Tree

end Parsimony.Regraft
