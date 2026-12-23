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

/-- With two leaves every edge joins them. -/
theorem edge_of_card_eq_two {T : PhyloTree X} (hX : Fintype.card X = 2) {x y : X} (hne : x ≠ y) {a b : T.V}
    (hab : T.graph.Adj a b) : (a = T.leaf x ∧ b = T.leaf y) ∨ (a = T.leaf y ∧ b = T.leaf x) := by
  have h0 := card_inner (T := T) hX.ge
  have hall : ∀ v : T.V, ∃ z, T.leaf z = v := fun v => by
    by_contra hv
    have : Finite T.V := T.finite
    have : Nonempty {v // v ∉ Set.range T.leaf} := ⟨⟨v, hv⟩⟩
    have := Nat.card_pos (α := {v // v ∉ Set.range T.leaf})
    omega
  have hXc : ∀ z, z = x ∨ z = y := fun z => by
    by_contra hcon
    push Not at hcon
    have h3 : ({x, y, z} : Finset X).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hne, hcon.1.symm, hcon.2.symm, rfl⟩
    have := Finset.card_le_univ ({x, y, z} : Finset X)
    omega
  obtain ⟨u, rfl⟩ := hall a
  obtain ⟨v, rfl⟩ := hall b
  rcases hXc u with rfl | rfl <;> rcases hXc v with rfl | rfl
  exacts [(hab.ne rfl).elim, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, (hab.ne rfl).elim]

/-- Two leaves, one of them of size 0. -/
theorem sum_size_two (hX : Fintype.card X = 2) {x y : X} (hyx : y ≠ x) {m : X → ℕ} (hx : m x = 0) :
    ∑ j, m j = m y := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ y]
  have : ∀ j : {j // j ≠ y}, m j.1 = 0 := fun j => by
    rcases eq_or_ne j.1 x with h | h
    · rw [h, hx]
    · exfalso
      have h3 : ({x, y, j.1} : Finset X).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, hyx.symm, h.symm, j.2.symm, rfl⟩
      have := Finset.card_le_univ ({x, y, j.1} : Finset X)
      omega
  simp [this]

theorem sum_two (hX : Fintype.card X = 2) {x y : X} (hyx : y ≠ x) {m : X → ℕ} (hx : m x = 0)
    (G : Option Bool → ℤ[X]) :
    ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * G (f y) = ∑ s, wt (m y) s * G s := by
  have hone : ∑ f : {j // j ≠ y} → Option Bool, ∏ j, wt (m j.1) (f j) = 1 := by
    have : ∀ j : {j // j ≠ y}, m j.1 = 0 := fun j =>
      Finset.sum_eq_zero_iff.1 (by
        have := Fintype.sum_eq_add_sum_subtype_ne m y
        have := sum_size_two hX hyx hx
        omega : ∑ j : {j // j ≠ y}, m j.1 = 0) j (mem_univ _)
    simp only [this]
    rw [← Fintype.prod_sum (fun (_ : {j // j ≠ y}) s => wt 0 s)]
    simp [Fintype.sum_option]
  rw [sum_split (fun j => wt (m j)) y fun s _ => G s]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul, hone, one_mul]

/-- Splitting off a leaf, whose size becomes 0. -/
theorem sum_split_update (m : X → ℕ) (x : X) (G : Option Bool → (X → Option Bool) → ℤ[X])
    (hG : ∀ s f r, G s (Function.update f x r) = G s f) :
    ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * G (f x) f =
      ∑ s, wt (m x) s * ∑ f : X → Option Bool, (∏ j, wt (Function.update m x 0 j) (f j)) * G s f := by
  let ext (g : {j // j ≠ x} → Option Bool) (j : X) : Option Bool := if h : j = x then none else g ⟨j, h⟩
  have he : ∀ s f, G s f = G s (ext fun j => f j.1) := fun s f => by
    rw [← hG s f none]
    congr 1
    ext1 j
    by_cases h : j = x
    · subst h; simp [ext]
    · simp [ext, h]
  rw [sum_congr rfl fun f _ => by rw [he], sum_split (fun j => wt (m j)) x fun s g => G s (ext g)]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  have h0 := sum_zero (Function.update m x 0) (v := x) (by simp) fun g => G s (ext g)
  simp only [← he] at h0
  rw [h0]
  exact sum_congr rfl fun f _ => by
    congr 1
    exact prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2]

omit [Fintype X] in
theorem update_joinAt (f : X → Option Bool) {x v : X} (h : x ≠ v) (r : Option Bool) :
    Function.update (joinAt f x v) ⟨x, h⟩ r = Function.update (fun j : {j // j ≠ v} => f j.1) ⟨x, h⟩ r := by
  ext1 j
  by_cases hj : j = ⟨x, h⟩
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, joinAt, ite_eq_right fun e => hj (Subtype.ext e)]

/-- **From a leaf to an edge.** The leaf `x` has size 0 and gets a state by hand: `M` for the first score, `E` for the
second. Between it and the edge `a b` there is a path; `L` are the sizes of the subtrees along the path. -/
theorem exists_parts_leaf (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X),
    Fintype.card X = n + 2 → ∀ (x : X) (m : X → ℕ), m x = 0 → (∀ y, y ≠ x → 1 ≤ m y) →
    ∀ {a b : T.V}, T.graph.Adj a b → ∃ L : List ℕ, (∀ d ∈ L, 1 ≤ d) ∧ L.sum = ∑ j, m j ∧ L ≠ [] ∧
      (2 ≤ L.length ∨ a = T.leaf x ∨ b = T.leaf x) ∧ ∀ c E M,
      ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * Polynomial.X ^ T.partialScore (Function.update f x M) =
        phi0 L M ∧
      ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * (Polynomial.X ^ T.partialScore (Function.update f x M) *
        (((T.edgeScore a b (Function.update f x E) (some c) : ℕ) : ℤ[X]) -
          ((T.partialScore (Function.update f x M) : ℕ) : ℤ[X]))) = phi1 c L E M := by
  induction n with
  | zero =>
    intro X _ _ T hX x m hx hm a b hab
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨y, hyx⟩ := exists_ne x
    have hP : ∀ f r, T.partialScore (Function.update f x r) = clash r (f y) := fun f r => by
      rw [partialScore_of_card_eq_two hX hyx.symm, Function.update_self, Function.update_of_ne hyx]
    have hsum := sum_size_two hX hyx hx
    have key := sum_two hX hyx hx
    have hE : ∀ f E c, T.edgeScore a b (Function.update f x E) (some c) =
        clash E (some c) + clash (join E (some c)) (f y) := fun f E c => by
      have hadj := edge_of_card_eq_two hX hyx.symm hab
      have : T.edgeScore a b (Function.update f x E) (some c) =
          T.edgeScore (T.leaf x) (T.leaf y) (Function.update f x E) (some c) := by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact edgeScore_comm _ _ _ _
      have hyxadj : T.graph.Adj (T.leaf y) (T.leaf x) := by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hab.symm, hab]
      rw [this, edgeScore_leaf hyxadj, Function.update_self, Function.update_idem, hP]
    refine ⟨[m y], by simpa using hm y hyx, by simp [hsum], by simp, .inr ?_, fun c E M => ⟨?_, ?_⟩⟩
    · rcases edge_of_card_eq_two hX hyx.symm hab with ⟨h, -⟩ | ⟨-, h⟩
      exacts [.inl h, .inr h]
    · simp only [hP, phi0, mul_one]
      exact key fun s => Polynomial.X ^ clash M s
    · simp only [hP, hE, phi0, phi1]
      refine (key fun s => Polynomial.X ^ clash M s *
        (((clash E (some c) + clash (join E (some c)) s : ℕ) : ℤ[X]) - ((clash M s : ℕ) : ℤ[X]))).trans ?_
      refine sum_congr rfl fun s _ => ?_
      have h1 : clash E (some c) + clash (join E (some c)) s = clash E s + clash (join E s) (some c) := by
        have := clash_join E s (some c)
        have h2 := clash_join E (some c) s
        rw [clash_comm (some c) s, join_comm (some c) s] at h2
        omega
      rw [h1]
      push_cast
      ring
  | succ n ih =>
    intro X _ _ T hX x m hx hm a b hab
    obtain ⟨u, w, p, h, ⟨hau, haw⟩, hbu, hbw⟩ := exists_isCherry_edge (by omega) hab
    -- the leaf is in the cherry
    have step : ∀ v, T.IsCherry x v p → a ≠ T.leaf x → a ≠ T.leaf v → b ≠ T.leaf x → b ≠ T.leaf v →
        ∃ L : List ℕ, (∀ d ∈ L, 1 ≤ d) ∧ L.sum = ∑ j, m j ∧ L ≠ [] ∧
      (2 ≤ L.length ∨ a = T.leaf x ∨ b = T.leaf x) ∧ ∀ c E M,
      ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * Polynomial.X ^ T.partialScore (Function.update f x M) =
        phi0 L M ∧
      ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * (Polynomial.X ^ T.partialScore (Function.update f x M) *
        (((T.edgeScore a b (Function.update f x E) (some c) : ℕ) : ℤ[X]) -
          ((T.partialScore (Function.update f x M) : ℕ) : ℤ[X]))) = phi1 c L E M := by
      intro v h ha1 ha2 hb1 hb2
      have hcard := card_ne_add_one v
      obtain ⟨L, h1, h2, h3, -, h4⟩ := ih (contract h) (by omega) ⟨x, h.ne⟩ (fun j => m j.1) hx
        (fun j hj => hm j.1 fun e => hj (Subtype.ext e)) (a := ⟨a, ha1, ha2⟩) (b := ⟨b, hb1, hb2⟩) hab
      have hP : ∀ f r, T.partialScore (Function.update f x r) = clash r (f v) +
          (contract h).partialScore (Function.update (fun j => f j.1) ⟨x, h.ne⟩ (join r (f v))) := fun f r => by
        rw [partialScore_contract h, joinAt_update_left h.ne, update_joinAt, Function.update_self,
          Function.update_of_ne h.ne.symm]
      have hE : ∀ f r c, T.edgeScore a b (Function.update f x r) (some c) = clash r (f v) +
          (contract h).edgeScore ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩
            (Function.update (fun j => f j.1) ⟨x, h.ne⟩ (join r (f v))) (some c) := fun f r c => by
        rw [edgeScore_contract h (a := ⟨a, ha1, ha2⟩) (b := ⟨b, hb1, hb2⟩) hab, joinAt_update_left h.ne,
          update_joinAt, Function.update_self, Function.update_of_ne h.ne.symm]
      refine ⟨m v :: L, ?_, ?_, by simp, .inl ?_, fun c E M => ⟨?_, ?_⟩⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        exacts [hm v h.ne.symm, h1 d hd]
      · rw [List.sum_cons, h2, Fintype.sum_eq_add_sum_subtype_ne _ v]
      · have := List.length_pos_iff.2 h3
        simp; omega
      · simp only [hP, phi0]
        refine (sum_split (fun j => wt (m j)) v fun s f => Polynomial.X ^ (clash M s +
          (contract h).partialScore (Function.update f ⟨x, h.ne⟩ (join M s)))).trans ?_
        refine sum_congr rfl fun s _ => ?_
        rw [← (h4 c E (join M s)).1]
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun f _ => by rw [pow_add]; ring
      · simp only [hP, hE, phi1]
        refine (sum_split (fun j => wt (m j)) v fun s f => Polynomial.X ^ (clash M s +
          (contract h).partialScore (Function.update f ⟨x, h.ne⟩ (join M s))) *
          (((clash E s + (contract h).edgeScore ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩
            (Function.update f ⟨x, h.ne⟩ (join E s)) (some c) : ℕ) : ℤ[X]) - ((clash M s +
          (contract h).partialScore (Function.update f ⟨x, h.ne⟩ (join M s)) : ℕ) : ℤ[X]))).trans ?_
        refine sum_congr rfl fun s _ => ?_
        rw [← (h4 c E (join M s)).1, ← (h4 c (join E s) (join M s)).2]
        congr 1
        rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun f _ => by rw [pow_add]; push_cast; ring
    by_cases hxu : x = u
    · subst hxu; exact step w h hau haw hbu hbw
    by_cases hxw : x = w
    · subst hxw; exact step u h.symm haw hau hbw hbu
    have hcard := card_ne_add_one w
    obtain ⟨L, h1, h2, h3, h5, h4⟩ := ih (contract h) (by omega) ⟨x, hxw⟩ (addAt m u w)
      (by simp [addAt, hxu, hx])
      (fun j hj => by
        have := hm u (Ne.symm hxu)
        have := hm j.1 fun e => hj (Subtype.ext e)
        unfold addAt; split_ifs <;> omega)
      (a := ⟨a, hau, haw⟩) (b := ⟨b, hbu, hbw⟩) hab
    have hP : ∀ f r, T.partialScore (Function.update f x r) = clash (f u) (f w) +
        (contract h).partialScore (Function.update (joinAt f u w) ⟨x, hxw⟩ r) := fun f r => by
      rw [partialScore_contract h, joinAt_update_of_ne f hxu hxw, Function.update_of_ne (Ne.symm hxu),
        Function.update_of_ne (Ne.symm hxw)]
    have hE : ∀ f r c, T.edgeScore a b (Function.update f x r) (some c) = clash (f u) (f w) +
        (contract h).edgeScore ⟨a, hau, haw⟩ ⟨b, hbu, hbw⟩
          (Function.update (joinAt f u w) ⟨x, hxw⟩ r) (some c) := fun f r c => by
      rw [edgeScore_contract h (a := ⟨a, hau, haw⟩) (b := ⟨b, hbu, hbw⟩) hab, joinAt_update_of_ne f hxu hxw,
        Function.update_of_ne (Ne.symm hxu), Function.update_of_ne (Ne.symm hxw)]
    have hleaf : ((contract h).leaf ⟨x, hxw⟩).1 = T.leaf x := contract_leaf_of_ne h hxu
    refine ⟨L, h1, h2.trans (sum_addAt m h.ne), h3, ?_, fun c E M => ⟨?_, ?_⟩⟩
    · rcases h5 with h5 | h5 | h5
      · exact .inl h5
      · exact .inr (.inl ((congrArg Subtype.val h5).trans hleaf))
      · exact .inr (.inr ((congrArg Subtype.val h5).trans hleaf))
    · rw [← (h4 c E M).1]
      exact sum_contract_om m h.ne fun f => by rw [hP, pow_add]
    · rw [← (h4 c E M).2]
      exact sum_contract_om m h.ne fun f => by rw [hP, hE, pow_add]; push_cast; ring

/-- **From an edge to an edge.** The demand `c` hangs at the edge `a b` for the first score and at `a' b'` for the
second; `L` are the sizes of the subtrees along the path from one edge to the other. -/
theorem exists_parts (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X),
    Fintype.card X = n + 2 → ∀ m : X → ℕ, (∀ y, 1 ≤ m y) →
    ∀ {a b a' b' : T.V}, T.graph.Adj a b → T.graph.Adj a' b' →
    ∃ L : List ℕ, (∀ d ∈ L, 1 ≤ d) ∧ L.sum = ∑ j, m j ∧ (3 ≤ L.length ∨ s(a, b) = s(a', b')) ∧ ∀ c,
      ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * (Polynomial.X ^ T.edgeScore a b f (some c) *
        (((T.edgeScore a' b' f (some c) : ℕ) : ℤ[X]) - ((T.edgeScore a b f (some c) : ℕ) : ℤ[X]))) =
      phi1 c L none (some c) := by
  -- the first edge ends in a leaf
  have start : ∀ (n : ℕ) {X : Type _} [Fintype X] [DecidableEq X] (T : PhyloTree X),
    Fintype.card X = n + 2 → ∀ m : X → ℕ, (∀ y, 1 ≤ m y) →
    ∀ {b a' b' : T.V} (x : X), T.graph.Adj (T.leaf x) b → T.graph.Adj a' b' →
    ∃ L : List ℕ, (∀ d ∈ L, 1 ≤ d) ∧ L.sum = ∑ j, m j ∧ (3 ≤ L.length ∨ s(T.leaf x, b) = s(a', b')) ∧ ∀ c,
      ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * (Polynomial.X ^ T.edgeScore (T.leaf x) b f (some c) *
        (((T.edgeScore a' b' f (some c) : ℕ) : ℤ[X]) - ((T.edgeScore (T.leaf x) b f (some c) : ℕ) : ℤ[X]))) =
      phi1 c L none (some c) := by
    intro n X _ _ T hX m hm b a' b' x hab hab'
    obtain ⟨L, h1, h2, h3, h5, h4⟩ := exists_parts_leaf n T hX x (Function.update m x 0) (by simp)
      (fun y hy => by simpa [hy] using hm y) hab'
    refine ⟨m x :: L, ?_, ?_, ?_, fun c => ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      exacts [hm x, h1 d hd]
    · rw [List.sum_cons, h2, Fintype.sum_eq_add_sum_subtype_ne _ x, Fintype.sum_eq_add_sum_subtype_ne m x,
        Function.update_self, zero_add]
      congr 1
      exact sum_congr rfl fun j _ => Function.update_of_ne j.2 _ _
    · rcases h5 with h5 | rfl | rfl
      · left; simp; omega
      · right; rw [eq_of_adj_leaf hab.symm hab'.symm]
      · right; rw [eq_of_adj_leaf hab.symm hab', Sym2.eq_swap]
    · have h6 := sum_split_update m x (fun s f => Polynomial.X ^ (clash s (some c) +
          T.partialScore (Function.update f x (join s (some c)))) *
        (((T.edgeScore a' b' (Function.update f x s) (some c) : ℕ) : ℤ[X]) - ((clash s (some c) +
          T.partialScore (Function.update f x (join s (some c))) : ℕ) : ℤ[X])))
        (fun s f r => by simp only [Function.update_idem])
      simp only [Function.update_eq_self] at h6
      simp only [edgeScore_leaf hab.symm]
      rw [h6, phi1]
      refine sum_congr rfl fun s _ => ?_
      congr 1
      rw [clash_comm (some c) s, join_comm (some c) s, show join none s = s from rfl,
        ← (h4 c s (join s (some c))).1, ← (h4 c s (join s (some c))).2, mul_add, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib]
      exact sum_congr rfl fun f _ => by rw [pow_add]; push_cast; simp [clash]; ring
  induction n with
  | zero =>
    intro X _ _ T hX m hm a b a' b' hab hab'
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, y, hne⟩ := exists_pair_ne X
    rcases edge_of_card_eq_two hX hne hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [start 0 T hX m hm x hab hab', start 0 T hX m hm y hab hab']
  | succ n ih =>
    intro X _ _ T hX m hm a b a' b' hab hab'
    by_cases ha : ∃ x, T.leaf x = a
    · obtain ⟨x, rfl⟩ := ha
      exact start (n + 1) T hX m hm x hab hab'
    by_cases hb : ∃ x, T.leaf x = b
    · obtain ⟨x, rfl⟩ := hb
      simp only [edgeScore_comm a, Sym2.eq_swap (a := a)]
      exact start (n + 1) T hX m hm x hab.symm hab'
    push Not at ha hb
    obtain ⟨u, w, p, h, ⟨hau, haw⟩, hbu, hbw⟩ := exists_isCherry_edge (by omega) hab'
    have hcard := card_ne_add_one w
    obtain ⟨L, h1, h2, h3, h4⟩ := ih (contract h) (by omega) (addAt m u w)
      (fun j => by
        have := hm u
        have := hm j.1
        unfold addAt; split_ifs <;> omega)
      (a := ⟨a, (ha _).symm, (ha _).symm⟩) (b := ⟨b, (hb _).symm, (hb _).symm⟩)
      (a' := ⟨a', hau, haw⟩) (b' := ⟨b', hbu, hbw⟩) hab hab'
    refine ⟨L, h1, h2.trans (sum_addAt m h.ne), ?_, fun c => ?_⟩
    · refine h3.imp id fun e => ?_
      have := congrArg (Sym2.map (Subtype.val : (contract h).V → T.V)) e
      exact this
    · rw [← h4 c]
      refine sum_contract_om m h.ne fun f => ?_
      rw [edgeScore_contract h (a := ⟨a, (ha _).symm, (ha _).symm⟩) (b := ⟨b, (hb _).symm, (hb _).symm⟩) hab,
        edgeScore_contract h (a := ⟨a', hau, haw⟩) (b := ⟨b', hbu, hbw⟩) hab', pow_add]
      push_cast
      ring

/-- **The message of a subtree.** Seen from the leaf `j`, all other leaves together act like one leaf of their size. -/
theorem sum_message (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X),
    Fintype.card X = n + 2 → ∀ (j : X) (m : X → ℕ), m j = 0 → ∀ H : Option Bool → ℤ[X],
    ∑ f : X → Option Bool, (∏ i, wt (m i) (f i)) *
      (Polynomial.X ^ T.partialScore (Function.update f j none) * H (T.message f j)) =
      ∑ s, wt (∑ i, m i) s * H s := by
  induction n with
  | zero =>
    intro X _ _ T hX j m hj H
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨y, hy⟩ := exists_ne j
    rw [sum_size_two hX hy hj, ← sum_two hX hy hj]
    refine sum_congr rfl fun f _ => ?_
    rw [message_of_card_eq_two hX hy.symm, partialScore_of_card_eq_two hX hy.symm]
    simp [clash]
  | succ n ih =>
    intro X _ _ T hX j m hj H
    obtain ⟨u, w, p, h, hu, hw⟩ := T.exists_isCherry_ne n hX j
    have hcard := card_ne_add_one w
    rw [← sum_addAt m h.ne, ← ih (contract h) (by omega) ⟨j, hw.symm⟩ (addAt m u w) (by simp [addAt, hu.symm, hj])]
    refine sum_contract_om m h.ne fun f => ?_
    rw [partialScore_contract h, joinAt_update_of_ne f hu.symm hw.symm, Function.update_of_ne hu,
      Function.update_of_ne hw, message_contract h f hu.symm hw.symm, pow_add, mul_assoc]

end Tree

end Parsimony.Regraft
