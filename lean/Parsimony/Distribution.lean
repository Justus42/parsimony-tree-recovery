module

public import Parsimony.Partial
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Ring

/-!
# What two trees with the same leaves have in common, and where they differ

* `card_alignment_eq`: for every `m`, two trees with the same leaves have equally many characters with
  score `m`.
* `score_eq_zero_iff_const`, `score_eq_zero_congr`: score 0 means constant, on every tree.
* `exists_score_one_two_le`: if the trees differ, some character has score 1 on the first and at least 2 on
  the second.

For the first one, characters are counted by a polynomial in `z`, where `z ^ m` stands for score `m`. Every
leaf carries an element `r + s ω` of the quadratic algebra with `ω² = 2z + ω`: weight `s` for each of the two
states, weight `r` for no demand. Contracting a cherry multiplies the two elements. The algebra is
commutative and associative, so the result does not depend on the shape of the tree.
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset

section Weight

variable {R : Type*} [CommRing R] (z : R)

/-- The weight of a state in the element `r + s ω`. -/
def weight {a b : R} (e : QuadraticAlgebra R a b) : Option Bool → R
  | none => e.re
  | some _ => e.im

/-- Multiplication in the algebra is Fitch's rule for two subtrees. -/
theorem sum_weight_mul (c d : QuadraticAlgebra R (2 * z) 1) (H : Option Bool → R) :
    ∑ r, ∑ s, weight c s * weight d r * (z ^ clash s r * H (join s r)) =
      ∑ s, weight (c * d) s * H s := by
  simp only [Fintype.sum_option, Fintype.sum_bool, weight, clash, join, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  simp
  ring

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- All partial characters, weighted by the elements at the leaves and counted by score. -/
noncomputable def weightedSum (T : PhyloTree X) (c : X → QuadraticAlgebra R (2 * z) 1) : R :=
  ∑ f : X → Option Bool, (∏ x, weight (c x) (f x)) * z ^ T.partialScore f

/-- The elements after contracting a cherry. -/
def mulAt (c : X → QuadraticAlgebra R (2 * z) 1) (x y : X) (j : {j : X // j ≠ y}) :
    QuadraticAlgebra R (2 * z) 1 :=
  if j.1 = x then c x * c y else c j.1

theorem prod_mulAt (c : X → QuadraticAlgebra R (2 * z) 1) {x y : X} (h : x ≠ y) :
    ∏ j, mulAt z c x y j = ∏ j, c j := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ y, Fintype.prod_eq_mul_prod_subtype_ne _ (⟨x, h⟩ : {j // j ≠ y}),
    Fintype.prod_eq_mul_prod_subtype_ne (fun j : {j // j ≠ y} => c j.1) ⟨x, h⟩]
  have : ∀ j : {j : {j // j ≠ y} // j ≠ ⟨x, h⟩}, mulAt z c x y j.1 = c j.1.1 := fun j =>
    ite_eq_right fun e => j.2 (Subtype.ext e)
  rw [Finset.prod_congr rfl fun j _ => this j]
  simp only [mulAt, ite_true]
  ring

theorem weightedSum_contract {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p)
    (c : X → QuadraticAlgebra R (2 * z) 1) :
    T.weightedSum z c = (contract h).weightedSum z (mulAt z c x y) := by
  let x' : {j : X // j ≠ y} := ⟨x, h.ne⟩
  let e := Equiv.funSplitAt y (Option Bool)
  let e' := Equiv.funSplitAt x' (Option Bool)
  have ey : ∀ r f, e.symm (r, f) y = r := fun r f => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have en : ∀ r f (j : {j : X // j ≠ y}), e.symm (r, f) j.1 = f j := fun r f j => by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  have ex' : ∀ s f, e'.symm (s, f) x' = s := fun r f => by simp [e', Equiv.funSplitAt, Equiv.piSplitAt]
  have en' : ∀ s f (j : {j // j ≠ x'}), e'.symm (s, f) j.1 = f j := fun r f j => by
    simp [e', Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  have hj : ∀ r s f, joinAt (e.symm (r, e'.symm (s, f))) x y = e'.symm (join s r, f) := fun r s f => by
    ext1 j
    by_cases hjx : j = x'
    · subst hjx
      rw [ex', joinAt, ite_eq_left rfl, ey, en r _ x', ex']
    · have hne : j.1 ≠ x := fun e => hjx (Subtype.ext e)
      rw [joinAt, ite_eq_right hne, en, en' s f ⟨j, hjx⟩, en' _ f ⟨j, hjx⟩]
  rw [weightedSum, weightedSum, ← e.symm.sum_comp, ← e'.symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hL : ∀ r, ∑ f, (∏ j, weight (c j) (e.symm (r, f) j)) * z ^ T.partialScore (e.symm (r, f)) =
      ∑ s, ∑ f, (∏ j : {j // j ≠ x'}, weight (c j.1.1) (f j)) * (weight (c x) s * weight (c y) r *
        (z ^ clash s r * z ^ (contract h).partialScore (e'.symm (join s r, f)))) := fun r => by
    rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => sum_congr rfl fun f _ => ?_
    rw [partialScore_contract h, hj, Fintype.prod_eq_mul_prod_subtype_ne _ y, ey,
      Fintype.prod_eq_mul_prod_subtype_ne _ x', pow_add,
      show e.symm (r, e'.symm (s, f)) x = s from (en r _ x').trans (ex' s f)]
    rw [prod_congr rfl fun (j : {j // j ≠ x'}) _ => by rw [en, en']]
    ring
  have hR : ∀ s, ∑ f, (∏ j, weight (mulAt z c x y j) (e'.symm (s, f) j)) *
      z ^ (contract h).partialScore (e'.symm (s, f)) =
      ∑ f, (∏ j : {j // j ≠ x'}, weight (c j.1.1) (f j)) * (weight (c x * c y) s *
        z ^ (contract h).partialScore (e'.symm (s, f))) := fun s => by
    refine sum_congr rfl fun f _ => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ x', ex',
      prod_congr rfl fun (j : {j // j ≠ x'}) _ => by
        rw [en', show mulAt z c x y j.1 = c j.1.1 from ite_eq_right fun e => j.2 (Subtype.ext e)],
      show mulAt z c x y x' = c x * c y from ite_eq_left rfl]
    ring
  rw [sum_congr rfl fun r _ => hL r, sum_congr rfl fun s _ => hR s,
    sum_congr rfl fun r _ => sum_comm, sum_comm, sum_comm (s := univ (α := Option Bool))]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_sum, ← sum_weight_mul z (c x) (c y) fun s => z ^ (contract h).partialScore (e'.symm (s, f)),
    mul_sum]
  exact sum_congr rfl fun r _ => (mul_sum _ _ _).symm

/-- The weighted sum depends only on the product of the elements at the leaves. -/
theorem weightedSum_eq (n : ℕ) : ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X),
    Fintype.card X = n + 2 → ∀ c : X → QuadraticAlgebra R (2 * z) 1,
      T.weightedSum z c = (∏ x, c x).re + 2 * (∏ x, c x).im := by
  induction n with
  | zero =>
    intro X _ _ T hX c
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, y, hne⟩ := exists_pair_ne X
    have hu : (univ : Finset X) = {x, y} := by
      refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
      rw [card_univ, hX, card_pair hne]
    let e := Equiv.funSplitAt y (Option Bool)
    have : Unique {j // j ≠ y} :=
      { default := ⟨x, hne⟩
        uniq := fun j => Subtype.ext (by
          have := mem_univ j.1
          rw [hu] at this
          simpa [j.2] using this) }
    have hs := sum_weight_mul z (c x) (c y) fun _ => 1
    rw [hu, prod_pair hne, weightedSum, ← e.symm.sum_comp, Fintype.sum_prod_type]
    have : ∀ r, ∑ f, (∏ j, weight (c j) (e.symm (r, f) j)) * z ^ T.partialScore (e.symm (r, f)) =
        ∑ s, weight (c x) s * weight (c y) r * (z ^ clash s r * 1) := fun r => by
      rw [← (Equiv.funUnique {j // j ≠ y} (Option Bool)).symm.sum_comp]
      refine sum_congr rfl fun s _ => ?_
      have h1 : e.symm (r, (Equiv.funUnique {j // j ≠ y} (Option Bool)).symm s) y = r := by
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
      have h2 : e.symm (r, (Equiv.funUnique {j // j ≠ y} (Option Bool)).symm s) x = s := by
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hne]
      rw [hu, prod_pair hne, partialScore_of_card_eq_two hX hne, h1, h2, mul_one]
    rw [sum_congr rfl fun r _ => this r, hs]
    simp only [Fintype.sum_option, Fintype.sum_bool, weight]
    ring
  | succ n ih =>
    intro X _ _ T hX c
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    have hcard := card_ne_add_one y
    rw [weightedSum_contract z h, ih (contract h) (by omega), prod_mulAt z c h.ne]

end Weight

variable {X : Type*} [Fintype X]

open Polynomial in
/-- The number of characters with score `m` is a coefficient of the weighted sum with `ω` at every leaf. -/
theorem coeff_weightedSum [DecidableEq X] (T : PhyloTree X) (m : ℕ) :
    (T.weightedSum (Polynomial.X : ℤ[X]) fun _ => ⟨0, 1⟩).coeff m = (T.alignment m).card := by
  have hinj : Function.Injective fun (f : Character X) x => some (f x) := fun f g h =>
    funext fun x => Option.some.inj (congrFun h x)
  have : T.weightedSum (Polynomial.X : ℤ[X]) (fun _ => ⟨0, 1⟩) =
      ∑ f : Character X, (Polynomial.X : ℤ[X]) ^ T.score f := by
    rw [weightedSum, ← sum_image (f := fun f => (∏ x, weight (R := ℤ[X]) (a := 2 * Polynomial.X) (b := 1)
      ⟨0, 1⟩ (f x)) * Polynomial.X ^ T.partialScore f) (g := fun (f : Character X) x => some (f x))
      (s := univ) hinj.injOn |>.trans (sum_congr rfl fun f _ => by
        rw [partialScore_some]; simp [weight])]
    refine (sum_subset (subset_univ _) fun f _ hf => ?_).symm
    obtain ⟨x, hx⟩ : ∃ x, f x = none := by
      by_contra hcon
      push Not at hcon
      choose g hg using fun x => Option.ne_none_iff_exists'.1 (hcon x)
      exact hf (mem_image.2 ⟨g, mem_univ _, (funext hg).symm⟩)
    rw [prod_eq_zero (mem_univ x) (by rw [hx]; rfl), zero_mul]
  rw [this, ← lcoeff_apply, map_sum, alignment, card_filter]
  push_cast
  exact sum_congr (by ext; simp) fun f _ => by rw [lcoeff_apply, coeff_X_pow]; simp only [eq_comm]

/-- With at most one leaf every character has score 0. -/
theorem score_eq_zero_of_card_le_one (h : Fintype.card X ≤ 1) (T : PhyloTree X) (f : Character X) :
    T.score f = 0 :=
  have := Fintype.card_le_one_iff_subsingleton.1 h
  score_eq_zero_iff.2 fun x y => congrArg f (Subsingleton.elim x y)

/-- **Equal distribution.** For every `m`, two trees with the same leaves have equally many characters with
score `m`. -/
theorem card_alignment_eq (T T' : PhyloTree X) (m : ℕ) : (T.alignment m).card = (T'.alignment m).card := by
  classical
  rcases Nat.lt_or_ge (Fintype.card X) 2 with h | h
  · have : T.alignment m = T'.alignment m := by
      ext f
      rw [mem_alignment, mem_alignment, score_eq_zero_of_card_le_one (by omega),
        score_eq_zero_of_card_le_one (by omega)]
    rw [this]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h
    have h1 := T.coeff_weightedSum m
    rw [weightedSum_eq _ n T hn, ← weightedSum_eq _ n T' hn, coeff_weightedSum] at h1
    exact_mod_cast h1.symm

omit [Fintype X] in
/-- Score 0 means constant. -/
theorem score_eq_zero_iff_const [Nonempty X] {T : PhyloTree X} {f : Character X} :
    T.score f = 0 ↔ ∃ b, f = fun _ => b := by
  rw [score_eq_zero_iff]
  exact ⟨fun h => ⟨f (Classical.arbitrary X), funext fun x => h _ _⟩, fun ⟨b, hb⟩ x y => by rw [hb]⟩

omit [Fintype X] in
/-- The characters with score 0 are the same on all trees. -/
theorem score_eq_zero_congr (T T' : PhyloTree X) (f : Character X) : T.score f = 0 ↔ T'.score f = 0 := by
  rw [score_eq_zero_iff, score_eq_zero_iff]

/-- **A missing split.** If two trees with at least two leaves differ, some character has score 1 on the
first and at least 2 on the second. -/
theorem exists_score_one_two_le (h : 2 ≤ Fintype.card X) {T T' : PhyloTree X} (hne : ¬ T.Same T') :
    ∃ f, T.score f = 1 ∧ 2 ≤ T'.score f := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h
  by_contra hcon
  push Not at hcon
  exact hne (same_of_score_one n T T' hn fun f hf => Nat.lt_succ_iff.1 (hcon f hf))

end Parsimony.PhyloTree
