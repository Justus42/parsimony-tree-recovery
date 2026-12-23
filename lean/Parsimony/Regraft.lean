module

public import Parsimony.Graft
public import Parsimony.RegraftSum
public import Parsimony.Expand

/-!
# A tree beats every tree that arises by moving one subtree

`T.IsRegraft S`: cut a subtree off `T`, and hang it onto an edge of the rest, so that `S` arises.

* `IsRegraft.totalScore_lt`: for `k ≥ 1` and `n ≥ 3 k + 3` leaves, every such `S` that differs from `T` has a larger total
  score on `A_k(T)`. The bound on `n` is the one of the conjecture.
* `isUniqueMPTree_of_exists_better`: if every tree `S` that differs from `T` can be improved by moving one subtree, then
  `T` is the unique maximum parsimony tree. This hypothesis is open. The conclusion does not use the first theorem.
-/

@[expose] public section

namespace Parsimony

open Finset Polynomial Regraft

namespace PhyloTree

universe u

/-! ### Moving one subtree -/

/-- `S` arises from `T` by **moving one subtree** (subtree pruning and regrafting): the leaves `X` are divided into the
leaves `Z` of the subtree and the other leaves `Y`. There are a tree `R` on `Y`, the rest, and a tree `P`, the subtree
with its root as an additional leaf `none`. `T` is `R` with the subtree at the edge `a b`, and `S` is `R` with the
same subtree at the edge `a' b'`. "Is" means `Same`: up to the names of the inner vertices. -/
def IsRegraft {X : Type u} (T S : PhyloTree X) : Prop :=
  ∃ (Y Z : Type u) (_ : Nonempty Z) (φ : Y ⊕ Z ≃ X) (R : PhyloTree Y) (P : PhyloTree (Option Z)) (a b a' b' : R.V)
    (hab : R.graph.Adj a b) (hab' : R.graph.Adj a' b'),
    T.Same ((graft R P hab).renameLeaves φ) ∧ S.Same ((graft R P hab').renameLeaves φ)

theorem Same.refl {X : Type u} (T : PhyloTree X) : T.Same T := ⟨RelIso.refl _, fun _ => rfl⟩

theorem Same.trans {X : Type u} {T S U : PhyloTree X} (h : T.Same S) (h' : S.Same U) : T.Same U := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, fun x => by rw [RelIso.trans_apply, hφ, hψ]⟩

theorem IsRegraft.symm {X : Type u} {T S : PhyloTree X} (h : T.IsRegraft S) : S.IsRegraft T := by
  obtain ⟨Y, Z, hZ, φ, R, P, a, b, a', b', hab, hab', h1, h2⟩ := h
  exact ⟨Y, Z, hZ, φ, R, P, a', b', a, b, hab', hab, h2, h1⟩

/-- Hanging the subtree back onto the same edge gives the same tree. -/
theorem graft_same {X Y Z : Type u} [Nonempty Z] (φ : Y ⊕ Z ≃ X) {R : PhyloTree Y} {P : PhyloTree (Option Z)}
    {a b a' b' : R.V} (hab : R.graph.Adj a b) (hab' : R.graph.Adj a' b') (h : s(a, b) = s(a', b')) :
    ((graft R P hab).renameLeaves φ).Same ((graft R P hab').renameLeaves φ) := by
  refine ⟨⟨Equiv.refl _, ?_⟩, fun _ => rfl⟩
  have h2 : ∀ u, (u = a' ∨ u = b') ↔ (u = a ∨ u = b) := fun u => by
    rw [← Sym2.mem_iff, ← Sym2.mem_iff, h]
  rintro (u | u) (v | v)
  · change (_ ∧ s(u, v) ≠ s(a', b')) ↔ (_ ∧ s(u, v) ≠ s(a, b)); rw [h]
  · exact and_congr_right fun _ => h2 u
  · exact and_congr_right fun _ => h2 v
  · exact Iff.rfl

/-- A tree with an edge has at least two leaves. -/
theorem two_le_card_of_adj {Y : Type u} [Fintype Y] {R : PhyloTree Y} {a b : R.V} (hab : R.graph.Adj a b) :
    2 ≤ Fintype.card Y := by
  classical
  have := Fintype.ofFinite R.V
  have : Nontrivial R.V := ⟨a, b, hab.ne⟩
  have hl : ∀ v, R.graph.degree v = 1 → ∃ y, R.leaf y = v := fun v hv =>
    (R.mem_range_leaf_iff v).2 (by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, R.graph.card_neighborSet_eq_degree, hv])
  obtain ⟨v, w, hvw, hv, hw⟩ := R.isTree.exists_ne_and_degree_eq_one
  obtain ⟨y, rfl⟩ := hl v hv
  obtain ⟨z, rfl⟩ := hl w hw
  exact Fintype.one_lt_card_iff.2 ⟨y, z, fun e => hvw (congrArg _ e)⟩

/-! ### Counting -/

/-- A weighted sum over partial characters is a sum over the characters that have a positive weight. -/
theorem sum_eq_sum_of_weights {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] {e : C → X → Option Bool}
    (he : Function.Injective e) (m : X → ℕ) (h1 : ∀ c, ∏ j, wt (m j) (e c j) = 1)
    (h0 : ∀ f, (∀ c, e c ≠ f) → ∃ j, wt (m j) (f j) = 0) (H : (X → Option Bool) → ℤ[X]) :
    ∑ f, (∏ j, wt (m j) (f j)) * H f = ∑ c, H (e c) := by
  classical
  have : ∑ c, H (e c) = ∑ f ∈ univ.image e, (∏ j, wt (m j) (f j)) * H f := by
    rw [sum_image he.injOn]
    exact sum_congr rfl fun c _ => by rw [h1, one_mul]
  rw [this]
  refine (sum_subset (subset_univ _) fun f _ hf => ?_).symm
  obtain ⟨j, hj⟩ := h0 f fun c hc => hf (mem_image.2 ⟨c, mem_univ _, hc⟩)
  rw [prod_eq_zero (mem_univ j) hj, zero_mul]

theorem wt_one_some (b : Bool) : wt 1 (some b) = 1 := by simp
theorem wt_one_none : wt 1 none = 0 := by simp [ys_succ]

variable {Y Z : Type u} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] [Nonempty Z]

/-- **The difference of the two scores**, counted by the first one. `L` are the sizes of the subtrees along the path from
the old place to the new one. -/
theorem sum_graft {R : PhyloTree Y} {P : PhyloTree (Option Z)} {a b a' b' : R.V} (hab : R.graph.Adj a b)
    (hab' : R.graph.Adj a' b') : ∃ L : List ℕ, (∀ d ∈ L, 1 ≤ d) ∧ L.sum = Fintype.card Y ∧
      (3 ≤ L.length ∨ s(a, b) = s(a', b')) ∧
      ∑ f : Character (Y ⊕ Z), (Polynomial.X : ℤ[X]) ^ (graft R P hab).score f *
        ((((graft R P hab').score f : ℕ) : ℤ[X]) - (((graft R P hab).score f : ℕ) : ℤ[X])) =
      xs (Fintype.card Z) * Phi L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (two_le_card_of_adj hab)
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_parts n R hn (fun _ => 1) (fun _ => le_rfl) hab hab'
  refine ⟨L, h1, by simpa using h2, h3, ?_⟩
  -- the sum over the characters on the rest
  let K (s : Option Bool) : ℤ[X] := ∑ f : Character Y, Polynomial.X ^ R.edgeScore a b (fun y => some (f y)) s *
    (((R.edgeScore a' b' (fun y => some (f y)) s : ℕ) : ℤ[X]) - ((R.edgeScore a b (fun y => some (f y)) s : ℕ) : ℤ[X]))
  have hK0 : K none = 0 := sum_eq_zero fun f _ => by rw [edgeScore_none, edgeScore_none, sub_self, mul_zero]
  have hK1 : ∀ c, K (some c) = phi1 c L none (some c) := fun c => by
    rw [← h4 c]
    refine (sum_eq_sum_of_weights (e := fun (f : Character Y) y => some (f y)) (fun f g h =>
      funext fun y => Option.some.inj (congrFun h y)) (fun _ => 1) (fun f => ?_) (fun f hf => ?_) fun f =>
      Polynomial.X ^ R.edgeScore a b f (some c) * (((R.edgeScore a' b' f (some c) : ℕ) : ℤ[X]) -
        ((R.edgeScore a b f (some c) : ℕ) : ℤ[X]))).symm
    · exact prod_eq_one fun j _ => wt_one_some _
    · by_contra hcon
      push Not at hcon
      have : ∀ y, ∃ c, f y = some c := fun y => Option.ne_none_iff_exists'.1 fun h => hcon y (by rw [h, wt_one_none])
      choose g hg using this
      exact hf g (funext fun y => (hg y).symm)
  -- the sum over the characters on the subtree
  have hZ : 1 ≤ Fintype.card Z := Fintype.card_pos
  let m : Option Z → ℕ := fun o => o.elim 0 fun _ => 1
  have hm : ∑ o, m o = Fintype.card Z := by simp [m, Fintype.sum_option]
  have h5 := sum_message (Fintype.card Z - 1) P (by rw [Fintype.card_option]; omega) none m rfl K
  have h6 := sum_eq_sum_of_weights (e := fun f : Character Z => rootFree f) (fun f g h => funext fun z =>
      Option.some.inj (congrFun h (some z))) m (fun f => by
        rw [Fintype.prod_option]
        simp only [m, rootFree, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some]
        simp) (fun f hf => by
        by_contra hcon
        push Not at hcon
        have h7 : f none = none := by
          by_contra h
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
          exact hcon none (by rw [hc]; simp [m])
        have : ∀ z, ∃ c, f (some z) = some c := fun z => Option.ne_none_iff_exists'.1 fun h =>
          hcon (some z) (by rw [h]; exact wt_one_none)
        choose g hg using this
        refine hf g (funext fun o => ?_)
        rcases o with _ | z
        · exact h7.symm
        · exact (hg z).symm) fun f => Polynomial.X ^ P.partialScore (Function.update f none none) * K (P.message f none)
  have hu : ∀ f : Character Z, Function.update (rootFree f) none none = rootFree f := fun f => by
    rw [show (none : Option Bool) = rootFree f none from rfl, Function.update_eq_self]
  rw [h6, hm] at h5
  simp only [hu] at h5
  rw [← sum_phi1 L, mul_sum, ← (Equiv.sumArrowEquivProdArrow Y Z Bool).symm.sum_comp, Fintype.sum_prod_type_right]
  have h7 : ∀ fZ : Character Z, ∑ fY : Character Y, (Polynomial.X : ℤ[X]) ^ (graft R P hab).score
      ((Equiv.sumArrowEquivProdArrow Y Z Bool).symm (fY, fZ)) * ((((graft R P hab').score
      ((Equiv.sumArrowEquivProdArrow Y Z Bool).symm (fY, fZ)) : ℕ) : ℤ[X]) - (((graft R P hab).score
      ((Equiv.sumArrowEquivProdArrow Y Z Bool).symm (fY, fZ)) : ℕ) : ℤ[X])) =
      Polynomial.X ^ P.partialScore (rootFree fZ) * K (P.message (rootFree fZ) none) := fun fZ => by
    simp only [K, mul_sum]
    refine sum_congr rfl fun fY _ => ?_
    rw [score_graft, score_graft]
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    rw [pow_add]; push_cast; ring
  rw [sum_congr rfl fun fZ _ => h7 fZ, h5, Fintype.sum_option, hK0, mul_zero, zero_add]
  exact sum_congr rfl fun c _ => by rw [hK1, wt_some]

/-! ### The theorem -/

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
/-- The theorem for two trees that are given by the construction. In particular, different edges give different trees. -/
theorem totalScore_lt_of_graft {X : Type u} [Fintype X] {T S : PhyloTree X} (φ : Y ⊕ Z ≃ X) {R : PhyloTree Y}
    {P : PhyloTree (Option Z)} {a b a' b' : R.V} (hab : R.graph.Adj a b) (hab' : R.graph.Adj a' b')
    (hT : T.Same ((graft R P hab).renameLeaves φ)) (hS : S.Same ((graft R P hab').renameLeaves φ))
    (hne : s(a, b) ≠ s(a', b')) {k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) :
    T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  classical
  have := Fintype.ofInjective (fun y => φ (.inl y)) (φ.injective.comp Sum.inl_injective)
  have := Fintype.ofInjective (fun z => φ (.inr z)) (φ.injective.comp Sum.inr_injective)
  have hcard : Fintype.card Y + Fintype.card Z = Fintype.card X := by
    rw [← Fintype.card_sum, Fintype.card_congr φ]
  obtain ⟨L, h1, h2, h3, h4⟩ := sum_graft (P := P) hab hab'
  have h5 : ∑ f : Character X, (Polynomial.X : ℤ[X]) ^ T.score f * (((S.score f : ℕ) : ℤ[X]) - ((T.score f : ℕ) : ℤ[X])) =
      xs (Fintype.card Z) * Phi L := by
    rw [← h4, ← (Equiv.arrowCongr φ (Equiv.refl Bool)).symm.sum_comp]
    refine sum_congr rfl fun f _ => ?_
    rw [hT.score_eq, hS.score_eq, score_renameLeaves, score_renameLeaves]
    rfl
  have h6 := coeff_pos h1 (h3.resolve_right hne) (Fintype.card_pos (α := Z)) hk
    (by rw [h2]; omega : 3 * k + 3 ≤ Fintype.card Z + L.sum)
  have h7 : ∀ a p q : ℕ, ((Polynomial.X : ℤ[X]) ^ a * (((p : ℕ) : ℤ[X]) - ((q : ℕ) : ℤ[X]))).coeff k =
      if a = k then (p : ℤ) - q else 0 := fun a p q => by
    rw [show (Polynomial.X : ℤ[X]) ^ a * (((p : ℕ) : ℤ[X]) - ((q : ℕ) : ℤ[X])) = C ((p : ℤ) - q) * Polynomial.X ^ a by
      simp [mul_comm], coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [← h5, finsetSum_coeff, sum_congr rfl fun f _ => h7 _ _ _, ← sum_filter, sum_sub_distrib, sub_pos] at h6
  have h8 : T.alignment k = univ.filter fun f => T.score f = k := by ext f; simp [mem_alignment]
  rw [totalScore, totalScore, h8]
  exact_mod_cast h6

/-- **Moving one subtree makes the score larger.** Let `k ≥ 1`, and let `T` have `n ≥ 3 k + 3` leaves. Every tree `S` that
arises from `T` by moving one subtree and differs from `T` has a larger total score on `A_k(T)` than `T`. -/
theorem IsRegraft.totalScore_lt {X : Type u} [Fintype X] {T S : PhyloTree X} (h : T.IsRegraft S) (hne : ¬ T.Same S)
    {k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) :
    T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  obtain ⟨Y, Z, hZ, φ, R, P, a, b, a', b', hab, hab', hT, hS⟩ := h
  exact totalScore_lt_of_graft φ hab hab' hT hS (fun e => hne ((hT.trans (graft_same φ hab hab' e)).trans hS.symm)) hk hn

/-! ### What is missing for the conjecture -/

/-- **From one better tree to the best one.** Suppose that every tree `S` different from `T` can be improved: moving one
subtree of `S` gives a tree with a smaller total score on `A`. Then `T` is the unique maximum parsimony tree for `A`.
The proof uses only this hypothesis, not `IsRegraft.totalScore_lt`. -/
theorem isUniqueMPTree_of_exists_better {X : Type u} [Fintype X] {T : PhyloTree X} {A : Finset (Character X)}
    (h : ∀ S : PhyloTree X, ¬ T.Same S → ∃ S' : PhyloTree X, S.IsRegraft S' ∧ S'.totalScore A < S.totalScore A) :
    T.IsUniqueMPTree A := by
  have key : ∀ (m : ℕ) (S : PhyloTree X), S.totalScore A = m → ¬ T.Same S → T.totalScore A < m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hS hne
      obtain ⟨S', -, hlt⟩ := h S hne
      rw [hS] at hlt
      by_cases hs : T.Same S'
      · rwa [show T.totalScore A = S'.totalScore A from sum_congr rfl fun f _ => hs.score_eq f]
      · exact (ih _ hlt S' rfl hs).trans hlt
  exact fun S hne => key _ S rfl hne

end PhyloTree

/-- The hypothesis of `PhyloTree.isUniqueMPTree_of_exists_better` in the range of the conjecture implies the conjecture. The
hypothesis is not proved here. -/
theorem conjecture_of_exists_better
    (h : ∀ k : ℕ, 1 ≤ k → ∀ (X : Type) [Fintype X] (T : PhyloTree X), 3 * k + 3 ≤ Fintype.card X →
      ∀ S : PhyloTree X, ¬ T.Same S → ∃ S' : PhyloTree X, S.IsRegraft S' ∧
        S'.totalScore (T.alignment k) < S.totalScore (T.alignment k)) : Conjecture := by
  intro k hk X _ T hn
  refine PhyloTree.isUniqueMPTree_of_exists_better (h k hk X T ?_)
  have : (3 * k + 3 : ℚ) ≤ Fintype.card X := by linarith
  exact_mod_cast this

end Parsimony
