import Lean
import Parsimony.SmallBlocksExample
import Parsimony.Expand
import Parsimony.Sampling

/-!
Reviewer's file for pull request 82. Not part of the build; run from `lean/` with
`lake env lean ../pruefungen/pr-082.lean`.

1. `commonSubtree_iff_iso`: `CommonSubtree` says that the two parts are isomorphic as graphs, with root and leaf labels.
   `composedOf_iff`: `ComposedOf` says that there is a partition of the leaves into at most `m` such leaf sets.
2. Limits: at most three subtrees force equal trees, single leaves always work.
3. `exists_real`: the weighted form in `PStarFor` speaks about two real trees with `∑ (t y + 1)` leaves.
4. The theorems with all definitions of the project's score layer written out.
5. Statements and axioms (own walk through the proof terms).
-/

open Parsimony Parsimony.PhyloTree Polynomial

namespace Pr082

universe w

/-! ### 1. The definitions in other words -/

/-- The graph that is left on the side of `u` after cutting `u v`. -/
abbrev part {X : Type w} (T : PhyloTree X) (u v : T.V) : SimpleGraph (T.side u v) := T.graph.induce (T.side u v)

theorem commonSubtree_iff_iso {X : Type w} {T S : PhyloTree X} {B : Set X} : T.CommonSubtree S B ↔
    ∃ (u v : T.V) (u' v' : S.V), T.graph.Adj u v ∧ S.graph.Adj u' v' ∧
      (∀ x, T.leaf x ∈ T.side u v ↔ x ∈ B) ∧ (∀ x, S.leaf x ∈ S.side u' v' ↔ x ∈ B) ∧
      ∃ φ : part T u v ≃g part S u' v', (φ ⟨u, self_mem_side⟩).1 = u' ∧
        ∀ x (hx : T.leaf x ∈ T.side u v), (φ ⟨T.leaf x, hx⟩).1 = S.leaf x := by
  classical
  constructor
  · rintro ⟨u, v, u', v', h1, h2, h3, h4, φ, hb, ha, hr, hl⟩
    exact ⟨u, v, u', v', h1, h2, h3, h4, ⟨hb.equiv φ, fun {a b} => (ha a a.2 b b.2).symm⟩, hr,
      fun x hx => hl x ((h3 x).1 hx)⟩
  · rintro ⟨u, v, u', v', h1, h2, h3, h4, φ, hr, hl⟩
    let ψ : T.V → S.V := fun a => if h : a ∈ T.side u v then (φ ⟨a, h⟩).1 else u'
    have hψ : ∀ a (h : a ∈ T.side u v), ψ a = (φ ⟨a, h⟩).1 := fun a h => by simp only [ψ]; rw [dite_eq_left h]
    refine ⟨u, v, u', v', h1, h2, h3, h4, ψ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a h; rw [hψ a h]; exact (φ ⟨a, h⟩).2
    · intro a h b h' e
      rw [hψ a h, hψ b h'] at e
      exact congrArg Subtype.val (φ.injective (Subtype.ext e))
    · intro b h
      obtain ⟨a, ha⟩ := φ.surjective ⟨b, h⟩
      exact ⟨a.1, a.2, by rw [hψ a.1 a.2, ha]⟩
    · intro a h b h'
      rw [hψ a h, hψ b h']
      exact (φ.map_adj_iff (v := ⟨a, h⟩) (w := ⟨b, h'⟩)).symm
    · rw [hψ u self_mem_side, hr]
    · intro x hx; rw [hψ _ ((h3 x).2 hx)]; exact hl x _

/-- A partition of the leaves into at most `m` leaf sets of common rooted subtrees. -/
theorem composedOf_iff {X : Type w} [Fintype X] {T S : PhyloTree X} {m : ℕ} : T.ComposedOf S m ↔
    ∃ P : Set (Set X), Setoid.IsPartition P ∧ P.ncard ≤ m ∧ ∀ B ∈ P, T.CommonSubtree S B := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(Setoid.ker c).classes, Setoid.isPartition_classes _, ?_, ?_⟩
    · have : (Setoid.ker c).classes ⊆ (fun i : Fin m => {y | c y = i}) '' Set.univ := by
        rintro _ ⟨x, rfl⟩; exact ⟨c x, trivial, rfl⟩
      refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
      simp [Set.ncard_univ]
    · rintro _ ⟨x, rfl⟩; exact hc x
  · rintro ⟨P, hP, hm, hB⟩
    choose f hf using fun x => (hP.2 x).exists
    have hfin : P.Finite := Set.toFinite _
    have := hfin.fintype
    have hcard : Fintype.card P ≤ m := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let e := (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb hcard)
    refine ⟨fun x => e ⟨f x, (hf x).1⟩, fun x => ?_⟩
    have : {y | e ⟨f y, (hf y).1⟩ = e ⟨f x, (hf x).1⟩} = f x := by
      ext y
      simp only [Set.mem_ofPred_eq, e.injective.eq_iff, Subtype.mk.injEq]
      exact ⟨fun h => h ▸ (hf y).2, fun h => (hP.2 y).unique (hf y) ⟨(hf x).1, h⟩⟩
    rw [this]; exact hB _ (hf x).1

/-! ### 2. Limits -/

theorem same_of_partialScore {X : Type w} [Fintype X] {T S : PhyloTree X} (hX : 2 ≤ Fintype.card X)
    (h : ∀ σ, T.partialScore σ = S.partialScore σ) : T.Same S := by
  by_contra hne
  obtain ⟨σ, hσ⟩ := exists_partialScore_ne hne hX
  exact hσ (h σ)

/-- At most three common subtrees: the trees are equal. So the definition is not too weak. -/
theorem same_of_composedOf_three {X : Type w} [Fintype X] {T S : PhyloTree X} (hX : 3 ≤ Fintype.card X)
    (h : T.ComposedOf S 3) : T.Same S := by
  classical
  refine same_of_partialScore (by omega) ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  obtain ⟨Y, _, _, T', S', t, h1, ⟨σ, h2⟩, -⟩ := h.exists_small n T S (fun _ => 0) hn hcon
  exact h2 (partialScore_eq_of_card_three h1 T' S' σ)

/-- Single leaves always work. So the definition is not too strong for few leaves. -/
theorem composedOf_card {X : Type w} [Fintype X] [Nontrivial X] (T S : PhyloTree X) : T.ComposedOf S (Fintype.card X) := by
  classical
  refine ⟨Fintype.equivFin X, fun x => ?_⟩
  simpa [(Fintype.equivFin X).injective.eq_iff] using commonSubtree_singleton T S x

theorem quartets_not_composedOf_three : ¬ Examples.quartetA.ComposedOf Examples.quartetB 3 := fun h =>
  Examples.quartetA_not_same_quartetB (same_of_composedOf_three (by simp) h)

/-! ### 3. The weighted form -/

theorem partialScore_of_same {X : Type w} {T S : PhyloTree X} (h : T.Same S) (σ : X → Option Bool) :
    T.partialScore σ = S.partialScore σ := by
  have key : ∀ {T S : PhyloTree X}, T.Same S → S.partialScore σ ≤ T.partialScore σ := by
    rintro T S ⟨φ, hφ⟩
    obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore σ
    have hm : S.Meets σ (g ∘ φ.symm) := fun x b hb => by
      rw [Function.comp, ← hφ, φ.symm_apply_apply]; exact hg x b hb
    refine (partialScore_le hm).trans (hc ▸ ?_)
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_image_le (f := Sym2.map φ) (Set.toFinite _))
    rintro _ ⟨u, v, rfl, huv, hne⟩
    exact ⟨s(φ.symm u, φ.symm v), ⟨_, _, rfl, φ.symm.map_adj_iff.2 huv, hne⟩, by simp⟩
  exact le_antisymm (key h.symm) (key h)

/-- The condition in `PStarFor` is exactly that the two trees are different. -/
theorem exists_ne_iff {X : Type w} [Fintype X] {T S : PhyloTree X} (hX : 2 ≤ Fintype.card X) :
    (∃ σ, T.partialScore σ ≠ S.partialScore σ) ↔ ¬ T.Same S :=
  ⟨fun ⟨σ, h⟩ hs => h (partialScore_of_same hs σ), fun h => exists_partialScore_ne h hX⟩

theorem excess_congr {X : Type w} [Fintype X] [DecidableEq X] {T S T' S' : PhyloTree X} (h : T.Same T') (h' : S.Same S')
    (t : X → ℕ) : T.excess S t = T'.excess S' t := by
  simp only [excess, partialScore_of_same h, partialScore_of_same h']

theorem excess_rename {X Y : Type w} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (φ : Y ≃ X)
    (t : X → ℕ) : (T.renameLeaves φ).excess (S.renameLeaves φ) t = T.excess S (t ∘ φ) := by
  have h : ∀ (T : PhyloTree Y) (σ : X → Option Bool), (T.renameLeaves φ).partialScore σ = T.partialScore (σ ∘ φ) := by
    intro T σ
    have : ∀ g, (T.renameLeaves φ).Meets σ g ↔ T.Meets (σ ∘ φ) g := fun g =>
      ⟨fun h y b hb => by have := h (φ y) b hb; rwa [show (T.renameLeaves φ).leaf (φ y) = T.leaf y from
          congrArg T.leaf (φ.symm_apply_apply y)] at this,
        fun h x b hb => h (φ.symm x) b (by simpa using hb)⟩
    simp only [partialScore, this]; rfl
  unfold excess
  refine Fintype.sum_equiv (φ.symm.arrowCongr (.refl _)) _ _ fun σ => ?_
  have e : (φ.symm.arrowCongr (.refl _)) σ = σ ∘ φ := by ext; simp [Equiv.arrowCongr]
  rw [e, h, h]
  congr 1
  exact (Fintype.prod_equiv φ _ _ fun y => rfl).symm

/-- One step: a leaf with weight `t c + 1` is a cherry whose leaves have the weights `t c` and `0`. -/
theorem exists_step {Y : Type w} [Fintype Y] [DecidableEq Y] (hY : 2 ≤ Fintype.card Y) (T S : PhyloTree Y) (t : Y → ℕ) (c : Y)
    (hc : 1 ≤ t c) : ∃ (T' S' : PhyloTree (Option Y)) (t' : Option Y → ℕ),
      ∑ x, (t' x + 1) = ∑ y, (t y + 1) ∧ ∑ x, t' x < ∑ y, t y ∧ T'.excess S' t' = T.excess S t := by
  classical
  have hy : ∀ z : Option Y, z ≠ none ↔ ∃ w, some w = z := fun z => by cases z <;> simp
  obtain ⟨T', p, hp, hT⟩ := exists_expand hY T (y := none) some (Option.some_injective _) hy c
  obtain ⟨S', q, hq, hS⟩ := exists_expand hY S (y := none) some (Option.some_injective _) hy c
  let φ : Y ≃ {z : Option Y // z ≠ none} := Equiv.ofBijective (fun w => ⟨some w, by simp⟩)
    ⟨fun a b e => Option.some_injective _ (congrArg Subtype.val e), fun z => let ⟨w, hw⟩ := (hy z).1 z.2; ⟨w, Subtype.ext hw⟩⟩
  have hφ : ∀ w, (φ w).1 = some w := fun _ => rfl
  have key : ∀ {T : PhyloTree Y} {T' : PhyloTree (Option Y)} {p : T'.V} (hp : T'.IsCherry (some c) none p),
      (∀ f : Character (Option Y), f (some c) = f none → T'.score f = T.score fun w => f (some w)) →
      (contract hp).Same (T.renameLeaves φ) := by
    intro T T' p hp hT
    by_contra hne
    obtain ⟨f, h1, h2⟩ := exists_score_one_two_le (by rw [← Fintype.card_congr φ]; exact hY) hne
    let g : Character (Option Y) := fun z => if hz : z = none then f ⟨some c, by simp⟩ else f ⟨z, hz⟩
    have e : f = fun z => g z.1 := by funext z; simp only [g]; rw [dite_eq_right z.2]
    have e1 := score_contract hp (f := g) (by simp [g])
    have e2 := hT g (by simp [g])
    rw [← e] at e1
    rw [score_renameLeaves] at h2
    have e3 : (fun w => g (some w)) = f ∘ φ := by
      funext w; simp only [g, reduceCtorEq, dite_false]; exact congrArg f (Subtype.ext (hφ w).symm)
    rw [e3] at e2
    have : T.score (f ∘ φ) = 1 := by omega
    change 2 ≤ T.score (f ∘ φ) at h2
    omega
  let t' : Option Y → ℕ := fun z => z.elim 0 fun y => if y = c then t c - 1 else t y
  have hsum : ∑ y, t y = ∑ y, (if y = c then t c - 1 else t y) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ (fun y => if y = c then t c - 1 else t y) (Finset.mem_univ c)]
    have : ∀ y ∈ Finset.univ.erase c, t y = if y = c then t c - 1 else t y := fun y hy => by simp [Finset.ne_of_mem_erase hy]
    rw [Finset.sum_congr rfl this]
    simp only [ite_true]; omega
  have ht : ∑ x, t' x + 1 = ∑ y, t y := by rw [Fintype.sum_option, hsum]; simp [t']
  refine ⟨T', S', t', ?_, by omega, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option, smul_eq_mul, mul_one]; omega
  · rw [excess_contract hp hq, excess_congr (key hp hT) (key hq hS), excess_rename]
    congr 1
    funext y
    by_cases h : y = c
    · subst h; simp [addSize, hφ, t']; omega
    · simp [addSize, hφ, t', h]

/-- **The weights are not an extra assumption.** For all `T`, `S` and `t` there are two real trees with `∑ (t y + 1)`
leaves whose differences of total scores are the coefficients of `excess T S t`. -/
theorem exists_real : ∀ (N : ℕ) {Y : Type w} [Fintype Y] [DecidableEq Y] (_ : 2 ≤ Fintype.card Y) (T S : PhyloTree Y)
    (t : Y → ℕ), ∑ y, t y = N → ∃ (X : Type w) (_ : Fintype X) (T' S' : PhyloTree X), Fintype.card X = ∑ y, (t y + 1) ∧
      ∀ k, (T.excess S t).coeff k = (S'.totalScore (T'.alignment k) : ℤ) - T'.totalScore (T'.alignment k) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Y _ _ hY T S t hN
    by_cases h0 : ∀ y, t y = 0
    · obtain rfl : t = fun _ => 0 := funext h0
      exact ⟨Y, _, T, S, by simp, coeff_excess_zero T S⟩
    · push Not at h0
      obtain ⟨c, hc⟩ := h0
      obtain ⟨T1, S1, t1, h1, h2, h3⟩ := exists_step hY T S t c (by omega)
      obtain ⟨X, i, T', S', h4, h5⟩ := ih _ (hN ▸ h2) (by rw [Fintype.card_option]; omega) T1 S1 t1 rfl
      exact ⟨X, i, T', S', h4.trans h1, fun k => by rw [← h3]; exact h5 k⟩

/-! ### 4. The theorems written out -/

open Classical in
/-- Theorem on six subtrees, with a partition and sums written out. -/
theorem main_six {X : Type w} [Fintype X] {T S : PhyloTree X} {k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X)
    (hne : ¬ T.Same S) (P : Set (Set X)) (hP : Setoid.IsPartition P) (h6 : P.ncard ≤ 6) (hB : ∀ B ∈ P, T.CommonSubtree S B) :
    ∑ f with T.score f = k, T.score f < ∑ f with T.score f = k, S.score f := by
  simpa [totalScore, alignment] using totalScore_lt_of_composedOf_six hk hn hne (composedOf_iff.2 ⟨P, hP, h6, hB⟩)

/-- P* written out: a weighted sum of the coefficients at `k, k - 1, …`. -/
theorem pStar_iff (p : ℤ[X]) (n : ℕ) : PStar p n ↔ ∀ a k, 1 ≤ k → 3 * k + 3 ≤ n + 2 * a →
    0 < ∑ ij ∈ Finset.antidiagonal k, (2 ^ ij.1 * (a.choose ij.1 : ℤ)) * p.coeff ij.2 := by
  have h : ∀ a i, (((1 + 2 * X) ^ a : ℤ[X])).coeff i = 2 ^ i * (a.choose i : ℤ) := fun a i => by
    have : ((1 + 2 * X) ^ a : ℤ[X]) = ((1 + X) ^ a).comp (C 2 * X) := by simp
    rw [this, comp_C_mul_X_coeff, coeff_one_add_X_pow, mul_comm]
  simp only [PStar, coeff_mul, h]

/-- The hypothesis of Theorem 1, written out with `¬ Same`, gives Fischer's conjecture as defined in `Model.lean`. -/
theorem main_reduction
    (H : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (t : Y → ℕ), 5 ≤ Fintype.card Y → ¬ T.Same S →
      (∀ x y p p', T.IsCherry x y p → ¬ S.IsCherry x y p') → (∀ y, t y + 1 ≤ 3) →
      ∀ a k, 1 ≤ k → 3 * k + 3 ≤ ∑ y, (t y + 1) + 2 * a → 0 < ((1 + 2 * X) ^ a * T.excess S t).coeff k) :
    Conjecture := by
  intro k hk X _ T hkn S hne
  have hn : 3 * k + 3 ≤ Fintype.card X := by
    have h : ((3 * k + 3 : ℕ) : ℚ) ≤ (Fintype.card X : ℕ) := by push_cast; linarith
    exact_mod_cast h
  refine totalScore_lt_of_pStar (fun m hm Y _ _ T S t hY hcc hd ht => ?_) hk hn hne
  exact H Y T S t (by omega) ((exists_ne_iff (by omega)).1 hd) hcc fun y => by have := ht y; omega

/-- Without `¬ Same` the theorem would be false. -/
example {X : Type w} [Fintype X] (T : PhyloTree X) (k : ℕ) : ¬ T.totalScore (T.alignment k) < T.totalScore (T.alignment k) :=
  lt_irrefl _

/-- The hypotheses can be met at the boundary, with six subtrees and `n = 9`, `k = 2`. -/
example : 1 ≤ 2 ∧ 3 * 2 + 3 = Fintype.card (Fin 9) ∧ ¬ Examples.nineA.Same Examples.nineB ∧
    Examples.nineA.ComposedOf Examples.nineB 6 :=
  ⟨by norm_num, by simp, Examples.nineA_not_same_nineB, Examples.nineA_composedOf⟩

end Pr082

/-! ### 5. Statements, definitions, axioms -/

section
open Lean

def usedBy (proofs : Bool) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .thmInfo v => if proofs then v.value.getUsedConstants else #[]
    | .inductInfo v => v.ctors.toArray
    | _ => #[]

partial def walk (env : Environment) (proofs : Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: r =>
    if seen.contains n then walk env proofs r seen
    else match env.find? n with
      | none => walk env proofs r (seen.insert (n ++ `MISSING))
      | some c => walk env proofs ((usedBy proofs c).toList ++ r) (seen.insert n)

def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Parsimony
  | none => false

run_meta do
  let env ← getEnv
  for t in [``Parsimony.PhyloTree.totalScore_lt_of_composedOf_six, ``Parsimony.PhyloTree.totalScore_lt_of_pStar,
      ``Parsimony.Examples.nineA_lt_nineB, ``Pr082.main_six, ``Pr082.main_reduction, ``Pr082.exists_real] do
    let st := walk env false (env.find? t).get!.type.getUsedConstants.toList {}
    let pf := walk env true [t] {}
    let ax := pf.toList.filter fun n => (env.find? n).any (· matches .axiomInfo _)
    let missing := pf.toList.filter fun n => n.getString! == "MISSING"
    logInfo m!"{t}\nproject constants below the statement: {st.toList.filter fun n => isOurs env n && !n.isInternalDetail}\nconstants below the proof: {pf.size}, {
      ""}of these in the project: {(pf.toList.filter (isOurs env)).length}, axioms: {ax}, missing: {missing}, {
      ""}uses check_six: {pf.contains ``Parsimony.PhyloTree.check_six}"
end

#check @Parsimony.PhyloTree.totalScore_lt_of_composedOf_six
#check @Parsimony.PhyloTree.totalScore_lt_of_pStar
#print Parsimony.PhyloTree.PStarFor
#print axioms Parsimony.PhyloTree.totalScore_lt_of_composedOf_six
#print axioms Parsimony.PhyloTree.totalScore_lt_of_pStar
#print axioms Parsimony.Examples.nineA_lt_nineB
#print axioms Pr082.commonSubtree_iff_iso
#print axioms Pr082.composedOf_iff
#print axioms Pr082.same_of_composedOf_three
#print axioms Pr082.exists_real
#print axioms Pr082.main_reduction
