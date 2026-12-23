import Lean
import Parsimony.CherryStepExample
import Parsimony.SmallBlocksExample

/-!
Reviewer's file for pull request 151. Not part of the build; run from `lean/` with
`lake env lean ../pruefungen/pr-151.lean`.

1. `isWithout_iff_min`, `isWithout_iff_splits`: `IsWithout` in other words. The second one is the usual definition of the
   tree that `T` induces on the other leaves: its splits are the splits of `T`, restricted to these leaves.
2. `cherryStep_iff`: J* for one cherry without polynomials, as sums over characters.
3. `main_written_out`: Theorem 1 with J* and the conjecture written out; only `PhyloTree`, `Same`, `score`, `IsCherry` are left.
4. The weaker hypothesis follows from J*; the part "a suitable cherry exists" is a theorem, not an assumption.
5. Statements and axioms (own walk through the proof terms).
-/

open Parsimony Parsimony.PhyloTree Finset

namespace Pr151

universe w

/-! ### 1. The tree without `i` and `j` -/

/-- The leaves other than `i` and `j`. -/
abbrev Rest {X : Type w} (i j : X) : Type w := {z : X // z ≠ i ∧ z ≠ j}

/-- The score on `T'` is the smallest score on `T` over all choices of states for `i` and `j`. -/
theorem isWithout_iff_min {X : Type w} {T : PhyloTree X} {i j : X} {T' : PhyloTree (Rest i j)} : T.IsWithout i j T' ↔
    ∀ f : Character (Rest i j), (∃ g : Character X, (∀ z : Rest i j, g z.1 = f z) ∧ T.score g = T'.score f) ∧
      ∀ g : Character X, (∀ z : Rest i j, g z.1 = f z) → T'.score f ≤ T.score g := by
  have key : ∀ (f : Character (Rest i j)) (g : Character X), (∀ z : Rest i j, g z.1 = f z) →
      T.partialScore (free fun z => some (f z)) ≤ T.score g := fun f g h =>
    T.partialScore_le_score fun x b hb => by
      by_cases hx : x ≠ i ∧ x ≠ j
      · rw [free_val (P := fun z => z ≠ i ∧ z ≠ j) (fun z => some (f z)) ⟨x, hx⟩] at hb
        exact (h ⟨x, hx⟩).trans (Option.some.inj hb)
      · rw [free_of_not (P := fun z => z ≠ i ∧ z ≠ j) _ hx] at hb
        simp at hb
  have ex : ∀ f : Character (Rest i j), ∃ g : Character X, (∀ z : Rest i j, g z.1 = f z) ∧
      T.score g = T.partialScore (free fun z => some (f z)) := fun f => by
    obtain ⟨g, hg, h⟩ := T.exists_score_eq_partialScore (free fun z => some (f z))
    exact ⟨g, fun z => hg z.1 _ (free_val _ z), h⟩
  constructor
  · intro h f
    rw [h f]
    exact ⟨ex f, key f⟩
  · intro h f
    obtain ⟨⟨g, hg, h1⟩, h2⟩ := h f
    obtain ⟨g', hg', h3⟩ := ex f
    exact le_antisymm (h3 ▸ h2 g' hg') (h1 ▸ key f g hg)

/-- `T'` is the tree induced by `T` on the other leaves, said with splits (characters of score at most 1). -/
theorem isWithout_iff_splits {X : Type w} [Fintype X] (hX : 4 ≤ Fintype.card X) {T : PhyloTree X} {i j : X} (hij : i ≠ j)
    {T' : PhyloTree (Rest i j)} : T.IsWithout i j T' ↔
      ∀ f : Character (Rest i j), T'.score f ≤ 1 ↔ ∃ g : Character X, T.score g ≤ 1 ∧ ∀ z : Rest i j, g z.1 = f z := by
  classical
  have fwd : ∀ {T' : PhyloTree (Rest i j)}, T.IsWithout i j T' → ∀ f : Character (Rest i j),
      T'.score f ≤ 1 ↔ ∃ g : Character X, T.score g ≤ 1 ∧ ∀ z : Rest i j, g z.1 = f z := fun h f => by
    obtain ⟨⟨g, hg, h1⟩, h2⟩ := isWithout_iff_min.1 h f
    exact ⟨fun hf => ⟨g, h1 ▸ hf, hg⟩, fun ⟨g', h3, h4⟩ => (h2 g' h4).trans h3⟩
  refine ⟨fwd, fun h f => ?_⟩
  obtain ⟨T₁, h₁⟩ := T.exists_isWithout hX hij
  have hc : Fintype.card (Rest i j) + 2 = Fintype.card X := by convert card_without hij
  have hs : T'.Same T₁ := same_of_score_one (Fintype.card (Rest i j) - 2) _ _ (by omega) fun f hf =>
    (fwd h₁ f).2 ((h f).1 hf.le)
  rw [hs.score_eq, h₁ f]

/-! ### 2. J* without polynomials -/

open Classical in
/-- `D_m(T, S)`: how much longer `S` is than `T` on all characters with score exactly `m` on `T`. -/
noncomputable def D {X : Type w} [Fintype X] (T S : PhyloTree X) (m : ℕ) : ℤ :=
  ∑ f : Character X with T.score f = m, ((S.score f : ℤ) - (T.score f : ℤ))

/-- `D_{m-1}`, and 0 for `m = 0`. -/
noncomputable def Dpred {X : Type w} [Fintype X] (T S : PhyloTree X) : ℕ → ℤ
  | 0 => 0
  | m + 1 => D T S m

theorem coeff_lead' {X : Type w} [Fintype X] (T S : PhyloTree X) (m : ℕ) : (T.lead S).coeff m = D T S m := by
  classical
  rw [coeff_lead, D, sum_sub_distrib, totalScore, totalScore, alignment, Nat.cast_sum, Nat.cast_sum]

theorem coeff_pow (a i : ℕ) : (((1 + 2 * Polynomial.X) ^ a : Polynomial ℤ)).coeff i = 2 ^ i * (a.choose i : ℤ) := by
  have : ((1 + 2 * Polynomial.X) ^ a : Polynomial ℤ) = ((1 + Polynomial.X) ^ a).comp (Polynomial.C 2 * Polynomial.X) := by simp
  rw [this, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow, mul_comm]

theorem cherryStep_iff {X Y : Type w} [Fintype X] [Fintype Y] (T S : PhyloTree X) (T' S' : PhyloTree Y) :
    T.CherryStep S T' S' ↔ ∀ k a : ℕ, 1 ≤ k → 3 * k + 3 ≤ Fintype.card X + 2 * a →
      0 ≤ ∑ im ∈ antidiagonal k, 2 ^ im.1 * (a.choose im.1 : ℤ) * (D T S im.2 - (D T' S' im.2 + 2 * Dpred T' S' im.2)) := by
  have h : ∀ m, (T.lead S - (1 + 2 * Polynomial.X) * T'.lead S').coeff m = D T S m - (D T' S' m + 2 * Dpred T' S' m) := by
    intro m
    rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add, coeff_lead', coeff_lead']
    cases m with
    | zero => simp [Dpred, mul_assoc]
    | succ m => rw [coeff_two_X_mul, coeff_lead', Dpred]
  simp only [CherryStep, Polynomial.coeff_mul, coeff_pow, h]

/-! ### 3. Theorem 1 written out -/

open Classical in
/-- **If J\* holds, the conjecture holds.** `H` is J*, word for word as in `jede-kirsche/BERICHT.md`, section 1. It is open. -/
theorem main_written_out
    (H : ∀ (X : Type) [Fintype X] (T S : PhyloTree X), ¬ T.Same S → ∀ i j p, T.IsCherry i j p →
      ∀ T' S' : PhyloTree (Rest i j),
        (∀ f, T'.score f ≤ 1 ↔ ∃ g : Character X, T.score g ≤ 1 ∧ ∀ z : Rest i j, g z.1 = f z) →
        (∀ f, S'.score f ≤ 1 ↔ ∃ g : Character X, S.score g ≤ 1 ∧ ∀ z : Rest i j, g z.1 = f z) →
        ∀ k a : ℕ, 1 ≤ k → 3 * k + 3 ≤ Fintype.card X + 2 * a →
          0 ≤ ∑ im ∈ antidiagonal k, 2 ^ im.1 * (a.choose im.1 : ℤ) * (D T S im.2 - (D T' S' im.2 + 2 * Dpred T' S' im.2)))
    (X : Type) [Fintype X] (T S : PhyloTree X) (hne : ¬ T.Same S) (k : ℕ) (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) :
    ∑ f : Character X with T.score f = k, T.score f < ∑ f : Character X with T.score f = k, S.score f := by
  have hS : StepForSomeCherry.{0} := by
    intro X _ T S hX hne h6
    obtain ⟨i, j, p, T', S', h1, h2, h3, h5, h7⟩ := exists_suitable_cherry hX hne h6
    refine ⟨i, j, p, T', S', h1, h2, h3, h5, h7, (cherryStep_iff T S T' S').2 ?_⟩
    convert H X T S hne i j p h1 T' S' ((isWithout_iff_splits (by omega) h1.ne).1 h2) ((isWithout_iff_splits (by omega) h1.ne).1 h3)
  have := conjecture_of_stepForSomeCherry hS k hk X T ((le_div_three_iff _ _).2 hn) S hne
  simpa [totalScore, alignment] using this

/-- The conclusion is the definition from `Model.lean`, which this pull request does not change. -/
example : Conjecture ↔ ∀ k : ℕ, 1 ≤ k → ∀ (X : Type) [Fintype X] (T : PhyloTree X), (k : ℚ) ≤ ((Fintype.card X : ℚ) - 3) / 3 →
    ∀ S : PhyloTree X, ¬ T.Same S → T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := Iff.rfl

/-! ### 4. The two hypotheses -/

example : StepForEveryCherry.{w} → StepForSomeCherry.{w} := stepForSomeCherry_of_every

open Classical in
/-- The weaker hypothesis for one pair of trees. -/
def SomeFor {X : Type w} [Fintype X] (T S : PhyloTree X) : Prop :=
  ∃ i j p T' S', T.IsCherry i j p ∧ T.IsWithout i j T' ∧ S.IsWithout i j S' ∧ ¬ T'.Same S' ∧ ¬ T'.FourPairs S' ∧ T.CherryStep S T' S'

open Classical in
/-- J* for one pair of trees. -/
def EveryFor {X : Type w} [Fintype X] (T S : PhyloTree X) : Prop :=
  ∀ i j p, T.IsCherry i j p → ∀ T' S', T.IsWithout i j T' → S.IsWithout i j S' → T.CherryStep S T' S'

example : StepForSomeCherry.{w} ↔ ∀ (X : Type w) [Fintype X] (T S : PhyloTree X), 7 ≤ Fintype.card X → ¬ T.Same S →
    ¬ T.ComposedOf S 6 → SomeFor T S := Iff.rfl
example : StepForEveryCherry.{w} ↔ ∀ (X : Type w) [Fintype X] (T S : PhyloTree X), ¬ T.Same S → EveryFor T S := Iff.rfl

/-- Pair by pair, too, J* gives the weaker hypothesis. -/
theorem someFor_of_everyFor {X : Type w} [Fintype X] {T S : PhyloTree X} (hX : 7 ≤ Fintype.card X) (hne : ¬ T.Same S)
    (h6 : ¬ T.ComposedOf S 6) (H : EveryFor T S) : SomeFor T S := by
  obtain ⟨i, j, p, T', S', h1, h2, h3, h4, h5⟩ := exists_suitable_cherry hX hne h6
  exact ⟨i, j, p, T', S', h1, h2, h3, h4, h5, H i j p h1 T' S' h2 h3⟩

/-- J* is true for a whole class of pairs of different trees, so it does not contradict itself there. -/
theorem everyFor_of_card_le_five {X : Type w} [Fintype X] {T S : PhyloTree X} (h4 : 4 ≤ Fintype.card X) (h5 : Fintype.card X ≤ 5)
    (hne : ¬ T.Same S) : EveryFor T S := by
  classical
  intro i j p hc T' S' _ _
  convert cherryStep_of_card_le_five h4 h5 (card_without hc.ne) hne

example : ¬ Examples.quartetA.Same Examples.quartetB ∧ EveryFor Examples.quartetA Examples.quartetB :=
  ⟨Examples.quartetA_not_same_quartetB, everyFor_of_card_le_five (by simp) (by simp) Examples.quartetA_not_same_quartetB⟩

/-- For equal trees J* is trivial, so leaving them out loses nothing. -/
example {X Y : Type w} [Fintype X] [Fintype Y] {T S : PhyloTree X} {T' S' : PhyloTree Y} (h : T.Same S) (h' : T'.Same S') :
    T.CherryStep S T' S' := fun k a _ _ => by rw [h.lead_eq_zero, h'.lead_eq_zero]; simp

end Pr151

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
  for t in [``Parsimony.conjecture_of_stepForEveryCherry, ``Parsimony.conjecture_of_stepForSomeCherry,
      ``Parsimony.stepForSomeCherry_of_every, ``Parsimony.PhyloTree.exists_suitable_cherry,
      ``Parsimony.Examples.quartet_cherryStep, ``Pr151.main_written_out] do
    let st := walk env false (env.find? t).get!.type.getUsedConstants.toList {}
    let pf := walk env true [t] {}
    let ax := pf.toList.filter fun n => (env.find? n).any (· matches .axiomInfo _)
    let missing := pf.toList.filter fun n => n.getString! == "MISSING"
    logInfo m!"{t}\nproject constants below the statement: {st.toList.filter fun n => isOurs env n && !n.isInternalDetail}\nconstants below the proof: {pf.size}, {
      ""}of these in the project: {(pf.toList.filter (isOurs env)).length}, axioms: {ax}, missing: {missing}"
end

#check @Parsimony.conjecture_of_stepForEveryCherry
#check @Parsimony.conjecture_of_stepForSomeCherry
#print Parsimony.StepForEveryCherry
#print Parsimony.StepForSomeCherry
#print axioms Parsimony.conjecture_of_stepForEveryCherry
#print axioms Parsimony.conjecture_of_stepForSomeCherry
#print axioms Parsimony.PhyloTree.exists_suitable_cherry
#print axioms Parsimony.PhyloTree.pStar_of_composedOf_six
#print axioms Parsimony.Examples.quartet_cherryStep
#print axioms Pr151.isWithout_iff_splits
#print axioms Pr151.cherryStep_iff
#print axioms Pr151.main_written_out
