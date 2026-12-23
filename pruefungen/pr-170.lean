import Lean
import Parsimony.SameRestExample

/-!
Reviewer's file for pull request 170. Not part of the build; run from `lean/` with
`lake env lean ../pruefungen/pr-170.lean`.

1. `cherry_iff`, `sameRest_iff`: the hypotheses in other words. "The same tree without `i` and `j`" is said with restricted
   splits; the trees `T'` and `S'` of the theorem always exist, so they are not an additional assumption.
2. `written_out`, `fischer_written_out`: the theorems without `IsWithout`, `lead`, `IsCherry`, `alignment`, `totalScore`
   and polynomials. Only `PhyloTree` and `score` are left.
3. `needed_k`: `1 ≤ k` cannot be left out. `example_boundary`: the example of the pull request with the written-out hypotheses.
4. Statements and axioms (own walk through the proof terms).
-/

open Parsimony Parsimony.PhyloTree Finset

namespace Pr170

universe w

variable {X : Type w}

/-- The leaves other than `i` and `j`. -/
abbrev Rest (i j : X) : Type w := {z : X // z ≠ i ∧ z ≠ j}

/-! ### 1. The hypotheses -/

/-- A cherry: two different leaves with a common neighbour. That this neighbour is an inner vertex is automatic. -/
theorem cherry_iff (T : PhyloTree X) (i j : X) :
    (∃ p, T.IsCherry i j p) ↔ i ≠ j ∧ ∃ p, T.graph.Adj p (T.leaf i) ∧ T.graph.Adj p (T.leaf j) := by
  constructor
  · rintro ⟨p, h⟩
    exact ⟨h.ne, p, h.left, h.right⟩
  · rintro ⟨hij, p, h1, h2⟩
    refine ⟨p, hij, h1, h2, fun hp => ?_⟩
    have := T.finite
    have h := (T.mem_range_leaf_iff p).1 hp
    exact hij (T.leaf_injective ((Set.ncard_le_one_iff (Set.toFinite _)).1 h h1 h2))

/-- The splits that `T` induces on the leaves other than `i` and `j`, as characters (both sides as two characters, and the
constant ones). -/
def InducedSplit (T : PhyloTree X) (i j : X) (f : Rest i j → Bool) : Prop :=
  ∃ g : X → Bool, T.score g ≤ 1 ∧ ∀ z : Rest i j, g z.1 = f z

theorem without_splits {T : PhyloTree X} {i j : X} {T' : PhyloTree (Rest i j)} (h : T.IsWithout i j T') (f : Rest i j → Bool) :
    T'.score f ≤ 1 ↔ InducedSplit T i j f := by
  rw [h f]
  constructor
  · intro hf
    obtain ⟨g, hg, h1⟩ := T.exists_score_eq_partialScore (free fun z => some (f z))
    exact ⟨g, h1 ▸ hf, fun z => hg z.1 _ (free_val (P := fun z => z ≠ i ∧ z ≠ j) (fun z => some (f z)) z)⟩
  · rintro ⟨g, h1, hg⟩
    refine (T.partialScore_le_score fun x b hb => ?_).trans h1
    by_cases hx : x ≠ i ∧ x ≠ j
    · rw [free_val (P := fun z => z ≠ i ∧ z ≠ j) (fun z => some (f z)) ⟨x, hx⟩] at hb
      exact (hg ⟨x, hx⟩).trans (Option.some.inj hb)
    · rw [free_of_not (P := fun z => z ≠ i ∧ z ≠ j) _ hx] at hb
      simp at hb

/-- **The three hypotheses about `T'` and `S'` say exactly**: `T` and `S` induce the same splits on the other leaves. -/
theorem sameRest_iff [Fintype X] (hX : 4 ≤ Fintype.card X) {T S : PhyloTree X} {i j : X} (hij : i ≠ j) :
    (∃ T' S' : PhyloTree (Rest i j), T.IsWithout i j T' ∧ S.IsWithout i j S' ∧ T'.Same S') ↔
      ∀ f, InducedSplit T i j f ↔ InducedSplit S i j f := by
  classical
  constructor
  · rintro ⟨T', S', h1, h2, h3⟩ f
    rw [← without_splits h1, ← without_splits h2, h3.score_eq]
  · intro h
    obtain ⟨T', h1⟩ := T.exists_isWithout hX hij
    obtain ⟨S', h2⟩ := S.exists_isWithout hX hij
    have hc : Fintype.card (Rest i j) + 2 = Fintype.card X := by convert card_without hij
    exact ⟨T', S', h1, h2, same_of_score_one (Fintype.card (Rest i j) - 2) _ _ (by omega) fun f hf =>
      (without_splits h2 f).2 ((h f).1 ((without_splits h1 f).1 hf.le))⟩

/-- With fewer than four leaves the hypotheses cannot be met, so `4 ≤ n` is no additional assumption. -/
theorem four_le [Fintype X] {T S : PhyloTree X} {i j : X} {p : T.V} (h : T.IsCherry i j p) (hS : ¬ ∃ q, S.IsCherry i j q) :
    4 ≤ Fintype.card X := by
  have := h.three_le_card
  by_contra hc
  exact hS (exists_isCherry_of_card_eq_three (T := S) (by omega) h.ne)

/-- `T` and `S` are different trees; this follows. -/
theorem not_same {T S : PhyloTree X} {i j : X} {p : T.V} (h : T.IsCherry i j p) (hS : ¬ ∃ q, S.IsCherry i j q) : ¬ T.Same S := by
  rintro ⟨φ, hφ⟩
  refine hS ((cherry_iff S i j).2 ⟨h.ne, φ p, ?_, ?_⟩)
  · rw [← hφ]; exact φ.map_adj_iff.2 h.left
  · rw [← hφ]; exact φ.map_adj_iff.2 h.right

/-! ### 2. The theorems written out -/

open Classical in
/-- `D_m(T, S)`: the sum of `l(x, S) - l(x, T)` over all characters `x` with `l(x, T) = m`. -/
noncomputable def D [Fintype X] (T S : PhyloTree X) (m : ℕ) : ℤ :=
  ∑ x : X → Bool with T.score x = m, ((S.score x : ℤ) - (T.score x : ℤ))

theorem coeff_lead' [Fintype X] (T S : PhyloTree X) (m : ℕ) : (T.lead S).coeff m = D T S m := by
  classical
  rw [lead, Polynomial.finsetSum_coeff, D, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : T.score x = m
  · simp [h]
  · simp [h, Ne.symm h]

theorem coeff_pow (a i : ℕ) : (((1 + 2 * Polynomial.X) ^ a : Polynomial ℤ)).coeff i = 2 ^ i * (a.choose i : ℤ) := by
  have : ((1 + 2 * Polynomial.X) ^ a : Polynomial ℤ) = ((1 + Polynomial.X) ^ a).comp (Polynomial.C 2 * Polynomial.X) := by simp
  rw [this, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow, mul_comm]

/-- **`lead_pos_of_same_rest` written out.** The sum is the coefficient of `z ^ k` in `(1 + 2 z) ^ a * Δ(T, S)`. -/
theorem written_out [Fintype X] (T S : PhyloTree X) (i j : X) (hij : i ≠ j)
    (hT : ∃ p, T.graph.Adj p (T.leaf i) ∧ T.graph.Adj p (T.leaf j)) (hS : ¬ ∃ q, S.graph.Adj q (S.leaf i) ∧ S.graph.Adj q (S.leaf j))
    (hR : ∀ f : Rest i j → Bool, InducedSplit T i j f ↔ InducedSplit S i j f)
    (k a : ℕ) (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X + 2 * a) :
    0 < ∑ im ∈ antidiagonal k, 2 ^ im.1 * (a.choose im.1 : ℤ) * D T S im.2 := by
  obtain ⟨p, h⟩ := (cherry_iff T i j).2 ⟨hij, hT⟩
  have hS' : ¬ ∃ q, S.IsCherry i j q := fun hc => hS ((cherry_iff S i j).1 hc).2
  obtain ⟨T', S', h1, h2, h3⟩ := (sameRest_iff (four_le h hS') hij).2 hR
  have := lead_pos_of_same_rest h hS' h1 h2 h3 hk hn
  simpa only [Polynomial.coeff_mul, coeff_pow, coeff_lead'] using this

open Classical in
/-- **`totalScore_lt_of_same_rest` written out**, with Fischer's condition `k ≤ (n - 3) / 3`. -/
theorem fischer_written_out [Fintype X] (T S : PhyloTree X) (i j : X) (hij : i ≠ j)
    (hT : ∃ p, T.graph.Adj p (T.leaf i) ∧ T.graph.Adj p (T.leaf j)) (hS : ¬ ∃ q, S.graph.Adj q (S.leaf i) ∧ S.graph.Adj q (S.leaf j))
    (hR : ∀ f : Rest i j → Bool, InducedSplit T i j f ↔ InducedSplit S i j f)
    (k : ℕ) (hk : 1 ≤ k) (hn : (k : ℚ) ≤ ((Fintype.card X : ℚ) - 3) / 3) :
    ∑ x : X → Bool with T.score x = k, T.score x < ∑ x : X → Bool with T.score x = k, S.score x := by
  obtain ⟨p, h⟩ := (cherry_iff T i j).2 ⟨hij, hT⟩
  have hS' : ¬ ∃ q, S.IsCherry i j q := fun hc => hS ((cherry_iff S i j).1 hc).2
  obtain ⟨T', S', h1, h2, h3⟩ := (sameRest_iff (four_le h hS') hij).2 hR
  have hn' : 3 * k + 3 ≤ Fintype.card X := by
    have : (3 * k + 3 : ℚ) ≤ Fintype.card X := by linarith
    exact_mod_cast this
  have := totalScore_lt_of_same_rest h hS' h1 h2 h3 hk hn'
  simpa [totalScore, alignment] using this

/-! ### 3. The hypotheses are needed or automatic -/

/-- `1 ≤ k` is needed: for `k = 0` both sums are 0. -/
theorem needed_k [Fintype X] (T S : PhyloTree X) : ¬ T.totalScore (T.alignment 0) < S.totalScore (T.alignment 0) := by
  simp [totalScore_alignment_zero]

/-- The example at the boundary, said with the written-out hypotheses. -/
theorem example_boundary (k : ℕ) (hk : 1 ≤ k) : ∃ (X : Type) (_ : Fintype X) (T S : PhyloTree X) (i j : X), i ≠ j ∧
    (∃ p, T.graph.Adj p (T.leaf i) ∧ T.graph.Adj p (T.leaf j)) ∧ (¬ ∃ q, S.graph.Adj q (S.leaf i) ∧ S.graph.Adj q (S.leaf j)) ∧
    (∀ f : Rest i j → Bool, InducedSplit T i j f ↔ InducedSplit S i j f) ∧ Fintype.card X = 3 * k + 3 := by
  obtain ⟨X, i1, T, S, i, j, p, T', S', h0, h1, h2, h3, h4, h5, -⟩ := Examples.exists_same_rest_boundary hk
  exact ⟨X, i1, T, S, i, j, h1.ne, ((cherry_iff T i j).1 ⟨p, h1⟩).2, fun h => h2 ((cherry_iff S i j).2 ⟨h1.ne, h⟩),
    (sameRest_iff (four_le h1 h2) h1.ne).1 ⟨T', S', h3, h4, h5⟩, h0⟩

end Pr170

/-! ### 4. Statements, definitions, axioms -/

section
open Lean

def deps (proofs : Bool) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .thmInfo v => if proofs then v.value.getUsedConstants else #[]
    | .inductInfo v => v.ctors.toArray
    | _ => #[]

partial def reach (env : Environment) (proofs : Bool) (todo : List Name) (seen : NameSet) (missing : Nat) : NameSet × Nat :=
  match todo with
  | [] => (seen, missing)
  | n :: r =>
    if seen.contains n then reach env proofs r seen missing
    else match env.find? n with
      | none => reach env proofs r (seen.insert n) (missing + 1)
      | some c => reach env proofs ((deps proofs c).toList ++ r) (seen.insert n) missing

def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Parsimony
  | none => false

run_meta do
  let env ← getEnv
  for t in [``Parsimony.PhyloTree.lead_pos_of_same_rest, ``Parsimony.PhyloTree.cherryStep_of_same_rest,
      ``Parsimony.PhyloTree.totalScore_lt_of_same_rest, ``Parsimony.Examples.exists_same_rest,
      ``Parsimony.Examples.exists_same_rest_boundary, ``Pr170.written_out, ``Pr170.fischer_written_out] do
    let (st, _) := reach env false (env.find? t).get!.type.getUsedConstants.toList {} 0
    let (pf, missing) := reach env true [t] {} 0
    let ax := pf.toList.filter fun n => (env.find? n).any (· matches .axiomInfo _)
    logInfo m!"{t}\nproject constants below the statement: {st.toList.filter fun n => ours env n && !n.isInternalDetail}\n{
      ""}constants below the proof: {pf.size}, of these in the project: {(pf.toList.filter (ours env)).length}, axioms: {ax}, missing: {missing}"
end

#check @Parsimony.PhyloTree.lead_pos_of_same_rest
#check @Parsimony.PhyloTree.cherryStep_of_same_rest
#check @Parsimony.PhyloTree.totalScore_lt_of_same_rest
#print axioms Parsimony.PhyloTree.lead_pos_of_same_rest
#print axioms Parsimony.PhyloTree.cherryStep_of_same_rest
#print axioms Parsimony.PhyloTree.totalScore_lt_of_same_rest
#print axioms Parsimony.Examples.exists_same_rest
#print axioms Parsimony.Examples.exists_same_rest_boundary
#print axioms Pr170.sameRest_iff
#print axioms Pr170.written_out
#print axioms Pr170.fischer_written_out
#print axioms Pr170.example_boundary
