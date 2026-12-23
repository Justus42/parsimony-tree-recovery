module

public import Parsimony.Examples
public import Parsimony.Regraft
public import Parsimony.SameRest

/-!
# Trees that meet the hypotheses

For every `n ≥ 6` there are two trees with `n` leaves that meet all hypotheses of `totalScore_lt_of_same_rest`
(`exists_same_rest`), so the theorem says something for every `k ≥ 1`, also at the boundary `n = 3 k + 3`
(`exists_same_rest_boundary`). The first tree has the cherry `i`, `j` next to a leaf `c`. In the second one, `j` is still next to
`c`, and `i` is next to another leaf `d`.
-/

@[expose] public section

namespace Parsimony.Examples

open PhyloTree

/-- There are trees with any number `n ≥ 4` of leaves. -/
theorem exists_phyloTree : ∀ n : ℕ, ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : PhyloTree Y), Fintype.card Y = n + 4
  | 0 => ⟨Fin 4, inferInstance, inferInstance, quartetA, by simp⟩
  | n + 1 => by
    obtain ⟨Y, i1, i2, R, h⟩ := exists_phyloTree n
    obtain ⟨c⟩ : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨S, -⟩ := exists_expand_partial (X := Option Y) (by omega) R (y := none) some (Option.some_injective Y)
      (fun z => by cases z <;> simp) c
    exact ⟨Option Y, inferInstance, inferInstance, S, by rw [Fintype.card_option, h]⟩

/-- **All hypotheses can be met**, for every number `n ≥ 6` of leaves. -/
theorem exists_same_rest {n : ℕ} (hn : 6 ≤ n) : ∃ (X : Type) (_ : Fintype X) (T S : PhyloTree X) (i j : X) (p : T.V)
    (T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}), Fintype.card X = n ∧ T.IsCherry i j p ∧ (¬ ∃ q, S.IsCherry i j q) ∧
      T.IsWithout i j T' ∧ S.IsWithout i j S' ∧ T'.Same S' := by
  obtain ⟨Y, _, _, R, hY⟩ := exists_phyloTree (n - 6)
  obtain ⟨c⟩ : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨d, hd⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Y) c
  -- `R` with `j` next to `c`
  obtain ⟨Q, -, -, hQ⟩ := exists_expand_partial (X := Option Y) (by omega) R (y := none) some (Option.some_injective Y)
    (fun z => by cases z <;> simp) c
  have hopt : 2 ≤ Fintype.card (Option Y) := by rw [Fintype.card_option]; omega
  have hsome : ∀ z : Option (Option Y), z ≠ none ↔ ∃ w, some w = z := fun z => by cases z <;> simp
  -- `i` next to `j`, and `i` next to `d`
  obtain ⟨T, p, hT, hTs⟩ := exists_expand_partial (X := Option (Option Y)) hopt Q (y := none) some (Option.some_injective _) hsome none
  obtain ⟨S, q, hS, hSs⟩ := exists_expand_partial (X := Option (Option Y)) hopt Q (y := none) some (Option.some_injective _) hsome (some d)
  let φ : Y ≃ {z : Option (Option Y) // z ≠ none ∧ z ≠ some none} :=
    { toFun := fun y => ⟨some (some y), by simp, by simp⟩
      invFun := fun z => match z with
        | ⟨some (some y), _⟩ => y
        | ⟨none, h⟩ => (h.1 rfl).elim
        | ⟨some none, h⟩ => (h.2 rfl).elim
      left_inv := fun y => rfl
      right_inv := by
        rintro ⟨_ | _ | y, h⟩
        exacts [(h.1 rfl).elim, (h.2 rfl).elim, rfl] }
  have hfree : ∀ f : Character {z : Option (Option Y) // z ≠ none ∧ z ≠ some none},
      (free fun z => some (f z)) none = none ∧ (free fun z => some (f z)) (some none) = none ∧
        ∀ y, (free fun z => some (f z)) (some (some y)) = some (f (φ y)) := fun f =>
    ⟨free_of_not (P := fun z => z ≠ none ∧ z ≠ some none) _ (by simp), free_of_not (P := fun z => z ≠ none ∧ z ≠ some none) _ (by simp),
      fun y => free_val (P := fun z : Option (Option Y) => z ≠ none ∧ z ≠ some none) (fun z => some (f z)) (φ y)⟩
  -- without `i` and `j`, both are `R`
  have key : ∀ (P : PhyloTree (Option (Option Y))) (w : Option Y), (∀ (σ : Option (Option Y) → Option Bool) (τ : Option Y → Option Bool),
      τ w = join (σ (some w)) (σ none) → (∀ v, v ≠ w → τ v = σ (some v)) →
        P.partialScore σ = clash (σ (some w)) (σ none) + Q.partialScore τ) → P.IsWithout none (some none) (R.renameLeaves φ) := by
    intro P w hP f
    obtain ⟨h1, h2, h3⟩ := hfree f
    rw [hP _ (fun v => (free fun z => some (f z)) (some v)) (by rw [h1, join_comm]; rfl) (fun _ _ => rfl), h1, clash_none_right, zero_add,
      hQ _ (fun y => some (f (φ y))) (by rw [h2, h3, join_comm]; rfl) (fun y _ => (h3 y).symm), h2, clash_none_right, zero_add,
      score_renameLeaves, partialScore_some]
  refine ⟨Option (Option Y), inferInstance, T, S, none, some none, p, R.renameLeaves φ, R.renameLeaves φ, ?_, hT.symm, ?_, key T none hTs,
    key S (some d) hSs, Same.refl _⟩
  · rw [Fintype.card_option, Fintype.card_option, hY]; omega
  · rintro ⟨r, hr⟩
    have h1 := hS.two_le_score (c := some none) (d := some (some c)) (by simp) (by simp [hd.symm])
    exact absurd hr.symm.score_pair_le (not_le.2 h1)

/-- **The boundary**: for every `k ≥ 1` there are such trees with exactly `n = 3 k + 3` leaves, and `T` has the smaller score. -/
theorem exists_same_rest_boundary {k : ℕ} (hk : 1 ≤ k) : ∃ (X : Type) (_ : Fintype X) (T S : PhyloTree X) (i j : X) (p : T.V)
    (T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}), Fintype.card X = 3 * k + 3 ∧ T.IsCherry i j p ∧ (¬ ∃ q, S.IsCherry i j q) ∧
      T.IsWithout i j T' ∧ S.IsWithout i j S' ∧ T'.Same S' ∧ T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  obtain ⟨X, i1, T, S, i, j, p, T', S', h0, h1, h2, h3, h4, h5⟩ := exists_same_rest (n := 3 * k + 3) (by omega)
  exact ⟨X, i1, T, S, i, j, p, T', S', h0, h1, h2, h3, h4, h5, totalScore_lt_of_same_rest h1 h2 h3 h4 h5 hk h0.ge⟩

end Parsimony.Examples
