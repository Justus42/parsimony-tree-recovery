module

public import Parsimony.CherryStep

/-!
# The step on two trees with four leaves

The definitions behind `StepForEveryCherry` are met by concrete trees: `quartetA` has the cherry `0`, `1`, both quartet trees have
a tree without these two leaves, and the inequality holds.
-/

@[expose] public section

namespace Parsimony.Examples

open PhyloTree

theorem quartet_cherryStep : ∃ T' S', quartetA.IsCherry 0 1 (4 : Fin 6) ∧ ¬ quartetA.Same quartetB ∧
    quartetA.IsWithout 0 1 T' ∧ quartetB.IsWithout 0 1 S' ∧ quartetA.CherryStep quartetB T' S' := by
  obtain ⟨T', hT⟩ := quartetA.exists_isWithout (by simp) (i := 0) (j := 1) (by decide)
  obtain ⟨S', hS⟩ := quartetB.exists_isWithout (by simp) (i := 0) (j := 1) (by decide)
  exact ⟨T', S', quartetA_isCherry, quartetA_not_same_quartetB, hT, hS,
    cherryStep_of_card_le_five (by simp) (by simp) (card_without (by decide)) quartetA_not_same_quartetB⟩

end Parsimony.Examples
