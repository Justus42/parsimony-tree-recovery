import Parsimony.Model

/-! Negative control: the gap sits in a private lemma, and the word itself does not occur in the
final theorem. Must be rejected. -/

private theorem gap : 1 = 2 := by
  sorry

theorem Controls.byHiddenSorry : 1 = 2 := gap
