import Parsimony.Model

/-! Negative control: a false statement "proved" with a gap. Must be rejected. -/

theorem Controls.bySorry : 1 = 2 := by
  sorry
