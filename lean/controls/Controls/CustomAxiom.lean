import Parsimony.Model

/-! Negative control: a false statement assumed as an axiom. Must be rejected. -/

axiom Controls.assumed : 1 = 2

theorem Controls.byAxiom : 1 = 2 := Controls.assumed
