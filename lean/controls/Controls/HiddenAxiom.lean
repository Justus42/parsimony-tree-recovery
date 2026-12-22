module

/-! Negative control for the module system: the axiom is private, so a file that imports this one does
not see it. Must be rejected. -/

axiom secret : False

public theorem Controls.byHiddenAxiom : 1 = 2 := secret.elim
