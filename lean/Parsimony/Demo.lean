module

public import Parsimony.Model

/-! Deliberately wrong, for one test run only. -/

@[expose] public section

axiom Parsimony.assumed : 1 = 2

theorem Parsimony.wrong : 1 = 2 := Parsimony.assumed
