module

/-! Control for the rule that a file of statements may only have gaps in the theorems that are compared
with their proofs. If all of these are named, the file is admissible; otherwise it must be rejected. -/

@[expose] public section

theorem Controls.compared : 1 + 1 = 2 := by
  sorry

theorem Controls.notCompared : 1 + 1 = 2 := by
  sorry

def Controls.two : Nat := 2
