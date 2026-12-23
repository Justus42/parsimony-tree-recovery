module

public import Parsimony.ArmTables

/-!
# The forms for three arms at small arms, first part

The kernel evaluates the tests of `ArmCheck.lean` for the arms with at most two blocks of size 1.
-/

@[expose] public section

namespace Parsimony.Series

theorem targets_at_zero : (targets.all fun s => s.okAt armTab starts 0) = true := by decide +kernel

theorem targets_at_one : (targets.all fun s => s.okAt armTab starts 1) = true := by decide +kernel

theorem targets_at_two : (targets.all fun s => s.okAt armTab starts 2) = true := by decide +kernel

end Parsimony.Series
