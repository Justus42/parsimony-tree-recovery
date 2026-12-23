module

public import Parsimony.ArmTables

/-!
# The forms for three arms at small arms, second part

The kernel evaluates the tests of `ArmCheck.lean` for the arms with three to seven blocks of size 1.
-/

@[expose] public section

namespace Parsimony.Series

theorem targets_at_three : (targets.all fun s => s.okAt armTab starts 3) = true := by decide +kernel

theorem targets_at_four : (targets.all fun s => s.okAt armTab starts 4) = true := by decide +kernel

theorem targets_at_five : (targets.all fun s => s.okAt armTab starts 5) = true := by decide +kernel

theorem targets_at_six : (targets.all fun s => s.okAt armTab starts 6) = true := by decide +kernel

theorem targets_at_seven : (targets.all fun s => s.okAt armTab starts 7) = true := by decide +kernel

end Parsimony.Series
