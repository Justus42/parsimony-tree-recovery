import Parsimony.Model

/-! Negative control: a true statement, but proved by trusting the compiler. Must be rejected. -/

theorem Controls.byNativeDecide : (List.range 100).sum = 4950 := by
  native_decide
