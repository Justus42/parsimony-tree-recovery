module

public import Controls.CycleUse

/-! Negative control for the module system: a proof in a circle. This file does not see the axiom
`Controls.cycle` behind the private import, so it can declare a theorem of the same name and prove it
from the axiom. Where all three files are loaded together, the theorem replaces the axiom, and a search
for axioms that starts from there finds none. Both the audit and the kernel replay must reject it. -/

public theorem Controls.cycle : False := Controls.throughAxiom
