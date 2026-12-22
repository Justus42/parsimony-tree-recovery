import Parsimony.Model

/-! Negative control: an ill-typed "proof" of `False` stored without the kernel looking at it. It
uses no axiom, so the axiom audit cannot see it. The kernel replay must reject it. -/

open Lean in
set_option debug.skipKernelTC true in
run_cmd
  let decl : Declaration := .thmDecl {
    name := `Controls.byKernelBypass
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro }
  Elab.Command.liftCoreM (addDecl decl)
