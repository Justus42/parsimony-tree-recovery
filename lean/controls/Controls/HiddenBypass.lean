module

public import Lean

/-! Negative control for the module system: like `KernelBypass`, but the ill-typed proof belongs to a
private theorem and is not exported. The kernel replay must reject it. -/

open Lean in
set_option debug.skipKernelTC true in
run_cmd
  let decl : Declaration := .thmDecl {
    name := mkPrivateName (← getEnv) `hidden
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro }
  Elab.Command.liftCoreM (addDecl decl)

public theorem Controls.byHiddenBypass : 1 = 2 := hidden.elim
