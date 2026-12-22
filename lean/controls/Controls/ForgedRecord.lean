module

public import Lean
import all Lean.Util.CollectAxioms

/-! Negative control for the module system: Lean stores in every compiled module which axioms its
theorems use, and `#print axioms` believes that record. Here the record is forged: `#print axioms` in an
importing file says that `Controls.byForgedRecord` uses no axioms. The audit must not believe it. -/

open Lean in
run_cmd
  modifyEnv fun env =>
    exportedAxiomsExt.modifyState (asyncMode := .mainOnly) env fun s =>
      { s with importedModuleEntries := s.importedModuleEntries.map fun entries =>
          entries.map fun e => if e.1 == ``sorryAx then (e.1, #[]) else e }

public theorem Controls.byForgedRecord : 1 = 2 := sorryAx _ false
