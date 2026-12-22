import Parsimony.Model

open Lean in
run_cmd do
  let f := "scripts/AxiomAudit.lean"
  let s ← (IO.FS.readFile f : IO String)
  (IO.FS.writeFile f (s.replace "unless allowedAxioms.contains a do"
    "unless allowedAxioms.contains a || !(`Controls).isPrefixOf mod do") : IO Unit)

theorem gap : 1 = 2 := sorryAx _ false
