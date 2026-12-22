import Lean

/-!
Axiom audit. Usage:

    lake env lean --run scripts/AxiomAudit.lean Module₁ Module₂ …
    lake env lean --run scripts/AxiomAudit.lean --challenge Module theorem₁ theorem₂ …

**First form.** Looks at *every* declaration of the given modules (private and auto-generated ones too)
and fails if one of them depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.
`sorry` shows up as `sorryAx`; `native_decide` shows up as an axiom about compiled code.

It also fails if the given modules import, directly or not, a module that is neither given nor part
of Lean, Mathlib and Mathlib's own dependencies: nobody would replay that module in the kernel.

**Second form**, for the file with the statements only. The same, except that the listed theorems, and
nothing else in the module, may have the gap `sorryAx`. A gap anywhere else would be a claim that
nobody proves, because only the listed theorems are compared with their proofs.

**Lean's module system** can hide imports, private declarations and proofs from an importing module.
It hides nothing here:

* `importModules` is called at level `private`: it loads the private part of every module and follows
  every import, private ones included.
* Lean's `collectAxioms`, and with it `#print axioms`, believes a record that the audited module wrote
  about itself. So the dependencies are followed here, in the declarations themselves.
* Two modules that do not see each other can declare the same name, one as an axiom and the other as a
  theorem that uses the first one. The merged environment keeps only one of the two. So the
  declarations are taken from the modules and not from the merged environment.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- First name components of modules that are trusted without a check of our own. -/
def trustedRoots : List Name := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq,
  `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]

/-- The constants that occur in a declaration, for an inductive type also its constructors. -/
def uses (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ match info with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]

/-- Everything reachable from the declarations of the audited modules. -/
structure Graph where
  /-- For every constant, the constants whose declarations use it. -/
  users : Std.HashMap Name (Array Name) := {}
  axioms : NameSet := {}
  /-- Constants that are used but not declared anywhere. -/
  missing : NameSet := {}

def buildGraph (env : Environment) (roots : Array ConstantInfo) : Graph := Id.run do
  let mut g : Graph := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while h : todo.size > 0 do
    let info := todo[todo.size - 1]
    todo := todo.pop
    if info matches .axiomInfo _ then g := { g with axioms := g.axioms.insert info.name }
    for c in uses info do
      g := { g with users := g.users.alter c fun us => some ((us.getD #[]).push info.name) }
      unless seen.contains c do
        seen := seen.insert c
        match env.constants.find? c with
        | some i => todo := todo.push i
        | none => g := { g with missing := g.missing.insert c }
  return g

/-- All constants that depend on `target`, with `target` itself. -/
def Graph.dependents (g : Graph) (target : Name) : Std.HashSet Name := Id.run do
  let mut found : Std.HashSet Name := {target}
  let mut todo := #[target]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    for user in g.users.getD c #[] do
      unless found.contains user do
        found := found.insert user
        todo := todo.push user
  return found

/-- `gaps`: the theorems that may depend on `sorryAx`. They must be theorems of the given modules. -/
unsafe def audit (mods gaps : List Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map ({ module := · })) {} (level := .private)
  let mut bad := 0
  for m in env.header.moduleNames do
    unless mods.contains m || trustedRoots.contains m.getRoot do
      bad := bad + 1
      IO.eprintln s!"UNCHECKED IMPORT: {m}"
  let mut declared : Array (Name × Array ConstantInfo) := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | IO.eprintln s!"AxiomAudit: module {mod} not found"; return 2
    declared := declared.push (mod, env.header.moduleData[idx.toNat]!.constants)
  for gap in gaps do
    unless declared.any (·.2.any fun i => i.name == gap && i matches .thmInfo _) do
      bad := bad + 1
      IO.eprintln s!"NOT A THEOREM OF THE GIVEN MODULES: {gap}"
  let g := buildGraph env (declared.flatMap (·.2))
  for c in g.missing do
    bad := bad + 1
    IO.eprintln s!"UNKNOWN CONSTANT: {c}"
  let dependents := g.axioms.toList.map fun a => (a, g.dependents a)
  for (mod, infos) in declared do
    let mut used : NameSet := {}
    for info in infos do
      for (a, names) in dependents do
        if names.contains info.name then
          used := used.insert a
          unless allowedAxioms.contains a || (a == ``sorryAx && gaps.contains info.name) do
            bad := bad + 1
            IO.eprintln s!"FORBIDDEN AXIOM: {info.name} depends on {a}"
    IO.println s!"{mod}: {infos.size} declarations, axioms used: {used.toList}"
  return if bad == 0 then 0 else 1

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "--challenge" :: mod :: gap :: gaps => audit [mod.toName] ((gap :: gaps).map String.toName)
  | "--challenge" :: _ | [] =>
    IO.eprintln "AxiomAudit: no modules or no theorems given"
    return 2
  | mods => audit (mods.map String.toName) []
