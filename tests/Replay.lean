import Lean

/-!
Replay the constants of one project module in a fresh environment
containing only its imports. Run after a successful Lake build with

    lake env lean --run tests/Replay.lean Arratia.JointLaw

The module name must be supplied explicitly. Lean's replay machinery
rechecks proof terms and reconstructs inductives. This diagnostic also
rejects new axioms and ensures every theorem was actually added.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [mod] := args | throw <| IO.userError "Supply exactly one module name"
  unless mod.startsWith "Arratia." do throw <| IO.userError "Expected an Arratia module"
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData (← findOLean mod.toName)
  let env ← importModules data.imports {} (trustLevel := 0)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array Name := #[]
  for ci in data.constants do
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"Unexpected axiom {ci.name}"
    if let .thmInfo _ := ci then
      if env.contains ci.name then throw <| IO.userError s!"Duplicate theorem {ci.name}"
      proofs := proofs.push ci.name
    constants := constants.insert ci.name ci
  let env' ← env.replay constants
  for name in proofs do
    unless env'.contains name do throw <| IO.userError s!"Missing theorem {name}"
  IO.println s!"PASS  {mod}  {proofs.size} theorem declarations"
