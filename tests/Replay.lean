module

public import Lean

@[expose] public section

/-!
Replay the constants of one project module in a fresh environment
containing only its imports. Run after a successful Lake build with

    lake env lean --run tests/Replay.lean Arratia.JointLaw

The public module interface hides proof bodies. Read its three linked
object files together, then replay the full private declarations against
the module's imports. Reject new axioms and verify every theorem signature.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [mod] := args | throw <| IO.userError "Supply exactly one module name"
  unless mod.startsWith "Arratia." do throw <| IO.userError "Expected an Arratia module"
  initSearchPath (← findSysroot)
  let file ← findOLean mod.toName
  let files := #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  for path in files do
    unless ← path.pathExists do
      throw <| IO.userError s!"Missing {path}. Rebuild {mod} before replay."
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError s!"No module data for {mod}"
  unless data.isModule && parts.size == 3 && data.constNames.size == data.constants.size do
    throw <| IO.userError s!"Invalid module data for {mod}"
  let env ← importModules data.imports {} (trustLevel := 0) (level := .private)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array TheoremVal := #[]
  for name in data.constNames, ci in data.constants do
    if name != ci.name || constants.contains name then
      throw <| IO.userError s!"Invalid or duplicate declaration {name}"
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"Unexpected axiom {ci.name}"
    if let .thmInfo thm := ci then
      proofs := proofs.push thm
    constants := constants.insert ci.name ci
  let env' ← env.toKernelEnv.replay constants
  for thm in proofs do
    let some (.thmInfo result) := env'.find? thm.name |
      throw <| IO.userError s!"Missing theorem {thm.name}"
    -- Private imports can expose a generated theorem of the same name.
    -- Kernel.Environment.replay accepts it only with a matching signature.
    unless result.name == thm.name && result.type == thm.type &&
        result.levelParams == thm.levelParams && result.all == thm.all do
      throw <| IO.userError s!"Mismatched theorem {thm.name}"
  IO.println s!"PASS  {mod}  {proofs.size} theorem declarations"
