import Arratia
import Lean.Util.CollectAxioms

/-!
Check that the probability statement actually depends on the two proved
windows and the main arithmetic estimate. The reachability test uses
the expressions stored in the kernel environment.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := ``Arratia.arratia_one_prime
  let (_, state) := ((CollectAxioms.collect root).run env).run {}
  let mut theorems := 0
  let mut modules : NameSet := {}
  for name in state.visited do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`Arratia).isPrefixOf mod then
      modules := modules.insert mod
      if let some (.thmInfo _) := env.checked.get.find? name then
        theorems := theorems + 1
  logInfo m!"{root} reaches {theorems} project theorem declarations across {modules.toList.length} project modules."
  for name in #[``Arratia.master_all, ``Arratia.lower_window_at_216000, ``Arratia.Upper4.verified,
      ``Arratia.Theta4.pi_hi, ``Arratia.Theta4.pi_lo, ``Arratia.JointLaw.independent,
      ``Arratia.JointLaw.geometric_tail, ``Arratia.JointLaw.simultaneous] do
    unless state.visited.contains name do
      throwError "Missing proof dependency {name}"
    logInfo m!"PASS  Dependency {name}"
  logInfo m!"The axiom set for {root} is {state.axioms}."
