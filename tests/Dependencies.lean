module

import Arratia
import Lean

/-!
Check that the probability statement actually depends on the two proved
windows and the main arithmetic estimate. The reachability test uses
the expressions stored in the kernel environment.
-/

open Lean Elab Command in
run_cmd do
  -- Inspect compiled proof bodies, which ordinary module imports hide.
  let env ← importModules #[{ module := `Arratia }] {} (level := .private)
  let root := ``Arratia.arratia_one_prime
  let mut theorems : Nat := 0
  let mut modules : NameSet := {}
  let mut pending := #[root]
  let mut visited : NameHashSet := {}
  let mut axioms : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.find? name | throwError "Missing declaration {name}"
    if let .axiomInfo _ := info then
      axioms := axioms.insert name
    for dep in info.getUsedConstantsAsSet do
      unless visited.contains dep do
        pending := pending.push dep
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`Arratia).isPrefixOf mod then
      modules := modules.insert mod
      if let .thmInfo _ := info then
        theorems := theorems + 1
  logInfo m!"{root} reaches {theorems} project theorem declarations across {modules.toList.length} project modules."
  for name in #[``Arratia.master_all, ``Arratia.lower_window_at_216000, ``Arratia.Upper4.verified,
      ``Arratia.Theta4.pi_hi, ``Arratia.Theta4.pi_lo, ``Arratia.JointLaw.independent,
      ``Arratia.JointLaw.geometric_tail, ``Arratia.JointLaw.simultaneous] do
    unless visited.contains name do
      throwError "Missing proof dependency {name}"
    logInfo m!"PASS  Dependency {name}"
  logInfo m!"The axiom set for {root} is {axioms.toList}."
