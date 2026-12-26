module

import Arratia
import Lean

/-!
A transitive axiom audit of every theorem in the project modules,
including compiler-generated lemmas and private names.
It fails if a theorem depends on any axiom outside Lean's three standard
classical foundations. It therefore rejects `sorryAx`, native-evaluation
trust axioms, and any additional project-specific axiom.
-/

open Lean Elab Command in
run_cmd do
  -- A normal module import hides proof bodies and private declarations.
  -- Load the compiled data separately, without initializing any extensions.
  let env ← importModules #[{ module := `Arratia }] {} (level := .private)
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut pending : Array Name := #[]
  let mut visited : NameHashSet := {}
  let mut checked : Nat := 0
  -- Skip Mathlib's declarations here. We visit external dependencies below.
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Arratia).isPrefixOf mod do continue
    for info in data.constants do
      match info with
      | .axiomInfo _ => throwError "Project axiom is forbidden: {info.name}"
      | .thmInfo _ =>
        -- Distinct modules can generate lemmas with the same name.
        -- Inspect each stored proof before deduplicating its dependencies.
        checked := checked + 1
        visited := visited.insert info.name
        for dep in info.getUsedConstantsAsSet do
          unless visited.contains dep do
            pending := pending.push dep
      | _ => pure ()
  unless checked > 0 do
    throwError "No project theorem declarations were found."
  -- Walk remaining dependencies, including types and opaque values.
  let mut axioms : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.find? name | throwError "Missing declaration {name}"
    if let .axiomInfo _ := info then
      unless allowed.contains name do
        throwError "Unexpected transitive project dependency: {name}"
      axioms := axioms.insert name
    for dep in info.getUsedConstantsAsSet do
      unless visited.contains dep do
        pending := pending.push dep
  logInfo m!"PASS  Checked {checked} Arratia theorem declarations."
  logInfo m!"The complete axiom set is {axioms.toList}."

#print axioms Arratia.arratia_one_prime
#print axioms Arratia.onePrimeWithMultiplier
#print axioms Arratia.arratiaConjecture
#print axioms Arratia.exponentCoupling
#print axioms Arratia.master_all
#print axioms Arratia.lower_window_at_216000
#print axioms Arratia.Theta4.pi_lo
#print axioms Arratia.Theta4.pi_hi
#print axioms Arratia.Upper4.verified
#print axioms Arratia.rationalIntegerCoupling
#print axioms Arratia.rationalExponentCoupling
#print axioms Arratia.lastTwoCoupling
#print axioms Arratia.Geometric.givenPrefix_independent

#print axioms Arratia.jointWitness
#print axioms Arratia.Geometric.finiteSource_denominator
#print axioms Arratia.Sparse.exactFlow
#print axioms Arratia.Sparse.path_iff_allowed
#print axioms Arratia.Sparse.arcFlow
#print axioms Arratia.Sparse.sparse_max_flow

#check Arratia.arratia_one_prime
#check Arratia.master_all
#check Arratia.lower_window_at_216000
#check Arratia.Upper4.verified
#check Arratia.onePrimeWithMultiplier
#check Arratia.exponentCoupling
#check Arratia.rationalIntegerCoupling
#check Arratia.rationalExponentCoupling
#check Arratia.lastTwoCoupling

#check Arratia.jointWitness
#check Arratia.Sparse.sparse_max_flow
