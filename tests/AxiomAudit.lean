import Arratia
import Lean.Util.CollectAxioms

/-!
A transitive axiom audit of every theorem in the project modules,
including compiler-generated lemmas and private names. This is a diagnostic program, not an extra mathematical axiom.
It fails if a theorem depends on any axiom outside Lean's three standard
classical foundations. It therefore rejects `sorryAx`, native-evaluation
trust axioms, and any additional project-specific axiom.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  -- Reuse Lean's own dependency collector with one visited set. Shared
  -- mathlib dependencies are traversed once; every project theorem is a
  -- traversal root, so the resulting axiom set is their exact union.
  let mut traversal : CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if (`Arratia).isPrefixOf env.header.moduleNames[idx.toNat]! then
      match info with
      | .axiomInfo _ => throwError "Project axiom is forbidden: {name}"
      | .thmInfo _ =>
        let (_, next) := ((CollectAxioms.collect name).run env).run traversal
        traversal := next
        checked := checked + 1
      | _ => pure ()
  unless checked > 0 do
    throwError "No project theorem declarations were found."
  for axiomName in traversal.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected transitive project dependency: {axiomName}"
  logInfo m!"PASS  Checked {checked} Arratia theorem declarations."
  logInfo m!"The complete axiom set is {traversal.axioms}."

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
