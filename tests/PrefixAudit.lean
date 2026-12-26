module

public import Arratia.Prefix

@[expose] public section

/- These commands print the transitive axiom dependencies of the main results.
The expected dependencies are only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`, with some theorems needing fewer. -/

#print axioms Arratia.Prefix.exists_firstEntry
#print axioms Arratia.Prefix.firstEntry_unique
#print axioms Arratia.Prefix.firstEntry_prefix_iff_mem
#print axioms Arratia.Prefix.core_firstEntry_has_remainder
#print axioms Arratia.Prefix.core_lastTwo_firstEntries
#print axioms Arratia.Prefix.prefix_lastTwoResidual_cases
#print axioms Arratia.Prefix.oneFactor_dvd_of_residual_prefix
#print axioms Arratia.Prefix.prefix_boundedPrefix_iff
#print axioms Arratia.Prefix.boundedPrefix_mem_iff_firstEntry
#print axioms Arratia.Prefix.primeFactorsList_wordCore
#print axioms Arratia.Prefix.integer_core_firstEntry
#print axioms Arratia.Prefix.integer_core_lastTwo_endpoints
#print axioms Arratia.Prefix.lastTwo_edge_below_cutoff
#print axioms Arratia.Prefix.finiteSource_primeWord
#print axioms Arratia.Prefix.prefix_finiteSource_iff
#print axioms Arratia.Prefix.finiteSource_mem_iff_firstEntry
#print axioms Arratia.Prefix.compatible_of_lastTwo_prime_prefix
#print axioms Arratia.Prefix.sum_descendants_eq_sum_minimal
#print axioms Arratia.Prefix.subtree_dominance_hall
#print axioms Arratia.Prefix.integer_prefix_coupling
#print axioms Arratia.Prefix.rational_prefix_coupling
#print axioms Arratia.Prefix.exists_nat_scaling
#print axioms Arratia.Prefix.rational_probability_prefix_coupling
