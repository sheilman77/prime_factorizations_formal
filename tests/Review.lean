module

public import Arratia

@[expose] public section

/-! Expand the definitions used by the main statements for review. -/

#check Arratia.arratia_one_prime
#print Arratia.Arithmetic.primesUpTo
#print Arratia.Arithmetic.Master
#check Arratia.master_all
#print Arratia.LowerWindow
#print Arratia.UpperWindow
#print Arratia.Lower4.Bound
#check Arratia.Lower4.bound
#check Arratia.lower_window_at_216000
#check Arratia.Theta4.theta_lo
#check Arratia.Theta4.theta_hi
#check Arratia.Theta4.pi_lo
#check Arratia.Theta4.pi_hi
#check Arratia.Upper4.density_verified
#check Arratia.Upper4.verified
#check Arratia.master_of_windows

#print Arratia.Geometric.ArratiaConjecture
#print Arratia.Geometric.ArratiaAt
#print Arratia.Probability.IsCoupling
#print Arratia.Probability.Supported
#print Arratia.Geometric.primeList
#check Arratia.Geometric.primeList_nodup
#check Arratia.Geometric.mem_primeList
#check Arratia.Geometric.uniformInitial_apply
#check Arratia.Geometric.primeExponent_tail
#check Arratia.Geometric.exponentVector_apply_product
#check Arratia.Geometric.sourceLaw_support_iff
#check Arratia.Geometric.sourceLaw_apply_ite
#print Arratia.Deficit.coordinateDeficit
#check Arratia.Deficit.exponent_coupling_support_bounds
#check Arratia.JointLaw.independent
#print Arratia.JointLaw.multiplier
#check Arratia.onePrimeWithMultiplier
#print Arratia.Probability.HasRationalMass
#check Arratia.rationalExponentCoupling

#print Arratia.Prefix.finiteSource
#print Arratia.Geometric.fixedPrimes
#print Arratia.Geometric.prefixMass
#check Arratia.Geometric.finiteSource_apply
#print Arratia.Geometric.prefixSampler
#check Arratia.Geometric.givenPrefix_independent
#check Arratia.Geometric.givenPrefix_marginal
#print Arratia.LastTwo.removable
#print Arratia.LastTwo.deletionEvent
#print Arratia.LastTwo.allowed
#print Arratia.LastTwo.accepts
#check Arratia.lastTwoCoupling

#check Arratia.jointWitness
#check Arratia.Geometric.finiteSource_denominator
#print Arratia.Sparse.vertices
#print Arratia.Sparse.internal
#print Arratia.Sparse.edges
#print Arratia.Sparse.Flow.feasible
#check Arratia.Sparse.exactFlow
#check Arratia.Sparse.sparse_max_flow
