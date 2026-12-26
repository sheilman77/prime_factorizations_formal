module

public import Arratia.Decode
public import Arratia.RationalLift
public import Arratia.SourceAtoms
public import Arratia.OnePrime

@[expose] public section

/-!
# Rational probabilities for the uncapped coupling

The source and target range over countable spaces. Rationality here
means rational probability at each individual atom. A common denominator
for all atoms is not required.
-/

namespace Arratia
open Probability Geometric

/-- Every joint atom (M,N) can have rational probability, including
atoms with M > n. -/
theorem rationalIntegerCoupling (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (ℕ × ℕ),
      IsCoupling joint (sourceLaw n) (uniformInitial n hn) ∧
      Supported (fun m k => Hall.OnePrimeCompatible k m) joint ∧
      HasRationalMass joint := by
  have hc := fullCoreBound_implies_capped n
    (fullCoreBound_of_arratiaAt n hn (arratiaConjecture n hn))
  exact FiniteReduction.rational_coupling_of_capped_cores (sourceLaw n) n hn
    (sourceLaw_hasRationalMass n) (sourceLaw_cap_hasRationalMass n) hc

/-- The same property for the sampled exponents and the uniform target.
The support bound applies directly to the sampled exponent list. -/
theorem rationalExponentCoupling (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint ∧
      HasRationalMass joint := by
  obtain ⟨joint,hμ,hs,hr⟩ := rationalIntegerCoupling n hn
  exact ⟨joint.map (decodePair n), decodePair_coupling hμ, decodePair_supported hμ hs,
    hasRationalMass_map_injOn joint hr _ (decodePair_injOn hμ.1)⟩

end Arratia
