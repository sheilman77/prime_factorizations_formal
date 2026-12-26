module

public import Arratia.FiniteReduction
public import Arratia.RationalProbability

@[expose] public section

/-!
# The probability core criterion with no chosen weights

Rationality of the finite cap law suffices to construct the integer weights
needed by weighted Hall.  The caller supplies an actual probability inequality
for every divisibility upset, rather than a preselected flow or denominator.
-/

namespace Arratia.FiniteReduction

open Hall Probability
open scoped BigOperators ENNReal

/-- A finite rational cap law and the probability core inequalities imply a
coupling with the full source and the uniform target.  The common denominator,
integer transport, joint law and restoration kernel are all constructed. -/
theorem onePrime_coupling_of_rational_capped_cores
    (ρ : PMF ℕ) (n : ℕ) (hn : 0 < n)
    (hrational : HasRationalMass (ρ.map (capSource n)))
    (hcore : ∀ U : Set ℕ, DivUpset U →
      (targetCount n (core U) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
        (ρ.map (capSource n)).toOuterMeasure {s | s.1 ∈ U}) :
    ∃ joint : PMF (ℕ × ℕ),
      IsCoupling joint ρ ((uniformFin n hn).map targetValue) ∧
      Supported (fun m k => OnePrimeCompatible k m) joint := by
  obtain ⟨c, hc, w, hw, hmass⟩ :=
    exists_integer_weights_multiple (ρ.map (capSource n)) hrational n hn
  apply onePrime_coupling_of_capped_cores ρ n c hn hc w hw hmass
  intro U hU
  have h := hcore U hU
  rw [hmass, weightedPMF_outerMass] at h
  exact (uniform_fraction_le_scaled_iff n c _ _ hn hc).mp h

end Arratia.FiniteReduction
