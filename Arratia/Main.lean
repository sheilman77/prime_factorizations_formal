module

public import Arratia.ProbabilityCharging
public import Arratia.SmallPrimes
public import Arratia.Deficit

@[expose] public section

/-!
# Final assembly with explicit regional proof obligations

The three smallest primes are proved unconditionally in `SmallPrimes`.
The seven other regional estimates and the global theta bound remain
explicit mathematical inputs. This module does not declare them as axioms.
-/

namespace Arratia

open Arithmetic

/-- Assemble the manuscript's seven remaining regional estimates into the
actual coupling conjecture. The base estimate is needed only for `p ≥ 7`:
all real arguments at the smaller primes are already proved. -/
theorem arratiaConjecture_of_seven_region_bounds
    (base : ∀ p y : ℕ, p.Prime → 7 ≤ p → p ≤ y →
      p * y ≤ cutoff → Master p y)
    (low : ∀ p y : ℕ, p.Prime → p ≤ y → 241 ≤ p →
      y ≤ p ^ 2 → Master p y)
    (finiteBlock : ∀ p y : ℕ, p.Prime → p ≤ y → 7 ≤ p → p < cutoff →
      p ^ 2 ≤ y → cutoff < p * y → y < p ^ 16 → Master p y)
    (smallTail : ∀ p y : ℕ, p.Prime → p ≤ y → 7 ≤ p → p < 241 →
      p ^ 16 ≤ y → Master p y)
    (uniformTail : ∀ p y : ℕ, p.Prime → p ≤ y → 241 ≤ p →
      p ^ 15 ≤ y → Master p y)
    (middle : ∀ p y : ℕ, p.Prime → p ≤ y → cutoff ≤ p →
      p ^ 2 ≤ y → y ≤ p ^ 9 → Master p y)
    (largeTail : ∀ p y : ℕ, p.Prime → p ≤ y → cutoff ≤ p →
      p ^ 9 ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y) :
    Geometric.ArratiaConjecture := by
  apply ProbabilityCharging.arratiaConjecture_of_master_and_theta ?_ htheta
  intro p hp y hpy
  apply all_real_master_of_regions ?_ low finiteBlock smallTail ?_
    uniformTail middle largeTail hp hpy
  · intro q m hq hqm hbase
    by_cases hq7 : 7 ≤ q
    · exact base q m hq hq7 hqm hbase
    · exact SmallPrimes.master_small_prime
        (prime_lt_seven hq (Nat.lt_of_not_ge hq7)) (by exact_mod_cast hqm)
  · intro q m _hq hqm hsmall _hbase
    exact SmallPrimes.master_small_prime hsmall (by exact_mod_cast hqm)

/-- The same analytic hypotheses give the manuscript's finite sum of
positive exponent deficits, with the actual source and target marginals. -/
theorem deficitCoupling_of_master_and_theta
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y)
    (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (ℕ × ℕ),
      Probability.IsCoupling joint (Geometric.sourceLaw n)
        (Geometric.uniformInitial n hn) ∧
      Probability.Supported (fun m k => Deficit.totalDeficit n k m ≤ 1) joint :=
  (Deficit.arratiaAt_iff_deficitCoupling n hn).mp
    (ProbabilityCharging.arratiaConjecture_of_master_and_theta hmaster htheta n hn)

/-- The original sampled-coordinate statement: the geometric exponent
vector has its actual independent marginal and its total positive deficit
relative to the uniform target is at most one on the joint support. -/
theorem exponentCoupling_of_master_and_theta
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y)
    (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (Geometric.exponentVector (Geometric.primeList n))
        (Geometric.uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp
    (ProbabilityCharging.arratiaConjecture_of_master_and_theta hmaster htheta n hn)

end Arratia
