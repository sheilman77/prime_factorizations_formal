module

public import Arratia.Remaining
public import Arratia.SelbergTail

@[expose] public section

/-!
# Explicit premises for the analytic route to the coupling

These structures are propositions. None is postulated to hold.
All finite and density obligations are restricted to still-relevant jumps.
-/

namespace Arratia
open Arithmetic Geometric Real

/-- Pointwise estimates on primes used by this version of the proof. -/
structure PrimeInputs : Prop where
  thetaUpper : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017:ℝ)/1000*y
  lower : ∀ q : ℕ, q.Prime → 241 ≤ q → (11:ℝ)/20 ≤ alpha q * log q
  refinedLower : ∀ q : ℕ, q.Prime → cutoff ≤ q → middleAlphaLower ≤ alpha q * log q
  refinedUpper : ∀ q : ℕ, q.Prime → cutoff ≤ q → alpha q * log q ≤ (141:ℝ)/250
  piLower : ∀ m : ℕ, cutoff^2 ≤ m → (m:ℝ)/log m ≤ primeCount m
  piUpper : ∀ p : ℕ, p.Prime → cutoff ≤ p → (primeCount p:ℝ) ≤ (157:ℝ)/125*p/log p

/-- Two finite families. The low-ratio analytic lemma covers all other
points below the cutoff. Each family excludes the checked triangle. -/
structure FiniteInputs : Prop where
  base : ∀ p m : ℕ, Remaining p m → (p < 241 ∨ p^2 < m) → p*m ≤ cutoff → Master p m
  blocks : ∀ p m : ℕ, Remaining p m → p < cutoff → p^2 < m → cutoff < p*m → Master p m

/-- Normalized rough-integer density in the two middle regions. -/
structure DensityInputs : Prop where
  first : ∀ p m : ℕ, Remaining p m → cutoff ≤ p → p^2 ≤ m →
    log m / log p ≤ 3 → log p * (roughCount p m:ℝ) / m ≤ (71:ℝ)/125
  second : ∀ p m : ℕ, Remaining p m → cutoff ≤ p → p^2 ≤ m →
    3 ≤ log m / log p → log m / log p ≤ 9 →
    log p * (roughCount p m:ℝ) / m ≤ (5663:ℝ)/10000

theorem master_of_explicit_inputs (bounds : PrimeInputs)
    (finite : FiniteInputs) (density : DensityInputs) (p m : ℕ)
    (hr : Remaining p m) : Master p m := by
  have hp := hr.1
  have hpm := hr.2.2.1
  have hpy : (p:ℝ) ≤ m := by exact_mod_cast hpm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hp.pos.trans_le hpm
  have htheta := Selberg.thetaBelow_upper bounds.thetaUpper p
  by_cases hlo : 241 ≤ p ∧ m ≤ p^2
  · exact low_ratio_master hp hlo.1 hpy (by exact_mod_cast hlo.2)
      (fun q hq hqp _ => bounds.lower q hq (hlo.1.trans hqp))
      (bounds.thetaUpper m hm0.le) htheta
  by_cases hb : p*m ≤ cutoff
  · exact finite.base p m hr (by omega) hb
  have hlt2 : p^2 < m := by
    by_contra! hm
    have h240 : p ≤ 240 := by omega
    have hupper := Nat.mul_le_mul h240 (hm.trans (Nat.pow_le_pow_left h240 2))
    exact hb (hupper.trans (by decide))
  have h2 := hlt2.le
  by_cases ht : p < cutoff
  · exact finite.blocks p m hr ht hlt2 (by omega)
  have hpT : 100000000 ≤ p := Nat.le_of_not_gt ht
  have hL0 : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  let u := log m / log p
  have hu2 : 2 ≤ u := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 2).mp
      (by exact_mod_cast h2)
  have hlog : log m = u * log p := (div_mul_cancel₀ _ hL0.ne').symm
  have hprod : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → (14:ℝ)/25 ≤ alpha q * log q :=
    fun q hq hqp _ => le_trans (by norm_num [middleAlphaLower] :
      (14:ℝ)/25 ≤ middleAlphaLower) (bounds.refinedLower q hq (hpT.trans hqp.le))
  have hpi := bounds.piLower m ((Nat.pow_le_pow_left hpT 2).trans h2)
  by_cases hu9 : 9 ≤ u
  · exact Selberg.large_tail_master hp hpT hpy hu9 hlog hprod hpi (bounds.piUpper p hp hpT)
      (bounds.refinedUpper p hp hpT) bounds.thetaUpper
  have hu9' := (lt_of_not_ge hu9).le
  exact middle_master_from_prime_and_rough_estimates hp hpT hpy hu2 hu9' hlog hprod hpi
    (bounds.piUpper p hp hpT) (bounds.refinedUpper p hp hpT) (bounds.refinedLower p hp hpT)
    htheta (density.first p m hr hpT h2) (fun h3 => density.second p m hr hpT h2 h3 hu9')

theorem arratiaConjecture_of_explicit_inputs (bounds : PrimeInputs)
    (finite : FiniteInputs) (density : DensityInputs) : ArratiaConjecture :=
  arratiaConjecture_of_remaining (master_of_explicit_inputs bounds finite density)

theorem exponentCoupling_of_explicit_inputs (bounds : PrimeInputs)
    (finite : FiniteInputs) (density : DensityInputs) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  exponentCoupling_of_remaining (master_of_explicit_inputs bounds finite density) n hn

end Arratia
