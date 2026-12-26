module

public import Arratia.Remaining

@[expose] public section

/-!
# Shorter window for large primes

Every diagonal needed for the Chebyshev bound is already in this
reduction or is covered by a theorem. Thus restricting the large-prime
window to the eleventh power introduces no new global hypothesis.
-/

namespace Arratia
open Arithmetic Real Geometric

def Window (p m : ℕ) : Prop :=
  Remaining p m ∧ (cutoff ≤ p → m < p^11)

/-- The assumptions on the short window already give every diagonal. -/
theorem diagonal_of_window (h : ∀ p m : ℕ, Window p m → Master p m)
    (p : ℕ) (hp : p.Prime) : Master p p := by
  by_cases h43 : p < 43
  · exact ThetaSmall.master_lt_forty_three hp h43 le_rfl
  by_cases hb : p*p ≤ 250000
  · exact masterThrough_250000 p p hp le_rfl hb
  by_cases ht : SmallTail.terminal p ≤ p
  · exact SmallTail.master_terminal (by omega) (by exact_mod_cast ht)
  have hpow (k : ℕ) (hk : 1 < k) : p < p^k := by
    simpa only [pow_one] using pow_lt_pow_right₀ hp.one_lt hk
  exact h p p ⟨⟨hp,by omega,le_rfl,by omega,(prime_rough_iff hp).mpr le_rfl,
    hpow 15 (by decide),fun _ => hpow 8 (by decide),lt_of_not_ge ht,fun _ => hpow 12 (by decide)⟩,
    fun _ => hpow 11 (by decide)⟩

theorem theta_of_window (h : ∀ p m : ℕ, Window p m → Master p m) :
    ∀ x : ℝ, 0 ≤ x → theta x ≤ orientationConstant*x :=
  fun _ hx => Theta.theta_le_of_diagonal hx fun p hp _ => diagonal_of_window h p hp

theorem master_iff_window :
    (∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y) ↔
      ∀ p m : ℕ, Window p m → Master p m := by
  constructor
  · exact fun h p m hw => master_iff_remaining.mp h p m hw.1
  intro h
  apply master_iff_remaining.mpr
  intro p m hr
  by_cases hb : cutoff ≤ p ∧ p^11 ≤ m
  · have hp := hr.1
    have hpy : (p:ℝ) ≤ m := by exact_mod_cast hr.2.2.1
    have hm0 : 0 < (m:ℝ) := lt_of_lt_of_le (by exact_mod_cast hp.pos) hpy
    have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
    have hu : 11 ≤ log m / log p := by
      simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 11).mp
        (by exact_mod_cast hb.2)
    exact LongRange.master_eleven hp hb.1 hpy hu (div_mul_cancel₀ _ hL.ne').symm
      (theta_of_window h)
  exact h p m ⟨hr,by omega⟩

theorem arratiaConjecture_of_window
    (h : ∀ p m : ℕ, Window p m → Master p m) : ArratiaConjecture :=
  arratiaConjecture_of_master (master_iff_window.mpr h)

theorem exponentCoupling_of_window
    (h : ∀ p m : ℕ, Window p m → Master p m) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaConjecture_of_window h n hn)

end Arratia
