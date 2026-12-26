module

public import Arratia.ProbabilityCharging
public import Arratia.Theta
public import Arratia.Deficit
public import Arratia.SmallPrimes
public import Arratia.ThetaSeven

@[expose] public section

/-!
# The local master criterion

Only integer pairs (p,m) with p ≤ m and p*m ≤ n are needed at cutoff n.
The bound for large vertices follows from the diagonal pairs inside this same
triangle. In particular the original global theta hypothesis can be dropped.
-/

namespace Arratia

open Arithmetic Geometric Load

def MasterThrough (n : ℕ) : Prop :=
  ∀ p m : ℕ, p.Prime → p ≤ m → p*m ≤ n → Master p m

theorem load_from_triangle {n x p : ℕ} (H : MasterThrough n) (hx : x ≤ n)
    (hp : p.Prime) :
    (automaticOrientation x).load p ≤ capacity p ((x : ℝ) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy : 0 ≤ (x : ℝ) / p := by positivity
  have hxp : (x : ℝ) / p * p = x := div_mul_cancel₀ _ hp0.ne'
  by_cases hs : p ^ 2 ≤ x
  · have hpy : (p:ℝ) ≤ (x:ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast (show p*p ≤ x by simpa [sq] using hs)
    rw [automatic_load_eq_explicitLoad hp hs]
    apply (master_iff_load_le_capacity hp.one_le hpy).mp
    apply master_of_natFloor hy
    exact H _ _ hp ((Nat.le_floor_iff hy).mpr hpy) (by
      rw [Nat.floor_div_eq_div, Nat.mul_comm]
      exact (Nat.div_mul_le_self x p).trans hx)
  · have hs' : x < p ^ 2 := Nat.lt_of_not_ge hs
    have htheta := Theta.theta_le_of_diagonal hy (by
      intro q hq hqy
      apply H q q hq le_rfl
      have hqxp : q*p ≤ x := by exact_mod_cast (le_div_iff₀ hp0).mp hqy
      have hqp : q ≤ p := by
        by_contra! h
        exact hs (by simpa [sq] using (Nat.mul_le_mul_right p h.le).trans hqxp)
      exact (Nat.mul_le_mul_left q hqp).trans (hqxp.trans hx))
    rw [automatic_large_load hp hs',capacity,compositeCount_zero_of_large_vertex hp hs']
    simp only [Nat.cast_zero,sub_zero]
    calc
      _ ≤ alpha p / orientationConstant * (orientationConstant * ((x:ℝ) / p)) :=
        mul_le_mul_of_nonneg_left htheta
          (div_nonneg (alpha_nonneg p) Orientation.orientationConstant_pos.le)
      _ = _ := by unfold orientationConstant; ring

theorem arratiaAt_of_masterThrough {n : ℕ} (hn : 0 < n) (H : MasterThrough n) :
    ArratiaAt n hn := by
  apply ProbabilityCharging.arratiaAt_of_feasible_orientations n hn
    (fun r => automaticOrientation (n / r))
  intro r _ p hp
  have h := load_from_triangle H (Nat.div_le_self n r) (mem_primesUpTo.mp hp).2
  have hc := capacity_floor_cutoff_le p
    (show 0 ≤ (n:ℝ) / r by positivity)
  rw [Nat.floor_div_eq_div, div_div] at hc
  exact h.trans hc

/-- One arithmetic premise suffices for all cutoffs, already on integers. -/
theorem arratiaConjecture_of_integer_master
    (h : ∀ p m : ℕ, p.Prime → p ≤ m → Master p m) :
    ArratiaConjecture :=
  fun _ hn => arratiaAt_of_masterThrough hn (fun p m hp hm _ => h p m hp hm)

theorem arratiaConjecture_of_master
    (h : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y) :
    ArratiaConjecture :=
  arratiaConjecture_of_integer_master fun p m hp hm => h p hp m (by exact_mod_cast hm)

theorem exponentCoupling_of_integer_master
    (h : ∀ p m : ℕ, p.Prime → p ≤ m → Master p m) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp
    (arratiaConjecture_of_integer_master h n hn)

theorem master_lt_eleven {p : ℕ} (hp : p.Prime) (hp' : p < 11) {y : ℝ}
    (hpy : (p:ℝ) ≤ y) : Master p y := by
  by_cases h : p < 7
  · exact SmallPrimes.master_small_prime (prime_lt_seven hp h) hpy
  have h7 : p = 7 := by interval_cases p <;> norm_num at *
  subst p
  exact ThetaSeven.master_seven hpy

end Arratia
