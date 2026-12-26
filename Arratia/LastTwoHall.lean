module

public import Arratia.LastTwoCount
public import Arratia.LastTwoWord
public import Arratia.Local

@[expose] public section

/-!
# The Hall inequalities with last-two prefix neighborhoods

Every target in A must have at least two prime factors if the empty
residual is unavailable. A proper neighborhood therefore has an entry
before the last letter of each target. When the suffix after that
entry has length one, both endpoint residuals lie in the neighborhood.
-/

namespace Arratia.LastTwo
open Arithmetic Prefix Geometric ProbabilityCharging Load
open scoped BigOperators ENNReal

theorem hall_of_triangle (n : ℕ) (hn : 0 < n) (hmaster : MasterThrough n)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n) :
    (A.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
      ((sourceLaw n).map (finiteSource n)).toOuterMeasure (neighborhood A) := by
  apply normalized_count_le_probability _ _ _ n hn
  by_cases hroot : 1 ∈ neighborhood A
  · have hp : ((sourceLaw n).map (finiteSource n)).toOuterMeasure (neighborhood A) = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun m _ => root_all hroot m)
    have hc : A.card ≤ n := (Finset.card_le_card hA).trans (by simp)
    rw [hp, ENNReal.toReal_one,mul_one]
    exact_mod_cast hc
  refine le_trans (LastTwoCount.count hroot hA (fun _ hm => proper hroot hm)
    (fun _ hm _ _ _ hw => endpoints hm hw)
    (fun r => Load.automaticOrientation (n/r)) ?_) ?_
  · intro r _ p hp
    have h := load_from_triangle hmaster (Nat.div_le_self n r) (mem_primesUpTo.mp hp).2
    have hc := capacity_floor_cutoff_le p (show 0 ≤ (n:ℝ) / r by positivity)
    rw [Nat.floor_div_eq_div, div_div] at hc
    exact h.trans hc
  · exact mul_le_mul_of_nonneg_left (mass A n) (Nat.cast_nonneg n)

end Arratia.LastTwo
