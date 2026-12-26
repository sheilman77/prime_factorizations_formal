module

public import Arratia.CrudeMertensQuarter
public import Arratia.LogBounds

@[expose] public section

/-!
# Finite Euler product for thresholds from one hundred million

For log p ≥ 35/2, the refined logarithmic moment estimate and the
ordered-pair argument give α(p) log p ≥ 7/20.
-/

namespace Arratia.CrudeMertens

open Arratia.Arithmetic

theorem lower_seven_twentieths {p : ℕ} (hp : 100000000 ≤ p) :
    (7:ℝ)/20 ≤ alpha p * Real.log p := by
  have hl : (35:ℝ)/2 ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^26)
      (by exact_mod_cast (show 2^26 ≤ p by omega) : (2:ℝ)^26 ≤ p)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, LogBounds.log_two_bounds.1]
  have h := alpha_lower_of_mean (p := p) (K := 5/4 * (Real.log p + 7/5) + 3/8)
    (by linarith) (refined_log_moment (by omega))
  linarith only [h, mul_le_mul_of_nonneg_left hl (alpha_nonneg p)]

end Arratia.CrudeMertens
