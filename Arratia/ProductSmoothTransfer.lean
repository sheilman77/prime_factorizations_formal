module

public import Arratia.ProductSmoothed
public import Arratia.ProductTransfer
public import Arratia.Cheb953Result

@[expose] public section

/-! # The middle region using the smoothed first moment -/

namespace Arratia.Product
open Arithmetic Real

theorem smooth_transfer (ht : ConstantTheta) (hs : InitialProduct)
    {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hlog : log m = u * log p) :
    484/1000 ≤ (u^2 * log p / m) *
      (log p / orientationConstant * weightedPrimeSum p m -
        alpha p / orientationConstant * thetaBelow p) := by
  have hm' := (Nat.pow_le_pow_left hpT 2).trans hm
  exact le_trans (by norm_num [orientationConstant])
    (transfer_general hp hpT hm hu2 hlog (Cheb.pi_953 (by omega))
      (by norm_num : (0:ℝ) ≤ 56034/100000) (by norm_num)
      (fun _ _ _ _ => smoothed_lower ht hs (by omega)))

theorem smooth_middle (ht : ConstantTheta) (hs : InitialProduct)
    {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hu9 : u ≤ 9) (hlog : log m = u * log p)
    (hroughFirst : u ≤ 3 → log p * (roughCount p m : ℝ) / m ≤ 614/1000)
    (hroughSecond : 3 ≤ u → log p * (roughCount p m : ℝ) / m ≤ 5663/10000) :
    Master p m := by
  have hy0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  have htransfer := smooth_transfer ht hs hp hpT hm hu2 hlog
  have halphaLower := smoothed_lower ht hs hpT
  by_cases hu3 : u ≤ 3
  · have hbound := rough_density_excess_bound (u := u) hy0 (hroughFirst hu3) halphaLower
    have huSq : u ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith only [hu2,hu3]
    have hmul := mul_le_mul_of_nonneg_right huSq
      (by norm_num : (0:ℝ) ≤ 614/1000 - 56034/100000)
    exact master_of_scaled_bounds (by positivity) (le_trans hmul (by norm_num)) hbound htransfer
  · have hbound := rough_density_excess_bound (u := u) hy0 (hroughSecond (by linarith)) halphaLower
    have huSq : u ^ 2 ≤ (9 : ℝ) ^ 2 := by nlinarith only [hu2,hu9]
    have hmul := mul_le_mul_of_nonneg_right huSq
      (by norm_num : (0:ℝ) ≤ 5663/10000 - 56034/100000)
    exact master_of_scaled_bounds (by positivity) (le_trans hmul (by norm_num)) hbound htransfer

end Arratia.Product
