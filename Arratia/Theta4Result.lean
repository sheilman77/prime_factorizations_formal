module

public import Arratia.Theta4Large
public import Arratia.Theta4Intervals

@[expose] public section

/-!
# Unconditional estimates for theta and the prime-counting function

The finite mesh and the unbounded induction fit at 100,000,000. These
estimates apply to all real arguments from 216,000 onward.
-/
namespace Arratia.Theta4
open Arithmetic Real

namespace Mesh

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem rank_seed : Buchstab.rank 98304 = 9439 := by
  have hx : Buchstab.Mesh.Counts 10001 ((0+1)*88303)
      (Buchstab.Bits.sieve Buchstab.Bits.ds 10001 ((0+1)*88303)) :=
    Buchstab.Mesh.counts_sieve (by decide) (by decide)
  have hc : Buchstab.Mesh.count 10001 88303 = 8210 := by
    rw [← Buchstab.Mesh.pop_eq_count hx (by decide)]
    decide +kernel
  rw [show 98304 = 10001 + 88303 by decide,rank_count,hc,
    Buchstab.rank,Buchstab.Bits.ds_primes]
  norm_num

theorem initial : State 98304 9439 97922000000000 100000000000000 :=
  ⟨by simpa only [Nat.cast_ofNat] using rank_seed, Buchstab.Mesh.initial.thetaLo,
    Buchstab.Mesh.initial.thetaHi⟩

theorem finite_bounds {x : ℝ} (hx : 216000 ≤ x) (hu : x < 100000000) :
    (996:ℝ)/1000*x ≤ theta x ∧ theta x ≤ (1009:ℝ)/1000*x ∧
    x/log x * (996/1000 + (119:ℝ)/100/log x) ≤ (primeCount x:ℝ) ∧
    (primeCount x:ℝ) ≤ x/log x * (1009/1000 + (110:ℝ)/100/log x) :=
  (intervals initial).2 x hx (by norm_num;linarith) (by exact_mod_cast hu)

end Mesh

theorem theta_hi_exact {x : ℝ} (hx : 216000 ≤ x) :
    theta x ≤ (1014:ℝ)/1000*x := by
  rcases lt_or_ge x 100000000 with h|h
  · linarith only [hx,(Mesh.finite_bounds hx h).2.1]
  exact Cheb.theta_1014 h

theorem theta_lo_exact {x : ℝ} (hx : 216000 ≤ x) :
    (9839:ℝ)/10000*x ≤ theta x := by
  rcases lt_or_ge x 100000000 with h|h
  · linarith only [hx,(Mesh.finite_bounds hx h).1]
  exact Cheb.theta_9839 h

theorem pi_hi_exact {x : ℝ} (hx : 216000 ≤ x) :
    (primeCount x:ℝ) ≤ x/log x*(1014/1000+(114:ℝ)/100/log x) := by
  rcases lt_or_ge x 100000000 with h|h
  · have hL := log_pos (by linarith : 1 < x)
    exact (Mesh.finite_bounds hx h).2.2.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (by norm_num) (div_le_div_of_nonneg_right (by norm_num) hL.le))
      (div_nonneg (by linarith) hL.le))
  exact pi_upper_log h

theorem pi_lo_exact {x : ℝ} (hx : 216000 ≤ x) :
    x/log x*(9839/10000+(985:ℝ)/1000/log x) ≤ (primeCount x:ℝ) := by
  rcases lt_or_ge x 100000000 with h|h
  · have hL := log_pos (by linarith : 1 < x)
    refine le_trans ?_ (Mesh.finite_bounds hx h).2.2.1
    exact mul_le_mul_of_nonneg_left
      (add_le_add (by norm_num) (div_le_div_of_nonneg_right (by norm_num) hL.le))
      (div_nonneg (by linarith) hL.le)
  exact pi_lower_log h

theorem theta_hi {x : ℝ} (hx : 216000 ≤ x) :
    theta x ≤ (1014:ℝ)/1000*x :=
  theta_hi_exact hx

theorem theta_lo {x : ℝ} (hx : 216000 ≤ x) :
    (98:ℝ)/100*x ≤ theta x := by
  linarith only [theta_lo_exact hx,hx]

theorem pi_hi {x : ℝ} (hx : 216000 ≤ x) :
    (primeCount x:ℝ) ≤ x/log x*(1014/1000+(123:ℝ)/100/log x) := by
  have hL := log_pos (by linarith : 1 < x)
  exact (pi_hi_exact hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) hL.le))
    (div_nonneg (by linarith) hL.le))

theorem pi_lo {x : ℝ} (hx : 216000 ≤ x) :
    x/log x*(98/100+(90:ℝ)/100/log x) ≤ (primeCount x:ℝ) := by
  have hL := log_pos (by linarith : 1 < x)
  refine le_trans ?_ (pi_lo_exact hx)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (by norm_num) (div_le_div_of_nonneg_right (by norm_num) hL.le))
    (div_nonneg (by linarith) hL.le)

end Arratia.Theta4
