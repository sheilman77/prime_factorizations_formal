module

public import Arratia.ProductFirstBound
public import Arratia.ProductResults

@[expose] public section

/-!
# Unconditional master inequality up to the cube for large primes
-/

namespace Arratia.Product
open Arithmetic Real

theorem coarse_theta : CoarseTheta := fun _ h => Buchstab.theta_1017 h

theorem first {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) (hlog : log m = u * log p) :
    Master p m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  have hhi : (m:ℝ) ≤ (p:ℝ)^3 := by
    apply (log_le_log_iff hm0 (by positivity)).mp
    rw [log_pow,hlog]
    exact mul_le_mul_of_nonneg_right (by simpa using hu3) hL.le
  have hr := first_rough coarse_theta hpT hu2 hlog (by exact_mod_cast hm) hhi
  exact master_of_scaled_bounds (by positivity)
    (first_margin hu2 hu3 (Selberg.log_cutoff_lower (by exact_mod_cast hpT)))
    (rough_density_excess_bound hm0 hr (uniform_lower hpT))
    (smooth_transfer constant_theta initial_product hp hpT hm hu2 hlog)

theorem middle_second_only {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hu9 : u ≤ 9) (hlog : log m = u * log p)
    (hroughSecond : 3 < u → log p * (roughCount p m : ℝ) / m ≤ 5663/10000) :
    Master p m := by
  rcases le_or_gt u 3 with hu|hu
  · exact first hp hpT hm hu2 hu hlog
  · exact middle_density hp hpT hm hu2 hu9 hlog (by intro h;linarith) (fun _ => hroughSecond hu)

end Arratia.Product
