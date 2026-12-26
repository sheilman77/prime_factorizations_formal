module

public import Arratia.BinomialTransfer
public import Arratia.SelbergFifteen

@[expose] public section

/-!
# The uniform tail with all analytic premises discharged

The normalized upper bound is 13/100 and the lower bound is 4/25.
All inequalities below are derived from elementary, checked estimates.
-/

namespace Arratia.LongRange
open Arithmetic Real

theorem master_uniform {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y : ℝ} (hy : (p:ℝ)^15 ≤ y) : Master p y := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hpy : (p:ℝ) ≤ y := (le_self_pow₀ hp1 (by decide : 15 ≠ 0)).trans hy
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < log p := by linarith [log_lower hp241]
  let u := log y / log p
  have hu : 15 ≤ u := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hy0 15).mp hy
  have hlog : log y = u * log p := (div_mul_cancel₀ _ hL0.ne').symm
  have hu0 : 0 < u := by linarith
  exact master_of_scaled_bounds (by positivity) (by norm_num)
    (Selberg.fifteen_rough hp hp241 hy0 hu hlog) (fifteen_transfer hp hp241 hpy hu hlog)

end Arratia.LongRange
