module

public import Arratia.ProductWide
public import Arratia.ProductFirst
public import Arratia.ProductNine
public import Arratia.ProductRefined

@[expose] public section

/-! # Coverage through the cube at the lower prime cutoff -/

namespace Arratia.Product
open Arithmetic Real

theorem cube {p : ℕ} (hp : p.Prime) (hpT : 216000 ≤ p)
    {y : ℝ} (hpy : (p:ℝ) ≤ y) (hy : y ≤ (p:ℝ)^3) : Master p y := by
  rcases le_total y ((p:ℝ)^2) with hlo|hlo
  · exact low_unconditional hp hpy hlo
  have hy0 : 0 ≤ y := (Nat.cast_nonneg _).trans hpy
  have hm : p^2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr (by exact_mod_cast hlo)
  have hm0 : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hu2 : 2 ≤ log ⌊y⌋₊ / log p := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 2).mp
      (by exact_mod_cast hm)
  have hL := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  have hu3 : log ⌊y⌋₊ / log p ≤ 3 := by
    have hh := log_le_log hm0 ((Nat.floor_le hy0).trans hy)
    rw [log_pow] at hh
    exact (div_le_iff₀ hL).mpr (by simpa using hh)
  exact master_of_natFloor hy0 (first_wide hp hpT hm hu2 hu3
    (div_mul_cancel₀ _ hL.ne').symm)

end Arratia.Product
