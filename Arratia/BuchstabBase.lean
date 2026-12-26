module

public import Arratia.BuchstabConstants

@[expose] public section

/-!
# Proving the first strip and endpoint from pointwise prime estimates
-/

namespace Arratia.Buchstab
open Arithmetic Real

theorem envelope_at_cube :
    omega₁ 3 + W*max (c₁ 3) 0 + 35/1000000 +
      3065/100000 * exp (-(92/5)*(3-2)) ≤ b₀ := by
  have he := (exp_le_exp.mpr (by norm_num :
    -(92/5:ℝ)*(3-2) ≤ -46/5)).trans exp_tiny
  have ho : omega₁ 3 ≤ (1+693148/1000000)/3 := by
    unfold omega₁
    norm_num
    linarith only [LogBounds.log_two_bounds.2]
  unfold W b₀
  linarith only [he,ho,c₁_full (by norm_num : (2:ℝ) ≤ 3) le_rfl]

theorem envelope_range {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 3) :
    omega₁ u + W*max (c₁ u) 0 + 35/1000000 +
      3065/100000 * exp (-(92/5)*(u-2)) ≤ c := by
  unfold W c
  by_cases h₁ : u ≤ 21/10
  · have he := (exp_le_exp.mpr (by linarith : -(92/5)*(u-2) ≤ 0)).trans_eq exp_zero
    linarith only [he, omega_low hl h₁,c₁_zero hl (by linarith)]
  by_cases h₂ : u ≤ 5/2
  · have he := (exp_le_exp.mpr (by linarith : -(92/5)*(u-2) ≤ -46/25)).trans exp_small
    linarith only [he, omega_mid hl h₂,c₁_zero hl h₂]
  have he := (exp_le_exp.mpr (by linarith : -(92/5)*(u-2) ≤ -46/5)).trans exp_tiny
  by_cases h₃ : u ≤ 29/10
  · linarith only [he,omega_max hl,c₁_mid hl h₃]
  · linarith only [he,omega_high (le_of_not_ge h₃),c₁_full hl hu]

theorem baseBoundsLoose (H : SharpTheta) (J : LoosePi) : BaseBounds where
  first {z x} hz hlo hhi := by
    have hx : 0 < x := by nlinarith
    have hz0 : 0 < z := by linarith
    have hL := log_cutoff_pos hz
    have hu : 2 ≤ log x/log z := by
      rw [le_div_iff₀ hL]
      have h' := log_le_log (by positivity) hlo
      rw [log_pow] at h'
      exact_mod_cast h'
    have hv : log x/log z ≤ 3 := by
      rw [div_le_iff₀ hL]
      have h' := log_le_log hx hhi
      rw [log_pow] at h'
      exact_mod_cast h'
    exact (envelope H J hz hlo hhi hu hv (div_mul_cancel₀ _ hL.ne').symm).trans
      (envelope_range hu hv)
  cube {z} hz := by
    have hlo := pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 2 ≤ 3)
    exact (envelope H J hz hlo le_rfl (by norm_num : (2:ℝ) ≤ 3) le_rfl
      (by rw [log_pow];norm_num)).trans envelope_at_cube

theorem baseBounds (H : SharpTheta) (J : SharpPi) : BaseBounds :=
  baseBoundsLoose H J.loose

end Arratia.Buchstab
