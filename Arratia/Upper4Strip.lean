module

public import Arratia.Upper4Numerics

@[expose] public section

/-!
# The first strip and its right endpoint

The four subintervals separate the large rank correction close to u = 2
from the maximum of the first Buchstab profile. At u = 3 the leading
profile is strictly smaller and the same estimates give a stronger bound.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

noncomputable def envelope (w u : ℝ) :=
  leading u + correction w u + boundary w u + 1/10000 + rankError u

theorem rank_monotone {u b c : ℝ} (he : -(49:ℝ)/4*(u-2) ≤ b)
    (hf : exp b ≤ c) : rankError u ≤ c * (51/1000) :=
  mul_le_mul_of_nonneg_right ((exp_le_exp.mpr he).trans hf) (by norm_num)

/-- Split at 2.1, 2.25 and 2.5. The estimate on the rank correction
gets stronger across these subintervals. -/
theorem first_numeric {w u : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 4/49)
    (hu : 2 ≤ u) (hv : u ≤ 3) : envelope w u ≤ 5864/10000 := by
  have hb : boundary w u ≤ 311/100000 :=
    (boundary_le hw hw' (by norm_num) hu).trans (by norm_num [D,U,J])
  unfold envelope
  by_cases h₁ : u ≤ 21/10
  · have hlead := leading_bound hu h₁ (omega_low hu h₁)
    have hcorr : correction w u ≤ 0 := by
      refine sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos hw (coefficient_low hu h₁)) ?_)
      have hu0 : 0 < u := by linarith
      unfold L K
      positivity
    have hr := rank_monotone (u:=u) (by linarith : -(49:ℝ)/4*(u-2) ≤ 0) exp_zero.le
    unfold U at hlead
    linarith only [hlead,hcorr,hb,hr]
  have hcorr := correction_small hw hw' hu hv
  by_cases h₂ : u ≤ 9/4
  · have hlead := leading_bound hu h₂ (omega_quarter hu h₂)
    have hr := rank_monotone (u:=u) (by linarith) exp_first
    unfold U at hlead
    linarith only [hlead,hcorr,hb,hr]
  by_cases h₃ : u ≤ 5/2
  · have hlead := leading_bound hu h₃ (omega_mid hu h₃)
    have hr := rank_monotone (u:=u) (by linarith) exp_quarter
    unfold U at hlead
    linarith only [hlead,hcorr,hb,hr]
  · have hlead := leading_bound hu hv (omega_max hu)
    have hr := rank_monotone (u:=u) (by linarith) exp_half
    have hb' : boundary w u ≤ 201/100000 :=
      (boundary_le hw hw' (by norm_num : (1:ℝ) < 5/2)
        (le_of_not_ge h₃)).trans (by norm_num [D,U,J])
    unfold U at hlead
    linarith only [hlead,hcorr,hb',hr]

theorem leading_cube : leading 3 ≤ 57557/100000 := by
  unfold leading U omega₁
  norm_num
  linarith only [LogBounds.log_two_bounds.2]

theorem cube_numeric {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 4/49) :
    envelope w 3 ≤ 5828/10000 := by
  have hcorr := correction_small hw hw' (by norm_num : (2:ℝ) ≤ 3) le_rfl
  have hb : boundary w 3 ≤ 149/100000 :=
    (boundary_le hw hw' (by norm_num : (1:ℝ) < 3) le_rfl).trans (by norm_num [D,U,J])
  have hr := rank_monotone (u:=3) (by norm_num) exp_cube
  unfold envelope
  linarith only [leading_cube,hcorr,hb,hr]

theorem cube_numeric_large {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 5/92) :
    envelope w 3 ≤ 581/1000 := by
  have hcorr := correction_large_cutoff hw hw' (by norm_num : (2:ℝ) ≤ 3) le_rfl
  have hb : boundary w 3 ≤ 98/100000 :=
    (boundary_le hw hw' (by norm_num : (1:ℝ) < 3) le_rfl).trans (by norm_num [D,U,J])
  have hr := rank_monotone (u:=3) (by norm_num) exp_cube
  unfold envelope
  linarith only [leading_cube,hcorr,hb,hr]

theorem density_bound {t z x u : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) (hu : 2 ≤ u) (hv : u ≤ 3) (hlog : log x = u*log z) :
    density z x ≤ envelope (1/log z) u := by
  have hmin := H.minimum.trans hz
  have hz0 : 0 < z := by linarith
  have hL := log_min hmin
  have hlo : z^2 ≤ x := by
    rw [← log_le_log_iff (pow_pos hz0 _) hx,log_pow,hlog]
    norm_num
    exact mul_le_mul_of_nonneg_right hu hL.le
  have hhi : x ≤ z^3 := by
    rw [← log_le_log_iff hx (pow_pos hz0 _),log_pow,hlog]
    norm_num
    exact mul_le_mul_of_nonneg_right hv hL.le
  refine (raw H hz hlo hhi hu hlog).trans ?_
  exact add_le_add (add_le_add (add_le_add (main_le (by positivity) hu) le_rfl) le_rfl)
    (rank_bound hmin hx hu hlog)

/-- The full first strip, with both endpoints included. -/
theorem first {t z x : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) (hlo : 2*log z ≤ log x) (hhi : log x ≤ 3*log z) :
    density z x ≤ 5864/10000 := by
  have hmin := H.minimum.trans hz
  have hL := log_min hmin
  have hu : 2 ≤ log x/log z := (le_div_iff₀ hL).mpr hlo
  have hv : log x/log z ≤ 3 := (div_le_iff₀ hL).mpr hhi
  exact (density_bound H hz hx hu hv (div_mul_cancel₀ _ hL.ne').symm).trans
    (first_numeric (by positivity) (inv_log hmin) hu hv)

/-- A separate upper bound at the cube improves the fourth-power step. -/
theorem endpoint {t z x : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) (hlog : log x = 3*log z) : density z x ≤ 5828/10000 := by
  have hmin := H.minimum.trans hz
  have hL := log_min hmin
  exact (density_bound H hz hx (by norm_num) le_rfl hlog).trans
    (cube_numeric (by positivity) (inv_log hmin))

theorem endpoint_large {t z x : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hbig : 100000000 ≤ z) (hx : 0 < x) (hlog : log x = 3*log z) :
    density z x ≤ 581/1000 := by
  have hL := log_cutoff_pos hbig
  exact (density_bound H hz hx (by norm_num) le_rfl hlog).trans
    (cube_numeric_large (by positivity) (log_cutoff_inv hbig))

end Arratia.Upper4
