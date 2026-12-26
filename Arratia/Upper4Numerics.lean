module

public import Arratia.Upper4Raw

@[expose] public section

/-!
# Analytic majorants on the first strip

The quotient multiplying w = 1/log z is controlled by two tangents
at u = 3. The quadratic term improves the bound at the cube.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

noncomputable def leading (u : ℝ) := U^2 * omega₁ u - (U^2-U)/u
noncomputable def coefficient (u : ℝ) :=
  (J-2*L^2+U*J*(log (u-1)+1-1/(u-1)))/u^2
noncomputable def correction (w u : ℝ) := w*coefficient u - 8*L*K*w^2/u^3
noncomputable def rankError (u : ℝ) := exp (-(49:ℝ)/4*(u-2)) * (51/1000)

set_option maxHeartbeats 600000 in
/-- Retain the cross term of the square and drop the nonpositive
term of degree three in w. -/
theorem main_le {w u : ℝ} (hw : 0 ≤ w) (hu : 2 ≤ u) :
    main w u ≤ leading u + correction w u := by
  have hu0 : 0 < u := by linarith
  have hs : L^2 + 4*L*K*w/u ≤ (L+K*(2*w/u))^2 := by
    rw [show (L+K*(2*w/u))^2 = L^2 + 4*L*K*w/u + (K*(2*w/u))^2 by ring]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*w/u^2)
  unfold main leading omega₁ I₁ I₂ correction coefficient
  apply le_trans (add_le_add (sub_le_sub_left h _) le_rfl)
  exact le_of_eq (by ring)

/-- The factor z²/x equals exp(−(u − 2) log z). It decreases rapidly
as u moves away from the square. -/
theorem rank_bound {z x u : ℝ} (hz : 216000 ≤ z)
    (hx : 0 < x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    z^2/x*((1/log z)/2*(U+J*(1/log z))^2) ≤ rankError u := by
  have hz0 : 0 < z := by linarith
  have hL := log_min hz
  have hw : 0 ≤ 1/log z := by positivity
  have h₁ : z^2/x ≤ exp (-(49:ℝ)/4*(u-2)) := by
    rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) hx.ne',
      log_pow,hlog]
    norm_num
    nlinarith only [hu,(log_slope hz).1]
  have h₂ : (1/log z)/2*(U+J*(1/log z))^2 ≤ 51/1000 := by
    refine le_trans (mul_le_mul
      (div_le_div_of_nonneg_right (inv_log hz) (by norm_num : (0:ℝ) ≤ 2))
      (pow_le_pow_left₀ (add_nonneg U_pos.le (mul_nonneg J_pos.le hw))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (inv_log hz) J_pos.le)) 2)
      (sq_nonneg _) (by norm_num)) ?_
    norm_num [U,J]
  exact mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le

theorem leading_bound {u b M : ℝ} (hu : 2 ≤ u) (hb : u ≤ b)
    (hom : omega₁ u ≤ M) : leading u ≤ U^2*M - (U^2-U)/b :=
  sub_le_sub (mul_le_mul_of_nonneg_left hom (sq_nonneg _))
    (div_le_div_of_nonneg_left (by norm_num [U]) (by linarith) hb)

theorem coefficient_low {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 21/10) :
    coefficient u ≤ 0 := by
  have ht : 0 < u-1 := by linarith
  have hlog := log_le_sub_one_of_pos ht
  have hinv : 9/10 ≤ 1/(u-1) := (le_div_iff₀ ht).mpr (by linarith)
  unfold coefficient J L U
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  linarith only [hlog,hinv,hv]

/-- Tangent bounds for log v and 1/v at v = 2 control the coefficient
up to the endpoint u = 3. -/
theorem coefficient_bound {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 3) :
    coefficient u ≤ 886/10000 := by
  have ht : 0 < u-1 := by linarith
  have hu0 : 0 < u := by linarith
  have hlog := tangent ht (by norm_num : (0:ℝ) < 2)
  have hinv : 1/2-(u-3)/4 ≤ 1/(u-1) :=
    (le_div_iff₀ ht).mpr (by linarith only [sq_nonneg (u-3)])
  unfold coefficient J L U
  rw [div_le_iff₀ (by positivity : 0 < u^2)]
  linarith only [hlog,hinv,LogBounds.log_two_bounds.2,hv,sq_nonneg (u-3)]

theorem correction_bound {w u : ℝ} (hw : 0 ≤ w) (hu : 2 ≤ u) (hv : u ≤ 3) :
    correction w u ≤ w*(886/10000) - 8*L*K*w^2/27 := by
  have hu0 : 0 < u := by linarith
  apply sub_le_sub (mul_le_mul_of_nonneg_left (coefficient_bound hu hv) hw)
  exact div_le_div_of_nonneg_left (by unfold L K; positivity) (by positivity)
    ((pow_le_pow_left₀ hu0.le hv 3).trans (by norm_num))

/-- On 0 ≤ w ≤ 4/49 the quadratic majorant is increasing. Its tangent
at 4/49 gives the stated rational upper bound. -/
theorem correction_small {w u : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 4/49)
    (hu : 2 ≤ u) (hv : u ≤ 3) : correction w u ≤ 550/100000 := by
  refine (correction_bound hw hu hv).trans ?_
  unfold L K
  linarith only [sq_nonneg (w-4/49),hw']

theorem correction_large_cutoff {w u : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 5/92)
    (hu : 2 ≤ u) (hv : u ≤ 3) : correction w u ≤ 405/100000 := by
  refine (correction_bound hw hu hv).trans ?_
  unfold L K
  linarith only [sq_nonneg (w-5/92),hw']

theorem boundary_le {w u a b : ℝ} (hw : 0 ≤ w) (hw' : w ≤ a)
    (hb : 1 < b) (hu : b ≤ u) :
    boundary w u ≤ D*(a/(b-1))*(U+J*(a/(b-1))) := by
  have hb' : 0 < b-1 := by linarith
  have hu' : 0 < u-1 := by linarith
  have h₀ := div_nonneg hw hu'.le
  have h₁ := div_nonneg (hw.trans hw') hb'.le
  have h : w/(u-1) ≤ a/(b-1) :=
    (div_le_div_of_nonneg_left hw hb' (by linarith)).trans
      (div_le_div_of_nonneg_right hw' hb'.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h D_pos.le)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h J_pos.le))
    (add_nonneg U_pos.le (mul_nonneg J_pos.le h₀)) (mul_nonneg D_pos.le h₁)

theorem omega_quarter {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 9/4) : omega₁ u ≤ 544/1000 := by
  have hh : log ((5:ℝ)/4) ≤ 224/1000 := by
    have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 224/1000) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  rw [omega₁,div_le_iff₀ (by linarith : 0 < u)]
  linarith only [tangent (by linarith : 0 < u-1) (by norm_num : (0:ℝ) < 5/4),hh,hv]

theorem exp_first : exp (-(49:ℝ)/40) ≤ 3/10 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 49/40) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem exp_quarter : exp (-(49:ℝ)/16) ≤ 1/20 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 49/16) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem exp_half : exp (-(49:ℝ)/8) ≤ 1/400 := by
  have h := pow_le_pow_left₀ (exp_pos _).le exp_quarter 2
  rw [← exp_nat_mul] at h
  rw [show (↑(2:ℕ):ℝ)*(-49/16) = -49/8 by norm_num] at h
  exact h.trans (by norm_num)

theorem exp_cube : exp (-(49:ℝ)/4) ≤ 1/160000 := by
  have h := pow_le_pow_left₀ (exp_pos _).le exp_half 2
  rw [← exp_nat_mul] at h
  rw [show (↑(2:ℕ):ℝ)*(-49/8) = -49/4 by norm_num] at h
  exact h.trans (by norm_num)

end Arratia.Upper4
