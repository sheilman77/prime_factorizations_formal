module

public import Arratia.BuchstabPrime

@[expose] public section

/-!
# A uniform first-strip envelope

Retaining the negative square up to the linear correction in its
expansion suffices. The resulting quadratic coefficient is negative
throughout [2,3]. The remaining constants are outward rational bounds.
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def omega₁ (u : ℝ) := (1+log (u-1))/u
noncomputable def c₁ (u : ℝ) := (-1+B*(log (u-1)+1-1/(u-1)))/u^2

theorem raw_bound (H : SharpTheta) (J : LoosePi) {z x u : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) (hhi : x ≤ z^3) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    density z x ≤ mainTerm (1/log z) u + errTerm (initialError z) (1/log z) u +
      Q (2*(1/log z)/u)/(u*√x) + 2*log z/x + z^2/x*((1/log z)/2*(Q (1/log z))^2) := by
  have hx : 0 < x := by nlinarith
  have hL := log_cutoff_pos hz
  have hrough := first_le (by linarith : 2 ≤ z) hlo hhi
  have hsum := sum_upper J hz hlo
  have h₁ := mul_le_mul_of_nonneg_left (hrough.trans
    (add_le_add le_rfl hsum)) (div_pos hL hx).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hx.ne'] at h₁
  have hr : 0 ≤ rank ⌈z⌉₊ := Nat.cast_nonneg _
  have h₂ := mul_nonneg (div_pos hL hx).le hr
  unfold density mainTerm
  rw [show log z*phi z x/x = log z/x*phi z x by ring, show 2*log z/x = 2*(log z/x) by ring]
  linarith only [h₁,h₂,panel_sum H hz hx hu hlog, sqrt_lower J hz hlo hu hlog,
    sqrt_upper J hz hlo hu hlog,rank_upper J hz hx,top_upper J hz hlo hu hlog]

theorem j₃_bound {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 3) :
    j₃ u ≤ 693148/1000000 + 11/8 := by
  have ht : 0 < u-1 := by linarith
  have hl := (log_le_log ht (by linarith : u-1 ≤ 2)).trans LogBounds.log_two_bounds.2
  have h₁ : 3/2 ≤ u/(u-1) := (le_div_iff₀ ht).mpr (by linarith)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) h₁ 2
  rw [div_pow u] at h₂
  unfold j₃
  rw [show u^2/(2*(u-1)^2) = u^2/(u-1)^2 / 2 by field_simp]
  linarith

theorem coefficient_nonpos {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 3) :
    A-8+B*A*j₃ u ≤ 0 := by
  have hj := j₃_bound hu hv
  unfold A B beta
  linarith

theorem square_lower {t : ℝ} (ht : 0 ≤ t) : 1+2*t ≤ P 0 t ^ 2 := by
  have h : 1+t ≤ P 0 t := by unfold P; nlinarith
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1+t) h 2]

theorem main_bound {w u : ℝ} (hw : 0 ≤ w) (hu : 2 ≤ u) (hv : u ≤ 3) :
    mainTerm w u ≤ omega₁ u + w*c₁ u + ((B*(1+gamma₀)-1)*I₁ u + gamma₀/u) := by
  have hu0 : 0 < u := by linarith
  have hs := mul_le_mul_of_nonneg_left
    (square_lower (by positivity : 0 ≤ 2*w/u)) (by positivity : 0 ≤ 2*w/u^2)
  have hc := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ w^2/u^3)
    (coefficient_nonpos hu hv)
  unfold mainTerm
  apply le_trans (add_le_add (sub_le_sub_left hs _) le_rfl)
  apply le_trans (b := omega₁ u + w*c₁ u + ((B*(1+gamma₀)-1)*I₁ u + gamma₀/u) +
    w^2/u^3*(A-8+B*A*j₃ u))
  · unfold omega₁ c₁ I₁ I₂ I₃ Q B
    exact le_of_eq (by ring)
  · linarith only [hc]

theorem P_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ W) : Q t ≤ Q W := by
  unfold Q
  exact add_le_add (add_le_add le_rfl hu)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) A_pos.le)

theorem P_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q t := by unfold Q A gamma₀; positivity

theorem errTerm_bound {z u : ℝ} (hz : 100000000 ≤ z) (hu : 2 ≤ u) :
    errTerm (initialError z) (1/log z) u ≤ (591/1000000)*W*Q W := by
  have h₁ := log_cutoff_inv hz
  have h₂ := log_cutoff_pos hz
  have ht : 0 < u-1 := by linarith
  have hW : 0 < W := by norm_num [W]
  have h : (1/log z)/(u-1) ≤ W := (div_le_iff₀ ht).mpr
    (h₁.trans (by nlinarith))
  unfold errTerm
  exact mul_le_mul (mul_le_mul (initial_small hz) h (by positivity) (by norm_num))
    (P_bound (by positivity) h) (P_nonneg (by positivity)) (by positivity)

theorem beta_bound {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 3) :
    (B*(1+gamma₀)-1)*I₁ u + gamma₀/u ≤ 1/10000000 := by
  have ht : 0 < u-1 := by linarith
  have hu0 : 0 < u := by linarith
  have hl := (log_le_log ht (by linarith : u-1 ≤ 2)).trans LogBounds.log_two_bounds.2
  unfold B beta gamma₀ I₁
  rw [← mul_div_assoc,←add_div,div_le_iff₀ hu0]
  linarith only [hl,hu]

theorem sqrt_small {z x u : ℝ} (hz : 100000000 ≤ z) (hlo : z^2 ≤ x) (hu : 2 ≤ u) :
    Q (2*(1/log z)/u)/(u*√x) ≤ Q W / (2*100000000) := by
  have hL := log_cutoff_pos hz
  have hW : 0 < W := by norm_num [W]
  have hs := hz.trans (le_sqrt_of_sq_le hlo)
  have hu0 : 0 < u := by linarith
  have ht : 2*(1/log z)/u ≤ W := by
    rw [div_le_iff₀ hu0]
    nlinarith [log_cutoff_inv hz]
  have he := mul_le_mul hu hs (by norm_num) hu0.le
  refine (div_le_div_of_nonneg_right (P_bound (by positivity) ht)
    (by positivity : 0 ≤ u*√x)).trans ?_
  exact div_le_div_of_nonneg_left (P_nonneg hW.le) (by norm_num) he

theorem constant_small {z x : ℝ} (hz : 100000000 ≤ z) (hlo : z^2 ≤ x) :
    2*log z/x ≤ 38/(100000000:ℝ)^2 := by
  have hL := log_cutoff_pos hz
  have hz0 : 0 < z := by linarith
  have h := (div_le_iff₀ hz0).mp (log_ratio_cutoff hz)
  have hsq := mul_le_mul_of_nonneg_right hz hz0.le
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < z^2)]
  linarith only [h,hsq]

theorem square_small {z x u : ℝ} (hz : 100000000 ≤ z) (hx : 0 < x)
    (hu : 2 ≤ u) (hlog : log x = u*log z) :
    z^2/x*((1/log z)/2*(Q (1/log z))^2) ≤
      (3065/100000)*exp (-(92/5)*(u-2)) := by
  have hz0 : 0 < z := by linarith
  have hL := log_cutoff_pos hz
  have hW : 0 < W := by norm_num [W]
  have h₀ := log_cutoff_inv hz
  have h₁ : z^2/x ≤ exp (-(92/5)*(u-2)) := by
    rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) hx.ne',log_pow,hlog]
    norm_num
    nlinarith [Selberg.log_cutoff_lower hz]
  have h₂ : (1/log z)/2*(Q (1/log z))^2 ≤ W/2*(Q W)^2 :=
    mul_le_mul (div_le_div_of_nonneg_right h₀ (by norm_num))
      (pow_le_pow_left₀ (P_nonneg (by positivity)) (P_bound (by positivity) h₀) 2)
      (sq_nonneg _) (by positivity)
  rw [mul_comm (3065/100000)]
  exact mul_le_mul h₁ (h₂.trans (by norm_num [W,Q,A,gamma₀])) (by positivity) (exp_pos _).le

theorem envelope (H : SharpTheta) (J : LoosePi) {z x u : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) (hhi : x ≤ z^3) (hu : 2 ≤ u) (hv : u ≤ 3)
    (hlog : log x = u*log z) :
    density z x ≤ omega₁ u + W*max (c₁ u) 0 + 35/1000000 +
      3065/100000 * exp (-(92/5)*(u-2)) := by
  have hx : 0 < x := by nlinarith
  have hL := log_cutoff_pos hz
  have hm := mul_le_mul_of_nonneg_left (le_max_left (c₁ u) 0)
    (by positivity : 0 ≤ 1/log z)
  have hw := mul_le_mul_of_nonneg_right (log_cutoff_inv hz) (le_max_right (c₁ u) 0)
  have herr : (591/1000000)*W*Q W + 1/10000000 +
      Q W / (2*100000000) + 38/(100000000:ℝ)^2 ≤ 35/1000000 := by
    norm_num [W,A,Q,gamma₀]
  linarith only [raw_bound H J hz hlo hhi hu hlog,
    main_bound (by positivity : 0 ≤ 1/log z) hu hv,hm,hw,errTerm_bound hz hu,
    beta_bound hu hv,sqrt_small hz hlo hu,constant_small hz hlo,
    square_small hz hx hu hlog,herr]

end Arratia.Buchstab
