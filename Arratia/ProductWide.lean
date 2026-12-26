module

public import Arratia.ProductWideBound

@[expose] public section

/-! The semiprime estimate covers every prime from 216000 onwards. -/

namespace Arratia.Product
open Arithmetic Real

theorem wide_transfer_general {p m : ℕ} (hp : p.Prime) (hpT : 216000 ≤ p)
    (hm : p^2 ≤ m) {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ 3) (hlog : log m = u * log p)
    {P : ℝ} (hpi : P*m/log m ≤ primeCount m)
    {A : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 1)
    (hl : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → A ≤ alpha q * log q) :
    (A*P - 1/1000)/orientationConstant ≤ (u^2 * log p / m) *
      (log p / orientationConstant * weightedPrimeSum p m -
        alpha p / orientationConstant * thetaBelow p) := by
  have hpR : (216000:ℝ) ≤ p := by exact_mod_cast hpT
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpm : p ≤ m := (le_self_pow₀ hp.one_le (by decide : 2 ≠ 0)).trans hm
  have hpy : (p:ℝ) ≤ m := by exact_mod_cast hpm
  have hy0 : (0:ℝ) < m := hp0.trans_le hpy
  have hu0 : 0 < u := by linarith
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hlogy : 0 < log m := by rw [hlog]; positivity
  have hcount := sub_le_sub hpi
    (LongRange.count_upper_at_nat p)
  have hsum := (mul_le_mul_of_nonneg_left hcount (div_nonneg hA hlogy.le)).trans
    (weightedPrimeSum_lower_from_mertens hp hpy hl)
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (u^2 * log p / m) * log p)
  have hid : (u^2 * log p / m) * log p *
      (A / log m * (P*m / log m - p)) =
      A * P - A * (u * log p * p / m) := by
    rw [hlog]
    field_simp
  rw [hid] at hscaled
  have htheta : alpha p * log p * thetaBelow p ≤ (1071:ℝ)/1000*p :=
    (mul_le_of_le_one_left (thetaBelow_nonneg p)
      (EulerProduct.alpha_mul_log_le_one p hp.one_le)).trans (Cheb.theta_below p)
  have htheta' : (u^2 * log p / m) * (alpha p * thetaBelow p) ≤
      (1071:ℝ)/1000 * (u^2 * p / m) := by
    convert mul_le_mul_of_nonneg_left htheta (by positivity : 0 ≤ u^2 / m) using 1 <;> ring
  have hm' : (p:ℝ)^2 ≤ m := by exact_mod_cast hm
  have ht : u^2 * (p:ℝ) / m ≤ 1/10000 := by
    rw [div_le_iff₀ hy0]
    have hu9 : u^2 ≤ 9 := by nlinarith only [hu,hv]
    linarith only [hm',mul_le_mul_of_nonneg_right hu9 hp0.le,
      mul_le_mul_of_nonneg_right hpR hp0.le,hp0]
  have he' : u * log p * p / m ≤ 1/1250 := by
    rw [div_le_iff₀ hy0]
    have hl := mul_le_mul hv (wide_log hpR).2 hL.le (by norm_num)
    linarith only [hm',mul_le_mul_of_nonneg_right hl hp0.le,sq_nonneg (p:ℝ)]
  have he := mul_le_mul_of_nonneg_left he' hA
  norm_num [orientationConstant]
  linarith only [hscaled, htheta', ht,he,hA']

theorem first_wide {p m : ℕ} (hp : p.Prime) (hpT : 216000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) (hlog : log m = u * log p) :
    Master p m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  have hhi : (m:ℝ) ≤ (p:ℝ)^3 := by
    apply (log_le_log_iff hm0 (by positivity)).mp
    rw [log_pow,hlog]
    exact mul_le_mul_of_nonneg_right (by simpa using hu3) hL.le
  have hr := wide_rough hpT hu2 hlog (by exact_mod_cast hm) hhi
  have hm' := (Nat.pow_le_pow_left hpT 2).trans hm
  have ht := wide_transfer_general hp hpT hm hu2 hu3 hlog (Cheb.pi_981 (by omega))
    (by norm_num : (0:ℝ) ≤ 56034/100000) (by norm_num) (fun _ _ _ _ => wide_lower (by omega))
  exact master_of_scaled_bounds (by positivity)
    ((wide_margin hu2 hu3 (wide_log (by exact_mod_cast hpT : (216000:ℝ) ≤ p)).1).trans
      (by norm_num [orientationConstant]))
    (rough_density_excess_bound hm0 hr (wide_lower hpT)) ht

end Arratia.Product
