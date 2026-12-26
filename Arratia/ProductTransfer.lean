module

public import Arratia.ProductUniform
public import Arratia.ElevenTransfer
public import Arratia.ChebLower

@[expose] public section

/-! # An unconditional transfer estimate at all ratios u ≥ 2 -/

namespace Arratia.Product
open Arithmetic Real

theorem transfer_general {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    (hm : p^2 ≤ m) {u : ℝ} (hu : 2 ≤ u) (hlog : log m = u * log p)
    {P : ℝ} (hpi : P*m/log m ≤ primeCount m)
    {A : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 1)
    (hl : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → A ≤ alpha q * log q) :
    (A*P - 1/1000)/orientationConstant ≤ (u^2 * log p / m) *
      (log p / orientationConstant * weightedPrimeSum p m -
        alpha p / orientationConstant * thetaBelow p) := by
  have hpR : (100000000:ℝ) ≤ p := by exact_mod_cast hpT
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
  have he := mul_le_mul_of_nonneg_left
    (LongRange.large_count_error hpR hy0 hu hlog) hA
  norm_num [orientationConstant]
  linarith only [hscaled, htheta', middle_endpoint_error hpR hy0 hu hlog,he,hA']

theorem transfer_from_lower {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    (hm : p^2 ≤ m) {u : ℝ} (hu : 2 ≤ u) (hlog : log m = u * log p)
    {A : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 1)
    (hl : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → A ≤ alpha q * log q) :
    (A*(92/100) - 1/1000)/orientationConstant ≤ (u^2 * log p / m) *
      (log p / orientationConstant * weightedPrimeSum p m -
        alpha p / orientationConstant * thetaBelow p) :=
  transfer_general hp hpT hm hu hlog (Cheb.pi_lower ((Nat.pow_le_pow_left hpT 2).trans hm))
    hA hA' hl

theorem transfer {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    (hm : p^2 ≤ m) {u : ℝ} (hu : 2 ≤ u) (hlog : log m = u * log p) :
    453/1000 ≤ (u^2 * log p / m) *
      (log p / orientationConstant * weightedPrimeSum p m -
        alpha p / orientationConstant * thetaBelow p) :=
  le_trans (by norm_num [orientationConstant])
    (transfer_from_lower hp hpT hm hu hlog (by norm_num : (0:ℝ) ≤ 1087/2000) (by norm_num)
      (fun _ _ _ _ => lower_all (by omega)))

theorem refined_transfer {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    (hm : p^2 ≤ m) {u : ℝ} (hu : 2 ≤ u) (hlog : log m = u * log p)
    (hl : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → (14:ℝ)/25 ≤ alpha q * log q) :
    7/15 ≤ (u^2 * log p / m) *
      (log p / orientationConstant * weightedPrimeSum p m -
        alpha p / orientationConstant * thetaBelow p) :=
  le_trans (by norm_num [orientationConstant])
    (transfer_from_lower hp hpT hm hu hlog (by norm_num) (by norm_num) hl)

theorem middle {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hu9 : u ≤ 9) (hlog : log m = u * log p)
    (hl : ∀ q : ℕ, q.Prime → p ≤ q → middleAlphaLower ≤ alpha q * log q)
    (hroughFirst : u ≤ 3 → log p * (roughCount p m : ℝ) / m ≤ (71 : ℝ) / 125)
    (hroughSecond : 3 ≤ u → log p * (roughCount p m : ℝ) / m ≤ (5663 : ℝ) / 10000) :
    Master p m := by
  have hy0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  have htransfer := refined_transfer hp hpT hm hu2 hlog
    (fun q hq hpq _ => le_trans (by norm_num [middleAlphaLower]) (hl q hq hpq.le))
  have halphaLower := hl p hp le_rfl
  by_cases hu3 : u ≤ 3
  · have hbound := rough_density_excess_bound (u := u) hy0 (hroughFirst hu3) halphaLower
    have huSq : u ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith only [hu2, hu3]
    have hmul := mul_le_mul_of_nonneg_right huSq
      (by norm_num [middleAlphaLower] : 0 ≤ (71 : ℝ) / 125 - middleAlphaLower)
    exact master_of_scaled_bounds (by positivity)
      (le_trans hmul (by norm_num [middleAlphaLower])) hbound htransfer
  · have hbound := rough_density_excess_bound (u := u) hy0 (hroughSecond (by linarith)) halphaLower
    have huSq : u ^ 2 ≤ (9 : ℝ) ^ 2 := by nlinarith only [hu2, hu9]
    have hmul := mul_le_mul_of_nonneg_right huSq
      (by norm_num [middleAlphaLower] : 0 ≤ (5663 : ℝ) / 10000 - middleAlphaLower)
    exact master_of_scaled_bounds (by positivity)
      (le_trans hmul (by norm_num [middleAlphaLower])) hbound htransfer

end Arratia.Product
