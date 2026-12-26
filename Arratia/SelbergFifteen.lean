module

public import Arratia.LongRange
public import Arratia.SelbergTail

@[expose] public section

/-!
# A prime-estimate-free upper bound for the rough-count excess at u ≥ 15

The elementary primorial upper bound is enough for the finite Rankin
product when the coefficient is kept to 1387/1000. Choosing the square
of the divisor cutoff to be y/(45 u² log p) then bounds the normalized
excess by 13/100, uniformly for all p ≥ 241.
-/

namespace Arratia.Selberg
open Arithmetic Real

theorem theta_primorial (y : ℝ) (hy : 0 ≤ y) : theta y ≤ (1387:ℝ)/1000*y := by
  let m := ⌊y⌋₊
  have he : theta y = log (primorial m) := Scan.theta_eq_log_prim (m+1)
  rw [he]
  have h := Real.log_le_log (by exact_mod_cast primorial_pos m : (0:ℝ) < primorial m)
    (by exact_mod_cast primorial_le_four_pow m : (primorial m:ℝ) ≤ 4^m)
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
  have h' := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2 (Nat.cast_nonneg (α := ℝ) m)
  have hm : (m:ℝ) ≤ y := Nat.floor_le hy
  norm_num at h
  linarith

theorem log241_precise {p : ℕ} (hp : 241 ≤ p) : 137/25 ≤ log p := by
  have h := LogBounds.partialSum_le_log (t := (241:ℝ)/128) (by norm_num) 2
  norm_num [LogBounds.partialSum,LogBounds.transform,LogBounds.term,Finset.sum_range_succ] at h
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 241)
    (by exact_mod_cast hp : (241:ℝ) ≤ p)
  rw [show (241:ℝ) = 2^7 * (241/128) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at hm
  norm_num at hm
  linarith only [hm,h,LogBounds.log_two_bounds.1]

theorem log45_upper : log 45 ≤ (381:ℝ)/100 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 381/100) 12
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log15_upper : log 15 ≤ (271:ℝ)/100 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 271/100) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log_log_endpoint : log (137/25) ≤ (171:ℝ)/100 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 171/100) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem fifteen_comparison {L u : ℝ} (hL : 137/25 ≤ L) (hu : 15 ≤ u) :
    (-(23:ℝ)/20*u + 23/20 * ((log 45 + 2*log u + log L) / L) +
      1387/1000 * ((23/10)/L + 483/100)) + 2*log u ≤ -9/4 := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have h1 := LongRange.log_linear hu0 (by norm_num : (0:ℝ) < 15)
  have h2 := LongRange.log_linear hL0 (by norm_num : (0:ℝ) < 137/25)
  have h3 : log 45 + 2*log u ≤ 923/100 + 2*(u-15)/15 := by
    linarith only [h1,log45_upper,log15_upper]
  have h4 : log L ≤ 171/100 + (L-137/25)/(137/25) := by
    linarith only [h2,log_log_endpoint]
  have hd : (log 45 + 2*log u + log L)/L ≤ (1094/100 + 2*(u-15)/15)/(137/25) := by
    apply (div_le_iff₀ hL0).mpr
    nlinarith only [h3,h4,hL,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL)]
  have hx : (23/10)/L ≤ (23:ℝ)/10/(137/25) := by rw [div_le_iff₀ hL0]; linarith
  linarith only [hu,hd,hx,h1,log15_upper]

theorem fifteen_level {y u L : ℝ} (hy : 0 < y) (hu : 15 ≤ u)
    (hL : 137/25 ≤ L) (hlog : log y = u*L) :
    1 ≤ level y u L 45 := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hz : 0 < level y u L 45 := by unfold level; positivity
  apply (Real.log_le_log_iff zero_lt_one hz).mp
  rw [Real.log_one, log_level hy hu0 hL0 (by norm_num) hlog]
  linarith only [log45_upper,Real.log_le_sub_one_of_pos hL0,Real.log_le_sub_one_of_pos hu0,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL),hu,hL]

theorem fifteen_loss {p : ℕ} (hp : p.Prime) {y u : ℝ} (hy : 0 < y) (hu : 15 ≤ u)
    (hL : 137/25 ≤ log p) (hlog : log y = u * log p) :
    log (tailLoss p y u 45) + 2*log u ≤ -9/4 := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hs4 : 4 * step (log p) ≤ 1 :=
    by linarith [step_small (show 5 ≤ log p by linarith)]
  unfold tailLoss
  apply (add_le_add_left (log_loss_weighted (by norm_num : (0:ℝ) ≤ 1387/1000) theta_primorial
    hp.one_le (step_pos hL0) hs4 (step_mul hL0) _) _).trans
  rw [log_level hy hu0 hL0 (by norm_num) hlog]
  apply le_trans _ (fifteen_comparison hL hu)
  apply le_of_eq
  unfold step
  field_simp
  ring

theorem fifteen_fraction {u f : ℝ} (hu : 15 ≤ u) (hf : 0 < f)
    (hlog : log f + 2 * log u ≤ -9/4) :
    f < 1 ∧ u^2*f/(1-f) ≤ 107/1000 := by
  have hu0 : 0 < u := by linarith
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/4) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hneg : exp (-(9:ℝ)/4) ≤ 53/500 := by
    rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  have hpow : log (u^2*f) ≤ -(9:ℝ)/4 := by
    rw [log_mul (by positivity) hf.ne', log_pow]
    norm_num
    linarith
  have h : u^2 * f ≤ 53/500 := ((Real.log_le_iff_le_exp (by positivity)).mp hpow).trans hneg
  have huf : 225 * f ≤ u^2 * f := mul_le_mul_of_nonneg_right (by nlinarith) hf.le
  have hf1 : f < 1 := by linarith
  refine ⟨hf1, (div_le_iff₀ (sub_pos.mpr hf1)).mpr ?_⟩
  linarith

/-- Unconditional normalized rough-count bound on the entire uniform tail. -/
theorem fifteen_rough {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p) :
    (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤ 13/100 := by
  have hL := log241_precise hp241
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hf := tailLoss_pos hp y u 45
  obtain ⟨h1,h2⟩ := fifteen_fraction hu hf (fifteen_loss hp hy hu hL hlog)
  apply le_trans _ (by norm_num : (1:ℝ) * (107/1000) + 1/45 ≤ 13/100)
  apply selberg_excess_bound hy hu0 hL0 hf.le h1
    (EulerProduct.alpha_mul_log_le_one p hp.one_le) h2
  have hz := fifteen_level hy hu hL hlog
  have ht : 0 ≤ 4 * step (log p) := mul_nonneg (by norm_num) (step_pos hL0).le
  have h := roughCount_rankin p hy.le hz ht h1
  change (roughCount p y : ℝ) ≤ y * alpha p / (1 - tailLoss p y u 45) +
      (level y u (log p) 45)^2 at h
  rw [level, Real.sq_sqrt (by positivity)] at h
  apply (div_le_iff₀ hy).mpr
  exact h.trans_eq (by ring)

end Arratia.Selberg

