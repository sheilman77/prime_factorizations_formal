module

public import Arratia.SelbergFifteen

@[expose] public section

/-!
# Large thresholds with shorter tails

The same finite sieve at p ≥ 10^8 works above the thirteenth power
with the elementary primorial bound. Above the eleventh power, the
Chebyshev coefficient 11/10 provided by the diagonal suffices.
-/

namespace Arratia.Selberg
open Arithmetic Real

theorem log80_upper : log 80 ≤ (22:ℝ)/5 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 22/5) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log11_upper : log 11 ≤ (12:ℝ)/5 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 12/5) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log13_upper : log 13 ≤ (257:ℝ)/100 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 257/100) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem large_level_80 {y u L : ℝ} (hy : 0 < y) (hu : 11 ≤ u)
    (hL : 92/5 ≤ L) (hlog : log y = u*L) :
    1 ≤ level y u L 80 := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hz : 0 < level y u L 80 := by unfold level; positivity
  apply (Real.log_le_log_iff zero_lt_one hz).mp
  rw [Real.log_one, log_level hy hu0 hL0 (by norm_num) hlog]
  linarith only [log80_upper,Real.log_le_sub_one_of_pos hL0,Real.log_le_sub_one_of_pos hu0,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL),hu,hL]

theorem large_80_loss_bound {p : ℕ} (hp : p.Prime) {y u C : ℝ}
    (hy : 0 < y) (hu : 11 ≤ u) (hL : 92/5 ≤ log p)
    (hlog : log y = u * log p) (hC : 0 ≤ C)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ C*x) :
    log (tailLoss p y u 80) + 2*log u ≤
      -(23:ℝ)/20*u + 1/16*(22/5 + 2*log u) + 23/125 + C*(1/8 + 483/100) + 2*log u := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hs := step_large hL
  have hs4 : 4 * step (log p) ≤ 1 := by linarith
  have hs0 := step_pos hL0
  have hm := step_mul hL0
  have hmu := congrArg (fun x => x * u) hm
  have h₁ := mul_le_mul_of_nonneg_left log80_upper hs0.le
  have h₂ := mul_le_mul_of_nonneg_left (log_large_upper hL) hs0.le
  have h₃ := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : 1 ≤ u))
  have h₄ := mul_le_mul_of_nonneg_left hs hC
  unfold tailLoss
  apply (add_le_add_left (log_loss_weighted hC htheta hp.one_le
    hs0 hs4 hm _) _).trans
  rw [log_level hy hu0 hL0 (by norm_num) hlog]
  linarith only [hmu,hm,h₁,h₂,h₃,h₄,hs]

theorem eleven_80_loss {p : ℕ} (hp : p.Prime) {y u : ℝ}
    (hy : 0 < y) (hu : 11 ≤ u) (hL : 92/5 ≤ log p) (hlog : log y = u * log p)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ orientationConstant*x) :
    log (tailLoss p y u 80) + 2*log u ≤ -(163:ℝ)/100 := by
  apply (large_80_loss_bound hp hy hu hL hlog (by norm_num [orientationConstant]) htheta).trans
  have h₁ := LongRange.log_linear (by linarith : 0 < u) (by norm_num : (0:ℝ) < 11)
  unfold orientationConstant
  linarith only [h₁,log11_upper,hu]

theorem thirteen_80_loss {p : ℕ} (hp : p.Prime) {y u : ℝ}
    (hy : 0 < y) (hu : 13 ≤ u) (hL : 92/5 ≤ log p) (hlog : log y = u * log p) :
    log (tailLoss p y u 80) + 2*log u ≤ -(43:ℝ)/20 := by
  apply (large_80_loss_bound hp hy (by linarith) hL hlog (by norm_num : (0:ℝ) ≤ 1387/1000)
    theta_primorial).trans
  have h₁ := LongRange.log_linear (by linarith : 0 < u) (by norm_num : (0:ℝ) < 13)
  linarith only [h₁,log13_upper,hu]

theorem exp_neg_eleven : exp (-(163:ℝ)/100) ≤ 49/250 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 163/100) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem exp_neg_thirteen : exp (-(43:ℝ)/20) ≤ 583/5000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 43/20) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem large_80_rough {p : ℕ} (hp : p.Prime) {y u b k : ℝ}
    (hy : 0 < y) (hu : 11 ≤ u) (hL : 92/5 ≤ log p) (hlog : log y = u * log p)
    (hlogf : log (tailLoss p y u 80) + 2*log u ≤ b) (hk : 0 ≤ k)
    (hexp : exp b ≤ k * (1 - 1/500)) (hk' : k ≤ 1/5) :
    (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤ k + 1/80 := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  let f := tailLoss p y u 80
  have hf : 0 < f := tailLoss_pos hp y u 80
  have hpow : log (u^2*f) ≤ b := by
    rw [log_mul (by positivity) hf.ne', log_pow]
    norm_num
    change log f + 2*log u ≤ b at hlogf
    linarith
  have h := ((Real.log_le_iff_le_exp (by positivity)).mp hpow).trans hexp
  have huf : 121 * f ≤ u^2 * f := mul_le_mul_of_nonneg_right (by nlinarith) hf.le
  have hfsmall : f ≤ 1/500 := by linarith only [h,huf,hk']
  have h1 : f < 1 := by linarith
  have h2 : u^2*f/(1-f) ≤ k := (div_le_iff₀ (sub_pos.mpr h1)).mpr
    (h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hfsmall 1) hk))
  rw [← one_mul k]
  apply selberg_excess_bound hy hu0 hL0 hf.le h1
    (EulerProduct.alpha_mul_log_le_one p hp.one_le) h2
  have hz := large_level_80 hy hu hL hlog
  have ht : 0 ≤ 4 * step (log p) := mul_nonneg (by norm_num) (step_pos hL0).le
  have hrough := roughCount_rankin p hy.le hz ht h1
  change (roughCount p y : ℝ) ≤ y * alpha p / (1 - f) +
      (level y u (log p) 80)^2 at hrough
  rw [level, Real.sq_sqrt (by positivity)] at hrough
  apply (div_le_iff₀ hy).mpr
  exact hrough.trans_eq (by ring)

/-- The diagonal Chebyshev bound suffices for the rough-count side
at and above the eleventh power for large prime thresholds. -/
theorem eleven_rough {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 11 ≤ u) (hlog : Real.log y = u * Real.log p)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ orientationConstant*x) :
    (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤ 21/100 := by
  have hL := log_cutoff_lower (x := (p:ℝ)) (by exact_mod_cast hpT)
  apply le_trans _ (by norm_num : (197:ℝ)/1000 + 1/80 ≤ 21/100)
  exact large_80_rough hp hy hu hL hlog (eleven_80_loss hp hy hu hL hlog htheta)
    (by norm_num) (exp_neg_eleven.trans (by norm_num)) (by norm_num)

/-- Unconditional large-prime rough-count bound above the thirteenth power. -/
theorem thirteen_rough {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 13 ≤ u) (hlog : Real.log y = u * Real.log p) :
    (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤ 13/100 := by
  have hL := log_cutoff_lower (x := (p:ℝ)) (by exact_mod_cast hpT)
  apply le_trans _ (by norm_num : (117:ℝ)/1000 + 1/80 ≤ 13/100)
  exact large_80_rough hp hy (by linarith) hL hlog (thirteen_80_loss hp hy hu hL hlog)
    (by norm_num) (exp_neg_thirteen.trans (by norm_num)) (by norm_num)

end Arratia.Selberg

