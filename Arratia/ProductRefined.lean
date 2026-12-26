module

public import Arratia.ProductSharp
public import Arratia.ProductThetaSeed
public import Arratia.ProductTransfer

@[expose] public section

/-! # Derive the refined Mertens lower bound from a one-sided theta bound -/

namespace Arratia.Product
open Arithmetic Real

theorem base_log : (114958:ℝ)/10000 ≤ log 98304 := by
  have h := LogBounds.partialSum_le_log (t:=3/2) (by norm_num) 4
  norm_num [LogBounds.partialSum,LogBounds.term,LogBounds.transform,Finset.sum_range_succ] at h
  have ht : log 98304 = log (3/2) + 16 * log 2 := by
    rw [show (98304:ℝ) = (3/2)*2^16 by norm_num,
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  linarith only [ht,h,LogBounds.log_two_bounds.1]

theorem base_alpha : (4882821:ℝ)/100000000 ≤ alpha (98304+1) := by
  rw [alpha_succ,if_neg (by norm_num : ¬ Nat.Prime 98304)]
  have ha := (extended_rows initial_valid).1.1
  norm_num [Grid.D] at ha
  linarith only [ha]

theorem score_correction :
    (1:ℝ)/10 * ((log 98304)^2)⁻¹ + slack 98304 + 1/98304 ≤ 1/800 := by
  have hl := base_log
  have h0 : 0 < log 98304 := by linarith
  have h2 : ((log 98304)^2)⁻¹ ≤ ((114958/10000:ℝ)^2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).mpr (pow_le_pow_left₀ (by norm_num) hl _)
  have hw : weight 98304 ≤ 1/(98304*(114958/10000)) :=
    one_div_le_one_div_of_le (by norm_num) (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hb : majorant 98304 ≤ 98453 := by
    unfold majorant
    linarith only [h2]
  have hs : slack 98304 ≤ (98453-97922) * (1/(98304*(114958/10000))) := by
    unfold slack
    simp only [Nat.cast_ofNat]
    exact mul_le_mul (sub_le_sub hb initial_theta) hw (weight_pos (by norm_num)).le (by norm_num)
  linarith only [hs,h2]

theorem initial_score : log middleAlphaLower ≤ score 98304 := by
  have ha : 0 < alpha (98304+1) := alpha_pos _
  have hl := base_log
  have h0 : 0 < log 98304 := by linarith
  have ha0 : 0 < middleAlphaLower := by norm_num [middleAlphaLower]
  have hm := mul_le_mul base_alpha hl (by norm_num) ha.le
  have hsmall : middleAlphaLower/(alpha (98304+1) * log 98304) ≤ 1 - 1/800 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num))
    norm_num [middleAlphaLower]
  have hh := log_le_sub_one_of_pos
    (div_pos ha0 (mul_pos ha h0))
  rw [log_div ha0.ne' (mul_pos ha h0).ne',log_mul ha.ne' h0.ne'] at hh
  unfold score integral
  simp only [Nat.cast_ofNat]
  linarith only [hsmall,hh,score_correction]

theorem refined_lower (ht : ThetaUpper) {q : ℕ} (hq : 98304 < q) :
    middleAlphaLower ≤ alpha q * log q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hn : (1:ℝ) < (n+1:ℕ) := by exact_mod_cast (by omega : 1 < n+1)
  exact (log_le_log_iff (by norm_num [middleAlphaLower])
    (mul_pos (alpha_pos _) (log_pos hn))).mp (initial_score.trans (score_bound ht (by omega)))

theorem middle_of_theta (ht : ThetaUpper) {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    (hm : p^2 ≤ m) {u : ℝ} (hu2 : 2 ≤ u) (hu9 : u ≤ 9) (hlog : log m = u * log p)
    (hroughFirst : u ≤ 3 → log p * (roughCount p m : ℝ) / m ≤ (71 : ℝ) / 125)
    (hroughSecond : 3 ≤ u → log p * (roughCount p m : ℝ) / m ≤ (5663 : ℝ) / 10000) :
    Master p m :=
  middle hp hpT hm hu2 hu9 hlog (fun q _ _ => refined_lower ht (by omega)) hroughFirst hroughSecond

end Arratia.Product
