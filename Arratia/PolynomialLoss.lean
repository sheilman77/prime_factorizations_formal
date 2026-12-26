module

public import Arratia.LongRange
public import Arratia.SelbergTail

@[expose] public section

/-! # Explicit unpresieved bound at and beyond the nineteenth power -/

namespace Arratia.LongRange
open Arithmetic Real Selberg

theorem level_lower {y u L : ℝ} (hy : 0 < y) (hu : 19 ≤ u)
    (hL : 5 ≤ L) (hlog : log y = u*L) :
    1 ≤ level y u L 140 := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hz : 0 < level y u L 140 := by unfold level; positivity
  apply (Real.log_le_log_iff zero_lt_one hz).mp
  rw [Real.log_one, log_level hy hu0 hL0 (by norm_num) hlog]
  linarith only [log_140,Real.log_le_sub_one_of_pos hL0,Real.log_le_sub_one_of_pos hu0,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL),hu,hL]

theorem loss_upper {p : ℕ} (hp : p.Prime) {y u : ℝ} (hy : 0 < y) (hu : 19 ≤ u)
    (hL : 5 ≤ log p) (hlog : log y = u * log p) :
    log (tailLoss p y u 140) ≤ -(log 140 + 2 * log u) := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hs4 : 4 * step (log p) ≤ 1 := by linarith [step_small hL]
  unfold tailLoss
  apply (log_loss_weighted (by norm_num : (0:ℝ) ≤ 7/5) elementary_theta hp.one_le
    (step_pos hL0) hs4 (step_mul hL0) _).trans
  rw [log_level hy hu0 hL0 (by norm_num) hlog]
  apply le_trans _ (loss_comparison hL hu)
  apply le_of_eq
  unfold step
  field_simp
  ring

theorem fraction_bound {u f : ℝ} (hu : 19 ≤ u) (hf : 0 < f)
    (hlog : log f ≤ -(log 140 + 2 * log u)) :
    f < 1 ∧ u^2*f/(1-f) ≤ 1/139 := by
  have hu0 : 0 < u := by linarith
  have h : 140 * u^2 * f ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [Real.log_mul (by positivity) hf.ne',Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_one]
    norm_num
    linarith
  have huf : f ≤ u^2 * f := le_mul_of_one_le_left hf.le (by nlinarith)
  have hf1 : f < 1 := by linarith
  refine ⟨hf1, (div_le_iff₀ (sub_pos.mpr hf1)).mpr ?_⟩
  linarith

theorem long_rough {p : ℕ} (hp : p.Prime) {y u : ℝ} (hy : 0 < y) (hu : 19 ≤ u)
    (hL : 5 ≤ log p) (hlog : log y = u * log p) :
    (u ^ 2 * log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤
      1 * (1/139) + 1/140 := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hf := tailLoss_pos hp y u 140
  obtain ⟨h1,h2⟩ := fraction_bound hu hf (loss_upper hp hy hu hL hlog)
  apply selberg_excess_bound hy hu0 hL0 hf.le h1
    (EulerProduct.alpha_mul_log_le_one p hp.one_le) h2
  have hz := level_lower hy hu hL hlog
  have ht : 0 ≤ 4 * step (log p) := mul_nonneg (by norm_num) (step_pos hL0).le
  have h := roughCount_rankin p hy.le hz ht h1
  change (roughCount p y : ℝ) ≤ y * alpha p / (1 - tailLoss p y u 140) +
      (level y u (log p) 140)^2 at h
  rw [level, Real.sq_sqrt (by positivity)] at h
  apply (div_le_iff₀ hy).mpr
  exact h.trans_eq (by ring)

end Arratia.LongRange
