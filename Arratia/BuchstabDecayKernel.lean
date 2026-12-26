module

public import Arratia.BuchstabKernels
public import Arratia.LogBounds

@[expose] public section

/-! # A decreasing weight for discrepancy propagation -/
namespace Arratia.Buchstab.Decay
open Arithmetic Real

noncomputable def f (L t : ℝ) := (log t)^2/(t*(L-log t)^4)
noncomputable def F (L t : ℝ) := (log t)^3/(3*L*(L-log t)^3)

theorem log59 : 4 ≤ log 59 := by
  have h := LogBounds.partialSum_le_log (by norm_num : (1:ℝ) ≤ 59/32) 3
  norm_num [LogBounds.partialSum,LogBounds.term,LogBounds.transform,Finset.sum_range_succ] at h
  rw [log_div (by norm_num) (by norm_num),show (32:ℝ) = 2^5 by norm_num,log_pow] at h
  norm_num at h
  linarith only [h,LogBounds.log_two_bounds.1]

theorem log601 {t : ℝ} (ht : 601 ≤ t) : 6 ≤ log t := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^9) (show (2:ℝ)^9 ≤ t by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith only [h,LogBounds.log_two_bounds.1]

theorem deriv_F {L t : ℝ} (ht : 0 < t) (ha : 0 < log t) (hb : 0 < L-log t) :
    HasDerivAt (F L) (f L t) t := by
  have hL : 0 < L := by linarith
  have hd := hasDerivAt_log ht.ne'
  have hh := (hd.pow 3).div (((hd.const_sub L).pow 3).const_mul (3*L))
    (by simpa only [Pi.pow_apply] using (show 3*L*(L-log t)^3 ≠ 0 by positivity))
  unfold F f
  convert hh using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem ratio_log {x y : ℝ} (h : 0 < x) (hle : x ≤ y) :
    x * (log y - log x) ≤ y - x := by
  have hl := log_le_sub_one_of_pos (div_pos (h.trans_le hle) h)
  rw [log_div (h.trans_le hle).ne' h.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ h.ne',mul_one] at hh
  exact hh

theorem good {L p : ℝ} (_hp : 59 ≤ p) (hd : 8 ≤ L-log p) :
    GoodWeight 59 p (f L) (F L) := by
  have ha : ∀ t, 59 ≤ t → 4 ≤ log t :=
    fun _ h => log59.trans (log_le_log (by norm_num) h)
  have hb : ∀ t, 59 ≤ t → t ≤ p → 8 ≤ L-log t :=
    fun _ h h' => hd.trans (sub_le_sub_left (log_le_log (by linarith) h') L)
  apply of_deriv
  · intro t ht ht'
    have ht0 : 0 < t := by linarith
    unfold f
    positivity
  · intro s t hs hst ht
    have hs0 : 0 < s := by linarith
    have ht0 := hs0.trans_le hst
    have hst' := log_le_log hs0 hst
    have h1 := ha s hs
    have h2 := hb t (hs.trans hst) ht
    have hs' : 0 < log s := by linarith
    have ht' : 0 < log t := by linarith
    have hds : 0 < L-log s := by linarith
    have hdt : 0 < L-log t := by linarith
    have hm := sub_le_sub_left hst' L
    have ha' := (mul_le_mul_of_nonneg_right h1
      (sub_nonneg.mpr (log_le_log hs' hst'))).trans (ratio_log hs' hst')
    have hb' := (mul_le_mul_of_nonneg_right h2
      (sub_nonneg.mpr (log_le_log hdt hm))).trans (ratio_log hdt hm)
    unfold f
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul ht0.ne' (by positivity),log_mul hs0.ne' (by positivity),
      log_pow,log_pow,log_pow,log_pow]
    norm_num
    linarith only [ha',hb']
  · intro t ht ht'
    exact deriv_F (by linarith) (by linarith [ha t ht]) (by linarith [hb t ht ht'])

end Arratia.Buchstab.Decay
