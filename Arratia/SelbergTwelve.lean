module

public import Arratia.ElevenTransfer

@[expose] public section

/-!
# Unconditional master inequality above the twelfth power for large primes

Subtracting 7/(8x) from the weighted Abel kernel leaves a decreasing
nonnegative function at each of the five exponents. The factorial
estimate for the removed part gives a gain of 1/2 in the log-loss.
-/

namespace Arratia.Selberg
open Arithmetic Real

theorem corrected_antitone {x y s : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    kernel y s - 7/8 / y ≤ kernel x s - 7/8 / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hc := exp_chord hs (by linarith : s ≤ 1) (log y - log x)
  rw [mul_sub, exp_sub, exp_sub, exp_log hx0, exp_log hy0] at hc
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (exp_pos _)).mp hc) hx0.le
  have h' : (1-s+s*(y/x))*exp (s*log x)*x =
      (x + s*(y-x))*exp (s*log x) := by field_simp; ring
  rw [h'] at h
  have hp := Real.one_le_exp_iff.mpr (mul_nonneg hs (Real.log_nonneg hx))
  have hq : 7/8 ≤ (1-s)*exp (s*log x) := by
    linarith only [hs',mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1-s)]
  unfold kernel power
  rw [← sub_div, ← sub_div, div_le_div_iff₀ hy0 hx0]
  linarith only [h,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hxy)]

theorem corrected_abel {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/8)
    (n : ℕ) (hn : 1 ≤ n) :
    primeSum n s - 7/8 * primeSum n 0 +
      (1387/1000*n - theta n) * (kernel n s - 7/8 / n) ≤
    1387/1000 * (1 + primitive n s - 7/8 * (log n + 1/n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp : primesUpTo 1 = ∅ := by decide
    norm_num [primeSum, hp, theta, primitive, kernel, power]
  | succ n hn ih =>
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : (0 : ℝ) < n+1 := by positivity
    have hk := corrected_antitone hnr (le_add_of_nonneg_right zero_le_one) hs hs'
    have ha := mul_le_mul_of_nonneg_left hk
      (sub_nonneg.mpr (theta_primorial n (Nat.cast_nonneg _)))
    have hb := kernel_primitive_step hn0 hs (by linarith)
    have hc := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
    rw [Real.log_div hn1.ne' hn0.ne', add_div, div_self hn0.ne'] at hc
    rw [primeSum_succ, primeSum_succ, Nat.cast_succ,
      show kernel (n+1) 0 = 1 / ((n:ℝ)+1) by simp [kernel,power]]
    have heq (x : ℝ) : 7/8 / x = 7/8 * (1/x) := by ring
    simp only [heq] at ih ha ⊢
    linarith only [ih,ha,hb,hc]

theorem corrected_primeSum {p : ℕ} (hp : 1 ≤ p) (hL : 92/5 ≤ log p)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    primeSum p s + 7/32 * log p ≤ 1387/1000 * (1 + primitive p s) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hlog : log ((p:ℝ)+1) ≤ log p + 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < (p:ℝ)+1 by positivity) hp0)
    rw [log_div (by positivity) hp0.ne', add_div, div_self hp0.ne'] at h
    linarith only [h, (div_le_iff₀ hp0).mpr (by linarith : (1:ℝ) ≤ 1*p)]
  have h₀ : primeSum p 0 ≤ log ((p:ℝ)+1) + 7/5 := by
    simpa only [primeSum, kernel, power, zero_mul, exp_zero, ← mul_div_assoc, mul_one,
      primesUpTo, primesBelow, Nat.cast_succ] using
      CrudeMertens.sharper_log_prime_sum (Nat.succ_pos p)
  have hk : 0 ≤ kernel p s - 7/8 / p := by
    unfold kernel power
    rw [← sub_div]
    have he := Real.one_le_exp_iff.mpr (mul_nonneg hs (Real.log_nonneg hp1))
    exact div_nonneg (by linarith) hp0.le
  have h := mul_nonneg (sub_nonneg.mpr (theta_primorial p hp0.le)) hk
  linarith only [h₀,hlog,hL,h,corrected_abel hs hs' p hp,one_div_nonneg.mpr hp0.le]

theorem corrected_step
    {p : ℕ} (hp : 1 ≤ p) (hbig : 92/5 ≤ log p) {h : ℝ} (hh : 0 < h) (hh4 : 4*h ≤ 1/8)
    (hL : h * log p = 23/40) {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    (k : ℝ) * h * (primeSum p (k*h) + 7/32 * log p) ≤
      (1387:ℝ)/1000 * (k*h + ((89 : ℝ)/50)^k - 1) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkh := mul_pos hkR hh
  have hk4R : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hkh1 := (mul_le_mul_of_nonneg_right hk4R hh.le).trans hh4
  have hbound := mul_le_mul_of_nonneg_left (corrected_primeSum hp hbig hkh.le hkh1) hkh.le
  rw [primitive, if_neg hkh.ne'] at hbound
  have hexp : power p (k*h) ≤ ((89 : ℝ)/50)^k := by
    rw [power, mul_assoc, hL, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_panel_bound _
  calc
    _ ≤ _ := hbound
    _ = (1387:ℝ)/1000 * (k*h + power p (k*h) - 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (add_le_add_right hexp _) 1) (by norm_num)

theorem corrected_loss
    {p : ℕ} (hp : 1 ≤ p) (hbig : 92/5 ≤ log p) {h : ℝ} (hh : 0 < h) (hh4 : 4*h ≤ 1/8)
    (hL : h * log p = 23/40) (z : ℝ) :
    log (loss p z (4*h)) ≤ -(4*h) * log z + (1387:ℝ)/1000 * (4*h + 483/100) - 1/2 := by
  apply (log_loss_panels p z hh.le).trans
  rw [add_sub_assoc]
  apply add_le_add_right
  have h₀ := mul_le_mul_of_nonneg_left (corrected_primeSum hp hbig
    (le_refl (0 : ℝ)) (by norm_num)) hh.le
  rw [primitive, if_pos rfl] at h₀
  have h₁ := corrected_step hp hbig hh hh4 hL (k := 1) le_rfl (by decide)
  have h₂ := corrected_step hp hbig hh hh4 hL (k := 2) (by decide) (by decide)
  have h₃ := corrected_step hp hbig hh hh4 hL (k := 3) (by decide) (by decide)
  have h₄ := corrected_step hp hbig hh hh4 hL (k := 4) (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  linarith only [hL, h₀,h₁,h₂,h₃,h₄]

theorem twelve_loss_bound {p : ℕ} (hp : p.Prime) {y u : ℝ}
    (hy : 0 < y) (hu : 12 ≤ u) (hL : 92/5 ≤ log p)
    (hlog : log y = u * log p) :
    log (tailLoss p y u 80) + 2*log u ≤
      -(23:ℝ)/20*u + 1/16*(22/5 + 2*log u) + 23/125 + 1387/1000*(1/8 + 483/100) - 1/2 + 2*log u := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hs := step_large hL
  have hs4 : 4 * step (log p) ≤ 1/8 := by linarith
  have hs0 := step_pos hL0
  have hm := step_mul hL0
  have hmu := congrArg (fun x => x * u) hm
  have h₁ := mul_le_mul_of_nonneg_left log80_upper hs0.le
  have h₂ := mul_le_mul_of_nonneg_left (log_large_upper hL) hs0.le
  have h₃ := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : 1 ≤ u))
  unfold tailLoss
  apply (add_le_add_left (corrected_loss hp.one_le hL
    hs0 hs4 hm _) _).trans
  rw [log_level hy hu0 hL0 (by norm_num) hlog]
  linarith only [hmu,hm,h₁,h₂,h₃,hs]

theorem log12_upper : log 12 ≤ (249:ℝ)/100 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 249/100) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem twelve_80_loss {p : ℕ} (hp : p.Prime) {y u : ℝ}
    (hy : 0 < y) (hu : 12 ≤ u) (hL : 92/5 ≤ log p) (hlog : log y = u * log p) :
    log (tailLoss p y u 80) + 2*log u ≤ -(163:ℝ)/100 := by
  apply (twelve_loss_bound hp hy hu hL hlog).trans
  have h₁ := LongRange.log_linear (by linarith : 0 < u) (by norm_num : (0:ℝ) < 12)
  linarith only [h₁,log12_upper,hu]

theorem twelve_rough {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 12 ≤ u) (hlog : Real.log y = u * Real.log p) :
    (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤ 21/100 := by
  have hL := log_cutoff_lower (x := (p:ℝ)) (by exact_mod_cast hpT)
  apply le_trans _ (by norm_num : (197:ℝ)/1000 + 1/80 ≤ 21/100)
  exact large_80_rough hp hy (by linarith) hL hlog (twelve_80_loss hp hy hu hL hlog)
    (by norm_num) (exp_neg_eleven.trans (by norm_num)) (by norm_num)

end Arratia.Selberg

namespace Arratia.LongRange
open Arithmetic Real

theorem master_twelve {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 12 ≤ u) (hlog : log y = u * log p) :
    Master p y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by exact_mod_cast hp.pos) hpy
  have hL : 0 < log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  exact master_of_scaled_bounds (by positivity) (by norm_num)
    (Selberg.twelve_rough hp hpT hy0 hu hlog) (large_transfer hp hpT hpy (by linarith) hlog)

end Arratia.LongRange
