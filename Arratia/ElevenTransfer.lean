module

public import Arratia.BinomialTransfer
public import Arratia.SelbergEleven
public import Arratia.SevenTwentieths

@[expose] public section

/-!
# Transferred mass for large prime thresholds

For p ≥ 10^8 the product bound 7/20 and the binomial prime count
give a normalized lower bound of 21/100 already for y ≥ p².
The Selberg upper bounds then yield the master inequality from
the thirteenth power unconditionally and from the eleventh power
under the diagonal Chebyshev estimate.
-/

namespace Arratia.LongRange
open Arithmetic Real

theorem large_count_error {p y u : ℝ} (hp : 100000000 ≤ p)
    (hy : 0 < y) (hu : 2 ≤ u) (hlog : log y = u * log p) :
    u * log p * p / y ≤ (1:ℝ)/1250 := by
  have hp0 : 0 < p := by linarith
  have hL := log_lower_one (by linarith : 4 ≤ p)
  have hLp : log p ≤ p / 5000 := by
    have h : (0:ℝ) < 10000 := by norm_num
    linarith only [log_linear hp0 h, Real.log_le_sub_one_of_pos h,hp]
  have hdecay := normalized_square_decay (k := 2) hp0 hy (by decide)
    (by simpa using hu) hlog (by norm_num; linarith)
  norm_num only [Nat.cast_ofNat] at hdecay
  calc
    _ ≤ u^2 * (p / 5000) * p / y := by
      apply div_le_div_of_nonneg_right _ hy.le
      apply mul_le_mul_of_nonneg_right _ hp0.le
      exact mul_le_mul (by nlinarith only [hu]) hLp (by linarith) (sq_nonneg _)
    _ = u^2 / y * (p^2 / 5000) := by ring
    _ ≤ 4 / p^2 * (p^2 / 5000) :=
      mul_le_mul_of_nonneg_right hdecay (by positivity)
    _ = _ := by field_simp; ring

/-- The transferred mass lower bound also covers the middle range. -/
theorem large_transfer {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 2 ≤ u) (hlog : log y = u * log p) :
    21/100 ≤ (u^2 * log p / y) *
      (log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  have hpR : (100000000:ℝ) ≤ p := by exact_mod_cast hpT
  have hp0 : (0:ℝ) < p := by linarith
  have hy0 : 0 < y := hp0.trans_le hpy
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log p := by linarith [Selberg.log_cutoff_lower hpR]
  have hlogy : 0 < Real.log y := by rw [hlog]; positivity
  have hcount : (17/25)*y / log y - 2 * p ≤ (primeCount y:ℝ) - primeCount p := by
    have hh := (div_le_iff₀ hlogy).mpr (prime_lower (by linarith : 241 ≤ y))
    linarith only [hh,count_upper_at_nat p,hpR]
  have hsum := le_trans (mul_le_mul_of_nonneg_left hcount
    (by positivity : 0 ≤ (7:ℝ)/20 / log y))
    (weightedPrimeSum_lower_from_mertens hp hpy
      (fun q _ hq _ => CrudeMertens.lower_seven_twentieths (by omega)))
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (u^2 * log p / y) * log p)
  have hid : (u^2 * log p / y) * log p *
      (7/20 / log y * (17/25*y / log y - 2*p)) =
      7/20 * (17/25) - 7/10 * (u * log p * p / y) := by
    rw [hlog]
    field_simp
    ring
  rw [hid] at hscaled
  have htheta : alpha p * log p * thetaBelow p ≤ (1387:ℝ)/1000*p := by
    apply (mul_le_of_le_one_left (thetaBelow_nonneg p)
      (EulerProduct.alpha_mul_log_le_one p hp.one_le)).trans
    have hs := theta_split hp (le_refl (p:ℝ))
    simp only [largerPrimes_self, Finset.sum_empty, add_zero] at hs
    linarith only [hs, hL, Selberg.theta_primorial p hp0.le]
  have htheta' : (u^2 * log p / y) * (alpha p * thetaBelow p) ≤
      (1387:ℝ)/1000 * (u^2 * p / y) := by
    convert mul_le_mul_of_nonneg_left htheta (by positivity : 0 ≤ u^2 / y) using 1 <;> ring
  norm_num [orientationConstant]
  linarith only [hscaled, htheta', middle_endpoint_error hpR hy0 hu hlog,
    large_count_error hpR hy0 hu hlog]

theorem eleven_transfer {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 11 ≤ u) (hlog : log y = u * log p) :
    21/100 ≤ (u^2 * log p / y) *
      (log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) :=
  large_transfer hp hpT hpy (by linarith) hlog

theorem master_eleven {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 11 ≤ u) (hlog : log y = u * log p)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ orientationConstant*x) :
    Master p y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by exact_mod_cast hp.pos) hpy
  have hL : 0 < log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  exact master_of_scaled_bounds (by positivity) le_rfl
    (Selberg.eleven_rough hp hpT hy0 hu hlog htheta) (eleven_transfer hp hpT hpy hu hlog)

theorem master_thirteen {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 13 ≤ u) (hlog : log y = u * log p) :
    Master p y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by exact_mod_cast hp.pos) hpy
  have hL : 0 < log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  exact master_of_scaled_bounds (by positivity) (by norm_num)
    (Selberg.thirteen_rough hp hpT hy0 hu hlog) (large_transfer hp hpT hpy (by linarith) hlog)

end Arratia.LongRange
