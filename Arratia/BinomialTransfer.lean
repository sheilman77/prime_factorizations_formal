module

public import Arratia.CrudeMertensQuarter

@[expose] public section

/-!
# Using the central binomial coefficient for the transferred mass

The factor n in 4^n < n * centralBinom n costs one prime in the
estimate. It is charged to the same endpoint error as the skipped primes.
-/
namespace Arratia.LongRange

open Arithmetic Real

theorem prime_lower {y : ℝ} (hy : 241 ≤ y) :
    17/25*y ≤ ((primeCount y : ℝ)+1) * log y := by
  let n := ⌊y⌋₊ / 2
  have hfy : 241 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hn : 4 ≤ n := by unfold n; omega
  have hn2 : 2*n ≤ ⌊y⌋₊ := by unfold n; omega
  have hnn : (2*n:ℝ) ≤ y :=
    (show (2*n:ℝ) ≤ ⌊y⌋₊ by exact_mod_cast hn2).trans (Nat.floor_le (by linarith))
  have hnn' : y ≤ 2*n+2 := by
    have hf : (⌊y⌋₊:ℝ) ≤ 2*n+1 := by exact_mod_cast (show ⌊y⌋₊ ≤ 2*n+1 by unfold n; omega)
    linarith [Nat.lt_floor_add_one y]
  have hc : (primesUpTo (2*n)).card ≤ primeCount y := by
    apply Finset.card_le_card
    intro q hq
    exact mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hq).1.trans hn2,(mem_primesUpTo.mp hq).2⟩
  have h1 : (4:ℝ)^n ≤ (2*(n:ℝ)) ^ ((primesUpTo (2*n)).card+1) := by
    have hi : 4^n ≤ (2*n)^((primesUpTo (2*n)).card+1) := by
      rw [pow_succ',Nat.mul_comm (2*n) _]
      exact (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
        (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul (SmallTail.centralBinom_le_pow_primeCount (by omega : 0 < n)) (by omega))
    exact_mod_cast hi
  have h2 : (4:ℝ)^n ≤ y ^ (primeCount y+1) :=
    (h1.trans (pow_le_pow_left₀ (by positivity) hnn _)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right hc 1))
  have h := Real.log_le_log (by positivity) h2
  rw [log_pow,log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow] at h
  push_cast at h
  linarith only [hy,hnn',h,mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.1
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem fifteen_transfer {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 15 ≤ u) (hlog : log y = u * log p) :
    4/25 ≤ (u^2 * log p / y) *
      (log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  have hpR : (241:ℝ) ≤ p := by exact_mod_cast hp241
  have hp0 : (0:ℝ) < p := by linarith
  have hy0 : 0 < y := hp0.trans_le hpy
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log p := by linarith [log_lower hp241]
  have hlogy : 0 < Real.log y := by rw [hlog]; positivity
  have hcount : (17/25)*y / log y - 2 * p ≤ (primeCount y:ℝ) - primeCount p := by
    have hh := (div_le_iff₀ hlogy).mpr (prime_lower (hpR.trans hpy))
    linarith only [hh,count_upper_at_nat p,hpR]
  have hsum := le_trans (mul_le_mul_of_nonneg_left hcount
    (by positivity : 0 ≤ (4:ℝ)/15 / log y))
    (weightedPrimeSum_lower_from_mertens hp hpy
      (fun q _ hq _ => CrudeMertens.lower_four_fifteenths (by omega)))
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (u^2 * log p / y) * log p)
  have hid : (u^2 * log p / y) * log p *
      (4/15 / log y * (17/25*y / log y - 2*p)) =
      4/15 * (17/25) - 8/15 * (u * log p * p / y) := by
    rw [hlog]
    field_simp
    ring
  rw [hid] at hscaled
  have herr := square_endpoint hpR hy0 hu hlog
  have herr' : u * log p * p / y ≤ (1:ℝ)/10000 := by
    apply le_trans _ herr
    apply div_le_div_of_nonneg_right _ hy0.le
    have hLp : log p ≤ (p:ℝ) := by linarith [Real.log_le_sub_one_of_pos hp0]
    have huu : u ≤ u^2 := by nlinarith only [hu]
    calc
      _ ≤ u^2 * p * (p:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul huu hLp hL.le
        (sq_nonneg _)) hp0.le
      _ = _ := by ring
  have htheta : alpha p * log p * thetaBelow p ≤ (p:ℝ)^2 :=
    (mul_le_of_le_one_left (thetaBelow_nonneg p)
      (EulerProduct.alpha_mul_log_le_one p hp.one_le)).trans (SmallTail.thetaBelow_le_square p)
  have htheta' : (u^2 * log p / y) * (alpha p * thetaBelow p) ≤ (1:ℝ)/10000 := by
    apply le_trans _ herr
    convert mul_le_mul_of_nonneg_left htheta (by positivity : 0 ≤ u^2 / y) using 1 <;> ring
  norm_num [orientationConstant]
  linarith only [hscaled,htheta',herr']

end Arratia.LongRange
