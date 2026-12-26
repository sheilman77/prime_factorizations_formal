module

public import Arratia.CrudeMertens
public import Arratia.LongRange
public import Arratia.SmallTail

@[expose] public section

/-!
# A lower bound on the transferred mass for large logarithmic ratio

The prime sum uses the elementary Euler-product and central binomial
estimates. The losses from the lower endpoint are absorbed by normalized
quadratic decay.
-/

namespace Arratia.LongRange

open Arratia.Arithmetic

theorem square_endpoint {p y u : ℝ} (hp : 241 ≤ p) (hy : 0 < y)
    (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p) :
    u ^ 2 * p^2 / y ≤ (1:ℝ)/10000 := by
  have hp0 : 0 < p := by linarith
  have hhalf := log_lower_half (by linarith : 2 ≤ p)
  have hdecay := normalized_square_decay (k := 15) hp0 hy (by decide) (by simpa using hu)
    hlog (by norm_num; linarith)
  have hscaled := mul_le_mul_of_nonneg_right hdecay (sq_nonneg p)
  norm_num only [Nat.cast_ofNat] at hscaled
  have hid : ((225 : ℝ) / p ^ 15) * p^2 = 225 / p ^ 13 := by field_simp
  rw [hid] at hscaled
  have hpow : (241 : ℝ) ^ 13 ≤ p ^ 13 := pow_le_pow_left₀ (by norm_num) hp 13
  have hbound := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 225)
    (by norm_num : (0 : ℝ) < 241 ^ 13) hpow
  calc
    u ^ 2 * p^2 / y = (u ^ 2 / y) * p^2 := by ring
    _ ≤ 225 / p ^ 13 := hscaled
    _ ≤ 225 / 241 ^ 13 := hbound
    _ ≤ 1 / 10000 := by norm_num

theorem count_upper_at_nat (p : ℕ) : (primeCount p:ℝ) ≤ p := by
  have h : primeCount p ≤ p := by
    unfold primeCount
    rw [Nat.floor_natCast]
    calc
      _ ≤ (Finset.Icc 1 p).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hqp,hprime⟩ := mem_primesUpTo.mp hq
        exact Finset.mem_Icc.mpr ⟨hprime.one_le,hqp⟩
      _ = _ := by simp
  exact_mod_cast h

theorem transfer_from_elementary_product {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y u a : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p)
    (ha : 0 ≤ a) (hprod : ∀ q : ℕ, p < q → a ≤ alpha q * Real.log q) :
    (a/3 - (a+1)/10000) / orientationConstant ≤
      (u^2 * Real.log p / y) * (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  have hpR : (241:ℝ) ≤ p := by exact_mod_cast hp241
  have hp0 : (0:ℝ) < p := by linarith
  have hy0 : 0 < y := hp0.trans_le hpy
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log p := by linarith [log_lower hp241]
  have hlogy : 0 < Real.log y := by rw [hlog]; positivity
  have hcount : y / (3 * Real.log y) ≤ (primeCount y:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [count_lower (hpR.trans hpy)]
  have hsum := le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hcount (count_upper_at_nat p)) (by positivity : 0 ≤ a / Real.log y))
    (weightedPrimeSum_lower_from_mertens hp hpy (fun q _ hq _ => hprod q hq))
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (u^2 * Real.log p / y) * Real.log p)
  have hid : (u^2 * Real.log p / y) * Real.log p *
      (a / Real.log y * (y / (3 * Real.log y) - p)) =
      a / 3 - a * (u * Real.log p * p / y) := by
    rw [hlog]
    field_simp
  rw [hid] at hscaled
  have herr := square_endpoint hpR hy0 hu hlog
  have herr' : u * Real.log p * p / y ≤ (1:ℝ)/10000 := by
    apply le_trans _ herr
    apply div_le_div_of_nonneg_right _ hy0.le
    have hLp : Real.log p ≤ (p:ℝ) := by linarith [Real.log_le_sub_one_of_pos hp0]
    have huu : u ≤ u^2 := by nlinarith only [hu]
    calc
      _ ≤ u^2 * p * (p:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul huu hLp hL.le
        (sq_nonneg _)) hp0.le
      _ = _ := by ring
  have htheta : alpha p * Real.log p * thetaBelow p ≤ (p:ℝ)^2 := by
    exact (mul_le_of_le_one_left (thetaBelow_nonneg p)
      (EulerProduct.alpha_mul_log_le_one p hp.one_le)).trans (SmallTail.thetaBelow_le_square p)
  have htheta' : (u^2 * Real.log p / y) * (alpha p * thetaBelow p) ≤ (1:ℝ)/10000 := by
    apply le_trans _ herr
    convert mul_le_mul_of_nonneg_left htheta (by positivity : 0 ≤ u^2 / y) using 1 <;> ring
  apply (div_le_iff₀ (by norm_num [orientationConstant])).mpr
  generalize hC : orientationConstant = C
  have hC0 : C ≠ 0 := by rw [← hC]; norm_num [orientationConstant]
  have heq : (u^2 * Real.log p / y) * (Real.log p / C * weightedPrimeSum p y -
      alpha p / C * thetaBelow p) * C =
      (u^2 * Real.log p / y) * (Real.log p * weightedPrimeSum p y - alpha p * thetaBelow p) := by
    field_simp
  rw [heq]
  linarith only [hscaled, htheta', mul_le_mul_of_nonneg_left herr' ha]

theorem transfer_lower {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 19 ≤ u) (hlog : Real.log y = u * Real.log p) :
    (3:ℝ)/200 ≤ (u^2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  apply le_trans _ (transfer_from_elementary_product hp hp241 hpy (by linarith : 15 ≤ u)
    hlog (by norm_num : (0:ℝ) ≤ 1/18)
    (fun q hq => CrudeMertens.lower_eighteen (by omega)))
  norm_num [orientationConstant]

end Arratia.LongRange
