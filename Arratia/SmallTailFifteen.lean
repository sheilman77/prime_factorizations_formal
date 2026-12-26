module

public import Arratia.CrudeMertensQuarter
public import Arratia.ThetaSmall

@[expose] public section

/-!
# Smaller cutoff for the elementary finite-prime tail

At the fixed endpoint M = p^8 for p < 241, every prime up to M carries
weight at least 1/180. This makes the central binomial count strong
enough to absorb the complete inclusion-exclusion error.
-/

namespace Arratia.SmallTail

open Arratia.Arithmetic

theorem lower_180 {q : ℕ} (hq : q.Prime) (hlog : Real.log q ≤ 48) :
    1 ≤ 180 * alpha q := by
  have ha := alpha_nonneg q
  by_cases h : 241 ≤ q
  · have h1 := CrudeMertens.lower_four_fifteenths h
    linarith only [h1, mul_le_mul_of_nonneg_left hlog ha]
  by_cases h4 : 4 ≤ q
  · have h1 := CrudeMertens.lower_ten h4
    have h2 := (Real.log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < q)
      (by exact_mod_cast (show q ≤ 241 by omega) : (q:ℝ) ≤ 241)).trans log_241_lt_six.le
    linarith only [h1, ha, mul_le_mul_of_nonneg_left h2 ha]
  have hq2 := hq.two_le
  rcases (show q = 2 ∨ q = 3 by omega) with rfl | rfl <;>
    norm_num [SmallPrimes.alpha_two, SmallPrimes.alpha_three]

theorem weighted_lower_180 {p M : ℕ} {y : ℝ} (hm : 241 ≤ (M:ℝ))
    (hl : Real.log M ≤ 48) (hy : (M:ℝ) ≤ y) :
    (M:ℝ) ≤ 25920 * (weightedPrimeSum p y + p) := by
  have hc : (primeCount (M:ℝ) : ℝ) ≤ 180 * (weightedPrimeSum p y + p) := by
    calc
      _ = (∑ _q ∈ primesUpTo M, (1:ℝ)) := by simp [primeCount]
      _ ≤ ∑ q ∈ primesUpTo M, 180 * alpha q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqM, hq'⟩ := mem_primesUpTo.mp hq
        exact lower_180 hq' ((Real.log_le_log
          (by exact_mod_cast hq'.pos) (by exact_mod_cast hqM)).trans hl)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (alpha_sum_le hy) (by norm_num)
  have h1 := LongRange.count_lower hm
  have h2 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (primeCount (M:ℝ)))
  linarith only [hc, h1, h2]

theorem master_small_eight {p : ℕ} (hl : 43 ≤ p) (hh : p < 241)
    {y : ℝ} (hy : (p:ℝ)^8 ≤ y) : Master p y := by
  have hp : (43:ℝ) ≤ p := by exact_mod_cast hl
  have hm : (241:ℝ) ≤ ((p^8 : ℕ) : ℝ) := by
    push_cast
    exact le_trans (by norm_num : (241:ℝ) ≤ 43^8) (pow_le_pow_left₀ (by norm_num) hp 8)
  have hlog : Real.log ((p^8 : ℕ) : ℝ) ≤ 48 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    have h := Real.log_le_log (by linarith : (0:ℝ) < p)
      (by exact_mod_cast hh.le : (p:ℝ) ≤ 241)
    linarith [log_241_lt_six]
  have hws := weighted_lower_180 (p := p) hm hlog (by simpa using hy : ((p^8 : ℕ):ℝ) ≤ y)
  rw [Nat.cast_pow] at hws
  have hm' : (1024:ℝ) * (2 ^ (primesBelow p).card + (p:ℝ)^2 + p) ≤ (p:ℝ)^8 := by
    exact_mod_cast small_tail_margin (by omega : 7 ≤ p) hh
  have hmul : (1000000:ℝ) * (p:ℝ)^2 ≤ (p:ℝ)^8 := by
    rw [show 8 = 6 + 2 by decide, pow_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_trans (by norm_num : (1000000:ℝ) ≤ 43^6)
      (pow_le_pow_left₀ (by norm_num) hp 6)
  have hsq : 43 * (p:ℝ) ≤ (p:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hlogp : (33:ℝ)/10 ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^5)
      (by linarith : (2:ℝ)^5 ≤ p)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [LogBounds.log_two_bounds.1]
  have htr : 3 * weightedPrimeSum p y ≤
      Real.log p / orientationConstant * weightedPrimeSum p y := by
    apply mul_le_mul_of_nonneg_right _ (weightedPrimeSum_nonneg p y)
    norm_num [orientationConstant]
    linarith
  have htheta : alpha p / orientationConstant * thetaBelow p ≤ (p:ℝ)^2 := by
    apply le_trans _ (thetaBelow_le_square p)
    exact mul_le_of_le_one_left (thetaBelow_nonneg p)
      (by norm_num [orientationConstant]; linarith [alpha_le_one p])
  have hrough := (abs_le.mp (ThetaSmall.refined_discrepancy (by omega : 7 ≤ p) ((by positivity : (0:ℝ) ≤ (p:ℝ)^8).trans hy))).2
  unfold error at hrough
  unfold Master
  linarith only [hm', hmul, hsq, hws, htr, htheta, hrough, hp, sq_nonneg (p:ℝ),
    (by positivity : (0:ℝ) ≤ 2 ^ (primesBelow p).card)]

theorem master_small_nine {p : ℕ} (hl : 43 ≤ p) (hh : p < 241)
    {y : ℝ} (hy : (p:ℝ)^9 ≤ y) : Master p y :=
  master_small_eight hl hh ((pow_le_pow_right₀ (by exact_mod_cast
    (show 1 ≤ p by omega)) (by decide : 8 ≤ 9)).trans hy)

theorem master_small_fifteen {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p) (hh : p < 241)
    {y : ℝ} (hy : (p:ℝ)^15 ≤ y) : Master p y :=
  master_small_eight hl hh ((pow_le_pow_right₀ (by exact_mod_cast hp.one_le)
    (by decide : 8 ≤ 15)).trans hy)

end Arratia.SmallTail
