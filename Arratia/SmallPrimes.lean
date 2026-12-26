module

public import Arratia.Coverage
public import Arratia.LogBounds

@[expose] public section

/-!
# Unconditional master inequalities at the three smallest primes

Finite injections bound the actual rough counts. All logarithmic estimates
in this file are proved by elementary finite-series inequalities.
-/

namespace Arratia.SmallPrimes

open scoped BigOperators
open Arratia.Arithmetic

theorem alpha_two : alpha 2 = 1 := by
  norm_num [alpha, primesBelow, Finset.prod_filter, Finset.prod_range_succ]

theorem alpha_three : alpha 3 = (1 : ℝ) / 2 := by
  norm_num [alpha, primesBelow, Finset.prod_filter, Finset.prod_range_succ]

theorem alpha_five : alpha 5 = (1 : ℝ) / 3 := by
  norm_num [alpha, primesBelow, Finset.prod_filter, Finset.prod_range_succ]

theorem thetaBelow_two : thetaBelow 2 = 0 := by
  norm_num [thetaBelow, primesBelow, Finset.sum_filter, Finset.sum_range_succ]

theorem thetaBelow_three : thetaBelow 3 = Real.log 2 := by
  norm_num [thetaBelow, primesBelow, Finset.sum_filter, Finset.sum_range_succ]

theorem thetaBelow_five : thetaBelow 5 = Real.log 6 := by
  have h : thetaBelow 5 = Real.log 2 + Real.log 3 := by
    norm_num [thetaBelow, primesBelow, Finset.sum_filter, Finset.sum_range_succ]
  rw [h, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem roughNumbers_two (n : ℕ) : roughNumbers 2 n = Finset.Icc 1 n := by
  have hp : primesBelow 2 = ∅ := by decide
  simp [roughNumbers, Rough, hp]

theorem roughCount_two (y : ℝ) : roughCount 2 y = ⌊y⌋₊ := by
  simp [roughCount, roughNumbers_two]

theorem rough_three_card_bound (n : ℕ) :
    2 * (roughNumbers 3 n).card ≤ n + 1 := by
  classical
  have hmap : Set.MapsTo (fun m : ℕ => m / 2) (roughNumbers 3 n)
      (Finset.range ((n + 1) / 2)) := by
    intro m hm
    obtain ⟨hmrange, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hmrange
    have hmod : m % 2 ≠ 0 := fun h => hr 2 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    apply Finset.mem_range.mpr
    change m / 2 < (n + 1) / 2
    omega
  have hinj : Set.InjOn (fun m : ℕ => m / 2) (roughNumbers 3 n) := by
    intro a ha b hb hab
    change a / 2 = b / 2 at hab
    have ha2 : a % 2 ≠ 0 := fun h =>
      (Finset.mem_filter.mp ha).2 2 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hb2 : b % 2 ≠ 0 := fun h =>
      (Finset.mem_filter.mp hb).2 2 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hcard := Finset.card_le_card_of_injOn (fun m : ℕ => m / 2) hmap hinj
  simp only [Finset.card_range] at hcard
  omega

theorem rough_five_card_bound (n : ℕ) :
    3 * (roughNumbers 5 n).card ≤ n + 2 := by
  classical
  have hmap : Set.MapsTo (fun m : ℕ => m / 3) (roughNumbers 5 n)
      (Finset.range ((n + 2) / 3)) := by
    intro m hm
    obtain ⟨hmrange, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hmrange
    have hmod : m % 3 ≠ 0 := fun h => hr 3 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    apply Finset.mem_range.mpr
    change m / 3 < (n + 2) / 3
    omega
  have hinj : Set.InjOn (fun m : ℕ => m / 3) (roughNumbers 5 n) := by
    intro a ha b hb hab
    change a / 3 = b / 3 at hab
    have ha2 : a % 2 ≠ 0 := fun h =>
      (Finset.mem_filter.mp ha).2 2 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    have ha3 : a % 3 ≠ 0 := fun h =>
      (Finset.mem_filter.mp ha).2 3 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hb2 : b % 2 ≠ 0 := fun h =>
      (Finset.mem_filter.mp hb).2 2 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hb3 : b % 3 ≠ 0 := fun h =>
      (Finset.mem_filter.mp hb).2 3 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hcard := Finset.card_le_card_of_injOn (fun m : ℕ => m / 3) hmap hinj
  simp only [Finset.card_range] at hcard
  omega

theorem rough_three_bound {y : ℝ} (hy : 0 ≤ y) :
    2 * (roughCount 3 y : ℝ) ≤ y + 1 := by
  have hn := rough_three_card_bound ⌊y⌋₊
  have hr : 2 * (roughCount 3 y : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by exact_mod_cast hn
  linarith [Nat.floor_le hy]

theorem rough_five_bound {y : ℝ} (hy : 0 ≤ y) :
    3 * (roughCount 5 y : ℝ) ≤ y + 2 := by
  have hn := rough_five_card_bound ⌊y⌋₊
  have hr : 3 * (roughCount 5 y : ℝ) ≤ (⌊y⌋₊ : ℝ) + 2 := by exact_mod_cast hn
  linarith [Nat.floor_le hy]

theorem log_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

theorem log_five_lower : (4 : ℝ) / 3 ≤ Real.log 5 := by
  have h := Arratia.LogBounds.partialSum_le_log (t := 5) (by norm_num) 1
  norm_num [Arratia.LogBounds.partialSum, Arratia.LogBounds.transform,
    Arratia.LogBounds.term, Finset.sum_range_succ] at h
  exact h

theorem log_six_le_two : Real.log (6 : ℝ) ≤ 2 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem master_two {y : ℝ} (hy : (2 : ℝ) ≤ y) : Master 2 y := by
  have hy0 : 0 ≤ y := by linarith
  have hfloor := Nat.floor_le hy0
  have hterm : 0 ≤ Real.log (2 : ℝ) / orientationConstant * weightedPrimeSum 2 y := by
    apply mul_nonneg
    · apply div_nonneg (Real.log_nonneg (by norm_num))
      norm_num [orientationConstant]
    · exact weightedPrimeSum_nonneg 2 y
  unfold Master
  rw [roughCount_two, alpha_two, thetaBelow_two]
  norm_num
  linarith

theorem master_three {y : ℝ} (hy : (3 : ℝ) ≤ y) : Master 3 y := by
  have hcount := rough_three_bound (by linarith : 0 ≤ y)
  have hterm : 0 ≤ Real.log (3 : ℝ) / orientationConstant * weightedPrimeSum 3 y := by
    apply mul_nonneg
    · apply div_nonneg (Real.log_nonneg (by norm_num))
      norm_num [orientationConstant]
    · exact weightedPrimeSum_nonneg 3 y
  unfold Master
  rw [alpha_three, thetaBelow_three]
  norm_num [orientationConstant] at hterm ⊢
  nlinarith only [hcount, hterm, log_two_le_one]

theorem rough_five_small {y : ℝ} (hy5 : (5 : ℝ) ≤ y) (hy7 : y < 7) :
    roughCount 5 y = 2 := by
  have hy0 : 0 ≤ y := by linarith
  have hlower : 5 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hy5
  have hupper : ⌊y⌋₊ < 7 := by
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hy0) hy7)
  have hcases : ⌊y⌋₊ = 5 ∨ ⌊y⌋₊ = 6 := by omega
  unfold roughCount
  rcases hcases with h | h <;> rw [h] <;> decide

theorem master_five_small {y : ℝ} (hy5 : (5 : ℝ) ≤ y) (hy7 : y < 7) :
    Master 5 y := by
  have hcount := rough_five_small hy5 hy7
  have hterm : 0 ≤ Real.log (5 : ℝ) / orientationConstant * weightedPrimeSum 5 y := by
    apply mul_nonneg
    · apply div_nonneg (Real.log_nonneg (by norm_num))
      norm_num [orientationConstant]
    · exact weightedPrimeSum_nonneg 5 y
  unfold Master
  rw [hcount, alpha_five, thetaBelow_five]
  norm_num [orientationConstant] at hterm ⊢
  nlinarith only [hy5, hterm, log_six_le_two]

theorem master_five_large {y : ℝ} (hy7 : (7 : ℝ) ≤ y) : Master 5 y := by
  have hy0 : 0 ≤ y := by linarith
  have hcount := rough_five_bound hy0
  have hmem : 7 ∈ largerPrimes 5 y := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_primesUpTo.mpr ⟨(Nat.le_floor_iff hy0).mpr hy7, by norm_num⟩, by norm_num⟩
  have hsum : alpha 7 ≤ weightedPrimeSum 5 y :=
    Finset.single_le_sum (fun q _ => alpha_nonneg q) hmem
  rw [alpha_seven] at hsum
  have hprod : (4 : ℝ) / 3 * ((4 : ℝ) / 15) ≤ Real.log 5 * weightedPrimeSum 5 y :=
    mul_le_mul log_five_lower hsum (by norm_num) (Real.log_nonneg (by norm_num))
  unfold Master
  rw [alpha_five, thetaBelow_five]
  norm_num [orientationConstant]
  nlinarith only [hcount, hprod, log_six_le_two]

theorem master_five {y : ℝ} (hy : (5 : ℝ) ≤ y) : Master 5 y := by
  by_cases hy7 : y < 7
  · exact master_five_small hy hy7
  · exact master_five_large (le_of_not_gt hy7)

/-- The exceptional small-prime regions require no finite or analytic
certificate: the master inequality holds for every real argument. -/
theorem master_small_prime {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    {y : ℝ} (hpy : (p : ℝ) ≤ y) : Master p y := by
  rcases hp with rfl | rfl | rfl
  · exact master_two hpy
  · exact master_three hpy
  · exact master_five hpy

end Arratia.SmallPrimes
