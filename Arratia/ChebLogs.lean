module

public import Arratia.LogBounds

@[expose] public section

/-! # Certified constants for the two factorial estimates -/

namespace Arratia.Cheb
open Real LogBounds

theorem log_two : 69314 / 100000 ≤ log 2 ∧ log 2 ≤ 69315 / 100000 := by
  constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]

theorem log_three : 109861 / 100000 ≤ log 3 ∧ log 3 ≤ 109862 / 100000 := by
  have he : log ((3:ℝ)/2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
  obtain ⟨hl,hu⟩ := log_enclosure (t := 3/2) (by norm_num) 5
  rw [he] at hl hu
  norm_num [partialSum, transform, term, remainder, Finset.sum_range_succ] at hl hu
  constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]

theorem log_five : 160943 / 100000 ≤ log 5 ∧ log 5 ≤ 160944 / 100000 := by
  have he : log ((5:ℝ)/4) = log 5 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  obtain ⟨hl,hu⟩ := log_enclosure (t := 5/4) (by norm_num) 4
  rw [he] at hl hu
  norm_num [partialSum, transform, term, remainder, Finset.sum_range_succ] at hl hu
  constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]

theorem log_seven : 194591 / 100000 ≤ log 7 ∧ log 7 ≤ 194592 / 100000 := by
  have he : log ((7:ℝ)/4) = log 7 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  obtain ⟨hl,hu⟩ := log_enclosure (t := 7/4) (by norm_num) 6
  rw [he] at hl hu
  norm_num [partialSum, transform, term, remainder, Finset.sum_range_succ] at hl hu
  constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]

theorem log_6 : log 6 = log 2 + log 3 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_10 : log 10 = log 2 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_14 : log 14 = log 2 + log 7 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_12 : log 12 = log 2 + (log 2 + log 3) := by
  rw [← log_6, ← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_20 : log 20 = log 2 + (log 2 + log 5) := by
  rw [← log_10, ← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_30 : log 30 = log 2 + log 3 + log 5 := by
  rw [← log_6, ← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_42 : log 42 = log 2 + log 3 + log 7 := by
  rw [← log_6, ← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_70 : log 70 = log 2 + log 5 + log 7 := by
  rw [← log_10, ← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_105 : log 105 = log 3 + log 5 + log 7 := by
  rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
    ← log_mul (by norm_num) (by norm_num)]
  norm_num

/-- The linear term in the thirteen-term upper factorial estimate. -/
noncomputable def upperConstant : ℝ :=
  7/15 * log 2 + 37/140 * log 3 + 13/84 * log 5 + 1/10 * log 7

theorem upperConstant_le : upperConstant ≤ 10575/10000 := by
  unfold upperConstant
  linarith only [log_two.2,log_three.2,log_five.2,log_seven.2]

/-- The linear term in the five-term lower factorial estimate. -/
noncomputable def lowerConstant : ℝ :=
  log 2/2 + log 3/3 + log 5/5 - log 30/30

theorem lowerConstant_ge : 9212/10000 ≤ lowerConstant := by
  rw [lowerConstant,log_30]
  linarith only [log_two.1,log_three.1,log_five.1]

end Arratia.Cheb
