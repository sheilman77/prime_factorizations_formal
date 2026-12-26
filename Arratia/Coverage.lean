module

public import Arratia.Arithmetic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Exact coverage of the orientation parameters

Natural powers replace the manuscript's logarithmic parameter `u`.  Thus the
coverage theorem itself has no analytic or numerical approximation hypothesis.
The individual region estimates remain explicit inputs to the assembly theorem.
-/

namespace Arratia.Arithmetic

def cutoff : ℕ := 100000000

inductive ParameterRegion (p y : ℕ) : Prop
  | base (h : p * y ≤ cutoff)
  | low (hp : 241 ≤ p) (hy : y ≤ p ^ 2)
  | finiteBlock (hp7 : 7 ≤ p) (hpT : p < cutoff) (hy2 : p ^ 2 ≤ y)
      (hbase : cutoff < p * y) (hy16 : y < p ^ 16)
  | smallTail (hp7 : 7 ≤ p) (hp241 : p < 241) (hy : p ^ 16 ≤ y)
  | exceptionalTail (hp : p = 2 ∨ p = 3 ∨ p = 5) (h : cutoff < p * y)
  | uniformTail (hp : 241 ≤ p) (hy : p ^ 15 ≤ y)
  | middle (hp : cutoff ≤ p) (hy2 : p ^ 2 ≤ y) (hy9 : y ≤ p ^ 9)
  | largeTail (hp : cutoff ≤ p) (hy : p ^ 9 ≤ y)

theorem prime_lt_seven {p : ℕ} (hp : Nat.Prime p) (hp7 : p < 7) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  interval_cases p <;> norm_num at *

theorem small_prime_below_square_in_base {p y : ℕ}
    (hp : p < 241) (hy : y < p ^ 2) : p * y ≤ cutoff := by
  have hp240 : p ≤ 240 := by omega
  have hpSq : p ^ 2 ≤ 240 ^ 2 := pow_le_pow_left' hp240 2
  have hy57600 : y ≤ 57600 := by norm_num at hpSq; omega
  have hprod := Nat.mul_le_mul hp240 hy57600
  norm_num [cutoff] at *
  omega

/-- Every prime and integer argument belongs to one of the eight stated
verification ranges, with all endpoints included explicitly. -/
theorem parameter_coverage {p y : ℕ} (hp : Nat.Prime p) :
    ParameterRegion p y := by
  by_cases hb : p * y ≤ cutoff
  · exact .base hb
  have hb' : cutoff < p * y := Nat.lt_of_not_ge hb
  by_cases hp7 : p < 7
  · exact .exceptionalTail (prime_lt_seven hp hp7) hb'
  have hp7' : 7 ≤ p := Nat.le_of_not_gt hp7
  by_cases hp241 : p < 241
  · have hy2 : p ^ 2 ≤ y := by
      by_contra h
      exact hb (small_prime_below_square_in_base hp241 (Nat.lt_of_not_ge h))
    by_cases hy16 : y < p ^ 16
    · exact .finiteBlock hp7' (by norm_num [cutoff]; omega) hy2 hb' hy16
    · exact .smallTail hp7' hp241 (Nat.le_of_not_gt hy16)
  have hp241' : 241 ≤ p := Nat.le_of_not_gt hp241
  by_cases hy2 : y ≤ p ^ 2
  · exact .low hp241' hy2
  have hy2' : p ^ 2 ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge hy2)
  by_cases hpT : p < cutoff
  · by_cases hy16 : y < p ^ 16
    · exact .finiteBlock hp7' hpT hy2' hb' hy16
    · apply ParameterRegion.uniformTail hp241'
      exact le_trans (pow_le_pow_right' (by omega : 1 ≤ p) (by decide : 15 ≤ 16))
        (Nat.le_of_not_gt hy16)
  have hpT' : cutoff ≤ p := Nat.le_of_not_gt hpT
  by_cases hy9 : y ≤ p ^ 9
  · exact .middle hpT' hy2' hy9
  · exact .largeTail hpT' (Nat.le_of_lt (Nat.lt_of_not_ge hy9))

/-- The interval lower bound `5394` cannot discard a required finite-block
case. This is a wholly integer proof, stronger than the decimal comparison in
the manuscript. -/
theorem finite_block_lower_endpoint {p y : ℕ} (hy2 : p ^ 2 ≤ y)
    (hbase : cutoff < p * y) : 5394 ≤ y := by
  by_contra h
  have hy : y ≤ 5393 := by omega
  have hp : p ≤ 74 := by nlinarith
  have hprod := Nat.mul_le_mul hp hy
  norm_num [cutoff] at *
  omega

/-- The lower endpoint at the upper prime of a block follows from integer
division. The displayed form avoids ceiling functions entirely. -/
theorem finite_block_quotient_endpoint {p p₁ y : ℕ}
    (hpp₁ : p ≤ p₁) (hp₁ : 0 < p₁) (hbase : cutoff < p * y) :
    cutoff / p₁ + 1 ≤ y := by
  have hprod : cutoff < p₁ * y :=
    lt_of_lt_of_le hbase (Nat.mul_le_mul_right y hpp₁)
  have hdiv : cutoff / p₁ < y := (Nat.div_lt_iff_lt_mul hp₁).mpr (by simpa [Nat.mul_comm] using hprod)
  omega

/-- Assemble the exact region estimates. Each unfinished analytic or finite
certificate obligation is a separate, inspectable premise. -/
theorem all_integer_master_of_regions
    (base : ∀ p y : ℕ, Nat.Prime p → p ≤ y → p * y ≤ cutoff → Master p y)
    (low : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 241 ≤ p → y ≤ p ^ 2 → Master p y)
    (finiteBlock : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 7 ≤ p → p < cutoff →
      p ^ 2 ≤ y → cutoff < p * y → y < p ^ 16 → Master p y)
    (smallTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 7 ≤ p → p < 241 →
      p ^ 16 ≤ y → Master p y)
    (exceptionalTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y →
      (p = 2 ∨ p = 3 ∨ p = 5) → cutoff < p * y → Master p y)
    (uniformTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 241 ≤ p →
      p ^ 15 ≤ y → Master p y)
    (middle : ∀ p y : ℕ, Nat.Prime p → p ≤ y → cutoff ≤ p →
      p ^ 2 ≤ y → y ≤ p ^ 9 → Master p y)
    (largeTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y → cutoff ≤ p →
      p ^ 9 ≤ y → Master p y)
    {p y : ℕ} (hp : Nat.Prime p) (hpy : p ≤ y) : Master p y := by
  cases parameter_coverage (y := y) hp with
  | base h => exact base p y hp hpy h
  | low h₁ h₂ => exact low p y hp hpy h₁ h₂
  | finiteBlock h₁ h₂ h₃ h₄ h₅ => exact finiteBlock p y hp hpy h₁ h₂ h₃ h₄ h₅
  | smallTail h₁ h₂ h₃ => exact smallTail p y hp hpy h₁ h₂ h₃
  | exceptionalTail h₁ h₂ => exact exceptionalTail p y hp hpy h₁ h₂
  | uniformTail h₁ h₂ => exact uniformTail p y hp hpy h₁ h₂
  | middle h₁ h₂ h₃ => exact middle p y hp hpy h₁ h₂ h₃
  | largeTail h₁ h₂ => exact largeTail p y hp hpy h₁ h₂

/-- The exact integer coverage plus monotonic extension covers every real
argument. This is an assembly theorem; its region estimates are explicit
premises and are not silently treated as established facts. -/
theorem all_real_master_of_regions
    (base : ∀ p y : ℕ, Nat.Prime p → p ≤ y → p * y ≤ cutoff → Master p y)
    (low : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 241 ≤ p → y ≤ p ^ 2 → Master p y)
    (finiteBlock : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 7 ≤ p → p < cutoff →
      p ^ 2 ≤ y → cutoff < p * y → y < p ^ 16 → Master p y)
    (smallTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 7 ≤ p → p < 241 →
      p ^ 16 ≤ y → Master p y)
    (exceptionalTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y →
      (p = 2 ∨ p = 3 ∨ p = 5) → cutoff < p * y → Master p y)
    (uniformTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y → 241 ≤ p →
      p ^ 15 ≤ y → Master p y)
    (middle : ∀ p y : ℕ, Nat.Prime p → p ≤ y → cutoff ≤ p →
      p ^ 2 ≤ y → y ≤ p ^ 9 → Master p y)
    (largeTail : ∀ p y : ℕ, Nat.Prime p → p ≤ y → cutoff ≤ p →
      p ^ 9 ≤ y → Master p y)
    {p : ℕ} (hp : Nat.Prime p) {y : ℝ} (hpy : (p : ℝ) ≤ y) : Master p y := by
  apply master_real_of_integer
    (fun p y hp hpy => all_integer_master_of_regions base low finiteBlock smallTail
      exceptionalTail uniformTail middle largeTail hp hpy) hp hpy

/-- A base certificate through the integer cutoff extends to the same
closed real region, without checking one extra integer beyond the cutoff. -/
theorem real_base_of_integer_base
    (base : ∀ p n : ℕ, Nat.Prime p → p ≤ n → p * n ≤ cutoff → Master p n)
    {p : ℕ} (hp : Nat.Prime p) {y : ℝ} (hpy : (p : ℝ) ≤ y)
    (hbase : (p : ℝ) * y ≤ cutoff) : Master p y := by
  have hy : 0 ≤ y := le_trans (Nat.cast_nonneg p) hpy
  have hpn : p ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).mpr hpy
  have hmul : (p : ℝ) * (⌊y⌋₊ : ℝ) ≤ cutoff :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le hy) (Nat.cast_nonneg p)) hbase
  apply master_of_natFloor hy (base p ⌊y⌋₊ hp hpn _)
  exact_mod_cast hmul

/-! ## A fully discharged directed base example and its product recurrence

The following arithmetic is checked by the Lean kernel.  The example does
not assume any Mertens, prime-count, Chebyshev, or sieve estimate.
-/

theorem alpha_succ (p : ℕ) :
    alpha (p + 1) = if Nat.Prime p then alpha p * (1 - (p : ℝ)⁻¹) else alpha p := by
  classical
  by_cases hp : Nat.Prime p
  · simp [alpha, primesBelow, Finset.range_add_one, Finset.filter_insert, hp, mul_comm]
  · simp [alpha, primesBelow, Finset.range_add_one, Finset.filter_insert, hp]

theorem alpha_step_lower {p : ℕ} (hp : Nat.Prime p) {D a : ℝ}
    (ha : a ≤ D * alpha p) :
    a * (1 - (p : ℝ)⁻¹) ≤ D * alpha (p + 1) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hfactor : 0 ≤ 1 - (p : ℝ)⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hpR)
  calc
    _ ≤ D * alpha p * (1 - (p : ℝ)⁻¹) := mul_le_mul_of_nonneg_right ha hfactor
    _ = _ := by rw [alpha_succ, if_pos hp]; ring

theorem alpha_step_upper {p : ℕ} (hp : Nat.Prime p) {D a : ℝ}
    (ha : D * alpha p ≤ a) :
    D * alpha (p + 1) ≤ a * (1 - (p : ℝ)⁻¹) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hfactor : 0 ≤ 1 - (p : ℝ)⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hpR)
  calc
    _ = D * alpha p * (1 - (p : ℝ)⁻¹) := by rw [alpha_succ, if_pos hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hfactor

theorem alpha_directed_step {p : ℕ} (hp : Nat.Prime p) {D : ℝ} {aLow aUpper : ℤ}
    (hLow : (aLow : ℝ) ≤ D * alpha p) (hUpper : D * alpha p ≤ aUpper) :
    (⌊(aLow : ℝ) * (1 - (p : ℝ)⁻¹)⌋ : ℝ) ≤ D * alpha (p + 1) ∧
      D * alpha (p + 1) ≤ (⌈(aUpper : ℝ) * (1 - (p : ℝ)⁻¹)⌉ : ℝ) := by
  constructor
  · exact le_trans (Int.floor_le _) (alpha_step_lower hp hLow)
  · exact le_trans (alpha_step_upper hp hUpper) (Int.le_ceil _)

def alphaFloorStep (a : ℤ) (p : ℕ) : ℤ := a * ((p : ℤ) - 1) / (p : ℤ)

def alphaCeilStep (a : ℤ) (p : ℕ) : ℤ := -alphaFloorStep (-a) p

theorem alpha_floor_step_eq (a : ℤ) {p : ℕ} (hp : 0 < p) :
    ⌊(a : ℝ) * (1 - (p : ℝ)⁻¹)⌋ = alphaFloorStep a p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have heq : (a : ℝ) * (1 - (p : ℝ)⁻¹) =
      ((a * ((p : ℤ) - 1) : ℤ) : ℝ) / (p : ℝ) := by
    push_cast
    field_simp
  rw [heq, Int.floor_div_natCast, Int.floor_intCast]
  rfl

theorem alpha_ceil_step_eq (a : ℤ) {p : ℕ} (hp : 0 < p) :
    ⌈(a : ℝ) * (1 - (p : ℝ)⁻¹)⌉ = alphaCeilStep a p := by
  have h := alpha_floor_step_eq (-a) hp
  push_cast at h
  rw [neg_mul, Int.floor_neg] at h
  unfold alphaCeilStep
  linarith

theorem alpha_integer_directed_step {p : ℕ} (hp : Nat.Prime p) {D : ℝ}
    {aLow aUpper : ℤ}
    (hLow : (aLow : ℝ) ≤ D * alpha p) (hUpper : D * alpha p ≤ aUpper) :
    (alphaFloorStep aLow p : ℝ) ≤ D * alpha (p + 1) ∧
      D * alpha (p + 1) ≤ (alphaCeilStep aUpper p : ℝ) := by
  simpa only [alpha_floor_step_eq _ hp.pos, alpha_ceil_step_eq _ hp.pos]
    using alpha_directed_step hp hLow hUpper

theorem alpha_seven : alpha 7 = (4 : ℝ) / 15 := by
  norm_num [alpha, primesBelow, Finset.prod_range_succ, Finset.prod_filter]

theorem alpha_eight_enclosure :
    (228 : ℝ) ≤ 1000 * alpha 8 ∧ 1000 * alpha 8 ≤ (229 : ℝ) := by
  have h := alpha_integer_directed_step (p := 7) (D := 1000) (aLow := 266) (aUpper := 267)
    (by norm_num) (by norm_num [alpha_seven]) (by norm_num [alpha_seven])
  norm_num [alphaFloorStep, alphaCeilStep] at h
  exact h

theorem rough_seven_seven : roughCount 7 (7 : ℝ) = 2 := by
  change (roughNumbers 7 ⌊(7 : ℝ)⌋₊).card = 2
  norm_num only [Nat.floor_ofNat]
  decide

theorem thetaBelow_seven : thetaBelow 7 = Real.log 2 + Real.log 3 + Real.log 5 := by
  norm_num [thetaBelow, primesBelow, Finset.sum_filter, Finset.sum_range_succ]

theorem log_two_lt_seven_tenths : Real.log (2 : ℝ) < 7 / 10 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

theorem log_three_lt_eleven_tenths : Real.log (3 : ℝ) < 11 / 10 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

theorem log_five_lt_seventeen_tenths : Real.log (5 : ℝ) < 17 / 10 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 10) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

theorem master_seven_seven : Master 7 (7 : ℝ) := by
  apply integer_directed_certificate_sound (n := 7) (by norm_num : Nat.Prime 7)
    (D := 1000) (aLow := 266) (aUpper := 267) (logLow := 0) (sumLow := 0)
    (thetaUpper := 3500) (by norm_num)
  · norm_num [alpha_seven]
  · norm_num [alpha_seven]
  · norm_num only [Int.cast_zero, Int.cast_ofNat, Nat.cast_ofNat]
    positivity
  · simpa only [Int.cast_zero, Int.cast_ofNat, Nat.cast_ofNat] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) (weightedPrimeSum_nonneg 7 7)
  · rw [thetaBelow_seven]
    have h2 := log_two_lt_seven_tenths
    have h3 := log_three_lt_eleven_tenths
    have h5 := log_five_lt_seventeen_tenths
    norm_num
    linarith
  · norm_num
  · norm_num [directedNumerator, rough_seven_seven]


end Arratia.Arithmetic
