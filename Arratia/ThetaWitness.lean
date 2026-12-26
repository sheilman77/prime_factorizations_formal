module

public import Arratia.ThetaSeven

@[expose] public section

/-!
# Finite endpoint witnesses for a whole half-line

A uniform upper bound on rough-count discrepancy and a single sufficient
transfer at the endpoint imply the master inequality from there on. The
prefix may be proved by any method. The auxiliary integer checks below
give a concrete version using only the smallest weight in the prefix.
-/

namespace Arratia.ThetaWitness

open Arratia.Arithmetic Arratia.ThetaSeven Arratia.LogBounds
open scoped BigOperators

theorem weighted_sum_mono (p : ℕ) : Monotone (weightedPrimeSum p) := by
  intro y z hyz
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => alpha_nonneg q)
  intro q hq
  obtain ⟨hmem, hpq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hbound, hprime⟩ := mem_primesUpTo.mp hmem
  exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr
    ⟨hbound.trans (Nat.floor_mono hyz), hprime⟩, hpq⟩

/-- One endpoint transfer budget and a uniform discrepancy estimate
cover the whole remaining half-line, including the endpoint. -/
theorem master_tail_of_endpoint {p : ℕ} (hp : p.Prime) {B Y : ℝ}
    (hdisc : ∀ y : ℝ, Y ≤ y → (roughCount p y : ℝ) - y * alpha p ≤ B)
    (hbudget : B ≤ 1 + Real.log p / orientationConstant * weightedPrimeSum p Y
      - alpha p / orientationConstant * thetaBelow p)
    {y : ℝ} (hy : Y ≤ y) : Master p y := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
  have hC : 0 < orientationConstant := by norm_num [orientationConstant]
  have hsum := mul_le_mul_of_nonneg_left (weighted_sum_mono p hy) (div_nonneg hlog hC.le)
  unfold Master
  linarith only [hdisc y hy, hbudget, hsum]

/-- Full master inequality from a checked integer prefix and one endpoint
transfer bound. No real inputs need be enumerated. -/
theorem master_of_prefix_and_endpoint {p N : ℕ} (hp : p.Prime) {B : ℝ}
    (hpre : ∀ k : ℕ, p ≤ k → k < N → Master p k)
    (hdisc : ∀ y : ℝ, (N : ℝ) ≤ y → (roughCount p y : ℝ) - y * alpha p ≤ B)
    (hbudget : B ≤ 1 + Real.log p / orientationConstant * weightedPrimeSum p N
      - alpha p / orientationConstant * thetaBelow p)
    {y : ℝ} (hy : (p : ℝ) ≤ y) : Master p y := by
  by_cases h : (N : ℝ) ≤ y
  · exact master_tail_of_endpoint hp hdisc hbudget h
  · have hy0 := (Nat.cast_nonneg p (α := ℝ)).trans hy
    have hn : ⌊y⌋₊ < N := by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hy0) (lt_of_not_ge h)
    exact master_of_natFloor hy0 (hpre _ ((Nat.le_floor_iff hy0).mpr hy) hn)

def eulerNumerator (p : ℕ) := ∏ q ∈ primesBelow p, (q - 1)
def eulerDenominator (p : ℕ) := ∏ q ∈ primesBelow p, q

theorem alpha_ratio (p : ℕ) :
    alpha p = (eulerNumerator p : ℝ) / eulerDenominator p := by
  unfold alpha eulerNumerator eulerDenominator
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := (mem_primesBelow.mp hq).2
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

theorem alpha_lower {p a b : ℕ} (hb : 0 < b)
    (h : a * eulerDenominator p ≤ b * eulerNumerator p) :
    (a : ℝ) / b ≤ alpha p := by
  have hd : 0 < eulerDenominator p :=
    Finset.prod_pos (fun q hq => (mem_primesBelow.mp hq).2.pos)
  rw [alpha_ratio, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (eulerNumerator p : ℝ)]
  exact_mod_cast h

theorem alpha_eleven : alpha 11 = (8 : ℝ)/35 := by
  rw [alpha_ratio]
  have hn : eulerNumerator 11 = 48 := by decide
  have hd : eulerDenominator 11 = 210 := by decide
  norm_num [hn,hd]

theorem alpha_thirteen : alpha 13 = (16 : ℝ)/77 := by
  rw [alpha_ratio]
  have hn : eulerNumerator 13 = 480 := by decide
  have hd : eulerDenominator 13 = 2310 := by decide
  norm_num [hn,hd]

theorem log_eleven_bounds :
    (236 : ℝ)/100 ≤ Real.log 11 ∧ Real.log 11 ≤ 5/2 := by
  have h := dyadic_log_enclosure 3 (r := 11/8) (by norm_num) 3
  norm_num [partialSum, remainder, transform, term, Finset.sum_range_succ] at h
  constructor <;> linarith

theorem log_thirteen_bounds :
    (255 : ℝ)/100 ≤ Real.log 13 ∧ Real.log 13 ≤ 13/5 := by
  have h := dyadic_log_enclosure 3 (r := 13/8) (by norm_num) 3
  norm_num [partialSum, remainder, transform, term, Finset.sum_range_succ] at h
  constructor <;> linarith

theorem log_seventeen_lower : (282 : ℝ)/100 ≤ Real.log 17 := by
  have h := (dyadic_log_enclosure 4 (r := 17/16) (by norm_num) 3).1
  norm_num [partialSum, remainder, transform, term, Finset.sum_range_succ] at h
  linarith

theorem thetaBelow_eleven : thetaBelow 11 ≤ (11 : ℝ)/2 := by
  have h7 : Real.log 7 ≤ 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have heq : primesBelow 11 = insert 7 (primesBelow 7) := by decide
  rw [thetaBelow, heq, Finset.sum_insert (by decide)]
  have h := thetaBelow_seven_le
  unfold thetaBelow at h
  norm_num
  linarith

theorem thetaBelow_thirteen : thetaBelow 13 ≤ 8 := by
  have heq : primesBelow 13 = insert 11 (primesBelow 11) := by decide
  rw [thetaBelow, heq, Finset.sum_insert (by decide)]
  have h := thetaBelow_eleven
  unfold thetaBelow at h
  norm_num
  linarith only [h, log_eleven_bounds.2]

theorem thetaBelow_seventeen : thetaBelow 17 ≤ (53 : ℝ)/5 := by
  have heq : primesBelow 17 = insert 13 (primesBelow 13) := by decide
  rw [thetaBelow, heq, Finset.sum_insert (by decide)]
  have h := thetaBelow_thirteen
  unfold thetaBelow at h
  norm_num
  linarith only [h, log_thirteen_bounds.2]

end Arratia.ThetaWitness
