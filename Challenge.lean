module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Common

public section

/-!
# Arratia's Conjecture 1 on a single prime correction

For each positive integer n, couple a uniform integer N in [1,n] with a
mutually independent family of geometric counts on primes p ≤ n. Almost
surely the total number of missing prime factors, counted with multiplicity,
is at most one. Thus multiplying the geometric product by at most one prime
makes it divisible by N. The coupling may depend on n, and N need not be
independent of the counts.

This is the deficit formulation of Theorem 2.1 in Hexagon 2612.08170v1
and of Richard Arratia's Conjecture 1, equation (27), arXiv:1305.0941.
The probability space here is the countable set ℕ × ℕ. Subtraction of
natural numbers truncates at zero. In particular the prime sum for n = 1
is empty. No particular rule for choosing the correcting prime is imposed.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Each coordinate has geometric tails at every natural threshold.
The sum of the positive multiplicity deficits is almost surely at most one. -/
theorem ArratiaSubmission.main_result (n : ℕ) (hn : 0 < n) :
    ∃ (μ : Measure (ℕ × ℕ)) (N : ℕ × ℕ → ℕ) (Z : ℕ → ℕ × ℕ → ℕ),
      IsProbabilityMeasure μ ∧ Measurable N ∧ (∀ p, Measurable (Z p)) ∧
      (∀ k : ℕ, μ {ω | N ω = k} = if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ∧
      iIndepFun (fun p : {p : ℕ // p.Prime ∧ p ≤ n} => Z p.val) μ ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ∀ a : ℕ, μ {ω | a ≤ Z p ω} = ((p : ℝ≥0∞) ^ a)⁻¹) ∧
      ∀ᵐ ω ∂μ, (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
        ((N ω).factorization p - Z p ω)) ≤ 1 := by
  sorry
