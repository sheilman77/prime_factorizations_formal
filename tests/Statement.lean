module

public import Arratia.OnePrime

@[expose] public section

/-!
A restatement in Mathlib language. Only the proof term mentions a
project declaration. The index type consists of precisely the primes ≤ n.
The two reciprocals below are probabilities in the extended nonnegative
reals. Natural subtraction is truncated at zero.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal

example (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : Measure (ℕ × ℕ)) (N : ℕ × ℕ → ℕ) (Z : ℕ → ℕ × ℕ → ℕ),
      IsProbabilityMeasure μ ∧ Measurable N ∧ (∀ p, Measurable (Z p)) ∧
      (∀ k : ℕ, μ {ω | N ω = k} = if k ∈ Set.Icc 1 n then 1 / (n : ℝ≥0∞) else 0) ∧
      iIndepFun (fun p : {p : ℕ // Nat.Prime p ∧ p ≤ n} => Z p.val) μ ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ n → ∀ a : ℕ,
        μ {ω | Z p ω ≥ a} = 1 / (p : ℝ≥0∞) ^ a) ∧
      ∀ᵐ ω ∂μ, (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        (Nat.factorization (N ω) p - Z p ω)) ≤ 1 := by
  simpa only [Set.mem_Icc, one_div] using Arratia.arratia_one_prime n hn

#check Arratia.arratia_one_prime
#print axioms Arratia.arratia_one_prime
