module

public import Arratia.Arithmetic
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section

/-! # The elementary prime sum bound obtained from a factorial -/

namespace Arratia.Factorial
open Arithmetic

theorem floor_bound {p q : ℕ} (hpq : q ≤ p) (hq : q.Prime) :
    p ≤ 2 * q * p.factorial.factorization q := by
  have hu : p / q ≤ p.factorial.factorization q := by
    rw [Nat.factorization_factorial hq (show Nat.log q p < Nat.log q p + 2 by omega)]
    simpa only [pow_one] using
      Finset.single_le_sum (f := fun i : ℕ => p / q ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (Nat.log q p + 2) by simp)
  have hd := Nat.div_pos hpq hq.pos
  have hq' : q ≤ q * (p / q) := by simpa using Nat.mul_le_mul_left q hd
  have h := Nat.div_add_mod p q
  have hmod := Nat.mod_lt p hq.pos
  exact le_trans (by rw [mul_assoc]; omega : p ≤ 2*q*(p/q)) (Nat.mul_le_mul_left _ hu)

theorem factorial_log_sum (p : ℕ) :
    (∑ q ∈ primesBelow p, (p.factorial.factorization q : ℝ) * Real.log q)
      ≤ (p : ℝ) * Real.log p := by
  let S := p.factorial.factorization.support
  have hpr : ∀ q ∈ S, q.Prime := by
    intro q h
    by_contra hn
    exact (Finsupp.mem_support_iff.mp h) (Nat.factorization_eq_zero_of_not_prime _ hn)
  have hsub : primesBelow p ⊆ S := by
    intro q hq
    obtain ⟨hqp, hp⟩ := mem_primesBelow.mp hq
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have := floor_bound hqp.le hp
    rw [hz, mul_zero] at this
    omega
  have eq : ∏ q ∈ S, q ^ p.factorial.factorization q = p.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
  have hne : ∀ q ∈ S, (q:ℝ) ^ p.factorial.factorization q ≠ 0 :=
    fun q hq => pow_ne_zero _ (by exact_mod_cast (hpr q hq).ne_zero)
  have hlog := Real.log_le_log (by exact_mod_cast Nat.factorial_pos p : (0:ℝ) < p.factorial)
    (by exact_mod_cast Nat.factorial_le_pow p : (p.factorial : ℝ) ≤ (p:ℝ)^p)
  rw [← eq, Nat.cast_prod, Real.log_pow] at hlog
  simp only [Nat.cast_pow] at hlog
  rw [Real.log_prod hne] at hlog
  simp only [Real.log_pow] at hlog
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hpr q hq).one_le))) hlog

theorem log_prime_sum {p : ℕ} (hp : 0 < p) :
    (∑ q ∈ primesBelow p, Real.log q / q) ≤ 2 * Real.log p := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by exact_mod_cast hp)
  calc
    _ = ∑ q ∈ primesBelow p, (p:ℝ) * (Real.log q / q) := Finset.mul_sum ..
    _ ≤ ∑ q ∈ primesBelow p, 2 * ((p.factorial.factorization q : ℝ) * Real.log q) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hlt,hpr⟩ := mem_primesBelow.mp hq
      have hqr : (0:ℝ) < q := by exact_mod_cast hpr.pos
      rw [← mul_div_assoc, div_le_iff₀ hqr]
      have h : (p:ℝ) ≤ 2 * q * (p.factorial.factorization q : ℝ) := by
        exact_mod_cast floor_bound hlt.le hpr
      linarith only [mul_le_mul_of_nonneg_right h
        (Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hpr.one_le))]
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [factorial_log_sum p]

end Arratia.Factorial
