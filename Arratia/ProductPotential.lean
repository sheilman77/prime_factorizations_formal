module

public import Arratia.ProductBound
public import Arratia.Coverage

@[expose] public section

/-!
# A discrete comparison principle for Mertens' product

Writing M(n) for the first moment and A(n) for alpha, the potential
A(n) (M(n)+c) changes at a prime n by exactly
A(n) (log n − M(n) − c) / n. A one-sided bound on M gives monotonicity.
-/

namespace Arratia.Product
open Arithmetic Real

theorem exact_increment {q : ℕ} (hq : q.Prime) (c : ℝ) :
    alpha (q+1) * (moment (q+1) + c) = alpha q * (moment q + c) +
      alpha q / q * (log q - (moment q + c)) := by
  rw [alpha_succ, moment_succ,if_pos hq,if_pos hq]
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 := zero_lt_one.trans hq1
  have hx := sub_pos.mpr hq1
  field_simp
  ring

theorem product_lower {m n : ℕ} {c : ℝ} (hm : m ≤ n)
    (ht : ∀ q : ℕ, m ≤ q → moment q + c ≤ log q) :
    alpha m * (moment m + c) ≤ alpha n * log n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht n hm) (alpha_nonneg n))
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    by_cases hp : n.Prime
    · rw [exact_increment hp c]
      exact ih.trans (le_add_of_nonneg_right (mul_nonneg
        (div_nonneg (alpha_nonneg n) (Nat.cast_nonneg _)) (sub_nonneg.mpr (ht n hn))))
    · rw [alpha_succ,moment_succ,if_neg hp,if_neg hp,add_zero]
      exact ih

theorem product_upper {m n : ℕ} {c : ℝ} (hm : m ≤ n)
    (ht : ∀ q : ℕ, m ≤ q → log q ≤ moment q + c) :
    alpha n * log n ≤ alpha m * (moment m + c) := by
  refine le_trans (mul_le_mul_of_nonneg_left (ht n hm) (alpha_nonneg n)) ?_
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    by_cases hp : n.Prime
    · rw [exact_increment hp c]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (alpha_nonneg n) (Nat.cast_nonneg _)) (sub_nonpos.mpr (ht n hn)))).trans ih
    · rw [alpha_succ,moment_succ,if_neg hp,if_neg hp,add_zero]
      exact ih

theorem log_factorial_lower (n : ℕ) (hn : 0 < n) :
    n * log (n+1:ℝ) - n ≤ log n.factorial := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    linarith only [LogBounds.log_two_bounds.2]
  | succ n hn ih =>
    have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (n+1+1:ℝ)/(n+1:ℝ))
    rw [log_div (by positivity) (by positivity)] at h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n+1)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at hmul
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n)]
    linarith only [hmul,ih]

theorem moment_lower (n : ℕ) (hn : 2 ≤ n) : log n ≤ moment n + 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hm : 0 < m := by omega
  have h : log m.factorial ≤ m * moment (m+1) := by
    rw [← contributions]
    change _ ≤ (m:ℝ) * (∑ q ∈ primesUpTo m, log q / (q-1:ℝ))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hp := (mem_primesUpTo.mp hq).2
    have hq1 : (1:ℝ) < q := by exact_mod_cast hp.one_lt
    have hdiv : (q-1) * m.factorial.factorization q ≤ m :=
      (Nat.sub_one_mul_factorization_factorial hp).trans_le (Nat.sub_le _ _)
    have hdiv' : (q-1:ℝ) * (m.factorial.factorization q:ℝ) ≤ m := by
      rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp.one_le]
      exact_mod_cast hdiv
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hq1)]
    linarith only [mul_le_mul_of_nonneg_right hdiv' (log_nonneg hq1.le)]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hm : (0:ℝ) < m)
  rw [Nat.cast_succ]
  linarith only [h,log_factorial_lower m hm]

end Arratia.Product
