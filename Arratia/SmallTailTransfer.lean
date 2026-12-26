module

public import Arratia.Coverage
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section

/-!
# Lower bounds for the transferred mass using only a central binomial

The head start y ≥ p^16 makes weak, fully elementary estimates effective.
A telescoping comparison over odd integers gives α(q) ≥ 1/(2√q) for each
prime. A lower bound for the number of primes follows from the elementary
factorization of the central binomial coefficient.
-/

namespace Arratia.SmallTail

open Arratia.Arithmetic

theorem two_pow_le_centralBinom (n : ℕ) : 2 ^ n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    calc
      (n + 1) * (2 ^ n * 2) = 2 * (n+1) * 2^n := by ring
      _ ≤ 2 * (2*n+1) * Nat.centralBinom n := Nat.mul_le_mul (by omega) ih

theorem centralBinom_le_pow_primeCount {n : ℕ} (hn : 0 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ (primesUpTo (2*n)).card := by
  have hprod : (∏ q ∈ primesUpTo (2*n), q ^ (Nat.centralBinom n).factorization q) =
      Nat.centralBinom n := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    unfold primesUpTo
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose! h
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  calc
    _ = _ := hprod.symm
    _ ≤ ∏ _q ∈ primesUpTo (2*n), 2*n :=
      Finset.prod_le_prod (fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n))
    _ = _ := Finset.prod_const _

/-- Uniform on the bounded range, with no use of an explicit prime theorem. -/
theorem count_lower {M : ℕ} (hM : 2 ≤ M) (hM' : M ≤ 2^128) :
    M ≤ 384 * (primesUpTo M).card := by
  let n := M / 2
  have hn : 0 < n := by unfold n; omega
  have h2n : 2*n ≤ M := by unfold n; omega
  have hc : (primesUpTo (2*n)).card ≤ (primesUpTo M).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq1,hq2⟩ := mem_primesUpTo.mp hq
    exact mem_primesUpTo.mpr ⟨hq1.trans h2n,hq2⟩
  have hpow : 2^n ≤ (2:ℕ)^(128 * (primesUpTo (2*n)).card) := by
    rw [pow_mul]
    exact (two_pow_le_centralBinom n).trans
      ((centralBinom_le_pow_primeCount hn).trans
        (Nat.pow_le_pow_left (h2n.trans hM') _))
  have hnle := (pow_le_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).mp hpow
  have hM3 : M ≤ 3*n := by unfold n; omega
  omega

theorem alpha_le_one (p : ℕ) : alpha p ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro q hq
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (mem_primesBelow.mp hq).2.one_lt.le
    exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hq1)
  · intro q _
    exact sub_le_self _ (by positivity)

theorem alpha_odd_step {q : ℕ} (hq : 3 ≤ q) (he : ¬(q+1).Prime) :
    ((q:ℝ) - 2) * alpha q ^ 2 ≤ (q:ℝ) * alpha (q+2) ^ 2 := by
  rw [show q + 2 = q + 1 + 1 by omega, alpha_succ (q+1), if_neg he, alpha_succ q]
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  split
  · have hStep : (q:ℝ) - 2 ≤ q * (1 - (q:ℝ)⁻¹) ^ 2 := by
      field_simp
      nlinarith
    calc
      _ ≤ (q * (1 - (q:ℝ)⁻¹) ^ 2) * alpha q ^ 2 :=
        mul_le_mul_of_nonneg_right hStep (sq_nonneg _)
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The product over odd integers telescopes after squaring the factors. -/
theorem alpha_odd_lower (k : ℕ) :
    1 ≤ 4 * (((2*k+3 : ℕ):ℝ) - 2) * alpha (2*k+3) ^ 2 := by
  induction k with
  | zero =>
    norm_num [alpha, primesBelow, Finset.prod_filter, Finset.prod_range_succ]
  | succ k ih =>
    let q := 2*k + 3
    have he : ¬(q+1).Prime := by
      intro hp
      have ho := hp.odd_of_ne_two (by unfold q; omega)
      obtain ⟨a,ha⟩ := ho
      unfold q at ha
      omega
    have hStep := alpha_odd_step (by unfold q; omega : 3 ≤ q) he
    rw [show 2 * (k+1) + 3 = q+2 by unfold q; omega]
    change 1 ≤ 4 * ((q:ℝ) - 2) * alpha q ^ 2 at ih
    push_cast
    linarith

theorem alpha_prime_lower {q : ℕ} (hq : q.Prime) :
    1 ≤ 4 * (q:ℝ) * alpha q ^ 2 := by
  by_cases h : q = 2
  · subst q
    norm_num [alpha, primesBelow, Finset.prod_filter, Finset.prod_range_succ]
  · obtain ⟨k,hk⟩ := hq.odd_of_ne_two h
    have h1 := hq.one_lt
    have eq : q = 2 * (k-1) + 3 := by omega
    have hlow := alpha_odd_lower (k-1)
    rw [← eq] at hlow
    linarith [sq_nonneg (alpha q)]

theorem alpha_lower_uniform {q B : ℕ} (hq : q.Prime) (hqB : q ≤ B^2) :
    1 ≤ 2 * (B:ℝ) * alpha q := by
  have hsq : 1 ≤ (2 * (B:ℝ) * alpha q)^2 := by
    calc
      _ ≤ 4 * (q:ℝ) * alpha q ^ 2 := alpha_prime_lower hq
      _ ≤ 4 * ((B:ℝ)^2) * alpha q ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqB) (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  have hn : 0 ≤ 2 * (B:ℝ) * alpha q :=
    mul_nonneg (by positivity) (alpha_nonneg _)
  nlinarith

end Arratia.SmallTail
