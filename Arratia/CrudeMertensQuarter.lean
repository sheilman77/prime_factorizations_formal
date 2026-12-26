module

public import Arratia.CrudeMertensPairs

@[expose] public section

/-!
# A stronger finite product estimate for thresholds at least 241

The factor q/(q-1) is at most 5/4 from the third prime onwards. Treating
the first two prime contributions separately sharpens the mean bound and
gives α(p) log p ≥ 4/15.
-/

namespace Arratia.CrudeMertens

open Arratia.Arithmetic

noncomputable def correction (q : ℕ) : ℝ :=
  (if q = 2 then 3/8 * Real.log 2 else 0) + (if q = 3 then 1/12 * Real.log 3 else 0)

theorem correction_bound {p : ℕ} (hp : 4 ≤ p) :
    (∑ q ∈ primesBelow p, correction q) ≤ (3:ℝ)/8 := by
  have h2 : 2 ∈ primesBelow p := mem_primesBelow.mpr ⟨by omega,by decide⟩
  have h3 : 3 ∈ primesBelow p := mem_primesBelow.mpr ⟨by omega,by decide⟩
  simp only [correction, Finset.sum_add_distrib, Finset.sum_ite_eq', h2, h3, if_true]
  linarith only [log_two_lt_seven_tenths,log_three_lt_eleven_tenths]

theorem exponent_refined (p N : ℕ) {q : ℕ} (hp : q.Prime) :
    Real.log q * exponentMass p N q ≤
      (5/4 * (Real.log q/q) + correction q) * mass p N := by
  have h := exponentMass_le p N hp
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hp.one_le)
  rcases eq_or_ne q 2 with rfl | h2
  · norm_num [correction] at hlog h ⊢
    linarith only [mul_le_mul_of_nonneg_left h hlog]
  rcases eq_or_ne q 3 with rfl | h3
  · norm_num [correction] at hlog h ⊢
    linarith only [mul_le_mul_of_nonneg_left h hlog]
  have h5 : 5 ≤ q := by
    have hq1 := hp.one_lt
    have h4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    omega
  have h5r : (5:ℝ) ≤ q := by exact_mod_cast h5
  have he : (q:ℝ) * exponentMass p N q ≤ 5/4 * mass p N := by
    linarith only [h, mul_le_mul_of_nonneg_right h5r (exponentMass_nonneg p N q)]
  simp only [correction, if_neg h2, if_neg h3, add_zero]
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < q)]
  linarith only [mul_le_mul_of_nonneg_left he hlog]

theorem refined_log_moment {p : ℕ} (hp : 4 ≤ p) (N : ℕ) :
    (∑ m ∈ Nat.smoothNumbersUpTo N p, Real.log m * (m:ℝ)⁻¹) ≤
      (5/4 * (Real.log p + 7/5) + 3/8) * mass p N := by
  calc
    _ = ∑ m ∈ Nat.smoothNumbersUpTo N p, ∑ q ∈ primesBelow p,
        Real.log q * ((m.factorization q:ℝ) * (m:ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [smooth_log_eq (Nat.mem_smoothNumbersUpTo.mp hm).2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ q ∈ primesBelow p, Real.log q * exponentMass p N q := by
      rw [Finset.sum_comm]
      simp only [exponentMass, Finset.mul_sum]
    _ ≤ ∑ q ∈ primesBelow p, (5/4 * (Real.log q/q) + correction q) * mass p N :=
      Finset.sum_le_sum (fun q hq => exponent_refined p N (mem_primesBelow.mp hq).2)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg p N)
      linarith only [correction_bound hp, sharper_log_prime_sum (by omega : 0 < p)]

theorem lower_four_fifteenths {p : ℕ} (hp : 241 ≤ p) :
    (4:ℝ)/15 ≤ alpha p * Real.log p := by
  have hl := LongRange.log_lower hp
  have h := alpha_lower_of_mean (p := p) (K := 5/4 * (Real.log p + 7/5) + 3/8)
    (by linarith) (refined_log_moment (by omega))
  linarith only [h,mul_le_mul_of_nonneg_left hl (alpha_nonneg p)]

theorem lower_quarter {p : ℕ} (hp : 241 ≤ p) :
    (1:ℝ)/4 ≤ alpha p * Real.log p :=
  (by norm_num : (1:ℝ)/4 ≤ 4/15).trans (lower_four_fifteenths hp)

end Arratia.CrudeMertens
