module

public import Arratia.CrudeMertensMoment
public import Arratia.Factorial

@[expose] public section

/-!
# An elementary lower bound on the finite Euler product

Among the p-smooth positive integers through any N, the mean logarithm
under reciprocal weights is at most 4 log p. At least half the weight is
therefore on integers through p^8. Its mass is bounded by the full harmonic
sum through p^8, uniformly in N. Taking the limit in the reciprocal Euler
product gives the stated lower bound, independently of prime estimates.
-/

namespace Arratia.CrudeMertens

open Arratia.Arithmetic

theorem moment_upper {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Nat.smoothNumbersUpTo N p, Real.log m * (m:ℝ)⁻¹) ≤
    4 * Real.log p * mass p N := by
  exact (logMoment_le p N).trans (by
    linarith only [mul_le_mul_of_nonneg_left (Factorial.log_prime_sum hp) (mass_nonneg p N)])

theorem mass_le_two_harmonic {p : ℕ} (hp : 1 < p) (N : ℕ) :
    mass p N ≤ 2 * harmonic (p^8) := by
  let S := Nat.smoothNumbersUpTo N p
  let A := S.filter (· ≤ p^8)
  let B := S.filter (fun m => ¬m ≤ p^8)
  have hsplit : (∑ m ∈ A, (m:ℝ)⁻¹) + (∑ m ∈ B, (m:ℝ)⁻¹) = mass p N :=
    Finset.sum_filter_add_sum_filter_not S (· ≤ p^8) _
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hp0 : 0 < p := by omega
  have hlarge : 8 * Real.log p * (∑ m ∈ B, (m:ℝ)⁻¹) ≤
      4 * Real.log p * mass p N := by
    calc
      _ ≤ ∑ m ∈ B, Real.log m * (m:ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro m hm
        have hm' : p^8 ≤ m := Nat.le_of_not_ge (Finset.mem_filter.mp hm).2
        have h := Real.log_le_log
          (by exact_mod_cast Nat.pow_pos hp0 (n := 8) : (0:ℝ) < (p:ℝ)^8)
          (by exact_mod_cast hm' : (p:ℝ)^8 ≤ m)
        rw [Real.log_pow] at h
        exact mul_le_mul_of_nonneg_right (by simpa using h) (by positivity)
      _ ≤ ∑ m ∈ S, Real.log m * (m:ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro m hm _
        have hpos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers
          (Nat.mem_smoothNumbersUpTo.mp hm).2)
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) (by positivity)
      _ ≤ _ := moment_upper hp0 N
  have hhalf : 2 * (∑ m ∈ B, (m:ℝ)⁻¹) ≤ mass p N := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hlarge]
  have hsmall : (∑ m ∈ A, (m:ℝ)⁻¹) ≤ harmonic (p^8) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => by positivity)
    intro m hm
    obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hm
    have hpos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers
      (Nat.mem_smoothNumbersUpTo.mp hs).2)
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  linarith only [hsmall, hhalf, hsplit]

theorem inv_alpha_le_two_harmonic {p : ℕ} (hp : 1 < p) :
    (alpha p)⁻¹ ≤ 2 * harmonic (p^8) := by
  classical
  have hsum := EulerProduct.reciprocal_smooth_hasSum p
  apply le_of_tendsto hsum
  refine Filter.Eventually.of_forall ?_
  intro T
  let N := T.sup (fun m : p.smoothNumbers => m.1)
  have hsub : T.image Subtype.val ⊆ Nat.smoothNumbersUpTo N p := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨Finset.le_sup (f := Subtype.val) hk, k.2⟩
  calc
    _ = ∑ m ∈ T.image Subtype.val, (m:ℝ)⁻¹ := by
      rw [Finset.sum_image (Subtype.val_injective.injOn)]
    _ ≤ mass p N := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ ≤ _ := mass_le_two_harmonic hp N

/-- Elementary Mertens lower bound at all thresholds at least four. -/
theorem lower_eighteen {p : ℕ} (hp : 4 ≤ p) :
    (1:ℝ)/18 ≤ alpha p * Real.log p := by
  have h := (inv_alpha_le_two_harmonic (by omega : 1 < p)).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (p^8)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Nat.cast_pow, Real.log_pow] at h
  have hl := log_lower_one (by exact_mod_cast hp : (4:ℝ) ≤ p)
  have hu : (alpha p)⁻¹ ≤ 18 * Real.log p := by norm_num at h; linarith
  have hmul := mul_le_mul_of_nonneg_left hu (alpha_nonneg p)
  rw [mul_inv_cancel₀ (alpha_pos p).ne'] at hmul
  linarith

theorem lower {p : ℕ} (_hp : p.Prime) (hp7 : 7 ≤ p) :
    (1:ℝ)/1000 ≤ alpha p * Real.log p :=
  le_trans (by norm_num : (1:ℝ)/1000 ≤ 1/18) (lower_eighteen (by omega))

end Arratia.CrudeMertens
