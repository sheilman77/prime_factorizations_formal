module

public import Arratia.Arithmetic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# The elementary Euler-product bound for orientation weights

The finite Euler product contains every reciprocal `1/m` with `1 ≤ m < p`.
Comparison with the harmonic sum therefore gives `α(p) log p ≤ 1`.  This
bound is elementary and independent of the explicit analytic prime estimates.
-/

namespace Arratia.EulerProduct

open scoped BigOperators
open Arithmetic

noncomputable def naturalReciprocal : ℕ →* ℝ where
  toFun := fun n => (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intro m n; simp [Nat.cast_mul, mul_inv_rev, mul_comm]

theorem prime_reciprocal_norm_lt_one {p : ℕ} (hp : p.Prime) :
    ‖naturalReciprocal p‖ < 1 := by
  change ‖(p : ℝ)⁻¹‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_lt_one₀ (by exact_mod_cast hp.pos)]
  exact_mod_cast hp.one_lt

/-- Sum of the reciprocals of all positive `p`-smooth integers. -/
theorem reciprocal_smooth_hasSum (p : ℕ) :
    HasSum (fun m : p.smoothNumbers => (m.1 : ℝ)⁻¹) (alpha p)⁻¹ := by
  have h := _root_.EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := naturalReciprocal) (fun {_} hp => prime_reciprocal_norm_lt_one hp) p
  simpa [naturalReciprocal, alpha, primesBelow, Nat.primesBelow, one_div,
    Finset.prod_inv_distrib] using h.2

/-- The harmonic sum is a finite subsum of the reciprocal smooth-number
Euler product. -/
theorem harmonic_le_inverse_alpha (p : ℕ) (hp : 1 ≤ p) :
    (harmonic (p-1) : ℝ) ≤ (alpha p)⁻¹ := by
  classical
  let emb : Fin (p-1) ↪ p.smoothNumbers :=
    { toFun := fun i => ⟨i.1+1, Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩
      inj' := by
        intro i j hij
        apply Fin.ext
        have h := congrArg Subtype.val hij
        dsimp at h
        omega }
  have h := sum_le_hasSum (Finset.univ.map emb)
    (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m.1)) (reciprocal_smooth_hasSum p)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_map] at h
  exact h

/-- The elementary bound used to ensure that every fractional orientation
weight lies between zero and one. -/
theorem alpha_mul_log_le_one (p : ℕ) (hp : 1 ≤ p) :
    alpha p * Real.log (p : ℝ) ≤ 1 := by
  have hlog : Real.log (p : ℝ) ≤ (harmonic (p-1) : ℝ) := by
    simpa only [Nat.sub_add_cancel hp] using log_add_one_le_harmonic (p-1)
  have h := mul_le_mul_of_nonneg_left
    (hlog.trans (harmonic_le_inverse_alpha p hp)) (alpha_nonneg p)
  simpa only [mul_inv_cancel₀ (alpha_pos p).ne'] using h

theorem alpha_mul_log_le_orientationConstant (p : ℕ) (hp : 1 ≤ p) :
    alpha p * Real.log (p : ℝ) ≤ orientationConstant := by
  exact (alpha_mul_log_le_one p hp).trans (by norm_num [orientationConstant])

end Arratia.EulerProduct
