module

public import Arratia.EulerProduct

@[expose] public section

/-!
# The Chebyshev bound needed for the large vertices follows from the diagonal

At a prime `p`, the master inequality at `(p,p)` pays for the entire
contribution below `p` and one loop. The loop is enough to pay for the
extra `log p` by the elementary Euler-product inequality. Passing to the
last prime at most `y` therefore gives the bound with coefficient `11/10`
for every nonnegative real argument. This avoids an independent global
Chebyshev hypothesis in the graph reduction.
-/

namespace Arratia.Theta

open Arratia.Arithmetic

/-- The diagonal master inequality bounds the inclusive Chebyshev sum
at the same prime. -/
theorem theta_prime_le_of_diagonal {p : ℕ} (hp : p.Prime) (hm : Master p p) :
    theta p ≤ orientationConstant * (p : ℝ) := by
  have hload := (master_iff_load_le_capacity hp.one_le le_rfl).mp hm
  rw [explicitLoad_sum hp le_rfl, largerPrimes_self, Finset.sum_empty, add_zero,
    capacity] at hload
  have hEuler := EulerProduct.alpha_mul_log_le_orientationConstant p hp.one_le
  rw [theta_split hp le_rfl, largerPrimes_self, Finset.sum_empty, add_zero]
  apply (mul_le_mul_iff_right₀ (alpha_pos p)).mp
  have hcount := Nat.cast_nonneg (α := ℝ) (compositeCount p (p : ℝ))
  norm_num [orientationConstant] at hload hEuler ⊢
  nlinarith only [hcount, hload, hEuler]

/-- At an arbitrary cutoff we only need the diagonal inequality for the
primes up to that cutoff. The empty prime set contributes zero. -/
theorem theta_le_of_diagonal {y : ℝ} (hy : 0 ≤ y)
    (hdiag : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → Master p p) :
    theta y ≤ orientationConstant * y := by
  classical
  have hC : 0 < orientationConstant := by norm_num [orientationConstant]
  by_cases hne : (primesUpTo ⌊y⌋₊).Nonempty
  · let p := (primesUpTo ⌊y⌋₊).max' hne
    have hp : p ∈ primesUpTo ⌊y⌋₊ := Finset.max'_mem _ hne
    obtain ⟨hpf, hprime⟩ := mem_primesUpTo.mp hp
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hpf
    have heq : primesUpTo ⌊y⌋₊ = primesUpTo p := by
      ext q
      constructor
      · intro hq
        exact mem_primesUpTo.mpr ⟨Finset.le_max' _ _ hq, (mem_primesUpTo.mp hq).2⟩
      · intro hq
        obtain ⟨hqp, hqprime⟩ := mem_primesUpTo.mp hq
        exact mem_primesUpTo.mpr ⟨le_trans hqp hpf, hqprime⟩
    have htheta : theta y = theta p := by
      unfold theta
      rw [heq, Nat.floor_natCast]
    rw [htheta]
    exact (theta_prime_le_of_diagonal hprime (hdiag p hprime hpy)).trans
      (mul_le_mul_of_nonneg_left hpy hC.le)
  · rw [theta, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg hC.le hy

/-- Every instance of the Chebyshev upper bound used by the large-vertex
argument follows from the full master inequality. -/
theorem theta_le_of_master
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (y : ℝ) (hy : 0 ≤ y) : theta y ≤ orientationConstant * y :=
  theta_le_of_diagonal hy (fun p hp _ => hmaster p hp p le_rfl)

end Arratia.Theta
