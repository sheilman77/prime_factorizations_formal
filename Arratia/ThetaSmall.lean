module

public import Arratia.ThetaEndpoints
public import Arratia.SmallTailDiscrepancy

@[expose] public section

/-!
# Unconditional master inequalities through prime 31

For each prime the numerical witness contains its number of smaller primes,
its terminal integer, and an upper bound for fifteen times the discrepancy.
Every comparison is discharged by the kernel. The continuation from the
terminal integer to infinity is an analytic theorem.
-/

namespace Arratia.ThetaSmall

open Arratia.Arithmetic Arratia.ThetaEndpoints Arratia.SmallTail

/-- Starting inclusion-exclusion at the period 30 improves the elementary
discrepancy factor to 7/60 for every threshold at least seven. -/
theorem refined_discrepancy {p : ℕ} (hp : 7 ≤ p) {y : ℝ} (hy : 0 ≤ y) :
    |error p y| ≤ (7 : ℝ)/60 * 2^(primesBelow p).card := by
  induction p, hp using Nat.le_induction generalizing y with
  | base =>
    have hcard : (primesBelow 7).card = 3 := by decide
    rw [hcard]
    exact (rough_seven_abs hy).trans (by norm_num)
  | succ p _ ih =>
    by_cases hp : p.Prime
    · have hnot : p ∉ primesBelow p := by simp
      rw [primesBelow_succ_of_prime hp, Finset.card_insert_of_notMem hnot, pow_succ]
      have h := error_step_abs hp (z := (7 : ℝ)/60 * 2^(primesBelow p).card)
        (fun {_} hz => ih hz) hy
      linarith only [h]
    · rw [error_unchanged (primesBelow_succ_of_not_prime hp), primesBelow_succ_of_not_prime hp]
      exact ih hy

/-- For p ≥ 7 the discrepancy numerator is certified by counting the
smaller primes. The row covers all real inputs above p. -/
theorem checked_row {p N d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hd : 7 * 2^(primesBelow p).card ≤ 4*d) (h : rowTail p N d = true)
    {y : ℝ} (hy : (p : ℝ) ≤ y) : Master p y := by
  apply rowTail_sound hp _ h hy
  intro z hz
  have he := (abs_le.mp (refined_discrepancy hp7 hz)).2
  have hc : (7 : ℝ) * 2^(primesBelow p).card ≤ 4*d := by exact_mod_cast hd
  exact he.trans (by linarith only [hc])

theorem master_eleven {y : ℝ} (hy : (11 : ℝ) ≤ y) : Master 11 y :=
  checked_row (N := 31) (d := 28) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

theorem master_thirteen {y : ℝ} (hy : (13 : ℝ) ≤ y) : Master 13 y :=
  checked_row (N := 79) (d := 56) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

theorem master_seventeen {y : ℝ} (hy : (17 : ℝ) ≤ y) : Master 17 y :=
  checked_row (N := 131) (d := 112) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

theorem master_nineteen {y : ℝ} (hy : (19 : ℝ) ≤ y) : Master 19 y :=
  checked_row (N := 307) (d := 224) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

theorem master_twenty_three {y : ℝ} (hy : (23 : ℝ) ≤ y) : Master 23 y :=
  checked_row (N := 751) (d := 448) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

theorem master_twenty_nine {y : ℝ} (hy : (29 : ℝ) ≤ y) : Master 29 y :=
  checked_row (N := 1877) (d := 896) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

end Arratia.ThetaSmall
