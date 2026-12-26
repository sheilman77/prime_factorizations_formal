module

public import Arratia.Coverage
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# An elementary uniform error for rough counts

Passing one prime removes exactly the rough multiples of that prime.  The
same recursion holds for the main term, so the discrepancy grows by at
most a factor two per sieved prime. No prime estimates are needed.
-/

namespace Arratia.SmallTail

open Arratia.Arithmetic

theorem primesBelow_succ_of_prime {p : ℕ} (hp : p.Prime) :
    primesBelow (p + 1) = insert p (primesBelow p) := by
  simp [primesBelow, Finset.range_add_one, Finset.filter_insert, hp]

theorem primesBelow_succ_of_not_prime {p : ℕ} (hp : ¬p.Prime) :
    primesBelow (p + 1) = primesBelow p := by
  simp [primesBelow, Finset.range_add_one, Finset.filter_insert, hp]

theorem roughCount_succ_of_not_prime {p : ℕ} (hp : ¬p.Prime) (y : ℝ) :
    roughCount (p + 1) y = roughCount p y := by
  unfold roughCount
  apply congrArg Finset.card
  ext m
  simp only [roughNumbers, Finset.mem_filter, Rough, primesBelow_succ_of_not_prime hp]

theorem roughNumbers_succ_of_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    roughNumbers (p+1) n = (roughNumbers p n).filter (fun m => ¬ p ∣ m) := by
  ext m
  simp only [roughNumbers, Finset.mem_filter, Rough, primesBelow_succ_of_prime hp,
    Finset.forall_mem_insert]
  tauto

/-- Multiplication by the new prime is a bijection onto the removed set. -/
theorem removed_rough_card {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (roughNumbers p (n/p)).card =
      ((roughNumbers p n).filter (fun m => p ∣ m)).card := by
  apply Finset.card_bij (fun a _ => a * p)
  · intro a ha
    obtain ⟨ha', hR⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha'
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos ha1 hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp han⟩, ?_⟩, dvd_mul_left _ _⟩
    intro q hq
    obtain ⟨hqp, hprime⟩ := mem_primesBelow.mp hq
    exact hprime.not_dvd_mul (hR q hq) (fun hd =>
      hqp.ne ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hd))
  · intro a _ b _ heq
    exact Nat.eq_of_mul_eq_mul_right hp.pos heq
  · intro b hb
    obtain ⟨hb', hd⟩ := Finset.mem_filter.mp hb
    obtain ⟨hbr, hR⟩ := Finset.mem_filter.mp hb'
    obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbr
    have heq := Nat.div_mul_cancel hd
    refine ⟨b/p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨?_, Nat.div_le_div_right hbn⟩, ?_⟩, heq⟩
    · exact Nat.div_pos (Nat.le_of_dvd hb1 hd) hp.pos
    · intro q hq hdq
      apply hR q hq
      rw [← heq]
      exact dvd_mul_of_dvd_left hdq _

theorem roughCount_succ_of_prime {p : ℕ} (hp : p.Prime) (y : ℝ) :
    roughCount p (y/p) + roughCount (p+1) y = roughCount p y := by
  unfold roughCount
  rw [Nat.floor_div_natCast, removed_rough_card hp, roughNumbers_succ_of_prime hp]
  exact Finset.card_filter_add_card_filter_not (fun m => p ∣ m)

/-- The elementary inclusion-exclusion discrepancy bound, uniform in real y. -/
theorem roughCount_abs_error (p : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |(roughCount p y : ℝ) - y * alpha p| ≤ (2 : ℝ) ^ (primesBelow p).card := by
  induction p generalizing y with
  | zero =>
    have hcount : roughCount 0 y = ⌊y⌋₊ := by
      have hall : roughNumbers 0 ⌊y⌋₊ = Finset.Icc 1 ⌊y⌋₊ := by
        ext m
        simp [roughNumbers, Rough, primesBelow]
      simp [roughCount, hall]
    rw [hcount]
    simp only [alpha, primesBelow, Finset.range_zero, Finset.filter_empty, Finset.prod_empty,
      mul_one, Finset.card_empty, pow_zero, abs_le]
    constructor <;> linarith [Nat.floor_le hy, Nat.lt_floor_add_one y]
  | succ p ih =>
    rw [alpha_succ]
    by_cases hp : p.Prime
    · have ih' := ih (div_nonneg hy (Nat.cast_nonneg p))
      have hcount : (roughCount p (y/p) : ℝ) + roughCount (p+1) y = roughCount p y := by
        exact_mod_cast roughCount_succ_of_prime hp y
      have hnot : p ∉ primesBelow p := by simp
      rw [if_pos hp, primesBelow_succ_of_prime hp, Finset.card_insert_of_notMem hnot, pow_succ]
      have heq : (roughCount (p+1) y : ℝ) - y * (alpha p * (1 - (p : ℝ)⁻¹)) =
          ((roughCount p y : ℝ) - y * alpha p) -
          ((roughCount p (y/p) : ℝ) - (y/p) * alpha p) := by
        rw [← hcount, div_eq_mul_inv]
        ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith [ih hy])
    · rw [if_neg hp, primesBelow_succ_of_not_prime hp, roughCount_succ_of_not_prime hp]
      exact ih hy

end Arratia.SmallTail
