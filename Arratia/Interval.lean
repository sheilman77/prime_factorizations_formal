module

public import Arratia.ThetaSeven
public import Arratia.SelbergTail

@[expose] public section

/-!
# A soundness theorem for a prime block and an interval of arguments

The endpoint test has the form of the block transfer in the manuscript.
The bound for the rough count and the directed endpoint evaluations
still have to be certified for the supplied intervals.
-/

namespace Arratia.Interval
open Arithmetic Real

theorem rough_anti {p₀ p : ℕ} (hle : p₀ ≤ p) (y : ℝ) :
    roughCount p y ≤ roughCount p₀ y := by
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  intro q hq
  obtain ⟨hq₀,hprime⟩ := mem_primesBelow.mp hq
  exact hr q (mem_primesBelow.mpr ⟨hq₀.trans_le hle,hprime⟩)

/-- Bound the retained contributions using only primes above the upper
endpoint of the block. -/
theorem retained {p p₁ m B : ℕ} (hp₁ : p₁.Prime) (hpp : p ≤ p₁)
    (hpm : p₁ ≤ m) (hmB : m ≤ B) {b : ℝ} (hb : b ≤ alpha (B+1)) :
    b * ((primeCount m:ℝ) - primeCount p₁) ≤ weightedPrimeSum p m := by
  have hc : (primeCount m:ℝ) = primeCount p₁ + ((largerPrimes p₁ m).card:ℝ) := by
    rw [primeCount_split hp₁ (by exact_mod_cast hpm : (p₁:ℝ) ≤ m),primeCount_at_prime hp₁]
    push_cast
    ring
  rw [hc,add_sub_cancel_left,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans (b := weightedPrimeSum p₁ m)
  · apply Finset.sum_le_sum
    intro q hq
    have hqm := (mem_primesUpTo.mp (Finset.mem_filter.mp hq).1).1
    rw [Nat.floor_natCast] at hqm
    exact hb.trans (ThetaSeven.alpha_antitone (by omega))
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨ha,hl⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨ha,hpp.trans_lt hl⟩
    · exact fun q _ _ => alpha_nonneg q

/-- The numeric test for one rectangle, with the lower bound on prime
density denoted by r. In the manuscript r is 1/(log B - 1). -/
theorem block_sound {p₀ p p₁ A m B : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime)
    (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (hpm : p₁ ≤ m)
    (hA : 0 < A) (hAm : A ≤ m) (hmB : m ≤ B)
    {aLo aHi L r b E : ℝ}
    (hal : aLo ≤ alpha p₁) (hah : alpha p₀ ≤ aHi)
    (hL0 : 0 ≤ L) (hL : L ≤ log p₀)
    (hb0 : 0 ≤ b) (hb : b ≤ alpha (B+1))
    (hr : r ≤ (primeCount m:ℝ) / m)
    (hpos : 0 ≤ r - (primeCount p₁:ℝ)/A)
    (htheta : thetaBelow p ≤ (1017:ℝ)/1000*p₁)
    (hrough : (roughCount p₀ m:ℝ)/m - aLo ≤ E)
    (htest : E ≤ L/orientationConstant*b*(r - (primeCount p₁:ℝ)/A) -
      (1017:ℝ)/1000*aHi*p₁/(orientationConstant*A) + 1/B) :
    Master p m := by
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have ham : (A:ℝ) ≤ m := by exact_mod_cast hAm
  have hmb : (m:ℝ) ≤ B := by exact_mod_cast hmB
  have hm := hAr.trans_le ham
  have hcount : (roughCount p m:ℝ)/m - alpha p ≤ E := by
    refine le_trans (sub_le_sub ?_ (hal.trans (ThetaSeven.alpha_antitone h₁))) hrough
    exact div_le_div_of_nonneg_right (by exact_mod_cast rough_anti h₀ m) hm.le
  have hpi := sub_le_sub hr (div_le_div_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) (primeCount p₁)) hAr ham)
  rw [← sub_div] at hpi
  have hret : b*(r - (primeCount p₁:ℝ)/A) ≤ weightedPrimeSum p m / m := by
    refine (mul_le_mul_of_nonneg_left hpi hb0).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (retained hp₁ h₁ hpm hmB hb) hm.le
  have hlog := hL.trans (log_le_log (by exact_mod_cast hp₀.pos)
    (by exact_mod_cast h₀ : (p₀:ℝ) ≤ p))
  have htransfer := mul_le_mul hlog hret (mul_nonneg hb0 hpos) (hL0.trans hlog)
  have ha := (ThetaSeven.alpha_antitone h₀).trans hah
  have hdebit := mul_le_mul ha htheta (thetaBelow_nonneg p) ((alpha_nonneg p).trans ha)
  have hd := (div_le_div_of_nonneg_left
    (mul_nonneg (alpha_nonneg p) (thetaBelow_nonneg p)) hAr ham).trans
    (div_le_div_of_nonneg_right hdebit hAr.le)
  have hone := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hm hmb
  unfold Master
  rw [← div_le_div_iff_of_pos_right hm]
  simp only [orientationConstant] at htest ⊢
  simp only [div_eq_mul_inv] at hcount htest htransfer hd hone ⊢
  have hne : (m:ℝ) * (m:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have hcan := congrArg (fun x => x * alpha p) hne
  simp only [mul_inv_rev] at htest
  norm_num at htest ⊢
  linarith only [hcount,htest,htransfer,hd,hone,hcan]

end Arratia.Interval
