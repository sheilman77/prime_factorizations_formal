module

public import Arratia.SmallTailTransfer
public import Arratia.EulerProduct
public import Arratia.SelbergSum
public import Arratia.Scan
public import Mathlib.NumberTheory.Primorial

@[expose] public section

/-!
# A polynomial cutoff for the master inequality

The estimates here use the primorial bound, a central binomial coefficient
and a short exponential quadrature. All constants are rational.
-/

namespace Arratia.LongRange
open Arithmetic Real

theorem elementary_theta (y : ℝ) (hy : 0 ≤ y) : theta y ≤ (7:ℝ)/5*y := by
  let m := ⌊y⌋₊
  have he : theta y = log (primorial m) := Scan.theta_eq_log_prim (m+1)
  rw [he]
  have h := Real.log_le_log (by exact_mod_cast primorial_pos m : (0:ℝ) < primorial m)
    (by exact_mod_cast primorial_le_four_pow m : (primorial m:ℝ) ≤ 4^m)
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
  have h' := mul_le_mul_of_nonneg_left log_two_lt_seven_tenths.le (Nat.cast_nonneg (α := ℝ) m)
  have hm : (m:ℝ) ≤ y := Nat.floor_le hy
  norm_num at h
  linarith

theorem log_lower {p : ℕ} (hp : 241 ≤ p) : 5 ≤ log p := by
  have h : (2:ℝ)^15 ≤ (p:ℝ)^2 :=
    (by norm_num : (2:ℝ)^15 ≤ 241^2).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) _)
  have hh := Real.log_le_log (by norm_num) h
  rw [log_pow,log_pow] at hh
  norm_num at hh
  linarith [LogBounds.log_two_bounds.1]

theorem count_lower {y : ℝ} (hy : 241 ≤ y) :
    y ≤ 3 * (primeCount y : ℝ) * log y := by
  let n := ⌊y⌋₊ / 2
  have hfy : 241 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hn : 0 < n := by unfold n; omega
  have hn2 : 2*n ≤ ⌊y⌋₊ := by unfold n; omega
  have hnn : (2*n:ℝ) ≤ y :=
    (show (2*n:ℝ) ≤ ⌊y⌋₊ by exact_mod_cast hn2).trans (Nat.floor_le (by linarith))
  have hnn' : y ≤ 2*n+2 := by
    have hf : (⌊y⌋₊:ℝ) ≤ 2*n+1 := by exact_mod_cast (show ⌊y⌋₊ ≤ 2*n+1 by unfold n; omega)
    linarith [Nat.lt_floor_add_one y]
  have hc : (primesUpTo (2*n)).card ≤ primeCount y := by
    apply Finset.card_le_card
    intro q hq
    exact mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hq).1.trans hn2,(mem_primesUpTo.mp hq).2⟩
  have h1 : (2:ℝ)^n ≤ (2*(n:ℝ)) ^ (primesUpTo (2*n)).card := by
    exact_mod_cast (SmallTail.two_pow_le_centralBinom n).trans
      (SmallTail.centralBinom_le_pow_primeCount hn)
  have h2 : (2:ℝ)^n ≤ y ^ primeCount y :=
    (h1.trans (pow_le_pow_left₀ (by positivity) hnn _)).trans
      (pow_le_pow_right₀ (by linarith) hc)
  have h := Real.log_le_log (by positivity) h2
  rw [log_pow,log_pow] at h
  linarith only [hy,hnn',h,mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.1
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem log_140 : log 140 ≤ 5 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log_19 : log 19 ≤ 3 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log_linear {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + x/a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  linarith

/-- The only analytic loss bound needed in the polynomial range. -/
theorem loss_comparison {L u : ℝ} (hL : 5 ≤ L) (hu : 19 ≤ u) :
    (-(23:ℝ)/20*u + 23/20 * ((log 140 + 2*log u + log L) / L) +
      7/5 * ((23/10)/L + 483/100)) ≤ -(log 140 + 2*log u) := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have h1 := log_linear hu0 (by norm_num : (0:ℝ) < 19)
  have h2 := log_linear hL0 (by norm_num : (0:ℝ) < 5)
  have h3 : log 140 + 2*log u ≤ 11 + 2*(u-19)/19 := by linarith [log_140,log_19]
  have h4 : log L ≤ 17/10 + (L-5)/5 := by linarith [log_five_lt_seventeen_tenths]
  have hd : (log 140 + 2*log u + log L)/L ≤ (11+2*(u-19)/19+17/10)/5 := by
    apply (div_le_iff₀ hL0).mpr
    nlinarith only [h3,h4,hL,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL)]
  have hx : (23/10)/L ≤ (23:ℝ)/50 := by rw [div_le_iff₀ hL0]; linarith
  linarith only [hu,hd,h3,hx]

end Arratia.LongRange
