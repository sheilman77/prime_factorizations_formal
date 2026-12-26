module

public import Arratia.ProductUniform
public import Arratia.SelbergTwelve
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A sharpened summation by parts for the large-prime sieve

Subtracting 7/(8x) leaves a decreasing nonnegative kernel. We estimate
the subtracted piece directly from the factorial moment, and use the
exact primitive for the residual kernel.
-/

namespace Arratia.Product
open Arithmetic Real Selberg

theorem log_three : (109:ℝ)/100 ≤ log 3 := by
  have h := LogBounds.partialSum_le_log (t:=3) (by norm_num) 4
  norm_num [LogBounds.partialSum,LogBounds.term,LogBounds.transform,Finset.sum_range_succ] at h
  linarith

theorem log_five : (16:ℝ)/10 ≤ log 5 := by
  have h := LogBounds.partialSum_le_log (t:=5) (by norm_num) 5
  norm_num [LogBounds.partialSum,LogBounds.term,LogBounds.transform,Finset.sum_range_succ] at h
  linarith

theorem small_power_gain {p : ℕ} (hp : 5 ≤ p) :
    (3:ℝ)/5 ≤ ∑ q ∈ primesUpTo p, (log q / (q-1:ℝ) - log q / q) := by
  have hs : ({2,3,5}:Finset ℕ) ⊆ primesUpTo p := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    apply mem_primesUpTo.mpr
    rcases hq with rfl|rfl|rfl <;> exact ⟨by omega,by decide⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
  · norm_num
    linarith only [LogBounds.log_two_bounds.1,log_three,log_five]
  · intro q hq _
    have hq1 : (1:ℝ) < q := by exact_mod_cast (mem_primesUpTo.mp hq).2.one_lt
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg hq1.le)
      (sub_pos.mpr hq1) (sub_le_self _ zero_le_one))

theorem primeSum_zero {p : ℕ} (hp : 98304 ≤ p) :
    primeSum p 0 ≤ log p - 811/1000 := by
  have h := small_power_gain (p:=p) (by omega)
  rw [Finset.sum_sub_distrib] at h
  have he : primeSum p 0 = ∑ q ∈ primesUpTo p, log q / q := by
    simp [primeSum,kernel,Selberg.power,div_eq_mul_inv]
  have hm := moment_large (n:=p+1) (by omega)
  change (∑ q ∈ primesUpTo p, log q / (q-1:ℝ)) + _ ≤ _ at hm
  rw [Nat.cast_succ] at hm
  have hpR : (98304:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have he' := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (p+1:ℝ)/p)
  rw [log_div (by positivity) hp0.ne',add_div,div_self hp0.ne'] at he'
  linarith only [he,h,hm,he',(div_le_iff₀ hp0).mpr (by linarith : (1:ℝ) ≤ (1/1000)*p)]

theorem primitive_deriv {s x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => primitive t s) (kernel x s) x := by
  by_cases h : s = 0
  · subst s
    simpa [primitive,kernel,Selberg.power] using Real.hasDerivAt_log hx.ne'
  simp only [primitive,if_neg h,kernel,Selberg.power]
  convert ((((Real.hasDerivAt_log hx.ne').const_mul s).exp).sub_const 1).div_const s using 1
  field_simp

theorem derivative {s x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => primitive t s - 7/8 * log t) (kernel x s - 7/8 / x) x := by
  rw [div_eq_mul_inv (7/8 : ℝ) x]
  exact
    ((primitive_deriv (s:=s) hx).sub ((Real.hasDerivAt_log hx.ne').const_mul (7/8)))

theorem integral_step {x s : ℝ} (hx : 1 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    kernel (x+1) s - 7/8 / (x+1) ≤
      (primitive (x+1) s - 7/8 * log (x+1)) - (primitive x s - 7/8 * log x) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨c,hc,hce⟩ := exists_hasDerivAt_eq_slope
    (fun t => primitive t s - 7/8 * log t)
    (fun t => kernel t s - 7/8 / t) (show x < x+1 by linarith)
    (fun t ht => (derivative (s:=s) (hx0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => derivative (hx0.trans ht.1))
  rw [show x+1-x=1 by ring, div_one] at hce
  exact (corrected_antitone (hx.trans hc.1.le) hc.2.le hs hs').trans_eq hce

theorem sharp_abel {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/8)
    (n : ℕ) (hn : 1 ≤ n) :
    primeSum n s - 7/8 * primeSum n 0 +
      (1071/1000*n - theta n) * (kernel n s - 7/8 / n) ≤
    1071/1000 * (1/8 + primitive n s - 7/8 * log n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp : primesUpTo 1 = ∅ := by decide
    norm_num [primeSum, hp, theta, primitive, kernel, Selberg.power]
  | succ n hn ih =>
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk := corrected_antitone hnr (le_add_of_nonneg_right zero_le_one) hs hs'
    have ha := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (Cheb.theta_upper_nat n))
    have hb := integral_step hnr hs hs'
    rw [primeSum_succ, primeSum_succ, Nat.cast_succ,
      show kernel (n+1) 0 = 1 / ((n:ℝ)+1) by simp [kernel,Selberg.power]]
    have heq (x : ℝ) : 7/8 / x = 7/8 * (1/x) := by ring
    simp only [heq] at ih ha hb ⊢
    linarith only [ih,ha,hb]

theorem sharp_primeSum {p : ℕ} (hp : 98304 ≤ p)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    primeSum p s + (497:ℝ)/8000 * log p + 23/40 ≤ 1071/1000 * primitive p s := by
  have hp1 : 1 ≤ p := by omega
  have hk : 0 ≤ kernel p s - 7/8 / p := by
    unfold kernel Selberg.power
    rw [← sub_div]
    have he := Real.one_le_exp_iff.mpr (mul_nonneg hs (Real.log_nonneg
      (by exact_mod_cast hp1 : (1:ℝ) ≤ p)))
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have h := mul_nonneg (sub_nonneg.mpr (Cheb.theta_upper_nat p)) hk
  linarith only [primeSum_zero hp,h,sharp_abel hs hs' p hp1]

end Arratia.Product
