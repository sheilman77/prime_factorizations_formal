module

public import Arratia.ProductFloor
public import Arratia.GridLow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# One-sided Chebyshev estimates suffice for the refined lower product

The log-product error from replacing the prime jump by −1/q is charged
to the telescoping difference 1/(q−1)−1/q.  Partial summation retains
the initial discrepancy between the proposed bound and theta.
-/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def weight (x : ℝ) : ℝ := 1/(x*log x)
def majorant (x : ℝ) : ℝ := x * (1 + 1/5 * ((log x)^2)⁻¹)
def integral (x : ℝ) : ℝ := log (log x) - 1/10 * ((log x)^2)⁻¹
def ThetaUpper : Prop := ∀ n : ℕ, 98304 ≤ n → theta n ≤ majorant n

theorem weight_pos {x : ℝ} (hx : 1 < x) : 0 < weight x := by
  have hl := log_pos hx
  have hx' : 0 < x := by linarith
  unfold weight
  positivity

theorem weight_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : weight y ≤ weight x := by
  have hx' : 0 < x := by linarith
  have hl := log_pos hx
  unfold weight
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hxy (log_le_log hx' hxy) hl.le (hx'.le.trans hxy))

def integrand (x y : ℝ) : ℝ :=
  (weight x - weight y) * (1 + 1/5 * ((log x)^2)⁻¹) + weight y * (2/5 / (log x)^3)

theorem integrand_deriv {x : ℝ} (hx : 1 < x) (y : ℝ) :
    HasDerivAt (fun t => integral t - weight y * majorant t) (integrand x y) x := by
  have hx' : 0 < x := by linarith
  have hl := log_pos hx
  have h := Real.hasDerivAt_log hx'.ne'
  have hi := (h.pow 2).inv (by positivity : (log x)^2 ≠ 0)
  unfold integral majorant
  convert ((h.log hl.ne').sub (hi.const_mul (1/10))).sub
    (((hasDerivAt_id' x).mul ((hi.const_mul (1/5)).const_add 1)).const_mul (weight y)) using 1
  unfold integrand weight
  simp only [Pi.inv_apply,Pi.pow_apply]
  field_simp
  ring

theorem majorant_step {x : ℝ} (hx : 1 < x) :
    weight (x+1) * (majorant (x+1) - majorant x) ≤ integral (x+1) - integral x := by
  obtain ⟨c,hc,hce⟩ := exists_hasDerivAt_eq_slope
    (fun t => integral t - weight (x+1) * majorant t)
    (fun t => integrand t (x+1)) (show x < x+1 by linarith)
    (fun t ht => (integrand_deriv (hx.trans_le ht.1) _).continuousAt.continuousWithinAt)
    (fun t ht => integrand_deriv (hx.trans ht.1) _)
  rw [show x+1-x=1 by ring, div_one] at hce
  have hn : 0 ≤ integrand c (x+1) := by
    have hl := log_pos (hx.trans hc.1)
    have hw := weight_pos (hx.trans (show x < x+1 by linarith))
    have hd := sub_nonneg.mpr (weight_anti (hx.trans hc.1) hc.2.le)
    unfold integrand
    positivity
  linarith only [hn,hce]

theorem alpha_jump {n : ℕ} (hn : 1 < n) :
    log (alpha (n+1+1)) - log (alpha (n+1)) ≥
      -(theta (n+1:ℕ) - theta n) * weight (n+1:ℕ) + 1/(n+1:ℕ) - 1/n := by
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) < (n+1:ℕ) := by push_cast; linarith
  have hnp : (0:ℝ) < (n+1:ℕ) := by linarith
  rw [Grid.theta_succ,Grid.theta_succ,alpha_succ (n+1)]
  simp only [thetaBelow,primesBelow,Finset.sum_filter,Finset.sum_range_succ]
  by_cases hp : (n+1).Prime
  · have hh : 0 < 1 - ((n+1:ℕ):ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ hnp).mpr hn1)
    rw [if_pos hp, if_pos hp, log_mul (alpha_pos _).ne' hh.ne']
    have hs := inverse_log_lower hh
    have hL := log_pos hn1
    rw [add_sub_cancel_left,add_sub_cancel_left]
    apply le_trans _ hs
    unfold weight
    have aux : (1 - ((n+1:ℕ):ℝ)⁻¹)⁻¹ = ((n+1:ℕ):ℝ)/n := by
      rw [Nat.cast_succ]
      field_simp
      ring_nf
      exact mul_inv_cancel₀ hn0.ne'
    rw [aux]
    field_simp
    push_cast
    linarith
  · rw [if_neg hp,if_neg hp,add_zero,sub_self,sub_self,neg_zero,zero_mul,zero_add]
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hn0 (by push_cast; linarith))

def slack (n : ℕ) : ℝ := (majorant n - theta n) * weight n
def score (n : ℕ) : ℝ := log (alpha (n+1)) + integral n - slack n - 1/n

theorem score_step (ht : ThetaUpper) {n : ℕ} (hn : 98304 ≤ n) :
    score n ≤ score (n+1) := by
  have hnr : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have ha := mul_le_mul_of_nonneg_left
    (weight_anti hnr (le_add_of_nonneg_right zero_le_one)) (sub_nonneg.mpr (ht n hn))
  have hb := alpha_jump (n:=n) (by omega)
  unfold score slack
  rw [Nat.cast_succ] at hb ⊢
  linarith only [ha,hb,majorant_step hnr]

theorem score_bound (ht : ThetaUpper) {n : ℕ} (hn : 98304 ≤ n) :
    score 98304 ≤ log (alpha (n+1) * log (n+1:ℕ)) := by
  have hnr : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0:ℝ) < n := by linarith
  have hm : score 98304 ≤ score n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      exact (ih (by exact_mod_cast (by omega : 1 < n)) (by positivity)).trans (score_step ht hn)
  have hl := log_pos hnr
  have hle := log_le_log hn0 (by push_cast;linarith : (n:ℝ) ≤ (n+1:ℕ))
  have hs := mul_nonneg (sub_nonneg.mpr (ht n hn)) (weight_pos hnr).le
  rw [log_mul (alpha_pos _).ne' (hl.trans_le hle).ne']
  refine hm.trans ?_
  unfold score slack integral
  linarith only [hs,log_le_log hl hle,show (0:ℝ) ≤ 1/n by positivity,
    show (0:ℝ) ≤ 1/10 * ((log n)^2)⁻¹ by positivity]

end
end Arratia.Product
