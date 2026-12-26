module

public import Arratia.ProductSquares
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Integrating the decreasing upper bound on the weighted floor error. -/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def areaFirst (x y : ℝ) := x^2*y/2 - x*y^2/12 + y^3/144
def areaLast (x y : ℝ) :=
  areaFirst x (x/2) + x^3/3 * (log y - log (x/2)) + ((x-y)^3 - (x/2)^3)/3
def area (x y : ℝ) := if 2*y ≤ x then areaFirst x y else areaLast x y

theorem first_est {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*b ≤ x) :
    lossFirst x b ≤ lossFirst x a ∧
    (b-a)*lossFirst x b ≤ areaFirst x b - areaFirst x a := by
  unfold lossFirst areaFirst
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hab)
      (show 0 ≤ 8*x-b-a by linarith)]
  · linarith only [mul_nonneg (sq_nonneg (b-a))
      (show 0 ≤ 12*x-2*b-a by linarith)]

theorem last_anti {x a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ x) :
    lossLast x b ≤ lossLast x a := by
  have hb' := ha.trans_le hab
  have hx := hb'.trans_le hb
  have he : 3*a*b*(2*x-a-b) ≤ x^3 := by
    have ha' := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ 2*x-a-b by linarith)
    have hd := mul_nonneg (sq_nonneg ((a+b)/2-2*x/3)) (show 0 ≤ 3*(a+b)+2*x by positivity)
    linarith only [ha',hd,show 0 ≤ x^3 by positivity]
  unfold lossLast
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr he)]

theorem last_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (areaLast x) (lossLast x a) a := by
  unfold areaLast lossLast
  convert ((((Real.hasDerivAt_log ha.ne').sub_const (log (x/2))).const_mul
    (x^3/3)).const_add (areaFirst x (x/2))).add
    (((((hasDerivAt_id' a).const_sub x).pow 3).sub_const ((x/2)^3)).div_const 3) using 1
  ring

theorem last_est {x a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ x) :
    (b-a)*lossLast x b ≤ areaLast x b - areaLast x a := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨c,hc,hce⟩ := exists_hasDerivAt_eq_slope
    (areaLast x) (lossLast x) hlt
    (fun t ht => (last_deriv (ha.trans_le ht.1) _).continuousAt.continuousWithinAt)
    (fun t ht => last_deriv (ha.trans ht.1) _)
  exact (le_div_iff₀' (sub_pos.mpr hlt)).mp ((last_anti (ha.trans hc.1) hc.2.le hb).trans_eq hce)

theorem match_loss {x : ℝ} (hx : 0 < x) :
    lossLast x (x/2) ≤ lossFirst x (x/2) ∧ areaFirst x (x/2) = areaLast x (x/2) := by
  unfold lossLast lossFirst areaLast
  constructor
  · field_simp
    linarith only [show 0 ≤ x^3 by positivity, sq_nonneg x]
  · ring

theorem area_step {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
    ceilingLoss x b ≤ ceilingLoss x a ∧
    (b-a)*ceilingLoss x b ≤ area x b - area x a := by
  unfold ceilingLoss area
  by_cases h : 2*b ≤ x
  · simp only [if_pos h,if_pos (show 2*a ≤ x by linarith)]
    exact first_est ha hab h
  simp only [if_neg h]
  by_cases h' : 2*a ≤ x
  · simp only [if_pos h']
    obtain ⟨hm,he⟩ := match_loss hx
    obtain ⟨ha',hd⟩ := first_est ha (by linarith : a ≤ x/2)
      (show 2*(x/2) ≤ x by linarith)
    have hu := (last_anti (by positivity : 0 < x/2) (by linarith) hb).trans hm
    refine ⟨hu.trans ha',?_⟩
    have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ x/2-a by linarith)
    linarith only [hd,he,hv,last_est (show 0 < x/2 by positivity) (by linarith) hb]
  · simp only [if_neg h']
    exact ⟨last_anti (by linarith) hab hb,last_est (by linarith) hab hb⟩

theorem ceiling_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    0 ≤ ceilingLoss x y := by
  refine le_trans ?_ (area_step hx hy hyx le_rfl).1
  simp only [ceilingLoss,if_neg (by linarith : ¬ 2*x ≤ x),lossLast,sub_self]
  simp
  positivity

theorem area_total {x : ℝ} (hx : 0 < x) : area x x ≤ 4195/10000*x^3 := by
  simp only [area,if_neg (by linarith : ¬ 2*x ≤ x),areaLast,areaFirst,
    log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2
    (show 0 ≤ x^3 by positivity),show 0 ≤ x^3 by positivity]

end
end Arratia.Product
