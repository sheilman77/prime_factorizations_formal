module

public import Arratia.ChebUpperCore
public import Arratia.GridResults

@[expose] public section

/-!
# Global theta upper bound

The kernel-checked grid supplies the initial segment. The nonnegative
factorial weight then extends the result to every nonnegative argument.
-/

namespace Arratia.Cheb
open Arithmetic Real

theorem theta_upper_nat (n : ℕ) : theta n ≤ (1071:ℝ)/1000*n := by
  refine theta_from_initial ?_ n
  intro m hm
  rw [Grid.theta_succ]
  exact (Grid.thetaBound Grid.grid_estimates m hm).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem theta_upper (y : ℝ) (hy : 0 ≤ y) : theta y ≤ (1071:ℝ)/1000*y := by
  have he : theta y = theta ⌊y⌋₊ := by rw [theta,theta, Nat.floor_natCast]
  rw [he]
  exact (theta_upper_nat _).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hy) (by norm_num))

theorem theta_orientation (y : ℝ) (hy : 0 ≤ y) : theta y ≤ orientationConstant*y :=
  (theta_upper y hy).trans
    (mul_le_mul_of_nonneg_right (by norm_num [orientationConstant]) hy)

theorem theta_below (p : ℕ) : thetaBelow p ≤ (1071:ℝ)/1000*p := by
  cases p with
  | zero => simp [thetaBelow,primesBelow]
  | succ p =>
    rw [← Grid.theta_succ,Nat.cast_succ]
    linarith only [theta_upper_nat p]

end Arratia.Cheb
