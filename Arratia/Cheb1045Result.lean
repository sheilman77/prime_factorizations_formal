module

public import Arratia.ChebBits
public import Arratia.Cheb1045

@[expose] public section

/-! # Directed numerical evaluation of the upper table -/

namespace Arratia.Cheb.U1045
open Arithmetic Real

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem p_mass : mass P = 16500170817 := by decide +kernel

theorem m_mass : mass M = 21134232408 := by decide +kernel

def pb : List ℕ := [0, 25849, 33219, 38073, 39068, 43923, 44594, 47004, 48073, 50443, 50874, 51292, 52479, 52854, 55235, 56724, 57548, 57813, 58328, 58579, 62667, 63219, 63575, 64093, 64429, 64594, 64918, 65235, 65391, 65545, 65698, 65849, 66147, 67681, 68454, 70112, 70552, 73309, 74676, 76653, 77142, 77747, 77879, 77944, 78826]

def mb : List ℕ := [10000, 15849, 23219, 28073, 34594, 37004, 40874, 42479, 45235, 45849, 48579, 49068, 49541, 52094, 53575, 53923, 54262, 54594, 54918, 55545, 56438, 57279, 58073, 58826, 59068, 59307, 59541, 59772, 60443, 60660, 60874, 61292, 61699, 61898, 62479, 62854, 63398, 66438, 66724, 67813, 68328, 68579, 68948, 69188, 69657, 69772, 70334, 70768, 71996, 72191, 72384, 72573, 72667, 73398, 73663, 74093, 74429, 74757, 75077, 75468, 75622, 75698, 75849, 75924, 76147, 76865, 77347, 78073, 78265, 78392, 78948]

theorem valid_pb : checkBits P pb = true := by decide +kernel

theorem valid_mb : checkBits M mb = true := by decide +kernel

theorem p_log : logLow P = 18073441783015806096 := by
  rw [(bits_values valid_pb).1]
  decide +kernel

theorem m_log : logHigh M = 28395817045280480728 := by
  rw [(bits_values valid_mb).2]
  decide +kernel

theorem large {n : ℕ} (hn : 216000 ≤ n) : theta n ≤ (1045:ℝ)/1000*n := by
  have hd : mass P ≤ mass M := by rw [p_mass,m_mass]; decide
  have hr := upper_rate hn okP okM same floor_test tail hd
  rw [p_log,m_log,p_mass,m_mass] at hr
  norm_num [B,T,K] at hr
  linarith only [hr,Nat.cast_nonneg (α:=ℝ) n]

end Arratia.Cheb.U1045

namespace Arratia.Cheb
open Arithmetic

theorem theta_1045_nat (n : ℕ) : theta n ≤ (1045:ℝ)/1000*n := by
  by_cases h : n ≤ 216000
  · rw [Grid.theta_succ]
    exact (Grid.thetaBound Grid.grid_estimates n h).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  exact U1045.large (by omega)

theorem theta_1045 (y : ℝ) (hy : 0 ≤ y) : theta y ≤ (1045:ℝ)/1000*y := by
  have he : theta y = theta ⌊y⌋₊ := by rw [theta,theta,Nat.floor_natCast]
  rw [he]
  exact (theta_1045_nat _).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hy) (by norm_num))

end Arratia.Cheb
