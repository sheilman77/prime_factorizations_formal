module

public import Arratia.ChebBits
public import Arratia.Cheb953

@[expose] public section

/-! # Directed numerical evaluation of the lower table -/

namespace Arratia.Cheb.L953
open Arithmetic Real

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem p_mass : mass P = 19291753213 := by decide +kernel

theorem m_mass : mass M = 18455489808 := by decide +kernel

def pb : List ℕ := [0, 25849, 33219, 38073, 39068, 43923, 44594, 47004, 47548, 50000, 50443, 50874, 51292, 52479, 52854, 54594, 55235, 56147, 56724, 57813, 58073, 58328, 58579, 59541, 59772, 63923, 64262, 65698, 66438, 66582, 67279, 67944, 68454, 68948, 69541, 69772, 70112, 70334, 70874, 70980, 71497, 71799, 71898, 72288, 72761, 73128, 73219, 73750, 74008, 74429, 74918, 75468, 75999, 76220, 76653, 77073, 77142, 77615, 77879, 78137, 78765, 78826]

def mb : List ℕ := [10000, 15849, 23219, 28073, 34594, 37004, 40000, 40874, 41699, 42479, 45235, 48073, 48579, 49068, 49541, 52094, 53219, 53923, 54262, 54918, 55545, 57279, 58826, 60223, 60443, 60660, 61292, 61497, 61699, 62288, 62479, 62667, 62854, 63219, 63398, 66147, 66293, 67004, 67142, 67813, 68328, 75313, 76865]

theorem valid_pb : checkBits P pb = true := by decide +kernel

theorem valid_mb : checkBits M mb = true := by decide +kernel

theorem p_log : logHigh P = 19465746056424394940 := by
  rw [(bits_values valid_pb).2]
  decide +kernel

theorem m_log : logLow M = 29128438098798245571 := by
  rw [(bits_values valid_mb).1]
  decide +kernel

theorem large {n : ℕ} (hn : 216000 ≤ n) : (953:ℝ)/1000*n ≤ (primeCount n:ℝ)*log n := by
  have hd : mass M ≤ mass P := by rw [p_mass,m_mass]; decide
  have hr := lower_rate hn okP okM same floor_test tail hd
  rw [p_log,m_log,p_mass,m_mass] at hr
  norm_num [B,T,K] at hr
  linarith only [hr,Nat.cast_nonneg (α:=ℝ) n]

end Arratia.Cheb.L953

namespace Arratia.Cheb
open Arithmetic Real

theorem pi_953 {n : ℕ} (hn : 216000 ≤ n) : (953:ℝ)/1000*n/log n ≤ primeCount n := by
  apply (div_le_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ) < n))).mpr
  exact L953.large hn

end Arratia.Cheb
