module

public import Arratia.CheckedRange

@[expose] public section

/-! # A checked coupling for every positive cutoff at most 250000

The unconditional half-line estimates through 41 handle the smaller
prime rows. The blocks below check every remaining pair (p,m) with
p prime, p ≤ m and p*m ≤ 250000.
-/

namespace Arratia
open Arithmetic Geometric Scan

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem range_250000_43 : block 250000 43 10 = true := by decide +kernel

theorem range_250000_53 : block 250000 53 8 = true := by decide +kernel

theorem range_250000_61 : block 250000 61 12 = true := by decide +kernel

theorem range_250000_73 : block 250000 73 16 = true := by decide +kernel

theorem range_250000_89 : block 250000 89 18 = true := by decide +kernel

theorem range_250000_107 : block 250000 107 24 = true := by decide +kernel

theorem range_250000_131 : block 250000 131 26 = true := by decide +kernel

theorem range_250000_157 : block 250000 157 36 = true := by decide +kernel

theorem range_250000_193 : block 250000 193 48 = true := by decide +kernel

theorem range_250000_241 : block 250000 241 76 = true := by decide +kernel

theorem range_250000_317 : block 250000 317 184 = true := by decide +kernel

theorem range_250000 : block 250000 43 458 = true := by
  apply block_append (a := 274) (b := 184) _ range_250000_317
  apply block_append (a := 198) (b := 76) _ range_250000_241
  apply block_append (a := 150) (b := 48) _ range_250000_193
  apply block_append (a := 114) (b := 36) _ range_250000_157
  apply block_append (a := 88) (b := 26) _ range_250000_131
  apply block_append (a := 64) (b := 24) _ range_250000_107
  apply block_append (a := 46) (b := 18) _ range_250000_89
  apply block_append (a := 30) (b := 16) _ range_250000_73
  apply block_append (a := 18) (b := 12) _ range_250000_61
  apply block_append (a := 10) (b := 8) _ range_250000_53
  exact range_250000_43

theorem masterThrough_250000 : MasterThrough 250000 := by
  intro p m hp hpm hbound
  by_cases h : p < 43
  · exact ThetaSmall.master_lt_forty_three hp (by omega) (by exact_mod_cast hpm)
  have hu : p < 501 := by
    by_contra! h'
    have hlarge := Nat.mul_le_mul h' (h'.trans hpm)
    omega
  exact block_sound 458 43 (by decide) range_250000 hp (by omega) hu hpm hbound

/-- Existence of the one-prime coupling through cutoff 250,000. -/
theorem arratiaAt_le_250000 {n : ℕ} (hn : 0 < n) (h : n ≤ 250000) : ArratiaAt n hn :=
  arratiaAt_of_masterThrough hn (fun p m hp hpm hmn =>
    masterThrough_250000 p m hp hpm (hmn.trans h))

/-- The independent sampled exponent statement on the same interval. -/
theorem exponentCoupling_le_250000 {n : ℕ} (hn : 0 < n) (h : n ≤ 250000) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaAt_le_250000 hn h)

end Arratia
