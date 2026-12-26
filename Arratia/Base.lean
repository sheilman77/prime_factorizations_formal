module

public import Arratia.PackedFull
public import Arratia.PackedTransfer
public import Arratia.QuarterMillion

@[expose] public section

/-!
# Verified base through one hundred million

Below the square we use the directed prime estimates. Above the square
the threshold is less than 465 and the packed computation supplies the
comparison. No external certificate files or analytic assumptions enter.
-/

namespace Arratia
open Arithmetic Geometric

theorem packed_base {p m : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hpm : p ≤ m)
    (htri : 250000 < p*m) (hbase : p*m ≤ 100000000) (h2 : p^2 < m) :
    Master p m := by
  have h465 : p < 465 := by
    by_contra! h
    have hm := (Nat.pow_le_pow_left h 2).trans h2.le
    have := (Nat.mul_le_mul h hm).trans hbase
    omega
  have hm : 241 ≤ m := by
    have := (Nat.pow_le_pow_left h43 2).trans h2.le
    omega
  have hmax : m ≤ 2500000 := by
    have h' := (Nat.mul_le_mul_right m h43).trans hbase
    omega
  have hr := Packed.in_block Packed.complete hp h43 h43 (by omega)
  have h := Packed.row_sound hp.two_le hr
  have hlim : m ≤ 100000000/p := (Nat.le_div_iff_mul_le hp.pos).mpr
    (by rwa [Nat.mul_comm])
  apply Packed.fit_master hp h43 (by omega) hpm hm hmax
  exact h m (by omega) (by omega) h2 htri

theorem masterThrough_100000000 : MasterThrough 100000000 := by
  intro p m hp hpm hbase
  by_cases h : p < 43
  · exact ThetaSmall.master_lt_forty_three hp h (by exact_mod_cast hpm)
  by_cases htri : p*m ≤ 250000
  · exact masterThrough_250000 p m hp hpm htri
  by_cases h2 : m ≤ p^2
  · exact Grid.low_base hp (by omega) hpm (by omega) hbase h2
  exact packed_base hp (by omega) hpm (by omega) hbase (by omega)

theorem arratiaAt_le_100000000 {n : ℕ} (hn : 0 < n) (h : n ≤ 100000000) :
    ArratiaAt n hn :=
  arratiaAt_of_masterThrough hn (fun p m hp hpm hmn =>
    masterThrough_100000000 p m hp hpm (hmn.trans h))

theorem exponentCoupling_le_100000000 {n : ℕ} (hn : 0 < n) (h : n ≤ 100000000) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaAt_le_100000000 hn h)

end Arratia
