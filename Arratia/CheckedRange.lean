module

public import Arratia.Box100000_17
public import Arratia.ThetaAll

@[expose] public section

/-! # Unconditional coupling on the verified initial interval -/

namespace Arratia
open Arithmetic Geometric Scan

theorem range_100000 : block 100000 17 300 = true :=
  block_append (a:=222) (b:=78)
    (block_append (a:=162) (b:=60)
      (block_append (a:=120) (b:=42)
        (block_append (a:=86) (b:=34)
          (block_append (a:=62) (b:=24)
            (block_append (a:=42) (b:=20)
              (block_append (a:=26) (b:=16)
                (block_append (a:=14) (b:=12)
                  (block_append (a:=6) (b:=8)
                    (block_append (a:=2) (b:=4) range_100000_17 range_100000_19)
                    range_100000_23)
                  range_100000_31)
                range_100000_43)
              range_100000_59)
            range_100000_79)
          range_100000_103)
        range_100000_137)
      range_100000_179)
    range_100000_239

theorem masterThrough_100000 : MasterThrough 100000 := by
  intro p m hp hpm hbound
  by_cases h : p < 17
  · exact ThetaSmall.master_lt_forty_three hp (by omega) (by exact_mod_cast hpm)
  have hu : p < 317 := by
    by_contra! h'
    have hlarge := Nat.mul_le_mul h' (h'.trans hpm)
    omega
  exact block_sound 300 17 (by decide) range_100000 hp (by omega) hu hpm hbound

/-- Existence of the one-prime coupling through cutoff 100,000. -/
theorem arratiaAt_le_100000 {n : ℕ} (hn : 0 < n) (h : n ≤ 100000) : ArratiaAt n hn :=
  arratiaAt_of_masterThrough hn (fun p m hp hpm hmn =>
    masterThrough_100000 p m hp hpm (hmn.trans h))

/-- The independent sampled exponent statement on the same interval. -/
theorem exponentCoupling_le_100000 {n : ℕ} (hn : 0 < n) (h : n ≤ 100000) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaAt_le_100000 hn h)

end Arratia
