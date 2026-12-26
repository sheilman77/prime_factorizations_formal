module

public import Arratia.StripeCover
public import Arratia.BroadRange
public import Arratia.BandRange
public import Arratia.AboveRange
public import Arratia.FarRange

@[expose] public section

/-!
# A coupling for every positive n through ten billion

After each strip the checker drops unnecessary prime rows. The kernel
checks that each count retained for the next strip is unchanged.
-/

namespace Arratia
open Arithmetic Stripes Geometric

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

namespace Stripes

def matched : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, p, c, d =>
    if Nat.gcd (Scan.table (min p Grid.bound)).2 p = 1 then
      decide (c%radix = d%radix) && matched k (p+1) (c/radix) (d/radix)
    else matched k (p+1) c d

theorem matched_correct {k p c d : ℕ} (hp : 2 ≤ p) (hu : p+k ≤ Grid.bound^2)
    (h : matched k p c d = true) : Agree k p c d = true := by
  induction k generalizing p c d with
  | zero => rfl
  | succ k ih =>
    rw [matched,if_congr (Grid.trial hp (by omega)) rfl rfl] at h
    rw [Agree]
    by_cases hq : p.Prime
    · rw [if_pos hq,Bool.and_eq_true] at h ⊢
      exact ⟨h.1,ih (by omega) (by omega) h.2⟩
    rw [if_neg hq] at h ⊢
    exact ih (by omega) (by omega) h

end Stripes

theorem strips : Strips := by
  have ha := Broad.segment (start 2160 2)
  have hb := Band.segment (shrink 1600 2160 2 Broad.c192 Band.c192
    (by decide) (matched_correct (by decide) (by decide) (by decide +kernel)) ha.1)
  have hc := Above.segment (shrink 1200 1600 2 Band.c256 Above.c256
    (by decide) (matched_correct (by decide) (by decide) (by decide +kernel)) hb.1)
  have hd := Far.segment (shrink 600 1200 2 Above.c512 Far.c512
    (by decide) (matched_correct (by decide) (by decide) (by decide +kernel)) hc.1)
  exact ⟨ha.2,hb.2,hc.2,hd.2⟩

theorem masterThrough_10000000000 : MasterThrough 10000000000 :=
  strips.triangle

theorem arratiaAt_le_10000000000 {n : ℕ} (hn : 0 < n) (h : n ≤ 10000000000) :
    ArratiaAt n hn :=
  arratiaAt_of_masterThrough hn (fun p m hp hpm hmn =>
    masterThrough_10000000000 p m hp hpm (hmn.trans h))

theorem exponentCoupling_le_10000000000 {n : ℕ} (hn : 0 < n) (h : n ≤ 10000000000) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaAt_le_10000000000 hn h)

end Arratia
