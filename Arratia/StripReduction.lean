module

public import Arratia.FourthWindow
public import Arratia.BuchstabFourth

@[expose] public section

/-!
# An alternative pair of sufficient assumptions

The two inequalities in Strip concern only the interval from the square
to the cube, with arbitrary real thresholds. Every smaller-prime test
is at a jump of the rough count. No upper or lower bound on theta is a
hypothesis in these two theorems.
-/

namespace Arratia
open Geometric Buchstab.Decay

theorem upperWindow_of_strip (G : Strip) : UpperWindow 100000000 :=
  fun p m hp ht _ => fourth_of_strip G p m hp ht

theorem arratiaConjecture_of_strip (L : LowerWindow 100000000) (G : Strip) :
    ArratiaConjecture :=
  arratiaConjecture_of_windows (by decide : 216000 ≤ 100000000) L (upperWindow_of_strip G)

theorem exponentCoupling_of_strip (L : LowerWindow 100000000) (G : Strip)
    (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  exponentCoupling_of_windows (by decide : 216000 ≤ 100000000) L (upperWindow_of_strip G) n hn

end Arratia
