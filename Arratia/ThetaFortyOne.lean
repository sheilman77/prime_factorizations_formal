module

public import Arratia.ThetaSmall

@[expose] public section

namespace Arratia.ThetaSmall

open Arratia.Arithmetic

theorem master_forty_one {y : ℝ} (hy : (41 : ℝ) ≤ y) : Master 41 y :=
  checked_row (N := 21143) (d := 7168) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

end Arratia.ThetaSmall
