module

public import Arratia.ThetaSmall

@[expose] public section

namespace Arratia.ThetaSmall

open Arratia.Arithmetic

theorem master_thirty_one {y : ℝ} (hy : (31 : ℝ) ≤ y) : Master 31 y :=
  checked_row (N := 4673) (d := 1792) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

theorem master_thirty_seven {y : ℝ} (hy : (37 : ℝ) ≤ y) : Master 37 y :=
  checked_row (N := 8669) (d := 3584) (by decide) (by decide) (by decide)
    (by decide +kernel) (by simpa using hy)

end Arratia.ThetaSmall
