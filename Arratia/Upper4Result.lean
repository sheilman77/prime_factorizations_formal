module

public import Arratia.Upper4Window
public import Arratia.Upper4Bounds

@[expose] public section

/-! # The unbounded window and its square-to-cube corollary -/
namespace Arratia.Upper4
open Buchstab

theorem verified : UpperWindow 216000 := upper_window prime_bounds

theorem strip : Decay.Strip := strip_general prime_bounds (by norm_num)

end Arratia.Upper4
