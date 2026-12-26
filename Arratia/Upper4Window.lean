module

public import Arratia.Upper4Fourth
public import Arratia.FourthWindow
public import Arratia.BuchstabFourth

@[expose] public section

/-!
# Consequences for the window and strip criteria
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

theorem upper_window_general {t : ℕ} (H : PrimeBounds t) : UpperWindow t :=
  fun _ _ hp hpT _ h₃ h₄ => natural H hpT
    ((Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans h₃.le) h₄.le

theorem upper_window (H : PrimeBounds 216000) : UpperWindow 216000 :=
  upper_window_general (by simpa only [Nat.cast_ofNat] using H)

theorem strip_general {t : ℝ} (H : PrimeBounds t) (ht : t ≤ 100000000) :
    Decay.Strip where
  first hz hx hlo hhi := (first H (ht.trans hz) hx hlo hhi).trans (by norm_num [Decay.c'])
  endpoint hz hx hlog := endpoint_large H (ht.trans hz) hz hx hlog

end Arratia.Upper4
