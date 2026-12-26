module

public import Arratia.Upper4Fourth
public import Arratia.Theta4Result

@[expose] public section

/-!
# Unconditional large-prime window

The finite prime-count certificates and the estimates on the unbounded
tail together give the input for the two-panel argument. In particular
the upper-window consequence uses no remaining prime-count hypotheses.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

theorem prime_bounds : PrimeBounds 216000 where
  minimum := le_rfl
  thetaHi := fun hx => Theta4.theta_hi hx
  thetaLo := fun hx => Theta4.theta_lo hx
  piHi := fun hx => Theta4.pi_hi hx
  piLo := fun hx => Theta4.pi_lo hx

/-- Fully uniform real-variable estimate before specializing to the
open interval and prime arguments of the window criterion. -/
theorem density_verified {z x : ℝ} (hz : 216000 ≤ z) (hlo : z^2 ≤ x) (hhi : x ≤ z^4) :
    density z x ≤ 5876/10000 := through_fourth prime_bounds hz hlo hhi

/-- A closed, integer form which includes the two endpoints. -/
theorem natural_verified {p m : ℕ} (hp : 216000 ≤ p)
    (h₂ : p^2 ≤ m) (h₄ : m ≤ p^4) :
    log p * (roughCount p m:ℝ)/m ≤ (5876:ℝ)/10000 :=
  natural (t:=216000) (by simpa only [Nat.cast_ofNat] using prime_bounds) hp h₂ h₄

end Arratia.Upper4
