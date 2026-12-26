module

public import Arratia.Lower4Series
public import Arratia.Cheb953Result

@[expose] public section

/-! # The lower window through threshold 215999 -/

namespace Arratia.Lower4

/-- Both estimates hold on every real argument of the window.
No primality or roughness assumption is needed. -/
theorem bound {p : ℕ} (h59 : 59 ≤ p) (ht : p < 216000)
    {y : ℝ} (hlo : (p:ℝ)^2 ≤ y) (hu : y < (p:ℝ)^4 ∨ y < 512^4) : Bound p y :=
  of_pi (fun _ hn => Cheb.pi_953 hn) h59 ht hlo hu

theorem nat_bound {p m : ℕ} (h59 : 59 ≤ p) (ht : p < 216000)
    (hlo : p^2 ≤ m) (hu : m < p^4 ∨ m < 512^4) : Bound p m :=
  nat_of_pi (fun _ hn => Cheb.pi_953 hn) h59 ht hlo hu

end Arratia.Lower4
