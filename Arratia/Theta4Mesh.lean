module

public import Arratia.BuchstabMesh

@[expose] public section

/-!
# Directed theta and prime-count checks on the finite region

Each panel is half-open. The variables r and R count primes strictly
below the two endpoints. The bounds t and U on the corresponding
theta values are scaled by Product.scale. The last two checks clear
the positive squared logarithm in the prime-count inequalities.
-/
namespace Arratia.Theta4.Mesh
open Buchstab.Bits Product

def test (s e r R t U : ℕ) : Prop :=
  e ≤ 216000 ∨
  (996*scale*e ≤ 1000*t ∧ 1000*U ≤ 1009*scale*s ∧
    e*(996*scale*upperLog e + 1190*scale^2) ≤ 1000*r*lowerLog s ^ 2 ∧
    1000*R*upperLog e ^ 2 ≤ s*(1009*scale*lowerLog s + 1100*scale^2))

instance (s e r R t U : ℕ) : Decidable (test s e r R t U) := by
  unfold test
  infer_instance

def run (w R T U : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r,t,u => decide (r=R ∧ t=T ∧ u=U)
  | k+1, s, x, r,t,u =>
    let c := Buchstab.Mesh.pop w x
    let e := s+w
    let u' := u+c*upperLog e
    decide (test s e r (r+c) t u') &&
    run w R T U k e (x >>> w) (r+c) (t+c*lowerLog s) u'

def check (s w k r t u R T U : ℕ) : Bool :=
  run w R T U k s (sieve ds s (k*w)) r t u

end Arratia.Theta4.Mesh
