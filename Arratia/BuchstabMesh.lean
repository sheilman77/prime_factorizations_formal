module

public import Arratia.BuchstabTable
public import Arratia.ProductLog
public import Arratia.Grid

@[expose] public section

/-!
# A grouped sieve for the low theta and Mertens estimates

One sieve pass handles a whole block. Consecutive panels of width w
reuse that same bit vector and update five directed integer bounds.
-/
namespace Arratia.Buchstab.Mesh
open Bits Product

def pop (w x : ℕ) : ℕ := parts w (x % 2^w) 16

def run (w A B L T U : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, a,b,l,t,u => decide (a=A ∧ b=B ∧ l=L ∧ t=T ∧ u=U)
  | k+1, s, x, a,b,l,t,u =>
    let c := pop w x
    let e := s+w
    let a' := a*(s-c)/s
    let u' := u+c*upperLog e
    decide (e ≤ 216000 ∨ 1000*u' ≤ 1017*scale*s) &&
    decide (561000000*Grid.D ≤ a'*lowerLog s) &&
    run w A B L T U k e (x >>> w) a' (b*e/(e+c)+1) (l+c*lowerLog s/e)
      (t+c*lowerLog s) u'

def check (s w k a b l t u A B L T U : ℕ) : Bool :=
  run w A B L T U k s (sieve ds s (k*w)) a b l t u

end Arratia.Buchstab.Mesh
