module

public import Arratia.Scan

@[expose] public section

namespace Arratia.Grid
open Arithmetic Scan Real

def D : ℕ := 1000000000000
def scale : ℕ := 64000000
def bound : ℕ := 1001

def scan (aEnd tEnd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, t => decide (aEnd ≤ a ∧ t ≤ tEnd)
  | k+1, q, a, t =>
    if Nat.gcd (table (min q bound)).2 q = 1 then
      let b := (q^64).log2
      let t' := t + 693148 * (b+1)
      decide (1000 * t' ≤ 1017 * scale * q) &&
      decide (q < 43 ∨ 54*D*scale ≤ 100*a*693147*b) &&
      scan aEnd tEnd k (q+1) (a*(q-1)/q) t'
    else scan aEnd tEnd k (q+1) a t

end Arratia.Grid
