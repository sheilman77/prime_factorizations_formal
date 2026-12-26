module

public import Arratia.Packed

@[expose] public section

/-!
# Shared segmented sieve

For one segment, cross out the multiples of each new prime once.
The endpoint counts, in increasing prime order, are packed as 32-bit
digits. The checker verifies every digit used in the next segment.
-/

namespace Arratia.Stripes
open Packed

def radix : ℕ := 4294967296

def visit (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | k+1, p, a, b, x, c, d =>
    if Nat.gcd b p = 1 then
      let u := c%radix
      decide (u+pop x = d%radix) &&
      (decide (p<43) || split p a b 15 s u x) &&
      visit s k (p+1) (a*(p-1)) (b*p) (x ^^^ (x &&& multiples p s 32768))
        (c/radix) (d/radix)
    else visit s k (p+1) a b x c d

def check (k s c d : ℕ) : Bool :=
  visit s k 2 1 1 (ones 16 32768) c d

def batch (k : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | s, c, d::ds => check k s c d && batch k (s+32768) d ds

end Arratia.Stripes
