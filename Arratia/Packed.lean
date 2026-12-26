module

public import Arratia.Scan

@[expose] public section

/-!
# A segmented sieve using packed natural numbers

One 16-bit digit per integer. A live digit is 1. Reduction modulo
2^16-1 counts live digits when the segment has at most 32768 entries.
A segment is split only when its right-end count cannot be covered by
the left-end budget. Prime products are needed only up to the threshold p.
-/

namespace Arratia.Packed
open Scan

def ones (w n : ℕ) : ℕ := (2 ^ (w*n)-1)/(2^w-1)

def multiples (d s n : ℕ) :=
  ones (16*d) (n/d+2) / 2^(16*(s%d))

def sieve (s n : ℕ) : ℕ → ℕ
  | 0 => ones 16 n
  | k+1 =>
    let z := sieve s n k
    z ^^^ (z &&& multiples (k+2) s n)

def pop (x : ℕ) := x % 65535

def enough (p a b s n c x : ℕ) : Bool :=
  decide (s+n ≤ p^2+1 ∨ p*(s+n-1) ≤ 250000) ||
  decide ((10000*(c+pop x)+2500*p)*b ≤
    10000*a*s + (9000+(if s+n ≤ 20000 then 58 else 25)*s)*b)

def split (p a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, c, x => enough p a b s 1 c x
  | k+1, s, c, x =>
    enough p a b s (2^(k+1)) c x ||
    (let n := 2^k
     let z := 2^(16*n)
     let left := x%z
     split p a b k s c left &&
       split p a b k (s+n) (c+pop left) (x/z))

def run (p a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, s, c =>
    let x := sieve s 32768 (p-2)
    split p a b 15 s c x &&
    run p a b k (s+32768) (c+pop x)

def row (p k : ℕ) : Bool :=
  let t := table p
  run p t.1 t.2 k 1 0

end Arratia.Packed
