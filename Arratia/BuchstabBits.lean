module

public import Arratia.PackedDigits

@[expose] public section

/-!
# A compact rough-integer sieve

Use one bit per integer and recover the number of set bits by 16
independent residue classes modulo 16.
-/

namespace Arratia.Buchstab.Bits
open Arithmetic Scan Packed

def erase (x d s n : ℕ) :=
  x ^^^ (x &&& ((ones d (n/d+2)) >>> (s%d)))

def sieve (ds : List ℕ) (s n : ℕ) :=
  ds.foldl (fun x d => erase x d s n) (2^n-1)

def piece (n x i : ℕ) := ((x >>> i) &&& ones 16 (n/16+1)) % 65535

def parts (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => parts n x k + piece n x k

def tally (ds : List ℕ) (s n : ℕ) := parts n (sieve ds s n) 16

def batches (ds : List ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, k+1 => tally ds s n + batches ds n (s+n) k

end Arratia.Buchstab.Bits
