module

public import Arratia.Buchstab

@[expose] public section

/-! # Prime statistics for the discrepancy grid -/

namespace Arratia.Lower4
open Arithmetic Buchstab

def D : ℕ := 1000000000
def edge (k : ℕ) := min 216000 ((7^k + (6^k-1)) / 6^k)

structure Cell (k A W B P : ℕ) : Prop where
  alpha_le : (D:ℝ) * alpha (edge k) ≤ A
  weight_le : (D:ℝ) * (∑ q ∈ band (edge k) (edge (k+1)), 1/(q:ℝ)) ≤ W
  after : (primesBelow (edge (k+1))).card = B
  before : (primesBelow (edge k)).card = P

end Arratia.Lower4
