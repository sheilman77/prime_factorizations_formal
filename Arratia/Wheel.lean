module

public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-! # A finite test of the discrepancy over the period 510510 -/

namespace Arratia.Wheel

def Good (n c : ℕ) : Prop :=
  510510 * c ≤ 92160 * n + 6 * 510510 ∧
    92160 * (n+1) ≤ 510510 * c + 6 * 510510

instance (n c : ℕ) : Decidable (Good n c) := by unfold Good; infer_instance

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => decide (c = d)
  | k+1, n, c, d =>
    decide (Good n c) && run k (n+1) (c + if Nat.gcd 510510 (n+1) = 1 then 1 else 0) d

end Arratia.Wheel
