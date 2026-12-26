module

public import Arratia.ChebTable

@[expose] public section

/-! # Segmenting the finite floor proof keeps each reduction bounded. -/

namespace Arratia.Cheb

def upperSpan (P M : Table) (T a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (T + remSum (a+i+1) P ≤ remSum (a+i+1) M) && upperSpan P M T a i

def lowerSpan (P M : Table) (T a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (remSum (a+i+1) M ≤ T + remSum (a+i+1) P) && lowerSpan P M T a i

theorem upperSpan_append {P M : Table} {T a b : ℕ}
    (ha : upperCheck P M T a = true) (hb : upperSpan P M T a b = true) :
    upperCheck P M T (a+b) = true := by
  induction b with
  | zero => exact ha
  | succ b ih =>
    rw [upperSpan,Bool.and_eq_true] at hb
    rw [← Nat.add_assoc,upperCheck,Bool.and_eq_true]
    exact ⟨hb.1,ih hb.2⟩

theorem lowerSpan_append {P M : Table} {T a b : ℕ}
    (ha : lowerCheck P M T a = true) (hb : lowerSpan P M T a b = true) :
    lowerCheck P M T (a+b) = true := by
  induction b with
  | zero => exact ha
  | succ b ih =>
    rw [lowerSpan,Bool.and_eq_true] at hb
    rw [← Nat.add_assoc,lowerCheck,Bool.and_eq_true]
    exact ⟨hb.1,ih hb.2⟩

end Arratia.Cheb
