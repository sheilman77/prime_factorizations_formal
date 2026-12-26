module

public import Arratia.ChebBounds

@[expose] public section

/-!
# Certifying table logarithms by integer powers

A proposed binary logarithm k of d^10000 is checked directly between
2^k and 2^(k+1). This avoids a bit-by-bit computation in the kernel.
-/

namespace Arratia.Cheb

def checkBits : Table → List ℕ → Bool
  | [],[] => true
  | (d,_)::l,k::b => decide (2^k ≤ d^10000 ∧ d^10000 < 2^(k+1)) && checkBits l b
  | _,_ => false

def fromBits (c r : ℕ) : Table → List ℕ → ℕ
  | (_,v)::l,k::b => v * (c * (k+r)) + fromBits c r l b
  | _,_ => 0

theorem bits_eq {d k : ℕ} (h : 2^k ≤ d^10000 ∧ d^10000 < 2^(k+1)) :
    (d^10000).log2 = k := by
  have hp : 0 < d^10000 := (by positivity : 0 < (2:ℕ)^k).trans_le h.1
  exact le_antisymm
    (Nat.le_of_lt_succ (lt_of_not_ge (mt (Nat.le_log2 hp.ne').mp (not_le.mpr h.2))))
    ((Nat.le_log2 hp.ne').mpr h.1)

theorem bits_values {l : Table} {b : List ℕ} (h : checkBits l b = true) :
    logLow l = fromBits 693147 0 l b ∧ logHigh l = fromBits 693148 1 l b := by
  induction l generalizing b with
  | nil =>
    cases b
    · exact ⟨rfl,rfl⟩
    · simp [checkBits] at h
  | cons a l ih =>
    obtain ⟨d,v⟩ := a
    cases b with
    | nil => simp [checkBits] at h
    | cons k b =>
      simp only [checkBits,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hl,hu⟩ := ih h.2
      simp only [fromBits,logLow,logHigh,Scan.lo,Scan.hi,hl,hu,bits_eq h.1,Nat.add_zero,and_self]

end Arratia.Cheb
