module

public import Arratia.Lower4Defs

@[expose] public section

/-!
# Integer checks on a two-sided discrepancy envelope

Rows describe 320 intervals in the real variable y. Each entry is a
pair of nonnegative coefficients. They are scaled by D and store upper
bounds for E/y and −E/y, where E is the discrepancy. The prime count
and the two-step updates below are checked again in the kernel.
-/
namespace Arratia.Lower4

structure Row where
  pos : ℕ
  neg : ℕ

def digit (v i : ℕ) := (v >>> (40*i)) % 1099511627776

def upper (v : Row) (i : ℕ) := digit v.pos i
def lower (v : Row) (i : ℕ) := digit v.neg i

def floorPoint (i : ℕ) := 7^i / 6^i

/-- A lower bound for the prime count throughout cell i. -/
def countLo (P : ℕ → ℕ) (i : ℕ) :=
  if i < 80 then P i else 953 * floorPoint i / (155*i)

/-- Partial cancellation provided by 1 and the surviving primes. -/
def credit (P : ℕ → ℕ) (B i : ℕ) :=
  (countLo P i + 1 - B) * D * 6^(i+1) / 7^(i+1)

/-- Division by a prime takes the argument to one of two earlier cells.
For i ≤ k the coarser, global bounds suffice. -/
def addUpper (v : Row) (k A i : ℕ) :=
  if k < i then max (lower v (i-k-1)) (lower v (i-k)) else A

def addLower (v : Row) (k i : ℕ) :=
  if k < i then max (upper v (i-k-1)) (upper v (i-k)) else D

def cap (k : ℕ) := D * 6^k / 7^k + 1

def updateOK (P : ℕ → ℕ) (k A W B : ℕ) (s v : Row) (i : ℕ) : Prop :=
  D * upper s i + W * addUpper v k A i ≤ D * upper v i ∧
    (D * lower s i + W * addLower v k i ≤ D * lower v i ∨
     A ≤ lower v i + credit P B i)

def budgetOK (k : ℕ) (v : Row) (i : ℕ) : Prop :=
  (26 ≤ k ∧ 2*k ≤ i ∧ (i < 4*(k+1) ∨ i < 162)) →
  upper v i * (155*(i+1))^4 ≤ 7*D*(154*k)^3*1000 ∧
    (41 ≤ k → (upper v i + cap k) * (155*(i+1))^2 ≤ 465*D*(154*k))

instance (P : ℕ → ℕ) (k A W B : ℕ) (s v : Row) (i : ℕ) :
    Decidable (updateOK P k A W B s v i) := by unfold updateOK; infer_instance

instance (k : ℕ) (v : Row) (i : ℕ) : Decidable (budgetOK k v i) := by
  unfold budgetOK
  infer_instance

def accepts (P : ℕ → ℕ) (k A W B : ℕ) (s v : Row) (i : ℕ) : Bool :=
  decide (updateOK P k A W B s v i) && decide (budgetOK k v i)

def allCells (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test n && allCells test n

theorem allCells_sound {test : ℕ → Bool} {n : ℕ} (h : allCells test n = true)
    {i : ℕ} (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allCells, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|ht
    · exact h.1
    exact ih h.2 ht

def seedOK (s : Row) (i : ℕ) : Bool :=
  decide (15 * D * 6^i ≤ upper s i * 7^i ∧ 15 * D * 6^i ≤ lower s i * 7^i)

end Arratia.Lower4
