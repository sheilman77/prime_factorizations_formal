module

public import Arratia.ScanProof

@[expose] public section

/-! # Simultaneous bounds for every prime in an interval -/

namespace Arratia.Scan
open Arithmetic

def block (N : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | q, k+1 =>
    (if Nat.gcd (table q).2 q = 1 then row q (N / q) else true) &&
      block N (q+1) k

theorem block_sound {N : ℕ} (k q : ℕ) (hq : 2 ≤ q)
    (h : block N q k = true) {p m : ℕ} (hp : p.Prime)
    (hl : q ≤ p) (hu : p < q+k) (hpm : p ≤ m) (hm : p*m ≤ N) : Master p m := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    rw [block] at h
    obtain ⟨hr,hb⟩ := (Bool.and_eq_true _ _).mp h
    by_cases hq' : q = p
    · subst q
      have hc : Nat.gcd (table p).2 p = 1 := by
        rw [table_eq]
        exact (test_prime hp.two_le).mpr hp
      rw [if_pos hc] at hr
      exact row_sound hp hr (by exact_mod_cast hpm)
        (by rw [Nat.floor_natCast,Nat.le_div_iff_mul_le hp.pos,Nat.mul_comm]; exact hm)
    · exact ih (q+1) (by omega) hb (by omega) (by omega)

/-- Combine disjoint consecutive certificate blocks without repeating the scan. -/
theorem block_append {N q a b : ℕ} (ha : block N q a = true)
    (hb : block N (q+a) b = true) : block N q (a+b) = true := by
  induction a generalizing q with
  | zero => simpa using hb
  | succ a ih =>
    rw [block, Bool.and_eq_true] at ha
    rw [Nat.succ_add,block,Bool.and_eq_true]
    exact ⟨ha.1,ih ha.2 (by convert hb using 2; omega)⟩

end Arratia.Scan
