module

public import Arratia.Packed

@[expose] public section

/-! # Assembly of the packed row certificates -/
namespace Arratia.Packed

def block (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p =>
    (if Nat.gcd 9699690 p = 1 then row p (N/p/32768+1) else true) &&
      block N k (p+1)

theorem append {N q a b : ℕ} (ha : block N a q = true)
    (hb : block N b (q+a) = true) : block N (a+b) q = true := by
  induction a generalizing q with
  | zero => simpa using hb
  | succ a ih =>
    rw [block, Bool.and_eq_true] at ha
    rw [Nat.succ_add,block,Bool.and_eq_true]
    exact ⟨ha.1,ih ha.2 (by convert hb using 2; omega)⟩

theorem in_block {N k q : ℕ} (h : block N k q = true) {p : ℕ}
    (hp : p.Prime) (h43 : 43 ≤ p) (hl : q ≤ p) (hu : p < q+k) :
    row p (N/p/32768+1) = true := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    by_cases he : q = p
    · subst q
      have hg : Nat.gcd 9699690 p = 1 := by
        have hc : Scan.prim 20 = 9699690 := (congrArg Prod.snd (Scan.table_eq 20)).symm.trans
          (by decide +kernel)
        rw [← hc,Scan.rough_gcd]
        exact (Arithmetic.prime_rough_iff hp).mpr (by omega)
      simpa [hg] using h.1
    exact ih h.2 (by omega) (by omega)

end Arratia.Packed
