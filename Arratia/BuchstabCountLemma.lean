module

public import Arratia.BuchstabBitProof

@[expose] public section

/-!
# Concatenating consecutive segments
-/

namespace Arratia.Buchstab.Bits
open Arithmetic Scan Packed

theorem batches_add (ds : List ℕ) (s n a b : ℕ) :
    batches ds n s (a+b) = batches ds n s a + batches ds n (s+a*n) b := by
  induction a generalizing s with
  | zero => simp [batches]
  | succ a ih =>
    rw [Nat.succ_add,batches,batches,ih,Nat.succ_mul,Nat.add_comm (a*n)]
    simp only [Nat.add_assoc]

theorem combine {ds : List ℕ} {s n a b x y : ℕ}
    (ha : batches ds n s a = x)
    (hb : batches ds n (s+a*n) b = y) :
    batches ds n s (a+b) = x+y := by rw [batches_add,ha,hb]

theorem count_of_check {p K x : ℕ} {ds : List ℕ}
    (hds : ∀ q, q ∈ ds ↔ q ∈ primesBelow p)
    (h : batches ds 250000 1 K = x) :
    roughCount p ((K*250000 : ℕ):ℝ) = x := by
  have he := batches_count hds (by decide : 0 < 1)
    (by decide : 250000/16+1 < 65535) K
  have hzero : countBefore p 1 = 0 := by
    unfold countBefore
    simp [Finset.range_one]
  rw [hzero,zero_add,h,Nat.add_comm,count_eq] at he
  exact he

end Arratia.Buchstab.Bits
