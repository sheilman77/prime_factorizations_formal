module

public import Arratia.BuchstabBits
public import Arratia.PackedCount

@[expose] public section

/-!
# Soundness of the one-bit sieve

A residue mask selects every sixteenth bit. The selected bit count
is recovered by reduction modulo 65535. The strict digit-count bound
ensures this reduction cannot wrap around.
-/

namespace Arratia.Buchstab.Bits
open Arithmetic Scan Packed

theorem crosses {d s n i : ℕ} (hd : 0 < d) (hi : i < n) :
    ((ones d (n/d+2)) >>> (s%d)).testBit i = true ↔ d ∣ s+i := by
  have hu := Nat.mod_add_div n d
  have hv := Nat.mod_lt n hd
  have hs := Nat.mod_lt s hd
  have hh : s%d+i < d*(n/d+2) := by rw [Nat.mul_add,Nat.mul_two]; omega
  rw [Nat.testBit_shiftRight,ones_bits hd,and_iff_right hh]
  calc
    _ ↔ d ∣ s%d + i + d*(s/d) := Nat.dvd_add_iff_left (dvd_mul_right d _)
    _ ↔ _ := by rw [Nat.add_right_comm,Nat.mod_add_div]

theorem fold_bits (ds : List ℕ) (s n i x : ℕ) :
    (ds.foldl (fun z d => erase z d s n) x).testBit i = true ↔
    x.testBit i = true ∧ ∀ d ∈ ds, ¬ ((ones d (n/d+2)) >>> (s%d)).testBit i = true := by
  induction ds generalizing x with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,ih,erase,erase_bit]
    simp only [List.forall_mem_cons,and_assoc]

theorem sieve_bits {p : ℕ} {ds : List ℕ} (hds : ∀ q, q ∈ ds ↔ q ∈ primesBelow p)
    (s n i : ℕ) :
    (sieve ds s n).testBit i = true ↔ i < n ∧ Rough p (s+i) := by
  have he : (2^n-1).testBit i = true ↔ i < n := by
    simp
  rw [sieve,fold_bits,he]
  refine and_congr_right fun hi => ?_
  unfold Rough
  constructor
  · intro h q hq hdiv
    exact h q ((hds q).mpr hq) ((crosses (mem_primesBelow.mp hq).2.pos hi).mpr hdiv)
  · intro h q hq hbit
    have hmem := (hds q).mp hq
    exact h q hmem ((crosses (mem_primesBelow.mp hmem).2.pos hi).mp hbit)

theorem mask_lt (x m : ℕ) : x &&& ones 16 m < 2^(16*m) := by
  refine Nat.and_le_right.trans_lt ?_
  unfold ones
  exact (Nat.div_le_self _ _).trans_lt (by have := Nat.two_pow_pos (16*m); omega)

theorem mask_step (x m : ℕ) :
    x &&& ones 16 (m+1) =
      2^(16*m) * (if x.testBit (16*m) then 1 else 0) + (x &&& ones 16 m) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ (mask_lt _ _)]
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,ones_bits (by decide)]
  by_cases hj : j < 16*m
  · rw [if_pos hj,Nat.testBit_and,Bool.and_eq_true,ones_bits (by decide)]
    simp only [hj,show j < 16*(m+1) by omega]
  rw [if_neg hj]
  by_cases he : j = 16*m
  · subst j
    by_cases h : x.testBit (16*m) = true <;> simp [h,Nat.mul_succ]
  have hh : ¬ (j < 16*(m+1) ∧ 16 ∣ j) := by omega
  split
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  simp [hh]

def bit (x i : ℕ) := if x.testBit i then 1 else 0

theorem bit_le (x i : ℕ) : bit x i ≤ 1 := by unfold bit; split <;> decide

theorem mask_count (x m : ℕ) (hm : m < 65535) :
    (x &&& ones 16 m) % 65535 ≤ m ∧
    (x &&& ones 16 m) % 65535 = ∑ i ∈ Finset.range m, bit x (16*i) := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    obtain ⟨hle,he⟩ := ih (by omega)
    rw [mask_step,Finset.sum_range_succ,Nat.add_mod,Nat.mul_mod,pow_mod,one_mul,Nat.mod_mod]
    change (bit x (16*m) % 65535 + (x &&& ones 16 m) % 65535) % 65535 ≤ m+1 ∧
      (bit x (16*m) % 65535 + (x &&& ones 16 m) % 65535) % 65535 = _
    have hb := bit_le x (16*m)
    rw [Nat.mod_eq_of_lt (by omega : bit x (16*m) < 65535),Nat.mod_eq_of_lt (by omega)]
    omega

theorem pieces_sum {n : ℕ} (hn : n/16+1 < 65535) (x k : ℕ) :
    parts n x k = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n/16+1), bit x (16*j+i) := by
  induction k with
  | zero => simp [parts]
  | succ k ih =>
    rw [parts,Finset.sum_range_succ,ih,piece,(mask_count _ _ hn).2]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [bit,Nat.testBit_shiftRight,Nat.add_comm,bit]

theorem group_sum (x b : ℕ) :
    ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range 16, bit x (16*j+i) =
      ∑ i ∈ Finset.range (16*b), bit x i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add]

theorem bits_count {p : ℕ} {ds : List ℕ} (hds : ∀ q, q ∈ ds ↔ q ∈ primesBelow p)
    (s n : ℕ) (hn : n/16+1 < 65535) :
    tally ds s n = ∑ i ∈ Finset.range n, if Rough p (s+i) then 1 else 0 := by
  rw [tally,pieces_sum hn,Finset.sum_comm,group_sum]
  have hle : n ≤ 16*(n/16+1) := by omega
  rw [← Nat.add_sub_of_le hle,Finset.sum_range_add]
  have he : ∑ i ∈ Finset.range (16*(n/16+1)-n), bit (sieve ds s n) (n+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [bit,if_neg]
    simp [sieve_bits hds]
  rw [he,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [bit,sieve_bits hds,Finset.mem_range.mp hi]

theorem tally_count {p : ℕ} {ds : List ℕ} (hds : ∀ q, q ∈ ds ↔ q ∈ primesBelow p)
    {s n : ℕ} (hs : 0 < s) (hn : n/16+1 < 65535) :
    countBefore p (s+n) = countBefore p s + tally ds s n := by
  rw [bits_count hds s n hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,count_inc (by omega) p, ih,Finset.sum_range_succ,Nat.add_assoc]

theorem batches_count {p : ℕ} {ds : List ℕ} (hds : ∀ q, q ∈ ds ↔ q ∈ primesBelow p)
    {s n : ℕ} (hs : 0 < s) (hn : n/16+1 < 65535) (k : ℕ) :
    countBefore p (s+k*n) = countBefore p s + batches ds n s k := by
  induction k generalizing s with
  | zero => simp [batches]
  | succ k ih =>
    rw [batches,Nat.succ_mul,Nat.add_comm (k*n),← Nat.add_assoc,ih (by omega : 0 < s+n),
      tally_count hds hs hn,Nat.add_assoc]

end Arratia.Buchstab.Bits
