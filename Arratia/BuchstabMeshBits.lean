module

public import Arratia.BuchstabMesh
public import Arratia.BuchstabBitProof
public import Arratia.BuchstabMembership

@[expose] public section

/-!
# Correctness of the panel counts

The starting index is beyond every sieving prime. The end of the block
is below the square of the roughness threshold. Thus the bits for the
rough numbers in this interval are exactly the bits for primes.
-/
namespace Arratia.Buchstab.Mesh
open Bits Arithmetic

def Counts (s n x : ℕ) : Prop :=
  ∀ j : ℕ, x.testBit j = true ↔ j < n ∧ (s+j).Prime

def count (s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if (s+i).Prime then 1 else 0

theorem counts_sieve {s n : ℕ} (hs : 10001 ≤ s) (hn : s+n ≤ 100000000) :
    Counts s n (sieve ds s n) := by
  intro j
  rw [sieve_bits ds_mem]
  refine and_congr_right fun hj => ?_
  constructor
  · intro hr
    by_contra hp
    have he := composite_rough_eq_square hr (by omega) (by omega) hp
      (by norm_num; omega)
    norm_num at he
    omega
  · intro hp
    exact (prime_rough_iff hp).mpr (by omega)

theorem counts_next {s w k x : ℕ} (hx : Counts s ((k+1)*w) x) :
    Counts (s+w) (k*w) (x >>> w) := by
  intro j
  rw [Nat.testBit_shiftRight,hx,Nat.succ_mul]
  rw [show s+(w+j) = s+w+j by omega]
  exact and_congr_left fun _ => by omega

theorem pop_eq_count {s w k x : ℕ} (hx : Counts s ((k+1)*w) x)
    (hw : w/16+1 < 65535) : pop w x = count s w := by
  have hm : Counts s w (x%2^w) := by
    intro i
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,hx,Nat.succ_mul]
    constructor
    · rintro ⟨hi,_,hp⟩
      exact ⟨hi,hp⟩
    rintro ⟨hi,hp⟩
    exact ⟨hi,by omega,hp⟩
  rw [pop,pieces_sum hw,Finset.sum_comm,group_sum]
  have hle : w ≤ 16*(w/16+1) := by omega
  rw [← Nat.add_sub_of_le hle,Finset.sum_range_add]
  have he : ∑ i ∈ Finset.range (16*(w/16+1)-w), bit (x%2^w) (w+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [bit]
  rw [he,add_zero,count]
  apply Finset.sum_congr rfl
  intro i hi
  exact if_congr ((hm i).trans (and_iff_right (Finset.mem_range.mp hi))) rfl rfl

end Arratia.Buchstab.Mesh
