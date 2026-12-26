module

public import Arratia.BuchstabTable

@[expose] public section

/-!
# Certification of the sieve divisors

Every integer through 10000 is tested. Above 100 the gcd with the
product of the primes through 100 is sufficient.
-/

namespace Arratia.Buchstab.Bits
open Arithmetic Scan

def keep (k : ℕ) : Bool :=
  decide (Nat.gcd (table (min k 101)).2 k = 1)

def collect (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if keep (s+k) then (s+k) :: collect s k else collect s k

theorem keep_iff {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 10000) : keep k = true ↔ k.Prime := by
  rw [keep,decide_eq_true_eq,table_eq]
  by_cases h : k ≤ 101
  · rw [min_eq_left h]
    exact test_prime hk
  rw [min_eq_right (by omega : 101 ≤ k),rough_gcd]
  constructor
  · intro hr
    by_contra hn
    have he := composite_rough_eq_square hr (by omega) (by omega) hn (by omega)
    omega
  · intro hp
    exact (prime_rough_iff hp).mpr (by omega)

theorem mem_collect {s k : ℕ} (hs : 2 ≤ s) (hu : s + k ≤ 10001) (q : ℕ) :
    q ∈ collect s k ↔ s ≤ q ∧ q < s+k ∧ q.Prime := by
  induction k with
  | zero => simp [collect]; omega
  | succ k ih =>
    rw [collect]
    split
    · rename_i he
      have hp := (keep_iff (by omega : 2 ≤ s+k) (by omega)).mp he
      rw [List.mem_cons,ih (by omega)]
      rw [show s+k.succ = s+k+1 by omega]
      constructor
      · rintro (rfl|h)
        · exact ⟨by omega,by omega,hp⟩
        · exact ⟨h.1,by omega,h.2.2⟩
      · rintro ⟨h₁,h₂,h₃⟩
        by_cases h : q = s+k
        · exact Or.inl h
        · exact Or.inr ⟨h₁,by omega,h₃⟩
    · rename_i he
      have hp := mt (keep_iff (by omega : 2 ≤ s+k) (by omega)).mpr he
      rw [ih (by omega)]
      constructor
      · intro h; exact ⟨h.1,by omega,h.2.2⟩
      · rintro ⟨h₁,h₂,h₃⟩
        have hn : q ≠ s+k := by rintro rfl; contradiction
        exact ⟨h₁,by omega,h₃⟩

theorem nodup_collect {s k : ℕ} (hs : 2 ≤ s) (hu : s+k ≤ 10001) :
    (collect s k).Nodup := by
  induction k with
  | zero => simp [collect]
  | succ k ih =>
    rw [collect]
    have hn := ih (by omega)
    split
    · exact List.nodup_cons.mpr ⟨fun h => (lt_irrefl _
        ((mem_collect hs (by omega : s+k ≤ 10001) _).mp h).2.1),hn⟩
    · exact hn

theorem collect_add (s a b : ℕ) :
    collect s (a+b) = collect (s+a) b ++ collect s a := by
  induction b with
  | zero => simp [collect]
  | succ b ih =>
    rw [Nat.add_succ,collect,ih,collect,← Nat.add_assoc]
    split <;> simp

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

theorem ds_check : ds.reverse = collect 2 9999 := by
  rw [show 9999 = 9000+999 by decide,collect_add 2 9000 999]
  rw [show 9000 = 8000+1000 by decide,collect_add 2 8000 1000]
  rw [show 8000 = 7000+1000 by decide,collect_add 2 7000 1000]
  rw [show 7000 = 6000+1000 by decide,collect_add 2 6000 1000]
  rw [show 6000 = 5000+1000 by decide,collect_add 2 5000 1000]
  rw [show 5000 = 4000+1000 by decide,collect_add 2 4000 1000]
  rw [show 4000 = 3000+1000 by decide,collect_add 2 3000 1000]
  rw [show 3000 = 2000+1000 by decide,collect_add 2 2000 1000]
  rw [show 2000 = 1000+1000 by decide,collect_add 2 1000 1000]
  decide +kernel

theorem ds_size : ds.length = 1229 := by decide +kernel

theorem ds_mem (q : ℕ) : q ∈ ds ↔ q ∈ primesBelow 10001 := by
  rw [← List.mem_reverse,ds_check,mem_collect (by decide) (by decide),mem_primesBelow]
  exact ⟨fun h => h.2,fun h => ⟨h.2.two_le,h⟩⟩

theorem ds_primes : (primesBelow 10001).card = 1229 := by
  have he : ds.toFinset = primesBelow 10001 := by
    ext q
    rw [List.mem_toFinset,ds_mem]
  have hn : ds.Nodup := by
    rw [← List.nodup_reverse,ds_check]
    exact nodup_collect (by decide) (by decide)
  rw [← he,List.toFinset_card_of_nodup hn,ds_size]

end Arratia.Buchstab.Bits
