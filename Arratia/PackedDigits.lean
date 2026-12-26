module

public import Arratia.Packed

@[expose] public section

/-!
# A proof of the bit representation of the segmented sieve

The natural number "ones w n" puts a one every w bits. Dividing a
periodic mask by a power of two sets the phase at the start of a segment.
The sieve crosses out multiples of every divisor below the threshold.
-/

namespace Arratia.Packed
open Arithmetic

theorem ones_mul {w : ℕ} (hw : 0 < w) (n : ℕ) :
    2^(w*n)-1 = (2^w-1) * ones w n := by
  have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have he : 2^(w*(n+1))-1 = (2^w-1) * (2^w * ones w n+1) := by
      rw [Nat.mul_succ,pow_add,Nat.mul_add (2^w-1),Nat.mul_one,
        Nat.mul_left_comm (2^w-1), ←ih]
      have hid : 2^w * (2^(w*n) - 1) + 2^w = 2^(w*n)*2^w := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.mul_comm]
      omega
    have hf : ones w (n+1) = 2^w * ones w n+1 :=
      Nat.div_eq_of_eq_mul_right (by omega) he
    rw [hf]
    exact he

theorem ones_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ones w (n+1) = 2^w * ones w n+1 := by
  have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^w-1 by omega)
  rw [←ones_mul hw, Nat.mul_succ, pow_add, Nat.mul_add (2^w-1), Nat.mul_one,
    Nat.mul_left_comm (2^w-1), ← ones_mul hw]
  have hh := Nat.two_pow_pos (w*n)
  have hid : 2^w * (2^(w*n) - 1) + 2^w = 2^(w*n)*2^w := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hh, Nat.mul_comm]
  omega

theorem ones_bits {w : ℕ} (hw : 0 < w) (n i : ℕ) :
    (ones w n).testBit i = true ↔ i < w*n ∧ w ∣ i := by
  induction n generalizing i with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones_succ hw, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hw.ne'),
      Nat.mul_succ]
    by_cases hi : i < w
    · rw [if_pos hi, Nat.testBit_one_eq_true_iff_self_eq_zero]
      refine ⟨fun e => by simp [e]; omega, fun h => ?_⟩
      by_contra h0
      exact hi.not_ge (Nat.le_of_dvd (by omega) h.2)
    · rw [if_neg hi, ih, Nat.dvd_sub_iff_left (by omega) (dvd_refl _)]
      omega

theorem multiple_bits {d n i : ℕ} (hd : 0 < d) (hi : i < n) (s : ℕ) :
    (multiples d s n).testBit (16*i) = true ↔ d ∣ s+i := by
  have hdiv := Nat.mod_add_div n d
  have hmod := Nat.mod_lt n hd
  have hs := Nat.mod_lt s hd
  have hh : 16*i + 16*(s%d) < 16*d*(n/d+2) := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_two]
    omega
  unfold multiples
  rw [Nat.testBit_div_two_pow,ones_bits (by omega),and_iff_right hh,←Nat.mul_add,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 16)]
  calc
    _ ↔ d ∣ i + s%d + d*(s/d) := Nat.dvd_add_iff_left (dvd_mul_right d _)
    _ ↔ _ := by rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_comm]

theorem rough_step {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    Rough (d+1) m ↔ Rough d m ∧ ¬d ∣ m := by
  constructor
  · intro h
    have hs : Rough d m := by
      intro q hq
      obtain ⟨hqd,hp⟩ := mem_primesBelow.mp hq
      exact h q (mem_primesBelow.mpr ⟨by omega,hp⟩)
    refine ⟨hs,fun hdiv => ?_⟩
    have hf := Nat.minFac_le (by omega : 0 < d)
    exact h d.minFac (mem_primesBelow.mpr ⟨by omega,Nat.minFac_prime (by omega)⟩)
      ((Nat.minFac_dvd d).trans hdiv)
  · rintro ⟨hr,hn⟩ q hq
    obtain ⟨hl,hp⟩ := mem_primesBelow.mp hq
    by_cases h : q=d
    · exact h.symm ▸ hn
    exact hr q (mem_primesBelow.mpr ⟨by omega,hp⟩)

/-- Includes a no-extra-bits assertion, also above the end of the segment. -/
def Valid (p s n x : ℕ) : Prop :=
  ∀ j : ℕ, x.testBit j = true ↔ 16 ∣ j ∧ j/16 < n ∧ Rough p (s + j/16)

theorem erase_bit (x y j : ℕ) :
    (x ^^^ (x &&& y)).testBit j = true ↔ x.testBit j = true ∧ ¬ y.testBit j = true := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> decide

theorem sieve_valid (s n k : ℕ) : Valid (k+2) s n (sieve s n k) := by
  induction k with
  | zero =>
    intro j
    have hr : Rough 2 (s+j/16) := by
      intro q hq
      obtain ⟨hl,hp⟩ := mem_primesBelow.mp hq
      exact (hl.not_ge hp.two_le).elim
    rw [sieve,ones_bits (by decide)]
    simp only [hr,and_true]
    omega
  | succ k ih =>
    intro j
    rw [sieve, erase_bit, ih, show k.succ+2 = k+2+1 by omega, rough_step (d:=k+2) (by omega)]
    by_cases hd : 16 ∣ j
    · obtain ⟨i,rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
      by_cases hi : i<n
      · rw [multiple_bits (by omega) hi]
        simp only [dvd_mul_right,hi,true_and]
      simp [hi]
    simp [hd]

end Arratia.Packed
