module

public import Arratia.ChebTable
public import Arratia.PackedDigits

@[expose] public section

/-!
# Simultaneous checking of floor weights with integer arithmetic

In base A = 2^64 the lower K + 1 digits of the following product
are the quotients k / d for k = 0 through K.
    (1 + A + ... + A^K) (A^d + ... + A^(d * (K/d)))
We prove the identity before using the product for signed tables.
-/

namespace Arratia.Cheb.Packet
open Packed

def A : ℕ := 2^64

def word (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => word f k + A^k * f k

theorem word_add (f g : ℕ → ℕ) (k : ℕ) :
    word (fun i => f i + g i) k = word f k + word g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [word,word,word,ih]
    ring

theorem word_mul (d : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    word (fun i => d * f i) k = d * word f k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word,word,ih]
    ring

theorem ones_tail {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ones w (n+1) = ones w n + 2^(w*n) := by
  have h := ones_mul hw n
  have he := Nat.sub_add_cancel (show 1 ≤ 2^(w*n) from Nat.two_pow_pos _)
  have hh : 1 ≤ 2^w := Nat.two_pow_pos _
  have ha := Nat.sub_add_cancel hh
  rw [ones_succ hw]
  have ht : 2^w * ones w n = (2^w-1) * ones w n + ones w n := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hh]
  rw [ht,← h]
  omega

theorem word_one (n : ℕ) : word (fun _ => 1) n = ones 64 n := by
  induction n with
  | zero => simp [word,ones]
  | succ n ih =>
    rw [word,ih,ones_tail (by decide),pow_mul]
    simp [A]

theorem word_const (c n : ℕ) : word (fun _ => c) n = c * ones 64 n := by
  simpa only [mul_one,word_one] using word_mul c (fun _ => 1) n

def stride (d k : ℕ) := ones (64*d) (k/d+1) - 1

theorem stride_zero {d : ℕ} (hd : 0 < d) : stride d 0 = 0 := by
  rw [stride,Nat.zero_div,ones_succ (by positivity)]
  simp [ones]

theorem stride_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    stride d (k+1) = stride d k + (if d ∣ k+1 then A^(k+1) else 0) := by
  rw [stride,stride,Nat.succ_div]
  by_cases h : d ∣ k+1
  · rw [if_pos h,if_pos h,ones_tail (by positivity)]
    have he : 64*d * (k/d+1) = 64*(k+1) := by
      rw [mul_assoc,← show (k+1)/d = k/d+1 by rw [Nat.succ_div,if_pos h],
        Nat.mul_div_cancel' h]
    have h₀ : 1 ≤ ones (64*d) (k/d+1) := by rw [ones_succ (by positivity)]; omega
    rw [he,pow_mul 2 64 (k+1),A]
    rw [Nat.add_comm (ones _ _), Nat.add_sub_assoc h₀,Nat.add_comm]
  · rw [if_neg h,if_neg h,add_zero,add_zero]

theorem stride_word {d : ℕ} (hd : 0 < d) (k : ℕ) :
    stride d k + (A-1) * word (fun i => i/d) (k+1) = A^(k+1) * (k/d) := by
  have ho : A-1+1 = A := by decide
  induction k with
  | zero => simp [stride_zero hd,word]
  | succ k ih =>
    rw [stride_succ hd,word,Nat.succ_div]
    have he : (if d ∣ k+1 then A^(k+1) else 0) = A^(k+1) * (if d ∣ k+1 then 1 else 0) := by
      split <;> simp
    rw [he]
    rw [pow_succ A (k+1)]
    have hm := congrArg (fun t : ℕ => A^(k+1)*t*((k+1)/d)) ho
    rw [Nat.succ_div] at hm
    nlinarith only [ih, hm]

end Arratia.Cheb.Packet
