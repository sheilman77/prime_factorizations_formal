module

public import Arratia.PackedDigits

@[expose] public section

/-! # Turning a packed sieve into the exact count on any subsegment -/

namespace Arratia.Packed
open Scan Arithmetic

theorem left {p s a b x : ℕ} (h : Valid p s (a+b) x) :
    Valid p s a (x % 2^(16*a)) := by
  intro j
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,h]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₂,by omega,h₄⟩
  rintro ⟨h₁,h₂,h₃⟩
  exact ⟨by omega,h₁,by omega,h₃⟩

theorem right {p s a b x : ℕ} (h : Valid p s (a+b) x) :
    Valid p (s+a) b (x / 2^(16*a)) := by
  intro j
  rw [Nat.testBit_div_two_pow,h,show s+(j+16*a)/16 = s+a+j/16 by omega]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by omega,by omega,h₃⟩
  rintro ⟨h₁,h₂,h₃⟩
  exact ⟨by omega,by omega,h₃⟩

theorem last_digit {p s n x : ℕ} (h : Valid p s (n+1) x) :
    x = 2^(16*n) * (if Rough p (s+n) then 1 else 0) + x%2^(16*n) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos _))]
  by_cases hj : j < 16*n
  · simp [hj]
  rw [if_neg hj]
  apply Bool.eq_iff_iff.mpr
  rw [h]
  by_cases h₀ : j = 16*n
  · subst j
    by_cases hr : Rough p (s+n) <;> simp [hr]
  have hn : ¬ (16 ∣ j ∧ j/16 < n+1) := by omega
  split
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  simp
  omega

theorem zero_valid {p s x : ℕ} (h : Valid p s 0 x) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [h]
  simp

theorem count_inc {s : ℕ} (hs : 0 < s) (p : ℕ) :
    countBefore p (s+1) = countBefore p s + (if Rough p s then 1 else 0) := by
  by_cases hr : Rough p s <;>
    simp [countBefore,Finset.range_add_one,Finset.filter_insert,hs,hr]

theorem pow_mod (n : ℕ) : 2^(16*n) % 65535 = 1 := by
  rw [pow_mul, Nat.pow_mod,show 2^16 % 65535 = 1 by decide,one_pow]
  decide

theorem pop_correct {p s n x : ℕ} (hs : 0 < s) (hn : n < 65535)
    (h : Valid p s n x) :
    pop x ≤ n ∧ countBefore p (s+n) = countBefore p s + pop x := by
  induction n generalizing x with
  | zero => simp [zero_valid h,pop]
  | succ n ih =>
    obtain ⟨hle,he⟩ := ih (by omega) (left (a:=n) (b:=1) h)
    let d := if Rough p (s+n) then 1 else 0
    have hd : d ≤ 1 := by unfold d; split <;> decide
    have heq : pop x = d + pop (x%2^(16*n)) := by
      have hlt : d+pop (x%2^(16*n)) < 65535 := by omega
      change x%65535 = _
      conv => lhs; rw [last_digit h]
      rw [Nat.add_mod,Nat.mul_mod,pow_mod,one_mul,Nat.mod_mod]
      change (d%65535 + pop (x%2^(16*n))) % 65535 = _
      rw [Nat.mod_eq_of_lt (by omega : d < 65535), Nat.mod_eq_of_lt hlt]
    rw [heq, ←Nat.add_assoc, count_inc (by omega) p, he]
    change _ ∧ _ + d = _
    omega

end Arratia.Packed
