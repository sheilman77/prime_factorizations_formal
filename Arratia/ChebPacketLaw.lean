import Arratia.ChebPacked

/-!
# The weighted quotient digits of a packed table
-/

namespace Arratia.Cheb.Packet
open Packed

def raw (k : ℕ) : Table → ℕ
  | [] => 0
  | (d,v)::l => (d*v) * stride d k + raw k l

def coeff (l : Table) (k : ℕ) : ℕ :=
  units l * k - remSum k l

theorem coeff_add (l : Table) (k : ℕ) :
    coeff l k + remSum k l = units l * k := by
  unfold coeff
  apply Nat.sub_add_cancel
  induction l with
  | nil => simp [units,remSum]
  | cons h l ih =>
    obtain ⟨d,v⟩ := h
    rw [units,remSum,Nat.add_mul,Nat.mul_comm v k]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (Nat.mod_le _ _)) ih

theorem coeff_cons (d v : ℕ) (l : Table) :
    coeff ((d,v)::l) = fun k => d*v * (k/d) + coeff l k := by
  funext k
  have ha := coeff_add ((d,v)::l) k
  rw [remSum,units] at ha
  have h := congrArg (fun x : ℕ => x*v) (Nat.div_add_mod k d)
  dsimp at h
  linarith only [ha,h,coeff_add l k]

theorem raw_word {l : Table} (hv : valid l = true) (k : ℕ) :
    raw k l + (A-1) * word (coeff l) (k+1) = A^(k+1) * coeff l k := by
  induction l with
  | nil =>
    have h : word (coeff []) (k+1) = 0 := by
      have he : coeff [] = fun _ => 0 := by funext i; simp [coeff,units,remSum]
      rw [he,word_const,zero_mul]
    rw [h,raw]
    simp [coeff,units,remSum]
  | cons a l ih =>
    obtain ⟨d,v⟩ := a
    obtain ⟨hd,hl⟩ := valid_cons.mp hv
    rw [coeff_cons,raw,word_add]
    rw [word_mul (d*v) (fun i => i/d)]
    have h := congrArg (fun x : ℕ => d*v*x) (stride_word hd.1 k)
    dsimp at h
    linarith only [h,ih hl]

def modulus (k : ℕ) := A^(k+1)

def packet (k : ℕ) (l : Table) := raw k l * ones 64 (k+1)

theorem packet_congr {l : Table} (hv : valid l = true) (k : ℕ) :
    packet k l ≡ word (coeff l) (k+1) [MOD modulus k] := by
  have ha : (A-1) * ones 64 (k+1) + 1 = modulus k := by
    rw [modulus,A,←ones_mul (by decide),← pow_mul]
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  have he : packet k l + modulus k * word (coeff l) (k+1) =
      word (coeff l) (k+1) + modulus k * (coeff l k * ones 64 (k+1)) := by
    have h := congrArg (fun x : ℕ => x * ones 64 (k+1)) (raw_word hv k)
    have hc := congrArg (fun x : ℕ => x * word (coeff l) (k+1)) ha
    dsimp at h hc
    unfold packet modulus at *
    linarith only [h,hc]
  have hm (x y : ℕ) : x + modulus k * y ≡ x [MOD modulus k] := by
    unfold Nat.ModEq
    simp
  apply (hm _ _).symm.trans
  rw [he]
  exact hm _ _

theorem word_lt (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i, i < n → f i < A) : word f n < A^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h := ih fun i hi => hf i (by omega)
    have hm := Nat.mul_le_mul_left (A^n) (show f n + 1 ≤ A from hf n (by omega))
    rw [Nat.mul_add,Nat.mul_one] at hm
    rw [word,pow_succ]
    omega

theorem word_bit (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i, i < n → f i < A)
    (k : ℕ) (hk : k < n) :
    (word f n).testBit (64*k+63) = (f k).testBit 63 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i, i < n → f i < A := fun i hi => hf i (by omega)
    have ht := word_lt f n h'
    rw [A,← pow_mul] at ht
    rw [word, Nat.add_comm,A,←pow_mul,Nat.testBit_two_pow_mul_add _ ht]
    by_cases he : k = n
    · subst k
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [if_pos (by omega)]
    exact ih h' (by omega)

end Arratia.Cheb.Packet
