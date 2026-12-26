module

public import Arratia.ChebPacketLaw

@[expose] public section

/-!
# Verifying all floor inequalities by testing the top bit of each digit

An offset of 2^63 is added to every digit before subtraction.
The two individual coefficients are proved smaller than this offset
so neither a borrow nor a carry can cross a digit boundary.
-/

namespace Arratia.Cheb.Packet
open Packed

def H : ℕ := 2^63

def mask (K : ℕ) : ℕ := H * (2^64 * ones 64 K)

def slack (P M : Table) (T K : ℕ) : ℕ :=
  let R := modulus K
  let x := packet K P + H * ones 64 (K+1)
  let y := packet K M + T * ones 64 (K+1)
  (x%R + R - y%R)%R

def accepts (P M : Table) (T K : ℕ) : Bool :=
  decide (units P * K < H ∧ units M * K + T ≤ H ∧
    (slack P M T K &&& mask K) = mask K)

theorem slack_spec {R x y z : ℕ} (hr : 0 < R) (hz : z < R)
    (he : x ≡ y + z [MOD R]) : (x%R + R - y%R)%R = z := by
  have hy : y%R ≡ y [MOD R] := by simp [Nat.ModEq]
  have hx : x%R + R ≡ x [MOD R] := by simp [Nat.ModEq]
  have hle : y%R ≤ x%R + R := by have := Nat.mod_lt y hr; omega
  have hc := (hx.trans he).sub hle (Nat.le_add_right y z) hy
  rw [Nat.add_sub_cancel_left] at hc
  exact Eq.trans hc (Nat.mod_eq_of_lt hz)

theorem digit_ok {l : Table} {K i : ℕ} (hi : i ≤ K) :
    coeff l i ≤ units l * K :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hi)

def residue (P M : Table) (T i : ℕ) := coeff P i + H - (coeff M i + T)

theorem residue_lt {P M : Table} {T K : ℕ}
    (h₁ : units P * K < H) : ∀ i, i < K+1 → residue P M T i < A := by
  intro i hi
  have hp' := (digit_ok (l:=P) (K:=K) (Nat.le_of_lt_succ hi)).trans_lt h₁
  have hA : A = H+H := by decide
  unfold residue
  omega

theorem word_congr (n : ℕ) (f g : ℕ → ℕ) (he : ∀ i, i < n → f i = g i) :
    word f n = word g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih (fun i hi => he i (by omega)),he n (by omega)]

theorem residue_aux {P M : Table} {T K : ℕ} (h₂ : units M * K + T ≤ H) :
    ∀ n, n ≤ K+1 →
      word (fun i => coeff P i + H) n =
        word (fun i => coeff M i + T) n + word (residue P M T) n := by
  intro n hn
  rw [← word_add]
  apply word_congr
  intro i hi
  have hm' := digit_ok (l:=M) (K:=K) (show i ≤ K by omega)
  have hsub : coeff M i + T ≤ coeff P i + H :=
    ((Nat.add_le_add_right hm' T).trans h₂).trans (Nat.le_add_left _ _)
  exact (Nat.add_sub_of_le hsub).symm

theorem slack_congr {P M : Table} {T K : ℕ}
    (hp : valid P = true) (hm : valid M = true)
    (h₂ : units M * K + T ≤ H) :
    packet K P + H * ones 64 (K+1) ≡
      packet K M + T * ones 64 (K+1) + word (residue P M T) (K+1) [MOD modulus K] := by
  have hW := residue_aux (P:=P) h₂ (K+1) le_rfl
  rw [word_add, word_add (coeff M), word_const, word_const] at hW
  have hpa := (packet_congr hp K).add_right (H * ones 64 (K+1))
  have hma := (packet_congr hm K).add_right (T * ones 64 (K+1))
  apply hpa.trans
  rw [hW]
  exact (hma.add_right _).symm

theorem slack_word {P M : Table} {T K : ℕ}
    (hp : valid P = true) (hm : valid M = true)
    (h₁ : units P * K < H) (h₂ : units M * K + T ≤ H) :
    slack P M T K = word (residue P M T) (K+1) :=
  slack_spec (show 0 < modulus K by unfold modulus A; positivity)
    (word_lt _ _ (residue_lt h₁)) (slack_congr hp hm h₂)

theorem mask_bit {K k : ℕ} (h0 : 0 < k) (hK : k ≤ K) :
    (mask K).testBit (64*k+63) = true := by
  rw [mask,H,Nat.testBit_two_pow_mul,Nat.add_sub_cancel]
  simp only [Nat.testBit_two_pow_mul, Bool.and_eq_true,decide_eq_true_eq,
    ones_bits (by decide : 0 < 64)]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem accepts_sound {P M : Table} {K T : ℕ} (hp : valid P = true)
    (hm : valid M = true) (hu : units P = units M)
    (h : accepts P M T K = true) : upperCheck P M T K = true := by
  simp only [accepts,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,hbit⟩ := h
  let g (i : ℕ) := coeff P i + H - (coeff M i + T)
  have hval : ∀ i, i < K+1 → g i < A := by
    intro i hi
    have hp' := (digit_ok (l:=P) (K:=K) (Nat.le_of_lt_succ hi)).trans_lt h₁
    have hA : A = H+H := by decide
    unfold g
    omega
  have hall (k : ℕ) (h0 : 0 < k) (hK : k ≤ K) : T + remSum k P ≤ remSum k M := by
    have hs : (slack P M T K).testBit (64*k+63) = true := by
      have hc := congrArg (fun x : ℕ => x.testBit (64*k+63)) hbit
      rw [Nat.testBit_and,mask_bit h0 hK, Bool.and_true] at hc
      exact hc
    rw [slack_word hp hm h₁ h₂,word_bit (residue P M T) _ hval k (by omega)] at hs
    have high : H ≤ g k := by
      by_contra! hh
      rw [Nat.testBit_lt_two_pow (show residue P M T k < 2^63 from hh)] at hs
      contradiction
    obtain ha := coeff_add P k
    obtain hb := coeff_add M k
    rw [hu] at ha
    unfold g H at high
    omega
  suffices ∀ i : ℕ, i ≤ K → upperCheck P M T i = true from this K le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [upperCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hall _ (by omega) hi,ih (by omega)⟩

end Arratia.Cheb.Packet
