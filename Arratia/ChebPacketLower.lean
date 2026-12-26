module

public import Arratia.ChebLarge

@[expose] public section

/-!
# A packed comparison for lower estimates

The lower test requires zero bits at a threshold larger by one.
-/

namespace Arratia.Cheb.Packet
open Packed

def acceptsLower (P M : Table) (T K : ℕ) : Bool :=
  decide (units P * K < H ∧ units M * K + (T+1) ≤ H ∧
    (slack P M (T+1) K &&& mask K) = 0)

theorem acceptsLower_sound {P M : Table} {K T : ℕ} (hp : valid P = true)
    (hm : valid M = true) (hu : units P = units M)
    (h : acceptsLower P M T K = true) : lowerCheck P M T K = true := by
  simp only [acceptsLower,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,hbit⟩ := h
  have hall (k : ℕ) (h0 : 0 < k) (hK : k ≤ K) : remSum k M ≤ T + remSum k P := by
    have hs : (slack P M (T+1) K).testBit (64*k+63) = false := by
      have hc := congrArg (fun x : ℕ => x.testBit (64*k+63)) hbit
      rw [Nat.testBit_and,mask_bit h0 hK, Bool.and_true] at hc
      simpa using hc
    have hval := residue_lt (M:=M) (T:=T+1) h₁
    rw [slack_word hp hm h₁ h₂,word_bit (residue P M (T+1)) _ hval k (by omega)] at hs
    have low : residue P M (T+1) k < H := by
      by_contra! hh
      have hl := hval k (by omega)
      have hA : A = H+H := by decide
      let r := residue P M (T+1) k - H
      have hr : r < 2^63 := by change r < H; unfold r; omega
      have he : residue P M (T+1) k = 2^63 * 1 + r := by
        rw [mul_one]; change _ = H + r; unfold r; omega
      rw [he,Nat.testBit_two_pow_mul_add _ hr] at hs
      norm_num at hs
    have ha := coeff_add P k
    have hb := coeff_add M k
    rw [hu] at ha
    unfold residue H at low
    omega
  suffices ∀ i : ℕ, i ≤ K → lowerCheck P M T i = true from this K le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [lowerCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hall _ (by omega) hi,ih (by omega)⟩

end Arratia.Cheb.Packet

namespace Arratia.Cheb
open Arithmetic Real

theorem big_lower_floor_table {P M : Table} {T K B n : ℕ}
    (hn : 100000000 ≤ n) (hK : K < 62500)
    (hv : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) :
    sumF n P - sumF n M - B * (5/4 * ((n:ℝ)/(K+1))) ≤ T * ((primeCount n:ℝ) * log n) := by
  have hV := V_mono n (lower_floors hv hu h hb)
  rw [V_add,V_add,V_mul,V_mul] at hV
  have ha := mul_le_mul_of_nonneg_left (cut_le_pi n) (Nat.cast_nonneg (α:=ℝ) T)
  have ht := mul_le_mul_of_nonneg_left (psi_le_large (Nat.succ_pos K) hK hn) (Nat.cast_nonneg (α:=ℝ) B)
  rw [Nat.cast_succ] at ht
  unfold sumF
  linarith only [ha,hV,ht]

theorem big_lower_rate {P M : Table} {n T K B : ℕ} (hn : 100000000 ≤ n)
    (hK : K < 62500)
    (hp : valid P = true) (hm : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) (hd : mass M ≤ mass P) :
    (((logLow M:ℝ) / 10000000000 - (logHigh P:ℝ) / 10000000000) -
        ((mass P:ℝ)+mass M) / 5000000 - (5/4)*B/((K:ℝ)+1)) * n ≤
        (T:ℝ) * ((primeCount n:ℝ) * log n) := by
  have ha := big_lower_floor_table hn hK hm hu h hb
  have h₁ := (table_bounds (by omega : 216000 ≤ n) hp).1
  have h₂ := (table_bounds (by omega : 216000 ≤ n) hm).2
  rw [hu] at h₁
  have hlog := mul_le_mul_of_nonneg_left
    (log_100M (show (100000000:ℝ) ≤ n by exact_mod_cast hn))
    (show 0 ≤ (mass P:ℝ)+mass M by positivity)
  have hd' : (mass M:ℝ) ≤ mass P := by exact_mod_cast hd
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha,h₁,h₂,hlog,hd']

end Arratia.Cheb
