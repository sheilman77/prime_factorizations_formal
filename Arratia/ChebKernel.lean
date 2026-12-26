module

public import Arratia.ChebFactor

@[expose] public section

/-!
# A period-420 weight for the upper Chebyshev bound

The floor difference is nonnegative everywhere and positive on
the first 83 positive arguments. A finite kernel calculation and
periodicity establish the two properties.
-/

namespace Arratia.Cheb
open Arithmetic Real

def pos420 (k : ℕ) := k + k / 6 + k / 10 + k / 14 + k / 105
def neg420 (k : ℕ) := k / 2 + k / 3 + k / 5 + k / 7 + k / 12 + k / 20 + k / 42 + k / 70

theorem small420 : ∀ k : Fin 420, neg420 k + (if 0 < k.val ∧ k.val < 84 then 1 else 0) ≤
    pos420 k := by decide +kernel

theorem step420 (k : ℕ) : pos420 (k+420) = pos420 k + 566 ∧
    neg420 (k+420) = neg420 k + 566 := by
  unfold pos420 neg420
  have h6 : (k+420)/6 = k/6 + 70 := Nat.add_mul_div_left k 70 (by decide : 0 < 6)
  have h10 : (k+420)/10 = k/10 + 42 := Nat.add_mul_div_left k 42 (by decide : 0 < 10)
  have h14 : (k+420)/14 = k/14 + 30 := Nat.add_mul_div_left k 30 (by decide : 0 < 14)
  have h105 : (k+420)/105 = k/105 + 4 := Nat.add_mul_div_left k 4 (by decide : 0 < 105)
  have h2 : (k+420)/2 = k/2 + 210 := Nat.add_mul_div_left k 210 (by decide : 0 < 2)
  have h3 : (k+420)/3 = k/3 + 140 := Nat.add_mul_div_left k 140 (by decide : 0 < 3)
  have h5 : (k+420)/5 = k/5 + 84 := Nat.add_mul_div_left k 84 (by decide : 0 < 5)
  have h7 : (k+420)/7 = k/7 + 60 := Nat.add_mul_div_left k 60 (by decide : 0 < 7)
  have h12 : (k+420)/12 = k/12 + 35 := Nat.add_mul_div_left k 35 (by decide : 0 < 12)
  have h20 : (k+420)/20 = k/20 + 21 := Nat.add_mul_div_left k 21 (by decide : 0 < 20)
  have h42 : (k+420)/42 = k/42 + 10 := Nat.add_mul_div_left k 10 (by decide : 0 < 42)
  have h70 : (k+420)/70 = k/70 + 6 := Nat.add_mul_div_left k 6 (by decide : 0 < 70)
  omega

theorem nonneg420 (k : ℕ) : neg420 k ≤ pos420 k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 420
    · exact (Nat.le_add_right _ _).trans (small420 ⟨k,hk⟩)
    have h := ih (k-420) (by omega)
    obtain ⟨h₁,h₂⟩ := step420 (k-420)
    rw [Nat.sub_add_cancel (by omega : 420 ≤ k)] at h₁ h₂
    omega

noncomputable def upperWeight (k : ℕ) :=
  floorFun 1 k + floorFun 6 k + floorFun 10 k + floorFun 14 k + floorFun 105 k -
    (floorFun 2 k + floorFun 3 k + floorFun 5 k + floorFun 7 k + floorFun 12 k + floorFun 20 k + floorFun 42 k + floorFun 70 k)

theorem weight420 (k : ℕ) : upperWeight k = (pos420 k:ℝ) - neg420 k := by
  simp [upperWeight,pos420,neg420,floorFun]

theorem upperWeight_nonneg (k : ℕ) : 0 ≤ upperWeight k := by
  rw [weight420,sub_nonneg]
  exact_mod_cast nonneg420 k

theorem upperWeight_one {k : ℕ} (h₀ : 0 < k) (h₁ : k < 84) : 1 ≤ upperWeight k := by
  have hk := small420 ⟨k,by omega⟩
  simp only [h₀,h₁,and_self,if_true] at hk
  rw [weight420,le_sub_iff_add_le, add_comm]
  exact_mod_cast hk

theorem V_upper (n : ℕ) : V n upperWeight =
    F (n/1) + F (n/6) + F (n/10) + F (n/14) + F (n/105) -
    (F (n/2) + F (n/3) + F (n/5) + F (n/7) + F (n/12) + F (n/20) + F (n/42) + F (n/70)) := by
  simp only [F_div, V, upperWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul]

end Arratia.Cheb
