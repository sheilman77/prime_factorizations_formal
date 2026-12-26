module

public import Arratia.SmallTailSieve
public import Arratia.ThetaSeven

@[expose] public section

/-!
# Sharp error from presieving by 30

The lower estimate includes the left limits at integer cutoffs. Together
with the upper period bound it gives |Φ(y,7⁻) − 4y/15| ≤ 14/15.
-/

namespace Arratia.SmallTail

open Arratia.Arithmetic

theorem rough_period_ge {p d : ℕ} (hd : ∀ q ∈ primesBelow p, q ∣ d) (n : ℕ) :
    (roughNumbers p d).card + (roughNumbers p n).card ≤ (roughNumbers p (d+n)).card := by
  let S := roughNumbers p (d+n)
  have hlo : roughNumbers p d ⊆ S.filter (· ≤ d) := by
    intro m hm
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hm1,by omega⟩,hr⟩,hmd⟩
  have hmap : Set.MapsTo (fun m : ℕ => d + m) (roughNumbers p n)
      (S.filter (fun m => ¬m ≤ d)) := by
    intro m hm
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    change d + m ∈ S.filter _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    intro q hq hdiv
    exact hr q hq ((Nat.dvd_add_right (hd q hq)).mp hdiv)
  have hinj : Set.InjOn (fun m : ℕ => d + m) (roughNumbers p n) := by
    intro a _ b _ h
    exact Nat.add_left_cancel h
  have hcard := Finset.card_le_card_of_injOn (fun m : ℕ => d + m) hmap hinj
  exact (Nat.add_le_add (Finset.card_le_card hlo) hcard).trans_eq
    (S.card_filter_add_card_filter_not (· ≤ d))

theorem rough_seven_lower (n : ℕ) : 4 * n ≤ 15 * (roughNumbers 7 n).card + 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 30
    · have hfin : ∀ k : Fin 30, 4 * k.val ≤ 15 * (roughNumbers 7 k.val).card + 10 := by
        decide
      exact hfin ⟨n,hn⟩
    have hstep := rough_period_ge (p := 7) (d := 30) (by decide) (n-30)
    have hcard : (roughNumbers 7 30).card = 8 := by decide
    rw [Nat.add_sub_of_le (by omega : 30 ≤ n), hcard] at hstep
    have hprev := ih (n-30) (by omega)
    omega

noncomputable def error (p : ℕ) (y : ℝ) : ℝ := (roughCount p y : ℝ) - y * alpha p

theorem rough_seven_abs {y : ℝ} (hy : 0 ≤ y) : |error 7 y| ≤ 14 / 15 := by
  refine abs_le.mpr ⟨?_, ThetaSeven.rough_seven_real hy⟩
  have h : 4 * (⌊y⌋₊ : ℝ) ≤ 15 * (roughCount 7 y : ℝ) + 10 := by
    unfold roughCount
    exact_mod_cast rough_seven_lower ⌊y⌋₊
  rw [error, alpha_seven]
  linarith only [h,Nat.lt_floor_add_one y]

theorem error_step {p : ℕ} (hp : p.Prime) (y : ℝ) :
    error (p+1) y = error p y - error p (y/p) := by
  have hcount : (roughCount p (y/p) : ℝ) + roughCount (p+1) y = roughCount p y := by
    exact_mod_cast roughCount_succ_of_prime hp y
  unfold error
  rw [alpha_succ p, if_pos hp, ← hcount, div_eq_mul_inv]
  ring

theorem error_step_abs {p : ℕ} (hp : p.Prime) {z : ℝ}
    (h : ∀ {x : ℝ}, 0 ≤ x → |error p x| ≤ z) {y : ℝ} (hy : 0 ≤ y) :
    |error (p+1) y| ≤ z+z := by
  rw [error_step hp]
  exact (abs_sub _ _).trans (add_le_add (h hy) (h (div_nonneg hy (Nat.cast_nonneg p))))

theorem error_unchanged {p q : ℕ} (h : primesBelow p = primesBelow q) (y : ℝ) :
    error p y = error q y := by
  have heq : roughNumbers p ⌊y⌋₊ = roughNumbers q ⌊y⌋₊ := by
    ext m
    simp only [roughNumbers, Finset.mem_filter, Rough, h]
  simp only [error, roughCount, heq, alpha, h]

theorem rough_eleven_abs {y : ℝ} (hy : 0 ≤ y) : |error 11 y| ≤ 28 / 15 := by
  rw [error_unchanged (by decide : primesBelow 11 = primesBelow 8)]
  have h := error_step_abs (by decide : Nat.Prime 7) rough_seven_abs hy
  norm_num at h ⊢
  exact h

theorem rough_thirteen_abs {y : ℝ} (hy : 0 ≤ y) : |error 13 y| ≤ 56 / 15 := by
  rw [error_unchanged (by decide : primesBelow 13 = primesBelow 12)]
  have h := error_step_abs (by decide : Nat.Prime 11) rough_eleven_abs hy
  norm_num at h ⊢
  exact h

theorem rough_seventeen_abs {y : ℝ} (hy : 0 ≤ y) : |error 17 y| ≤ 112 / 15 := by
  rw [error_unchanged (by decide : primesBelow 17 = primesBelow 14)]
  have h := error_step_abs (by decide : Nat.Prime 13) rough_thirteen_abs hy
  norm_num at h ⊢
  exact h

theorem rough_eleven_real {y : ℝ} (hy : 0 ≤ y) :
    (roughCount 11 y : ℝ) - y * alpha 11 ≤ 28 / 15 := (abs_le.mp (rough_eleven_abs hy)).2

theorem rough_thirteen_real {y : ℝ} (hy : 0 ≤ y) :
    (roughCount 13 y : ℝ) - y * alpha 13 ≤ 56 / 15 := (abs_le.mp (rough_thirteen_abs hy)).2

theorem rough_seventeen_real {y : ℝ} (hy : 0 ≤ y) :
    (roughCount 17 y : ℝ) - y * alpha 17 ≤ 112 / 15 := (abs_le.mp (rough_seventeen_abs hy)).2

end Arratia.SmallTail
