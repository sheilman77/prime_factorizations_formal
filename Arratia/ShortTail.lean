module

public import Arratia.ShortLoss

@[expose] public section

namespace Arratia.ShortTail
open Arithmetic Real

theorem transfer_margin {p m : ℕ} {u : ℝ} (h601 : 601 ≤ p)
    (hm : p^4 ≤ m) (hu : 0 ≤ u) (hu15 : u ≤ 15) :
    u^2 * log p * p ≤ (7:ℝ)/1000 * m := by
  have hl := log601 h601
  have hp : (601:ℝ) ≤ p := by exact_mod_cast h601
  have hp0 : (0:ℝ) < p := by linarith
  have h₁ : u^2 ≤ 225 := by nlinarith
  have h₂ : log p ≤ (p:ℝ) := by linarith [log_le_sub_one_of_pos hp0]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by linarith) (by norm_num)) hp0.le
  have h₄ : (p:ℝ)^4 ≤ m := by exact_mod_cast hm
  have h₅ : (601:ℝ)^2 ≤ (p:ℝ)^2 := by gcongr
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₅ (sq_nonneg (p:ℝ)),sq_nonneg (p:ℝ)]

theorem master {p m : ℕ} (hp : p.Prime) (h601 : 601 ≤ p)
    (hm : p^4 ≤ m) (hr : Region (log p) (log m / log p)) :
    Master p m := by
  by_cases h15 : p^15 ≤ m
  · exact LongRange.master_fifteenth_power hp (by exact_mod_cast h15)
  have hpm := (le_self_pow₀ hp.one_le (by decide : 4 ≠ 0)).trans hm
  have hm216 := (Nat.pow_le_pow_left h601 4).trans hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hp.pos.trans_le hpm
  have hl := log601 h601
  have hl0 : 0 < log p := by linarith
  let u := log m / log p
  have hu : 10 ≤ u := by
    unfold u
    rcases hr with h|h <;> linarith [h.2]
  have hu15 : u ≤ 15 := by
    have ht := mt (power_le_iff_le_log_ratio hp hm0 15).mpr
      (by exact_mod_cast h15 : ¬(p:ℝ)^15 ≤ m)
    simpa only [Nat.cast_ofNat] using (le_of_not_ge ht)
  have hlog : log m = u * log p := (div_mul_cancel₀ _ hl0.ne').symm
  have he := rough hp h601 hm0 hr hlog
  rw [div_mul_eq_mul_div,div_le_iff₀ hm0] at he
  have hx := transfer_margin h601 hm (by linarith) hu15
  apply Affine.sufficient hp (by omega) hpm (by omega) hlog.le le_rfl hl0.le
  unfold SmallTail.error
  linarith only [mul_le_mul_of_nonneg_left he hl0.le,mul_le_mul_of_nonneg_left hx hl0.le]

theorem tenth {p : ℕ} (hp : p.Prime) (hq : 98304 ≤ p)
    {y : ℝ} (hy : (p:ℝ)^10 ≤ y) : Master p y := by
  have hy0 := (pow_pos (by exact_mod_cast hp.pos : (0:ℝ) < p) 10).trans_le hy
  have hm : p^10 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0.le).mpr (by exact_mod_cast hy)
  have hm0 : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast (pow_pos hp.pos 10).trans_le hm
  apply master_of_natFloor hy0.le
  apply master hp (by omega) ((Nat.pow_le_pow_right hp.pos (by decide : 4 ≤ 10)).trans hm)
  refine Or.inr ⟨log98304 hq,?_⟩
  simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 10).mp (by exact_mod_cast hm)

theorem eleventh {p : ℕ} (hp : p.Prime) (hq : 601 ≤ p)
    {y : ℝ} (hy : (p:ℝ)^11 ≤ y) : Master p y := by
  have hy0 := (pow_pos (by exact_mod_cast hp.pos : (0:ℝ) < p) 11).trans_le hy
  have hm : p^11 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0.le).mpr (by exact_mod_cast hy)
  have hm0 : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast (pow_pos hp.pos 11).trans_le hm
  apply master_of_natFloor hy0.le
  apply master hp hq ((Nat.pow_le_pow_right hp.pos (by decide : 4 ≤ 11)).trans hm)
  refine Or.inl ⟨log601 hq,?_⟩
  simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 11).mp (by exact_mod_cast hm)

end Arratia.ShortTail
