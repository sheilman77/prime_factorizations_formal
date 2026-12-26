module

public import Arratia.ProductPanel

@[expose] public section

/-! The decreasing kernel for the semiprime count needs only the first panel. -/

namespace Arratia.Product
open Arithmetic Real Buchstab

theorem first_panel (H : CoarseTheta) {p : ℕ} (hp : 100000000 ≤ p)
    {x u : ℝ} (hx : 0 < x) (hu : 2 ≤ u) (hlog : log x = u*log p) :
    log p * panel p x 1 ≤ 1017/1000 * (log (u-1)/u) + 14/100 / ((u-1)*log p) := by
  have hz : (100000000:ℝ) ≤ p := by exact_mod_cast hp
  have hL := Selberg.log_cutoff_lower hz
  have hL0 : 0 < log p := by linarith
  have hl : 2*log p ≤ log x := hlog ▸ mul_le_mul_of_nonneg_right hu (by linarith)
  have hzx : (p:ℝ) ≤ √x := (log_le_log_iff (by linarith : (0:ℝ) < p)
    (sqrt_pos.mpr hx)).mp (by rw [log_sqrt hx.le]; linarith)
  have hh : 3 ≤ log x - log (√x) := by rw [log_sqrt hx.le]; linarith
  have hw := kernel_good (by linarith : (1:ℝ) < p) hh (by decide : 1 ≤ 3) deriv_F₁
  have hak : ⌈(p:ℝ)⌉₊ ≤ topIndex x :=
    (Nat.ceil_le_ceil hzx).trans (Nat.ceil_le_floor_add_one _)
  have hh' := local_abel H (by linarith) hzx hw hak le_rfl
  have hid : panel p x 1 =
      ∑ q ∈ band ⌈(p:ℝ)⌉₊ (topIndex x), log q * Buchstab.kernel 1 (log x) q := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := (mem_band.mp hq).2.2
    have hlogq := log_pos (by exact_mod_cast hq'.one_lt : (1:ℝ) < q)
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq'.pos
    rw [Buchstab.kernel,log_div hx.ne' hq0.ne']
    field_simp
  rw [← hid,diff₁ hz hx hu hlog,Nat.ceil_natCast,Buchstab.kernel,
    show log x - log p = (u-1)*log p by rw [hlog];ring] at hh'
  have hp0 : (0:ℝ) < p := by linarith
  have ht : 0 < u-1 := by linarith
  refine (mul_le_mul_of_nonneg_left hh' hL0.le).trans ?_
  rw [mul_add]
  apply add_le_add
  · unfold I₁
    exact le_of_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (count_discrepancy H hp) (by positivity)) hL0.le).trans ?_
    exact le_of_eq (by field_simp)

theorem first_sum (H : CoarseTheta) {p : ℕ} (hp : 100000000 ≤ p) {x : ℝ}
    (hlo : (p:ℝ)^2 ≤ x) :
    (∑ q ∈ band ⌈(p:ℝ)⌉₊ (topIndex x), (primeCount (x/q) : ℝ)) ≤
      1091/1000*x * panel p x 1 := by
  have hz : (100000000:ℝ) ≤ p := by exact_mod_cast hp
  have hzx := le_sqrt_of_sq_le hlo
  have hx : 0 ≤ x := (sq_nonneg _).trans hlo
  unfold panel
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨_,hqs,hp⟩ := mem_top.mp hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hsx : √x ≤ x/q := (le_div_iff₀ hq0).mpr
    ((mul_le_mul_of_nonneg_left hqs (sqrt_nonneg _)).trans_eq (mul_self_sqrt hx))
  apply le_trans (count_upper H ((hz.trans hzx).trans hsx))
  exact le_of_eq (by ring)

end Arratia.Product
