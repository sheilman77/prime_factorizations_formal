module

public import Arratia.ProductFirstSum

@[expose] public section

/-! Bounding the normalized rough count up to and including the cube. -/

namespace Arratia.Product
open Arithmetic Real Buchstab

theorem small_sqrt {p x : ℝ} (hp : 100000000 ≤ p) (hlo : p^2 ≤ x) :
    log p / x * ((primeCount (√x):ℝ)/2 + 2) ≤ 1/100000 := by
  have hzx := le_sqrt_of_sq_le hlo
  have hx : 0 < x := by nlinarith
  have hpc : (primeCount (√x):ℝ) ≤ √x := by
    have he := LongRange.count_upper_at_nat ⌊√x⌋₊
    unfold primeCount at he ⊢
    rw [Nat.floor_natCast] at he
    exact he.trans (Nat.floor_le (sqrt_nonneg x))
  have hb : (primeCount (√x):ℝ)/2 + 2 ≤ √x := by linarith
  have hL : 0 < log p := log_pos (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  exact (mul_le_mul_of_nonneg_left hb hL.le).trans (le_trans
    (mul_le_mul_of_nonneg_right (log_huge hp) (sqrt_nonneg _))
    (by linarith only [mul_le_mul_of_nonneg_right hzx (sqrt_nonneg x),
      mul_self_sqrt hx.le,hx]))

theorem first_rough (H : CoarseTheta) {p : ℕ} (hp : 100000000 ≤ p)
    {x u : ℝ} (hu : 2 ≤ u) (hlog : log x = u*log p)
    (hlo : (p:ℝ)^2 ≤ x) (hhi : x ≤ (p:ℝ)^3) :
    log p * (roughCount p x : ℝ) / x ≤
      1053/1000 / u + 1/100000 + 1091/1000 *
        (1017/1000*(log (u-1)/u) + 14/100 / ((u-1)*log p)) := by
  have hpr : (100000000:ℝ) ≤ p := by exact_mod_cast hp
  have hpx := le_sqrt_of_sq_le hlo
  have hx : 0 < x := by nlinarith
  have hx' := (pow_le_pow_left₀ (by norm_num) hpr 2).trans hlo
  have hL := log_pos (by linarith : (1:ℝ) < p)
  have hu0 : 0 < u := by linarith
  have hr : rank ⌈(p:ℝ)⌉₊ ≤ (primeCount (√x):ℝ) := by
    rw [← top_rank]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    exact mem_primesBelow.mpr ⟨(mem_primesBelow.mp hq).1.trans_le
      ((Nat.ceil_le_ceil hpx).trans (Nat.ceil_le_floor_add_one _)),(mem_primesBelow.mp hq).2⟩
  have hr0 : 0 ≤ rank ⌈(p:ℝ)⌉₊ := Nat.cast_nonneg _
  have ha := first_le (by linarith : (2:ℝ) ≤ p) hlo hhi
  rw [phi_nat] at ha
  have he : (roughCount p x:ℝ) ≤ 1053/1000*x/log x + ((primeCount (√x):ℝ)/2 + 2)
      + 1091/1000*x*panel p x 1 := by
    linarith only [ha,hr0,pow_le_pow_left₀ hr0 hr 2,count_large H hx',first_sum H hp hlo]
  rw [mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_left he (div_pos hL hx).le).trans ?_
  rw [mul_add,mul_add,show log p / x * (1053/1000*x/log x) = 1053/1000/u by
    rw [hlog];field_simp]
  apply add_le_add (add_le_add le_rfl (small_sqrt hpr hlo))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (first_panel H hp hx hu hlog) (by norm_num))
  exact le_of_eq (by field_simp)

theorem first_margin {u L : ℝ} (hu : 2 ≤ u) (hv : u ≤ 3) (hl : 92/5 ≤ L) :
    u^2 * (1053/1000 / u + 1/100000 + 1091/1000 *
      (1017/1000*(log (u-1)/u) + 14/100 / ((u-1)*L)) - 56034/100000) ≤ 484/1000 := by
  have hu0 : 0 < u := by linarith
  have ht : 0 < u-1 := by linarith
  have hl0 : 0 < L := by linarith
  have hlog := log_le_sub_one_of_pos (show 0 < (u-1)/2 by positivity)
  rw [log_div ht.ne' (by norm_num)] at hlog
  have hlog' : log (u-1) ≤ 694/1000 + (u-3)/2 := by
    linarith only [hlog,LogBounds.log_two_bounds.2]
  have hquot : u^2 * (14/100 / ((u-1)*L)) ≤ (9/2)*(14/100)/(92/5) := by
    rw [← mul_div_assoc]
    have hs : u^2 ≤ 9/2*(u-1) := by nlinarith only [hu,hv]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hs,mul_le_mul_of_nonneg_left hl ht.le]
  have he : u^2 / u = u := by field_simp
  have hs : u ≤ 3 := hv
  have ht' := mul_le_mul_of_nonneg_left hlog' hu0.le
  simp only [div_eq_mul_inv] at he ht' hquot ⊢
  linarith only [ht',hquot,he,congrArg (fun a => a*log (u-1)) he,hv,sq_nonneg (u-3)]

end Arratia.Product
