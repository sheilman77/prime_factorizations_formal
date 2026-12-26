module

public import Arratia.Upper4Panel

@[expose] public section

/-!
# First-strip estimate retaining the negative square

The signed rank and square of the prime count come from exact counting
of semiprimes. The positive linear count at the square root needs only a
trivial bound.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

theorem rank_count {z : ℝ} (hz : 0 ≤ z) : rank ⌈z⌉₊ ≤ (primeCount z:ℝ) := by
  unfold rank primeCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq,hp⟩ := mem_primesBelow.mp hq
  exact mem_primesUpTo.mpr ⟨(Nat.le_floor_iff hz).mpr
    (Nat.lt_ceil.mp hq).le,hp⟩

theorem upper_sum {t x z : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hlo : z^2 ≤ x) :
    (∑ q ∈ band ⌈z⌉₊ (topIndex x), (primeCount (x/q) : ℝ)) ≤
      x * (U*panel z x 1 + J*panel z x 2) := by
  have hzx := le_sqrt_of_sq_le hlo
  have hx : 0 ≤ x := (sq_nonneg _).trans hlo
  unfold panel
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨_,hqs,hp⟩ := mem_top.mp hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hsx : √x ≤ x/q := (le_div_iff₀ hq0).mpr
    ((mul_le_mul_of_nonneg_left hqs (sqrt_nonneg _)).trans_eq (mul_self_sqrt hx))
  apply le_trans (H.piHi ((hz.trans hzx).trans hsx))
  exact le_of_eq (by ring)

/-- The coefficient of π(√x)^2 is negative in the exact count. Its
lower bound is the source of the favorable quadratic term in w. -/
theorem square_lower {t x z u : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hlo : z^2 ≤ x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    2*(1/log z)/u^2 * (L+K*(2*(1/log z)/u))^2 ≤
      log z / x * ((primeCount (√x):ℝ)^2 / 2) := by
  have hzx := le_sqrt_of_sq_le hlo
  have hs := hz.trans hzx
  have hmin := H.minimum.trans hz
  have hL := log_min hmin
  have hS := log_min (H.minimum.trans hs)
  have hx : 0 < x := by nlinarith
  have hu0 : 0 < u := by linarith
  have h0 : 0 ≤ √x / log (√x) * (L+K/log (√x)) :=
    mul_nonneg (div_nonneg (sqrt_nonneg _) hS.le)
      (add_nonneg L_pos.le (div_nonneg K_pos.le hS.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ h0 (H.piLo hs) 2) (by norm_num : (0:ℝ) ≤ 2)) (div_pos hL hx).le)
  rw [log_sqrt hx.le,hlog,mul_pow,div_pow,sq_sqrt hx.le]
  have he : K/(u * log z/2) = K*(2*(1/log z)/u) := by ring
  rw [he]
  exact le_of_eq (by field_simp)

theorem upper_rank {t x z : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) :
    log z / x * (rank ⌈z⌉₊^2 / 2) ≤
      z^2/x * ((1/log z)/2*(U+J*(1/log z))^2) := by
  have hmin := H.minimum.trans hz
  have hL := log_min hmin
  have h0 : 0 ≤ rank ⌈z⌉₊ := Nat.cast_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ h0 ((rank_count (z:=z) (by linarith)).trans (H.piHi hz)) 2)
    (by norm_num : (0:ℝ) ≤ 2)) (div_pos hL hx).le) ?_
  rw [show J / log z = J * (1 / log z) by ring]
  exact le_of_eq (by field_simp)

theorem upper_top {t x z u : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hlo : z^2 ≤ x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    log z / x * (primeCount x:ℝ) ≤ (U+J*((1/log z)/u))/u := by
  have hmin := H.minimum.trans hz
  have hx : t ≤ x := hz.trans (by nlinarith)
  have hx0 : 0 < x := by nlinarith
  have hu0 : 0 < u := by linarith
  have hL := log_min hmin
  refine le_trans (mul_le_mul_of_nonneg_left (H.piHi hx) (div_pos hL hx0).le) ?_
  rw [hlog,show J/(u*log z) = J*((1/log z)/u) by ring]
  exact le_of_eq (by field_simp)

/-- The linear term and the two possible exceptional contributions
from 1 and a prime cube are small on the whole first strip. -/
theorem linear_remainder {z x : ℝ} (hz : 216000 ≤ z) (hlo : z^2 ≤ x) :
    log z / x * ((primeCount (√x):ℝ)/2 + 2) ≤ 1/10000 := by
  have hzx := le_sqrt_of_sq_le hlo
  have hx : 0 < x := by nlinarith
  have hpc : (primeCount (√x):ℝ) ≤ √x := by
    refine le_trans ?_ (Nat.floor_le (sqrt_nonneg x))
    apply Nat.cast_le.mpr
    calc
      _ ≤ (Finset.Icc 1 ⌊√x⌋₊).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hqp,hprime⟩ := mem_primesUpTo.mp hq
        exact Finset.mem_Icc.mpr ⟨hprime.one_le,hqp⟩
      _ = _ := by simp
  have hb : (primeCount (√x):ℝ)/2 + 2 ≤ √x := by linarith
  have hL := log_min hz
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  exact (mul_le_mul_of_nonneg_left hb hL.le).trans (le_trans
    (mul_le_mul_of_nonneg_right ((log_slope hz).2) (sqrt_nonneg _))
    (by linarith only [mul_le_mul_of_nonneg_right hzx (sqrt_nonneg x),
      mul_self_sqrt hx.le,hx]))

noncomputable def main (w u : ℝ) :=
  (U+J*(w/u))/u - 2*w/u^2 * (L+K*(2*w/u))^2 + U*(U*I₁ u + J*w*I₂ u)

set_option maxHeartbeats 600000 in
/-- Combine the signed square, upper bounds for positive prime sums,
and the elementary linear remainder. -/
theorem raw {t z x u : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hlo : z^2 ≤ x) (hhi : x ≤ z^3) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    density z x ≤ main (1/log z) u + boundary (1/log z) u +
      1/10000 + z^2/x*((1/log z)/2*(U+J*(1/log z))^2) := by
  have hmin := H.minimum.trans hz
  have hx : 0 < x := by nlinarith
  have hL := log_min hmin
  have hrough := first_le (by linarith : 2 ≤ z) hlo hhi
  have hsum := upper_sum H hz hlo
  have h₁ := mul_le_mul_of_nonneg_left (hrough.trans
    (add_le_add le_rfl hsum)) (div_pos hL hx).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hx.ne'] at h₁
  have hr : 0 ≤ rank ⌈z⌉₊ := Nat.cast_nonneg _
  have h₂ := mul_nonneg (div_pos hL hx).le hr
  unfold density main
  rw [show log z*phi z x/x = log z/x*phi z x by ring]
  linarith only [h₁,h₂,total_panel H hz hx hu hlog, square_lower H hz hlo hu hlog,
    linear_remainder hmin hlo,upper_rank H hz hx,upper_top H hz hlo hu hlog]

end Arratia.Upper4
