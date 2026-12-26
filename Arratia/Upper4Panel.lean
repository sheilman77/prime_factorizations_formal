module

public import Arratia.Upper4Tools

@[expose] public section

/-!
# Two logarithmic panels on the first strip

We reuse the logarithmic primitives and their derivative proofs.
The endpoint differences are valid down to the lower cutoff here.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

theorem diff_first {z x u : ℝ} (hz : 1 < z) (hx : 0 < x)
    (hu : 2 ≤ u) (hlog : log x = u*log z) :
    F₁ (log x) (√x) - F₁ (log x) z = I₁ u/(log z)^1 := by
  have ht : 0 < u-1 := by linarith
  have hL := log_pos hz
  unfold F₁ I₁
  rw [log_sqrt hx.le,hlog,show u*log z - u*log z/2 = u*log z/2 by ring,
    sub_self,zero_div,show u*log z-log z = (u-1)*log z by ring,
    log_mul ht.ne' hL.ne']
  ring

theorem diff_second {z x u : ℝ} (hz : 1 < z) (hx : 0 < x)
    (hu : 2 ≤ u) (hlog : log x = u*log z) :
    F₂ (log x) (√x) - F₂ (log x) z = I₂ u/(log z)^2 := by
  have ht : 0 < u-1 := by linarith
  have hu0 : 0 < u := by linarith
  have hL := log_pos hz
  unfold F₂
  rw [← sub_div,add_sub_add_comm,diff_first hz hx hu hlog,log_sqrt hx.le,hlog,
    show u*log z - u*log z/2 = u*log z/2 by ring,
    show u*log z-log z = (u-1)*log z by ring]
  unfold I₁ I₂
  field_simp
  ring

/-- A panel sums the terms 1 / (q log(x/q)^k) for z ≤ q ≤ √x.
The factor k is at most three in the derivative comparison. -/
theorem panel_bound {t z x u : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) (hu : 2 ≤ u) (hlog : log x = u*log z) {k : ℕ} (hk : k ≤ 3)
    {F : ℝ → ℝ} {I : ℝ}
    (hder : ∀ {t : ℝ}, 0 < t → 0 < log t → 0 < log x-log t →
      HasDerivAt F (kernel k (log x) t) t)
    (hdiff : F (√x) - F z = I/(log z)^k) :
    panel z x k ≤ U*(I/(log z)^k) + D / (log z*((u-1)*log z)^k) := by
  have hmin := H.minimum.trans hz
  have hL := (log_slope hmin).1
  have hl : 2*log z ≤ log x := hlog ▸ mul_le_mul_of_nonneg_right hu (by linarith)
  have hzx : z ≤ √x := (log_le_log_iff (by linarith : 0 < z)
    (sqrt_pos.mpr hx)).mp (by rw [log_sqrt hx.le]; linarith)
  have hh : 3 ≤ log x - log (√x) := by rw [log_sqrt hx.le]; linarith
  have hw := kernel_good (by linarith : 1 < z) hh hk hder
  have hak : ⌈z⌉₊ ≤ topIndex x := (Nat.ceil_le_ceil hzx).trans (Nat.ceil_le_floor_add_one _)
  have h := abel_sum H hz hzx hw hak le_rfl
  refine le_trans ?_ (le_trans h ?_)
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro q hq
    have hp := (mem_band.mp hq).2.2
    have hlogq := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < q)
    have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    rw [kernel,log_div hx.ne' hq0.ne']
    field_simp
  · rw [hdiff,kernel,show log x - log z = (u-1)*log z by rw [hlog]; ring]
    have hz0 : 0 < z := by linarith
    apply add_le_add le_rfl
    exact le_of_eq (by field_simp)

/-- Combined contribution at the left endpoint of the two panels. -/
noncomputable def boundary (w u : ℝ) := D*(w/(u-1))*(U+J*(w/(u-1)))

set_option maxHeartbeats 600000 in
/-- Only k = 1 and k = 2 occur in the upper bound on π(x/q). -/
theorem total_panel {t z x u : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    log z * (U*panel z x 1 + J*panel z x 2) ≤
      U * (U*I₁ u + J*(1/log z)*I₂ u) + boundary (1/log z) u := by
  have hmin := H.minimum.trans hz
  have hL := log_min hmin
  have ht : 0 < u-1 := by linarith
  have h₁ := panel_bound H hz hx hu hlog (by decide : 1 ≤ 3) deriv_F₁
    (diff_first (by linarith) hx hu hlog)
  have h₂ := panel_bound H hz hx hu hlog (by decide : 2 ≤ 3) deriv_F₂
    (diff_second (by linarith) hx hu hlog)
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ U_pos.le)
      (mul_le_mul_of_nonneg_left h₂ J_pos.le)) hL.le)
  unfold boundary
  exact le_of_eq (by field_simp; ring)

end Arratia.Upper4
