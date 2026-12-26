module

public import Arratia.BuchstabKernels

@[expose] public section

/-!
# Exact kernel differences and three finite prime sums
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def I₁ (u : ℝ) := log (u-1)/u
noncomputable def I₂ (u : ℝ) := (log (u-1)+1-1/(u-1))/u^2
noncomputable def j₃ (u : ℝ) := log (u-1)+4-u/(u-1)-u^2/(2*(u-1)^2)
noncomputable def I₃ (u : ℝ) := j₃ u / u^3

theorem diff₁ {z x u : ℝ} (hz : 100000000 ≤ z) (hx : 0 < x)
    (hu : 2 ≤ u) (hlog : log x = u*log z) :
    F₁ (log x) (√x) - F₁ (log x) z = I₁ u/(log z)^1 := by
  have ht : 0 < u-1 := by linarith
  have hL := log_cutoff_pos hz
  unfold F₁ I₁
  rw [log_sqrt hx.le,hlog,show u*log z - u*log z/2 = u*log z/2 by ring,
    sub_self,zero_div,show u*log z-log z = (u-1)*log z by ring,
    log_mul ht.ne' hL.ne']
  ring

theorem diff₂ {z x u : ℝ} (hz : 100000000 ≤ z) (hx : 0 < x)
    (hu : 2 ≤ u) (hlog : log x = u*log z) :
    F₂ (log x) (√x) - F₂ (log x) z = I₂ u/(log z)^2 := by
  have ht : 0 < u-1 := by linarith
  have hu0 : 0 < u := by linarith
  have hL := log_cutoff_pos hz
  unfold F₂
  rw [← sub_div,add_sub_add_comm,diff₁ hz hx hu hlog,log_sqrt hx.le,hlog,
    show u*log z - u*log z/2 = u*log z/2 by ring,
    show u*log z-log z = (u-1)*log z by ring]
  unfold I₁ I₂
  field_simp
  ring

theorem diff₃ {z x u : ℝ} (hz : 100000000 ≤ z) (hx : 0 < x)
    (hu : 2 ≤ u) (hlog : log x = u*log z) :
    F₃ (log x) (√x) - F₃ (log x) z = I₃ u/(log z)^3 := by
  have ht : 0 < u-1 := by linarith
  have hu0 : 0 < u := by linarith
  have hL := log_cutoff_pos hz
  unfold F₃
  rw [← sub_div,add_sub_add_comm,diff₂ hz hx hu hlog,log_sqrt hx.le,hlog,
    show u*log z - u*log z/2 = u*log z/2 by ring,
    show u*log z-log z = (u-1)*log z by ring]
  unfold I₂ I₃ j₃
  field_simp
  ring

noncomputable def panel (z x : ℝ) (k : ℕ) :=
  ∑ q ∈ band ⌈z⌉₊ (topIndex x), 1/((q:ℝ)*log (x/q)^k)

theorem panel_bound (H : SharpTheta) {z x u : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hu : 2 ≤ u) (hlog : log x = u*log z) {k : ℕ} (hk : k ≤ 3)
    {F : ℝ → ℝ} {I : ℝ}
    (hder : ∀ {t : ℝ}, 0 < t → 0 < log t → 0 < log x-log t →
      HasDerivAt F (kernel k (log x) t) t)
    (hdiff : F (√x) - F z = I/(log z)^k) :
    panel z x k ≤ B*(I/(log z)^k) + initialError z / (log z*((u-1)*log z)^k) := by
  have hL := Selberg.log_cutoff_lower hz
  have hl : 2*log z ≤ log x := hlog ▸ mul_le_mul_of_nonneg_right hu (by linarith)
  have hzx : z ≤ √x := (log_le_log_iff (by linarith : 0 < z)
    (sqrt_pos.mpr hx)).mp (by rw [log_sqrt hx.le]; linarith)
  have hh : 3 ≤ log x - log (√x) := by rw [log_sqrt hx.le]; linarith
  have hw := kernel_good (by linarith : 1 < z) hh hk hder
  have hak : ⌈z⌉₊ ≤ topIndex x := (Nat.ceil_le_ceil hzx).trans (Nat.ceil_le_floor_add_one _)
  have h := abel_bound H hz hzx hw hak le_rfl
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

end Arratia.Buchstab
