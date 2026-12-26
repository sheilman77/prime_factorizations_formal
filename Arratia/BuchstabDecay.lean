module

public import Arratia.BuchstabDecayError
public import Arratia.Affine

@[expose] public section

/-!
# Double propagation of a one-sided discrepancy estimate

Set E(p,x) = Phi(p,x) - x alpha(p). One application of the identity
reverses the useful direction of a bound on E. A second application
restores that direction and gives a contraction for x at or above p^4.
-/
namespace Arratia.Buchstab.Decay
open Arithmetic Real SmallTail

theorem lower {q : ℕ} {y : ℝ} (hq : 59 ≤ q) (hy : 0 < y)
    (hL : 18 ≤ log y) (hu : 3*log q ≤ log y)
    (h : ∀ r ∈ band 59 q, error r (y/r) ≤ 7 * size r (y/r)) :
    -(8192 + 7*(C/3*(3/2)^3) * size q y) ≤ error q y := by
  have hs := size_sum hq hy hL (by linarith) (by norm_num : (0:ℝ) < 3/2) (by linarith)
  have hh := Finset.sum_le_sum h
  rw [← Finset.mul_sum] at hh
  rw [centered hq]
  linarith only [hh,hs,(abs_le.mp (error59 hy.le)).1]

theorem double_step {p : ℕ} {x : ℝ} (hp : 59 ≤ p) (hx : 0 < x)
    (hL : 4*log 512 ≤ log x) (hu : 4*log p ≤ log x)
    (h : ∀ r : ℕ, r.Prime → 59 ≤ r → r < p →
      ∀ y : ℝ, 0 < y → 2*log r ≤ log y → error r y ≤ 7 * size r y) :
    error p x ≤ 7 * size p x := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL' : 24 ≤ log x := by linarith only [hL,log512.1]
  have hi : ∀ q ∈ band 59 p, -error q (x/q) ≤
      8192 + 7*(C/3*(3/2)^3) * size q (x/q) := by
    intro q hq
    obtain ⟨hq,hqp,hpr⟩ := mem_band.mp hq
    have hq0 : (0:ℝ) < q := by exact_mod_cast hpr.pos
    have hl := log_le_log hq0 (show (q:ℝ) ≤ p by exact_mod_cast hqp.le)
    have hy := div_pos hx hq0
    have hlog := log_div hx.ne' hq0.ne'
    have huv : 3*log q ≤ log (x/q) := by linarith
    apply neg_le.mp
    apply lower hq hy (by linarith) huv
    intro r hr
    obtain ⟨hr,hrq,hrp⟩ := mem_band.mp hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast hrp.pos
    apply h r hrp hr (hrq.trans hqp) _ (div_pos hy hr0)
    rw [log_div hy.ne' hr0.ne']
    linarith only [huv,log_le_log hr0 (show (r:ℝ) ≤ q by exact_mod_cast hrq.le)]
  have hh := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_neg_distrib] at hh
  have hs := size_sum hp hx (by linarith) (by linarith)
    (by norm_num : (0:ℝ) < 4/3) (by linarith)
  rw [centered hp]
  unfold C at hs hh
  linarith only [hh,hs,(abs_le.mp (error59 hx.le)).2,band_card p,
    floor_budget hp hx hL hu,size_nonneg (show 1 ≤ p by omega) hx.le]

/-- The remaining test is on natural arguments. Its asymptotic part ends
at the fourth power. The extra tests below 512^4 form a finite set. -/
def Initial : Prop :=
  ∀ p m : ℕ, p.Prime → 59 ≤ p → p^2 ≤ m → (m < p^4 ∨ m < 512^4) →
    error p m ≤ 7 * size p m

theorem size_mono {p : ℕ} {x y : ℝ} (hp : 59 ≤ p) (hx : 0 < x) (hxy : x ≤ y)
    (hl : 4 ≤ log x) : size p x ≤ size p y := by
  have hp' : (59:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 := (by norm_num : (0:ℝ) < 4).trans_le (log59.trans (log_le_log (by norm_num) hp'))
  have hy := hx.trans_le hxy
  have hu := log_le_log hx hxy
  have hx' : 0 < log x := by linarith
  have hy' := hx'.trans_le hu
  have ha := (mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (log_le_log hx' hu))).trans (ratio_log hx' hu)
  unfold size
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul hx.ne' (by positivity),log_mul hy.ne' (by positivity),
      log_pow,log_pow,log_pow]
  norm_num
  linarith only [ha]

theorem init_real (H : Initial) {p : ℕ} {x : ℝ} (hp : p.Prime) (hp' : 59 ≤ p)
    (hx : 0 < x) (hu : 2*log p ≤ log x)
    (h : log x < 4*log p ∨ log x < 4*log 512) : error p x ≤ 7 * size p x := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hsq : (p:ℝ)^2 ≤ x := by
    rw [← log_le_log_iff (by positivity) hx,log_pow]
    exact_mod_cast hu
  have hm : p^2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx.le).mpr (by exact_mod_cast hsq)
  have hm0 : (0:ℝ) < ⌊x⌋₊ := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hlog := log_le_log hm0 (Nat.floor_le hx.le)
  have hf : ⌊x⌋₊ < p^4 ∨ ⌊x⌋₊ < 512^4 := by
    rcases h with h|h
    · left
      have hh : (⌊x⌋₊:ℝ) < (p:ℝ)^4 := by
        rw [← log_lt_log_iff hm0 (by positivity),log_pow]
        exact_mod_cast hlog.trans_lt h
      exact_mod_cast hh
    · right
      have hh : (⌊x⌋₊:ℝ) < (512:ℝ)^4 := by
        rw [← log_lt_log_iff hm0 (by positivity),log_pow]
        exact_mod_cast hlog.trans_lt h
      exact_mod_cast hh
  have hmp := (le_self_pow₀ hp.one_le (by decide : 2 ≠ 0)).trans hm
  have hl := log59.trans (log_le_log (by norm_num)
    (show (59:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hp'.trans hmp))
  have he : error p x ≤ error p ⌊x⌋₊ := by
    simp only [error,roughCount,Nat.floor_natCast]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.floor_le hx.le) (alpha_nonneg _)) _
  exact he.trans ((H p _ hp hp' hm hf).trans
    (mul_le_mul_of_nonneg_left (size_mono hp' hm0 (Nat.floor_le hx.le) hl) (by norm_num)))

theorem propagate (H : Initial) (p : ℕ) (hp : p.Prime) (hp' : 59 ≤ p)
    (x : ℝ) (hx : 0 < x) (hu : 2*log p ≤ log x) : error p x ≤ 7 * size p x := by
  induction p using Nat.strongRecOn generalizing x with
  | ind p ih =>
    by_cases hc : log x < 4*log p ∨ log x < 4*log 512
    · exact init_real H hp hp' hx hu hc
    push_neg at hc
    apply double_step hp' hx hc.2 hc.1
    intro r hr hr' hrp y hy hu'
    exact ih r hrp hr hr' y hy hu'

theorem master (H : Initial) {p m : ℕ} (hp : p.Prime) (hp' : 59 ≤ p)
    (hm : p^4 ≤ m) (hlarge : 512^4 ≤ m) : Master p m := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hm0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 4).trans_le hm
  have hL := log_le_log (by norm_num : (0:ℝ) < 512^4)
    (show (512:ℝ)^4 ≤ m by exact_mod_cast hlarge)
  have hu := log_le_log (pow_pos hp0 4)
    (show (p:ℝ)^4 ≤ m by exact_mod_cast hm)
  rw [log_pow] at hL hu
  norm_num at hL hu
  have hl := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  have hy : 0 < log m := by linarith
  have hd := propagate H p hp hp' m hm0 (by linarith)
  have hs := floor_budget hp' hm0 hL hu
  have he : error p m + p ≤ (37:ℝ)/5 * size p m := by
    linarith only [hd,hs,Nat.cast_nonneg (α:=ℝ) p]
  have hpm := (le_self_pow₀ hp.one_le (by decide : 4 ≠ 0)).trans hm
  apply Affine.sufficient hp (by omega) hpm (by omega) le_rfl le_rfl hl.le
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  unfold size
  have hz := pow_le_pow_left₀ (by positivity : 0 ≤ 4*log p) hu 2
  field_simp
  linarith only [hz,sq_nonneg (log p)]

theorem fourth_power (H : Initial) {p m : ℕ} (hp : p.Prime) (hp' : 601 ≤ p)
    (hm : p^4 ≤ m) : Master p m :=
  master H hp (by omega) hm
    ((Nat.pow_le_pow_left (by omega : 512 ≤ p) 4).trans hm)

end Arratia.Buchstab.Decay
