module

public import Arratia.ProductAbel
public import Arratia.ProductTransfer

@[expose] public section

/-!
# Unconditional large-prime tail beginning at the ninth power

At p ≥ 10^8 and u ≥ 9 a more precise use of the four-panel
Rankin bound gives u² f ≤ 81/116 and f ≤ 1/116. The resulting
excess is smaller than 453/1000, which the elementary transfer pays.
-/

namespace Arratia.Product
open Arithmetic Real Selberg

theorem sharper_exp : exp ((23 : ℝ) / 40) ≤ 17772 / 10000 := by
  apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 17772/10000)).mp
  have h := LogBounds.partialSum_le_log (t := (17772:ℝ)/10000) (by norm_num) 4
  norm_num [LogBounds.partialSum, LogBounds.term, LogBounds.transform,
    Finset.sum_range_succ] at h
  linarith only [h]

theorem sharp_step {p : ℕ} (hp : 98304 ≤ p)
    {h : ℝ} (hh : 0 < h) (hh4 : 4*h ≤ 1/8)
    (hL : h * log p = 23/40) {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    (k : ℝ) * h * (primeSum p (k*h) + (497:ℝ)/8000 * log p + 23/40) ≤
      (1071:ℝ)/1000 * (((17772 : ℝ)/10000)^k - 1) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkh := mul_pos hkR hh
  have hk4R : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hkh1 := (mul_le_mul_of_nonneg_right hk4R hh.le).trans hh4
  have hbound := mul_le_mul_of_nonneg_left (sharp_primeSum hp hkh.le hkh1) hkh.le
  rw [primitive, if_neg hkh.ne'] at hbound
  have hexp : Selberg.power p (k*h) ≤ ((17772 : ℝ)/10000)^k := by
    rw [Selberg.power, mul_assoc, hL, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le sharper_exp _
  rw [mul_left_comm,mul_div_cancel₀ _ hkh.ne'] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) (by norm_num))

theorem sharp_loss {p : ℕ} (hp : 98304 ≤ p)
    {h : ℝ} (hh : 0 < h) (hh4 : 4*h ≤ 1/8)
    (hL : h * log p = 23/40) (z : ℝ) :
    log (loss p z (4*h)) ≤ -(4*h) * log z +
      1071/1000 * (4804/1000) - 23/10 * (497/8000) - 4*h*(23/40) := by
  apply (log_loss_panels p z hh.le).trans
  have h₀ := mul_le_mul_of_nonneg_left (sharp_primeSum hp
    (le_refl (0 : ℝ)) (by norm_num)) hh.le
  rw [primitive,if_pos rfl] at h₀
  have h₁ := sharp_step hp hh hh4 hL (k := 1) le_rfl (by decide)
  have h₂ := sharp_step hp hh hh4 hL (k := 2) (by decide) (by decide)
  have h₃ := sharp_step hp hh hh4 hL (k := 3) (by decide) (by decide)
  have h₄ := sharp_step hp hh hh4 hL (k := 4) (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  linarith only [hL, h₀,h₁,h₂,h₃,h₄]

theorem nine_loss {p : ℕ} (hpT : 100000000 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 9 ≤ u) (hlog : log y = u*log p) :
    log (tailLoss p y u 25) + 2*log u ≤ -(4755:ℝ)/1000 + 2*log 9 := by
  have hL := log_cutoff_lower (x:=(p:ℝ)) (by exact_mod_cast hpT)
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hs := step_large hL
  have hs4 : 4 * step (log p) ≤ 1/8 := by linarith
  have hs0 := step_pos hL0
  have hm := step_mul hL0
  have hmu := congrArg (fun x => x * u) hm
  have h₁ := mul_le_mul_of_nonneg_left log25_upper hs0.le
  have h₂ := mul_le_mul_of_nonneg_left (log_large_upper hL) hs0.le
  have h₃ := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : 1 ≤ u))
  have h₄ := LongRange.log_linear hu0 (by norm_num : (0:ℝ) < 9)
  unfold tailLoss
  apply (add_le_add_left (sharp_loss (p:=p) (by omega) hs0 hs4 hm _) _).trans
  rw [log_level hy hu0 hL0 (by norm_num) hlog]
  linarith only [hmu,hm,h₁,h₂,h₃,h₄,hs,hu,log_nine_lt]

theorem log_116 : log 116 ≤ (4755:ℝ)/1000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4755/1000) 13
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem nine_fraction {u f : ℝ} (hu : 9 ≤ u) (hf : 0 < f)
    (hl : log f + 2*log u ≤ -(4755:ℝ)/1000 + 2*log 9) :
    f < 1 ∧ u^2*f/(1-f) ≤ 81/115 := by
  have hu0 : 0 < u := by linarith
  have huf : u^2*f ≤ 81/116 := by
    apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
    rw [log_mul (by positivity) hf.ne',log_div (by norm_num) (by norm_num),
      show (81:ℝ) = 9^2 by norm_num,log_pow,log_pow]
    norm_num
    linarith only [hl,log_116]
  have hlow : 81 * f ≤ u^2 * f :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hu]) hf.le
  have hf' : f < 1 := by linarith
  refine ⟨hf',(div_le_iff₀ (sub_pos.mpr hf')).mpr ?_⟩
  linarith only [hlow,huf]

theorem nine_rough {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 9 ≤ u) (hlog : log y = u*log p) :
    (u^2 * log p / y) * ((roughCount p y:ℝ) - y * alpha p) ≤ 451/1000 := by
  have hL := log_cutoff_lower (x:=(p:ℝ)) (by exact_mod_cast hpT)
  have hpos := tailLoss_pos hp y u 25
  obtain ⟨hf,hfrac⟩ := nine_fraction hu hpos (nine_loss hpT hy hu hlog)
  exact (selberg_excess_bound hy (by linarith) (by linarith) hpos.le hf
    (upper_all (q:=p) (by omega)) hfrac
    (roughCount_tail_bound hy hu (by linarith) (by norm_num) le_rfl hlog hf)).trans (by norm_num)

theorem nine {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu : 9 ≤ u) (hlog : log m = u * log p) : Master p m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  exact master_of_scaled_bounds (by positivity) (by norm_num)
    (nine_rough hp hpT hm0 hu hlog) (transfer hp hpT hm (by linarith) hlog)

theorem ninth_power {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p)
    {y : ℝ} (hy : (p:ℝ)^9 ≤ y) : Master p y := by
  have hy0 := (pow_pos (by exact_mod_cast hp.pos : (0:ℝ) < p) 9).trans_le hy
  have h9 : p^9 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0.le).mpr (by exact_mod_cast hy)
  have hm := (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 9)).trans h9
  have hm0 : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hu : 9 ≤ log ⌊y⌋₊ / log p := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 9).mp
      (by exact_mod_cast h9)
  exact master_of_natFloor hy0.le (nine hp hpT hm hu
    (div_mul_cancel₀ _ (log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).ne').symm)

end Arratia.Product
