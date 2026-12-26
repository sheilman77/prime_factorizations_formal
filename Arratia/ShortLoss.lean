module

public import Arratia.Medium
public import Arratia.ProductExplicit
public import Arratia.Cheb1045Result

@[expose] public section

/-!
# An unconditional Selberg tail at powers eleven and ten

The same numerical loss estimate works with two choices of the lowest
allowed log p and exponent. The error from the small prime endpoint is
paid by the spare part of the elementary transfer inequality.
-/

namespace Arratia.ShortTail
open Arithmetic Real Selberg

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem alpha601 {p : ℕ} (hp : 601 ≤ p) : alpha p ≤ (9:ℝ)/100 := by
  apply (ThetaSeven.alpha_antitone hp).trans
  have row : Product.Span 2 601 1000000000000 1000000000000 0 0
      87366110792 87366110880 5857694103 5863484161 :=
    Product.run_sound 599 2 1000000000000 1000000000000 0 0 (by decide) (by decide)
      (by decide +kernel)
  have ha := (row Product.initial_valid).1.2.1
  norm_num [Grid.D] at ha
  linarith only [ha]

theorem alpha2048 {p : ℕ} (hp : 2048 ≤ p) : alpha p ≤ (7346:ℝ)/100000 := by
  apply (ThetaSeven.alpha_antitone hp).trans
  have ha := (Product.row1024 (Product.row2 Product.initial_valid).1).1.2.1
  norm_num [Grid.D] at ha
  linarith only [ha]

theorem product72 {p : ℕ} (hp : 601 ≤ p) : alpha p * log p ≤ (72:ℝ)/100 := by
  have hp0 : 0 < p := by omega
  have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega))
  by_cases h : p ≤ 2048
  · have hu : log p ≤ (8:ℝ) := by
      simpa using Packed.logBound hp0 h (L:=8) (by decide +kernel)
    exact (mul_le_mul (alpha601 hp) hu hl (by norm_num)).trans (by norm_num)
  by_cases ht : p ≤ 16384
  · have hu : log p ≤ (98:ℝ)/10 := by
      have ht' := log_le_log (by exact_mod_cast hp0)
        (by exact_mod_cast ht : (p:ℝ) ≤ 16384)
      rw [show (16384:ℝ) = 2^14 by norm_num,log_pow] at ht'
      norm_num at ht'
      linarith only [ht',LogBounds.log_two_bounds.2]
    exact (mul_le_mul (alpha2048 (by omega)) hu hl (by norm_num)).trans (by norm_num)
  exact (Product.upper (q:=p) (by omega)).trans (by norm_num)

theorem lowerLog {p k a : ℕ} (hp : k ≤ p) (hk : 0 < k)
    (ha : a * Grid.scale ≤ 100 * 693147 * (k^64).log2) :
    (a:ℝ)/100 ≤ log p := by
  have ht := (Grid.log64 hk).1
  have hh : (a:ℝ) * Grid.scale ≤ 100 * 693147 * (k^64).log2 := by exact_mod_cast ha
  norm_num only [Grid.scale,Nat.cast_ofNat] at ht hh
  exact le_trans (by linarith only [ht,hh] : (a:ℝ)/100 ≤ log k)
    (log_le_log (by exact_mod_cast hk) (by exact_mod_cast hp))

theorem log601 {p : ℕ} (hp : 601 ≤ p) : (635:ℝ)/100 ≤ log p := by
  simpa using lowerLog hp (by decide) (a:=635) (by decide +kernel)

theorem log98304 {p : ℕ} (hp : 98304 ≤ p) : (1140:ℝ)/100 ≤ log p := by
  simpa using lowerLog hp (by decide) (a:=1140) (by decide +kernel)

def Region (L u : ℝ) : Prop :=
  ((635:ℝ)/100 ≤ L ∧ 11 ≤ u) ∨ ((1140:ℝ)/100 ≤ L ∧ 10 ≤ u)

theorem comparison {L u : ℝ} (hr : Region L u) :
    (-(23:ℝ)/20*u + 23/20 * ((log 25 + 2*log u + log L) / L) +
      1045/1000 * ((23/10)/L + 483/100)) + 2*log u ≤ -56/100 := by
  rcases hr with ⟨hL,hu⟩ | ⟨hL,hu⟩
  · have hL0 : 0 < L := by linarith
    have hu0 : 0 < u := by linarith
    have h1 := LongRange.log_linear hu0 (by norm_num : (0:ℝ) < 11)
    have h2 := LongRange.log_linear hL0 (by norm_num : (0:ℝ) < 635/100)
    have hl : log (635/100) ≤ (185/100:ℝ) := by
      have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 185/100) 13
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hu' : log 11 ≤ (240/100:ℝ) := by
      have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 240/100) 13
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hd : (log 25 + 2*log u + log L)/L ≤ (990/100 + 2*(u-11)/11)/(635/100) := by
      apply (div_le_iff₀ hL0).mpr
      nlinarith only [h1,h2,log25_upper,hl,hu',hL,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL)]
    have hx : (23/10)/L ≤ (23:ℝ)/10/(635/100) := by rw [div_le_iff₀ hL0]; linarith
    linarith only [hu,hd,hx,h1,hu']
  · have hL0 : 0 < L := by linarith
    have hu0 : 0 < u := by linarith
    have h1 := LongRange.log_linear hu0 (by norm_num : (0:ℝ) < 10)
    have h2 := LongRange.log_linear hL0 (by norm_num : (0:ℝ) < 1140/100)
    have hl : log (1140/100) ≤ (244/100:ℝ) := by
      have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 244/100) 13
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hu' : log 10 ≤ (231/100:ℝ) := by
      have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 231/100) 13
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hd : (log 25 + 2*log u + log L)/L ≤ (1031/100 + 2*(u-10)/10)/(1140/100) := by
      apply (div_le_iff₀ hL0).mpr
      nlinarith only [h1,h2,log25_upper,hl,hu',hL,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL)]
    have hx : (23/10)/L ≤ (23:ℝ)/10/(1140/100) := by rw [div_le_iff₀ hL0]; linarith
    linarith only [hu,hd,hx,h1,hu']

theorem bound_loss {p : ℕ} (hp : p.Prime) {y u : ℝ} (hy : 0 < y)
    (hr : Region (log p) u) (hlog : log y = u * log p) :
    log (tailLoss p y u 25) + 2*log u ≤ -56/100 := by
  have hL : 5 ≤ log p := by rcases hr with h | h <;> linarith [h.1]
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by rcases hr with h | h <;> linarith [h.2]
  have hs4 : 4 * step (log p) ≤ 1 := by linarith [step_small hL]
  unfold tailLoss
  apply (add_le_add_left (log_loss_weighted (by norm_num : (0:ℝ) ≤ 1045/1000)
    Cheb.theta_1045 hp.one_le (step_pos hL0) hs4 (step_mul hL0) _) _).trans
  rw [log_level hy hu0 hL0 (by norm_num) hlog]
  apply le_trans _ (comparison hr)
  apply le_of_eq
  unfold step
  field_simp
  ring

theorem fraction {u f : ℝ} (hu : 10 ≤ u) (hf : 0 < f)
    (hlog : log f + 2 * log u ≤ -56/100) :
    f < 1 ∧ u^2*f/(1-f) ≤ 58/100 := by
  have hu0 : 0 < u := by linarith
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 56/100) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hneg : exp (-(56:ℝ)/100) ≤ 572/1000 := by
    rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  have hpow : log (u^2*f) ≤ -(56:ℝ)/100 := by
    rw [log_mul (by positivity) hf.ne', log_pow]
    norm_num
    linarith
  have huf := ((Real.log_le_iff_le_exp (by positivity)).mp hpow).trans hneg
  have hlow : 100 * f ≤ u^2 * f :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hu]) hf.le
  have hf' : f < 1 := by linarith
  refine ⟨hf',(div_le_iff₀ (sub_pos.mpr hf')).mpr ?_⟩
  linarith only [hlow,huf]

theorem rough {p : ℕ} (hp : p.Prime) (h601 : 601 ≤ p) {y u : ℝ} (hy : 0 < y)
    (hr : Region (log p) u) (hlog : log y = u * log p) :
    (u^2 * log p / y) * ((roughCount p y:ℝ) - y * alpha p) ≤ 458/1000 := by
  have hu : 10 ≤ u := by rcases hr with h | h <;> linarith [h.2]
  have hL := log601 h601
  have hpos := tailLoss_pos hp y u 25
  obtain ⟨hf,hfrac⟩ := fraction hu hpos (bound_loss hp hy hr hlog)
  exact (selberg_excess_bound hy (by linarith) (by linarith) hpos.le hf
    (product72 h601) hfrac
    (roughCount_tail_bound hy (by linarith) (by linarith) (by norm_num) le_rfl hlog hf)).trans
    (by norm_num)

end Arratia.ShortTail
