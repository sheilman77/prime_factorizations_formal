module

public import Arratia.ProductExplicit

@[expose] public section

/-!
# The complete low-ratio range from a single Chebyshev upper bound

We use a slightly weaker product estimate in the edge inequality and
separate the two signs of the incoming correction. The exact composite
count is needed only at the right endpoint.
-/

namespace Arratia.Product
open Arithmetic Real

theorem lower_105
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ (21:ℝ)/20*x)
    {q : ℕ} (hq : 241 ≤ q) : (269:ℝ)/500 ≤ alpha q * log q :=
  lower_from_theta (c := (186:ℝ)/1000) (by norm_num) ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq

theorem edge {A L Q : ℝ} (hL : 0 ≤ L) (hQ : 0 < Q) (hle : L ≤ Q)
    (hA : (269:ℝ)/500 ≤ A * Q) :
    L * (1 - L / orientationConstant * A) ≤ 511/1000 * Q := by
  apply le_of_mul_le_mul_right _ hQ
  norm_num [orientationConstant]
  linarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg L),
    sq_nonneg (Q-L), mul_nonneg hL (sub_nonneg.mpr hle),sq_nonneg L]

theorem load_bound {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y : ℝ} (hpy : (p:ℝ) ≤ y)
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ (21:ℝ)/20*x) :
    log p * explicitLoad p y ≤
      489/1000 * log p + (511:ℝ)/1000 * theta y +
      (log p * alpha p / orientationConstant - 511/1000) * thetaBelow p := by
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hsum : (∑ q ∈ largerPrimes p y,
      log p * (1 - log p / orientationConstant * alpha q)) ≤
      ∑ q ∈ largerPrimes p y, 511/1000 * log q := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqmem,hpq⟩ := Finset.mem_filter.mp hq
    have hq' := (mem_primesUpTo.mp hqmem).2
    have hle := log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq.le : (p:ℝ) ≤ q)
    exact edge hL.le (log_pos (by exact_mod_cast hq'.one_lt)) hle
      (lower_105 ht (hp241.trans hpq.le))
  rw [← Finset.mul_sum,← Finset.mul_sum] at hsum
  rw [explicitLoad_sum hp hpy]
  norm_num [orientationConstant] at hsum ⊢
  linarith only [hsum,theta_split hp hpy]

theorem composite_cost {p : ℕ} (hp : 241 ≤ p) {y : ℝ} (hpy : (p:ℝ) ≤ y)
    (hy : y ≤ (p:ℝ)^2) :
    (compositeCount p y : ℝ) * log p ≤ y/5000 := by
  have hp' : (241:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hy0 := hp0.trans hpy
  by_cases hc : compositeCount p y = 0
  · rw [hc,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨m,hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨hmrough, hm1, hmprime⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmrange, hr⟩ := Finset.mem_filter.mp hmrough
  obtain ⟨hmpos, hmfloor⟩ := Finset.mem_Icc.mp hmrange
  have hmy := (Nat.le_floor_iff hy0).mp hmfloor
  have heq := composite_rough_eq_square hr hmpos hm1 hmprime (by exact_mod_cast hmy.trans hy)
  have hx : (p:ℝ)^2 ≤ y := by simpa [heq] using hmy
  have hcount : (compositeCount p y:ℝ) ≤ 1 := by exact_mod_cast compositeCount_le_one hy
  have hlog := log_nonneg (by linarith : (1:ℝ) ≤ p)
  linarith only [forty_mul_log_lt hp',mul_le_mul_of_nonneg_right hcount hlog,
    mul_le_mul_of_nonneg_right hp' hp0, hx, hp0]

theorem baseline_gap {p : ℕ} (hp : 241 ≤ p)
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ (21:ℝ)/20*x) {y : ℝ} (hpy : (p:ℝ) ≤ y) :
    489/1000 * log p + (511:ℝ)/1000 * (21/20*y) + y/5000 ≤
      y * (alpha p * log p) := by
  have hy0 := (Nat.cast_nonneg _).trans hpy
  by_cases hs : p ≤ 16383
  · have hprod := mul_le_mul_of_nonneg_left (lower_16383 hp hs) hy0
    have hlog := forty_mul_log_lt (by exact_mod_cast hp : (241:ℝ) ≤ p)
    linarith only [hprod,hlog,hpy,hy0]
  have hprod := mul_le_mul_of_nonneg_left (lower_105 ht hp) hy0
  have hlog := large_log (by omega : 16384 ≤ p)
  linarith only [hprod,hlog,hpy,hy0]

/-- The lower product and sharp theta hypotheses of the original low-ratio
argument are replaced by the single coefficient 1.05. -/
theorem low {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y : ℝ} (hpy : (p:ℝ) ≤ y) (hy : y ≤ (p:ℝ)^2)
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ (21:ℝ)/20*x) : Master p y := by
  apply (master_iff_load_le_capacity hp.one_le hpy).mpr
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hp' : (241:ℝ) ≤ p := by exact_mod_cast hp241
  have hy0 := (Nat.cast_nonneg _).trans hpy
  have hload := load_bound hp hp241 hpy ht
  have hθy := ht y hy0
  have hc := composite_cost hp241 hpy hy
  apply le_of_mul_le_mul_left _ hL
  unfold capacity
  by_cases hs : log p * alpha p / orientationConstant - 511/1000 ≤ 0
  · have hn := mul_nonpos_of_nonpos_of_nonneg hs (thetaBelow_nonneg p)
    linarith only [hload,hθy,hc,hn,baseline_gap hp241 ht hpy]
  have hθp : thetaBelow p ≤ (21:ℝ)/20*y := by
    have heq := theta_split hp (le_refl (p:ℝ))
    rw [largerPrimes_self,Finset.sum_empty] at heq
    linarith only [ht p (Nat.cast_nonneg _),heq,hL,hpy]
  have hd := mul_le_mul_of_nonneg_left hθp (le_of_not_ge hs)
  have hprod := mul_le_mul_of_nonneg_left (lower_105 ht hp241) hy0
  norm_num [orientationConstant] at hd hload
  linarith only [hload,hθy,hc,hd,hprod,forty_mul_log_lt hp',hpy,hy0]

end Arratia.Product
