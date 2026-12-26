module

public import Arratia.ProductExtended
public import Arratia.ProductLow
public import Arratia.ChebUpper
public import Arratia.QuarterMillion

@[expose] public section

/-!
# Unconditional Mertens bounds and the entire low-ratio region

The stronger Chebyshev bound together with a later starting point for the
moment comparison makes the low-ratio argument unconditional.
-/

namespace Arratia.Product
open Arithmetic Real

theorem log_large {x : ℝ} (hx : 98304 ≤ x) : log x ≤ x / 7000 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/2^16)
  rw [log_div (by linarith) (by positivity),log_pow] at h
  norm_num at h
  linarith only [h, hx, LogBounds.log_two_bounds.2]

theorem moment_large {n : ℕ} (hn : 98304 ≤ n) : moment n + (213:ℝ)/1000 ≤ log n := by
  have hn0 : 0 < n := by omega
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have hx : (98304:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (add_le_add_left (moment_mono_step n) _) ?_
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn0 : (0:ℝ) < n)
  rw [mul_add]
  change (n:ℝ) * (∑ q ∈ primesUpTo n, log q/(q-1:ℝ)) + _ ≤ _
  rw [Finset.mul_sum]
  have hs := Finset.sum_le_sum (s:=primesUpTo n)
    (fun q hq => compensated (mem_primesUpTo.mp hq).1 (mem_primesUpTo.mp hq).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,contributions] at hs
  have ht' := mul_le_mul_of_nonneg_left
    (sub_le_self (tail 256) (tail_nonneg hn0) |>.trans tail_first) hn'
  linarith only [hs,log_factorial n hn0,envelope_sum (by norm_num) Cheb.theta_upper hn0,
    error_sum n n (by omega),ht',log_large hx,hx,
    mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2 hn']

theorem extended_seed :
    (1087:ℝ)/2000 ≤ alpha 98304 * (moment 98304 + 213/1000) ∧
    alpha 98304 * (moment 98304 + 1) ≤ 583/1000 := by
  obtain ⟨ha,hb,hl,hu⟩ := (extended_rows initial_valid).1
  norm_num [Grid.D,scale] at ha hb hl hu
  have ha' : (4882821:ℝ)/100000000 ≤ alpha 98304 := by linarith only [ha]
  have hb' : alpha 98304 ≤ (4882823:ℝ)/100000000 := by linarith only [hb]
  have hl' : (109212:ℝ)/10000 ≤ moment 98304 := by linarith only [hl]
  have hu' : moment 98304 ≤ (109283:ℝ)/10000 := by linarith only [hu]
  constructor
  · exact le_trans (by norm_num)
      (mul_le_mul ha' (add_le_add_left hl' (213/1000)) (by norm_num) (alpha_nonneg _))
  · exact (mul_le_mul hb' (add_le_add_left hu' 1) (by linarith only [hl'])
      (by norm_num)).trans (by norm_num)

theorem lower_all {q : ℕ} (hq : 241 ≤ q) :
    (1087:ℝ)/2000 ≤ alpha q * log q := by
  by_cases hs : q ≤ 98303
  · exact le_trans (by norm_num) (lower_98303 hq hs)
  exact extended_seed.1.trans (product_lower (by omega : 98304 ≤ q) (fun _ hn => moment_large hn))

theorem upper_all {q : ℕ} (hq : 98304 ≤ q) :
    alpha q * log q ≤ (583:ℝ)/1000 :=
  (product_upper (c:=1) hq (fun n hn => moment_lower n (by omega))).trans extended_seed.2

theorem sharp_edge {A L Q : ℝ} (hL : 0 ≤ L) (hQ : 0 < Q) (hle : L ≤ Q)
    (hA : (1087:ℝ)/2000 ≤ A * Q) :
    L * (1 - L / orientationConstant * A) ≤ 506/1000 * Q := by
  apply le_of_mul_le_mul_right _ hQ
  norm_num [orientationConstant]
  linarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg L),
    sq_nonneg (Q-L), mul_nonneg hL (sub_nonneg.mpr hle),sq_nonneg L]

theorem sharp_load {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y : ℝ} (hpy : (p:ℝ) ≤ y) :
    log p * explicitLoad p y ≤
      494/1000 * log p + (506:ℝ)/1000 * theta y +
      (log p * alpha p / orientationConstant - 506/1000) * thetaBelow p := by
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hsum : (∑ q ∈ largerPrimes p y,
      log p * (1 - log p / orientationConstant * alpha q)) ≤
      ∑ q ∈ largerPrimes p y, 506/1000 * log q := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqmem,hpq⟩ := Finset.mem_filter.mp hq
    have hq' := (mem_primesUpTo.mp hqmem).2
    have hle := log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq.le : (p:ℝ) ≤ q)
    exact sharp_edge hL.le (log_pos (by exact_mod_cast hq'.one_lt)) hle
      (lower_all (hp241.trans hpq.le))
  rw [← Finset.mul_sum,← Finset.mul_sum] at hsum
  rw [explicitLoad_sum hp hpy]
  norm_num [orientationConstant] at hsum ⊢
  linarith only [hsum,theta_split hp hpy]

theorem low_large {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y : ℝ} (hpy : (p:ℝ) ≤ y) (hy : y ≤ (p:ℝ)^2) (hy0 : 98304 ≤ y) :
    Master p y := by
  apply (master_iff_load_le_capacity hp.one_le hpy).mpr
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hlog := (log_le_log (by exact_mod_cast hp.pos) hpy).trans (log_large hy0)
  have hy' := (Nat.cast_nonneg _).trans hpy
  have hload := sharp_load hp hp241 hpy
  have hθy := Cheb.theta_upper y hy'
  have hc := composite_cost hp241 hpy hy
  have hprod := mul_le_mul_of_nonneg_left (lower_all hp241) hy'
  apply le_of_mul_le_mul_left _ hL
  unfold capacity
  by_cases hs : log p * alpha p / orientationConstant - 506/1000 ≤ 0
  · have hn := mul_nonpos_of_nonpos_of_nonneg hs (thetaBelow_nonneg p)
    linarith only [hload,hθy,hc,hn,hprod,hlog,hy']
  have hθp := (Cheb.theta_below p).trans
    (mul_le_mul_of_nonneg_left hpy (by norm_num))
  have hd := mul_le_mul_of_nonneg_left hθp (le_of_not_ge hs)
  norm_num [orientationConstant] at hd hload
  linarith only [hload,hθy,hc,hd,hprod,hlog,hy']

/-- The full lower region, including equality at p² and all real arguments. -/
theorem low_unconditional {p : ℕ} (hp : p.Prime) {y : ℝ} (hpy : (p:ℝ) ≤ y)
    (hy : y ≤ (p:ℝ)^2) : Master p y := by
  by_cases hp43 : p < 43
  · exact ThetaSmall.master_lt_forty_three hp hp43 hpy
  by_cases hlarge : 216000 < y
  · have hp241 : 241 ≤ p := by
      by_contra! h
      have hlt : (p:ℝ) < 241 := by exact_mod_cast h
      nlinarith only [hy,hlarge,hlt,Nat.cast_nonneg (α:=ℝ) p]
    exact low_large hp hp241 hpy hy (by linarith)
  have hy0 := (Nat.cast_nonneg _).trans hpy
  apply master_of_natFloor hy0
  have hpm := (Nat.le_floor_iff hy0).mpr hpy
  by_cases hb : p * ⌊y⌋₊ ≤ 250000
  · exact masterThrough_250000 p _ hp hpm hb
  exact Grid.low Grid.grid_estimates hp (by omega) hpm (by omega)
    (by exact_mod_cast (Nat.floor_le hy0).trans (le_of_not_gt hlarge))
    (by exact_mod_cast (Nat.floor_le hy0).trans hy)

end Arratia.Product
