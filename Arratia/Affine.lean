module

public import Arratia.BonferroniBounds
public import Arratia.PackedTransfer
public import Arratia.ProductUniform
public import Arratia.Cheb953Result

@[expose] public section

/-!
# From affine bounds on the excess to the master inequality

The Euler product, prime count and logarithm estimates are all checked
independently of the rough-count upper bound. This version is used on
integer arguments, so the elementary prime count applies directly.
-/

namespace Arratia.Affine
open Arithmetic Real SmallTail Bonferroni

theorem product54 {q : ℕ} (hq : q.Prime) (h43 : 43 ≤ q) :
    (54:ℝ)/100 ≤ alpha q * log q := by
  by_cases h : q < 241
  · exact Grid.product_checked hq h43 (by omega)
  exact le_trans (by norm_num) (Product.lower_all (by omega))

theorem transfer {p m : ℕ} {L : ℝ} (hp : p.Prime) (h43 : 43 ≤ p)
    (hpm : p ≤ m) (hm : 216000 ≤ m) (hlog : log m ≤ L) :
    (54:ℝ)/100*(953/1000*m - p*L) ≤ L^2*weightedPrimeSum p m := by
  have hl : 0 < log m := log_pos (by exact_mod_cast hp.one_lt.trans_le hpm)
  have hprod : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → (54:ℝ)/100 ≤ alpha q * log q :=
    fun q hq hs _ => product54 hq (by omega)
  have hs := weightedPrimeSum_lower_from_mertens hp (by exact_mod_cast hpm : (p:ℝ) ≤ m) hprod
  rw [div_mul_eq_mul_div, div_le_iff₀ hl] at hs
  have hu := LongRange.count_upper_at_nat p
  have hc := (div_le_iff₀ hl).mp (Cheb.pi_953 hm)
  have ha := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (primeCount m))
  have hw := weightedPrimeSum_nonneg p m
  have hsm : (54:ℝ)/100*((primeCount m:ℝ)-p) ≤ weightedPrimeSum p m * L := by
    linarith only [hs,hu,mul_le_mul_of_nonneg_left hlog hw]
  linarith only [hc,ha,mul_le_mul_of_nonneg_right hsm (hl.trans_le hlog).le]

theorem sufficient {p m : ℕ} {L l : ℝ} (hp : p.Prime) (h43 : 43 ≤ p)
    (hpm : p ≤ m) (hm : 216000 ≤ m) (hlog : log m ≤ L)
    (hl : l ≤ log p) (hl0 : 0 ≤ l)
    (h : L^2*(error p m + p) ≤ (465:ℝ)/1000*l*m) :
    Master p m := by
  have hL := (log_pos (by exact_mod_cast hp.one_lt.trans_le hpm : (1:ℝ)<m)).trans_le hlog
  have hll := hl.trans ((log_le_log (by exact_mod_cast hp.pos)
    (by exact_mod_cast hpm : (p:ℝ) ≤ m)).trans hlog)
  have ht := mul_le_mul_of_nonneg_left (transfer hp h43 hpm hm hlog) hl0
  have htheta := mul_le_mul (Packed.alphaHigh h43) (Cheb.theta_below p)
    (thetaBelow_nonneg p) (by norm_num)
  have hL₂ := sq_pos_of_pos hL
  have hd := mul_le_mul_of_nonneg_left htheta hL₂.le
  have hw := mul_le_mul_of_nonneg_right hl
    (mul_nonneg hL₂.le (weightedPrimeSum_nonneg p m))
  have he := mul_le_mul_of_nonneg_left hll
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hL.le)
  have hy := mul_nonneg hl0 (Nat.cast_nonneg (α:=ℝ) m)
  have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hL₂.le
  change error p m ≤ _
  apply (mul_le_mul_iff_right₀ hL₂).mp
  norm_num [orientationConstant]
  linarith only [ht,h,hd,he,hw,hy,hx,hL₂]

theorem bound {p m a b : ℕ} {M P L l : ℝ}
    (hp : p.Prime) (h43 : 43 ≤ p) (hpm : p ≤ m) (hm : 216000 ≤ m)
    (hP : (p:ℝ) ≤ P) (hM : M ≤ m) (hlog : log m ≤ L)
    (hl : l ≤ log p) (hl0 : 0 ≤ l) (hz : Below p a b)
    (hs : L^2*((a:ℝ)/1000000) ≤ 465/1000*l)
    (hv : L^2*((a:ℝ)/1000000*M + b + P) ≤ 465/1000*l*M) : Master p m := by
  apply sufficient hp h43 hpm hm hlog hl hl0
  have e := add_le_add (hz m (Nat.cast_nonneg _)) hP
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg L),hv,
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hM)]

theorem ofFit {p m : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hu : p ≤ 2161)
    (hpm : p ≤ m) (hm : 241 ≤ m) (hmax : m ≤ 33554432) (h : Packed.Fit p m) :
    Master p m := by
  by_cases hsmall : m ≤ 2500000
  · exact Packed.fit_master hp h43 (by omega) hpm hm hsmall h
  have hlog : log m ≤ (18:ℝ) := by
    simpa using Packed.logBound (hp.pos.trans_le hpm) hmax (L:=18) (by decide +kernel)
  apply sufficient hp h43 hpm (by omega) hlog (Packed.logLow h43) (by norm_num)
  rw [Packed.Fit, if_neg (by omega : ¬ m < 20000)] at h
  unfold error
  linarith only [h,show (2500000:ℝ) ≤ m by exact_mod_cast Nat.le_of_not_ge hsmall,
    show (p:ℝ) ≤ 2161 by exact_mod_cast hu]

end Arratia.Affine
