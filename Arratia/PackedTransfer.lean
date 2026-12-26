module

public import Arratia.PackedSound
public import Arratia.BinomialTransfer
public import Arratia.GridResults
public import Arratia.ThetaWitness

@[expose] public section

/-!
# The affine budgets used by the packed checker

A coarse estimate on the transfer suffices once y exceeds p squared.
The two slopes cover y below 20000 and y through 2500000 respectively.
-/

namespace Arratia.Packed
open Arithmetic Real

theorem logBound {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {L : ℕ} (ht : 693148*((n^64).log2+1) ≤ Grid.scale * L) :
    log m ≤ L := by
  have hs := (Grid.log64 (hm.trans_le hmn)).2
  have hh : (693148:ℝ)*((n^64).log2+1) ≤ Grid.scale * (L:ℝ) := by exact_mod_cast ht
  exact (log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn : (m:ℝ) ≤ n)).trans
    ((mul_le_mul_iff_right₀ (by norm_num [Grid.scale] : (0:ℝ) < Grid.scale)).mp (hs.trans hh))

theorem logLow {p : ℕ} (hp : 43 ≤ p) : (37:ℝ)/10 ≤ log p := by
  have hh := (Grid.log64 (q:=43) (by decide)).1
  have hv : 37 * Grid.scale ≤ 10 * 693147 * (43^64).log2 := by decide +kernel
  have hv' : (37:ℝ) * Grid.scale ≤ 10 * 693147 * (43^64).log2 := by exact_mod_cast hv
  norm_num only [Grid.scale,Nat.cast_ofNat] at hv' hh
  exact le_trans (by linarith only [hh,hv'] : (37:ℝ)/10 ≤ log 43)
    (log_le_log (by norm_num) (by exact_mod_cast hp))

theorem alphaHigh {p : ℕ} (hp : 43 ≤ p) : alpha p ≤ (15:ℝ)/100 := by
  apply (ThetaSeven.alpha_antitone hp).trans
  have he : 100*(Scan.table 43).1 ≤ 15*(Scan.table 43).2 := by decide +kernel
  rw [Scan.table_eq] at he
  have hr : (100:ℝ)*Scan.num 43 ≤ (15:ℝ)*Scan.prim 43 := by exact_mod_cast he
  rw [Scan.num_eq] at hr
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast Scan.prim_pos 43 : (0:ℝ) < Scan.prim 43)).mp
  linarith only [hr]

theorem weighted {p m : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hpm : p ≤ m)
    (hm : 241 ≤ m) {L : ℝ} (hlog : log m ≤ L) :
    (4:ℝ)/15*(17/25*m - (p+1:ℝ)*L) ≤ L^2*weightedPrimeSum p m := by
  have hl : 0 < log m := log_pos (by exact_mod_cast hp.one_lt.trans_le hpm)
  have hprod : ∀ q : ℕ, q.Prime → p < q → (q:ℝ) ≤ m → (4:ℝ)/15 ≤ alpha q * log q := by
    intro q hq hl _
    by_cases h : 241 ≤ q
    · exact CrudeMertens.lower_four_fifteenths h
    exact le_trans (by norm_num : (4:ℝ)/15 ≤ 54/100)
      (Grid.product_checked hq (by omega) (by omega))
  have hs := weightedPrimeSum_lower_from_mertens hp (by exact_mod_cast hpm : (p:ℝ) ≤ m) hprod
  rw [div_mul_eq_mul_div, div_le_iff₀ hl] at hs
  have hu := LongRange.count_upper_at_nat p
  have hc := LongRange.prime_lower (by exact_mod_cast hm : (241:ℝ) ≤ m)
  have hw := weightedPrimeSum_nonneg p m
  have hl0 := hl.trans_le hlog
  have hsm : (4:ℝ)/15*((primeCount m:ℝ)-p) ≤ weightedPrimeSum p m * L := by
    linarith only [hs,hu,mul_le_mul_of_nonneg_left hlog hw]
  have ha := mul_le_mul_of_nonneg_left hlog
    (by positivity : (0:ℝ) ≤ (primeCount m:ℝ)+1)
  linarith only [hc,ha,mul_le_mul_of_nonneg_right hsm hl0.le]

theorem fit_master {p m : ℕ} (hp : p.Prime) (hl : 43 ≤ p) (hu : p ≤ 216000)
    (hpm : p ≤ m) (hm : 241 ≤ m) (hmax : m ≤ 2500000) (h : Fit p m) :
    Master p m := by
  have hth := Grid.belowBound Grid.grid_estimates p hu
  have hd := mul_le_mul (alphaHigh hl) hth (thetaBelow_nonneg p) (by norm_num)
  have hL := mul_le_mul_of_nonneg_right (logLow hl) (weightedPrimeSum_nonneg p m)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  unfold Fit at h
  unfold Master
  norm_num [orientationConstant]
  by_cases hs : m < 20000
  · have hlog := logBound (hp.pos.trans_le hpm) hs.le (L:=10) (by decide +kernel)
    have htransfer := weighted hp hl hpm hm hlog
    rw [if_pos hs] at h
    norm_num at htransfer
    linarith only [htransfer,h,hd,hL,hm0,hp0]
  · have hlog := logBound (hp.pos.trans_le hpm) hmax (L:=15) (by decide +kernel)
    have htransfer := weighted hp hl hpm hm hlog
    rw [if_neg hs] at h
    norm_num at htransfer
    linarith only [htransfer,h,hd,hL,hm0,hp0]

end Arratia.Packed
