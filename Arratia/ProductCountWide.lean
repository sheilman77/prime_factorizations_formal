module

public import Arratia.ProductCountSeed
public import Arratia.ProductResults
public import Arratia.Cheb981Result

@[expose] public section

/-! # Prime counts down to 216000, with the endpoint loss removed -/

namespace Arratia.Product
open Arithmetic Real

theorem bound_theta : CoarseTheta := fun _ h => Buchstab.theta_1017 h

theorem wide_log {x : ℝ} (hx : 216000 ≤ x) : 49/4 ≤ log x ∧ log x ≤ x/16000 := by
  have hh := LogBounds.partialSum_le_log (t:=8/5) (by norm_num) 4
  norm_num [LogBounds.partialSum,LogBounds.term,LogBounds.transform,Finset.sum_range_succ] at hh
  have hl := log_le_log (by norm_num : 0 < 8/5*(2:ℝ)^17)
    (by linarith : 8/5*(2:ℝ)^17 ≤ x)
  rw [log_mul (by norm_num) (by norm_num),log_pow] at hl
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/2^17)
  rw [log_div (by linarith) (by positivity),log_pow] at h
  norm_num at h hl
  exact ⟨by linarith only [hh,hl,LogBounds.log_two_bounds.1],
    by linarith only [h,hx,LogBounds.log_two_bounds.2]⟩

theorem wide_ind {n : ℕ} (hn : 32768 ≤ n) :
    countAux n n ≤ 1017/1000 * approx n := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using count_seed
  | succ n hn ih =>
    have hs := count_step (by exact_mod_cast (by omega : 16384 ≤ n) : (16384:ℝ) ≤ n)
      (by push_cast;linarith : (n:ℝ) ≤ (n+1:ℕ)) (bound_theta n (Nat.cast_nonneg n))
    rw [count_jump]
    linarith only [ih,hs]

theorem wide_count {x : ℝ} (hx : 216000 ≤ x) :
    (primeCount x:ℝ)*log x + (1017/1000*x - theta x) ≤
      1017/1000*x*(1+126/100/log x) := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 32768 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num; linarith)
  have hnr : (16384:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (by omega : 16384 ≤ ⌊x⌋₊)
  have hl := log_pos (by linarith : 1 < x)
  have hs := count_step hnr (Nat.floor_le hx0) (bound_theta _ (Nat.cast_nonneg _))
  have he : countAux x ⌊x⌋₊ ≤ 1017/1000 * approx x := by
    linarith only [hs,wide_ind hn]
  have h := mul_le_mul_of_nonneg_right he hl.le
  unfold countAux primeCount theta at h
  rw [Nat.floor_natCast,add_mul,div_mul_cancel₀ _ hl.ne'] at h
  unfold primeCount theta
  apply h.trans
  unfold approx
  exact le_of_eq (by field_simp)

theorem wide_discrepancy {p : ℕ} (hp : 216000 ≤ p) :
    1017/1000*(p:ℝ) - thetaBelow p ≤ 17/100*p := by
  have hpr : (216000:ℝ) ≤ p := by exact_mod_cast hp
  have he := (div_le_iff₀ (log_pos (by linarith : (1:ℝ) < p))).mp (Cheb.pi_953 hp)
  have hb := Buchstab.theta_pre_lower (by linarith : (1:ℝ) ≤ p)
  rw [Nat.ceil_natCast] at hb
  obtain ⟨hl,hu⟩ := wide_log hpr
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 126/100)
    (by norm_num : (0:ℝ) < 49/4) hl
  linarith only [wide_count hpr,hb,he,hu,hpr,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) p)]

theorem wide_pi {x t : ℝ} (hx : 216000 ≤ x) (ht : 0 < t)
    (hl : t*(49/4) ≤ log x) :
    (primeCount x:ℝ) ≤ (1017/1000 + 105/1000/t)*x/log x := by
  have hlog := log_pos (by linarith : 1 < x)
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 126/100) (by positivity) hl
  have hm : 1017/1000*(126/100/log x) ≤ 105/1000/t := by
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1017/1000)).trans ?_
    field_simp
    norm_num
  apply (le_div_iff₀ hlog).mpr
  linarith only [wide_count hx,bound_theta x (by linarith),
    mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ x)]

theorem wide_lower {q : ℕ} (hq : 216000 ≤ q) : (56034:ℝ)/100000 ≤ alpha q * log q := by
  rcases le_total q 100000000 with h|h
  · exact le_trans (by norm_num) (Buchstab.alpha_mesh (by omega) h)
  · exact uniform_lower h

end Arratia.Product
