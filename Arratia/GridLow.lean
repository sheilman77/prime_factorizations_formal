module

public import Arratia.GridProof

@[expose] public section

/-!
# Low-ratio master inequality with a relaxed product bound

Above the already verified triangle one has m ≥ 500. A quadratic edge
bound with coefficient 51/100 therefore only needs alpha(q) log q ≥ .54.
We expose the estimates with their precise finite domain.
-/

namespace Arratia.Grid
open Arithmetic Scan Real

theorem edge {A L Q : ℝ} (hQ : 0 < Q) (hA : (54:ℝ)/100 ≤ A*Q) :
    L*(1-L/orientationConstant*A) ≤ 51/100*Q := by
  have he := mul_le_mul_of_nonneg_left hA (sq_nonneg L)
  apply (mul_le_mul_iff_left₀ hQ).mp
  norm_num [orientationConstant]
  nlinarith only [he,sq_nonneg (54*L-55*Q),sq_nonneg Q]

theorem seventy_log {p m : ℝ} (hp : 0 < p) (hpm : p ≤ m) (hm : 500 ≤ m) :
    70 * log p ≤ m := by
  have h512 : log 500 ≤ (63:ℝ)/10 := by
    have h := log_le_log (by norm_num : (0:ℝ)<500) (by norm_num : (500:ℝ) ≤ 2^9)
    rw [log_pow] at h
    norm_num at h
    linarith [LogBounds.log_two_bounds.2]
  have ht := log_le_sub_one_of_pos (by linarith : 0 < m/500)
  rw [log_div (by linarith) (by norm_num)] at ht
  linarith [log_le_log hp hpm]

theorem low_estimates {p : ℕ} {y : ℝ} (hp : p.Prime)
    (hpy : (p:ℝ) ≤ y) (hy2 : y ≤ (p:ℝ)^2) (hy : 500 ≤ y)
    (hM : ∀ q : ℕ, q.Prime → p ≤ q → (q:ℝ) ≤ y → (54:ℝ)/100 ≤ alpha q * log q)
    (ht : theta y ≤ (1017:ℝ)/1000*y)
    (hb : thetaBelow p ≤ (1017:ℝ)/1000*y) : Master p y := by
  have hsum : (∑ q ∈ largerPrimes p y,
      log p * (1 - log p / orientationConstant * alpha q)) ≤
      ∑ q ∈ largerPrimes p y, 51/100 * log q := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hfloor,hprime⟩ := mem_primesUpTo.mp hmem
    have hqy : (q:ℝ) ≤ y := le_trans (by exact_mod_cast hfloor) (Nat.floor_le (by linarith))
    exact edge (log_pos (by exact_mod_cast hprime.one_lt)) (hM q hprime hlt.le hqy)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hload : log p * explicitLoad p y ≤
      (49:ℝ)/100*log p + 51/100*theta y +
      (log p*alpha p / orientationConstant - 51/100) * thetaBelow p := by
    rw [explicitLoad_sum hp hpy,theta_split hp hpy]
    norm_num [orientationConstant] at hsum ⊢
    linarith only [hsum]
  apply (master_iff_load_le_capacity hp.one_le hpy).mpr
  have hlog : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hcomp : (compositeCount p y : ℝ) ≤ 1 := by exact_mod_cast compositeCount_le_one hy2
  have hc := mul_le_mul_of_nonneg_left hcomp hlog.le
  have hM' := hM p hp le_rfl hpy
  have h70 := seventy_log (by exact_mod_cast hp.pos) hpy hy
  have hmain := mul_le_mul_of_nonneg_right hM' (by linarith : 0 ≤ y)
  apply (mul_le_mul_iff_right₀ hlog).mp
  unfold capacity
  norm_num [orientationConstant] at hload
  by_cases ht' : 0 ≤ log p*alpha p / ((11:ℝ)/10) - 51/100
  · have hf := mul_le_mul_of_nonneg_left hb ht'
    linarith only [hload,hf,ht,h70,hmain,hc,hy]
  · have hf := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht') (thetaBelow_nonneg p)
    linarith only [hload,hf,ht,h70,hmain,hc,hy]

def Estimates (M : ℕ) := ∀ q : ℕ, 2 ≤ q → q ≤ M → Good q

theorem theta_succ (m : ℕ) : theta (m:ℝ) = thetaBelow (m+1) := by
  simp [theta,thetaBelow,primesBelow,primesUpTo]

theorem thetaBound {M : ℕ} (he : Estimates M) (m : ℕ) (hm : m ≤ M) :
    thetaBelow (m+1) ≤ (1017:ℝ)/1000 * m := by
  induction m with
  | zero => simp [thetaBelow,show primesBelow 1 = ∅ by decide]
  | succ m ih =>
    by_cases hp : (m+1).Prime
    · exact (he _ hp.two_le hm hp).1
    have h : thetaBelow (m+1+1) = thetaBelow (m+1) := by
      rw [theta_eq_log_prim,prim_succ, if_neg hp,←theta_eq_log_prim]
    rw [h]
    push_cast
    linarith [ih (by omega)]

theorem belowBound {M : ℕ} (he : Estimates M) (p : ℕ) (hp : p ≤ M) :
    thetaBelow p ≤ (1017:ℝ)/1000 * p := by
  cases p with
  | zero => simp [thetaBelow,primesBelow]
  | succ p =>
    push_cast
    linarith [thetaBound he p (by omega)]

theorem low {M p m : ℕ} (he : Estimates M) (hp : p.Prime)
    (hp43 : 43 ≤ p) (hpm : p ≤ m) (htri : 250000 < p*m)
    (hm : m ≤ M) (h2 : m ≤ p^2) : Master p m := by
  have h500 : 500 ≤ m := by
    by_contra! h
    have hu := Nat.mul_le_mul (hpm.trans h.le) h.le
    omega
  apply low_estimates hp (by exact_mod_cast hpm) (by exact_mod_cast h2) (by exact_mod_cast h500)
  · intro q hq hpq hqm
    have h' : q ≤ m := by exact_mod_cast hqm
    exact (he q hq.two_le (h'.trans hm) hq).2 (hp43.trans hpq)
  · rw [theta_succ]
    exact thetaBound he m hm
  · exact (belowBound he p (hpm.trans hm)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpm) (by norm_num))

end Arratia.Grid
