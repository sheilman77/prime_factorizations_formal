module

public import Arratia.ProductSmoothTransfer
public import Arratia.BuchstabPanels

@[expose] public section

/-! # A one-sided prime-count estimate with its endpoint correction -/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def CoarseTheta : Prop := ∀ x : ℝ, 0 ≤ x → theta x ≤ 1017/1000*x

def approx (x : ℝ) := x * ((log x)⁻¹ + 126/100 * ((log x)^2)⁻¹)
def slope (x : ℝ) := 1/log x + (26/100 * log x - 252/100)/(log x)^3

theorem log_min {x : ℝ} (hx : 16384 ≤ x) : 97/10 ≤ log x := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^14) (by norm_num;exact hx : (2:ℝ)^14 ≤ x)
  rw [log_pow] at h
  norm_num at h
  linarith only [h,LogBounds.log_two_bounds.1]

theorem approx_deriv {x : ℝ} (hx : 16384 ≤ x) : HasDerivAt approx (slope x) x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := by linarith [log_min hx]
  have h := Real.hasDerivAt_log hx0.ne'
  have hi := (h.pow 2).inv (by positivity : (log x)^2 ≠ 0)
  unfold approx
  convert (hasDerivAt_id' x).mul ((h.inv hl.ne').add (hi.const_mul (126/100))) using 1
  unfold slope
  simp only [Pi.add_apply,Pi.inv_apply,Pi.pow_apply]
  field_simp
  ring

theorem approx_step {x y : ℝ} (hx : 16384 ≤ x) (hy : x ≤ y) :
    (y-x)/log y ≤ approx y - approx x := by
  rcases hy.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨c,hc,hce⟩ := exists_hasDerivAt_eq_slope approx slope hlt
    (fun t ht => (approx_deriv (hx.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => approx_deriv (hx.trans ht.1.le))
  have hl := log_min (hx.trans hc.1.le)
  have hc' : 0 < log c := by linarith
  have he : 1/log y ≤ slope c := (one_div_le_one_div_of_le hc'
    (log_le_log (by linarith [hc.1]) hc.2.le)).trans
    (le_add_of_nonneg_right (div_nonneg (by linarith : 0 ≤ 26/100 * log c - 252/100)
      (by positivity)))
  rw [← mul_one_div]
  exact (le_div_iff₀' (sub_pos.mpr hlt)).mp (he.trans_eq hce)

def countAux (x : ℝ) (n : ℕ) :=
  (primeCount n:ℝ) + (1017/1000*x - theta n)/log x

theorem count_step {x y : ℝ} {n : ℕ} (hx : 16384 ≤ x)
    (hy : x ≤ y) (he : theta n ≤ 1017/1000*x) :
    countAux y n ≤ countAux x n + 1017/1000*(approx y - approx x) := by
  have hl : 0 < log x := by linarith [log_min hx]
  have ha := div_le_div_of_nonneg_left (sub_nonneg.mpr he) hl
    (log_le_log (by linarith) hy)
  have hb := mul_le_mul_of_nonneg_left (approx_step hx hy)
    (by norm_num : (0:ℝ) ≤ 1017/1000)
  unfold countAux
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,hb]

theorem count_jump (n : ℕ) : countAux (n+1:ℕ) (n+1) = countAux (n+1:ℕ) n := by
  have hp : (primeCount (n+1:ℕ):ℝ) = primeCount n + (if (n+1).Prime then (1:ℝ) else 0) := by
    simp only [primeCount,Nat.floor_natCast,primesUpTo,Finset.range_add_one,
      Finset.filter_insert]
    split_ifs <;> simp
  have ht : theta (n+1:ℕ) = theta n + (if (n+1).Prime then log (n+1:ℕ) else 0) := by
    simp only [theta,Nat.floor_natCast,primesUpTo,Finset.sum_filter,Finset.sum_range_succ]
  unfold countAux
  rw [hp,ht]
  split
  · rename_i h
    have hl := log_pos (by exact_mod_cast h.one_lt : (1:ℝ) < (n+1:ℕ))
    field_simp
    ring
  · ring

theorem count_ind (ht : CoarseTheta) {n : ℕ} (hn : 16384 ≤ n) :
    countAux n n ≤ 16384 + 1017/1000 * approx n := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold countAux approx
    have hl : 0 < log (16384:ℕ) := log_pos (by norm_num)
    have hc := LongRange.count_upper_at_nat 16384
    have hs : 0 ≤ theta (16384:ℕ) := by rw [Grid.theta_succ]; exact thetaBelow_nonneg _
    have hd := div_nonneg hs hl.le
    have hk := inv_nonneg.mpr (sq_nonneg (log (16384:ℕ)))
    simp only [Nat.cast_ofNat,div_eq_mul_inv] at hc hd hk ⊢
    linarith only [hc,hd,hk]
  | succ n hn ih =>
    have hs := count_step (by exact_mod_cast hn : (16384:ℝ) ≤ n)
      (by push_cast;linarith : (n:ℝ) ≤ (n+1:ℕ)) (ht n (Nat.cast_nonneg n))
    rw [count_jump]
    linarith only [ih,hs]

theorem count_real (ht : CoarseTheta) {x : ℝ} (hx : 100000000 ≤ x) :
    (primeCount x:ℝ)*log x + (1017/1000*x - theta x) ≤
      16384 * log x + 1017/1000*x*(1+126/100/log x) := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 16384 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num; linarith)
  have hnr : (16384:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hl := log_pos (by linarith : 1 < x)
  have hs := count_step hnr (Nat.floor_le hx0) (ht _ (Nat.cast_nonneg _))
  have he : countAux x ⌊x⌋₊ ≤ 16384 + 1017/1000 * approx x := by
    linarith only [hs,count_ind ht hn]
  have h := mul_le_mul_of_nonneg_right he hl.le
  unfold countAux primeCount theta at h
  rw [Nat.floor_natCast,add_mul,div_mul_cancel₀ _ hl.ne'] at h
  unfold primeCount theta
  apply h.trans
  unfold approx
  exact le_of_eq (by field_simp)
 
theorem count_simple (ht : CoarseTheta) {x : ℝ} (hx : 100000000 ≤ x) :
    (primeCount x:ℝ)*log x + (1017/1000*x - theta x) ≤ 1091/1000*x := by
  have hl := Selberg.log_cutoff_lower hx
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 126/100)
    (by norm_num) hl
  linarith only [count_real ht hx,log_huge hx,mul_le_mul_of_nonneg_left he
    (by linarith : 0 ≤ x),show 0 ≤ x by linarith]

theorem count_upper (ht : CoarseTheta) {x : ℝ} (hx : 100000000 ≤ x) :
    (primeCount x:ℝ) ≤ 1091/1000*x/log x := by
  apply (le_div_iff₀ (log_pos (by linarith : 1 < x))).mpr
  linarith only [count_simple ht hx,ht x (by linarith)]

theorem count_large (ht : CoarseTheta) {x : ℝ} (hx : 100000000^2 ≤ x) :
    (primeCount x:ℝ) ≤ 1053/1000*x/log x := by
  have hx0 : 100000000 ≤ x := by linarith
  have hl : 184/5 ≤ log x := by
    have hh := log_le_log (by norm_num) hx
    rw [log_pow] at hh
    norm_num at hh
    linarith only [hh,Selberg.log_cutoff_lower (le_refl (100000000:ℝ))]
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 126/100)
    (by norm_num) hl
  have hu : log x ≤ x/100000000 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < x/2^30)
    rw [log_div (by linarith) (by positivity),log_pow] at h
    norm_num at h
    linarith only [h,hx,LogBounds.log_two_bounds.2]
  apply (le_div_iff₀ (log_pos (by linarith : 1 < x))).mpr
  linarith only [count_real ht hx0,hu,mul_le_mul_of_nonneg_left he
    (by linarith : 0 ≤ x),hx,ht x (by linarith)]

theorem count_discrepancy (ht : CoarseTheta) {p : ℕ} (hp : 100000000 ≤ p) :
    1017/1000*(p:ℝ) - thetaBelow p ≤ 14/100*p := by
  have hpr : (100000000:ℝ) ≤ p := by exact_mod_cast hp
  have he := (div_le_iff₀ (log_pos (by linarith : (1:ℝ) < p))).mp
    (Cheb.pi_953 (by omega : 216000 ≤ p))
  have hb := Buchstab.theta_pre_lower (by linarith : (1:ℝ) ≤ p)
  rw [Nat.ceil_natCast] at hb
  linarith only [count_simple ht hpr,hb,he,log_huge hpr,hpr]

end
end Arratia.Product
