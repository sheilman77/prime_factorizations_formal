module

public import Arratia.ChebGap

@[expose] public section

/-!
# Prime-count bounds down to the mesh endpoint

On the interval [10^8, 10^30] the lower estimate has leading coefficient
one. The upper estimate with coefficient 1.076 has no upper endpoint.
-/

namespace Arratia.Cheb
open Arithmetic Real

theorem pi_interval_nat {n : ℕ} (hn : 100000000 ≤ n) (hu : n ≤ 10^30) :
    (10001:ℝ)/10000*n ≤ (primeCount n:ℝ) * log n := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases h : 1000000000000 ≤ n
  · have hlog := log_le_log h0 (by exact_mod_cast hu : (n:ℝ) ≤ 10^30)
    rw [log_pow,log_10] at hlog
    norm_num at hlog
    have hg := gap_lower (by norm_num : (0:ℝ) < 346/5)
      (by norm_num : (142:ℝ)/10000 ≤ 4/100) (by norm_num) hn
      (by linarith only [hlog,log_two.2,log_five.2])
    unfold gap at hg
    linarith only [hg,theta_9859_nat h]
  have hlog := log_le_log h0
    (by exact_mod_cast (by omega : n ≤ 10^12) : (n:ℝ) ≤ 10^12)
  rw [log_pow,log_10] at hlog
  norm_num at hlog
  have hg := gap_lower (by norm_num : (0:ℝ) < 28)
    (by norm_num : (3:ℝ)/100 ≤ 4/100) (by norm_num) hn
    (by linarith only [hlog,log_two.2,log_five.2])
  unfold gap at hg
  linarith only [hg,theta_9839_nat hn,h0]

theorem pi_interval {x : ℝ} (hx : 100000000 ≤ x) (hu : x ≤ 10^30) :
    x / log x ≤ primeCount x := by
  have h0 : 0 < x := by linarith
  have h1 : 100000000 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2 : ⌊x⌋₊ ≤ 10^30 := Nat.floor_le_of_le (by exact_mod_cast hu)
  have hn : (100000000:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  have hπ : primeCount (⌊x⌋₊:ℝ) = primeCount x := by simp [primeCount]
  have hl := log_le_log (by linarith : (0:ℝ) < ⌊x⌋₊) (Nat.floor_le h0.le)
  have hg := pi_interval_nat h1 h2
  rw [hπ] at hg
  apply (div_le_iff₀ (log_pos (by linarith : 1 < x))).mpr
  linarith only [hg,hn,Nat.lt_floor_add_one x,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (primeCount x))]

theorem pi_1076_nat {n : ℕ} (hn : 100000000 ≤ n) :
    (primeCount n:ℝ) * log n ≤ (1076:ℝ)/1000*n := by
  have hg := gap_upper hn
  unfold gap at hg
  linarith only [hg,theta_1014_nat hn]

theorem pi_1076 {x : ℝ} (hx : 100000000 ≤ x) :
    (primeCount x:ℝ) ≤ (1076:ℝ)/1000*x/log x := by
  have hx0 : 0 < x := by linarith
  have h1 : 100000000 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn : (100000000:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  have hn0 : (0:ℝ) < ⌊x⌋₊ := by linarith
  have hπ : primeCount (⌊x⌋₊:ℝ) = primeCount x := by simp [primeCount]
  have hg := pi_1076_nat h1
  rw [hπ] at hg
  have hl := log_le_log hn0 (Nat.floor_le hx0.le)
  have hc : (primeCount x:ℝ) ≤ 1076/1000 * ⌊x⌋₊ := by
    have hh := mul_le_mul_of_nonneg_left (Selberg.log_cutoff_lower hn)
      (Nat.cast_nonneg (α:=ℝ) (primeCount x))
    linarith only [hg,hh,hn]
  have ht := log_le_sub_one_of_pos (div_pos hx0 hn0)
  rw [log_div hx0.ne' hn0.ne'] at ht
  have hm := mul_le_mul_of_nonneg_right ht hn0.le
  rw [sub_mul (_/_),div_mul_cancel₀ _ hn0.ne'] at hm
  apply (le_div_iff₀ (log_pos (by linarith : 1 < x))).mpr
  linarith only [hg,hm,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hl)]

theorem pi_lower_extended
    (h : ∀ n : ℕ, 10^30 < n → (n:ℝ) / log n ≤ primeCount n)
    (m : ℕ) (hm : 100000000^2 ≤ m) :
    (m:ℝ) / log m ≤ primeCount m := by
  rcases le_or_gt m (10^30) with h₁ | h₂
  · exact pi_lower_30 hm h₁
  exact h m h₂

end Arratia.Cheb
