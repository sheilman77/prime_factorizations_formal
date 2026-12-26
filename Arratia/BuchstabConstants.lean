module

public import Arratia.BuchstabEnvelope

@[expose] public section

/-!
# Rational constants in the Buchstab envelope

The bounds below use the tangent inequality for log and short
lower Taylor bounds for exp. No floating point comparisons occur.
-/

namespace Arratia.Buchstab
open Arithmetic Real

theorem log_11_10 : log ((11:ℝ)/10) ≤ 96/1000 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 96/1000) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log_3_2 : log ((3:ℝ)/2) ≤ 405466/1000000 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 405466/1000000) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log_19_10 : log ((19:ℝ)/10) ≤ 641854/1000000 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 641854/1000000) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem omega_log : log ((1000000:ℝ)/567144) ≤ 567144/1000000 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 567144/1000000) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem exp_small : exp (-(46:ℝ)/25) ≤ 159/1000 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 46/25) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem exp_tiny : exp (-(46:ℝ)/5) ≤ 102/1000000 := by
  have he := pow_le_pow_left₀ (exp_pos _).le exp_small 5
  rw [← exp_nat_mul] at he
  rw [show (↑(5:ℕ):ℝ) * (-46 / 25) = -46/5 by norm_num] at he
  exact he.trans (by norm_num)

theorem tangent {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    log t ≤ log s + t/s - 1 := by
  have h := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne'] at h
  linarith

theorem omega_low {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 21/10) :
    omega₁ u ≤ (1096/1000)/(21/10) := by
  rw [omega₁,div_le_iff₀ (by linarith : 0 < u)]
  linarith only [tangent (by linarith : 0 < u-1) (by norm_num : (0:ℝ) < 11/10),log_11_10,hu]

theorem omega_mid {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 5/2) :
    omega₁ u ≤ 562187/1000000 := by
  rw [omega₁,div_le_iff₀ (by linarith : 0 < u)]
  linarith only [tangent (by linarith : 0 < u-1) (by norm_num : (0:ℝ) < 3/2),log_3_2,hu]

theorem omega_high {u : ℝ} (hl : 29/10 ≤ u) :
    omega₁ u ≤ 566157/1000000 := by
  rw [omega₁,div_le_iff₀ (by linarith : 0 < u)]
  linarith only [tangent (by linarith : 0 < u-1) (by norm_num : (0:ℝ) < 19/10),log_19_10,hl]

theorem omega_max {u : ℝ} (hl : 2 ≤ u) : omega₁ u ≤ 567144/1000000 := by
  rw [omega₁,div_le_iff₀ (by linarith : 0 < u)]
  linarith only [tangent (by linarith : 0 < u-1)
    (by norm_num : (0:ℝ) < 1000000/567144),omega_log]

theorem c₁_zero {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 5/2) :
    max (c₁ u) 0 ≤ 0 := by
  have ht : 0 < u-1 := by linarith
  have hs : u-1 ≤ 3/2 := by linarith
  have hlog := (log_le_log ht hs).trans log_3_2
  have hinv := one_div_le_one_div_of_le ht hs
  rw [max_le_iff]
  refine ⟨?_,le_rfl⟩
  unfold c₁ B beta
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  linarith only [hlog,hinv]

theorem c₁_mid {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 29/10) :
    max (c₁ u) 0 ≤ 13739/1000000 := by
  have ht : 0 < u-1 := by linarith
  have hs : u-1 ≤ 19/10 := by linarith
  have hlog := tangent ht (by norm_num : (0:ℝ) < 19/10)
  have hinv := one_div_le_one_div_of_le ht hs
  rw [max_le_iff]
  refine ⟨?_,by norm_num⟩
  unfold c₁ B beta
  have hu0 : 0 < u := by linarith
  rw [div_le_iff₀ (by positivity : 0 < u^2)]
  linarith only [hlog,hinv,log_19_10,hu,sq_nonneg (u-29/10)]

theorem c₁_full {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 3) :
    max (c₁ u) 0 ≤ 21461/1000000 := by
  have ht : 0 < u-1 := by linarith
  have hs : u-1 ≤ 2 := by linarith
  have hlog := tangent ht (by norm_num : (0:ℝ) < 2)
  have hinv := one_div_le_one_div_of_le ht hs
  rw [max_le_iff]
  refine ⟨?_,by norm_num⟩
  unfold c₁ B beta
  have hu0 : 0 < u := by linarith
  rw [div_le_iff₀ (by positivity : 0 < u^2)]
  linarith only [hlog,hinv,LogBounds.log_two_bounds.2,hu,sq_nonneg (u-3)]

end Arratia.Buchstab
