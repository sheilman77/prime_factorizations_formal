module

public import Arratia.ChebKernel
public import Arratia.ChebStirling
public import Arratia.ChebLogs

@[expose] public section

/-!
# Explicit upper bound for the Chebyshev theta function

The period-420 factorial expression covers all primes between n/84
and n. Its linear term has coefficient less than 1.0575. The same
recurrence permits induction above a certified finite initial segment.
-/

namespace Arratia.Cheb
open Arithmetic Real

set_option maxHeartbeats 1000000 in
theorem upper_floor_estimate {n : ℕ} (h : 105 ≤ n) :
    V n upperWeight ≤ upperConstant * n + 13*log n - 3 := by
  rw [V_upper]
  have h1 := (stirling_div (by decide : 0 < 1) (by omega : 1 ≤ n)).2
  have h6 := (stirling_div (by decide : 0 < 6) (by omega : 6 ≤ n)).2
  have h10 := (stirling_div (by decide : 0 < 10) (by omega : 10 ≤ n)).2
  have h14 := (stirling_div (by decide : 0 < 14) (by omega : 14 ≤ n)).2
  have h105 := (stirling_div (by decide : 0 < 105) (by omega : 105 ≤ n)).2
  have h2 := (stirling_div (by decide : 0 < 2) (by omega : 2 ≤ n)).1
  have h3 := (stirling_div (by decide : 0 < 3) (by omega : 3 ≤ n)).1
  have h5 := (stirling_div (by decide : 0 < 5) (by omega : 5 ≤ n)).1
  have h7 := (stirling_div (by decide : 0 < 7) (by omega : 7 ≤ n)).1
  have h12 := (stirling_div (by decide : 0 < 12) (by omega : 12 ≤ n)).1
  have h20 := (stirling_div (by decide : 0 < 20) (by omega : 20 ≤ n)).1
  have h42 := (stirling_div (by decide : 0 < 42) (by omega : 42 ≤ n)).1
  have h70 := (stirling_div (by decide : 0 < 70) (by omega : 70 ≤ n)).1
  have hu := sub_le_sub
    (add_le_add (add_le_add (add_le_add (add_le_add (h1) h6) h10) h14) h105)
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h2) h3) h5) h7) h12) h20) h42) h70)
  refine hu.trans_eq ?_
  simp only [Nat.cast_ofNat, Nat.cast_one, log_one, upperConstant,
    log_6,log_10,log_14,log_12,log_20,log_42,log_70,log_105]
  ring

theorem log_216000 {x : ℝ} (hx : 216000 ≤ x) : log x ≤ x / 17500 := by
  have h := log_le_sub_one_of_pos (show 0 < x / (2^18) by positivity)
  rw [log_div (by linarith) (by norm_num),log_pow] at h
  norm_num at h
  linarith only [hx,h,LogBounds.log_two_bounds.2]

theorem theta_step {n : ℕ} (h : 216000 ≤ n)
    (hs : theta (n/84:ℕ) ≤ (1071:ℝ)/1000 * (n/84:ℕ)) :
    theta n ≤ (1071:ℝ)/1000 * n := by
  have ha := theta_difference (by decide : 0 < 84) n upperWeight_nonneg
    (fun _ h₁ h₂ => upperWeight_one h₁ h₂)
  have hf := upper_floor_estimate (by omega : 105 ≤ n)
  have hc := mul_le_mul_of_nonneg_right upperConstant_le (Nat.cast_nonneg (α:=ℝ) n)
  have hl := log_216000 (show (216000:ℝ) ≤ n by exact_mod_cast h)
  have hd : ((n/84:ℕ):ℝ) ≤ (n:ℝ)/84 := by exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=84))
  linarith only [ha,hf,hc,hl,hd,hs,Nat.cast_nonneg (α:=ℝ) n]

/-- A finite initial segment is enough for the global inequality. -/
theorem theta_from_initial (hb : ∀ n : ℕ, n ≤ 216000 → theta n ≤ (1071:ℝ)/1000*n)
    (n : ℕ) : theta n ≤ (1071:ℝ)/1000*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 216000
    · exact hb n h
    exact theta_step (by omega) (ih _ (by omega))

end Arratia.Cheb
