module

public import Arratia.ChebThetaLower

@[expose] public section

/-!
# A finite-range lower bound with leading constant one

The weight log q (log n - log q) is controlled from below by summation
by parts. Dividing this extra contribution by an upper bound for log n
compensates for the deficit in the lower bound on theta.
-/

namespace Arratia.Cheb
open Arithmetic Real

theorem sqrt_log_trillion {x : ℝ} (hx : 1000000000000 ≤ x) :
    sqrt x * log x ≤ (3:ℝ)/100000 * x := by
  have hx0 : 0 < x := by linarith
  have hs : 1000000 ≤ sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have h := log_le_sub_one_of_pos (show 0 < sqrt x / (10 ^ 6) by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hx0.le,log_pow,log_10] at h
  norm_num at h
  have hl : log x ≤ (3:ℝ)/100000 * sqrt x := by
    linarith only [h,hs,log_two.2,log_five.2]
  have hr := mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)
  rwa [mul_left_comm,mul_self_sqrt hx0.le] at hr

theorem theta_trillion {n : ℕ} (hn : 1000000000000 ≤ n) :
    (98117:ℝ)/100000*n ≤ theta n := by
  have ha := theta_lower_aux (by omega : 100000000 ≤ n)
  linarith only [ha, sqrt_log_trillion (by exact_mod_cast hn : (1000000000000:ℝ) ≤ n)]

theorem moment_nonneg {n : ℕ} : 0 ≤ moment n := by
  apply Finset.sum_nonneg
  intro q hq
  obtain ⟨hqn,hp⟩ := mem_primesUpTo.mp hq
  exact mul_nonneg (theta_log_nonneg hp) (sub_nonneg.mpr (log_le_log
    (by exact_mod_cast hp.pos : (0:ℝ) < q) (by exact_mod_cast hqn)))

theorem log_increment {x : ℝ} (hx : 1000000000000 ≤ x) :
    999999/1000000 ≤ x * (log (x+1) - log x) := by
  have h0 : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div h0.ne' (by positivity)] at h
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ x+1 by positivity)
  rw [sub_mul (_/_),div_mul_cancel₀ _ (by positivity)] at h₁
  have h₂ : 1 ≤ (x+1)*(log (x+1)-log x) := by linarith only [h₁]
  have h₃ := mul_le_mul_of_nonneg_left h₂ h0.le
  apply (mul_le_mul_iff_left₀ (show 0 < x+1 by positivity)).mp
  linarith only [h₃,hx]

theorem moment_lower {a : ℝ} (ha : 0 ≤ a)
    (hθ : ∀ n : ℕ, 1000000000000 ≤ n → a * n ≤ theta n)
    {n : ℕ} (hn : 1000000000000 ≤ n) :
    a * (999999/1000000) * ((n:ℝ)-1000000000000) ≤ moment n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    exact moment_nonneg
  | succ n hn ih =>
    have hn' : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ := mul_le_mul_of_nonneg_right (hθ n hn)
      (sub_nonneg.mpr (log_le_log (by linarith : 0 < (n:ℝ))
        (by linarith : (n:ℝ) ≤ (n:ℝ)+1)))
    have h₂ := mul_le_mul_of_nonneg_left (log_increment hn') ha
    rw [moment_succ,Nat.cast_succ]
    linarith only [ih,h₁,h₂]

theorem pi_moment_lower {n : ℕ} {L : ℝ} (hL : log n ≤ L) :
    L * theta n + moment n ≤ L * ((primeCount n:ℝ) * log n) := by
  have ht (q : ℕ) (hq : q ∈ primesUpTo n) :
      L * log q + log q * (log n - log q) ≤ L * log n := by
    obtain ⟨hqn,hp⟩ := mem_primesUpTo.mp hq
    have hl := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < q)
      (by exact_mod_cast hqn : (q:ℝ) ≤ n)
    linarith only [mul_le_mul_of_nonneg_right (hl.trans hL) (sub_nonneg.mpr hl)]
  have hs := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← moment,← theta_nat,Finset.sum_const,
    nsmul_eq_mul,mul_left_comm] at hs
  rwa [primeCount,Nat.floor_natCast]

theorem pi_lower_range {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (hθ : ∀ n : ℕ, 1000000000000 ≤ n → a * n ≤ theta n)
    (hgain : L ≤ L*a + a*(999999/1000000)*(9999/10000))
    {n : ℕ} (hn : 100000000^2 ≤ n) (hlog : log n ≤ L) :
    (n:ℝ) / log n ≤ primeCount n := by
  have hn' : (100000000:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hl : 0 < log n := log_pos (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (hθ n (by omega)) hL.le
  have h₂ := moment_lower ha hθ (by omega : 1000000000000 ≤ n)
  have h₃ := mul_le_mul_of_nonneg_left (show 9999/10000 * (n:ℝ) ≤ (n:ℝ)-1000000000000
    by linarith) (show 0 ≤ a*(999999/1000000) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg (α:=ℝ) n)
  apply (div_le_iff₀ hl).mpr
  apply (mul_le_mul_iff_right₀ hL).mp
  linarith only [h₁,h₂,h₃,h₄,pi_moment_lower hlog]

theorem pi_lower_52 {n : ℕ} (hn : 100000000^2 ≤ n) (hlog : log n ≤ 52) :
    (n:ℝ) / log n ≤ primeCount n :=
  pi_lower_range (by norm_num : (0:ℝ) ≤ 98117/100000) (by norm_num : (0:ℝ) < 52)
    (fun _ h => theta_trillion h) (by norm_num) hn hlog

theorem pi_lower_22 {n : ℕ} (hn : 100000000^2 ≤ n) (hu : n ≤ 10^22) :
    (n:ℝ) / log n ≤ primeCount n := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := log_le_log h0 (by exact_mod_cast hu : (n:ℝ) ≤ 10^22)
  rw [log_pow,log_10] at h
  norm_num at h
  exact pi_lower_52 hn (by linarith only [h,log_two.2,log_five.2])

end Arratia.Cheb
