module

public import Arratia.ChebUpper
public import Arratia.SelbergTail

@[expose] public section

/-!
# An unconditional upper bound for the prime count

Finite summation by parts controls the first log moment. Above sqrt n
the logarithm of every retained prime is at least half of log n.
-/

namespace Arratia.Cheb
open Arithmetic Real

noncomputable def moment (n : ℕ) : ℝ :=
  ∑ q ∈ primesUpTo n, log q * (log n - log q)

theorem moment_succ (n : ℕ) :
    moment (n+1) = moment n + theta n * (log ((n:ℝ)+1) - log n) := by
  rw [moment,moment,theta_nat,Selberg.count_succ,Nat.cast_succ]
  simp only [sub_self,mul_zero,ite_self,add_zero]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem moment_bound {n : ℕ} (hn : 1 ≤ n) :
    moment n ≤ 1071/1000 * (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [moment,show primesUpTo 1 = ∅ by decide]
  | succ n hn ih =>
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hn0.ne'] at h
    have h₁ := mul_le_mul_of_nonneg_right h hn0.le
    rw [sub_mul (_/_),div_mul_cancel₀ _ hn0.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (theta_upper_nat n)
      (sub_nonneg.mpr (log_le_log hn0 (by linarith : (n:ℝ) ≤ (n:ℝ)+1)))
    rw [moment_succ,Nat.cast_succ]
    linarith only [ih,h₁,h₂]

theorem sqrt_log_loss {x : ℝ} (hx : 100000000 ≤ x) :
    sqrt x * log x ≤ x/500 := by
  have hx0 : 0 < x := by linarith
  have hs : 10000 ≤ sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have h := log_le_sub_one_of_pos (show 0 < sqrt x / (10 ^ 4) by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hx0.le,log_pow,log_10] at h
  norm_num at h
  have hl : log x ≤ sqrt x / 500 := by
    linarith only [h,hs,log_two.2,log_five.2]
  have hr := mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)
  rwa [← mul_div_assoc,mul_self_sqrt hx0.le] at hr

theorem sqrt_card (n : ℕ) :
    (((primesUpTo n).filter (fun q : ℕ => (q:ℝ) ≤ sqrt n)).card:ℝ) ≤ sqrt n := by
  apply le_trans _ (Nat.floor_le (sqrt_nonneg (n:ℝ)))
  have h : ((primesUpTo n).filter (fun q : ℕ => (q:ℝ) ≤ sqrt n)).card ≤ ⌊sqrt n⌋₊ := by
    calc
      _ ≤ (Finset.Icc 1 ⌊sqrt n⌋₊).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hu).2.one_le,Nat.le_floor hl⟩
      _ = _ := by simp
  exact_mod_cast h

theorem prime_term {n q : ℕ} (hn : 100000000 ≤ n) (hq : q ∈ primesUpTo n) :
    log n ≤ log q + 5/46 * (log q * (log n - log q)) +
      (if (q:ℝ) ≤ sqrt n then log n else 0) := by
  obtain ⟨hqn,hp⟩ := mem_primesUpTo.mp hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hqL := theta_log_nonneg hp
  have hd := sub_nonneg.mpr (log_le_log hq0 (by exact_mod_cast hqn : (q:ℝ) ≤ n))
  split
  · exact le_add_of_nonneg_left (by positivity)
  next h =>
    have hnR : (100000000:ℝ) ≤ n := by exact_mod_cast hn
    have hl := log_le_log (sqrt_pos.mpr (by linarith : 0 < (n:ℝ))) (le_of_not_ge h)
    rw [log_sqrt (Nat.cast_nonneg _)] at hl
    have h5 : 46/5 ≤ log q := by linarith only [hl, Selberg.log_cutoff_lower hnR]
    linarith only [mul_le_mul_of_nonneg_right h5 hd]

theorem pi_log_upper {p : ℕ} (hp : 100000000 ≤ p) :
    (primeCount p:ℝ) * log p ≤ (119:ℝ)/100*p := by
  have hp0 : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have h := Finset.sum_le_sum (s:=primesUpTo p) (fun _ hq => prime_term hp hq)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul, ← theta_nat, ← moment] at h
  have hs := (mul_le_mul_of_nonneg_right (sqrt_card p) (log_pos hp0).le).trans
    (sqrt_log_loss (by exact_mod_cast hp : (100000000:ℝ) ≤ p))
  rw [primeCount,Nat.floor_natCast]
  linarith only [h,hs,theta_upper_nat p,moment_bound (n:=p) (by omega),hp0]

theorem pi_upper {p : ℕ} (hp : 100000000 ≤ p) :
    (primeCount p:ℝ) ≤ (157:ℝ)/125*p/log p := by
  apply (le_div_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < p) : (1:ℝ) < p))).mpr
  exact (pi_log_upper hp).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Arratia.Cheb
