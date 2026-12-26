module

public import Arratia.Cheb985Result
public import Arratia.BuchstabMeshResults

@[expose] public section

/-!
# The difference between π(n) log n and θ(n)

The increment is exactly π(n) times the increment of log, even at a prime.
The certified prime count at 10^8 supplies the starting value.
-/

namespace Arratia.Cheb
open Arithmetic Real

noncomputable def gap (n : ℕ) := (primeCount n:ℝ) * log n - theta n

theorem gap_sum (n : ℕ) :
    gap n = ∑ q ∈ primesUpTo n, (log n - log q) := by
  rw [gap,primeCount,Nat.floor_natCast,theta_nat,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul]

theorem gap_succ (n : ℕ) :
    gap (n+1) = gap n + (primeCount n:ℝ)*(log ((n:ℝ)+1)-log n) := by
  rw [gap_sum,gap_sum,Selberg.count_succ,primeCount,Nat.floor_natCast]
  simp only [sub_self,ite_self,add_zero,Nat.cast_succ]
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem gap_start : (4:ℝ)/100*100000000 ≤ gap 100000000 ∧
    gap 100000000 ≤ (62:ℝ)/1000*100000000 := by
  have hl : log 100000000 ≤ (18421:ℝ)/1000 := by
    rw [show (100000000:ℝ) = 10^8 by norm_num,log_pow,log_10]
    norm_num
    linarith only [log_two.2,log_five.2]
  have hu := Selberg.log_cutoff_lower (le_refl (100000000:ℝ))
  have ha := Buchstab.theta_endpoint
  unfold gap
  norm_num only [Nat.cast_ofNat,Buchstab.primeCount_checkpoint]
  constructor <;> linarith only [ha.1,ha.2,hl,hu]

theorem log_increment_100M {x : ℝ} (hx : 100000000 ≤ x) :
    99999/100000 ≤ x * (log (x+1) - log x) ∧
    x * (log (x+1) - log x) ≤ 1 := by
  have h0 : 0 < x := by linarith
  constructor
  · have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [log_div h0.ne' (by positivity)] at h
    have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ x+1 by positivity)
    rw [sub_mul (_/_),div_mul_cancel₀ _ (by positivity)] at h₁
    have h₂ : 1 ≤ (x+1)*(log (x+1)-log x) := by linarith only [h₁]
    have h₃ := mul_le_mul_of_nonneg_left h₂ h0.le
    apply (mul_le_mul_iff_left₀ (show 0 < x+1 by positivity)).mp
    linarith only [h₃,hx]
  · have h := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [log_div (by positivity) h0.ne'] at h
    have h₁ := mul_le_mul_of_nonneg_right h h0.le
    rw [sub_mul (_/_),div_mul_cancel₀ _ h0.ne'] at h₁
    linarith only [h₁]

theorem gap_lower {L b : ℝ} (hL : 0 < L) (hb : b ≤ 4/100)
    (hcost : L*b ≤ (98593:ℝ)/100000*(99999/100000))
    {n : ℕ} (hn : 100000000 ≤ n) (hlog : log n ≤ L) :
    b*n ≤ gap n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    linarith only [gap_start.1,hb]
  | succ n hn ih =>
    have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
    have hinc := log_le_log (by linarith : 0 < (n:ℝ)) (show (n:ℝ) ≤ n+1 by linarith)
    rw [Nat.cast_succ] at hlog
    have hnL := hinc.trans hlog
    have hp := L985.prime_bound hn
    have hq := mul_le_mul_of_nonneg_left hnL (Nat.cast_nonneg (α:=ℝ) (primeCount n))
    have ht := mul_le_mul_of_nonneg_right (hp.trans hq) (sub_nonneg.mpr hinc)
    have hi := (log_increment_100M hn').1
    have hg : b ≤ (primeCount n:ℝ) * (log ((n:ℝ)+1) - log n) := by
      apply (mul_le_mul_iff_right₀ hL).mp
      linarith only [hcost,hi,ht]
    rw [gap_succ,Nat.cast_succ]
    linarith only [ih hnL,hg]

theorem gap_upper {n : ℕ} (hn : 100000000 ≤ n) : gap n ≤ (62:ℝ)/1000*n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    linarith only [gap_start.2]
  | succ n hn ih =>
    have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
    have hinc := log_le_log (by linarith : 0 < (n:ℝ)) (show (n:ℝ) ≤ n+1 by linarith)
    have hl := mul_le_mul_of_nonneg_left (Selberg.log_cutoff_lower hn')
      (Nat.cast_nonneg (α:=ℝ) (primeCount n))
    have hu : (primeCount n:ℝ) ≤ 62/1000 * n := by
      have hh := theta_1014_nat hn
      unfold gap at ih
      linarith only [ih,hl,hh,hn']
    have ht := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hinc)
    rw [gap_succ,Nat.cast_succ]
    linarith only [ih,ht,(log_increment_100M hn').2]

end Arratia.Cheb
