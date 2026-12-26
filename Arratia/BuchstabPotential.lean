module

public import Arratia.BuchstabPrime

@[expose] public section

/-!
# A potential for recovering prime counts from theta

The function D(t)=π(t)-θ(t)/log t is continuous at a prime. On each
integer interval its derivative depends only on θ in the open interval.
Two elementary functions of log t bound it once a single endpoint is
controlled.
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def target (a b t : ℝ) :=
  a * (t/log t) + t/(log t)^2 + b * (t/(log t)^3)

noncomputable def slope (a b t : ℝ) :=
  a/log t + (1-a)/(log t)^2 + (b-2)/(log t)^3 - 3*b/(log t)^4

noncomputable def D (t : ℝ) := (primeCount t:ℝ) - theta t / log t

noncomputable def Dₙ (n : ℕ) (t : ℝ) := (primeCount n:ℝ) - theta n / log t

theorem target_deriv (a b : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (target a b) (slope a b t) t := by
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  have hd := hasDerivAt_log ht0.ne'
  have hd₂ := hd.pow 2
  have hd₃ := hd.pow 3
  have he := (((((hasDerivAt_id' t).div hd hl.ne').const_mul a).add
    ((hasDerivAt_id' t).div hd₂ (by simp only [Pi.pow_apply]; positivity))).add
    (((hasDerivAt_id' t).div hd₃ (by simp only [Pi.pow_apply]; positivity)).const_mul b))
  unfold target slope
  convert he using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem Dₙ_deriv (n : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (Dₙ n) (theta n / (t*(log t)^2)) t := by
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  have he := (((hasDerivAt_const t (theta n)).div
    (hasDerivAt_log ht0.ne') hl.ne').const_sub (primeCount n:ℝ))
  unfold Dₙ
  convert he using 1
  field_simp
  ring

theorem Dₙ_eq {t : ℝ} {n : ℕ} (hn : ⌊t⌋₊ = n) : Dₙ n t = D t := by
  simp [Dₙ,D,primeCount,theta,hn]

theorem Dₙ_jump {n : ℕ} (hn : 1 ≤ n) : Dₙ n (n+1) = D (n+1) := by
  have h0 : 0 < log ((n:ℝ)+1) := log_pos (by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hpi : (primeCount ((n:ℝ)+1):ℝ) = rank (n+1+1) := by
    rw [← Nat.cast_succ,primeCount,Nat.floor_natCast]
    rfl
  have ht : theta ((n:ℝ)+1) = thetaBelow (n+1+1) := by
    rw [← Nat.cast_succ,theta,Nat.floor_natCast]
    rfl
  have hpi' : (primeCount n:ℝ) = rank (n+1) := by
    rw [primeCount,Nat.floor_natCast]
    rfl
  have ht' : theta n = thetaBelow (n+1) := by rw [theta,Nat.floor_natCast]; rfl
  unfold Dₙ D
  rw [hpi,ht,hpi',ht']
  by_cases hp : (n+1).Prime
  · rw [rank_step hp,theta_step hp,Nat.cast_succ,add_div,div_self h0.ne']
    ring
  · rw [rank_skip hp,theta_skip hp]

theorem Dₙ_interval {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlo : (n:ℝ) ≤ t) (hhi : t ≤ (n:ℝ)+1) : Dₙ n t = D t := by
  rcases hhi.eq_or_lt with h | h
  · rw [h,Dₙ_jump hn]
  · exact Dₙ_eq (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hlo) |>.mpr ⟨hlo,h⟩)

theorem upper_slope {t : ℝ} (ht : 100000000 ≤ t) :
    B/(log t)^2 ≤ slope beta A t := by
  have hL := Selberg.log_cutoff_lower ht
  have h0 := log_cutoff_pos ht
  have hβ : 0 ≤ beta := by norm_num [beta]
  have h₁ := mul_nonneg hβ (show 0 ≤ log t-2 by linarith)
  have h₂ : 0 ≤ (A-2)*log t - 3*A := by unfold A; linarith
  unfold B slope
  field_simp
  linarith only [mul_nonneg h₁ (sq_nonneg (log t)),h₂]

theorem lower_slope {t : ℝ} (ht : 100000000 ≤ t) :
    slope 0 (1/5) t ≤ (1 - 1/5/(log t)^2)/(log t)^2 := by
  have hL := Selberg.log_cutoff_lower ht
  have h0 := log_cutoff_pos ht
  unfold slope
  field_simp
  linarith

theorem upper_deriv (H : SharpTheta) {t : ℝ} {n : ℕ} (ht : 100000000 ≤ t)
    (hn : ⌊t⌋₊ = n) :
    theta n/(t*(log t)^2) ≤ slope beta A t := by
  have ht0 : 0 < t := by linarith
  have hθ : theta (n:ℝ) = theta t := by simp [theta,hn]
  rw [hθ]
  refine (div_le_div_of_nonneg_right (H.upper t ht) (by positivity : 0 ≤ t*(log t)^2)).trans ?_
  rw [show B*t/(t*(log t)^2) = B/(log t)^2 by field_simp]
  exact upper_slope ht

theorem lower_deriv (H : SharpTheta) {t : ℝ} {n : ℕ} (ht : 100000000 ≤ t)
    (hn : ⌊t⌋₊ = n) :
    slope 0 (1/5) t ≤ theta n/(t*(log t)^2) := by
  have ht0 : 0 < t := by linarith
  have hθ : theta (n:ℝ) = theta t := by simp [theta,hn]
  rw [hθ]
  refine le_trans ?_ (div_le_div_of_nonneg_right (H.lower t ht) (by positivity : 0 ≤ t*(log t)^2))
  rw [show t*(1-1/5/(log t)^2)/(t*(log t)^2) = (1-1/5/(log t)^2)/(log t)^2 by field_simp]
  exact lower_slope ht

end Arratia.Buchstab
