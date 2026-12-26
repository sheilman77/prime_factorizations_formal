module

public import Arratia.Cheb981Result
public import Arratia.ChebPi

@[expose] public section

/-!
# Lower bounds on the Chebyshev functions

Retain the full prime-power sum in the lower-table evaluation,
then bound the contribution of exponents above one.
-/

namespace Arratia.Cheb
open Arithmetic Real

theorem psi_lower_floor_table {P M : Table} {T K B n : ℕ}
    (hn : 100000000 ≤ n) (hK : K < 62500)
    (hv : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) :
    sumF n P - sumF n M - B * (5/4 * ((n:ℝ)/(K+1))) ≤ T * V n (cut 1) := by
  have hV := V_mono n (lower_floors hv hu h hb)
  rw [V_add,V_add,V_mul,V_mul] at hV
  have ht := mul_le_mul_of_nonneg_left (psi_le_large (Nat.succ_pos K) hK hn) (Nat.cast_nonneg (α:=ℝ) B)
  rw [Nat.cast_succ] at ht
  unfold sumF
  linarith only [hV,ht]

theorem psi_lower_rate {P M : Table} {n T K B : ℕ} (hn : 100000000 ≤ n)
    (hK : K < 62500)
    (hp : valid P = true) (hm : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) (hd : mass M ≤ mass P) :
    (((logLow M:ℝ) / 10000000000 - (logHigh P:ℝ) / 10000000000) -
        ((mass P:ℝ)+mass M) / 5000000 - (5/4)*B/((K:ℝ)+1)) * n ≤
        (T:ℝ) * V n (cut 1) := by
  have ha := psi_lower_floor_table hn hK hm hu h hb
  have h₁ := (table_bounds (by omega : 216000 ≤ n) hp).1
  have h₂ := (table_bounds (by omega : 216000 ≤ n) hm).2
  rw [hu] at h₁
  have hlog := mul_le_mul_of_nonneg_left
    (log_100M (show (100000000:ℝ) ≤ n by exact_mod_cast hn))
    (show 0 ≤ (mass P:ℝ)+mass M by positivity)
  have hd' : (mass M:ℝ) ≤ mass P := by exact_mod_cast hd
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha,h₁,h₂,hlog,hd']

open L981 in
theorem psi_lower {n : ℕ} (hn : 100000000 ≤ n) : (9812:ℝ)/10000*n ≤ V n (cut 1) := by
  have hd : mass M ≤ mass P := by rw [p_mass,m_mass]; decide
  have hr := psi_lower_rate hn (K:=K) (by decide) okP okM same floor_test tail hd
  rw [p_log,m_log,p_mass,m_mass] at hr
  norm_num [B,T,K] at hr
  linarith only [hr,Nat.cast_nonneg (α:=ℝ) n]

theorem psi_le_theta {B : ℕ} (hB : 0 < B) (n : ℕ) : V n (cut B) ≤ theta (n/B:ℕ) + sqrt (n/B:ℕ) * log (n/B:ℕ) := by
  let t := n / B
  have htn : t ≤ n := Nat.div_le_self _ _
  have he : (primesUpTo n).filter (· ≤ t) = primesUpTo t := by
    ext q
    simp only [Finset.mem_filter,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans htn,h.2⟩,h.1⟩⟩
  have hterm (q : ℕ) (h : q ∈ primesUpTo n) :
      (∑ i ∈ Finset.Ico 1 (n+1), cut B (n/q^i))*log q ≤
        (if q ≤ t then log q else 0) + (if (q:ℝ) ≤ sqrt t then log t else 0) := by
    have hp := (mem_primesUpTo.mp h).2
    exact (mul_le_mul_of_nonneg_right (cut_sum_le hB hp) (theta_log_nonneg hp)).trans
      (power_log_le hp)
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,← Finset.sum_filter,he,← theta_nat,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] at hs
  have htL : 0 ≤ log t := by
    by_cases ht : t = 0
    · simp [ht]
    exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero ht)
  exact hs.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (small_card (n:=n) (t:=t)) htL) _)

theorem theta_lower_aux {n : ℕ} (hn : 100000000 ≤ n) :
    (9812:ℝ)/10000*n ≤ theta n + sqrt n * log n := by
  have h := (psi_lower hn).trans (psi_le_theta (by decide : 0 < 1) n)
  simpa only [Nat.div_one] using h

theorem theta_lower_nat {n : ℕ} (hn : 100000000 ≤ n) :
    (9792:ℝ)/10000*n ≤ theta n := by
  linarith only [theta_lower_aux hn,
    sqrt_log_loss (by exact_mod_cast hn : (100000000:ℝ) ≤ n)]

theorem theta_lower {y : ℝ} (hy : 100000000 ≤ y) :
    (979:ℝ)/1000*y ≤ theta y := by
  have hf : 100000000 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have he : theta y = theta ⌊y⌋₊ := by rw [theta,theta,Nat.floor_natCast]
  rw [he]
  linarith only [theta_lower_nat hf, Nat.lt_floor_add_one y, hy]

end Arratia.Cheb
