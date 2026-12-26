module

public import Arratia.Cheb1045Result
public import Arratia.ChebPacketTest

@[expose] public section

/-!
# Large argument variant of the table criterion

Above 10^8 the tail cutoff t is at least 1600 for a table of at most
62500 arguments. The aggregate prime-power contribution in this short
tail is then at most 1.25 times t.
-/

namespace Arratia.Cheb
open Arithmetic Real

theorem sqrt_log_1600 {x : ℝ} (hx : 1600 ≤ x) : sqrt x * log x ≤ 1/5 * x := by
  have hx0 : 0 < x := by linarith
  have hs : 40 ≤ sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hl := log_le_sub_one_of_pos (show 0 < sqrt x / (2^3*5) by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hx0.le,log_mul (by norm_num)
    (by norm_num),log_pow] at hl
  norm_num at hl
  have hu : log x ≤ 1/5 * sqrt x := by
    linarith only [hl,hs,log_five.2,log_two.2]
  have hr := mul_le_mul_of_nonneg_left hu (sqrt_nonneg x)
  rwa [mul_left_comm, mul_self_sqrt hx0.le] at hr

theorem log_100M {x : ℝ} (hx : 100000000 ≤ x) : log x ≤ x / 5000000 := by
  have h := log_le_sub_one_of_pos (show 0 < x / (2^27) by positivity)
  rw [log_div (by linarith) (by norm_num),log_pow] at h
  norm_num at h
  linarith only [hx,h,LogBounds.log_two_bounds.2]

theorem psi_le_large {B n : ℕ} (hB : 0 < B) (hU : B ≤ 62500) (hn : 100000000 ≤ n) :
    V n (cut B) ≤ 5/4 * ((n:ℝ)/B) := by
  let t := n / B
  have ht : 1600 ≤ t := (Nat.le_div_iff_mul_le hB).mpr (by omega)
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
  have ha := (mul_le_mul_of_nonneg_right (small_card (n:=n) (t:=t)) htL).trans
    (sqrt_log_1600 (show (1600:ℝ) ≤ t by exact_mod_cast ht))
  have hc : (t:ℝ) ≤ (n:ℝ)/B := Nat.cast_div_le
  unfold V
  linarith only [hc,theta_1045_nat t,hs,ha,Nat.cast_nonneg (α:=ℝ) t]

theorem big_floor_table {P M : Table} {T K B n : ℕ}
    (hn : 100000000 ≤ n) (hK : K < 62500)
    (hv : valid P = true) (hu : units P = units M)
    (h : upperCheck P M T K = true) (hb : T + remMax P ≤ B) :
    T * theta n ≤ sumF n P - sumF n M + B * (5/4 * ((n:ℝ)/(K+1))) := by
  have hV := V_mono n (upper_floors hv hu h hb)
  rw [V_add,V_add,V_mul,V_mul] at hV
  have ha := mul_le_mul_of_nonneg_left (theta_le_cut n) (Nat.cast_nonneg (α:=ℝ) T)
  have ht := mul_le_mul_of_nonneg_left (psi_le_large (Nat.succ_pos K) hK hn) (Nat.cast_nonneg (α:=ℝ) B)
  rw [Nat.cast_succ] at ht
  unfold sumF
  linarith only [ha,hV,ht]

theorem big_rate {P M : Table} {n T K B : ℕ} (hn : 100000000 ≤ n)
    (hK : K < 62500)
    (hp : valid P = true) (hm : valid M = true) (hu : units P = units M)
    (h : upperCheck P M T K = true) (hb : T + remMax P ≤ B) (hd : mass P ≤ mass M) :
    (T:ℝ) * theta n ≤
      (((logHigh M:ℝ) / 10000000000 - (logLow P:ℝ) / 10000000000) +
        ((mass P:ℝ)+mass M) / 5000000 + (5/4)*B/((K:ℝ)+1)) * n := by
  have ha := big_floor_table hn hK hp hu h hb
  have h₁ := (table_bounds (by omega : 216000 ≤ n) hp).2
  have h₂ := (table_bounds (by omega : 216000 ≤ n) hm).1
  rw [hu] at h₁
  have hlog := mul_le_mul_of_nonneg_left
    (log_100M (show (100000000:ℝ) ≤ n by exact_mod_cast hn))
    (show 0 ≤ (mass P:ℝ)+mass M by positivity)
  have hd' : (mass P:ℝ) ≤ mass M := by exact_mod_cast hd
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha, h₁, h₂, hlog, hd']

theorem log_4M {x : ℝ} (hx : 4000000 ≤ x) : log x ≤ x / 260000 := by
  have h := log_le_sub_one_of_pos (show 0 < x / (2^22) by positivity)
  rw [log_div (by linarith) (by norm_num),log_pow] at h
  norm_num at h
  linarith only [hx,h,LogBounds.log_two_bounds.2]

theorem medium_rate {P M : Table} {n T K B : ℕ} (hn : 4000000 ≤ n)
    (hp : valid P = true) (hm : valid M = true) (hu : units P = units M)
    (h : upperCheck P M T K = true) (hb : T + remMax P ≤ B) (hd : mass P ≤ mass M) :
    (T:ℝ) * theta n ≤
      (((logHigh M:ℝ) / 10000000000 - (logLow P:ℝ) / 10000000000) +
        ((mass P:ℝ)+mass M) / 260000 + 2*B/((K:ℝ)+1)) * n := by
  have ha := upper_floor_table hp hu h hb n
  have h₁ := (table_bounds (by omega : 216000 ≤ n) hp).2
  have h₂ := (table_bounds (by omega : 216000 ≤ n) hm).1
  rw [hu] at h₁
  have hlog := mul_le_mul_of_nonneg_left
    (log_4M (show (4000000:ℝ) ≤ n by exact_mod_cast hn))
    (show 0 ≤ (mass P:ℝ)+mass M by positivity)
  have hd' : (mass P:ℝ) ≤ mass M := by exact_mod_cast hd
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha, h₁, h₂, hlog, hd']

end Arratia.Cheb
