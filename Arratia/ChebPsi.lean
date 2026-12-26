module

public import Arratia.ChebPi
public import Arratia.ChebLower

@[expose] public section

/-!
# A uniform estimate for prime powers in the tail of a floor sum

For B positive, V n (cut B) is Chebyshev's psi at floor(n/B).
The bound 2n/B follows from the theta estimate and the elementary
observation that an additional prime power needs a prime at most sqrt(n/B).
-/

namespace Arratia.Cheb
open Arithmetic Real

noncomputable def cut (B k : ℕ) : ℝ := if B ≤ k then 1 else 0

theorem theta_le_cut (n : ℕ) : theta n ≤ V n (cut 1) := by
  rw [theta_nat,V]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hqn,hp⟩ := mem_primesUpTo.mp hq
  have hn := hp.pos.trans_le hqn
  have hq1 : (1:ℕ) ∈ Finset.Ico 1 (n+1) := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hcut : cut 1 (n / q^1) = 1 := by simp [cut,hp.ne_zero,hqn]
  apply le_mul_of_one_le_left (theta_log_nonneg hp)
  rw [← hcut]
  exact Finset.single_le_sum (f:=fun i => cut 1 (n / q^i))
    (fun _ _ => by dsimp [cut]; split <;> norm_num) hq1

theorem cut_le_pi (n : ℕ) : V n (cut 1) ≤ (primeCount n:ℝ) * log n :=
  V_le_count n (by simp [cut]) (fun _ => by unfold cut; split <;> norm_num)

theorem cut_criterion {B q : ℕ} (hB : 0 < B) (hq : 0 < q) (n i : ℕ) :
    B ≤ n/q^i ↔ q^i ≤ n/B := by
  rw [Nat.le_div_iff_mul_le (pow_pos hq i),Nat.le_div_iff_mul_le hB,mul_comm]

theorem cut_sum_le {B q n : ℕ} (hB : 0 < B) (hq : q.Prime) :
    (∑ i ∈ Finset.Ico 1 (n+1), cut B (n/q^i)) ≤ (Nat.log q (n/B):ℝ) := by
  let I := Finset.Ico 1 (n+1)
  let J := Finset.Ico 1 (Nat.log q (n/B)+1)
  have hs : J ⊆ I := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
    have := (Nat.log_le_self q (n/B)).trans (Nat.div_le_self n B)
    exact Finset.mem_Ico.mpr ⟨hi₁,by omega⟩
  have he : (∑ i ∈ J, cut B (n/q^i)) = ∑ i ∈ I, cut B (n/q^i) := by
    apply Finset.sum_subset hs
    intro i hi hnJ
    have hgt : n/B < q ^ i := by
      by_contra! hh
      exact hnJ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
        Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq.one_lt hh)⟩)
    rw [cut, if_neg (mt (cut_criterion hB hq.pos n i).mp (not_le.mpr hgt))]
  rw [← he]
  apply le_trans (Finset.sum_le_sum fun i (_ : i ∈ J) =>
    show cut B (n/q^i) ≤ 1 by unfold cut; split <;> norm_num)
  simp [J]

theorem power_log_le {q t : ℕ} (hq : q.Prime) :
    (Nat.log q t:ℝ) * log q ≤
      (if q ≤ t then log q else 0) +
      (if (q:ℝ) ≤ sqrt t then log t else 0) := by
  have hqL := theta_log_nonneg hq
  by_cases ht : t = 0
  · subst t
    simp [hq.ne_zero]
  have hqpow := Nat.pow_log_le_self q ht
  have htp : 0 < t := Nat.pos_of_ne_zero ht
  have htL := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast htp)
  by_cases h2 : (q:ℝ) ≤ sqrt t
  · rw [if_pos h2]
    have hs := log_le_log (by exact_mod_cast pow_pos hq.pos (Nat.log q t) :
      (0:ℝ) < (q:ℝ) ^ (Nat.log q t))
      (by exact_mod_cast hqpow : (q:ℝ) ^ (Nat.log q t) ≤ t)
    rw [log_pow] at hs
    exact hs.trans (le_add_of_nonneg_left (by split <;> simp [hqL]))
  rw [if_neg h2,add_zero]
  by_cases hqt : q ≤ t
  · rw [if_pos hqt]
    have hlt : Nat.log q t ≤ 1 := by
      by_contra! hl
      have hle : q^2 ≤ t := (Nat.pow_le_pow_right hq.pos hl).trans hqpow
      exact h2 ((Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hle))
    exact mul_le_of_le_one_left hqL (by exact_mod_cast hlt)
  rw [if_neg hqt]
  have hz : Nat.log q t = 0 := by
    by_contra! hh
    have hle : q^1 ≤ t := (Nat.pow_le_pow_right hq.pos (Nat.pos_of_ne_zero hh)).trans hqpow
    exact hqt (by simpa using hle)
  simp [hz]

theorem small_card {t n : ℕ} :
    (((primesUpTo n).filter (fun q : ℕ => (q:ℝ) ≤ sqrt t)).card:ℝ) ≤ sqrt t := by
  apply le_trans _ (Nat.floor_le (sqrt_nonneg (t:ℝ)))
  have h : ((primesUpTo n).filter (fun q : ℕ => (q:ℝ) ≤ sqrt t)).card ≤ ⌊sqrt t⌋₊ := by
    calc
      _ ≤ (Finset.Icc 1 ⌊sqrt t⌋₊).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hu).2.one_le,Nat.le_floor hl⟩
      _ = _ := by simp
  exact_mod_cast h

theorem sqrt_log_general {x : ℝ} (hx : 0 ≤ x) : sqrt x * log x ≤ 9/10 * x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hs := sqrt_pos.mpr h
  have hl := log_le_sub_one_of_pos (show 0 < sqrt x / (5/2) by positivity)
  rw [log_div hs.ne' (by norm_num),log_sqrt hx,log_div (by norm_num) (by norm_num)] at hl
  have hu : log x ≤ 9/10 * sqrt x := by
    linarith only [hl,hs,log_five.2,log_two.1]
  have hr := mul_le_mul_of_nonneg_left hu hs.le
  rwa [mul_left_comm, mul_self_sqrt hx] at hr

theorem psi_le {B : ℕ} (hB : 0 < B) (n : ℕ) : V n (cut B) ≤ 2 * ((n:ℝ)/B) := by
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
  have ha := (mul_le_mul_of_nonneg_right (small_card (n:=n) (t:=t)) htL).trans
    (sqrt_log_general (Nat.cast_nonneg _))
  have hc : (t:ℝ) ≤ (n:ℝ)/B := Nat.cast_div_le
  unfold V
  linarith only [hc,theta_upper_nat t,hs,ha,Nat.cast_nonneg (α:=ℝ) t]

end Arratia.Cheb
