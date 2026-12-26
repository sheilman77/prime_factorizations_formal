module

public import Arratia.ChebLogs
public import Arratia.ChebStirling

@[expose] public section

/-!
# Explicit lower estimates for the prime count

The period-thirty Chebyshev expression has coefficient at most one
at every prime power. Each prime contributes at most log n.
-/

namespace Arratia.Cheb
open Arithmetic Real

/-- A weight bounded by one on positive integers contributes at most log n
per prime, since only powers through n can occur. -/
theorem V_le_count {f : ℕ → ℝ} (n : ℕ) (h0 : f 0 = 0) (h1 : ∀ k, f k ≤ 1) :
    V n f ≤ (primeCount n:ℝ) * log n := by
  rw [primeCount, Nat.floor_natCast, ← nsmul_eq_mul, ← Finset.sum_const, V]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hqn,hp⟩ := mem_primesUpTo.mp hq
  have hn := hp.pos.trans_le hqn
  let I := Finset.Ico 1 (n+1)
  let J := Finset.Ico 1 (Nat.log q n + 1)
  have hs : J ⊆ I := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
    have := Nat.log_le_self q n
    exact Finset.mem_Ico.mpr ⟨hi₁,by omega⟩
  have he : (∑ i ∈ J, f (n/q^i)) = ∑ i ∈ I, f (n/q^i) := by
    apply Finset.sum_subset hs
    intro i hi hnJ
    have hgt : n < q ^ i := by
      by_contra! hh
      exact hnJ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
        Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hh)⟩)
    rw [Nat.div_eq_of_lt hgt,h0]
  have hlog := log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log q n) :
    (0:ℝ) < (q:ℝ) ^ (Nat.log q n))
    (by exact_mod_cast Nat.pow_log_le_self q hn.ne' : (q:ℝ) ^ (Nat.log q n) ≤ n)
  rw [log_pow] at hlog
  apply le_trans _ hlog
  apply mul_le_mul_of_nonneg_right _ (theta_log_nonneg hp)
  rw [← he]
  apply le_trans (Finset.sum_le_sum fun i (_ : i ∈ J) => h1 (n/q^i))
  simp [J]

def pos30 (k : ℕ) := k + k/30
def neg30 (k : ℕ) := k/2 + k/3 + k/5

theorem small30 : ∀ k : Fin 30, pos30 k ≤ neg30 k + 1 := by decide +kernel

theorem le30 (k : ℕ) : pos30 k ≤ neg30 k + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 30
    · exact small30 ⟨k,hk⟩
    have hi := ih (k-30) (by omega)
    have hs (j : ℕ) : pos30 (j+30) = pos30 j + 31 ∧ neg30 (j+30) = neg30 j + 31 := by
      unfold pos30 neg30
      have h30 : (j+30)/30 = j/30 + 1 := Nat.add_mul_div_left j 1 (by decide : 0 < 30)
      have h2 : (j+30)/2 = j/2 + 15 := Nat.add_mul_div_left j 15 (by decide : 0 < 2)
      have h3 : (j+30)/3 = j/3 + 10 := Nat.add_mul_div_left j 10 (by decide : 0 < 3)
      have h5 : (j+30)/5 = j/5 + 6 := Nat.add_mul_div_left j 6 (by decide : 0 < 5)
      omega
    obtain ⟨h₁,h₂⟩ := hs (k-30)
    rw [Nat.sub_add_cancel (by omega : 30 ≤ k)] at h₁ h₂
    omega

noncomputable def lowerWeight (k : ℕ) :=
  floorFun 1 k + floorFun 30 k - (floorFun 2 k + floorFun 3 k + floorFun 5 k)

theorem lowerWeight_le (k : ℕ) : lowerWeight k ≤ 1 := by
  have he : lowerWeight k = (pos30 k:ℝ) - neg30 k := by
    simp [lowerWeight,pos30,neg30,floorFun]
  rw [he,sub_le_iff_le_add,add_comm]
  exact_mod_cast le30 k

theorem V_lower (n : ℕ) : V n lowerWeight =
    F (n/1) + F (n/30) - (F (n/2) + F (n/3) + F (n/5)) := by
  simp only [F_div, V, lowerWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul]

theorem lower_floor_estimate {n : ℕ} (h : 30 ≤ n) :
    lowerConstant * n - 5 * log n - 1 ≤ V n lowerWeight := by
  rw [V_lower]
  have h1 := (stirling_div (by decide : 0 < 1) (by omega : 1 ≤ n)).1
  have h30 := (stirling_div (by decide : 0 < 30) h).1
  have h2 := (stirling_div (by decide : 0 < 2) (by omega : 2 ≤ n)).2
  have h3 := (stirling_div (by decide : 0 < 3) (by omega : 3 ≤ n)).2
  have h5 := (stirling_div (by decide : 0 < 5) (by omega : 5 ≤ n)).2
  refine le_trans (le_of_eq ?_) (sub_le_sub (add_le_add h1 h30) (add_le_add (add_le_add h2 h3) h5))
  simp only [Nat.cast_ofNat, Nat.cast_one, log_one, lowerConstant]
  ring

theorem log_million {x : ℝ} (hx : 1000000 ≤ x) : log x ≤ x / 60000 := by
  have h := log_le_sub_one_of_pos (show 0 < x / (2^20) by positivity)
  rw [log_div (by linarith) (by norm_num),log_pow] at h
  norm_num at h
  linarith only [hx,h,LogBounds.log_two_bounds.2]

theorem pi_log_lower {m : ℕ} (hm : 1000000 ≤ m) :
    (9211:ℝ)/10000*m ≤ (primeCount m:ℝ) * log m := by
  have hf := lower_floor_estimate (by omega : 30 ≤ m)
  have hv := V_le_count (f:=lowerWeight) m (by simp [lowerWeight,floorFun]) lowerWeight_le
  have hc := mul_le_mul_of_nonneg_right lowerConstant_ge (Nat.cast_nonneg (α:=ℝ) m)
  have hm' : (1000000:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hf,hv,hc,hm',log_million hm']

theorem pi_lower {m : ℕ} (hm : 100000000^2 ≤ m) :
    (92:ℝ)/100*m/log m ≤ primeCount m := by
  apply (div_le_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < m) : (1:ℝ) < m))).mpr
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (pi_log_lower (m:=m) (by omega))

end Arratia.Cheb
