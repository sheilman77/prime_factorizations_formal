module

public import Arratia.Factorial
public import Arratia.LogBounds

@[expose] public section

/-!
# Controlling the floor loss using a decreasing envelope

The deficit in replacing floor(n/q) by n/q is at most min(1,n/q−1)
for q ≤ n. Partial summation against theta bounds its total by
C n log 2 whenever theta(x) ≤ C x.
-/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def envelope (N x : ℝ) := if 2*x ≤ N then 1 else N/x - 1
def remainder (N x : ℝ) := if 2*x ≤ N then 0 else N * log (2*x / N)

theorem envelope_nonneg {N x : ℝ} (hN : 0 < N) (hle : x ≤ N) :
    0 ≤ envelope N x := by
  unfold envelope
  split
  · norm_num
  · exact sub_nonneg.mpr ((one_le_div (by linarith : 0 < x)).mpr hle)

theorem inverse_log_lower {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ log x := by
  have := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at this
  linarith

theorem envelope_step {N x y : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hxy : x < y) :
    envelope N y ≤ envelope N x ∧
    x * (envelope N x - envelope N y) ≤ remainder N y - remainder N x := by
  have hy := hx.trans_lt hxy
  by_cases h2y : 2*y ≤ N
  · have h2x : 2*x ≤ N := by linarith
    simp [envelope,remainder,h2x,h2y]
  by_cases h2x : 2*x ≤ N
  · simp only [envelope,remainder,if_neg h2y,if_pos h2x,sub_zero]
    have he : N / y ≤ 2 := (div_le_iff₀ hy).mpr (le_of_not_ge h2y)
    refine ⟨by linarith,?_⟩
    have h := mul_le_mul_of_nonneg_left
      (inverse_log_lower (by positivity : 0 < 2*y/N)) hN.le
    rw [inv_div] at h
    calc
      _ ≤ N/2 * (1 - (N/y - 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = N * (1 - N/(2*y)) := by ring
      _ ≤ _ := h
  simp only [envelope,remainder,if_neg h2y,if_neg h2x]
  have hx0 : 0 < x := by linarith
  refine ⟨sub_le_sub_right (div_le_div_of_nonneg_left hN.le hx0 hxy.le) _,?_⟩
  have h := mul_le_mul_of_nonneg_left
    (inverse_log_lower (show 0 < y/x by positivity)) hN.le
  rw [inv_div, log_div hy.ne' hx0.ne'] at h
  rw [log_div (by positivity) hN.ne', log_div (by positivity) hN.ne',
    log_mul (by norm_num) hy.ne', log_mul (by norm_num) hx0.ne']
  calc
    _ = N * (1 - x/y) := by field_simp; ring
    _ ≤ _ := h.trans_eq (by ring)

def truncated (N : ℝ) (m : ℕ) :=
  ∑ q ∈ primesUpTo m, log q * envelope N q

theorem truncated_step (N : ℝ) (m : ℕ) :
    truncated N (m+1) = truncated N m +
      (theta (m+1:ℕ) - theta m) * envelope N (m+1:ℕ) := by
  simp only [truncated,theta, Nat.floor_natCast,primesUpTo,
    Finset.sum_filter,Finset.sum_range_succ]
  split_ifs <;> ring

theorem floor_abel {C N : ℝ} (hC : 0 ≤ C)
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ C*x) (hN : 0 < N) (m : ℕ) :
    truncated N m ≤ theta m * envelope N m + C * remainder N m := by
  induction m with
  | zero =>
    have h : primesUpTo 0 = ∅ := by decide
    simp [truncated,theta,h,remainder,hN.le]
  | succ m ih =>
    have hx : (m : ℝ) < (m+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
    obtain ⟨he,hr⟩ := envelope_step hN (Nat.cast_nonneg m) hx
    have hg := mul_le_mul_of_nonneg_right (ht m (Nat.cast_nonneg _)) (sub_nonneg.mpr he)
    rw [truncated_step]
    linarith only [ih, hg, mul_le_mul_of_nonneg_left hr hC]

theorem envelope_sum {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ C*x) {n : ℕ} (hn : 0 < n) :
    (∑ q ∈ primesUpTo n, log q * envelope n q) ≤ C * (n * log 2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : ¬2*(n:ℝ) ≤ n := by linarith
  simpa only [truncated,envelope,remainder,if_neg h2,div_self hn'.ne',sub_self,mul_zero,
    zero_add,mul_div_cancel_right₀ _ hn'.ne'] using floor_abel hC ht hn' n

theorem floor_compensation {n q : ℕ} (hle : q ≤ n) (hp : q.Prime) :
    (n:ℝ) / q ≤ (n.factorial.factorization q:ℝ) + envelope n q := by
  have hu : n / q ≤ n.factorial.factorization q := by
    rw [Nat.factorization_factorial hp (show Nat.log q n < Nat.log q n + 2 by omega)]
    simpa only [pow_one] using
      Finset.single_le_sum (f := fun i : ℕ => n / q ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (Nat.log q n + 2) by simp)
  unfold envelope
  split
  · have hdiv : n ≤ q * (n.factorial.factorization q + 1) := by
      have h := Nat.div_add_mod n q
      have hmod := Nat.mod_lt n hp.pos
      rw [Nat.mul_add, Nat.mul_one]
      exact le_trans (by omega : n ≤ q * (n / q) + q)
        (Nat.add_le_add_right (Nat.mul_le_mul_left q hu) _)
    rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < q),mul_comm]
    exact_mod_cast hdiv
  · have hu' : (1:ℝ) ≤ n.factorial.factorization q :=
      by exact_mod_cast (Nat.div_pos hle hp.pos).trans_le hu
    linarith

end
end Arratia.Product
