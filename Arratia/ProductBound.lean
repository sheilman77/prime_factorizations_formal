module

public import Arratia.ProductMoment
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def error (n q : ℕ) := if q ≤ 256 then log n + log q else (n:ℝ) * (tail (q-1)-tail q)

theorem log_256 : log (256:ℝ) ≤ 6 := by
  rw [show (256:ℝ) = 2^8 by norm_num, log_pow]
  norm_num
  linarith only [LogBounds.log_two_bounds.2]

theorem tail_first : tail 256 ≤ (1:ℝ)/32 := by
  norm_num [tail]
  linarith only [log_256]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem count_256 : (primesUpTo 256).card = 54 := by decide +kernel

theorem error_sum (n m : ℕ) (hm : 256 ≤ m) :
    (∑ q ∈ primesUpTo m, error n q) ≤
      54 * (log n + 6) + n * (tail 256 - tail m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hs : (∑ q ∈ primesUpTo 256, error n q) ≤ ∑ _q ∈ primesUpTo 256, (log n + 6) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hle,hp⟩ := mem_primesUpTo.mp hq
      rw [error,if_pos hle]
      exact add_le_add_right ((log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast hle : (q:ℝ) ≤ 256)).trans log_256) _
    simpa only [Finset.sum_const, count_256, nsmul_eq_mul, Nat.cast_ofNat,
      sub_self, mul_zero, add_zero] using hs
  | succ m hm ih =>
    have hs : (∑ q ∈ primesUpTo (m+1), error n q) =
      (∑ q ∈ primesUpTo m, error n q) + if (m+1).Prime then error n (m+1) else 0 := by
      simp only [primesUpTo,Finset.sum_filter,Finset.sum_range_succ]
    rw [hs]
    split
    · rw [error,if_neg (by omega : ¬m+1 ≤ 256),Nat.add_sub_cancel]
      linarith only [ih]
    · have ht := tail_mono (q:=m+1) (by omega)
      rw [Nat.add_sub_cancel] at ht
      linarith only [ih,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]

theorem compensated {n q : ℕ} (hle : q ≤ n) (hp : q.Prime) :
    (n:ℝ) * (log q/(q-1:ℝ)) ≤ (n.factorial.factorization q:ℝ) * log q +
      log q * envelope n q + error n q := by
  unfold error
  split
  · have hn := hp.pos.trans_le hle
    have hl := log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ q)
    have he := envelope_nonneg (by exact_mod_cast hn : (0:ℝ) < n)
      (by exact_mod_cast hle : (q:ℝ) ≤ n)
    linarith only [small_loss hn hp, mul_nonneg hl he]
  · exact large_loss hle hp

theorem large_log {n : ℕ} (hn : 16384 ≤ n) :
    55 * log n + 325 ≤ (53:ℝ)/1000 * n := by
  have hn' : (16384:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/16384)
  rw [log_div hn0.ne' (by norm_num)] at h
  have h16 : log (16384:ℝ) ≤ 971/100 := by
    rw [show (16384:ℝ) = 2^14 by norm_num,log_pow]
    norm_num
    linarith only [LogBounds.log_two_bounds.2]
  linarith only [h, h16, hn']

/-- Explicit first-moment estimate at thresholds n ≥ 16384.
The dependence on the constant in the upper Chebyshev bound is affine. -/
theorem moment_upper {C : ℝ} (hC : 0 ≤ C) (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ C*x)
    {n : ℕ} (hn : 16384 ≤ n) :
    moment (n+1) ≤ log n + C * log 2 - 915/1000 := by
  have hn0 : 0 < n := by omega
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn0 : (0:ℝ) < n)
  change (n:ℝ) * (∑ q ∈ primesUpTo n, log q/(q-1:ℝ)) ≤ _
  rw [Finset.mul_sum]
  have hs := Finset.sum_le_sum (s:=primesUpTo n)
    (fun q hq => compensated (mem_primesUpTo.mp hq).1 (mem_primesUpTo.mp hq).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,contributions] at hs
  have ht' := mul_le_mul_of_nonneg_left
    (sub_le_self (tail 256) (tail_nonneg hn0) |>.trans tail_first) hn'
  linarith only [hs,log_factorial n hn0,envelope_sum hC ht hn0,error_sum n n (by omega),
    ht',large_log hn, hn']

end
end Arratia.Product
