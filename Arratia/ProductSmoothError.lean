module

public import Arratia.ProductSmoothBound

@[expose] public section

/-! # Explicit bounds for the remainder of the weighted factorial formula -/

namespace Arratia.Product
open Arithmetic Real

theorem log_4096 : log (4096:ℝ) ≤ 9 := by
  rw [show (4096:ℝ) = 2^12 by norm_num,log_pow]
  norm_num
  linarith only [LogBounds.log_two_bounds.2]

theorem tail_4096 : tail 4096 ≤ (27:ℝ)/10000 := by
  norm_num [tail]
  linarith only [log_4096]

theorem card_4096 (ht : theta 4096 ≤ 4200) : ((primesUpTo 4096).card:ℝ) ≤ 900 := by
  have hs : (∑ _q ∈ primesUpTo 4096, (5:ℝ)) ≤
      ∑ q ∈ primesUpTo 4096, (log q + (if q ≤ 256 then 5 else 0)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hp := (mem_primesUpTo.mp hq).2
    split
    · linarith only [log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ q)]
    · have hle := log_le_log (by norm_num : (0:ℝ) < 2^8) (by
        exact_mod_cast (show 2^8 ≤ q by omega) : (2:ℝ)^8 ≤ q)
      rw [log_pow] at hle
      norm_num at hle
      linarith only [hle,LogBounds.log_two_bounds.1]
  have hsub : {q ∈ primesUpTo 4096 | q ≤ 256} = primesUpTo 256 := by
    ext q
    simp only [Finset.mem_filter,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (by decide),h.2⟩,h.1⟩⟩
  have htheta : (∑ q ∈ primesUpTo 4096, log q) = theta 4096 := by
    simp [theta]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,hsub,htheta,Finset.sum_const,
    Finset.sum_const,count_256] at hs
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [ht,hs]

theorem smoothError_sum (ht : theta 4096 ≤ 4200) (n m : ℕ)
    (hm : 4096 ≤ m) (hn : 0 < n) :
    (∑ q ∈ primesUpTo m, smoothError n q) ≤
      900 * (n * ((n:ℝ)+1) * (log n + 9)) + (n:ℝ)^3/3 * (tail 4096 - tail m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hs : (∑ q ∈ primesUpTo 4096, smoothError n q) ≤
        ∑ _q ∈ primesUpTo 4096, n * ((n:ℝ)+1) * (log n + 9) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hle,hp⟩ := mem_primesUpTo.mp hq
      rw [smoothError,if_pos hle]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_right ((log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast hle : (q:ℝ) ≤ 4096)).trans log_4096) _
    rw [Finset.sum_const,nsmul_eq_mul] at hs
    rw [sub_self,mul_zero,add_zero]
    have hl := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
    exact hs.trans (mul_le_mul_of_nonneg_right (card_4096 ht) (by positivity))
  | succ m hm ih =>
    have hs : (∑ q ∈ primesUpTo (m+1), smoothError n q) =
        (∑ q ∈ primesUpTo m, smoothError n q) +
          if (m+1).Prime then smoothError n (m+1) else 0 := by
      simp only [primesUpTo,Finset.sum_filter,Finset.sum_range_succ]
    rw [hs]
    split
    · rw [smoothError,if_neg (by omega : ¬m+1 ≤ 4096),Nat.add_sub_cancel]
      linarith only [ih]
    · have ht' := tail_mono (q:=m+1) (by omega)
      rw [Nat.add_sub_cancel] at ht'
      linarith only [ih,mul_le_mul_of_nonneg_left ht' (show 0 ≤ (n:ℝ)^3/3 by positivity)]

theorem log_huge {x : ℝ} (hx : 100000000 ≤ x) : log x ≤ 2*x/10000000 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/2^26)
  rw [log_div (by linarith) (by positivity),log_pow] at h
  norm_num at h
  linarith only [h, hx, LogBounds.log_two_bounds.2]

theorem smooth_other {x : ℝ} (hx : 100000000 ≤ x) :
    6*x^2 * log x + 4*x^2 + 900 * (x * (x+1) * (log x + 9)) ≤ x^3/3000 := by
  have hx' : 0 < x := by linarith
  have hl := log_huge hx
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg x),
    mul_le_mul_of_nonneg_left hl hx'.le,mul_le_mul_of_nonneg_left hx (sq_nonneg x),
    mul_le_mul_of_nonneg_left hx hx'.le, sq_nonneg x]

end Arratia.Product
