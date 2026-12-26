module

public import Arratia.ProductIntegral

@[expose] public section

/-! A weighted bound for the contribution of prime powers to log-factorials. -/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def weightedLoss (x : ℝ) (m : ℕ) := ∑ q ∈ primesUpTo m, log q * ceilingLoss x q

theorem weightedLoss_succ (x : ℝ) (m : ℕ) :
    weightedLoss x (m+1) = weightedLoss x m +
      (theta (m+1:ℕ) - theta m) * ceilingLoss x (m+1:ℕ) := by
  simp only [weightedLoss,theta,Nat.floor_natCast,primesUpTo,
    Finset.sum_filter,Finset.sum_range_succ]
  split_ifs <;> ring

theorem weightedLoss_bound {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ m : ℕ, theta m ≤ C*m) {x : ℝ} (hx : 0 < x) (m : ℕ) (hm : (m:ℝ) ≤ x) :
    weightedLoss x m + (C*m-theta m) * ceilingLoss x m ≤ C * area x m := by
  induction m with
  | zero =>
    have h : primesUpTo 0 = ∅ := by decide
    simp [weightedLoss,area,areaFirst,theta,h,hx.le]
  | succ m ih =>
    have he : (m:ℝ) + 1 = (m+1:ℕ) := by simp
    have hle : (m:ℝ) ≤ (m+1:ℕ) := by rw [← he]; linarith
    obtain ⟨ha,hb⟩ := area_step hx (Nat.cast_nonneg m) hle hm
    have hh := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (ht m))
    rw [weightedLoss_succ]
    linarith only [ih (hle.trans hm),hh,mul_le_mul_of_nonneg_left hb hC]

theorem weightedLoss_total {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ m : ℕ, theta m ≤ C*m) {n : ℕ} (hn : 0 < n) :
    weightedLoss n n ≤ C * (4195/10000*n^3) := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area_total hx) hC)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ht n))
    (ceiling_nonneg hx hx.le le_rfl))).trans (weightedLoss_bound hC ht hx n le_rfl)

def smoothError (n q : ℕ) : ℝ :=
  if q ≤ 4096 then n * ((n:ℝ)+1) * (log n + log q)
  else (n:ℝ)^3/3 * (tail (q-1) - tail q)

theorem smooth_small {n q : ℕ} (_hn : 0 < n) (hp : q.Prime) :
    (n:ℝ)^3/3 * (log q / (q-1:ℝ)) ≤
      smooth n (valuation q) * log q + n * ((n:ℝ)+1) * (log n + log q) := by
  have hs := smooth_mono (n:=n)
    (f:=fun j => j * (log q/(q-1:ℝ))) (g:=fun j => valuation q j * log q + (log n+log q))
    (fun j hj hjn => by
      unfold valuation
      linarith only [small_loss hj hp,log_le_log (by exact_mod_cast hj : 0 < (j:ℝ))
        (by exact_mod_cast hjn : (j:ℝ) ≤ n)])
  rw [smooth_add,smooth_mul_right,smooth_mul_right,smooth_const,smooth_linear] at hs
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  exact le_trans (mul_le_mul_of_nonneg_right (by
    linarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n])
    (div_nonneg (log_nonneg hq.le) (sub_nonneg.mpr hq.le))) hs

theorem smooth_compensated {n q : ℕ} (hq : q ≤ n) (hp : q.Prime) :
    (n:ℝ)^3/3 * (log q / (q-1:ℝ)) ≤
      smooth n (valuation q) * log q + log q * ceilingLoss n q + smoothError n q := by
  have hl := log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ q)
  unfold smoothError
  split
  · have hn := hp.pos.trans_le hq
    have he := ceiling_nonneg (by exact_mod_cast hn : (0:ℝ) < n) (Nat.cast_nonneg q)
      (by exact_mod_cast hq)
    linarith only [smooth_small hn hp,mul_nonneg hl he]
  · have hs := mul_le_mul_of_nonneg_right (smooth_first hq hp) hl
    have ht := mul_le_mul_of_nonneg_left (tail_step hp.one_lt) (show 0 ≤ (n:ℝ)^3/3 by positivity)
    simp only [div_eq_mul_inv] at hs ht ⊢
    linarith only [hs,ht]

end
end Arratia.Product
