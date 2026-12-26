module

public import Arratia.ProductLog
public import Arratia.GridLow

@[expose] public section

/-! A finite lower bound for the initial Chebyshev sum. -/

namespace Arratia.Product
open Arithmetic Real Scan

def Below (q t : ℕ) : Prop := (t:ℝ) ≤ scale * thetaBelow q

def check (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, t => decide (t = u)
  | k+1, q, t =>
    if Nat.gcd (table (min q Grid.bound)).2 q = 1 then
      check u k (q+1) (t+lowerLog q)
    else check u k (q+1) t

theorem check_sound (k q t : ℕ) {u : ℕ} (hq : 2 ≤ q) (hmax : q + k ≤ Grid.bound^2)
    (h : check u k q t = true) : Below q t → Below (q+k) u := by
  induction k generalizing q t with
  | zero =>
    simp only [check,decide_eq_true_eq] at h
    subst u
    exact id
  | succ k ih =>
    rw [check] at h
    simp only [Grid.trial hq (by omega)] at h
    intro hv
    rw [show q + (k+1) = q+1+k by omega]
    have hq' : 2 ≤ q+1 := by omega
    have hm : q+1+k ≤ Grid.bound^2 := by omega
    by_cases hp : q.Prime
    · rw [if_pos hp] at h
      apply ih _ _ hq' hm h
      simp only [Below,Nat.cast_add,thetaBelow,primesBelow,Finset.sum_filter,
        Finset.sum_range_succ,if_pos hp,mul_add]
      simp only [Below,thetaBelow,primesBelow,Finset.sum_filter] at hv
      exact add_le_add hv (logs hp.pos).1
    · rw [if_neg hp] at h
      apply ih _ _ hq' hm h
      simpa only [Below,thetaBelow,primesBelow,Finset.sum_filter,
        Finset.sum_range_succ,if_neg hp,add_zero] using hv

end Arratia.Product
