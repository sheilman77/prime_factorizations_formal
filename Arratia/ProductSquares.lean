module

public import Arratia.ProductSmooth

@[expose] public section

/-!
# A quadratic majorant for the smoothed floor error

For z=q/n in (0,1] the exact loss divided by n² is at most
1/2−z/6 + z²·r(1−r)(1/2−r)/3, where r is the fractional part
of 1/z. Its cubic error is at most z²/48.
-/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def above (k i : ℕ) : ℝ := if k < i then 1 else 0

theorem prefix_above (n k : ℕ) : prefixSum n (above k) = ((n-k:ℕ):ℝ) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_succ,ih,above]
    split
    · have he : n+1-k=n-k+1 := by omega
      rw [he,Nat.cast_succ]
    · rw [show n+1-k = 0 by omega,show n-k = 0 by omega,add_zero]

theorem smooth_above (n k : ℕ) :
    ((n-k:ℕ):ℝ)^2 ≤ smooth n (above k) := by
  unfold smooth
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_succ,mul_add,prefix_above]
    by_cases hk : k ≤ n
    · rw [show n+1-k = n-k+1 by omega,Nat.cast_succ]
      linarith only [ih]
    · rw [show n+1-k = 0 by omega]
      rw [show n-k = 0 by omega] at ih
      simpa using ih

theorem valuation_floor {q : ℕ} (hp : q.Prime) (i : ℕ) :
    i / q ≤ i.factorial.factorization q := by
  rw [Nat.factorization_factorial hp (show Nat.log q i < Nat.log q i + 2 by omega)]
  simpa only [pow_one] using
    Finset.single_le_sum (f := fun j : ℕ => i / q ^ j) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Finset.Ico 1 (Nat.log q i + 2) by simp)

theorem valuation_below {q : ℕ} (hp : q.Prime) (n i : ℕ) :
    (∑ j ∈ Finset.range (n/q), above ((j+1)*q) i) ≤ valuation q i := by
  rw [valuation]
  simp only [above,Finset.sum_boole]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (valuation_floor hp i)
  rw [← Finset.card_range (i/q)]
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_range.mpr ((Nat.le_div_iff_mul_le hp.pos).mpr
    (Finset.mem_filter.mp hj).2.le)

theorem smooth_valuation {q : ℕ} (hp : q.Prime) (n : ℕ) :
    prefixSum (n/q) (fun j => ((n:ℝ)-j*(q:ℝ))^2) ≤ smooth n (valuation q) := by
  refine le_trans ?_ (smooth_mono (n:=n) (fun i _ _ => valuation_below hp n i))
  rw [smooth_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle := (Nat.le_div_iff_mul_le hp.pos).mp
    (show j+1 ≤ n/q from Finset.mem_range.mp hj)
  have hs := smooth_above n ((j+1)*q)
  rw [Nat.cast_sub hle,Nat.cast_mul] at hs
  exact hs

theorem squares_sum (x y : ℝ) (m : ℕ) :
    prefixSum m (fun j => (x-j*y)^2) =
      m*x^2 - m*((m:ℝ)+1)*x*y + m*((m:ℝ)+1)*(2*m+1)*y^2/6 := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih =>
    rw [prefixSum_succ,ih,Nat.cast_succ]
    ring

def lossFirst (x y : ℝ) := x^2/2 - x*y/6 + y^2/48
def lossLast (x y : ℝ) := x^3/3/y - (x-y)^2
def ceilingLoss (x y : ℝ) := if 2*y ≤ x then lossFirst x y else lossLast x y

theorem cubic_error {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r*(1-r)*(1/2-r)/3 ≤ 1/48 := by
  rcases le_total r (1/2) with h|h
  · linarith only [sq_nonneg (r-1/4),
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)]
  · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (sub_nonneg.mpr hr'))
      (sub_nonpos.mpr h)
    linarith only [this]

theorem squares_error {x y : ℝ} (hy : 0 < y) {m : ℕ}
    (hx : (m:ℝ)*y ≤ x) (hx' : x ≤ ((m:ℝ)+1)*y) :
    x^3/3 / y ≤ prefixSum m (fun j => (x-j*y)^2) + lossFirst x y := by
  have hr : 0 ≤ x/y - m := sub_nonneg.mpr ((le_div_iff₀ hy).mpr hx)
  have hr' : x/y - m ≤ 1 := by linarith only [(div_le_iff₀ hy).mpr hx']
  have he' := mul_le_mul_of_nonneg_left (cubic_error hr hr') (sq_nonneg y)
  rw [squares_sum,lossFirst]
  field_simp at he' ⊢
  linarith only [he']

theorem smooth_first {n q : ℕ} (hq : q ≤ n) (hp : q.Prime) :
    (n:ℝ)^3/3 / q ≤ smooth n (valuation q) + ceilingLoss n q := by
  refine le_trans ?_ (add_le_add_left (smooth_valuation hp n) _)
  unfold ceilingLoss
  split
  · apply squares_error (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.div_mul_le_self n q)
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (n/q))).le
  · have ht : ((n:ℝ)-q)^2 ≤ prefixSum (n/q) (fun j => ((n:ℝ)-j*(q:ℝ))^2) := by
      simpa only [prefixSum, Nat.zero_add, Nat.cast_one, one_mul] using
        Finset.single_le_sum (f := fun i : ℕ => ((n:ℝ)-(i+1:ℕ)*(q:ℝ))^2)
          (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.div_pos hq hp.pos))
    unfold lossLast
    linarith only [ht]

end
end Arratia.Product
