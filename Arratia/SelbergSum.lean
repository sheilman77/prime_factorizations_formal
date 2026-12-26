module

public import Arratia.Selberg
public import Arratia.LogBounds

@[expose] public section

/-!
# Estimating the finite Rankin product

A summation by parts against Chebyshev's theta function bounds the
weighted prime sums at each of five equally spaced exponents. The
trapezoidal upper bound for the exponential then bounds the Rankin
product without a separate input on the sum of log p / p.
-/

namespace Arratia.Selberg

open Arithmetic Finset Real
noncomputable section

/-- Elementary convexity estimate proved from the exponential tangent. -/
theorem exp_chord {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (a : ℝ) :
    exp (s * a) ≤ 1 - s + s * exp a := by
  have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(s*a))) (exp_pos (s*a)).le
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-s*a)) (exp_pos (s*a)).le
  rw [← Real.exp_add, neg_add_cancel, exp_zero] at h₀
  rw [← Real.exp_add, sub_add_cancel] at h₁
  have ha := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs')
  have hb := mul_le_mul_of_nonneg_left h₁ hs
  linarith only [ha,hb]

def kernel (x s : ℝ) := power x s / x

def primitive (x s : ℝ) := if s = 0 then log x else (power x s - 1) / s

theorem kernel_antitone {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : s ≤ 1) :
    kernel y s ≤ kernel x s := by
  have hy := hx.trans_le hxy
  have he (u : ℝ) (hu : 0 < u) : kernel u s = exp ((s - 1) * log u) := by
    unfold kernel power
    rw [sub_mul, one_mul, exp_sub, exp_log hu]
  rw [he x hx, he y hy, exp_le_exp]
  exact mul_le_mul_of_nonpos_left (log_le_log hx hxy) (sub_nonpos.mpr hs)

theorem kernel_primitive_step {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    kernel (x + 1) s ≤ primitive (x + 1) s - primitive x s := by
  have hp := add_pos hx zero_lt_one
  by_cases hs0 : s = 0
  · subst s
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hp)
    rw [Real.log_div hx.ne' hp.ne'] at hlog
    have he : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp; ring
    simp only [kernel, power, primitive, zero_mul, exp_zero, if_true]
    linarith
  · have hc := exp_chord hs hs' (log x - log (x + 1))
    rw [mul_sub, exp_sub, exp_sub, exp_log hx, exp_log hp] at hc
    have h := (div_le_iff₀ (exp_pos _)).mp hc
    simp only [kernel, primitive, hs0, if_false, power]
    rw [← sub_div, le_div_iff₀ (lt_of_le_of_ne hs (Ne.symm hs0))]
    have he : s * (x / (x + 1)) * exp (s * log (x + 1)) =
        s * exp (s * log (x + 1)) - exp (s * log (x + 1)) / (x + 1) * s := by
      field_simp
      ring
    rw [add_mul, he] at h
    linarith only [h]

def primeSum (n : ℕ) (s : ℝ) : ℝ :=
  ∑ q ∈ primesUpTo n, log q * kernel q s

theorem count_succ (n : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ primesUpTo (n+1), f q) =
      (∑ q ∈ primesUpTo n, f q) + if (n+1).Prime then f (n+1) else 0 := by
  simp only [primesUpTo, sum_filter, sum_range_succ]

theorem primeSum_succ (n : ℕ) (s : ℝ) :
    primeSum (n+1) s = primeSum n s +
      (theta ((n : ℝ) + 1) - theta n) * kernel (n + 1) s := by
  rw [← Nat.cast_succ, theta, theta, Nat.floor_natCast, Nat.floor_natCast,
    primeSum, primeSum, count_succ, count_succ]
  split <;> ring

theorem primeSum_abel {C : ℝ} (hC : 0 ≤ C)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ C * y)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    primeSum n s + (C * n - theta n) * kernel n s ≤ C * (1 + primitive n s) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp : primesUpTo 1 = ∅ := by decide
    simp [primeSum, hp, theta, primitive, kernel, power]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hk := kernel_antitone hn0 (le_add_of_nonneg_right zero_le_one) hs'
    have ha := mul_le_mul_of_nonneg_left hk
      (sub_nonneg.mpr (htheta n (Nat.cast_nonneg _)))
    have hb := mul_le_mul_of_nonneg_left (kernel_primitive_step hn0 hs hs') hC
    rw [primeSum_succ, Nat.cast_succ]
    linarith only [ih,ha,hb]

theorem primeSum_upper {C : ℝ} (hC : 0 ≤ C)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ C * y)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    primeSum n s ≤ C * (1 + primitive n s) := by
  have hk : 0 ≤ kernel n s := div_nonneg (exp_pos _).le (Nat.cast_nonneg _)
  refine le_trans ?_ (primeSum_abel hC htheta hs hs' n hn)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
    (htheta n (Nat.cast_nonneg _))) hk)

/-- A trapezoidal panel bound derived from the first positive term in
the logarithm series, including the zero endpoint. -/
theorem exp_panel {x : ℝ} (hx : 0 ≤ x) : exp x - 1 ≤ x / 2 * (exp x + 1) := by
  have h := LogBounds.partialSum_le_log (Real.one_le_exp_iff.mpr hx) 1
  norm_num [LogBounds.partialSum, LogBounds.term, LogBounds.transform] at h
  have hpos := add_pos (exp_pos x) zero_lt_one
  rw [← mul_div_assoc, div_le_iff₀ hpos] at h
  linarith only [h]

theorem exp_trapezoid {x : ℝ} (hx : 0 ≤ x) :
    exp (4*x) - 1 ≤ x / 2 *
      (1 + 2 * exp x + 2 * exp (2*x) + 2 * exp (3*x) + exp (4*x)) := by
  have h := exp_panel hx
  have h₁ := mul_le_mul_of_nonneg_right h (exp_pos x).le
  have h₂ := mul_le_mul_of_nonneg_right h (exp_pos (2*x)).le
  have h₃ := mul_le_mul_of_nonneg_right h (exp_pos (3*x)).le
  rw [sub_mul, one_mul, mul_assoc, add_mul, one_mul, ← exp_add, ← two_mul] at h₁
  rw [sub_mul, one_mul, mul_assoc, add_mul, one_mul, ← exp_add,
    show x + 2*x = 3*x by ring] at h₂
  rw [sub_mul, one_mul, mul_assoc, add_mul, one_mul, ← exp_add,
    show x + 3*x = 4*x by ring] at h₃
  linarith only [h,h₁,h₂,h₃]


theorem panel_at_prime {q : ℕ} (hp : q.Prime) {h : ℝ} (hh : 0 ≤ h) :
    (power q (4*h) - 1) / q ≤
      h / 2 * (log q * kernel q 0 + 2 * (log q * kernel q h) +
        2 * (log q * kernel q (2*h)) + 2 * (log q * kernel q (3*h)) +
        log q * kernel q (4*h)) := by
  have hq := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ q)
  have hx := exp_trapezoid (mul_nonneg hh hq)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  rw [div_le_iff₀ hq0]
  simp only [kernel, power, zero_mul, exp_zero, mul_assoc]
  convert hx using 1
  field_simp

theorem power_one_le {q : ℕ} (hp : q.Prime) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ power q t :=
  Real.one_le_exp_iff.mpr (mul_nonneg ht
    (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))

theorem factor_pos {q : ℕ} (hp : q.Prime) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + (power q t - 1) / q :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (sub_nonneg.mpr (power_one_le hp ht)) (Nat.cast_nonneg _))

theorem loss_pos (p : ℕ) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < loss p z t := by
  apply mul_pos (exp_pos _)
  exact Finset.prod_pos (fun q hq => factor_pos (mem_primesBelow.mp hq).2 ht)

/-- Upper bound on the logarithm of the exact Rankin product in terms of
five weighted prime sums. -/
theorem log_loss_panels (p : ℕ) (z : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    log (loss p z (4*h)) ≤
      -(4*h) * log z + h / 2 * (primeSum p 0 + 2 * primeSum p h +
        2 * primeSum p (2*h) + 2 * primeSum p (3*h) + primeSum p (4*h)) := by
  have ht : 0 ≤ 4*h := by positivity
  have hpos : ∀ q ∈ primesBelow p, 0 < 1 + (power q (4*h) - 1) / q :=
    fun _ hq => factor_pos (mem_primesBelow.mp hq).2 ht
  unfold loss
  rw [log_mul (show power z (-(4*h)) ≠ 0 from (exp_pos _).ne') (Finset.prod_pos hpos).ne', power, log_exp,
    log_prod (fun q hq => (hpos q hq).ne')]
  apply add_le_add_right
  calc
    _ ≤ ∑ q ∈ primesBelow p, (power q (4*h) - 1) / q := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (hpos q hq)
    _ ≤ ∑ q ∈ primesUpTo p, (power q (4*h) - 1) / q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have h₁ := mem_primesBelow.mp hq
        exact mem_primesUpTo.mpr ⟨h₁.1.le, h₁.2⟩
      · intro q hq _
        exact div_nonneg (sub_nonneg.mpr (power_one_le (mem_primesUpTo.mp hq).2 ht))
          (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [primeSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun q hq => panel_at_prime (mem_primesUpTo.mp hq).2 hh)

theorem exp_panel_bound : exp ((23 : ℝ) / 40) ≤ 89 / 50 := by
  apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 89/50)).mp
  have h := LogBounds.partialSum_le_log (t := (89 : ℝ)/50) (by norm_num) 3
  norm_num [LogBounds.partialSum, LogBounds.term, LogBounds.transform,
    Finset.sum_range_succ] at h
  linarith only [h]

theorem primeSum_step_bound {C : ℝ} (hC : 0 ≤ C)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ C * y)
    {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) (hh4 : 4*h ≤ 1)
    (hL : h * log p = 23/40) {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    (k : ℝ) * h * primeSum p (k*h) ≤
      C * (k*h + ((89 : ℝ)/50)^k - 1) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkh := mul_pos hkR hh
  have hk4R : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hkh1 := (mul_le_mul_of_nonneg_right hk4R hh.le).trans hh4
  have hbound := mul_le_mul_of_nonneg_left (primeSum_upper hC htheta hkh.le hkh1 p hp) hkh.le
  rw [primitive, if_neg hkh.ne'] at hbound
  have hexp : power p (k*h) ≤ ((89 : ℝ)/50)^k := by
    rw [power, mul_assoc, hL, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_panel_bound _
  calc
    _ ≤ _ := hbound
    _ = C * (k*h + power p (k*h) - 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (add_le_add_right hexp _) 1) hC

theorem log_loss_weighted {C : ℝ} (hC : 0 ≤ C)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ C * y)
    {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) (hh4 : 4*h ≤ 1)
    (hL : h * log p = 23/40) (z : ℝ) :
    log (loss p z (4*h)) ≤ -(4*h) * log z + C * (4*h + 483/100) := by
  apply (log_loss_panels p z hh.le).trans
  apply add_le_add_right
  have h₀ := mul_le_mul_of_nonneg_left (primeSum_upper hC htheta
    (le_refl (0 : ℝ)) zero_le_one p hp) hh.le
  rw [primitive, if_pos rfl, mul_left_comm h C, mul_add, mul_one, hL] at h₀
  have h₁ := primeSum_step_bound hC htheta hp hh hh4 hL (k := 1) le_rfl (by decide)
  have h₂ := primeSum_step_bound hC htheta hp hh hh4 hL (k := 2) (by decide) (by decide)
  have h₃ := primeSum_step_bound hC htheta hp hh hh4 hL (k := 3) (by decide) (by decide)
  have h₄ := primeSum_step_bound hC htheta hp hh hh4 hL (k := 4) (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  linarith only [hC, h₀,h₁,h₂,h₃,h₄]

end
end Arratia.Selberg
