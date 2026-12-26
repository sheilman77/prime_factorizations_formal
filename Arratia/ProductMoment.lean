module

public import Arratia.ProductFloor

@[expose] public section

/-!
# An explicit upper bound on the logarithmic prime moment

The moment S(n+1) = sum_{q≤n} log q/(q−1) enters the finite product estimate.
A bound from the base-q digits of n treats the first 54 primes, while a
telescoping sum deals with prime powers at larger primes.
-/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def moment (m : ℕ) := ∑ q ∈ primesBelow m, log q / (q-1 : ℝ)

theorem moment_succ (m : ℕ) :
    moment (m+1) = moment m + if m.Prime then log m / (m-1 : ℝ) else 0 := by
  simp only [moment,primesBelow,Finset.sum_filter,Finset.sum_range_succ]

theorem log_factorial (n : ℕ) (hn : 0 < n) :
    log n.factorial ≤ (n + 1 : ℝ) * log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have he := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n/(n+1:ℝ))
    rw [log_div hn0.ne' (by positivity)] at he
    have hmul := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ n+1)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at hmul
    rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ,
      log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n)]
    linarith only [ih,hmul]

theorem contributions (n : ℕ) :
    (∑ q ∈ primesUpTo n, (n.factorial.factorization q:ℝ) * log q) = log n.factorial := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  symm
  apply Finset.sum_subset
  · intro q hq
    have hp : q.Prime := by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hq) (Nat.factorization_eq_zero_of_not_prime _ hn)
    apply mem_primesUpTo.mpr
    refine ⟨?_,hp⟩
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hq) (Nat.factorization_factorial_eq_zero_of_lt h)
  · intro q _ hq
    simp [Finsupp.notMem_support_iff.mp hq]

theorem digit_sum {q : ℕ} (_hq : q.Prime) {l : List ℕ} (h : ∀ a ∈ l, a < q) :
    l.sum ≤ (q-1) * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    specialize ih (fun t ht => h t (by simp [ht]))
    rw [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem small_loss {n q : ℕ} (hn : 0 < n) (hp : q.Prime) :
    (n:ℝ) * (log q/(q-1:ℝ)) ≤ (n.factorial.factorization q:ℝ) * log q + log n + log q := by
  have hdig := digit_sum hp (l := q.digits n) (fun _ h => Nat.digits_lt_base hp.one_lt h)
  have hnat : n ≤ (q-1) * (n.factorial.factorization q + (q.digits n).length) := by
    rw [Nat.mul_add,Nat.sub_one_mul_factorization_factorial hp]
    omega
  have hreal : (n:ℝ) ≤ (q-1:ℝ) * ((n.factorial.factorization q:ℝ) + (q.digits n).length) := by
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp.one_le]
    exact_mod_cast hnat
  have hq1 : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hlength := Real.log_le_log
    (by positivity : (0:ℝ) < (q:ℝ) ^ (q.digits n).length)
    (show (q:ℝ) ^ (q.digits n).length ≤ q * (n:ℝ) by
      exact_mod_cast Nat.base_pow_length_digits_le q n hp.one_lt hn.ne')
  rw [log_pow,log_mul (by positivity) (by positivity)] at hlength
  have hquot := (div_le_iff₀' (sub_pos.mpr hq1)).mpr hreal
  rw [← mul_div_assoc,mul_comm _ (log q),mul_div_assoc]
  linarith only [hlength,mul_le_mul_of_nonneg_left hquot (log_nonneg hq1.le)]

def tail (q : ℕ) := (log q + 2) / (q : ℝ)

theorem tail_nonneg {q : ℕ} (hq : 0 < q) : 0 ≤ tail q := by
  unfold tail
  exact div_nonneg (add_nonneg (log_nonneg (by exact_mod_cast hq)) (by norm_num))
    (Nat.cast_nonneg q)

theorem tail_step {q : ℕ} (hq : 1 < q) :
    log q / (q-1:ℝ) - log q / q ≤ tail (q-1) - tail q := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hx := sub_pos.mpr hq1
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ)/(q-1:ℝ))
  rw [log_div (by positivity) hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at he
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  unfold tail
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  field_simp
  have hlog := Real.log_le_log hx (show (q-1:ℝ) ≤ q by linarith)
  linarith only [he, mul_nonneg (sub_nonneg.mpr hq2) (sub_nonneg.mpr hlog)]

theorem tail_mono {q : ℕ} (hq : 1 < q) : tail q ≤ tail (q-1) := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hle := div_le_div_of_nonneg_left (log_nonneg hq1.le) (sub_pos.mpr hq1)
    (show (q-1:ℝ) ≤ q by linarith)
  linarith only [hle, tail_step hq]

theorem large_loss {n q : ℕ} (hle : q ≤ n) (hp : q.Prime) :
    (n:ℝ) * (log q/(q-1:ℝ)) ≤ (n.factorial.factorization q:ℝ) * log q +
      log q * envelope n q + (n:ℝ) * (tail (q-1) - tail q) := by
  have hl := log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ q)
  have hfloor := mul_le_mul_of_nonneg_left (floor_compensation hle hp) hl
  have ht := mul_le_mul_of_nonneg_left (tail_step hp.one_lt) (Nat.cast_nonneg (α:=ℝ) n)
  simp only [div_eq_mul_inv] at hfloor ht ⊢
  linarith only [hfloor,ht]

end
end Arratia.Product
