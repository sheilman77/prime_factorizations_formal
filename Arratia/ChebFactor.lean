module

public import Arratia.Factorial
public import Arratia.LogBounds

@[expose] public section

/-!
# Legendre's formula with floor weights

A weighted sum supported on prime powers packages the logarithm of a
factorial. The common finite ranges allow several scales to be combined.
-/

namespace Arratia.Cheb
open Arithmetic Real

noncomputable def F (n : ℕ) : ℝ := log (n.factorial:ℝ)

theorem F_eq {m n : ℕ} (hm : m ≤ n) :
    F m = ∑ q ∈ primesUpTo n, (m.factorial.factorization q : ℝ) * log q := by
  let S := m.factorial.factorization.support
  have hp : ∀ q ∈ S, q.Prime := by
    intro q h
    by_contra hn
    exact (Finsupp.mem_support_iff.mp h) (Nat.factorization_eq_zero_of_not_prime _ hn)
  have hs : S ⊆ primesUpTo n := by
    intro q hq
    refine mem_primesUpTo.mpr ⟨?_,hp q hq⟩
    by_contra! h
    exact Finsupp.mem_support_iff.mp hq
      (Nat.factorization_factorial_eq_zero_of_lt (hm.trans_lt h))
  have he : ∏ q ∈ S, q ^ m.factorial.factorization q = m.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
  have hne : ∀ q ∈ S, (q:ℝ)^m.factorial.factorization q ≠ 0 :=
    fun q hq => pow_ne_zero _ (by exact_mod_cast (hp q hq).ne_zero)
  unfold F
  conv_lhs => rw [← he,Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [log_prod hne]
  simp only [log_pow]
  apply Finset.sum_subset hs
  intro q _ hq
  have h0 : m.factorial.factorization q = 0 := by
    by_contra hn
    exact hq (Finsupp.mem_support_iff.mpr hn)
  rw [h0,Nat.cast_zero,zero_mul]

/-- Prime-power sum whose weight is evaluated at the integer quotient. -/
noncomputable def V (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ primesUpTo n, (∑ i ∈ Finset.Ico 1 (n+1), f (n/q^i)) * log q

theorem V_mono {f g : ℕ → ℝ} (n : ℕ) (h : ∀ k, f k ≤ g k) : V n f ≤ V n g := by
  apply Finset.sum_le_sum
  intro q hq
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _)
    (log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_le))

noncomputable def floorFun (d k : ℕ) : ℝ := (↑(k / d):ℝ)

theorem F_div (n d : ℕ) : F (n / d) = V n (floorFun d) := by
  rw [F_eq (Nat.div_le_self n d)]
  apply Finset.sum_congr rfl
  intro q hq
  have hp := (mem_primesUpTo.mp hq).2
  have hlog : Nat.log q (n/d) < n+1 := Nat.lt_succ_of_le
    ((Nat.log_le_self ..).trans (Nat.div_le_self n d))
  rw [Nat.factorization_factorial hp hlog, Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [floorFun, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d]

theorem theta_nat (n : ℕ) : theta n = ∑ q ∈ primesUpTo n, log q := by
  rw [theta,Nat.floor_natCast]

theorem theta_log_nonneg {q : ℕ} (hq : q.Prime) : 0 ≤ log q :=
  log_nonneg (by exact_mod_cast hq.one_le)

theorem theta_nat_mono {m n : ℕ} (h : m ≤ n) : theta m ≤ theta n := by
  rw [theta_nat,theta_nat]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hl,hp⟩ := mem_primesUpTo.mp hq
    exact mem_primesUpTo.mpr ⟨hl.trans h,hp⟩
  · exact fun q hq _ => theta_log_nonneg (mem_primesUpTo.mp hq).2

/-- Any nonnegative weight covering the first b - 1 integers majorizes
the theta increment above n/b. -/
theorem theta_difference {b : ℕ} (hb : 0 < b) (n : ℕ) {f : ℕ → ℝ}
    (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, 0 < k → k < b → 1 ≤ f k) :
    theta n ≤ V n f + theta (n/b:ℕ) := by
  have hset : (primesUpTo n).filter (· ≤ n/b) = primesUpTo (n/b) := by
    ext q
    simp only [Finset.mem_filter,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (Nat.div_le_self _ _),h.2⟩,h.1⟩⟩
  rw [theta_nat,theta_nat,← hset, Finset.sum_filter,V,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hq',hp⟩ := mem_primesUpTo.mp hq
  have hq0 := theta_log_nonneg hp
  by_cases hs : q ≤ n/b
  · rw [if_pos hs]
    exact le_add_of_nonneg_left (mul_nonneg (Finset.sum_nonneg fun _ _ => h0 _) hq0)
  rw [if_neg hs,add_zero]
  apply le_mul_of_one_le_left hq0
  have hpos := Nat.div_pos hq' hp.pos
  have hlt : n/q < b := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm,← Nat.div_lt_iff_lt_mul hb]
    exact Nat.lt_of_not_ge hs
  have hmem : 1 ∈ Finset.Ico 1 (n+1) := by
    have := hp.pos
    simp
    omega
  have hf : 1 ≤ f (n/q^1) := by simpa using h1 (n/q) hpos hlt
  exact hf.trans (Finset.single_le_sum (f := fun i => f (n/q^i)) (fun _ _ => h0 _) hmem)

end Arratia.Cheb
