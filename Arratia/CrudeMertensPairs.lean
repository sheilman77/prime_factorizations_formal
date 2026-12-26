module

public import Arratia.CrudeTransfer

@[expose] public section

/-!
# A stronger finite Euler-product lower bound by counting ordered pairs

The total reciprocal weight of all smooth pairs (m,n) is at most twice
the corresponding weight on n ≤ m. The inner reciprocal sum on this
triangle is at most 1 + log m. This avoids losing another factor two in
the logarithmic moment bound.
-/

namespace Arratia.CrudeMertens

open Arratia.Arithmetic

theorem ordered_pairs (p N : ℕ) :
    mass p N ^ 2 ≤ 2 * (mass p N +
      ∑ m ∈ Nat.smoothNumbersUpTo N p, Real.log m * (m:ℝ)⁻¹) := by
  let S := Nat.smoothNumbersUpTo N p
  let f (m n : ℕ) : ℝ := if n ≤ m then (n:ℝ)⁻¹ * (m:ℝ)⁻¹ else 0
  have tri (m : ℕ) : (∑ n ∈ S, f m n) ≤ (m:ℝ)⁻¹ + Real.log m * (m:ℝ)⁻¹ := by
    have sub : S.filter (· ≤ m) ⊆ Finset.Icc 1 m := by
      intro n hn
      obtain ⟨hs,hle⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers
        (Nat.mem_smoothNumbersUpTo.mp hs).2), hle⟩
    have recips : (∑ n ∈ S.filter (· ≤ m), (n:ℝ)⁻¹) ≤ harmonic m := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => by positivity)
    unfold f
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (recips.trans (harmonic_le_one_add_log m))
      (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹)).trans_eq (by ring)
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, (m:ℝ)⁻¹ * (n:ℝ)⁻¹ := by
      rw [sq]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mass, S]
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, (f m n + f n m) := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro n _
      unfold f
      have hnn : (0:ℝ) ≤ (m:ℝ)⁻¹ * (n:ℝ)⁻¹ := by positivity
      split_ifs <;> first | linarith only [hnn] | omega
    _ = 2 * ∑ m ∈ S, ∑ n ∈ S, f m n := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun m n => f n m), two_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Finset.sum_add_distrib, S, mass] using
        Finset.sum_le_sum (s := S) (fun m _ => tri m)

theorem mass_le_of_moment {p N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hmom : (∑ m ∈ Nat.smoothNumbersUpTo N p, Real.log m * (m:ℝ)⁻¹) ≤
      K * mass p N) : mass p N ≤ 2 * (1 + K) := by
  rcases (mass_nonneg p N).eq_or_lt with heq | hpos
  · rw [← heq]
    positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [ordered_pairs p N, hmom]

theorem alpha_lower_of_mean {p : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hmom : ∀ N : ℕ, (∑ m ∈ Nat.smoothNumbersUpTo N p, Real.log m * (m:ℝ)⁻¹) ≤
      K * mass p N) :
    1 ≤ alpha p * (2 * (1 + K)) := by
  classical
  have hbound : (alpha p)⁻¹ ≤ 2 * (1 + K) := by
    apply le_of_tendsto (EulerProduct.reciprocal_smooth_hasSum p)
    refine Filter.Eventually.of_forall ?_
    intro T
    let N := T.sup (fun m : p.smoothNumbers => m.1)
    have hsub : T.image Subtype.val ⊆ Nat.smoothNumbersUpTo N p := by
      intro m hm
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
      exact Nat.mem_smoothNumbersUpTo.mpr ⟨Finset.le_sup (f := Subtype.val) hk, k.2⟩
    calc
      _ = ∑ m ∈ T.image Subtype.val, (m:ℝ)⁻¹ := by
        rw [Finset.sum_image (Subtype.val_injective.injOn)]
      _ ≤ mass p N := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
      _ ≤ _ := mass_le_of_moment hK (hmom N)
  simpa only [mul_inv_cancel₀ (alpha_pos p).ne'] using
    mul_le_mul_of_nonneg_left hbound (alpha_nonneg p)

theorem lower_ten {p : ℕ} (hp : 4 ≤ p) :
    (1:ℝ)/10 ≤ alpha p * Real.log p := by
  have hl := log_lower_one (by exact_mod_cast hp : (4:ℝ) ≤ p)
  have h := alpha_lower_of_mean (K := 4 * Real.log p) (by linarith)
    (fun N => moment_upper (by omega : 0 < p) N)
  linarith only [h, mul_le_mul_of_nonneg_left hl (alpha_nonneg p)]

/-- Each prime contributes at least floor(p/q) copies to p!. The total
rounding loss is at most the logarithm of the primorial. -/
theorem sharper_log_prime_sum {p : ℕ} (hp : 0 < p) :
    (∑ q ∈ primesBelow p, Real.log q / q) ≤ Real.log p + 7/5 := by
  have htheta : thetaBelow p ≤ (7:ℝ)/5*p := by
    apply le_trans _ (LongRange.elementary_theta p (Nat.cast_nonneg p))
    unfold thetaBelow theta
    rw [Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hlt,hpr⟩ := mem_primesBelow.mp hq
      exact mem_primesUpTo.mpr ⟨hlt.le,hpr⟩
    · intro q hq _
      exact Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_le)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by exact_mod_cast hp)
  calc
    _ = ∑ q ∈ primesBelow p, (p:ℝ) * (Real.log q / q) := Finset.mul_sum ..
    _ ≤ ∑ q ∈ primesBelow p, ((p.factorial.factorization q:ℝ) * Real.log q + Real.log q) := by
      apply Finset.sum_le_sum
      intro q hq
      have hpr := (mem_primesBelow.mp hq).2
      have hu : p / q ≤ p.factorial.factorization q := by
        rw [Nat.factorization_factorial hpr (show Nat.log q p < Nat.log q p + 2 by omega)]
        simpa only [pow_one] using
          Finset.single_le_sum (f := fun i : ℕ => p / q ^ i) (fun _ _ => Nat.zero_le _)
            (show 1 ∈ Finset.Ico 1 (Nat.log q p + 2) by simp)
      have hdiv : p ≤ q * (p.factorial.factorization q + 1) := by
        have h := Nat.div_add_mod p q
        have hmod := Nat.mod_lt p hpr.pos
        rw [Nat.mul_add, Nat.mul_one]
        exact le_trans (by omega : p ≤ q * (p / q) + q)
          (Nat.add_le_add_right (Nat.mul_le_mul_left q hu) _)
      have hr : (p:ℝ) ≤ q * ((p.factorial.factorization q:ℝ) + 1) := by exact_mod_cast hdiv
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < q)]
      linarith only [mul_le_mul_of_nonneg_right hr
        (Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hpr.one_le))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      unfold thetaBelow at htheta
      linarith only [Factorial.factorial_log_sum p,htheta]

theorem lower_six {p : ℕ} (hp : 241 ≤ p) :
    (1:ℝ)/6 ≤ alpha p * Real.log p := by
  have hl := LongRange.log_lower hp
  have hs := sharper_log_prime_sum (by omega : 0 < p)
  have h := alpha_lower_of_mean (p := p) (K := 2 * (Real.log p + 7/5)) (by linarith)
    (fun N => (logMoment_le p N).trans (by
      linarith only [mul_le_mul_of_nonneg_left hs (mass_nonneg p N)]))
  linarith only [h, mul_le_mul_of_nonneg_left hl (alpha_nonneg p), alpha_nonneg p]

theorem improved_transfer {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p)
    {y u : ℝ} (hpy : (p:ℝ) ≤ y) (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p) :
    (1:ℝ)/20 ≤ (u^2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  apply le_trans _ (LongRange.transfer_from_elementary_product hp hp241 hpy hu
    hlog (by norm_num : (0:ℝ) ≤ 1/6) (fun q hq => lower_six (by omega)))
  norm_num [orientationConstant]

end Arratia.CrudeMertens
