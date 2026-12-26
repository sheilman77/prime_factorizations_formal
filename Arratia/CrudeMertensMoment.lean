module

public import Arratia.EulerProduct

@[expose] public section

/-!
# A finite logarithmic moment of the reciprocal smooth-number sum

For the finite set of p-smooth integers at most N, division of the
multiples of a prime q by q maps injectively back into the set. Thus the
reciprocal-weighted mean exponent is at most 1/(q-1). This suffices to
control the mean logarithm using only finite sums.
-/

namespace Arratia.CrudeMertens

open Arratia.Arithmetic

noncomputable def mass (p N : ℕ) : ℝ := ∑ m ∈ Nat.smoothNumbersUpTo N p, (m:ℝ)⁻¹

noncomputable def exponentMass (p N q : ℕ) : ℝ :=
  ∑ m ∈ Nat.smoothNumbersUpTo N p, (m.factorization q:ℝ) * (m:ℝ)⁻¹

theorem mass_nonneg (p N : ℕ) : 0 ≤ mass p N :=
  Finset.sum_nonneg (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m))

theorem exponentMass_nonneg (p N q : ℕ) : 0 ≤ exponentMass p N q :=
  Finset.sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg m)))

theorem exponentMass_le (p N : ℕ) {q : ℕ} (hq : q.Prime) :
    (q:ℝ) * exponentMass p N q ≤ mass p N + exponentMass p N q := by
  let S := Nat.smoothNumbersUpTo N p
  let A := S.filter (q ∣ ·)
  let f (m : ℕ) := (m:ℝ)⁻¹ + (m.factorization q:ℝ) * (m:ℝ)⁻¹
  have hsub : A.image (· / q) ⊆ S := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hS,hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hN,hs⟩ := Nat.mem_smoothNumbersUpTo.mp hS
    apply Nat.mem_smoothNumbersUpTo.mpr
    exact ⟨(Nat.div_le_self _ _).trans hN, Nat.mem_smoothNumbers_of_dvd hs
      ⟨q, Nat.div_mul_cancel hd |>.symm⟩⟩
  have hinj : Set.InjOn (fun m : ℕ => m/q) A := by
    intro m hm n hn heq
    have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    exact h1.symm.trans ((congrArg (· * q) heq).trans h2)
  have hpiece (m : ℕ) (hm : m ∈ A) :
      (q:ℝ) * ((m.factorization q:ℝ) * (m:ℝ)⁻¹) = f (m/q) := by
    obtain ⟨hS,hd⟩ := Finset.mem_filter.mp hm
    have hm0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hS).2
    have hdiv := Nat.div_mul_cancel hd
    have hpos : 0 < m/q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd) hq.pos
    have he : m.factorization q = (m/q).factorization q + 1 := by
      have h := congrArg (fun a : ℕ => a.factorization q) hdiv
      rw [Nat.factorization_mul hpos.ne' hq.ne_zero, Finsupp.add_apply,
        hq.factorization, Finsupp.single_eq_same] at h
      exact h.symm
    have hval : (m:ℝ)⁻¹ = ((m/q:ℕ):ℝ)⁻¹ * (q:ℝ)⁻¹ := by
      have h : (m:ℝ) = (m/q:ℕ) * (q:ℝ) := by exact_mod_cast hdiv.symm
      rw [h, mul_inv_rev, mul_comm]
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [he, hval]
    unfold f
    push_cast
    field_simp
    ring
  have hfilter :
      (∑ m ∈ A, (m.factorization q:ℝ) * (m:ℝ)⁻¹) = exponentMass p N q := by
    apply Finset.sum_filter_of_ne
    intro m _ h
    by_contra hd
    exact h (by simp [Nat.factorization_eq_zero_of_not_dvd hd])
  calc
    _ = ∑ m ∈ A, (q:ℝ) * ((m.factorization q:ℝ) * (m:ℝ)⁻¹) := by
      rw [← Finset.mul_sum, hfilter]
    _ = ∑ n ∈ A.image (· / q), f n := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hpiece
    _ ≤ ∑ n ∈ S, f n := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => by unfold f; positivity)
    _ = _ := by simp only [f, S, Finset.sum_add_distrib, mass, exponentMass]

theorem smooth_log_eq {p m : ℕ} (hm : m ∈ Nat.smoothNumbers p) :
    Real.log m = ∑ q ∈ primesBelow p, (m.factorization q:ℝ) * Real.log q := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hsub : m.factorization.support ⊆ primesBelow p := by
    rw [Nat.support_factorization]
    exact Nat.primeFactors_subset_of_mem_smoothNumbers hm
  apply Finset.sum_subset hsub
  intro q _ hq
  have hzero := Finsupp.notMem_support_iff.mp hq
  simp [hzero]

theorem logMoment_le (p N : ℕ) :
    (∑ m ∈ Nat.smoothNumbersUpTo N p, Real.log m * (m:ℝ)⁻¹) ≤
    2 * mass p N * (∑ q ∈ primesBelow p, Real.log q / q) := by
  calc
    _ = ∑ m ∈ Nat.smoothNumbersUpTo N p, ∑ q ∈ primesBelow p,
        Real.log q * ((m.factorization q:ℝ) * (m:ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [smooth_log_eq (Nat.mem_smoothNumbersUpTo.mp hm).2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ q ∈ primesBelow p, Real.log q * exponentMass p N q := by
      rw [Finset.sum_comm]
      simp only [exponentMass, Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have hp := (mem_primesBelow.mp hq).2
      have h2 : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
      have h0 : 0 < (q:ℝ) := by linarith
      have hmul : q * exponentMass p N q ≤ 2 * mass p N := by
        linarith only [exponentMass_le p N hp,
          mul_le_mul_of_nonneg_right h2 (exponentMass_nonneg p N q)]
      have hlog := Real.log_nonneg (show (1:ℝ) ≤ q by linarith)
      rw [← mul_div_assoc, le_div_iff₀ h0]
      linarith only [mul_le_mul_of_nonneg_left hmul hlog]

end Arratia.CrudeMertens
