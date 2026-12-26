module

public import Arratia.Probability
public import Arratia.Prefix

@[expose] public section

/-!
# Common integer denominators for finite rational probability laws

No denominator is postulated.  Finite rational atom masses are scaled by
the product of their denominators, and normalization fixes the total mass.
-/

namespace Arratia.Probability

open scoped BigOperators ENNReal

theorem hasRationalMass_pure {β : Type*} (b : β) : HasRationalMass (PMF.pure b) := by
  classical
  intro b'
  refine ⟨if b' = b then 1 else 0, by split_ifs <;> norm_num, ?_⟩
  split_ifs with h <;> simp [PMF.pure_apply, h]

/-- A finite mixture of rational probability laws has rational atom masses. -/
theorem hasRationalMass_bind {β γ : Type*} [Fintype β]
    (μ : PMF β) (hμ : HasRationalMass μ) (κ : β → PMF γ)
    (hκ : ∀ b, HasRationalMass (κ b)) : HasRationalMass (μ.bind κ) := by
  classical
  choose mass hnonneg hmass using hμ
  intro c
  choose kernel hkernel_nonneg hkernel using fun b => hκ b c
  refine ⟨∑ b, mass b * kernel b,
    Finset.sum_nonneg (fun b _ => mul_nonneg (hnonneg b) (hkernel_nonneg b)), ?_⟩
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Rat.cast_sum, Rat.cast_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg
    (by exact_mod_cast hnonneg b) (by exact_mod_cast hkernel_nonneg b))]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hmass b, hkernel b, ENNReal.ofReal_mul (by exact_mod_cast hnonneg b)]

/-- A deterministic map of a finite rational law has rational atom masses. -/
theorem hasRationalMass_map {β γ : Type*} [Fintype β]
    (μ : PMF β) (hμ : HasRationalMass μ) (f : β → γ) :
    HasRationalMass (μ.map f) := by
  exact hasRationalMass_bind μ hμ (PMF.pure ∘ f) (fun b => hasRationalMass_pure (f b))

variable {α : Type*} [Fintype α]

/-- A finite rational probability mass function admits exact natural weights
with a positive integer total. -/
theorem exists_integer_weights (μ : PMF α) (hμ : HasRationalMass μ) :
    ∃ Q : ℕ, ∃ hQ : 0 < Q, ∃ w : α → ℕ, ∃ hw : (∑ a, w a) = Q,
      μ = weightedPMF w Q hQ hw := by
  classical
  choose mass hnonneg hmass using hμ
  have hreal (a : α) : (μ a).toReal = (mass a : ℝ) := by
    rw [hmass a, ENNReal.toReal_ofReal (by exact_mod_cast hnonneg a)]
  have hsumReal : (∑ a, (mass a : ℝ)) = 1 := by
    simp_rw [← hreal]
    rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a)]
    have ht : (∑ a, μ a) = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [ht]
    simp
  have hsum : (∑ a, mass a) = 1 := by exact_mod_cast hsumReal
  obtain ⟨Q, hQ, w, hw⟩ := Prefix.exists_nat_scaling mass hnonneg
  have htotal : (∑ a, w a) = Q := by
    have ht : (∑ a, (w a : ℚ)) = Q := by
      simp_rw [hw]
      rw [← Finset.mul_sum, hsum, mul_one]
    exact_mod_cast ht
  refine ⟨Q, hQ, w, htotal, ?_⟩
  ext a
  rw [hmass a, weightedPMF_apply]
  have ha : (mass a : ℝ) = (w a : ℝ) / Q := by
    have hwr : (w a : ℝ) = (Q : ℝ) * (mass a : ℝ) := by exact_mod_cast hw a
    apply (eq_div_iff (by exact_mod_cast hQ.ne' : (Q : ℝ) ≠ 0)).mpr
    simpa [mul_comm] using hwr.symm
  rw [ha, ENNReal.ofReal_div_of_pos (by exact_mod_cast hQ), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- Scaling all integer weights by a positive natural factor preserves the
normalized probability law. -/
theorem weightedPMF_scale (w : α → ℕ) (Q c : ℕ) (hQ : 0 < Q) (hc : 0 < c)
    (hw : (∑ a, w a) = Q) :
    weightedPMF (fun a => c*w a) (c*Q) (Nat.mul_pos hc hQ)
        (by rw [← Finset.mul_sum, hw]) = weightedPMF w Q hQ hw := by
  ext a
  simp only [weightedPMF_apply, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  calc
    (c : ℝ≥0∞) * (w a : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * (Q : ℝ≥0∞)⁻¹) =
        ((c : ℝ≥0∞)*(c : ℝ≥0∞)⁻¹)*((w a : ℝ≥0∞)*(Q : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = (w a : ℝ≥0∞)*(Q : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hc.ne') (by simp), one_mul]

/-- Choose a common denominator divisible by any prescribed positive target
size, so that the uniform target has integer atom weight `c`. -/
theorem exists_integer_weights_multiple (μ : PMF α) (hμ : HasRationalMass μ)
    (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∃ hc : 0 < c, ∃ w : α → ℕ, ∃ hw : (∑ a, w a) = n*c,
      μ = weightedPMF w (n*c) (Nat.mul_pos hn hc) hw := by
  obtain ⟨Q, hQ, w, hw, hident⟩ := exists_integer_weights μ hμ
  refine ⟨Q, hQ, fun a => n*w a, by rw [← Finset.mul_sum, hw], ?_⟩
  rw [weightedPMF_scale w Q n hQ hn hw]
  exact hident

/-- The probability of a finite event equals its integer weight divided by
the common total. -/
theorem weightedPMF_outerMass (w : α → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hw : (∑ a, w a) = Q) (f : α → ℕ) (D : Set ℕ) :
    (weightedPMF w Q hQ hw).toOuterMeasure {a | f a ∈ D} =
      (Hall.weightedMass w f D : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, weightedPMF_apply]
  rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum]
  rfl

/-- Exact conversion of a normalized core inequality into an integer one. -/
theorem uniform_fraction_le_scaled_iff (n c k m : ℕ) (hn : 0 < n) (hc : 0 < c) :
    (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞) * ((n*c : ℕ) : ℝ≥0∞)⁻¹ ↔ c*k ≤ m := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hQ0 : ((n*c : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hn hc).ne'
  have hQtop : ((n*c : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (n*c)
  have hleft : (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * (n*c : ℕ) = (c*k : ℕ) := by
    push_cast
    calc
      (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞)*(c : ℝ≥0∞)) =
          ((n : ℝ≥0∞)*(n : ℝ≥0∞)⁻¹)*((c : ℝ≥0∞)*(k : ℝ≥0∞)) := by ac_rfl
      _ = (c : ℝ≥0∞)*(k : ℝ≥0∞) := by
        rw [ENNReal.mul_inv_cancel hn0 (by simp), one_mul]
  have hright : (m : ℝ≥0∞) * ((n*c : ℕ) : ℝ≥0∞)⁻¹ * (n*c : ℕ) = (m : ℝ≥0∞) := by
    rw [mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]
  rw [← ENNReal.mul_le_mul_iff_left hQ0 hQtop, hleft, hright]
  norm_cast

end Arratia.Probability
