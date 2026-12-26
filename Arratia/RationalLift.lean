module

public import Arratia.CoreCriterion

@[expose] public section

/-!
# Rational atom masses after restoring a capped source

Integer Hall gives a rational law on the finite product of cap states
and target indices. Restoring a source atom divides its mass by the mass
of its cap. The resulting mixture is finite even when the source itself
has infinite support. The final map on the target indices is injective.
-/

namespace Arratia.Probability

open scoped BigOperators ENNReal

variable {α β S T M : Type*}

/-- A map injective on the support sends each positive atom to a distinct
atom of equal mass. The underlying type may be infinite. -/
theorem hasRationalMass_map_injOn (μ : PMF α) (hμ : HasRationalMass μ)
    (f : α → β) (hf : Set.InjOn f μ.support) : HasRationalMass (μ.map f) := by
  classical
  intro b
  by_cases hb : b ∈ (μ.map f).support
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff f μ b).mp hb
    have heq : μ.map f (f a) = μ a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro x hxa
        by_cases hx : μ x = 0
        · simp [hx]
        have hx' := (PMF.mem_support_iff _ _).mpr hx
        have hne : f a ≠ f x := fun h => hxa (hf ha hx' h).symm
        simp [hne]
    rw [heq]
    exact hμ a
  · have hzero : μ.map f b = 0 := by
      simpa only [PMF.mem_support_iff, not_not] using hb
    exact ⟨0, le_rfl, by simp [hzero]⟩

theorem hasRationalMass_map_injective (μ : PMF α) (hμ : HasRationalMass μ)
    (f : α → β) (hf : Function.Injective f) : HasRationalMass (μ.map f) :=
  hasRationalMass_map_injOn μ hμ f hf.injOn

/-- Rationality is inherited by each conditional law. At a cap value
of zero probability the kernel returns the original law. -/
theorem hasRationalMass_fiberKernel (ρ : PMF M) (cap : M → S)
    (hρ : HasRationalMass ρ) (hc : HasRationalMass (ρ.map cap)) (s : S) :
    HasRationalMass (fiberKernel ρ cap s) := by
  classical
  by_cases hs : s ∈ (ρ.map cap).support
  · have hs0 := (PMF.mem_support_iff _ _).mp hs
    obtain ⟨q, hq, hmass⟩ := hc s
    have hqpos : 0 < (q : ℝ) := ENNReal.ofReal_pos.mp
      (hmass ▸ (pos_iff_ne_zero.mpr hs0))
    intro m
    have heq := (ENNReal.eq_div_iff hs0 ((ρ.map cap).apply_ne_top s)).mpr
      (fiberKernel_mass ρ cap s m)
    by_cases hm : cap m = s
    · obtain ⟨r, hr, hrm⟩ := hρ m
      refine ⟨r/q, div_nonneg hr hq, ?_⟩
      rw [heq, ite_eq_left hm, hmass, hrm, Rat.cast_div, ENNReal.ofReal_div_of_pos hqpos]
    · exact ⟨0, le_rfl, by rw [heq, ite_eq_right hm]; simp⟩
  · simpa only [fiberKernel, dite_eq_right hs] using hρ

/-- A finite mixture of lifted kernels preserves rationality of every
atom of the joint law. There is no finiteness assumption on M. -/
theorem hasRationalMass_liftFirst [Fintype S] [Fintype T]
    (joint : PMF (S × T)) (hj : HasRationalMass joint)
    (κ : S → PMF M) (hκ : ∀ s, HasRationalMass (κ s)) :
    HasRationalMass (liftFirst joint κ) :=
  hasRationalMass_bind joint hj _ (fun st =>
    hasRationalMass_map_injective (κ st.1) (hκ st.1) (fun m => (m, st.2))
      (fun _ _ h => (Prod.mk.inj h).1))

/-- Restoring an arbitrary discrete source from a finite rational
coupling preserves the prescribed relation and rationality. -/
theorem rational_coupling_of_capped_coupling [Fintype S] [Fintype T]
    (ρ : PMF M) (cap : M → S)
    (hρ : HasRationalMass ρ) (hc : HasRationalMass (ρ.map cap))
    {ν : PMF T} {joint : PMF (S × T)}
    (hj : IsCoupling joint (ρ.map cap) ν)
    {r : S → T → Prop} (hs : Supported r joint) (hrat : HasRationalMass joint) :
    ∃ lifted : PMF (M × T), IsCoupling lifted ρ ν ∧
      Supported (fun m t => r (cap m) t) lifted ∧ HasRationalMass lifted := by
  refine ⟨liftFirst joint (fiberKernel ρ cap),
    liftFirst_isCoupling hj _ (fiberKernel_restores ρ cap), ?_,
    hasRationalMass_liftFirst joint hrat _ (hasRationalMass_fiberKernel ρ cap hρ hc)⟩
  have hpositive : Supported (fun s t => s ∈ (ρ.map cap).support ∧ r s t) joint := by
    intro s t hst
    refine ⟨?_, hs s t hst⟩
    rw [← hj.1]
    exact (PMF.mem_support_map_iff Prod.fst joint s).mpr ⟨(s, t), hst, rfl⟩
  apply liftFirst_supported hpositive
  intro s t m hst hm
  rw [fiberKernel_support ρ cap hst.1 hm]
  exact hst.2

/-- Normalized integer weights have atom masses in the nonnegative
rationals, with a common denominator given by the total weight. -/
theorem hasRationalMass_weightedPMF [Fintype α] (w : α → ℕ) (Q : ℕ)
    (hQ : 0 < Q) (hw : (∑ a, w a) = Q) : HasRationalMass (weightedPMF w Q hQ hw) := by
  intro a
  refine ⟨(w a : ℚ)/Q, by positivity, ?_⟩
  rw [weightedPMF_apply, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast hQ), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv]

end Arratia.Probability

namespace Arratia.FiniteReduction

open Hall Probability
open scoped BigOperators ENNReal

/-- With rational source and cap masses the core inequalities yield a
one-prime coupling whose mass at every pair of integers is rational. -/
theorem rational_coupling_of_capped_cores
    (ρ : PMF ℕ) (n : ℕ) (hn : 0 < n)
    (hρ : HasRationalMass ρ) (hc : HasRationalMass (ρ.map (capSource n)))
    (hcore : ∀ U : Set ℕ, DivUpset U →
      (targetCount n (core U) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
        (ρ.map (capSource n)).toOuterMeasure {s | s.1 ∈ U}) :
    ∃ joint : PMF (ℕ × ℕ),
      IsCoupling joint ρ ((uniformFin n hn).map targetValue) ∧
      Supported (fun m k => OnePrimeCompatible k m) joint ∧ HasRationalMass joint := by
  classical
  obtain ⟨c, hc0, w, hw, hmass⟩ :=
    exists_integer_weights_multiple (ρ.map (capSource n)) hc n hn
  have hint : ∀ U : Set ℕ, DivUpset U →
      c * targetCount n (core U) ≤ weightedMass w (fun s => s.1) U := by
    intro U hU
    have h := hcore U hU
    rw [hmass, weightedPMF_outerMass] at h
    exact (uniform_fraction_le_scaled_iff n c _ _ hn hc0).mp h
  obtain ⟨flow, hrow, hcol, hs⟩ :=
    (capped_integer_coupling_iff_cores n c w hw).mpr hint
  let joint := flowPMF flow w (n*c) (Nat.mul_pos hn hc0) hrow hw
  have hfirst : joint.map Prod.fst = ρ.map (capSource n) := by
    rw [hmass]
    exact flowPMF_first flow w (n*c) (Nat.mul_pos hn hc0) hrow hw
  have hsecond : joint.map Prod.snd = uniformFin n hn := by
    rw [show joint = flowPMF flow w (n*c) (Nat.mul_pos hn hc0) hrow hw from rfl,
      flowPMF_second flow w (fun _ : Fin n => c) (n*c)
        (Nat.mul_pos hn hc0) hrow hcol hw (by simp), weightedPMF_constant n c hn hc0]
  have hsupport : Supported (fun s i => OnePrimeCompatible (targetValue i) s.1) joint := by
    intro s i hsi
    have hpos : flow s i ≠ 0 := (weightedPMF_support _ _ _ _ (s,i)).mp hsi
    by_contra h
    exact hpos (hs s i h)
  have hrat : HasRationalMass joint :=
    hasRationalMass_weightedPMF _ _ _ (flow_total flow w (n*c) hrow hw)
  obtain ⟨lifted, hl, hs', hr⟩ := rational_coupling_of_capped_coupling ρ (capSource n)
    hρ hc ⟨hfirst, hsecond⟩ hsupport hrat
  refine ⟨lifted.map (fun mi => (mi.1, targetValue mi.2)), ?_, ?_, ?_⟩
  · simpa only [PMF.map_id, id_eq] using map_isCoupling hl id targetValue
  · exact map_supported hs' id targetValue (fun m i h =>
      (compatible_capSource_iff i m).mp h)
  · apply hasRationalMass_map_injective lifted hr
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (targetValue_injective n (Prod.mk.inj h).2)

end Arratia.FiniteReduction
