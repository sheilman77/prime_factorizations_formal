module

public import Arratia.Hall
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Probability distributions and restoration of a capped source

This file turns an integer transport into a genuine probability mass function.
It also proves the general kernel-lifting step used to restore an uncapped
source.  The identity saying that a particular kernel restores a prescribed
source distribution is an explicit hypothesis, not an axiom.
-/

namespace Arratia.Probability

open scoped BigOperators ENNReal

variable {S T M : Type*}

/-- A joint probability mass function with the specified two marginals. -/
def IsCoupling (joint : PMF (S × T)) (μ : PMF S) (ν : PMF T) : Prop :=
  joint.map Prod.fst = μ ∧ joint.map Prod.snd = ν

/-- Every atom of positive probability satisfies the stated relation. -/
def Supported (r : S → T → Prop) (joint : PMF (S × T)) : Prop :=
  ∀ s t, (s, t) ∈ joint.support → r s t

/-- Every atom is an explicitly nonnegative rational probability. -/
def HasRationalMass {α : Type*} (μ : PMF α) : Prop :=
  ∀ a, ∃ q : ℚ, 0 ≤ q ∧ μ a = ENNReal.ofReal (q : ℝ)

/-- An implication between events on the support of a joint law gives the
corresponding probability inequality between its marginals. -/
theorem event_bound_of_coupling {joint : PMF (S × T)} {μ : PMF S} {ν : PMF T}
    (hjoint : IsCoupling joint μ ν) (A : Set S) (B : Set T)
    (himp : ∀ s t, (s,t) ∈ joint.support → t ∈ B → s ∈ A) :
    ν.toOuterMeasure B ≤ μ.toOuterMeasure A := by
  rw [← hjoint.2, ← hjoint.1]
  simp only [PMF.toOuterMeasure_map_apply]
  apply joint.toOuterMeasure_mono
  rintro ⟨s,t⟩ ⟨hB,hst⟩
  exact himp s t hst hB

/-- The core probability inequality is necessary for every one-prime
coupling, without finiteness or rationality assumptions on the source. -/
theorem core_bound_of_onePrime_coupling {joint : PMF (ℕ × ℕ)} {ρ ν : PMF ℕ}
    (hjoint : IsCoupling joint ρ ν)
    (hcompatible : Supported (fun m k => Hall.OnePrimeCompatible k m) joint)
    (U : Set ℕ) (hU : Hall.DivUpset U) :
    ν.toOuterMeasure (Hall.core U) ≤ ρ.toOuterMeasure U := by
  apply event_bound_of_coupling hjoint U (Hall.core U)
  intro m k hmk hk
  rcases hcompatible m k hmk with hkm | ⟨p,hp,hpk,hdiv⟩
  · exact hU hkm hk.1
  · exact hU hdiv (hk.2 p hp hpk)

/-- Apply deterministic functions to both coordinates of a coupling. -/
theorem map_isCoupling {S' T' : Type*} {joint : PMF (S × T)} {μ : PMF S} {ν : PMF T}
    (hjoint : IsCoupling joint μ ν) (f : S → S') (g : T → T') :
    IsCoupling (joint.map fun st => (f st.1, g st.2)) (μ.map f) (ν.map g) := by
  constructor
  · rw [PMF.map_comp, ← hjoint.1, PMF.map_comp]
    rfl
  · rw [PMF.map_comp, ← hjoint.2, PMF.map_comp]
    rfl

theorem map_supported {S' T' : Type*} {joint : PMF (S × T)}
    {r : S → T → Prop} (hjoint : Supported r joint) (f : S → S') (g : T → T')
    {r' : S' → T' → Prop} (hr : ∀ s t, r s t → r' (f s) (g t)) :
    Supported r' (joint.map fun st => (f st.1, g st.2)) := by
  intro s' t' h
  obtain ⟨⟨s,t⟩, hst, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact hr s t (hjoint s t hst)

/-- Replace the first coordinate using a probability kernel. -/
noncomputable def liftFirst (joint : PMF (S × T)) (κ : S → PMF M) : PMF (M × T) :=
  joint.bind fun st => (κ st.1).map fun m => (m, st.2)

theorem liftFirst_first (joint : PMF (S × T)) (κ : S → PMF M) :
    (liftFirst joint κ).map Prod.fst = (joint.map Prod.fst).bind κ := by
  rw [liftFirst, PMF.map_bind, PMF.bind_map]
  congr 1
  funext st
  rw [PMF.map_comp]
  exact PMF.map_id _

theorem liftFirst_second (joint : PMF (S × T)) (κ : S → PMF M) :
    (liftFirst joint κ).map Prod.snd = joint.map Prod.snd := by
  rw [liftFirst, PMF.map_bind]
  change (joint.bind fun st => ((κ st.1).map fun m => (m, st.2)).map Prod.snd) =
    joint.bind (PMF.pure ∘ Prod.snd)
  congr 1
  funext st
  rw [PMF.map_comp]
  exact PMF.map_const _ _

theorem liftFirst_isCoupling {joint : PMF (S × T)} {μ : PMF S} {ν : PMF T}
    (hjoint : IsCoupling joint μ ν) (κ : S → PMF M) {ρ : PMF M}
    (hrestore : μ.bind κ = ρ) : IsCoupling (liftFirst joint κ) ρ ν := by
  constructor
  · rw [liftFirst_first, hjoint.1, hrestore]
  · rw [liftFirst_second, hjoint.2]

theorem liftFirst_supported {joint : PMF (S × T)} {r : S → T → Prop}
    (hjoint : Supported r joint) (κ : S → PMF M) {R : M → T → Prop}
    (hextend : ∀ s t m, r s t → m ∈ (κ s).support → R m t) :
    Supported R (liftFirst joint κ) := by
  intro m t hmt
  obtain ⟨⟨s, t'⟩, hst, hmt'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmt
  obtain ⟨m', hm', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmt'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact hextend s t' m' (hjoint s t' hst) hm'

/-- Source divisibility is sufficient to preserve one-prime compatibility
when restoring an uncapped integer from a capped integer. -/
theorem liftFirst_onePrime {joint : PMF (ℕ × ℕ)} {μ ν : PMF ℕ}
    (hjoint : IsCoupling joint μ ν)
    (hcompatible : Supported (fun s n => Hall.OnePrimeCompatible n s) joint)
    (κ : ℕ → PMF ℕ) {ρ : PMF ℕ} (hrestore : μ.bind κ = ρ)
    (hdivides : ∀ s m, m ∈ (κ s).support → s ∣ m) :
    IsCoupling (liftFirst joint κ) ρ ν ∧
      Supported (fun m n => Hall.OnePrimeCompatible n m) (liftFirst joint κ) := by
  exact ⟨liftFirst_isCoupling hjoint κ hrestore,
    liftFirst_supported hcompatible κ (fun s n m h hs =>
      Hall.compatible_mono_source (hdivides s m hs) h)⟩

/-! ## Disintegration along a deterministic cap

Conditioning a discrete source on its cap gives an explicit restoration
kernel.  This works for any probability mass function, including an unbounded
geometric source; no truncation of its law is made.
-/

/-- The original source conditioned on one cap value.  At cap values of zero
probability the fallback law is immaterial. -/
noncomputable def fiberKernel (ρ : PMF M) (cap : M → S) (s : S) : PMF M := by
  classical
  exact if hs : s ∈ (ρ.map cap).support then
    ρ.filter {m | cap m = s} (by
      obtain ⟨m, hm, hcap⟩ := (PMF.mem_support_map_iff cap ρ s).mp hs
      exact ⟨m, hcap, hm⟩)
    else ρ

theorem fiberKernel_support (ρ : PMF M) (cap : M → S) {s : S}
    (hs : s ∈ (ρ.map cap).support) {m : M}
    (hm : m ∈ (fiberKernel ρ cap s).support) : cap m = s := by
  classical
  simp only [fiberKernel, dite_eq_left hs] at hm
  exact ((PMF.mem_support_filter_iff _).mp hm).1

open scoped Classical in
/-- Bayes' cancellation identity, valid also on fibers of zero probability. -/
theorem fiberKernel_mass (ρ : PMF M) (cap : M → S) (s : S) (m : M) :
    (ρ.map cap) s * fiberKernel ρ cap s m = if cap m = s then ρ m else 0 := by
  classical
  by_cases hs : s ∈ (ρ.map cap).support
  · rw [fiberKernel, dite_eq_left hs, PMF.filter_apply]
    have hsum : (∑' a, ({m | cap m = s} : Set M).indicator ρ a) =
        (ρ.map cap) s := by
      simp only [PMF.map_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      simp only [eq_comm]
    rw [hsum]
    by_cases hm : cap m = s
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, ite_true]
      rw [← mul_assoc, mul_comm ((ρ.map cap) s) (ρ m)]
      exact ENNReal.mul_inv_cancel_right ((PMF.mem_support_iff _ _).mp hs)
        ((ρ.map cap).apply_ne_top s)
    · simp [hm]
  · have hzero : (ρ.map cap) s = 0 := by
      simpa only [PMF.mem_support_iff, not_not] using hs
    rw [hzero, zero_mul]
    by_cases hm : cap m = s
    · rw [ite_eq_left hm]
      symm
      by_contra hp
      apply hs
      exact (PMF.mem_support_map_iff cap ρ s).mpr
        ⟨m, (PMF.mem_support_iff _ _).mpr hp, hm⟩
    · simp [hm]

/-- The conditioned kernel restores the entire original distribution. -/
theorem fiberKernel_restores (ρ : PMF M) (cap : M → S) :
    (ρ.map cap).bind (fiberKernel ρ cap) = ρ := by
  classical
  ext m
  simp only [PMF.bind_apply, fiberKernel_mass]
  rw [tsum_eq_single (cap m)]
  · simp
  · intro s hs
    simp [Ne.symm hs]

/-- Every coupling of a deterministic cap lifts to a coupling of the full
source.  The relation is transported along the cap itself. -/
theorem coupling_of_capped_coupling (ρ : PMF M) (cap : M → S)
    {ν : PMF T} {joint : PMF (S × T)}
    (hjoint : IsCoupling joint (ρ.map cap) ν)
    {r : S → T → Prop} (hrelation : Supported r joint) :
    ∃ lifted : PMF (M × T), IsCoupling lifted ρ ν ∧
      Supported (fun m t => r (cap m) t) lifted := by
  refine ⟨liftFirst joint (fiberKernel ρ cap),
    liftFirst_isCoupling hjoint _ (fiberKernel_restores ρ cap), ?_⟩
  intro m t hmt
  obtain ⟨⟨s, t'⟩, hst, hmt'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmt
  obtain ⟨m', hm', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmt'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hs : s ∈ (ρ.map cap).support := by
    rw [← hjoint.1]
    exact (PMF.mem_support_map_iff Prod.fst joint s).mpr ⟨(s,t'), hst, rfl⟩
  rw [fiberKernel_support ρ cap hs hm']
  exact hrelation s t' hst

/-- Capping an integer source by its gcd with a common target multiple loses
no one-prime couplings.  The source law can be any discrete probability law. -/
theorem onePrime_coupling_of_gcd_coupling (ρ ν : PMF ℕ) (L : ℕ)
    {joint : PMF (ℕ × ℕ)}
    (hjoint : IsCoupling joint (ρ.map fun m => Nat.gcd m L) ν)
    (hcompatible : Supported (fun s n => Hall.OnePrimeCompatible n s) joint) :
    ∃ lifted : PMF (ℕ × ℕ), IsCoupling lifted ρ ν ∧
      Supported (fun m n => Hall.OnePrimeCompatible n m) lifted := by
  obtain ⟨lifted, hl, hs⟩ := coupling_of_capped_coupling ρ
    (fun m => Nat.gcd m L) hjoint hcompatible
  exact ⟨lifted, hl, fun m n h =>
    Hall.compatible_mono_source (Nat.gcd_dvd_left m L) (hs m n h)⟩

/-! ## Integer weights as probability masses -/

section IntegerWeights

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Exact normalization of natural weights by their positive total. -/
theorem sum_normalizedWeights (w : α → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hw : (∑ a, w a) = Q) :
    (∑ a, (w a : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹) = 1 := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, hw]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hQ.ne') (by simp)

/-- A genuine `PMF`, not merely a matrix of normalized rational numbers. -/
noncomputable def weightedPMF (w : α → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hw : (∑ a, w a) = Q) : PMF α :=
  PMF.ofFintype (fun a => (w a : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹)
    (sum_normalizedWeights w Q hQ hw)

@[simp] theorem weightedPMF_apply (w : α → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hw : (∑ a, w a) = Q) (a : α) :
    weightedPMF w Q hQ hw a = (w a : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹ := rfl

theorem weightedPMF_support (w : α → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hw : (∑ a, w a) = Q) (a : α) :
    a ∈ (weightedPMF w Q hQ hw).support ↔ w a ≠ 0 := by
  simp [PMF.mem_support_iff]

/-- Row sums give the total mass of an integer transport. -/
theorem flow_total (flow : α → β → ℕ) (w : α → ℕ) (Q : ℕ)
    (hrow : ∀ a, (∑ b, flow a b) = w a) (hw : (∑ a, w a) = Q) :
    (∑ ab : α × β, flow ab.1 ab.2) = Q := by
  rw [Fintype.sum_prod_type]
  simpa only [hrow] using hw

/-- Normalize a transport to a joint probability distribution. -/
noncomputable def flowPMF (flow : α → β → ℕ) (w : α → ℕ) (Q : ℕ)
    (hQ : 0 < Q) (hrow : ∀ a, (∑ b, flow a b) = w a)
    (hw : (∑ a, w a) = Q) : PMF (α × β) :=
  weightedPMF (fun ab => flow ab.1 ab.2) Q hQ (flow_total flow w Q hrow hw)

theorem flowPMF_first (flow : α → β → ℕ) (w : α → ℕ) (Q : ℕ)
    (hQ : 0 < Q) (hrow : ∀ a, (∑ b, flow a b) = w a)
    (hw : (∑ a, w a) = Q) :
    (flowPMF flow w Q hQ hrow hw).map Prod.fst = weightedPMF w Q hQ hw := by
  classical
  ext a
  simp only [PMF.map_apply, tsum_fintype, flowPMF, weightedPMF_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hrow]

theorem flowPMF_second (flow : α → β → ℕ) (w : α → ℕ) (v : β → ℕ) (Q : ℕ)
    (hQ : 0 < Q) (hrow : ∀ a, (∑ b, flow a b) = w a)
    (hcol : ∀ b, (∑ a, flow a b) = v b)
    (hw : (∑ a, w a) = Q) (hv : (∑ b, v b) = Q) :
    (flowPMF flow w Q hQ hrow hw).map Prod.snd = weightedPMF v Q hQ hv := by
  classical
  ext b
  simp only [PMF.map_apply, tsum_fintype, flowPMF, weightedPMF_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hcol]

/-- Finite integer weighted Hall produces a supported probability coupling
with exactly the normalized prescribed marginals. -/
theorem pmf_coupling_of_integerHall [DecidableEq α] [DecidableEq β]
    (w : α → ℕ) (v : β → ℕ) (r : α → β → Prop) [DecidableRel r]
    (Q : ℕ) (hQ : 0 < Q) (hw : (∑ a, w a) = Q) (hv : (∑ b, v b) = Q)
    (hHall : ∀ A : Finset α, (∑ a ∈ A, w a) ≤
      ∑ b ∈ Hall.finiteNeighborhood r A, v b) :
    ∃ joint : PMF (α × β),
      IsCoupling joint (weightedPMF w Q hQ hw) (weightedPMF v Q hQ hv) ∧
      Supported r joint := by
  obtain ⟨flow, hrow, hcol, hs⟩ :=
    Hall.integer_weightedHall w v r (hw.trans hv.symm) hHall
  refine ⟨flowPMF flow w Q hQ hrow hw,
    ⟨flowPMF_first flow w Q hQ hrow hw,
      flowPMF_second flow w v Q hQ hrow hcol hw hv⟩, ?_⟩
  intro a b hab
  have hpos : flow a b ≠ 0 :=
    (weightedPMF_support _ _ _ _ (a,b)).mp hab
  by_contra h
  exact hpos (hs a b h)

end IntegerWeights

/-- The uniform probability distribution on `Fin n`, for a positive cutoff. -/
noncomputable def uniformFin (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  weightedPMF (fun _ : Fin n => 1) n hn (by simp)

@[simp] theorem uniformFin_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    uniformFin n hn i = (n : ℝ≥0∞)⁻¹ := by
  simp [uniformFin]

/-- Multiplying all uniform integer atom weights by a common positive
integer leaves the resulting probability distribution unchanged. -/
theorem weightedPMF_constant (n c : ℕ) (hn : 0 < n) (hc : 0 < c) :
    weightedPMF (fun _ : Fin n => c) (n*c) (Nat.mul_pos hn hc) (by simp) =
      uniformFin n hn := by
  ext i
  simp only [weightedPMF_apply, uniformFin_apply, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  calc
    (c : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)⁻¹) =
      ((c : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹) * (n : ℝ≥0∞)⁻¹ := by ac_rfl
    _ = (n : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hc.ne') (by simp), one_mul]

end Arratia.Probability
