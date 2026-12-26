module

public import Arratia.PrefixAtoms

@[expose] public section

/-!
# Conditional sampling given the finite prefix

The law given Jₙ = j is defined by normalizing the restriction of the
integer source to that event. All prime coordinates remain independent.
The exact coordinates are deterministic. Every other coordinate is its
multiplicity in j plus a fresh geometric variable.
-/

namespace Arratia.Geometric
open Arithmetic Prefix Cylinder ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal

/-- The one-coordinate sampler in the conditional distribution. -/
noncomputable def prefixSampler (n j q : ℕ) : PMF ℕ :=
  if q ∈ fixedPrimes n j then PMF.pure (j.factorization q)
  else (primeExponent q).map (j.factorization q + ·)

theorem has_prefix {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ∃ m ∈ {x | finiteSource n x = j}, m ∈ (sourceLaw n).support := by
  have h := (finiteSource_support_iff (hj.trans_le hjn) j).mpr ⟨hj,hjn⟩
  obtain ⟨m,hm,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨m,he,hm⟩

/-- The conditional law of the source integer. -/
noncomputable def givenPrefix {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) : PMF ℕ :=
  (sourceLaw n).filter {x | finiteSource n x = j} (has_prefix hj hjn)

theorem givenPrefix_support_iff {n j m : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    m ∈ (givenPrefix hj hjn).support ↔ finiteSource n m = j ∧ m ∈ (sourceLaw n).support :=
  PMF.mem_support_filter_iff _

theorem givenPrefix_apply {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) (m : ℕ) :
    givenPrefix hj hjn m =
      if finiteSource n m = j then sourceLaw n m * (ENNReal.ofReal (prefixMass n j))⁻¹
      else 0 := by
  classical
  rw [givenPrefix, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
    ← finiteSource_apply hj hjn, ← PMF.toOuterMeasure_apply_singleton _ j,
    PMF.toOuterMeasure_map_apply]
  have he : finiteSource n ⁻¹' {j} = {x | finiteSource n x = j} := rfl
  rw [he]
  by_cases h : finiteSource n m = j <;> simp [h]

private theorem filter_event (ρ : PMF ℕ) (E B : Set ℕ) (h : ∃ m ∈ E, m ∈ ρ.support) :
    (ρ.filter E h).toOuterMeasure B =
      ρ.toOuterMeasure (E ∩ B) * (ρ.toOuterMeasure E)⁻¹ := by
  rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro m
  by_cases hE : m ∈ E <;> by_cases hB : m ∈ B <;>
    simp [hE,hB,PMF.filter_apply]

/-- Memorylessness in event form. -/
theorem primeExponent_tail_event {p : ℕ} (hp : p.Prime) (a : ℕ) (B : Set ℕ) :
    (primeExponent p).toOuterMeasure (Set.Ici a ∩ B) =
      (primeExponent p).toOuterMeasure (Set.Ici a) *
      ((primeExponent p).map (a + ·)).toOuterMeasure B := by
  classical
  have hinj : Function.Injective (fun k : ℕ => a+k) := fun _ _ h => Nat.add_left_cancel h
  have hs : Function.support ((Set.Ici a ∩ B).indicator (primeExponent p)) ⊆
      Set.range (fun k => a+k) := by
    intro k hk
    have hle : a ≤ k := by
      by_contra! hh
      simp [not_le.mpr hh] at hk
    exact ⟨k-a,by change a+(k-a) = k; omega⟩
  rw [primeExponent_tail hp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply, ← hinj.tsum_eq hs, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases h : a+k ∈ B <;> simp [h,primeExponent_shift hp]

theorem prefixCoordinate_inter {n q : ℕ} (hq : q ∈ primesUpTo n) (j : ℕ) (B : Set ℕ) :
    (primeExponent q).toOuterMeasure (prefixCoordinate n j q ∩ B) =
      (primeExponent q).toOuterMeasure (prefixCoordinate n j q) *
        (prefixSampler n j q).toOuterMeasure B := by
  classical
  have hiff : q ∈ fixedPrimes n j ↔ q < prefixTop j ∨ q ≤ n/j := by
    simp only [fixedPrimes, Finset.mem_filter, hq, true_and]
  unfold prefixSampler prefixCoordinate
  by_cases h : q < prefixTop j ∨ q ≤ n/j
  · rw [ite_eq_left h,ite_eq_left (hiff.mpr h),PMF.toOuterMeasure_pure_apply]
    by_cases hb : j.factorization q ∈ B
    · rw [ite_eq_left hb, mul_one, Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hb)]
    have hempty : {j.factorization q} ∩ B = ∅ := by ext x; simp; grind
    simp [hb,hempty]
  rw [ite_eq_right h,ite_eq_right (mt hiff.mp h)]
  exact primeExponent_tail_event (mem_primesUpTo.mp hq).2 _ _

private theorem full_event (n : ℕ) (A : ℕ → Set ℕ) :
    (sourceLaw n).toOuterMeasure {m | factorCoordinateEvent A (primeList n) m} =
      ∏ q ∈ primesUpTo n, (primeExponent q).toOuterMeasure (A q) := by
  have hlist : (primeList n).toFinset = primesUpTo n := by
    ext q
    simp [and_comm]
  rw [sourceLaw_factorCoordinateEvent, coordinateEvent_probability,
    ← List.prod_toFinset _ (primeList_nodup n),hlist]

/-- Simultaneous event probabilities in the normalized conditional law. -/
theorem givenPrefix_full {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) (B : ℕ → Set ℕ) :
    (givenPrefix hj hjn).toOuterMeasure {m | factorCoordinateEvent B (primeList n) m} =
      ∏ q ∈ primesUpTo n, (prefixSampler n j q).toOuterMeasure (B q) := by
  let E := {m | finiteSource n m = j}
  let T := {m | factorCoordinateEvent B (primeList n) m}
  have he : E = {m | factorCoordinateEvent (prefixCoordinate n j) (primeList n) m} := by
    ext m
    exact finiteSource_iff_coordinates hj hjn m
  have hi : E ∩ T = {m |
      factorCoordinateEvent (fun q => prefixCoordinate n j q ∩ B q) (primeList n) m} := by
    rw [he]
    ext m
    constructor
    · rintro ⟨h,h'⟩ q hq
      exact ⟨h q hq,h' q hq⟩
    intro h
    exact ⟨fun q hq => (h q hq).1,fun q hq => (h q hq).2⟩
  have hE : (sourceLaw n).toOuterMeasure E = ENNReal.ofReal (prefixMass n j) := by
    rw [← finiteSource_apply hj hjn, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    rfl
  have hm : (sourceLaw n).toOuterMeasure (E ∩ T) =
      (sourceLaw n).toOuterMeasure E *
        ∏ q ∈ primesUpTo n, (prefixSampler n j q).toOuterMeasure (B q) := by
    rw [hi,he,full_event,full_event,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => prefixCoordinate_inter hq j (B q)
  rw [givenPrefix,filter_event _ E T,hm,hE,mul_comm (ENNReal.ofReal _),mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (prefixMass_pos hj)).ne' ENNReal.ofReal_ne_top,
    mul_one]

/-- The conditional law agrees with the kernel used to lift a coupling. -/
theorem givenPrefix_fiber {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    Probability.fiberKernel (sourceLaw n) (finiteSource n) j = givenPrefix hj hjn := by
  have h := (finiteSource_support_iff (hj.trans_le hjn) j).mpr ⟨hj,hjn⟩
  rw [Probability.fiberKernel, dite_eq_left h]
  rfl

/-- The product rule holds for every subset of the primes through n. -/
theorem givenPrefix_cylinder {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (s : Finset ℕ) (hs : s ⊆ primesUpTo n) (A : ℕ → Set ℕ) :
    (givenPrefix hj hjn).toOuterMeasure {m | ∀ q ∈ s, m.factorization q ∈ A q} =
      ∏ q ∈ s, (prefixSampler n j q).toOuterMeasure (A q) := by
  classical
  let B : ℕ → Set ℕ := fun q => if q ∈ s then A q else Set.univ
  have he : {m : ℕ | ∀ q ∈ s, m.factorization q ∈ A q} =
      {m | factorCoordinateEvent B (primeList n) m} := by
    ext m
    constructor
    · intro h q _
      by_cases hq : q ∈ s
      · simpa only [B,ite_eq_left hq] using h q hq
      simp [B,hq]
    intro h q hq
    have hmem : q ∈ primeList n := by simpa [and_comm] using hs hq
    simpa only [B,ite_eq_left hq] using h q hmem
  rw [he,givenPrefix_full]
  symm
  refine Finset.prod_subset_one_on_sdiff hs ?_ ?_
  · intro q hq
    simp only [B,ite_eq_right (Finset.mem_sdiff.mp hq).2]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
  intro q hq
  simp only [B,ite_eq_left hq]

theorem givenPrefix_event {n j q : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (hq : q ∈ primesUpTo n) (A : Set ℕ) :
    (givenPrefix hj hjn).toOuterMeasure {m | m.factorization q ∈ A} =
      (prefixSampler n j q).toOuterMeasure A := by
  simpa using givenPrefix_cylinder hj hjn {q} (Finset.singleton_subset_iff.mpr hq) (fun _ => A)

/-- Each atom of the conditional coordinate law comes from the stated sampler. -/
theorem givenPrefix_marginal {n j q : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (hq : q ∈ primesUpTo n) :
    (givenPrefix hj hjn).map (fun m => m.factorization q) = prefixSampler n j q := by
  ext e
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,
    ← PMF.toOuterMeasure_apply_singleton (prefixSampler n j q)]
  exact givenPrefix_event hj hjn hq {e}

/-- Under the actual conditional measure, all prime exponents are independent. -/
theorem givenPrefix_independent {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    iIndepFun (fun q : ↥(primesUpTo n) => fun m : ℕ => m.factorization q.val)
      (givenPrefix hj hjn).toMeasure := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A _
  let f : ↥(primesUpTo n) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let B : ℕ → Set ℕ := fun q => if h : q ∈ primesUpTo n then A ⟨q,h⟩ else Set.univ
  have hs : s.map f ⊆ primesUpTo n := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hq
    exact p.property
  have he : (⋂ p ∈ s, (fun m : ℕ => m.factorization p.val) ⁻¹' A p) =
      {m : ℕ | ∀ q ∈ s.map f, m.factorization q ∈ B q} := by
    ext m
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
      simpa only [B, f, Function.Embedding.coeFn_mk, dite_eq_left p.property] using h p hp
    intro h p hp
    simpa only [B, f, Function.Embedding.coeFn_mk, dite_eq_left p.property] using
      h (f p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [he, PMF.toMeasure_apply_eq_toOuterMeasure, givenPrefix_cylinder hj hjn _ hs B,
    Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  intro p _
  change (prefixSampler n j p.val).toOuterMeasure (B p.val) =
    (givenPrefix hj hjn).toMeasure {m | m.factorization p.val ∈ A p}
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, givenPrefix_event hj hjn p.property]
  simp only [B,dite_eq_left p.property]

end Arratia.Geometric
