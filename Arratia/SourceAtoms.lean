module

public import Arratia.JointLaw

@[expose] public section

/-!
# Individual atoms of the geometric integer law

The event fixing every coordinate has a product probability. On the
support, reconstruction identifies that event with a single integer.
The denominator of the product formula is precisely that integer.
-/

namespace Arratia.Geometric
open Arithmetic Cylinder
open scoped BigOperators ENNReal

/-- Fixing all prime exponents gives a single atom on the source support. -/
theorem sourceLaw_apply_of_reconstruct {n m : ℕ}
    (hr : (∏ q ∈ primesUpTo n, q ^ m.factorization q) = m) :
    sourceLaw n m = ENNReal.ofReal (alpha (n+1) / m) := by
  let A := fun q : ℕ => ({m.factorization q} : Set ℕ)
  have hatom : sourceLaw n m =
      (sourceLaw n).toOuterMeasure {x | factorCoordinateEvent A (primeList n) x} := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      obtain rfl : x = m := hx
      exact ⟨fun _ _ => rfl,hs⟩
    rintro ⟨hx,hs⟩
    refine ⟨?_,hs⟩
    change x = m
    refine (JointLaw.reconstruct hs).symm.trans (Eq.trans ?_ hr)
    refine Finset.prod_congr rfl fun q hq => ?_
    have hmem : q ∈ primeList n := by simpa [and_comm] using hq
    exact congrArg (q ^ ·) (show x.factorization q = m.factorization q from hx q hmem)
  have hlist : (primeList n).toFinset = primesUpTo n := by
    ext q
    simp [and_comm]
  rw [hatom, sourceLaw_factorCoordinateEvent, coordinateEvent_probability,
    ← List.prod_toFinset _ (primeList_nodup n), hlist]
  calc
    _ = ∏ q ∈ primesUpTo n,
        ENNReal.ofReal ((q:ℝ)⁻¹ ^ m.factorization q * (1 - (q:ℝ)⁻¹)) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          rw [show A q = {m.factorization q} from rfl, PMF.toOuterMeasure_apply_singleton,
            primeExponent_apply (mem_primesUpTo.mp hq).2]
    _ = ENNReal.ofReal (∏ q ∈ primesUpTo n,
          (q:ℝ)⁻¹ ^ m.factorization q * (1 - (q:ℝ)⁻¹)) := by
          apply (ENNReal.ofReal_prod_of_nonneg _).symm
          intro q hq
          have hp := (mem_primesUpTo.mp hq).2
          have h1 : (1:ℝ) ≤ q := by exact_mod_cast hp.one_le
          exact mul_nonneg (by positivity) (sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr h1))
    _ = _ := by
          have hp : (∏ q ∈ primesUpTo n, (q:ℝ)⁻¹ ^ m.factorization q) = (m:ℝ)⁻¹ := by
            simp_rw [inv_pow]
            rw [Finset.prod_inv_distrib]
            congr 1
            exact_mod_cast hr
          rw [Finset.prod_mul_distrib, hp, div_eq_mul_inv, mul_comm]
          rfl

/-- Point probability at each supported integer, including the empty prime list. -/
theorem sourceLaw_apply {n m : ℕ} (hm : m ∈ (sourceLaw n).support) :
    sourceLaw n m = ENNReal.ofReal (alpha (n+1) / m) :=
  sourceLaw_apply_of_reconstruct (JointLaw.reconstruct hm)

/-- The source support consists of the positive integers with all prime factors at most n. -/
theorem sourceLaw_support_iff (n m : ℕ) :
    m ∈ (sourceLaw n).support ↔ 0 < m ∧ m.primeFactors ⊆ primesUpTo n := by
  constructor
  · intro hm
    refine ⟨Deficit.sourceLaw_support_pos hm,?_⟩
    rw [← Nat.support_factorization]
    obtain ⟨es,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    intro p hp
    by_contra h
    have hnot : p ∉ primeList n := by simpa [and_comm] using h
    exact (Finsupp.mem_support_iff.mp hp) (Capping.factorization_powProduct_notMem
      (fun q hq => (mem_primeList.mp hq).1) es hnot)
  rintro ⟨hm,hsub⟩
  have hr : (∏ q ∈ primesUpTo n, q ^ m.factorization q) = m := by
    rw [← Nat.support_factorization] at hsub
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    rw [Finsupp.prod] at h
    refine Eq.trans (Finset.prod_subset hsub ?_).symm h
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp,pow_zero]
  rw [PMF.mem_support_iff, sourceLaw_apply_of_reconstruct hr]
  exact (ENNReal.ofReal_pos.mpr (div_pos (alpha_pos _) (by positivity))).ne'

/-- The atom formula with its exact support condition. -/
theorem sourceLaw_apply_ite (n m : ℕ) :
    sourceLaw n m = if 0 < m ∧ m.primeFactors ⊆ primesUpTo n then
      ENNReal.ofReal (alpha (n+1) / m) else 0 := by
  split_ifs with h
  · exact sourceLaw_apply ((sourceLaw_support_iff n m).mpr h)
  exact (PMF.apply_eq_zero_iff _ _).mpr (mt (sourceLaw_support_iff n m).mp h)

/-- The unbounded integer source has nonnegative rational mass at every point. -/
theorem sourceLaw_hasRationalMass (n : ℕ) : Probability.HasRationalMass (sourceLaw n) := by
  intro m
  by_cases h : m ∈ (sourceLaw n).support
  · let q := (∏ p ∈ primesBelow (n+1), (1 - (p:ℚ)⁻¹)) / (m:ℚ)
    have hq : (q:ℝ) = alpha (n+1) / m := by simp [q,alpha]
    refine ⟨q, Rat.cast_nonneg (K:=ℝ) |>.mp ?_, ?_⟩
    · rw [hq]
      exact div_nonneg (alpha_nonneg _) (Nat.cast_nonneg m)
    rw [hq]
    exact sourceLaw_apply h
  exact ⟨0, le_rfl, by simp [(PMF.apply_eq_zero_iff _ _).mpr h]⟩

end Arratia.Geometric
