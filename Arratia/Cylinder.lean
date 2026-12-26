module

public import Arratia.Geometric
public import Arratia.Prefix
public import Arratia.Arithmetic
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-!
# Exact probabilities of prime-exponent entry cylinders

The independent-coordinate event product is proved from PMF bind/map.
Its entry-cylinder specialization fixes every exponent below a prime p,
requires a lower bound at p, and leaves all larger primes unrestricted.
-/

namespace Arratia.Cylinder

open Geometric Arithmetic
open scoped BigOperators ENNReal

/-- A cylinder event on a complete list of independent exponent coordinates. -/
def coordinateEvent (A : ℕ → Set ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | p :: ps, e :: es => e ∈ A p ∧ coordinateEvent A ps es
  | _, _ => False

/-- Exact probabilities of arbitrary independent coordinate events. -/
theorem coordinateEvent_probability (A : ℕ → Set ℕ) (ps : List ℕ) :
    (exponentVector ps).toOuterMeasure {es | coordinateEvent A ps es} =
      (ps.map (fun p => (primeExponent p).toOuterMeasure (A p))).prod := by
  classical
  induction ps with
  | nil =>
    rw [exponentVector_nil, PMF.toOuterMeasure_pure_apply]
    simp [coordinateEvent]
  | cons p ps ih =>
    rw [exponentVector_cons, PMF.toOuterMeasure_bind_apply]
    have hinner (e : ℕ) :
        ((exponentVector ps).map (List.cons e)).toOuterMeasure
            {es | coordinateEvent A (p :: ps) es} =
          if e ∈ A p then (exponentVector ps).toOuterMeasure
            {es | coordinateEvent A ps es} else 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases he : e ∈ A p
      · rw [ite_eq_left he]
        congr 1
        ext es
        simp [coordinateEvent, he]
      · rw [ite_eq_right he]
        have hempty : (List.cons e) ⁻¹' {es | coordinateEvent A (p :: ps) es} = ∅ := by
          ext es
          simp [coordinateEvent, he]
        rw [hempty]
        simp
    simp_rw [hinner, ih]
    simp only [List.map_cons, List.prod_cons]
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro e
    by_cases he : e ∈ A p <;> simp [he]

/-- The coordinate specification of an increasing-prime prefix ending at p. -/
def entryCoordinate (p : ℕ) (exponents : ℕ → ℕ) (q : ℕ) : Set ℕ :=
  if q < p then {exponents q} else if q = p then Set.Ici (exponents q) else Set.univ

/-- The real probability factor supplied by an individual prime coordinate. -/
noncomputable def entryFactor (p : ℕ) (exponents : ℕ → ℕ) (q : ℕ) : ℝ :=
  (if q < p then 1 - (q : ℝ)⁻¹ else 1) *
    (if q ≤ p then (q : ℝ)⁻¹ ^ exponents q else 1)

theorem entryCoordinate_probability (p : ℕ) (exponents : ℕ → ℕ)
    {q : ℕ} (hq : q.Prime) :
    (primeExponent q).toOuterMeasure (entryCoordinate p exponents q) =
      ENNReal.ofReal (entryFactor p exponents q) := by
  by_cases hlt : q < p
  · rw [entryCoordinate, ite_eq_left hlt, PMF.toOuterMeasure_apply_singleton,
      primeExponent_apply hq]
    simp [entryFactor, hlt, hlt.le, mul_comm]
  · by_cases heq : q = p
    · subst q
      rw [entryCoordinate, ite_eq_right (lt_irrefl p), ite_eq_left rfl, primeExponent_tail hq]
      simp [entryFactor]
    · have hgt : p < q := by omega
      rw [entryCoordinate, ite_eq_right hlt, ite_eq_right heq, PMF.toOuterMeasure_apply]
      simp [entryFactor, hlt, Nat.not_le.mpr hgt]

theorem entryFactor_nonneg (p : ℕ) (exponents : ℕ → ℕ) {q : ℕ} (hq : q.Prime) :
    0 ≤ entryFactor p exponents q := by
  unfold entryFactor
  apply mul_nonneg
  · split_ifs
    · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
      exact sub_nonneg.mpr ((inv_le_one₀ hq0).mpr hq1)
    · norm_num
  · split_ifs <;> positivity

/-- The integer encoded by the specified exponents through p. -/
def primePowerPrefix (p : ℕ) (exponents : ℕ → ℕ) : ℕ :=
  ∏ q ∈ primesUpTo p, q ^ exponents q

theorem entryFactor_product (n p : ℕ) (hpn : p ≤ n) (exponents : ℕ → ℕ) :
    (∏ q ∈ primesUpTo n, entryFactor p exponents q) =
      alpha p / (primePowerPrefix p exponents : ℝ) := by
  have hbelow : (primesUpTo n).filter (fun q => q < p) = primesBelow p := by
    ext q
    simp only [Finset.mem_filter, mem_primesUpTo, mem_primesBelow]
    constructor
    · rintro ⟨⟨hqn, hq⟩, hqp⟩
      exact ⟨hqp, hq⟩
    · rintro ⟨hqp, hq⟩
      exact ⟨⟨by omega, hq⟩, hqp⟩
  have hup : (primesUpTo n).filter (fun q => q ≤ p) = primesUpTo p := by
    ext q
    simp only [Finset.mem_filter, mem_primesUpTo]
    constructor
    · rintro ⟨⟨hqn, hq⟩, hqp⟩
      exact ⟨hqp, hq⟩
    · rintro ⟨hqp, hq⟩
      exact ⟨⟨hqp.trans hpn, hq⟩, hqp⟩
  unfold entryFactor
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, hbelow, hup]
  have hinv : (∏ q ∈ primesUpTo p, (q : ℝ)⁻¹ ^ exponents q) =
      (primePowerPrefix p exponents : ℝ)⁻¹ := by
    simp_rw [inv_pow]
    rw [Finset.prod_inv_distrib]
    simp [primePowerPrefix]
  rw [hinv, div_eq_mul_inv]
  rfl

/-- Exact coordinate-cylinder probability with no probability formula
assumed as an input. -/
theorem entryCylinder_probability (n p : ℕ) (hpn : p ≤ n) (exponents : ℕ → ℕ) :
    (exponentVector (primeList n)).toOuterMeasure
        {es | coordinateEvent (entryCoordinate p exponents) (primeList n) es} =
      ENNReal.ofReal (alpha p / (primePowerPrefix p exponents : ℝ)) := by
  rw [coordinateEvent_probability]
  have hlist : ((primeList n).map
      (fun q => (primeExponent q).toOuterMeasure (entryCoordinate p exponents q))).prod =
      ∏ q ∈ primesUpTo n,
        (primeExponent q).toOuterMeasure (entryCoordinate p exponents q) := by
    rw [← List.prod_toFinset _ (primeList_nodup n)]
    simp [primeList, primesUpTo]
  rw [hlist]
  calc
    (∏ q ∈ primesUpTo n,
      (primeExponent q).toOuterMeasure (entryCoordinate p exponents q)) =
        ∏ q ∈ primesUpTo n, ENNReal.ofReal (entryFactor p exponents q) := by
          apply Finset.prod_congr rfl
          intro q hq
          exact entryCoordinate_probability p exponents (mem_primesUpTo.mp hq).2
    _ = ENNReal.ofReal (∏ q ∈ primesUpTo n, entryFactor p exponents q) :=
      (ENNReal.ofReal_prod_of_nonneg
        (fun q hq => entryFactor_nonneg p exponents (mem_primesUpTo.mp hq).2)).symm
    _ = _ := by rw [entryFactor_product n p hpn exponents]

/-- The denominator for a prime word is its ordinary integer product. -/
theorem primePowerPrefix_count (p : ℕ) (a : List ℕ)
    (ha : ∀ q ∈ a, q.Prime ∧ q ≤ p) : primePowerPrefix p (fun q => a.count q) = a.prod := by
  symm
  apply Finset.prod_list_count_of_subset
  intro q hq
  obtain ⟨hqprime, hqp⟩ := ha q (List.mem_toFinset.mp hq)
  exact mem_primesUpTo.mpr ⟨hqp, hqprime⟩

/-- The exact α_p / product(a) probability of the coordinate event associated
with a prime word whose factors are all at most p. -/
theorem wordCoordinateCylinder_probability (n p : ℕ) (hpn : p ≤ n) (a : List ℕ)
    (ha : ∀ q ∈ a, q.Prime ∧ q ≤ p) :
    (exponentVector (primeList n)).toOuterMeasure
        {es | coordinateEvent (entryCoordinate p (fun q => a.count q)) (primeList n) es} =
      ENNReal.ofReal (alpha p / (a.prod : ℝ)) := by
  rw [entryCylinder_probability n p hpn, primePowerPrefix_count p a ha]

/-! ## The same events on the actual source integer -/

/-- Express coordinate conditions using the genuine prime factorization of
an integer, rather than an independent list of formal variables. -/
def factorCoordinateEvent (A : ℕ → Set ℕ) (ps : List ℕ) (m : ℕ) : Prop :=
  ∀ q ∈ ps, m.factorization q ∈ A q

/-- Distinct prime coordinates in a complete source vector agree exactly
with the corresponding prime factorization exponents of its product. -/
theorem coordinateEvent_iff_factorization (A : ℕ → Set ℕ) {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (es : List ℕ) (hlen : es.length = ps.length) :
    coordinateEvent A ps es ↔ factorCoordinateEvent A ps (sourceInteger ps es) := by
  induction ps generalizing es with
  | nil =>
    have he : es = [] := List.length_eq_zero_iff.mp hlen
    subst es
    simp [coordinateEvent, factorCoordinateEvent]
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hlen' : es.length = ps.length := by simpa using hlen
      have hp := hprime p (by simp)
      have hrest : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
      have hpnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
      have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
      have hhead : (sourceInteger (p :: ps) (e :: es)).factorization p = e := by
        change (Capping.powProduct (p :: ps) (e :: es)).factorization p = e
        rw [Capping.powProduct_cons,
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Capping.powProduct_ne_zero hrest es),
          add_apply, hp.factorization_pow, Finsupp.single_apply, ite_eq_left rfl,
          Capping.factorization_powProduct_notMem hrest es hpnot, add_zero]
      have htail (q : ℕ) (hq : q ∈ ps) :
          (sourceInteger (p :: ps) (e :: es)).factorization q =
            (sourceInteger ps es).factorization q := by
        have hpq : p ≠ q := by intro h; exact hpnot (h.symm ▸ hq)
        change (Capping.powProduct (p :: ps) (e :: es)).factorization q =
          (Capping.powProduct ps es).factorization q
        rw [Capping.powProduct_cons,
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Capping.powProduct_ne_zero hrest es),
          add_apply, hp.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hpq), zero_add]
      change (e ∈ A p ∧ coordinateEvent A ps es) ↔
        ∀ q ∈ p :: ps, (sourceInteger (p :: ps) (e :: es)).factorization q ∈ A q
      rw [ih hrest hnd es hlen']
      constructor
      · rintro ⟨he, ht⟩ q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa [hhead] using he
        · rw [htail q hq]
          exact ht q hq
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [hhead] using h p (by simp)
        · intro q hq
          rw [← htail q hq]
          exact h q (by simp [hq])

/-- The factorization event of the actual source has the same probability
as the independently sampled coordinate event. -/
theorem sourceLaw_factorCoordinateEvent (n : ℕ) (A : ℕ → Set ℕ) :
    (sourceLaw n).toOuterMeasure {m | factorCoordinateEvent A (primeList n) m} =
      (exponentVector (primeList n)).toOuterMeasure
        {es | coordinateEvent A (primeList n) es} := by
  rw [sourceLaw, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext es
  constructor
  · rintro ⟨he, hs⟩
    refine ⟨?_, hs⟩
    exact (coordinateEvent_iff_factorization A
      (fun p hp => (mem_primeList.mp hp).1) (primeList_nodup n) es
      (exponentVector_length hs)).mpr he
  · rintro ⟨he, hs⟩
    refine ⟨?_, hs⟩
    exact (coordinateEvent_iff_factorization A
      (fun p hp => (mem_primeList.mp hp).1) (primeList_nodup n) es
      (exponentVector_length hs)).mp he

/-- The entry-cylinder condition on the actual source integer. -/
def factorEntryCylinder (n p : ℕ) (exponents : ℕ → ℕ) : Set ℕ :=
  {m | factorCoordinateEvent (entryCoordinate p exponents) (primeList n) m}

/-- Exact α_p / prime-power-product mass on actual integers. -/
theorem factorEntryCylinder_probability (n p : ℕ) (hpn : p ≤ n) (exponents : ℕ → ℕ) :
    (sourceLaw n).toOuterMeasure (factorEntryCylinder n p exponents) =
      ENNReal.ofReal (alpha p / (primePowerPrefix p exponents : ℝ)) := by
  rw [factorEntryCylinder, sourceLaw_factorCoordinateEvent]
  exact entryCylinder_probability n p hpn exponents

/-- The word-profile version has exactly the probability stated in the
manuscript: α_p divided by the product of that prime word. -/
theorem factorWordCylinder_probability (n p : ℕ) (hpn : p ≤ n) (a : List ℕ)
    (ha : ∀ q ∈ a, q.Prime ∧ q ≤ p) :
    (sourceLaw n).toOuterMeasure (factorEntryCylinder n p (fun q => a.count q)) =
      ENNReal.ofReal (alpha p / (a.prod : ℝ)) := by
  rw [factorEntryCylinder_probability n p hpn, primePowerPrefix_count p a ha]

/-- The real-valued version used in the orientation charging inequality. -/
theorem factorWordCylinder_probability_toReal (n p : ℕ) (hpn : p ≤ n) (a : List ℕ)
    (ha : ∀ q ∈ a, q.Prime ∧ q ≤ p) :
    ((sourceLaw n).toOuterMeasure (factorEntryCylinder n p (fun q => a.count q))).toReal =
      alpha p / (a.prod : ℝ) := by
  rw [factorWordCylinder_probability n p hpn a ha]
  exact ENNReal.toReal_ofReal (div_nonneg (alpha_nonneg p) (Nat.cast_nonneg _))

/-! ## Finite disjoint cylinder families -/

/-- A probability event on the countable integer source always has finite
outer mass. All subsets of the natural numbers are measurable. -/
theorem pmf_outerMass_ne_top (ρ : PMF ℕ) (D : Set ℕ) : ρ.toOuterMeasure D ≠ ∞ := by
  have hle : ρ.toOuterMeasure D ≤ 1 := by
    calc
      ρ.toOuterMeasure D ≤ ρ.toOuterMeasure Set.univ := ρ.toOuterMeasure.mono (Set.subset_univ D)
      _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp
  exact (lt_of_le_of_lt hle (by simp : (1 : ℝ≥0∞) < ∞)).ne

/-- A finite family of disjoint source events contained in U has total
probability at most the probability of U. No cylinder-mass inequality is
assumed: this is finite additivity of the actual discrete probability law. -/
theorem finite_disjoint_event_sum_le {ι : Type*} (ρ : PMF ℕ)
    (S : Finset ι) (E : ι → Set ℕ) (U : Set ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint E)
    (hsub : ∀ i ∈ S, E i ⊆ U) :
    (∑ i ∈ S, ρ.toOuterMeasure (E i)) ≤ ρ.toOuterMeasure U := by
  classical
  have hmeas (D : Set ℕ) : MeasurableSet D := (Set.to_countable D).measurableSet
  have hmass (D : Set ℕ) : ρ.toMeasure D = ρ.toOuterMeasure D :=
    PMF.toMeasure_apply_eq_toOuterMeasure_apply ρ (hmeas D)
  calc
    (∑ i ∈ S, ρ.toOuterMeasure (E i)) = ∑ i ∈ S, ρ.toMeasure (E i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hmass (E i)).symm
    _ = ρ.toMeasure (⋃ i ∈ S, E i) :=
      (MeasureTheory.measure_biUnion_finset (μ := ρ.toMeasure) hdisj
        (fun i _ => hmeas (E i))).symm
    _ ≤ ρ.toMeasure U := MeasureTheory.measure_mono (by
      intro m hm
      simp only [Set.mem_iUnion] at hm
      obtain ⟨i, hi, hm⟩ := hm
      exact hsub i hi hm)
    _ = ρ.toOuterMeasure U := hmass U

/-- The real-valued finite disjoint-event bound used by the charging proof. -/
theorem finite_disjoint_event_sum_toReal_le {ι : Type*} (ρ : PMF ℕ)
    (S : Finset ι) (E : ι → Set ℕ) (U : Set ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint E)
    (hsub : ∀ i ∈ S, E i ⊆ U) :
    (∑ i ∈ S, (ρ.toOuterMeasure (E i)).toReal) ≤ (ρ.toOuterMeasure U).toReal := by
  have h := ENNReal.toReal_mono (pmf_outerMass_ne_top ρ U)
    (finite_disjoint_event_sum_le ρ S E U hdisj hsub)
  rwa [ENNReal.toReal_sum (fun i _ => pmf_outerMass_ne_top ρ (E i))] at h

end Arratia.Cylinder
