module

public import Arratia.FiniteReduction
public import Arratia.CoreCriterion
public import Arratia.RationalProbability
public import Arratia.Capping
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The concrete independent geometric source

A finite list of prime exponents is sampled independently by recursive PMF
bind/map operations. The resulting integer is the product of the prime
powers. This file defines the actual target assertion, separately from any
hypotheses which might imply it.
-/

namespace Arratia.Geometric

open scoped ENNReal BigOperators

theorem success_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr h)

theorem success_le_one (p : ℕ) : 1 - (p : ℝ)⁻¹ ≤ 1 := by
  have h : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  linarith

/-- At every prime `p`, this is the geometric law with probability mass
`(1-1/p) p^(-e)`. Nonprime inputs have exponent zero and are never used by
`sourceLaw` below. -/
noncomputable def primeExponent (p : ℕ) : PMF ℕ :=
  if hp : p.Prime then
    (ProbabilityTheory.geometricMeasure
      ⟨1 - (p : ℝ)⁻¹, (success_pos hp).le, success_le_one p⟩).toPMF
  else PMF.pure 0

/-- Exact atom probabilities of the geometric prime exponent. -/
theorem primeExponent_apply {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primeExponent p e = ENNReal.ofReal ((p : ℝ)⁻¹ ^ e * (1 - (p : ℝ)⁻¹)) := by
  let s : unitInterval := ⟨1 - (p : ℝ)⁻¹, (success_pos hp).le, success_le_one p⟩
  have hs : s ≠ 0 := fun h => (success_pos hp).ne' (congrArg Subtype.val h)
  rw [primeExponent, dite_eq_left hp, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.geometricMeasure_singleton hs]
  change ENNReal.ofReal ((1 - (1 - (p : ℝ)⁻¹)) ^ e * (1 - (p : ℝ)⁻¹)) = _
  rw [sub_sub_cancel]

/-- A tail event on the natural numbers is exactly its shifted infinite sum. -/
theorem pmf_tail_sum (μ : PMF ℕ) (a : ℕ) :
    μ.toOuterMeasure (Set.Ici a) = ∑' k : ℕ, μ (a + k) := by
  rw [PMF.toOuterMeasure_apply]
  have hinj : Function.Injective (fun k : ℕ => a + k) := by
    intro x y hxy
    exact Nat.add_left_cancel hxy
  have hs : Function.support ((Set.Ici a).indicator μ) ⊆ Set.range (fun k : ℕ => a + k) := by
    intro m hm
    have hle : a ≤ m := by
      by_contra h
      simp [h] at hm
    exact ⟨m - a, by change a + (m - a) = m; omega⟩
  simpa [Set.indicator_apply] using (hinj.tsum_eq hs).symm

/-- Geometric atom masses scale exactly on every translated tail. -/
theorem primeExponent_shift {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    primeExponent p (a + k) =
      ENNReal.ofReal ((p : ℝ)⁻¹ ^ a) * primeExponent p k := by
  rw [primeExponent_apply hp, primeExponent_apply hp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (p : ℝ)⁻¹ ^ a)]
  congr 1
  rw [pow_add, mul_assoc]

/-- The exact tail law `Pr(Z_p ≥ a) = p^(-a)`. -/
theorem primeExponent_tail {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (primeExponent p).toOuterMeasure (Set.Ici a) = ENNReal.ofReal ((p : ℝ)⁻¹ ^ a) := by
  rw [pmf_tail_sum]
  simp_rw [primeExponent_shift hp]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Capping one prime exponent is a deterministic map of its full law. -/
noncomputable def cappedExponent (p k : ℕ) : PMF ℕ :=
  (primeExponent p).map (fun e => min e k)

/-- Below the cap, every geometric atom keeps its original mass. -/
theorem cappedExponent_below (p k e : ℕ) (he : e < k) :
    cappedExponent p k e = primeExponent p e := by
  classical
  rw [cappedExponent, PMF.map_apply, tsum_eq_single e]
  · simp [Nat.min_eq_left he.le]
  · intro z hze
    have h : e ≠ min z k := by omega
    simp [h]

/-- The cap atom carries the entire remaining geometric tail. -/
theorem cappedExponent_at {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cappedExponent p k k = ENNReal.ofReal ((p : ℝ)⁻¹ ^ k) := by
  classical
  rw [← primeExponent_tail hp k, cappedExponent, PMF.map_apply, PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro z
  by_cases h : k ≤ z
  · simp [h]
  · have hzk : z < k := by omega
    simp [Nat.min_eq_left hzk.le, h, hzk.ne']

/-- Values strictly above the cap have no probability. -/
theorem cappedExponent_above (p k e : ℕ) (he : k < e) : cappedExponent p k e = 0 := by
  classical
  rw [cappedExponent, PMF.map_apply]
  apply tsum_eq_zero_iff.mpr
  intro z
  have h : e ≠ min z k := by omega
  simp [h]

/-- The complete piecewise cap-probability formula stated in §1. -/
theorem cappedExponent_apply {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    cappedExponent p k e =
      if e < k then ENNReal.ofReal ((p : ℝ)⁻¹ ^ e * (1 - (p : ℝ)⁻¹))
      else if e = k then ENNReal.ofReal ((p : ℝ)⁻¹ ^ k) else 0 := by
  split_ifs with hlt heq
  · rw [cappedExponent_below p k e hlt, primeExponent_apply hp]
  · subst e
    exact cappedExponent_at hp k
  · exact cappedExponent_above p k e (by omega)

/-- Independent sampling of every exponent, keeping the whole sampled
vector rather than only its integer product. -/
noncomputable def exponentVector : List ℕ → PMF (List ℕ)
  | [] => PMF.pure []
  | p :: ps => (primeExponent p).bind fun e => (exponentVector ps).map (List.cons e)

@[simp] theorem exponentVector_nil : exponentVector [] = PMF.pure [] := rfl

@[simp] theorem exponentVector_cons (p : ℕ) (ps : List ℕ) :
    exponentVector (p :: ps) =
      (primeExponent p).bind (fun e => (exponentVector ps).map (List.cons e)) := rfl

/-- Joint atom factorization is the exact discrete independence statement
for the head coordinate and all remaining coordinates. -/
@[simp] theorem exponentVector_cons_apply (p e : ℕ) (ps es : List ℕ) :
    exponentVector (p :: ps) (e :: es) = primeExponent p e * exponentVector ps es := by
  classical
  simp only [exponentVector_cons, PMF.bind_apply, PMF.map_apply, List.cons.injEq]
  have hinner (a : ℕ) :
      (∑' xs : List ℕ, if e = a ∧ es = xs then exponentVector ps xs else 0) =
        if e = a then exponentVector ps es else 0 := by
    by_cases h : e = a
    · simp only [h, true_and, ite_true]
      rw [tsum_eq_single es]
      · simp
      · intro xs hxs
        simp [Ne.symm hxs]
    · simp [h]
  simp_rw [hinner, mul_ite, mul_zero]
  rw [tsum_eq_single e]
  · simp
  · intro a ha
    simp [Ne.symm ha]

@[simp] theorem exponentVector_cons_nil (p : ℕ) (ps : List ℕ) :
    exponentVector (p :: ps) [] = 0 := by
  classical
  simp [exponentVector, PMF.bind_apply, PMF.map_apply]

/-- Every vector in the support contains exactly one exponent per listed
prime. -/
theorem exponentVector_length {ps es : List ℕ} (h : es ∈ (exponentVector ps).support) :
    es.length = ps.length := by
  induction ps generalizing es with
  | nil =>
    have : es = [] := (PMF.mem_support_pure_iff _ _).mp h
    simp [this]
  | cons p ps ih =>
    obtain ⟨e, he, hes⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨es', hes', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hes
    simp [ih hes']

/-- Factorization of every full vector atom into its coordinate masses.
This proves the finite product law used in the source definition. -/
theorem exponentVector_apply_product {ps es : List ℕ} (hlen : es.length = ps.length) :
    exponentVector ps es = (List.zipWith (fun p e => primeExponent p e) ps es).prod := by
  induction ps generalizing es with
  | nil =>
    have : es = [] := List.length_eq_zero_iff.mp hlen
    subst es
    simp [exponentVector]
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [exponentVector_cons_apply, List.zipWith_cons_cons, List.prod_cons, ih hlen]

/-- The sorted list contains each prime at most the cutoff exactly once. -/
def primeList (n : ℕ) : List ℕ :=
  ((Finset.range (n + 1)).filter Nat.Prime).sort (· ≤ ·)

@[simp] theorem mem_primeList {p n : ℕ} : p ∈ primeList n ↔ p.Prime ∧ p ≤ n := by
  simp [primeList, and_comm]

theorem primeList_nodup (n : ℕ) : (primeList n).Nodup := Finset.sort_nodup _ _

/-- Convert a prime list and its complete exponent vector to the source
integer. -/
def sourceInteger (ps es : List ℕ) : ℕ :=
  (List.zipWith (fun p e => p ^ e) ps es).prod

/-- The precise independent-geometric integer source at cutoff `n`. -/
noncomputable def sourceLaw (n : ℕ) : PMF ℕ :=
  (exponentVector (primeList n)).map (sourceInteger (primeList n))


/-! ## A genuinely finite realization of the exponent caps -/

/-- One capped exponent, represented in its finite value type. -/
def capCoordinate (k e : ℕ) : Fin (k + 1) := ⟨min e k, by omega⟩

/-- The bounded coordinate law retains the entire cap atom. -/
noncomputable def boundedExponent (p k : ℕ) : PMF (Fin (k + 1)) :=
  (primeExponent p).map (capCoordinate k)

/-- Injective pushforwards preserve individual atom masses. -/
theorem pmf_map_apply_injective {α β : Type*} (μ : PMF α) (f : α → β)
    (hf : Function.Injective f) (a : α) : μ.map f (f a) = μ a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hba
    have h : f a ≠ f b := fun hab => hba (hf hab).symm
    simp [h]

/-- Forgetting the finite-type wrapper gives exactly the scalar cap law. -/
theorem boundedExponent_map_val (p k : ℕ) :
    (boundedExponent p k).map Fin.val = cappedExponent p k := by
  rw [boundedExponent, PMF.map_comp]
  rfl

theorem boundedExponent_apply (p k : ℕ) (e : Fin (k + 1)) :
    boundedExponent p k e = cappedExponent p k e.1 := by
  rw [← boundedExponent_map_val]
  exact (pmf_map_apply_injective _ Fin.val Fin.val_injective e).symm

/-- Cap the entries of a natural-number list and present them as a finite
vector. Missing entries default to zero; sampled vectors always have the
required length, as proved above. -/
def capVector (k len : ℕ) (es : List ℕ) : Fin len → Fin (k + 1) :=
  fun i => capCoordinate k ((es[i.1]?).getD 0)

theorem capVector_cons (k len e : ℕ) (es : List ℕ) :
    capVector k (len + 1) (e :: es) =
      Fin.cons (capCoordinate k e) (capVector k len es) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Convert a capped finite vector back to its natural-number list. -/
theorem ofFn_capVector (k len : ℕ) (es : List ℕ) (hlen : es.length = len) :
    List.ofFn (fun i => (capVector k len es i).1) = es.map (fun e => min e k) := by
  subst len
  have hget : (fun i : Fin es.length => (capVector k es.length es i).1) =
      (fun i : Fin es.length => min es[i.1] k) := by
    funext i
    simp [capVector, capCoordinate]
  rw [hget]
  exact List.ofFn_getElem_eq_map es (fun e => min e k)

/-- Finite independent bounded exponent vectors. All coordinates have
values in `Fin (k+1)`, so this is a PMF on a genuine finite type. -/
noncomputable def boundedVector (k : ℕ) : (ps : List ℕ) → PMF (Fin ps.length → Fin (k + 1))
  | [] => PMF.pure Fin.elim0
  | p :: ps => (boundedExponent p k).bind fun e => (boundedVector k ps).map (Fin.cons e)

/-- Capping the full independent vector has exactly the independent bounded
vector law. This proves independence survives capping, rather than assuming
that distributional identity. -/
theorem map_exponentVector_capVector (k : ℕ) (ps : List ℕ) :
    (exponentVector ps).map (capVector k ps.length) = boundedVector k ps := by
  induction ps with
  | nil =>
    rw [exponentVector_nil, PMF.pure_map, boundedVector]
    congr 1
    funext i
    exact Fin.elim0 i
  | cons p ps ih =>
    rw [exponentVector_cons, PMF.map_bind, boundedVector, boundedExponent, PMF.bind_map]
    congr 1
    funext e
    rw [PMF.map_comp]
    have hf : (capVector k (p :: ps).length) ∘ List.cons e =
        (Fin.cons (capCoordinate k e)) ∘ capVector k ps.length := by
      funext es
      exact capVector_cons k ps.length e es
    rw [hf, ← PMF.map_comp, ih]
    rfl

/-- Every scalar bounded geometric law has nonnegative rational atom
masses. The proof uses the exact below-cap and cap-tail formulas. -/
theorem boundedExponent_hasRationalMass {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Probability.HasRationalMass (boundedExponent p k) := by
  intro e
  rw [boundedExponent_apply, cappedExponent_apply hp]
  by_cases hlt : e.1 < k
  · refine ⟨(p : ℚ)⁻¹ ^ e.1 * (1 - (p : ℚ)⁻¹), ?_, ?_⟩
    · have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (0 : ℚ) < p := by positivity
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((inv_le_one₀ hp0).mpr hp1.le))
    · simp [hlt]
  · have heq : e.1 = k := by omega
    refine ⟨(p : ℚ)⁻¹ ^ k, by positivity, ?_⟩
    simp [heq]

/-- Independence and finiteness make every bounded vector atom rational. -/
theorem boundedVector_hasRationalMass (k : ℕ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) : Probability.HasRationalMass (boundedVector k ps) := by
  induction ps with
  | nil => exact Probability.hasRationalMass_pure _
  | cons p ps ih =>
    rw [boundedVector]
    exact Probability.hasRationalMass_bind _
      (boundedExponent_hasRationalMass (hprime p (by simp)) k) _
      (fun e => Probability.hasRationalMass_map _
        (ih (fun q hq => hprime q (by simp [hq]))) _)

/-- Pointwise equality on the support suffices for equality of deterministic
pushforwards. -/
theorem pmf_map_congr_support {α β : Type*} (μ : PMF α) (f g : α → β)
    (hfg : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  classical
  ext b
  simp only [PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [hfg a ((PMF.mem_support_iff _ _).mpr ha)]

/-- A finite realization of the exact gcd-cap source. The exponent cap n is
larger than necessary, but `Capping.capSource_powProduct_cap` proves it
preserves the exact cutoff LCM cap. -/
noncomputable def finiteCapLaw (n : ℕ) : PMF (Hall.CapState n) :=
  (boundedVector n (primeList n)).map fun v =>
    Hall.capSource n (sourceInteger (primeList n) (List.ofFn (fun i => (v i).1)))

/-- Exact identification of the cap of the unbounded geometric source with
a deterministic image of a finite independent bounded vector. -/
theorem sourceLaw_cap_eq_finiteCapLaw (n : ℕ) :
    (sourceLaw n).map (Hall.capSource n) = finiteCapLaw n := by
  rw [sourceLaw, PMF.map_comp, finiteCapLaw,
    ← map_exponentVector_capVector, PMF.map_comp]
  apply pmf_map_congr_support
  intro es hes
  simp only [Function.comp_apply]
  rw [ofFn_capVector n (primeList n).length es (exponentVector_length hes)]
  exact Capping.capSource_powProduct_cap
    (fun p hp => (mem_primeList.mp hp).1) (primeList_nodup n) es n

/-- The capped law has rational masses, with no cap-law identification
hypothesis and no truncation of the original geometric distribution. -/
theorem sourceLaw_cap_hasRationalMass (n : ℕ) :
    Probability.HasRationalMass ((sourceLaw n).map (Hall.capSource n)) := by
  rw [sourceLaw_cap_eq_finiteCapLaw, finiteCapLaw]
  exact Probability.hasRationalMass_map _
    (boundedVector_hasRationalMass n (primeList n) (fun p hp => (mem_primeList.mp hp).1)) _

/-- The precise common integer weights required by the finite reduction
exist for the actual geometric source. The denominator is chosen to be a
multiple of n, so every uniform target atom has integer weight c. -/
theorem sourceLaw_cap_integer_weights (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∃ hc : 0 < c, ∃ w : Hall.CapState n → ℕ, ∃ hw : (∑ s, w s) = n*c,
      (sourceLaw n).map (Hall.capSource n) =
        Probability.weightedPMF w (n*c) (Nat.mul_pos hn hc) hw :=
  Probability.exists_integer_weights_multiple _ (sourceLaw_cap_hasRationalMass n) n hn

/-- The target distribution is uniform on the positive integers through n. -/
noncomputable def uniformInitial (n : ℕ) (hn : 0 < n) : PMF ℕ :=
  (Probability.uniformFin n hn).map Hall.targetValue

/-- Exact uniform atom formula, including zero mass outside the cutoff. -/
theorem uniformInitial_apply (n : ℕ) (hn : 0 < n) (m : ℕ) :
    uniformInitial n hn m = if 1 ≤ m ∧ m ≤ n then (n : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [uniformInitial, PMF.map_apply]
  by_cases hm : 1 ≤ m ∧ m ≤ n
  · let i : Fin n := ⟨m - 1, by omega⟩
    have hi : Hall.targetValue i = m := by change m - 1 + 1 = m; omega
    rw [tsum_eq_single i]
    · simp [hm, hi]
    · intro j hji
      have hj : m ≠ Hall.targetValue j := by
        intro h
        apply hji
        exact Hall.targetValue_injective n (h.symm.trans hi.symm)
      simp [hj]
  · have hzero : ∀ i : Fin n, m ≠ Hall.targetValue i := by
      intro i h
      apply hm
      rw [h]
      unfold Hall.targetValue
      exact ⟨by omega, by omega⟩
    simp [hzero, hm]


/-- Every event under the uniform target has its exact counting measure. -/
theorem uniformInitial_event (n : ℕ) (hn : 0 < n) (D : Set ℕ) :
    (uniformInitial n hn).toOuterMeasure D =
      (Hall.targetCount n D : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformInitial, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_preimage, Probability.uniformFin_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Hall.card_targetValue_filter]

theorem uniformInitial_support (n : ℕ) (hn : 0 < n) (m : ℕ) :
    m ∈ (uniformInitial n hn).support ↔ 1 ≤ m ∧ m ≤ n := by
  rw [PMF.mem_support_iff, uniformInitial_apply]
  by_cases h : 1 ≤ m ∧ m ≤ n <;> simp [h]

/-- At a positive target no larger than n, the deleting prime can itself
be chosen at most n. -/
theorem compatible_bounded_prime_multiplier {m s n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (h : Hall.OnePrimeCompatible m s) :
    ∃ P : ℕ, (P = 1 ∨ (P.Prime ∧ P ≤ n)) ∧ m ∣ s * P := by
  rcases h with h | ⟨p, hp, hpm, hq⟩
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · refine ⟨p, Or.inr ⟨hp, (Nat.le_of_dvd hm hpm).trans hmn⟩, ?_⟩
    simpa [Nat.div_mul_cancel hpm] using Nat.mul_dvd_mul_right hq p

/-- The precise prime-multiplier form of Arratia's assertion at a cutoff,
using the actual independent geometric source law. -/
def ArratiaAt (n : ℕ) (hn : 0 < n) : Prop :=
  ∃ joint : PMF (ℕ × ℕ),
    Probability.IsCoupling joint (sourceLaw n) (uniformInitial n hn) ∧
      Probability.Supported (fun m k => Hall.OnePrimeCompatible k m) joint

/-- The integer-source formulation is equivalent to a coupling which keeps
the complete independent exponent vector. The forward implication restores
the conditional exponent vector from its integer product using the proved
PMF disintegration theorem. -/
theorem arratiaAt_iff_exponentVectorCoupling (n : ℕ) (hn : 0 < n) :
    ArratiaAt n hn ↔
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported
        (fun es k => Hall.OnePrimeCompatible k (sourceInteger (primeList n) es)) joint := by
  constructor
  · rintro ⟨joint, hj, hs⟩
    exact Probability.coupling_of_capped_coupling (exponentVector (primeList n))
      (sourceInteger (primeList n)) hj hs
  · rintro ⟨joint, hj, hs⟩
    refine ⟨joint.map (fun ek => (sourceInteger (primeList n) ek.1, ek.2)), ?_, ?_⟩
    · simpa only [PMF.map_id, id_eq, sourceLaw] using
        Probability.map_isCoupling hj (sourceInteger (primeList n)) id
    · exact Probability.map_supported hs (sourceInteger (primeList n)) id
        (fun es k h => h)

/-- The original core inequality for the full unbounded source law. -/
def FullCoreBound (n : ℕ) : Prop :=
  ∀ U : Set ℕ, Hall.DivUpset U →
    (Hall.targetCount n (Hall.core U) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
      (sourceLaw n).toOuterMeasure U

/-- The equivalent sufficient core inequality on the exact finite source
cap, written in probabilities rather than in assumed integer weights. -/
def CappedCoreBound (n : ℕ) : Prop :=
  ∀ U : Set ℕ, Hall.DivUpset U →
    (Hall.targetCount n (Hall.core U) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
      ((sourceLaw n).map (Hall.capSource n)).toOuterMeasure {s | s.1 ∈ U}

/-- The original full-source core bounds provide all finite capped core
bounds. Pullback along gcd preserves upsets and their target cores. -/
theorem fullCoreBound_implies_capped (n : ℕ) (hcore : FullCoreBound n) : CappedCoreBound n := by
  intro U hU
  have h := hcore (Hall.capPullback (Hall.cutoffLCM n) U)
    (Hall.capPullback_upset hU (Hall.cutoffLCM n))
  rw [Hall.targetCount_core_capPullback] at h
  rw [PMF.toOuterMeasure_map_apply]
  exact h

/-- The full conjecture is stated as a proposition, not asserted as a
proved theorem. The analytic core bounds are still needed. -/
def ArratiaConjecture : Prop := ∀ n : ℕ, ∀ hn : 0 < n, ArratiaAt n hn

theorem arratiaAt_iff_prime_multiplier (n : ℕ) (hn : 0 < n) :
    ArratiaAt n hn ↔
    ∃ joint : PMF (ℕ × ℕ),
      Probability.IsCoupling joint (sourceLaw n) (uniformInitial n hn) ∧
      Probability.Supported
        (fun m k => ∃ P : ℕ, (P = 1 ∨ P.Prime) ∧ k ∣ m * P) joint := by
  constructor
  · rintro ⟨joint, hj, hs⟩
    exact ⟨joint, hj, fun m k h => Hall.compatible_iff_prime_multiplier.mp (hs m k h)⟩
  · rintro ⟨joint, hj, hs⟩
    exact ⟨joint, hj, fun m k h => Hall.compatible_iff_prime_multiplier.mpr (hs m k h)⟩

/-- The supported prime multiplier can be chosen from exactly the finite
prime range required in the manuscript's theorem. -/
theorem arratiaAt_iff_bounded_prime_multiplier (n : ℕ) (hn : 0 < n) :
    ArratiaAt n hn ↔
    ∃ joint : PMF (ℕ × ℕ),
      Probability.IsCoupling joint (sourceLaw n) (uniformInitial n hn) ∧
      Probability.Supported
        (fun m k => ∃ P : ℕ, (P = 1 ∨ (P.Prime ∧ P ≤ n)) ∧ k ∣ m * P) joint := by
  constructor
  · rintro ⟨joint, hj, hs⟩
    refine ⟨joint, hj, ?_⟩
    intro m k hmk
    have hk : k ∈ (uniformInitial n hn).support := by
      rw [← hj.2]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(m, k), hmk, rfl⟩
    obtain ⟨hkpos, hkn⟩ := (uniformInitial_support n hn k).mp hk
    exact compatible_bounded_prime_multiplier hkpos hkn (hs m k hmk)
  · rintro ⟨joint, hj, hs⟩
    refine ⟨joint, hj, ?_⟩
    intro m k hmk
    obtain ⟨P, hP, hdiv⟩ := hs m k hmk
    apply Hall.compatible_iff_prime_multiplier.mpr
    exact ⟨P, hP.elim Or.inl (fun hp => Or.inr hp.1), hdiv⟩

/-- The already proved finite core reduction applied to the concrete
geometric source. Its two remaining mathematical inputs are explicit:
identification of the cap law and the complete family of core bounds. -/
theorem arratiaAt_of_capped_cores
    (n c : ℕ) (hn : 0 < n) (hc : 0 < c)
    (w : Hall.CapState n → ℕ) (hw : (∑ s, w s) = n * c)
    (hmass : (sourceLaw n).map (Hall.capSource n) =
      Probability.weightedPMF w (n*c) (Nat.mul_pos hn hc) hw)
    (hcore : ∀ U : Set ℕ, Hall.DivUpset U →
      c * Hall.targetCount n (Hall.core U) ≤ Hall.weightedMass w (fun s => s.1) U) :
    ArratiaAt n hn :=
  FiniteReduction.onePrime_coupling_of_capped_cores (sourceLaw n) n c hn hc w hw hmass hcore


/-- Actual capped probability core bounds suffice for the geometric source.
Rationality, the common denominator, the integer transport and restoration
are proved internally; no cap-mass identity is assumed. -/
theorem arratiaAt_of_capped_core_bound (n : ℕ) (hn : 0 < n)
    (hcore : CappedCoreBound n) : ArratiaAt n hn :=
  FiniteReduction.onePrime_coupling_of_rational_capped_cores (sourceLaw n) n hn
    (sourceLaw_cap_hasRationalMass n) hcore

/-- Sufficiency of the manuscript's original full-source core inequalities. -/
theorem arratiaAt_of_full_core_bound (n : ℕ) (hn : 0 < n)
    (hcore : FullCoreBound n) : ArratiaAt n hn :=
  arratiaAt_of_capped_core_bound n hn (fullCoreBound_implies_capped n hcore)

/-- Necessity of the original full-source core inequalities. -/
theorem fullCoreBound_of_arratiaAt (n : ℕ) (hn : 0 < n)
    (h : ArratiaAt n hn) : FullCoreBound n := by
  obtain ⟨joint, hj, hs⟩ := h
  intro U hU
  have hc := Probability.core_bound_of_onePrime_coupling hj hs U hU
  rwa [uniformInitial_event] at hc

/-- The exact probability-level core criterion for the actual independent
geometric source. This is a proved equivalence, not an unproved source-law
or finite-flow assumption. -/
theorem arratiaAt_iff_fullCoreBound (n : ℕ) (hn : 0 < n) :
    ArratiaAt n hn ↔ FullCoreBound n :=
  ⟨fullCoreBound_of_arratiaAt n hn, arratiaAt_of_full_core_bound n hn⟩

/-- The whole conjecture follows once every finite capped core bound has
been established; the source law and all probability reductions are proved. -/
theorem arratiaConjecture_of_capped_core_bounds
    (hcore : ∀ n : ℕ, 0 < n → CappedCoreBound n) : ArratiaConjecture :=
  fun n hn => arratiaAt_of_capped_core_bound n hn (hcore n hn)

/-- An exact statement of the remaining mathematical task: establish the
full-source core inequalities at every positive cutoff. -/
theorem arratiaConjecture_iff_full_core_bounds :
    ArratiaConjecture ↔ ∀ n : ℕ, 0 < n → FullCoreBound n := by
  constructor
  · intro h n hn
    exact (arratiaAt_iff_fullCoreBound n hn).mp (h n hn)
  · intro h n hn
    exact (arratiaAt_iff_fullCoreBound n hn).mpr (h n hn)

@[simp] theorem primeList_one : primeList 1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hp, hple⟩ := mem_primeList.mp hp
  have htwo := hp.two_le
  omega


@[simp] theorem sourceLaw_one : sourceLaw 1 = PMF.pure 1 := by
  simp [sourceLaw, sourceInteger, PMF.pure_map]


@[simp] theorem uniformInitial_one : uniformInitial 1 (by decide) = PMF.pure 1 := by
  ext m
  rw [uniformInitial_apply, PMF.pure_apply]
  by_cases hm : m = 1
  · simp [hm]
  · have h : ¬ (1 ≤ m ∧ m ≤ 1) := by omega
    simp [h, hm]


/-- The degenerate cutoff one is proved unconditionally. -/
theorem arratiaAt_one : ArratiaAt 1 (by decide) := by
  refine ⟨PMF.pure (1, 1), ?_, ?_⟩
  · exact ⟨(PMF.pure_map Prod.fst (1, 1)).trans sourceLaw_one.symm,
      (PMF.pure_map Prod.snd (1, 1)).trans uniformInitial_one.symm⟩
  · intro m k h
    have hmk : (m, k) = (1, 1) := (PMF.mem_support_pure_iff _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    exact Hall.compatible_refl 1

end Arratia.Geometric
