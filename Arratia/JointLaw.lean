module

public import Arratia.Cylinder
public import Arratia.Deficit
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# The coupling in the language of probability measures

The sample point is the pair (M, N). Its first component is the integer
formed from the independent exponents and its second is the uniform target.
The prime-indexed random variables are Z p (M, N) = v_p(M). We check the
full Mathlib mutual independence predicate, including intersections indexed
by arbitrary subsets of the primes. The source may exceed n.
-/

namespace Arratia.JointLaw
open Arithmetic Geometric Cylinder Deficit ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal

variable {n : ℕ} {hn : 0 < n} {μ : PMF (ℕ × ℕ)}

/-- Every subset of the coordinates has the required product law. -/
theorem cylinder (hμ : μ.map Prod.fst = sourceLaw n)
    (s : Finset ℕ) (hs : s ⊆ primesUpTo n) (A : ℕ → Set ℕ) :
    μ.toMeasure {ω | ∀ q ∈ s, ω.1.factorization q ∈ A q} =
      ∏ q ∈ s, (primeExponent q).toOuterMeasure (A q) := by
  classical
  let B : ℕ → Set ℕ := fun q => if q ∈ s then A q else Set.univ
  have hlist : (primeList n).toFinset = primesUpTo n := by
    ext p
    simp [and_comm]
  have he : {ω : ℕ × ℕ | ∀ q ∈ s, ω.1.factorization q ∈ A q} =
      Prod.fst ⁻¹' {m | factorCoordinateEvent B (primeList n) m} := by
    ext ω
    change (∀ q ∈ s, ω.1.factorization q ∈ A q) ↔
      ∀ q ∈ primeList n, ω.1.factorization q ∈ B q
    constructor
    · intro h q _
      by_cases hq : q ∈ s
      · simpa only [B, ite_eq_left hq] using h q hq
      · simp [B,hq]
    · intro h q hq
      have hmem : q ∈ primeList n := List.mem_toFinset.mp (hlist.symm ▸ hs hq)
      simpa only [B, ite_eq_left hq] using h q hmem
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, he, ← PMF.toOuterMeasure_map_apply,
    hμ, sourceLaw_factorCoordinateEvent, coordinateEvent_probability,
    ← List.prod_toFinset _ (primeList_nodup n), hlist]
  symm
  refine Finset.prod_subset_one_on_sdiff hs ?_ ?_
  · intro q hq
    have hnot := (Finset.mem_sdiff.mp hq).2
    simp only [B, ite_eq_right hnot]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
  · intro q hq
    simp only [B, ite_eq_left hq]

theorem marginal (hμ : μ.map Prod.fst = sourceLaw n)
    {p : ℕ} (hp : p ∈ primesUpTo n) (A : Set ℕ) :
    μ.toMeasure {ω | ω.1.factorization p ∈ A} = (primeExponent p).toOuterMeasure A := by
  simpa using cylinder hμ {p} (Finset.singleton_subset_iff.mpr hp) (fun _ => A)

theorem geometric_tail (hμ : μ.map Prod.fst = sourceLaw n)
    {p : ℕ} (hp : p ∈ primesUpTo n) (a : ℕ) :
    μ.toMeasure {ω | a ≤ ω.1.factorization p} = ENNReal.ofReal ((p : ℝ)⁻¹ ^ a) :=
  (marginal hμ hp (Set.Ici a)).trans (primeExponent_tail (mem_primesUpTo.mp hp).2 a)

theorem independent (hμ : μ.map Prod.fst = sourceLaw n) :
    iIndepFun (fun p : ↥(primesUpTo n) => fun ω : ℕ × ℕ => ω.1.factorization p.val)
      μ.toMeasure := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A _
  let f : ↥(primesUpTo n) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let B : ℕ → Set ℕ := fun q => if h : q ∈ primesUpTo n then A ⟨q,h⟩ else Set.univ
  have hs : s.map f ⊆ primesUpTo n := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hq
    exact p.property
  have he : (⋂ p ∈ s, (fun ω : ℕ × ℕ => ω.1.factorization p.val) ⁻¹' A p) =
      {ω : ℕ × ℕ | ∀ q ∈ s.map f, ω.1.factorization q ∈ B q} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
      simpa only [B, f, Function.Embedding.coeFn_mk, dite_eq_left p.property] using h p hp
    · intro h p hp
      simpa only [B, f, Function.Embedding.coeFn_mk, dite_eq_left p.property] using
        h (f p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [he, cylinder hμ _ hs B, Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  intro p _
  change (primeExponent p.val).toOuterMeasure (B p.val) =
    μ.toMeasure {ω | ω.1.factorization p.val ∈ A p}
  rw [marginal hμ p.property]
  simp only [B, dite_eq_left p.property]

/-- On the support, M is exactly the product of the sampled prime powers. -/
theorem reconstruct {m : ℕ} (hm : m ∈ (sourceLaw n).support) :
    (∏ p ∈ primesUpTo n, p ^ m.factorization p) = m := by
  have h0 := (sourceLaw_support_pos hm).ne'
  have hsub : m.factorization.support ⊆ primesUpTo n := by
    obtain ⟨es,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    intro p hp
    by_contra h
    have hnot : p ∉ primeList n := by simpa [and_comm] using h
    exact (Finsupp.mem_support_iff.mp hp) (Capping.factorization_powProduct_notMem
      (fun q hq => (mem_primeList.mp hq).1) es hnot)
  have h := Nat.prod_factorization_pow_eq_self h0
  rw [Finsupp.prod] at h
  refine Eq.trans (Finset.prod_subset hsub ?_).symm h
  intro p _ hp
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

/-- A deterministic choice of the extra factor. On supported pairs
there is at most one nonzero exponent in this product. -/
def multiplier (n m k : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo n, p ^ (k.factorization p - m.factorization p)

theorem multiplier_spec {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n)
    (h : Hall.OnePrimeCompatible k m) :
    k ∣ m * multiplier n m k ∧
    ((k ∣ m ∧ multiplier n m k = 1) ∨
      (multiplier n m k ∈ primesUpTo n ∧
        ∀ p : ℕ, m.factorization p < k.factorization p ↔ p = multiplier n m k)) := by
  by_cases hd : k ∣ m
  · have he : multiplier n m k = 1 := by
      apply Finset.prod_eq_one
      intro p _
      rw [Nat.sub_eq_zero_of_le ((Nat.factorization_le_iff_dvd hk.ne' hm.ne').mpr hd p),pow_zero]
    exact ⟨by rwa [he, mul_one], Or.inl ⟨hd,he⟩⟩
  obtain ⟨P,hP,hdiv⟩ := compatible_bounded_prime_multiplier hk hkn h
  rcases hP with rfl | ⟨hP,hPn⟩
  · exact False.elim (hd (by simpa using hdiv))
  have hfac := (Nat.factorization_le_iff_dvd hk.ne'
    (mul_ne_zero hm.ne' hP.ne_zero)).mpr hdiv
  have other (p : ℕ) (hne : p ≠ P) : k.factorization p ≤ m.factorization p := by
    have hl := hfac p
    rwa [Nat.factorization_mul hm.ne' hP.ne_zero, add_apply,
      hP.factorization, Finsupp.single_apply, ite_eq_right hne, add_zero] at hl
  have hlt : m.factorization P < k.factorization P := by
    by_contra! hle
    apply hd
    apply (Nat.factorization_le_iff_dvd hk.ne' hm.ne').mp
    intro p
    by_cases hp : p = P
    · exact hp.symm ▸ hle
    exact other p hp
  have hx : k.factorization P - m.factorization P = 1 := by
    have hu := hfac P
    rw [Nat.factorization_mul hm.ne' hP.ne_zero, add_apply,
      hP.factorization, Finsupp.single_apply, ite_eq_left rfl] at hu
    omega
  have hmem := mem_primesUpTo.mpr ⟨hPn,hP⟩
  have he : multiplier n m k = P := by
    rw [multiplier,Finset.prod_eq_single_of_mem P hmem,hx,pow_one]
    intro p _ hp
    rw [Nat.sub_eq_zero_of_le (other p hp),pow_zero]
  rw [he]
  refine ⟨hdiv, .inr ⟨hmem, fun p => ⟨fun hl => ?_,fun hp => hp.symm ▸ hlt⟩⟩⟩
  exact by_contra (fun hne => hl.not_ge (other p hne))

/-- The uniform marginal as a probability of each singleton event. -/
theorem uniform (hμ : μ.map Prod.snd = uniformInitial n hn) (k : ℕ) :
    μ.toMeasure {ω | ω.2 = k} = if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0 := by
  rw [← uniformInitial_apply n hn k, ← hμ, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toMeasure_apply_eq_toOuterMeasure]
  rfl

/-- Both forms hold almost surely in the very same probability space. -/
theorem simultaneous (hμ : Probability.IsCoupling μ (sourceLaw n) (uniformInitial n hn))
    (hs : Probability.Supported (fun m k => Hall.OnePrimeCompatible k m) μ) :
    ∀ᵐ ω ∂μ.toMeasure, 0 < ω.1 ∧ 1 ≤ ω.2 ∧ ω.2 ≤ n ∧
      (∏ p ∈ primesUpTo n, p ^ ω.1.factorization p) = ω.1 ∧
      (∑ p ∈ primesUpTo n, (ω.2.factorization p - ω.1.factorization p)) ≤ 1 ∧
      ω.2 ∣ ω.1 * multiplier n ω.1 ω.2 ∧
      ((ω.2 ∣ ω.1 ∧ multiplier n ω.1 ω.2 = 1) ∨
        (multiplier n ω.1 ω.2 ∈ primesUpTo n ∧
          ∀ p : ℕ, ω.1.factorization p < ω.2.factorization p ↔ p = multiplier n ω.1 ω.2)) := by
  rw [ae_iff,PMF.toMeasure_apply_eq_toOuterMeasure,PMF.toOuterMeasure_apply_eq_zero_iff,
    Set.disjoint_left]
  rintro ⟨m,k⟩ hmk hbad
  obtain ⟨hm,hk,hkn⟩ := coupling_support_bounds hμ hmk
  have he : m ∈ (sourceLaw n).support := by
    rw [← hμ.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(m,k),hmk,rfl⟩
  have hc := hs m k hmk
  exact hbad ⟨hm,hk,hkn,reconstruct he,
    (compatible_iff_totalDeficit_le_one hk hm hkn).mp hc, multiplier_spec hm hk hkn hc⟩

end Arratia.JointLaw
