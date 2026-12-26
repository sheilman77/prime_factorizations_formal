module

public import Arratia.SourceAtoms
public import Arratia.PrimeWords

@[expose] public section

/-!
# Exact distribution of the finite prefix source

For the prefix to end at j, every prime below its greatest factor must
have the prescribed multiplicity. The same is true of every prime small
enough to extend j while keeping its product at most n. Each remaining
coordinate is constrained by a lower bound.
-/

namespace Arratia.Geometric
open Arithmetic Prefix Cylinder
open scoped BigOperators ENNReal

/-- The greatest prime factor, with value one for the empty word. -/
def prefixTop (j : ℕ) : ℕ := max 1 (j.primeFactorsList.toFinset.sup id)

/-- The set Aₙ(j) of exact coordinates of the finite prefix event. -/
def fixedPrimes (n j : ℕ) : Finset ℕ :=
  (primesUpTo n).filter (fun q => q < prefixTop j ∨ q ≤ n/j)

/-- The formula σₙ(j) on the interval from 1 through n. -/
noncomputable def prefixMass (n j : ℕ) : ℝ :=
  (∏ q ∈ fixedPrimes n j, (1 - (q:ℝ)⁻¹)) / j

def prefixCoordinate (n j q : ℕ) : Set ℕ :=
  if q < prefixTop j ∨ q ≤ n/j then {j.factorization q} else Set.Ici (j.factorization q)

theorem prefixTop_le {j : ℕ} (hj : 0 < j) : prefixTop j ≤ j := by
  apply max_le hj
  exact Finset.sup_le fun q h => Nat.le_of_mem_primeFactorsList (List.mem_toFinset.mp h)

theorem le_prefixTop {j q : ℕ} (hq : q ∈ j.primeFactorsList) : q ≤ prefixTop j :=
  le_trans (Finset.le_sup (f:=id) (List.mem_toFinset.mpr hq)) (le_max_right _ _)

private theorem next_letter {j n m q : ℕ} (hj : 0 < j) (hj' : finiteSource n m = j)
    (h : j.primeFactorsList ++ [q] <+: m.primeFactorsList) : n/j < q := by
  by_contra! hh
  have hprod : (j.primeFactorsList ++ [q]).prod ≤ n := by
    rw [List.prod_append, Nat.prod_primeFactorsList hj.ne', List.prod_singleton, mul_comm]
    exact (Nat.le_div_iff_mul_le hj).mp hh
  have hl := (prefix_boundedPrefix_of_prod_le h hprod).length_le
  rw [← finiteSource_primeWord, hj', List.length_append, List.length_singleton] at hl
  omega

private theorem tail_letter {j n m : ℕ} (hj : 0 < j) (hj' : finiteSource n m = j)
    {u : List ℕ} (hu : j.primeFactorsList ++ u = m.primeFactorsList)
    {q : ℕ} (hq : q ∈ u) : prefixTop j ≤ q ∧ n/j < q := by
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  rw [← hu] at hsort
  have hs := List.pairwise_append.mp hsort
  constructor
  · have hp : q ∈ m.primeFactorsList := hu ▸ List.mem_append_right _ hq
    exact max_le (Nat.pos_of_mem_primeFactorsList hp)
      (Finset.sup_le fun r hr => hs.2.2 r (List.mem_toFinset.mp hr) q hq)
  cases u with
  | nil => simp at hq
  | cons r rs =>
    have h : j.primeFactorsList ++ [r] <+: m.primeFactorsList :=
      ⟨rs, by simpa using hu⟩
    exact (next_letter hj hj' h).trans_le (PrimeWords.sorted_head_le hs.2.1 hq)

private theorem prefix_of_coordinates {j n m : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (h : factorCoordinateEvent (prefixCoordinate n j) (primeList n) m) :
    j.primeFactorsList <+: m.primeFactorsList := by
  have ht := (prefixTop_le hj).trans hjn
  apply PrimeWords.prefix_of_sorted_counts (Nat.primeFactorsList_sorted j).pairwise
    (Nat.primeFactorsList_sorted m).pairwise (p:=prefixTop j) (fun _ hp => le_prefixTop hp)
  · intro q hq
    rw [Nat.primeFactorsList_count_eq,Nat.primeFactorsList_count_eq]
    by_cases hp : q.Prime
    · have hmem := h q (mem_primeList.mpr ⟨hp,hq.le.trans ht⟩)
      simpa [prefixCoordinate,hq,eq_comm] using hmem
    rw [Nat.factorization_eq_zero_of_not_prime _ hp,
      Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.primeFactorsList_count_eq,Nat.primeFactorsList_count_eq]
  by_cases hp : (prefixTop j).Prime
  · have hmem := h _ (mem_primeList.mpr ⟨hp,ht⟩)
    unfold prefixCoordinate at hmem
    split_ifs at hmem
    · exact (Set.mem_singleton_iff.mp hmem).ge
    exact hmem
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

/-- An exact cylinder description, valid even away from the support of the source law. -/
theorem finiteSource_iff_coordinates {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) (m : ℕ) :
    finiteSource n m = j ↔
      factorCoordinateEvent (prefixCoordinate n j) (primeList n) m := by
  constructor
  · intro he q _
    have hp := finiteSource_prefix n m
    rw [he] at hp
    obtain ⟨u,hu⟩ := hp
    have hc : m.factorization q = j.factorization q + u.count q := by
      rw [← Nat.primeFactorsList_count_eq,← hu, List.count_append, Nat.primeFactorsList_count_eq]
    unfold prefixCoordinate
    split_ifs with h
    · have hnot : q ∉ u := by
        intro hq
        obtain ⟨ht,hn⟩ := tail_letter hj he hu hq
        omega
      rw [hc,List.count_eq_zero.mpr hnot,add_zero]
      rfl
    exact Set.mem_Ici.mpr (hc.ge.trans' (Nat.le_add_right _ _))
  intro h
  have hp := prefix_of_coordinates hj hjn h
  have hk := (prefix_finiteSource_iff (hj.trans_le hjn) hj.ne' m).mpr ⟨hp,hjn⟩
  obtain ⟨t,ht⟩ := hk
  cases t with
  | nil =>
    rw [List.append_nil] at ht
    exact primeFactorsList_injective_positive (finiteSource_pos _ _).ne' hj.ne' ht.symm
  | cons q qs =>
    have hq : j.primeFactorsList ++ [q] <+: (finiteSource n m).primeFactorsList :=
      ⟨qs,by simpa using ht⟩
    have hqn : q ≤ n/j := by
      have hprod := (Nat.le_of_dvd (finiteSource_pos n m)
        (by simpa [Nat.prod_primeFactorsList (finiteSource_pos n m).ne'] using
          prod_dvd_of_prefix hq : (j.primeFactorsList ++ [q]).prod ∣ finiteSource n m)).trans
        (finiteSource_le (hj.trans_le hjn) m)
      rw [List.prod_append,Nat.prod_primeFactorsList hj.ne',List.prod_singleton,mul_comm] at hprod
      exact (Nat.le_div_iff_mul_le hj).mpr hprod
    obtain ⟨u,hu⟩ := hq.trans (finiteSource_prefix n m)
    have hqm : q ∈ m.primeFactorsList := by rw [← hu]; simp
    have hpq := Nat.prime_of_mem_primeFactorsList hqm
    have hqn' := hqn.trans (Nat.div_le_self n j)
    have he : m.factorization q = j.factorization q := by
      simpa [prefixCoordinate,hqn] using h q (mem_primeList.mpr ⟨hpq,hqn'⟩)
    rw [← Nat.primeFactorsList_count_eq,← hu,List.count_append,List.count_append,
      Nat.primeFactorsList_count_eq] at he
    simp at he
    omega

noncomputable def prefixFactor (n j q : ℕ) : ℝ :=
  (q:ℝ)⁻¹ ^ j.factorization q *
    if q < prefixTop j ∨ q ≤ n/j then 1 - (q:ℝ)⁻¹ else 1

theorem prefixFactor_nonneg (n j : ℕ) {q : ℕ} (hp : q.Prime) :
    0 ≤ prefixFactor n j q := by
  unfold prefixFactor
  apply mul_nonneg (by positivity)
  split_ifs
  · have h1 : (1:ℝ) ≤ q := by exact_mod_cast hp.one_le
    exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr h1)
  exact zero_le_one

theorem prefixCoordinate_probability (n j : ℕ) {q : ℕ} (hp : q.Prime) :
    (primeExponent q).toOuterMeasure (prefixCoordinate n j q) =
      ENNReal.ofReal (prefixFactor n j q) := by
  unfold prefixCoordinate prefixFactor
  split_ifs
  · rw [PMF.toOuterMeasure_apply_singleton, primeExponent_apply hp]
  rw [primeExponent_tail hp,mul_one]

theorem prefixFactor_product {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    (∏ q ∈ primesUpTo n, prefixFactor n j q) = prefixMass n j := by
  have hr : (∏ q ∈ primesUpTo n, q ^ j.factorization q) = j := by
    have h := primePowerPrefix_count n j.primeFactorsList fun p hp =>
      ⟨Nat.prime_of_mem_primeFactorsList hp, (Nat.le_of_mem_primeFactorsList hp).trans hjn⟩
    simpa only [primePowerPrefix, Nat.primeFactorsList_count_eq,
      Nat.prod_primeFactorsList hj.ne'] using h
  have hi : (∏ q ∈ primesUpTo n, (q:ℝ)⁻¹ ^ j.factorization q) = (j:ℝ)⁻¹ := by
    simp_rw [inv_pow]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast hr
  unfold prefixFactor prefixMass fixedPrimes
  rw [Finset.prod_mul_distrib, hi, Finset.prod_filter, div_eq_mul_inv, mul_comm]

theorem prefixMass_pos {n j : ℕ} (hj : 0 < j) : 0 < prefixMass n j := by
  apply div_pos _ (by positivity)
  apply Finset.prod_pos
  intro q hq
  have hp := (mem_primesUpTo.mp (Finset.mem_filter.mp hq).1).2
  have h1 : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr h1)

/-- The exact law of the longest admissible prefix of the geometric integer. -/
theorem finiteSource_apply {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    (sourceLaw n).map (finiteSource n) j = ENNReal.ofReal (prefixMass n j) := by
  have he : finiteSource n ⁻¹' {j} =
      {m | factorCoordinateEvent (prefixCoordinate n j) (primeList n) m} := by
    ext m
    exact finiteSource_iff_coordinates hj hjn m
  have hlist : (primeList n).toFinset = primesUpTo n := by
    ext q
    simp [and_comm]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, he,
      sourceLaw_factorCoordinateEvent, coordinateEvent_probability,
      ← List.prod_toFinset _ (primeList_nodup n),hlist,← prefixFactor_product hj hjn,
      ENNReal.ofReal_prod_of_nonneg (fun q hq => prefixFactor_nonneg n j (mem_primesUpTo.mp hq).2)]
  exact Finset.prod_congr rfl fun q hq => prefixCoordinate_probability n j (mem_primesUpTo.mp hq).2

theorem finiteSource_support_iff {n : ℕ} (hn : 0 < n) (j : ℕ) :
    j ∈ ((sourceLaw n).map (finiteSource n)).support ↔ 0 < j ∧ j ≤ n := by
  constructor
  · intro h
    obtain ⟨m,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨finiteSource_pos _ _,finiteSource_le hn _⟩
  rintro ⟨hj,hjn⟩
  rw [PMF.mem_support_iff,finiteSource_apply hj hjn]
  exact (ENNReal.ofReal_pos.mpr (prefixMass_pos hj)).ne'

/-- A nonnegative rational representation of every prefix atom. -/
theorem finiteSource_hasRationalMass (n : ℕ) (hn : 0 < n) :
    Probability.HasRationalMass ((sourceLaw n).map (finiteSource n)) := by
  intro j
  by_cases h : j ∈ ((sourceLaw n).map (finiteSource n)).support
  · obtain ⟨hj,hjn⟩ := (finiteSource_support_iff hn j).mp h
    let q := (∏ p ∈ fixedPrimes n j, (1 - (p:ℚ)⁻¹)) / (j:ℚ)
    have hq : (q:ℝ) = prefixMass n j := by simp [q,prefixMass]
    refine ⟨q, Rat.cast_nonneg (K:=ℝ) |>.mp ?_, ?_⟩
    · rw [hq]
      exact (prefixMass_pos hj).le
    rw [hq]
    exact finiteSource_apply hj hjn
  exact ⟨0, le_rfl, by simp [(PMF.apply_eq_zero_iff _ _).mpr h]⟩

end Arratia.Geometric
