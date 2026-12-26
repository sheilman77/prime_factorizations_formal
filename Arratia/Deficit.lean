module

public import Arratia.Geometric
public import Arratia.Arithmetic

@[expose] public section

/-!
# The sum of positive exponent deficits

Natural subtraction is the positive part of the exponent difference.  The
finite sum below is proved equivalent to the exact one-prime divisibility
relation, then transferred to the genuine source and uniform-target coupling.
-/

namespace Arratia.Deficit

open Arratia.Arithmetic Arratia.Geometric
open scoped BigOperators

/-- The total positive prime-exponent deficit at a finite cutoff. -/
def totalDeficit (n target source : ℕ) : ℕ :=
  ∑ p ∈ primesUpTo n, (target.factorization p - source.factorization p)

theorem factorization_eq_zero_outside_cutoff {n target p : ℕ} (ht : target ≤ n)
    (hp : p ∉ primesUpTo n) : target.factorization p = 0 := by
  by_cases hprime : p.Prime
  · have hnp : n < p := by
      by_contra h
      exact hp (mem_primesUpTo.mpr ⟨Nat.le_of_not_gt h, hprime⟩)
    exact Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt ht hnp)
  · exact Nat.factorization_eq_zero_of_not_prime target hprime

/-- The finite deficit sum vanishes exactly when the target divides the
source. Positivity excludes the exceptional zero factorization. -/
theorem totalDeficit_eq_zero_iff {n target source : ℕ}
    (ht : 0 < target) (hs : 0 < source) (htn : target ≤ n) :
    totalDeficit n target source = 0 ↔ target ∣ source := by
  constructor
  · intro hsum
    apply (Nat.factorization_le_iff_dvd (Nat.ne_of_gt ht) (Nat.ne_of_gt hs)).mp
    intro p
    by_cases hp : p ∈ primesUpTo n
    · have hle := Finset.single_le_sum
        (fun q (_hq : q ∈ primesUpTo n) => Nat.zero_le
          (target.factorization q - source.factorization q)) hp
      change target.factorization p - source.factorization p ≤
        totalDeficit n target source at hle
      omega
    · rw [factorization_eq_zero_outside_cutoff htn hp]
      exact Nat.zero_le _
  · intro hdiv
    have hfac := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt ht) (Nat.ne_of_gt hs)).mpr hdiv
    apply Finset.sum_eq_zero
    intro p _hp
    exact Nat.sub_eq_zero_of_le (hfac p)

/-- The manuscript's positive-deficit condition is exactly the one-prime
compatibility relation on positive integers at the stated target cutoff. -/
theorem compatible_iff_totalDeficit_le_one {n target source : ℕ}
    (ht : 0 < target) (hs : 0 < source) (htn : target ≤ n) :
    Hall.OnePrimeCompatible target source ↔ totalDeficit n target source ≤ 1 := by
  classical
  constructor
  · intro hcompatible
    obtain ⟨P, hP, hdiv⟩ := compatible_bounded_prime_multiplier ht htn hcompatible
    rcases hP with rfl | ⟨hprime, hPn⟩
    · have hzero := (totalDeficit_eq_zero_iff ht hs htn).mpr (by simpa using hdiv)
      omega
    · have hfac := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt ht)
        (mul_ne_zero (Nat.ne_of_gt hs) hprime.ne_zero)).mpr hdiv
      have hpoint (q : ℕ) :
          target.factorization q - source.factorization q ≤ if q = P then 1 else 0 := by
        have h := hfac q
        rw [Nat.factorization_mul (Nat.ne_of_gt hs) hprime.ne_zero,
          add_apply, hprime.factorization, Finsupp.single_apply] at h
        omega
      calc
        totalDeficit n target source ≤ ∑ q ∈ primesUpTo n, (if q = P then 1 else 0) :=
          Finset.sum_le_sum (fun q _ => hpoint q)
        _ = 1 := by simp [mem_primesUpTo.mpr ⟨hPn, hprime⟩]
  · intro hsum
    by_cases hpositive : ∃ p ∈ primesUpTo n,
        0 < target.factorization p - source.factorization p
    · obtain ⟨p, hp, hdefect⟩ := hpositive
      have hprime := (mem_primesUpTo.mp hp).2
      have hsingle := Finset.single_le_sum
        (fun q (_hq : q ∈ primesUpTo n) => Nat.zero_le
          (target.factorization q - source.factorization q)) hp
      change target.factorization p - source.factorization p ≤
        totalDeficit n target source at hsingle
      have herase : (∑ q ∈ (primesUpTo n).erase p,
          (target.factorization q - source.factorization q)) = 0 := by
        have heq := Finset.add_sum_erase (primesUpTo n)
          (fun q => target.factorization q - source.factorization q) hp
        change target.factorization p - source.factorization p +
          (∑ q ∈ (primesUpTo n).erase p,
            (target.factorization q - source.factorization q)) =
          totalDeficit n target source at heq
        omega
      apply Hall.compatible_iff_prime_multiplier.mpr
      refine ⟨p, Or.inr hprime, ?_⟩
      apply (Nat.factorization_le_iff_dvd (Nat.ne_of_gt ht)
        (mul_ne_zero (Nat.ne_of_gt hs) hprime.ne_zero)).mp
      intro q
      rw [Nat.factorization_mul (Nat.ne_of_gt hs) hprime.ne_zero,
        add_apply, hprime.factorization, Finsupp.single_apply]
      by_cases hpq : p = q
      · subst q
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right (Ne.symm hpq), add_zero]
        by_cases hq : q ∈ primesUpTo n
        · have hqe : q ∈ (primesUpTo n).erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
          have hle := Finset.single_le_sum
            (fun a (_ha : a ∈ (primesUpTo n).erase p) => Nat.zero_le
              (target.factorization a - source.factorization a)) hqe
          omega
        · rw [factorization_eq_zero_outside_cutoff htn hq]
          exact Nat.zero_le _
    · left
      apply (Nat.factorization_le_iff_dvd (Nat.ne_of_gt ht) (Nat.ne_of_gt hs)).mp
      intro p
      by_cases hp : p ∈ primesUpTo n
      · have hnot : ¬ 0 < target.factorization p - source.factorization p :=
          fun h => hpositive ⟨p, hp, h⟩
        omega
      · rw [factorization_eq_zero_outside_cutoff htn hp]
        exact Nat.zero_le _

/-- Every integer represented by the geometric prime coordinates is
positive, independently of the length of the supplied exponent list. -/
theorem sourceInteger_pos (n : ℕ) (es : List ℕ) :
    0 < sourceInteger (primeList n) es := by
  apply Nat.pos_of_ne_zero
  exact Capping.powProduct_ne_zero
    (fun p hp => (mem_primeList.mp hp).1) es

theorem sourceLaw_support_pos {n m : ℕ} (hm : m ∈ (sourceLaw n).support) : 0 < m := by
  obtain ⟨es, _hes, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  exact sourceInteger_pos n es

theorem coupling_support_bounds {n : ℕ} {hn : 0 < n} {joint : PMF (ℕ × ℕ)}
    (hj : Probability.IsCoupling joint (sourceLaw n) (uniformInitial n hn))
    {m k : ℕ} (hmk : (m,k) ∈ joint.support) : 0 < m ∧ 0 < k ∧ k ≤ n := by
  have hm : m ∈ (sourceLaw n).support := by
    rw [← hj.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(m,k), hmk, rfl⟩
  have hk : k ∈ (uniformInitial n hn).support := by
    rw [← hj.2]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(m,k), hmk, rfl⟩
  exact ⟨sourceLaw_support_pos hm, (uniformInitial_support n hn k).mp hk⟩

/-- The actual Arratia coupling is equivalent to the finite sum of positive
factorization deficits being at most one at every supported joint atom. -/
theorem arratiaAt_iff_deficitCoupling (n : ℕ) (hn : 0 < n) :
    ArratiaAt n hn ↔
    ∃ joint : PMF (ℕ × ℕ),
      Probability.IsCoupling joint (sourceLaw n) (uniformInitial n hn) ∧
      Probability.Supported (fun m k => totalDeficit n k m ≤ 1) joint := by
  constructor
  · rintro ⟨joint, hj, hc⟩
    refine ⟨joint, hj, ?_⟩
    intro m k hmk
    obtain ⟨hm, hk, hkn⟩ := coupling_support_bounds hj hmk
    exact (compatible_iff_totalDeficit_le_one hk hm hkn).mp (hc m k hmk)
  · rintro ⟨joint, hj, hd⟩
    refine ⟨joint, hj, ?_⟩
    intro m k hmk
    obtain ⟨hm, hk, hkn⟩ := coupling_support_bounds hj hmk
    exact (compatible_iff_totalDeficit_le_one hk hm hkn).mpr (hd m k hmk)

/-- The same positive-deficit sum written directly in the sampled exponent
coordinates, paired in order with the distinct primes at most n. -/
def coordinateDeficit (n target : ℕ) (es : List ℕ) : ℕ :=
  (List.zipWith (fun p e => target.factorization p - e) (primeList n) es).sum

theorem sourceInteger_factorization_head {p : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hprime : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps)
    (e : ℕ) (es : List ℕ) :
    (sourceInteger (p :: ps) (e :: es)).factorization p = e := by
  change (Capping.powProduct (p :: ps) (e :: es)).factorization p = e
  rw [Capping.powProduct_cons,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Capping.powProduct_ne_zero hprime es),
    add_apply, hp.factorization_pow, Finsupp.single_apply, ite_eq_left rfl,
    Capping.factorization_powProduct_notMem hprime es hnot, add_zero]

theorem sourceInteger_factorization_tail {p q : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hprime : ∀ a ∈ ps, a.Prime) (hpq : p ≠ q)
    (e : ℕ) (es : List ℕ) :
    (sourceInteger (p :: ps) (e :: es)).factorization q =
      (sourceInteger ps es).factorization q := by
  change (Capping.powProduct (p :: ps) (e :: es)).factorization q =
    (Capping.powProduct ps es).factorization q
  rw [Capping.powProduct_cons,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Capping.powProduct_ne_zero hprime es),
    add_apply, hp.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hpq), zero_add]

/-- For distinct prime coordinates, the deficit sum of the product's
factorization is exactly the sum of the actual coordinate deficits. -/
theorem factorization_deficit_eq_zipWith {ps es : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (hlen : es.length = ps.length) (target : ℕ) :
    (∑ p ∈ ps.toFinset,
      (target.factorization p - (sourceInteger ps es).factorization p)) =
      (List.zipWith (fun p e => target.factorization p - e) ps es).sum := by
  induction ps generalizing es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hp := hprime p (by simp)
      have hrest : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
      have hnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
      have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
      have hlen' : es.length = ps.length := by simpa using hlen
      simp only [List.toFinset_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [Finset.sum_insert (by simpa using hnot),
        sourceInteger_factorization_head hp hrest hnot e es]
      congr 1
      calc
        (∑ q ∈ ps.toFinset,
            (target.factorization q - (sourceInteger (p :: ps) (e :: es)).factorization q)) =
            ∑ q ∈ ps.toFinset,
              (target.factorization q - (sourceInteger ps es).factorization q) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hpq : p ≠ q := by
            intro heq
            exact hnot (heq.symm ▸ List.mem_toFinset.mp hq)
          rw [sourceInteger_factorization_tail hp hrest hpq e es]
        _ = _ := ih hrest hnd hlen'

theorem totalDeficit_sourceInteger {n : ℕ} {es : List ℕ}
    (hlen : es.length = (primeList n).length) (target : ℕ) :
    totalDeficit n target (sourceInteger (primeList n) es) = coordinateDeficit n target es := by
  have hset : (primeList n).toFinset = primesUpTo n := by
    ext p
    simp [and_comm]
  rw [totalDeficit, ← hset]
  exact factorization_deficit_eq_zipWith
    (fun p hp => (mem_primeList.mp hp).1) (primeList_nodup n) hlen target

theorem compatible_sourceInteger_iff_coordinateDeficit_le_one
    {n target : ℕ} {es : List ℕ} (ht : 0 < target) (htn : target ≤ n)
    (hlen : es.length = (primeList n).length) :
    Hall.OnePrimeCompatible target (sourceInteger (primeList n) es) ↔
      coordinateDeficit n target es ≤ 1 := by
  rw [compatible_iff_totalDeficit_le_one ht (sourceInteger_pos n es) htn,
    totalDeficit_sourceInteger hlen]

theorem exponent_coupling_support_bounds {n : ℕ} {hn : 0 < n}
    {joint : PMF (List ℕ × ℕ)}
    (hj : Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn))
    {es : List ℕ} {k : ℕ} (hesk : (es,k) ∈ joint.support) :
    es.length = (primeList n).length ∧ 0 < k ∧ k ≤ n := by
  have hes : es ∈ (exponentVector (primeList n)).support := by
    rw [← hj.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(es,k), hesk, rfl⟩
  have hk : k ∈ (uniformInitial n hn).support := by
    rw [← hj.2]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(es,k), hesk, rfl⟩
  exact ⟨exponentVector_length hes, (uniformInitial_support n hn k).mp hk⟩

/-- The manuscript's finite sum of positive deficits, now written in the
actual independent sampled coordinates. Their full joint marginal is
preserved, while the uniform target may be correlated with them. -/
theorem arratiaAt_iff_coordinateDeficitCoupling (n : ℕ) (hn : 0 < n) :
    ArratiaAt n hn ↔
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => coordinateDeficit n k es ≤ 1) joint := by
  rw [arratiaAt_iff_exponentVectorCoupling]
  constructor
  · rintro ⟨joint, hj, hc⟩
    refine ⟨joint, hj, ?_⟩
    intro es k hesk
    obtain ⟨hlen, hk, hkn⟩ := exponent_coupling_support_bounds hj hesk
    exact (compatible_sourceInteger_iff_coordinateDeficit_le_one hk hkn hlen).mp (hc es k hesk)
  · rintro ⟨joint, hj, hd⟩
    refine ⟨joint, hj, ?_⟩
    intro es k hesk
    obtain ⟨hlen, hk, hkn⟩ := exponent_coupling_support_bounds hj hesk
    exact (compatible_sourceInteger_iff_coordinateDeficit_le_one hk hkn hlen).mpr (hd es k hesk)

end Arratia.Deficit
