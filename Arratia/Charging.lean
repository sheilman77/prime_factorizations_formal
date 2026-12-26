module

public import Arratia.Orientation

@[expose] public section

/-!
# The concrete first-entry charging decomposition

This module assembles actual positive core integers into the long-remainder
fibers and the one-letter boundary fibers. It applies the previously proved
local injections and rough-number bounds to obtain the complete finite
first-entry mass sum from feasible semiprime orientations.
-/

namespace Arratia.Charging

open Arratia.Arithmetic Arratia.Prefix Arratia.Orientation
open scoped BigOperators

noncomputable def coreTargets (U : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun m => m ∈ Hall.core U)

noncomputable def longTargets (U : Set ℕ) (n r p : ℕ) : Finset ℕ := by
  classical
  exact (coreTargets U n).filter (fun m => ∃ s : List ℕ,
    2 ≤ s.length ∧ m.primeFactorsList = (r.primeFactorsList ++ [p]) ++ s)

noncomputable def shortTargets (U : Set ℕ) (n r : ℕ) : Finset ℕ := by
  classical
  exact (coreTargets U n).filter (fun m => r ∉ U ∧ ∃ p q : ℕ,
    m.primeFactorsList = r.primeFactorsList ++ [p, q])

def remainderWord (r p m : ℕ) : List ℕ :=
  m.primeFactorsList.drop (r.primeFactorsList ++ [p]).length

def boundaryEdge (r m : ℕ) : ℕ × ℕ :=
  let s := m.primeFactorsList.drop r.primeFactorsList.length
  (s.headD 1, s.tail.headD 1)

@[simp] theorem mem_coreTargets {U : Set ℕ} {n m : ℕ} :
    m ∈ coreTargets U n ↔ 1 ≤ m ∧ m ≤ n ∧ m ∈ Hall.core U := by
  classical
  simp [coreTargets, and_assoc]

@[simp] theorem mem_longTargets {U : Set ℕ} {n r p m : ℕ} :
    m ∈ longTargets U n r p ↔ m ∈ coreTargets U n ∧ ∃ s : List ℕ,
      2 ≤ s.length ∧ m.primeFactorsList = (r.primeFactorsList ++ [p]) ++ s := by
  classical
  simp only [longTargets, Finset.mem_filter]

@[simp] theorem mem_shortTargets {U : Set ℕ} {n r m : ℕ} :
    m ∈ shortTargets U n r ↔ m ∈ coreTargets U n ∧ r ∉ U ∧ ∃ p q : ℕ,
      m.primeFactorsList = r.primeFactorsList ++ [p, q] := by
  classical
  simp only [shortTargets, Finset.mem_filter]

theorem coreTargets_card (U : Set ℕ) (n : ℕ) :
    (coreTargets U n).card = Hall.targetCount n (Hall.core U) := by
  classical
  rfl

theorem long_remainder_spec {U : Set ℕ} {n r p m : ℕ}
    (hm : m ∈ longTargets U n r p) :
    m.primeFactorsList = (r.primeFactorsList ++ [p]) ++ remainderWord r p m ∧
      2 ≤ (remainderWord r p m).length := by
  obtain ⟨_, s, hs, hword⟩ := mem_longTargets.mp hm
  have hrem : remainderWord r p m = s := by
    simp [remainderWord, hword]
  exact ⟨hrem.symm ▸ hword, hrem.symm ▸ hs⟩

theorem short_boundary_spec {U : Set ℕ} {n r m : ℕ}
    (hm : m ∈ shortTargets U n r) :
    m.primeFactorsList = r.primeFactorsList ++ [(boundaryEdge r m).1, (boundaryEdge r m).2] := by
  obtain ⟨_, _, p, q, hword⟩ := mem_shortTargets.mp hm
  simp [boundaryEdge, hword]

/-- Every actual core target is covered by the composite-remainder fibers or
the semiprime boundary fibers for its first-entry predecessor. -/
theorem coreTargets_covered {U : Set ℕ} (hroot : 1 ∉ U) (n : ℕ) :
    coreTargets U n ⊆ (Finset.Icc 1 n).biUnion
      (fun r => shortTargets U n r ∪
        (firstEntryPrimes U r.primeFactorsList n).biUnion (longTargets U n r)) := by
  classical
  intro m hm
  obtain ⟨hmpos, hmn, hmcore⟩ := mem_coreTargets.mp hm
  have hm0 : m ≠ 0 := Nat.ne_of_gt hmpos
  obtain ⟨a, p, s, hp, hfirst, hs, hword⟩ := integer_core_firstEntry hroot hm0 hmcore
  have hpref : a ++ [p] <+: m.primeFactorsList := ⟨s, hword.symm⟩
  have hapref : a <+: m.primeFactorsList := (List.prefix_append a [p]).trans hpref
  have hadiv : a.prod ∣ m := by
    simpa [Nat.prod_primeFactorsList hm0] using prod_dvd_of_prefix hapref
  have ha0 : a.prod ≠ 0 := by
    intro hzero
    rw [hzero] at hadiv
    exact hm0 (Nat.zero_dvd.mp hadiv)
  have hapos : 0 < a.prod := Nat.pos_of_ne_zero ha0
  have hale : a.prod ≤ n := (Nat.le_of_dvd hmpos hadiv).trans hmn
  let r := a.prod
  have hrmem : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hapos, hale⟩
  have hcanon : r.primeFactorsList = a := primeFactorsList_prod_of_prefix hapref
  have hpdiv : (a ++ [p]).prod ∣ m := by
    simpa [Nat.prod_primeFactorsList hm0] using prod_dvd_of_prefix hpref
  have hprefixle : r * p ≤ n := by
    simpa [r] using (Nat.le_of_dvd hmpos hpdiv).trans hmn
  have hpbound : p ≤ n / r := (Nat.le_div_iff_mul_le hapos).2
    (by simpa [Nat.mul_comm] using hprefixle)
  have hpT : p ∈ firstEntryPrimes U r.primeFactorsList n := by
    apply (mem_firstEntryPrimes U r.primeFactorsList n p).2
    refine ⟨hp, ?_, ?_, ?_⟩
    · rw [Nat.prod_primeFactorsList (show r ≠ 0 from ha0)]
      exact hpbound
    · rw [hcanon]
      exact (Nat.primeFactorsList_sorted m).pairwise.sublist hpref.sublist
    · rwa [hcanon]
  apply Finset.mem_biUnion.mpr
  refine ⟨r, hrmem, ?_⟩
  by_cases hlong : 2 ≤ s.length
  · apply Finset.mem_union.mpr
    right
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hpT, mem_longTargets.mpr ⟨hm, s, hlong, ?_⟩⟩
    rwa [hcanon]
  · have hsone : s.length = 1 := by
      have hspos : 0 < s.length := List.length_pos_iff.mpr hs
      omega
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hsone
    apply Finset.mem_union.mpr
    left
    apply mem_shortTargets.mpr
    refine ⟨hm, hfirst.1, p, q, ?_⟩
    rw [hcanon]
    simpa [List.append_assoc] using hword

theorem longTargets_count_le {U : Set ℕ} {n r p : ℕ} (hr : 0 < r) :
    ((longTargets U n r p).card : ℝ) ≤
      (compositeCount p ((n : ℝ) / ((r : ℝ) * p)) : ℝ) := by
  have h := composite_remainder_count_le (longTargets U n r p) r.primeFactorsList p n
    (remainderWord r p)
    (fun m hm => Nat.ne_of_gt (mem_coreTargets.mp (mem_longTargets.mp hm).1).1)
    (fun m hm => (mem_coreTargets.mp (mem_longTargets.mp hm).1).2.1)
    (fun _ hm => (long_remainder_spec hm).1)
    (fun _ hm => (long_remainder_spec hm).2)
  simpa [Nat.prod_primeFactorsList (Nat.ne_of_gt hr), Nat.cast_mul] using h

theorem shortTargets_edge_injective (U : Set ℕ) (n r : ℕ) :
    Set.InjOn (boundaryEdge r) (shortTargets U n r : Set ℕ) := by
  apply integer_boundary_edge_injective (shortTargets U n r) r.primeFactorsList (boundaryEdge r)
  · intro m hm
    exact Nat.ne_of_gt (mem_coreTargets.mp (mem_shortTargets.mp hm).1).1
  · exact fun _ hm => short_boundary_spec hm

theorem shortTargets_edge_mapsTo {U : Set ℕ} {n r : ℕ} (hr : 0 < r) :
    Set.MapsTo (boundaryEdge r) (shortTargets U n r : Set ℕ)
      (inducedEdges (semiprimeEdges (n / r)) (firstEntryPrimes U r.primeFactorsList n)) := by
  classical
  by_cases hbase : r ∈ U
  · intro m hm
    exact False.elim ((mem_shortTargets.mp hm).2.1 hbase)
  · have h := integer_boundary_edge_mapsTo U (shortTargets U n r) r.primeFactorsList
      (boundaryEdge r) n (firstEntryPrimes U r.primeFactorsList n)
      (by simpa [Nat.prod_primeFactorsList (Nat.ne_of_gt hr)] using hbase)
      (fun _ hm => Nat.ne_of_gt (mem_coreTargets.mp (mem_shortTargets.mp hm).1).1)
      (fun _ hm => (mem_coreTargets.mp (mem_shortTargets.mp hm).1).2.1)
      (fun _ hm => (mem_coreTargets.mp (mem_shortTargets.mp hm).1).2.2)
      (fun _ hm => short_boundary_spec hm)
      (fun p hp hbound hsort hfirst =>
        (mem_firstEntryPrimes U r.primeFactorsList n p).2 ⟨hp, hbound, hsort, hfirst⟩)
    simpa [Nat.prod_primeFactorsList (Nat.ne_of_gt hr)] using h

/-- The complete concrete combinatorial semiprime reduction: feasible
orientations imply the first-entry mass-sum bound for every proper upset.
There is no assumed whole-core cardinality inequality or chosen target map. -/
theorem core_count_le_firstEntry_mass {U : Set ℕ} (hroot : 1 ∉ U) (n : ℕ)
    (o : ∀ r : ℕ, FractionalOrientation (semiprimeEdges (n / r)))
    (hfeasible : ∀ r ∈ Finset.Icc 1 n, ∀ p ∈ primesUpTo (n / r),
      (o r).load p ≤ capacity p ((n : ℝ) / ((r : ℝ) * p))) :
    (Hall.targetCount n (Hall.core U) : ℝ) ≤
      (n : ℝ) * ∑ r ∈ Finset.Icc 1 n,
        ∑ p ∈ firstEntryPrimes U r.primeFactorsList n,
          alpha p / ((r : ℝ) * p) := by
  classical
  rw [← coreTargets_card U n]
  apply charging_bound (Finset.Icc 1 n)
    (fun r => firstEntryPrimes U r.primeFactorsList n)
    (coreTargets U n) (longTargets U n) (shortTargets U n)
    (fun r => semiprimeEdges (n / r)) o boundaryEdge
    (fun r p => (compositeCount p ((n : ℝ) / ((r : ℝ) * p)) : ℝ))
    (fun r p => capacity p ((n : ℝ) / ((r : ℝ) * p)))
    (fun r p => alpha p / ((r : ℝ) * p)) (n : ℝ)
  · exact coreTargets_covered hroot n
  · intro r hr p _hp
    exact longTargets_count_le (Finset.mem_Icc.mp hr).1
  · intro r hr
    exact shortTargets_edge_mapsTo (Finset.mem_Icc.mp hr).1
  · intro r _hr
    exact shortTargets_edge_injective U n r
  · intro r hr p hp
    obtain ⟨hpprime, hpbound, _, _⟩ := (mem_firstEntryPrimes U r.primeFactorsList n p).1 hp
    apply hfeasible r hr p
    exact mem_primesUpTo.mpr ⟨by
      simpa [Nat.prod_primeFactorsList (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1)] using hpbound,
      hpprime⟩
  · intro r _hr p _hp
    exact firstEntry_capacity_budget n r p

end Arratia.Charging
