module

public import Arratia.Charging

@[expose] public section

/-!
# First-entry count with only the last two deletions

Every target has a proper prefix whose product belongs to U. Its first
entry leaves at least one letter. If only one letter remains, the two
last-letter deletions supply both first-entry endpoints of the boundary
edge. This argument also covers a repeated final prime.
-/
namespace Arratia.LastTwoCount
open Arithmetic Prefix Orientation Charging

/-- A first entry inside the given prefix leaves a nonempty remainder
in the original prime word. No closure property of U is required. -/
theorem entry {U : Set ℕ} {m : ℕ} (hroot : 1 ∉ U)
    (h : ∃ (a : List ℕ) (p : ℕ), a ++ [p] <+: m.primeFactorsList ∧ a.prod ∈ U) :
    ∃ a p s, p.Prime ∧ FirstEntry (productSet U) a p ∧ s ≠ [] ∧
      m.primeFactorsList = (a ++ [p]) ++ s := by
  obtain ⟨b,q,⟨v,hv⟩,hb⟩ := h
  obtain ⟨a,p,hf,u,hu⟩ := exists_firstEntry (U := productSet U)
    (by simpa [productSet] using hroot) (w := b) hb
  have hw : m.primeFactorsList = (a ++ [p]) ++ (u ++ q :: v) := by
    rw [← hv,← hu]
    simp [List.append_assoc]
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hw]; simp)
  exact ⟨a,p,u ++ q :: v,hp,hf,by simp,hw⟩

/-- Fibers with a composite remainder. -/
noncomputable def long (A : Finset ℕ) (r p : ℕ) : Finset ℕ := by
  classical
  exact A.filter (fun m =>
    m.primeFactorsList = (r.primeFactorsList ++ [p]) ++ remainderWord r p m ∧
    2 ≤ (remainderWord r p m).length)

/-- Fibers on the semiprime boundary. -/
noncomputable def short (A : Finset ℕ) (U : Set ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact A.filter (fun m => r ∉ U ∧
    m.primeFactorsList = r.primeFactorsList ++ [(boundaryEdge r m).1,(boundaryEdge r m).2])

theorem covered {U : Set ℕ} {n : ℕ} {A : Finset ℕ} (hroot : 1 ∉ U)
    (hA : A ⊆ Finset.Icc 1 n)
    (hlong : ∀ m ∈ A, ∃ (a : List ℕ) (p : ℕ), a ++ [p] <+: m.primeFactorsList ∧ a.prod ∈ U) :
    A ⊆ (Finset.Icc 1 n).biUnion (fun r => short A U r ∪
      (firstEntryPrimes U r.primeFactorsList n).biUnion (long A r)) := by
  classical
  intro m hm
  obtain ⟨hmpos,hmn⟩ := Finset.mem_Icc.mp (hA hm)
  have hm0 : m ≠ 0 := Nat.ne_of_gt hmpos
  obtain ⟨a,p,s,hp,hfirst,hs,hword⟩ := entry hroot (hlong m hm)
  have hpref : a ++ [p] <+: m.primeFactorsList := ⟨s,hword.symm⟩
  have hapref := (List.prefix_append a [p]).trans hpref
  let r := a.prod
  have hd : r ∣ m := by
    simpa [Nat.prod_primeFactorsList hm0] using prod_dvd_of_prefix hapref
  have hr : 0 < r := Nat.pos_of_dvd_of_pos hd hmpos
  have hrmem : r ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨hr,(Nat.le_of_dvd hmpos hd).trans hmn⟩
  have hcanon : r.primeFactorsList = a := primeFactorsList_prod_of_prefix hapref
  refine Finset.mem_biUnion.mpr ⟨r,hrmem,Finset.mem_union.mpr ?_⟩
  by_cases hlen : 2 ≤ s.length
  · right
    have hd' : (a ++ [p]).prod ∣ m := by
      simpa [Nat.prod_primeFactorsList hm0] using prod_dvd_of_prefix hpref
    have hb : p ≤ n / r := (Nat.le_div_iff_mul_le hr).2
      (by simpa [r,Nat.mul_comm] using (Nat.le_of_dvd hmpos hd').trans hmn)
    have hpT : p ∈ firstEntryPrimes U r.primeFactorsList n := by
      rw [mem_firstEntryPrimes,hcanon]
      exact ⟨hp,hb,(Nat.primeFactorsList_sorted m).pairwise.sublist hpref.sublist,hfirst⟩
    refine Finset.mem_biUnion.mpr ⟨p,hpT,?_⟩
    unfold long
    refine Finset.mem_filter.mpr ⟨hm,?_⟩
    have hrem : remainderWord r p m = s := by simp [remainderWord,hword,hcanon]
    rw [hrem,hcanon]
    exact ⟨hword,hlen⟩
  · left
    have hspos : 0 < s.length := List.length_pos_iff.mpr hs
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (by omega : s.length = 1)
    unfold short
    refine Finset.mem_filter.mpr ⟨hm,hfirst.1,?_⟩
    simp [boundaryEdge,hword,hcanon]

theorem long_bound {n r p : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hr : 0 < r) :
    ((long A r p).card : ℝ) ≤ (compositeCount p ((n:ℝ) / ((r:ℝ) * p)) : ℝ) := by
  classical
  unfold long
  have h := composite_remainder_count_le (long A r p) r.primeFactorsList p n
    (remainderWord r p)
    (fun _ hm => Nat.ne_of_gt (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hm).1)).1)
    (fun _ hm => (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hm).1)).2)
    (fun _ hm => (Finset.mem_filter.mp hm).2.1)
    (fun _ hm => (Finset.mem_filter.mp hm).2.2)
  simpa [Nat.prod_primeFactorsList hr.ne',Nat.cast_mul,long] using h

theorem short_injective {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (U : Set ℕ) (r : ℕ) :
    Set.InjOn (boundaryEdge r) (short A U r : Set ℕ) := by
  classical
  apply integer_boundary_edge_injective (short A U r) r.primeFactorsList (boundaryEdge r)
  · intro m hm
    exact Nat.ne_of_gt (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hm).1)).1
  · exact fun _ hm => (Finset.mem_filter.mp hm).2.2

theorem short_mapsTo {U : Set ℕ} {n r : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hshort : ∀ m ∈ A, ∀ (a : List ℕ) (p q : ℕ), m.primeFactorsList = a ++ [p,q] →
      (a ++ [p]).prod ∈ U ∧ (a ++ [q]).prod ∈ U) (hr : 0 < r) :
    Set.MapsTo (boundaryEdge r) (short A U r : Set ℕ)
      (inducedEdges (semiprimeEdges (n/r)) (firstEntryPrimes U r.primeFactorsList n)) := by
  classical
  intro m hm
  change m ∈ short A U r at hm
  unfold short at hm
  obtain ⟨hm,hbase,hword⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmpos,hmn⟩ := Finset.mem_Icc.mp (hA hm)
  let p := (boundaryEdge r m).1
  let q := (boundaryEdge r m).2
  change m.primeFactorsList = r.primeFactorsList ++ [p,q] at hword
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hword]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hword]; simp)
  have hs : List.Pairwise (· ≤ ·) (r.primeFactorsList ++ [p,q]) := by
    rw [← hword]
    exact (Nat.primeFactorsList_sorted m).pairwise
  have hpq : p ≤ q := by simpa using (List.pairwise_append.mp hs).2.1
  have hsp := hs.sublist ((List.sublist_append_left [p] [q]).append_left r.primeFactorsList)
  have hsq := hs.sublist ((List.sublist_cons_self p [q]).append_left r.primeFactorsList)
  have hb := lastTwo_edge_below_cutoff (Nat.ne_of_gt hmpos) hmn hword
  have hbase' : r.primeFactorsList.prod ∉ U := by rwa [Nat.prod_primeFactorsList hr.ne']
  obtain ⟨hpu,hqu⟩ := hshort m hm _ _ _ hword
  apply Finset.mem_filter.mpr
  refine ⟨mem_semiprimeEdges.mpr ⟨hp,hq,hpq,?_⟩,?_,?_⟩
  · rwa [Nat.prod_primeFactorsList hr.ne'] at hb
  · exact (mem_firstEntryPrimes U _ _ p).mpr
      ⟨hp,(Nat.le_mul_of_pos_right _ hq.pos).trans hb,hsp,hbase',hpu⟩
  · exact (mem_firstEntryPrimes U _ _ q).mpr
      ⟨hq,(Nat.le_mul_of_pos_left _ hp.pos).trans hb,hsq,hbase',hqu⟩

/-- Feasible orientations bound the number of all targets satisfying
the two prefix hypotheses by the first-entry mass sum. -/
theorem count {U : Set ℕ} {n : ℕ} {A : Finset ℕ} (hroot : 1 ∉ U)
    (hA : A ⊆ Finset.Icc 1 n)
    (hlong : ∀ m ∈ A, ∃ (a : List ℕ) (p : ℕ), a ++ [p] <+: m.primeFactorsList ∧ a.prod ∈ U)
    (hshort : ∀ m ∈ A, ∀ (a : List ℕ) (p q : ℕ), m.primeFactorsList = a ++ [p,q] →
      (a ++ [p]).prod ∈ U ∧ (a ++ [q]).prod ∈ U)
    (o : ∀ r : ℕ, FractionalOrientation (semiprimeEdges (n/r)))
    (hfeasible : ∀ r ∈ Finset.Icc 1 n, ∀ p ∈ primesUpTo (n/r),
      (o r).load p ≤ capacity p ((n:ℝ) / ((r:ℝ) * p))) :
    (A.card:ℝ) ≤ (n:ℝ) * ∑ r ∈ Finset.Icc 1 n,
      ∑ p ∈ firstEntryPrimes U r.primeFactorsList n, alpha p / ((r:ℝ) * p) := by
  classical
  apply charging_bound (Finset.Icc 1 n)
    (fun r => firstEntryPrimes U r.primeFactorsList n)
    A (long A) (short A U) (fun r => semiprimeEdges (n/r)) o boundaryEdge
    (fun r p => (compositeCount p ((n:ℝ) / ((r:ℝ) * p)) : ℝ))
    (fun r p => capacity p ((n:ℝ) / ((r:ℝ) * p)))
    (fun r p => alpha p / ((r:ℝ) * p)) (n:ℝ)
  · exact covered hroot hA hlong
  · exact fun _ hr _ _ => long_bound hA (Finset.mem_Icc.mp hr).1
  · exact fun _ hr => short_mapsTo hA hshort (Finset.mem_Icc.mp hr).1
  · exact fun r _ => short_injective hA U r
  · intro r hr p hp
    obtain ⟨hpprime,hpbound,_,_⟩ := (mem_firstEntryPrimes U r.primeFactorsList n p).1 hp
    apply hfeasible r hr p
    exact mem_primesUpTo.mpr ⟨by
      simpa [Nat.prod_primeFactorsList (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1)] using hpbound,
      hpprime⟩
  · exact fun r _ p _ => firstEntry_capacity_budget n r p

end Arratia.LastTwoCount
