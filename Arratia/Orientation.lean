module

public import Arratia.Arithmetic
public import Arratia.Prefix
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fractional orientations and the charging argument

Edges are ordered pairs only to choose a canonical representation; loops are
allowed. Each edge has one unit of demand split between its two displayed
endpoints. The main graph theorem bounds induced edge counts by the sum of
vertex capacities. The charging theorem then combines local composite-count
bounds, an injection of boundary targets into those edges, and source
cylinders. All arithmetic and probabilistic premises are explicit.
-/

namespace Arratia.Orientation

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- A unit demand on each edge, split nonnegatively between its endpoints.
For a loop the two contributions are charged to the same vertex. -/
structure FractionalOrientation (edges : Finset (V × V)) where
  left : V × V → ℝ
  right : V × V → ℝ
  left_nonneg : ∀ e ∈ edges, 0 ≤ left e
  right_nonneg : ∀ e ∈ edges, 0 ≤ right e
  unit : ∀ e ∈ edges, left e + right e = 1

/-- The induced edge set, including any loop at a chosen vertex. -/
def inducedEdges (edges : Finset (V × V)) (T : Finset V) : Finset (V × V) :=
  edges.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)

namespace FractionalOrientation

variable {edges : Finset (V × V)} (o : FractionalOrientation edges)

noncomputable def incident (e : V × V) (v : V) : ℝ :=
  (if e.1 = v then o.left e else 0) + (if e.2 = v then o.right e else 0)

noncomputable def load (v : V) : ℝ := ∑ e ∈ edges, o.incident e v

noncomputable def into (T : Finset V) (e : V × V) : ℝ :=
  (if e.1 ∈ T then o.left e else 0) + (if e.2 ∈ T then o.right e else 0)

theorem incident_nonneg {e : V × V} (he : e ∈ edges) (v : V) :
    0 ≤ o.incident e v := by
  unfold incident
  split_ifs <;> linarith [o.left_nonneg e he, o.right_nonneg e he]

theorem load_nonneg (v : V) : 0 ≤ o.load v :=
  Finset.sum_nonneg (fun _ he => o.incident_nonneg he v)

theorem into_nonneg {e : V × V} (he : e ∈ edges) (T : Finset V) :
    0 ≤ o.into T e := by
  unfold into
  split_ifs <;> linarith [o.left_nonneg e he, o.right_nonneg e he]

theorem sum_load (T : Finset V) :
    (∑ v ∈ T, o.load v) = ∑ e ∈ edges, o.into T e := by
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp [incident, into, Finset.sum_add_distrib]

theorem loop_incident {v : V} (he : (v, v) ∈ edges) :
    o.incident (v, v) v = 1 := by
  simpa [incident] using o.unit (v, v) he

/-- The induced edges send exactly one unit each into their endpoint set. -/
theorem induced_card_eq_into (T : Finset V) :
    ((inducedEdges edges T).card : ℝ) =
      ∑ e ∈ inducedEdges edges T, o.into T e := by
  calc
    ((inducedEdges edges T).card : ℝ) =
        ∑ _e ∈ inducedEdges edges T, (1 : ℝ) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨heE, hleft, hright⟩ := Finset.mem_filter.mp he
      simp only [into, if_pos hleft, if_pos hright]
      exact (o.unit e heE).symm

/-- **Fractional orientation bound.** Feasible endpoint loads bound every
induced edge count, with loops handled by the same statement. -/
theorem induced_card_le_capacity (T : Finset V) (capacity : V → ℝ)
    (hfeasible : ∀ v ∈ T, o.load v ≤ capacity v) :
    ((inducedEdges edges T).card : ℝ) ≤ ∑ v ∈ T, capacity v := by
  calc
    ((inducedEdges edges T).card : ℝ) =
        ∑ e ∈ inducedEdges edges T, o.into T e := o.induced_card_eq_into T
    _ ≤ ∑ e ∈ edges, o.into T e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e he _ => o.into_nonneg he T)
    _ = ∑ v ∈ T, o.load v := (o.sum_load T).symm
    _ ≤ ∑ v ∈ T, capacity v := Finset.sum_le_sum hfeasible

/-- Restricting the edge set can only decrease any incident load. -/
theorem restricted_load_le {small : Finset (V × V)} (hsub : small ⊆ edges) (v : V) :
    (∑ e ∈ small, o.incident e v) ≤ o.load v :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ he _ => o.incident_nonneg he v)

/-- The version needed for the prescribed deletion kernel counts all incident
edges into `T`, including edges with only one endpoint in `T`. -/
theorem restricted_incident_mass_le {small : Finset (V × V)} (hsub : small ⊆ edges)
    (T : Finset V) (capacity : V → ℝ)
    (hfeasible : ∀ v ∈ T, o.load v ≤ capacity v) :
    (∑ v ∈ T, ∑ e ∈ small, o.incident e v) ≤ ∑ v ∈ T, capacity v := by
  exact Finset.sum_le_sum (fun v hv => (o.restricted_load_le hsub v).trans (hfeasible v hv))

end FractionalOrientation

section Charging

variable {R M J I : Type*} [DecidableEq R] [DecidableEq M] [DecidableEq J]

omit [DecidableEq J] in
/-- The first-entry hypotheses themselves imply disjoint source cylinders,
including uniqueness of the predecessor/last-letter pair. -/
theorem firstEntry_cylinders_disjoint {A : Type*} [DecidableEq A]
    (U : Set (List A)) (hU : Arratia.Prefix.Upward U)
    (indices : Finset (List A × A))
    (hfirst : ∀ a ∈ indices, Arratia.Prefix.FirstEntry U a.1 a.2)
    (sources : Finset J) (word : J → List A) :
    Set.PairwiseDisjoint (indices : Set (List A × A))
      (fun a : List A × A => sources.filter (fun j => a.1 ++ [a.2] <+: word j)) := by
  classical
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro j haj hbj
  have hroot := Arratia.Prefix.firstEntry_unique hU (hfirst a ha) (hfirst b hb)
    (Finset.mem_filter.mp haj).2 (Finset.mem_filter.mp hbj).2
  have hpair := List.append_inj' hroot (by simp)
  have hletter : a.2 = b.2 := by simpa using hpair.2
  exact hab (Prod.ext hpair.1 hletter)

/-- A finite collection of pairwise disjoint cylinders has no more mass than
any event containing it. This is the finite source-mass step in §2 and §9. -/
theorem disjoint_cylinder_mass_le (indices : Finset I) (cylinder : I → Finset J)
    (event : Finset J) (mass : J → ℝ)
    (hdisj : Set.PairwiseDisjoint (↑indices) cylinder)
    (hsub : ∀ i ∈ indices, cylinder i ⊆ event)
    (hmass : ∀ j ∈ event, 0 ≤ mass j) :
    (∑ i ∈ indices, ∑ j ∈ cylinder i, mass j) ≤ ∑ j ∈ event, mass j := by
  classical
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hj
    exact hsub i hi hji
  · intro j hj _
    exact hmass j hj

omit [DecidableEq R] in
/-- The finite combinatorial charging inequality.

`long r p` contains targets whose first-entry prefix has at least two further
factors. `short r` contains targets with exactly one further factor. The
latter targets inject into induced semiprime edges. Coverage, local rough
count bounds, and the orientation feasibility are separate hypotheses;
there is no assumption on the total core cardinality.
-/
theorem charging_bound (groups : Finset R) (T : R → Finset V)
    (targets : Finset M) (long : R → V → Finset M) (short : R → Finset M)
    (edges : R → Finset (V × V)) (o : ∀ r, FractionalOrientation (edges r))
    (edgeOf : R → M → V × V) (composite capacity cylinderMass : R → V → ℝ)
    (N : ℝ)
    (hcover : targets ⊆ groups.biUnion
      (fun r => short r ∪ (T r).biUnion (long r)))
    (hlong : ∀ r ∈ groups, ∀ p ∈ T r, ((long r p).card : ℝ) ≤ composite r p)
    (hshort_map : ∀ r ∈ groups, Set.MapsTo (edgeOf r) (short r)
      (inducedEdges (edges r) (T r)))
    (hshort_inj : ∀ r ∈ groups, Set.InjOn (edgeOf r) (short r))
    (hfeasible : ∀ r ∈ groups, ∀ p ∈ T r, (o r).load p ≤ capacity r p)
    (hbudget : ∀ r ∈ groups, ∀ p ∈ T r,
      composite r p + capacity r p = N * cylinderMass r p) :
    (targets.card : ℝ) ≤ N * ∑ r ∈ groups, ∑ p ∈ T r, cylinderMass r p := by
  classical
  have hcardNat : targets.card ≤
      ∑ r ∈ groups, ((short r).card + ∑ p ∈ T r, (long r p).card) := by
    calc
      targets.card ≤ (groups.biUnion
          (fun r => short r ∪ (T r).biUnion (long r))).card := Finset.card_le_card hcover
      _ ≤ ∑ r ∈ groups, (short r ∪ (T r).biUnion (long r)).card := Finset.card_biUnion_le
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcard : (targets.card : ℝ) ≤
      ∑ r ∈ groups, (((short r).card : ℝ) + ∑ p ∈ T r, ((long r p).card : ℝ)) := by
    exact_mod_cast hcardNat
  calc
    (targets.card : ℝ) ≤
        ∑ r ∈ groups, (((short r).card : ℝ) + ∑ p ∈ T r, ((long r p).card : ℝ)) := hcard
    _ ≤ ∑ r ∈ groups, N * ∑ p ∈ T r, cylinderMass r p := by
      apply Finset.sum_le_sum
      intro r hr
      have hshortNat : (short r).card ≤ (inducedEdges (edges r) (T r)).card :=
        Finset.card_le_card_of_injOn (edgeOf r) (hshort_map r hr) (hshort_inj r hr)
      have hshort : ((short r).card : ℝ) ≤ ∑ p ∈ T r, capacity r p := by
        have hcast : ((short r).card : ℝ) ≤ ((inducedEdges (edges r) (T r)).card : ℝ) := by
          exact_mod_cast hshortNat
        exact hcast.trans ((o r).induced_card_le_capacity (T r) (capacity r) (hfeasible r hr))
      calc
        (((short r).card : ℝ) + ∑ p ∈ T r, ((long r p).card : ℝ)) ≤
            (∑ p ∈ T r, capacity r p) + ∑ p ∈ T r, composite r p :=
          add_le_add hshort (Finset.sum_le_sum (hlong r hr))
        _ = ∑ p ∈ T r, (composite r p + capacity r p) := by
          rw [Finset.sum_add_distrib]
          ring
        _ = ∑ p ∈ T r, N * cylinderMass r p :=
          Finset.sum_congr rfl (hbudget r hr)
        _ = N * ∑ p ∈ T r, cylinderMass r p := (Finset.mul_sum _ _ _).symm
    _ = N * ∑ r ∈ groups, ∑ p ∈ T r, cylinderMass r p := (Finset.mul_sum _ _ _).symm

omit [DecidableEq R] in
/-- Complete finite charging step, including the disjoint source-cylinder
mass comparison. The hypotheses are local counts, a boundary injection,
orientation feasibility, and cylinder identities; the core inequality is
the conclusion. -/
theorem charging_core_bound (groups : Finset R) (T : R → Finset V)
    (targets : Finset M) (long : R → V → Finset M) (short : R → Finset M)
    (edges : R → Finset (V × V)) (o : ∀ r, FractionalOrientation (edges r))
    (edgeOf : R → M → V × V) (composite capacity cylinderMass : R → V → ℝ)
    (N : ℝ) (hN : 0 ≤ N)
    (hcover : targets ⊆ groups.biUnion
      (fun r => short r ∪ (T r).biUnion (long r)))
    (hlong : ∀ r ∈ groups, ∀ p ∈ T r, ((long r p).card : ℝ) ≤ composite r p)
    (hshort_map : ∀ r ∈ groups, Set.MapsTo (edgeOf r) (short r)
      (inducedEdges (edges r) (T r)))
    (hshort_inj : ∀ r ∈ groups, Set.InjOn (edgeOf r) (short r))
    (hfeasible : ∀ r ∈ groups, ∀ p ∈ T r, (o r).load p ≤ capacity r p)
    (hbudget : ∀ r ∈ groups, ∀ p ∈ T r,
      composite r p + capacity r p = N * cylinderMass r p)
    (cylinder : R → V → Finset J) (event : Finset J) (mass : J → ℝ)
    (hcylinder : ∀ r ∈ groups, ∀ p ∈ T r,
      cylinderMass r p = ∑ j ∈ cylinder r p, mass j)
    (hdisj : Set.PairwiseDisjoint (↑(groups.sigma T) : Set (Σ _ : R, V))
      (fun a : Σ _ : R, V => cylinder a.1 a.2))
    (hsub : ∀ r ∈ groups, ∀ p ∈ T r, cylinder r p ⊆ event)
    (hmass : ∀ j ∈ event, 0 ≤ mass j) :
    (targets.card : ℝ) ≤ N * ∑ j ∈ event, mass j := by
  classical
  have hcharge := charging_bound groups T targets long short edges o edgeOf
    composite capacity cylinderMass N hcover hlong hshort_map hshort_inj hfeasible hbudget
  have hcyl : (∑ r ∈ groups, ∑ p ∈ T r, cylinderMass r p) ≤
      ∑ j ∈ event, mass j := by
    calc
      (∑ r ∈ groups, ∑ p ∈ T r, cylinderMass r p) =
          ∑ a ∈ groups.sigma T, ∑ j ∈ cylinder a.1 a.2, mass j := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro r hr
        exact Finset.sum_congr rfl (hcylinder r hr)
      _ ≤ ∑ j ∈ event, mass j := by
        apply disjoint_cylinder_mass_le _ _ _ _ hdisj ?_ hmass
        intro a ha
        obtain ⟨hr, hp⟩ := Finset.mem_sigma.mp ha
        exact hsub a.1 hr a.2 hp
  exact hcharge.trans (mul_le_mul_of_nonneg_left hcyl hN)

end Charging

section Semiprimes

open Arratia.Arithmetic

/-- Canonically ordered semiprime edges, with one loop for every prime square. -/
def semiprimeEdges (n : ℕ) : Finset (ℕ × ℕ) :=
  ((primesUpTo n).product (primesUpTo n)).filter
    (fun e => e.1 ≤ e.2 ∧ e.1 * e.2 ≤ n)

@[simp] theorem mem_semiprimeEdges {n p q : ℕ} :
    (p, q) ∈ semiprimeEdges n ↔ p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q ≤ n := by
  constructor
  · intro h
    obtain ⟨hprod, hpq, hbound⟩ := Finset.mem_filter.mp h
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hprod
    exact ⟨(mem_primesUpTo.mp hp).2, (mem_primesUpTo.mp hq).2, hpq, hbound⟩
  · rintro ⟨hp, hq, hpq, hbound⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpq, hbound⟩
    · exact mem_primesUpTo.mpr ⟨(Nat.le_mul_of_pos_right p hq.pos).trans hbound, hp⟩
    · exact mem_primesUpTo.mpr ⟨(Nat.le_mul_of_pos_left q hp.pos).trans hbound, hq⟩

/-- The actual finite set of eligible first-entry endpoints for one predecessor
word. Nondecreasing order expresses the manuscript's largest-prime condition. -/
noncomputable def firstEntryPrimes (U : Set ℕ) (r : List ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (primesUpTo (n / r.prod)).filter (fun p =>
    List.Pairwise (· ≤ ·) (r ++ [p]) ∧
      Arratia.Prefix.FirstEntry (Arratia.Prefix.productSet U) r p)

@[simp] theorem mem_firstEntryPrimes (U : Set ℕ) (r : List ℕ) (n p : ℕ) :
    p ∈ firstEntryPrimes U r n ↔ p.Prime ∧ p ≤ n / r.prod ∧
      List.Pairwise (· ≤ ·) (r ++ [p]) ∧
      Arratia.Prefix.FirstEntry (Arratia.Prefix.productSet U) r p := by
  classical
  simp [firstEntryPrimes, and_assoc, and_left_comm]

/-- The boundary edge encoding is injective once its canonical prime-word
decomposition is specified. This is the injection used in the charging theorem. -/
theorem integer_boundary_edge_injective (targets : Finset ℕ) (r : List ℕ)
    (edgeOf : ℕ → ℕ × ℕ)
    (hpos : ∀ m ∈ targets, m ≠ 0)
    (hword : ∀ m ∈ targets,
      m.primeFactorsList = r ++ [(edgeOf m).1, (edgeOf m).2]) :
    Set.InjOn edgeOf (targets : Set ℕ) := by
  intro m hm m' hm' heq
  apply Arratia.Prefix.primeFactorsList_injective_positive (hpos m hm) (hpos m' hm')
  rw [hword m hm, hword m' hm', heq]

/-- Actual positive core targets in the one-letter-remainder case map into
the induced semiprime graph of their first-entry endpoints. -/
theorem integer_boundary_edge_mapsTo (U : Set ℕ) (targets : Finset ℕ)
    (r : List ℕ) (edgeOf : ℕ → ℕ × ℕ) (n : ℕ) (T : Finset ℕ)
    (hbase : r.prod ∉ U) (hpos : ∀ m ∈ targets, m ≠ 0)
    (hcutoff : ∀ m ∈ targets, m ≤ n)
    (hcore : ∀ m ∈ targets, m ∈ Arratia.Hall.core U)
    (hword : ∀ m ∈ targets,
      m.primeFactorsList = r ++ [(edgeOf m).1, (edgeOf m).2])
    (hT : ∀ p, p.Prime → p ≤ n / r.prod → List.Pairwise (· ≤ ·) (r ++ [p]) →
      Arratia.Prefix.FirstEntry (Arratia.Prefix.productSet U) r p → p ∈ T) :
    Set.MapsTo edgeOf (targets : Set ℕ) (inducedEdges (semiprimeEdges (n / r.prod)) T) := by
  intro m hm
  obtain ⟨hp, hq, hpq, hfirstp, hfirstq⟩ :=
    Arratia.Prefix.integer_core_lastTwo_endpoints (hpos m hm) (hcore m hm) (hword m hm) hbase
  have hbound := Arratia.Prefix.lastTwo_edge_below_cutoff
    (hpos m hm) (hcutoff m hm) (hword m hm)
  have hsort : List.Pairwise (· ≤ ·) (r ++ [(edgeOf m).1, (edgeOf m).2]) := by
    rw [← hword m hm]
    exact (Nat.primeFactorsList_sorted m).pairwise
  have hsortp : List.Pairwise (· ≤ ·) (r ++ [(edgeOf m).1]) :=
    hsort.sublist ((List.sublist_append_left [(edgeOf m).1] [(edgeOf m).2]).append_left r)
  have hsortq : List.Pairwise (· ≤ ·) (r ++ [(edgeOf m).2]) :=
    hsort.sublist ((List.sublist_cons_self (edgeOf m).1 [(edgeOf m).2]).append_left r)
  apply Finset.mem_filter.mpr
  exact ⟨mem_semiprimeEdges.mpr ⟨hp, hq, hpq, hbound⟩,
    hT _ hp ((Nat.le_mul_of_pos_right _ hq.pos).trans hbound) hsortp hfirstp,
    hT _ hq ((Nat.le_mul_of_pos_left _ hp.pos).trans hbound) hsortq hfirstq⟩

theorem rough_prod_of_primes_ge {s : List ℕ} {p : ℕ}
    (hprime : ∀ q ∈ s, q.Prime) (hge : ∀ q ∈ s, p ≤ q) : Rough p s.prod := by
  intro q hq hdiv
  obtain ⟨hqp, hqprime⟩ := mem_primesBelow.mp hq
  have hmem : q ∈ s := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hqprime)
    (fun a ha => Nat.prime_iff.mp (hprime a ha)) hdiv
  exact (not_le_of_gt hqp) (hge q hmem)

theorem composite_prod_of_two_factors {s : List ℕ}
    (hprime : ∀ q ∈ s, q.Prime) (hlen : 2 ≤ s.length) :
    0 < s.prod ∧ s.prod ≠ 1 ∧ ¬ s.prod.Prime := by
  have hperm : s.Perm s.prod.primeFactorsList := Nat.primeFactorsList_unique rfl hprime
  have hpos : 0 < s.prod := Nat.pos_of_ne_zero
    (List.prod_ne_zero (fun h => (hprime 0 h).ne_zero rfl))
  refine ⟨hpos, ?_, ?_⟩
  · intro hone
    have h := hperm.length_eq
    rw [hone, Nat.primeFactorsList_one] at h
    simp only [List.length_nil] at h
    omega
  · intro hp
    have h := hperm.length_eq
    rw [Nat.primeFactorsList_prime hp] at h
    simp only [List.length_singleton] at h
    omega

/-- The composite-remainder counting bound on actual integers. The map sends
a target to the product of its suffix after a fixed first-entry prefix.
Canonical ordering proves roughness; the two-factor assumption proves that
the suffix product is composite; fixed-prefix cancellation proves injectivity. -/
theorem composite_remainder_count_le (targets : Finset ℕ) (r : List ℕ) (p n : ℕ)
    (remainder : ℕ → List ℕ)
    (hpos : ∀ m ∈ targets, m ≠ 0) (hcutoff : ∀ m ∈ targets, m ≤ n)
    (hword : ∀ m ∈ targets, m.primeFactorsList = (r ++ [p]) ++ remainder m)
    (hlength : ∀ m ∈ targets, 2 ≤ (remainder m).length) :
    (targets.card : ℝ) ≤
      (compositeCount p ((n : ℝ) / ((r ++ [p]).prod : ℝ)) : ℝ) := by
  let a := r ++ [p]
  have hprod (m : ℕ) (hm : m ∈ targets) : m = a.prod * (remainder m).prod := by
    calc
      m = m.primeFactorsList.prod := (Nat.prod_primeFactorsList (hpos m hm)).symm
      _ = ((r ++ [p]) ++ remainder m).prod := congrArg List.prod (hword m hm)
      _ = a.prod * (remainder m).prod := List.prod_append
  have hmap : Set.MapsTo (fun m => (remainder m).prod) (targets : Set ℕ)
      (compositeRoughNumbers p (n / a.prod)) := by
    intro m hm
    have hprime : ∀ q ∈ remainder m, q.Prime := by
      intro q hq
      apply Nat.prime_of_mem_primeFactorsList
      rw [hword m hm]
      exact List.mem_append_right _ hq
    have hsort : List.Pairwise (· ≤ ·) (a ++ remainder m) := by
      rw [show a ++ remainder m = m.primeFactorsList from (hword m hm).symm]
      exact (Nat.primeFactorsList_sorted m).pairwise
    have hge : ∀ q ∈ remainder m, p ≤ q := by
      intro q hq
      exact (List.pairwise_append.mp hsort).2.2 p (by simp [a]) q hq
    obtain ⟨hrempos, hremone, hremprime⟩ := composite_prod_of_two_factors hprime (hlength m hm)
    have hap : 0 < a.prod := by
      have hne : a.prod ≠ 0 := by
        intro hzero
        have := hprod m hm
        rw [hzero, zero_mul] at this
        exact hpos m hm this
      exact Nat.pos_of_ne_zero hne
    have hbound : (remainder m).prod ≤ n / a.prod := by
      apply (Nat.le_div_iff_mul_le hap).2
      rw [Nat.mul_comm, ← hprod m hm]
      exact hcutoff m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hrempos, hbound⟩, rough_prod_of_primes_ge hprime hge⟩,
      hremone, hremprime⟩
  have hinj : Set.InjOn (fun m => (remainder m).prod) (targets : Set ℕ) := by
    intro m hm m' hm' heq
    calc
      m = a.prod * (remainder m).prod := hprod m hm
      _ = a.prod * (remainder m').prod := congrArg (fun x => a.prod * x) heq
      _ = m' := (hprod m' hm').symm
  have hcard := Finset.card_le_card_of_injOn (fun m => (remainder m).prod) hmap hinj
  unfold compositeCount
  rw [Nat.floor_div_eq_div]
  exact_mod_cast hcard

noncomputable def transfer (p q : ℕ) : ℝ := alpha q * Real.log p / orientationConstant

noncomputable def semiprimeLeft (e : ℕ × ℕ) : ℝ :=
  if e.1 = e.2 then 1 else 1 - transfer e.1 e.2

noncomputable def semiprimeRight (e : ℕ × ℕ) : ℝ :=
  if e.1 = e.2 then 0 else transfer e.1 e.2

theorem orientationConstant_pos : 0 < orientationConstant := by
  norm_num [orientationConstant]

theorem transfer_nonneg {p q : ℕ} (hp : p.Prime) : 0 ≤ transfer p q := by
  apply div_nonneg
  · exact mul_nonneg (alpha_nonneg q) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  · exact orientationConstant_pos.le

theorem transfer_le_one {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q)
    (hEuler : alpha q * Real.log q ≤ orientationConstant) : transfer p q ≤ 1 := by
  apply (div_le_iff₀ orientationConstant_pos).2
  simp only [one_mul]
  have hlog : Real.log (p : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)
  exact (mul_le_mul_of_nonneg_left hlog (alpha_nonneg q)).trans hEuler

/-- The manuscript's explicit fractional orientation is valid under the
stated Euler-product bound. This theorem does not assume feasibility. -/
noncomputable def semiprimeOrientation (n : ℕ)
    (hEuler : ∀ q ∈ primesUpTo n, alpha q * Real.log q ≤ orientationConstant) :
    FractionalOrientation (semiprimeEdges n) where
  left := semiprimeLeft
  right := semiprimeRight
  left_nonneg := by
    intro e he
    obtain ⟨hp, hq, hpq, hbound⟩ := mem_semiprimeEdges.mp he
    have hqn : e.2 ∈ primesUpTo n := mem_primesUpTo.mpr
      ⟨(Nat.le_mul_of_pos_left e.2 hp.pos).trans hbound, hq⟩
    unfold semiprimeLeft
    split_ifs
    · norm_num
    · exact sub_nonneg.mpr (transfer_le_one hp hpq (hEuler _ hqn))
  right_nonneg := by
    intro e he
    have hp := (mem_semiprimeEdges.mp he).1
    unfold semiprimeRight
    split_ifs
    · exact le_rfl
    · exact transfer_nonneg hp
  unit := by
    intro e _he
    unfold semiprimeLeft semiprimeRight
    split_ifs <;> ring

/-- The exact budget cancellation used after counting the two remainder cases. -/
theorem composite_add_capacity (p : ℕ) (y : ℝ) :
    (compositeCount p y : ℝ) + capacity p y = y * alpha p := by
  unfold capacity
  ring

theorem firstEntry_capacity_budget (N r p : ℕ) :
    (compositeCount p ((N : ℝ) / ((r : ℝ) * p)) : ℝ) +
      capacity p ((N : ℝ) / ((r : ℝ) * p)) =
        (N : ℝ) * (alpha p / ((r : ℝ) * p)) := by
  rw [composite_add_capacity]
  ring

/-- The proved arithmetic master inequality supplies a vertex capacity once
the graph load has been bounded by its explicit sum formula. -/
theorem load_le_capacity_of_master {edges : Finset (ℕ × ℕ)}
    (o : FractionalOrientation edges) {p : ℕ} (hp : p.Prime) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) (hload : o.load p ≤ explicitLoad p y)
    (hmaster : Master p y) : o.load p ≤ capacity p y :=
  hload.trans ((master_iff_load_le_capacity hp.one_le hpy).mp hmaster)

end Semiprimes

end Arratia.Orientation
