module

public import Arratia.Charging
public import Arratia.WordCylinder
public import Arratia.Load

@[expose] public section

/-!
# From feasible semiprime loads to the actual Arratia coupling

The first-entry cylinders are events of the actual independent geometric
source. Their disjointness and exact probabilities turn the concrete finite
charging inequality into the full core criterion. The only remaining input
is feasibility of the displayed finite semiprime orientations.
-/

namespace Arratia.ProbabilityCharging

open Arratia.Arithmetic Arratia.Prefix Arratia.Orientation Arratia.Charging
open Arratia.Geometric Arratia.WordCylinder
open scoped BigOperators ENNReal

/-- The actual finite predecessor/entry-prime index set used in charging. -/
noncomputable def firstEntryIndices (U : Set ℕ) (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 n).sigma (fun r => firstEntryPrimes U r.primeFactorsList n)

/-- An entry event on the unbounded integer source, defined by literal
canonical factor-word prefix membership. -/
def firstEntryCylinder (a : Σ _ : ℕ, ℕ) : Set ℕ :=
  {m | a.1.primeFactorsList ++ [a.2] <+: m.primeFactorsList}

@[simp] theorem mem_firstEntryIndices {U : Set ℕ} {n : ℕ} {a : Σ _ : ℕ, ℕ} :
    a ∈ firstEntryIndices U n ↔ a.1 ∈ Finset.Icc 1 n ∧
      a.2 ∈ firstEntryPrimes U a.1.primeFactorsList n := by
  classical
  exact Finset.mem_sigma

/-- Two distinct selected first entries cannot occur on one source word. -/
theorem firstEntryCylinder_pairwiseDisjoint {U : Set ℕ} (hU : Hall.DivUpset U)
    (n : ℕ) : Set.PairwiseDisjoint (↑(firstEntryIndices U n) : Set (Σ _ : ℕ, ℕ))
      firstEntryCylinder := by
  classical
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro m ham hbm
  obtain ⟨har, hap⟩ := mem_firstEntryIndices.mp ha
  obtain ⟨hbr, hbp⟩ := mem_firstEntryIndices.mp hb
  have hafirst := (mem_firstEntryPrimes U _ n _).mp hap
  have hbfirst := (mem_firstEntryPrimes U _ n _).mp hbp
  have hroot := firstEntry_unique (productSet_upward hU) hafirst.2.2.2 hbfirst.2.2.2
    ham hbm
  have hparts := List.append_inj' hroot (by simp)
  have hr : a.1 = b.1 := primeFactorsList_injective_positive
    (Nat.ne_of_gt (Finset.mem_Icc.mp har).1)
    (Nat.ne_of_gt (Finset.mem_Icc.mp hbr).1) hparts.1
  have hp : a.2 = b.2 := by simpa using hparts.2
  apply hab
  cases a with
  | mk r p =>
    cases b with
    | mk s q =>
      dsimp at hr hp
      subst s
      subst q
      rfl

/-- Every selected first-entry cylinder is contained in its integer upset. -/
theorem firstEntryCylinder_subset {U : Set ℕ} (hU : Hall.DivUpset U) {n : ℕ}
    {a : Σ _ : ℕ, ℕ} (ha : a ∈ firstEntryIndices U n) :
    firstEntryCylinder a ⊆ U := by
  intro m hm
  have hfirst := ((mem_firstEntryPrimes U _ n _).mp
    (mem_firstEntryIndices.mp ha).2).2.2.2
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hlen := hm.length_le
    simp at hlen
  apply hU ?_ hfirst.2
  simpa only [Nat.prod_primeFactorsList hm0] using prod_dvd_of_prefix hm

/-- The exact real mass of each actual first-entry event. -/
theorem firstEntryCylinder_probability {U : Set ℕ} {n : ℕ}
    {a : Σ _ : ℕ, ℕ} (ha : a ∈ firstEntryIndices U n) :
    ((sourceLaw n).toOuterMeasure (firstEntryCylinder a)).toReal =
      alpha a.2 / ((a.1 : ℝ) * a.2) := by
  obtain ⟨har, hap⟩ := mem_firstEntryIndices.mp ha
  obtain ⟨hp, hpbound, hsorted, _⟩ := (mem_firstEntryPrimes U _ n _).mp hap
  have hr0 : a.1 ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp har).1
  have hpn : a.2 ≤ n := hpbound.trans (Nat.div_le_self _ _)
  have hprime : ∀ q ∈ a.1.primeFactorsList ++ [a.2], q.Prime := by
    intro q hq
    rcases List.mem_append.mp hq with hqr | hqp
    · exact Nat.prime_of_mem_primeFactorsList hqr
    · simpa using (List.mem_singleton.mp hqp) ▸ hp
  have h := word_prefix_probability_toReal n a.2 a.1.primeFactorsList hpn hsorted hprime
  simpa [firstEntryCylinder, Nat.prod_primeFactorsList hr0, Nat.cast_mul] using h

/-- Finite additivity and first-entry uniqueness bound the complete charging
mass by the probability of the actual unbounded source event. -/
theorem firstEntry_mass_le_source_probability {U : Set ℕ} (hU : Hall.DivUpset U)
    (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, ∑ p ∈ firstEntryPrimes U r.primeFactorsList n,
      alpha p / ((r : ℝ) * p)) ≤ ((sourceLaw n).toOuterMeasure U).toReal := by
  classical
  calc
    (∑ r ∈ Finset.Icc 1 n, ∑ p ∈ firstEntryPrimes U r.primeFactorsList n,
        alpha p / ((r : ℝ) * p)) =
        ∑ a ∈ firstEntryIndices U n,
          ((sourceLaw n).toOuterMeasure (firstEntryCylinder a)).toReal := by
      rw [firstEntryIndices, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro p hp
      exact (firstEntryCylinder_probability (a := ⟨r, p⟩)
        (mem_firstEntryIndices.mpr ⟨hr, hp⟩)).symm
    _ ≤ ((sourceLaw n).toOuterMeasure U).toReal :=
      Cylinder.finite_disjoint_event_sum_toReal_le (sourceLaw n)
        (firstEntryIndices U n) firstEntryCylinder U
        (firstEntryCylinder_pairwiseDisjoint hU n)
        (fun _ ha => firstEntryCylinder_subset hU ha)

/-- Convert a real cardinality/probability bound to the exact extended-real
normalization used in the full core criterion. -/
theorem normalized_count_le_probability (ρ : PMF ℕ) (U : Set ℕ)
    (c n : ℕ) (hn : 0 < n)
    (hcount : (c : ℝ) ≤ (n : ℝ) * (ρ.toOuterMeasure U).toReal) :
    (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ ρ.toOuterMeasure U := by
  have hfinite : ρ.toOuterMeasure U ≠ ∞ := by
    simpa only [PMF.toOuterMeasure_apply] using ρ.tsum_coe_indicator_ne_top U
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top c) (ENNReal.inv_ne_top.mpr hn0))
    hfinite).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  simpa only [mul_comm] using hcount

/-- The actual finite semiprime load inequalities imply every original
full-source core bound. Upsets containing `1` are handled directly. -/
theorem fullCoreBound_of_feasible_orientations (n : ℕ) (hn : 0 < n)
    (o : ∀ r : ℕ, FractionalOrientation (semiprimeEdges (n / r)))
    (hfeasible : ∀ r ∈ Finset.Icc 1 n, ∀ p ∈ primesUpTo (n / r),
      (o r).load p ≤ capacity p ((n : ℝ) / ((r : ℝ) * p))) :
    FullCoreBound n := by
  classical
  intro U hU
  apply normalized_count_le_probability (sourceLaw n) U _ n hn
  by_cases hroot : 1 ∈ U
  · have hprob : (sourceLaw n).toOuterMeasure U = 1 :=
      ((sourceLaw n).toOuterMeasure_apply_eq_one_iff U).mpr
        (fun m _ => hU (one_dvd m) hroot)
    have hcount : Hall.targetCount n (Hall.core U) ≤ n := by
      unfold Hall.targetCount
      calc
        ((Finset.Icc 1 n).filter (fun m => m ∈ Hall.core U)).card ≤
            (Finset.Icc 1 n).card := Finset.card_filter_le _ _
        _ = n := by simp
    rw [hprob, ENNReal.toReal_one, mul_one]
    exact_mod_cast hcount
  · exact (core_count_le_firstEntry_mass hroot n o hfeasible).trans
      (mul_le_mul_of_nonneg_left (firstEntry_mass_le_source_probability hU n)
        (Nat.cast_nonneg n))

/-- Feasible actual semiprime orientations produce an actual coupling of
the independent geometric source and the uniform cutoff integer. -/
theorem arratiaAt_of_feasible_orientations (n : ℕ) (hn : 0 < n)
    (o : ∀ r : ℕ, FractionalOrientation (semiprimeEdges (n / r)))
    (hfeasible : ∀ r ∈ Finset.Icc 1 n, ∀ p ∈ primesUpTo (n / r),
      (o r).load p ≤ capacity p ((n : ℝ) / ((r : ℝ) * p))) :
    ArratiaAt n hn :=
  arratiaAt_of_full_core_bound n hn
    (fullCoreBound_of_feasible_orientations n hn o hfeasible)

/-- Complete reduction of Arratia's conjecture to the explicitly stated
analytic master estimates and the linear Chebyshev-theta bound. All graph,
charging, cylinder-probability, rationality, transport and lifting steps
are proved internally. -/
theorem arratiaConjecture_of_master_and_theta
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y) :
    ArratiaConjecture := by
  intro n hn
  apply arratiaAt_of_feasible_orientations n hn (fun r => Load.automaticOrientation (n / r))
  intro r _hr p hp
  exact Load.quotient_load_le_capacity hmaster htheta n r (mem_primesUpTo.mp hp).2

end Arratia.ProbabilityCharging
