module

public import Arratia.Cylinder
public import Arratia.PrimeWords

@[expose] public section

/-!
# Exact probabilities of actual sorted-prime-word cylinders

This joins the independent-coordinate probability calculation to the literal
prefix event on the source integer.  The last-prime condition is explicit.
-/

namespace Arratia.WordCylinder

open Cylinder Geometric Arithmetic
open scoped ENNReal

/-- The factorization profile event is exactly the sorted-word prefix
event, for a sorted prime word ending in `p ≤ n`. -/
theorem prefix_iff_factorEntry (n p : ℕ) (r : List ℕ) (hpn : p ≤ n)
    (hsorted : List.Pairwise (· ≤ ·) (r++[p]))
    (hprime : ∀ q ∈ r++[p], q.Prime) (m : ℕ) :
    r++[p] <+: m.primeFactorsList ↔
      m ∈ factorEntryCylinder n p (fun q => (r++[p]).count q) := by
  have hp : p.Prime := hprime p (by simp)
  rw [PrimeWords.entry_prefix_iff_counts hsorted (Nat.primeFactorsList_sorted m).pairwise]
  simp only [Nat.primeFactorsList_count_eq]
  constructor
  · rintro ⟨hsmall, htop⟩ q hq
    by_cases hqp : q < p
    · simpa [entryCoordinate, hqp] using (hsmall q hqp).symm
    · by_cases heq : q = p
      · subst q
        simpa [entryCoordinate] using htop
      · simp [entryCoordinate, hqp, heq]
  · intro hevent
    constructor
    · intro q hqp
      by_cases hq : q.Prime
      · have hqn : q ∈ primeList n := mem_primeList.mpr ⟨hq, by omega⟩
        have h := hevent q hqn
        have heq : m.factorization q = (r++[p]).count q := by
          simpa [entryCoordinate, hqp] using h
        exact heq.symm
      · have hnot : q ∉ r++[p] := fun hmem => hq (hprime q hmem)
        rw [List.count_eq_zero.mpr hnot, Nat.factorization_eq_zero_of_not_prime _ hq]
    · have hpmem : p ∈ primeList n := mem_primeList.mpr ⟨hp, hpn⟩
      have h := hevent p hpmem
      simpa [entryCoordinate] using h

/-- Exact cylinder mass `α_p/(r*p)` for the actual independent source law. -/
theorem word_prefix_probability (n p : ℕ) (r : List ℕ) (hpn : p ≤ n)
    (hsorted : List.Pairwise (· ≤ ·) (r++[p]))
    (hprime : ∀ q ∈ r++[p], q.Prime) :
    (sourceLaw n).toOuterMeasure {m | r++[p] <+: m.primeFactorsList} =
      ENNReal.ofReal (alpha p / ((r++[p]).prod : ℝ)) := by
  have heq : {m | r++[p] <+: m.primeFactorsList} =
      factorEntryCylinder n p (fun q => (r++[p]).count q) := by
    ext m
    exact prefix_iff_factorEntry n p r hpn hsorted hprime m
  rw [heq]
  apply factorWordCylinder_probability n p hpn (r++[p])
  intro q hq
  refine ⟨hprime q hq, ?_⟩
  rcases List.mem_append.mp hq with hqr | hqp
  · exact (List.pairwise_append.mp hsorted).2.2 q hqr p (by simp)
  · exact (List.mem_singleton.mp hqp).le

/-- The same identity in real arithmetic, for the finite charging sum. -/
theorem word_prefix_probability_toReal (n p : ℕ) (r : List ℕ) (hpn : p ≤ n)
    (hsorted : List.Pairwise (· ≤ ·) (r++[p]))
    (hprime : ∀ q ∈ r++[p], q.Prime) :
    ((sourceLaw n).toOuterMeasure {m | r++[p] <+: m.primeFactorsList}).toReal =
      alpha p / ((r++[p]).prod : ℝ) := by
  rw [word_prefix_probability n p r hpn hsorted hprime, ENNReal.toReal_ofReal]
  exact div_nonneg (alpha_nonneg p) (Nat.cast_nonneg _)

end Arratia.WordCylinder
