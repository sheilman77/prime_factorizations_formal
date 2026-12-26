module

public import Arratia.PrefixHall
public import Arratia.PrefixAtoms
public import Arratia.LastTwoWord

@[expose] public section

/-!
# Rational lift of the last-two prefix transport

We keep one joint law on (M,N) and obtain the law on (J,N) by projection.
Here J is the product of the longest ascending prime prefix of M with
product at most n. Both joint laws have rational mass at every atom.
-/
namespace Arratia.LastTwo
open Prefix Geometric Arithmetic Probability
open scoped ENNReal

/-- The strengthened conclusion records the allowed deletion, the two
prefix relations, and the corresponding divisibility relations. -/
def deletionEvent (n m k : ℕ) : Prop :=
  ∃ P : ℕ, removable k P ∧ (P = 1 ∨ P ∈ primesUpTo n) ∧
    (k/P).primeFactorsList <+: (finiteSource n m).primeFactorsList ∧
    (k/P).primeFactorsList <+: m.primeFactorsList ∧
    k ∣ finiteSource n m * P ∧ k ∣ m * P

noncomputable def project (n : ℕ) (μ : PMF (ℕ × ℕ)) : PMF (ℕ × ℕ) :=
  μ.map (fun mk => (finiteSource n mk.1, mk.2))

theorem lift (n : ℕ) (hn : 0 < n)
    (hHall : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      (A.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
        ((sourceLaw n).map (finiteSource n)).toOuterMeasure (neighborhood A)) :
    ∃ μ : PMF (ℕ × ℕ),
      IsCoupling μ (sourceLaw n) (uniformInitial n hn) ∧
      HasRationalMass μ ∧ Supported (deletionEvent n) μ ∧
      IsCoupling (project n μ) ((sourceLaw n).map (finiteSource n)) (uniformInitial n hn) ∧
      HasRationalMass (project n μ) ∧ Supported (fun j k => allowed k j) (project n μ) := by
  obtain ⟨μ,hμ,hs,hR,hJ⟩ := PrefixHall.coupling (sourceLaw n) n hn
    (sourceLaw_hasRationalMass n) (finiteSource_hasRationalMass n hn) allowed hHall
  have hj : IsCoupling μ (sourceLaw n) (uniformInitial n hn) := hμ
  refine ⟨μ,hj,hR,?_,?_,hJ,?_⟩
  · intro m k h
    obtain ⟨hm,hk,hkn⟩ := Deficit.coupling_support_bounds hj h
    exact prefix_and_divisibility hm hk hkn (hs m k h)
  · unfold project
    simpa only [PMF.map_id, id_eq] using map_isCoupling hj (finiteSource n) id
  · exact map_supported hs (finiteSource n) id (fun _ _ h => h)

end Arratia.LastTwo
