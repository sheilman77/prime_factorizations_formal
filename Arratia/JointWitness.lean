module

public import Arratia.LastTwoCoupling

@[expose] public section

/-!
# One witness for the coupling and the last-two deletion

This companion to `Arratia.arratia_one_prime` can be checked with

    lake build Arratia.JointWitness

The statement uses only Lean and Mathlib. The sample ω is (M,N). The
deletion Q is a measurable function of this pair, and may differ from
the minimal factor needed for divisibility. The relation <+: is the
list prefix relation. Prime factors are listed with multiplicity.
-/

namespace Arratia
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem jointWitness (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : Measure (ℕ × ℕ)) (Q : ℕ × ℕ → ℕ),
      IsProbabilityMeasure μ ∧ Measurable Q ∧
      (∀ ω, ∃ r : ℚ, 0 ≤ r ∧ μ {ω} = ENNReal.ofReal (r : ℝ)) ∧
      (∀ k : ℕ, μ {ω | ω.2 = k} = if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ∧
      iIndepFun (fun p : {p : ℕ // p.Prime ∧ p ≤ n} =>
        fun ω : ℕ × ℕ => ω.1.factorization p.val) μ ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ∀ a : ℕ,
        μ {ω | a ≤ ω.1.factorization p} = ((p : ℝ≥0∞) ^ a)⁻¹) ∧
      ∀ᵐ ω ∂μ, 0 < ω.1 ∧ 1 ≤ ω.2 ∧ ω.2 ≤ n ∧
        (∏ p ∈ (Finset.range (n+1)).filter Nat.Prime, p ^ ω.1.factorization p) = ω.1 ∧
        (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
          (ω.2.factorization p - ω.1.factorization p)) ≤ 1 ∧
        ω.2 ∣ ω.1 * Q ω ∧
        (ω.2 / Q ω).primeFactorsList <+: ω.1.primeFactorsList ∧
        ((ω.2 = 1 ∧ Q ω = 1) ∨
          ((Q ω).Prime ∧ Q ω ∣ ω.2 ∧
            (ω.2 = Q ω ∨ ∃ (r : List ℕ) (p q : ℕ),
              ω.2.primeFactorsList = r ++ [p,q] ∧ (Q ω = p ∨ Q ω = q)))) := by
  classical
  obtain ⟨law,hLaw,hRat,hDel,_⟩ := lastTwoCoupling n hn
  have hc : Probability.Supported (fun m k => Hall.OnePrimeCompatible k m) law := by
    intro m k hk
    obtain ⟨P,_,hp,_,_,_,hd⟩ := hDel m k hk
    exact Hall.compatible_iff_prime_multiplier.mpr
      ⟨P,hp.imp_right (fun h => (Arithmetic.mem_primesUpTo.mp h).2),hd⟩
  have hchoice (ω : ℕ × ℕ) :
      ∃ q : ℕ, ω ∈ law.support → ω.2 ∣ ω.1 * q ∧
        (ω.2 / q).primeFactorsList <+: ω.1.primeFactorsList ∧ LastTwo.removable ω.2 q := by
    by_cases h : ω ∈ law.support
    · obtain ⟨q,hq,_,_,hp,_,hd⟩ := hDel ω.1 ω.2 h
      exact ⟨q,fun _ => ⟨hd,hp,hq⟩⟩
    exact ⟨1,fun hh => (h hh).elim⟩
  choose Q hQ using hchoice
  refine ⟨law.toMeasure,Q,inferInstance,measurable_of_countable _,?_,
    JointLaw.uniform hLaw.2,?_,?_,?_⟩
  · intro ω
    rw [PMF.toMeasure_apply_singleton law ω (measurableSet_singleton _)]
    exact hRat ω
  · let g : {p : ℕ // p.Prime ∧ p ≤ n} → ↥(Arithmetic.primesUpTo n) :=
      fun p => ⟨p.val, Arithmetic.mem_primesUpTo.mpr ⟨p.property.2,p.property.1⟩⟩
    have hg : Function.Injective g := fun _ _ h => Subtype.ext
      (congrArg (fun p : ↥(Arithmetic.primesUpTo n) => p.val) h)
    exact (JointLaw.independent hLaw.1).precomp hg
  · intro p hp hpn a
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    rw [JointLaw.geometric_tail hLaw.1 (Arithmetic.mem_primesUpTo.mpr ⟨hpn,hp⟩) a,
      inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hp0 a), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]
  · have hs : ∀ᵐ ω ∂law.toMeasure, ω ∈ law.support := by
      rw [ae_iff,PMF.toMeasure_apply_eq_toOuterMeasure,PMF.toOuterMeasure_apply_eq_zero_iff,
        Set.disjoint_left]
      exact fun _ h hbad => hbad h
    filter_upwards [JointLaw.simultaneous hLaw hc,hs] with ω hω hmem
    obtain ⟨hm,hk,hkn,hr,hd,_⟩ := hω
    exact ⟨hm,hk,hkn,hr,hd,hQ ω hmem⟩

end Arratia
