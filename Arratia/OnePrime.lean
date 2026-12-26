module

public import Arratia.Lower4Result
public import Arratia.Upper4Result
public import Arratia.JointLaw

@[expose] public section

/-!
# Arratia's one-prime coupling theorem

The lower and upper ranges meet at 216000. The final statements quantify
over every positive integer n. There is no assumption on the size of n,
on the distribution of primes or on any table of numerical data.

For the measure statements, a sample ω gives the geometric source M = ω.1
and the uniform target N = ω.2. Write Z_p = v_p(M). All probabilities refer
to the same law and only the Z_p are required to be mutually independent.
-/

namespace Arratia

open Arithmetic Geometric JointLaw MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem lower_window_at_216000 : LowerWindow 216000 := by
  intro p m _ h59 ht hlo _ hu
  have h := Lower4.nat_bound h59 ht hlo hu
  exact ⟨h.1, fun hf _ => h.2 hf.threshold⟩

/-- The master inequality for every prime threshold and real cutoff. -/
theorem master_all : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y :=
  master_of_windows le_rfl lower_window_at_216000 Upper4.verified

/-- A quantitative consequence of the same inputs for the rough count,
including arbitrary real arguments at or above the square. -/
theorem rough_discrepancy {p : ℕ} (hp : p.Prime) (h59 : 59 ≤ p)
    {x : ℝ} (hx : (p:ℝ)^2 ≤ x) :
    (roughCount p x : ℝ) - x * alpha p ≤
      7 * (x * (Real.log p)^3 / (Real.log x)^4) := by
  have hseed : Buchstab.Decay.Initial := by
    apply initial_at_jumps
    intro q m hq h₁ h₂ hr he
    rcases lt_or_ge q 216000 with h|h
    · exact (Lower4.nat_bound h₁ h h₂ he).1
    have hb : 512^4 ≤ q^4 := Nat.pow_le_pow_left (by omega) 4
    exact (upper_window_bound le_rfl Upper4.verified hq h hr h₂
      (he.elim id (fun hh => hh.trans_le hb))).2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply Buchstab.Decay.propagate hseed p hp h59 x ((pow_pos hp0 2).trans_le hx)
  have hh := Real.log_le_log (pow_pos hp0 2) hx
  rw [Real.log_pow] at hh
  exact_mod_cast hh

/-- The original integer-source formulation, simultaneously covering
all primes through each cutoff. -/
theorem arratiaConjecture : Geometric.ArratiaConjecture :=
  arratiaConjecture_of_master master_all

/-- The coupling with the full, uncapped exponent vector. List indices
follow the increasing list of primes through n. -/
theorem exponentCoupling (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaConjecture n hn)

/-- A single witness with both the deficit and divisibility guarantees.
The multiplier is a deterministic function of the two integers. -/
theorem onePrimeWithMultiplier (n : ℕ) (hn : 0 < n) :
    ∃ μ : PMF (ℕ × ℕ),
      (∀ k : ℕ, μ.toMeasure {ω | ω.2 = k} =
        if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ∧
      iIndepFun (fun p : ↥(primesUpTo n) => fun ω : ℕ × ℕ => ω.1.factorization p.val)
        μ.toMeasure ∧
      (∀ p ∈ primesUpTo n, ∀ a : ℕ, μ.toMeasure {ω | a ≤ ω.1.factorization p} =
        ENNReal.ofReal ((p : ℝ)⁻¹ ^ a)) ∧
      ∀ᵐ ω ∂μ.toMeasure, 0 < ω.1 ∧ 1 ≤ ω.2 ∧ ω.2 ≤ n ∧
        (∏ p ∈ primesUpTo n, p ^ ω.1.factorization p) = ω.1 ∧
        (∑ p ∈ primesUpTo n, (ω.2.factorization p - ω.1.factorization p)) ≤ 1 ∧
        ω.2 ∣ ω.1 * multiplier n ω.1 ω.2 ∧
        ((ω.2 ∣ ω.1 ∧ multiplier n ω.1 ω.2 = 1) ∨
          (multiplier n ω.1 ω.2 ∈ primesUpTo n ∧
            ∀ p : ℕ, ω.1.factorization p < ω.2.factorization p ↔ p = multiplier n ω.1 ω.2)) := by
  obtain ⟨μ,hμ,hs⟩ := arratiaConjecture n hn
  exact ⟨μ, JointLaw.uniform hμ.2, independent hμ.1,
    fun _ hp => geometric_tail hμ.1 hp, simultaneous hμ hs⟩

/-- Arratia's one-prime coupling. Subtraction in ℕ is the positive part.
The law is uniform on {1, ..., n} in its second coordinate, and the
valuations of the first coordinate have independent geometric laws. -/
theorem onePrime (n : ℕ) (hn : 0 < n) :
    ∃ μ : PMF (ℕ × ℕ),
      (∀ k : ℕ, μ.toMeasure {ω | ω.2 = k} =
        if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ∧
      iIndepFun (fun p : ↥(primesUpTo n) => fun ω : ℕ × ℕ => ω.1.factorization p.val)
        μ.toMeasure ∧
      (∀ p ∈ primesUpTo n, ∀ a : ℕ, μ.toMeasure {ω | a ≤ ω.1.factorization p} =
        ENNReal.ofReal ((p : ℝ)⁻¹ ^ a)) ∧
      ∀ᵐ ω ∂μ.toMeasure,
        (∑ p ∈ primesUpTo n, (ω.2.factorization p - ω.1.factorization p)) ≤ 1 := by
  obtain ⟨μ,hN,hi,ht,h⟩ := onePrimeWithMultiplier n hn
  exact ⟨μ,hN,hi,ht,h.mono fun _ hω => hω.2.2.2.2.1⟩

/-- The conjecture expressed entirely with types and predicates from
Lean and Mathlib. The sampling space can always be taken to be ℕ × ℕ. -/
theorem arratia_one_prime (n : ℕ) (hn : 0 < n) :
    ∃ (μ : Measure (ℕ × ℕ)) (N : ℕ × ℕ → ℕ) (Z : ℕ → ℕ × ℕ → ℕ),
      IsProbabilityMeasure μ ∧ Measurable N ∧ (∀ p, Measurable (Z p)) ∧
      (∀ k : ℕ, μ {ω | N ω = k} = if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ∧
      iIndepFun (fun p : {p : ℕ // p.Prime ∧ p ≤ n} => Z p.val) μ ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ∀ a : ℕ, μ {ω | a ≤ Z p ω} = ((p : ℝ≥0∞) ^ a)⁻¹) ∧
      ∀ᵐ ω ∂μ, (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
        ((N ω).factorization p - Z p ω)) ≤ 1 := by
  obtain ⟨μ,hN,hi,ht,hd⟩ := onePrime n hn
  refine ⟨μ.toMeasure, Prod.snd, fun p ω => ω.1.factorization p, inferInstance,
    measurable_snd, fun _ => measurable_of_countable _, hN, ?_, ?_, hd⟩
  · let g : {p : ℕ // p.Prime ∧ p ≤ n} → ↥(primesUpTo n) :=
      fun p => ⟨p.val, mem_primesUpTo.mpr ⟨p.property.2, p.property.1⟩⟩
    have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun p : ↥(primesUpTo n) => p.val) h)
    exact hi.precomp hg
  · intro p hp hpn a
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    rw [ht p (mem_primesUpTo.mpr ⟨hpn,hp⟩) a, inv_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos hpos a), ENNReal.ofReal_pow hpos.le,
      ENNReal.ofReal_natCast]

end Arratia
