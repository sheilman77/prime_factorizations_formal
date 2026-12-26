module

public import Arratia.Probability

@[expose] public section

/-!
# A probability-level finite core reduction

The theorem here joins the integer weighted Hall theorem to the actual
probability coupling and the unbounded source-restoration construction.
The two remaining inputs are stated explicitly: identification of the capped
source probabilities with the chosen integer weights, and the core inequalities.
-/

namespace Arratia.FiniteReduction

open Probability Hall
open scoped BigOperators

/-- Exact finite reduction for an arbitrary discrete source distribution.

The target law is genuinely uniform on the integers `1,…,n`.  The source
law in the conclusion is the full input `ρ`, not its cap.  A caller must prove
the cap-mass identity and every core inequality; this theorem does not assume
or introduce any additional analytic facts.
-/
theorem onePrime_coupling_of_capped_cores
    (ρ : PMF ℕ) (n c : ℕ) (hn : 0 < n) (hc : 0 < c)
    (w : CapState n → ℕ) (hw : (∑ s, w s) = n * c)
    (hmass : ρ.map (capSource n) = weightedPMF w (n*c) (Nat.mul_pos hn hc) hw)
    (hcore : ∀ U : Set ℕ, DivUpset U →
      c * targetCount n (core U) ≤ weightedMass w (fun s => s.1) U) :
    ∃ joint : PMF (ℕ × ℕ),
      IsCoupling joint ρ ((uniformFin n hn).map targetValue) ∧
      Supported (fun m k => OnePrimeCompatible k m) joint := by
  classical
  obtain ⟨flow, hrow, hcol, hs⟩ :=
    (capped_integer_coupling_iff_cores n c w hw).mpr hcore
  let joint := flowPMF flow w (n*c) (Nat.mul_pos hn hc) hrow hw
  have hfirst : joint.map Prod.fst = ρ.map (capSource n) := by
    rw [hmass]
    exact flowPMF_first flow w (n*c) (Nat.mul_pos hn hc) hrow hw
  have hsecond : joint.map Prod.snd = uniformFin n hn := by
    rw [show joint = flowPMF flow w (n*c) (Nat.mul_pos hn hc) hrow hw from rfl,
      flowPMF_second flow w (fun _ : Fin n => c) (n*c)
        (Nat.mul_pos hn hc) hrow hcol hw (by simp),
      weightedPMF_constant n c hn hc]
  have hsupport : Supported
      (fun s i => OnePrimeCompatible (targetValue i) s.1) joint := by
    intro s i hsi
    have hpos : flow s i ≠ 0 := (weightedPMF_support _ _ _ _ (s,i)).mp hsi
    by_contra h
    exact hpos (hs s i h)
  obtain ⟨lifted, hl, hs'⟩ := coupling_of_capped_coupling ρ (capSource n)
    ⟨hfirst, hsecond⟩ hsupport
  refine ⟨lifted.map (fun mi => (mi.1, targetValue mi.2)), ?_, ?_⟩
  · simpa only [PMF.map_id, id_eq] using map_isCoupling hl id targetValue
  · exact map_supported hs' id targetValue (fun m i h =>
      (compatible_capSource_iff i m).mp h)

/-- The same result in the explicit prime-multiplier form of the conjecture. -/
theorem prime_multiplier_coupling_of_capped_cores
    (ρ : PMF ℕ) (n c : ℕ) (hn : 0 < n) (hc : 0 < c)
    (w : CapState n → ℕ) (hw : (∑ s, w s) = n * c)
    (hmass : ρ.map (capSource n) = weightedPMF w (n*c) (Nat.mul_pos hn hc) hw)
    (hcore : ∀ U : Set ℕ, DivUpset U →
      c * targetCount n (core U) ≤ weightedMass w (fun s => s.1) U) :
    ∃ joint : PMF (ℕ × ℕ),
      IsCoupling joint ρ ((uniformFin n hn).map targetValue) ∧
      Supported (fun m k => ∃ P : ℕ, (P = 1 ∨ P.Prime) ∧ k ∣ m * P) joint := by
  obtain ⟨joint, hj, hs⟩ := onePrime_coupling_of_capped_cores ρ n c hn hc w hw hmass hcore
  exact ⟨joint, hj, fun m k h => compatible_iff_prime_multiplier.mp (hs m k h)⟩

end Arratia.FiniteReduction
