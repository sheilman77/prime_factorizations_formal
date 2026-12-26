module

public import Arratia.Final
public import Arratia.Interval

@[expose] public section

/-!
# A certificate interface for the two finite families

The result has no Master premise. All point enclosures, interval bounds
and coverage properties appear in the types below. The historical data
have not been converted into proofs of these properties.
-/

namespace Arratia
open Arithmetic Real Geometric

/-- A point check at positive integer scale D. -/
def PointPass (p m : ℕ) : Prop :=
  ∃ D aLo aHi L S H : ℤ, 0 < D ∧ (aLo:ℝ) ≤ (D:ℝ) * alpha p ∧
    (D:ℝ) * alpha p ≤ aHi ∧ (L:ℝ) ≤ (D:ℝ) * log p ∧
    (S:ℝ) ≤ (D:ℝ) * weightedPrimeSum p m ∧
    (D:ℝ) * thetaBelow p ≤ H ∧ 0 ≤ S ∧
    0 ≤ directedNumerator D m (roughCount p m) aLo aHi L S H

theorem PointPass.sound {p m : ℕ} (h : PointPass p m) (hp : p.Prime) : Master p m := by
  obtain ⟨_,_,_,_,_,_,hD,hl,hh,hL,hS,hH,h0,hcert⟩ := h
  exact integer_directed_certificate_sound hp hD hl hh hL hS hH h0 hcert

/-- An interval of integers with a block of prime thresholds. -/
structure Rectangle where
  pLo : ℕ
  pHi : ℕ
  left : ℕ
  right : ℕ
  aLo : ℝ
  aHi : ℝ
  L : ℝ
  r : ℝ
  b : ℝ
  E : ℝ

namespace Rectangle

def Covers (d : Rectangle) (p m : ℕ) : Prop :=
  d.pLo ≤ p ∧ p ≤ d.pHi ∧ d.left ≤ m ∧ m ≤ d.right

structure Valid (d : Rectangle) : Prop where
  loPrime : d.pLo.Prime
  hiPrime : d.pHi.Prime
  order : d.pHi ≤ d.left
  alphaLo : d.aLo ≤ alpha d.pHi
  alphaHi : alpha d.pLo ≤ d.aHi
  logNonneg : 0 ≤ d.L
  logLo : d.L ≤ log d.pLo
  weightNonneg : 0 ≤ d.b
  weightLo : d.b ≤ alpha (d.right+1)
  countLo : ∀ m : ℕ, d.left ≤ m → m ≤ d.right → d.r ≤ (primeCount m:ℝ)/m
  countNonneg : 0 ≤ d.r - (primeCount d.pHi:ℝ)/d.left
  excess : ∀ m : ℕ, d.left ≤ m → m ≤ d.right →
    (roughCount d.pLo m:ℝ)/m - d.aLo ≤ d.E
  test : d.E ≤ d.L/orientationConstant*d.b*(d.r - (primeCount d.pHi:ℝ)/d.left) -
    (1017:ℝ)/1000*d.aHi*d.pHi/(orientationConstant*d.left) + 1/d.right

theorem sound {d : Rectangle} {p m : ℕ} (hd : d.Valid) (hc : d.Covers p m)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ (1017:ℝ)/1000*x) : Master p m := by
  obtain ⟨h₀,h₁,hA,hB⟩ := hc
  have ht := (Selberg.thetaBelow_upper htheta p).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁ : (p:ℝ) ≤ d.pHi)
      (by norm_num : (0:ℝ) ≤ 1017/1000))
  exact Interval.block_sound hd.loPrime hd.hiPrime h₀ h₁ (hd.order.trans hA)
    (hd.hiPrime.pos.trans_le hd.order) hA hB hd.alphaLo hd.alphaHi hd.logNonneg hd.logLo
    hd.weightNonneg hd.weightLo (hd.countLo m hA hB) hd.countNonneg ht
    (hd.excess m hA hB) hd.test

end Rectangle

/-- A list may omit rectangles made obsolete by the unconditional proofs.
Point certificates are allowed as exceptions. -/
structure CertificateInputs (ds : List Rectangle) : Prop where
  base : ∀ p m : ℕ, Remaining p m → (p < 241 ∨ p^2 < m) → p*m ≤ cutoff → PointPass p m
  valid : ∀ d ∈ ds, d.Valid
  covers : ∀ p m : ℕ, Remaining p m → p < cutoff → p^2 < m → cutoff < p*m →
    PointPass p m ∨ ∃ d ∈ ds, d.Covers p m

theorem finite_of_certificates {ds : List Rectangle}
    (bounds : PrimeInputs) (certificates : CertificateInputs ds) : FiniteInputs where
  base p m hr hlo hb := (certificates.base p m hr hlo hb).sound hr.1
  blocks p m hr ht h2 hb := by
    rcases certificates.covers p m hr ht h2 hb with h | ⟨d,hd,hc⟩
    · exact h.sound hr.1
    · exact Rectangle.sound (certificates.valid d hd) hc bounds.thetaUpper

theorem arratiaConjecture_of_certificates {ds : List Rectangle}
    (bounds : PrimeInputs) (density : DensityInputs)
    (certificates : CertificateInputs ds) : ArratiaConjecture :=
  arratiaConjecture_of_explicit_inputs bounds (finite_of_certificates bounds certificates) density

theorem exponentCoupling_of_certificates {ds : List Rectangle}
    (bounds : PrimeInputs) (density : DensityInputs)
    (certificates : CertificateInputs ds) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  exponentCoupling_of_explicit_inputs bounds (finite_of_certificates bounds certificates) density n hn

end Arratia
