module

public import Arratia.Frontier
public import Arratia.BuchstabDensity

@[expose] public section

/-!
# Two sufficient inputs for the full coupling

The finite family and the one middle density are separated here.
There are no unverified constants in the route from the two hypotheses
to the coupling. Two sharp theta estimates would supply the density.
-/

namespace Arratia
open Arithmetic Real Geometric

/-- A finite arithmetic family. Each index is below the explicit bounds
in finite_frontier. -/
def FiniteRemainder : Prop :=
  ∀ p m : ℕ, Frontier p m → p < cutoff → Master p m

theorem finite_frontier :
    {a : ℕ × ℕ | Frontier a.1 a.2 ∧ a.1 < cutoff}.Finite := by
  apply ((Set.finite_Iio cutoff).prod (Set.finite_Iio (cutoff^11))).subset
  rintro ⟨p,m⟩ ⟨hf,hp⟩
  exact ⟨hp,hf.power11.trans_le (Nat.pow_le_pow_left (le_of_lt hp) 11)⟩

/-- Only required between the cube and the ninth power. -/
def MiddleRemainder : Prop :=
  ∀ p m : ℕ, Frontier p m → cutoff ≤ p →
    log p * (roughCount p m:ℝ) / m ≤ (5663:ℝ)/10000

theorem middle_of_sharp_theta (ht : Buchstab.SharpTheta) : MiddleRemainder := by
  intro p m hf hT
  have hp := hf.prior.1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hp.pos.trans_le hf.prior.2.2.1
  have h3 : 3 ≤ log m / log p := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 3).mp
      (by exact_mod_cast (hf.cube ((by decide : 216000 ≤ cutoff).trans hT)).le)
  have h9 : log m / log p ≤ 9 := by
    have ht9 := mt (power_le_iff_le_log_ratio hp hm0 9).mpr
      (by exact_mod_cast not_le.mpr (hf.power9 hT) : ¬(p:ℝ)^9 ≤ m)
    simpa only [Nat.cast_ofNat] using (le_of_not_ge ht9)
  exact (Buchstab.densityInputs ht).second p m hf.prior hT hf.square.le h3 h9

theorem master_of_remainders (hfin : FiniteRemainder) (hm : MiddleRemainder) :
    ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y := by
  apply master_iff_frontier.mpr
  intro p m hf
  rcases lt_or_ge p cutoff with hT|hT
  · exact hfin p m hf hT
  have hp := hf.prior.1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hp.pos.trans_le hf.prior.2.2.1
  have hu2 : 2 ≤ log m / log p := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 2).mp
      (by exact_mod_cast hf.square.le)
  have hu9 : log m / log p ≤ 9 := by
    have ht9 := mt (power_le_iff_le_log_ratio hp hm0 9).mpr
      (by exact_mod_cast not_le.mpr (hf.power9 hT) : ¬(p:ℝ)^9 ≤ m)
    simpa only [Nat.cast_ofNat] using (le_of_not_ge ht9)
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  exact Product.middle_second_only hp hT hf.square.le hu2 hu9 (div_mul_cancel₀ _ hl.ne').symm
    (fun _ => hm p m hf hT)

theorem arratiaConjecture_of_remainders (hfin : FiniteRemainder) (hm : MiddleRemainder) :
    ArratiaConjecture :=
  arratiaConjecture_of_master (master_of_remainders hfin hm)

/-- A finite list of rectangles, with optional single-point exceptions. -/
structure Cover (ds : List Rectangle) : Prop where
  valid : ∀ d ∈ ds, d.Valid
  covers : ∀ p m : ℕ, Frontier p m → p < cutoff →
    PointPass p m ∨ ∃ d ∈ ds, d.Covers p m

theorem Cover.sound {ds : List Rectangle} (h : Cover ds) : FiniteRemainder := by
  intro p m hf hT
  rcases h.covers p m hf hT with hpt|⟨d,hd,hc⟩
  · exact hpt.sound hf.prior.1
  exact Rectangle.sound (h.valid d hd) hc (fun _ => Buchstab.theta_1017)

theorem arratiaConjecture_of_cover_and_theta {ds : List Rectangle}
    (hc : Cover ds) (ht : Buchstab.SharpTheta) : ArratiaConjecture :=
  arratiaConjecture_of_remainders hc.sound (middle_of_sharp_theta ht)

theorem exponentCoupling_of_cover_and_theta {ds : List Rectangle}
    (hc : Cover ds) (ht : Buchstab.SharpTheta) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp
    (arratiaConjecture_of_cover_and_theta hc ht n hn)

end Arratia
