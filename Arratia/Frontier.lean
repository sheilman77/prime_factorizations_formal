module

public import Arratia.TenBillion
public import Arratia.ShortTail
public import Arratia.ProductCube
public import Arratia.FullTail
public import Arratia.WheelFull

@[expose] public section

/-!
# Current unconditional reduction of the master family

The remaining indices are rough integers strictly above the square.
Only a finite family has thresholds below 10^8. At larger primes the
cube has been passed and the ninth power has not been reached.
-/

namespace Arratia
open Arithmetic Real Geometric

theorem master_through_601 {p : ℕ} (hp : p.Prime) (hu : p ≤ 601)
    {y : ℝ} (hpy : (p:ℝ) ≤ y) : Master p y := by
  by_cases h43 : p < 43
  · exact ThetaSmall.master_lt_forty_three hp h43 hpy
  have hy := (Nat.cast_nonneg _).trans hpy
  have hm := (Nat.le_floor_iff hy).mpr hpy
  apply master_of_natFloor hy
  by_cases h : ⌊y⌋₊ ≤ 33554432
  · exact strips.master hp hm (.inr (.inr (.inr ⟨hu,h⟩)))
  exact Affine.full_tail Wheel.full hp (by omega) hu (by omega)

theorem master_eleventh_power {p : ℕ} (hp : p.Prime) {y : ℝ} (h : (p:ℝ)^11 ≤ y) :
    Master p y := by
  rcases le_total p 601 with hq | hq
  · exact master_through_601 hp hq
      ((le_self_pow₀ (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p) (by decide : 11 ≠ 0)).trans h)
  exact ShortTail.eleventh hp hq h

theorem master_before_cube {p : ℕ} (hp : p.Prime) (hT : 216000 ≤ p)
    {y : ℝ} (hpy : (p:ℝ) ≤ y) (h : y ≤ (p:ℝ)^3) : Master p y :=
  Product.cube hp hT hpy h

structure Frontier (p m : ℕ) : Prop where
  prior : Remaining p m
  threshold : 601 < p
  triangle : 10000000000 < p*m
  square : p^2 < m
  outside : ¬Step p m
  power11 : m < p^11
  power10 : 98304 ≤ p → m < p^10
  cube : 216000 ≤ p → p^3 < m
  power9 : cutoff ≤ p → m < p^9

theorem master_iff_frontier :
    (∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y) ↔
      ∀ p m : ℕ, Frontier p m → Master p m := by
  constructor
  · exact fun h p m hf => master_iff_remaining.mp h p m hf.prior
  intro h
  apply master_iff_remaining.mpr
  intro p m hr
  have hp := hr.1
  have hpm := hr.2.2.1
  have hpy : (p:ℝ) ≤ m := by exact_mod_cast hpm
  by_cases hs : p ≤ 601
  · exact master_through_601 hp hs hpy
  by_cases hb : p*m ≤ 10000000000
  · exact masterThrough_10000000000 p m hp hpm hb
  by_cases hl : m ≤ p^2
  · exact Product.low_unconditional hp hpy (by exact_mod_cast hl)
  by_cases ht : Step p m
  · exact strips.master hp hpm ht
  by_cases h11 : p^11 ≤ m
  · exact master_eleventh_power hp (by exact_mod_cast h11)
  by_cases h10 : 98304 ≤ p ∧ p^10 ≤ m
  · exact ShortTail.tenth hp h10.1 (by exact_mod_cast h10.2)
  by_cases h3 : 216000 ≤ p ∧ m ≤ p^3
  · exact master_before_cube hp h3.1 hpy (by exact_mod_cast h3.2)
  by_cases h9 : cutoff ≤ p ∧ p^9 ≤ m
  · exact Product.ninth_power hp h9.1 (by exact_mod_cast h9.2)
  exact h p m ⟨hr,by omega,by omega,by omega,ht,by omega,fun _ => by omega,
    fun _ => by omega,fun _ => by omega⟩

theorem arratiaConjecture_of_frontier (h : ∀ p m : ℕ, Frontier p m → Master p m) :
    ArratiaConjecture :=
  arratiaConjecture_of_master (master_iff_frontier.mpr h)

end Arratia
