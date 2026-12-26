module

public import Arratia.StripesProof
public import Arratia.Medium
public import Arratia.ProductUniform
public import Arratia.Base

@[expose] public section

/-!
# A staircase of rough-count checks

Each step covers every threshold below the corresponding upper bound.
When m is larger the triangle p m ≤ 10^10 needs fewer prime rows.
The very last step of the triangle uses the analytic upper discrepancy.
-/

namespace Arratia
open Arithmetic Stripes

def Step (p m : ℕ) : Prop :=
  (p ≤ 2161 ∧ m ≤ 6291456) ∨ (p ≤ 1601 ∧ m ≤ 8388608) ∨
  (p ≤ 1201 ∧ m ≤ 16777216) ∨ (p ≤ 601 ∧ m ≤ 33554432)

structure Strips : Prop where
  first : Success 2160 2 1 6291457
  second : Success 1600 2 6291457 8388609
  third : Success 1200 2 8388609 16777217
  fourth : Success 600 2 16777217 33554433

theorem Strips.master (hs : Strips) {p m : ℕ} (hp : p.Prime) (hpm : p ≤ m)
    (hstep : Step p m) : Master p m := by
  by_cases ht : p*m ≤ 250000
  · exact masterThrough_250000 _ _ hp hpm ht
  by_cases hsml : p < 43
  · exact ThetaSmall.master_lt_forty_three hp hsml (by exact_mod_cast hpm)
  by_cases hlow : m ≤ p^2
  · exact Product.low_unconditional hp (by exact_mod_cast hpm) (by exact_mod_cast hlow)
  have h43 := Nat.le_of_not_gt hsml
  have htri := Nat.lt_of_not_ge ht
  have h2 := Nat.lt_of_not_ge hlow
  have hm := (Nat.pow_le_pow_left h43 2).trans h2.le
  unfold Step at hstep
  apply Affine.ofFit hp h43 (by omega) hpm (by omega) (by omega)
  by_cases h1 : m ≤ 6291456
  · exact hs.first p hp h43 hp.two_le (by omega) m (by omega) (by omega) h2 htri
  by_cases h2' : m ≤ 8388608
  · exact hs.second p hp h43 hp.two_le (by omega) m (by omega) (by omega) h2 htri
  by_cases h3 : m ≤ 16777216
  · exact hs.third p hp h43 hp.two_le (by omega) m (by omega) (by omega) h2 htri
  exact hs.fourth p hp h43 hp.two_le (by omega) m (by omega) (by omega) h2 htri

theorem Strips.triangle (hs : Strips) : MasterThrough 10000000000 := by
  intro p m hp hpm hbase
  by_cases hb : p*m ≤ 100000000
  · exact masterThrough_100000000 _ _ hp hpm hb
  by_cases hsml : p < 43
  · exact ThetaSmall.master_lt_forty_three hp hsml (by exact_mod_cast hpm)
  by_cases h2 : m ≤ p^2
  · exact Product.low_unconditional hp (by exact_mod_cast hpm) (by exact_mod_cast h2)
  by_cases h1 : m ≤ 6291456
  · apply hs.master hp hpm
    refine Or.inl ⟨?_,h1⟩
    by_contra! hu
    have hx : 2162 ≤ p := by omega
    have hm := (Nat.pow_le_pow_left hx 2).trans (Nat.le_of_not_ge h2)
    have := (Nat.mul_le_mul hx hm).trans hbase
    omega
  have hp1 := (Nat.mul_le_mul_left p (show 6291457 ≤ m by omega)).trans hbase
  by_cases h2' : m ≤ 8388608
  · exact hs.master hp hpm (.inr (.inl ⟨by omega,h2'⟩))
  have hp2 := (Nat.mul_le_mul_left p (show 8388609 ≤ m by omega)).trans hbase
  by_cases h3 : m ≤ 16777216
  · exact hs.master hp hpm (.inr (.inr (.inl ⟨by omega,h3⟩)))
  have hp3 := (Nat.mul_le_mul_left p (show 16777217 ≤ m by omega)).trans hbase
  by_cases h4 : m ≤ 33554432
  · exact hs.master hp hpm (.inr (.inr (.inr ⟨by omega,h4⟩)))
  have hp4 := (Nat.mul_le_mul_left p (show 33554433 ≤ m by omega)).trans hbase
  exact Affine.medium_master hp (by omega) (by omega) (by omega)

end Arratia
