module

public import Arratia.Local
public import Arratia.ThetaHigher
public import Arratia.ThetaFortyOne

@[expose] public section

/-! # The unconditional prime thresholds assembled into one theorem -/

namespace Arratia.ThetaSmall

open Arratia.Arithmetic

theorem master_lt_forty_one {p : ℕ} (hp : p.Prime) (hlt : p < 41)
    {y : ℝ} (hpy : (p : ℝ) ≤ y) : Master p y := by
  by_cases h : p < 11
  · exact Arratia.master_lt_eleven hp h hpy
  have hmem : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
    interval_cases p <;> norm_num at *
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact master_eleven hpy
  · exact master_thirteen hpy
  · exact master_seventeen hpy
  · exact master_nineteen hpy
  · exact master_twenty_three hpy
  · exact master_twenty_nine hpy
  · exact master_thirty_one hpy
  · exact master_thirty_seven hpy


theorem master_lt_forty_three {p : ℕ} (hp : p.Prime) (hlt : p < 43)
    {y : ℝ} (hpy : (p : ℝ) ≤ y) : Master p y := by
  by_cases h : p < 41
  · exact master_lt_forty_one hp h hpy
  have h41 : p = 41 := by interval_cases p <;> norm_num at *
  subst p
  exact master_forty_one hpy

end Arratia.ThetaSmall
