module

public import Arratia.GridLow
public import Arratia.GridFull

@[expose] public section

/-! # Unconditional estimates from the finite prime scan -/

namespace Arratia.Grid
open Arithmetic Real

theorem grid_estimates : Estimates 216000 := by
  have h₀ : Bound 2 D 0 := by
    simp [Bound,alpha,thetaBelow,show primesBelow 2 = ∅ by decide]
  intro q hq hu
  exact (complete h₀).2 q hq (by omega)

theorem thetaReal (y : ℝ) (hy : 0 ≤ y) (hm : y ≤ 216000) :
    theta y ≤ (1017:ℝ)/1000*y := by
  have h := Nat.floor_le hy
  have hf : ⌊y⌋₊ ≤ 216000 := by exact_mod_cast h.trans hm
  have he : theta y = thetaBelow (⌊y⌋₊+1) := by rfl
  rw [he]
  exact (thetaBound grid_estimates _ hf).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem product_checked {q : ℕ} (hp : q.Prime) (h : 43 ≤ q) (hu : q ≤ 216000) :
    (54:ℝ)/100 ≤ alpha q * log q :=
  (grid_estimates q hp.two_le hu hp).2 h

theorem low_base {p m : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hpm : p ≤ m)
    (htri : 250000 < p*m) (hbase : p*m ≤ 100000000)
    (h2 : m ≤ p^2) : Master p m := by
  apply low grid_estimates hp h43 hpm htri _ h2
  by_cases h : p ≤ 464
  · exact h2.trans ((Nat.pow_le_pow_left h 2).trans (by decide))
  by_contra! hl
  have hh := (Nat.mul_le_mul (by omega : 465 ≤ p) hl.le).trans hbase
  omega

end Arratia.Grid
