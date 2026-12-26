module

public import Arratia.ProductSmoothTransfer
public import Arratia.BuchstabMeshResults

@[expose] public section

/-!
# Uniform product and middle-region bounds with no prime-estimate assumptions
-/

namespace Arratia.Product
open Arithmetic Real

theorem constant_theta : ConstantTheta := by
  intro n
  exact (Buchstab.theta_1017 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem initial_product : InitialProduct :=
  initial_product_of_bounds (le_trans (by norm_num) Buchstab.alpha_endpoint.1)
    (le_trans (sub_le_sub_left (by norm_num) _) Buchstab.moment_endpoint)

theorem uniform_lower {q : ℕ} (hq : 100000000 ≤ q) :
    (56034:ℝ)/100000 ≤ alpha q * log q :=
  smoothed_lower constant_theta initial_product hq

theorem uniform_055 {q : ℕ} (hq : 241 ≤ q) : (11:ℝ)/20 ≤ alpha q * log q := by
  rcases le_total q 100000000 with h|h
  · exact Buchstab.alpha_low hq h
  · exact le_trans (by norm_num) (uniform_lower h)

theorem middle_density {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    {u : ℝ} (hu2 : 2 ≤ u) (hu9 : u ≤ 9) (hlog : log m = u * log p)
    (hroughFirst : u ≤ 3 → log p * (roughCount p m : ℝ) / m ≤ 614/1000)
    (hroughSecond : 3 ≤ u → log p * (roughCount p m : ℝ) / m ≤ 5663/10000) :
    Master p m :=
  smooth_middle constant_theta initial_product hp hpT hm hu2 hu9 hlog hroughFirst hroughSecond

end Arratia.Product
