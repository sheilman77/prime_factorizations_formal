module

public import Arratia.BuchstabMeshConsequences
public import Arratia.BuchstabMeshIntervals
public import Arratia.Cheb1017Result

@[expose] public section

/-!
# Unconditional arithmetic estimates through the cutoff
-/
namespace Arratia.Buchstab
open Arithmetic Real Geometric

theorem alpha_endpoint :
    (561407:ℝ)/1000000 ≤ alpha 100000000 * log 100000000 ∧
    alpha 100000000 * log 100000000 ≤ (561508:ℝ)/1000000 :=
  Mesh.alpha_endpoint Mesh.intervals

theorem moment_endpoint :
    log 100000000 - (57923:ℝ)/100000 ≤ Product.moment 100000000 :=
  Mesh.moment_endpoint Mesh.intervals

theorem theta_endpoint :
    (99985:ℝ)/100000 * 100000000 ≤ theta 100000000 ∧
    theta 100000000 ≤ (100001:ℝ)/100000 * 100000000 :=
  Mesh.theta_endpoint Mesh.intervals

theorem finiteTheta : FiniteTheta := Mesh.finiteTheta Mesh.intervals

theorem theta_until {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 100000000) :
    theta x ≤ (1017:ℝ)/1000*x := by
  rcases lt_or_eq_of_le hu with hu | rfl
  · have hlt : ⌊x⌋₊ < cutoff := (Nat.floor_lt hx).mpr (by
      change x < ((100000000:ℕ):ℝ)
      exact_mod_cast hu)
    have he : theta x = theta (⌊x⌋₊:ℝ) := by simp [theta]
    rw [he]
    exact (finiteTheta _ hlt).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))
  · exact theta_endpoint.2.trans (by norm_num)

theorem theta_1017 {y : ℝ} (hy : 0 ≤ y) : theta y ≤ (1017:ℝ)/1000*y := by
  by_cases h : 4000000 ≤ y
  · exact Cheb.theta_1017 h
  exact theta_until hy (by linarith)

theorem alpha_mesh {q : ℕ} (hq : 98304 ≤ q) (hu : q ≤ 100000000) :
    (561:ℝ)/1000 ≤ alpha q * log q := Mesh.alpha_mesh Mesh.intervals hq hu

theorem alpha_low {q : ℕ} (hq : 241 ≤ q) (hu : q ≤ 100000000) :
    (11:ℝ)/20 ≤ alpha q * log q := Mesh.alpha_low Mesh.intervals hq hu

theorem productInputs (H : SharpTheta)
    (hl : ∀ q : ℕ, q.Prime → cutoff ≤ q → middleAlphaLower ≤ alpha q * log q)
    (hu : ∀ q : ℕ, q.Prime → cutoff ≤ q → alpha q * log q ≤ (141:ℝ)/250) :
    PrimeInputs := by
  apply primeInputs H finiteTheta
  refine ⟨?_,hl,hu⟩
  intro q hp hq
  by_cases hm : cutoff ≤ q
  · exact le_trans (by norm_num [middleAlphaLower]) (hl q hp hm)
  exact alpha_low hq (by unfold cutoff at hm; omega)

theorem arratia_sharp (H : SharpTheta)
    (hl : ∀ q : ℕ, q.Prime → cutoff ≤ q → middleAlphaLower ≤ alpha q * log q)
    (hu : ∀ q : ℕ, q.Prime → cutoff ≤ q → alpha q * log q ≤ (141:ℝ)/250)
    (finite : FiniteInputs) : ArratiaConjecture :=
  arratiaConjecture_of_explicit_inputs (productInputs H hl hu) finite (densityInputs H)

end Arratia.Buchstab
