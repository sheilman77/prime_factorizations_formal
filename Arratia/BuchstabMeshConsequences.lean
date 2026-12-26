module

public import Arratia.BuchstabMeshProof
public import Arratia.BuchstabDensity
public import Arratia.ProductExtended
public import Arratia.ProductThetaSeed

@[expose] public section

/-!
# Extracting endpoint and interval estimates from a panel certificate

Each estimate is stated for the same endpoint as the prime-count lemma.
The product and moment use primes strictly below it, while theta uses
primes at most the endpoint. The endpoint is composite.
-/
namespace Arratia.Buchstab.Mesh
open Arithmetic Real

def Complete : Prop :=
  Span 98304 100000000 48828213561 48828222090 10921279834 97922000000000 100000000000000
    30477014471 30482452523 17841464102 99985153544286537 100000791930550508

theorem initial :
    State 98304 48828213561 48828222090 10921279834 97922000000000 100000000000000 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := (Product.extended_rows Product.initial_valid).1
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · have h := Product.initial_theta
    have he := Grid.theta_succ 98304
    rw [theta_skip (by norm_num : ¬ Nat.Prime 98304)] at he
    norm_num [Product.scale] at he ⊢
    linarith only [he,h]
  · have h := Grid.thetaReal (98303:ℕ) (by positivity) (by norm_num)
    rw [Grid.theta_succ] at h
    norm_num [Product.scale] at h ⊢
    linarith only [h]

theorem log_endpoint :
    (18420680:ℝ)/1000000 ≤ log 100000000 ∧
      log 100000000 ≤ (18420681:ℝ)/1000000 := by
  have h := LogBounds.log_enclosure (by norm_num : (1:ℝ) ≤ 5/4) 4
  norm_num [LogBounds.partialSum,LogBounds.transform,LogBounds.term,LogBounds.remainder,
    Finset.sum_range_succ] at h
  rw [show (100000000:ℝ) = (2^3*(5/4))^8 by norm_num,
    log_pow,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num
  constructor
  · linarith only [h.1,LogBounds.log_two_bounds.1]
  · linarith only [h.2,LogBounds.log_two_bounds.2]

theorem alpha_endpoint (h : Complete) :
    (561407:ℝ)/1000000 ≤ alpha 100000000 * log 100000000 ∧
    alpha 100000000 * log 100000000 ≤ (561508:ℝ)/1000000 := by
  have hlo := (h initial).1.productLo
  have hhi := (h initial).1.productHi
  norm_num [Grid.D] at hlo hhi
  constructor
  · have hh := mul_le_mul hlo log_endpoint.1 (by norm_num)
      (mul_nonneg (by norm_num) (alpha_nonneg _))
    linarith only [hh]
  · have hh := mul_le_mul hhi log_endpoint.2 (log_nonneg (by norm_num)) (by norm_num)
    linarith only [hh]

theorem moment_endpoint (h : Complete) :
    log 100000000 - (57923:ℝ)/100000 ≤ Product.moment 100000000 := by
  have hlo := (h initial).1.momentLo
  norm_num [Product.scale] at hlo
  linarith only [hlo,log_endpoint.2]

theorem theta_endpoint (h : Complete) :
    (99985:ℝ)/100000 * 100000000 ≤ theta 100000000 ∧
    theta 100000000 ≤ (100001:ℝ)/100000 * 100000000 := by
  have hlo := (h initial).1.thetaLo
  have hhi := (h initial).1.thetaHi
  have he := Grid.theta_succ 100000000
  rw [theta_skip (by norm_num : ¬ Nat.Prime 100000000)] at he
  norm_num [Product.scale] at he hlo hhi
  constructor <;> linarith only [he,hlo,hhi]

theorem finiteTheta (h : Complete) : FiniteTheta := by
  intro q hq
  change q < 100000000 at hq
  by_cases hq' : 98304 ≤ q
  · exact ((h initial).2 q hq' hq).2
  · exact Grid.thetaReal q (by positivity)
      (by exact_mod_cast (show q ≤ 216000 by omega))

theorem alpha_mesh (h : Complete) {q : ℕ} (hq : 98304 ≤ q) (hu : q ≤ 100000000) :
    (561:ℝ)/1000 ≤ alpha q * log q := by
  rcases lt_or_eq_of_le hu with hq' | rfl
  · exact ((h initial).2 q hq hq').1
  · norm_num
    linarith only [(alpha_endpoint h).1]

theorem alpha_low (h : Complete) {q : ℕ} (hq : 241 ≤ q) (hu : q ≤ 100000000) :
    (11:ℝ)/20 ≤ alpha q * log q := by
  by_cases hh : 98304 ≤ q
  · exact le_trans (by norm_num) (alpha_mesh h hh hu)
  · exact Product.lower_98303 hq (by omega)

end Arratia.Buchstab.Mesh
