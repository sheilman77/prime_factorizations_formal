module

public import Arratia.Bonferroni

@[expose] public section

/-!
# Checked affine bounds on the rough-count excess

Only the endpoint threshold is computed. The invariant states that all
earlier thresholds down to the chosen pre-sieve obey the same line.
-/

namespace Arratia.Bonferroni
open Arithmetic SmallTail Scan

def Below (p a b : ℕ) :=
  ∀ y : ℝ, 0 ≤ y → error p y ≤ (a:ℝ)/1000000*y + b

def check (r d k a b : ℕ) (four : Bool) : Bool :=
  let u := rows r d k
  let z := if four then u.four else u.two
  decide (1000000*z.1 ≤ a*u.b ∧ z.2 ≤ b)

theorem checked_with {p r d a b : ℕ} (k : ℕ) (four : Bool)
    (hr : 7 ≤ r) (h₁ : r ≤ p) (h₂ : p ≤ r+k)
    (hseed : ∀ y : ℝ, 0 ≤ y → |error r y| ≤ d)
    (h : check r d k a b four = true) : Below p a b := by
  let u := rows r d k
  let z := if four then u.four else u.two
  have hv : Valid r (r+k) u := rows_valid (by omega) hseed k
  have he : Envelope r (r+k) u.b 1 z := by
    unfold z
    split
    · exact hv.h4
    exact hv.h2
  have ht : 1000000*z.1 ≤ a*u.b ∧ z.2 ≤ b := of_decide_eq_true h
  have hs : (1000000:ℝ)*z.1 ≤ (a:ℝ)*u.b := by exact_mod_cast ht.1
  have hu : (0:ℝ) < u.b := by rw [hv.hb]; exact_mod_cast prim_pos _
  intro y hy
  apply (mul_le_mul_iff_right₀ hu).mp
  linarith only [he p h₁ h₂ y hy,mul_le_mul_of_nonneg_right hs hy,
    mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2 : (z.2:ℝ) ≤ b) hu.le]

theorem checked {p r d a b : ℕ} (k : ℕ) (four : Bool)
    (hr : 7 ≤ r) (h₁ : r ≤ p) (h₂ : p ≤ r+k)
    (hd : 7 * 2^(primesBelow r).card ≤ 60*d)
    (h : check r d k a b four = true) : Below p a b := by
  have hseed : ∀ y : ℝ, 0 ≤ y → |error r y| ≤ d := by
    intro y hy
    have hi : (7:ℝ)*2^(primesBelow r).card ≤ 60*d := by exact_mod_cast hd
    linarith only [ThetaSmall.refined_discrepancy hr hy,hi]
  exact checked_with k four hr h₁ h₂ hseed h

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem small {p : ℕ} (hp : 43 ≤ p) (hu : p ≤ 131) :
    Below p 1500 8400 := by
  apply checked (r:=23) (d:=30) 108 false (by decide) (by omega) hu
    (by decide +kernel)
  decide +kernel

theorem medium {p : ℕ} (hp : 43 ≤ p) (hu : p ≤ 241) :
    Below p 3300 30000 := by
  apply checked (r:=23) (d:=30) 218 false (by decide) (by omega) hu
    (by decide +kernel)
  decide +kernel

theorem large {p : ℕ} (hp : 43 ≤ p) (hu : p ≤ 311) :
    Below p 4100 47000 := by
  apply checked (r:=23) (d:=30) 288 false (by decide) (by omega) hu
    (by decide +kernel)
  decide +kernel

theorem fourth {p : ℕ} (hp : 43 ≤ p) (hu : p ≤ 311) :
    Below p 1100 530000 := by
  apply checked (r:=7) (d:=1) 304 true (by decide) (by omega) hu
    (by decide +kernel)
  decide +kernel

theorem fourth19 {p : ℕ} (hp : 43 ≤ p) (hu : p ≤ 311) :
    Below p 90 6000000 := by
  apply checked (r:=19) (d:=15) 292 true (by decide) (by omega) hu
    (by decide +kernel)
  decide +kernel

end Arratia.Bonferroni
