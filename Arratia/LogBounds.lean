module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Rigorous finite-series logarithm bounds

These lemmas provide a real-analysis justification for rational logarithm
enclosures.  Evaluating a finite rational series is a separate arithmetic
certificate step; the enclosure theorem itself is checked by Lean.
-/

namespace Arratia.LogBounds

noncomputable section

open scoped BigOperators

/-- The transformed argument of the positive odd-power logarithm series. -/
def transform (t : ℝ) : ℝ := (t - 1) / (t + 1)

def term (z : ℝ) (k : ℕ) : ℝ := 2 * (1 / (2 * k + 1)) * z ^ (2 * k + 1)

def partialSum (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, term (transform t) k

theorem transform_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ transform t := by
  unfold transform
  exact div_nonneg (sub_nonneg.mpr ht) (by linarith)

theorem transform_lt_one {t : ℝ} (ht : 1 ≤ t) : transform t < 1 := by
  unfold transform
  rw [div_lt_one (by linarith)]
  linarith

theorem log_hasSum {t : ℝ} (ht : 1 ≤ t) :
    HasSum (term (transform t)) (Real.log t) := by
  have h := Real.hasSum_log_one_add (show 0 ≤ t - 1 by linarith)
  rw [show t - 1 + 2 = t + 1 by ring, show 1 + (t - 1) = t by ring] at h
  exact h

/-- Every finite initial segment is a rigorous lower logarithm bound. -/
theorem partialSum_le_log {t : ℝ} (ht : 1 ≤ t) (N : ℕ) :
    partialSum t N ≤ Real.log t := by
  apply sum_le_hasSum (Finset.range N) _ (log_hasSum ht)
  intro k hk
  unfold term
  exact mul_nonneg (by positivity) (pow_nonneg (transform_nonneg ht) _)

/-- The tail of the odd-power series is bounded termwise by a geometric
series whose denominator is frozen at the first omitted term. -/
theorem term_tail_bound {z : ℝ} (hz : 0 ≤ z) (N k : ℕ) :
    term z (k+N) ≤ (2 * z ^ (2*N+1) / (2*N+1)) * (z^2)^k := by
  have hpow : z ^ (2*(k+N)+1) = z ^ (2*N+1) * (z^2)^k := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  unfold term
  rw [hpow]
  push_cast
  calc
    2 * (1 / (2 * ((k : ℝ) + N) + 1)) * (z ^ (2*N+1) * (z^2)^k) =
        (2 * z ^ (2*N+1) * (z^2)^k) / (2*((k : ℝ)+N)+1) := by ring
    _ ≤ (2 * z ^ (2*N+1) * (z^2)^k) / (2*(N : ℝ)+1) := by
      gcongr
      nlinarith [pow_nonneg hz (2*N+1), sq_nonneg z]
    _ = (2 * z ^ (2*N+1) / (2*(N : ℝ)+1)) * (z^2)^k := by ring

/-- Explicit positive remainder used with the finite logarithm series. -/
def remainder (t : ℝ) (N : ℕ) : ℝ :=
  2 * (transform t) ^ (2*N+1) / ((2*N+1) * (1-(transform t)^2))

/-- A two-sided logarithm enclosure with a fully explicit rational
remainder whenever `t` is rational. -/
theorem log_le_partialSum_add_remainder {t : ℝ} (ht : 1 ≤ t) (N : ℕ) :
    Real.log t ≤ partialSum t N + remainder t N := by
  let z := transform t
  have hz : 0 ≤ z := transform_nonneg ht
  have hz1 : z < 1 := transform_lt_one ht
  have hz2 : z^2 < 1 := by nlinarith
  have hseries := log_hasSum ht
  have htail : HasSum (fun k => term z (k+N)) (Real.log t - partialSum t N) := by
    exact (hasSum_nat_add_iff' N).mpr hseries
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg z) hz2).mul_left
    (2 * z ^ (2*N+1) / (2*(N : ℝ)+1))
  have hle := hasSum_le (term_tail_bound hz N) htail hgeom
  have hrem : (2 * z ^ (2*N+1) / (2*(N : ℝ)+1)) * (1-z^2)⁻¹ = remainder t N := by
    unfold remainder
    dsimp [z]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hrem] at hle
  linarith

theorem log_enclosure {t : ℝ} (ht : 1 ≤ t) (N : ℕ) :
    partialSum t N ≤ Real.log t ∧ Real.log t ≤ partialSum t N + remainder t N :=
  ⟨partialSum_le_log ht N, log_le_partialSum_add_remainder ht N⟩

/-- A concrete certified enclosure, obtained from twelve rational terms. -/
theorem log_two_bounds :
    (693147180559 : ℝ) / 1000000000000 ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180560 : ℝ) / 1000000000000 := by
  have hl := partialSum_le_log (t := 2) (by norm_num) 12
  have hu := log_le_partialSum_add_remainder (t := 2) (by norm_num) 12
  constructor
  · exact le_trans (by norm_num [partialSum, transform, term, Finset.sum_range_succ]) hl
  · exact le_trans hu (by norm_num [partialSum, remainder, transform, term, Finset.sum_range_succ])

end

/-- Exact rational lower endpoint, suitable for kernel reduction. -/
def rationalPartialSum (t : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N,
    2 * (1 / (2 * (k : ℚ) + 1)) * ((t-1)/(t+1)) ^ (2*k+1)

/-- Exact rational remainder endpoint. -/
def rationalRemainder (t : ℚ) (N : ℕ) : ℚ :=
  2 * ((t-1)/(t+1)) ^ (2*N+1) / ((2*(N : ℚ)+1)*(1-((t-1)/(t+1))^2))

@[simp] theorem cast_rationalPartialSum (t : ℚ) (N : ℕ) :
    (rationalPartialSum t N : ℝ) = partialSum (t : ℝ) N := by
  simp [rationalPartialSum, partialSum, term, transform]

@[simp] theorem cast_rationalRemainder (t : ℚ) (N : ℕ) :
    (rationalRemainder t N : ℝ) = remainder (t : ℝ) N := by
  simp [rationalRemainder, remainder, transform]

/-- Soundness of a rational finite-series interval certificate. -/
theorem rational_log_enclosure (t lo hi : ℚ) (N : ℕ) (ht : 1 ≤ t)
    (hlo : lo ≤ rationalPartialSum t N)
    (hhi : rationalPartialSum t N + rationalRemainder t N ≤ hi) :
    (lo : ℝ) ≤ Real.log (t : ℝ) ∧ Real.log (t : ℝ) ≤ (hi : ℝ) := by
  obtain ⟨hL,hU⟩ := log_enclosure (t := (t : ℝ)) (by exact_mod_cast ht) N
  constructor
  · apply le_trans _ hL
    rw [← cast_rationalPartialSum]
    exact_mod_cast hlo
  · apply le_trans hU
    rw [← cast_rationalPartialSum, ← cast_rationalRemainder]
    exact_mod_cast hhi

/-- Dyadic range reduction retains certified rational endpoints.  For a
number `t = 2^k * r`, choosing `1 ≤ r ≤ 2` makes the series converge rapidly. -/
theorem dyadic_log_enclosure (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (N : ℕ) :
    (k : ℝ) * partialSum 2 N + partialSum r N ≤ Real.log (2^k*r) ∧
      Real.log (2^k*r) ≤
        (k : ℝ) * (partialSum 2 N + remainder 2 N) +
          (partialSum r N + remainder r N) := by
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
  obtain ⟨h2L,h2U⟩ := log_enclosure (t := 2) (by norm_num) N
  obtain ⟨hrL,hrU⟩ := log_enclosure hr N
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h2L (Nat.cast_nonneg k)) hrL,
    add_le_add (mul_le_mul_of_nonneg_left h2U (Nat.cast_nonneg k)) hrU⟩

end Arratia.LogBounds
