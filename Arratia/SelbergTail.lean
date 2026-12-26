module

public import Arratia.SelbergSum

@[expose] public section

/-!
# Applying the Selberg bound to both analytic tails

The divisor-pair error bound `z²` permits an unpresieved sieve in both
ranges. We use `z² = y/(A u² log p)` with `A = 10` or `A = 25`. Both
proofs use the same Rankin exponent `(23/10)/log p`. Only pointwise
prime estimates and a global theta bound remain as mathematical inputs.
-/

namespace Arratia.Selberg

open Arithmetic Finset Real
noncomputable section

theorem thetaBelow_upper
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y) (p : ℕ) :
    thetaBelow p ≤ (1017 : ℝ) / 1000 * p := by
  refine le_trans ?_ (htheta p (Nat.cast_nonneg _))
  rw [thetaBelow, theta, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    have hp := mem_primesBelow.mp hq
    exact mem_primesUpTo.mpr ⟨hp.1.le, hp.2⟩
  · intro q hq _
    exact log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_lt.le)

theorem log10_lower : (23 : ℝ) / 10 ≤ log 10 := by
  have h₁ := LogBounds.partialSum_le_log (t := (5 : ℝ)/4) (by norm_num) 1
  norm_num [LogBounds.partialSum, LogBounds.transform, LogBounds.term] at h₁
  have h₂ := LogBounds.log_two_bounds.1
  rw [show (10 : ℝ) = 2 ^ 3 * (5/4) by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow]
  norm_num
  linarith

theorem log241_lower {x : ℝ} (hx : 241 ≤ x) : 5 ≤ log x := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 10 ^ 2 * 2) (show 10 ^ 2 * 2 ≤ x by linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num at h
  linarith [log10_lower, LogBounds.log_two_bounds.1]

theorem log_cutoff_lower {x : ℝ} (hx : 100000000 ≤ x) : 92/5 ≤ log x := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 10 ^ 8) (show 10 ^ 8 ≤ x by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [log10_lower]

theorem log25_upper : log 25 ≤ (13 : ℝ)/4 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13/4) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem log_large_upper {L : ℝ} (hL : 92/5 ≤ L) : log L ≤ (4 : ℝ)/25 * L := by
  have hpos : 0 < L := by linarith
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 73/25) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hlog : log (92/5) ≤ (73 : ℝ)/25 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < L / (92/5))
  rw [Real.log_div hpos.ne' (by norm_num)] at h
  linarith

def level (y u L A : ℝ) := √(y / (A * u ^ 2 * L))

def step (L : ℝ) := (23/40) / L

def tailLoss (p : ℕ) (y u A : ℝ) :=
  loss p (level y u (log p) A) (4 * step (log p))

theorem step_mul {L : ℝ} (hL : 0 < L) : step L * L = 23/40 :=
  div_mul_cancel₀ _ hL.ne'

theorem step_pos {L : ℝ} (hL : 0 < L) : 0 < step L := div_pos (by norm_num) hL

theorem step_small {L : ℝ} (hL : 5 ≤ L) : step L ≤ 23/200 := by
  rw [step, div_le_iff₀ (by linarith : 0 < L)]
  linarith

theorem step_large {L : ℝ} (hL : 92/5 ≤ L) : step L ≤ 1/32 := by
  rw [step, div_le_iff₀ (by linarith : 0 < L)]
  linarith

theorem log_level {y u L A : ℝ} (hy : 0 < y) (hu : 0 < u) (hL : 0 < L) (hA : 0 < A)
    (hlog : log y = u * L) :
    log (level y u L A) = (u*L - (log A + 2 * log u + log L))/2 := by
  rw [level, Real.log_sqrt (by positivity), Real.log_div hy.ne' (by positivity),
    Real.log_mul (by positivity) hL.ne', Real.log_mul hA.ne' (by positivity), Real.log_pow,
    hlog]
  norm_num

theorem level_ge_one {y u L A : ℝ} (hy : 0 < y) (hu : 9 ≤ u) (hL : 5 ≤ L)
    (hA : 0 < A) (hA25 : A ≤ 25) (hlog : log y = u * L) :
    1 ≤ level y u L A := by
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hAlog := (log_le_log hA hA25).trans log25_upper
  have hU := Real.log_le_sub_one_of_pos hu0
  have hV := Real.log_le_sub_one_of_pos hL0
  have hpos : 0 < level y u L A := by unfold level; positivity
  apply (Real.log_le_log_iff zero_lt_one hpos).mp
  rw [Real.log_one, log_level hy hu0 hL0 hA hlog]
  have hprod := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hL)
  linarith

theorem tailLoss_pos {p : ℕ} (hp : p.Prime) (y u A : ℝ) :
    0 < tailLoss p y u A := by
  have hL : 0 < log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact loss_pos _ _ (mul_nonneg (by norm_num) (step_pos hL).le)

/-- Common explicit bound for the two applications of the Rankin product. -/
theorem log_tailLoss {p : ℕ} (hp : p.Prime) {y u A : ℝ}
    (hy : 0 < y) (hu : 0 < u) (hL : 5 ≤ log p) (hA : 0 < A)
    (hlog : log y = u * log p)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ (1017 : ℝ)/1000*x) :
    log (tailLoss p y u A) ≤ -(23 : ℝ)/20*u +
      2 * step (log p) * (log A + 2 * log u + log (log p)) +
      (1017 : ℝ)/1000 * (4 * step (log p) + 483/100) := by
  have hL0 : 0 < log p := by linarith
  have hs := step_small hL
  have hs4 : 4 * step (log p) ≤ 1 := by linarith
  unfold tailLoss
  apply (log_loss_weighted (by norm_num : (0 : ℝ) ≤ 1017/1000) htheta hp.one_lt.le
    (step_pos hL0) hs4 (step_mul hL0) _).trans
  rw [log_level hy hu hL0 hA hlog]
  have hm := congrArg (fun x => x * u) (step_mul hL0)
  linarith only [hm]

theorem uniform_log_tailLoss {p : ℕ} (hp : p.Prime) (hp241 : 241 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 15 ≤ u) (hlog : log y = u * log p)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ (1017 : ℝ)/1000*x) :
    log (tailLoss p y u 10) ≤ (3931 : ℝ) / 500 - u + (2 : ℝ) / 5 * log u := by
  have hu0 : 0 < u := by linarith
  have hL := log241_lower (x := (p : ℝ)) (by exact_mod_cast hp241)
  have hL0 : 0 < log p := by linarith
  have hs := step_small hL
  have hsm := step_mul hL0
  have hs0 := step_pos hL0
  have h₁ := (log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 25)).trans
    log25_upper
  have h₂ := Real.log_le_sub_one_of_pos hL0
  have h₃ := Real.log_le_sub_one_of_pos hu0
  have h₄ := mul_le_mul_of_nonneg_left h₁ hs0.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ hs0.le
  have h₆ := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : 1 ≤ u))
  apply (log_tailLoss hp hy hu0 hL (by norm_num : (0 : ℝ) < 10) hlog htheta).trans
  linarith only [hsm,hs,hs0,h₃,h₄,h₅,h₆,hu]

theorem large_log_tailLoss {p : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hy : 0 < y) (hu : 9 ≤ u) (hlog : log y = u * log p)
    (htheta : ∀ x : ℝ, 0 ≤ x → theta x ≤ (1017 : ℝ)/1000*x) :
    log (tailLoss p y u 25) ≤ -(23 : ℝ) / 20 * u +
      (1 : ℝ) / 16 * (13 / 8 + 2 * log u + 3 * (73 / 25)) +
      (1017 : ℝ) / 1000 * (949 / 200) := by
  have hu0 : 0 < u := by linarith
  have hL := log_cutoff_lower (x := (p : ℝ)) (by exact_mod_cast hpT)
  have hL0 : 0 < log p := by linarith
  have hs := step_large hL
  have hsm := step_mul hL0
  have hs0 := step_pos hL0
  have h₁ := mul_le_mul_of_nonneg_left log25_upper hs0.le
  have h₂ := mul_le_mul_of_nonneg_left (log_large_upper hL) hs0.le
  have h₃ := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : 1 ≤ u))
  apply (log_tailLoss hp hy hu0 (by linarith) (by norm_num : (0 : ℝ) < 25) hlog htheta).trans
  linarith only [hsm,hs,h₁,h₂,h₃]


theorem roughCount_tail_bound {p : ℕ} {y u A : ℝ}
    (hy : 0 < y) (hu : 9 ≤ u) (hL : 5 ≤ log p)
    (hA : 0 < A) (hA25 : A ≤ 25) (hlog : log y = u * log p)
    (hf : tailLoss p y u A < 1) :
    (roughCount p y : ℝ) / y ≤
      alpha p / (1 - tailLoss p y u A) + (1 : ℝ) / A / (u ^ 2 * log p) := by
  have hL0 : 0 < log p := by linarith
  have hu0 : 0 < u := by linarith
  have hz := level_ge_one hy hu hL hA hA25 hlog
  have ht : 0 ≤ 4 * step (log p) := mul_nonneg (by norm_num) (step_pos hL0).le
  have h := roughCount_rankin p hy.le hz ht hf
  change (roughCount p y : ℝ) ≤ y * alpha p / (1 - tailLoss p y u A) +
    (level y u (log p) A) ^ 2 at h
  rw [level, Real.sq_sqrt (by positivity)] at h
  apply (div_le_iff₀ hy).mpr
  apply h.trans
  apply le_of_eq
  ring

/-- The uniform tail, with no separate sieve hypothesis. -/
theorem uniform_tail_master {p : ℕ} (hp : Nat.Prime p) (hp241 : 241 ≤ p)
    {y u : ℝ} (hpy : (p : ℝ) ≤ y) (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (11 : ℝ) / 20 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (3 : ℝ) / 5)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y) :
    Master p y := by
  have hy : 0 < y := lt_of_lt_of_le (by exact_mod_cast hp.pos) hpy
  have hL := log241_lower (x := (p : ℝ)) (by exact_mod_cast hp241)
  have hpos := tailLoss_pos hp y u 10
  have hlogf := uniform_log_tailLoss hp hp241 hy hu hlog htheta
  have hf := (uniform_sieve_fraction_bound hu hpos hlogf).1
  exact uniform_tail_master_from_prime_and_sieve_estimates hp hp241 hpy hu hlog
    hmertens hpiY hpiP halpha (thetaBelow_upper htheta p) hpos hlogf
    (roughCount_tail_bound hy (by linarith) hL (by norm_num) (by norm_num) hlog hf)

/-- The large-prime tail, with the same unpresieved Selberg sieve. -/
theorem large_tail_master {p : ℕ} (hp : Nat.Prime p) (hpT : 100000000 ≤ p)
    {y u : ℝ} (hpy : (p : ℝ) ≤ y) (hu : 9 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (14 : ℝ) / 25 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (141 : ℝ) / 250)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y) :
    Master p y := by
  have hy : 0 < y := lt_of_lt_of_le (by exact_mod_cast hp.pos) hpy
  have hL := log241_lower (x := (p : ℝ)) (by exact_mod_cast (by omega : 241 ≤ p))
  have hpos := tailLoss_pos hp y u 25
  have hlogf := large_log_tailLoss hp hpT hy hu hlog htheta
  have hf := (large_sieve_fraction_bound hu hpos hlogf).1
  exact large_tail_master_from_prime_and_sieve_estimates hp hpT hpy hu hlog
    hmertens hpiY hpiP halpha (thetaBelow_upper htheta p) hpos hlogf
    (roughCount_tail_bound hy hu hL (by norm_num) le_rfl hlog hf)

end
end Arratia.Selberg
