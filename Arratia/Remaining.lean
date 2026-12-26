module

public import Arratia.PolynomialLoss
public import Arratia.CrudeTransfer
public import Arratia.QuarterMillion
public import Arratia.SelbergTwelve
public import Arratia.SmallTailUniform
public import Arratia.Uniform
public import Arratia.SmallTailFifteen

@[expose] public section

/-!
# What remains after the unconditional reductions

The real master family is equivalent to a family indexed by prime
thresholds p ≥ 43 and p-rough integers m with p ≤ m < p^15. At each
threshold only the range above the verified triangle can contribute.
-/

namespace Arratia
open Arithmetic Real Geometric

namespace LongRange

/-- A global unconditional tail with a fixed power, independent of p. -/
theorem master_nineteenth_power {p : ℕ} (hp : p.Prime)
    {y : ℝ} (h : (p:ℝ)^19 ≤ y) : Master p y := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hpy : (p:ℝ) ≤ y := le_trans (le_self_pow₀ hp1 (by decide : 19 ≠ 0)) h
  by_cases h43 : p < 43
  · exact ThetaSmall.master_lt_forty_three hp h43 hpy
  by_cases h241 : p < 241
  · exact SmallTail.master_small_tail (by omega) h241
      ((pow_le_pow_right₀ hp1 (by decide : 16 ≤ 19)).trans h)
  have hL := log_lower (Nat.le_of_not_gt h241)
  have hL0 : 0 < log p := by linarith
  have hy0 : 0 < y := by linarith
  let u := log y / log p
  have hu : 19 ≤ u := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hy0 19).mp h
  have hlog : log y = u * log p := (div_mul_cancel₀ _ hL0.ne').symm
  have hu0 : 0 < u := by linarith
  exact master_of_scaled_bounds (by positivity) (by norm_num)
    (long_rough hp hy0 hu hL hlog)
    (transfer_lower hp (Nat.le_of_not_gt h241) hpy hu hlog)

/-- The common tail starts at the fifteenth power for every prime. -/
theorem master_fifteenth_power {p : ℕ} (hp : p.Prime)
    {y : ℝ} (h : (p:ℝ)^15 ≤ y) : Master p y := by
  by_cases h43 : p < 43
  · have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact ThetaSmall.master_lt_forty_three hp h43
      ((le_self_pow₀ hp1 (by decide : 15 ≠ 0)).trans h)
  by_cases h241 : p < 241
  · exact SmallTail.master_small_fifteen hp (by omega) h241 h
  exact master_uniform hp (by omega) h

end LongRange

/-- If the endpoint is not rough, there is no new survivor. -/
theorem master_no_jump {p m : ℕ} (hp : p.Prime)
    (hm : p ≤ m+1) (hn : ¬Rough p (m+1)) (h : Master p m) : Master p (m+1 : ℕ) := by
  have hg : Nat.gcd (Scan.prim p) (m+1) ≠ 1 := mt (Scan.rough_gcd p (m+1)).mp hn
  have hq : ¬(m+1).Prime := fun hpr => hn ((prime_rough_iff hpr).mpr hm)
  have hc : roughCount p (m+1 : ℕ) = roughCount p m := by
    rw [← Scan.count_eq, Scan.count_step _ (hp.two_le.trans hm), if_neg hg, add_zero,
      Scan.count_eq]
  have hw : weightedPrimeSum p (m+1 : ℕ) = weightedPrimeSum p m := by
    rw [← Scan.sum_eq,Scan.sum_step, if_neg (fun h => hq h.1),add_zero,Scan.sum_eq]
  unfold Master at h ⊢
  rw [hc,hw,Nat.cast_add,Nat.cast_one]
  linarith only [h,alpha_nonneg p]

/-- The master predicate need only be tested at the jumps of the rough count. -/
theorem master_at_rough_integers {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : p ≤ m)
    (h : ∀ k : ℕ, p ≤ k → k ≤ m → Rough p k → Master p k) : Master p m := by
  induction m with
  | zero => exact h _ hm le_rfl (by have := hp.two_le; omega)
  | succ m ih =>
    by_cases hr : Rough p (m+1)
    · exact h _ hm le_rfl hr
    have hm' : p ≤ m := by
      by_contra! hl
      have heq : m+1 = p := by omega
      exact hr (heq.symm ▸ (show Rough p p from (prime_rough_iff hp).mpr le_rfl))
    exact master_no_jump hp hm hr (ih hm' fun k hk hkm hkr =>
      h k hk (hkm.trans (Nat.le_succ _)) hkr)

/-- An unconditional tail starting at the twelfth power for p ≥ 10^8. -/
theorem master_large_twelfth {p : ℕ} (hp : p.Prime) (hpT : cutoff ≤ p)
    {y : ℝ} (hy : (p:ℝ)^12 ≤ y) : Master p y := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hpy := (le_self_pow₀ hp1 (by decide : 12 ≠ 0)).trans hy
  have hy0 : 0 < y := by linarith
  have hL : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hu : 12 ≤ log y / log p := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hy0 12).mp hy
  exact LongRange.master_twelve hp hpT hpy hu (div_mul_cancel₀ _ hL.ne').symm

/-- For a fixed prime, this is a finite set of natural indices. -/
def Remaining (p m : ℕ) : Prop :=
  p.Prime ∧ 43 ≤ p ∧ p ≤ m ∧ 250000 < p*m ∧ Rough p m ∧
  m < p^15 ∧ (p < 241 → m < p^8) ∧ m < SmallTail.terminal p ∧
  (cutoff ≤ p → m < p^12)

theorem master_iff_remaining :
    (∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y) ↔
      ∀ p m : ℕ, Remaining p m → Master p m := by
  constructor
  · exact fun h p m hr => h p hr.1 m (by exact_mod_cast hr.2.2.1)
  intro h p hp
  apply (SmallTail.master_iff_finite_at_prime hp).mpr
  intro m hm ht
  apply master_at_rough_integers hp m hm
  intro k hk hkm hr
  have hpk : (p:ℝ) ≤ k := by exact_mod_cast hk
  by_cases h43 : p < 43
  · exact ThetaSmall.master_lt_forty_three hp h43 hpk
  by_cases hb : p*k ≤ 250000
  · exact masterThrough_250000 _ _ hp hk hb
  by_cases h15 : p^15 ≤ k
  · exact LongRange.master_fifteenth_power hp (by exact_mod_cast h15)
  by_cases h8 : p < 241 ∧ p^8 ≤ k
  · exact SmallTail.master_small_eight (by omega) h8.1 (by exact_mod_cast h8.2)
  by_cases h12 : cutoff ≤ p ∧ p^12 ≤ k
  · exact master_large_twelfth hp h12.1 (by exact_mod_cast h12.2)
  exact h p k ⟨hp,by omega,hk,by omega,hr,by omega,fun _ => by omega,hkm.trans_lt ht,
    fun _ => by omega⟩

theorem arratiaConjecture_of_remaining
    (h : ∀ p m : ℕ, Remaining p m → Master p m) : ArratiaConjecture :=
  arratiaConjecture_of_master (master_iff_remaining.mpr h)

theorem exponentCoupling_of_remaining
    (h : ∀ p m : ℕ, Remaining p m → Master p m) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp (arratiaConjecture_of_remaining h n hn)

end Arratia
