module

public import Arratia.SmallPrimes

@[expose] public section

/-!
# Periodic rough counts and complete master inequalities for small primes

The prefix test only uses integer arithmetic. Beyond the prefix, the
discrepancy of the periodic rough count is bounded and the weighted sum
is increasing. No density estimate for primes is needed.
-/

namespace Arratia.ThetaSeven

open Arratia.Arithmetic
open scoped BigOperators

/-- Adding one whole period to the interval contributes at most the
rough elements in the period, by translating the remaining elements. -/
theorem rough_period_le {p d : ℕ} (hd : ∀ q ∈ primesBelow p, q ∣ d) (n : ℕ) :
    (roughNumbers p (d+n)).card ≤ (roughNumbers p d).card + (roughNumbers p n).card := by
  classical
  let S := roughNumbers p (d+n)
  have hlo : S.filter (· ≤ d) ⊆ roughNumbers p d := by
    intro m hm
    obtain ⟨hm, hmd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hmd⟩, hr⟩
  have hmap : Set.MapsTo (fun m : ℕ => m - d) (S.filter (fun m => ¬m ≤ d))
      (roughNumbers p n) := by
    intro m hm
    obtain ⟨hm, hmd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    change m - d ∈ roughNumbers p n
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro q hq hdiv
    apply hr q hq
    simpa only [Nat.sub_add_cancel (by omega : d ≤ m)] using dvd_add hdiv (hd q hq)
  have hinj : Set.InjOn (fun m : ℕ => m - d) (S.filter (fun m => ¬m ≤ d)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change a - d = b - d at hab
    omega
  have hcard := Finset.card_le_card_of_injOn (fun m : ℕ => m - d) hmap hinj
  have hsum := S.card_filter_add_card_filter_not (· ≤ d)
  exact hsum ▸ Nat.add_le_add (Finset.card_le_card hlo) hcard

/-- A bound checked on one period propagates to all nonnegative integers. -/
theorem periodic_bound {p d D a b : ℕ} (hd0 : 0 < d)
    (hd : ∀ q ∈ primesBelow p, q ∣ d)
    (hperiod : D * (roughNumbers p d).card ≤ a * d)
    (hprefix : ∀ k : Fin d, D * (roughNumbers p k.val).card ≤ a * k.val + b) (n : ℕ) :
    D * (roughNumbers p n).card ≤ a * n + b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < d
    · exact hprefix ⟨n,hn⟩
    have hstep := Nat.mul_le_mul_left D (rough_period_le hd (n-d))
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt hn), Nat.mul_add] at hstep
    have hprev := ih (n-d) (by omega)
    have heq : a*d + a*(n-d) = a*n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_not_lt hn)]
    omega

theorem alpha_antitone : Antitone alpha := by
  apply antitone_nat_of_succ_le
  intro p
  rw [alpha_succ]
  split
  · exact mul_le_of_le_one_right (alpha_nonneg p) (sub_le_self _ (by positivity))
  · exact le_rfl

def transferPrimes (p m : ℕ) := (primesUpTo m).filter (p < ·)

/-- The actual sum contains all the primes of the witness interval.
Each weight can be rounded down to the same endpoint value. -/
theorem weighted_sum_lower {p m N : ℕ} {y : ℝ} (hmy : (m : ℝ) ≤ y) (hm : m ≤ N) :
    (transferPrimes p m).card * alpha N ≤ weightedPrimeSum p y := by
  have hy : 0 ≤ y := (Nat.cast_nonneg m).trans hmy
  have hmf : m ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).mpr hmy
  have hsub : transferPrimes p m ⊆ largerPrimes p y := by
    intro q hq
    obtain ⟨hmem,hpq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqm,hprime⟩ := mem_primesUpTo.mp hmem
    exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hqm.trans hmf,hprime⟩,hpq⟩
  calc
    _ = ∑ _q ∈ transferPrimes p m, alpha N := by simp
    _ ≤ ∑ q ∈ transferPrimes p m, alpha q := by
      apply Finset.sum_le_sum
      intro q hq
      exact alpha_antitone ((mem_primesUpTo.mp (Finset.mem_filter.mp hq).1).1.trans hm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => alpha_nonneg q)

/-- Scale the Euler product, the transferred weight per prime, and
the incoming theta term to integer bounds with common denominator `D`.
The finite prefix and uniform discrepancy estimates then imply the
real master inequality for the entire half-line. -/
theorem master_from_prefix_and_discrepancy {p N D a b c : ℕ}
    (hp : p.Prime) (hD : 0 < D)
    (ha : (a : ℝ) ≤ D * alpha p)
    (hb : (b : ℝ) ≤ D * (Real.log p / orientationConstant) * alpha N)
    (hc : (D : ℝ) * (alpha p / orientationConstant * thetaBelow p) ≤ c)
    (hprefix : ∀ m : Fin N, p ≤ m.val →
      D * (roughNumbers p m.val).card + c ≤ D + a*m.val + b*(transferPrimes p m.val).card)
    (htail : ∀ y : ℝ, (N : ℝ) ≤ y →
      D * ((roughCount p y : ℝ) - y * alpha p) + c ≤ D + b * ((transferPrimes p N).card : ℝ))
    {y : ℝ} (hpy : (p : ℝ) ≤ y) : Master p y := by
  have hy : 0 ≤ y := (Nat.cast_nonneg p).trans hpy
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
  have hC : 0 < orientationConstant := by norm_num [orientationConstant]
  have htransfer (m : ℕ) (hmy : (m : ℝ) ≤ y) (hm : m ≤ N) :
      b * ((transferPrimes p m).card : ℝ) ≤
        D * (Real.log p / orientationConstant) * weightedPrimeSum p y := by
    have h1 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (transferPrimes p m).card)
    have h2 := mul_le_mul_of_nonneg_left (weighted_sum_lower (p := p) hmy hm)
      (mul_nonneg hD'.le (div_nonneg hlog hC.le))
    convert h1.trans (le_trans (le_of_eq (by ring)) h2) using 1
  unfold Master
  apply (mul_le_mul_iff_right₀ hD').mp
  by_cases hNy : (N : ℝ) ≤ y
  · linarith only [htail y hNy, htransfer N hNy le_rfl, hc]
  · have hn : ⌊y⌋₊ < N := by
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le hy) (lt_of_not_ge hNy)
    have hp' := (Nat.le_floor_iff hy).mpr hpy
    have h := hprefix ⟨⌊y⌋₊,hn⟩ hp'
    have hr : (D : ℝ) * (roughCount p y : ℝ) + c ≤ D + (a : ℝ) * (⌊y⌋₊ : ℝ) +
        (b : ℝ) * ((transferPrimes p ⌊y⌋₊).card : ℝ) := by
      unfold roughCount
      exact_mod_cast h
    have ha' := mul_le_mul ha (Nat.floor_le hy) (Nat.cast_nonneg _) (mul_nonneg hD'.le (alpha_nonneg p))
    linarith only [hr, ha', hc, htransfer _ (Nat.floor_le hy) hn.le]

/-- The exact period 30 for excluding the primes 2, 3 and 5 gives
the sharp upper discrepancy 14/15. -/
theorem rough_seven_bound (n : ℕ) :
    15 * (roughNumbers 7 n).card ≤ 4 * n + 14 := by
  exact periodic_bound (d := 30) (by decide) (by decide) (by decide) (by decide) n

theorem rough_seven_real {y : ℝ} (hy : 0 ≤ y) :
    (roughCount 7 y : ℝ) - y * alpha 7 ≤ 14 / 15 := by
  have h : 15 * (roughCount 7 y : ℝ) ≤ 4 * (⌊y⌋₊ : ℝ) + 14 := by
    unfold roughCount
    exact_mod_cast rough_seven_bound ⌊y⌋₊
  rw [alpha_seven]
  linarith only [h, Nat.floor_le hy]

theorem thetaBelow_seven_le : thetaBelow 7 ≤ (7 : ℝ) / 2 := by
  rw [thetaBelow_seven]
  linarith only [log_two_lt_seven_tenths, log_three_lt_eleven_tenths,
    log_five_lt_seventeen_tenths]

theorem log_seven_lower : (7 : ℝ) / 4 ≤ Real.log 7 := by
  have h := Arratia.LogBounds.partialSum_le_log (t := 7) (by norm_num) 2
  norm_num [Arratia.LogBounds.partialSum, Arratia.LogBounds.transform,
    Arratia.LogBounds.term, Finset.sum_range_succ] at h
  linarith

theorem alpha_seventeen : alpha 17 = (192 : ℝ) / 1001 := by
  norm_num [alpha, primesBelow, Finset.prod_filter, Finset.prod_range_succ]

/-- All real arguments for p=7. After 17 the contributions of 11, 13
and 17 already cover the maximal discrepancy of the whole period. -/
theorem master_seven {y : ℝ} (hy : (7 : ℝ) ≤ y) : Master 7 y := by
  apply master_from_prefix_and_discrepancy (N := 17) (D := 1000)
    (a := 266) (b := 300) (c := 849) (by norm_num) (by decide) _ _ _ _ _ hy
  · norm_num [alpha_seven]
  · norm_num [orientationConstant, alpha_seventeen]
    linarith only [log_seven_lower]
  · norm_num [orientationConstant, alpha_seven]
    linarith only [thetaBelow_seven_le]
  · decide
  · intro z hz
    have hcard : (transferPrimes 7 17).card = 3 := by decide
    rw [hcard]
    norm_num at hz ⊢
    linarith only [rough_seven_real (y := z) (by linarith)]

end Arratia.ThetaSeven

