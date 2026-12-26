module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Arithmetic reduction for the proposed Arratia orientation

The counting functions below count actual natural numbers and actual primes.
The analytic bounds used later in this file are hypotheses, not axioms.
In particular this file does not assert the unproved analytic estimates from
the accompanying research manuscript.
-/

namespace Arratia.Arithmetic

open scoped BigOperators

def primesBelow (p : ℕ) : Finset ℕ := (Finset.range p).filter Nat.Prime

def primesUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

def Rough (p m : ℕ) : Prop := ∀ q ∈ primesBelow p, ¬ q ∣ m

instance (p m : ℕ) : Decidable (Rough p m) := inferInstanceAs
  (Decidable (∀ q ∈ primesBelow p, ¬ q ∣ m))

def roughNumbers (p n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (Rough p)

def compositeRoughNumbers (p n : ℕ) : Finset ℕ :=
  (roughNumbers p n).filter (fun m => m ≠ 1 ∧ ¬ Nat.Prime m)

noncomputable def alpha (p : ℕ) : ℝ :=
  ∏ q ∈ primesBelow p, (1 - (q : ℝ)⁻¹)

noncomputable def thetaBelow (p : ℕ) : ℝ :=
  ∑ q ∈ primesBelow p, Real.log q

noncomputable def theta (y : ℝ) : ℝ :=
  ∑ q ∈ primesUpTo ⌊y⌋₊, Real.log q

noncomputable def primeCount (y : ℝ) : ℕ := (primesUpTo ⌊y⌋₊).card

noncomputable def roughCount (p : ℕ) (y : ℝ) : ℕ :=
  (roughNumbers p ⌊y⌋₊).card

noncomputable def compositeCount (p : ℕ) (y : ℝ) : ℕ :=
  (compositeRoughNumbers p ⌊y⌋₊).card

noncomputable def largerPrimes (p : ℕ) (y : ℝ) : Finset ℕ :=
  (primesUpTo ⌊y⌋₊).filter (p < ·)

noncomputable def weightedPrimeSum (p : ℕ) (y : ℝ) : ℝ :=
  ∑ q ∈ largerPrimes p y, alpha q

noncomputable def orientationConstant : ℝ := 11 / 10

noncomputable def capacity (p : ℕ) (y : ℝ) : ℝ :=
  y * alpha p - compositeCount p y

noncomputable def explicitLoad (p : ℕ) (y : ℝ) : ℝ :=
  (primeCount y : ℝ) - (primesBelow p).card
    - Real.log p / orientationConstant * weightedPrimeSum p y
    + alpha p / orientationConstant * thetaBelow p

def Master (p : ℕ) (y : ℝ) : Prop :=
  (roughCount p y : ℝ) - y * alpha p ≤
    1 + Real.log p / orientationConstant * weightedPrimeSum p y
      - alpha p / orientationConstant * thetaBelow p

@[simp] theorem mem_primesBelow {p q : ℕ} :
    q ∈ primesBelow p ↔ q < p ∧ Nat.Prime q := by
  simp [primesBelow]

@[simp] theorem mem_primesUpTo {n q : ℕ} :
    q ∈ primesUpTo n ↔ q ≤ n ∧ Nat.Prime q := by
  simp [primesUpTo, Nat.lt_succ_iff]

theorem alpha_nonneg (p : ℕ) : 0 ≤ alpha p := by
  apply Finset.prod_nonneg
  intro q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_primesBelow.mp hq).2.two_le
  have hq1 : (1 : ℝ) ≤ q := by linarith
  exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hq1)

theorem alpha_pos (p : ℕ) : 0 < alpha p := by
  apply Finset.prod_pos
  intro q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_primesBelow.mp hq).2.two_le
  have hq1 : (1 : ℝ) < q := by linarith
  exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hq1)

theorem weightedPrimeSum_nonneg (p : ℕ) (y : ℝ) :
    0 ≤ weightedPrimeSum p y :=
  Finset.sum_nonneg (fun q _ => alpha_nonneg q)

theorem rough_one (p : ℕ) : Rough p 1 := by
  intro q hq hqd
  have hq1 : q = 1 := Nat.dvd_one.mp hqd
  exact (mem_primesBelow.mp hq).2.ne_one hq1

theorem prime_rough_iff {p m : ℕ} (hm : Nat.Prime m) :
    Rough p m ↔ p ≤ m := by
  constructor
  · intro hr
    by_contra h
    exact hr m (mem_primesBelow.mpr ⟨Nat.lt_of_not_ge h, hm⟩) (dvd_refl m)
  · intro hpm q hq hqd
    obtain ⟨hqp, hqprime⟩ := mem_primesBelow.mp hq
    have heq : q = m := (Nat.prime_dvd_prime_iff_eq hqprime hm).mp hqd
    omega

/-- The elementary exact partition into one, primes, and composite rough
numbers. No estimate of primes is used. -/
theorem rough_count_partition_nat {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (compositeRoughNumbers p n).card + (primesUpTo n).card + 1 =
      (roughNumbers p n).card + (primesBelow p).card := by
  classical
  have hfirst : (roughNumbers p n).filter Nat.Prime =
      (primesUpTo n).filter (p ≤ ·) := by
    ext m
    simp only [Finset.mem_filter, roughNumbers, Finset.mem_Icc, mem_primesUpTo]
    constructor
    · rintro ⟨⟨⟨hm1, hmn⟩, hr⟩, hm⟩
      exact ⟨⟨hmn, hm⟩, (prime_rough_iff hm).mp hr⟩
    · rintro ⟨⟨hmn, hm⟩, hpm⟩
      exact ⟨⟨⟨by omega, hmn⟩, (prime_rough_iff hm).mpr hpm⟩, hm⟩
  have hsecond : (roughNumbers p n).filter (fun m => ¬ Nat.Prime m) =
      insert 1 (compositeRoughNumbers p n) := by
    ext m
    simp only [Finset.mem_filter, roughNumbers, Finset.mem_Icc,
      Finset.mem_insert, compositeRoughNumbers]
    constructor
    · rintro ⟨⟨⟨hm1, hmn⟩, hr⟩, hm⟩
      by_cases heq : m = 1
      · exact Or.inl heq
      · exact Or.inr ⟨⟨⟨hm1, hmn⟩, hr⟩, heq, hm⟩
    · rintro (rfl | ⟨⟨⟨hm1, hmn⟩, hr⟩, hne, hm⟩)
      · exact ⟨⟨⟨le_rfl, by omega⟩, rough_one p⟩, Nat.not_prime_one⟩
      · exact ⟨⟨⟨hm1, hmn⟩, hr⟩, hm⟩
  have hone : 1 ∉ compositeRoughNumbers p n := by
    simp [compositeRoughNumbers]
  have hthird : (primesUpTo n).filter (· < p) = primesBelow p := by
    ext q
    simp only [Finset.mem_filter, mem_primesUpTo, mem_primesBelow]
    constructor
    · rintro ⟨⟨_, hqprime⟩, hqp⟩
      exact ⟨hqp, hqprime⟩
    · rintro ⟨hqp, hqprime⟩
      exact ⟨⟨by omega, hqprime⟩, hqp⟩
  have hfourth : (primesUpTo n).filter (fun q => ¬ q < p) =
      (primesUpTo n).filter (p ≤ ·) := by
    simp only [Nat.not_lt]
  have hrough := (roughNumbers p n).card_filter_add_card_filter_not Nat.Prime
  have hprimes := (primesUpTo n).card_filter_add_card_filter_not (· < p)
  rw [hfirst, hsecond, Finset.card_insert_of_notMem hone] at hrough
  rw [hthird, hfourth] at hprimes
  omega

theorem composite_count_identity {p : ℕ} (hp : 1 ≤ p) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) :
    (compositeCount p y : ℝ) =
      (roughCount p y : ℝ) - 1 - primeCount y + (primesBelow p).card := by
  have hy : 0 ≤ y := le_trans (Nat.cast_nonneg p) hpy
  have hpn : p ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).mpr hpy
  have h := rough_count_partition_nat hp hpn
  have hr : (compositeCount p y : ℝ) + primeCount y + 1 =
      roughCount p y + (primesBelow p).card := by
    exact_mod_cast h
  linarith

/-- The master inequality is exactly the capacity condition for the explicit
load formula, using the proved partition of the rough numbers. -/
theorem master_iff_load_le_capacity {p : ℕ} (hp : 1 ≤ p) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) :
    Master p y ↔ explicitLoad p y ≤ capacity p y := by
  have hc := composite_count_identity hp hpy
  unfold Master explicitLoad capacity
  rw [hc]
  constructor <;> intro h <;> linarith

theorem composite_rough_eq_square {p m : ℕ} (hr : Rough p m)
    (hmpos : 0 < m) (hm1 : m ≠ 1) (hmprime : ¬ Nat.Prime m)
    (hmp : m ≤ p ^ 2) : m = p ^ 2 := by
  have hpmin : p ≤ m.minFac := by
    by_contra h
    exact hr m.minFac (mem_primesBelow.mpr
      ⟨Nat.lt_of_not_ge h, Nat.minFac_prime hm1⟩) (Nat.minFac_dvd m)
  have hsquare : p ^ 2 ≤ m.minFac ^ 2 := pow_le_pow_left' hpmin 2
  have hmin := Nat.minFac_sq_le_self hmpos hmprime
  omega

/-- At and below the square, at most the single composite `p²` can be rough. -/
theorem compositeCount_le_one {p : ℕ} {y : ℝ} (hy : y ≤ (p : ℝ) ^ 2) :
    compositeCount p y ≤ 1 := by
  classical
  have hfloor : ⌊y⌋₊ ≤ p ^ 2 := by
    apply Nat.floor_le_of_le
    exact_mod_cast hy
  have hsubset : compositeRoughNumbers p ⌊y⌋₊ ⊆ {p ^ 2} := by
    intro m hm
    obtain ⟨hmrough, hm1, hmprime⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmrange, hr⟩ := Finset.mem_filter.mp hmrough
    obtain ⟨hmpos, hmfloor⟩ := Finset.mem_Icc.mp hmrange
    apply Finset.mem_singleton.mpr
    exact composite_rough_eq_square hr (by omega) hm1 hmprime (le_trans hmfloor hfloor)
  simpa [compositeCount] using Finset.card_le_card hsubset

theorem primesUpTo_filter_le {p n : ℕ} (hp : Nat.Prime p) (hpn : p ≤ n) :
    (primesUpTo n).filter (· ≤ p) = insert p (primesBelow p) := by
  classical
  ext q
  simp only [Finset.mem_filter, mem_primesUpTo, Finset.mem_insert, mem_primesBelow]
  constructor
  · rintro ⟨⟨hqn, hqprime⟩, hqp⟩
    by_cases heq : q = p
    · exact Or.inl heq
    · exact Or.inr ⟨by omega, hqprime⟩
  · rintro (rfl | ⟨hqp, hqprime⟩)
    · exact ⟨⟨hpn, hp⟩, le_rfl⟩
    · exact ⟨⟨by omega, hqprime⟩, by omega⟩

theorem primeCount_split {p : ℕ} (hp : Nat.Prime p) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) :
    primeCount y = (primesBelow p).card + 1 + (largerPrimes p y).card := by
  have hy : 0 ≤ y := le_trans (Nat.cast_nonneg p) hpy
  have hpn := (Nat.le_floor_iff hy).mpr hpy
  have h := (primesUpTo ⌊y⌋₊).card_filter_add_card_filter_not (· ≤ p)
  rw [primesUpTo_filter_le hp hpn, Finset.card_insert_of_notMem (by simp)] at h
  simpa [primeCount, largerPrimes, Nat.not_le] using h.symm

theorem theta_split {p : ℕ} (hp : Nat.Prime p) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) :
    theta y = thetaBelow p + Real.log p +
      ∑ q ∈ largerPrimes p y, Real.log q := by
  classical
  have hy : 0 ≤ y := le_trans (Nat.cast_nonneg p) hpy
  have hpn := (Nat.le_floor_iff hy).mpr hpy
  have h := Finset.sum_filter_add_sum_filter_not
    (primesUpTo ⌊y⌋₊) (· ≤ p) (fun q : ℕ => Real.log q)
  rw [primesUpTo_filter_le hp hpn, Finset.sum_insert (by simp)] at h
  simpa [theta, thetaBelow, largerPrimes, Nat.not_le, add_comm, add_left_comm] using h.symm

theorem explicitLoad_sum {p : ℕ} (hp : Nat.Prime p) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) :
    explicitLoad p y =
      1 + (∑ q ∈ largerPrimes p y,
        (1 - Real.log p / orientationConstant * alpha q))
        + alpha p / orientationConstant * thetaBelow p := by
  have h := primeCount_split hp hpy
  unfold explicitLoad weightedPrimeSum
  rw [h, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.mul_sum]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- The square inequality used in the low-ratio argument, written without
logarithms so that its algebraic content is visible. -/
theorem low_ratio_edge_bound {A L Q : ℝ} (hQ : 0 < Q)
    (hA : (11 : ℝ) / 20 ≤ A * Q) :
    L * (1 - L / orientationConstant * A) ≤ Q / 2 := by
  have hmul : L ^ 2 * ((11 : ℝ) / 20) ≤ L ^ 2 * (A * Q) :=
    mul_le_mul_of_nonneg_left hA (sq_nonneg L)
  have hsquare := sq_nonneg (Q - L)
  have hscaled : (L * (1 - L / orientationConstant * A) - Q / 2) * Q ≤ 0 := by
    norm_num [orientationConstant] at *
    nlinarith
  have hnonpos : L * (1 - L / orientationConstant * A) - Q / 2 ≤ 0 := by
    exact nonpos_of_mul_nonpos_right (by simpa [mul_comm] using hscaled) hQ
  linarith

/-- The weighted-sum part of the low-ratio argument, proved from a pointwise
Mertens lower bound over the actual primes in the sum. -/
theorem low_ratio_load_bound {p : ℕ} (hp : Nat.Prime p) {y : ℝ}
    (hpy : (p : ℝ) ≤ y)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (11 : ℝ) / 20 ≤ alpha q * Real.log q) :
    Real.log p * explicitLoad p y ≤
      Real.log p / 2 + theta y / 2 +
      (Real.log p * alpha p / orientationConstant - 1 / 2) * thetaBelow p := by
  have hsum : (∑ q ∈ largerPrimes p y,
      Real.log p * (1 - Real.log p / orientationConstant * alpha q)) ≤
      ∑ q ∈ largerPrimes p y, Real.log q / 2 := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqmem, hpq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqfloor, hqprime⟩ := mem_primesUpTo.mp hqmem
    have hqy : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hqfloor)
      (Nat.floor_le (le_trans (Nat.cast_nonneg p) hpy))
    exact low_ratio_edge_bound
      (Real.log_pos (by exact_mod_cast hqprime.one_lt))
      (hmertens q hqprime hpq hqy)
  have hsumdiv : (∑ q ∈ largerPrimes p y, Real.log q / 2) =
      (∑ q ∈ largerPrimes p y, Real.log q) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [← Finset.mul_sum, hsumdiv] at hsum
  rw [explicitLoad_sum hp hpy]
  have ht := theta_split hp hpy
  norm_num [orientationConstant] at hsum ⊢
  nlinarith [ht]

theorem log_241_lt_six : Real.log (241 : ℝ) < 6 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

/-- A fully proved elementary substitute for differentiating `t / log t` in
the manuscript's low-ratio endpoint estimate. -/
theorem forty_mul_log_lt {p : ℝ} (hp : 241 ≤ p) : 40 * Real.log p < p := by
  have hp0 : 0 < p := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < p / 241)
  rw [Real.log_div (ne_of_gt hp0) (by norm_num)] at h
  have h241 := log_241_lt_six
  linarith

/-- Low-ratio feasibility is proved from precisely the Mertens and
Chebyshev estimates used in the manuscript. The counts, pointwise edge
bound, endpoint `241`, and positive margin are proved here. -/
theorem low_ratio_strict_capacity {p : ℕ} (hp : Nat.Prime p) (hp241 : 241 ≤ p)
    {y : ℝ} (hpy : (p : ℝ) ≤ y) (hy2 : y ≤ (p : ℝ) ^ 2)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p ≤ q → (q : ℝ) ≤ y →
      (11 : ℝ) / 20 ≤ alpha q * Real.log q)
    (hthetaY : theta y ≤ (1017 : ℝ) / 1000 * y)
    (hthetaP : thetaBelow p ≤ (1017 : ℝ) / 1000 * p) :
    explicitLoad p y + (4 : ℝ) / 25 < capacity p y := by
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hA := hmertens p hp le_rfl hpy
  have hload := low_ratio_load_bound hp hpy
    (fun q hq hpq hqy => hmertens q hq (Nat.le_of_lt hpq) hqy)
  have hC : 0 ≤ Real.log p * alpha p / orientationConstant - (1 : ℝ) / 2 := by
    norm_num [orientationConstant]
    nlinarith
  have hthetaP' := mul_le_mul_of_nonneg_left hthetaP hC
  have hcomp : (compositeCount p y : ℝ) ≤ 1 := by
    exact_mod_cast compositeCount_le_one hy2
  have hcomp' := mul_le_mul_of_nonneg_left hcomp hL.le
  have hcoef : 0 ≤ Real.log p * alpha p - (1017 : ℝ) / 2000 := by nlinarith
  have hprod := mul_nonneg hcoef (sub_nonneg.mpr hpy)
  have hAp := mul_le_mul_of_nonneg_right hA hp0
  have h40 := forty_mul_log_lt (p := (p : ℝ)) (by exact_mod_cast hp241)
  have hgap : Real.log p * (explicitLoad p y + (4 : ℝ) / 25) <
      Real.log p * capacity p y := by
    unfold capacity
    norm_num [orientationConstant] at hload hthetaP'
    nlinarith
  exact (mul_lt_mul_iff_right₀ hL).mp hgap

theorem low_ratio_master {p : ℕ} (hp : Nat.Prime p) (hp241 : 241 ≤ p)
    {y : ℝ} (hpy : (p : ℝ) ≤ y) (hy2 : y ≤ (p : ℝ) ^ 2)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p ≤ q → (q : ℝ) ≤ y →
      (11 : ℝ) / 20 ≤ alpha q * Real.log q)
    (hthetaY : theta y ≤ (1017 : ℝ) / 1000 * y)
    (hthetaP : thetaBelow p ≤ (1017 : ℝ) / 1000 * p) : Master p y := by
  apply (master_iff_load_le_capacity (by omega : 1 ≤ p) hpy).mpr
  have h := low_ratio_strict_capacity hp hp241 hpy hy2 hmertens hthetaY hthetaP
  linarith

theorem thetaBelow_nonneg (p : ℕ) : 0 ≤ thetaBelow p := by
  apply Finset.sum_nonneg
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_primesBelow.mp hq).2.one_lt.le
  exact Real.log_nonneg hq1

/-- Soundness of the directed numerator tested by the base certificate.
All enclosures are displayed explicitly, so accepting an integer is not
confused with establishing its connection to the analytic quantities. -/
theorem directed_certificate_sound {p : ℕ} (hp : Nat.Prime p) {y D aLow aUpper
    logLow sumLow thetaUpper : ℝ} (hy : 0 ≤ y) (hD : 0 < D)
    (haLow : aLow ≤ D * alpha p) (haUpper : D * alpha p ≤ aUpper)
    (hlogLow : logLow ≤ D * Real.log p)
    (hsumLow : sumLow ≤ D * weightedPrimeSum p y)
    (hthetaUpper : D * thetaBelow p ≤ thetaUpper)
    (hsum0 : 0 ≤ sumLow)
    (hcert : 0 ≤ 11 * D * (D * (1 - roughCount p y) + y * aLow) +
      10 * logLow * sumLow - 10 * aUpper * thetaUpper) : Master p y := by
  have hL : 0 ≤ Real.log (p : ℝ) :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).le
  have hmulAlpha := mul_le_mul_of_nonneg_left haLow hy
  have hmulTransfer : logLow * sumLow ≤
      (D * Real.log p) * (D * weightedPrimeSum p y) :=
    mul_le_mul hlogLow hsumLow hsum0 (mul_nonneg hD.le hL)
  have hmulTheta : (D * alpha p) * (D * thetaBelow p) ≤ aUpper * thetaUpper :=
    mul_le_mul haUpper hthetaUpper (mul_nonneg hD.le (thetaBelow_nonneg p))
      (le_trans (mul_nonneg hD.le (alpha_nonneg p)) haUpper)
  have hmulAlpha' := mul_le_mul_of_nonneg_left hmulAlpha (by positivity : 0 ≤ 11 * D)
  have hscaled : 0 ≤ D ^ 2 *
      (11 * (1 - (roughCount p y : ℝ) + y * alpha p) +
        10 * Real.log p * weightedPrimeSum p y - 10 * alpha p * thetaBelow p) := by
    nlinarith
  have hinner : 0 ≤ 11 * (1 - (roughCount p y : ℝ) + y * alpha p) +
      10 * Real.log p * weightedPrimeSum p y - 10 * alpha p * thetaBelow p :=
    nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hscaled) (sq_pos_of_pos hD)
  unfold Master
  norm_num [orientationConstant]
  nlinarith

def directedNumerator (D y count aLow aUpper logLow sumLow thetaUpper : ℤ) : ℤ :=
  11 * D * (D * (1 - count) + y * aLow) + 10 * logLow * sumLow -
    10 * aUpper * thetaUpper

theorem integer_directed_certificate_sound {p n : ℕ} (hp : Nat.Prime p)
    {D aLow aUpper logLow sumLow thetaUpper : ℤ} (hD : 0 < D)
    (haLow : (aLow : ℝ) ≤ (D : ℝ) * alpha p)
    (haUpper : (D : ℝ) * alpha p ≤ aUpper)
    (hlogLow : (logLow : ℝ) ≤ (D : ℝ) * Real.log p)
    (hsumLow : (sumLow : ℝ) ≤ (D : ℝ) * weightedPrimeSum p n)
    (hthetaUpper : (D : ℝ) * thetaBelow p ≤ thetaUpper)
    (hsum0 : 0 ≤ sumLow)
    (hcert : 0 ≤ directedNumerator D n (roughCount p n) aLow aUpper
      logLow sumLow thetaUpper) : Master p n := by
  apply directed_certificate_sound hp (Nat.cast_nonneg n) (by exact_mod_cast hD)
    haLow haUpper hlogLow hsumLow hthetaUpper (by exact_mod_cast hsum0)
  unfold directedNumerator at hcert
  exact_mod_cast hcert

/-- The algebraic part of the Selberg argument. Its only counting estimate
is the displayed upper bound, and the required bound on the sieve loss is
shown separately as `hfraction`. -/
theorem selberg_excess_bound {p : ℕ} {y u L f A K R : ℝ}
    (hy : 0 < y) (hu : 0 < u) (hL : 0 < L) (hf0 : 0 ≤ f) (hf1 : f < 1)
    (halpha : alpha p * L ≤ A)
    (hfraction : u ^ 2 * f / (1 - f) ≤ K)
    (hselberg : (roughCount p y : ℝ) / y ≤
      alpha p / (1 - f) + R / (u ^ 2 * L)) :
    (u ^ 2 * L / y) * ((roughCount p y : ℝ) - y * alpha p) ≤ A * K + R := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hden : 0 < 1 - f := sub_pos.mpr hf1
  have hscale : 0 < u ^ 2 * L := mul_pos hu2 hL
  have hratio0 : 0 ≤ u ^ 2 * f / (1 - f) := by positivity
  have hA0 : 0 ≤ A := le_trans (mul_nonneg (alpha_nonneg p) hL.le) halpha
  have hprod := mul_le_mul halpha hfraction hratio0 hA0
  have hscaled := mul_le_mul_of_nonneg_left hselberg hscale.le
  have hid₁ : u ^ 2 * L * ((roughCount p y : ℝ) / y) - u ^ 2 * L * alpha p =
      (u ^ 2 * L / y) * ((roughCount p y : ℝ) - y * alpha p) := by
    field_simp
  have hid₂ : u ^ 2 * L * (alpha p / (1 - f) + R / (u ^ 2 * L)) -
      u ^ 2 * L * alpha p = (alpha p * L) * (u ^ 2 * f / (1 - f)) + R := by
    field_simp
    ring
  linarith

theorem uniform_tail_rational_margin :
    (4999 : ℝ) / 10000 - ((3 : ℝ) / 5 * ((301 : ℝ) / 500) + 1 / 10) =
      (387 : ℝ) / 10000 := by norm_num

theorem large_tail_rational_margin :
    ((14 : ℝ) / 25 / ((11 : ℝ) / 10) - 1 / 10000) -
      ((141 : ℝ) / 250 * ((81 : ℝ) / 98) + 1 / 25) =
      (15241 : ℝ) / 5390000 := by norm_num

/-- Convert normalized rough-count and transfer bounds into the master
inequality. This lemma is a proved arithmetic step, not an assertion that
the two input estimates hold in any particular region. -/
theorem master_of_scaled_bounds {p : ℕ} {y scale upper lower : ℝ}
    (hscale : 0 < scale) (hmargin : upper ≤ lower)
    (hrough : scale * ((roughCount p y : ℝ) - y * alpha p) ≤ upper)
    (htransfer : lower ≤ scale *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p)) : Master p y := by
  have hcompare : scale * ((roughCount p y : ℝ) - y * alpha p) ≤
      scale * (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := le_trans hrough (le_trans hmargin htransfer)
  have h := (mul_le_mul_iff_right₀ hscale).mp hcompare
  unfold Master
  linarith

/-- Uniform-tail arithmetic with the manuscript's explicit Selberg loss
and transferred-mass bounds. All still-needed estimates are premises. -/
theorem uniform_tail_master_from_estimates {p : ℕ} {y u f : ℝ}
    (hy : 0 < y) (hu : 0 < u) (hL : 0 < Real.log (p : ℝ))
    (hf0 : 0 ≤ f) (hf1 : f < 1)
    (halpha : alpha p * Real.log p ≤ (3 : ℝ) / 5)
    (hfraction : u ^ 2 * f / (1 - f) ≤ (301 : ℝ) / 500)
    (hselberg : (roughCount p y : ℝ) / y ≤
      alpha p / (1 - f) + (1 : ℝ) / 10 / (u ^ 2 * Real.log p))
    (htransfer : (4999 : ℝ) / 10000 ≤ (u ^ 2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p)) : Master p y := by
  apply master_of_scaled_bounds (by positivity) (by norm_num)
    (selberg_excess_bound hy hu hL hf0 hf1 halpha hfraction hselberg) htransfer

theorem large_tail_master_from_estimates {p : ℕ} {y u f : ℝ}
    (hy : 0 < y) (hu : 0 < u) (hL : 0 < Real.log (p : ℝ))
    (hf0 : 0 ≤ f) (hf1 : f < 1)
    (halpha : alpha p * Real.log p ≤ (141 : ℝ) / 250)
    (hfraction : u ^ 2 * f / (1 - f) ≤ (81 : ℝ) / 98)
    (hselberg : (roughCount p y : ℝ) / y ≤
      alpha p / (1 - f) + (1 : ℝ) / 25 / (u ^ 2 * Real.log p))
    (htransfer : (14 : ℝ) / 25 / ((11 : ℝ) / 10) - 1 / 10000 ≤
      (u ^ 2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p)) : Master p y := by
  apply master_of_scaled_bounds (by positivity) (by norm_num)
    (selberg_excess_bound hy hu hL hf0 hf1 halpha hfraction hselberg) htransfer

@[simp] theorem largerPrimes_self (p : ℕ) : largerPrimes p (p : ℝ) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqmem, hpq⟩ := Finset.mem_filter.mp hq
  have hqp := (mem_primesUpTo.mp hqmem).1
  simp only [Nat.floor_natCast] at hqp
  omega

theorem primeCount_at_prime {p : ℕ} (hp : Nat.Prime p) :
    primeCount (p : ℝ) = (primesBelow p).card + 1 := by
  simpa using primeCount_split hp (le_refl (p : ℝ))

/-- A lower Mertens estimate for each prime supplies a lower bound for the
actual weighted prime sum, with the endpoint convention proved explicitly. -/
theorem weightedPrimeSum_lower_from_mertens {p : ℕ} (hp : Nat.Prime p)
    {y a : ℝ} (hpy : (p : ℝ) ≤ y)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      a ≤ alpha q * Real.log q) :
    a / Real.log y * ((primeCount y : ℝ) - primeCount (p : ℝ)) ≤
      weightedPrimeSum p y := by
  have hy1 : 1 < y := lt_of_lt_of_le (by exact_mod_cast hp.one_lt) hpy
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hy0 : 0 ≤ y := le_of_lt (lt_trans zero_lt_one hy1)
  have hsum : (∑ _q ∈ largerPrimes p y, a / Real.log y) ≤ weightedPrimeSum p y := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqmem, hpq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqfloor, hqprime⟩ := mem_primesUpTo.mp hqmem
    have hqy : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hqfloor) (Nat.floor_le hy0)
    have hlogqy : Real.log (q : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast hqprime.pos) hqy
    apply (div_le_iff₀ hlogy).mpr
    exact le_trans (hmertens q hqprime hpq hqy)
      (mul_le_mul_of_nonneg_left hlogqy (alpha_nonneg q))
  have hcount : (primeCount y : ℝ) = (primesBelow p).card + 1 +
      (largerPrimes p y).card := by exact_mod_cast primeCount_split hp hpy
  have hpcount : (primeCount (p : ℝ) : ℝ) = (primesBelow p).card + 1 := by
    exact_mod_cast primeCount_at_prime hp
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [hcount, hpcount]
  convert hsum using 1
  ring

/-- The transferred-mass bound, derived from pointwise Mertens and the
displayed prime-count and Chebyshev estimates. -/
theorem scaled_transfer_lower_from_prime_estimates {p : ℕ} (hp : Nat.Prime p)
    {y u a bA bPi bTheta : ℝ} (hpy : (p : ℝ) ≤ y) (hu : 0 < u)
    (hlog : Real.log y = u * Real.log p) (ha : 0 ≤ a) (hbTheta : 0 ≤ bTheta)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      a ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ bPi * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ bA)
    (htheta : thetaBelow p ≤ bTheta * p) :
    a / orientationConstant -
      (a * bPi * u / orientationConstant + bA * bTheta * u ^ 2 / orientationConstant) *
        ((p : ℝ) / y) ≤
      (u ^ 2 * Real.log p / y) *
        (Real.log p / orientationConstant * weightedPrimeSum p y -
          alpha p / orientationConstant * thetaBelow p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogy : 0 < Real.log y := by rw [hlog]; positivity
  have hcount := sub_le_sub hpiY hpiP
  have hsum := le_trans (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ a / Real.log y))
    (weightedPrimeSum_lower_from_mertens hp hpy hmertens)
  have hsumScale := mul_le_mul_of_nonneg_left hsum
    (by unfold orientationConstant; positivity : 0 ≤
      (u ^ 2 * Real.log p / y) * (Real.log p / orientationConstant))
  have hid : (u ^ 2 * Real.log p / y) * (Real.log p / orientationConstant) *
      (a / Real.log y * (y / Real.log y - bPi * p / Real.log p)) =
      a / orientationConstant - a * bPi * u / orientationConstant * ((p : ℝ) / y) := by
    rw [hlog]
    field_simp
  rw [hid] at hsumScale
  have htheta₁ := mul_le_mul_of_nonneg_left htheta
    (mul_nonneg (alpha_nonneg p) hL.le)
  have htheta₂ := mul_le_mul_of_nonneg_right halpha (mul_nonneg hbTheta hp0.le)
  have hthetaProd : (alpha p * Real.log p) * thetaBelow p ≤ bA * (bTheta * p) :=
    le_trans htheta₁ htheta₂
  have hthetaScale := mul_le_mul_of_nonneg_left hthetaProd
    (by unfold orientationConstant; positivity : 0 ≤ u ^ 2 / (orientationConstant * y))
  have hidTheta₁ : u ^ 2 / (orientationConstant * y) *
      ((alpha p * Real.log p) * thetaBelow p) =
      (u ^ 2 * Real.log p / y) * (alpha p / orientationConstant * thetaBelow p) := by ring
  have hidTheta₂ : u ^ 2 / (orientationConstant * y) * (bA * (bTheta * p)) =
      bA * bTheta * u ^ 2 / orientationConstant * ((p : ℝ) / y) := by ring
  rw [hidTheta₁, hidTheta₂] at hthetaScale
  calc
    _ = (a / orientationConstant - a * bPi * u / orientationConstant * ((p : ℝ) / y)) -
        bA * bTheta * u ^ 2 / orientationConstant * ((p : ℝ) / y) := by ring
    _ ≤ (u ^ 2 * Real.log p / y) * (Real.log p / orientationConstant) * weightedPrimeSum p y -
        (u ^ 2 * Real.log p / y) * (alpha p / orientationConstant * thetaBelow p) :=
      sub_le_sub hsumScale hthetaScale
    _ = _ := by ring

/-- The elementary decay needed to control the missing small primes in a
tail. It follows from `log t ≤ t - 1`, with no derivative argument. -/
theorem normalized_square_decay {p y u : ℝ} {k : ℕ}
    (hp : 0 < p) (hy : 0 < y) (hk : 0 < k) (hu : (k : ℝ) ≤ u)
    (hlog : Real.log y = u * Real.log p) (hlogp : 2 ≤ (k : ℝ) * Real.log p) :
    u ^ 2 / y ≤ (k : ℝ) ^ 2 / p ^ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hu0 : 0 < u := lt_of_lt_of_le hkR hu
  have hratio := Real.log_le_sub_one_of_pos (div_pos hu0 hkR)
  have hratio' := mul_le_mul_of_nonneg_left hratio hkR.le
  have hid : (k : ℝ) * (u / k - 1) = u - k := by field_simp
  rw [hid] at hratio'
  have hprod := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hlogp)
  have hlogComp : 2 * Real.log (u / k) ≤ (u - k) * Real.log p := by
    have hscaled : (k : ℝ) * (2 * Real.log (u / k)) ≤
        (k : ℝ) * ((u - k) * Real.log p) := by nlinarith only [hratio', hprod]
    exact (mul_le_mul_iff_right₀ hkR).mp hscaled
  have hle : (u / k) ^ 2 ≤ y / p ^ k := by
    apply (Real.log_le_log_iff (sq_pos_of_pos (div_pos hu0 hkR))
      (div_pos hy (pow_pos hp k))).mp
    rw [Real.log_pow, Real.log_div (ne_of_gt hy) (ne_of_gt (pow_pos hp k)),
      Real.log_pow, hlog]
    norm_num
    nlinarith only [hlogComp]
  have hmul : u ^ 2 * p ^ k ≤ (k : ℝ) ^ 2 * y := by
    have hh := (div_le_div_iff₀ (sq_pos_of_pos hkR) (pow_pos hp k)).mp
      (by simpa [div_pow] using hle)
    nlinarith only [hh]
  exact (div_le_div_iff₀ hy (pow_pos hp k)).mpr hmul

theorem log_lower_half {p : ℝ} (hp : 2 ≤ p) : (1 : ℝ) / 2 ≤ Real.log p := by
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp
  norm_num at htwo
  linarith

theorem uniform_tail_endpoint_error {p y u : ℝ} (hp : 241 ≤ p) (hy : 0 < y)
    (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p) :
    u ^ 2 * p / y ≤ (1 : ℝ) / 10000 := by
  have hp0 : 0 < p := by linarith
  have hhalf := log_lower_half (by linarith : 2 ≤ p)
  have hdecay := normalized_square_decay (k := 15) hp0 hy (by decide) (by simpa using hu)
    hlog (by norm_num; linarith)
  have hscaled := mul_le_mul_of_nonneg_right hdecay hp0.le
  norm_num only [Nat.cast_ofNat] at hscaled
  have hid : ((225 : ℝ) / p ^ 15) * p = 225 / p ^ 14 := by field_simp
  rw [hid] at hscaled
  have hpow : (241 : ℝ) ^ 14 ≤ p ^ 14 := pow_le_pow_left₀ (by norm_num) hp 14
  have hbound := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 225)
    (by norm_num : (0 : ℝ) < 241 ^ 14) hpow
  have hnum : (225 : ℝ) / 241 ^ 14 ≤ 1 / 10000 := by norm_num
  calc
    u ^ 2 * p / y = (u ^ 2 / y) * p := by ring
    _ ≤ 225 / p ^ 14 := hscaled
    _ ≤ 225 / 241 ^ 14 := hbound
    _ ≤ 1 / 10000 := hnum

theorem large_tail_endpoint_error {p y u : ℝ} (hp : 100000000 ≤ p) (hy : 0 < y)
    (hu : 9 ≤ u) (hlog : Real.log y = u * Real.log p) :
    u ^ 2 * p / y ≤ (1 : ℝ) / 10000 := by
  have hp0 : 0 < p := by linarith
  have hhalf := log_lower_half (by linarith : 2 ≤ p)
  have hdecay := normalized_square_decay (k := 9) hp0 hy (by decide) (by simpa using hu)
    hlog (by norm_num; linarith)
  have hscaled := mul_le_mul_of_nonneg_right hdecay hp0.le
  norm_num only [Nat.cast_ofNat] at hscaled
  have hid : ((81 : ℝ) / p ^ 9) * p = 81 / p ^ 8 := by field_simp
  rw [hid] at hscaled
  have hpow : (100000000 : ℝ) ^ 8 ≤ p ^ 8 := pow_le_pow_left₀ (by norm_num) hp 8
  have hbound := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 81)
    (by norm_num : (0 : ℝ) < 100000000 ^ 8) hpow
  have hnum : (81 : ℝ) / 100000000 ^ 8 ≤ 1 / 10000 := by norm_num
  calc
    u ^ 2 * p / y = (u ^ 2 / y) * p := by ring
    _ ≤ 81 / p ^ 8 := hscaled
    _ ≤ 81 / 100000000 ^ 8 := hbound
    _ ≤ 1 / 10000 := hnum

theorem uniform_tail_transfer_from_prime_estimates {p : ℕ}
    (hp : Nat.Prime p) (hp241 : 241 ≤ p) {y u : ℝ}
    (hpy : (p : ℝ) ≤ y) (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (11 : ℝ) / 20 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (3 : ℝ) / 5)
    (htheta : thetaBelow p ≤ (1017 : ℝ) / 1000 * p) :
    (4999 : ℝ) / 10000 ≤ (u ^ 2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have htransfer := scaled_transfer_lower_from_prime_estimates hp hpy (by linarith : 0 < u)
    hlog (by norm_num : (0 : ℝ) ≤ 11 / 20) (by norm_num : (0 : ℝ) ≤ 1017 / 1000)
    hmertens hpiY hpiP halpha htheta
  have herror := uniform_tail_endpoint_error (p := (p : ℝ))
    (by exact_mod_cast hp241) hy0 hu hlog
  have herror' : u ^ 2 * ((p : ℝ) / y) ≤ (1 : ℝ) / 10000 := by
    simpa only [mul_div_assoc] using herror
  have huSq : 2 * u ≤ u ^ 2 := by nlinarith only [hu]
  have hcoeff : (11 : ℝ) / 20 * (157 / 125) * u / orientationConstant +
      (3 : ℝ) / 5 * (1017 / 1000) * u ^ 2 / orientationConstant ≤ u ^ 2 := by
    norm_num [orientationConstant]
    nlinarith only [huSq, sq_nonneg u]
  have hmul := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hp0.le hy0.le)
  norm_num [orientationConstant] at htransfer hmul ⊢
  linarith only [htransfer, hmul, herror']

theorem large_tail_transfer_from_prime_estimates {p : ℕ}
    (hp : Nat.Prime p) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hpy : (p : ℝ) ≤ y) (hu : 9 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (14 : ℝ) / 25 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (141 : ℝ) / 250)
    (htheta : thetaBelow p ≤ (1017 : ℝ) / 1000 * p) :
    (14 : ℝ) / 25 / ((11 : ℝ) / 10) - 1 / 10000 ≤ (u ^ 2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have htransfer := scaled_transfer_lower_from_prime_estimates hp hpy (by linarith : 0 < u)
    hlog (by norm_num : (0 : ℝ) ≤ 14 / 25) (by norm_num : (0 : ℝ) ≤ 1017 / 1000)
    hmertens hpiY hpiP halpha htheta
  have herror := large_tail_endpoint_error (p := (p : ℝ))
    (by exact_mod_cast hpT) hy0 hu hlog
  have herror' : u ^ 2 * ((p : ℝ) / y) ≤ (1 : ℝ) / 10000 := by
    simpa only [mul_div_assoc] using herror
  have huSq : 2 * u ≤ u ^ 2 := by nlinarith only [hu]
  have hcoeff : (14 : ℝ) / 25 * (157 / 125) * u / orientationConstant +
      (141 : ℝ) / 250 * (1017 / 1000) * u ^ 2 / orientationConstant ≤ u ^ 2 := by
    norm_num [orientationConstant]
    nlinarith only [huSq, sq_nonneg u]
  have hmul := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hp0.le hy0.le)
  norm_num [orientationConstant] at htransfer hmul ⊢
  linarith only [htransfer, hmul, herror']

theorem log_fifteen_lt : Real.log (15 : ℝ) < 11 / 4 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 4) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

theorem exp_negative_eight_fifteenths_lt : Real.exp (-(8 : ℝ) / 15) < 3 / 5 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 15) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [show (-(8 : ℝ) / 15) = -(8 / 15) by ring, Real.exp_neg]
  rw [inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
  linarith

/-- The manuscript's explicit logarithmic upper bound on the sieve loss
implies the stated rational loss bound uniformly for `u ≥ 15`. -/
theorem uniform_sieve_fraction_bound {u f : ℝ} (hu : 15 ≤ u) (hf : 0 < f)
    (hlogf : Real.log f ≤ (3931 : ℝ) / 500 - u + (2 : ℝ) / 5 * Real.log u) :
    f < 1 ∧ u ^ 2 * f / (1 - f) ≤ (301 : ℝ) / 500 := by
  have hu0 : 0 < u := by linarith
  have hratio := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 15)
  rw [Real.log_div (ne_of_gt hu0) (by norm_num)] at hratio
  have hlog15 := log_fifteen_lt
  have hbound : Real.log (u ^ 2 * f) ≤ -(8 : ℝ) / 15 := by
    rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hu0)) (ne_of_gt hf), Real.log_pow]
    norm_num
    linarith
  have huf : u ^ 2 * f < (3 : ℝ) / 5 :=
    lt_of_le_of_lt ((Real.log_le_iff_le_exp (by positivity)).mp hbound)
      exp_negative_eight_fifteenths_lt
  have huSq : (225 : ℝ) ≤ u ^ 2 := by nlinarith
  have h225 := mul_le_mul_of_nonneg_right huSq hf.le
  have hfsmall : f < (1 : ℝ) / 375 := by nlinarith
  have hf1 : f < 1 := by linarith
  refine ⟨hf1, (div_le_iff₀ (sub_pos.mpr hf1)).mpr ?_⟩
  nlinarith

theorem log_nine_lt : Real.log (9 : ℝ) < 11 / 5 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 5) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

theorem log_ninety_nine_lt : Real.log (99 : ℝ) < 23 / 5 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 5) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

/-- A rationally weakened form of the large-prime logarithmic sieve-loss
estimate suffices for the exact factor `81/98`. -/
theorem large_sieve_fraction_bound {u f : ℝ} (hu : 9 ≤ u) (hf : 0 < f)
    (hlogf : Real.log f ≤ -(23 : ℝ) / 20 * u +
      (1 : ℝ) / 16 * (13 / 8 + 2 * Real.log u + 3 * (73 / 25)) +
      (1017 : ℝ) / 1000 * (949 / 200)) :
    f < 1 ∧ u ^ 2 * f / (1 - f) ≤ (81 : ℝ) / 98 := by
  have hu0 : 0 < u := by linarith
  have hratio := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 9)
  rw [Real.log_div (ne_of_gt hu0) (by norm_num)] at hratio
  have hlog9 := log_nine_lt
  have hbound : Real.log (u ^ 2 * f) ≤ 2 * Real.log 9 - (23 : ℝ) / 5 := by
    rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hu0)) (ne_of_gt hf), Real.log_pow]
    norm_num
    linarith
  have hlog99 := log_ninety_nine_lt
  have huf : u ^ 2 * f ≤ (81 : ℝ) / 99 := by
    apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_div (by norm_num) (by norm_num),
      show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have huSq : (81 : ℝ) ≤ u ^ 2 := by nlinarith
  have h81 := mul_le_mul_of_nonneg_right huSq hf.le
  have hfsmall : f ≤ (1 : ℝ) / 99 := by nlinarith
  have hf1 : f < 1 := by linarith
  refine ⟨hf1, (div_le_iff₀ (sub_pos.mpr hf1)).mpr ?_⟩
  nlinarith

/-- The uniform tail assembled from explicitly stated prime and sieve
inputs. In particular neither the master inequality nor its transferred-
mass side is an input to this theorem. -/
theorem uniform_tail_master_from_prime_and_sieve_estimates {p : ℕ}
    (hp : Nat.Prime p) (hp241 : 241 ≤ p) {y u f : ℝ}
    (hpy : (p : ℝ) ≤ y) (hu : 15 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (11 : ℝ) / 20 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (3 : ℝ) / 5)
    (htheta : thetaBelow p ≤ (1017 : ℝ) / 1000 * p)
    (hf : 0 < f)
    (hlogf : Real.log f ≤ (3931 : ℝ) / 500 - u + (2 : ℝ) / 5 * Real.log u)
    (hselberg : (roughCount p y : ℝ) / y ≤
      alpha p / (1 - f) + (1 : ℝ) / 10 / (u ^ 2 * Real.log p)) : Master p y := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨hf1, hfraction⟩ := uniform_sieve_fraction_bound hu hf hlogf
  exact uniform_tail_master_from_estimates hy0 (by linarith) hL hf.le hf1 halpha
    hfraction hselberg
    (uniform_tail_transfer_from_prime_estimates hp hp241 hpy hu hlog hmertens hpiY hpiP halpha htheta)

/-- The sharper large-prime tail, again with the prime and sieve estimates
as explicit premises rather than hidden assumptions. -/
theorem large_tail_master_from_prime_and_sieve_estimates {p : ℕ}
    (hp : Nat.Prime p) (hpT : 100000000 ≤ p) {y u f : ℝ}
    (hpy : (p : ℝ) ≤ y) (hu : 9 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (14 : ℝ) / 25 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (141 : ℝ) / 250)
    (htheta : thetaBelow p ≤ (1017 : ℝ) / 1000 * p)
    (hf : 0 < f)
    (hlogf : Real.log f ≤ -(23 : ℝ) / 20 * u +
      (1 : ℝ) / 16 * (13 / 8 + 2 * Real.log u + 3 * (73 / 25)) +
      (1017 : ℝ) / 1000 * (949 / 200))
    (hselberg : (roughCount p y : ℝ) / y ≤
      alpha p / (1 - f) + (1 : ℝ) / 25 / (u ^ 2 * Real.log p)) : Master p y := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨hf1, hfraction⟩ := large_sieve_fraction_bound hu hf hlogf
  exact large_tail_master_from_estimates hy0 (by linarith) hL hf.le hf1 halpha
    hfraction hselberg
    (large_tail_transfer_from_prime_estimates hp hpT hpy hu hlog hmertens hpiY hpiP halpha htheta)

theorem power_le_iff_le_log_ratio {p : ℕ} (hp : Nat.Prime p) {y : ℝ}
    (hy : 0 < y) (k : ℕ) :
    (p : ℝ) ^ k ≤ y ↔ (k : ℝ) ≤ Real.log y / Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [le_div_iff₀ hL, ← Real.log_pow]
  exact (Real.log_le_log_iff (pow_pos hp0 k) hy).symm

theorem log_lower_one {p : ℝ} (hp : 4 ≤ p) : 1 ≤ Real.log p := by
  have hhalf := log_lower_half (p := 2) (by norm_num)
  have hfour : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  exact le_trans hfour (Real.log_le_log (by norm_num) hp)

/-- The endpoint error bound used by the middle range already holds for
`u ≥ 2` when the prime is at least `10^8`. -/
theorem middle_endpoint_error {p y u : ℝ} (hp : 100000000 ≤ p) (hy : 0 < y)
    (hu : 2 ≤ u) (hlog : Real.log y = u * Real.log p) :
    u ^ 2 * p / y ≤ (1 : ℝ) / 10000 := by
  have hp0 : 0 < p := by linarith
  have hlogp := log_lower_one (by linarith : 4 ≤ p)
  have hdecay := normalized_square_decay (k := 2) hp0 hy (by decide) (by simpa using hu)
    hlog (by norm_num; linarith)
  have hscaled := mul_le_mul_of_nonneg_right hdecay hp0.le
  norm_num only [Nat.cast_ofNat] at hscaled
  have hid : ((4 : ℝ) / p ^ 2) * p = 4 / p := by field_simp
  rw [hid] at hscaled
  have hbound := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) < 100000000) hp
  have hnum : (4 : ℝ) / 100000000 ≤ 1 / 10000 := by norm_num
  calc
    u ^ 2 * p / y = (u ^ 2 / y) * p := by ring
    _ ≤ 4 / p := hscaled
    _ ≤ 4 / 100000000 := hbound
    _ ≤ 1 / 10000 := hnum

theorem middle_transfer_from_prime_estimates {p : ℕ}
    (hp : Nat.Prime p) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hpy : (p : ℝ) ≤ y) (hu : 2 ≤ u) (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (14 : ℝ) / 25 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (141 : ℝ) / 250)
    (htheta : thetaBelow p ≤ (1017 : ℝ) / 1000 * p) :
    (14 : ℝ) / 25 / ((11 : ℝ) / 10) - 1 / 10000 ≤ (u ^ 2 * Real.log p / y) *
      (Real.log p / orientationConstant * weightedPrimeSum p y -
        alpha p / orientationConstant * thetaBelow p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have htransfer := scaled_transfer_lower_from_prime_estimates hp hpy (by linarith : 0 < u)
    hlog (by norm_num : (0 : ℝ) ≤ 14 / 25) (by norm_num : (0 : ℝ) ≤ 1017 / 1000)
    hmertens hpiY hpiP halpha htheta
  have herror := middle_endpoint_error (p := (p : ℝ))
    (by exact_mod_cast hpT) hy0 hu hlog
  have herror' : u ^ 2 * ((p : ℝ) / y) ≤ (1 : ℝ) / 10000 := by
    simpa only [mul_div_assoc] using herror
  have huSq : 2 * u ≤ u ^ 2 := by nlinarith only [hu]
  have hcoeff : (14 : ℝ) / 25 * (157 / 125) * u / orientationConstant +
      (141 : ℝ) / 250 * (1017 / 1000) * u ^ 2 / orientationConstant ≤ u ^ 2 := by
    norm_num [orientationConstant]
    nlinarith only [huSq, sq_nonneg u]
  have hmul := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hp0.le hy0.le)
  norm_num [orientationConstant] at htransfer hmul ⊢
  linarith only [htransfer, hmul, herror']

noncomputable def middleAlphaLower : ℝ :=
  (2807 : ℝ) / 5000 * (1 - 1 / (2 * ((92 : ℝ) / 5) ^ 2))

theorem middle_first_rational_margin :
    (3 : ℝ) ^ 2 * ((71 : ℝ) / 125 - middleAlphaLower) <
      (14 : ℝ) / 25 / ((11 : ℝ) / 10) - 1 / 10000 := by
  norm_num [middleAlphaLower]

theorem middle_second_rational_margin :
    (9 : ℝ) ^ 2 * ((5663 : ℝ) / 10000 - middleAlphaLower) <
      (14 : ℝ) / 25 / ((11 : ℝ) / 10) - 1 / 10000 := by
  norm_num [middleAlphaLower]

theorem rough_density_excess_bound {p : ℕ} {y u R A : ℝ} (hy : 0 < y)
    (hrough : Real.log p * (roughCount p y : ℝ) / y ≤ R)
    (halpha : A ≤ alpha p * Real.log p) :
    (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) ≤
      u ^ 2 * (R - A) := by
  have hrough' := mul_le_mul_of_nonneg_left hrough (sq_nonneg u)
  have halpha' := mul_le_mul_of_nonneg_left halpha (sq_nonneg u)
  have hid : (u ^ 2 * Real.log p / y) * ((roughCount p y : ℝ) - y * alpha p) =
      u ^ 2 * (Real.log p * (roughCount p y : ℝ) / y) -
        u ^ 2 * (alpha p * Real.log p) := by field_simp
  calc
    _ = _ := hid
    _ ≤ u ^ 2 * R - u ^ 2 * A := sub_le_sub hrough' halpha'
    _ = _ := by ring

/-- Middle-region feasibility from the two precise refined rough-number
estimates. The Buchstab/refined sieve estimates themselves remain premises. -/
theorem middle_master_from_prime_and_rough_estimates {p : ℕ}
    (hp : Nat.Prime p) (hpT : 100000000 ≤ p) {y u : ℝ}
    (hpy : (p : ℝ) ≤ y) (hu2 : 2 ≤ u) (hu9 : u ≤ 9)
    (hlog : Real.log y = u * Real.log p)
    (hmertens : ∀ q : ℕ, Nat.Prime q → p < q → (q : ℝ) ≤ y →
      (14 : ℝ) / 25 ≤ alpha q * Real.log q)
    (hpiY : y / Real.log y ≤ primeCount y)
    (hpiP : (primeCount (p : ℝ) : ℝ) ≤ (157 : ℝ) / 125 * p / Real.log p)
    (halpha : alpha p * Real.log p ≤ (141 : ℝ) / 250)
    (halphaLower : middleAlphaLower ≤ alpha p * Real.log p)
    (htheta : thetaBelow p ≤ (1017 : ℝ) / 1000 * p)
    (hroughFirst : u ≤ 3 → Real.log p * (roughCount p y : ℝ) / y ≤ (71 : ℝ) / 125)
    (hroughSecond : 3 ≤ u → Real.log p * (roughCount p y : ℝ) / y ≤ (5663 : ℝ) / 10000) :
    Master p y := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := by linarith
  have htransfer := middle_transfer_from_prime_estimates hp hpT hpy hu2 hlog hmertens
    hpiY hpiP halpha htheta
  by_cases hu3 : u ≤ 3
  · have hbound := rough_density_excess_bound (u := u) hy0 (hroughFirst hu3) halphaLower
    have huSq : u ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith only [hu2, hu3]
    have hmul := mul_le_mul_of_nonneg_right huSq
      (by norm_num [middleAlphaLower] : 0 ≤ (71 : ℝ) / 125 - middleAlphaLower)
    exact master_of_scaled_bounds (by positivity) (le_trans hmul middle_first_rational_margin.le)
      hbound htransfer
  · have hbound := rough_density_excess_bound (u := u) hy0 (hroughSecond (by linarith)) halphaLower
    have huSq : u ^ 2 ≤ (9 : ℝ) ^ 2 := by nlinarith only [hu2, hu9]
    have hmul := mul_le_mul_of_nonneg_right huSq
      (by norm_num [middleAlphaLower] : 0 ≤ (5663 : ℝ) / 10000 - middleAlphaLower)
    exact master_of_scaled_bounds (by positivity) (le_trans hmul middle_second_rational_margin.le)
      hbound htransfer

@[simp] theorem roughCount_natFloor (p : ℕ) (y : ℝ) :
    roughCount p (⌊y⌋₊ : ℝ) = roughCount p y := by
  simp [roughCount]

@[simp] theorem weightedPrimeSum_natFloor (p : ℕ) (y : ℝ) :
    weightedPrimeSum p (⌊y⌋₊ : ℝ) = weightedPrimeSum p y := by
  simp [weightedPrimeSum, largerPrimes]

/-- Integer verification is sufficient because only the linear term changes
between an integer and the next integer. -/
theorem master_of_natFloor {p : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h : Master p (⌊y⌋₊ : ℝ)) : Master p y := by
  have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le hy) (alpha_nonneg p)
  unfold Master at h ⊢
  rw [roughCount_natFloor, weightedPrimeSum_natFloor] at h
  linarith

theorem master_real_of_integer
    (h : ∀ p n : ℕ, Nat.Prime p → p ≤ n → Master p n)
    {p : ℕ} (hp : Nat.Prime p) {y : ℝ} (hpy : (p : ℝ) ≤ y) :
    Master p y := by
  have hy : 0 ≤ y := le_trans (Nat.cast_nonneg p) hpy
  apply master_of_natFloor hy
  apply h p ⌊y⌋₊ hp
  exact (Nat.le_floor_iff hy).mpr hpy

end Arratia.Arithmetic
