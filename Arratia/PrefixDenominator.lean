module

public import Arratia.PrefixAtoms
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# A common denominator for the finite prefix law

For each exact coordinate q, the product jq divides the cutoff LCM.
When a prime p greater than q divides j, write j = kp. Both kp and kq
are at most the cutoff. The coprimality of p and q then gives kpq as
a divisor of the LCM. A second use of coprimality combines all exact
coordinates, retaining the common factor j only once.
-/

namespace Arratia.Geometric
open Arithmetic Hall Prefix
open scoped ENNReal BigOperators

private theorem common_factor {k a b Q : ℕ} (hk : 0 < k) (hab : Nat.Coprime a b)
    (ha : k*a ∣ Q) (hb : k*b ∣ Q) : k*(a*b) ∣ Q := by
  obtain ⟨r,hr⟩ := dvd_trans (Nat.dvd_mul_right k a) ha
  rw [hr] at ha hb ⊢
  apply Nat.mul_dvd_mul_left
  exact hab.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mul_dvd_mul_left hk ha)
    (Nat.dvd_of_mul_dvd_mul_left hk hb)

private theorem fixed_prime {n j q : ℕ} (hq : q ∈ fixedPrimes n j) : q.Prime :=
  (mem_primesUpTo.mp (Finset.mem_filter.mp hq).1).2

/-- Each exact prime coordinate contributes one extra prime factor. -/
theorem fixed_mul_dvd {n j q : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (hq : q ∈ fixedPrimes n j) : j*q ∣ cutoffLCM n := by
  have hprime := fixed_prime hq
  rcases (Finset.mem_filter.mp hq).2 with hlt|hsmall
  · have hs : q < j.primeFactorsList.toFinset.sup id := by
      exact (lt_max_iff.mp hlt).resolve_left (not_lt.mpr hprime.one_le)
    obtain ⟨p,hp,hqp⟩ := Finset.lt_sup_iff.mp hs
    change q < p at hqp
    have hmem := List.mem_toFinset.mp hp
    have hp' := Nat.prime_of_mem_primeFactorsList hmem
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactorsList hmem
    rw [mul_comm] at hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [hk] at hj)
    have hkp : k*p ≤ n := hk ▸ hjn
    have hkq := (Nat.mul_le_mul_left k hqp.le).trans hkp
    rw [hk,mul_assoc]
    exact common_factor hk0 ((Nat.coprime_primes hp' hprime).mpr hqp.ne')
      (dvd_cutoffLCM (Nat.mul_pos hk0 hp'.pos) hkp)
      (dvd_cutoffLCM (Nat.mul_pos hk0 hprime.pos) hkq)
  rw [mul_comm]
  exact dvd_cutoffLCM (Nat.mul_pos hprime.pos hj) ((Nat.le_div_iff_mul_le hj).mp hsmall)

private theorem coprime_many {q : ℕ} (s : Finset ℕ)
    (h : ∀ p ∈ s, Nat.Coprime q p) : Nat.Coprime q (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (h p (Finset.mem_insert_self _ _)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

/-- The whole denominator before cancellation already divides the cutoff LCM. -/
theorem prefix_raw_denominator_dvd {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    j * (∏ q ∈ fixedPrimes n j, q) ∣ cutoffLCM n := by
  suffices ∀ s ⊆ fixedPrimes n j, j * (∏ q ∈ s, q) ∣ cutoffLCM n from
    this _ Finset.Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using dvd_cutoffLCM hj hjn
  | @insert q s hq ih =>
    intro hs
    have hmem := hs (Finset.mem_insert_self _ _)
    have hsub : s ⊆ fixedPrimes n j := fun p hp => hs (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq]
    refine common_factor hj (coprime_many s ?_) (fixed_mul_dvd hj hjn hmem) (ih hsub)
    intro p hp
    exact (Nat.coprime_primes (fixed_prime hmem) (fixed_prime (hsub hp))).mpr
      (fun he => hq (he.symm ▸ hp))

/-- A rational form of the finite prefix law on the interval 1 through n. -/
def prefixRational (n j : ℕ) : ℚ :=
  ((∏ q ∈ fixedPrimes n j, (q-1) : ℕ) : ℚ) /
    ((j * (∏ q ∈ fixedPrimes n j, q) : ℕ) : ℚ)

theorem prefixRational_cast (n j : ℕ) : (prefixRational n j : ℝ) = prefixMass n j := by
  unfold prefixRational prefixMass
  push_cast
  rw [div_mul_eq_div_div_swap, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hp := fixed_prime hq
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

theorem prefixRational_den_dvd {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    (prefixRational n j).den ∣ cutoffLCM n := by
  refine dvd_trans ?_ (prefix_raw_denominator_dvd hj hjn)
  have h := Rat.den_dvd (↑(∏ q ∈ fixedPrimes n j, (q-1) : ℕ))
    (↑(j * (∏ q ∈ fixedPrimes n j, q) : ℕ))
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

/-- Clearing the prefix mass by the cutoff LCM gives a natural number. -/
theorem prefixMass_scaled {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ∃ a : ℕ, (cutoffLCM n : ℝ) * prefixMass n j = a := by
  obtain ⟨k,hk⟩ := prefix_raw_denominator_dvd hj hjn
  refine ⟨k * (∏ q ∈ fixedPrimes n j, (q-1)), ?_⟩
  have hpos : 0 < j * (∏ q ∈ fixedPrimes n j, q) :=
    Nat.mul_pos hj (Finset.prod_pos fun _ hq => (fixed_prime hq).pos)
  rw [← prefixRational_cast, prefixRational, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, hk, Nat.cast_mul _ k, Nat.cast_mul k _]
  have hne : ((j * (∏ q ∈ fixedPrimes n j, q) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The exact finite source atom has denominator dividing the cutoff LCM.
The same denominator also clears the uniform target capacity. -/
theorem finiteSource_denominator {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    n ∣ cutoffLCM n ∧ (prefixRational n j).den ∣ cutoffLCM n ∧
    ((sourceLaw n).map (finiteSource n)) j = ENNReal.ofReal (prefixRational n j : ℝ) ∧
    ∃ a : ℕ, (cutoffLCM n : ℝ≥0∞) * ((sourceLaw n).map (finiteSource n)) j = a := by
  refine ⟨dvd_cutoffLCM (hj.trans_le hjn) le_rfl, prefixRational_den_dvd hj hjn, ?_, ?_⟩
  · rw [prefixRational_cast, finiteSource_apply hj hjn]
  obtain ⟨a,ha⟩ := prefixMass_scaled hj hjn
  refine ⟨a,?_⟩
  rw [finiteSource_apply hj hjn, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),ha,ENNReal.ofReal_natCast]

end Arratia.Geometric
