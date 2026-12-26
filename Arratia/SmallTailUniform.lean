module

public import Arratia.SmallTail
public import Arratia.SmallPrimes

@[expose] public section

/-!
# An unconditional terminal range for every prime

A polynomial multiple of 4 raised to the number of smaller primes is an
explicit terminal threshold. Only finitely many integer arguments remain
for each individual prime. The proof uses elementary counting, with no
global asymptotic estimates and no external certificate.
-/

namespace Arratia.SmallTail

open Arratia.Arithmetic

/-- A lower bound for the number of primes on any dyadic scale. -/
theorem count_lower_general {M k : ℕ} (hM : 2 ≤ M) (hM' : M ≤ 2^k) :
    M ≤ 3 * k * (primesUpTo M).card := by
  let n := M / 2
  have hn : 0 < n := by unfold n; omega
  have h2n : 2*n ≤ M := by unfold n; omega
  have hc : (primesUpTo (2*n)).card ≤ (primesUpTo M).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq1,hq2⟩ := mem_primesUpTo.mp hq
    exact mem_primesUpTo.mpr ⟨hq1.trans h2n,hq2⟩
  have hpow : 2^n ≤ (2:ℕ)^(k * (primesUpTo (2*n)).card) := by
    rw [pow_mul]
    exact (two_pow_le_centralBinom n).trans
      ((centralBinom_le_pow_primeCount hn).trans
        (Nat.pow_le_pow_left (h2n.trans hM') _))
  have hnle := (pow_le_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).mp hpow
  have hM3 : M ≤ 3*n := by unfold n; omega
  rw [mul_assoc]
  exact hM3.trans (Nat.mul_le_mul_left 3 (hnle.trans (Nat.mul_le_mul_left k hc)))

theorem weighted_lower_general {p B k : ℕ} {y : ℝ} (hB : 2 ≤ B^2)
    (hB' : B^2 ≤ 2^k) (hy : (B:ℝ)^2 ≤ y) :
    (B:ℝ) ≤ 6 * k * (weightedPrimeSum p y + p) := by
  have hcard : ((primesUpTo (B^2)).card : ℝ) ≤
      2 * B * (weightedPrimeSum p y + p) := by
    calc
      _ = (∑ _q ∈ primesUpTo (B^2), (1:ℝ)) := by simp
      _ ≤ ∑ q ∈ primesUpTo (B^2), 2 * B * alpha q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqB, hprime⟩ := mem_primesUpTo.mp hq
        exact alpha_lower_uniform hprime hqB
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (alpha_sum_le (by simpa using hy)) (by positivity)
  have hc : (B:ℝ)^2 ≤ 3 * (k:ℝ) * ((primesUpTo (B^2)).card : ℝ) := by
    exact_mod_cast count_lower_general hB hB'
  have hBpos : 0 < B := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hB
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < B by exact_mod_cast hBpos)
  linarith only [hc, mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg k)]

/-- It suffices to find B and k satisfying three pure integer inequalities. -/
theorem master_of_general_margin {p B k : ℕ} (hp : 4 ≤ p) {y : ℝ} (hy : (B:ℝ)^2 ≤ y)
    (hk : 0 < k) (hB : 2 ≤ B^2) (hB' : B^2 ≤ 2^k)
    (hm : 8 * k * (2 ^ (primesBelow p).card + p ^ 2 + p) ≤ B) :
    Master p y := by
  have hws := weighted_lower_general (p := p) hB hB' hy
  have hm' : (8:ℝ) * k * (2 ^ (primesBelow p).card + (p:ℝ) ^ 2 + p) ≤ B := by
    exact_mod_cast hm
  have hsimple : 8 * (2 ^ (primesBelow p).card + (p:ℝ) ^ 2 + p) ≤
      6 * (weightedPrimeSum p y + p) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
    linarith only [hws,hm']
  have hlog := log_lower_one (by exact_mod_cast hp : (4:ℝ) ≤ p)
  have htr : (3:ℝ)/4 * weightedPrimeSum p y ≤
      Real.log p / orientationConstant * weightedPrimeSum p y := by
    apply mul_le_mul_of_nonneg_right _ (weightedPrimeSum_nonneg p y)
    norm_num [orientationConstant]
    linarith
  have htheta : alpha p / orientationConstant * thetaBelow p ≤ (p:ℝ)^2 := by
    apply le_trans _ (thetaBelow_le_square p)
    exact mul_le_of_le_one_left (thetaBelow_nonneg p)
      (by norm_num [orientationConstant]; linarith [alpha_le_one p])
  have hrough := (abs_le.mp (roughCount_abs_error p ((sq_nonneg _).trans hy))).2
  unfold Master
  linarith only [hsimple, htr, htheta, hrough, Nat.cast_nonneg (α := ℝ) p]

/-- Explicit integer threshold bounding the residual argument at a fixed prime. -/
def terminalRoot (p : ℕ) : ℕ :=
  128 * p * (2 ^ (primesBelow p).card + p ^ 2 + p)

def terminal (p : ℕ) : ℕ := terminalRoot p ^ 2

theorem terminal_ge_two {p : ℕ} (hp : 4 ≤ p) : 2 ≤ terminal p := by
  have hh : 2 ≤ terminalRoot p := by
    apply le_trans (b := 128*p) (by omega)
    unfold terminalRoot
    exact Nat.le_mul_of_pos_right _
      (Nat.add_pos_right _ (show 0 < p by omega))
  unfold terminal
  exact le_trans (by norm_num : 2 ≤ 2^2) (Nat.pow_le_pow_left hh _)

theorem terminal_le {p : ℕ} (hp : 4 ≤ p) : terminal p ≤ 2^(16*p) := by
  have hcard : (primesBelow p).card ≤ p := by
    simpa [primesBelow] using (Finset.card_filter_le (Finset.range p) Nat.Prime)
  have htwo : 2^(primesBelow p).card ≤ (2:ℕ)^(p*2) :=
    pow_le_pow_right' (by decide) (by omega)
  have hone := p.lt_two_pow_self.le
  have hsq : p^2 ≤ (2:ℕ)^(p*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hone _
  have hsingle : p ≤ (2:ℕ)^(p*2) := hone.trans (pow_le_pow_right' (by decide) (by omega))
  have hsum : 2 ^ (primesBelow p).card + p ^ 2 + p ≤ (2:ℕ)^2 * 2^(p*2) := by omega
  have hroot : terminalRoot p ≤ 2^(7 + p + (2 + p*2)) := by
    rw [pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 128 hone) hsum
  unfold terminal
  apply (Nat.pow_le_pow_left hroot 2).trans
  rw [← pow_mul]
  exact pow_le_pow_right' (by decide) (by omega)

/-- Every threshold p≥4 has an elementary unconditional infinite tail. -/
theorem master_terminal {p : ℕ} (hp : 4 ≤ p) {y : ℝ} (hy : (terminal p:ℝ) ≤ y) :
    Master p y := by
  apply master_of_general_margin (B := terminalRoot p) (k := 16*p) hp
    _ (by omega) (terminal_ge_two hp) (terminal_le hp)
  · unfold terminalRoot
    rw [← mul_assoc]
    norm_num
  · simpa only [terminal, Nat.cast_pow] using hy

/-- For any given prime the infinite master family is equivalent to checking a
finite interval of integer arguments. This is still a family over all primes. -/
theorem master_iff_finite_at_prime {p : ℕ} (hp : p.Prime) :
    (∀ y : ℝ, (p:ℝ) ≤ y → Master p y) ↔
    (∀ n : ℕ, p ≤ n → n < terminal p → Master p n) := by
  constructor
  · exact fun h n hn _ => h n (by exact_mod_cast hn)
  intro h y hpy
  by_cases hp4 : 4 ≤ p
  · by_cases hy : (terminal p:ℝ) ≤ y
    · exact master_terminal hp4 hy
    have hy0 := (Nat.cast_nonneg p).trans hpy
    have hf : ⌊y⌋₊ < terminal p := by
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le hy0) (lt_of_not_ge hy)
    exact master_of_natFloor hy0 (h _ (Nat.le_floor hpy) hf)
  · exact SmallPrimes.master_small_prime (prime_lt_seven hp (by omega)) hpy

end Arratia.SmallTail
