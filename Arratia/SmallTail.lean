module

public import Arratia.SmallTailMargin
public import Arratia.SmallTailSieve
public import Arratia.SmallTailTransfer

@[expose] public section

/-!
# Unconditional master inequality on the small-prime tails

The crude prime count from central binomials and the lower bound on the
finite Euler product suffice throughout this region. All comparisons use
ordinary kernel-checked arithmetic and the actual prime and rough counts.
-/

namespace Arratia.SmallTail

open Arratia.Arithmetic

theorem thetaBelow_le_square (p : ℕ) : thetaBelow p ≤ (p:ℝ)^2 := by
  have hcard : (primesBelow p).card ≤ p := by
    simpa [primesBelow] using (Finset.card_filter_le (Finset.range p) Nat.Prime)
  calc
    _ ≤ ∑ _q ∈ primesBelow p, (p:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hl, hprime⟩ := mem_primesBelow.mp hq
      have hqp : (q:ℝ) ≤ p := by exact_mod_cast hl.le
      have hq0 : (0:ℝ) < q := by exact_mod_cast hprime.pos
      linarith [Real.log_le_sub_one_of_pos hq0]
    _ = ((primesBelow p).card : ℝ) * p := by simp
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg p)

theorem alpha_sum_le {p M : ℕ} {y : ℝ} (hMy : (M:ℝ) ≤ y) :
    (∑ q ∈ primesUpTo M, alpha q) ≤ weightedPrimeSum p y + p := by
  rw [← Finset.sum_filter_add_sum_filter_not (primesUpTo M) (p < ·) alpha]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hqM, hpq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hql,hprime⟩ := mem_primesUpTo.mp hqM
      exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr
        ⟨hql.trans (Nat.le_floor hMy),hprime⟩, hpq⟩
    · exact fun q _ _ => alpha_nonneg q
  · have hsub : (primesUpTo M).filter (fun q => ¬ p < q) ⊆ Finset.Icc 1 p := by
      intro q hq
      obtain ⟨hqM, hpq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hqM).2.one_lt.le, Nat.le_of_not_gt hpq⟩
    calc
      _ ≤ ∑ _q ∈ Finset.Icc 1 p, (1 : ℝ) := by
        exact (Finset.sum_le_sum (s := _) (g := fun _ => (1:ℝ)) (fun q _ => alpha_le_one q)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num))
      _ = _ := by simp

theorem weighted_lower {p B : ℕ} {y : ℝ} (hB : 2 ≤ B^2)
    (hB' : B^2 ≤ 2^128) (hy : (B:ℝ)^2 ≤ y) :
    (B:ℝ) ≤ 768 * (weightedPrimeSum p y + p) := by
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
  have hc : (B:ℝ)^2 ≤ 384 * ((primesUpTo (B^2)).card : ℝ) := by
    exact_mod_cast count_lower hB hB'
  have hBpos : 0 < B := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hB
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < B by exact_mod_cast hBpos)
  linarith

/-- A sufficient criterion, useful also at smaller arguments for individual
primes. The product margin and the cutoff conditions are pure integer facts. -/
theorem master_of_margin {p B : ℕ} (hp : 4 ≤ p) {y : ℝ} (hy : (B:ℝ)^2 ≤ y)
    (hB : 2 ≤ B^2) (hB' : B^2 ≤ 2^128)
    (hm : 1024 * (2 ^ (primesBelow p).card + p ^ 2 + p) ≤ B) :
    Master p y := by
  have hws := weighted_lower (p := p) hB hB' hy
  have hm' : (1024:ℝ) * (2 ^ (primesBelow p).card + (p:ℝ) ^ 2 + p) ≤ B := by
    exact_mod_cast hm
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
  linarith only [hm', hws, htr, htheta, hrough, Nat.cast_nonneg (α := ℝ) p]

/-- The entire small-prime tail from the regional split. This holds even
when the threshold p is composite. -/
theorem master_small_tail {p : ℕ} (hl : 7 ≤ p) (hh : p < 241)
    {y : ℝ} (hy : (p:ℝ)^16 ≤ y) : Master p y := by
  apply master_of_margin (B := p^8) (by omega) _ _ _ (small_tail_margin hl hh)
  · simpa [← pow_mul] using hy
  · rw [← pow_mul]
    exact le_trans (by norm_num : 2 ≤ 7 ^ (8*2)) (Nat.pow_le_pow_left hl _)
  · rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_left (by omega : p ≤ 256) _) (by norm_num)

end Arratia.SmallTail
