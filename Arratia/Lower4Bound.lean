module

public import Arratia.Lower4Step

@[expose] public section

/-!
# From integer tests to the two real bounds

The first estimate is needed in the induction for the fourth power
window. The second pays for the additive term p in the master inequality.
Neither estimate requires that y be a jump of the rough count.
-/

namespace Arratia.Lower4
open Arithmetic Buchstab SmallTail Real

def Bound (p : ℕ) (y : ℝ) :=
  error p y ≤ 7 * (y * (log p)^3 / (log y)^4) ∧
    (601 < p → (log y)^2 * (error p y + p) ≤ (465:ℝ)/1000 * log p * y)

theorem cap_le {k p : ℕ} {y : ℝ} (hp : On k p) (hy : (p:ℝ)^2 ≤ y) :
    D * (p:ℝ) ≤ cap k * y := by
  have hr : (D:ℝ) ≤ cap k * R^k := by
    rw [R,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (cap k:ℝ)]
    exact_mod_cast (Nat.lt_mul_div_succ (D*6^k) (by positivity : 0 < 7^k)).le
  calc
    _ ≤ cap k * (p:ℝ) * p := mul_le_mul_of_nonneg_right
      (hr.trans (mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg _))) hp.pos.le
    _ ≤ cap k * y := by
      rw [mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)

theorem index_bounds {k p i : ℕ} {y : ℝ} (hk : k < 80) (hp : On k p)
    (h59 : 59 ≤ p) (hi : On i y) (hlo : (p:ℝ)^2 ≤ y) (hu : y < (p:ℝ)^4 ∨ y < 512^4) :
    i < 320 ∧ (26 ≤ k ∧ 2*k ≤ i ∧ (i < 4*(k+1) ∨ i < 162)) ∧ (601 < p → 41 ≤ k) := by
  have h26 : 26 ≤ k := by
    by_contra! h
    have hh : (p:ℝ) < R^26 := hp.2.trans_le (R_mono h)
    have h' : (59:ℝ) ≤ p := by exact_mod_cast h59
    exact (lt_irrefl _) ((h'.trans_lt hh).trans_le (by norm_num [R] : R^26 ≤ 59))
  have h41 (h601 : 601 < p) : 41 ≤ k := by
    by_contra! h
    have hh : (p:ℝ) < R^41 := hp.2.trans_le (R_mono h)
    have h' : (601:ℝ) < p := by exact_mod_cast h601
    exact (lt_irrefl _) ((h'.trans hh).trans_le (by norm_num [R] : R^41 ≤ 601))
  have h2 : 2*k ≤ i := by
    by_contra! h
    have hh : y < (R^k)^2 := by
      rw [← pow_mul,mul_comm]
      exact hi.2.trans_le (R_mono h)
    exact (not_lt.mpr hlo) (hh.trans_le (pow_le_pow_left₀ (pow_pos R_pos _).le hp.1 2))
  have h4 : i < 4*(k+1) ∨ i < 162 := by
    rcases hu with hu|hu
    · left
      by_contra! h
      have hh : (R^(k+1))^4 ≤ y := by
        rw [← pow_mul,mul_comm]
        exact (R_mono h).trans hi.1
      exact (not_lt.mpr hh) (hu.trans_le (pow_le_pow_left₀ hp.pos.le hp.2.le 4))
    right
    by_contra! h
    have hh := (R_mono (show 162 ≤ i from h)).trans hi.1
    exact (not_lt.mpr hh) (hu.trans_le (by norm_num [R] : (512:ℝ)^4 ≤ R^162))
  exact ⟨by omega, ⟨h26,h2,h4⟩, h41⟩

theorem fourth {i k p u : ℕ} {y : ℝ} (hp : On k p) (hy : On i y) (h1 : 1 < y)
    (hs : u * (155*(i+1))^4 ≤ 7*D*(154*k)^3*1000)
    (he : D * error p y ≤ u * y) : error p y ≤ 7 * (y * (log p)^3 / (log y)^4) := by
  have hs' : (u:ℝ) * (155*((i:ℝ)+1))^4 ≤ 7*D*(154*(k:ℝ))^3*1000 := by exact_mod_cast hs
  have hylog := log_pos h1
  have hly := pow_le_pow_left₀ hylog.le hy.log_hi 4
  have hlp := pow_le_pow_left₀ (by positivity) hp.log_lo 3
  have hb : (u:ℝ) * (log y)^4 ≤ 7*D*(log p)^3 := by
    linarith only [hs', mul_le_mul_of_nonneg_left hly (Nat.cast_nonneg u),
      mul_le_mul_of_nonneg_left hlp D_pos.le]
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hylog _)]
  apply le_of_mul_le_mul_left _ D_pos
  linarith only [mul_le_mul_of_nonneg_right he (pow_pos hylog 4).le,
    mul_le_mul_of_nonneg_right hb hy.pos.le]

theorem second {i k p u : ℕ} {y : ℝ} (hp : On k p) (hy : On i y) (hlo : (p:ℝ)^2 ≤ y)
    (hs : (u + cap k) * (155*(i+1))^2 ≤ 465*D*(154*k))
    (he : D * error p y ≤ u * y) :
    (log y)^2 * (error p y + p) ≤ (465:ℝ)/1000 * log p * y := by
  have hs' : ((u:ℝ) + cap k) * (155*((i:ℝ)+1))^2 ≤ 465*D*(154*(k:ℝ)) := by
    exact_mod_cast hs
  have hly := pow_le_pow_left₀ (log_nonneg hy.ge_one) hy.log_hi 2
  have hb : ((u:ℝ) + cap k) * (log y)^2 ≤ (465:ℝ)/1000 * D * log p := by
    linarith only [hs', mul_le_mul_of_nonneg_left hly (by positivity : 0 ≤ (u:ℝ) + cap k),
      mul_le_mul_of_nonneg_left hp.log_lo D_pos.le]
  apply le_of_mul_le_mul_left _ D_pos
  linarith only [mul_le_mul_of_nonneg_right (add_le_add he (cap_le hp hlo)) (sq_nonneg (log y)),
    mul_le_mul_of_nonneg_right hb hy.pos.le]

theorem bound_of_block {k p : ℕ} {v : Row} (hk : k < 80)
    (hg : ∀ i, i < 320 → Good v i p) (hb : ∀ i, i < 320 → budgetOK k v i)
    (hp : On k p) (h59 : 59 ≤ p) {y : ℝ} (hlo : (p:ℝ)^2 ≤ y)
    (hu : y < (p:ℝ)^4 ∨ y < 512^4) : Bound p y := by
  have h1 : 1 < y :=
    (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < p) : (1:ℝ) < p)
      (by decide : 2 ≠ 0)).trans_le hlo
  obtain ⟨i,hi⟩ := exists_nat_pow_near h1.le R_gt
  obtain ⟨hi',hbin,h41⟩ := index_bounds hk hp h59 (show On i y from hi) hlo hu
  have he := (hg i hi' y hi).1
  have hs := hb i hi' hbin
  exact ⟨fourth hp hi h1 hs.1 he, fun h => second hp hi hlo (hs.2 (h41 h)) he⟩

end Arratia.Lower4
