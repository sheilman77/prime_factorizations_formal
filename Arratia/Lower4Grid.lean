module

public import Arratia.Lower4Check
public import Arratia.LogBounds
public import Arratia.SmallTailDiscrepancy

@[expose] public section

/-!
# The geometric grid

The same grid is used for the prime threshold and for the real argument
of the rough count. Division by a prime in one block can reach at most
two intervals of the argument grid.
-/

namespace Arratia.Lower4
open Arithmetic Buchstab SmallTail Real
noncomputable section

def R : ℝ := 7/6
def On (i : ℕ) (y : ℝ) := R^i ≤ y ∧ y < R^(i+1)
def Within (k p : ℕ) := edge k ≤ p ∧ p ≤ edge (k+1)
def PiLower := ∀ n : ℕ, 216000 ≤ n → (953:ℝ)/1000*n/log n ≤ primeCount n

theorem D_pos : (0:ℝ) < D := by norm_num [D]
theorem R_gt : 1 < R := by norm_num [R]
theorem R_pos : 0 < R := by norm_num [R]
theorem R_log : 154/1000 ≤ log R ∧ log R ≤ 155/1000 := by
  have hh := LogBounds.log_enclosure R_gt.le 2
  constructor
  · exact le_trans (by norm_num [LogBounds.partialSum, LogBounds.transform, LogBounds.term,
      Finset.sum_range_succ, R]) hh.1
  · exact le_trans hh.2 (by norm_num [LogBounds.partialSum, LogBounds.transform, LogBounds.term,
      LogBounds.remainder, Finset.sum_range_succ, R])

theorem R_mono : Monotone (fun i : ℕ => R^i) :=
  fun _ _ h => pow_le_pow_right₀ R_gt.le h

theorem On.ge_one {i : ℕ} {y : ℝ} (hy : On i y) : 1 ≤ y :=
  (one_le_pow₀ R_gt.le).trans hy.1

theorem On.pos {i : ℕ} {y : ℝ} (hy : On i y) : 0 < y :=
  zero_lt_one.trans_le hy.ge_one

theorem On.log_hi {i : ℕ} {y : ℝ} (hy : On i y) :
    log y ≤ 155*((i:ℝ)+1)/1000 := by
  have h := log_le_log hy.pos hy.2.le
  rw [log_pow, Nat.cast_add, Nat.cast_one] at h
  linarith only [h, mul_le_mul_of_nonneg_left R_log.2 (by positivity : 0 ≤ (i:ℝ)+1)]

theorem On.log_lo {i : ℕ} {y : ℝ} (hy : On i y) : 154*i/1000 ≤ log y := by
  have h := log_le_log (pow_pos R_pos _) hy.1
  rw [log_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_left R_log.1 (Nat.cast_nonneg i)]

/-- The cap at the last edge makes the last prime block shorter. -/
theorem lt_edge {q k : ℕ} : q < edge k ↔ q < 216000 ∧ (q:ℝ) < R^k := by
  have hn : 0 < 6^k := by positivity
  have he : q < (7^k + (6^k-1)) / 6^k ↔ q*6^k < 7^k := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hn, Nat.succ_mul]
    omega
  rw [edge, lt_min_iff, he, R, div_pow, lt_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem edge_mono : Monotone edge := by
  intro k j h
  by_contra! hc
  obtain ⟨ht,hc⟩ := lt_edge.mp hc
  exact (lt_irrefl _) ((lt_edge (k:=j)).mpr ⟨ht,hc.trans_le (R_mono h)⟩)

theorem in_block {q k : ℕ} (hl : edge k ≤ q) (hu : q < edge (k+1)) :
    On k q := by
  obtain ⟨ht,hu⟩ := lt_edge.mp hu
  refine ⟨le_of_not_gt (fun h => ?_),hu⟩
  exact (not_lt.mpr hl) (lt_edge.mpr ⟨ht,h⟩)

theorem On.div {i k : ℕ} {y x : ℝ} (hy : On i y) (hx : On k x) (hk : k < i) :
    On (i-k-1) (y/x) ∨ On (i-k) (y/x) := by
  rcases lt_or_ge (y/x) (R^(i-k)) with hc|hc
  · left
    refine ⟨(le_div_iff₀ hx.pos).mpr ?_,by rwa [show i-k-1+1=i-k by omega]⟩
    apply le_trans (mul_le_mul_of_nonneg_left hx.2.le (pow_pos R_pos _).le)
    rw [← pow_add, show i-k-1+(k+1)=i by omega]
    exact hy.1
  right
  refine ⟨hc,(div_lt_iff₀ hx.pos).mpr ?_⟩
  apply lt_of_lt_of_le hy.2
  apply le_trans _ (mul_le_mul_of_nonneg_left hx.1 (pow_pos R_pos _).le)
  rw [← pow_add, show i-k+1+k=i+1 by omega]

theorem floorPoint_bounds (i : ℕ) : (floorPoint i:ℝ) ≤ R^i ∧ R^i < floorPoint i + (1:ℝ) := by
  constructor
  · rw [R,div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (7^i) (6^i)
  · rw [R,div_pow,div_lt_iff₀ (by positivity),mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ (7^i) (by positivity : 0 < 6^i)

end
end Arratia.Lower4
