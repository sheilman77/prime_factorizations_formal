module

public import Arratia.Lower4Bound
public import Arratia.Lower4Envelope
public import Arratia.Lower4Tables

@[expose] public section

/-!
# Verification of the small-threshold window from a prime-counting estimate
-/

namespace Arratia.Lower4
open Arithmetic Real SmallTail

theorem verified {k i : ℕ} (hl : 19 ≤ k) (hu : k < 80) (hi : i < 320) :
    updateOK P k (A k) (W k) (B k) (Record.row k) (Record.row (k+1)) i ∧
    budgetOK k (Record.row (k+1)) i := by
  have h := Record.verified k hl hu
  unfold Record.test at h
  simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using allCells_sound h hi

theorem along_block (hπ : PiLower) {k : ℕ} (hl : 19 ≤ k) (hu : k < 80) :
    ∀ i, i < 320 → ∀ p, Within k p → Good (Record.row (k+1)) i p := by
  induction k, hl using Nat.le_induction with
  | base =>
    exact block_good before_all hπ (cells 19 le_rfl hu) le_rfl
      (fun _ hi => seed_good Record.seed hi)
      fun _ hi => (verified le_rfl hu hi).1
  | succ k hl ih =>
    apply block_good before_all hπ (cells _ (by omega) hu) (by omega)
    · intro i hi
      exact ih (by omega) i hi _ ⟨edge_mono (by omega),le_rfl⟩
    exact fun _ hi => (verified (by omega) hu hi).1

/-- Uniformly for all integer thresholds and all real arguments in the window. -/
theorem of_pi (hπ : PiLower) {p : ℕ} (h59 : 59 ≤ p) (ht : p < 216000)
    {y : ℝ} (hlo : (p:ℝ)^2 ≤ y) (hu : y < (p:ℝ)^4 ∨ y < 512^4) : Bound p y := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  obtain ⟨k,hk⟩ := exists_nat_pow_near h1 R_gt
  have hl : edge k ≤ p := le_of_not_gt fun h => (not_lt.mpr hk.1) (lt_edge.mp h).2
  have hr : p < edge (k+1) := lt_edge.mpr ⟨ht,hk.2⟩
  have h19 : 19 ≤ k := by
    by_contra! h
    have h' := hr.trans_le (edge_mono (by omega : k+1 ≤ 19))
    rw [edge_start] at h'
    omega
  have h80 : k < 80 := by
    by_contra! h
    have h' := (edge_mono h).trans hl
    rw [edge_end] at h'
    omega
  exact bound_of_block h80
    (fun i hi => along_block hπ h19 h80 i hi p ⟨hl,hr.le⟩)
    (fun _ hi => (verified h19 h80 hi).2) hk h59 hlo hu

theorem nat_of_pi (hπ : PiLower) {p m : ℕ} (h59 : 59 ≤ p) (ht : p < 216000)
    (hlo : p^2 ≤ m) (hu : m < p^4 ∨ m < 512^4) : Bound p m :=
  of_pi hπ h59 ht (by exact_mod_cast hlo) (by exact_mod_cast hu)

end Arratia.Lower4
