module

public import Arratia.LastTwoCoupling
public import Arratia.PrefixDenominator

@[expose] public section

/-!
# An integral last-two transport with the cutoff LCM as total weight

The prefix law and the uniform target have a common denominator Q given
by lcm(1,…,n). Clearing by this particular Q gives integer capacities
on both sides of the finite Hall problem. Transposing its solution places
the source prefix in the rows and the uniform target in the columns.
-/

namespace Arratia.Sparse

open Geometric Hall Probability Prefix
open scoped BigOperators ENNReal

private theorem prefix_weights (n : ℕ) (hn : 0 < n) :
    ∃ w : Fin n → ℕ, (∑ j, w j) = cutoffLCM n ∧
      ∀ j, (w j : ℝ≥0∞) =
        (cutoffLCM n : ℝ≥0∞) * ((sourceLaw n).map (finiteSource n)) (targetValue j) := by
  let μ := (sourceLaw n).map (PrefixHall.index n hn)
  have hμ (j : Fin n) :
      ((sourceLaw n).map (finiteSource n)) (targetValue j) = μ j := by
    rw [← PrefixHall.index_law (sourceLaw n) n hn]
    exact pmf_map_apply_injective μ targetValue (targetValue_injective n) j
  choose w hw using fun j : Fin n =>
    (finiteSource_denominator (n := n) (j := targetValue j) (Nat.succ_pos _) j.isLt).2.2.2
  refine ⟨w, ?_, fun j => (hw j).symm⟩
  have hsum : (∑ j, μ j) = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  have ht : (↑(∑ j, w j) : ℝ≥0∞) = (cutoffLCM n : ℝ≥0∞) := by
    rw [Nat.cast_sum]
    simp_rw [← hw, hμ]
    rw [← Finset.mul_sum, hsum, mul_one]
  exact_mod_cast ht

/-- The exact prefix weights divided by Q give the prefix distribution
on positive integers, including zero mass outside the cutoff. -/
private theorem prefix_normalized {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hQ : n*c = cutoffLCM n) (w : Fin n → ℕ) (hw : (∑ j, w j) = n*c)
    (hmass : ∀ j, (w j : ℝ≥0∞) =
      (cutoffLCM n : ℝ≥0∞) * ((sourceLaw n).map (finiteSource n)) (targetValue j)) :
    (weightedPMF w (n*c) (Nat.mul_pos hn hc) hw).map targetValue =
      (sourceLaw n).map (finiteSource n) := by
  rw [← PrefixHall.index_law (sourceLaw n) n hn]
  congr 1
  ext j
  rw [weightedPMF_apply, hmass, hQ, mul_comm (cutoffLCM n : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast cutoffLCM_ne_zero n) (by simp),
    mul_one, ← PrefixHall.index_law (sourceLaw n) n hn]
  exact pmf_map_apply_injective _ targetValue (targetValue_injective n) j

/-- A nonnegative integer transport with the exact scaled prefix row
sums, constant column sums Q/n and support on the allowed last-two edges. -/
theorem exactFlow (n : ℕ) (hn : 0 < n) :
    ∃ f : Fin n → Fin n → ℕ,
      (∀ j, (↑(∑ i, f j i) : ℝ≥0∞) =
        (Hall.cutoffLCM n : ℝ≥0∞) * ((Geometric.sourceLaw n).map
          (Prefix.finiteSource n)) (Hall.targetValue j)) ∧
      (∀ i, (∑ j, f j i) = Hall.cutoffLCM n / n) ∧
      (∀ j i, 0 < f j i → LastTwo.allowed (Hall.targetValue i) (Hall.targetValue j)) := by
  classical
  let c := cutoffLCM n / n
  have hd : n ∣ cutoffLCM n := dvd_cutoffLCM hn le_rfl
  have hQ : n*c = cutoffLCM n := Nat.mul_div_cancel' hd
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (cutoffLCM_ne_zero n)) hd) hn
  obtain ⟨w, hw, hmass⟩ := prefix_weights n hn
  have hw' : (∑ j, w j) = n*c := hw.trans hQ.symm
  have hnormalized := prefix_normalized hn hc hQ w hw' hmass
  have hh := LastTwo.hall_of_triangle n hn
    (fun p m hp hpm _ => master_all p hp m (by exact_mod_cast hpm))
  rw [← hnormalized] at hh
  obtain ⟨flow, hrow, hcol, hs⟩ := integer_weightedHall (fun _ : Fin n => c) w
    (fun i j => LastTwo.allowed (targetValue i) (targetValue j)) (by simp [hw'])
    (PrefixHall.integer_hall hn hc w hw' LastTwo.allowed hh)
  refine ⟨fun j i => flow i j, ?_, hrow, ?_⟩
  · intro j
    rw [hcol]
    exact hmass j
  · intro j i hpos
    by_contra h
    exact hpos.ne' (hs i j h)

end Arratia.Sparse
