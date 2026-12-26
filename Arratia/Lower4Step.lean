module

public import Arratia.Lower4Cost

@[expose] public section

/-!
# A discrepancy envelope for each block of prime thresholds

One induction on the argument interval gives both signs simultaneously.
After division by any prime in the current block, the smaller argument
is covered by the very same row. The sign changes in Buchstab's identity.
-/

namespace Arratia.Lower4
open Arithmetic Buchstab SmallTail Real

def Good (v : Row) (i p : ℕ) :=
  ∀ y : ℝ, On i y → D * error p y ≤ upper v i * y ∧ D * (-error p y) ≤ lower v i * y

theorem edge_start : edge 19 = 19 := by decide +kernel
theorem edge_end : edge 80 = 216000 := by decide +kernel

theorem seed (y : ℝ) (hy : 0 ≤ y) : |error 19 y| ≤ 15 := by
  rw [error_unchanged (by decide : primesBelow 19 = primesBelow 18)]
  exact (error_step_abs (by decide : Nat.Prime 17) rough_seventeen_abs hy).trans (by norm_num)

theorem seed_good
    {v : Row} (hc : allCells (seedOK v) 320 = true) {i : ℕ} (hi : i < 320) :
    Good v i (edge 19) := by
  intro y hy
  rw [edge_start]
  have hs := of_decide_eq_true (allCells_sound hc hi :
    decide (15 * D * 6^i ≤ upper v i * 7^i ∧ 15 * D * 6^i ≤ lower v i * 7^i) = true)
  have hu {u : ℕ} (h : 15 * D * 6^i ≤ u * 7^i) : (D:ℝ) * 15 ≤ u * y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg u))
    rw [R, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (D:ℝ)]
    exact_mod_cast h
  obtain ⟨hl,hr⟩ := abs_le.mp (seed y hy.pos.le)
  exact ⟨(mul_le_mul_of_nonneg_left hr D_pos.le).trans (hu hs.1),
    (mul_le_mul_of_nonneg_left (neg_le.mp hl) D_pos.le).trans (hu hs.2)⟩

theorem error_sum {a p : ℕ} (hap : a ≤ p) (y : ℝ) :
    error p y = error a y - ∑ q ∈ band a p, error q (y/q) := by
  induction p, hap using Nat.le_induction with
  | base => simp
  | succ p hap ih =>
    by_cases h : p.Prime
    · rw [error_step h, band_step hap h, Finset.sum_insert (upper_not_mem a p), ih]
      ring
    rw [band_skip a h, error_unchanged (primesBelow_succ_of_not_prime h), ih]

theorem weighted {k A W B b p u M v : ℕ} (hc : Cell k A W B b)
    (hp : Within k p) {y : ℝ} (hy : 0 ≤ y) (s : ℝ)
    (h0 : D * (s * error (edge k) y) ≤ u * y)
    (h1 : ∀ q ∈ band (edge k) p, D * (-(s * error q (y/q))) ≤ M * (y/q))
    (hn : D * u + W * M ≤ D * v) : D * (s * error p y) ≤ v * y := by
  let S := band (edge k) p
  have hsub : S ⊆ band (edge k) (edge (k+1)) := by
    intro q hq
    obtain ⟨hl,hu,hq⟩ := mem_band.mp hq
    exact mem_band.mpr ⟨hl,hu.trans_le hp.2,hq⟩
  have hw : D * (∑ q ∈ S, 1/(q:ℝ)) ≤ W := by
    apply le_trans _ hc.weight_le
    apply mul_le_mul_of_nonneg_left _ D_pos.le
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hb : D * (s * error p y) ≤ (u:ℝ) * y + M * y * (∑ q ∈ S, 1/(q:ℝ)) := by
    calc
      D * (s * error p y) = D * (s * error (edge k) y)
            + ∑ q ∈ S, D * (-(s * error q (y/q))) := by
          rw [error_sum hp.1]
          simp only [← Finset.mul_sum, Finset.sum_neg_distrib, S]
          ring
      _ ≤ u * y + ∑ q ∈ S, M * (y/q) := add_le_add h0 (Finset.sum_le_sum h1)
      _ = _ := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun q _ => by ring
  have hn' : (D:ℝ) * u + (W:ℝ) * M ≤ D * (v:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ D_pos
  linarith only [mul_le_mul_of_nonneg_left hb D_pos.le,
    mul_le_mul_of_nonneg_right hn' hy,
    mul_le_mul_of_nonneg_right hw (mul_nonneg (Nat.cast_nonneg M) hy)]

theorem division_bounds {k A W B b i q : ℕ} (hc : Cell k A W B b) (hk : 19 ≤ k)
    (hq : edge k ≤ q) (hu : q < edge (k+1)) {y : ℝ} (hy : On i y) {v : Row}
    (ih : ∀ j, j < i → Good v j q) :
    D * (-error q (y/q)) ≤ addUpper v k A i * (y/q) ∧
      D * error q (y/q) ≤ addLower v k i * (y/q) := by
  unfold addUpper addLower
  have hq' := in_block hq hu
  have hpos : 0 ≤ y/q := (div_pos hy.pos hq'.pos).le
  split_ifs with h
  · rcases hy.div hq' h with hm|hm
    · obtain ⟨hp,hn⟩ := ih _ (by omega : i-k-1 < i) _ hm
      exact ⟨hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hpos),
        hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hpos)⟩
    obtain ⟨hp,hn⟩ := ih _ (by omega : i-k < i) _ hm
    exact ⟨hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hpos),
      hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hpos)⟩
  exact error_trivial hc hq hpos

/-- Propagate an entire row. This includes all intermediate thresholds,
even when the prime block contains many primes. -/
theorem block_good {P : ℕ → ℕ} (hP : ∀ i, i < 80 → (primesBelow (edge i)).card = P i)
    (hπ : PiLower) {k A W B : ℕ} (hc : Cell k A W B (P k)) (hk : 19 ≤ k)
    {s v : Row} (hs : ∀ i, i < 320 → Good s i (edge k))
    (hcheck : ∀ i, i < 320 → updateOK P k A W B s v i) :
    ∀ i, i < 320 → ∀ p, Within k p → Good v i p := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi p hp y hy
    have hp1 : 1 ≤ p :=
      le_trans (by rw [edge_start]; decide : 1 ≤ edge 19) ((edge_mono hk).trans hp.1)
    have hq (q : ℕ) (h : q ∈ band (edge k) p) :
        D * (-error q (y/q)) ≤ addUpper v k A i * (y/q) ∧
        D * error q (y/q) ≤ addLower v k i * (y/q) := by
      obtain ⟨hl,hu,_⟩ := mem_band.mp h
      have hu' := hu.trans_le hp.2
      exact division_bounds hc hk hl hu' hy
        fun j hj => ih j hj (hj.trans hi) q ⟨hl,hu'.le⟩
    obtain ⟨h0,h1⟩ := hs i hi y hy
    obtain ⟨hp',hn'⟩ := hcheck i hi
    constructor
    · simpa only [one_mul] using weighted hc hp hy.pos.le 1 (by simpa only [one_mul] using h0)
        (fun q h => by simpa only [one_mul] using (hq q h).1) hp'
    rcases hn' with hh|hh
    · simpa only [neg_one_mul] using
        weighted hc hp hy.pos.le (-1) (by simpa only [neg_one_mul] using h1)
          (fun q h => by simpa only [neg_one_mul, neg_neg] using (hq q h).2) hh
    exact error_neg_of_credit hP hπ hc hp1 hp hy hh

end Arratia.Lower4
