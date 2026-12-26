module

public import Arratia.ChebInterval

@[expose] public section

/-!
# A logarithmic correction in the prime-count estimates

Let G(n) = π(n) log n − θ(n). The increment of G(n) log n splits
into two nonnegative terms, each controlled by the elementary prime
bounds. The constants below are uniform over the unbounded range.
-/

namespace Arratia.Theta4
open Arithmetic Real Cheb

theorem gap_seed :
    9851/10000*(100000000:ℝ) ≤ gap 100000000 * log 100000000 ∧
    gap 100000000 * log 100000000 ≤ (114:ℝ)/100*100000000 := by
  have ht := Buchstab.theta_endpoint
  have hl := Buchstab.Mesh.log_endpoint
  have ha : (60:ℝ)/1000*100000000 ≤ gap 100000000 := by
    unfold gap
    norm_num only [Nat.cast_ofNat,Buchstab.primeCount_checkpoint]
    linarith only [ht.2,hl.1]
  have hb : gap 100000000 ≤ (617:ℝ)/10000*100000000 := by
    unfold gap
    norm_num only [Nat.cast_ofNat,Buchstab.primeCount_checkpoint]
    linarith only [ht.1,hl.2]
  exact ⟨le_trans (by norm_num) (mul_le_mul ha hl.1 (by norm_num) (by linarith only [ha])),
    le_trans (mul_le_mul hb hl.2 (by linarith only [hl.1]) (by norm_num)) (by norm_num)⟩

theorem gap_bounds {n : ℕ} (hn : 100000000 ≤ n) :
    (9851:ℝ)/10000*n ≤ gap n * log n ∧
    gap n * log n ≤ (114:ℝ)/100*n := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using gap_seed
  | succ n hn ih =>
    have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
    let δ := log ((n:ℝ)+1) - log n
    have hδ : 0 ≤ δ := sub_nonneg.mpr
      (log_le_log (by linarith : 0 < (n:ℝ)) (by linarith))
    have inc : 99999/100000 ≤ (n:ℝ)*δ ∧ (n:ℝ)*δ ≤ 1 := log_increment_100M hn'
    have hδ' : δ ≤ 1/100000 := by
      linarith only [inc.2,mul_le_mul_of_nonneg_right hn' hδ]
    have hpos : 0 < log n := log_pos (by linarith : (1:ℝ) < n)
    have hg : 0 ≤ gap n := nonneg_of_mul_nonneg_left
      (by linarith only [ih.1,hn'] : 0 ≤ gap n * log n) hpos
    have hgs : 0 ≤ gap (n+1) := by
      rw [gap_succ]
      exact add_nonneg hg (mul_nonneg (Nat.cast_nonneg _) hδ)
    have hgδ := mul_le_mul_of_nonneg_right (gap_upper (by omega : 100000000 ≤ n+1)) hδ
    rw [Nat.cast_add,Nat.cast_one] at hgδ
    have hi : gap (n+1) * log ((n:ℝ)+1) =
        gap n * log n + (primeCount n:ℝ) * log n * δ + gap (n+1)*δ := by
      rw [gap_succ]
      unfold δ
      ring
    rw [Nat.cast_add,Nat.cast_one,hi]
    constructor
    · linarith only [ih.1,mul_nonneg hgs hδ,inc.1,
        mul_le_mul_of_nonneg_right (L985.prime_bound hn) hδ]
    · linarith only [ih.2,hgδ,hδ',inc.2,mul_le_mul_of_nonneg_right (pi_1076_nat hn) hδ]

theorem gap_real {x : ℝ} (hx : 100000000 ≤ x) :
    (985:ℝ)/1000*x ≤ ((primeCount x:ℝ)*log x - theta x) * log x ∧
    ((primeCount x:ℝ)*log x - theta x) * log x ≤ (114:ℝ)/100*x := by
  have hx0 : 0 < x := by linarith
  let n := ⌊x⌋₊
  have hn : 100000000 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hnx : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have hnx' : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hπ : primeCount x = primeCount n := by simp [n,primeCount]
  have hθ : theta x = theta n := by simp [n,theta]
  rw [hπ,hθ]
  let δ := log x - log n
  let G := (primeCount n:ℝ) * log x - theta n
  have hδ : 0 ≤ δ := sub_nonneg.mpr (log_le_log hn0 hnx)
  have hδ' : (n:ℝ)*δ ≤ x - n := by
    have h := log_le_sub_one_of_pos (show 0 < x / n by positivity)
    rw [log_div hx0.ne' hn0.ne'] at h
    have hm := mul_le_mul_of_nonneg_right h hn0.le
    rw [sub_mul (_/_),div_mul_cancel₀ _ hn0.ne'] at hm
    unfold δ
    linarith only [hm]
  have hnlog := Selberg.log_cutoff_lower hn'
  have hg : 0 ≤ gap n := nonneg_of_mul_nonneg_left
    (by linarith only [(gap_bounds hn).1,hn'] : 0 ≤ gap n * log n) (by linarith)
  have heq : G = gap n + (primeCount n:ℝ)*δ := by unfold G gap δ; ring
  have hG : 0 ≤ G := heq.symm ▸ add_nonneg hg (mul_nonneg (Nat.cast_nonneg _) hδ)
  have hpi : (primeCount n:ℝ) ≤ n := LongRange.count_upper_at_nat n
  have hG' : G ≤ (63:ℝ)/1000*n := by
    linarith only [heq,gap_upper hn,mul_le_mul_of_nonneg_right hpi hδ,hδ',hnx',hn']
  have hid : G * log x =
      gap n * log n + (primeCount n:ℝ) * log n * δ + G * δ := by
    rw [heq]; unfold δ; ring
  change _ ≤ G * log x ∧ G * log x ≤ _
  rw [hid]
  constructor
  · linarith only [(gap_bounds hn).1,hn',hnx',mul_nonneg hG hδ,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (primeCount n))
        (log_nonneg (by linarith : (1:ℝ) ≤ n))) hδ]
  · linarith only [(gap_bounds hn).2,hδ',hnx,mul_le_mul_of_nonneg_right hG' hδ,
      mul_le_mul_of_nonneg_right (pi_1076_nat hn) hδ]

theorem pi_upper_log {x : ℝ} (hx : 100000000 ≤ x) :
    (primeCount x:ℝ) ≤ x/log x * (1014/1000 + (114:ℝ)/100 / log x) := by
  have hL := log_pos (by linarith : 1 < x)
  have hθ := mul_le_mul_of_nonneg_right (theta_1014 hx) hL.le
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp
  have he : x/log x * (1014/1000 + 114/100/log x) * (log x)^2 =
      1014/1000*x*log x + 114/100*x := by field_simp
  rw [he]
  linarith only [(gap_real hx).2,hθ]

theorem pi_lower_log {x : ℝ} (hx : 100000000 ≤ x) :
    x/log x * (9839/10000 + (985:ℝ)/1000 / log x) ≤ (primeCount x:ℝ) := by
  have hL := log_pos (by linarith : 1 < x)
  have hθ := mul_le_mul_of_nonneg_right (theta_9839 hx) hL.le
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp
  have he : x/log x * (9839/10000 + 985/1000/log x) * (log x)^2 =
      9839/10000*x*log x + 985/1000*x := by field_simp
  rw [he]
  linarith only [(gap_real hx).1,hθ]

end Arratia.Theta4
