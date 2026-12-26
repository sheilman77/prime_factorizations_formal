module

public import Arratia.ProductCount
public import Arratia.ProductThetaSeed

@[expose] public section

/-! A directed starting value for partial summation of the prime count. -/

namespace Arratia.Product
open Arithmetic Real Scan Buchstab

def tally (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, t => decide (t = u)
  | k+1, q, t =>
    if Nat.gcd (table (min q Grid.bound)).2 q = 1 then
      tally u k (q+1) (t+1)
    else tally u k (q+1) t

theorem tally_sound (k q t : ℕ) {u : ℕ} (hq : 2 ≤ q) (hmax : q + k ≤ Grid.bound^2)
    (h : tally u k q t = true) : rank q = t → rank (q+k) = u := by
  induction k generalizing q t with
  | zero =>
    simp only [tally,decide_eq_true_eq] at h
    subst u
    exact id
  | succ k ih =>
    rw [tally] at h
    simp only [Grid.trial hq (by omega)] at h
    intro hv
    rw [show q + (k+1) = q+1+k by omega]
    have hq' : 2 ≤ q+1 := by omega
    have hm : q+1+k ≤ Grid.bound^2 := by omega
    by_cases hp : q.Prime
    · rw [if_pos hp] at h
      exact ih _ _ hq' hm h (by rw [rank_step hp,hv,Nat.cast_succ])
    · rw [if_neg hp] at h
      exact ih _ _ hq' hm h (by rw [rank_skip hp,hv])

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem tally2 : rank 2 = (0:ℕ) → rank 4096 = (564:ℕ) :=
  tally_sound 4094 2 0 (by decide) (by decide) (by decide +kernel)

theorem tally4096 : rank 4096 = (564:ℕ) → rank 8192 = (1028:ℕ) :=
  tally_sound 4096 4096 564 (by decide) (by decide) (by decide +kernel)

theorem tally8192 : rank 8192 = (1028:ℕ) → rank 12288 = (1469:ℕ) :=
  tally_sound 4096 8192 1028 (by decide) (by decide) (by decide +kernel)

theorem tally12288 : rank 12288 = (1469:ℕ) → rank 16384 = (1900:ℕ) :=
  tally_sound 4096 12288 1469 (by decide) (by decide) (by decide +kernel)

theorem tally16384 : rank 16384 = (1900:ℕ) → rank 20480 = (2312:ℕ) :=
  tally_sound 4096 16384 1900 (by decide) (by decide) (by decide +kernel)

theorem tally20480 : rank 20480 = (2312:ℕ) → rank 24576 = (2725:ℕ) :=
  tally_sound 4096 20480 2312 (by decide) (by decide) (by decide +kernel)

theorem tally24576 : rank 24576 = (2725:ℕ) → rank 28672 = (3124:ℕ) :=
  tally_sound 4096 24576 2725 (by decide) (by decide) (by decide +kernel)

theorem tally28672 : rank 28672 = (3124:ℕ) → rank 32768 = (3512:ℕ) :=
  tally_sound 4096 28672 3124 (by decide) (by decide) (by decide +kernel)

theorem count_seed : countAux 32768 32768 ≤ 1017/1000 * approx 32768 := by
  have h2 : rank 2 = (0:ℕ) := by simp [rank,show primesBelow 2 = ∅ by decide]
  have ht2 : Below 2 0 := by simp [Below,thetaBelow,show primesBelow 2 = ∅ by decide]
  have h4096 := tally2 h2
  have ht4096 := below2 ht2
  have h8192 := tally4096 h4096
  have ht8192 := below4096 ht4096
  have h12288 := tally8192 h8192
  have ht12288 := below8192 ht8192
  have h16384 := tally12288 h12288
  have ht16384 := below12288 ht12288
  have h20480 := tally16384 h16384
  have ht20480 := below16384 ht16384
  have h24576 := tally20480 h20480
  have ht24576 := below20480 ht20480
  have h28672 := tally24576 h24576
  have ht28672 := below24576 ht24576
  have h32768 := tally28672 h28672
  have ht32768 := below28672 ht28672

  have hc : (primeCount 32768:ℝ) = 3512 := by
    have h : (primeCount (32768:ℕ):ℝ) = rank (32768+1) := by
      rw [primeCount,Nat.floor_natCast];rfl
    rw [rank_skip (by norm_num : ¬ Nat.Prime 32768),h32768] at h
    simpa only [Nat.cast_ofNat] using h
  have ht : 32513 ≤ theta 32768 := by
    have h := Grid.theta_succ 32768
    rw [theta_skip (by norm_num : ¬ Nat.Prime 32768)] at h
    norm_num [Below,scale] at ht32768 h
    linarith only [h,ht32768]
  have hl : log 32768 ≤ 104/10 := by
    rw [show (32768:ℝ) = 2^15 by norm_num,log_pow]
    norm_num
    linarith only [LogBounds.log_two_bounds.2]
  have hl0 : 0 < log 32768 := log_pos (by norm_num)
  have hh := one_div_le_one_div_of_le hl0 hl
  unfold countAux approx
  simp only [Nat.cast_ofNat,hc]
  apply le_of_mul_le_mul_right _ hl0
  rw [add_mul,div_mul_cancel₀ _ hl0.ne']
  rw [show (1017:ℝ)/1000 * (32768 * ((log 32768)⁻¹ + 126/100 * ((log 32768)^2)⁻¹)) * log 32768 =
    1017/1000 * 32768 * (1+126/100*(1/log 32768)) by field_simp]
  linarith only [ht,hh,hl]

end Arratia.Product
