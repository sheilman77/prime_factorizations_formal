module

public import Arratia.BuchstabProgression

@[expose] public section

/-!
# An alternative to all global prime-count hypotheses

In addition to the bounds on theta it is enough to certify one
finite enclosure for the prime count. The enclosure itself is
left as an explicit hypothesis.
-/

namespace Arratia.Buchstab
open Arithmetic Real

def PiEndpoint : Prop :=
  5734000 ≤ primeCount 100000000 ∧ primeCount 100000000 ≤ 5761600

theorem log_cutoff_sharp : log (100000000:ℝ) ≤ 18421/1000 := by
  have h := LogBounds.log_le_partialSum_add_remainder (by norm_num : (1:ℝ) ≤ 5/4) 3
  norm_num [LogBounds.partialSum,LogBounds.transform,LogBounds.term,LogBounds.remainder,
    Finset.sum_range_succ] at h
  rw [show (100000000:ℝ) = (2^3*(5/4))^8 by norm_num,
    log_pow,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num
  linarith only [h,LogBounds.log_two_bounds.2]

noncomputable def endpoint (K w : ℝ) := 100000000 * (B*w+w^2+K*w^3)

theorem endpoint_mono {K w v : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (h : w ≤ v) :
    endpoint K w ≤ endpoint K v := by
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h B_pos.le) (pow_le_pow_left₀ hw h 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 3) hK)) (by norm_num)

theorem endpoint_sandwich (H : SharpTheta) (F : PiEndpoint) : Sandwich 100000000 := by
  have hL := log_cutoff_pos (le_rfl : (100000000:ℝ) ≤ 100000000)
  have hu : 1 / log (100000000:ℝ) ≤ W := log_cutoff_inv le_rfl
  have hl : 1 / ((18421:ℝ)/1000) ≤ 1 / log (100000000:ℝ) :=
    one_div_le_one_div_of_le hL log_cutoff_sharp
  constructor
  · have hθ := div_le_div_of_nonneg_right (H.upper 100000000 le_rfl) hL.le
    have hπ : (5734000:ℝ) ≤ primeCount 100000000 := by exact_mod_cast F.1
    have h := endpoint_mono (by norm_num : (0:ℝ) ≤ 1/5) (by positivity) hu
    have h' : endpoint (1/5) W ≤ 5734000 := by norm_num [endpoint,W,B,beta]
    have he : target 0 (1/5) 100000000 + B*100000000/log 100000000 =
        endpoint (1/5) (1/log 100000000) := by unfold target endpoint; ring
    unfold D
    linarith only [hθ,hπ,h,h',he]
  · have hθ := div_le_div_of_nonneg_right (H.lower 100000000 le_rfl) hL.le
    have hπ : (primeCount 100000000:ℝ) ≤ 5761600 := by exact_mod_cast F.2
    have h := endpoint_mono (by norm_num : (0:ℝ) ≤ 12/5) (by norm_num) hl
    have h' : 5761600 ≤ endpoint (12/5) (1/(18421/1000)) := by norm_num [endpoint,B,beta]
    have he : target beta A 100000000 + 100000000*(1-1/5/(log 100000000)^2)/log 100000000 =
        endpoint (12/5) (1/log 100000000) := by unfold target endpoint A B; ring
    unfold D
    linarith only [hθ,hπ,h,h',he]

theorem loose_of_endpoint (H : SharpTheta) (F : PiEndpoint) : LoosePi :=
  loose_of_sandwich H (endpoint_sandwich H F)

end Arratia.Buchstab
