module

public import Arratia.BuchstabAbel
public import Arratia.SelbergTail

@[expose] public section

/-!
# The reciprocal prime sum for Buchstab iteration
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def W : ℝ := 5/92
noncomputable def delta : ℝ := 322/10000000

theorem log_cutoff_pos {a : ℝ} (ha : 100000000 ≤ a) : 0 < log a :=
  log_pos (by linarith)

theorem log_cutoff_inv {a : ℝ} (ha : 100000000 ≤ a) : 1/log a ≤ W := by
  rw [div_le_iff₀ (log_cutoff_pos ha)]
  unfold W
  linarith only [Selberg.log_cutoff_lower ha]

theorem log_cutoff_upper : log (100000000:ℝ) ≤ 19 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)/4)
  rw [show (100000000:ℝ) = (2^3*(5/4))^8 by norm_num,
    log_pow,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num
  linarith only [h, LogBounds.log_two_bounds.2]

theorem log_ratio_cutoff {a : ℝ} (ha : 100000000 ≤ a) : log a/a ≤ 19/100000000 := by
  have ha0 : 0 < a := by linarith
  have h := log_le_sub_one_of_pos (by positivity : 0 < a/100000000)
  rw [log_div ha0.ne' (by norm_num)] at h
  rw [div_le_iff₀ ha0]
  linarith only [h,log_cutoff_upper,ha]

theorem initial_small {a : ℝ} (ha : 100000000 ≤ a) :
    initialError a ≤ 591/1000000 := by
  have h : 1/(log a)^2 ≤ W^2 := by
    simpa only [div_pow,one_pow] using pow_le_pow_left₀
      (div_nonneg zero_le_one (log_cutoff_pos ha).le) (log_cutoff_inv ha) 2
  unfold initialError beta
  unfold W at h
  rw [div_eq_mul_one_div (1/5:ℝ)]
  linarith only [h,log_ratio_cutoff ha]

theorem error_delta {a : ℝ} (ha : 100000000 ≤ a) :
    initialError a / log a ≤ delta := by
  have hL := log_cutoff_pos ha
  rw [div_le_iff₀ hL]
  unfold delta
  linarith only [initial_small ha, Selberg.log_cutoff_lower ha]

theorem reciprocal_weight {a b : ℝ} (ha : 100000000 ≤ a) :
    GoodWeight a b (fun t => 1/(t*(log t)^2)) (fun t => -(1/log t)) := by
  refine ⟨fun t ht _ => ?_,fun u v hu huv _ => ?_,fun u v hu huv _ => ?_⟩
  · have ht0 : 0 < t := by linarith
    positivity
  · have hu0 : 0 < u := by linarith
    have hL := log_cutoff_pos (ha.trans hu)
    have hlog := log_le_log hu0 huv
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul huv
      (pow_le_pow_left₀ hL.le hlog 2) (sq_nonneg _) (by linarith))
  · have hu0 : 0 < u := by linarith
    have hv0 := hu0.trans_le huv
    have hU := log_cutoff_pos (ha.trans hu)
    have hV := log_cutoff_pos ((ha.trans hu).trans huv)
    have hlog := log_le_log hu0 huv
    have h := log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [log_div hu0.ne' hv0.ne'] at h
    have hdiff : (v-u)/v ≤ log v - log u := by
      rw [sub_div,div_self hv0.ne']
      linarith only [h]
    calc
      _ = (v-u)/v/(log v)^2 := by ring
      _ ≤ (log v-log u)/(log v)^2 := div_le_div_of_nonneg_right hdiff (sq_nonneg _)
      _ ≤ (log v-log u)/(log u * log v) := by
        rw [sq]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hlog) (mul_pos hU hV)
          (mul_le_mul_of_nonneg_right hlog hV.le)
      _ = _ := by field_simp; ring

theorem reciprocal_sum (H : SharpTheta) {a b : ℝ} (ha : 100000000 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, 1/((q:ℝ)*log q) ≤
      B * (1/log a - 1/log b) + delta / log a := by
  have ha0 : 0 < a := by linarith
  have hL := log_cutoff_pos ha
  have h := abel_bound H ha hab (reciprocal_weight ha)
    (Nat.ceil_le_ceil hab) (Nat.ceil_le_floor_add_one b)
  refine le_trans ?_ (le_trans h ?_)
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro q hq
    have hp := (mem_band.mp hq).2.2
    have hlog := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < q)
    have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    field_simp
  · rw [neg_sub_neg]
    apply add_le_add le_rfl
    calc
      _ = initialError a / log a / log a := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (error_delta ha) hL.le

end Arratia.Buchstab
