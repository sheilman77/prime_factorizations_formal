module

public import Arratia.BuchstabCompact
public import Arratia.ChebThetaLower

@[expose] public section

/-! # A sufficient pair of first-strip estimates for the fourth strip -/
namespace Arratia.Buchstab.Decay
open Arithmetic Real

noncomputable def δ : ℝ := 21/10000
noncomputable def c' : ℝ := 592/1000
noncomputable def cube : ℝ := 581/1000

structure Strip : Prop where
  first : ∀ {z x : ℝ}, 100000000 ≤ z → 0 < x → 2*log z ≤ log x → log x ≤ 3*log z →
    density z x ≤ c'
  endpoint : ∀ {z x : ℝ}, 100000000 ≤ z → 0 < x → log x = 3*log z →
    density z x ≤ cube

theorem reciprocal_coarse {a b : ℝ} (ha : 100000000 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, 1/((q:ℝ)*log q) ≤
      (1017/1000) * (1/log a - 1/log b) + δ / log a := by
  have ha0 : 0 < a := by linarith
  have hL := log_cutoff_pos ha
  have h := Product.local_abel Product.coarse_theta (by linarith) hab (reciprocal_weight ha)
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
    have hl := (div_le_iff₀ ha0).mp (log_ratio_cutoff ha)
    have hu : 1017/1000*a - thetaBelow ⌈a⌉₊ ≤ δ * log a * a := by
      have hm := mul_le_mul_of_nonneg_right (Selberg.log_cutoff_lower ha) ha0.le
      unfold δ
      linarith only [hl,hm,theta_pre_lower (by linarith : 1 ≤ a),Cheb.theta_lower ha,ha]
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/(a*(log a)^2))).trans ?_
    exact le_of_eq (by field_simp)

theorem step_coarse {x a b C : ℝ} (hx : 0 < x)
    (ha : 100000000 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hinner : ∀ q : ℕ, q.Prime → a ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ C) :
    density a x ≤ log a / log b * density b x +
      C * ((1017/1000) * (1-log a/log b) + δ) := by
  have hA := log_cutoff_pos ha
  have hB := log_cutoff_pos (ha.trans hab)
  have hsum :
      ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, phi q (x/q) ≤ C*x * ((1017/1000)*(1/log a - 1/log b)+δ/log a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_coarse ha hab) (mul_nonneg hC hx.le))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨haq,hqb,hp⟩ := mem_band.mp hq
    have haq' := Nat.ceil_le.mp haq
    have hqb' := Nat.lt_ceil.mp hqb
    have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    have hi := phi_le_of_density (ha.trans haq') (div_pos hx hq0)
      (hinner q hp haq' hqb')
    exact hi.trans_eq (by ring)
  unfold density
  rw [halfOpen_real hab x]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hA.le) hx.le) ?_
  exact le_of_eq (by field_simp)

theorem fourth_coarse (G : Strip) {z x : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hlo : 3*log z ≤ log x) (hhi : log x ≤ 4*log z) :
    density z x ≤ 5876/10000 := by
  let b := exp (log x / 3)
  have hb : log b = log x / 3 := log_exp _
  have hb0 : 0 < b := exp_pos _
  have hz0 : 0 < z := by linarith
  have hzb : z ≤ b := (log_le_log_iff hz0 hb0).mp (by linarith)
  have hL := log_cutoff_pos (hz.trans hzb)
  have hinner : ∀ q : ℕ, q.Prime → z ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ c' := by
    intro q _ hq hqb
    have hq0 := hz0.trans_le hq
    have hU := log_le_log hz0 hq
    have hV := log_le_log hq0 hqb.le
    apply G.first (hz.trans hq) (div_pos hx hq0)
    · rw [log_div hx.ne' hq0.ne']
      linarith
    · rw [log_div hx.ne' hq0.ne']
      linarith
  have hstep := step_coarse hx hz hzb (by norm_num [c'] : 0 ≤ c') hinner
  have hc := G.endpoint (hz.trans hzb) hx (by linarith : log x = 3*log b)
  have he : 3/4 ≤ log z / log b := (le_div_iff₀ hL).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ log z/log b)
  unfold c' δ at hstep
  unfold cube at hmul
  linarith only [hstep,hmul,he]


theorem fourth_of_strip (G : Strip) : Fourth := by
  intro p m hp hpT h₃ h₄
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast (pow_pos hp.pos 3).trans h₃
  have hl := log_le_log (pow_pos hp0 3) (show (p:ℝ)^3 ≤ m by exact_mod_cast h₃.le)
  have hu := log_le_log hm (show (m:ℝ) ≤ (p:ℝ)^4 by exact_mod_cast h₄.le)
  rw [log_pow] at hl hu
  norm_num at hl hu
  have h := fourth_coarse G (by exact_mod_cast hpT : (100000000:ℝ) ≤ p) hm hl hu
  simpa only [density,phi_nat] using h

end Arratia.Buchstab.Decay
