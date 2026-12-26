module

public import Arratia.BuchstabReciprocal

@[expose] public section

/-!
# Bootstrapping density estimates from the first strip to the ninth power

Three constants are distinguished. At the cube endpoint the estimate is
slightly stronger than on the whole first strip. That saving pays for
all later iterations. Strictly excluding the upper cutoff in each sum
keeps both the cube and fourth-root split points consistent.
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def density (z x : ℝ) := log z * phi z x / x
noncomputable def c : ℝ := 71/125
noncomputable def b₀ : ℝ := 707/1250
noncomputable def h : ℝ := 5663/10000

theorem phi_le_of_density {z x C : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hd : density z x ≤ C) : phi z x ≤ C * x / log z := by
  rw [le_div_iff₀ (log_cutoff_pos hz),mul_comm]
  exact (div_le_iff₀ hx).mp hd

theorem step (H : SharpTheta) {x a b C : ℝ} (hx : 0 < x)
    (ha : 100000000 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hinner : ∀ q : ℕ, q.Prime → a ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ C) :
    density a x ≤ log a / log b * density b x +
      C * (B * (1-log a/log b) + delta) := by
  have hA := log_cutoff_pos ha
  have hB := log_cutoff_pos (ha.trans hab)
  have hsum :
      ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, phi q (x/q) ≤ C*x * (B*(1/log a - 1/log b)+delta/log a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum H ha hab) (mul_nonneg hC hx.le))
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

/-- The first-strip density and the stronger cube endpoint. -/
structure BaseBounds : Prop where
  first : ∀ {z x : ℝ}, 100000000 ≤ z → z^2 ≤ x → x ≤ z^3 → density z x ≤ c
  cube : ∀ {z : ℝ}, 100000000 ≤ z → density z (z^3) ≤ b₀

theorem BaseBounds.first_log (G : BaseBounds) {z x : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hlo : 2*log z ≤ log x) (hhi : log x ≤ 3*log z) :
    density z x ≤ c := by
  have hz0 : 0 < z := by linarith
  apply G.first hz
  · rw [← log_le_log_iff (by positivity : 0 < z^2) hx,log_pow]
    norm_num
    exact hlo
  · rw [← log_le_log_iff hx (by positivity : 0 < z^3),log_pow]
    norm_num
    exact hhi

theorem BaseBounds.cube_log (G : BaseBounds) {z x : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (he : log x = 3*log z) : density z x ≤ b₀ := by
  have hz0 : 0 < z := by linarith
  have heq : x = z^3 := by
    apply log_injOn_pos hx (by positivity : 0 < z^3)
    rw [log_pow]
    norm_num
    exact he
  rw [heq]
  exact G.cube hz

/-- There is a small surplus over the 0.5663 target throughout the fourth strip. -/
theorem fourth (H : SharpTheta) (G : BaseBounds) {z x : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hlo : 3*log z ≤ log x) (hhi : log x ≤ 4*log z) :
    density z x ≤ 56622/100000 := by
  let b := exp (log x / 3)
  have hb : log b = log x / 3 := log_exp _
  have hb0 : 0 < b := exp_pos _
  have hz0 : 0 < z := by linarith
  have hzb : z ≤ b := (log_le_log_iff hz0 hb0).mp (by linarith)
  have hL := log_cutoff_pos (hz.trans hzb)
  have hinner : ∀ q : ℕ, q.Prime → z ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ c := by
    intro q _ hq hqb
    have hq0 := hz0.trans_le hq
    have hU := log_le_log hz0 hq
    have hV := log_le_log hq0 hqb.le
    apply G.first_log (hz.trans hq) (div_pos hx hq0)
    · rw [log_div hx.ne' hq0.ne']
      linarith
    · rw [log_div hx.ne' hq0.ne']
      linarith
  have hstep := step H hx hz hzb (by norm_num [c] : 0 ≤ c) hinner
  have hc := G.cube_log (hz.trans hzb) hx (by linarith : log x = 3*log b)
  have he : 3/4 ≤ log z / log b := (le_div_iff₀ hL).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ log z/log b)
  unfold b₀ c delta B beta at *
  linarith only [hstep,hmul,he]

theorem iterate (H : SharpTheta) (G : BaseBounds) (n : ℕ)
    {z x : ℝ} (hz : 100000000 ≤ z) (hx : 0 < x) (hlo : 3*log z ≤ log x)
    (hhi : log x ≤ 9*log z) (hn : log x ≤ n*log z) : density z x ≤ h := by
  induction n generalizing z x with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith [log_cutoff_pos hz]
  | succ n ih =>
    by_cases hf : log x ≤ 4 * log z
    · exact (fourth H G hz hx hlo hf).trans (by norm_num [h])
    let b := exp (log x / 4)
    have hb : log b = log x / 4 := log_exp _
    have hb0 : 0 < b := exp_pos _
    have hz0 : 0 < z := by linarith
    have hzb : z ≤ b := (log_le_log_iff hz0 hb0).mp (by linarith)
    have hL := log_cutoff_pos (hz.trans hzb)
    have hinner : ∀ q : ℕ, q.Prime → z ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ h := by
      intro q _ hq hqb
      have hq0 := hz0.trans_le hq
      have hU := log_le_log hz0 hq
      have hV := log_le_log hq0 hqb.le
      have hN := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α:=ℝ) n)
      rw [Nat.cast_succ] at hn
      apply ih (hz.trans hq) (div_pos hx hq0)
      all_goals rw [log_div hx.ne' hq0.ne']
      · linarith
      · linarith
      · linarith
    have hstep := step H hx hz hzb (by norm_num [h] : 0 ≤ h) hinner
    have hc := fourth H G (hz.trans hzb) hx (by linarith : 3*log b ≤ log x) (by linarith)
    have he : 4/9 ≤ log z / log b := (le_div_iff₀ hL).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ log z/log b)
    unfold h delta B beta at *
    linarith only [hstep,hmul,he]

theorem middle (H : SharpTheta) (G : BaseBounds) {z x : ℝ}
    (hz : 100000000 ≤ z) (hx : 0 < x)
    (hlo : 3 ≤ log x/log z) (hhi : log x/log z ≤ 9) : density z x ≤ 5663/10000 := by
  have hL := log_cutoff_pos hz
  have hl := (le_div_iff₀ hL).mp hlo
  have hu := (div_le_iff₀ hL).mp hhi
  exact iterate H G 9 hz hx hl hu (by simpa only [Nat.cast_ofNat] using hu)

end Arratia.Buchstab
