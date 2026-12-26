module

public import Arratia.Upper4Strip

@[expose] public section

/-!
# Fourth-power bound down to z = 216000

A single half-open Buchstab identity is enough here. The endpoint at
the real cube root is bounded separately. No rounding of that split
point occurs.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

noncomputable def δ : ℝ := 28/10000

theorem reciprocal_good {a b : ℝ} (ha : 216000 ≤ a) :
    GoodWeight a b (fun t => 1/(t*(log t)^2)) (fun t => -(1/log t)) := by
  refine ⟨fun t ht _ => ?_,fun u v hu huv _ => ?_,fun u v hu huv _ => ?_⟩
  · have ht0 : 0 < t := by linarith
    positivity
  · have hu0 : 0 < u := by linarith
    have hL := log_min (ha.trans hu)
    have hlog := log_le_log hu0 huv
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul huv
      (pow_le_pow_left₀ hL.le hlog 2) (sq_nonneg _) (by linarith))
  · have hu0 : 0 < u := by linarith
    have hv0 := hu0.trans_le huv
    have hU := log_min (ha.trans hu)
    have hV := log_min ((ha.trans hu).trans huv)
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

/-- Use a half-open interval of primes, with the cube root excluded.
The initial error D / log a is bounded by 0.0028. -/
theorem reciprocal {t a b : ℝ} (H : PrimeBounds t) (ha : t ≤ a) (hab : a ≤ b) :
    ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, 1/((q:ℝ)*log q) ≤
      U * (1/log a - 1/log b) + δ / log a := by
  have hmin := H.minimum.trans ha
  have ha0 : 0 < a := by linarith
  have hL := log_min hmin
  have h := abel_sum H ha hab (reciprocal_good hmin)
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
    have hd : D ≤ δ * log a := by
      unfold D δ
      linarith only [(log_slope hmin).1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd ha0.le)
      (by positivity : 0 ≤ 1/(a*(log a)^2))).trans_eq (by field_simp)

theorem phi_le {z x C : ℝ} (hz : 216000 ≤ z) (hx : 0 < x)
    (hd : density z x ≤ C) : phi z x ≤ C * x / log z := by
  rw [le_div_iff₀ (log_min hz),mul_comm]
  exact (div_le_iff₀ hx).mp hd

/-- Transfer a uniform bound for the inner rough counts through one
application of the Buchstab identity. -/
theorem step {t x a b C : ℝ} (H : PrimeBounds t) (hx : 0 < x)
    (ha : t ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hinner : ∀ q : ℕ, q.Prime → a ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ C) :
    density a x ≤ log a / log b * density b x +
      C * (U * (1-log a/log b) + δ) := by
  have hmin := H.minimum.trans ha
  have hA := log_min hmin
  have hB := log_min (hmin.trans hab)
  have hsum :
      ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, phi q (x/q) ≤ C*x * (U*(1/log a - 1/log b)+δ/log a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal H ha hab) (mul_nonneg hC hx.le))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨haq,hqb,hp⟩ := mem_band.mp hq
    have haq' := Nat.ceil_le.mp haq
    have hqb' := Nat.lt_ceil.mp hqb
    have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    have hi := phi_le (hmin.trans haq') (div_pos hx hq0)
      (hinner q hp haq' hqb')
    exact hi.trans_eq (by ring)
  unfold density
  rw [halfOpen_real hab x]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hA.le) hx.le) ?_
  exact le_of_eq (by field_simp)

/-- All prime divisors in the sum lie below the real cube root b.
Consequently x/q is in the first strip for q, and log z / log b ≥ 3/4. -/
theorem fourth {t z x : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hx : 0 < x) (hlo : 3*log z ≤ log x) (hhi : log x ≤ 4*log z) :
    density z x ≤ 5876/10000 := by
  have hmin := H.minimum.trans hz
  let b := exp (log x / 3)
  have hb : log b = log x / 3 := log_exp _
  have hb0 : 0 < b := exp_pos _
  have hz0 : 0 < z := by linarith
  have hzb : z ≤ b := (log_le_log_iff hz0 hb0).mp (by linarith)
  have hL := log_min (hmin.trans hzb)
  have hinner : ∀ q : ℕ, q.Prime → z ≤ (q:ℝ) → (q:ℝ) < b → density q (x/q) ≤ 5864/10000 := by
    intro q _ hq hqb
    have hq0 := hz0.trans_le hq
    have hU := log_le_log hz0 hq
    have hV := log_le_log hq0 hqb.le
    apply first H (hz.trans hq) (div_pos hx hq0)
    · rw [log_div hx.ne' hq0.ne']
      linarith
    · rw [log_div hx.ne' hq0.ne']
      linarith
  have hstep := step H hx hz hzb (by norm_num : (0:ℝ) ≤ 5864/10000) hinner
  have hc := endpoint H (hz.trans hzb) hx (by linarith : log x = 3*log b)
  have he : 3/4 ≤ log z / log b := (le_div_iff₀ hL).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ log z/log b)
  unfold U δ at hstep
  linarith only [hstep,hmul,he]

/-- The estimate holds throughout the closed range from the square to
the fourth power, including the cube transition. -/
theorem through_fourth {t z x : ℝ} (H : PrimeBounds t) (hz : t ≤ z)
    (hlo : z^2 ≤ x) (hhi : x ≤ z^4) : density z x ≤ 5876/10000 := by
  have hmin := H.minimum.trans hz
  have hz0 : 0 < z := by linarith
  have hx := (pow_pos hz0 2).trans_le hlo
  have hl := log_le_log (pow_pos hz0 2) hlo
  have hu := log_le_log hx hhi
  rw [log_pow] at hl hu
  norm_num at hl hu
  rcases le_total (log x) (3*log z) with h|h
  · exact (first H hz hx hl h).trans (by norm_num)
  · exact fourth H hz hx h hu

/-- Specialize at integer thresholds and counts. No primality or
roughness hypotheses on the arguments are needed. -/
theorem natural {t : ℕ} (H : PrimeBounds t) {p m : ℕ} (hpT : t ≤ p)
    (h₂ : p^2 ≤ m) (h₄ : m ≤ p^4) :
    log p * (roughCount p m:ℝ)/m ≤ (5876:ℝ)/10000 := by
  have h := through_fourth H (by exact_mod_cast hpT : (t:ℝ) ≤ p)
    (by exact_mod_cast h₂ : (p:ℝ)^2 ≤ m) (by exact_mod_cast h₄)
  simpa only [density,phi_nat] using h

end Arratia.Upper4
