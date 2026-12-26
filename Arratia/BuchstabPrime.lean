module

public import Arratia.BuchstabPanels
public import Arratia.BuchstabBootstrap

@[expose] public section

/-!
# Prime estimates sufficient for the first strip

The two-sided bounds for pi and theta are explicit propositions. Every
transition to a finite sum and every logarithmic kernel below is proved.
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def A : ℝ := 13/5
noncomputable def gamma₀ : ℝ := 46/1000000000
noncomputable def Q (t : ℝ) := 1+gamma₀+t+A*t^2
noncomputable def P (K t : ℝ) := 1+t+K*t^2

theorem A_pos : 0 < A := by norm_num [A]

structure LoosePi : Prop where
  upper : ∀ t : ℝ, 100000000 ≤ t → (primeCount t:ℝ) ≤ t/log t * Q (1/log t)
  lower : ∀ t : ℝ, 100000000 ≤ t → t/log t * P 0 (1/log t) ≤ primeCount t

/-- These are the stronger pi bounds in the manuscript. -/
structure SharpPi : Prop where
  upper : ∀ t : ℝ, 100000000 ≤ t →
    (primeCount t:ℝ) ≤ t/log t * P (253816/100000) (1/log t)
  lower : ∀ t : ℝ, 100000000 ≤ t → t/log t * P 2 (1/log t) ≤ primeCount t

theorem SharpPi.loose (J : SharpPi) : LoosePi where
  upper t ht := (J.upper t ht).trans (mul_le_mul_of_nonneg_left
    (by unfold P Q A gamma₀; linarith [sq_nonneg (1/log t)])
    (div_nonneg (by linarith) (log_cutoff_pos ht).le))
  lower t ht := le_trans (mul_le_mul_of_nonneg_left
    (by unfold P; linarith [sq_nonneg (1/log t)])
    (div_nonneg (by linarith) (log_cutoff_pos ht).le)) (J.lower t ht)

theorem rank_le {z : ℝ} (hz : 100000000 ≤ z) : rank ⌈z⌉₊ ≤ (primeCount z:ℝ) := by
  unfold rank primeCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq,hp⟩ := mem_primesBelow.mp hq
  exact mem_primesUpTo.mpr ⟨(Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr
    (Nat.lt_ceil.mp hq).le,hp⟩

theorem sum_upper (H : LoosePi) {x z : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) :
    (∑ q ∈ band ⌈z⌉₊ (topIndex x), (primeCount (x/q) : ℝ)) ≤
      x * ((1+gamma₀)*panel z x 1 + panel z x 2 + A * panel z x 3) := by
  have hzx := le_sqrt_of_sq_le hlo
  have hx : 0 ≤ x := (sq_nonneg _).trans hlo
  unfold panel
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨_,hqs,hp⟩ := mem_top.mp hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hsx : √x ≤ x/q := (le_div_iff₀ hq0).mpr
    ((mul_le_mul_of_nonneg_left hqs (sqrt_nonneg _)).trans_eq (mul_self_sqrt hx))
  apply le_trans (H.upper _ ((hz.trans hzx).trans hsx))
  unfold Q
  exact le_of_eq (by ring)

noncomputable def errTerm (d w u : ℝ) := d*(w/(u-1))*Q (w/(u-1))
noncomputable def mainTerm (w u : ℝ) :=
  Q (w/u)/u - 2*w/u^2 * (P 0 (2*w/u))^2 +
    B * ((1+gamma₀)*I₁ u + w * I₂ u + A*w^2 * I₃ u)

set_option maxHeartbeats 600000 in
theorem panel_sum (H : SharpTheta) {z x u : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    log z * ((1+gamma₀)*panel z x 1 + panel z x 2 + A * panel z x 3) ≤
      B * ((1+gamma₀)*I₁ u + (1/log z)*I₂ u + A*(1/log z)^2*I₃ u) +
        errTerm (initialError z) (1/log z) u := by
  have hL := log_cutoff_pos hz
  have ht : 0 < u-1 := by linarith
  have h₁ := panel_bound H hz hx hu hlog (by decide : 1 ≤ 3) deriv_F₁ (diff₁ hz hx hu hlog)
  have h₂ := panel_bound H hz hx hu hlog (by decide : 2 ≤ 3) deriv_F₂ (diff₂ hz hx hu hlog)
  have h₃ := panel_bound H hz hx hu hlog (le_rfl : 3 ≤ 3) deriv_F₃ (diff₃ hz hx hu hlog)
  have hg : 0 ≤ 1+gamma₀ := by norm_num [gamma₀]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hg) h₂) (mul_le_mul_of_nonneg_left h₃ A_pos.le)) hL.le)
  unfold errTerm Q
  exact le_of_eq (by field_simp; ring)

theorem sqrt_lower (H : LoosePi) {x z u : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    2*(1/log z)/u^2 * (P 0 (2*(1/log z)/u))^2 ≤
      log z / x * ((primeCount (√x):ℝ)^2 / 2) := by
  have hzx := le_sqrt_of_sq_le hlo
  have hs := hz.trans hzx
  have hL := log_cutoff_pos hz
  have hS := log_cutoff_pos hs
  have hx : 0 < x := by nlinarith
  have hu0 : 0 < u := by linarith
  have h0 : 0 ≤ √x / log (√x) * P 0 (1/log (√x)) := by unfold P; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ h0 (H.lower _ hs) 2) (by norm_num : (0:ℝ) ≤ 2)) (div_pos hL hx).le)
  rw [log_sqrt hx.le,hlog,mul_pow,div_pow,sq_sqrt hx.le]
  have he : 1/(u * log z/2) = 2*(1/log z)/u := by field_simp
  rw [he]
  exact le_of_eq (by field_simp)

theorem sqrt_upper (H : LoosePi) {x z u : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    log z / x * ((primeCount (√x):ℝ)/2) ≤ Q (2*(1/log z)/u)/(u*√x) := by
  have hs := hz.trans (le_sqrt_of_sq_le hlo)
  have hL := log_cutoff_pos hz
  have hx : 0 < x := by nlinarith
  have hu0 : 0 < u := by linarith
  have hs0 := sqrt_pos.mpr hx
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (H.upper _ hs) (by norm_num : (0:ℝ) ≤ 2))
    (div_pos hL hx).le) ?_
  rw [log_sqrt hx.le,hlog]
  have he : 1/(u * log z/2) = 2*(1/log z)/u := by field_simp
  rw [he]
  apply le_of_eq
  field_simp
  rw [sq_sqrt hx.le]

theorem rank_upper (H : LoosePi) {x z : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) :
    log z / x * (rank ⌈z⌉₊^2 / 2) ≤
      z^2/x * ((1/log z)/2*(Q (1/log z))^2) := by
  have hL := log_cutoff_pos hz
  have h0 : 0 ≤ rank ⌈z⌉₊ := Nat.cast_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ h0 ((rank_le hz).trans (H.upper z hz)) 2)
    (by norm_num : (0:ℝ) ≤ 2)) (div_pos hL hx).le) ?_
  exact le_of_eq (by field_simp)

theorem top_upper (H : LoosePi) {x z u : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) (hu : 2 ≤ u) (hlog : log x = u*log z) :
    log z / x * (primeCount x:ℝ) ≤ Q ((1/log z)/u)/u := by
  have hx : 100000000 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hL := log_cutoff_pos hz
  refine le_trans (mul_le_mul_of_nonneg_left (H.upper x hx) (div_pos hL hx0).le) ?_
  rw [hlog,show 1/(u*log z) = (1/log z)/u by ring]
  exact le_of_eq (by field_simp)

end Arratia.Buchstab
