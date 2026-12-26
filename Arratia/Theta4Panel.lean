module

public import Arratia.Theta4Mesh
public import Arratia.Buchstab

@[expose] public section

/-!
# Real-variable bounds inside one panel

Bounds at integer endpoints refer to primes strictly below the endpoint.
Thus all real arguments x in a half-open interval [s,e) use subsets
of the primes counted by the upper endpoint.
-/
namespace Arratia.Theta4.Mesh
open Arithmetic Real Product Buchstab

structure State (s r t u : ℕ) : Prop where
  num : rank s = (r:ℝ)
  thetaLo : (t:ℝ) ≤ scale * thetaBelow s
  thetaHi : (scale:ℝ) * thetaBelow s ≤ u

def Covers (s e : ℕ) : Prop :=
  ∀ x : ℝ, 216000 ≤ x → (s:ℝ) ≤ x → x < e →
    (996:ℝ)/1000*x ≤ theta x ∧ theta x ≤ (1009:ℝ)/1000*x ∧
    x/log x * (996/1000 + (119:ℝ)/100/log x) ≤ (primeCount x:ℝ) ∧
    (primeCount x:ℝ) ≤ x/log x * (1009/1000 + (110:ℝ)/100/log x)

theorem mono {s e : ℕ} (h : s ≤ e) :
    rank s ≤ rank e ∧ thetaBelow s ≤ thetaBelow e := by
  have hs : primesBelow s ⊆ primesBelow e := by
    intro p hp
    obtain ⟨hlt,hp⟩ := mem_primesBelow.mp hp
    exact mem_primesBelow.mpr ⟨hlt.trans_le h,hp⟩
  constructor
  · unfold rank
    exact_mod_cast Finset.card_le_card hs
  · apply Finset.sum_le_sum_of_subset_of_nonneg hs
    intro p hp _
    exact log_nonneg (by exact_mod_cast (mem_primesBelow.mp hp).2.one_le)

theorem pi_lower {x : ℝ} {s e r : ℕ} (hx : 216000 ≤ x) (hxe : x ≤ e)
    (hr : (r:ℝ) ≤ primeCount x)
    (hl : (lowerLog s:ℝ) ≤ scale * log x) (hu : (scale:ℝ) * log x ≤ upperLog e)
    (hc : e*(996*scale*upperLog e + 1190*scale^2) ≤ 1000*r*lowerLog s ^ 2) :
    x/log x * (996/1000 + (119:ℝ)/100/log x) ≤ (primeCount x:ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hp := log_pos (by linarith : 1 < x)
  have ht : (e:ℝ)*(996*scale*upperLog e + 1190*(scale:ℝ)^2) ≤
      1000*(r:ℝ)*(lowerLog s:ℝ)^2 := by exact_mod_cast hc
  have ha := mul_le_mul hr (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
    (sq_nonneg _) (Nat.cast_nonneg _)
  have hb := mul_le_mul hxe (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 996*scale))
    (le_refl (1190*(scale:ℝ)^2))) (by positivity) (by positivity)
  norm_num [scale] at ht ha hb
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
  have he : x/log x * (996/1000 + 119/100/log x) * (log x)^2 =
      996/1000*x*log x + 119/100*x := by field_simp
  rw [he]
  linarith only [ht,ha,hb]

theorem pi_upper {x : ℝ} {s e R : ℕ} (hx : 216000 ≤ x) (hsx : (s:ℝ) ≤ x)
    (hR : (primeCount x:ℝ) ≤ R)
    (hl : (lowerLog s:ℝ) ≤ scale * log x) (hu : (scale:ℝ) * log x ≤ upperLog e)
    (hc : 1000*R*upperLog e ^ 2 ≤ s*(1009*scale*lowerLog s + 1100*scale^2)) :
    (primeCount x:ℝ) ≤ x/log x * (1009/1000 + (110:ℝ)/100/log x) := by
  have hx0 : 0 ≤ x := by linarith
  have hp := log_pos (by linarith : 1 < x)
  have ht : 1000*(R:ℝ)*(upperLog e:ℝ)^2 ≤
      (s:ℝ)*(1009*scale*lowerLog s + 1100*(scale:ℝ)^2) := by exact_mod_cast hc
  have ha := mul_le_mul hR (pow_le_pow_left₀ (by positivity) hu 2)
    (sq_nonneg _) (Nat.cast_nonneg _)
  have hb := mul_le_mul hsx (add_le_add
    (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 1009*scale))
    (le_refl (1100*(scale:ℝ)^2))) (by positivity) (by positivity)
  norm_num [scale] at ht ha hb
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
  have he : x/log x * (1009/1000 + 110/100/log x) * (log x)^2 =
      1009/1000*x*log x + 110/100*x := by field_simp
  rw [he]
  linarith only [ht,ha,hb]

theorem covers {s e r t u R T U : ℕ} (hs : 2 ≤ s) (hv : State s r t u)
    (hv' : State e R T U) (h : test s e r R t U) : Covers s e := by
  intro x hx hsx hxe
  have hx0 : 0 ≤ x := by linarith
  have he : 216000 < e := by exact_mod_cast hx.trans_lt hxe
  obtain ⟨ht,hu,ha,hb⟩ := h.resolve_left (not_le_of_gt he)
  have hs0 : 0 < s := by omega
  have he0 : 0 < e := by omega
  have hl := (logs hs0).1.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) hsx) (by positivity))
  have hh := (mul_le_mul_of_nonneg_left
    (log_le_log (by linarith : 0 < x) hxe.le) (Nat.cast_nonneg (α:=ℝ) scale)).trans (logs he0).2
  have hm := mono ((Nat.le_floor hsx).trans (Nat.le_succ _))
  have hn := mono (Nat.succ_le_of_lt ((Nat.floor_lt hx0).mpr hxe))
  refine ⟨?_,?_,pi_lower hx hxe.le (hv.num.symm.trans_le hm.1) hl hh ha,
    pi_upper hx hsx (hn.1.trans_eq hv'.num) hl hh hb⟩
  · have hc : 996*(scale:ℝ)*e ≤ 1000*t := by exact_mod_cast ht
    have hθ : (t:ℝ) ≤ scale * theta x :=
      hv.thetaLo.trans (mul_le_mul_of_nonneg_left hm.2 (by positivity))
    norm_num [scale] at hc hθ
    linarith only [hc,hθ,hxe]
  · have hc : 1000*(U:ℝ) ≤ 1009*scale*(s:ℝ) := by exact_mod_cast hu
    have hθ : (scale:ℝ) * theta x ≤ U :=
      (mul_le_mul_of_nonneg_left hn.2 (by positivity)).trans hv'.thetaHi
    norm_num [scale] at hc hθ
    linarith only [hc,hθ,hsx]

end Arratia.Theta4.Mesh
