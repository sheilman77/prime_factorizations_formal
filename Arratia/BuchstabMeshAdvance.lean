module

public import Arratia.BuchstabMeshPanel
public import Arratia.GridResults

@[expose] public section

/-!
# A verified transition between two neighboring panel endpoints

The Euler product has scale 10^12. Each logarithmic quantity has scale
10^9. Every conversion to a natural number rounds in the required direction.
-/
namespace Arratia.Buchstab.Mesh
open Arithmetic Real Product

structure State (q a b l t u : ℕ) : Prop where
  productLo : (a:ℝ) ≤ Grid.D * alpha q
  productHi : Grid.D * alpha q ≤ (b:ℝ)
  momentLo : (l:ℝ) ≤ scale * moment q
  thetaLo : (t:ℝ) ≤ scale * thetaBelow q
  thetaHi : (scale:ℝ) * thetaBelow q ≤ u

theorem advance {s w c a b l t u : ℕ} (hs : 2 ≤ s) (hw : w ≤ s)
    (hv : State s a b l t u) (h : Panel s (s+w) w c) :
    State (s+w) (a*(s-c)/s) (b*(s+w)/(s+w+c)+1) (l+c*lowerLog s/(s+w))
      (t+c*lowerLog s) (u+c*upperLog (s+w)) := by
  have hs0 : 0 < s := by omega
  have he0 : 0 < s+w := by omega
  have hc := h.size.trans hw
  have hD : (0:ℝ) ≤ Grid.D := by positivity
  have hS : (0:ℝ) ≤ scale := by positivity
  have hl := mul_le_mul_of_nonneg_left (logs hs0).1 (Nat.cast_nonneg (α:=ℝ) c)
  have hu := mul_le_mul_of_nonneg_left (logs he0).2 (Nat.cast_nonneg (α:=ℝ) c)
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (quotient_bounds _ hs0).1.trans ?_
    rw [Nat.cast_mul,Nat.cast_sub hc,div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hv.productLo
      (sub_nonneg.mpr (show (c:ℝ) ≤ s by exact_mod_cast hc))
    exact hm.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h.productLo hD)
  · rw [Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (quotient_bounds _ (by omega : 0 < s+w+c)).2
    rw [Nat.cast_mul,Nat.cast_add (s+w) c,le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hv.productHi (Nat.cast_nonneg (α:=ℝ) (s+w))
    refine le_trans ?_ hm
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h.productHi hD
  · rw [Nat.cast_add]
    have hm := quotient_bounds (c*lowerLog s) he0
    have hf := hm.1
    rw [Nat.cast_mul] at hf
    refine (add_le_add hv.momentLo (hf.trans
      (div_le_div_of_nonneg_right hl (by positivity : (0:ℝ) ≤ ((s+w:ℕ):ℝ))))).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.momentLo hS)
  · rw [Nat.cast_add,Nat.cast_mul]
    refine (add_le_add hv.thetaLo hl).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.thetaLo hS)
  · rw [Nat.cast_add,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left h.thetaHi hS).trans ?_
    exact le_trans (le_of_eq (by ring)) (add_le_add hv.thetaHi hu)

def Covers (s e : ℕ) : Prop :=
  ∀ q : ℕ, s ≤ q → q < e →
    (561:ℝ)/1000 ≤ alpha q * log q ∧ theta q ≤ (1017:ℝ)/1000*q

theorem covers {s w a b l t u : ℕ} (hs : 2 ≤ s) (hv : State (s+w) a b l t u)
    (hθ : s+w ≤ 216000 ∨ 1000*u ≤ 1017*scale*s)
    (hα : 561000000*Grid.D ≤ a*lowerLog s) : Covers s (s+w) := by
  intro q hq hq'
  have hs0 : 0 < s := by omega
  have hsq : (s:ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · have htest : 561000000*(Grid.D:ℝ) ≤ (a:ℝ)*lowerLog s := by exact_mod_cast hα
    have hl := (logs hs0).1.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) hsq) (by positivity))
    have hh := hv.productLo.trans (mul_le_mul_of_nonneg_left
      (ThetaSeven.alpha_antitone hq'.le) (by positivity))
    have hlog := mul_le_mul hh hl (Nat.cast_nonneg (α:=ℝ) _)
      ((Nat.cast_nonneg (α:=ℝ) a).trans hh)
    norm_num [scale,Grid.D] at htest hlog
    linarith only [htest,hlog]
  · rcases hθ with hθ | hθ
    · exact Grid.thetaReal q (by positivity)
        (by exact_mod_cast (show q ≤ 216000 by omega))
    have htest : 1000*(u:ℝ) ≤ 1017*scale*(s:ℝ) := by exact_mod_cast hθ
    have hl : theta q ≤ thetaBelow (s+w) := by
      rw [Grid.theta_succ]
      unfold thetaBelow
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hlt,hp⟩ := mem_primesBelow.mp hp
        exact mem_primesBelow.mpr ⟨by omega,hp⟩
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (mem_primesBelow.mp hp).2.one_le)
    have hh := (mul_le_mul_of_nonneg_left hl (by positivity)).trans hv.thetaHi
    norm_num [scale] at htest hh
    linarith only [htest,hh,hsq]

end Arratia.Buchstab.Mesh
