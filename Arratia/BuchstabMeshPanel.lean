module

public import Arratia.BuchstabMeshBits
public import Arratia.BuchstabAbel
public import Arratia.ProductMoment
public import Arratia.ThetaSeven

@[expose] public section

/-!
# Directed estimates on a single panel

The ratio alpha(s+n)/alpha(s) lies between (s-c)/s and e/(e+c),
where c counts primes in [s,s+n) and s+n ≤ e. This works even if a
panel consists of one prime. The same count controls both theta and
the logarithmic prime moment.
-/
namespace Arratia.Buchstab.Mesh
open Arithmetic Real Product

structure Panel (s e n c : ℕ) : Prop where
  productLo : alpha s * ((s:ℝ)-c) ≤ alpha (s+n)*s
  productHi : alpha (s+n)*((e:ℝ)+c) ≤ alpha s*e
  momentLo : moment s + c * (log s / e) ≤ moment (s+n)
  thetaLo : thetaBelow s + c * log s ≤ thetaBelow (s+n)
  thetaHi : thetaBelow (s+n) ≤ thetaBelow s + c * log e
  size : c ≤ n

theorem panel_prime {s e n c : ℕ} (hs : 2 ≤ s) (hn : s+n < e)
    (hp : (s+n).Prime) (h : Panel s e n c) : Panel s e (n+1) (c+1) := by
  have hs' : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hq : 1 < ((s+n:ℕ):ℝ) := by exact_mod_cast hp.one_lt
  have hq0 : 0 < ((s+n:ℕ):ℝ) := by linarith
  have hl : (s:ℝ) ≤ ((s+n:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right s n
  have hu : ((s+n:ℕ):ℝ) ≤ e := by exact_mod_cast hn.le
  have hm := ThetaSeven.alpha_antitone (Nat.le_add_right s n)
  have han := alpha_nonneg (s+n)
  have ha : alpha (s+n+1) = alpha (s+n) - alpha (s+n) / ((s+n:ℕ):ℝ) := by
    rw [alpha_succ,if_pos hp,mul_sub,mul_one,div_eq_mul_inv]
  have hv : alpha (s+n) / ((s+n:ℕ):ℝ)*s ≤ alpha s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hq0]
    exact mul_le_mul hm hl (by positivity) (alpha_nonneg _)
  have hw : alpha (s+n) ≤ alpha (s+n) / ((s+n:ℕ):ℝ)*((e:ℝ)+c) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hq0]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) c]) han
  have ha' := (ThetaSeven.alpha_antitone (Nat.le_succ (s+n)))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨?_,?_,?_,?_,?_,by omega⟩
  · rw [← Nat.add_assoc,ha,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,hv]
  · rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    have hid : alpha (s+n+1)*((e:ℝ)+((c:ℝ)+1)) =
        alpha (s+n+1)*((e:ℝ)+c)+alpha (s+n+1) := by ring
    rw [hid]
    conv_lhs => lhs; rw [ha]
    linarith only [h₂,hw,ha']
  · rw [← Nat.add_assoc,moment_succ,if_pos hp,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,← add_assoc]
    exact add_le_add h₃ (div_le_div₀ (log_nonneg hq.le)
      (log_le_log (by positivity) hl) (by linarith) (by linarith))
  · rw [← Nat.add_assoc,theta_step hp,Nat.cast_succ]
    linarith only [h₄,log_le_log (by positivity) hl]
  · rw [← Nat.add_assoc,theta_step hp,Nat.cast_succ]
    linarith only [h₅,log_le_log hq0 hu]

theorem panel {s e n : ℕ} (hs : 2 ≤ s) (hn : s+n ≤ e) :
    Panel s e n (count s n) := by
  induction n with
  | zero =>
    simp only [count,Finset.range_zero,Finset.sum_empty]
    constructor <;> simp
  | succ n ih =>
    have h := ih (by omega)
    rw [count,Finset.sum_range_succ]
    by_cases hp : (s+n).Prime
    · rw [if_pos hp]
      exact panel_prime hs (by omega) hp h
    rw [if_neg hp,add_zero]
    change Panel s e (n+1) (count s n)
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    refine ⟨?_,?_,?_,?_,?_,by omega⟩
    · rwa [← Nat.add_assoc,alpha_succ,if_neg hp]
    · rwa [← Nat.add_assoc,alpha_succ,if_neg hp]
    · rwa [← Nat.add_assoc,moment_succ,if_neg hp,add_zero]
    · rwa [← Nat.add_assoc,theta_skip hp]
    · rwa [← Nat.add_assoc,theta_skip hp]

end Arratia.Buchstab.Mesh
