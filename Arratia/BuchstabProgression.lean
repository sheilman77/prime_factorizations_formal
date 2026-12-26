module

public import Arratia.BuchstabPotential

@[expose] public section

/-!
# Propagating one endpoint comparison to all larger real arguments
-/

namespace Arratia.Buchstab
open Arithmetic Real

def Sandwich (t : ℝ) : Prop := target 0 (1/5) t ≤ D t ∧ D t ≤ target beta A t

theorem segment_increase {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hder : ∀ t, a ≤ t → t ≤ b → HasDerivAt f (g t) t)
    (hpos : ∀ t, a < t → t < b → 0 ≤ g t) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with he | he
  · rw [he]
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f g he
    (fun t h => (hder t h.1 h.2).continuousAt.continuousWithinAt)
    (fun t h => hder t h.1.le h.2.le)
  have h₁ := hpos t ht.1 ht.2
  rw [ht',le_div_iff₀ (sub_pos.mpr he),zero_mul] at h₁
  exact sub_nonneg.mp h₁

theorem Sandwich.segment (H : SharpTheta) {n : ℕ} (hn : 100000000 ≤ (n:ℝ))
    {x : ℝ} (hx : (n:ℝ) ≤ x) (hx' : x ≤ n+1) (hs : Sandwich n) : Sandwich x := by
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have he : Dₙ n x = D x := Dₙ_interval hn1 hx hx'
  have he' : Dₙ n n = D n := Dₙ_eq (Nat.floor_natCast _)
  have hfloor : ∀ t : ℝ, (n:ℝ) < t → t < x → ⌊t⌋₊ = n := by
    intro t ht hu
    exact (Nat.floor_eq_iff (by linarith : 0 ≤ t)).mpr ⟨ht.le,hu.trans_le hx'⟩
  have hlo := segment_increase hx
    (f := fun t => Dₙ n t - target 0 (1/5) t)
    (g := fun t => theta n/(t*(log t)^2) - slope 0 (1/5) t)
    (fun t ht _ => (Dₙ_deriv n (by linarith : 1 < t)).sub (target_deriv _ _ (by linarith)))
    (fun t ht hu => sub_nonneg.mpr (lower_deriv H (hn.trans ht.le) (hfloor t ht hu)))
  have hhi := segment_increase hx
    (f := fun t => target beta A t - Dₙ n t)
    (g := fun t => slope beta A t - theta n/(t*(log t)^2))
    (fun t ht _ => (target_deriv _ _ (by linarith : 1 < t)).sub (Dₙ_deriv n (by linarith)))
    (fun t ht hu => sub_nonneg.mpr (upper_deriv H (hn.trans ht.le) (hfloor t ht hu)))
  rw [he,he'] at hlo hhi
  exact ⟨sub_nonneg.mp ((sub_nonneg.mpr hs.1).trans hlo),
    sub_nonneg.mp ((sub_nonneg.mpr hs.2).trans hhi)⟩

theorem propagate (H : SharpTheta) (ht : Sandwich 100000000) {x : ℝ}
    (hx : 100000000 ≤ x) : Sandwich x := by
  have hi : ∀ n : ℕ, 100000000 ≤ n → Sandwich n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simpa only [Nat.cast_ofNat] using ht
    | succ n hn ih =>
      rw [Nat.cast_succ]
      exact Sandwich.segment H (by exact_mod_cast hn) (by linarith) le_rfl ih
  have hf : 100000000 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by simpa)
  exact Sandwich.segment H (by exact_mod_cast hf) (Nat.floor_le (by linarith : 0 ≤ x))
    (Nat.lt_floor_add_one x).le (hi _ hf)

theorem loose_of_sandwich (H : SharpTheta) (ht : Sandwich 100000000) : LoosePi where
  upper t hu := by
    have hL := log_cutoff_pos hu
    have hd := (propagate H ht hu).2
    have hθ := div_le_div_of_nonneg_right (H.upper t hu) hL.le
    have he : target beta A t + B*t / log t ≤ t/log t * Q (1/log t) := by
      have h := div_nonneg (by linarith : 0 ≤ t) hL.le
      unfold target B Q beta gamma₀
      exact le_of_eq (by ring)
    unfold D at hd
    linarith only [hd,hθ,he]
  lower t hu := by
    have hL := log_cutoff_pos hu
    have hd := (propagate H ht hu).1
    have hθ := div_le_div_of_nonneg_right (H.lower t hu) hL.le
    have he : t/log t * P 0 (1/log t) = target 0 (1/5) t +
        t * (1-1/5/(log t)^2) / log t := by unfold target P; ring
    unfold D at hd
    linarith only [hd,hθ,he]

end Arratia.Buchstab
