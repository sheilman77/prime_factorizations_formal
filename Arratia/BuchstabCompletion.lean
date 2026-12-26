module

public import Arratia.Frontier
public import Arratia.BuchstabCompact

@[expose] public section

/-!
# A fourth-power alternative for the remaining inequalities

The two finite tests share a common finite index set. The infinite test
only concerns the open interval between the cube and the fourth power.
-/
namespace Arratia.Buchstab.Decay
open Arithmetic Real Geometric

structure Finite : Prop where
  discrepancy : Low
  master : ∀ p m : ℕ, Frontier p m → p < cutoff → m < p^4 → Master p m

def indices : Set (ℕ × ℕ) :=
  {a | a.1.Prime ∧ 59 ≤ a.1 ∧ a.1 < cutoff ∧ a.1^2 ≤ a.2 ∧
    (a.2 < a.1^4 ∨ a.2 < 512^4)}

theorem finite_indices : indices.Finite := by
  apply ((Set.finite_Iio cutoff).prod (Set.finite_Iio (cutoff^4))).subset
  rintro ⟨p,m⟩ ⟨_,_,hT,_,hm⟩
  refine ⟨hT,?_⟩
  rcases hm with h|h
  · exact h.trans_le (Nat.pow_le_pow_left hT.le 4)
  · exact h.trans_le (Nat.pow_le_pow_left (by decide : 512 ≤ cutoff) 4)

theorem test_iff :
    Finite ↔ ∀ a ∈ indices, SmallTail.error a.1 a.2 ≤ 7 * size a.1 a.2 ∧
      (Frontier a.1 a.2 → a.2 < a.1^4 → Master a.1 a.2) := by
  constructor
  · rintro H ⟨p,m⟩ ⟨hp,hp',hT,hm,h⟩
    exact ⟨H.discrepancy p m hp hp' hT hm h,fun hf h₄ => H.master p m hf hT h₄⟩
  intro h
  constructor
  · intro p m hp hp' hT hm he
    exact (h (p,m) ⟨hp,hp',hT,hm,he⟩).1
  · intro p m hf hT h₄
    have hp := hf.threshold
    exact (h (p,m) ⟨hf.prior.1,by change 59 ≤ p; omega,hT,hf.square.le,.inl h₄⟩).2 hf h₄

theorem master_of_compact (H : Finite) (G : Fourth) :
    ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y := by
  apply master_iff_frontier.mpr
  intro p m hf
  rcases lt_or_ge p cutoff with hT|hT
  · rcases lt_or_ge m (p^4) with h|h
    · exact H.master p m hf hT h
    exact fourth_power (initial H.discrepancy G) hf.prior.1 hf.threshold.le h
  exact all_large H.discrepancy G hf.prior.1 hT hf.square.le

theorem arratia_of_compact (H : Finite) (G : Fourth) : ArratiaConjecture :=
  arratiaConjecture_of_master (master_of_compact H G)

theorem arratia_of_compact_theta (H : Finite) (G : SharpTheta) : ArratiaConjecture :=
  arratia_of_compact H (fourth_of_theta G)

end Arratia.Buchstab.Decay
