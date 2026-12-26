module

public import Arratia.BuchstabMeshAdvance

@[expose] public section

/-! # Soundness and composition of the grouped panel certificates -/
namespace Arratia.Buchstab.Mesh
open Bits Product

def Span (s e a b l t u A B L T U : ℕ) : Prop :=
  State s a b l t u → State e A B L T U ∧ Covers s e

theorem join {s m e a b l t u c d i v z A B L T U : ℕ}
    (h : Span s m a b l t u c d i v z)
    (g : Span m e c d i v z A B L T U) : Span s e a b l t u A B L T U := by
  intro hs
  obtain ⟨hm,h₁⟩ := h hs
  obtain ⟨he,h₂⟩ := g hm
  exact ⟨he,fun q hq hq' => if h : q < m then h₁ q hq h else h₂ q (by omega) hq'⟩

theorem run_sound {s w k x a b l t u A B L T U : ℕ}
    (hs : 2 ≤ s) (hw : w ≤ s) (hn : w/16+1 < 65535)
    (hx : Counts s (k*w) x)
    (h : run w A B L T U k s x a b l t u = true) :
    Span s (s+k*w) a b l t u A B L T U := by
  induction k generalizing s x a b l t u with
  | zero =>
    simp only [run,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    rw [Nat.zero_mul,Nat.add_zero]
    exact fun hv => ⟨hv,fun _ _ _ => by omega⟩
  | succ k ih =>
    rw [run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    obtain ⟨⟨hθ,hα⟩,hnext⟩ := h
    have hc : Panel s (s+w) w (pop w x) := by
      rw [pop_eq_count hx hn]
      exact panel hs le_rfl
    have htail := ih (by omega : 2 ≤ s+w) (by omega) (counts_next hx) hnext
    rw [Nat.succ_mul,Nat.add_comm (k*w),← Nat.add_assoc]
    refine join ?_ htail
    intro hv
    have h' := advance hs hw hv hc
    exact ⟨h',covers hs h' hθ hα⟩

theorem checked {s w k a b l t u A B L T U : ℕ}
    (hs : 10001 ≤ s) (hw : w ≤ s) (hn : w/16+1 < 65535)
    (he : s+k*w ≤ 100000000) (h : check s w k a b l t u A B L T U = true) :
    Span s (s+k*w) a b l t u A B L T U :=
  run_sound (by omega) hw hn (counts_sieve hs he) h

end Arratia.Buchstab.Mesh
