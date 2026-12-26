module

public import Arratia.Theta4Panel
public import Arratia.BuchstabMeshPanel

@[expose] public section

/-!
# Soundness and composition of the joint theta and prime-count checks

The sieve supplies exact panel counts. The endpoint state tracks the
exact rank and bounds both sides of theta using directed logarithms.
-/
namespace Arratia.Theta4.Mesh
open Arithmetic Real Product Buchstab Buchstab.Bits

theorem rank_count (s w : ℕ) :
    rank (s+w) = rank s + (Buchstab.Mesh.count s w:ℝ) := by
  induction w with
  | zero => simp [Buchstab.Mesh.count]
  | succ w ih =>
    rw [← Nat.add_assoc,Buchstab.Mesh.count,Finset.sum_range_succ]
    by_cases hp : (s+w).Prime
    · rw [if_pos hp,rank_step hp,ih,Nat.cast_add,Nat.cast_one,add_assoc]
      rfl
    rw [if_neg hp,add_zero,rank_skip hp]
    exact ih

theorem advance {s w r t u : ℕ} (hs : 2 ≤ s)
    (hv : State s r t u) :
    let c := Buchstab.Mesh.count s w
    State (s+w) (r+c) (t+c*lowerLog s) (u+c*upperLog (s+w)) := by
  let c := Buchstab.Mesh.count s w
  have h := Buchstab.Mesh.panel hs (le_refl (s+w))
  have hs0 : 0 < s := by omega
  have he0 : 0 < s+w := by omega
  have hS : (0:ℝ) ≤ scale := by positivity
  have hl := mul_le_mul_of_nonneg_left (logs hs0).1 (Nat.cast_nonneg (α:=ℝ) c)
  have hu := mul_le_mul_of_nonneg_left (logs he0).2 (Nat.cast_nonneg (α:=ℝ) c)
  refine ⟨?_,?_,?_⟩
  · rw [rank_count,hv.num,Nat.cast_add]
  · rw [Nat.cast_add,Nat.cast_mul]
    refine (add_le_add hv.thetaLo hl).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.thetaLo hS)
  · rw [Nat.cast_add,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left h.thetaHi hS).trans ?_
    exact le_trans (le_of_eq (by ring)) (add_le_add hv.thetaHi hu)

def Span (s e r t u R T U : ℕ) : Prop :=
  State s r t u → State e R T U ∧ Covers s e

theorem join {s m e r t u a b c R T U : ℕ}
    (h : Span s m r t u a b c)
    (g : Span m e a b c R T U) : Span s e r t u R T U := by
  intro hs
  obtain ⟨hm,h₁⟩ := h hs
  obtain ⟨he,h₂⟩ := g hm
  exact ⟨he,fun x hx hsx hxe => if h : x < m then h₁ x hx hsx h else h₂ x hx (le_of_not_gt h) hxe⟩

theorem run_sound {s w k x r t u R T U : ℕ}
    (hs : 2 ≤ s) (hn : w/16+1 < 65535)
    (hx : Buchstab.Mesh.Counts s (k*w) x)
    (h : run w R T U k s x r t u = true) :
    Span s (s+k*w) r t u R T U := by
  induction k generalizing s x r t u with
  | zero =>
    simp only [run,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rw [Nat.zero_mul,Nat.add_zero]
    exact fun hv => ⟨hv,fun _ _ h h' => False.elim ((not_lt.mpr h) h')⟩
  | succ k ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq,Buchstab.Mesh.pop_eq_count hx hn] at h
    obtain ⟨hc,hnext⟩ := h
    have htail := ih (by omega : 2 ≤ s+w) (Buchstab.Mesh.counts_next hx) hnext
    rw [Nat.succ_mul,Nat.add_comm (k*w),← Nat.add_assoc]
    refine join ?_ htail
    intro hv
    have h' := advance (w:=w) hs hv
    exact ⟨h',covers hs hv h' hc⟩

theorem checked {s w k r t u R T U : ℕ}
    (hs : 10001 ≤ s) (hn : w/16+1 < 65535)
    (he : s+k*w ≤ 100000000) (h : check s w k r t u R T U = true) :
    Span s (s+k*w) r t u R T U :=
  run_sound (by omega) hn (Buchstab.Mesh.counts_sieve hs he) h

end Arratia.Theta4.Mesh
