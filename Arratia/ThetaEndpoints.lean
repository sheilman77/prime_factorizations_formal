module

public import Arratia.ScanProof
public import Arratia.ThetaWitness

@[expose] public section

/-!
# A terminal check in the integer scan proves a whole infinite row

The prefix uses the ordinary directed inequalities. At its terminal
integer the scan compares the transfer budget against a proved global
discrepancy upper bound `d/15`. Monotonicity of the transfer then proves
the master inequality for every larger argument.
-/

namespace Arratia.ThetaEndpoints

open Arratia.Arithmetic Arratia.Scan Arratia.ThetaWitness

/-- If the upper discrepancy is d/15, this is the terminal comparison
using only nonnegative integer arithmetic. -/
def endpoint (p a b d : ℕ) (v : State) : Bool :=
  decide (11000000 * d * b * v.b + 150 * hi b * a * v.b ≤
    165000000 * b * v.b + 150 * lo p * b * v.s)

def Budget (p q d : ℕ) : Prop :=
  (d : ℝ) / 15 ≤ 1 + Real.log p / orientationConstant * weightedPrimeSum p q
    - alpha p / orientationConstant * thetaBelow p

theorem endpoint_sound {p q d : ℕ} {v : State} (hp : p.Prime) (h : Valid p (q+1) v)
    (hacc : endpoint p (num p) (prim p) d v = true) : Budget p q d := by
  obtain ⟨_,hb,hs,_⟩ := h
  rw [sum_eq] at hs
  simp only [endpoint, decide_eq_true_eq, hb] at hacc
  have he : 11000000 * (d : ℝ) * prim p * prim (q+1) +
      150 * hi (prim p) * (num p : ℝ) * prim (q+1) ≤
      165000000 * (prim p : ℝ) * prim (q+1) +
      150 * (lo p : ℝ) * prim p * v.s := by exact_mod_cast hacc
  rw [num_eq, hs] at he
  have h1 : (0:ℝ) < prim p := by exact_mod_cast prim_pos p
  have h2 : (0:ℝ) < prim (q+1) := by exact_mod_cast prim_pos (q+1)
  have hmul : (11000000 * (d : ℝ) + 150 * hi (prim p) * alpha p) *
        ((prim p : ℝ) * prim (q+1)) ≤
      (165000000 + 150 * lo p * weightedPrimeSum p q) *
        ((prim p : ℝ) * prim (q+1)) := by
    linarith only [he]
  have hx := (mul_le_mul_iff_left₀ (mul_pos h1 h2)).mp hmul
  have hlog := mul_le_mul_of_nonneg_right (log_lo hp.pos) (weightedPrimeSum_nonneg p q)
  have htheta := mul_le_mul_of_nonneg_right (log_hi p) (alpha_nonneg p)
  unfold Budget
  norm_num [orientationConstant]
  linarith only [hx,hlog,htheta]

/-- Scan k prefix integers starting at q, then check the budget at q+k. -/
def runEndpoint (p a b d : ℕ) : ℕ → ℕ → State → Bool
  | 0, q, w => endpoint p a b d (step p b q w)
  | k+1, q, w =>
    let v := step p b q w
    accept p a b q v && runEndpoint p a b d k (q+1) v

theorem runEndpoint_sound {p d : ℕ} (hp : p.Prime) (k q : ℕ) (w : State)
    (hq : 2 ≤ q) (hv : Valid p q w)
    (h : runEndpoint p (num p) (prim p) d k q w = true) :
    (∀ m : ℕ, q ≤ m → m < q+k → Master p m) ∧ Budget p (q+k) d := by
  induction k generalizing q w with
  | zero =>
    rw [runEndpoint] at h
    exact ⟨fun _ _ _ => by omega, endpoint_sound hp (step_valid hq hv) h⟩
  | succ k ih =>
    rw [runEndpoint] at h
    obtain ⟨hacc,hrun⟩ := Bool.and_eq_true _ _ |>.mp h
    have hv' := step_valid hq hv
    obtain ⟨hpre,hbudget⟩ := ih (q+1) _ (by omega) hv' hrun
    refine ⟨?_, by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hbudget⟩
    intro m hl hu
    by_cases he : m = q
    · subst m
      exact accept_sound hp hv' hacc
    · exact hpre m (by omega) (by omega)

/-- A complete finite check for all arguments at fixed prime p, once
a global discrepancy bound d/15 is available. -/
def rowTail (p N d : ℕ) : Bool :=
  let t := table p
  runEndpoint p t.1 t.2 d (N-p) p (init t.1 t.2)

theorem rowTail_sound {p N d : ℕ} (hp : p.Prime)
    (hdisc : ∀ y : ℝ, 0 ≤ y → (roughCount p y : ℝ) - y * alpha p ≤ (d : ℝ)/15)
    (h : rowTail p N d = true) {y : ℝ} (hy : (p : ℝ) ≤ y) : Master p y := by
  simp only [rowTail,table_eq] at h
  obtain ⟨hpre,hbudget⟩ := runEndpoint_sound hp _ _ _ hp.two_le (init_valid hp.two_le) h
  exact master_of_prefix_and_endpoint hp hpre
    (fun z hz => hdisc z ((Nat.cast_nonneg _).trans hz)) hbudget hy

end Arratia.ThetaEndpoints
