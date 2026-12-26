module

public import Arratia.Scan

@[expose] public section

/-! # Soundness of a scan through all the required integer comparisons -/

namespace Arratia.Scan
open Arithmetic

structure State where
  a : ℕ
  b : ℕ
  s : ℕ
  c : ℕ

def Valid (p q : ℕ) (w : State) : Prop :=
  w.a = num q ∧ w.b = prim q ∧ (w.s : ℝ) = sumBefore p q * prim q ∧
    w.c = countBefore p q

def step (p b q : ℕ) (w : State) : State :=
  let count := w.c + (if Nat.gcd b q = 1 then 1 else 0)
  if Nat.gcd w.b q = 1 then
    ⟨w.a * (q-1), w.b * q, (w.s + (if p < q then w.a else 0)) * q, count⟩
  else ⟨w.a,w.b,w.s,count⟩

theorem step_valid {p q : ℕ} {w : State} (hq : 2 ≤ q) (h : Valid p q w) :
    Valid p (q+1) (step p (prim p) q w) := by
  obtain ⟨ha,hb,hs,hc⟩ := h
  unfold Valid step
  simp only [ha,hb,hc, test_prime hq, count_step p hq, sum_step, num_succ, prim_succ]
  by_cases hp : q.Prime <;> by_cases hlt : p < q <;>
    simp [hp,hlt,hs,num_eq] <;> ring

def init (a b : ℕ) : State := ⟨a,b,0,1⟩

theorem init_valid {p : ℕ} (hp : 2 ≤ p) :
    Valid p p (init (num p) (prim p)) := by
  simp [Valid,init,start_count hp,start_sum]

/-- All integer quantities are unsigned. No subtraction is used here. -/
def accept (p a b : ℕ) (q : ℕ) (v : State) : Bool :=
  decide (11000000 * v.c * b * v.b + 10 * hi b * a * v.b ≤
    11000000 * (b + q*a) * v.b + 10 * lo p * b * v.s)

theorem accept_sound {p q : ℕ} {v : State} (hp : p.Prime) (h : Valid p (q+1) v)
    (hacc : accept p (num p) (prim p) q v = true) : Master p q := by
  obtain ⟨_,hb,hs,hc⟩ := h
  rw [count_eq] at hc
  rw [sum_eq] at hs
  simp only [accept, decide_eq_true_eq, hb, hc] at hacc
  have he : 11000000 * (roughCount p q : ℝ) * prim p * prim (q+1) +
      10 * hi (prim p) * (num p : ℝ) * prim (q+1) ≤
      11000000 * ((prim p : ℝ) + q*(num p:ℝ)) * prim (q+1) +
      10 * (lo p : ℝ) * prim p * v.s := by exact_mod_cast hacc
  rw [num_eq, hs] at he
  have h1 : (0:ℝ) < prim p := by exact_mod_cast prim_pos p
  have h2 : (0:ℝ) < prim (q+1) := by exact_mod_cast prim_pos (q+1)
  have hmul : (11000000 * (roughCount p q : ℝ) + 10 * hi (prim p) * alpha p) *
        ((prim p : ℝ) * prim (q+1)) ≤
      (11000000 * (1 + q * alpha p) + 10 * lo p * weightedPrimeSum p q) *
        ((prim p : ℝ) * prim (q+1)) := by
    linarith only [he]
  have hx := (mul_le_mul_iff_left₀ (mul_pos h1 h2)).mp hmul
  have hlog := mul_le_mul_of_nonneg_right (log_lo hp.pos) (weightedPrimeSum_nonneg p q)
  have htheta := mul_le_mul_of_nonneg_right (log_hi p) (alpha_nonneg p)
  unfold Master
  norm_num [orientationConstant]
  linarith only [hx,hlog,htheta]

def run (p a b : ℕ) : ℕ → ℕ → State → Bool
  | 0, _, _ => true
  | k+1, q, w =>
    let v := step p b q w
    accept p a b q v && run p a b k (q+1) v

theorem run_sound {p : ℕ} (hp : p.Prime) (k q : ℕ) (w : State)
    (hq : 2 ≤ q) (hv : Valid p q w)
    (h : run p (num p) (prim p) k q w = true) :
    ∀ m : ℕ, q ≤ m → m < q+k → Master p m := by
  induction k generalizing q w with
  | zero => intro m hlow hhigh; omega
  | succ k ih =>
    rw [run] at h
    obtain ⟨hacc,hrun⟩ := Bool.and_eq_true _ _ |>.mp h
    have hv' := step_valid hq hv
    intro m hl hu
    by_cases he : m = q
    · subst m
      exact accept_sound hp hv' hacc
    · exact ih (q+1) _ (by omega) hv' hrun m (by omega) (by omega)

/-- Scan the inclusive range from p through m. -/
def row (p m : ℕ) : Bool :=
  let t := table p
  run p t.1 t.2 (m+1-p) p (init t.1 t.2)

theorem row_sound {p m : ℕ} (hp : p.Prime) (h : row p m = true)
    {y : ℝ} (hy : (p:ℝ) ≤ y) (hm : ⌊y⌋₊ ≤ m) : Master p y := by
  simp only [row,table_eq] at h
  have hy0 := (Nat.cast_nonneg p).trans hy
  have hpy := (Nat.le_floor_iff hy0).mpr hy
  exact master_of_natFloor hy0
    (run_sound hp _ _ _ hp.two_le (init_valid hp.two_le) h _ hpy (by omega))

end Arratia.Scan
