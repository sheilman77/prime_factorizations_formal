module

public import Arratia.ThetaSmall

@[expose] public section

/-!
# A finite Bonferroni bound for the uniform upper discrepancy

If E is the discrepancy at threshold r, passing a prime r replaces E(y)
by E(y)-E(y/r). Propagate alternating signed upper bounds in parallel.
All slopes use one exact positive denominator, the current primorial.
The zeroth order uses only nonnegativity of the removed population.
-/

namespace Arratia.Bonferroni
open Arithmetic SmallTail Scan

abbrev Line := ℕ × ℕ

def update (p : ℕ) (z w : Line) : Line := (p*z.1+w.1, z.2+w.2)

structure Rows where
  a : ℕ
  b : ℕ
  zero : Line
  one : Line
  two : Line
  three : Line
  four : Line

def advance (p : ℕ) (u : Rows) : Rows :=
  if Nat.gcd u.b p = 1 then
    ⟨u.a*(p-1),u.b*p,update p u.zero (u.a,0),update p u.one u.zero,
     update p u.two u.one, update p u.three u.two,update p u.four u.three⟩
  else u

def rows (r d : ℕ) : ℕ → Rows
  | 0 =>
    let v := table r
    let x := (0,d)
    ⟨v.1,v.2,x,x,x,x,x⟩
  | k+1 => advance (r+k) (rows r d k)

def Limit (p D : ℕ) (s : ℝ) (z : Line) : Prop :=
  ∀ y : ℝ, 0 ≤ y → (D:ℝ) * (s * error p y) ≤ z.1 * y + (D:ℝ)*z.2

def Envelope (r p D : ℕ) (s : ℝ) (z : Line) : Prop :=
  ∀ q : ℕ, r ≤ q → q ≤ p → Limit q D s z

structure Valid (r p : ℕ) (u : Rows) : Prop where
  ha : u.a = num p
  hb : u.b = prim p
  h0 : Envelope r p u.b 1 u.zero
  h1 : Envelope r p u.b (-1) u.one
  h2 : Envelope r p u.b 1 u.two
  h3 : Envelope r p u.b (-1) u.three
  h4 : Envelope r p u.b 1 u.four

theorem trivial_lower (p : ℕ) :
    Limit p (prim p) (-1) (num p,0) := by
  intro y _
  simp only [error,num_eq,Nat.cast_zero]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (prim p))
    (Nat.cast_nonneg (α:=ℝ) (roughCount p y))]

theorem through_prime {r p D : ℕ} {s : ℝ} {z w : Line}
    (hr : r ≤ p) (hp : p.Prime) (hz : Envelope r p D s z)
    (hw : Limit p D (-s) w) :
    Envelope r (p+1) (D*p) s (update p z w) := by
  intro q hq hu y hy
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [update,Nat.cast_mul,Nat.cast_add]
  by_cases he : q=p+1
  · subst q
    rw [error_step hp]
    have h1 := mul_le_mul_of_nonneg_right (hz p hr le_rfl y hy) hp0.le
    have h2 := mul_le_mul_of_nonneg_right (hw (y/p) (div_nonneg hy hp0.le)) hp0.le
    rw [add_mul, mul_assoc (w.1:ℝ), div_mul_cancel₀ _ hp0.ne'] at h2
    linarith only [h1,h2]
  have h1 := mul_le_mul_of_nonneg_right (hz q hq (by omega) y hy) hp0.le
  linarith only [h1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.1) hy,
    show 0 ≤ (D:ℝ)*p*w.2 by positivity]

theorem through_nonprime {r p D : ℕ} {s : ℝ} {z : Line}
    (hr : r ≤ p) (hp : ¬p.Prime) (hz : Envelope r p D s z) :
    Envelope r (p+1) D s z := by
  intro q hq hu y hy
  by_cases h : q=p+1
  · subst q
    rw [error_unchanged (primesBelow_succ_of_not_prime hp)]
    exact hz _ hr le_rfl y hy
  exact hz q hq (by omega) y hy

theorem advance_valid {r p : ℕ} {u : Rows} (hr : 2 ≤ r) (hrp : r ≤ p)
    (h : Valid r p u) : Valid r (p+1) (advance p u) := by
  have ht : Nat.gcd u.b p = 1 ↔ p.Prime := by
    rw [h.hb,test_prime (hr.trans hrp)]
  by_cases hp : p.Prime
  · rw [advance,if_pos (ht.mpr hp)]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [h.ha,num_succ,if_pos hp]
    · simp only [h.hb,prim_succ,if_pos hp]
    · exact through_prime hrp hp h.h0 (by rw [h.ha,h.hb]; exact trivial_lower p)
    · exact through_prime hrp hp h.h1 (by rw [neg_neg]; exact h.h0 p hrp le_rfl)
    · exact through_prime hrp hp h.h2 (h.h1 p hrp le_rfl)
    · exact through_prime hrp hp h.h3 (by rw [neg_neg]; exact h.h2 p hrp le_rfl)
    · exact through_prime hrp hp h.h4 (h.h3 p hrp le_rfl)
  rw [advance,if_neg (mt ht.mp hp)]
  exact ⟨by rw [num_succ,if_neg hp,h.ha],by rw [prim_succ,if_neg hp,h.hb],
    through_nonprime hrp hp h.h0,through_nonprime hrp hp h.h1,
    through_nonprime hrp hp h.h2,through_nonprime hrp hp h.h3,
    through_nonprime hrp hp h.h4⟩

theorem rows_valid {r d : ℕ} (hr : 2 ≤ r) (hd : ∀ y : ℝ, 0 ≤ y → |error r y| ≤ d)
    (k : ℕ) : Valid r (r+k) (rows r d k) := by
  induction k with
  | zero =>
    have h1 : Envelope r r (prim r) 1 (0,d) := by
      intro q hq hq' y hy
      obtain rfl : q=r := by omega
      simpa using mul_le_mul_of_nonneg_left (abs_le.mp (hd y hy)).2
        (Nat.cast_nonneg (α:=ℝ) (prim q))
    have h2 : Envelope r r (prim r) (-1) (0,d) := by
      intro q hq hq' y hy
      obtain rfl : q=r := by omega
      have hl : -error q y ≤ (d:ℝ) := by linarith [(abs_le.mp (hd y hy)).1]
      simpa using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (prim q))
    rw [rows,table_eq]
    exact ⟨rfl,rfl,h1,h2,h1,h2,h1⟩
  | succ k ih =>
    rw [rows,←Nat.add_assoc]
    exact advance_valid hr (by omega) ih

end Arratia.Bonferroni
