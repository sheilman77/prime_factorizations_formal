module

public import Arratia.ProductLog
public import Arratia.ProductPotential
public import Arratia.GridProof

@[expose] public section

/-! # Finite certificates for the product and its logarithmic moment -/

namespace Arratia.Product
open Arithmetic Real Scan

def valid (q a b l u : ℕ) : Prop :=
  (a:ℝ) ≤ Grid.D * alpha q ∧ Grid.D * alpha q ≤ (b:ℝ) ∧
  (l:ℝ) ≤ scale * moment q ∧ (scale:ℝ)*moment q ≤ u

def Span (p e a b l u A B L U : ℕ) : Prop :=
  valid p a b l u → valid e A B L U ∧
    ∀ q : ℕ, p ≤ q → q < e → 241 ≤ q → (11:ℝ)/20 ≤ alpha q * log q

theorem join {p r e a b l u c d i j A B L U : ℕ}
    (h₁ : Span p r a b l u c d i j) (h₂ : Span r e c d i j A B L U) :
    Span p e a b l u A B L U := by
  intro hv
  obtain ⟨hr,hx⟩ := h₁ hv
  obtain ⟨he,hy⟩ := h₂ hr
  exact ⟨he,fun q hq hq' => if h : q < r then hx q hq h else hy q (by omega) hq'⟩

theorem initial_valid : valid 2 Grid.D Grid.D 0 0 := by
  have h : primesBelow 2 = ∅ := by decide
  simp [valid, alpha, moment, h]

def run (A B L U : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a,b,l,u => decide (a=A ∧ b=B ∧ l=L ∧ u=U)
  | k+1, q, a,b,l,u =>
    decide (241 ≤ q → 550000000*Grid.D ≤ a*lowerLog q) &&
    if Nat.gcd (table (min q Grid.bound)).2 q = 1 then
      run A B L U k (q+1) (a*(q-1)/q) (b*(q-1)/q+1)
        (l+lowerLog q/(q-1)) (u+(upperLog q/(q-1)+1))
    else run A B L U k (q+1) a b l u

theorem advance_valid {a b l u q : ℕ} (h : valid q a b l u) (hp : q.Prime) :
    valid (q+1) (a*(q-1)/q) (b*(q-1)/q+1) (l+lowerLog q/(q-1)) (u+(upperLog q/(q-1)+1)) := by
  obtain ⟨ha,hb,hl,hu⟩ := h
  unfold valid
  simp only [moment_succ,if_pos hp,Nat.cast_add,Nat.cast_one]
  have hx : 0 < (q-1:ℝ) := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hr := (quotient_bounds (lowerLog q) (Nat.sub_pos_of_lt hp.one_lt)).1
  have ht := (quotient_bounds (upperLog q) (Nat.sub_pos_of_lt hp.one_lt)).2
  rw [Nat.cast_sub hp.one_le,Nat.cast_one] at hr ht
  have hr' := hr.trans (div_le_div_of_nonneg_right (logs hp.pos).1 hx.le)
  have ht' := (div_le_div_of_nonneg_right (logs hp.pos).2 hx.le).trans ht
  rw [mul_add, ← mul_div_assoc]
  refine ⟨?_,?_,add_le_add hl hr',add_le_add hu ht'⟩
  · refine le_trans (quotient_bounds _ hp.pos).1 (le_trans ?_ (alpha_step_lower hp ha))
    rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
    have hq : (0:ℝ) < q := by exact_mod_cast hp.pos
    exact le_of_eq (by field_simp)
  · refine le_trans (alpha_step_upper hp hb) (le_trans ?_ (quotient_bounds _ hp.pos).2)
    rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
    have hq : (0:ℝ) < q := by exact_mod_cast hp.pos
    exact le_of_eq (by field_simp)

theorem verify_sound {q a b l u : ℕ} (hs : valid q a b l u) (hq : 241 ≤ q)
    (h : 550000000*Grid.D ≤ a*lowerLog q) : (11:ℝ)/20 ≤ alpha q * log q := by
  have htest : 550000000*(Grid.D:ℝ) ≤ (a:ℝ)*lowerLog q := by exact_mod_cast h
  have hlog := mul_le_mul hs.1 (logs (by omega : 0 < q)).1
    (Nat.cast_nonneg (α:=ℝ) _) ((Nat.cast_nonneg (α:=ℝ) a).trans hs.1)
  norm_num [scale,Grid.D] at htest hlog
  linarith only [htest,hlog]

theorem run_sound (k q a b l u : ℕ) {A B L U : ℕ}
    (hq : 2 ≤ q) (hmax : q + k ≤ Grid.bound^2)
    (h : run A B L U k q a b l u = true) : Span q (q+k) a b l u A B L U := by
  induction k generalizing q a b l u with
  | zero =>
    simp only [run,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact fun hv => ⟨hv,fun _ _ _ => by omega⟩
  | succ k ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [Grid.trial hq (by omega)] at h
    intro hv
    rw [show q + (k+1) = q+1+k by omega]
    have hq' : 2 ≤ q+1 := by omega
    have hm : q+1+k ≤ Grid.bound^2 := by omega
    have next : valid (q+1+k) A B L U ∧
        ∀ m : ℕ, q+1 ≤ m → m < q+1+k → 241 ≤ m → (11:ℝ)/20 ≤ alpha m * log m := by
      by_cases hp : q.Prime
      · rw [if_pos hp] at h
        exact ih _ _ _ _ _ hq' hm h.2 (advance_valid hv hp)
      · rw [if_neg hp] at h
        exact ih _ _ _ _ _ hq' hm h.2 (by
          simpa only [valid,alpha_succ,moment_succ,if_neg hp,add_zero] using hv)
    refine ⟨next.1,?_⟩
    intro m hqm hme h241
    rcases hqm.eq_or_lt with rfl|hlt
    · exact verify_sound hv h241 (h.1 h241)
    · exact next.2 m hlt hme h241

def Seed (n : ℕ) : Prop :=
  (578045:ℝ)/10000000 ≤ alpha n ∧ alpha n ≤ (578046:ℝ)/10000000 ∧
  (91365:ℝ)/10000 ≤ moment n ∧ moment n ≤ (91432:ℝ)/10000

end Arratia.Product
