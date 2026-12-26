module

public import Arratia.ChebFactor

@[expose] public section

/-!
# Elementary logarithmic factorial enclosures

The two supporting-line inequalities for x log x have simple inductive
consequences. We retain the common constant 1 in both estimates to
make the floor error at most log n even with several dilations.
-/

namespace Arratia.Cheb
open Arithmetic Real

noncomputable def G (x : ℝ) := x * log x - x + 1

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    G x + (y-x) * log x ≤ G y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul (x/y),div_mul_cancel₀ _ hy.ne'] at h'
  unfold G
  linarith

theorem secant {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    G y ≤ G x + (y-x) * log y := by
  linarith only [tangent hy hx]

theorem stirling_nat {n : ℕ} (h : 1 ≤ n) : G n ≤ F n ∧ F n ≤ G n + log n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [G,F]
  | succ n h ih =>
    have hn : 0 < (n:ℝ) := by exact_mod_cast h
    have hs : F (n+1) = log ((n:ℝ)+1) + F n := by
      simp only [F,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      rw [log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n)]
    rw [hs,Nat.cast_succ]
    constructor
    · linarith only [ih.1, secant hn (show 0 < (n:ℝ)+1 by linarith)]
    · linarith only [ih.2, tangent hn (show 0 < (n:ℝ)+1 by linarith)]

theorem stirling_div {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    let M := (n:ℝ)/d * (log n - log d - 1) + 1
    M - log n ≤ F (n/d) ∧ F (n/d) ≤ M + log n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hd.trans_le hdn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 0 < n/d := Nat.div_pos hdn hd
  have hm' : 0 < ((n/d:ℕ):ℝ) := by exact_mod_cast hm
  have hz : 0 < (n:ℝ)/d := div_pos hn hd'
  have hmz : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
  have hzn : (n:ℝ)/d ≤ n :=
    div_le_self hn.le (by exact_mod_cast hd)
  have hm1 : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ) + 1 := by
    apply (div_le_iff₀ hd').mpr
    have hu : n < (n/d + 1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact_mod_cast hu.le
  have hm0 := log_nonneg (show (1:ℝ) ≤ ((n/d:ℕ):ℝ) by exact_mod_cast hm)
  have hz0 := hm0.trans (log_le_log hm' hmz)
  have hdiff := mul_le_mul_of_nonneg_right (show (n:ℝ)/d - ((n/d:ℕ):ℝ) ≤ 1 by linarith) hz0
  have hnonneg := mul_nonneg (sub_nonneg.mpr hmz) hm0
  have he : (n:ℝ)/d * (log n - log d - 1) + 1 = G ((n:ℝ)/d) := by
    rw [G,log_div hn.ne' hd'.ne']
    ring
  dsimp
  rw [he]
  have h₁ := log_le_log hz hzn
  have h₂ := log_le_log hm' hmz
  obtain ⟨hL,hU⟩ := stirling_nat hm
  constructor
  · linarith only [h₁,hdiff,hL,secant hm' hz]
  · linarith only [h₁,h₂,hnonneg,hU,tangent hm' hz]

/-- Logarithmic errors on the large side of the verified initial segment. -/
theorem log_16384 {x : ℝ} (hx : 16384 ≤ x) : log x ≤ x / 1600 := by
  have h := log_le_sub_one_of_pos (show 0 < x / (2^14) by positivity)
  rw [log_div (by linarith) (by norm_num),log_pow] at h
  norm_num at h
  linarith only [hx,h,LogBounds.log_two_bounds.2]

end Arratia.Cheb
