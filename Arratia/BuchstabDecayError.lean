module

public import Arratia.BuchstabDecaySum
public import Arratia.SmallTailDiscrepancy

@[expose] public section

/-!
# The centered rough count and its small-prime boundary term

Twice applying the half-open identity gives a positive double sum.
The error at 59 has a uniform bound, independent of the argument.
-/
namespace Arratia.Buchstab.Decay
open Arithmetic Real SmallTail

theorem error59 {x : ℝ} (hx : 0 ≤ x) : |error 59 x| ≤ 8192 := by
  have h17 : ∀ {x : ℝ}, 0 ≤ x → |error 17 x| ≤ 8 :=
    fun {_} h => (rough_seventeen_abs h).trans (by norm_num)
  have h19 : ∀ {x : ℝ}, 0 ≤ x → |error 19 x| ≤ 16 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 19 = primesBelow 18)]
    exact (error_step_abs (by decide : Nat.Prime 17) h17 hy).trans (by norm_num)
  have h23 : ∀ {x : ℝ}, 0 ≤ x → |error 23 x| ≤ 32 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 23 = primesBelow 20)]
    exact (error_step_abs (by decide : Nat.Prime 19) h19 hy).trans (by norm_num)
  have h29 : ∀ {x : ℝ}, 0 ≤ x → |error 29 x| ≤ 64 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 29 = primesBelow 24)]
    exact (error_step_abs (by decide : Nat.Prime 23) h23 hy).trans (by norm_num)
  have h31 : ∀ {x : ℝ}, 0 ≤ x → |error 31 x| ≤ 128 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 31 = primesBelow 30)]
    exact (error_step_abs (by decide : Nat.Prime 29) h29 hy).trans (by norm_num)
  have h37 : ∀ {x : ℝ}, 0 ≤ x → |error 37 x| ≤ 256 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 37 = primesBelow 32)]
    exact (error_step_abs (by decide : Nat.Prime 31) h31 hy).trans (by norm_num)
  have h41 : ∀ {x : ℝ}, 0 ≤ x → |error 41 x| ≤ 512 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 41 = primesBelow 38)]
    exact (error_step_abs (by decide : Nat.Prime 37) h37 hy).trans (by norm_num)
  have h43 : ∀ {x : ℝ}, 0 ≤ x → |error 43 x| ≤ 1024 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 43 = primesBelow 42)]
    exact (error_step_abs (by decide : Nat.Prime 41) h41 hy).trans (by norm_num)
  have h47 : ∀ {x : ℝ}, 0 ≤ x → |error 47 x| ≤ 2048 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 47 = primesBelow 44)]
    exact (error_step_abs (by decide : Nat.Prime 43) h43 hy).trans (by norm_num)
  have h53 : ∀ {x : ℝ}, 0 ≤ x → |error 53 x| ≤ 4096 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 53 = primesBelow 48)]
    exact (error_step_abs (by decide : Nat.Prime 47) h47 hy).trans (by norm_num)
  have h59 : ∀ {x : ℝ}, 0 ≤ x → |error 59 x| ≤ 8192 := by
    intro y hy
    rw [error_unchanged (by decide : primesBelow 59 = primesBelow 54)]
    exact (error_step_abs (by decide : Nat.Prime 53) h53 hy).trans (by norm_num)
  exact h59 hx

theorem centered {p : ℕ} (hp : 59 ≤ p) (x : ℝ) :
    error p x = error 59 x - ∑ q ∈ band 59 p, error q (x/q) := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    by_cases h : p.Prime
    · rw [error_step h,band_step hp h,Finset.sum_insert (upper_not_mem _ _),ih]
      ring
    · rw [error_unchanged (primesBelow_succ_of_not_prime h),band_skip _ h,ih]

theorem band_card (p : ℕ) : ((band 59 p).card:ℝ) ≤ p := by
  have h : band 59 p ⊆ Finset.range p :=
    fun _ he => Finset.mem_range.mpr (mem_band.mp he).2.1
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_range p).le

theorem log512 : 6 ≤ log 512 ∧ log 512 ≤ 13/2 := by
  rw [show (512:ℝ) = 2^9 by norm_num,log_pow]
  norm_num
  constructor <;> linarith only [LogBounds.log_two_bounds.1,LogBounds.log_two_bounds.2]

theorem floor_budget {p : ℕ} {x : ℝ} (hp : 59 ≤ p) (hx : 0 < x)
    (hL : 4*log 512 ≤ log x) (hr : 4*log p ≤ log x) :
    8192 + p*8192 ≤ 1/2 * size p x := by
  have hp' : (59:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := log59.trans (log_le_log (by norm_num) hp')
  have h0 : 0 < log x := by linarith only [hL,log512.1]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < log x/26)
  rw [log_div h0.ne' (by norm_num)] at ht
  have hm : (p:ℝ)*(log x)^4 ≤ x*(26^4/512^3) := by
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul hx.ne' (by positivity),
      log_div (by positivity) (by positivity),log_pow,log_pow,log_pow]
    norm_num
    linarith only [hr,hL,ht,log512.2]
  have hb := mul_le_mul_of_nonneg_right
    (show (8192:ℝ)+p*8192 ≤ 8400*p by linarith only [hp']) (pow_nonneg h0.le 4)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlog 3) hx.le
  rw [size,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hm,hb,hc,hx]

end Arratia.Buchstab.Decay
