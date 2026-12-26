module

public import Arratia.ProductChecked
public import Arratia.SelbergFifteen

@[expose] public section

/-!
# Explicit finite Euler-product estimates

The unconditional estimates below are 0.525 ≤ alpha(q) log(q) from
241 onwards and alpha(q) log(q) ≤ 0.587 from 16384 onwards.
The lower bound improves to 0.54 with the Chebyshev coefficient 1.017.
-/

namespace Arratia.Product
open Arithmetic Real

theorem moment_mono_step (q : ℕ) : moment q ≤ moment (q+1) := by
  rw [moment_succ]
  apply le_add_of_nonneg_right
  split
  · rename_i hp
    have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
    exact div_nonneg (log_nonneg hq.le) (sub_nonneg.mpr hq.le)
  · exact le_rfl

theorem lower_from_theta {C c a : ℝ} (hC : 0 ≤ C)
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ C*x)
    (hc : C * (693147180560/1000000000000) + c ≤ 915/1000)
    (hc' : 0 ≤ 91365/10000 + c)
    (ha : a ≤ 578045/10000000 * (91365/10000+c)) (ha' : a ≤ 11/20)
    {q : ℕ} (hq : 241 ≤ q) : a ≤ alpha q * log q := by
  by_cases h : q ≤ 16383
  · exact ha'.trans (lower_16383 hq h)
  obtain ⟨hA,_,hT,_⟩ := seed_16384
  refine ha.trans ((mul_le_mul hA (add_le_add_left hT c) hc' (alpha_nonneg _)).trans
    (product_lower (c := c) (by omega : 16384 ≤ q) ?_))
  intro n hn
  linarith only [moment_mono_step n, moment_upper hC ht hn, hc,
    mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2 hC]

theorem lower {q : ℕ} (hq : 241 ≤ q) : (21:ℝ)/40 ≤ alpha q * log q :=
  lower_from_theta (c := -(47:ℝ)/1000) (by norm_num) Selberg.theta_primorial
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq

theorem lower_1017
    (ht : ∀ x : ℝ, 0 ≤ x → theta x ≤ (1017:ℝ)/1000*x)
    {q : ℕ} (hq : 241 ≤ q) : (27:ℝ)/50 ≤ alpha q * log q :=
  lower_from_theta (c := (21:ℝ)/100) (by norm_num) ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq

theorem upper {q : ℕ} (hq : 16384 ≤ q) : alpha q * log q ≤ (587:ℝ)/1000 := by
  obtain ⟨_,hA,hT,hT'⟩ := seed_16384
  refine (product_upper (c:=1) hq (fun n hn => moment_lower n (by omega))).trans ?_
  exact (mul_le_mul hA (add_le_add_left hT' 1) (by linarith) (by norm_num)).trans (by norm_num)

end Arratia.Product
