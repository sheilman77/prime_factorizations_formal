module

public import Arratia.ProductSmoothError
public import Arratia.ProductExplicit
public import Arratia.SelbergTail

@[expose] public section

/-!
# A uniform refined product bound from one finite moment and a constant theta bound

In this comparison theta(x) ≤ 1.02 x is enough at every natural argument.
There is no decaying relative-error term in the hypothesis.
-/

namespace Arratia.Product
open Arithmetic Real

def ConstantTheta : Prop := ∀ n : ℕ, theta n ≤ 102/100*n

theorem smooth_moment (ht : ConstantTheta) {n : ℕ} (hn : 100000000 ≤ n) :
    moment n + 5455/10000 ≤ log n := by
  have hn0 : 0 < n := by omega
  have hx : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hc : theta 4096 ≤ 4200 := by
    have := ht 4096
    norm_num at this
    linarith only [this]
  have hs := Finset.sum_le_sum (s:=primesUpTo n)
    (fun q hq => smooth_compensated (mem_primesUpTo.mp hq).1 (mem_primesUpTo.mp hq).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,smooth_contributions,← Finset.mul_sum] at hs
  have he := smoothError_sum hc n n (by omega) hn0
  have hf := smooth_fact n hn0
  have hw := weightedLoss_total (by norm_num : (0:ℝ) ≤ 102/100) ht hn0
  unfold weightedLoss at hw
  have ht' := mul_le_mul_of_nonneg_left
    ((sub_le_self (tail 4096) (tail_nonneg hn0)).trans tail_4096)
    (show 0 ≤ (n:ℝ)^3/3 by positivity)
  refine le_trans (add_le_add_left (moment_mono_step n) _) ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^3/3 by positivity)
  change (n:ℝ)^3/3 * ((∑ q ∈ primesUpTo n, log q/(q-1:ℝ)) + _) ≤ _
  linarith only [hs,he,hf,hw,ht',smooth_other hx,show 0 ≤ (n:ℝ)^3 by positivity]

def InitialProduct : Prop :=
  (56034:ℝ)/100000 ≤ alpha 100000000 * (moment 100000000 + 5455/10000)

theorem initial_product_of_bounds
    (ha : (5614:ℝ)/10000 ≤ alpha 100000000 * log 100000000)
    (hm : log 100000000 - 58/100 ≤ moment 100000000) : InitialProduct := by
  have hl := Selberg.log_cutoff_lower (le_refl (100000000:ℝ))
  have hh : (56034/56140:ℝ)*log 100000000 ≤ moment 100000000 + 5455/10000 := by
    linarith only [hl,hm]
  unfold InitialProduct
  linarith only [ha,mul_le_mul_of_nonneg_left hh (alpha_nonneg 100000000)]

theorem smoothed_lower (ht : ConstantTheta) (hs : InitialProduct)
    {q : ℕ} (hq : 100000000 ≤ q) : (56034:ℝ)/100000 ≤ alpha q * log q :=
  le_trans hs (product_lower hq (fun _ hn => smooth_moment ht hn))

end Arratia.Product
