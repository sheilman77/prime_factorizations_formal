module

public import Arratia.ProductPotential

@[expose] public section

/-!
# A weighted double sum of logarithmic factorials

The operator is twice the sum of prefix sums, starting at one. Its
quadratic weights on the underlying integers smooth the floor error
in the first logarithmic prime moment.
-/

namespace Arratia.Product
open Arithmetic Real
noncomputable section

def prefixSum (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ Finset.range n, f (i+1)
def smooth (n : ℕ) (f : ℕ → ℝ) := 2 * prefixSum n (fun j => prefixSum j f)

theorem prefixSum_succ (n : ℕ) (f : ℕ → ℝ) :
    prefixSum (n+1) f = prefixSum n f + f (n+1) := by simp [prefixSum,Finset.sum_range_succ]

theorem smooth_mono {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i : ℕ, 0 < i → i ≤ n → f i ≤ g i) : smooth n f ≤ smooth n g := by
  unfold smooth prefixSum
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact h (j+1) (by omega) (le_trans (show j+1 ≤ i+1 from Finset.mem_range.mp hj) (show i+1 ≤ n from Finset.mem_range.mp hi))

theorem smooth_mul_right (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    smooth n (fun j => f j * c) = smooth n f * c := by
  simp only [smooth,prefixSum,Finset.mul_sum,Finset.sum_mul,mul_assoc]

theorem smooth_add (n : ℕ) (f g : ℕ → ℝ) :
    smooth n (fun j => f j + g j) = smooth n f + smooth n g := by
  simp only [smooth,prefixSum,Finset.sum_add_distrib,mul_add]

theorem smooth_const (n : ℕ) (x : ℝ) :
    smooth n (fun _ => x) = (n:ℝ) * (n+1) * x := by
  unfold smooth
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_succ,mul_add,ih]
    simp [prefixSum]
    ring

theorem prefixSum_linear (n : ℕ) :
    prefixSum n (fun i => (i:ℝ)) = (n:ℝ) * (n+1) / 2 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_succ,ih,Nat.cast_succ]
    ring

theorem smooth_linear (n : ℕ) :
    smooth n (fun i => (i:ℝ)) = (n:ℝ) * (n+1) * (n+2) / 3 := by
  unfold smooth
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_succ,mul_add,ih,prefixSum_linear,Nat.cast_succ]
    ring

theorem prefixSum_sum {n : ℕ} {s : Finset ℕ} {f : ℕ → ℕ → ℝ} :
    prefixSum n (fun j => ∑ q ∈ s, f j q) = ∑ q ∈ s, prefixSum n (fun j => f j q) :=
  Finset.sum_comm

theorem smooth_sum {n : ℕ} {s : Finset ℕ} {f : ℕ → ℕ → ℝ} :
    smooth n (fun j => ∑ q ∈ s, f j q) = ∑ q ∈ s, smooth n (fun j => f j q) := by
  simp only [smooth,prefixSum_sum,Finset.mul_sum]

theorem log_succ_le {n : ℕ} (hn : 0 < n) :
    log n ≤ log (n+1:ℝ) - 1/(n+1:ℝ) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < n/(n+1:ℝ))
  rw [log_div h0.ne' (by positivity),show (n:ℝ)/(n+1:ℝ) = 1-1/(n+1:ℝ) by field_simp;ring] at h
  linarith

def fact (i : ℕ) := log i.factorial

theorem prefixSum_fact (n : ℕ) (hn : 0 < n) :
    prefixSum n fact ≤ ((n:ℝ)^2/2 + 2*n) * log n - 3/4 * n^2 + n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [prefixSum,fact]
  | succ n hn ih =>
    have hfact := log_factorial (n+1) (by omega)
    have hL := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n+1:ℝ))
    have hlog := mul_le_mul_of_nonneg_left (log_succ_le hn)
      (show (0:ℝ) ≤ n^2/2 + 2*n by positivity)
    have hquot : (n:ℝ)/2 ≤ (n^2/2+2*(n:ℝ))*(1/(n+1:ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    rw [prefixSum_succ]
    unfold fact at ih ⊢
    rw [Nat.cast_succ] at hfact ⊢
    linarith only [ih,hfact,hL,hlog,hquot]

theorem smooth_fact (n : ℕ) (hn : 0 < n) :
    smooth n fact ≤ ((n:ℝ)^3/3 + 6*n^2) * log n - 11/18 * n^3 + 4*n^2 := by
  unfold smooth
  induction n, hn using Nat.le_induction with
  | base => norm_num [prefixSum,fact]
  | succ n hn ih =>
    have ht := prefixSum_fact (n+1) (by omega)
    have hL := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n+1:ℝ))
    have hlog := mul_le_mul_of_nonneg_left (log_succ_le hn)
      (show (0:ℝ) ≤ n^3/3 + 6*n^2 by positivity)
    have hquot : (n:ℝ)^2/3 ≤ (n^3/3+6*(n:ℝ)^2)*(1/(n+1:ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (n:ℝ)]
    rw [prefixSum_succ]
    rw [Nat.cast_succ] at ht ⊢
    linarith only [ih,ht,hL,hlog,hquot,Nat.cast_nonneg (α:=ℝ) n,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hL]

def valuation (q i : ℕ) := (i.factorial.factorization q : ℝ)

theorem smooth_contributions (n : ℕ) :
    ∑ q ∈ primesUpTo n, smooth n (valuation q) * log q = smooth n fact := by
  have he : ∑ q ∈ primesUpTo n, smooth n (valuation q) * log q =
      smooth n (fun j => ∑ q ∈ primesUpTo n, valuation q j * log q) := by
    rw [smooth_sum]
    simp only [smooth_mul_right]
  rw [he]
  unfold smooth prefixSum
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j+1 ≤ n := le_trans (show j+1 ≤ i+1 from Finset.mem_range.mp hj) (show i+1 ≤ n from Finset.mem_range.mp hi)
  rw [fact,← contributions]
  symm
  apply Finset.sum_subset
  · intro q hq
    obtain ⟨hqt,hp⟩ := mem_primesUpTo.mp hq
    exact mem_primesUpTo.mpr ⟨hqt.trans hle,hp⟩
  · intro q hq hq'
    have hq'' : j+1 < q := by
      have hh := (mem_primesUpTo.mp hq).2
      by_contra! heq
      exact hq' (mem_primesUpTo.mpr ⟨heq,hh⟩)
    simp [Nat.factorization_factorial_eq_zero_of_lt hq'']

end
end Arratia.Product
