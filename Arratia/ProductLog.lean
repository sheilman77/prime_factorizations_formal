module

public import Arratia.LogBounds
public import Arratia.Scan

@[expose] public section

/-!
# Low-cost integer enclosures for logarithms

The residual argument after division by 2^k lies between one and two.
Here two nonnegative terms and a uniform tail are enough.
-/

namespace Arratia.Product
open Arithmetic Real

def scale : ℕ := 1000000000
def power (q : ℕ) := 2 ^ q.log2
def lowerLog (q : ℕ) :=
  let a := q - power q
  let b := q + power q
  693147180 * q.log2 + (2 * scale * a * (3*b^2 + a^2)) / (3*b^3)
def upperLog (q : ℕ) := lowerLog q + 2000001 + q.log2

theorem power_bounds {q : ℕ} (hq : 0 < q) :
    0 < power q ∧ power q ≤ q ∧ q ≤ 2*power q := by
  refine ⟨by unfold power; positivity, Nat.log2_self_le hq.ne',?_⟩
  simpa [power,pow_succ,mul_comm] using (Nat.lt_log2_self (n:=q)).le

theorem transform_small {x : ℝ} (hl : 1 ≤ x) (hh : x ≤ 2) :
    LogBounds.remainder x 2 ≤ 1/500 := by
  have hz := LogBounds.transform_nonneg hl
  have hu : LogBounds.transform x ≤ 1/3 := by
    rw [LogBounds.transform,div_le_iff₀ (by linarith)]
    linarith
  have h5 := pow_le_pow_left₀ hz hu 5
  have h2 := pow_le_pow_left₀ hz hu 2
  unfold LogBounds.remainder
  norm_num
  rw [div_le_iff₀ (by linarith)]
  linarith only [h2,h5]

theorem transform_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    LogBounds.partialSum (x/y) 2 =
      2 * (x-y) * (3*(x+y)^2 + (x-y)^2) / (3*(x+y)^3) := by
  have h : LogBounds.transform (x/y) = (x-y)/(x+y) := by
    unfold LogBounds.transform
    field_simp
  norm_num [LogBounds.partialSum,LogBounds.term,Finset.sum_range_succ,h]
  field_simp

theorem quotient_bounds (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ((m/n : ℕ):ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ ((m/n : ℕ):ℝ) + 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn',div_le_iff₀' hn']
  refine ⟨by exact_mod_cast Nat.div_mul_le_self m n,?_⟩
  have h : m ≤ n * (m/n + 1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod m n
    have := Nat.mod_lt m hn
    omega
  exact_mod_cast h

theorem logs {q : ℕ} (hq : 0 < q) :
    (lowerLog q:ℝ) ≤ scale * log q ∧ (scale:ℝ) * log q ≤ upperLog q := by
  obtain ⟨hp,hlo,hhi⟩ := power_bounds hq
  have hp' : (0:ℝ) < power q := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr1 := (one_le_div hp').mpr (by exact_mod_cast hlo : (power q:ℝ) ≤ q)
  have hr2 := (div_le_iff₀ hp').mpr (by exact_mod_cast hhi : (q:ℝ) ≤ 2*power q)
  have ht := LogBounds.log_enclosure hr1 2
  have ht' := transform_small hr1 hr2
  have he := quotient_bounds
    (2 * scale * (q-power q) * (3*(q+power q)^2 + (q-power q)^2))
    (by positivity : 0 < 3*(q+power q)^3)
  have he' : ((2 * scale * (q-power q) * (3*(q+power q)^2 + (q-power q)^2):ℕ):ℝ) /
      ((3*(q+power q)^3:ℕ):ℝ) =
      scale * LogBounds.partialSum ((q:ℝ)/power q) 2 := by
    rw [transform_ratio hq' hp',Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlo]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hlo]
    ring
  rw [he'] at he
  have hlog : log ((q:ℝ)/power q) = log q - q.log2 * log 2 := by
    rw [log_div hq'.ne' hp'.ne', power,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [hlog] at ht
  have h2l := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.1
    (Nat.cast_nonneg (α := ℝ) q.log2)
  have h2u := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2
    (Nat.cast_nonneg (α := ℝ) q.log2)
  simp only [lowerLog,upperLog,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,scale] at he ⊢
  constructor
  · linarith only [he.1,ht.1,h2l,Nat.cast_nonneg (α:=ℝ) q.log2]
  · linarith only [he.2,ht.2,ht',h2u,Nat.cast_nonneg (α:=ℝ) q.log2]

end Arratia.Product
