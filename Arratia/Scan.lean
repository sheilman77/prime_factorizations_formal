module

public import Arratia.Coverage
public import Arratia.LogBounds
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-!
# A finite proof by an integer scan

Before visiting q, B is the product of the primes below q, A is the
product of those primes decreased by one, and S/B is the accumulated
weighted prime sum. Their updates require only natural arithmetic. The
same B tests primality at q. A saved product at p tests p-roughness.
-/

namespace Arratia.Scan
open Arithmetic
open scoped BigOperators

def prim (p : ℕ) := ∏ r ∈ primesBelow p, r

theorem prim_pos (p : ℕ) : 0 < prim p :=
  Finset.prod_pos fun _ hr => (mem_primesBelow.mp hr).2.pos

theorem theta_eq_log_prim (p : ℕ) : thetaBelow p = Real.log (prim p) := by
  unfold thetaBelow prim
  rw [Nat.cast_prod, Real.log_prod]
  intro q hq
  exact_mod_cast (mem_primesBelow.mp hq).2.ne_zero

theorem rough_gcd (p m : ℕ) : Nat.gcd (prim p) m = 1 ↔ Rough p m := by
  change (prim p).Coprime m ↔ _
  rw [prim, Nat.coprime_prod_left_iff]
  exact forall_congr' fun q => forall_congr' fun hq =>
    (mem_primesBelow.mp hq).2.coprime_iff_not_dvd

theorem rough_self_iff {q : ℕ} (hq : 2 ≤ q) : Rough q q ↔ q.Prime := by
  refine ⟨fun h => Nat.prime_def_lt'.mpr ⟨hq,?_⟩,
    fun hp => (prime_rough_iff hp).mpr le_rfl⟩
  intro r hr hlt hd
  exact h r.minFac (mem_primesBelow.mpr
    ⟨lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt, Nat.minFac_prime (by omega)⟩)
      (dvd_trans (Nat.minFac_dvd _) hd)

theorem test_prime {q : ℕ} (hq : 2 ≤ q) : Nat.gcd (prim q) q = 1 ↔ q.Prime :=
  (rough_gcd q q).trans (rough_self_iff hq)

theorem prim_succ (q : ℕ) : prim (q+1) = if q.Prime then prim q * q else prim q := by
  by_cases hp : q.Prime <;>
    simp [prim, primesBelow, Finset.range_add_one, Finset.filter_insert, hp, mul_comm]

def num (p : ℕ) := ∏ r ∈ primesBelow p, (r-1)

theorem num_succ (q : ℕ) : num (q+1) = if q.Prime then num q * (q-1) else num q := by
  by_cases hp : q.Prime <;>
    simp [num, primesBelow, Finset.range_add_one, Finset.filter_insert, hp, mul_comm]

theorem num_eq (p : ℕ) : (num p : ℝ) = alpha p * prim p := by
  unfold num alpha prim
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h := (mem_primesBelow.mp hq).2
  have h0 : (q : ℝ) ≠ 0 := by exact_mod_cast h.ne_zero
  rw [Nat.cast_sub h.one_le, Nat.cast_one, sub_mul, one_mul, inv_mul_cancel₀ h0]

/-- Computable products at a threshold. The accumulator starts below 2. -/
def table : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | q+1 =>
    let t := table q
    if 2 ≤ q ∧ Nat.gcd t.2 q = 1 then (t.1 * (q-1),t.2*q) else t

theorem table_eq (p : ℕ) : table p = (num p, prim p) := by
  induction p with
  | zero => simp [table,num,prim,primesBelow]
  | succ q ih =>
    have h : (2 ≤ q ∧ Nat.gcd (prim q) q = 1) ↔ q.Prime := by
      exact ⟨fun h => (test_prime h.1).mp h.2, fun h => ⟨h.two_le,(test_prime h.two_le).mpr h⟩⟩
    rw [table, ih, num_succ, prim_succ]
    simp only [h]
    split <;> rfl

def countBefore (p q : ℕ) : ℕ := ((Finset.range q).filter fun m => 0 < m ∧ Rough p m).card
noncomputable def sumBefore (p q : ℕ) : ℝ := ∑ r ∈ (primesBelow q).filter (p < ·), alpha r

theorem count_eq (p q : ℕ) : countBefore p (q+1) = roughCount p q := by
  unfold countBefore roughCount roughNumbers
  rw [Nat.floor_natCast]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  grind

theorem sum_eq (p q : ℕ) : sumBefore p (q+1) = weightedPrimeSum p q := by
  simp [sumBefore,weightedPrimeSum,largerPrimes,primesBelow,primesUpTo]

theorem start_count {p : ℕ} (hp : 2 ≤ p) : countBefore p p = 1 := by
  have h : ((Finset.range p).filter fun m => 0 < m ∧ Rough p m) = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hmp,hm,hr⟩
      by_contra hne
      exact hr m.minFac (mem_primesBelow.mpr
        ⟨lt_of_le_of_lt (Nat.minFac_le hm) hmp,Nat.minFac_prime hne⟩) (Nat.minFac_dvd _)
    · rintro rfl
      exact ⟨hp,by decide,rough_one p⟩
  simp [countBefore,h]

theorem start_sum (p : ℕ) : sumBefore p p = 0 := by
  have he : (primesBelow p).filter (p < ·) = ∅ := by
    exact Finset.filter_false_of_mem fun _ h => not_lt_of_ge (mem_primesBelow.mp h).1.le
  simp [sumBefore,he]

theorem count_step {q : ℕ} (p : ℕ) (hq : 2 ≤ q) :
    countBefore p (q+1) = countBefore p q + (if Nat.gcd (prim p) q = 1 then 1 else 0) := by
  have hq' : 0 < q := by omega
  by_cases h : Rough p q <;>
    simp [countBefore, Finset.range_add_one, Finset.filter_insert,hq',rough_gcd,h]

theorem sum_step (p q : ℕ) :
    sumBefore p (q+1) = sumBefore p q + if q.Prime ∧ p < q then alpha q else 0 := by
  by_cases hp : q.Prime <;> by_cases hq : p < q <;>
    simp [sumBefore, primesBelow, Finset.range_add_one, Finset.filter_insert,hp,hq,add_comm]

def lo (p : ℕ) := 693147 * p.log2
def hi (b : ℕ) := 693148 * (b.log2 + 1)

theorem log_lo {p : ℕ} (hp : 0 < p) : (lo p : ℝ) ≤ 1000000 * Real.log p := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ p.log2)
    (by exact_mod_cast Nat.log2_self_le hp.ne' : (2:ℝ) ^ p.log2 ≤ p)
  rw [Real.log_pow] at h
  have h2 := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.1
    (Nat.cast_nonneg (α := ℝ) p.log2)
  unfold lo
  push_cast
  linarith

theorem log_hi (p : ℕ) : 1000000 * thetaBelow p ≤ (hi (prim p) : ℝ) := by
  have hp := prim_pos p
  have h := Real.log_le_log (by positivity : (0 : ℝ) < prim p)
    (by exact_mod_cast Nat.lt_log2_self.le : (prim p : ℝ) ≤ 2 ^ ((prim p).log2 + 1))
  rw [Real.log_pow] at h
  have h2 := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2
    (Nat.cast_nonneg (α := ℝ) ((prim p).log2 + 1))
  rw [theta_eq_log_prim]
  unfold hi
  push_cast at h h2 ⊢
  linarith

end Arratia.Scan
