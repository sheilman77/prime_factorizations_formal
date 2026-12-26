module

public import Arratia.ChebTable

@[expose] public section

/-!
# Logarithm evaluation and the linear bounds for factorial tables

The bit length of d^10000, together with a directed estimate of log 2,
bounds log d. All checks in the concrete tables use natural arithmetic.
-/

namespace Arratia.Cheb
open Arithmetic Real

def logLow : Table → ℕ
  | [] => 0
  | (d,v)::l => v * Scan.lo (d^10000) + logLow l

def logHigh : Table → ℕ
  | [] => 0
  | (d,v)::l => v * Scan.hi (d^10000) + logHigh l

theorem logLow_bound {d : ℕ} (hd : 0 < d) :
    (Scan.lo (d^10000):ℝ) / 10000000000 ≤ log d := by
  have h := Scan.log_lo (pow_pos hd 10000)
  rw [Nat.cast_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem logHigh_aux {p : ℕ} (hp : 0 < p) :
    1000000*log p ≤ (Scan.hi p:ℝ) := by
  have h := log_le_log (by exact_mod_cast hp : (0:ℝ) < p)
    (by exact_mod_cast Nat.lt_log2_self.le : (p : ℝ) ≤ 2 ^ (p.log2 + 1))
  rw [log_pow] at h
  have h2 := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2
    (Nat.cast_nonneg (α := ℝ) (p.log2 + 1))
  unfold Scan.hi
  push_cast at h h2 ⊢
  linarith only [h,h2]

theorem logHigh_bound {d : ℕ} (hd : 0 < d) :
    log d ≤ (Scan.hi (d^10000):ℝ) / 10000000000 := by
  have h := logHigh_aux (pow_pos hd 10000)
  rw [Nat.cast_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem single_entry {n d : ℕ} (v : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (v:ℝ)*n*(log n-1) - v*((Scan.hi (d^10000):ℝ)/10000000000)*n + d*v*(1-log n)
      ≤ (d:ℝ)*v*F (n/d) ∧
    (d:ℝ)*v*F (n/d) ≤
      (v:ℝ)*n*(log n-1) - v*((Scan.lo (d^10000):ℝ)/10000000000)*n + d*v*(1+log n) := by
  obtain ⟨hl,hu⟩ := stirling_div hd hdn
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hcancel : (d:ℝ)*v*((n:ℝ)/d*(log n-log d-1)) = (v:ℝ)*n*(log n-log d-1) := by
    field_simp
  have hm : 0 ≤ (d:ℝ)*v := by positivity
  have ht : 0 ≤ (v:ℝ)*n := by positivity
  constructor
  · linarith only [hcancel,mul_le_mul_of_nonneg_left hl hm,
      mul_le_mul_of_nonneg_left (logHigh_bound hd) ht]
  · linarith only [hcancel,mul_le_mul_of_nonneg_left hu hm,
      mul_le_mul_of_nonneg_left (logLow_bound hd) ht]

set_option maxHeartbeats 800000 in
theorem table_bounds {n : ℕ} (hn : 216000 ≤ n) {l : Table} (hv : valid l = true) :
    (units l:ℝ)*n*(log n-1) - (logHigh l:ℝ)/10000000000*n + (mass l:ℝ)*(1-log n)
      ≤ sumF n l ∧
    sumF n l ≤
      (units l:ℝ)*n*(log n-1) - (logLow l:ℝ)/10000000000*n + (mass l:ℝ)*(1+log n) := by
  induction l with
  | nil => simp [sumF,V,floors,units,remSum,mass,logHigh,logLow]
  | cons head l ih =>
    obtain ⟨d,v⟩ := head
    obtain ⟨hd,hv⟩ := valid_cons.mp hv
    obtain ⟨ha,hb⟩ := ih hv
    obtain ⟨h₁,h₂⟩ := single_entry v hd.1 (hd.2.trans hn)
    simp only [units,mass,logHigh,logLow,sumF_cons,Nat.cast_add,Nat.cast_mul]
    constructor
    · linarith only [ha,h₁]
    · linarith only [hb,h₂]

theorem upper_rate {P M : Table} {n T K B : ℕ} (hn : 216000 ≤ n)
    (hp : valid P = true) (hm : valid M = true) (hu : units P = units M)
    (h : upperCheck P M T K = true) (hb : T + remMax P ≤ B) (hd : mass P ≤ mass M) :
    (T:ℝ) * theta n ≤
      (((logHigh M:ℝ) / 10000000000 - (logLow P:ℝ) / 10000000000) +
        ((mass P:ℝ)+mass M) / 17500 + 2*B/((K:ℝ)+1)) * n := by
  have ha := upper_floor_table hp hu h hb n
  have h₁ := (table_bounds hn hp).2
  have h₂ := (table_bounds hn hm).1
  rw [hu] at h₁
  have hlog := mul_le_mul_of_nonneg_left
    (log_216000 (show (216000:ℝ) ≤ n by exact_mod_cast hn))
    (show 0 ≤ (mass P:ℝ)+mass M by positivity)
  have hd' : (mass P:ℝ) ≤ mass M := by exact_mod_cast hd
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha, h₁, h₂, hlog, hd']

theorem lower_rate {P M : Table} {n T K B : ℕ} (hn : 216000 ≤ n)
    (hp : valid P = true) (hm : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) (hd : mass M ≤ mass P) :
    (((logLow M:ℝ) / 10000000000 - (logHigh P:ℝ) / 10000000000) -
        ((mass P:ℝ)+mass M) / 17500 - 2*B/((K:ℝ)+1)) * n ≤
        (T:ℝ) * ((primeCount n:ℝ) * log n) := by
  have ha := lower_floor_table hm hu h hb n
  have h₁ := (table_bounds hn hp).1
  have h₂ := (table_bounds hn hm).2
  rw [hu] at h₁
  have hlog := mul_le_mul_of_nonneg_left
    (log_216000 (show (216000:ℝ) ≤ n by exact_mod_cast hn))
    (show 0 ≤ (mass P:ℝ)+mass M by positivity)
  have hd' : (mass M:ℝ) ≤ mass P := by exact_mod_cast hd
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha,h₁,h₂,hlog,hd']

end Arratia.Cheb
