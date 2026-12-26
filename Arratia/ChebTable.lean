module

public import Arratia.ChebPsi

@[expose] public section

/-!
# Finite witnesses for linear combinations of log factorials

Each entry (d,v) carries coefficient d*v at dilation d. Consequently
the vanishing of the total reciprocal coefficient amounts to equality of
the sums of v in the two lists. At a floor argument k the main terms cancel
and only the remainders k % d need checking.
-/

namespace Arratia.Cheb
open Arithmetic Real

abbrev Table := List (ℕ × ℕ)

def units : Table → ℕ
  | [] => 0
  | (_,v)::l => v + units l

def mass : Table → ℕ
  | [] => 0
  | (d,v)::l => d*v + mass l

def remSum (k : ℕ) : Table → ℕ
  | [] => 0
  | (d,v)::l => (k%d)*v + remSum k l

def remMax : Table → ℕ
  | [] => 0
  | (d,v)::l => (d-1)*v + remMax l

def valid : Table → Bool
  | [] => true
  | (d,_)::l => decide (0 < d ∧ d ≤ 216000) && valid l

theorem valid_cons {d v : ℕ} {l : Table} :
    valid ((d,v)::l) = true ↔ (0 < d ∧ d ≤ 216000) ∧ valid l = true := by
  simp [valid]

theorem remSum_le (k : ℕ) {l : Table} (hv : valid l = true) : remSum k l ≤ remMax l := by
  induction l with
  | nil => simp [remSum,remMax]
  | cons h l ih =>
    obtain ⟨d,v⟩ := h
    obtain ⟨hd,hv⟩ := valid_cons.mp hv
    have h := Nat.mod_lt k hd.1
    rw [remSum,remMax]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (by omega)) (ih hv)

theorem remSum_zero (l : Table) : remSum 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons h l ih => obtain ⟨d,v⟩ := h; simp [remSum,ih]

/-- The floor sum with no sign attached to its entries. -/
noncomputable def floors (l : Table) (k : ℕ) : ℝ :=
  (units l:ℝ) * k - remSum k l

noncomputable def sumF (n : ℕ) (l : Table) : ℝ := V n (floors l)

theorem floors_cons (d v k : ℕ) (l : Table) :
    floors ((d,v)::l) k = (d:ℝ)*v * floorFun d k + floors l k := by
  rw [floors,floors,units,remSum,floorFun]
  push_cast
  have h : (d:ℝ)*((k/d:ℕ):ℝ)+((k%d:ℕ):ℝ) = k := by exact_mod_cast Nat.div_add_mod k d
  linarith only [congrArg (fun x => x*(v:ℝ)) h]

theorem V_add (n : ℕ) (f g : ℕ → ℝ) :
    V n (fun k => f k + g k) = V n f + V n g := by
  simp only [V, Finset.sum_add_distrib,add_mul]

theorem V_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    V n (fun k => c * f k) = c * V n f := by
  simp only [V, ← Finset.mul_sum, mul_assoc]

theorem sumF_cons (n d v : ℕ) (l : Table) :
    sumF n ((d,v)::l) = (d:ℝ)*v * F (n/d) + sumF n l := by
  have he : floors ((d,v)::l) = fun k => (d:ℝ)*v * floorFun d k + floors l k :=
    funext (fun k => floors_cons d v k l)
  rw [sumF, he,V_add,V_mul, ← F_div,sumF]

/-- Check all positive integer arguments through K. -/
def upperCheck (P M : Table) (T : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (T + remSum (k+1) P ≤ remSum (k+1) M) && upperCheck P M T k

def lowerCheck (P M : Table) (T : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (remSum (k+1) M ≤ T + remSum (k+1) P) && lowerCheck P M T k

theorem upperCheck_le {P M : Table} {T K : ℕ} (h : upperCheck P M T K = true)
    {k : ℕ} (h0 : 0 < k) (hK : k ≤ K) : T + remSum k P ≤ remSum k M := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [upperCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hk : k = K+1
    · exact hk ▸ h.1
    exact ih h.2 (by omega)

theorem lowerCheck_le {P M : Table} {T K : ℕ} (h : lowerCheck P M T K = true)
    {k : ℕ} (h0 : 0 < k) (hK : k ≤ K) : remSum k M ≤ T + remSum k P := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [lowerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hk : k = K+1
    · exact hk ▸ h.1
    exact ih h.2 (by omega)

theorem upper_floors {P M : Table} {T K B : ℕ}
    (hv : valid P = true) (hu : units P = units M)
    (h : upperCheck P M T K = true) (hb : T + remMax P ≤ B) (k : ℕ) :
    T * cut 1 k + floors M k ≤ floors P k + B * cut (K+1) k := by
  rw [floors,floors,hu,cut,cut]
  by_cases hk : k = 0
  · subst k
    simp [remSum_zero]
  rw [if_pos (by omega : 1 ≤ k)]
  by_cases hK : k ≤ K
  · rw [if_neg (by omega : ¬ K+1 ≤ k)]
    have hc : (T:ℝ) + remSum k P ≤ remSum k M := by exact_mod_cast upperCheck_le h (by omega) hK
    linarith only [hc]
  rw [if_pos (by omega : K+1 ≤ k)]
  have hr : (T:ℝ) + remSum k P ≤ B := by
    exact_mod_cast (Nat.add_le_add_left (remSum_le k hv) T).trans hb
  linarith only [hr,Nat.cast_nonneg (α:=ℝ) (remSum k M)]

theorem lower_floors {P M : Table} {T K B : ℕ}
    (hv : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) (k : ℕ) :
    floors P k ≤ T * cut 1 k + floors M k + B * cut (K+1) k := by
  rw [floors,floors,hu,cut,cut]
  by_cases hk : k = 0
  · subst k
    simp [remSum_zero]
  rw [if_pos (by omega : 1 ≤ k)]
  by_cases hK : k ≤ K
  · rw [if_neg (by omega : ¬ K+1 ≤ k)]
    have hc : (remSum k M:ℝ) ≤ T + (remSum k P:ℝ) := by
      exact_mod_cast lowerCheck_le h (by omega) hK
    linarith only [hc]
  rw [if_pos (by omega : K+1 ≤ k)]
  have hr : (remSum k M:ℝ) ≤ T + (B:ℝ) := by exact_mod_cast (remSum_le k hv).trans hb
  linarith only [hr,Nat.cast_nonneg (α:=ℝ) (remSum k P)]

theorem upper_floor_table {P M : Table} {T K B : ℕ}
    (hv : valid P = true) (hu : units P = units M)
    (h : upperCheck P M T K = true) (hb : T + remMax P ≤ B) (n : ℕ) :
    T * theta n ≤ sumF n P - sumF n M + B * (2 * ((n:ℝ)/(K+1))) := by
  have hV := V_mono n (upper_floors hv hu h hb)
  rw [V_add,V_add,V_mul,V_mul] at hV
  have ha := mul_le_mul_of_nonneg_left (theta_le_cut n) (Nat.cast_nonneg (α:=ℝ) T)
  have ht := mul_le_mul_of_nonneg_left (psi_le (Nat.succ_pos K) n) (Nat.cast_nonneg (α:=ℝ) B)
  rw [Nat.cast_succ] at ht
  unfold sumF
  linarith only [ha,hV,ht]

theorem lower_floor_table {P M : Table} {T K B : ℕ}
    (hv : valid M = true) (hu : units P = units M)
    (h : lowerCheck P M T K = true) (hb : remMax M ≤ T+B) (n : ℕ) :
    sumF n P - sumF n M - B * (2 * ((n:ℝ)/(K+1))) ≤ T * ((primeCount n:ℝ) * log n) := by
  have hV := V_mono n (lower_floors hv hu h hb)
  rw [V_add,V_add,V_mul,V_mul] at hV
  have ha := mul_le_mul_of_nonneg_left (cut_le_pi n) (Nat.cast_nonneg (α:=ℝ) T)
  have ht := mul_le_mul_of_nonneg_left (psi_le (Nat.succ_pos K) n) (Nat.cast_nonneg (α:=ℝ) B)
  rw [Nat.cast_succ] at ht
  unfold sumF
  linarith only [ha,hV,ht]

end Arratia.Cheb
