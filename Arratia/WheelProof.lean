module

public import Arratia.Wheel
public import Arratia.BonferroniBounds

@[expose] public section

/-!
# Turning a finite discrepancy check into a uniform bound

The lower side is checked with n+1 to include the left limit of every jump.
-/

namespace Arratia.Wheel
open Arithmetic Scan SmallTail

def N (n : ℕ) := (roughNumbers 19 n).card

theorem next (n : ℕ) :
    N (n+1) = N n + if Nat.gcd 510510 (n+1) = 1 then 1 else 0 := by
  have he (j : ℕ) : N j = countBefore 19 (j+1) := by
    rw [count_eq,roughCount,Nat.floor_natCast]; rfl
  cases n with
  | zero =>
    have h1 : N 1 = 1 := by decide +kernel
    have h0 : N 0 = 0 := by decide +kernel
    rw [h1,h0]; decide
  | succ n =>
    rw [he,he,count_step 19 (by omega : 2 ≤ n + 1 + 1),
      show prim 19 = 510510 by decide +kernel]

def Checked (s t c d : ℕ) : Prop :=
  N s = c → N t = d ∧ ∀ i, s ≤ i → i < t → Good i (N i)

theorem correct {k n c d : ℕ} (h : run k n c d = true) : Checked n (n+k) c d := by
  induction k generalizing n c with
  | zero =>
    rw [run,decide_eq_true_eq] at h
    exact fun hc => ⟨hc.trans h, fun _ _ _ => by omega⟩
  | succ k ih =>
    intro hc
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at h
    have hv := ih h.2 (by rw [next,hc])
    rw [show n + (k+1) = n+1+k by omega]
    refine ⟨hv.1,?_⟩
    intro i h₁ h₂
    by_cases h₃ : i = n
    · rw [h₃,hc]; exact h.1
    exact hv.2 i (by omega) h₂

theorem combine {s t u c d e : ℕ} (a : Checked s t c d) (b : Checked t u d e) :
    Checked s u c e := by
  intro h
  obtain ⟨hd,ha⟩ := a h
  obtain ⟨he,hb⟩ := b hd
  exact ⟨he,fun i h₁ h₂ => if h : i < t then ha i h₁ h else hb i (by omega) h₂⟩

theorem extend (h : Checked 0 510510 0 92160) (n : ℕ) : Good n (N n) := by
  obtain ⟨hh,hs⟩ := h (by decide +kernel)
  have hd : ∀ q ∈ primesBelow 19, q ∣ 510510 := by decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 510510
    · exact hs n (Nat.zero_le _) hn
    have he : N n = N 510510 + N (n-510510) := by
      have hn' : 510510 + (n-510510) = n := by omega
      exact (congrArg N hn').symm.trans
        (le_antisymm (ThetaSeven.rough_period_le hd (n-510510)) (rough_period_ge hd (n-510510)))
    rw [he,hh]
    have hi := ih (n-510510) (by omega)
    unfold Good at *
    omega

theorem seed (h : Checked 0 510510 0 92160) (y : ℝ) (hy : 0 ≤ y) :
    |error 19 y| ≤ 6 := by
  have he : alpha 19 * 510510 = 92160 := by
    have t := num_eq 19
    rw [show prim 19 = 510510 by decide +kernel,
      show num 19 = 92160 by decide +kernel] at t
    norm_num at t
    exact t.symm
  have ht := extend h ⌊y⌋₊
  have hn : roughCount 19 y = N ⌊y⌋₊ := rfl
  have h₁ : (510510:ℝ)*N ⌊y⌋₊ ≤ 92160*⌊y⌋₊ + 6*510510 := by exact_mod_cast ht.1
  have h₂ : (92160:ℝ)*(⌊y⌋₊ + 1) ≤ 510510*N ⌊y⌋₊ + 6*510510 := by exact_mod_cast ht.2
  rw [error,hn,abs_le]
  constructor <;> linarith only [h₁,h₂,Nat.floor_le hy,Nat.lt_floor_add_one y,
    congrArg (fun z : ℝ => y * z) he]

end Arratia.Wheel
