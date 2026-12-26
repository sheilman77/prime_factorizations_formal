module

public import Arratia.Lower4Defs
public import Arratia.GridProof
public import Arratia.ProductLog

@[expose] public section

/-!
# Certified prime statistics on the power grid

Each leaf scans a short interval. The two division operations round up
the Euler product and the sum of reciprocal primes. The prime count is
exact. The reciprocal sum resets at every change of cell.
-/

namespace Arratia.Lower4.Table
open Arithmetic Buchstab SmallTail

def run (A W B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a,w,b => decide (a=A ∧ w=W ∧ b=B)
  | k+1, q,a,w,b =>
    if Nat.gcd (Scan.table (min q Grid.bound)).2 q = 1 then
      run A W B k (q+1) (a*(q-1)/q+1) (w+(D/q+1)) (b+1)
    else run A W B k (q+1) a w b

structure State (s q a w b : ℕ) : Prop where
  product : (D:ℝ) * alpha q ≤ a
  sum : (D:ℝ) * (∑ t ∈ band s q, 1/(t:ℝ)) ≤ w
  count : (primesBelow q).card = b

theorem advance {s q a w b : ℕ} (hs : s ≤ q) (hp : q.Prime) (h : State s q a w b) :
    State s (q+1) (a*(q-1)/q+1) (w+(D/q+1)) (b+1) := by
  constructor
  · rw [Nat.cast_add,Nat.cast_one]
    refine le_trans (alpha_step_upper hp h.product) (le_trans ?_ (Product.quotient_bounds _ hp.pos).2)
    rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
    have hq : (0:ℝ) < q := by exact_mod_cast hp.pos
    exact le_of_eq (by field_simp)
  · rw [band_step hs hp,Finset.sum_insert (upper_not_mem s q),mul_add,
      Nat.cast_add,Nat.cast_add,Nat.cast_one,add_comm ((w:ℝ)),← mul_div_assoc,mul_one]
    exact add_le_add (Product.quotient_bounds _ hp.pos).2 h.sum
  · have hnot : q ∉ primesBelow q := by simp
    rw [primesBelow_succ_of_prime hp,Finset.card_insert_of_notMem hnot,h.count]

def Span (l r a w b A W B : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ l → State s l a w b → State s r A W B

theorem join {l mid r a w b A W B f g h : ℕ}
    (h₀ : l ≤ mid) (h₁ : Span l mid a w b f g h) (h₂ : Span mid r f g h A W B) :
    Span l r a w b A W B :=
  fun s hs hv => h₂ s (hs.trans h₀) (h₁ s hs hv)

theorem verified (k q a w b : ℕ) {A W B : ℕ} (hq : 2 ≤ q)
    (hmax : q+k ≤ Grid.bound^2) (hr : run A W B k q a w b = true) :
    Span q (q+k) a w b A W B := by
  induction k generalizing q a w b with
  | zero =>
    rw [run,decide_eq_true_eq] at hr
    obtain ⟨rfl,rfl,rfl⟩ := hr
    exact fun _ _ hv => hv
  | succ k ih =>
    intro s hs hv
    rw [show q+(k+1)=q+1+k by omega]
    rw [run] at hr
    simp only [Grid.trial hq (by omega)] at hr
    by_cases hp : q.Prime
    · rw [if_pos hp] at hr
      exact ih _ _ _ _ (by omega) (by omega) hr s (by omega) (advance hs hp hv)
    · rw [if_neg hp] at hr
      apply ih _ _ _ _ (by omega) (by omega) hr s (by omega)
      exact ⟨by simpa only [alpha_succ,if_neg hp] using hv.product,
        by simpa only [band_skip s hp] using hv.sum,
        by simpa only [primesBelow_succ_of_not_prime hp] using hv.count⟩

variable (A W B P : ℕ → ℕ)

def Marker (i : ℕ) : Prop :=
  (D:ℝ) * alpha (edge i) ≤ A i ∧ (primesBelow (edge i)).card = P i

def Valid (i j : ℕ) : Prop :=
  Marker A P i → Marker A P j ∧ ∀ k : ℕ, i ≤ k → k < j → Cell k (A k) (W k) (B k) (P k)

theorem single {i l r a b a' w' b' : ℕ}
    (ht : Span l r a 0 b a' w' b')
    (htest : edge i = l ∧ edge (i+1) = r ∧ A i = a ∧ P i = b ∧ A (i+1) = a' ∧
      W i = w' ∧ P (i+1) = b' ∧ B i = b') : Valid A W B P i (i+1) := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hB⟩ := htest
  rintro ⟨ha,hp⟩
  have h := ht _ le_rfl ⟨ha,by simp,hp⟩
  refine ⟨⟨h.product,h.count⟩,?_⟩
  intro k hl hu
  obtain rfl : k=i := by omega
  exact ⟨ha,h.sum,h.count.trans hB.symm,hp⟩

theorem glue {i k j : ℕ} (h : Valid A W B P i k) (g : Valid A W B P k j) :
    Valid A W B P i j := by
  intro hi
  obtain ⟨hk,h₁⟩ := h hi
  obtain ⟨hj,h₂⟩ := g hk
  exact ⟨hj,fun m hl hu => if h' : m < k then h₁ m hl h' else h₂ m (by omega) hu⟩

end Arratia.Lower4.Table
