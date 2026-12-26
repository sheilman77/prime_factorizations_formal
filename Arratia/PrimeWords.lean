module

public import Arratia.Prefix
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# Sorted word cylinders and exponent conditions

A sorted prefix ending at `p` fixes the multiplicities below `p`, and only
requires a lower bound at `p`.  This is the combinatorial bridge between
prime-word cylinders and independent geometric coordinate events.
-/

namespace Arratia.PrimeWords

theorem sorted_head_le {x : ℕ} {xs : List ℕ}
    (h : List.Pairwise (· ≤ ·) (x::xs)) {y : ℕ} (hy : y ∈ x::xs) : x ≤ y := by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 y hy

/-- The fixed smaller counts and sufficient top count force a prefix. -/
theorem prefix_of_sorted_counts {a b : List ℕ} {p : ℕ}
    (ha : List.Pairwise (· ≤ ·) a) (hb : List.Pairwise (· ≤ ·) b)
    (hmax : ∀ q ∈ a, q ≤ p)
    (hsmall : ∀ q < p, a.count q = b.count q)
    (htop : a.count p ≤ b.count p) : a <+: b := by
  induction a generalizing b with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    have hx : x ≤ p := hmax x (by simp)
    have hcx : (x::xs).count x ≤ b.count x := by
      rcases lt_or_eq_of_le hx with hxlt | hxeq
      · exact (hsmall x hxlt).le
      · simpa only [hxeq] using htop
    have hxmem : x ∈ b := List.count_pos_iff.mp
      (lt_of_lt_of_le (by simp) hcx)
    cases b with
    | nil => simp at hxmem
    | cons y ys =>
      have hyx : y ≤ x := sorted_head_le hb hxmem
      have hxy : x ≤ y := by
        by_cases hyp : y < p
        · have hycount : 0 < (x::xs).count y := by
            rw [hsmall y hyp]
            simp
          exact sorted_head_le ha (List.count_pos_iff.mp hycount)
        · omega
      have hxyEq : x = y := le_antisymm hxy hyx
      subst y
      have htail : xs <+: ys := by
        apply ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
          (fun q hq => hmax q (by simp [hq]))
        · intro q hq
          have h := hsmall q hq
          simp only [List.count_cons] at h
          omega
        · simp only [List.count_cons] at htop
          omega
      obtain ⟨s, hs⟩ := htail
      exact ⟨s, by simpa only [List.cons_append] using congrArg (List.cons x) hs⟩

/-- A sorted prefix containing its greatest letter has exactly the same
counts as the full word below that letter. -/
theorem counts_of_sorted_prefix {a b : List ℕ} {p : ℕ}
    (hb : List.Pairwise (· ≤ ·) b) (hp : p ∈ a) (hab : a <+: b) :
    (∀ q < p, a.count q = b.count q) ∧ a.count p ≤ b.count p := by
  obtain ⟨s, rfl⟩ := hab
  have hcross := (List.pairwise_append.mp hb).2.2
  constructor
  · intro q hq
    have hnot : q ∉ s := by
      intro hqs
      have := hcross p hp q hqs
      omega
    simp [List.count_append, List.count_eq_zero.mpr hnot]
  · simp only [List.count_append]
    omega

/-- Exact cylinder characterization for sorted words with largest letter `p`. -/
theorem prefix_iff_sorted_counts {a b : List ℕ} {p : ℕ}
    (ha : List.Pairwise (· ≤ ·) a) (hb : List.Pairwise (· ≤ ·) b)
    (hp : p ∈ a) (hmax : ∀ q ∈ a, q ≤ p) :
    a <+: b ↔ (∀ q < p, a.count q = b.count q) ∧ a.count p ≤ b.count p := by
  constructor
  · exact counts_of_sorted_prefix hb hp
  · rintro ⟨hsmall, htop⟩
    exact prefix_of_sorted_counts ha hb hmax hsmall htop

/-- The form directly used by a first-entry word `r ++ [p]`. -/
theorem entry_prefix_iff_counts {r b : List ℕ} {p : ℕ}
    (ha : List.Pairwise (· ≤ ·) (r++[p])) (hb : List.Pairwise (· ≤ ·) b) :
    r++[p] <+: b ↔
      (∀ q < p, (r++[p]).count q = b.count q) ∧ (r++[p]).count p ≤ b.count p := by
  apply prefix_iff_sorted_counts ha hb (by simp)
  intro q hq
  rcases List.mem_append.mp hq with hqr | hqp
  · exact (List.pairwise_append.mp ha).2.2 q hqr p (by simp)
  · exact (List.mem_singleton.mp hqp).le

/-- Specialization to the canonical prime words of actual integers. -/
theorem primeWord_prefix_iff_counts (a m p : ℕ)
    (hp : p ∈ a.primeFactorsList) (hmax : ∀ q ∈ a.primeFactorsList, q ≤ p) :
    a.primeFactorsList <+: m.primeFactorsList ↔
      (∀ q < p, a.primeFactorsList.count q = m.primeFactorsList.count q) ∧
        a.primeFactorsList.count p ≤ m.primeFactorsList.count p :=
  prefix_iff_sorted_counts (Nat.primeFactorsList_sorted a).pairwise
    (Nat.primeFactorsList_sorted m).pairwise hp hmax

open scoped BigOperators

/-- Multiplying prime powers with the word's multiplicities reconstructs
its product; primes outside the word have exponent zero. -/
theorem prod_prime_powers_counts (a : List ℕ) (p : ℕ)
    (hprime : ∀ q ∈ a, q.Prime) (hmax : ∀ q ∈ a, q ≤ p) :
    (∏ q ∈ (Finset.range (p+1)).filter Nat.Prime, q ^ a.count q) = a.prod := by
  symm
  apply Finset.prod_list_count_of_subset
  intro q hq
  have hqa : q ∈ a := List.mem_toFinset.mp hq
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hmax q hqa)), hprime q hqa⟩

end Arratia.PrimeWords
