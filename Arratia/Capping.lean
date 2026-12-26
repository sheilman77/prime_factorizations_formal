module

public import Arratia.Hall
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Exponent capping preserves the finite divisor source

The cap `min exponent n` is deliberately larger than the optimal exponent
cap, but it has a uniform finite range and preserves the gcd with
`lcm(1,...,n)`. This file is independent of the probability construction.
-/

namespace Arratia.Capping

/-- The integer represented by a list of bases and a parallel exponent list. -/
def powProduct (ps es : List ℕ) : ℕ :=
  (List.zipWith (fun p e => p ^ e) ps es).prod

@[simp] theorem powProduct_nil (es : List ℕ) : powProduct [] es = 1 := by
  simp [powProduct]

@[simp] theorem powProduct_nil_exponents (ps : List ℕ) : powProduct ps [] = 1 := by
  simp [powProduct]

@[simp] theorem powProduct_cons (p e : ℕ) (ps es : List ℕ) :
    powProduct (p :: ps) (e :: es) = p ^ e * powProduct ps es := by
  simp [powProduct]

theorem powProduct_ne_zero {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (es : List ℕ) :
    powProduct ps es ≠ 0 := by
  induction ps generalizing es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => simp
    | cons e es =>
      rw [powProduct_cons]
      exact mul_ne_zero (pow_ne_zero _ (hprime p (by simp)).ne_zero)
        (ih (fun q hq => hprime q (by simp [hq])) es)

/-- A base absent from the prime list has exponent zero in the product. -/
theorem factorization_powProduct_notMem {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (es : List ℕ) {q : ℕ} (hq : q ∉ ps) :
    (powProduct ps es).factorization q = 0 := by
  induction ps generalizing es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => simp
    | cons e es =>
      have hp := hprime p (by simp)
      have hrest : ∀ a ∈ ps, a.Prime := fun a ha => hprime a (by simp [ha])
      have hqp : q ≠ p := by intro h; exact hq (by simp [h])
      have hqrest : q ∉ ps := fun h => hq (by simp [h])
      rw [powProduct_cons, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
        (powProduct_ne_zero hrest es), add_apply, hp.factorization_pow,
        Finsupp.single_apply, ite_eq_right hqp, ih hrest es hqrest, zero_add]

/-- Capping distinct prime coordinates caps each prime factorization exponent. -/
theorem factorization_powProduct_cap {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (es : List ℕ) (n q : ℕ) :
    (powProduct ps (es.map (fun e => min e n))).factorization q =
      min ((powProduct ps es).factorization q) n := by
  induction ps generalizing es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => simp
    | cons e es =>
      have hp := hprime p (by simp)
      have hrest : ∀ a ∈ ps, a.Prime := fun a ha => hprime a (by simp [ha])
      have hpnot : p ∉ ps := (List.nodup_cons.mp hnodup).1
      have hnd : ps.Nodup := (List.nodup_cons.mp hnodup).2
      simp only [List.map_cons, powProduct_cons]
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
        (powProduct_ne_zero hrest _),
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (powProduct_ne_zero hrest es)]
      simp only [add_apply, hp.factorization_pow, Finsupp.single_apply]
      by_cases hpq : q = p
      · subst q
        rw [ite_eq_left rfl, ite_eq_left rfl, ih hrest hnd,
          factorization_powProduct_notMem hrest es hpnot]
        simp
      · rw [ite_eq_right hpq, ite_eq_right hpq, zero_add, zero_add, ih hrest hnd]

theorem factorization_finset_lcm_le (S : Finset ℕ) (n q : ℕ)
    (hpos : ∀ m ∈ S, m ≠ 0) (hbound : ∀ m ∈ S, m.factorization q ≤ n) :
    (S.lcm id).factorization q ≤ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha0 : a ≠ 0 := hpos a (Finset.mem_insert_self _ _)
    have hS0 : ∀ m ∈ S, m ≠ 0 := fun m hm => hpos m (Finset.mem_insert_of_mem hm)
    have hlcm : S.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hS0
    rw [Finset.lcm_insert]
    change (Nat.lcm a (S.lcm id)).factorization q ≤ n
    rw [Nat.factorization_lcm ha0 hlcm, Finsupp.sup_apply]
    exact max_le (hbound a (Finset.mem_insert_self _ _))
      (ih hS0 (fun m hm => hbound m (Finset.mem_insert_of_mem hm)))

/-- Every exponent in the cutoff LCM is at most the cutoff. -/
theorem factorization_cutoffLCM_le (n q : ℕ) :
    (Arratia.Hall.cutoffLCM n).factorization q ≤ n := by
  apply factorization_finset_lcm_le
  · intro m hm
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm).1)
  · intro m hm
    obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hm
    exact (Nat.factorization_lt q
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hmpos))).le.trans hmn

/-- A general modulus whose exponents are bounded by `n` cannot distinguish
the full prime-power source from its coordinate cap. -/
theorem gcd_powProduct_cap_of_factorization_le {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (es : List ℕ) (n L : ℕ) (hL : L ≠ 0)
    (hbound : ∀ q, L.factorization q ≤ n) :
    Nat.gcd (powProduct ps es) L =
      Nat.gcd (powProduct ps (es.map (fun e => min e n))) L := by
  have hsource := powProduct_ne_zero hprime es
  have hcap := powProduct_ne_zero hprime (es.map (fun e => min e n))
  apply Nat.eq_of_factorization_eq
    (fun h => hsource (Nat.gcd_eq_zero_iff.mp h).1)
    (fun h => hcap (Nat.gcd_eq_zero_iff.mp h).1)
  intro q
  rw [Nat.factorization_gcd hsource hL, Nat.factorization_gcd hcap hL]
  simp only [Finsupp.inf_apply]
  rw [factorization_powProduct_cap hprime hnodup es n q, Nat.min_assoc,
    Nat.min_eq_right (hbound q)]

/-- Exact cap identity used by the geometric source construction. There is
no length hypothesis: the identity even respects `zipWith` truncation. -/
theorem gcd_powProduct_cap {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup) (es : List ℕ) (n : ℕ) :
    Nat.gcd (powProduct ps es) (Arratia.Hall.cutoffLCM n) =
      Nat.gcd (powProduct ps (es.map (fun e => min e n))) (Arratia.Hall.cutoffLCM n) :=
  gcd_powProduct_cap_of_factorization_le hprime hnodup es n _
    (Arratia.Hall.cutoffLCM_ne_zero n) (factorization_cutoffLCM_le n)

theorem capSource_powProduct_cap {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup) (es : List ℕ) (n : ℕ) :
    Arratia.Hall.capSource n (powProduct ps es) =
      Arratia.Hall.capSource n (powProduct ps (es.map (fun e => min e n))) := by
  apply Subtype.ext
  exact gcd_powProduct_cap hprime hnodup es n

/-- Capping preserves the exact one-prime compatibility relation for every
positive target at the cutoff. -/
theorem compatible_powProduct_cap {ps : List ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup) (es : List ℕ)
    {n : ℕ} (i : Fin n) :
    Arratia.Hall.OnePrimeCompatible (Arratia.Hall.targetValue i) (powProduct ps es) ↔
      Arratia.Hall.OnePrimeCompatible (Arratia.Hall.targetValue i)
        (powProduct ps (es.map (fun e => min e n))) := by
  rw [← Arratia.Hall.compatible_gcd_iff (Arratia.Hall.targetValue_dvd_cutoffLCM i),
    gcd_powProduct_cap hprime hnodup es n,
    Arratia.Hall.compatible_gcd_iff (Arratia.Hall.targetValue_dvd_cutoffLCM i)]

end Arratia.Capping
