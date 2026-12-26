module

public import Arratia.LastTwoEvents

@[expose] public section

/-!
# From a permitted prefix edge to an actual deletion

The factor removed from k is either its largest or its second largest
prime factor counted with multiplicity. Both choices give the same
residual when these two factors agree. The special cases are k = 1
and prime k.
-/
namespace Arratia.LastTwo
open Arithmetic Prefix

def removable (k P : ℕ) : Prop :=
  (k = 1 ∧ P = 1) ∨
    (P.Prime ∧ P ∣ k ∧
      (k = P ∨ ∃ (r : List ℕ) (p q : ℕ),
        k.primeFactorsList = r ++ [p,q] ∧ (P = p ∨ P = q)))

theorem removable_dvd {k P : ℕ} (h : removable k P) : P ∣ k := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,h,_⟩
  · exact dvd_refl _
  exact h

theorem single {k j : ℕ} (hk : 0 < k) (h : k.primeFactorsList.length ≤ 1) :
    ∃ P, removable k P ∧ (k/P).primeFactorsList <+: j.primeFactorsList := by
  have hprod := Nat.prod_primeFactorsList hk.ne'
  rcases Nat.eq_zero_or_pos k.primeFactorsList.length with hl | hl
  · rw [List.length_eq_zero_iff.mp hl, List.prod_nil] at hprod
    subst k
    exact ⟨1, .inl ⟨rfl,rfl⟩, by simp⟩
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp (show k.primeFactorsList.length = 1 by omega)
  have hprime := Nat.prime_of_mem_primeFactorsList
    (show p ∈ k.primeFactorsList by simp [hp])
  rw [hp, List.prod_singleton] at hprod
  subst k
  exact ⟨p,.inr ⟨hprime, dvd_refl _, Or.inl rfl⟩, by simp [Nat.div_self hprime.pos]⟩

theorem pair {k j : ℕ} (hk : 0 < k) {r : List ℕ} {p q : ℕ} {b : Bool}
    (hw : k.primeFactorsList = r ++ [p,q])
    (h : lastTwoResidual r p q b <+: j.primeFactorsList) :
    ∃ P, removable k P ∧ (k/P).primeFactorsList <+: j.primeFactorsList := by
  have hm : lastTwoDeleted p q b ∈ k.primeFactorsList := by
    rw [hw]
    cases b <;> simp [lastTwoDeleted]
  have hp := Nat.prime_of_mem_primeFactorsList hm
  have hd := Nat.dvd_of_mem_primeFactorsList hm
  have hquot : k / lastTwoDeleted p q b = (lastTwoResidual r p q b).prod := by
    have hprod : k = (lastTwoResidual r p q b).prod * lastTwoDeleted p q b := by
      rw [lastTwoResidual_prod_mul, ← hw, Nat.prod_primeFactorsList hk.ne']
    rw [hprod,Nat.mul_div_cancel _ hp.pos]
  refine ⟨lastTwoDeleted p q b,.inr ⟨hp,hd,.inr ⟨r,p,q,hw,?_⟩⟩,?_⟩
  · cases b <;> simp [lastTwoDeleted]
  · rwa [hquot,primeFactorsList_prod_of_prefix h]

theorem deletion {k j : ℕ} (hk : 0 < k) (h : allowed k j) :
    ∃ P, removable k P ∧ (k/P).primeFactorsList <+: j.primeFactorsList := by
  rcases h with h | ⟨r,p,q,hw,h|h⟩
  · exact single hk h
  · exact pair (b:=false) hk hw h
  · exact pair (b:=true) hk hw h

theorem prefix_and_divisibility {n m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n)
    (h : allowed k (finiteSource n m)) :
    ∃ P : ℕ, removable k P ∧ (P = 1 ∨ P ∈ primesUpTo n) ∧
      (k/P).primeFactorsList <+: (finiteSource n m).primeFactorsList ∧
      (k/P).primeFactorsList <+: m.primeFactorsList ∧
      k ∣ finiteSource n m * P ∧ k ∣ m * P := by
  obtain ⟨P,hP,hpre⟩ := deletion hk h
  have hd := removable_dvd hP
  have hb : P = 1 ∨ P ∈ primesUpTo n := by
    rcases hP with ⟨_,he⟩ | ⟨hp,_,_⟩
    · exact .inl he
    exact .inr (mem_primesUpTo.mpr ⟨(Nat.le_of_dvd hk hd).trans hkn,hp⟩)
  have h0 : k/P ≠ 0 := by
    intro hz
    have := Nat.div_mul_cancel hd
    rw [hz, zero_mul] at this
    exact hk.ne' this.symm
  have hprefix := hpre.trans (finiteSource_prefix n m)
  have hu : k ∣ finiteSource n m * P := by
    have hd' := dvd_of_primeFactorsList_prefix h0 (finiteSource_pos n m).ne' hpre
    simpa only [Nat.div_mul_cancel hd] using Nat.mul_dvd_mul_right hd' P
  exact ⟨P,hP,hb,hpre,hprefix,hu,hu.trans (Nat.mul_dvd_mul_right (finiteSource_dvd n hm.ne') P)⟩

end Arratia.LastTwo
