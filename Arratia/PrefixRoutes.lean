module

public import Arratia.LastTwoWord

@[expose] public section

/-!
# Routes through the tree of prime-factor prefixes

Each step removes the largest remaining prime factor. A target can
select one of its two permitted residual words, including the empty
word when the target has fewer than two prime factors.
-/
namespace Arratia.Sparse
open Prefix

def parent (j : ℕ) : ℕ := j.primeFactorsList.dropLast.prod

def residual (k : ℕ) (b : Bool) : ℕ :=
  match k.primeFactorsList.reverse with
  | q :: p :: t => (t.reverse ++ [if b then p else q]).prod
  | _ => 1

def step (n j a : ℕ) : Prop := (1 < j ∧ j ≤ n) ∧ parent j = a

theorem parent_bounds {n j : ℕ} (h : 1 < j ∧ j ≤ n) :
    1 ≤ parent j ∧ parent j ≤ n := by
  have hj : 0 < j := by omega
  have hd : parent j ∣ j := by
    simpa [parent,Nat.prod_primeFactorsList hj.ne'] using
      prod_dvd_of_prefix j.primeFactorsList.dropLast_prefix
  exact ⟨Nat.pos_of_dvd_of_pos hd hj,(Nat.le_of_dvd hj hd).trans h.2⟩

theorem residual_short {k : ℕ} (hs : k.primeFactorsList.length ≤ 1) (b : Bool) :
    residual k b = 1 := by
  rcases Nat.eq_zero_or_pos k.primeFactorsList.length with h|h
  · simp [residual,List.length_eq_zero_iff.mp h]
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp (show k.primeFactorsList.length = 1 by omega)
  simp [residual,hp]

theorem residual_pair {k : ℕ} {r : List ℕ} {p q : ℕ}
    (hw : k.primeFactorsList = r ++ [p,q]) (b : Bool) :
    residual k b = (r ++ [if b then p else q]).prod := by
  simp [residual,hw]

theorem residual_bounds {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (b : Bool) :
    1 ≤ residual k b ∧ residual k b ≤ n := by
  by_cases hs : k.primeFactorsList.length ≤ 1
  · rw [residual_short hs]
    omega
  obtain ⟨r,p,q,hw⟩ := LastTwo.decomposition (lt_of_not_ge hs)
  have hd : residual k b ∣ k := by
    have h := lastTwoResidual_prod_dvd r p q (!b)
    rw [← hw,Nat.prod_primeFactorsList hk.ne'] at h
    rw [residual_pair hw]
    cases b <;> simpa [lastTwoResidual] using h
  exact ⟨Nat.pos_of_dvd_of_pos hd hk,(Nat.le_of_dvd hk hd).trans hkn⟩

/-- Removing the last prime repeatedly can only produce a prefix. -/
theorem prefix_of_path {n j a : ℕ} (h : Relation.ReflTransGen (step n) j a) :
    a.primeFactorsList <+: j.primeFactorsList := by
  induction h with
  | refl => exact List.prefix_rfl
  | @tail u v _ huv ih =>
    rw [← huv.2,parent,primeFactorsList_prod_of_prefix u.primeFactorsList.dropLast_prefix]
    exact u.primeFactorsList.dropLast_prefix.trans ih

/-- Follow parent edges in reverse order along the suffix outside a. -/
theorem path_of_prefix {n j : ℕ} {a : List ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (h : a <+: j.primeFactorsList) : Relation.ReflTransGen (step n) j a.prod := by
  obtain ⟨s,hs⟩ := h
  induction s using List.reverseRecOn generalizing j with
  | nil =>
    rw [List.append_nil] at hs
    rw [hs,Nat.prod_primeFactorsList hj.ne']
  | append_singleton s p ih =>
    rw [← List.append_assoc] at hs
    have h1 : 1 < j := by
      by_contra! hle
      have he : j = 1 := by omega
      simp [he] at hs
    have hb := parent_bounds ⟨h1,hjn⟩
    have hw : a ++ s = (parent j).primeFactorsList := by
      rw [parent,primeFactorsList_prod_of_prefix j.primeFactorsList.dropLast_prefix,
        ← hs,List.dropLast_concat]
    exact Relation.ReflTransGen.head (b := parent j) ⟨⟨h1,hjn⟩,rfl⟩ (ih hb.1 hb.2 hw)

theorem path_iff_prefix {n j a : ℕ} (hj : 0 < j) (hjn : j ≤ n) (ha : 0 < a) :
    Relation.ReflTransGen (step n) j a ↔ a.primeFactorsList <+: j.primeFactorsList := by
  refine ⟨prefix_of_path,fun h => ?_⟩
  simpa only [Nat.prod_primeFactorsList ha.ne'] using path_of_prefix hj hjn h

/-- The two terminal choices, including loops and the empty residual,
give exactly the pairs allowed by the last-two deletion condition. -/
theorem route_iff {n j k : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hk : 0 < k) :
    LastTwo.allowed k j ↔ ∃ b : Bool, Relation.ReflTransGen (step n) j (residual k b) := by
  constructor
  · rintro (hs|⟨r,p,q,hw,h|h⟩)
    · refine ⟨false,?_⟩
      rw [residual_short hs]
      exact path_of_prefix (a:=[]) hj hjn List.nil_prefix
    · refine ⟨true,?_⟩
      rw [residual_pair hw]
      exact path_of_prefix hj hjn h
    · refine ⟨false,?_⟩
      rw [residual_pair hw]
      exact path_of_prefix hj hjn h
  · rintro ⟨b,h⟩
    by_cases hs : k.primeFactorsList.length ≤ 1
    · exact .inl hs
    obtain ⟨r,p,q,hw⟩ := LastTwo.decomposition (lt_of_not_ge hs)
    have hp := (path_iff_prefix hj hjn (residual_bounds hk le_rfl b).1).mp h
    have hsub : (r ++ [if b then p else q]).Sublist k.primeFactorsList := by
      rw [hw]
      cases b
      · exact (List.sublist_cons_self p [q]).append_left r
      · exact (List.sublist_append_left [p] [q]).append_left r
    rw [residual_pair hw,LastTwo.word_eq hsub] at hp
    refine .inr ⟨r,p,q,hw,?_⟩
    cases b
    · exact .inr hp
    · exact .inl hp


end Arratia.Sparse
