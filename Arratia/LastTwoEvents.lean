module

public import Arratia.ProbabilityCharging

@[expose] public section

/-!
# Neighborhoods for the last-two deletion condition

Take a set A of target integers. For each target with at least two prime
factors, deleting either of the last two produces a possible residual
word. The source neighborhood consists of all words extending at least
one of these residuals. A target with at most one prime factor admits
the empty residual, so its neighborhood is the entire tree.

This is closure under *word extension*. Arbitrary multiples need not
have the same initial prime factors. We use the first-entry argument
on words, and the count of semiprime edges on integers.
-/

namespace Arratia.LastTwo
open Arithmetic Prefix Orientation Geometric ProbabilityCharging
open scoped BigOperators ENNReal

/-- For a singleton prime word the corresponding deletion leaves the
empty word. The empty word itself needs no deletion. -/
def accepts (k : ℕ) (w : List ℕ) : Prop :=
  k.primeFactorsList.length ≤ 1 ∨
  ∃ (r : List ℕ) (p q : ℕ), k.primeFactorsList = r ++ [p,q] ∧
    (r ++ [p] <+: w ∨ r ++ [q] <+: w)

def allowed (k j : ℕ) : Prop := accepts k j.primeFactorsList

def words (A : Finset ℕ) : Set (List ℕ) := {w | ∃ k ∈ A, accepts k w}

def neighborhood (A : Finset ℕ) : Set ℕ := {j | ∃ k ∈ A, allowed k j}

theorem upward (A : Finset ℕ) : Upward (words A) := by
  rintro a b hab ⟨k,hk,h⟩
  refine ⟨k,hk,?_⟩
  rcases h with h|⟨r,p,q,hw,h⟩
  · exact .inl h
  exact .inr ⟨r,p,q,hw,h.imp (fun h => h.trans hab) (fun h => h.trans hab)⟩

theorem word_eq {m : ℕ} {a : List ℕ} (h : a.Sublist m.primeFactorsList) :
    a.prod.primeFactorsList = a := by
  have hp : ∀ p ∈ a, p.Prime :=
    fun p hmem => Nat.prime_of_mem_primeFactorsList (h.subset hmem)
  exact ((Nat.primeFactorsList_unique rfl hp).eq_of_pairwise'
    ((Nat.primeFactorsList_sorted m).pairwise.sublist h) (Nat.primeFactorsList_sorted a.prod).pairwise).symm

theorem endpoints {A : Finset ℕ} {m : ℕ} (hm : m ∈ A)
    {r : List ℕ} {p q : ℕ} (hw : m.primeFactorsList = r ++ [p,q]) :
    (r++[p]).prod ∈ neighborhood A ∧ (r++[q]).prod ∈ neighborhood A := by
  have hl : (r ++ [p]).Sublist m.primeFactorsList := by
    rw [hw]
    exact (List.sublist_append_left [p] [q]).append_left r
  have hr : (r ++ [q]).Sublist m.primeFactorsList := by
    rw [hw]
    exact (List.sublist_cons_self p [q]).append_left r
  constructor
  · refine ⟨m,hm,Or.inr ⟨r,p,q,hw,Or.inl ?_⟩⟩
    rw [word_eq hl]
  · refine ⟨m,hm,Or.inr ⟨r,p,q,hw,Or.inr ?_⟩⟩
    rw [word_eq hr]

theorem decomposition {w : List ℕ} (h : 1 < w.length) :
    ∃ r p q, w = r ++ [p,q] := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w q _ =>
    induction w using List.reverseRecOn with
    | nil => simp at h
    | append_singleton r p _ => exact ⟨r,p,q,by simp⟩

theorem proper {A : Finset ℕ} (hroot : 1 ∉ neighborhood A) {m : ℕ} (hm : m ∈ A) :
    ∃ (a : List ℕ) (p : ℕ), a ++ [p] <+: m.primeFactorsList ∧ a.prod ∈ neighborhood A := by
  have hlen : 1 < m.primeFactorsList.length := lt_of_not_ge
    (fun hl => hroot ⟨m,hm,Or.inl hl⟩)
  obtain ⟨r,p,q,hw⟩ := decomposition hlen
  refine ⟨r++[p],q,?_,(endpoints hm hw).1⟩
  simp [hw]

theorem root_all {A : Finset ℕ} (hroot : 1 ∈ neighborhood A) (m : ℕ) :
    m ∈ neighborhood A := by
  have h : (1 : ℕ).primeFactorsList ∈ words A := hroot
  exact upward A (show (1 : ℕ).primeFactorsList <+: m.primeFactorsList by simp) h

/-- A selected integer entry can be viewed as a genuine word entry
whenever its cylinder is visited. -/
theorem first_word {A : Finset ℕ} {r p m : ℕ}
    (h : FirstEntry (productSet (neighborhood A)) r.primeFactorsList p)
    (hpref : r.primeFactorsList ++ [p] <+: m.primeFactorsList) :
    FirstEntry (words A) r.primeFactorsList p := by
  have hpre := (List.prefix_append r.primeFactorsList [p]).trans hpref
  change (r.primeFactorsList.prod.primeFactorsList ∉ words A) ∧
    ((r.primeFactorsList ++ [p]).prod.primeFactorsList ∈ words A) at h
  rwa [primeFactorsList_prod_of_prefix hpre, primeFactorsList_prod_of_prefix hpref] at h

theorem disjoint (A : Finset ℕ) (n : ℕ) :
    Set.PairwiseDisjoint (↑(firstEntryIndices (neighborhood A) n) : Set (Σ _ : ℕ, ℕ))
      firstEntryCylinder := by
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro m ham hbm
  obtain ⟨har,hap⟩ := mem_firstEntryIndices.mp ha
  obtain ⟨hbr,hbp⟩ := mem_firstEntryIndices.mp hb
  have haf := (mem_firstEntryPrimes (neighborhood A) _ n _).mp hap
  have hbf := (mem_firstEntryPrimes (neighborhood A) _ n _).mp hbp
  have he := firstEntry_unique (upward A) (first_word haf.2.2.2 ham)
    (first_word hbf.2.2.2 hbm) ham hbm
  obtain ⟨h₁,h₂⟩ := List.append_inj' he (by simp)
  have hr : a.1 = b.1 := primeFactorsList_injective_positive
    (Nat.ne_of_gt (Finset.mem_Icc.mp har).1) (Nat.ne_of_gt (Finset.mem_Icc.mp hbr).1) h₁
  have hp : a.2 = b.2 := by simpa using h₂
  exact hab (Sigma.ext hr (heq_of_eq hp))

theorem retained {A : Finset ℕ} {n : ℕ} {a : Σ _ : ℕ, ℕ}
    (ha : a ∈ firstEntryIndices (neighborhood A) n) :
    firstEntryCylinder a ⊆ finiteSource n ⁻¹' neighborhood A := by
  intro m hm
  have ht := (mem_firstEntryPrimes (neighborhood A) _ n _).mp
    (mem_firstEntryIndices.mp ha).2
  have he := first_word ht.2.2.2 hm
  have hle : (a.1.primeFactorsList ++ [a.2]).prod ≤ n := by
    simpa [Nat.mul_comm] using Nat.mul_div_le n a.1.primeFactorsList.prod |>.trans'
      (Nat.mul_le_mul_left _ ht.2.1)
  change (finiteSource n m).primeFactorsList ∈ words A
  rw [finiteSource_primeWord]
  exact upward A (prefix_boundedPrefix_of_prod_le hm hle) he.2

theorem mass (A : Finset ℕ) (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, ∑ p ∈ firstEntryPrimes (neighborhood A) r.primeFactorsList n,
      alpha p / ((r : ℝ) * p)) ≤
      (((sourceLaw n).map (finiteSource n)).toOuterMeasure (neighborhood A)).toReal := by
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (b := ∑ a ∈ firstEntryIndices (neighborhood A) n,
    ((sourceLaw n).toOuterMeasure (firstEntryCylinder a)).toReal) (le_of_eq ?_) ?_
  · rw [firstEntryIndices, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun p hp => ?_
    exact (firstEntryCylinder_probability (a := ⟨r,p⟩)
      (mem_firstEntryIndices.mpr ⟨hr,hp⟩)).symm
  · exact Cylinder.finite_disjoint_event_sum_toReal_le (sourceLaw n)
      (firstEntryIndices (neighborhood A) n) firstEntryCylinder _ (disjoint A n)
      (fun _ ha => retained ha)

end Arratia.LastTwo
