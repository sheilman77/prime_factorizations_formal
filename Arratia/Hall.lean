module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Common
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Divisibility Hall reductions for the one-prime coupling

The structural reductions in §1 of the revised manuscript are independent of
prime estimates and of probability theory.  We work on `ℕ`, so all statements
also deal explicitly with zero.  Positive target cutoffs can subsequently be
expressed using `Finset.Icc 1 n`.
-/

namespace Arratia.Hall

/-- Closure under passing to an arbitrary natural-number divisor. -/
def DivDownset (D : Set ℕ) : Prop :=
  ∀ ⦃d m : ℕ⦄, d ∣ m → m ∈ D → d ∈ D

/-- Closure under passing to an arbitrary natural-number multiple. -/
def DivUpset (U : Set ℕ) : Prop :=
  ∀ ⦃d m : ℕ⦄, d ∣ m → d ∈ U → m ∈ U

/-- Add at most one prime factor to a member of a set. -/
def enlargement (D : Set ℕ) : Set ℕ :=
  {m | m ∈ D ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ D ∧ m = p * d}

/-- The explicit membership condition handles `m = 1` nonvacuously. -/
def core (U : Set ℕ) : Set ℕ :=
  {m | m ∈ U ∧ ∀ p : ℕ, p.Prime → p ∣ m → m / p ∈ U}

/-- The target divides the source after the deletion of at most one prime. -/
def OnePrimeCompatible (target source : ℕ) : Prop :=
  target ∣ source ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ target ∧ target / p ∣ source

/-- The full set of targets adjacent to a set of source integers. -/
def neighborhood (A : Set ℕ) : Set ℕ :=
  {m | ∃ s ∈ A, OnePrimeCompatible m s}

/-- The divisibility closure used to reduce arbitrary Hall sets to downsets. -/
def divisorClosure (A : Set ℕ) : Set ℕ :=
  {d | ∃ s ∈ A, d ∣ s}

/-- Pull a finite divisor downset back along the cap map. -/
def capPullback (L : ℕ) (D : Set ℕ) : Set ℕ :=
  {m | Nat.gcd m L ∈ D}

@[simp] theorem mem_core {U : Set ℕ} {m : ℕ} :
    m ∈ core U ↔ m ∈ U ∧ ∀ p : ℕ, p.Prime → p ∣ m → m / p ∈ U := Iff.rfl

@[simp] theorem mem_enlargement_iff {D : Set ℕ} {m : ℕ} :
    m ∈ enlargement D ↔
      m ∈ D ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ m / p ∈ D := by
  constructor
  · rintro (hm | ⟨p, d, hp, hd, rfl⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨p, hp, dvd_mul_right p d, by simpa [Nat.mul_div_cancel_left d hp.pos] using hd⟩
  · rintro (hm | ⟨p, hp, hpm, hq⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨p, m / p, hp, hq, (Nat.mul_div_cancel' hpm).symm⟩

theorem downset_compl_iff {D : Set ℕ} : DivDownset D ↔ DivUpset Dᶜ := by
  classical
  constructor
  · intro h d m hdm hd hm
    exact hd (h hdm hm)
  · intro h d m hdm hm
    by_contra hd
    exact h hdm hd hm

theorem upset_compl_iff {U : Set ℕ} : DivUpset U ↔ DivDownset Uᶜ := by
  classical
  simpa using (downset_compl_iff (D := Uᶜ)).symm

/-- Complementing enlargement gives exactly the deletion core.  No closure
hypothesis is needed for this set identity. -/
theorem complement_enlargement (D : Set ℕ) :
    (enlargement D)ᶜ = core Dᶜ := by
  classical
  ext m
  simp only [Set.mem_compl_iff, mem_enlargement_iff, mem_core]
  push Not
  tauto

/-- The corresponding identity after restricting to any target set. -/
theorem target_sdiff_enlargement (T D : Set ℕ) :
    T \ enlargement D = T ∩ core Dᶜ := by
  rw [Set.sdiff_eq, complement_enlargement]

theorem subset_enlargement (D : Set ℕ) : D ⊆ enlargement D :=
  fun _ hm => Or.inl hm

theorem core_subset (U : Set ℕ) : core U ⊆ U := fun _ hm => hm.1

@[simp] theorem one_mem_core {U : Set ℕ} : 1 ∈ core U ↔ 1 ∈ U := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro p hp hpd
    exact False.elim (hp.not_dvd_one hpd)

theorem one_not_mem_proper_upset {U : Set ℕ} (hU : DivUpset U)
    (hproper : U ≠ Set.univ) : 1 ∉ U := by
  intro h1
  apply hproper
  exact Set.eq_univ_of_forall (fun m => hU (one_dvd m) h1)

theorem compatible_refl (m : ℕ) : OnePrimeCompatible m m :=
  Or.inl (dvd_refl m)

theorem compatible_mono_source {m s t : ℕ} (hst : s ∣ t)
    (h : OnePrimeCompatible m s) : OnePrimeCompatible m t := by
  rcases h with h | ⟨p, hp, hpm, hq⟩
  · exact Or.inl (dvd_trans h hst)
  · exact Or.inr ⟨p, hp, hpm, dvd_trans hq hst⟩

theorem compatible_mem_enlargement {D : Set ℕ} (hD : DivDownset D)
    {m s : ℕ} (hs : s ∈ D) (h : OnePrimeCompatible m s) :
    m ∈ enlargement D := by
  rw [mem_enlargement_iff]
  rcases h with h | ⟨p, hp, hpm, hq⟩
  · exact Or.inl (hD h hs)
  · exact Or.inr ⟨p, hp, hpm, hD hq hs⟩

/-- Dividing the target by one of its prime factors is equivalent to
multiplying the source by that prime.  This is the divisibility formulation
of the one-prime conclusion in the manuscript. -/
theorem compatible_iff_prime_multiplier {m s : ℕ} :
    OnePrimeCompatible m s ↔ ∃ P : ℕ, (P = 1 ∨ P.Prime) ∧ m ∣ s * P := by
  constructor
  · rintro (hms | ⟨p, hp, hpm, hq⟩)
    · exact ⟨1, Or.inl rfl, by simpa using hms⟩
    · refine ⟨p, Or.inr hp, ?_⟩
      have h := Nat.mul_dvd_mul_right hq p
      simpa [Nat.div_mul_cancel hpm] using h
  · rintro ⟨P, (rfl | hp), hms⟩
    · exact Or.inl (by simpa using hms)
    · by_cases hpm : P ∣ m
      · right
        refine ⟨P, hp, hpm, ?_⟩
        apply (Nat.mul_dvd_mul_iff_right hp.pos).mp
        simpa [Nat.div_mul_cancel hpm] using hms
      · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpm).symm.dvd_of_dvd_mul_right hms)

theorem compatible_mono_target {d m s : ℕ} (hdm : d ∣ m)
    (h : OnePrimeCompatible m s) : OnePrimeCompatible d s := by
  obtain ⟨P, hP, hms⟩ := compatible_iff_prime_multiplier.mp h
  exact compatible_iff_prime_multiplier.mpr ⟨P, hP, dvd_trans hdm hms⟩

/-- The neighborhood of a downset is its one-prime enlargement. -/
theorem neighborhood_eq_enlargement {D : Set ℕ} (hD : DivDownset D) :
    neighborhood D = enlargement D := by
  ext m
  constructor
  · rintro ⟨s, hs, hms⟩
    exact compatible_mem_enlargement hD hs hms
  · intro hm
    rcases mem_enlargement_iff.mp hm with hm | ⟨p, hp, hpm, hq⟩
    · exact ⟨m, hm, compatible_refl m⟩
    · exact ⟨m / p, hq, Or.inr ⟨p, hp, hpm, dvd_refl _⟩⟩

theorem enlargement_downset {D : Set ℕ} (hD : DivDownset D) :
    DivDownset (enlargement D) := by
  intro d m hdm hm
  rw [← neighborhood_eq_enlargement hD] at hm ⊢
  obtain ⟨s, hs, hms⟩ := hm
  exact ⟨s, hs, compatible_mono_target hdm hms⟩

theorem core_upset {U : Set ℕ} (hU : DivUpset U) : DivUpset (core U) := by
  have h := downset_compl_iff.mp (enlargement_downset (upset_compl_iff.mp hU))
  simpa [complement_enlargement] using h

theorem subset_divisorClosure (A : Set ℕ) : A ⊆ divisorClosure A :=
  fun m hm => ⟨m, hm, dvd_refl m⟩

theorem divisorClosure_downset (A : Set ℕ) : DivDownset (divisorClosure A) := by
  rintro d m hdm ⟨s, hs, hms⟩
  exact ⟨s, hs, dvd_trans hdm hms⟩

theorem divisorClosure_minimal {A D : Set ℕ} (hD : DivDownset D)
    (hAD : A ⊆ D) : divisorClosure A ⊆ D := by
  rintro d ⟨s, hs, hds⟩
  exact hD hds (hAD hs)

/-- Passing to the divisor closure increases source mass without changing
any compatible target.  This is the combinatorial Hall reduction. -/
theorem neighborhood_divisorClosure (A : Set ℕ) :
    neighborhood (divisorClosure A) = neighborhood A := by
  ext m
  constructor
  · rintro ⟨d, ⟨s, hs, hds⟩, hmd⟩
    exact ⟨s, hs, compatible_mono_source hds hmd⟩
  · rintro ⟨s, hs, hms⟩
    exact ⟨s, subset_divisorClosure A hs, hms⟩

/-- Every divisor of a target also divides a common target multiple. -/
theorem prime_deletion_dvd_cap {m L p : ℕ} (hmL : m ∣ L) (hpm : p ∣ m) :
    m / p ∣ L := dvd_trans (Nat.div_dvd_of_dvd hpm) hmL

/-- Capping at `gcd source L` preserves the relation exactly for every target
which divides `L`.  This avoids a factorization or exponent assumption. -/
theorem compatible_gcd_iff {m s L : ℕ} (hmL : m ∣ L) :
    OnePrimeCompatible m (Nat.gcd s L) ↔ OnePrimeCompatible m s := by
  constructor
  · exact compatible_mono_source (Nat.gcd_dvd_left s L)
  · rintro (hms | ⟨p, hp, hpm, hq⟩)
    · exact Or.inl (Nat.dvd_gcd hms hmL)
    · exact Or.inr ⟨p, hp, hpm,
        Nat.dvd_gcd hq (prime_deletion_dvd_cap hmL hpm)⟩

theorem capPullback_downset {D : Set ℕ} (hD : DivDownset D) (L : ℕ) :
    DivDownset (capPullback L D) := by
  intro d m hdm hm
  exact hD (Nat.dvd_gcd
    (dvd_trans (Nat.gcd_dvd_left d L) hdm) (Nat.gcd_dvd_right d L)) hm

theorem capPullback_upset {U : Set ℕ} (hU : DivUpset U) (L : ℕ) :
    DivUpset (capPullback L U) := by
  intro d m hdm hd
  exact hU (Nat.dvd_gcd
    (dvd_trans (Nat.gcd_dvd_left d L) hdm) (Nat.gcd_dvd_right d L)) hd

@[simp] theorem mem_capPullback_of_dvd {m L : ℕ} (hmL : m ∣ L) (D : Set ℕ) :
    m ∈ capPullback L D ↔ m ∈ D := by
  simp [capPullback, Nat.gcd_eq_left hmL]

/-- Gcd pullback also preserves the deletion core on every represented
target. This transfers the original full-source core inequalities to the
finite capped source without changing the target count. -/
theorem core_capPullback_iff {m L : ℕ} (hmL : m ∣ L) (U : Set ℕ) :
    m ∈ core (capPullback L U) ↔ m ∈ core U := by
  simp only [mem_core, mem_capPullback_of_dvd hmL]
  constructor
  · rintro ⟨hm, hquot⟩
    refine ⟨hm, ?_⟩
    intro p hp hpm
    exact (mem_capPullback_of_dvd (prime_deletion_dvd_cap hmL hpm) U).mp
      (hquot p hp hpm)
  · rintro ⟨hm, hquot⟩
    refine ⟨hm, ?_⟩
    intro p hp hpm
    exact (mem_capPullback_of_dvd (prime_deletion_dvd_cap hmL hpm) U).mpr
      (hquot p hp hpm)

/-- Pullback followed by enlargement agrees with enlargement at all targets
whose divisors are represented by the cap. -/
theorem enlargement_capPullback_iff {m L : ℕ} (hmL : m ∣ L) (D : Set ℕ) :
    m ∈ enlargement (capPullback L D) ↔ m ∈ enlargement D := by
  simp only [mem_enlargement_iff, mem_capPullback_of_dvd hmL]
  constructor
  · rintro (h | ⟨p, hp, hpm, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, hpm,
        (mem_capPullback_of_dvd (prime_deletion_dvd_cap hmL hpm) D).mp hq⟩
  · rintro (h | ⟨p, hp, hpm, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, hpm,
        (mem_capPullback_of_dvd (prime_deletion_dvd_cap hmL hpm) D).mpr hq⟩

/-- Exact target-neighborhood equality used when applying the downset
inequality to an arbitrary set of capped source states. -/
theorem pullback_divisorClosure_target_iff {m L : ℕ} (hmL : m ∣ L) (A : Set ℕ) :
    m ∈ enlargement (capPullback L (divisorClosure A)) ↔
      m ∈ neighborhood A := by
  rw [enlargement_capPullback_iff hmL,
    ← neighborhood_eq_enlargement (divisorClosure_downset A),
    neighborhood_divisorClosure]

/-! ## Integer weighted Hall via finite clones -/

open scoped BigOperators

section Weighted

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A finite neighborhood for an arbitrary bipartite compatibility relation. -/
def finiteNeighborhood (r : α → β → Prop) [DecidableRel r]
    (A : Finset α) : Finset β :=
  Finset.univ.filter (fun b => ∃ a ∈ A, r a b)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] theorem mem_finiteNeighborhood {r : α → β → Prop} [DecidableRel r]
    {A : Finset α} {b : β} :
    b ∈ finiteNeighborhood r A ↔ ∃ a ∈ A, r a b := by
  simp [finiteNeighborhood]

/-- Replace a vertex of integer mass `w a` by that many distinguishable clones. -/
def Clones (w : α → ℕ) := Σ a : α, Fin (w a)

instance {w : α → ℕ} : Fintype (Clones w) := inferInstanceAs (Fintype (Σ a, Fin (w a)))
instance {w : α → ℕ} : DecidableEq (Clones w) := inferInstanceAs (DecidableEq (Σ a, Fin (w a)))

omit [DecidableEq α] in
@[simp] theorem card_clones (w : α → ℕ) : Fintype.card (Clones w) = ∑ a, w a := by
  change Fintype.card (Σ a : α, Fin (w a)) = _
  simp

/-- All clones of a specified set of original vertices. -/
def clonesOver (w : α → ℕ) (A : Finset α) : Finset (Clones w) :=
  A.sigma (fun _ => Finset.univ : ∀ a, Finset (Fin (w a)))

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_clonesOver {w : α → ℕ} {A : Finset α} {x : Clones w} :
    x ∈ clonesOver w A ↔ x.1 ∈ A := by
  exact Finset.mem_sigma.trans ⟨And.left, fun h => ⟨h, Finset.mem_univ _⟩⟩

omit [Fintype α] [DecidableEq α] in
@[simp] theorem card_clonesOver (w : α → ℕ) (A : Finset α) :
    (clonesOver w A).card = ∑ a ∈ A, w a := by
  simp [clonesOver, Clones]

omit [Fintype α] in
/-- The ordinary Hall condition on clones follows from the integer weighted
Hall condition on the original vertex sets. -/
theorem clone_hall_condition
    (w : α → ℕ) (v : β → ℕ) (r : α → β → Prop) [DecidableRel r]
    (hHall : ∀ A : Finset α, (∑ a ∈ A, w a) ≤
      ∑ b ∈ finiteNeighborhood r A, v b)
    (S : Finset (Clones w)) :
    S.card ≤ (S.biUnion (fun x => clonesOver v (finiteNeighborhood r {x.1}))).card := by
  let A := S.image (fun x => x.1)
  have hS : S ⊆ clonesOver w A := by
    intro x hx
    exact mem_clonesOver.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hN : S.biUnion (fun x => clonesOver v (finiteNeighborhood r {x.1})) =
      clonesOver v (finiteNeighborhood r A) := by
    ext y
    simp only [Finset.mem_biUnion, mem_clonesOver, mem_finiteNeighborhood,
      Finset.mem_singleton, exists_eq_left, A, Finset.mem_image]
    aesop
  calc
    S.card ≤ (clonesOver w A).card := Finset.card_le_card hS
    _ = ∑ a ∈ A, w a := card_clonesOver w A
    _ ≤ ∑ b ∈ finiteNeighborhood r A, v b := hHall A
    _ = (clonesOver v (finiteNeighborhood r A)).card := (card_clonesOver _ _).symm
    _ = _ := by rw [hN]

/-- Equal total integer masses and the weighted Hall inequalities produce an
actual compatible bijection of clones.  Uniformly choosing a left clone then
applying this bijection is a coupling with the prescribed integer marginals. -/
theorem integer_weightedHall_equiv
    (w : α → ℕ) (v : β → ℕ) (r : α → β → Prop) [DecidableRel r]
    (htotal : (∑ a, w a) = ∑ b, v b)
    (hHall : ∀ A : Finset α, (∑ a ∈ A, w a) ≤
      ∑ b ∈ finiteNeighborhood r A, v b) :
    ∃ e : Clones w ≃ Clones v, ∀ x, r x.1 (e x).1 := by
  obtain ⟨f, hf, hr⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun x : Clones w => clonesOver v (finiteNeighborhood r {x.1}))).mp
      (clone_hall_condition w v r hHall)
  have hcard : Fintype.card (Clones w) = Fintype.card (Clones v) := by
    simpa using htotal
  let e : Clones w ≃ Clones v :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  refine ⟨e, ?_⟩
  intro x
  have hx := mem_clonesOver.mp (hr x)
  change r x.1 (f x).1
  simpa using hx

/-- Integer mass sent along an edge by a bijection of clones. -/
def transportOfEquiv {w : α → ℕ} {v : β → ℕ}
    (e : Clones w ≃ Clones v) (a : α) (b : β) : ℕ :=
  ((clonesOver w {a}).filter (fun x => (e x).1 = b)).card

omit [Fintype α] [DecidableEq α] in
theorem transportOfEquiv_row {w : α → ℕ} {v : β → ℕ}
    (e : Clones w ≃ Clones v) (a : α) :
    (∑ b, transportOfEquiv e a b) = w a := by
  unfold transportOfEquiv
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

omit [Fintype β] in
theorem transportOfEquiv_column {w : α → ℕ} {v : β → ℕ}
    (e : Clones w ≃ Clones v) (b : β) :
    (∑ a, transportOfEquiv e a b) = v b := by
  let F : Finset (Clones w) := Finset.univ.filter (fun x => (e x).1 = b)
  have hpart (a : α) :
      (clonesOver w {a}).filter (fun x => (e x).1 = b) =
        F.filter (fun x => x.1 = a) := by
    ext x
    simp [F, and_comm]
  have hcard : F.card = (clonesOver v {b}).card := by
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      simpa [F] using hx
    · intro x hx y hy hxy
      exact e.injective hxy
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [F] using hy
  calc
    (∑ a, transportOfEquiv e a b) = ∑ a, (F.filter (fun x => x.1 = a)).card := by
      simp only [transportOfEquiv, hpart]
    _ = F.card := by rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
    _ = (clonesOver v {b}).card := hcard
    _ = v b := by simp

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem transportOfEquiv_support {w : α → ℕ} {v : β → ℕ}
    (e : Clones w ≃ Clones v) (r : α → β → Prop)
    (hr : ∀ x, r x.1 (e x).1) (a : α) (b : β) (hab : ¬ r a b) :
    transportOfEquiv e a b = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro x hx hxb
  have hxa : x.1 = a := by simpa using mem_clonesOver.mp hx
  exact hab (by simpa [hxa, hxb] using hr x)

/-- A finite integer transport theorem, including both exact marginals and
zero mass on every forbidden edge.  This is the integer-flow conclusion
needed by the rational coupling construction in §1. -/
theorem integer_weightedHall
    (w : α → ℕ) (v : β → ℕ) (r : α → β → Prop) [DecidableRel r]
    (htotal : (∑ a, w a) = ∑ b, v b)
    (hHall : ∀ A : Finset α, (∑ a ∈ A, w a) ≤
      ∑ b ∈ finiteNeighborhood r A, v b) :
    ∃ flow : α → β → ℕ,
      (∀ a, (∑ b, flow a b) = w a) ∧
      (∀ b, (∑ a, flow a b) = v b) ∧
      (∀ a b, ¬ r a b → flow a b = 0) := by
  obtain ⟨e, he⟩ := integer_weightedHall_equiv w v r htotal hHall
  exact ⟨transportOfEquiv e, transportOfEquiv_row e,
    transportOfEquiv_column e, transportOfEquiv_support e r he⟩

omit [DecidableEq α] [DecidableEq β] in
/-- Every transport supported on a relation satisfies its weighted Hall
inequalities. -/
theorem integer_weightedHall_necessary
    (w : α → ℕ) (v : β → ℕ) (r : α → β → Prop) [DecidableRel r]
    (flow : α → β → ℕ)
    (hrow : ∀ a, (∑ b, flow a b) = w a)
    (hcol : ∀ b, (∑ a, flow a b) = v b)
    (hsupport : ∀ a b, ¬ r a b → flow a b = 0)
    (A : Finset α) : (∑ a ∈ A, w a) ≤ ∑ b ∈ finiteNeighborhood r A, v b := by
  have hzero : ∀ b ∉ finiteNeighborhood r A, (∑ a ∈ A, flow a b) = 0 := by
    intro b hb
    apply Finset.sum_eq_zero
    intro a ha
    apply hsupport
    intro hab
    exact hb (mem_finiteNeighborhood.mpr ⟨a, ha, hab⟩)
  calc
    (∑ a ∈ A, w a) = ∑ a ∈ A, ∑ b, flow a b := by simp only [hrow]
    _ = ∑ b, ∑ a ∈ A, flow a b := Finset.sum_comm
    _ = ∑ b ∈ finiteNeighborhood r A, ∑ a ∈ A, flow a b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b hb hnb
      exact hzero b hnb
    _ ≤ ∑ b ∈ finiteNeighborhood r A, ∑ a, flow a b := by
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    _ = ∑ b ∈ finiteNeighborhood r A, v b := by simp only [hcol]

/-- The finite weighted Hall theorem in both directions. -/
theorem integer_weightedHall_iff
    (w : α → ℕ) (v : β → ℕ) (r : α → β → Prop) [DecidableRel r]
    (htotal : (∑ a, w a) = ∑ b, v b) :
    (∀ A : Finset α, (∑ a ∈ A, w a) ≤ ∑ b ∈ finiteNeighborhood r A, v b) ↔
    ∃ flow : α → β → ℕ,
      (∀ a, (∑ b, flow a b) = w a) ∧
      (∀ b, (∑ a, flow a b) = v b) ∧
      (∀ a b, ¬ r a b → flow a b = 0) := by
  constructor
  · exact integer_weightedHall w v r htotal
  · rintro ⟨flow, hrow, hcol, hs⟩
    exact integer_weightedHall_necessary w v r flow hrow hcol hs

/-- Mass of the inverse image of a set under a finite integer-valued random
variable, measured with arbitrary nonnegative integer atom weights. -/
noncomputable def weightedMass (w : α → ℕ) (f : α → ℕ) (D : Set ℕ) : ℕ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => f a ∈ D), w a

omit [DecidableEq α] [DecidableEq β] in
/-- The downset inequalities imply all finite weighted Hall inequalities.
The proof applies the downset inequality to the genuine divisor closure
of the given source set and uses equality of its target neighborhood. -/
theorem finiteHall_of_downsets
    (w : α → ℕ) (v : β → ℕ) (source : α → ℕ) (target : β → ℕ)
    (hD : ∀ D : Set ℕ, DivDownset D →
      weightedMass w source D ≤ weightedMass v target (enlargement D))
    (A : Finset α) :
    (∑ a ∈ A, w a) ≤
      ∑ b ∈ @finiteNeighborhood α β _
        (fun a b => OnePrimeCompatible (target b) (source a))
        (fun _ _ => Classical.propDecidable _) A, v b := by
  classical
  let S : Set ℕ := source '' (A : Set α)
  let D : Set ℕ := divisorClosure S
  have hA : A ⊆ Finset.univ.filter (fun a => source a ∈ D) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact subset_divisorClosure S ⟨a, ha, rfl⟩
  have hN : Finset.univ.filter (fun b => target b ∈ enlargement D) =
      finiteNeighborhood (fun a b => OnePrimeCompatible (target b) (source a)) A := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_finiteNeighborhood]
    rw [← neighborhood_eq_enlargement (divisorClosure_downset S), neighborhood_divisorClosure]
    constructor
    · rintro ⟨s, ⟨a, ha, rfl⟩, hbs⟩
      exact ⟨a, ha, hbs⟩
    · rintro ⟨a, ha, hab⟩
      exact ⟨source a, ⟨a, ha, rfl⟩, hab⟩
  calc
    (∑ a ∈ A, w a) ≤ weightedMass w source D := Finset.sum_le_sum_of_subset hA
    _ ≤ weightedMass v target (enlargement D) := hD D (divisorClosure_downset S)
    _ = _ := by unfold weightedMass; rw [hN]

/-- Exact integer coupling criterion using only divisibility downsets. -/
theorem integer_coupling_of_downsets
    (w : α → ℕ) (v : β → ℕ) (source : α → ℕ) (target : β → ℕ)
    (htotal : (∑ a, w a) = ∑ b, v b)
    (hD : ∀ D : Set ℕ, DivDownset D →
      weightedMass w source D ≤ weightedMass v target (enlargement D)) :
    ∃ flow : α → β → ℕ,
      (∀ a, (∑ b, flow a b) = w a) ∧
      (∀ b, (∑ a, flow a b) = v b) ∧
      (∀ a b, ¬ OnePrimeCompatible (target b) (source a) → flow a b = 0) := by
  classical
  exact integer_weightedHall w v (fun a b => OnePrimeCompatible (target b) (source a))
    htotal (finiteHall_of_downsets w v source target hD)

omit [DecidableEq α] in
theorem weightedMass_add_compl (w : α → ℕ) (f : α → ℕ) (D : Set ℕ) :
    weightedMass w f D + weightedMass w f Dᶜ = ∑ a, w a := by
  classical
  simpa only [weightedMass, Set.mem_compl_iff] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => f a ∈ D) w)

omit [DecidableEq α] in
theorem weightedMass_mono (w : α → ℕ) (f : α → ℕ) {D E : Set ℕ} (hDE : D ⊆ E) :
    weightedMass w f D ≤ weightedMass w f E := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact hDE ha

omit [DecidableEq α] [DecidableEq β] in
/-- Complementation turns the integer downset inequalities into the exact
core inequalities, with no restriction on the generators of the upset. -/
theorem downset_criterion_iff_core_criterion
    (w : α → ℕ) (v : β → ℕ) (source : α → ℕ) (target : β → ℕ)
    (htotal : (∑ a, w a) = ∑ b, v b) :
    (∀ D : Set ℕ, DivDownset D →
      weightedMass w source D ≤ weightedMass v target (enlargement D)) ↔
    (∀ U : Set ℕ, DivUpset U →
      weightedMass v target (core U) ≤ weightedMass w source U) := by
  constructor
  · intro h U hU
    have hd := h Uᶜ (upset_compl_iff.mp hU)
    have hs := weightedMass_add_compl w source U
    have ht := weightedMass_add_compl v target (enlargement Uᶜ)
    rw [complement_enlargement, compl_compl] at ht
    omega
  · intro h D hD
    have hu := h Dᶜ (downset_compl_iff.mp hD)
    have hs := weightedMass_add_compl w source D
    have ht := weightedMass_add_compl v target (enlargement D)
    rw [complement_enlargement] at ht
    omega

omit [DecidableEq α] [DecidableEq β] in
/-- A supported integer coupling necessarily obeys every downset inequality. -/
theorem downsets_of_integer_coupling
    (w : α → ℕ) (v : β → ℕ) (source : α → ℕ) (target : β → ℕ)
    (flow : α → β → ℕ)
    (hrow : ∀ a, (∑ b, flow a b) = w a)
    (hcol : ∀ b, (∑ a, flow a b) = v b)
    (hsupport : ∀ a b, ¬ OnePrimeCompatible (target b) (source a) → flow a b = 0)
    (D : Set ℕ) (hD : DivDownset D) :
    weightedMass w source D ≤ weightedMass v target (enlargement D) := by
  classical
  let A := Finset.univ.filter (fun a => source a ∈ D)
  let r := fun a b => OnePrimeCompatible (target b) (source a)
  have hN : finiteNeighborhood r A ⊆
      Finset.univ.filter (fun b => target b ∈ enlargement D) := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := mem_finiteNeighborhood.mp hb
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact compatible_mem_enlargement hD ha hab
  exact (integer_weightedHall_necessary w v r flow hrow hcol hsupport A).trans
    (Finset.sum_le_sum_of_subset hN)

/-- An exact finite, integer-valued form of Proposition 1.2: coupling is
equivalent to all divisibility downset inequalities. -/
theorem integer_coupling_iff_downsets
    (w : α → ℕ) (v : β → ℕ) (source : α → ℕ) (target : β → ℕ)
    (htotal : (∑ a, w a) = ∑ b, v b) :
    (∃ flow : α → β → ℕ,
      (∀ a, (∑ b, flow a b) = w a) ∧
      (∀ b, (∑ a, flow a b) = v b) ∧
      (∀ a b, ¬ OnePrimeCompatible (target b) (source a) → flow a b = 0)) ↔
    (∀ D : Set ℕ, DivDownset D →
      weightedMass w source D ≤ weightedMass v target (enlargement D)) := by
  constructor
  · rintro ⟨flow, hrow, hcol, hs⟩
    exact downsets_of_integer_coupling w v source target flow hrow hcol hs
  · exact integer_coupling_of_downsets w v source target htotal

/-- The equivalent finite core formulation of the exact Hall criterion. -/
theorem integer_coupling_iff_cores
    (w : α → ℕ) (v : β → ℕ) (source : α → ℕ) (target : β → ℕ)
    (htotal : (∑ a, w a) = ∑ b, v b) :
    (∃ flow : α → β → ℕ,
      (∀ a, (∑ b, flow a b) = w a) ∧
      (∀ b, (∑ a, flow a b) = v b) ∧
      (∀ a b, ¬ OnePrimeCompatible (target b) (source a) → flow a b = 0)) ↔
    (∀ U : Set ℕ, DivUpset U →
      weightedMass v target (core U) ≤ weightedMass w source U) :=
  (integer_coupling_iff_downsets w v source target htotal).trans
    (downset_criterion_iff_core_criterion w v source target htotal)

end Weighted

/-! ## The actual finite divisor cap at an integer cutoff -/

/-- The precise common multiple used by the manuscript. -/
def cutoffLCM (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

theorem cutoffLCM_ne_zero (n : ℕ) : cutoffLCM n ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro m hm
  have := (Finset.mem_Icc.mp hm).1
  simp only [id_eq]
  omega

theorem dvd_cutoffLCM {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : m ∣ cutoffLCM n := by
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm, hmn⟩)

/-- The finite state space consists of every divisor of the cutoff LCM. -/
def CapState (n : ℕ) := {s : ℕ // s ∈ (cutoffLCM n).divisors}

instance (n : ℕ) : Fintype (CapState n) := inferInstanceAs (Fintype {s // s ∈ (cutoffLCM n).divisors})
instance (n : ℕ) : DecidableEq (CapState n) := inferInstanceAs (DecidableEq {s // s ∈ (cutoffLCM n).divisors})

theorem capState_dvd {n : ℕ} (s : CapState n) : s.1 ∣ cutoffLCM n :=
  (Nat.mem_divisors.mp s.2).1

/-- The natural-number cap is genuinely a member of the finite state space. -/
def capSource (n m : ℕ) : CapState n :=
  ⟨Nat.gcd m (cutoffLCM n), Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right _ _, cutoffLCM_ne_zero n⟩⟩

@[simp] theorem capSource_val (n m : ℕ) : (capSource n m).1 = Nat.gcd m (cutoffLCM n) := rfl

@[simp] theorem capSource_state {n : ℕ} (s : CapState n) : capSource n s.1 = s := by
  apply Subtype.ext
  exact Nat.gcd_eq_left (capState_dvd s)

/-- Target `i : Fin n` represents the integer `i+1`, so the target is exactly
uniform on `{1,…,n}` when every target state has the same weight. -/
def targetValue {n : ℕ} (i : Fin n) : ℕ := i.1 + 1

theorem targetValue_dvd_cutoffLCM {n : ℕ} (i : Fin n) : targetValue i ∣ cutoffLCM n :=
  dvd_cutoffLCM (by unfold targetValue; omega) (by unfold targetValue; omega)

theorem targetValue_injective (n : ℕ) : Function.Injective (@targetValue n) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_right_cancel h

/-- Exact preservation of the intended one-prime relation for every target
at cutoff `n`, with no assumptions on the size of the full source integer. -/
theorem compatible_capSource_iff {n : ℕ} (i : Fin n) (m : ℕ) :
    OnePrimeCompatible (targetValue i) (capSource n m).1 ↔
      OnePrimeCompatible (targetValue i) m :=
  compatible_gcd_iff (targetValue_dvd_cutoffLCM i)

/-- Number of positive target integers in a set. -/
noncomputable def targetCount (n : ℕ) (D : Set ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun m => m ∈ D)).card

open scoped Classical in
theorem card_targetValue_filter (n : ℕ) (D : Set ℕ) :
    (Finset.univ.filter (fun i : Fin n => targetValue i ∈ D)).card = targetCount n D := by
  classical
  apply Finset.card_bij (fun i _ => targetValue i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by unfold targetValue; omega, by unfold targetValue; omega⟩, hi⟩
  · intro i hi j hj hij
    exact targetValue_injective n hij
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    let i : Fin n := ⟨m - 1, by omega⟩
    have hi : targetValue i = m := by change m - 1 + 1 = m; omega
    exact ⟨i, by simp [hi, hm.2], hi⟩

theorem weightedMass_uniform_target (n c : ℕ) (D : Set ℕ) :
    weightedMass (fun _ : Fin n => c) targetValue D = c * targetCount n D := by
  classical
  unfold weightedMass
  rw [Finset.sum_const, nsmul_eq_mul, card_targetValue_filter, Nat.mul_comm]
  simp

/-- The core target count is unchanged when an upset is pulled back along
the exact source cap. -/
theorem targetCount_core_capPullback (n : ℕ) (U : Set ℕ) :
    targetCount n (core (capPullback (cutoffLCM n) U)) = targetCount n (core U) := by
  classical
  unfold targetCount
  congr 1
  apply Finset.filter_congr
  intro m hm
  obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hm
  exact core_capPullback_iff (dvd_cutoffLCM hmpos hmn) U

/-- The exact finite capped Hall criterion with a genuinely uniform target.
The only hypotheses are total mass and the core inequalities; the output
is an integer matrix, so normalization uses only rational probabilities. -/
theorem capped_integer_coupling_iff_cores
    (n c : ℕ) (w : CapState n → ℕ) (htotal : (∑ s, w s) = n * c) :
    (∃ flow : CapState n → Fin n → ℕ,
      (∀ s, (∑ i, flow s i) = w s) ∧
      (∀ i, (∑ s, flow s i) = c) ∧
      (∀ s i, ¬ OnePrimeCompatible (targetValue i) s.1 → flow s i = 0)) ↔
    (∀ U : Set ℕ, DivUpset U →
      c * targetCount n (core U) ≤ weightedMass w (fun s => s.1) U) := by
  have ht : (∑ s, w s) = ∑ _ : Fin n, c := by simpa using htotal
  simpa only [weightedMass_uniform_target] using
    (integer_coupling_iff_cores w (fun _ : Fin n => c) (fun s => s.1) targetValue ht)

end Arratia.Hall
