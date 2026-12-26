module

public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Arratia.Hall

@[expose] public section

/-!
# Prefix words in the Arratia reduction

This file treats words abstractly. It proves the first-entry partition and
the elementary last-two deletion facts, independently of the analytic
estimates in the manuscript. It also develops finite prefix-tree transport.

The arithmetic interpretation is by `List.prod` and Mathlib's canonical
nondecreasing prime-factor list. The file also proves the longest-prefix
source identities and integer/rational transport existence. The analytic
inequalities and the probability law of the independent geometric source
are not asserted here.
-/

namespace Arratia.Prefix

open scoped BigOperators

variable {α : Type*}

/-- A set of words closed under adding a suffix. -/
def Upward (U : Set (List α)) : Prop :=
  ∀ ⦃a b⦄, a <+: b → a ∈ U → b ∈ U

/-- Appending the displayed letter is the first entrance into an upward set. -/
def FirstEntry (U : Set (List α)) (r : List α) (p : α) : Prop :=
  r ∉ U ∧ r ++ [p] ∈ U

theorem firstEntry_predecessors_not_mem {U : Set (List α)}
    (hU : Upward U) {r : List α} {p : α} (h : FirstEntry U r p)
    {a : List α} (ha : a <+: r) : a ∉ U := by
  intro haU
  exact h.1 (hU ha haU)

/-- A first-entry word has no smaller prefix in the upward set. -/
theorem firstEntry_minimal {U : Set (List α)}
    (hU : Upward U) {r : List α} {p : α} (h : FirstEntry U r p)
    {a : List α} (ha : a <+: r ++ [p]) (haU : a ∈ U) :
    a = r ++ [p] := by
  by_cases hlen : a.length ≤ r.length
  · exact False.elim <| firstEntry_predecessors_not_mem hU h
      (List.prefix_of_prefix_length_le ha (List.prefix_append r [p]) hlen) haU
  · apply ha.eq_of_length
    have := ha.length_le
    simp only [List.length_append, List.length_singleton] at *
    omega

/-- Two first-entry cylinders that contain one common word have the same root. -/
theorem firstEntry_unique {U : Set (List α)} (hU : Upward U)
    {r s w : List α} {p q : α}
    (hr : FirstEntry U r p) (hs : FirstEntry U s q)
    (hrw : r ++ [p] <+: w) (hsw : s ++ [q] <+: w) :
    r ++ [p] = s ++ [q] := by
  rcases List.prefix_or_prefix_of_prefix hrw hsw with h | h
  · exact firstEntry_minimal hU hs h hr.2
  · exact (firstEntry_minimal hU hr h hs.2).symm

/-- Every word in a set not containing the root has a first-entry prefix. -/
theorem exists_firstEntry {U : Set (List α)} (hroot : [] ∉ U)
    {w : List α} (hw : w ∈ U) :
    ∃ r p, FirstEntry U r p ∧ r ++ [p] <+: w := by
  induction w using List.reverseRecOn with
  | nil => exact False.elim (hroot hw)
  | append_singleton w p ih =>
    by_cases h : w ∈ U
    · obtain ⟨r, q, hr, hrw⟩ := ih h
      exact ⟨r, q, hr, hrw.trans (List.prefix_append w [p])⟩
    · exact ⟨w, p, ⟨h, hw⟩, List.prefix_rfl⟩

/-- Along a single word, membership starts exactly at its first entry. -/
theorem firstEntry_prefix_iff_mem {U : Set (List α)} (hU : Upward U)
    {r a w : List α} {p : α} (hr : FirstEntry U r p)
    (hrw : r ++ [p] <+: w) (haw : a <+: w) :
    r ++ [p] <+: a ↔ a ∈ U := by
  constructor
  · intro h
    exact hU h hr.2
  · intro ha
    rcases List.prefix_or_prefix_of_prefix hrw haw with h | h
    · exact h
    · rw [firstEntry_minimal hU hr h ha]

/-- The core condition on words: deleting any single letter stays in the set. -/
def WordCore (U : Set (List α)) (w : List α) : Prop :=
  w ∈ U ∧ ∀ (r : List α) (p : α) (s : List α),
    w = r ++ p :: s → r ++ s ∈ U

/-- A core word has a nonempty suffix after its first entry. -/
theorem core_firstEntry_has_remainder {U : Set (List α)}
    {r w : List α} {p : α} (hw : WordCore U w)
    (hr : FirstEntry U r p) (hrw : r ++ [p] <+: w) :
    ∃ s, s ≠ [] ∧ w = (r ++ [p]) ++ s := by
  obtain ⟨s, hs⟩ := hrw
  refine ⟨s, ?_, hs.symm⟩
  intro hnil
  subst s
  have hword : w = r ++ p :: [] := by simpa using hs.symm
  have := hw.2 r p [] hword
  exact hr.1 (by simpa using this)

/-- The one-letter-remainder case supplies both endpoints of the semiprime edge. -/
theorem core_lastTwo_firstEntries {U : Set (List α)}
    {r : List α} {p q : α} (hw : WordCore U (r ++ [p, q]))
    (hr : r ∉ U) : FirstEntry U r p ∧ FirstEntry U r q := by
  constructor
  · refine ⟨hr, ?_⟩
    have h := hw.2 (r ++ [p]) q [] (by simp)
    simpa using h
  · exact ⟨hr, hw.2 r p [q] rfl⟩

/-- Retain either of the last two letters; `true` deletes the penultimate one. -/
def lastTwoResidual (r : List α) (p q : α) (chooseSecond : Bool) : List α :=
  if chooseSecond then r ++ [q] else r ++ [p]

def lastTwoDeleted (p q : α) (chooseSecond : Bool) : α :=
  if chooseSecond then p else q

theorem base_prefix_lastTwoResidual (r : List α) (p q : α) (b : Bool) :
    r <+: lastTwoResidual r p q b := by
  cases b <;> simp [lastTwoResidual]

theorem lastTwoResidual_length (r : List α) (p q : α) (b : Bool) :
    (lastTwoResidual r p q b).length = r.length + 1 := by
  cases b <;> simp [lastTwoResidual]

/-- A prefix of the residual is either already a prefix of the base or the
entire residual. This is the combinatorial split in the cylinder-load identity. -/
theorem prefix_lastTwoResidual_cases {r a : List α} {p q : α} {b : Bool}
    (ha : a <+: lastTwoResidual r p q b) :
    a <+: r ∨ a = lastTwoResidual r p q b := by
  by_cases hlen : a.length ≤ r.length
  · exact Or.inl <| List.prefix_of_prefix_length_le ha
      (base_prefix_lastTwoResidual r p q b) hlen
  · right
    apply ha.eq_of_length
    have := ha.length_le
    rw [lastTwoResidual_length] at *
    omega

theorem prefix_retained_by_lastTwo {r a : List α} {p q : α} {b : Bool}
    (ha : a <+: r) : a <+: lastTwoResidual r p q b :=
  ha.trans (base_prefix_lastTwoResidual r p q b)

theorem prod_dvd_of_prefix {a b : List ℕ} (h : a <+: b) : a.prod ∣ b.prod := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.prod, by simp⟩

/-- The residual multiplied by the deleted factor reconstructs the input. -/
theorem lastTwoResidual_prod_mul (r : List ℕ) (p q : ℕ) (b : Bool) :
    (lastTwoResidual r p q b).prod * lastTwoDeleted p q b =
      (r ++ [p, q]).prod := by
  cases b <;> simp [lastTwoResidual, lastTwoDeleted, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc]

theorem lastTwoResidual_prod_dvd (r : List ℕ) (p q : ℕ) (b : Bool) :
    (lastTwoResidual r p q b).prod ∣ (r ++ [p, q]).prod :=
  ⟨lastTwoDeleted p q b, (lastTwoResidual_prod_mul r p q b).symm⟩

/-- Prefix transport of the residual implies the one-factor divisibility relation. -/
theorem oneFactor_dvd_of_residual_prefix {r source : List ℕ} {p q : ℕ} {b : Bool}
    (h : lastTwoResidual r p q b <+: source) :
    (r ++ [p, q]).prod ∣ source.prod * lastTwoDeleted p q b := by
  rw [← lastTwoResidual_prod_mul r p q b]
  exact Nat.mul_dvd_mul_right (prod_dvd_of_prefix h) (lastTwoDeleted p q b)

section BoundedPrefix

/-- The longest initial segment whose product is at most the cutoff.
For a positive cutoff the empty prefix guarantees that such a prefix exists. -/
def boundedPrefix (n : ℕ) (w : List ℕ) : List ℕ :=
  w.take (Nat.findGreatest (fun k => (w.take k).prod ≤ n) w.length)

theorem boundedPrefix_prefix (n : ℕ) (w : List ℕ) : boundedPrefix n w <+: w :=
  List.take_prefix _ _

theorem boundedPrefix_prod_le {n : ℕ} (hn : 1 ≤ n) (w : List ℕ) :
    (boundedPrefix n w).prod ≤ n := by
  exact Nat.findGreatest_spec (P := fun k => (w.take k).prod ≤ n)
    (m := 0) (Nat.zero_le w.length) (by simpa using hn)

theorem prefix_boundedPrefix_of_prod_le {n : ℕ} {a w : List ℕ}
    (ha : a <+: w) (hprod : a.prod ≤ n) : a <+: boundedPrefix n w := by
  apply List.prefix_take_iff.mpr
  refine ⟨ha, Nat.le_findGreatest ha.length_le ?_⟩
  rwa [← List.prefix_iff_eq_take.mp ha]

theorem boundedPrefix_prod_pos {n : ℕ} {w : List ℕ}
    (hpos : ∀ a ∈ w, 0 < a) : 0 < (boundedPrefix n w).prod := by
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hzero
  have := hpos 0 ((boundedPrefix_prefix n w).sublist.subset hzero)
  exact (Nat.lt_irrefl 0) this

/-- A source cylinder survives truncation exactly when its root fits below
the cutoff. The hypothesis excludes zero letters, as prime words require. -/
theorem prefix_boundedPrefix_iff {n : ℕ} (hn : 1 ≤ n) {a w : List ℕ}
    (hpos : ∀ p ∈ w, 0 < p) :
    a <+: boundedPrefix n w ↔ a <+: w ∧ a.prod ≤ n := by
  constructor
  · intro ha
    exact ⟨ha.trans (boundedPrefix_prefix n w),
      (Nat.le_of_dvd (boundedPrefix_prod_pos hpos) (prod_dvd_of_prefix ha)).trans
        (boundedPrefix_prod_le hn w)⟩
  · rintro ⟨ha, hprod⟩
    exact prefix_boundedPrefix_of_prod_le ha hprod

theorem boundedPrefix_eq_self {n : ℕ} {w : List ℕ} (hprod : w.prod ≤ n) :
    boundedPrefix n w = w := by
  unfold boundedPrefix
  rw [Nat.findGreatest_eq (by simpa using hprod), List.take_length]

/-- Exact first-entry event decomposition for the finite prefix source.
The first-entry cylinders are pairwise disjoint by `firstEntry_unique`. -/
theorem boundedPrefix_mem_iff_firstEntry {U : Set (List ℕ)} (hU : Upward U)
    (hroot : [] ∉ U) {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hpos : ∀ p ∈ w, 0 < p) :
    boundedPrefix n w ∈ U ↔
      ∃ r p, FirstEntry U r p ∧ r ++ [p] <+: w ∧ (r ++ [p]).prod ≤ n := by
  constructor
  · intro hw
    obtain ⟨r, p, hr, hpref⟩ := exists_firstEntry hroot hw
    obtain ⟨hsource, hprod⟩ := (prefix_boundedPrefix_iff hn hpos).1 hpref
    exact ⟨r, p, hr, hsource, hprod⟩
  · rintro ⟨r, p, hr, hpref, hprod⟩
    exact hU (prefix_boundedPrefix_of_prod_le hpref hprod) hr.2

end BoundedPrefix

section PrimeWords

/-- Pull an integer set back to factor words using their product. -/
def productSet (U : Set ℕ) : Set (List ℕ) := {w | w.prod ∈ U}

theorem productSet_upward {U : Set ℕ} (hU : Arratia.Hall.DivUpset U) :
    Upward (productSet U) := by
  intro a b hab ha
  exact hU (prod_dvd_of_prefix hab) ha

theorem primeFactorsList_injective_positive {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.primeFactorsList = n.primeFactorsList) : m = n := by
  have := congrArg List.prod h
  simpa [Nat.prod_primeFactorsList hm, Nat.prod_primeFactorsList hn] using this

/-- Prime words for the positive cutoff integers `1, ..., n`, indexed by `Fin n`. -/
def cutoffWord {n : ℕ} (i : Fin n) : List ℕ := (i.val + 1).primeFactorsList

theorem cutoffWord_injective (n : ℕ) : Function.Injective (@cutoffWord n) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_right_cancel (primeFactorsList_injective_positive
    (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) h)

theorem dvd_of_primeFactorsList_prefix {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.primeFactorsList <+: n.primeFactorsList) : m ∣ n := by
  simpa [Nat.prod_primeFactorsList hm, Nat.prod_primeFactorsList hn] using
    prod_dvd_of_prefix h

theorem dvd_of_cutoffWord_prefix {n : ℕ} {i j : Fin n}
    (h : cutoffWord i <+: cutoffWord j) : i.val + 1 ∣ j.val + 1 :=
  dvd_of_primeFactorsList_prefix (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) h

/-- A prefix of a canonical prime word is itself the canonical prime word of
its product. This transfers literal word prefixes back to positive integers. -/
theorem primeFactorsList_prod_of_prefix {m : ℕ} {a : List ℕ}
    (ha : a <+: m.primeFactorsList) : a.prod.primeFactorsList = a := by
  have hprime : ∀ p ∈ a, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactorsList (ha.sublist.subset hp)
  have hperm : a.Perm a.prod.primeFactorsList := Nat.primeFactorsList_unique rfl hprime
  exact (hperm.eq_of_pairwise'
    ((Nat.primeFactorsList_sorted m).pairwise.sublist ha.sublist)
    (Nat.primeFactorsList_sorted a.prod).pairwise).symm

/-- The integer deletion core implies the literal word deletion condition. -/
theorem primeFactorsList_wordCore {U : Set ℕ} {m : ℕ} (hm : m ≠ 0)
    (hcore : m ∈ Arratia.Hall.core U) : WordCore (productSet U) m.primeFactorsList := by
  constructor
  · simpa [productSet, Nat.prod_primeFactorsList hm] using hcore.1
  · intro r p s hword
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hword]; simp)
    have hprod : m = p * (r ++ s).prod := by
      rw [← Nat.prod_primeFactorsList hm, hword]
      simp [Nat.mul_left_comm]
    have hdiv : m / p = (r ++ s).prod := by
      rw [hprod, Nat.mul_div_cancel_left _ hp.pos]
    change (r ++ s).prod ∈ U
    rw [← hdiv]
    exact hcore.2 p hp ⟨(r ++ s).prod, hprod⟩

/-- Every positive integer in the deletion core has a first-entry prime-word
prefix with a nonempty remaining prime word. -/
theorem integer_core_firstEntry {U : Set ℕ} (hroot : 1 ∉ U)
    {m : ℕ} (hm : m ≠ 0) (hcore : m ∈ Arratia.Hall.core U) :
    ∃ r p s, p.Prime ∧ FirstEntry (productSet U) r p ∧ s ≠ [] ∧
      m.primeFactorsList = (r ++ [p]) ++ s := by
  have hw := primeFactorsList_wordCore hm hcore
  obtain ⟨r, p, hr, hpref⟩ := exists_firstEntry
    (U := productSet U) (by simpa [productSet] using hroot) hw.1
  obtain ⟨s, hs, hword⟩ := core_firstEntry_has_remainder hw hr hpref
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hword]; simp)
  exact ⟨r, p, s, hp, hr, hs, hword⟩

/-- The semiprime boundary case on actual integers, including repeated primes. -/
theorem integer_core_lastTwo_endpoints {U : Set ℕ} {m : ℕ} (hm : m ≠ 0)
    (hcore : m ∈ Arratia.Hall.core U) {r : List ℕ} {p q : ℕ}
    (hword : m.primeFactorsList = r ++ [p, q]) (hr : r.prod ∉ U) :
    p.Prime ∧ q.Prime ∧ p ≤ q ∧
      FirstEntry (productSet U) r p ∧ FirstEntry (productSet U) r q := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hword]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hword]; simp)
  have hsort : List.Pairwise (· ≤ ·) (r ++ [p, q]) := by
    rw [← hword]
    exact (Nat.primeFactorsList_sorted m).pairwise
  have hpq : p ≤ q := by simpa using (List.pairwise_append.mp hsort).2.1
  have hw : WordCore (productSet U) (r ++ [p, q]) := by
    rw [← hword]
    exact primeFactorsList_wordCore hm hcore
  exact ⟨hp, hq, hpq, core_lastTwo_firstEntries hw hr⟩

theorem lastTwo_edge_below_cutoff {m n : ℕ} (hm : m ≠ 0) (hmn : m ≤ n)
    {r : List ℕ} {p q : ℕ} (hword : m.primeFactorsList = r ++ [p, q]) :
    p * q ≤ n / r.prod := by
  have hrpos : 0 < r.prod := by
    apply Nat.pos_of_ne_zero
    apply List.prod_ne_zero
    intro hzero
    have hprime : Nat.Prime 0 := Nat.prime_of_mem_primeFactorsList (by
      rw [hword]
      exact List.mem_append_left _ hzero)
    exact hprime.ne_zero rfl
  have hprod : p * q * r.prod = m := by
    rw [← Nat.prod_primeFactorsList hm, hword]
    simp [Nat.mul_comm, Nat.mul_assoc]
  exact (Nat.le_div_iff_mul_le hrpos).2 (hprod ▸ hmn)

/-- The finite prefix source `J_n`, expressed using the canonical prime word. -/
def finiteSource (n m : ℕ) : ℕ := (boundedPrefix n m.primeFactorsList).prod

theorem finiteSource_pos (n m : ℕ) : 0 < finiteSource n m := by
  exact boundedPrefix_prod_pos (fun _ hp => Nat.pos_of_mem_primeFactorsList hp)

theorem finiteSource_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : finiteSource n m ≤ n :=
  boundedPrefix_prod_le hn _

theorem finiteSource_dvd (n : ℕ) {m : ℕ} (hm : m ≠ 0) : finiteSource n m ∣ m := by
  simpa [finiteSource, Nat.prod_primeFactorsList hm] using
    prod_dvd_of_prefix (boundedPrefix_prefix n m.primeFactorsList)

theorem finiteSource_eq_self {n m : ℕ} (hm : m ≠ 0) (hmn : m ≤ n) :
    finiteSource n m = m := by
  rw [finiteSource, boundedPrefix_eq_self (by simpa [Nat.prod_primeFactorsList hm] using hmn),
    Nat.prod_primeFactorsList hm]

theorem finiteSource_primeWord (n m : ℕ) :
    (finiteSource n m).primeFactorsList = boundedPrefix n m.primeFactorsList :=
  primeFactorsList_prod_of_prefix (boundedPrefix_prefix n m.primeFactorsList)

theorem finiteSource_prefix (n m : ℕ) :
    (finiteSource n m).primeFactorsList <+: m.primeFactorsList := by
  rw [finiteSource_primeWord]
  exact boundedPrefix_prefix n m.primeFactorsList

/-- Exact preservation of every cylinder rooted below the cutoff. -/
theorem prefix_finiteSource_iff {n a : ℕ} (hn : 1 ≤ n) (ha : a ≠ 0) (m : ℕ) :
    a.primeFactorsList <+: (finiteSource n m).primeFactorsList ↔
      a.primeFactorsList <+: m.primeFactorsList ∧ a ≤ n := by
  rw [finiteSource_primeWord, prefix_boundedPrefix_iff hn
    (fun _ hp => Nat.pos_of_mem_primeFactorsList hp), Nat.prod_primeFactorsList ha]

/-- Integer version of the disjoint first-entry-cylinder decomposition for `J_n`. -/
theorem finiteSource_mem_iff_firstEntry {U : Set ℕ} (hU : Arratia.Hall.DivUpset U)
    (hroot : 1 ∉ U) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    finiteSource n m ∈ U ↔
      ∃ r p, FirstEntry (productSet U) r p ∧
        r ++ [p] <+: m.primeFactorsList ∧ (r ++ [p]).prod ≤ n := by
  exact boundedPrefix_mem_iff_firstEntry (productSet_upward hU)
    (by simpa [productSet] using hroot) hn
    (fun _ hp => Nat.pos_of_mem_primeFactorsList hp)

/-- Deleting either of the actual final two prime factors gives a permitted
one-prime transport edge whenever its residual is a source prefix. -/
theorem compatible_of_lastTwo_prime_prefix {m source : ℕ}
    (hm : m ≠ 0) (hsource : source ≠ 0) {r : List ℕ} {p q : ℕ} {b : Bool}
    (hword : m.primeFactorsList = r ++ [p, q])
    (hpref : lastTwoResidual r p q b <+: source.primeFactorsList) :
    Arratia.Hall.OnePrimeCompatible m source := by
  have hmem : lastTwoDeleted p q b ∈ m.primeFactorsList := by
    rw [hword]
    cases b <;> simp [lastTwoDeleted]
  have hp := Nat.prime_of_mem_primeFactorsList hmem
  have hprod : m = (lastTwoResidual r p q b).prod * lastTwoDeleted p q b := by
    rw [lastTwoResidual_prod_mul, ← hword, Nat.prod_primeFactorsList hm]
  have hdiv : m / lastTwoDeleted p q b = (lastTwoResidual r p q b).prod := by
    rw [hprod, Nat.mul_div_cancel _ hp.pos]
  refine Or.inr ⟨lastTwoDeleted p q b, hp,
    Nat.dvd_of_mem_primeFactorsList hmem, ?_⟩
  rw [hdiv]
  simpa [Nat.prod_primeFactorsList hsource] using prod_dvd_of_prefix hpref

end PrimeWords

section FiniteTree

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The finite cylinder rooted at a represented word. -/
noncomputable def subtree (word : W → List α) (a : W) : Finset W := by
  classical
  exact Finset.univ.filter (fun b => word a <+: word b)

/-- The union of the cylinders rooted in `S`. -/
noncomputable def descendants (word : W → List α) (S : Finset W) : Finset W := by
  classical
  exact Finset.univ.filter (fun b => ∃ a ∈ S, word a <+: word b)

/-- The prefix-minimal elements of a finite set of represented words. -/
noncomputable def minimalRoots (word : W → List α) (S : Finset W) : Finset W := by
  classical
  exact S.filter (fun a => ∀ b ∈ S, word b <+: word a → b = a)

omit [DecidableEq W] in
@[simp] theorem mem_subtree (word : W → List α) (a b : W) :
    b ∈ subtree word a ↔ word a <+: word b := by
  classical
  simp [subtree]

omit [DecidableEq W] in
@[simp] theorem mem_descendants (word : W → List α) (S : Finset W) (b : W) :
    b ∈ descendants word S ↔ ∃ a ∈ S, word a <+: word b := by
  classical
  simp [descendants]

@[simp] theorem mem_minimalRoots (word : W → List α) (S : Finset W) (a : W) :
    a ∈ minimalRoots word S ↔ a ∈ S ∧ ∀ b ∈ S, word b <+: word a → b = a := by
  classical
  simp [minimalRoots]

omit [DecidableEq W] in
theorem subset_descendants (word : W → List α) (S : Finset W) :
    S ⊆ descendants word S := by
  intro a ha
  exact (mem_descendants word S a).2 ⟨a, ha, List.prefix_rfl⟩

/-- A finite union of cylinders has a prefix-minimal root above every point. -/
theorem exists_minimalRoot_prefix (word : W → List α) (hword : Function.Injective word)
    (S : Finset W) {x : W} (hx : x ∈ descendants word S) :
    ∃ a ∈ minimalRoots word S, word a <+: word x := by
  classical
  let A := S.filter (fun a => word a <+: word x)
  have hA : A.Nonempty := by
    obtain ⟨a, ha, hax⟩ := (mem_descendants word S x).1 hx
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hax⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A (fun a => (word a).length) hA
  obtain ⟨haS, hax⟩ := Finset.mem_filter.mp ha
  refine ⟨a, (mem_minimalRoots word S a).2 ⟨haS, ?_⟩, hax⟩
  intro b hb hba
  apply hword
  exact hba.eq_of_length (Nat.le_antisymm hba.length_le
    (hmin b (Finset.mem_filter.mpr ⟨hb, hba.trans hax⟩)))

/-- Distinct minimal roots have disjoint cylinders. -/
theorem minimalRoots_subtrees_disjoint (word : W → List α) (S : Finset W) :
    Set.PairwiseDisjoint (↑(minimalRoots word S)) (subtree word) := by
  classical
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hax hbx
  obtain ⟨haS, haMin⟩ := (mem_minimalRoots word S a).1 ha
  obtain ⟨hbS, hbMin⟩ := (mem_minimalRoots word S b).1 hb
  rcases List.prefix_or_prefix_of_prefix ((mem_subtree word a x).1 hax)
      ((mem_subtree word b x).1 hbx) with h | h
  · exact hab (hbMin a haS h)
  · exact hab (haMin b hbS h).symm

/-- The arbitrary union of cylinders is the disjoint union at its minimal roots. -/
theorem descendants_eq_minimal_biUnion (word : W → List α)
    (hword : Function.Injective word) (S : Finset W) :
    descendants word S = (minimalRoots word S).biUnion (subtree word) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hax⟩ := exists_minimalRoot_prefix word hword S hx
    exact Finset.mem_biUnion.mpr ⟨a, ha, (mem_subtree word a x).2 hax⟩
  · intro hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
    exact (mem_descendants word S x).2
      ⟨a, ((mem_minimalRoots word S a).1 ha).1, (mem_subtree word a x).1 hax⟩

/-- Exact mass identity for the disjoint minimal-cylinder decomposition. -/
theorem sum_descendants_eq_sum_minimal {M : Type*} [AddCommMonoid M]
    (word : W → List α) (hword : Function.Injective word) (S : Finset W)
    (mass : W → M) :
    (∑ x ∈ descendants word S, mass x) =
      ∑ a ∈ minimalRoots word S, ∑ x ∈ subtree word a, mass x := by
  classical
  rw [descendants_eq_minimal_biUnion word hword S]
  exact Finset.sum_biUnion (f := mass) (minimalRoots_subtrees_disjoint word S)

/-- Subtree inequalities imply every weighted Hall neighborhood inequality.

This applies to natural, rational, and real masses. For natural masses the
nonnegativity hypothesis is automatic; the integer weighted Hall theorem
then produces an actual prefix-supported coupling.
-/
theorem subtree_dominance_hall {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [AddLeftMono M] (word : W → List α) (hword : Function.Injective word)
    (ν σ : W → M) (hν : ∀ a, 0 ≤ ν a)
    (hdom : ∀ a, (∑ b ∈ subtree word a, ν b) ≤ ∑ b ∈ subtree word a, σ b)
    (S : Finset W) :
    (∑ a ∈ S, ν a) ≤ ∑ b ∈ descendants word S, σ b := by
  classical
  calc
    (∑ a ∈ S, ν a) ≤ ∑ b ∈ descendants word S, ν b :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_descendants word S)
        (fun b _ _ => hν b)
    _ = ∑ a ∈ minimalRoots word S, ∑ b ∈ subtree word a, ν b :=
      sum_descendants_eq_sum_minimal word hword S ν
    _ ≤ ∑ a ∈ minimalRoots word S, ∑ b ∈ subtree word a, σ b :=
      Finset.sum_le_sum (fun a _ => hdom a)
    _ = ∑ b ∈ descendants word S, σ b :=
      (sum_descendants_eq_sum_minimal word hword S σ).symm

/-- **Finite prefix-tree transport for integer masses.**

Equal total mass and dominance on every rooted subtree suffice for an actual
nonnegative integer transport matrix, supported on the prefix relation.
After dividing by a common positive total, this is a rational coupling.
No prefix-closure assumption on the finite set of represented words is needed.
-/
theorem integer_prefix_coupling (word : W → List α) (hword : Function.Injective word)
    (ν σ : W → ℕ) (htotal : (∑ a, ν a) = ∑ b, σ b)
    (hdom : ∀ a, (∑ b ∈ subtree word a, ν b) ≤ ∑ b ∈ subtree word a, σ b) :
    ∃ flow : W → W → ℕ,
      (∀ a, ∑ b, flow a b = ν a) ∧
      (∀ b, ∑ a, flow a b = σ b) ∧
      (∀ a b, ¬ word a <+: word b → flow a b = 0) := by
  classical
  apply Arratia.Hall.integer_weightedHall ν σ (fun a b => word a <+: word b) htotal
  intro S
  have h := subtree_dominance_hall word hword ν σ (fun _ => Nat.zero_le _) hdom S
  simpa [descendants, Arratia.Hall.finiteNeighborhood] using h

/-- An explicit rational probability matrix obtained by normalizing the
integer prefix transport. Both marginals, support, and total probability are proved. -/
theorem rational_prefix_coupling (word : W → List α) (hword : Function.Injective word)
    (ν σ : W → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hν : (∑ a, ν a) = Q) (hσ : (∑ b, σ b) = Q)
    (hdom : ∀ a, (∑ b ∈ subtree word a, ν b) ≤ ∑ b ∈ subtree word a, σ b) :
    ∃ flow : W → W → ℚ,
      (∀ a b, 0 ≤ flow a b) ∧
      (∀ a, ∑ b, flow a b = (ν a : ℚ) / Q) ∧
      (∀ b, ∑ a, flow a b = (σ b : ℚ) / Q) ∧
      (∀ a b, ¬ word a <+: word b → flow a b = 0) ∧
      (∑ a, ∑ b, flow a b) = 1 := by
  classical
  obtain ⟨f, hrow, hcol, hsupp⟩ := integer_prefix_coupling word hword ν σ
    (hν.trans hσ.symm) hdom
  let flow : W → W → ℚ := fun a b => (f a b : ℚ) / Q
  have hrowQ (a : W) : ∑ b, flow a b = (ν a : ℚ) / Q := by
    dsimp [flow]
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast hrow a
  have hcolQ (b : W) : ∑ a, flow a b = (σ b : ℚ) / Q := by
    dsimp [flow]
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast hcol b
  refine ⟨flow, ?_, hrowQ, hcolQ, ?_, ?_⟩
  · intro a b
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro a b hab
    dsimp [flow]
    rw [hsupp a b hab]
    simp
  · simp_rw [hrowQ]
    rw [← Finset.sum_div]
    have hcast : (∑ a, (ν a : ℚ)) = (Q : ℚ) := by exact_mod_cast hν
    rw [hcast, div_self]
    exact_mod_cast Nat.ne_of_gt hQ

end FiniteTree

section RationalMasses

/-- Every finite family of nonnegative rational masses has a common positive
integer scaling with natural-number weights. -/
theorem exists_nat_scaling {I : Type*} [Fintype I]
    (mass : I → ℚ) (hmass : ∀ i, 0 ≤ mass i) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ weights : I → ℕ,
      ∀ i, (weights i : ℚ) = (Q : ℚ) * mass i := by
  classical
  let Q : ℕ := ∏ i, (mass i).den
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => (mass i).den_pos)
  have hex : ∀ i, ∃ k : ℕ, (k : ℚ) = (Q : ℚ) * mass i := by
    intro i
    have hdvd : (mass i).den ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(mass i).num.toNat * c, ?_⟩
    have hnum : ((mass i).num.toNat : ℚ) = ((mass i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hmass i))
    have hden : ((mass i).den : ℚ) ≠ 0 := by exact_mod_cast (mass i).den_ne_zero
    calc
      (((mass i).num.toNat * c : ℕ) : ℚ) =
          (Q : ℚ) * (((mass i).num : ℚ) / (mass i).den) := by
        rw [hc, Nat.cast_mul, Nat.cast_mul, hnum]
        field_simp
      _ = (Q : ℚ) * mass i := by rw [Rat.num_div_den]
  choose weights hweights using hex
  exact ⟨Q, hQ, weights, hweights⟩

/-- **Rational prefix-tree coupling**, with no common-denominator input.

For any finite family of distinct words and any two rational probability
vectors, subtree dominance alone gives a rational joint probability matrix
with the stated marginals and prefix support.
-/
theorem rational_probability_prefix_coupling {W : Type*} [Fintype W] [DecidableEq W]
    (word : W → List α) (hword : Function.Injective word)
    (ν σ : W → ℚ) (hν0 : ∀ a, 0 ≤ ν a) (hσ0 : ∀ a, 0 ≤ σ a)
    (hν1 : (∑ a, ν a) = 1) (hσ1 : (∑ a, σ a) = 1)
    (hdom : ∀ a, (∑ b ∈ subtree word a, ν b) ≤ ∑ b ∈ subtree word a, σ b) :
    ∃ flow : W → W → ℚ,
      (∀ a b, 0 ≤ flow a b) ∧
      (∀ a, ∑ b, flow a b = ν a) ∧
      (∀ b, ∑ a, flow a b = σ b) ∧
      (∀ a b, ¬ word a <+: word b → flow a b = 0) ∧
      (∑ a, ∑ b, flow a b) = 1 := by
  classical
  obtain ⟨Q, hQ, weights, hweights⟩ := exists_nat_scaling (Sum.elim ν σ)
    (fun i => by cases i with | inl a => exact hν0 a | inr b => exact hσ0 b)
  let v : W → ℕ := fun a => weights (Sum.inl a)
  let s : W → ℕ := fun b => weights (Sum.inr b)
  have hv (a : W) : (v a : ℚ) = (Q : ℚ) * ν a := hweights (Sum.inl a)
  have hs (b : W) : (s b : ℚ) = (Q : ℚ) * σ b := hweights (Sum.inr b)
  have hvtotal : ∑ a, v a = Q := by
    have h : (∑ a, (v a : ℚ)) = (Q : ℚ) := by
      simp_rw [hv]
      rw [← Finset.mul_sum, hν1, mul_one]
    exact_mod_cast h
  have hstotal : ∑ b, s b = Q := by
    have h : (∑ b, (s b : ℚ)) = (Q : ℚ) := by
      simp_rw [hs]
      rw [← Finset.mul_sum, hσ1, mul_one]
    exact_mod_cast h
  have hnatdom (a : W) :
      (∑ b ∈ subtree word a, v b) ≤ ∑ b ∈ subtree word a, s b := by
    have h : (∑ b ∈ subtree word a, (v b : ℚ)) ≤
        ∑ b ∈ subtree word a, (s b : ℚ) := by
      simp_rw [hv, hs]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hdom a) (Nat.cast_nonneg Q)
    exact_mod_cast h
  obtain ⟨flow, hflow0, hrow, hcol, hsupp, htotal⟩ :=
    rational_prefix_coupling word hword v s Q hQ hvtotal hstotal hnatdom
  have hQne : (Q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  refine ⟨flow, hflow0, ?_, ?_, hsupp, htotal⟩
  · intro a
    rw [hrow, hv]
    field_simp
  · intro b
    rw [hcol, hs]
    field_simp

end RationalMasses

end Arratia.Prefix
