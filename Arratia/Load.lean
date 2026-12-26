module

public import Arratia.Orientation
public import Arratia.EulerProduct

@[expose] public section

/-!
# Actual semiprime loads and the arithmetic master inequality

The orientation below uses the proved elementary Euler-product bound.  The
load identities are proved by reindexing the actual semiprime edge set.
-/

namespace Arratia.Load

open scoped BigOperators
open Arratia.Arithmetic Arratia.Orientation

noncomputable def automaticOrientation (n : ℕ) : FractionalOrientation (semiprimeEdges n) :=
  semiprimeOrientation n (fun q hq =>
    Arratia.EulerProduct.alpha_mul_log_le_orientationConstant q
      (mem_primesUpTo.mp hq).2.one_le)

def upperNeighbors (n p : ℕ) : Finset ℕ := (primesUpTo (n / p)).filter (p ≤ ·)

def lowerNeighbors (n p : ℕ) : Finset ℕ := (primesUpTo (n / p)).filter (· ≤ p)

theorem mem_upperNeighbors {n p q : ℕ} (hp : 0 < p) :
    q ∈ upperNeighbors n p ↔ q.Prime ∧ p ≤ q ∧ p * q ≤ n := by
  simp only [upperNeighbors, Finset.mem_filter, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hqdiv, hq⟩, hpq⟩
    exact ⟨hq, hpq, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hqdiv⟩
  · rintro ⟨hq, hpq, hpqn⟩
    exact ⟨⟨(Nat.le_div_iff_mul_le hp).mpr
      (by simpa [Nat.mul_comm] using hpqn), hq⟩, hpq⟩

theorem sum_edges_left {n p : ℕ} (hp : p.Prime) (f : ℕ × ℕ → ℝ) :
    (∑ e ∈ semiprimeEdges n, if e.1 = p then f e else 0) =
      ∑ q ∈ upperNeighbors n p, f (p, q) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun e _ => e.2)
  · intro e he
    obtain ⟨he, hep⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hq, hpq, hbound⟩ := mem_semiprimeEdges.mp he
    apply Finset.mem_filter.mpr
    refine ⟨mem_primesUpTo.mpr ⟨?_, hq⟩, ?_⟩
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      simpa [hep, Nat.mul_comm] using hbound
    · simpa [hep] using hpq
  · intro e he e' he' heq
    have h₁ := (Finset.mem_filter.mp he).2
    have h₂ := (Finset.mem_filter.mp he').2
    exact Prod.ext (h₁.trans h₂.symm) heq
  · intro q hq
    obtain ⟨hqmem, hpq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqdiv, hqprime⟩ := mem_primesUpTo.mp hqmem
    refine ⟨(p, q), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact mem_semiprimeEdges.mpr ⟨hp, hqprime, hpq,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hqdiv⟩
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    exact congrArg f (Prod.ext h rfl)

theorem sum_edges_right {n p : ℕ} (hp : p.Prime) (f : ℕ × ℕ → ℝ) :
    (∑ e ∈ semiprimeEdges n, if e.2 = p then f e else 0) =
      ∑ q ∈ lowerNeighbors n p, f (q, p) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun e _ => e.1)
  · intro e he
    obtain ⟨he, hep⟩ := Finset.mem_filter.mp he
    obtain ⟨hq, _, hqp, hbound⟩ := mem_semiprimeEdges.mp he
    apply Finset.mem_filter.mpr
    refine ⟨mem_primesUpTo.mpr ⟨?_, hq⟩, ?_⟩
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      simpa [hep] using hbound
    · simpa [hep] using hqp
  · intro e he e' he' heq
    have h₁ := (Finset.mem_filter.mp he).2
    have h₂ := (Finset.mem_filter.mp he').2
    exact Prod.ext heq (h₁.trans h₂.symm)
  · intro q hq
    obtain ⟨hqmem, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqdiv, hqprime⟩ := mem_primesUpTo.mp hqmem
    refine ⟨(q, p), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact mem_semiprimeEdges.mpr ⟨hqprime, hp, hqp,
      (Nat.le_div_iff_mul_le hp.pos).mp hqdiv⟩
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    exact congrArg f (Prod.ext rfl h)

theorem automatic_load_eq_neighbor_sums {n p : ℕ} (hp : p.Prime) :
    (automaticOrientation n).load p =
      (∑ q ∈ upperNeighbors n p, semiprimeLeft (p, q)) +
        ∑ q ∈ lowerNeighbors n p, semiprimeRight (q, p) := by
  change (∑ e ∈ semiprimeEdges n,
    ((if e.1 = p then semiprimeLeft e else 0) +
      (if e.2 = p then semiprimeRight e else 0))) = _
  rw [Finset.sum_add_distrib, sum_edges_left hp, sum_edges_right hp]

theorem upperNeighbors_eq_insert {n p : ℕ} (hp : p.Prime) (hsmall : p ^ 2 ≤ n) :
    upperNeighbors n p = insert p (largerPrimes p ((n : ℝ) / p)) := by
  classical
  have hdiv : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [pow_two] using hsmall)
  ext q
  simp only [upperNeighbors, largerPrimes, Nat.floor_div_eq_div, Finset.mem_filter,
    mem_primesUpTo, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hqdiv, hqprime⟩, hpq⟩
    by_cases hqp : q = p
    · exact Or.inl hqp
    · exact Or.inr ⟨⟨hqdiv, hqprime⟩, by omega⟩
  · rintro (rfl | ⟨⟨hqdiv, hqprime⟩, hpq⟩)
    · exact ⟨⟨hdiv, hp⟩, le_rfl⟩
    · exact ⟨⟨hqdiv, hqprime⟩, Nat.le_of_lt hpq⟩

theorem lowerNeighbors_eq_insert {n p : ℕ} (hp : p.Prime) (hsmall : p ^ 2 ≤ n) :
    lowerNeighbors n p = insert p (primesBelow p) := by
  apply primesUpTo_filter_le hp
  exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [pow_two] using hsmall)

theorem upper_neighbor_sum {n p : ℕ} (hp : p.Prime) (hsmall : p ^ 2 ≤ n) :
    (∑ q ∈ upperNeighbors n p, semiprimeLeft (p, q)) =
      1 + ∑ q ∈ largerPrimes p ((n : ℝ) / p),
        (1 - Real.log p / orientationConstant * alpha q) := by
  classical
  rw [upperNeighbors_eq_insert hp hsmall, Finset.sum_insert (by simp [largerPrimes])]
  simp only [semiprimeLeft, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hpq := (Finset.mem_filter.mp hq).2
  rw [if_neg (ne_of_lt hpq)]
  unfold transfer
  ring

theorem lower_neighbor_sum {n p : ℕ} (hp : p.Prime) (hsmall : p ^ 2 ≤ n) :
    (∑ q ∈ lowerNeighbors n p, semiprimeRight (q, p)) =
      alpha p / orientationConstant * thetaBelow p := by
  classical
  rw [lowerNeighbors_eq_insert hp hsmall, Finset.sum_insert (by simp)]
  simp only [semiprimeRight, ite_true, zero_add]
  unfold thetaBelow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hqp := (mem_primesBelow.mp hq).1
  rw [if_neg (ne_of_lt hqp)]
  unfold transfer
  ring

/-- The graph's actual incident load equals the arithmetic formula when its
vertex lies at or below the square-root threshold. -/
theorem automatic_load_eq_explicitLoad {n p : ℕ} (hp : p.Prime) (hsmall : p ^ 2 ≤ n) :
    (automaticOrientation n).load p = explicitLoad p ((n : ℝ) / p) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpy : (p : ℝ) ≤ (n : ℝ) / p := by
    apply (le_div_iff₀ hpR).mpr
    exact_mod_cast (show p * p ≤ n by simpa [pow_two] using hsmall)
  rw [automatic_load_eq_neighbor_sums hp, upper_neighbor_sum hp hsmall,
    lower_neighbor_sum hp hsmall, explicitLoad_sum hp hpy]

theorem upperNeighbors_empty {n p : ℕ} (hp : p.Prime) (hlarge : n < p ^ 2) :
    upperNeighbors n p = ∅ := by
  have hdiv : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hlarge)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqmem, hpq⟩ := Finset.mem_filter.mp hq
  have hqdiv := (mem_primesUpTo.mp hqmem).1
  omega

theorem lowerNeighbors_eq_all {n p : ℕ} (hp : p.Prime) (hlarge : n < p ^ 2) :
    lowerNeighbors n p = primesUpTo (n / p) := by
  have hdiv : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hlarge)
  apply Finset.filter_true_of_mem
  intro q hq
  have hqdiv := (mem_primesUpTo.mp hq).1
  omega

/-- Above the square-root threshold there is no loop or outgoing larger
neighbor, and the actual load is the Chebyshev sum over the smaller primes. -/
theorem automatic_large_load {n p : ℕ} (hp : p.Prime) (hlarge : n < p ^ 2) :
    (automaticOrientation n).load p =
      alpha p / orientationConstant * theta ((n : ℝ) / p) := by
  have hdiv : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hlarge)
  rw [automatic_load_eq_neighbor_sums hp, upperNeighbors_empty hp hlarge,
    lowerNeighbors_eq_all hp hlarge]
  simp only [Finset.sum_empty, zero_add]
  unfold theta
  rw [Nat.floor_div_eq_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hqp : q < p := lt_of_le_of_lt (mem_primesUpTo.mp hq).1 hdiv
  simp only [semiprimeRight, if_neg (ne_of_lt hqp)]
  unfold transfer
  ring

theorem compositeCount_zero_of_large_vertex {n p : ℕ} (hp : p.Prime) (hlarge : n < p ^ 2) :
    compositeCount p ((n : ℝ) / p) = 0 := by
  have hdiv : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hlarge)
  unfold compositeCount
  rw [Nat.floor_div_eq_div]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hmrough, hm1, _⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmrange, hr⟩ := Finset.mem_filter.mp hmrough
  obtain ⟨hmpos, hmdiv⟩ := Finset.mem_Icc.mp hmrange
  have hmin : m.minFac < p :=
    lt_of_le_of_lt (Nat.minFac_le (by omega)) (lt_of_le_of_lt hmdiv hdiv)
  exact hr m.minFac (mem_primesBelow.mpr ⟨hmin, Nat.minFac_prime hm1⟩) (Nat.minFac_dvd m)

theorem automatic_large_load_le_capacity {n p : ℕ} (hp : p.Prime) (hlarge : n < p ^ 2)
    (htheta : theta ((n : ℝ) / p) ≤ (1017 : ℝ) / 1000 * ((n : ℝ) / p)) :
    (automaticOrientation n).load p ≤ capacity p ((n : ℝ) / p) := by
  have hy : 0 ≤ (n : ℝ) / p := div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg p)
  have hnonneg : 0 ≤ ((n : ℝ) / p) * alpha p := mul_nonneg hy (alpha_nonneg p)
  rw [automatic_large_load hp hlarge]
  calc
    _ ≤ alpha p / orientationConstant * ((1017 : ℝ) / 1000 * ((n : ℝ) / p)) :=
      mul_le_mul_of_nonneg_left htheta (div_nonneg (alpha_nonneg p) orientationConstant_pos.le)
    _ ≤ ((n : ℝ) / p) * alpha p := by
      norm_num [orientationConstant]
      nlinarith only [hnonneg]
    _ = capacity p ((n : ℝ) / p) := by
      simp [capacity, compositeCount_zero_of_large_vertex hp hlarge]

/-- The arithmetic master inequality and global Chebyshev estimate now
control actual graph loads, rather than an assumed load-formula interface. -/
theorem automatic_load_le_capacity {n p : ℕ} (hp : p.Prime)
    (hmaster : p ^ 2 ≤ n → Master p ((n : ℝ) / p))
    (htheta : theta ((n : ℝ) / p) ≤ (1017 : ℝ) / 1000 * ((n : ℝ) / p)) :
    (automaticOrientation n).load p ≤ capacity p ((n : ℝ) / p) := by
  by_cases hsmall : p ^ 2 ≤ n
  · have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpy : (p : ℝ) ≤ (n : ℝ) / p := by
      apply (le_div_iff₀ hpR).mpr
      exact_mod_cast (show p * p ≤ n by simpa [pow_two] using hsmall)
    rw [automatic_load_eq_explicitLoad hp hsmall]
    exact (master_iff_load_le_capacity hp.one_le hpy).mp (hmaster hsmall)
  · exact automatic_large_load_le_capacity hp (Nat.lt_of_not_ge hsmall) htheta

theorem automatic_feasible_of_master
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y)
    (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (automaticOrientation n).load p ≤ capacity p ((n : ℝ) / p) := by
  apply automatic_load_le_capacity hp
  · intro hsmall
    apply hmaster p hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    apply (le_div_iff₀ hpR).mpr
    exact_mod_cast (show p * p ≤ n by simpa [pow_two] using hsmall)
  · exact htheta _ (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg p))

noncomputable def realOrientation (x : ℝ) : FractionalOrientation (semiprimeEdges ⌊x⌋₊) :=
  automaticOrientation ⌊x⌋₊

theorem real_semiprime_edge_iff {x : ℝ} (hx : 0 ≤ x) {p q : ℕ} :
    (p, q) ∈ semiprimeEdges ⌊x⌋₊ ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ (p : ℝ) * q ≤ x := by
  rw [mem_semiprimeEdges, Nat.le_floor_iff hx, Nat.cast_mul]

/-- Floor commutes with dividing a real cutoff by the positive integer
vertex. Thus no composite-count jump occurs during the real extension. -/
theorem compositeCount_floor_cutoff (p : ℕ) (x : ℝ) :
    compositeCount p ((⌊x⌋₊ : ℝ) / p) = compositeCount p (x / p) := by
  unfold compositeCount
  rw [Nat.floor_div_eq_div, Nat.floor_div_natCast]

theorem capacity_floor_cutoff_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    capacity p ((⌊x⌋₊ : ℝ) / p) ≤ capacity p (x / p) := by
  have hdiv := div_le_div_of_nonneg_right (Nat.floor_le hx) (Nat.cast_nonneg p)
  have hmul := mul_le_mul_of_nonneg_right hdiv (alpha_nonneg p)
  unfold capacity
  rw [compositeCount_floor_cutoff]
  linarith

/-- The actual semiprime orientation is feasible at every nonnegative real
cutoff, assuming only the arithmetic master inequality and Chebyshev bound. -/
theorem real_load_le_capacity
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y)
    {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) :
    (realOrientation x).load p ≤ capacity p (x / p) := by
  exact (automatic_feasible_of_master hmaster htheta ⌊x⌋₊ hp).trans
    (capacity_floor_cutoff_le p hx)

/-- The noninteger cutoff `n/r` used by first-entry charging. The left side
is the actual finite graph at the natural quotient; the right side retains
the exact real budget `n/(rp)`. -/
theorem quotient_load_le_capacity
    (hmaster : ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p : ℝ) ≤ y → Master p y)
    (htheta : ∀ y : ℝ, 0 ≤ y → theta y ≤ (1017 : ℝ) / 1000 * y)
    (n r : ℕ) {p : ℕ} (hp : p.Prime) :
    (automaticOrientation (n / r)).load p ≤ capacity p ((n : ℝ) / ((r : ℝ) * p)) := by
  have h := real_load_le_capacity hmaster htheta
    (x := (n : ℝ) / r) (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg r)) hp
  change (automaticOrientation ⌊(n : ℝ) / r⌋₊).load p ≤
    capacity p (((n : ℝ) / r) / p) at h
  rw [Nat.floor_div_eq_div] at h
  simpa only [div_div] using h

end Arratia.Load
