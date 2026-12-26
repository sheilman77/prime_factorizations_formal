module

public import Arratia.RationalLift
public import Arratia.Prefix
public import Arratia.Geometric

@[expose] public section

/-!
# Hall's criterion for a finite prefix observation

The relation R takes a target integer first and a prefix source value
second. To use Hall in this order, we assign each target weight c and
clear the source denominators to total n*c. Transposing the resulting
flow puts the source first in the joint law.

The full source may have infinite support. Its conditional distribution
given the prefix value restores the original law and gives rational
mass to every atom of the final coupling.
-/

namespace Arratia.PrefixHall

open Hall Probability
open scoped BigOperators ENNReal

/-- Every prefix observation belongs to the interval 1 through n.
Its zero-based index records the same information. -/
def index (n : ℕ) (hn : 0 < n) (m : ℕ) : Fin n :=
  ⟨Prefix.finiteSource n m - 1, by
    have h := Prefix.finiteSource_le hn m
    omega⟩

@[simp] theorem index_value (n : ℕ) (hn : 0 < n) (m : ℕ) :
    targetValue (index n hn m) = Prefix.finiteSource n m := by
  exact Nat.sub_add_cancel (Prefix.finiteSource_pos n m)

theorem index_law (ρ : PMF ℕ) (n : ℕ) (hn : 0 < n) :
    (ρ.map (index n hn)).map targetValue = ρ.map (Prefix.finiteSource n) := by
  rw [PMF.map_comp]
  congr 1
  funext m
  exact index_value n hn m

theorem index_rational (ρ : PMF ℕ) (n : ℕ) (hn : 0 < n)
    (hfin : HasRationalMass (ρ.map (Prefix.finiteSource n))) :
    HasRationalMass (ρ.map (index n hn)) := by
  intro i
  rw [← Geometric.pmf_map_apply_injective _ targetValue (targetValue_injective n) i,
    index_law]
  exact hfin (targetValue i)

open scoped Classical in
/-- Reindexing both sides of the bipartite graph identifies the
weighted event on the source with the Hall neighborhood. -/
theorem neighborhood_mass {n : ℕ} (w : Fin n → ℕ) (R : ℕ → ℕ → Prop)
    (A : Finset (Fin n)) :
    weightedMass w targetValue {j | ∃ k ∈ A.image targetValue, R k j} =
      ∑ j ∈ finiteNeighborhood (fun i j : Fin n => R (targetValue i) (targetValue j)) A,
        w j := by
  unfold weightedMass
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_finiteNeighborhood]
  constructor
  · rintro ⟨k, hk, hr⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨i, hi, hr⟩
  · rintro ⟨i, hi, hr⟩
    exact ⟨targetValue i, Finset.mem_image_of_mem _ hi, hr⟩

open scoped Classical in
/-- Convert the probability inequality for the integer image of an
arbitrary set of target indices into the corresponding integer inequality. -/
theorem integer_hall {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (w : Fin n → ℕ)
    (hw : (∑ j, w j) = n*c) (R : ℕ → ℕ → Prop)
    (hHall : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      (A.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
        ((weightedPMF w (n*c) (Nat.mul_pos hn hc) hw).map targetValue).toOuterMeasure
          {j | ∃ k ∈ A, R k j}) (A : Finset (Fin n)) :
    (∑ _i ∈ A, c) ≤
      ∑ j ∈ finiteNeighborhood (fun i j : Fin n => R (targetValue i) (targetValue j)) A,
        w j := by
  have hsub : A.image targetValue ⊆ Finset.Icc 1 n := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
  have h := hHall _ hsub
  rw [Finset.card_image_of_injective _ (targetValue_injective n),
    PMF.toOuterMeasure_map_apply] at h
  rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm, ← neighborhood_mass]
  apply (uniform_fraction_le_scaled_iff n c _ _ hn hc).mp
  rw [← weightedPMF_outerMass w (n*c) (Nat.mul_pos hn hc) hw]
  exact h

/-- A finite source on the same index set as the uniform target.
The relation is evaluated on the represented positive integers. -/
theorem finite_coupling (n : ℕ) (hn : 0 < n) (μ : PMF (Fin n)) (hμ : HasRationalMass μ)
    (R : ℕ → ℕ → Prop)
    (hHall : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      (A.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
        (μ.map targetValue).toOuterMeasure {j | ∃ k ∈ A, R k j}) :
    ∃ joint : PMF (Fin n × Fin n), IsCoupling joint μ (uniformFin n hn) ∧
      Supported (fun j i => R (targetValue i) (targetValue j)) joint ∧
      HasRationalMass joint := by
  classical
  obtain ⟨c, hc, w, hw, hmass⟩ := exists_integer_weights_multiple μ hμ n hn
  rw [hmass] at hHall
  obtain ⟨flow, hrow, hcol, hs⟩ := integer_weightedHall (fun _ : Fin n => c) w
    (fun i j => R (targetValue i) (targetValue j)) (by simp [hw])
    (integer_hall hn hc w hw R hHall)
  let transpose : Fin n → Fin n → ℕ := fun j i => flow i j
  let joint := flowPMF transpose w (n*c) (Nat.mul_pos hn hc) hcol hw
  have hfirst : joint.map Prod.fst = μ := by
    rw [hmass]
    exact flowPMF_first transpose w _ _ hcol hw
  have hsecond : joint.map Prod.snd = uniformFin n hn := by
    exact (flowPMF_second transpose w (fun _ : Fin n => c) _ (Nat.mul_pos hn hc)
      hcol hrow hw (by simp)).trans (weightedPMF_constant n c hn hc)
  refine ⟨joint, ⟨hfirst, hsecond⟩, ?_,
    hasRationalMass_weightedPMF _ _ _ (flow_total transpose w (n*c) hcol hw)⟩
  intro j i hji
  have hpos : flow i j ≠ 0 := (weightedPMF_support _ _ _ _ (j,i)).mp hji
  by_contra h
  exact hpos (hs i j h)

private theorem bind_congr_support {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).mpr ha)]

/-- Returning to the cap after conditioning recovers the entire initial
joint law, including the dependence on the second coordinate. -/
theorem project_lift {M S T : Type*} (ρ : PMF M) (cap : M → S)
    (joint : PMF (S × T)) (hfirst : joint.map Prod.fst = ρ.map cap) :
    (liftFirst joint (fiberKernel ρ cap)).map (fun mt => (cap mt.1, mt.2)) = joint := by
  rw [liftFirst, PMF.map_bind]
  refine (bind_congr_support joint _ PMF.pure ?_).trans (PMF.bind_pure joint)
  rintro ⟨s, t⟩ hst
  have hs : s ∈ (ρ.map cap).support := by
    rw [← hfirst]
    exact (PMF.mem_support_map_iff Prod.fst joint s).mpr ⟨(s, t), hst, rfl⟩
  rw [PMF.map_comp]
  refine (Geometric.pmf_map_congr_support _ _ (Function.const M (s, t)) ?_).trans
    (PMF.map_const _ _)
  intro m hm
  exact Prod.ext (fiberKernel_support ρ cap hs hm) rfl

/-- Both represented coordinates of the finite joint are recovered by
taking the prefix of the restored source and retaining the target. -/
theorem project_prefix (ρ : PMF ℕ) (n : ℕ) (hn : 0 < n) (joint : PMF (Fin n × Fin n))
    (hfirst : joint.map Prod.fst = ρ.map (index n hn)) :
    ((liftFirst joint (fiberKernel ρ (index n hn))).map
      (fun mi => (mi.1, targetValue mi.2))).map
      (fun mk => (Prefix.finiteSource n mk.1, mk.2)) =
        joint.map (fun ji => (targetValue ji.1, targetValue ji.2)) := by
  symm
  apply Eq.trans (congrArg (PMF.map (fun ji : Fin n × Fin n =>
    (targetValue ji.1, targetValue ji.2))) (project_lift ρ (index n hn) joint hfirst).symm)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext mi
  simp only [Function.comp_apply, index_value]

/-- The finite Hall inequalities for a prefix observation provide a
coupling of the original integer source with the uniform target. The
same witness has rational atom masses before and after projection. -/
theorem coupling (ρ : PMF ℕ) (n : ℕ) (hn : 0 < n)
    (hρ : HasRationalMass ρ) (hfin : HasRationalMass (ρ.map (Prefix.finiteSource n)))
    (R : ℕ → ℕ → Prop)
    (hHall : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      (A.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
        (ρ.map (Prefix.finiteSource n)).toOuterMeasure {j | ∃ k ∈ A, R k j}) :
    ∃ joint : PMF (ℕ × ℕ), IsCoupling joint ρ ((uniformFin n hn).map targetValue) ∧
      Supported (fun m k => R k (Prefix.finiteSource n m)) joint ∧
      HasRationalMass joint ∧
      HasRationalMass (joint.map (fun mk => (Prefix.finiteSource n mk.1, mk.2))) := by
  have hr := index_rational ρ n hn hfin
  rw [← index_law ρ n hn] at hHall
  obtain ⟨joint, hj, hs, hrat⟩ := finite_coupling n hn _ hr R hHall
  let lifted := liftFirst joint (fiberKernel ρ (index n hn))
  have hl : IsCoupling lifted ρ (uniformFin n hn) :=
    liftFirst_isCoupling hj _ (fiberKernel_restores ρ (index n hn))
  have hlrat : HasRationalMass lifted := hasRationalMass_liftFirst joint hrat _
    (hasRationalMass_fiberKernel ρ (index n hn) hρ hr)
  have hs' : Supported (fun m i => R (targetValue i) (Prefix.finiteSource n m)) lifted := by
    intro m i hmi
    have hji : (index n hn m, i) ∈ joint.support := by
      rw [← project_lift ρ (index n hn) joint hj.1]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(m, i), hmi, rfl⟩
    simpa only [index_value] using hs _ _ hji
  refine ⟨lifted.map (fun mi => (mi.1, targetValue mi.2)), ?_, ?_, ?_, ?_⟩
  · simpa only [PMF.map_id, id_eq] using map_isCoupling hl id targetValue
  · exact map_supported hs' id targetValue (fun _ _ h => h)
  · apply hasRationalMass_map_injective lifted hlrat
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (targetValue_injective n (Prod.mk.inj h).2)
  · rw [project_prefix ρ n hn joint hj.1]
    exact hasRationalMass_map joint hrat _

end Arratia.PrefixHall
