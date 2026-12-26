module

public import Arratia.OnePrime

@[expose] public section

/-!
# Comparing the public theorem with the first theorem of the manuscript

Run from the built project directory with
    lake env lean -j1 -DautoImplicit=false -DElab.async=false ArratiaStatementCheck.lean

The first theorem of reference/arratia_one_prime_proof_revised.tex
is compared with Arratia.arratia_one_prime. The final application is
the only use of that result. To check the equivalence with just Mathlib,
replace the project import with
    import Mathlib.Probability.Independence.Basic
    import Mathlib.Data.Nat.Factorization.Basic
    import Mathlib.Tactic.Common
and stop after the theorem equivalent (close the namespace afterwards).

publicForm gives the original Lean type. paperForm uses real probabilities,
events of arbitrary finite families, an integer maximum, p-adic valuations
and a probability-one event. The countable sample space is a choice of
witness. It is not a hypothesis on a probability space supplied by a user.

The variables may be chosen separately at each cutoff. Neither the
manuscript nor this check requires N to be independent of the Z family.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ArratiaStatementCheck

abbrev primes (n : ℕ) := (Finset.range (n+1)).filter Nat.Prime

theorem prime_index (n p : ℕ) : p ∈ primes n ↔ p.Prime ∧ p ≤ n := by
  simp only [primes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

theorem prime_interval (n : ℕ) : primes n = (Finset.Icc 2 n).filter Nat.Prime := by
  ext p
  rw [prime_index, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

/-- Truncated subtraction in ℕ gives exactly the positive part in ℤ. -/
theorem positive_part (a b : ℕ) : ((a - b : ℕ) : ℤ) = max ((a : ℤ) - b) 0 := by
  omega

/-- This equality checks the valuation, index set and positive part together. -/
theorem deficit_identity (n k : ℕ) (z : ℕ → ℕ) :
    ((∑ p ∈ primes n, (k.factorization p - z p) : ℕ) : ℤ) =
      ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
        max ((padicValNat p k : ℤ) - (z p : ℤ)) 0 := by
  rw [Nat.cast_sum,prime_interval]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [positive_part, Nat.factorization_def k (Finset.mem_filter.mp hp).2, Nat.padicValNat_def]

/-- The product M has exactly the prescribed exponent at every prime in range. -/
theorem exponent_of_product (n : ℕ) (z : ℕ → ℕ) {p : ℕ} (hp : p ∈ primes n) :
    (∏ q ∈ primes n, q ^ z q).factorization p = z p := by
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero (z q) ((prime_index n q).mp hq).1.ne_zero)]
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [((prime_index n p).mp hp).1.factorization_pow, Finsupp.single_eq_same]
  · intro q hq hne
    rw [((prime_index n q).mp hq).1.factorization_pow, Finsupp.single_apply, ite_eq_right hne.symm]

/-- Pointwise equivalence with the multiplier version. The witness is 1
when possible, and otherwise is the unique deficient prime. -/
theorem multiplier_iff {n k : ℕ} (hk : k ∈ Set.Icc 1 n) (z : ℕ → ℕ) :
    (∑ p ∈ primes n, (k.factorization p - z p)) ≤ 1 ↔
    ∃ P : ℕ, (P = 1 ∨ (P.Prime ∧ P ≤ n)) ∧
      (let M := ∏ q ∈ primes n, q ^ z q
       k ∣ M * P ∧ (k ∣ M → P = 1) ∧
       (¬ k ∣ M → P.Prime ∧ P ≤ n ∧
         ∀ p : ℕ, p.Prime → p ≤ n → (z p < padicValNat p k ↔ p = P))) := by
  let M := ∏ q ∈ primes n, q ^ z q
  let d := fun p => k.factorization p - z p
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk.1
  have hm : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
    pow_ne_zero _ ((prime_index n q).mp hq).1.ne_zero
  have hz (p : ℕ) (hp : p ∈ primes n) : M.factorization p = z p :=
    exponent_of_product n z hp
  have outside (p : ℕ) (hp : p ∉ primes n) : k.factorization p = 0 := by
    by_cases h : p.Prime
    · exact Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hk.2
        (lt_of_not_ge fun hle => hp ((prime_index n p).mpr ⟨h,hle⟩)))
    exact Nat.factorization_eq_zero_of_not_prime _ h
  constructor
  · intro hsum
    by_cases hd : k ∣ M
    · exact ⟨1,.inl rfl,by simpa using hd,fun _ => rfl,fun h => (h hd).elim⟩
    have hpos : ∃ p ∈ primes n, 0 < d p := by
      by_contra! h
      apply hd
      apply (Nat.factorization_le_iff_dvd hk0 hm).mp
      intro p
      by_cases hp : p ∈ primes n
      · rw [hz p hp]
        exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (h p hp))
      rw [outside p hp]
      exact Nat.zero_le _
    obtain ⟨P,hP,hdef⟩ := hpos
    obtain ⟨hp,hpn⟩ := (prime_index n P).mp hP
    change (∑ p ∈ primes n, d p) ≤ 1 at hsum
    have he := Finset.add_sum_erase (primes n) d hP
    have h1 : d P = 1 := by omega
    have he0 : (∑ p ∈ (primes n).erase P, d p) = 0 := by omega
    have hrest (p : ℕ) (h : p ≠ P) : k.factorization p ≤ M.factorization p := by
      by_cases hq : p ∈ primes n
      · rw [hz p hq]
        apply Nat.sub_eq_zero_iff_le.mp
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := d)
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨h,hq⟩)).trans_eq he0)
      rw [outside p hq]
      exact Nat.zero_le _
    refine ⟨P, .inr ⟨hp,hpn⟩, ?_, fun h => (hd h).elim,fun _ => ⟨hp,hpn,?_⟩⟩
    · apply (Nat.factorization_le_iff_dvd hk0 (mul_ne_zero hm hp.ne_zero)).mp
      intro p
      rw [Nat.factorization_mul hm hp.ne_zero, add_apply]
      by_cases h : p = P
      · subst p
        rw [hz P hP,hp.factorization_self]
        change k.factorization P - z P = 1 at h1
        omega
      exact (hrest p h).trans (Nat.le_add_right _ _)
    · intro p hpr hle
      rw [Nat.padicValNat_def, ← Nat.factorization_def k hpr]
      constructor
      · intro hlt
        by_contra hne
        have hh := hrest p hne
        rw [hz p ((prime_index n p).mpr ⟨hpr,hle⟩)] at hh
        exact hlt.not_ge hh
      · rintro rfl
        unfold d at hdef
        omega
  · rintro ⟨P,hP,hdiv,_⟩
    have hp0 : P ≠ 0 := by
      rcases hP with h|h
      · exact h.symm ▸ Nat.one_ne_zero
      exact h.1.ne_zero
    have hfac := (Nat.factorization_le_iff_dvd hk0 (mul_ne_zero hm hp0)).mpr hdiv
    have hle (p : ℕ) (h : p ∈ primes n) :
        k.factorization p - z p ≤ (if p = P then 1 else 0) := by
      have hh := hfac p
      rw [Nat.factorization_mul hm hp0, add_apply, hz p h] at hh
      rcases hP with rfl|⟨hp,_⟩
      · simp at hh
        exact (Nat.sub_eq_zero_of_le hh).le.trans (Nat.zero_le _)
      rw [hp.factorization, Finsupp.single_apply] at hh
      omega
    exact (Finset.sum_le_sum hle).trans (by simp; split <;> omega)

/-- Exact target type of the public Lean declaration, with n fixed. -/
def publicForm (n : ℕ) : Prop :=
    ∃ (μ : Measure (ℕ × ℕ)) (N : ℕ × ℕ → ℕ) (Z : ℕ → ℕ × ℕ → ℕ),
      IsProbabilityMeasure μ ∧ Measurable N ∧ (∀ p, Measurable (Z p)) ∧
      (∀ k : ℕ, μ {ω | N ω = k} = if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ∧
      iIndepFun (fun p : {p : ℕ // p.Prime ∧ p ≤ n} => Z p.val) μ ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ∀ a : ℕ, μ {ω | a ≤ Z p ω} = ((p : ℝ≥0∞) ^ a)⁻¹) ∧
      ∀ᵐ ω ∂μ, (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
        ((N ω).factorization p - Z p ω)) ≤ 1

/-- The manuscript's first theorem in expanded form. Both formulations
hold on one event of probability one. The target and multiplier even have
the required ranges at every sample point. -/
def paperForm (n : ℕ) : Prop :=
    ∃ (μ : Measure (ℕ × ℕ)) (N : ℕ × ℕ → ℕ) (Z : ℕ → ℕ × ℕ → ℕ)
        (P : ℕ × ℕ → ℕ),
      IsProbabilityMeasure μ ∧ Measurable N ∧ (∀ p, Measurable (Z p)) ∧ Measurable P ∧
      (∀ ω, N ω ∈ Set.Icc 1 n) ∧
      (∀ k : ℕ, μ.real {ω | N ω = k} = if k ∈ Set.Icc 1 n then 1 / (n : ℝ) else 0) ∧
      (∀ (S : Finset {p : ℕ // p.Prime ∧ p ≤ n})
         (A : {p : ℕ // p.Prime ∧ p ≤ n} → Set ℕ),
        μ.real (⋂ p ∈ S, Z p.val ⁻¹' A p) =
          ∏ p ∈ S, μ.real (Z p.val ⁻¹' A p)) ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ∀ a : ℕ,
        μ.real {ω | Z p ω ≥ a} = 1 / (p : ℝ)^a) ∧
      (∀ ω, P ω = 1 ∨ ((P ω).Prime ∧ P ω ≤ n)) ∧
      μ {ω |
        (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          max ((padicValNat p (N ω) : ℤ) - (Z p ω : ℤ)) 0) ≤ 1 ∧
        (let M := ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ^ Z p ω
         N ω ∣ M * P ω ∧ (N ω ∣ M → P ω = 1) ∧
         (¬ N ω ∣ M → (P ω).Prime ∧ P ω ≤ n ∧
           ∀ p : ℕ, p.Prime → p ≤ n → (Z p ω < padicValNat p (N ω) ↔ p = P ω)))} = 1

/-- Translate the Lean statement without invoking its proof. -/
theorem forward (n : ℕ) (hn : 1 ≤ n) (hpublic : publicForm n) : paperForm n := by
  classical
  obtain ⟨μ,X,Z,hμ,_,hZ,hX,hi,ht,hd⟩ := hpublic
  let : IsProbabilityMeasure μ := hμ
  -- Off the interval the law assigns mass zero to each singleton.
  have hgood : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 1 n := by
    rw [ae_iff_of_countable]
    intro ω hω
    by_contra hout
    have hzero : μ {v | X v = X ω} = 0 := by
      rw [hX,ite_eq_right (show ¬(1 ≤ X ω ∧ X ω ≤ n) from hout)]
    exact hω (measure_mono_null (show {ω} ⊆ {v | X v = X ω} from Set.singleton_subset_iff.mpr rfl) hzero)
  -- Modify only null samples so that N lands in [1,n] everywhere.
  let N := fun ω => if X ω ∈ Set.Icc 1 n then X ω else 1
  have hN (ω) : N ω ∈ Set.Icc 1 n := by
    unfold N
    split
    · assumption
    exact ⟨le_rfl,hn⟩
  have heq : ∀ᵐ ω ∂μ, N ω = X ω := hgood.mono fun _ h => ite_eq_left h
  let good (ω : ℕ × ℕ) := (∑ p ∈ primes n, ((N ω).factorization p - Z p ω)) ≤ 1
  have hdef : ∀ᵐ ω ∂μ, good ω := by
    filter_upwards [heq, hd] with ω he h
    unfold good
    rwa [he]
  have select (ω : ℕ × ℕ) :
      ∃ u : ℕ, (u = 1 ∨ (u.Prime ∧ u ≤ n)) ∧
        (good ω →
          let M := ∏ q ∈ primes n, q ^ Z q ω
          N ω ∣ M * u ∧ (N ω ∣ M → u = 1) ∧
          (¬ N ω ∣ M → u.Prime ∧ u ≤ n ∧
            ∀ p : ℕ, p.Prime → p ≤ n → (Z p ω < padicValNat p (N ω) ↔ p = u))) := by
    by_cases h : good ω
    · obtain ⟨u,hu,hm⟩ := (multiplier_iff (hN ω) (fun p => Z p ω)).mp h
      exact ⟨u,hu,fun _ => hm⟩
    exact ⟨1,.inl rfl,fun h' => (h h').elim⟩
  choose P hP hchoice using select
  refine ⟨μ,N,Z,P,hμ,measurable_of_countable _,hZ,measurable_of_countable _,hN,
    ?_,?_,?_,hP,?_⟩
  · intro k
    have hNk : μ {ω | N ω = k} = μ {ω | X ω = k} := by
      apply measure_congr
      filter_upwards [heq] with ω h
      rw [h]
    rw [measureReal_def,hNk,hX]
    simp only [Set.mem_Icc,apply_ite ENNReal.toReal,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      ENNReal.toReal_zero,one_div]
  · intro S A
    have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) S
      (sets := A) (fun _ _ => MeasurableSet.of_discrete)
    simpa only [measureReal_def, ENNReal.toReal_prod] using congrArg ENNReal.toReal h
  · intro p hp hpn a
    change (μ {ω | a ≤ Z p ω}).toReal = _
    rw [ht p hp hpn a,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,one_div]
  · apply (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mp
    apply ae_iff.mp
    filter_upwards [hdef] with ω hω
    refine ⟨?_,?_⟩
    · rw [← deficit_identity n (N ω) (fun p => Z p ω)]
      exact_mod_cast hω
    · rw [← prime_interval]
      exact hchoice ω hω

/-- In the reverse direction, the real probabilities determine the
original measure values, since all measures and products are finite. -/
theorem backward (n : ℕ) (hn : 1 ≤ n) (hpaper : paperForm n) : publicForm n := by
  obtain ⟨μ,N,Z,P,hμ,hN,hZ,_,_,hX,hi,ht,_,hgood⟩ := hpaper
  let : IsProbabilityMeasure μ := hμ
  refine ⟨μ,N,Z,hμ,hN,hZ,?_,?_,?_,?_⟩
  · intro k
    have hne : (if 1 ≤ k ∧ k ≤ n then (n : ℝ≥0∞)⁻¹ else 0) ≠ ⊤ := by
      split
      · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.ne_of_gt hn))
      exact ENNReal.zero_ne_top
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hne).mp
    simpa only [measureReal_def,Set.mem_Icc,one_div,apply_ite ENNReal.toReal,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_zero] using hX k
  · apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S A _
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _))).mp
    simpa only [measureReal_def,ENNReal.toReal_prod] using hi S A
  · intro p hp hpn a
    have hne : ((p : ℝ≥0∞)^a)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hne).mp
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← one_div]
    exact ht p hp hpn a
  · have hnull := (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr hgood
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro ω hbad hω
    apply hbad
    have h := hω.1
    rw [← deficit_identity n (N ω) (fun p => Z p ω)] at h
    exact_mod_cast h

/-- The two existence assertions are equivalent at any positive cutoff.
Both translations use only standard mathematics and their explicit inputs. -/
theorem equivalent (n : ℕ) (hn : 1 ≤ n) : publicForm n ↔ paperForm n :=
  ⟨forward n hn, backward n hn⟩

/-- The only application of the project result. -/
theorem manuscript (n : ℕ) (hn : 1 ≤ n) : paperForm n :=
  (equivalent n hn).mp (Arratia.arratia_one_prime n hn)

#print axioms Arratia.arratia_one_prime
#print axioms deficit_identity
#print axioms multiplier_iff
#print axioms equivalent
#print axioms manuscript

/- Compare the full elaborated public type, including the quantifier
on n and its positivity hypothesis. This command checks definitional
equality. No inference from logical equivalence is involved here. -/
open Lean Elab Command in
run_cmd liftTermElabM do
  let info ← getConstInfo ``Arratia.arratia_one_prime
  let expected ← Lean.Elab.Term.elabType (← `(∀ n : ℕ, 0 < n → publicForm n))
  unless ← Meta.isDefEq info.type expected do
    throwError "The declared type differs from publicForm"
  let env ← getEnv
  for c in info.type.getUsedConstantsAsSet do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`Arratia).isPrefixOf mod then
      throwError "The statement refers to a project constant {c}"
  logInfo "PASS  The full declared type agrees with publicForm by definitional equality."
  logInfo "PASS  No constant in the public statement originates in an Arratia module."

end ArratiaStatementCheck
