module

public import Arratia.Arithmetic

@[expose] public section

/-!
# A finite Selberg sieve with bounded total remainder

The cutoff `z` in this proof is the cutoff for a single divisor. We use
centered divisibility indicators to construct the Selberg square. Its
second moment over a complete period is its value on the surviving
integers. Each individual divisor coefficient is bounded by this same
value. Bounding the remainder before grouping ordered pairs by their lcm
costs at most `z²`, with no extra factor from a divisor sum.
-/

namespace Arratia.Selberg

open Arithmetic Finset
noncomputable section

/-- The divisibility indicator. -/
def ind (d : ℕ) : ℕ → ℝ := fun m => if d ∣ m then 1 else 0

def beta (q : ℕ) : ℝ := ((q : ℝ) - 1)⁻¹

/-- On a complete period, the mean of this function is zero and its
second moment is `beta q`. -/
def centered (q : ℕ) : ℕ → ℝ :=
  beta q • (1 : ℕ → ℝ) - (1 + beta q) • ind q

/-- Sum of products of the centered factors over subsets whose product
is at most `z`. -/
def weight : List ℕ → ℝ → ℕ → ℝ
  | [], z => if 1 ≤ z then 1 else 0
  | q :: ps, z => weight ps z + centered q * weight ps (z / q)

/-- Value of the weight off the forbidden residue classes. -/
def denom : List ℕ → ℝ → ℝ
  | [], z => if 1 ≤ z then 1 else 0
  | q :: ps, z => denom ps z + beta q * denom ps (z / q)

def good (ps : List ℕ) : Prop := ps.Nodup ∧ ∀ q ∈ ps, Nat.Prime q

theorem good_cons {q : ℕ} {ps : List ℕ} (hg : good (q :: ps)) :
    q.Prime ∧ q ∉ ps ∧ good ps := by
  obtain ⟨hnd,hpr⟩ := hg
  rw [List.nodup_cons] at hnd
  exact ⟨hpr q (by simp), hnd.1, hnd.2, fun r hr => hpr r (by simp [hr])⟩

theorem product_pos {ps : List ℕ} (hg : good ps) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨hp, _, hs⟩ := good_cons hg
    exact Nat.mul_pos hp.pos (ih hs)

theorem coprime_prod {q : ℕ} {ps : List ℕ} (hg : good (q :: ps)) :
    q.Coprime ps.prod := by
  obtain ⟨hp, hn, hs⟩ := good_cons hg
  apply hp.coprime_iff_not_dvd.mpr
  clear hg
  induction ps with
  | nil => exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  | cons r ps ih =>
    obtain ⟨hr, _, hps⟩ := good_cons hs
    rw [List.prod_cons, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hr]
    exact not_or_intro (fun heq => hn (by simp [heq]))
      (ih (fun hm => hn (by simp [hm])) hps)

theorem beta_pos {q : ℕ} (hp : q.Prime) : 0 < beta q := by
  exact inv_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.one_lt))

theorem beta_mul {q : ℕ} (hp : q.Prime) : beta q * (q : ℝ) = 1 + beta q := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast hp.one_lt
  have h := inv_mul_cancel₀ (sub_ne_zero.mpr hq.ne')
  unfold beta
  linarith

theorem denom_nonneg {ps : List ℕ} (hg : good ps) (z : ℝ) : 0 ≤ denom ps z := by
  induction ps generalizing z with
  | nil => simp only [denom]; split <;> norm_num
  | cons q ps ih =>
    obtain ⟨hp, _, hs⟩ := good_cons hg
    exact add_nonneg (ih hs z) (mul_nonneg (beta_pos hp).le (ih hs _))

theorem denom_ge_one {ps : List ℕ} (hg : good ps) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ denom ps z := by
  induction ps with
  | nil => simp [denom, hz]
  | cons q ps ih =>
    obtain ⟨hp, _, hs⟩ := good_cons hg
    exact (ih hs).trans (le_add_of_nonneg_right
      (mul_nonneg (beta_pos hp).le (denom_nonneg hs _)))

theorem denom_mono {ps : List ℕ} (hg : good ps) : Monotone (denom ps) := by
  induction ps with
  | nil =>
    intro z w hzw
    simp only [denom]
    split_ifs <;> linarith
  | cons q ps ih =>
    obtain ⟨hp, _, hs⟩ := good_cons hg
    intro z w hzw
    exact add_le_add (ih hs hzw) (mul_le_mul_of_nonneg_left
      (ih hs (div_le_div_of_nonneg_right hzw (Nat.cast_nonneg _))) (beta_pos hp).le)

theorem weight_survivor {ps : List ℕ} {m : ℕ}
    (hs : ∀ q ∈ ps, ¬q ∣ m) (z : ℝ) : weight ps z m = denom ps z := by
  induction ps generalizing z with
  | nil => simp only [weight, denom]; split <;> rfl
  | cons q ps ih =>
    have hq := hs q (by simp)
    have hrest : ∀ r ∈ ps, ¬r ∣ m := fun r hr => hs r (by simp [hr])
    simp [weight, denom, ih hrest, centered, ind, hq]

theorem ind_mul (d e : ℕ) : ind d * ind e = ind (Nat.lcm d e) := by
  funext m
  simp only [Pi.mul_apply, ind, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

theorem ind_mul_coprime {d e : ℕ} (hde : d.Coprime e) :
    ind d * ind e = ind (d * e) := by
  funext m
  simp only [Pi.mul_apply, ind]
  have hi : d * e ∣ m ↔ d ∣ m ∧ e ∣ m :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hde.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hi]
  split_ifs <;> simp_all

/-- The possible divisors of the sieve weight. -/
def supportSet (ps : List ℕ) (z : ℝ) : Finset ℕ :=
  (Icc 1 ⌊z⌋₊).filter (· ∣ ps.prod)

theorem supportSet_le {ps : List ℕ} {z : ℝ} (hz : 0 ≤ z) :
    ((supportSet ps z).card : ℝ) ≤ z := by
  have h : (supportSet ps z).card ≤ ⌊z⌋₊ := by
    apply (card_filter_le _ _).trans
    simp
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)

theorem supportSet_step {ps : List ℕ} {q : ℕ} (hg : good (q :: ps)) {z : ℝ} (hz : 0 ≤ z) :
    (supportSet ps z).card + (supportSet ps (z / q)).card ≤
      (supportSet (q :: ps) z).card := by
  have hq := (good_cons hg).1
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hcop := coprime_prod hg
  let s := supportSet ps z
  let t := supportSet ps (z / q)
  have hd : Disjoint s (t.image (q * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb
    exact hq.coprime_iff_not_dvd.mp hcop
      (dvd_of_mul_right_dvd (Finset.mem_filter.mp ha).2)
  have hinj : Set.InjOn (q * ·) (↑t : Set ℕ) := fun _ _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left hq.pos h
  have hu : s ∪ (t.image (q * ·)) ⊆ supportSet (q :: ps) z := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨ham, had⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨ham, by rw [List.prod_cons]; exact dvd_mul_of_dvd_right had _⟩
    · obtain ⟨d, hm, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hdm, hdd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hdm
      have hdz := (Nat.le_floor_iff (div_nonneg hz hqp.le)).mp hd2
      have hqd := (le_div_iff₀ hqp).mp hdz
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq.pos hd1, ?_⟩, ?_⟩
      · apply Nat.le_floor
        rw [Nat.cast_mul, mul_comm]
        exact hqd
      · rw [List.prod_cons]
        exact Nat.mul_dvd_mul (dvd_refl q) hdd
  have hc := Finset.card_le_card hu
  rw [card_union_of_disjoint hd, card_image_of_injOn hinj] at hc
  exact hc


abbrev Functional := (ℕ → ℝ) →ₗ[ℝ] ℝ

def twist (L : Functional) (g : ℕ → ℝ) : Functional :=
  L.comp (LinearMap.mul ℝ (ℕ → ℝ) g)

@[simp] theorem twist_apply (L : Functional) (g f : ℕ → ℝ) :
    twist L g f = L (g * f) := rfl

theorem supportSet_mono (ps : List ℕ) : Monotone (supportSet ps) := by
  intro z w hzw a ha
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.floor_mono hzw)⟩, hd⟩

theorem weight_step (q : ℕ) (ps : List ℕ) (z : ℝ) :
    weight (q :: ps) z = weight ps z + beta q • weight ps (z / q) -
      (1 + beta q) • (ind q * weight ps (z / q)) := by
  rw [weight, centered, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  exact (add_sub_assoc _ _ _).symm

theorem majorant_step {A B a b β E : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hA : 0 ≤ B) (hAB : B ≤ A) (hab : b ≤ a) :
    A * a * E + β * (B * b * E) + (1 + β) * (B * b * E) ≤
      (A + β * B) * (a + b) * E := by
  have h₁ := mul_le_mul_of_nonneg_right hAB (mul_nonneg hb hE)
  have h₂ := mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_nonneg hβ hA) hE)
  linarith only [h₁, h₂]

/-- Linear form of the absolute coefficient bound. Each of the possible
divisors contributes at most the denominator times the individual error. -/
theorem weight_bound {ps : List ℕ} (hg : good ps) {z : ℝ} (hz : 0 ≤ z)
    {L : Functional} {E : ℝ} (hE : 0 ≤ E)
    (hL : ∀ d : ℕ, d ∣ ps.prod → |L (ind d)| ≤ E) :
    |L (weight ps z)| ≤ denom ps z * (supportSet ps z).card * E := by
  induction ps generalizing z L with
  | nil =>
    simp only [weight, denom]
    split
    next hz1 =>
      have h1 : ind 1 = 1 := by ext m; simp [ind]
      have hcard : (supportSet [] z).card = 1 := by
        have hfloor := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ z by simpa using hz1)
        have heq : supportSet [] z = {1} := by
          ext d
          simp only [supportSet, mem_filter, mem_Icc, List.prod_nil, Nat.dvd_one,
            mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst d; exact ⟨⟨le_rfl, hfloor⟩, rfl⟩⟩
        simp [heq]
      simpa only [h1, hcard, Nat.cast_one, mul_one, one_mul] using hL 1 (one_dvd _)
    next => simp
  | cons q ps ih =>
    obtain ⟨hp, _, hs⟩ := good_cons hg
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_lt.le
    have hβ := (beta_pos hp).le
    have hzq := div_le_self hz hq
    have hzq0 := div_nonneg hz (Nat.cast_nonneg q)
    have h₀ : ∀ d : ℕ, d ∣ ps.prod → |L (ind d)| ≤ E :=
      fun d hd => hL d (by rw [List.prod_cons]; exact dvd_mul_of_dvd_right hd _)
    have h₁ : ∀ d : ℕ, d ∣ ps.prod → |twist L (ind q) (ind d)| ≤ E := by
      intro d hd
      rw [twist_apply, ind_mul_coprime ((coprime_prod hg).of_dvd_right hd)]
      exact hL (q * d) (by rw [List.prod_cons]; exact Nat.mul_dvd_mul (dvd_refl q) hd)
    have hLN := ih hs hz h₀
    have hLS := ih hs hzq0 h₀
    have hLT := ih hs hzq0 h₁
    rw [twist_apply] at hLT
    have hmono := Nat.cast_le (α := ℝ) |>.mpr
      (Finset.card_le_card (supportSet_mono ps hzq))
    have hstep : ((supportSet ps z).card : ℝ) + (supportSet ps (z/q)).card ≤
        (supportSet (q :: ps) z).card := by exact_mod_cast supportSet_step hg hz
    rw [weight_step, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (add_nonneg zero_le_one hβ)]
    apply (add_le_add (add_le_add hLN (mul_le_mul_of_nonneg_left hLS hβ))
      (mul_le_mul_of_nonneg_left hLT (add_nonneg zero_le_one hβ))).trans
    apply (majorant_step (Nat.cast_nonneg _) hβ hE
      (denom_nonneg hs _) (denom_mono hs hzq) hmono).trans
    rw [← denom]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hstep (denom_nonneg hg _)) hE

theorem weight_product_bound {ps : List ℕ} (hg : good ps) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) {L : Functional} {E : ℝ} (hE : 0 ≤ E)
    (hL : ∀ d : ℕ, d ∣ ps.prod → |L (ind d)| ≤ E) :
    |L (weight ps z * weight ps w)| ≤
      denom ps w * (supportSet ps w).card * (denom ps z * (supportSet ps z).card * E) := by
  change |twist L (weight ps z) (weight ps w)| ≤ _
  have hnn := denom_nonneg hg z
  apply weight_bound hg hw (by positivity)
  intro d hd
  rw [twist_apply, mul_comm]
  change |twist L (ind d) (weight ps z)| ≤ _
  apply weight_bound hg hz hE
  intro e he
  rw [twist_apply, ind_mul]
  exact hL _ (Nat.lcm_dvd hd he)


/-- Summation over the positive integers through a real endpoint. -/
def sumUp (y : ℝ) : Functional where
  toFun f := ∑ m ∈ Icc 1 ⌊y⌋₊, f m
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by simp [Finset.mul_sum]

theorem sumUp_ind {y : ℝ} (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
    sumUp y (ind d) = (⌊y / d⌋₊ : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  change (∑ m ∈ Icc 1 ⌊y⌋₊, if d ∣ m then (1 : ℝ) else 0) = _
  rw [Finset.sum_boole, Nat.cast_inj]
  have hq : (Icc 1 ⌊y / d⌋₊).card = ⌊y / d⌋₊ := by simp
  refine Eq.trans ?_ hq
  symm
  apply Finset.card_bij (fun a _ => a * d)
  · intro a ha
    obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha1 hd, ?_⟩, dvd_mul_left _ _⟩
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (le_div_iff₀ hdR).mp ((Nat.le_floor_iff (div_nonneg hy hdR.le)).mp ha2)
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hd hab
  · intro m hm
    obtain ⟨hmr, hmd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hmr
    obtain ⟨a, rfl⟩ := hmd
    refine ⟨a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_comm _ _⟩
    · by_contra! h
      have : a = 0 := by omega
      simp [this] at hm1
    · apply Nat.le_floor
      apply (le_div_iff₀ hdR).mpr
      rw [mul_comm, ← Nat.cast_mul]
      exact (Nat.le_floor_iff hy).mp hm2

theorem sumUp_period {P d : ℕ} (hP : 0 < P) (hd : d ∣ P) :
    sumUp P (ind d) = (P : ℝ) / d := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hP
  rw [sumUp_ind (Nat.cast_nonneg _) hdpos]
  have hdeq : (P : ℝ) / d = ((P / d : ℕ) : ℝ) := by
    apply (div_eq_iff (by exact_mod_cast hdpos.ne' : (d : ℝ) ≠ 0)).mpr
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [hdeq, Nat.floor_natCast]

theorem center_mean_zero {q P : ℕ} {ps : List ℕ} (hg : good (q :: ps))
    (hP : 0 < P) (hm : (q :: ps).prod ∣ P) {d : ℕ} (hd : d ∣ ps.prod) :
    sumUp P (centered q * ind d) = 0 := by
  have hp := (good_cons hg).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hqd : q * d ∣ P :=
    dvd_trans (Nat.mul_dvd_mul (dvd_refl q) hd) (by simpa using hm)
  have hdP : d ∣ P := dvd_of_mul_left_dvd hqd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hdP hP
  rw [centered, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    ind_mul_coprime ((coprime_prod hg).of_dvd_right hd), map_sub,
    map_smul, map_smul, sumUp_period hP hdP, sumUp_period hP hqd,
    smul_eq_mul, smul_eq_mul, ← beta_mul hp, Nat.cast_mul]
  field_simp
  ring

theorem center_orthogonal {q P : ℕ} {ps : List ℕ} (hg : good (q :: ps))
    (hP : 0 < P) (hm : (q :: ps).prod ∣ P) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    sumUp P (centered q * (weight ps z * weight ps w)) = 0 := by
  have hL : ∀ d : ℕ, d ∣ ps.prod → |twist (sumUp P) (centered q) (ind d)| ≤ 0 := by
    intro d hd
    rw [twist_apply, center_mean_zero hg hP hm hd, abs_zero]
  have := weight_product_bound (good_cons hg).2.2 hz hw le_rfl hL
  simpa [twist_apply] using this

theorem centered_square (q : ℕ) :
    centered q * centered q =
      beta q • (1 : ℕ → ℝ) + (beta q - 1) • centered q := by
  ext m
  simp only [Pi.mul_apply, Pi.add_apply, centered, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, ind]
  split <;> ring

theorem square_expansion (q : ℕ) (f g : ℕ → ℝ) :
    (f + centered q * g) * (f + centered q * g) =
      f * f + (centered q * (f * g) + centered q * (f * g)) +
      (beta q • (g * g) + (beta q - 1) • (centered q * (g * g))) := by
  calc
    _ = f * f + (centered q * (f * g) + centered q * (f * g)) +
        (centered q * centered q) * (g * g) := by ring
    _ = _ := by rw [centered_square, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- The complete-period second moment is the denominator. -/
theorem weight_second_moment {ps : List ℕ} (hg : good ps) {z : ℝ} (hz : 0 ≤ z)
    {P : ℕ} (hP : 0 < P) (hm : ps.prod ∣ P) :
    sumUp P (weight ps z * weight ps z) = P * denom ps z := by
  induction ps generalizing z with
  | nil =>
    simp only [weight, denom]
    split
    · have h1 : ind 1 = 1 := by ext m; simp [ind]
      simpa [h1] using sumUp_period hP (one_dvd P)
    · simp
  | cons q ps ih =>
    have hs := (good_cons hg).2.2
    have hm' : ps.prod ∣ P := dvd_of_mul_left_dvd (show q * ps.prod ∣ P by simpa using hm)
    have hzq := div_nonneg hz (Nat.cast_nonneg q)
    rw [weight, square_expansion, map_add, map_add, map_add, map_add, map_smul, map_smul,
      center_orthogonal hg hP hm hz hzq, center_orthogonal hg hP hm hzq hzq, ih hs hz hm',
      ih hs hzq hm', denom, smul_eq_mul, smul_eq_mul]
    ring


/-- The discrepancy of a partial interval from its full-period prediction. -/
def discrepancy (y : ℝ) (P : ℕ) : Functional :=
  sumUp y - (y / P) • sumUp P

theorem discrepancy_apply (y : ℝ) (P : ℕ) (f : ℕ → ℝ) :
    discrepancy y P f = sumUp y f - y / P * sumUp P f := rfl

theorem discrepancy_ind {P : ℕ} {y : ℝ} (hy : 0 ≤ y) (hP : 0 < P) {d : ℕ} (hd : d ∣ P) :
    |discrepancy y P (ind d)| ≤ 1 := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hP
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have heq : y / P * (P / (d : ℝ)) = y / d := by field_simp
  rw [discrepancy_apply, sumUp_ind hy hdpos, sumUp_period hP hd, heq, abs_le]
  constructor
  · linarith [Nat.lt_floor_add_one (y / d)]
  · linarith [Nat.floor_le (div_nonneg hy hdR.le)]

theorem weight_sum_upper {ps : List ℕ} (hg : good ps) {z y : ℝ}
    (hz : 0 ≤ z) (hy : 0 ≤ y) :
    sumUp y (weight ps z * weight ps z) ≤
      y * denom ps z + z ^ 2 * denom ps z ^ 2 := by
  have hP := product_pos hg
  have hPR : (0 : ℝ) < ps.prod := by exact_mod_cast hP
  have hL : ∀ d : ℕ, d ∣ ps.prod → |discrepancy y ps.prod (ind d)| ≤ 1 :=
    fun _ hd => discrepancy_ind hy hP hd
  have h := weight_product_bound hg hz hz zero_le_one hL
  rw [discrepancy_apply, weight_second_moment hg hz hP (dvd_refl _),
    ← mul_assoc, div_mul_cancel₀ y hPR.ne'] at h
  have hupper := (le_abs_self _).trans h
  have hcard := supportSet_le (ps := ps) hz
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (denom ps z))
  linarith only [hupper, hm]

theorem primes_good (p : ℕ) : good (primesBelow p).toList := by
  refine ⟨Finset.nodup_toList _, fun q hq => ?_⟩
  exact (mem_primesBelow.mp (Finset.mem_toList.mp hq)).2

theorem rough_weight_lower (p : ℕ) (y z : ℝ) :
    (roughCount p y : ℝ) * denom (primesBelow p).toList z ^ 2 ≤
      sumUp y (weight (primesBelow p).toList z * weight (primesBelow p).toList z) := by
  let ps := (primesBelow p).toList
  change (((Icc 1 ⌊y⌋₊).filter (Rough p)).card : ℝ) * denom ps z ^ 2 ≤
    ∑ m ∈ Icc 1 ⌊y⌋₊, weight ps z m * weight ps z m
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply Finset.sum_le_sum
  intro m _hm
  split
  next h =>
    have hs : ∀ q ∈ ps, ¬q ∣ m := fun q hq => h q (Finset.mem_toList.mp hq)
    rw [weight_survivor hs, sq]
  next => exact mul_self_nonneg _

/-- The finite sieve bound with no analytic input. The coefficient estimate
bounds the remainder by the number of ordered pairs of divisors at most
`z`. The same argument works for every real endpoint `y ≥ 0`. -/
theorem roughCount_selberg (p : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hz : 1 ≤ z) :
    (roughCount p y : ℝ) ≤ y / denom (primesBelow p).toList z + z ^ 2 := by
  have hge := denom_ge_one (primes_good p) hz
  let d := denom (primesBelow p).toList z
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one hge
  have h := (rough_weight_lower p y z).trans
    (weight_sum_upper (primes_good p) (zero_le_one.trans hz) hy)
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  convert h using 1
  change (y / d + z ^ 2) * d ^ 2 = y * d + z ^ 2 * d ^ 2
  field_simp

/-- Exponential form for the positive real power used in the Rankin bound. -/
def power (z t : ℝ) := Real.exp (t * Real.log z)

def survival (ps : List ℕ) : ℝ :=
  (ps.map (fun q : ℕ => (1 : ℝ) - (q : ℝ)⁻¹)).prod

def moment (ps : List ℕ) (t : ℝ) : ℝ :=
  (ps.map (fun q : ℕ => (1 : ℝ) + (power q t - 1) / q)).prod

theorem rankin_step {q : ℕ} (hp : Nat.Prime q) {A B V M W T : ℝ}
    (h₀ : 1 - W * M ≤ A * V)
    (h₁ : 1 - W * T * M ≤ B * V) :
    1 - W * ((1 + (T - 1) / (q : ℝ)) * M) ≤
      (A + beta q * B) * ((1 - (q : ℝ)⁻¹) * V) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  have hsub := sub_pos.mpr hq
  have hb : beta q * (1 - (q : ℝ)⁻¹) = (q : ℝ)⁻¹ := by
    unfold beta
    field_simp
  have hpos : 0 ≤ 1 - (q : ℝ)⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ hq0).mpr hq.le)
  have ha := mul_le_mul_of_nonneg_left h₀ hpos
  have hc := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hq0.le)
  calc
    _ = (1 - (q : ℝ)⁻¹) * (1 - W * M) + (q : ℝ)⁻¹ * (1 - W * T * M) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ _ := (add_le_add ha hc).trans (le_of_eq (by
      calc
        _ = A * ((1 - (q : ℝ)⁻¹) * V) + beta q * (1 - (q : ℝ)⁻¹) * B * V := by
          rw [hb]
          ring
        _ = _ := by ring))

/-- Rankin's denominator estimate follows by splitting the divisor
cutoff according to whether the first prime is selected. -/
theorem rankin {ps : List ℕ} (hg : good ps) {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    1 - power z (-t) * moment ps t ≤ denom ps z * survival ps := by
  induction ps generalizing z with
  | nil =>
    simp only [moment, survival, List.map_nil, List.prod_nil, mul_one, denom]
    split
    · linarith [show 0 < power z (-t) from Real.exp_pos _]
    next h =>
      have hx := Real.log_nonpos hz.le (le_of_not_ge h)
      have he := Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) hx)
      unfold power
      linarith
  | cons q ps ih =>
    obtain ⟨hp, _, hs⟩ := good_cons hg
    have hq : (0 : ℝ) < q := by exact_mod_cast hp.pos
    have heq : power (z / q) (-t) = power z (-t) * power q t := by
      unfold power
      rw [Real.log_div hz.ne' hq.ne', ← Real.exp_add]
      congr 1
      ring
    have h₁ := ih hs (div_pos hz hq)
    rw [heq] at h₁
    exact rankin_step hp (ih hs hz) h₁

/-- Explicit loss for the unpresieved prime set below `p`. -/
def loss (p : ℕ) (z t : ℝ) : ℝ :=
  power z (-t) * ∏ q ∈ primesBelow p, (1 + (power q t - 1) / q)

theorem survival_primes (p : ℕ) : survival (primesBelow p).toList = alpha p := by
  unfold survival alpha
  rw [← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

theorem rankin_primes (p : ℕ) {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    1 - loss p z t ≤ denom (primesBelow p).toList z * alpha p := by
  have h := rankin (primes_good p) hz ht
  rw [survival_primes, moment, ← List.prod_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset] at h
  exact h

/-- The explicit Rankin upper sieve, applicable at every prime threshold. -/
theorem roughCount_rankin (p : ℕ) {y z t : ℝ} (hy : 0 ≤ y) (hz : 1 ≤ z)
    (ht : 0 ≤ t) (hf : loss p z t < 1) :
    (roughCount p y : ℝ) ≤ y * alpha p / (1 - loss p z t) + z ^ 2 := by
  apply (roughCount_selberg p hy hz).trans
  apply add_le_add_left
  have hd := lt_of_lt_of_le zero_lt_one (denom_ge_one (primes_good p) hz)
  rw [div_le_div_iff₀ hd (sub_pos.mpr hf)]
  have h := mul_le_mul_of_nonneg_left (rankin_primes p (zero_lt_one.trans_le hz) ht) hy
  linarith only [h]


end
end Arratia.Selberg
