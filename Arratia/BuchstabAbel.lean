module

public import Arratia.Buchstab

@[expose] public section

/-!
# Abel summation with sharp control of the initial term

The hypothesis on F is the lower right rectangle estimate for its
increments. All sums are finite. No convention on the value of a
Stieltjes integral at a discontinuity is required.
-/

namespace Arratia.Buchstab
open Arithmetic Real SmallTail

noncomputable def beta : ℝ := 23/1000000000
noncomputable def B : ℝ := 1+beta

theorem B_pos : 0 < B := by norm_num [B,beta]

structure SharpTheta : Prop where
  upper : ∀ t : ℝ, 100000000 ≤ t → theta t ≤ B*t
  lower : ∀ t : ℝ, 100000000 ≤ t → t * (1-(1:ℝ)/5/(log t)^2) ≤ theta t

theorem theta_step {n : ℕ} (hn : n.Prime) :
    thetaBelow (n+1) = log n + thetaBelow n := by
  simp [thetaBelow, primesBelow_succ_of_prime hn]

theorem theta_skip {n : ℕ} (hn : ¬n.Prime) :
    thetaBelow (n+1) = thetaBelow n := by
  simp [thetaBelow,primesBelow_succ_of_not_prime hn]

theorem theta_pre_upper {t : ℝ} {k : ℕ} (hk : k ≤ ⌊t⌋₊ + 1) :
    thetaBelow k ≤ theta t := by
  unfold thetaBelow theta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    have hq' := mem_primesBelow.mp hq
    exact mem_primesUpTo.mpr ⟨by omega, hq'.2⟩
  · intro q hq _
    exact log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_le)

theorem theta_pre_lower {a : ℝ} (ha : 1 ≤ a) : theta a ≤ thetaBelow ⌈a⌉₊ + log a := by
  have hfl := Nat.floor_le (by linarith : 0 ≤ a)
  rcases hfl.eq_or_lt with h | h
  · have hc : ⌈a⌉₊ = ⌊a⌋₊ := by
      conv_lhs => rw [← h]
      exact Nat.ceil_natCast _
    have he : theta a = thetaBelow (⌊a⌋₊ + 1) := rfl
    rw [he,hc]
    by_cases hp : Nat.Prime ⌊a⌋₊
    · rw [theta_step hp,h,add_comm]
    · rw [theta_skip hp]
      exact le_add_of_nonneg_right (log_nonneg ha)
  · have hlt : ⌊a⌋₊ < ⌈a⌉₊ := Nat.lt_ceil.mpr h
    have hc : ⌈a⌉₊ = ⌊a⌋₊ + 1 := by have := Nat.ceil_le_floor_add_one a; omega
    rw [hc]
    exact le_add_of_nonneg_right (log_nonneg ha)

def GoodWeight (a b : ℝ) (f F : ℝ → ℝ) : Prop :=
  (∀ t, a ≤ t → t ≤ b → 0 ≤ f t) ∧
  (∀ u v, a ≤ u → u ≤ v → v ≤ b → f v ≤ f u) ∧
  (∀ u v, a ≤ u → u ≤ v → v ≤ b → (v-u)*f v ≤ F v - F u)

theorem abel_segment {a b : ℝ} {f F : ℝ → ℝ} (hw : GoodWeight a b f F)
    {u v D : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hD : D ≤ B*u) :
    (B*v-D)*f v ≤ (B*u-D)*f u + B*(F v - F u) := by
  have h₁ := mul_le_mul_of_nonneg_left (hw.2.1 u v hau huv hvb) (sub_nonneg.mpr hD)
  have h₂ := mul_le_mul_of_nonneg_left (hw.2.2 u v hau huv hvb) B_pos.le
  linarith

theorem abel_ind (H : SharpTheta) {a b : ℝ} (ha : 100000000 ≤ a)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hk : k ≤ ⌊t⌋₊+1) :
    (∑ q ∈ band ⌈a⌉₊ k, log q * f q) + (B*t - thetaBelow k)*f t ≤
      B*(F t - F a) + (B*a - thetaBelow ⌈a⌉₊)*f a := by
  induction k, hak using Nat.le_induction generalizing t with
  | base =>
    have hpre := (theta_pre_upper
      (Nat.ceil_le_floor_add_one a)).trans (H.upper a ha)
    rw [band_same,Finset.sum_empty,zero_add,add_comm (B*(_-_))]
    exact abel_segment hw le_rfl hat htb hpre
  | succ k hak ih =>
    by_cases hp : k.Prime
    · have hak' := Nat.ceil_le.mp hak
      have hkt : (k:ℝ) ≤ t := (Nat.le_floor_iff (by linarith : 0 ≤ t)).mp (by omega)
      have hpre : thetaBelow (k+1) ≤ B*k := by
        exact (theta_pre_upper (t:=(k:ℝ)) (by rw [Nat.floor_natCast])).trans
          (H.upper k (ha.trans hak'))
      have hnew := abel_segment hw hak' hkt htb hpre
      have hold := ih hak' (hkt.trans htb) (by rw [Nat.floor_natCast]; omega)
      rw [band_step hak hp,Finset.sum_insert (upper_not_mem _ _),theta_step hp]
      rw [theta_step hp] at hnew
      linarith only [hold,hnew]
    · rw [band_skip _ hp,theta_skip hp]
      exact ih hat htb (by omega)

theorem abel (H : SharpTheta) {a b : ℝ} (ha : 100000000 ≤ a) (hab : a ≤ b)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    (hk : k ≤ ⌊b⌋₊+1) :
    ∑ q ∈ band ⌈a⌉₊ k, log q * f q ≤
      B*(F b - F a) + (B*a - thetaBelow ⌈a⌉₊)*f a := by
  apply le_trans _ (abel_ind H ha hw hak hab le_rfl hk)
  have hpre := (theta_pre_upper (t:=b) hk).trans (H.upper b (ha.trans hab))
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpre) (hw.1 b hab le_rfl))

noncomputable def initialError (a : ℝ) := beta + (1:ℝ)/5/(log a)^2 + log a/a

theorem initialError_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ initialError a := by
  have h₀ : 0 < a := by linarith
  have hlog := log_nonneg ha
  unfold initialError beta
  positivity

theorem initial_bound (H : SharpTheta) {a : ℝ} (ha : 100000000 ≤ a) :
    B*a - thetaBelow ⌈a⌉₊ ≤ initialError a * a := by
  have h₁ := theta_pre_lower (by linarith : 1 ≤ a)
  have h₂ := H.lower a ha
  unfold initialError B
  rw [add_mul,add_mul _ (log a/a),div_mul_cancel₀ _ (show a ≠ 0 by linarith)]
  linarith

theorem abel_bound (H : SharpTheta) {a b : ℝ} (ha : 100000000 ≤ a) (hab : a ≤ b)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    (hk : k ≤ ⌊b⌋₊+1) :
    ∑ q ∈ band ⌈a⌉₊ k, log q * f q ≤
      B*(F b - F a) + initialError a * a * f a := by
  refine (abel H ha hab hw hak hk).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (initial_bound H ha) (hw.1 a le_rfl hab))

end Arratia.Buchstab
