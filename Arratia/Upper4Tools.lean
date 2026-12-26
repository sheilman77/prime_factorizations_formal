module

public import Arratia.BuchstabConstants

@[expose] public section

/-!
# An explicit prime-counting input for rough integers through the fourth power

In the estimate at the cube the negative term involving the prime count
at the square root is crucial. Retaining a lower and upper correction
of order 1/log x in the normalized prime count makes the cancellation
effective. All thresholds below are real, including jumps at primes.
-/

namespace Arratia.Upper4
open Arithmetic Real Buchstab

noncomputable def U : ℝ := 1014/1000
noncomputable def L : ℝ := 98/100
noncomputable def J : ℝ := 123/100
noncomputable def K : ℝ := 90/100
noncomputable def D : ℝ := 341/10000

/-- Input at every real argument from `t` onwards. The constants in the two
logarithmic corrections are intentionally different. -/
structure PrimeBounds (t : ℝ) : Prop where
  minimum : 216000 ≤ t
  thetaHi : ∀ {x : ℝ}, t ≤ x → theta x ≤ U*x
  thetaLo : ∀ {x : ℝ}, t ≤ x → L*x ≤ theta x
  piHi : ∀ {x : ℝ}, t ≤ x → (primeCount x:ℝ) ≤ x/log x * (U+J/log x)
  piLo : ∀ {x : ℝ}, t ≤ x → x/log x * (L+K/log x) ≤ (primeCount x:ℝ)

theorem U_pos : 0 < U := by norm_num [U]
theorem L_pos : 0 < L := by norm_num [L]
theorem J_pos : 0 < J := by norm_num [J]
theorem K_pos : 0 < K := by norm_num [K]
theorem D_pos : 0 < D := by norm_num [D]

theorem log_slope {x : ℝ} (hx : 216000 ≤ x) : 49/4 ≤ log x ∧ log x ≤ x/16000 := by
  have hh := LogBounds.partialSum_le_log (t:=8/5) (by norm_num) 4
  norm_num [LogBounds.partialSum,LogBounds.transform,LogBounds.term,Finset.sum_range_succ] at hh
  have hl := log_le_log (by norm_num : 0 < 8/5*(2:ℝ)^17)
    (by linarith : 8/5*(2:ℝ)^17 ≤ x)
  rw [log_mul (by norm_num) (by norm_num),log_pow] at hl
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/2^17)
  rw [log_div (by linarith) (by positivity),log_pow] at h
  norm_num at h hl
  exact ⟨by linarith only [hh,hl,LogBounds.log_two_bounds.1],
    by linarith only [h,hx,LogBounds.log_two_bounds.2]⟩

theorem log_min {x : ℝ} (hx : 216000 ≤ x) : 0 < log x := log_pos (by linarith)

theorem inv_log {x : ℝ} (hx : 216000 ≤ x) : 1/log x ≤ 4/49 := by
  rw [div_le_iff₀ (log_min hx)]
  linarith only [(log_slope hx).1]

/-- Abel summation starts just before a possible jump of θ. Allowing for
one jump of size log z increases U − L from 0.034 to at most 0.0341. -/
theorem discrepancy {t z : ℝ} (H : PrimeBounds t) (hz : t ≤ z) :
    U*z - thetaBelow ⌈z⌉₊ ≤ D*z := by
  have hz' := H.minimum.trans hz
  have h := H.thetaLo hz
  unfold L at h
  unfold U D
  linarith only [h,theta_pre_lower (by linarith : 1 ≤ z), (log_slope hz').2, hz']

theorem segment {a b : ℝ} {f F : ℝ → ℝ} (hw : GoodWeight a b f F)
    {u v d : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hd : d ≤ U*u) :
    (U*v-d)*f v ≤ (U*u-d)*f u + U*(F v - F u) := by
  have h₁ := mul_le_mul_of_nonneg_left (hw.2.1 u v hau huv hvb) (sub_nonneg.mpr hd)
  have h₂ := mul_le_mul_of_nonneg_left (hw.2.2 u v hau huv hvb) U_pos.le
  linarith only [h₁,h₂]

/-- The upper endpoint v and the exclusive integer cutoff k vary
independently. This handles both closed and half-open prime sums. -/
theorem abel_induction {t a b : ℝ} (H : PrimeBounds t) (ha : t ≤ a)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    {v : ℝ} (hav : a ≤ v) (hvb : v ≤ b) (hk : k ≤ ⌊v⌋₊+1) :
    (∑ q ∈ band ⌈a⌉₊ k, log q * f q) + (U*v - thetaBelow k)*f v ≤
      U*(F v - F a) + (U*a - thetaBelow ⌈a⌉₊)*f a := by
  have hmin := H.minimum.trans ha
  induction k, hak using Nat.le_induction generalizing v with
  | base =>
    have hpre := (theta_pre_upper (Nat.ceil_le_floor_add_one a)).trans (H.thetaHi ha)
    rw [band_same,Finset.sum_empty,zero_add,add_comm (U*(_-_))]
    exact segment hw le_rfl hav hvb hpre
  | succ k hak ih =>
    by_cases hp : k.Prime
    · have hak' := Nat.ceil_le.mp hak
      have hkv : (k:ℝ) ≤ v := (Nat.le_floor_iff (by linarith : 0 ≤ v)).mp (by omega)
      have hpre : thetaBelow (k+1) ≤ U*k := by
        exact (theta_pre_upper (t:=(k:ℝ)) (by rw [Nat.floor_natCast])).trans
          (H.thetaHi (ha.trans hak'))
      have hnew := segment hw hak' hkv hvb hpre
      have hold := ih hak' (hkv.trans hvb) (by rw [Nat.floor_natCast]; omega)
      rw [band_step hak hp,Finset.sum_insert (upper_not_mem _ _),theta_step hp]
      rw [theta_step hp] at hnew
      linarith only [hold,hnew]
    · rw [band_skip _ hp,theta_skip hp]
      exact ih hav hvb (by omega)

/-- Finite partial summation with a decreasing weight and a primitive
satisfying the lower rectangle inequality. -/
theorem abel_sum {t a b : ℝ} (H : PrimeBounds t) (ha : t ≤ a) (hab : a ≤ b)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    (hk : k ≤ ⌊b⌋₊+1) :
    ∑ q ∈ band ⌈a⌉₊ k, log q * f q ≤ U*(F b - F a) + D*a*f a := by
  have hpre := (theta_pre_upper (t:=b) hk).trans (H.thetaHi (ha.trans hab))
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpre)
    (hw.1 b hab le_rfl))) ?_
  exact (abel_induction H ha hw hak hab le_rfl hk).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (discrepancy H ha) (hw.1 a le_rfl hab)))

end Arratia.Upper4
