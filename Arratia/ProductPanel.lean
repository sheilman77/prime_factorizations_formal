module

public import Arratia.ProductCount

@[expose] public section

/-! A one-sided version of the first Buchstab panel. -/

namespace Arratia.Product
open Arithmetic Real Buchstab

theorem local_abel_segment {a b : ℝ} {f F : ℝ → ℝ} (hw : GoodWeight a b f F)
    {u v D : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hD : D ≤ (1017/1000)*u) :
    ((1017/1000)*v-D)*f v ≤ ((1017/1000)*u-D)*f u + (1017/1000)*(F v - F u) := by
  have h₁ := mul_le_mul_of_nonneg_left (hw.2.1 u v hau huv hvb) (sub_nonneg.mpr hD)
  have h₂ := mul_le_mul_of_nonneg_left (hw.2.2 u v hau huv hvb) (by norm_num : (0:ℝ) ≤ (1017/1000))
  linarith

theorem local_abel_ind (H : CoarseTheta) {a b : ℝ} (ha : 2 ≤ a)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hk : k ≤ ⌊t⌋₊+1) :
    (∑ q ∈ band ⌈a⌉₊ k, log q * f q) + ((1017/1000)*t - thetaBelow k)*f t ≤
      (1017/1000)*(F t - F a) + ((1017/1000)*a - thetaBelow ⌈a⌉₊)*f a := by
  induction k, hak using Nat.le_induction generalizing t with
  | base =>
    have hpre := (theta_pre_upper
      (Nat.ceil_le_floor_add_one a)).trans (H a (by linarith))
    rw [band_same,Finset.sum_empty,zero_add,add_comm ((1017/1000)*(_-_))]
    exact local_abel_segment hw le_rfl hat htb hpre
  | succ k hak ih =>
    by_cases hp : k.Prime
    · have hak' := Nat.ceil_le.mp hak
      have hkt : (k:ℝ) ≤ t := (Nat.le_floor_iff (by linarith : 0 ≤ t)).mp (by omega)
      have hpre : thetaBelow (k+1) ≤ (1017/1000)*k := by
        exact (theta_pre_upper (t:=(k:ℝ)) (by rw [Nat.floor_natCast])).trans
          (H k (by positivity))
      have hnew := local_abel_segment hw hak' hkt htb hpre
      have hold := ih hak' (hkt.trans htb) (by rw [Nat.floor_natCast]; omega)
      rw [band_step hak hp,Finset.sum_insert (upper_not_mem _ _),theta_step hp]
      rw [theta_step hp] at hnew
      linarith only [hold,hnew]
    · rw [band_skip _ hp,theta_skip hp]
      exact ih hat htb (by omega)

theorem local_abel (H : CoarseTheta) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    {f F : ℝ → ℝ} (hw : GoodWeight a b f F) {k : ℕ} (hak : ⌈a⌉₊ ≤ k)
    (hk : k ≤ ⌊b⌋₊+1) :
    ∑ q ∈ band ⌈a⌉₊ k, log q * f q ≤
      (1017/1000)*(F b - F a) + ((1017/1000)*a - thetaBelow ⌈a⌉₊)*f a := by
  apply le_trans _ (local_abel_ind H ha hw hak hab le_rfl hk)
  have hpre := (theta_pre_upper (t:=b) hk).trans (H b (by linarith))
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpre) (hw.1 b hab le_rfl))


end Arratia.Product
