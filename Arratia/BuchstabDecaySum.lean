module

public import Arratia.BuchstabDecayKernel
public import Arratia.BuchstabMeshResults

@[expose] public section

/-! # A weighted summation by parts with no endpoint loss -/
namespace Arratia.Buchstab.Decay
open Arithmetic Real

noncomputable def C : ℝ := 1017/1000
theorem Cpos : 0 < C := by norm_num [C]

theorem first {L : ℝ} (hL : 18 ≤ L) : 59 * f L 59 ≤ F L 59 := by
  have hl := log59
  have hu : log 59 ≤ 9/2 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 59) (by norm_num : (59:ℝ) ≤ 2^6)
    rw [log_pow] at h
    norm_num at h
    linarith only [h,LogBounds.log_two_bounds.2]
  have hv : 3*L ≤ log 59*(L-log 59) := by
    have h := mul_le_mul hl (sub_le_sub_left hu L) (by linarith) (by linarith)
    linarith only [h,hL]
  have h1 : 0 < L-log 59 := by linarith
  have h2 : 0 < L := by linarith
  have h3 : 0 < log 59 := by linarith
  unfold f F
  field_simp
  linarith only [hv]

theorem weighted {p : ℕ} {L : ℝ} (hp : 59 ≤ p) (hL : 18 ≤ L) (hd : 8 ≤ L-log p) :
    ∑ q ∈ band 59 p, log q * f L q ≤ C * F L p := by
  have hw := good (by exact_mod_cast hp) hd
  have hi : ∀ n : ℕ, 59 ≤ n → n ≤ p →
      (∑ q ∈ band 59 n, log q * f L q) + (C*n - thetaBelow n)*f L n ≤ C*F L n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro h
      have ht := mul_nonneg (thetaBelow_nonneg 59)
        (hw.1 59 le_rfl (by exact_mod_cast h))
      have hm := mul_le_mul_of_nonneg_left (first hL) Cpos.le
      rw [band_same,Finset.sum_empty,zero_add]
      norm_num at ht ⊢
      linarith only [ht,hm]
    | succ n hn ih =>
      intro h
      have h₀ : 59 ≤ (n:ℝ) := by exact_mod_cast hn
      have h₁ : (n:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.le_succ _
      have h₂ : ((n+1:ℕ):ℝ) ≤ p := by exact_mod_cast h
      have hth : thetaBelow (n+1) ≤ C*n := by
        rw [← Grid.theta_succ]
        exact theta_1017 (by positivity)
      have ha := mul_le_mul_of_nonneg_left (hw.2.1 n _ h₀ h₁ h₂) (sub_nonneg.mpr hth)
      have hb := mul_le_mul_of_nonneg_left (hw.2.2 n _ h₀ h₁ h₂) Cpos.le
      have hc := ih (by omega)
      by_cases hn' : n.Prime
      · rw [band_step hn hn',Finset.sum_insert (upper_not_mem _ _),theta_step hn']
        rw [theta_step hn'] at ha
        linarith only [ha,hb,hc]
      · rw [band_skip _ hn',theta_skip hn']
        rw [theta_skip hn'] at ha
        linarith only [ha,hb,hc]
  have hth : thetaBelow p ≤ C*p := by
    refine (theta_pre_upper (t:=(p:ℝ)) (by rw [Nat.floor_natCast]; omega)).trans ?_
    exact theta_1017 (by positivity)
  refine le_trans (le_add_of_nonneg_right ?_) (hi p hp le_rfl)
  exact mul_nonneg (sub_nonneg.mpr hth) (hw.1 _ (by exact_mod_cast hp) le_rfl)

/-- The scale on which the two consecutive discrepancy estimates contract. -/
noncomputable def size (p : ℕ) (x : ℝ) := x * (log p)^3 / (log x)^4

theorem size_nonneg {p : ℕ} {x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) : 0 ≤ size p x := by
  have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp)
  unfold size
  positivity

theorem size_sum {p : ℕ} {x A : ℝ} (hp : 59 ≤ p) (hx : 0 < x)
    (hL : 18 ≤ log x) (hd : 8 ≤ log x-log p)
    (_hA : 0 < A) (hr : log x ≤ A * (log x-log p)) :
    ∑ q ∈ band 59 p, size q (x/q) ≤ C/3*A^3 * size p x := by
  have h₁ : 0 < log x := by linarith
  have h₂ : 0 < log x - log p := by linarith
  have h₃ : 0 ≤ log p := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hr 3)
    (show 0 ≤ C*(log p)^3 by have := Cpos; positivity)
  have he : ∑ q ∈ band 59 p, size q (x/q) =
      x * ∑ q ∈ band 59 p, log q * f (log x) q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 := (mem_band.mp hq).2.2.pos
    unfold size f
    rw [log_div hx.ne' (by positivity),div_mul_eq_div_div]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (weighted hp hL hd) hx.le).trans ?_
  unfold F size
  field_simp
  linarith only [h₄]

end Arratia.Buchstab.Decay
