module

public import Arratia.BuchstabDecay
public import Arratia.ProductFirst

@[expose] public section

/-!
# A shorter residual range via the two-step contraction

For primes at least 10^8 the remaining density test is confined to the
open interval between the third and fourth powers. Every smaller-prime
test needed by this reduction has arguments bounded by 10^32.
-/
namespace Arratia.Buchstab.Decay
open Arithmetic Real SmallTail

def Low : Prop :=
  ∀ p m : ℕ, p.Prime → 59 ≤ p → p < 100000000 → p^2 ≤ m →
    (m < p^4 ∨ m < 512^4) → error p m ≤ 7 * size p m

def Fourth : Prop :=
  ∀ p m : ℕ, p.Prime → 100000000 ≤ p → p^3 < m → m < p^4 →
    log p * (roughCount p m : ℝ) / m ≤ (5876:ℝ)/10000

theorem fourth_of_theta (H : SharpTheta) : Fourth := by
  intro p m hp hT hlo hhi
  have h0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 3).trans hlo
  have hl : 3 ≤ log m / log p := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp h0 3).mp
      (by exact_mod_cast hlo.le)
  have hu : log m / log p ≤ 9 := by
    have h := mt (power_le_iff_le_log_ratio hp h0 4).mpr
      (by exact_mod_cast (not_le.mpr hhi) : ¬(p:ℝ)^4 ≤ m)
    norm_num at h
    linarith
  have he := middle_density H (z:=p) (by exact_mod_cast hT) h0 hl hu
  rw [Nat.ceil_natCast] at he
  exact he.trans (by norm_num)

theorem large {p m : ℕ} (hp : p.Prime) (hpT : 100000000 ≤ p) (hm : p^2 ≤ m)
    (hhi : m < p^4) (G : Fourth) :
    Master p m ∧ error p m ≤ 7 * size p m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  let u := log m / log p
  have hu2 : 2 ≤ u := by
    simpa only [Nat.cast_ofNat] using (power_le_iff_le_log_ratio hp hm0 2).mp
      (by exact_mod_cast hm)
  have hu4 : u ≤ 4 := by
    have h := mt (power_le_iff_le_log_ratio hp hm0 4).mpr
      (by exact_mod_cast (not_le.mpr hhi) : ¬(p:ℝ)^4 ≤ m)
    exact le_of_not_ge (by exact_mod_cast h)
  have hu0 : 0 < u := by linarith
  have hlog : log m = u * log p := (div_mul_cancel₀ _ hL.ne').symm
  have he : (u^2*log p/m) * error p m ≤ 484/1000 ∧
      (u^2*log p/m) * error p m * u^2 ≤ 7 := by
    rcases le_or_gt u 3 with hu3|hu3
    · have hcube : (m:ℝ) ≤ (p:ℝ)^3 := by
        rw [← log_le_log_iff hm0 (by positivity : 0 < (p:ℝ)^3),log_pow,hlog]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu3) hL.le
      have hr := Product.first_rough Product.coarse_theta hpT hu2 hlog
        (by exact_mod_cast hm) hcube
      have hh := (rough_density_excess_bound (u:=u) hm0 hr (Product.uniform_lower hpT)).trans
        (Product.first_margin hu2 hu3 (Selberg.log_cutoff_lower (by exact_mod_cast hpT)))
      exact ⟨hh,(mul_le_mul hh (pow_le_pow_left₀ hu0.le hu3 2)
        (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩
    · have hc : p^3 < m := by
        have hl : (p:ℝ)^3 < m := by
          rw [← log_lt_log_iff (by positivity) hm0,log_pow,hlog]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hu3) hL
        exact_mod_cast hl
      have hh := rough_density_excess_bound (u:=u) hm0 (G p m hp hpT hc hhi)
        (Product.uniform_lower hpT)
      have hs := pow_le_pow_left₀ hu0.le hu4 2
      have he' := hh.trans (mul_le_mul_of_nonneg_right hs (by norm_num))
      exact ⟨he'.trans (by norm_num),
        (mul_le_mul he' hs (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩
  refine ⟨master_of_scaled_bounds (by positivity) le_rfl he.1
    (Product.smooth_transfer Product.constant_theta Product.initial_product hp hpT hm hu2 hlog),?_⟩
  have hid : (u^2*log p/m) * error p m * u^2 = error p m / size p m := by
    rw [size,hlog]
    field_simp
  rw [hid] at he
  exact (div_le_iff₀ (by unfold size; rw [hlog]; positivity)).mp he.2

theorem initial (H : Low) (G : Fourth) : Initial := by
  intro p m hp hp' hm h
  rcases lt_or_ge p 100000000 with hT|hT
  · exact H p m hp hp' hT hm h
  have hl := Nat.pow_le_pow_left (by omega : 512 ≤ p) 4
  exact (large hp hT hm (h.elim id (fun h' => h'.trans_le hl)) G).2

theorem all_large (H : Low) (G : Fourth) {p m : ℕ} (hp : p.Prime)
    (hpT : 100000000 ≤ p) (hm : p^2 ≤ m) : Master p m := by
  rcases lt_or_ge m (p^4) with h|h
  · exact (large hp hpT hm h G).1
  exact fourth_power (initial H G) hp (by omega) h

end Arratia.Buchstab.Decay
