module

public import Arratia.Checkpoint
public import Arratia.BuchstabCompletion

@[expose] public section

/-!
# A variable cutoff and a single unbounded interval of ratios

This sufficient criterion uses only rough counts, the finite Euler
product and elementary functions. It has no Master premise. The cutoff t
can be chosen anywhere from 216000 upward. With t = 10^8 the previous
sharp theta inequalities imply the unbounded input.
-/

namespace Arratia
open Arithmetic Real Geometric SmallTail Buchstab.Decay

def LowerWindow (t : ℕ) : Prop :=
  ∀ p m : ℕ, p.Prime → 59 ≤ p → p < t → p^2 ≤ m → Rough p m → (m < p^4 ∨ m < 512^4) →
    error p m ≤ 7 * size p m ∧
      (Frontier p m → m < p^4 →
        (log m)^2 * (error p m + p) ≤ (465:ℝ)/1000 * log p * m)

def UpperWindow (t : ℕ) : Prop :=
  ∀ p m : ℕ, p.Prime → t ≤ p → Rough p m → p^3 < m → m < p^4 →
    log p * (roughCount p m:ℝ)/m ≤ (5876:ℝ)/10000

theorem lower_window_finite {t : ℕ} (ht : 216000 ≤ t) :
    {a : ℕ × ℕ | a.1.Prime ∧ 59 ≤ a.1 ∧ a.1 < t ∧ a.1^2 ≤ a.2 ∧
      (a.2 < a.1^4 ∨ a.2 < 512^4)}.Finite := by
  apply ((Set.finite_Iio t).prod (Set.finite_Iio (t^4))).subset
  rintro ⟨p,m⟩ ⟨_,_,hT,_,hm⟩
  refine ⟨hT,?_⟩
  rcases hm with h|h
  · exact h.trans_le (Nat.pow_le_pow_left hT.le 4)
  · exact h.trans_le (Nat.pow_le_pow_left (by omega : 512 ≤ t) 4)

theorem upper_window_bound {t p m : ℕ} (ht : 216000 ≤ t) (H : UpperWindow t)
    (hp : p.Prime) (hpT : t ≤ p) (hrm : Rough p m) (hm : p^2 ≤ m) (hhi : m < p^4) :
    Master p m ∧ error p m ≤ 7 * size p m := by
  have h216 := ht.trans hpT
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hm0 : (0:ℝ) < m := by exact_mod_cast (pow_pos hp.pos 2).trans_le hm
  have hL := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  have hwide := Product.wide_log (by exact_mod_cast h216 : (216000:ℝ) ≤ p)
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
  have hid : (u^2*log p/m) * error p m * u^2 = error p m / size p m := by
    rw [size,hlog]
    field_simp
  refine ⟨?_,?_⟩
  · rcases le_or_gt m (p^3) with hs|hs
    · exact Product.first_wide hp h216 hm hu2 (by
        have hl := log_le_log hm0 (by exact_mod_cast hs : (m:ℝ) ≤ (p:ℝ)^3)
        rw [log_pow,hlog] at hl
        exact le_of_mul_le_mul_right (by simpa using hl) hL) hlog
    have hh := rough_density_excess_bound (u:=u) hm0 (H p m hp hpT hrm hs hhi)
      (Product.wide_lower h216)
    have hs16 : u^2 ≤ 16 := by nlinarith only [hu0,hu4]
    have he : (u^2*log p/m) * error p m ≤ (437:ℝ)/1000 :=
      hh.trans ((mul_le_mul_of_nonneg_right hs16 (by norm_num)).trans (by norm_num))
    rw [div_mul_eq_mul_div,div_le_iff₀ hm0] at he
    have hpm := (le_self_pow₀ hp.one_le (by decide : 2 ≠ 0)).trans hm
    have hcost := mul_le_mul_of_nonneg_right
      (mul_le_mul hs16 hwide.2 hL.le (by norm_num)) hp0.le
    have hpm' : (p:ℝ)^2 ≤ m := by exact_mod_cast hm
    have hb : u^2 * log p * p ≤ (28:ℝ)/1000*m := by linarith only [hcost,hpm',hm0]
    apply Affine.sufficient hp (by omega) hpm (by omega) hlog.le le_rfl hL.le
    linarith only [mul_le_mul_of_nonneg_left he hL.le,mul_le_mul_of_nonneg_left hb hL.le]
  · apply (div_le_iff₀ (by unfold size; rw [hlog]; positivity : 0 < size p m)).mp
    rw [← hid]
    rcases le_or_gt m (p^3) with hs|hs
    · have hhi' : (m:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast hs
      have hu3 : u ≤ 3 := by
        have hx := log_le_log hm0 hhi'
        rw [log_pow,hlog] at hx
        exact le_of_mul_le_mul_right (by simpa using hx) hL
      have hr := Product.wide_rough h216 hu2 hlog (by exact_mod_cast hm) hhi'
      have hh := (rough_density_excess_bound (u:=u) hm0 hr (Product.wide_lower h216)).trans
        (Product.wide_margin hu2 hu3 hwide.1)
      exact (mul_le_mul hh (pow_le_pow_left₀ hu0.le hu3 2)
        (sq_nonneg _) (by norm_num)).trans (by norm_num)
    have hh := rough_density_excess_bound (u:=u) hm0 (H p m hp hpT hrm hs hhi)
      (Product.wide_lower h216)
    have hs16 : u^2 ≤ 16 := by nlinarith only [hu0,hu4]
    have he' := hh.trans (mul_le_mul_of_nonneg_right hs16 (by norm_num))
    exact (mul_le_mul he' hs16 (sq_nonneg _) (by norm_num)).trans (by norm_num)

/-- From one survivor up to the next, the discrepancy only decreases
while the upper envelope is nondecreasing. -/
theorem initial_at_jumps
    (J : ∀ p m : ℕ, p.Prime → 59 ≤ p → p^2 ≤ m → Rough p m →
      (m < p^4 ∨ m < 512^4) → error p m ≤ 7 * size p m) : Initial := by
  intro p m hp h59 hm
  induction m, hm using Nat.le_induction with
  | base =>
    apply J p _ hp h59 le_rfl
    intro q hq hdiv
    exact (prime_rough_iff hp).mpr le_rfl q hq
      ((mem_primesBelow.mp hq).2.dvd_of_dvd_pow hdiv)
  | succ m hm ih =>
    intro he
    by_cases hr : Rough p (m+1)
    · exact J p _ hp h59 (by omega) hr he
    have hpm : p ≤ m := (le_self_pow₀ hp.one_le (by decide : 2 ≠ 0)).trans hm
    have hm59 : 59 ≤ m := h59.trans hpm
    have hg : Nat.gcd (Scan.prim p) (m+1) ≠ 1 := mt (Scan.rough_gcd p (m+1)).mp hr
    have hc : roughCount p (m+1 : ℕ) = roughCount p m := by
      rw [← Scan.count_eq, Scan.count_step _ (by omega : 2 ≤ m+1), if_neg hg, add_zero,
        Scan.count_eq]
    have hx := ih (by omega)
    have hlog := log59.trans (log_le_log (by norm_num) (by exact_mod_cast hm59 : (59:ℝ) ≤ m))
    have hs := size_mono (p:=p) (x:=(m:ℝ)) (y:=(m+1:ℕ)) h59
      (by exact_mod_cast hp.pos.trans_le hpm) (by exact_mod_cast Nat.le_succ m) hlog
    rw [error,hc,Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_add,Nat.cast_one] at hs
    unfold error at hx
    linarith only [hx,hs,alpha_nonneg p]

theorem master_of_windows {t : ℕ} (ht : 216000 ≤ t)
    (L : LowerWindow t) (H : UpperWindow t) :
    ∀ p : ℕ, p.Prime → ∀ y : ℝ, (p:ℝ) ≤ y → Master p y := by
  have seed : Initial := by
    apply initial_at_jumps
    intro p m hp hp' hm hr he
    rcases lt_or_ge p t with h|h
    · exact (L p m hp hp' h hm hr he).1
    have hb : 512^4 ≤ p^4 := Nat.pow_le_pow_left (by omega) 4
    exact (upper_window_bound ht H hp h hr hm (he.elim id (fun hh => hh.trans_le hb))).2
  apply master_iff_frontier.mpr
  intro p m hf
  have hp := hf.prior.1
  have h601 := hf.threshold
  rcases le_or_gt (p^4) m with hm|hm
  · exact fourth_power seed hp h601.le hm
  rcases lt_or_ge p t with h|h
  · have hb := (L p m hp (by omega) h hf.square.le hf.prior.2.2.2.2.1 (.inl hm)).2 hf hm
    have hms := (Nat.pow_le_pow_left h601.le 2).trans hf.square.le
    exact Affine.sufficient hp (by omega) hf.prior.2.2.1 (by omega) le_rfl le_rfl
      (log_nonneg (by exact_mod_cast hp.one_le)) hb
  exact (upper_window_bound ht H hp h hf.prior.2.2.2.2.1 hf.square.le hm).1

theorem arratiaConjecture_of_windows {t : ℕ} (ht : 216000 ≤ t)
    (L : LowerWindow t) (H : UpperWindow t) : ArratiaConjecture :=
  arratiaConjecture_of_master (master_of_windows ht L H)

theorem exponentCoupling_of_windows {t : ℕ} (ht : 216000 ≤ t)
    (L : LowerWindow t) (H : UpperWindow t) (n : ℕ) (hn : 0 < n) :
    ∃ joint : PMF (List ℕ × ℕ),
      Probability.IsCoupling joint (exponentVector (primeList n)) (uniformInitial n hn) ∧
      Probability.Supported (fun es k => Deficit.coordinateDeficit n k es ≤ 1) joint :=
  (Deficit.arratiaAt_iff_coordinateDeficitCoupling n hn).mp
    (arratiaConjecture_of_windows ht L H n hn)

theorem arratiaConjecture_of_window_and_theta
    (L : LowerWindow 100000000) (H : Buchstab.SharpTheta) : ArratiaConjecture :=
  arratiaConjecture_of_windows (by decide : 216000 ≤ 100000000) L
    (fun p m hp ht _ => fourth_of_theta H p m hp ht)

end Arratia
