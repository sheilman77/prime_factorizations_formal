module

public import Arratia.BuchstabReciprocal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Three logarithmic kernels on the first strip

The primitive differences are computed explicitly up to log x / 2.
A finite Abel inequality and the mean value theorem suffice.
-/

namespace Arratia.Buchstab
open Arithmetic Real

noncomputable def kernel (k : ℕ) (V t : ℝ) : ℝ := 1/(t*log t*(V-log t)^k)
noncomputable def F₁ (V t : ℝ) := (log (log t) - log (V-log t))/V
noncomputable def F₂ (V t : ℝ) := (F₁ V t + 1/(V-log t))/V
noncomputable def F₃ (V t : ℝ) := (F₂ V t + 1/(2*(V-log t)^2))/V

theorem deriv_F₁ {V t : ℝ} (ht : 0 < t) (hL : 0 < log t) (hD : 0 < V-log t) :
    HasDerivAt (F₁ V) (kernel 1 V t) t := by
  have hV : 0 < V := by linarith
  have hd := hasDerivAt_log ht.ne'
  have he := ((hd.log hL.ne').sub ((hd.const_sub V).log hD.ne')).div_const V
  unfold F₁ kernel
  convert he using 1
  field_simp
  ring

theorem deriv_F₂ {V t : ℝ} (ht : 0 < t) (hL : 0 < log t) (hD : 0 < V-log t) :
    HasDerivAt (F₂ V) (kernel 2 V t) t := by
  have hV : 0 < V := by linarith
  have hd := (hasDerivAt_log ht.ne').const_sub V
  have he := ((deriv_F₁ ht hL hD).add ((hasDerivAt_const t (1:ℝ)).div hd hD.ne')).div_const V
  unfold F₂ kernel
  convert he using 1
  unfold kernel
  field_simp
  ring

theorem deriv_F₃ {V t : ℝ} (ht : 0 < t) (hL : 0 < log t) (hD : 0 < V-log t) :
    HasDerivAt (F₃ V) (kernel 3 V t) t := by
  have hV : 0 < V := by linarith
  have hd := (((hasDerivAt_log ht.ne').const_sub V).pow 2).const_mul 2
  have he := ((deriv_F₂ ht hL hD).add
    ((hasDerivAt_const t (1:ℝ)).div hd (by simpa only [Pi.pow_apply] using
      (show 2 * (V-log t)^2 ≠ 0 by positivity)))).div_const V
  unfold F₃ kernel
  convert he using 1
  unfold kernel
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem kernel_anti {V t s : ℝ} {k : ℕ} (hs : 1 < s) (hst : s ≤ t)
    (hd : 0 < V-log t) (hk : (k:ℝ) ≤ V-log t) :
    kernel k V t ≤ kernel k V s := by
  have hs0 : 0 < s := by linarith
  have ht0 := hs0.trans_le hst
  have hL := log_pos hs
  have hst' := log_le_log hs0 hst
  have hd' : 0 < V-log s := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hd' hd)
  rw [log_div hd'.ne' hd.ne'] at hlog
  have hδ : log (V-log s) - log (V-log t) ≤ (log t - log s)/(V-log t) :=
    hlog.trans_eq (by field_simp; ring)
  have hmul := mul_le_mul hk hδ
    (sub_nonneg.mpr (log_le_log hd (by linarith))) hd.le
  rw [mul_div_cancel₀ _ hd.ne'] at hmul
  have hpow : s*(V-log s)^k ≤ t*(V-log t)^k := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul hs0.ne' (by positivity),
      log_mul ht0.ne' (by positivity),log_pow,log_pow]
    linarith only [hmul]
  apply one_div_le_one_div_of_le (by positivity : 0 < s*log s*(V-log s)^k)
  rw [mul_right_comm s,mul_right_comm t]
  exact mul_le_mul hpow hst' hL.le (by positivity)

theorem of_deriv {a b : ℝ} {f F : ℝ → ℝ}
    (hpos : ∀ t, a ≤ t → t ≤ b → 0 ≤ f t)
    (hanti : ∀ u v, a ≤ u → u ≤ v → v ≤ b → f v ≤ f u)
    (hder : ∀ t, a ≤ t → t ≤ b → HasDerivAt F (f t) t) :
    GoodWeight a b f F := by
  refine ⟨hpos,hanti,?_⟩
  intro u v hu huv hv
  rcases huv.eq_or_lt with he | he
  · simp [he]
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope F f he
    (fun t h => (hder t (hu.trans h.1) (h.2.trans hv)).continuousAt.continuousWithinAt)
    (fun t h => hder t (hu.trans h.1.le) (h.2.le.trans hv))
  have h := hanti t v (hu.trans ht.1.le) ht.2.le hv
  rw [ht'] at h
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr he)).mp h

theorem kernel_good {a b V : ℝ} {k : ℕ} (ha : 1 < a) (hV : 3 ≤ V - log b)
    (hk : k ≤ 3) {F : ℝ → ℝ}
    (hder : ∀ {t : ℝ}, 0 < t → 0 < log t → 0 < V-log t → HasDerivAt F (kernel k V t) t) :
    GoodWeight a b (kernel k V) F := by
  have hlo : ∀ t, a ≤ t → t ≤ b → 3 ≤ V-log t := by
    intro t hat htb
    exact hV.trans (sub_le_sub_left (log_le_log (by linarith) htb) V)
  apply of_deriv
  · intro t hat htb
    have ht := log_pos (ha.trans_le hat)
    have ht0 : 0 < t := by linarith
    have hd : 0 < V-log t := by linarith [hlo t hat htb]
    unfold kernel
    positivity
  · intro u v hau huv hvb
    have hd := hlo v (hau.trans huv) hvb
    exact kernel_anti (ha.trans_le hau) huv (by linarith)
      (le_trans (by exact_mod_cast hk : (k:ℝ) ≤ 3) hd)
  · intro t hat htb
    exact hder (by linarith) (log_pos (ha.trans_le hat)) (by linarith [hlo t hat htb])

end Arratia.Buchstab
