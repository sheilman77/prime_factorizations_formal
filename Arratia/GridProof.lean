module

public import Arratia.Grid

@[expose] public section

/-!
# Directed bounds for the Euler product and Chebyshev's theta function

The state just before q has lower bound a/D for the product at q
and upper bound t/scale for theta strictly below q. Powers of 64
in the logarithm enclosure cost no floating-point operations.
-/

namespace Arratia.Grid
open Arithmetic Scan Real

theorem trial {q : ℕ} (hq : 2 ≤ q) (hmax : q < bound^2) :
    Nat.gcd (table (min q bound)).2 q = 1 ↔ q.Prime := by
  rw [table_eq]
  change Nat.gcd (prim (min q bound)) q = 1 ↔ q.Prime
  rw [rough_gcd]
  refine ⟨fun hr => ?_, fun hp => (prime_rough_iff hp).mpr (min_le_left _ _)⟩
  by_contra hn
  have hl : q.minFac < q := (Nat.not_prime_iff_minFac_lt hq).mp hn
  have hb : q.minFac < bound := by
    by_contra! he
    exact hmax.not_ge ((Nat.pow_le_pow_left he 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  exact hr q.minFac (mem_primesBelow.mpr ⟨lt_min hl hb, Nat.minFac_prime (by omega)⟩)
    (Nat.minFac_dvd _)

theorem log64 {q : ℕ} (hp : 0 < q) :
    (693147:ℝ)*(q^64).log2 ≤ (scale:ℝ)*log q ∧
    (scale:ℝ)*log q ≤ (693148:ℝ)*((q^64).log2+1) := by
  have h := log_lo (pow_pos hp 64)
  have h' := Real.log_le_log (by positivity : (0:ℝ) < (q:ℝ) ^ 64)
    (by exact_mod_cast Nat.lt_log2_self.le : (q:ℝ) ^ 64 ≤ 2 ^ ((q^64).log2 + 1))
  rw [Real.log_pow, Real.log_pow] at h'
  have h2 := mul_le_mul_of_nonneg_left LogBounds.log_two_bounds.2
    (Nat.cast_nonneg (α:=ℝ) ((q^64).log2+1))
  rw [lo,Nat.cast_pow,Real.log_pow] at h
  unfold scale
  push_cast at h h' h2 ⊢
  constructor <;> linarith

def Bound (q a t : ℕ) : Prop :=
  (a:ℝ) ≤ D * alpha q ∧ (scale:ℝ) * thetaBelow q ≤ t

def Good (q : ℕ) : Prop :=
  q.Prime → thetaBelow (q+1) ≤ (1017:ℝ)/1000*q ∧
    (43 ≤ q → (54:ℝ)/100 ≤ alpha q * log q)

def Span (q r a t e v : ℕ) : Prop :=
  Bound q a t → Bound r e v ∧ ∀ j : ℕ, q ≤ j → j < r → Good j

theorem join {q r s a t e v b u : ℕ} (h₁ : Span q r a t b u)
    (h₂ : Span r s b u e v) : Span q s a t e v := by
  intro h
  obtain ⟨hb,hg⟩ := h₁ h
  obtain ⟨he,hh⟩ := h₂ hb
  exact ⟨he,fun j hj js => if h : j < r then hg j hj h else hh j (by omega) js⟩

theorem step {q a t : ℕ} (hp : q.Prime) (hw : Bound q a t) :
    Bound (q+1) (a*(q-1)/q) (t+693148*((q^64).log2+1)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  constructor
  · apply le_trans _ (alpha_step_lower hp hw.1)
    have hs := Nat.div_mul_le_self (a * (q-1)) q
    have hmul : (↑(a*(q-1)/q:ℕ):ℝ) * q ≤ a * ((q:ℝ)-1) := by
      have he : (↑(a*(q-1)/q:ℕ):ℝ) * q ≤ ((a*(q-1):ℕ):ℝ) := by exact_mod_cast hs
      rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at he
    apply (mul_le_mul_iff_left₀ hq0).mp
    exact hmul.trans_eq (by field_simp)
  · have hth := hw.2
    rw [theta_eq_log_prim,prim_succ,if_pos hp,Nat.cast_mul,Real.log_mul
      (by exact_mod_cast (prim_pos q).ne') hq0.ne']
    rw [theta_eq_log_prim] at hth
    push_cast
    linarith only [hth, (log64 hp.pos).2]

theorem accept {q a t : ℕ} (hp : q.Prime) (hw : Bound q a t)
    (ht : 1000 * (t+693148*((q^64).log2+1)) ≤ 1017 * scale * q)
    (ha : q < 43 ∨ 54*D*scale ≤ 100*a*693147*(q^64).log2) : Good q := by
  intro _
  have hs := (step hp hw).2
  constructor
  · have h : (1000:ℝ) * ↑(t+693148*((q^64).log2+1):ℕ) ≤ 1017 * scale * q := by
      exact_mod_cast ht
    norm_num [scale] at h hs
    linarith only [hs,h]
  intro hq
  have ha' : (54:ℝ)*D*scale ≤ 100*a*693147*(q^64).log2 :=
    by exact_mod_cast ha.resolve_left (by omega)
  have hl := mul_le_mul hw.1 (log64 hp.pos).1 (by positivity)
    ((Nat.cast_nonneg (α:=ℝ) a).trans hw.1)
  norm_num [D,scale] at ha' hl
  linarith only [ha',hl]

theorem scan_sound {e v : ℕ} (k q a t : ℕ) (hq : 2 ≤ q) (hmax : q+k ≤ bound^2)
    (h : scan e v k q a t = true) : Span q (q+k) a t e v := by
  induction k generalizing q a t with
  | zero =>
    simp only [scan,decide_eq_true_eq] at h
    intro hw
    exact ⟨⟨le_trans (by exact_mod_cast h.1) hw.1,le_trans hw.2 (by exact_mod_cast h.2)⟩,
      fun j hj hj' => by omega⟩
  | succ k ih =>
    rw [scan] at h
    have hj := trial hq (show q < bound ^ 2 by omega)
    intro hw
    rw [show q+k.succ = q+1+k by omega]
    by_cases hp : q.Prime
    · simp only [if_pos (hj.mpr hp),Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ht,ha⟩,hc⟩ := h
      obtain ⟨he,hg⟩ := ih (q+1) _ _ (by omega) (by omega) hc (step hp hw)
      refine ⟨he,fun j hj hu => ?_⟩
      rcases eq_or_lt_of_le hj with rfl|hl
      · exact accept hp hw ht ha
      exact hg j hl hu
    · rw [if_neg (mt hj.mp hp)] at h
      have hw' : Bound (q+1) a t := by
        obtain ⟨ha,ht⟩ := hw
        rw [theta_eq_log_prim] at ht
        rw [Bound,alpha_succ,if_neg hp,theta_eq_log_prim,prim_succ,if_neg hp]
        exact ⟨ha,ht⟩
      obtain ⟨he,hg⟩ := ih (q+1) a t (by omega) (by omega) h hw'
      refine ⟨he,fun j hj hu => ?_⟩
      rcases eq_or_lt_of_le hj with rfl|hl
      · exact fun h => (hp h).elim
      exact hg j hl hu

end Arratia.Grid
