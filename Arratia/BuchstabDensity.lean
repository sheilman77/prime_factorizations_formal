module

public import Arratia.BuchstabBase
public import Arratia.BuchstabCheckpoint
public import Arratia.Certificates

@[expose] public section

/-!
# The density and prime-count inputs follow from a single theta sandwich

The only infinite analytic assumption in this module's proof of the
density estimates is SharpTheta. The finite prime count it uses is a
kernel theorem. The product estimates in the general coupling argument
are kept separate.
-/

namespace Arratia.Buchstab
open Arithmetic Real Geometric

theorem first_and_cube (H : SharpTheta) : BaseBounds :=
  baseBoundsLoose H (loose_of_theta H)

theorem first_density (H : SharpTheta) {z x : ℝ} (hz : 100000000 ≤ z)
    (hlo : z^2 ≤ x) (hhi : x ≤ z^3) :
    log z * (roughCount ⌈z⌉₊ x : ℝ) / x ≤ 71/125 :=
  (first_and_cube H).first hz hlo hhi

theorem cube_density (H : SharpTheta) {z : ℝ} (hz : 100000000 ≤ z) :
    log z * (roughCount ⌈z⌉₊ (z^3) : ℝ) / z^3 ≤ 707/1250 :=
  (first_and_cube H).cube hz

theorem middle_density (H : SharpTheta) {z x : ℝ} (hz : 100000000 ≤ z)
    (hx : 0 < x) (hlo : 3 ≤ log x/log z) (hhi : log x/log z ≤ 9) :
    log z * (roughCount ⌈z⌉₊ x : ℝ) / x ≤ 5663/10000 :=
  middle H (first_and_cube H) hz hx hlo hhi

theorem densityInputs (H : SharpTheta) : DensityInputs where
  first p m _ hpT h2 h3 := by
    have hp : (100000000:ℝ) ≤ p := by exact_mod_cast (show 100000000 ≤ p from hpT)
    have hm : (p:ℝ)^2 ≤ m := by exact_mod_cast h2
    have h0 : 0 < (m:ℝ) := by nlinarith
    have hp0 : 0 < (p:ℝ) := by linarith
    have hcube : (m:ℝ) ≤ (p:ℝ)^3 := by
      rw [← log_le_log_iff h0 (by positivity),log_pow]
      simpa only [Nat.cast_ofNat] using (div_le_iff₀ (log_cutoff_pos hp)).mp h3
    simpa only [Nat.ceil_natCast] using first_density H hp hm hcube
  second p m _ hpT h2 h3 h9 := by
    have hp : (100000000:ℝ) ≤ p := by exact_mod_cast (show 100000000 ≤ p from hpT)
    have hm : (p:ℝ)^2 ≤ m := by exact_mod_cast h2
    have h0 : 0 < (m:ℝ) := by nlinarith
    simpa only [Nat.ceil_natCast] using middle_density H hp h0 h3 h9

theorem prime_lower (H : SharpTheta) {t : ℝ} (ht : 100000000 ≤ t) :
    t/log t ≤ primeCount t := by
  have hL := log_cutoff_pos ht
  refine le_trans ?_ ((loose_of_theta H).lower _ ht)
  have hp : 1 ≤ P 0 (1/log t) := by unfold P; simp [hL.le]
  exact le_mul_of_one_le_right (div_nonneg (by linarith) hL.le) hp

theorem prime_upper (H : SharpTheta) {t : ℝ} (ht : 100000000 ≤ t) :
    (primeCount t:ℝ) ≤ (157:ℝ)/125*t/log t := by
  have hL := log_cutoff_pos ht
  have hp := (P_bound (by positivity) (log_cutoff_inv ht)).trans
    (by norm_num [Q,A,gamma₀,W] : Q W ≤ 157/125)
  refine ((loose_of_theta H).upper _ ht).trans ?_
  rw [mul_div_assoc,mul_comm (157/125)]
  exact mul_le_mul_of_nonneg_left hp (div_nonneg (by linarith) hL.le)

theorem piLower (H : SharpTheta) (m : ℕ) (hm : cutoff^2 ≤ m) :
    (m:ℝ)/log m ≤ primeCount m := by
  have hh : 100000000 ≤ m := le_trans (by decide) hm
  exact prime_lower H (by exact_mod_cast hh)

theorem piUpper (H : SharpTheta) (p : ℕ) (_hp : p.Prime) (hpT : cutoff ≤ p) :
    (primeCount p:ℝ) ≤ (157:ℝ)/125*p/log p :=
  prime_upper H (by exact_mod_cast (show 100000000 ≤ p from hpT))

def FiniteTheta : Prop :=
  ∀ m : ℕ, m < cutoff → theta m ≤ (1017:ℝ)/1000*m

theorem globalTheta (H : SharpTheta) (F : FiniteTheta)
    (t : ℝ) (ht : 0 ≤ t) : theta t ≤ (1017:ℝ)/1000*t := by
  by_cases h : 100000000 ≤ t
  · exact (H.upper t h).trans (mul_le_mul_of_nonneg_right (by norm_num [B,beta]) ht)
  have hlt : ⌊t⌋₊ < cutoff := (Nat.floor_lt ht).mpr (by
    change t < ((100000000:ℕ):ℝ)
    exact_mod_cast lt_of_not_ge h)
  have he : theta t = theta (⌊t⌋₊:ℝ) := by simp [theta]
  rw [he]
  exact (F _ hlt).trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by norm_num))

structure Products : Prop where
  lower : ∀ q : ℕ, q.Prime → 241 ≤ q → (11:ℝ)/20 ≤ alpha q * log q
  refinedLower : ∀ q : ℕ, q.Prime → cutoff ≤ q → middleAlphaLower ≤ alpha q * log q
  refinedUpper : ∀ q : ℕ, q.Prime → cutoff ≤ q → alpha q * log q ≤ (141:ℝ)/250

theorem primeInputs (H : SharpTheta) (F : FiniteTheta) (M : Products) : PrimeInputs :=
  ⟨globalTheta H F,M.lower,M.refinedLower,M.refinedUpper,piLower H,piUpper H⟩

theorem arratia_of_estimates (H : SharpTheta) (F : FiniteTheta) (M : Products)
    (finite : FiniteInputs) : ArratiaConjecture :=
  arratiaConjecture_of_explicit_inputs (primeInputs H F M) finite (densityInputs H)

theorem arratia_of_certificates {ds : List Rectangle}
    (H : SharpTheta) (F : FiniteTheta) (M : Products) (certs : CertificateInputs ds) :
    ArratiaConjecture :=
  arratiaConjecture_of_certificates (primeInputs H F M) (densityInputs H) certs

end Arratia.Buchstab
