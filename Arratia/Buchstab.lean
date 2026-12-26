module

public import Arratia.SmallTailSieve
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Finite Buchstab identities and the exact first strip

A real threshold z excludes the primes strictly below z. The upper
endpoint of the half-open sum therefore belongs to the terminal rough
count. The prime at √x, if present, belongs to the semiprime sum.
-/

namespace Arratia.Buchstab
open Arithmetic Real SmallTail

def band (a k : ℕ) := (primesBelow k).filter (a ≤ ·)

@[simp] theorem mem_band {a k q : ℕ} :
    q ∈ band a k ↔ a ≤ q ∧ q < k ∧ q.Prime := by
  simp only [band, Finset.mem_filter, mem_primesBelow]
  tauto

@[simp] theorem band_same (a : ℕ) : band a a = ∅ := by
  ext q
  simp only [mem_band, Finset.notMem_empty, iff_false]
  omega

@[simp] theorem upper_not_mem (a k : ℕ) : k ∉ band a k := by simp

theorem band_step {a k : ℕ} (hak : a ≤ k) (hp : k.Prime) :
    band a (k+1) = insert k (band a k) := by
  simp [band, primesBelow_succ_of_prime hp, Finset.filter_insert, hak]

theorem band_skip (a : ℕ) {k : ℕ} (hp : ¬k.Prime) : band a (k+1) = band a k := by
  simp [band, primesBelow_succ_of_not_prime hp]

/-- The exact half-open Buchstab identity with real counting argument. -/
theorem halfOpen {a k : ℕ} (hak : a ≤ k) (x : ℝ) :
    (roughCount a x : ℝ) = roughCount k x +
      ∑ q ∈ band a k, (roughCount q (x/q) : ℝ) := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    by_cases hp : k.Prime
    · rw [band_step hak hp, Finset.sum_insert (upper_not_mem _ _)]
      have h : (roughCount k (x/k) : ℝ) + roughCount (k+1) x = roughCount k x := by
        exact_mod_cast roughCount_succ_of_prime hp x
      linarith
    · rw [band_skip a hp, roughCount_succ_of_not_prime hp]
      exact ih

noncomputable def phi (z x : ℝ) : ℝ := roughCount ⌈z⌉₊ x

@[simp] theorem phi_nat (q : ℕ) (x : ℝ) : phi q x = roughCount q x := by
  simp [phi]

theorem halfOpen_real {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    phi a x = phi b x + ∑ q ∈ band ⌈a⌉₊ ⌈b⌉₊, phi q (x/q) := by
  simp only [phi_nat]
  exact halfOpen (Nat.ceil_le_ceil hab) x

noncomputable def rank (a : ℕ) : ℝ := (primesBelow a).card

theorem rank_step {k : ℕ} (hp : k.Prime) : rank (k+1) = rank k + 1 := by
  simp [rank, primesBelow_succ_of_prime hp]

theorem rank_skip {k : ℕ} (hp : ¬k.Prime) : rank (k+1) = rank k := by
  simp [rank, primesBelow_succ_of_not_prime hp]

theorem rank_sum {a k : ℕ} (hak : a ≤ k) :
    ∑ q ∈ band a k, (1-rank q) =
      (3*rank k - rank k^2 - 3*rank a + rank a^2)/2 := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    by_cases hp : k.Prime
    · rw [band_step hak hp, Finset.sum_insert (upper_not_mem _ _), ih, rank_step hp]
      ring
    · rw [band_skip a hp,rank_skip hp]
      exact ih

theorem composite_zero {p : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : x < (p:ℝ)^2) :
    compositeCount p x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hr,hm1,hn⟩ := Finset.mem_filter.mp hm
  obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hmpos,hmx⟩ := Finset.mem_Icc.mp hi
  have hmp : m < p^2 := by
    have hm' : (m:ℝ) ≤ x := (Nat.le_floor_iff hx).mp hmx
    exact_mod_cast hm'.trans_lt h
  exact hmp.ne (composite_rough_eq_square hr hmpos hm1 hn hmp.le)

theorem composite_square {q : ℕ} (hp : q.Prime) :
    compositeCount q ((q:ℝ)^2) = 1 := by
  refine Nat.le_antisymm (compositeCount_le_one le_rfl) ?_
  apply Finset.card_pos.mpr
  refine ⟨q^2,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.one_le_pow _ _ hp.one_le, ?_⟩, ?_⟩,?_,?_⟩⟩
  · exact (Nat.le_floor_iff (by positivity)).mpr (by push_cast; exact le_rfl)
  · intro p hmem hd
    have hp' := (mem_primesBelow.mp hmem).2
    exact (prime_rough_iff hp).mpr le_rfl p hmem (hp'.dvd_of_dvd_pow hd)
  · exact (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)).ne'
  · intro hpr
    have hd : q ∣ q^2 := dvd_pow_self q (by decide : 2 ≠ 0)
    have hlt : q < q^2 := by simpa using pow_lt_pow_right₀ hp.one_lt (by decide : 1 < 2)
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hpr).mp hd)

theorem rough_below_square {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hpx : (p:ℝ) ≤ x)
    (h : x < (p:ℝ)^2) :
    (roughCount p x:ℝ) = (primeCount x : ℝ) + (1-rank p) := by
  have hpart := composite_count_identity hp hpx
  rw [composite_zero ((Nat.cast_nonneg _).trans hpx) h,Nat.cast_zero] at hpart
  unfold rank
  linarith

noncomputable def cubeHit (a : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if a.Prime ∧ x = (a:ℝ)^3 then 1 else 0

theorem cubeHit_le (a : ℕ) (x : ℝ) : cubeHit a x ≤ 1 := by
  unfold cubeHit
  split <;> norm_num

theorem divided_count {q : ℕ} (hq : q.Prime) {x : ℝ} (hx : (q:ℝ)^2 ≤ x)
    (hx' : x ≤ (q:ℝ)^3) :
    (roughCount q (x/q):ℝ) = (primeCount (x/q):ℝ) + (1-rank q) + cubeHit q x := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hqx : (q:ℝ) ≤ x/q := (le_div_iff₀ hq0).mpr (by simpa [sq] using hx)
  rcases hx'.eq_or_lt with h | h
  · have hc : x/q = (q:ℝ)^2 := (div_eq_iff hq0.ne').mpr (by rw [h,pow_succ])
    rw [hc]
    have hpart := composite_count_identity hq.one_le (hc ▸ hqx : (q:ℝ) ≤ (q:ℝ)^2)
    rw [composite_square hq,Nat.cast_one] at hpart
    unfold cubeHit rank
    rw [if_pos ⟨hq,h⟩]
    linarith
  · have hlt := (div_lt_iff₀ hq0).mpr (show x < (q:ℝ)^2*q by simpa [pow_succ] using h)
    rw [rough_below_square hq.one_le hqx hlt]
    simp [cubeHit,h.ne]

theorem cubeHit_sum {a k : ℕ} {x : ℝ}
    (hax : x ≤ (a:ℝ)^3) (hak : a < k) :
    ∑ q ∈ band a k, cubeHit q x = cubeHit a x := by
  apply Finset.sum_eq_single a
  · intro q hq hne
    have haq : (a:ℝ) < q := by
      exact_mod_cast lt_of_le_of_ne (mem_band.mp hq).1 (Ne.symm hne)
    have hlt : x < (q:ℝ)^3 := hax.trans_lt (pow_lt_pow_left₀ haq (Nat.cast_nonneg _) (by decide))
    simp [cubeHit,hlt.ne]
  · intro hm
    have hn : ¬a.Prime := fun hp => hm (mem_band.mpr ⟨le_rfl,hak,hp⟩)
    simp [cubeHit,hn]

end Arratia.Buchstab

namespace Arratia.Buchstab
open Arithmetic Real SmallTail

noncomputable def topIndex (x : ℝ) := ⌊√x⌋₊+1

theorem mem_top {a q : ℕ} {x : ℝ} :
    q ∈ band a (topIndex x) ↔ a ≤ q ∧ (q:ℝ) ≤ √x ∧ q.Prime := by
  rw [mem_band,topIndex,Nat.lt_succ_iff,Nat.le_floor_iff (sqrt_nonneg _)]

theorem terminal_rough {x : ℝ} (hx : 4 ≤ x) :
    (roughCount (topIndex x) x : ℝ) = (primeCount x:ℝ) + (1-rank (topIndex x)) := by
  have h0 : 0 ≤ x := by linarith
  have hk : (topIndex x:ℝ) ≤ x := by
    simp only [topIndex,Nat.cast_succ]
    have h : √x ≤ x-1 := (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
    linarith [Nat.floor_le (sqrt_nonneg x)]
  have hsq : x < ((topIndex x):ℝ)^2 := by
    rw [topIndex,← sqrt_lt h0 (Nat.cast_nonneg _),Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  exact rough_below_square (by unfold topIndex; omega) hk hsq

theorem top_rank (x : ℝ) : rank (topIndex x) = primeCount (√x) := rfl

/-- Exact first-strip equality, including the possible cube at x=z³. -/
theorem first_exact {z x : ℝ} (hz : 2 ≤ z) (hlo : z^2 ≤ x) (hhi : x ≤ z^3) :
    phi z x =
      (primeCount x : ℝ) - (primeCount (√x):ℝ)^2/2 + (primeCount (√x):ℝ)/2
        + rank ⌈z⌉₊ ^ 2/2 - 3*rank ⌈z⌉₊/2 + 1 + cubeHit ⌈z⌉₊ x
        + ∑ q ∈ band ⌈z⌉₊ (topIndex x), (primeCount (x/q) : ℝ) := by
  have hx : 4 ≤ x := by nlinarith
  have hzx := le_sqrt_of_sq_le hlo
  have htop : √x < (topIndex x:ℝ) := by
    rw [topIndex,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have hak : ⌈z⌉₊ ≤ topIndex x := Nat.ceil_le.mpr (hzx.trans htop.le)
  have hax : x ≤ (⌈z⌉₊:ℝ)^3 := hhi.trans
    (pow_le_pow_left₀ (by linarith) (Nat.le_ceil z) 3)
  have hc : ∑ q ∈ band ⌈z⌉₊ (topIndex x), cubeHit q x = cubeHit ⌈z⌉₊ x := by
    rcases hak.eq_or_lt with h | h
    · rw [h,band_same,Finset.sum_empty]
      have hlt : x < (topIndex x:ℝ)^3 := by
        have hsq := (sqrt_lt (by linarith : 0 ≤ x) (Nat.cast_nonneg _)).mp htop
        exact hsq.trans_le (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
      simp [cubeHit,hlt.ne]
    · exact cubeHit_sum hax h
  have hs : ∑ q ∈ band ⌈z⌉₊ (topIndex x), (roughCount q (x/q):ℝ) =
      ∑ q ∈ band ⌈z⌉₊ (topIndex x), ((primeCount (x/q):ℝ) + (1-rank q) + cubeHit q x) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨haq,hqx,hprime⟩ := mem_top.mp hq
    exact divided_count hprime
      ((le_sqrt (Nat.cast_nonneg _) (by linarith)).mp hqx)
      (hax.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast haq) 3))
  rw [phi,halfOpen hak,terminal_rough hx,hs,Finset.sum_add_distrib,Finset.sum_add_distrib,
    hc,rank_sum hak,top_rank]
  ring

theorem first_le {z x : ℝ} (hz : 2 ≤ z) (hlo : z^2 ≤ x) (hhi : x ≤ z^3) :
    phi z x ≤
      (primeCount x : ℝ) - (primeCount (√x):ℝ)^2/2 + (primeCount (√x):ℝ)/2
        + rank ⌈z⌉₊ ^ 2/2 - 3*rank ⌈z⌉₊/2 + 2
        + ∑ q ∈ band ⌈z⌉₊ (topIndex x), (primeCount (x/q) : ℝ) := by
  rw [first_exact hz hlo hhi]
  linarith only [cubeHit_le ⌈z⌉₊ x]

end Arratia.Buchstab
