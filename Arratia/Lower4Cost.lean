module

public import Arratia.Lower4Grid

@[expose] public section

/-!
# Recovering cancellation from the surviving primes

At the left endpoint of each cell we use either exact prime counts
or the analytic lower bound. Every surviving prime is a rough integer.
The resulting credit reduces the negative discrepancy bound.
-/

namespace Arratia.Lower4
open Arithmetic Buchstab SmallTail Real

theorem countLo_le {P : ℕ → ℕ} (hP : ∀ i, i < 80 → (primesBelow (edge i)).card = P i)
    (hπ : PiLower) {i : ℕ} {y : ℝ} (hy : On i y) :
    countLo P i ≤ primeCount y := by
  unfold countLo
  split_ifs with hi
  · rw [← hP i hi]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq,hprime⟩ := mem_primesBelow.mp hq
    exact mem_primesUpTo.mpr ⟨Nat.le_floor (((lt_edge.mp hq).2).le.trans hy.1),hprime⟩
  let n := floorPoint i
  have hn : 216000 ≤ n := by
    have hu : (216000:ℝ) ≤ R^80 := by norm_num [R]
    have h : (216000:ℝ) < (n:ℝ)+1 :=
      (hu.trans (R_mono (by omega : 80 ≤ i))).trans_lt (floorPoint_bounds i).2
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hny : (n:ℝ) ≤ y := (floorPoint_bounds i).1.trans hy.1
  have hmono : primeCount n ≤ primeCount y := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq,hprime⟩ := mem_primesUpTo.mp hq
    exact mem_primesUpTo.mpr ⟨hq.trans (Nat.floor_mono hny),hprime⟩
  have hlog := log_le_log (zero_lt_one.trans hn1) (floorPoint_bounds i).1
  rw [log_pow] at hlog
  have hb : log n ≤ 155*i/1000 := by
    linarith only [hlog, mul_le_mul_of_nonneg_left R_log.2 (Nat.cast_nonneg i)]
  have hleft := (div_le_iff₀ (log_pos hn1)).mp (hπ n hn)
  have hright := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (primeCount n))
  have h : 953*n ≤ primeCount n * (155*i) := by
    have h' : (953:ℝ)*n ≤ primeCount n * (155*i:ℝ) := by linarith only [hleft,hright]
    exact_mod_cast h'
  apply le_trans _ hmono
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 155*i)
  exact (Nat.div_mul_le_self (953*n) _).trans h

theorem count_survivors (p : ℕ) {y : ℝ} (hy : 1 ≤ y) (hp : 1 ≤ p) :
    primeCount y + 1 ≤ roughCount p y + (primesBelow p).card := by
  rcases le_or_gt (p:ℝ) y with hpy|hpy
  · have hc := composite_count_identity hp hpy
    have h : (primeCount y:ℝ) + 1 ≤ roughCount p y + ((primesBelow p).card:ℝ) := by
      linarith only [hc, Nat.cast_nonneg (α:=ℝ) (compositeCount p y)]
    exact_mod_cast h
  have hπ : primeCount y ≤ (primesBelow p).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq,hprime⟩ := mem_primesUpTo.mp hq
    exact mem_primesBelow.mpr ⟨hq.trans_lt ((Nat.floor_lt (by linarith)).mpr hpy),hprime⟩
  have hone : 1 ≤ roughCount p y := by
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨le_rfl,Nat.le_floor (by simpa using hy)⟩, rough_one _⟩⟩
  omega

theorem credit_le {P : ℕ → ℕ} (hP : ∀ i, i < 80 → (primesBelow (edge i)).card = P i)
    (hπ : PiLower) {k i A W B p : ℕ} (hc : Cell k A W B (P k))
    (hp1 : 1 ≤ p) (hp : p ≤ edge (k+1)) {y : ℝ} (hy : On i y) :
    credit P B i * y ≤ D * (roughCount p y:ℝ) := by
  have hcard : (primesBelow p).card ≤ B := by
    rw [← hc.after]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq,hprime⟩ := mem_primesBelow.mp hq
    exact mem_primesBelow.mpr ⟨hq.trans_le hp,hprime⟩
  have hsub : countLo P i + 1 - B ≤ roughCount p y := by
    have := countLo_le hP hπ hy
    have := count_survivors p hy.ge_one hp1
    omega
  have hmul : (credit P B i:ℝ) * 7^(i+1) ≤
      ((countLo P i + 1 - B:ℕ):ℝ) * D * 6^(i+1) := by
    exact_mod_cast Nat.div_mul_le_self ((countLo P i + 1 - B) * D * 6^(i+1)) (7^(i+1))
  apply le_trans (mul_le_mul_of_nonneg_left hy.2.le (Nat.cast_nonneg (credit P B i)))
  rw [R, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply hmul.trans
  rw [mul_comm (D:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hsub)
    D_pos.le) (by positivity)

theorem alpha_le {k A W B b p : ℕ} (hc : Cell k A W B b)
    (hp : edge k ≤ p) : D * alpha p ≤ A :=
  (mul_le_mul_of_nonneg_left (ThetaSeven.alpha_antitone hp) D_pos.le).trans hc.alpha_le

theorem error_neg_of_credit {P : ℕ → ℕ} (hP : ∀ i, i < 80 → (primesBelow (edge i)).card = P i)
    (hπ : PiLower) {k i A W B p v : ℕ} (hc : Cell k A W B (P k))
    (hp1 : 1 ≤ p) (hp : Within k p) {y : ℝ} (hy : On i y)
    (hcost : A ≤ v + credit P B i) :
    D * (-error p y) ≤ v * y := by
  have h1 : (A:ℝ) ≤ (v:ℝ) + credit P B i := by exact_mod_cast hcost
  have h2 := mul_le_mul_of_nonneg_right ((alpha_le hc hp.1).trans h1) hy.pos.le
  have h3 := credit_le hP hπ hc hp1 hp.2 hy
  unfold error
  linarith only [h2,h3]

theorem error_trivial {k A W B b p : ℕ} (hc : Cell k A W B b) (hp : edge k ≤ p)
    {y : ℝ} (hy : 0 ≤ y) :
    D * (-error p y) ≤ A * y ∧ D * error p y ≤ D * y := by
  unfold error
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (alpha_le hc hp) hy,
      mul_nonneg D_pos.le (Nat.cast_nonneg (α:=ℝ) (roughCount p y))]
  apply mul_le_mul_of_nonneg_left _ D_pos.le
  apply (sub_le_self _ (mul_nonneg hy (alpha_nonneg p))).trans
  have h : roughCount p y ≤ ⌊y⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using!
      Finset.card_filter_le (Finset.Icc 1 ⌊y⌋₊) (Rough p)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy)

end Arratia.Lower4
