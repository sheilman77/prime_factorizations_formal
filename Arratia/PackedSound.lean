module

public import Arratia.PackedCount

@[expose] public section

/-!
# Coverage and soundness for adaptive subdivision

For each interval we compare the count at the right endpoint to an
affine budget evaluated at the left endpoint. The lower slope applies
if an interval straddles the change of slope at 20000.
-/

namespace Arratia.Packed
open Arithmetic

def Fit (p m : ℕ) : Prop :=
  10000*(roughCount p m:ℝ) + 2500*p ≤ 10000*alpha p*m + 9000 +
    (if m < 20000 then (58:ℝ) else 25)*m

def Covered (p s n : ℕ) : Prop :=
  ∀ m : ℕ, s ≤ m → m < s+n → p^2 < m → 250000 < p*m → Fit p m

theorem end_count {p m z : ℕ} (hm : m < z) :
    roughCount p m ≤ Scan.countBefore p z := by
  rw [← Scan.count_eq]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm',hr⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hm').trans_le hm),hr⟩

theorem enough_sound {p s n x : ℕ} (hs : 0 < s) (hn : n < 65535)
    (h : Valid p s n x)
    (he : enough p (Scan.num p) (Scan.prim p) s n (Scan.countBefore p s) x = true) :
    Covered p s n := by
  intro m hsm hm h2 htri
  simp only [enough,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with (h1|h1)|he
  · omega
  · have ht := (Nat.mul_le_mul_left p (show m ≤ s+n-1 by omega)).trans h1
    omega
  rw [← (pop_correct hs hn h).2] at he
  let t : ℕ := if s+n ≤ 20000 then 58 else 25
  have hb : (0:ℝ) < Scan.prim p := by exact_mod_cast Scan.prim_pos p
  have he' : (10000*(Scan.countBefore p (s+n):ℝ)+2500*p) * Scan.prim p ≤
      10000*(Scan.num p:ℝ)*s + (9000+(t:ℝ)*s) * Scan.prim p := by
    exact_mod_cast he
  rw [Scan.num_eq] at he'
  have hu : (10000*(Scan.countBefore p (s+n):ℝ)+2500*p) ≤
      10000*alpha p*s + 9000 + (t:ℝ)*s := by
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith only [he']
  have hsm' : (s:ℝ) ≤ m := by exact_mod_cast hsm
  have hb' : (t:ℝ) ≤ (if m < 20000 then (58:ℝ) else 25) := by
    unfold t
    split_ifs <;> first | norm_num; done | omega
  have hc : (roughCount p m:ℝ) ≤ Scan.countBefore p (s+n) :=
    by exact_mod_cast (end_count (p:=p) hm)
  unfold Fit
  linarith only [hu,hc,mul_le_mul_of_nonneg_left hsm' (alpha_nonneg p),
    mul_le_mul hb' hsm' (Nat.cast_nonneg s) ((Nat.cast_nonneg t).trans hb')]

theorem split_sound {p : ℕ} (k s x : ℕ) (hs : 0 < s) (hk : k ≤ 15)
    (h : Valid p s (2^k) x)
    (he : split p (Scan.num p) (Scan.prim p) k s (Scan.countBefore p s) x = true) :
    Covered p s (2^k) := by
  have hm : 2^k < 65535 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (by decide)
  induction k generalizing s x with
  | zero =>
    rw [split] at he
    exact enough_sound hs hm h he
  | succ k ih =>
    rw [split,Bool.or_eq_true] at he
    rcases he with he|he
    · exact enough_sound hs hm h he
    rw [pow_succ, Nat.mul_two] at h hm ⊢
    have hn : 2^k < 65535 := by omega
    have hl := left h
    have hr := right h
    simp only [Bool.and_eq_true] at he
    obtain ⟨ha,hb⟩ := he
    rw [←(pop_correct hs hn hl).2] at hb
    have hleft := ih s _ hs (by omega) hl ha hn
    have hright := ih (s+2^k) _ (Nat.add_pos_left hs _) (by omega) hr hb hn
    intro m hlo hhi
    by_cases hmid : m < s+2^k
    · exact hleft m hlo hmid
    exact hright m (by omega) (by omega)

theorem run_sound {p : ℕ} (hp : 2 ≤ p) (k s : ℕ) (hs : 0 < s)
    (he : run p (Scan.num p) (Scan.prim p) k s (Scan.countBefore p s) = true) :
    Covered p s (k*32768) := by
  induction k generalizing s with
  | zero => intro m hl hu; omega
  | succ k ih =>
    rw [run] at he
    obtain ⟨hseg,htail⟩ := (Bool.and_eq_true _ _).mp he
    have hv : Valid p s 32768 (sieve s 32768 (p-2)) := by
      have ht := sieve_valid s 32768 (p-2)
      rw [Nat.sub_add_cancel hp] at ht
      exact ht
    have hx := split_sound (p:=p) 15 s _ hs le_rfl hv hseg
    rw [←(pop_correct hs (by decide) hv).2] at htail
    intro m hlo hhi
    by_cases hm : m < s+32768
    · exact hx m hlo hm
    exact ih (s+32768) (by omega) htail m (by omega) (by omega)

theorem row_sound {p k : ℕ} (hp : 2 ≤ p) (h : row p k = true) :
    Covered p 1 (k*32768) := by
  apply run_sound hp k 1 (by decide)
  have hc : Scan.countBefore p 1 = 0 := by
    simp [Scan.countBefore]
  simpa only [row,Scan.table_eq,hc] using h

end Arratia.Packed
