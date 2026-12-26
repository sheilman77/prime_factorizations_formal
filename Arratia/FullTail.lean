module

public import Arratia.WheelProof
public import Arratia.Medium

@[expose] public section

/-!
# Completion of the tail through threshold 601

A full period with seven primes gives the initial absolute error 6.
Each further prime at most doubles the absolute error. The alternating
bound uses the first two or four levels after this initial sieve.
-/

namespace Arratia.Affine
open Arithmetic Real Bonferroni SmallTail

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (hw : Wheel.Checked 0 510510 0 92160)
include hw

theorem seed23 (y : ℝ) (hy : 0 ≤ y) : |error 23 y| ≤ 12 := by
  rw [error_unchanged (show primesBelow 23 = primesBelow 20 by decide)]
  exact (error_step_abs (p:=19) (by decide) (z:=6) (fun {x} => Wheel.seed hw x) hy).trans
    (by norm_num)

theorem seed29 (y : ℝ) (hy : 0 ≤ y) : |error 29 y| ≤ 24 := by
  rw [error_unchanged (show primesBelow 29 = primesBelow 24 by decide)]
  exact (error_step_abs (p:=23) (by decide) (z:=12) (fun {x} => seed23 hw x) hy).trans
    (by norm_num)

theorem seed31 (y : ℝ) (hy : 0 ≤ y) : |error 31 y| ≤ 48 := by
  rw [error_unchanged (show primesBelow 31 = primesBelow 30 by decide)]
  exact (error_step_abs (p:=29) (by decide) (z:=24) (fun {x} => seed29 hw x) hy).trans
    (by norm_num)

omit hw in
theorem log311 {p : ℕ} (h : 311 ≤ p) : (57:ℝ)/10 ≤ log p := by
  have ht := (Grid.log64 (q:=311) (by decide)).1
  have hh : 57 * Grid.scale ≤ 10 * 693147 * (311^64).log2 := by decide +kernel
  have hh' : (57:ℝ) * Grid.scale ≤ 10 * 693147 * (311^64).log2 := by exact_mod_cast hh
  norm_num only [Grid.scale,Nat.cast_ofNat] at ht hh'
  exact le_trans (by linarith only [ht,hh'] : (57:ℝ)/10 ≤ log 311)
    (log_le_log (by norm_num) (by exact_mod_cast h))

omit hw in
theorem log463 {p : ℕ} (h : 463 ≤ p) : (61:ℝ)/10 ≤ log p := by
  have ht := (Grid.log64 (q:=463) (by decide)).1
  have hh : 61 * Grid.scale ≤ 10 * 693147 * (463^64).log2 := by decide +kernel
  have hh' : (61:ℝ) * Grid.scale ≤ 10 * 693147 * (463^64).log2 := by exact_mod_cast hh
  norm_num only [Grid.scale,Nat.cast_ofNat] at ht hh'
  exact le_trans (by linarith only [ht,hh'] : (61:ℝ)/10 ≤ log 463)
    (log_le_log (by norm_num) (by exact_mod_cast h))

theorem short463 {p : ℕ} (h : 311 ≤ p) (hu : p ≤ 463) : Below p 5710 40000 := by
  apply checked_with (r:=23) (d:=12) 440 false (by decide) (by omega) hu
    (by norm_num; exact seed23 hw)
  decide +kernel

theorem short601 {p : ℕ} (h : 311 ≤ p) (hu : p ≤ 601) : Below p 6792 61900 := by
  apply checked_with (r:=23) (d:=12) 578 false (by decide) (by omega) hu
    (by norm_num; exact seed23 hw)
  decide +kernel

theorem long601 {p : ℕ} (h : 311 ≤ p) (hu : p ≤ 601) : Below p 4421 238000 := by
  apply checked_with (r:=31) (d:=48) 570 false (by decide) (by omega) hu
    (by norm_num; exact seed31 hw)
  decide +kernel

theorem last601 {p : ℕ} (h : 311 ≤ p) (hu : p ≤ 601) : Below p 205 26600000 := by
  apply checked_with (r:=19) (d:=6) 582 true (by decide) (by omega) hu
    (by norm_num; exact Wheel.seed hw)
  decide +kernel

theorem full_tail {p m : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hu : p ≤ 601)
    (hm : 33554432 ≤ m) : Master p m := by
  by_cases hs : p ≤ 311
  · exact medium_master hp h43 hs (by omega)
  have h311 : 311 ≤ p := by omega
  have hpm : p ≤ m := by omega
  have hm0 : 0 < m := by omega
  have h216 : 216000 ≤ m := by omega
  have hp' : (p:ℝ) ≤ 601 := by exact_mod_cast hu
  by_cases h60000000 : m ≤ 60000000
  · have hlog : log m ≤ (18:ℝ) := by
      simpa using Packed.logBound hm0 h60000000 (L:=18) (by decide +kernel)
    have hm' : (33554432:ℝ) ≤ m := by exact_mod_cast hm
    by_cases h463 : p ≤ 463
    · exact bound hp h43 hpm h216 hp' hm' hlog (log311 h311) (by norm_num)
        (short463 hw h311 h463) (by norm_num) (by norm_num)
    exact bound hp h43 hpm h216 hp' hm' hlog (log463 (by omega)) (by norm_num)
      (short601 hw h311 hu) (by norm_num) (by norm_num)
  by_cases h165000000 : m ≤ 165000000
  · have hlog : log m ≤ (19:ℝ) := by
      simpa using Packed.logBound hm0 h165000000 (L:=19) (by decide +kernel)
    have hm' : (60000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h60000000
    by_cases h463 : p ≤ 463
    · exact bound hp h43 hpm h216 hp' hm' hlog (log311 h311) (by norm_num)
        (short463 hw h311 h463) (by norm_num) (by norm_num)
    exact bound hp h43 hpm h216 hp' hm' hlog (log463 (by omega)) (by norm_num)
      (short601 hw h311 hu) (by norm_num) (by norm_num)
  by_cases h1000000000 : m ≤ 1000000000
  · have hlog : log m ≤ (21:ℝ) := by
      simpa using Packed.logBound hm0 h1000000000 (L:=21) (by decide +kernel)
    have hm' : (165000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h165000000
    exact bound hp h43 hpm h216 hp' hm' hlog (log311 h311) (by norm_num)
      (long601 hw h311 hu) (by norm_num) (by norm_num)
  by_cases h9000000000 : m ≤ 9000000000
  · have hlog : log m ≤ (23:ℝ) := by
      simpa using Packed.logBound hm0 h9000000000 (L:=23) (by decide +kernel)
    have hm' : (1000000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h1000000000
    exact bound hp h43 hpm h216 hp' hm' hlog (log311 h311) (by norm_num)
      (long601 hw h311 hu) (by norm_num) (by norm_num)
  by_cases h1000000000000 : m ≤ 1000000000000
  · have hlog : log m ≤ (28:ℝ) := by
      simpa using Packed.logBound hm0 h1000000000000 (L:=28) (by decide +kernel)
    have hm' : (9000000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h9000000000
    exact bound hp h43 hpm h216 hp' hm' hlog (log311 h311) (by norm_num)
      (last601 hw h311 hu) (by norm_num) (by norm_num)
  by_cases h15 : p^15 ≤ m
  · exact LongRange.master_fifteenth_power hp (by exact_mod_cast h15)
  have hlog : log m ≤ (97:ℝ) := by
    have hb : m ≤ 601^15 := (le_of_not_ge h15).trans (Nat.pow_le_pow_left hu 15)
    simpa using Packed.logBound hm0 hb (L:=97) (by decide +kernel)
  have hm' : (1000000000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h1000000000000
  exact bound hp h43 hpm h216 hp' hm' hlog (log311 h311) (by norm_num)
    (last601 hw h311 hu) (by norm_num) (by norm_num)

end Arratia.Affine
