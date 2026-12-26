module

public import Arratia.Affine
public import Arratia.Remaining

@[expose] public section

/-! # The entire half-line above sixteen million for thresholds up to 311 -/

namespace Arratia.Affine
open Arithmetic Real Bonferroni

theorem log131 {p : ℕ} (h : 131 ≤ p) : (48:ℝ)/10 ≤ log p := by
  have ht := (Grid.log64 (q:=131) (by decide)).1
  have hh : 48 * Grid.scale ≤ 10 * 693147 * (131^64).log2 := by decide +kernel
  have hh' : (48:ℝ) * Grid.scale ≤ 10 * 693147 * (131^64).log2 := by exact_mod_cast hh
  norm_num only [Grid.scale,Nat.cast_ofNat] at ht hh'
  exact le_trans (by linarith only [ht,hh'] : (48:ℝ)/10 ≤ log 131)
    (log_le_log (by norm_num) (by exact_mod_cast h))

theorem log241 {p : ℕ} (h : 241 ≤ p) : (54:ℝ)/10 ≤ log p := by
  have ht := (Grid.log64 (q:=241) (by decide)).1
  have hh : 54 * Grid.scale ≤ 10 * 693147 * (241^64).log2 := by decide +kernel
  have hh' : (54:ℝ) * Grid.scale ≤ 10 * 693147 * (241^64).log2 := by exact_mod_cast hh
  norm_num only [Grid.scale,Nat.cast_ofNat] at ht hh'
  exact le_trans (by linarith only [ht,hh'] : (54:ℝ)/10 ≤ log 241)
    (log_le_log (by norm_num) (by exact_mod_cast h))

theorem medium_master {p m : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hu : p ≤ 311)
    (hm : 16000000 ≤ m) : Master p m := by
  have hpm : p ≤ m := by omega
  have hm0 : 0 < m := by omega
  have h216 : 216000 ≤ m := by omega
  have hp' : (p:ℝ) ≤ 311 := by exact_mod_cast hu
  have hlo := Packed.logLow h43
  by_cases h1 : m ≤ 60000000
  · have hlog : log m ≤ (18:ℝ) := by
      simpa using Packed.logBound hm0 h1 (L:=18) (by decide +kernel)
    have hm' : (16000000:ℝ) ≤ m := by exact_mod_cast hm
    by_cases hs : p ≤ 131
    · exact bound hp h43 hpm h216 hp' hm' hlog hlo (by norm_num)
        (small h43 hs) (by norm_num) (by norm_num)
    by_cases hs' : p ≤ 241
    · exact bound hp h43 hpm h216 hp' hm' hlog (log131 (by omega)) (by norm_num)
        (medium h43 hs') (by norm_num) (by norm_num)
    exact bound hp h43 hpm h216 hp' hm' hlog (log241 (by omega)) (by norm_num)
      (large h43 hu) (by norm_num) (by norm_num)
  by_cases h2 : m ≤ 1000000000
  · have hlog : log m ≤ (21:ℝ) := by
      simpa using Packed.logBound hm0 h2 (L:=21) (by decide +kernel)
    have hm' : (60000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h1
    by_cases hs : p ≤ 131
    · exact bound hp h43 hpm h216 hp' hm' hlog hlo (by norm_num)
        (small h43 hs) (by norm_num) (by norm_num)
    by_cases hs' : p ≤ 241
    · exact bound hp h43 hpm h216 hp' hm' hlog (log131 (by omega)) (by norm_num)
        (medium h43 hs') (by norm_num) (by norm_num)
    exact bound hp h43 hpm h216 hp' hm' hlog (log241 (by omega)) (by norm_num)
      (large h43 hu) (by norm_num) (by norm_num)
  by_cases h3 : m ≤ 50000000000
  · have hlog : log m ≤ (25:ℝ) := by
      simpa using Packed.logBound hm0 h3 (L:=25) (by decide +kernel)
    have hm' : (1000000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h2
    exact bound hp h43 hpm h216 hp' hm' hlog hlo (by norm_num)
      (fourth h43 hu) (by norm_num) (by norm_num)
  by_cases h4 : p^15 ≤ m
  · exact LongRange.master_fifteenth_power hp (by exact_mod_cast h4)
  have hlog : log m ≤ (87:ℝ) := by
    have hb : m ≤ 311^15 := (le_of_not_ge h4).trans (Nat.pow_le_pow_left hu 15)
    simpa using Packed.logBound hm0 hb (L:=87) (by decide +kernel)
  have hm' : (50000000000:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h3
  exact bound hp h43 hpm h216 hp' hm' hlog hlo (by norm_num)
    (fourth19 h43 hu) (by norm_num) (by norm_num)

end Arratia.Affine
