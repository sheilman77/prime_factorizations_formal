module

public import Arratia.Arithmetic

@[expose] public section

/-! Exact finite comparison of the inclusion-exclusion error against a power. -/

namespace Arratia.SmallTail
open Arratia.Arithmetic

theorem tail_margin_interval {l p u k : ℕ} (hl : l ≤ p) (hu : p < u)
    (hk : (primesBelow u).card = k)
    (h : 1024 * (2 ^ k + u ^ 2 + u) ≤ l ^ 8) :
    1024 * (2 ^ (primesBelow p).card + p ^ 2 + p) ≤ p ^ 8 := by
  have hsub : primesBelow p ⊆ primesBelow u := by
    intro q hq
    obtain ⟨hqp,hq'⟩ := mem_primesBelow.mp hq
    exact mem_primesBelow.mpr ⟨hqp.trans hu,hq'⟩
  have hcard := (Finset.card_le_card hsub).trans hk.le
  exact (Nat.mul_le_mul_left 1024 (Nat.add_le_add (Nat.add_le_add
    (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)
    (Nat.pow_le_pow_left hu.le 2)) hu.le)).trans
    (h.trans (Nat.pow_le_pow_left hl 8))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem small_tail_margin {p : ℕ} (hl : 7 ≤ p) (hh : p < 241) :
    1024 * (2 ^ (primesBelow p).card + p ^ 2 + p) ≤ p ^ 8 := by
  by_cases h16 : p < 16
  · exact tail_margin_interval (k := 6) hl h16 (by decide +kernel) (by decide)
  by_cases h32 : p < 32
  · exact tail_margin_interval (k := 11) (Nat.le_of_not_gt h16) h32 (by decide +kernel) (by decide)
  by_cases h64 : p < 64
  · exact tail_margin_interval (k := 18) (Nat.le_of_not_gt h32) h64 (by decide +kernel) (by decide)
  by_cases h128 : p < 128
  · exact tail_margin_interval (k := 31) (Nat.le_of_not_gt h64) h128 (by decide +kernel) (by decide)
  by_cases h192 : p < 192
  · exact tail_margin_interval (k := 43) (Nat.le_of_not_gt h128) h192 (by decide +kernel) (by decide)
  by_cases h224 : p < 224
  · exact tail_margin_interval (k := 48) (Nat.le_of_not_gt h192) h224 (by decide +kernel) (by decide)
  exact tail_margin_interval (k := 52) (Nat.le_of_not_gt h224) hh (by decide +kernel) (by decide)

end Arratia.SmallTail
