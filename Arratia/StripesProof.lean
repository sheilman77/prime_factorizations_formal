module

public import Arratia.Stripes
public import Arratia.PackedSound
public import Arratia.SmallTailSieve

@[expose] public section

/-!
# Soundness of the shared sieve

Ready means that every represented prime row starts with the true
number of survivors strictly below s. Each batch simultaneously
preserves that property and certifies every relevant inequality.
-/

namespace Arratia.Stripes
open Packed Scan Arithmetic

def Ready (s : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | k+1, p, c =>
    if p.Prime then
      c%radix = countBefore p s ∧ Ready s k (p+1) (c/radix)
    else Ready s k (p+1) c

def Success (k p s t : ℕ) :=
  ∀ q : ℕ, q.Prime → 43 ≤ q → p ≤ q → q < p+k →
    ∀ m : ℕ, s ≤ m → m < t → q^2 < m → 250000 < q*m → Fit q m

def Segment (k s t c d : ℕ) :=
  Ready s k 2 c → Ready t k 2 d ∧ Success k 2 s t

theorem combine {k s t u c d e : ℕ}
    (h1 : Segment k s t c d) (h2 : Segment k t u d e) : Segment k s u c e := by
  intro hc
  obtain ⟨hd,ht⟩ := h1 hc
  obtain ⟨he,hu⟩ := h2 hd
  refine ⟨he,fun p hp h43 hlo hhi m hs hm => ?_⟩
  by_cases hl : m < t
  · exact ht p hp h43 hlo hhi m hs hl
  exact hu p hp h43 hlo hhi m (by omega) hm

theorem cross {p x s n : ℕ} (hp : 2 ≤ p) (hv : Valid p s n x) :
    Valid (p+1) s n (x ^^^ (x &&& multiples p s n)) := by
  intro j
  rw [erase_bit,hv,rough_step hp]
  by_cases hd : 16 ∣ j
  · obtain ⟨i,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
    by_cases hi : i<n
    · rw [multiple_bits (by omega) hi]
      simp only [dvd_mul_right,hi,true_and]
    simp [hi]
  simp [hd]

theorem keep {p x s n : ℕ} (hp : ¬p.Prime) (hv : Valid p s n x) :
    Valid (p+1) s n x := by
  intro j
  rw [hv]
  simp only [Rough,SmallTail.primesBelow_succ_of_not_prime hp]

theorem visit_sound {s : ℕ} (hs : 0 < s) (k p x c d : ℕ) (hp : 2 ≤ p)
    (hv : Valid p s 32768 x) (hc : Ready s k p c)
    (h : visit s k p (num p) (prim p) x c d = true) :
    Ready (s+32768) k p d ∧ Success k p s (s+32768) := by
  induction k generalizing p x c d with
  | zero => exact ⟨trivial,fun q _ _ hl hu => by omega⟩
  | succ k ih =>
    rw [Ready] at hc ⊢
    rw [visit] at h
    by_cases hq : p.Prime
    · rw [if_pos hq] at hc ⊢
      simp only [if_pos ((test_prime hp).mpr hq),Bool.and_eq_true,decide_eq_true_eq,
        Bool.or_eq_true] at h
      obtain ⟨⟨hcnt,hfit⟩,ht⟩ := h
      rw [hc.1] at hcnt hfit
      have hn := (pop_correct hs (by decide) hv).2
      rw [← hn] at hcnt
      rw [←(show num (p+1) = num p*(p-1) by rw [num_succ,if_pos hq]),
        ←(show prim (p+1) = prim p*p by rw [prim_succ,if_pos hq])] at ht
      obtain ⟨hh,hg⟩ := ih (p+1) _ _ _ (by omega) (cross hp hv) hc.2 ht
      refine ⟨⟨hcnt.symm,hh⟩,fun q hq' h43 hlo hhi => ?_⟩
      by_cases he : q=p
      · subst q
        exact split_sound 15 s x hs le_rfl hv (hfit.resolve_left (by omega))
      exact hg q hq' h43 (by omega) (by omega)
    · rw [if_neg hq] at hc ⊢
      rw [if_neg (mt (test_prime hp).mp hq)] at h
      have h' : visit s k (p+1) (num (p+1)) (prim (p+1)) x c d = true := by
        rw [num_succ,prim_succ,if_neg hq,if_neg hq]
        exact h
      obtain ⟨hh,hg⟩ := ih (p+1) x c d (by omega) (keep hq hv) hc h'
      refine ⟨hh,fun q hp' h43 hlo hhi => hg q hp' h43 ?_ (by omega)⟩
      have : q ≠ p := by rintro rfl; contradiction
      omega

theorem check_sound {k s c d : ℕ} (hs : 0 < s) (h : check k s c d = true) :
    Segment k s (s+32768) c d := by
  intro hc
  apply visit_sound hs k 2 (ones 16 32768) c d le_rfl (sieve_valid s 32768 0) hc
  exact h

def finalCount : ℕ → List ℕ → ℕ
  | c, [] => c
  | _, d::ds => finalCount d ds

theorem batch_sound {k : ℕ} (ds : List ℕ) (s c : ℕ) (hs : 0 < s)
    (h : batch k s c ds = true) : Segment k s (s+ds.length*32768) c (finalCount c ds) := by
  induction ds generalizing s c with
  | nil => exact fun hc => ⟨hc,fun _ _ _ _ _ _ hl hu => by simp at hu; omega⟩
  | cons d ds ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (ds.length*32768),←Nat.add_assoc,
        finalCount]
    exact combine (check_sound hs h.1) (ih _ _ (by omega) h.2)

theorem checked {k s c r d : ℕ} {ds : List ℕ}
    (h : batch k s c ds = true) (hr : s+ds.length*32768 = r) (hd : finalCount c ds = d)
    (hs : 0 < s := by decide) : Segment k s r c d := by
  subst r d
  exact batch_sound ds s c hs h

theorem start (k p : ℕ) : Ready 1 k p 0 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    have hc : countBefore p 1 = 0 := by simp [countBefore]
    rw [Ready]
    split <;> simp [hc,ih]

def Agree : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, p, c, d =>
    if p.Prime then decide (c%radix = d%radix) && Agree k (p+1) (c/radix) (d/radix)
    else Agree k (p+1) c d

theorem shrink {s : ℕ} (k n p c d : ℕ) (hk : k ≤ n)
    (ha : Agree k p c d = true) (hr : Ready s n p c) : Ready s k p d := by
  induction k generalizing n p c d with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Agree] at ha
      rw [Ready] at hr ⊢
      by_cases hp : p.Prime
      · rw [if_pos hp,Bool.and_eq_true,decide_eq_true_eq] at ha
        rw [if_pos hp] at hr ⊢
        exact ⟨ha.1.symm.trans hr.1, ih n _ _ _ (by omega) ha.2 hr.2⟩
      rw [if_neg hp] at hr ha ⊢
      exact ih n _ _ _ (by omega) ha hr

end Arratia.Stripes
