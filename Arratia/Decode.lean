module

public import Arratia.Deficit

@[expose] public section

/-!
# Restoring the sampled exponents from the integer source

Unique factorization gives a deterministic inverse on the support.
The inverse carries an entire coupling to the list formulation and
preserves atom probabilities. This avoids a countable sum of possibly
different rational numbers when proving rationality.
-/

namespace Arratia.Geometric
open Probability Deficit

def decode (n m : ℕ) : List ℕ := (primeList n).map fun p => m.factorization p

theorem decode_aux {ps es : List ℕ} (hprime : ∀ q ∈ ps, q.Prime)
    (hnd : ps.Nodup) (hlen : es.length = ps.length) :
    ps.map (fun p => (sourceInteger ps es).factorization p) = es := by
  induction ps generalizing es with
  | nil =>
    have he := List.length_eq_zero_iff.mp hlen
    simp [he]
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      obtain ⟨hnp,hps⟩ := List.nodup_cons.mp hnd
      have hp := hprime p (by simp)
      have hrest : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
      rw [List.map_cons, sourceInteger_factorization_head hp hrest hnp]
      congr 1
      refine Eq.trans ?_ (ih hrest hps (by simpa using hlen))
      apply List.map_congr_left
      intro q hq
      exact sourceInteger_factorization_tail hp hrest (fun he => hnp (he.symm ▸ hq)) e es

theorem decode_encode {n : ℕ} {es : List ℕ}
    (hes : es ∈ (exponentVector (primeList n)).support) :
    decode n (sourceInteger (primeList n) es) = es :=
  decode_aux (fun _ h => (mem_primeList.mp h).1) (primeList_nodup n) (exponentVector_length hes)

theorem encode_decode {n m : ℕ} (hm : m ∈ (sourceLaw n).support) :
    sourceInteger (primeList n) (decode n m) = m := by
  obtain ⟨es,hes,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  rw [decode_encode hes]

theorem decode_sourceLaw (n : ℕ) :
    (sourceLaw n).map (decode n) = exponentVector (primeList n) := by
  rw [sourceLaw, PMF.map_comp]
  exact (pmf_map_congr_support _ _ id (fun _ h => decode_encode h)).trans (PMF.map_id _)

def decodePair (n : ℕ) (mk : ℕ × ℕ) : List ℕ × ℕ := (decode n mk.1, mk.2)

variable {n : ℕ} {hn : 0 < n} {μ : PMF (ℕ × ℕ)}

theorem first_mem_source (hμ : μ.map Prod.fst = sourceLaw n)
    {x : ℕ × ℕ} (hx : x ∈ μ.support) : x.1 ∈ (sourceLaw n).support := by
  rw [← hμ]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩

theorem decodePair_injOn (hμ : μ.map Prod.fst = sourceLaw n) :
    Set.InjOn (decodePair n) μ.support := by
  intro x hx y hy h
  apply Prod.ext
  · have h₁ : decode n x.1 = decode n y.1 := congrArg Prod.fst h
    exact (encode_decode (first_mem_source hμ hx)).symm.trans
      ((congrArg (sourceInteger (primeList n)) h₁).trans (encode_decode (first_mem_source hμ hy)))
  · exact congrArg (fun x : List ℕ × ℕ => x.2) h

theorem decodePair_coupling (hμ : IsCoupling μ (sourceLaw n) (uniformInitial n hn)) :
    IsCoupling (μ.map (decodePair n)) (exponentVector (primeList n)) (uniformInitial n hn) := by
  unfold decodePair
  simpa only [decode_sourceLaw, PMF.map_id, id_eq] using map_isCoupling hμ (decode n) id

theorem decodePair_supported (hμ : IsCoupling μ (sourceLaw n) (uniformInitial n hn))
    (hs : Supported (fun m k => Hall.OnePrimeCompatible k m) μ) :
    Supported (fun es k => coordinateDeficit n k es ≤ 1) (μ.map (decodePair n)) := by
  intro es k h
  obtain ⟨⟨m,t⟩,hmt,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  change (decode n m, t) = (es,k) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨_,ht,htn⟩ := coupling_support_bounds hμ hmt
  have hm : m ∈ (sourceLaw n).support := first_mem_source hμ.1 hmt
  have hlen : (decode n m).length = (primeList n).length := by simp [decode]
  apply (compatible_sourceInteger_iff_coordinateDeficit_le_one ht htn hlen).mp
  rw [encode_decode hm]
  exact hs m t hmt

end Arratia.Geometric
