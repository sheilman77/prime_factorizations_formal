module

public import Arratia.LastTwoWord

@[expose] public section

/-!
# Integral arc flows from weighted reachability

A final arc can be erased while its starting vertex remains reachable.
Induction on the set of arcs therefore routes a single demand without
using any arc twice. Adding these routings gives the required bound
even in a directed graph with cycles.
-/

namespace Arratia.Sparse

open scoped BigOperators

variable {V : Type} [DecidableEq V]

/-- If a walk uses the erased edge, its prefix before the first occurrence
already reaches the starting vertex of that edge. -/
private theorem erase_or_start {E : Finset (V × V)} {a b : V} (x y : V)
    (h : Relation.ReflTransGen (fun u v => (u,v) ∈ E) a b) :
    Relation.ReflTransGen (fun u v => (u,v) ∈ E.erase (x,y)) a b ∨
      Relation.ReflTransGen (fun u v => (u,v) ∈ E.erase (x,y)) a x := by
  induction h with
  | refl => exact .inl .refl
  | @tail u v _ he ih =>
    rcases ih with h|h
    · by_cases hh : (u,v) = (x,y)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        exact .inr h
      exact .inl (h.tail (Finset.mem_erase.mpr ⟨hh,he⟩))
    exact .inr h

private theorem route_one {E : Finset (V × V)} {a b : V} (w : ℕ)
    (h : 0 < w → Relation.ReflTransGen (fun u v => (u,v) ∈ E) a b) :
    ∃ f : V × V → ℕ, (∀ e, f e ≤ w) ∧
      ∀ v, (∑ e ∈ E, if e.2 = v then f e else 0) + (if a = v then w else 0) =
        (∑ e ∈ E, if e.1 = v then f e else 0) + (if b = v then w else 0) := by
  by_cases hw : 0 < w
  · specialize h hw
    induction E using Finset.strongInductionOn generalizing b with
    | _ E ih =>
      cases h with
      | refl => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => by simp⟩
      | @tail x _ hxy he =>
        have hr := (erase_or_start x b hxy).elim id id
        obtain ⟨g,hg,hbalance⟩ := ih (E.erase (x,b)) (Finset.erase_ssubset he) hr
        let f : V × V → ℕ := fun e => if e = (x,b) then w else g e
        refine ⟨f,fun e => ?_,fun v => ?_⟩
        · unfold f
          split_ifs
          · exact le_rfl
          exact hg e
        have split_sum (t : V × V → V) :
            (∑ e ∈ E, if t e = v then f e else 0) =
              (if t (x,b) = v then w else 0) +
                ∑ e ∈ E.erase (x,b), if t e = v then g e else 0 := by
          conv_lhs => rw [← Finset.insert_erase he]
          rw [Finset.sum_insert (Finset.notMem_erase _ _)]
          have hf : f (x,b) = w := by simp [f]
          rw [hf]
          congr 1
          exact Finset.sum_congr rfl fun e h => by simp only [f, ite_eq_right (Finset.mem_erase.mp h).1]
        rw [split_sum Prod.snd,split_sum Prod.fst]
        rw [add_assoc, hbalance v]
        simp only
        ac_rfl
  have hw' : w = 0 := Nat.eq_zero_of_not_pos hw
  exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => by simp [hw']⟩

private theorem arc_sum {n : ℕ} (E : Finset (V × V)) (t : V × V → V) (v : V)
    (g : Fin n → Fin n → V × V → ℕ) :
    (∑ e ∈ E, if t e = v then ∑ j, ∑ i, g j i e else 0) =
      ∑ j, ∑ i, ∑ e ∈ E, if t e = v then g j i e else 0 := by
  calc
    _ = ∑ e ∈ E, ∑ j, ∑ i, if t e = v then g j i e else 0 := by
      exact Finset.sum_congr rfl fun e _ => by by_cases h : t e = v <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Send every positive entry of a nonnegative integer matrix along
arcs joining the corresponding vertices. Each arc carries at most the
total weight, with conservation at every vertex. -/
theorem arcFlow {V : Type} [DecidableEq V] (E : Finset (V × V)) {n : ℕ}
    (a b : Fin n → V) (w : Fin n → Fin n → ℕ)
    (hw : ∀ j i, 0 < w j i →
      Relation.ReflTransGen (fun x y => (x,y) ∈ E) (a j) (b i)) :
    ∃ f : V × V → ℕ, (∀ e, f e ≤ ∑ j, ∑ i, w j i) ∧
      (∀ v, (∑ e ∈ E, if e.2 = v then f e else 0) +
          (∑ j, if a j = v then ∑ i, w j i else 0) =
        (∑ e ∈ E, if e.1 = v then f e else 0) +
          (∑ i, if b i = v then ∑ j, w j i else 0)) := by
  choose g hg hb using fun j i => route_one (w j i) (hw j i)
  refine ⟨fun e => ∑ j, ∑ i, g j i e, ?_, ?_⟩
  · intro e
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hg j i e
  intro v
  have ha : (∑ j, if a j = v then ∑ i, w j i else 0) =
      ∑ j, ∑ i, if a j = v then w j i else 0 := by
    exact Finset.sum_congr rfl fun j _ => by by_cases h : a j = v <;> simp [h]
  have hc : (∑ i, if b i = v then ∑ j, w j i else 0) =
      ∑ j, ∑ i, if b i = v then w j i else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : b i = v <;> simp [h]
  rw [arc_sum E Prod.snd v g,arc_sum E Prod.fst v g,ha,hc,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hb j i v

end Arratia.Sparse
