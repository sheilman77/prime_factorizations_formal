module

public import Arratia.PrefixRoutes

@[expose] public section

/-!
# A finite network with at most 2n+2 vertices and 5n-1 arcs

The internal arcs either remove the last prime from a prefix or send
an eligible residual to its target. Repeated last factors yield one
arc, as do singleton prime words and the empty word.
-/
namespace Arratia.Sparse

inductive Vertex where
  | origin
  | tree (j : ℕ)
  | item (k : ℕ)
  | sink
deriving DecidableEq

open Vertex

def vertices (n : ℕ) : Finset Vertex :=
  ({origin, sink} ∪ (Finset.Icc 1 n).image tree) ∪ (Finset.Icc 1 n).image item

def internal (n : ℕ) : Finset (Vertex × Vertex) :=
  ((Finset.Icc 2 n).image fun j => (tree j, tree (parent j))) ∪
  (((Finset.Icc 1 n) ×ˢ (Finset.univ : Finset Bool)).image fun kb =>
    (tree (residual kb.1 kb.2), item kb.1))

def edges (n : ℕ) : Finset (Vertex × Vertex) :=
  (internal n ∪ ((Finset.Icc 1 n).image fun j => (origin, tree j))) ∪
  ((Finset.Icc 1 n).image fun k => (item k, sink))

theorem small_vertices (n : ℕ) : (vertices n).card ≤ 2*n+2 := by
  unfold vertices
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) _).trans ?_
  simp only [Nat.card_Icc, Finset.card_insert_of_notMem (show origin ∉
    ({sink} : Finset Vertex) by simp), Finset.card_singleton]
  omega

theorem small_internal (n : ℕ) : (internal n).card ≤ n - 1 + n*2 := by
  unfold internal
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool,Nat.card_Icc]
  omega

theorem small_edges {n : ℕ} (hn : 0 < n) : (edges n).card ≤ 5*n-1 := by
  unfold edges
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add (small_internal n) Finset.card_image_le) _).trans ?_
  simp only [Nat.card_Icc]
  omega

theorem internal_cases {n : ℕ} {v w : Vertex} (he : (v,w) ∈ internal n) :
    (∃ j, (1 < j ∧ j ≤ n) ∧ v = tree j ∧ w = tree (parent j)) ∨
    (∃ k b, (1 ≤ k ∧ k ≤ n) ∧ v = tree (residual k b) ∧ w = item k) := by
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨j,hj,h⟩ := Finset.mem_image.mp h
    exact .inl ⟨j,Finset.mem_Icc.mp hj,(Prod.mk.inj h).1.symm,(Prod.mk.inj h).2.symm⟩
  obtain ⟨⟨k,b⟩,hkb,h⟩ := Finset.mem_image.mp h
  exact .inr ⟨k,b,Finset.mem_Icc.mp (Finset.mem_product.mp hkb).1,
    (Prod.mk.inj h).1.symm,(Prod.mk.inj h).2.symm⟩

def reaches (n : ℕ) : Vertex → Vertex → Prop :=
  Relation.ReflTransGen (fun v w => (v,w) ∈ internal n)

theorem tree_reaches {n j a : ℕ} (h : Relation.ReflTransGen (step n) j a) :
    reaches n (tree j) (tree a) := by
  induction h with
  | refl => exact .refl
  | tail h s ih =>
    apply Relation.ReflTransGen.tail ih
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨_,Finset.mem_Icc.mpr s.1,Prod.ext rfl (congrArg tree s.2)⟩))

theorem reaches_target {n j k : ℕ} (hk : 1 ≤ k ∧ k ≤ n) :
    reaches n (tree j) (item k) ↔ ∃ b : Bool, Relation.ReflTransGen (step n) j (residual k b) := by
  constructor
  · have haux (v : Vertex) (h : reaches n (tree j) v) :
        (∀ a, v = tree a → Relation.ReflTransGen (step n) j a) ∧
        (∀ m, v = item m → ∃ b, Relation.ReflTransGen (step n) j (residual m b)) := by
      induction h with
      | refl => exact ⟨fun _ h => (tree.inj h) ▸ Relation.ReflTransGen.refl,by simp⟩
      | tail h s ih =>
        rcases internal_cases s with ⟨a,ha,hv,hw⟩|⟨m,b,_,hv,hw⟩
        · rw [hw]
          refine ⟨fun i hi => ?_,by simp⟩
          exact (ih.1 a hv).tail ⟨ha,tree.inj hi⟩
        · rw [hw]
          refine ⟨by simp,fun i hi => ?_⟩
          obtain rfl := item.inj hi
          exact ⟨b,ih.1 _ hv⟩
    exact fun h => (haux _ h).2 _ rfl
  rintro ⟨b,hb⟩
  apply Relation.ReflTransGen.tail (tree_reaches hb)
  exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
    ⟨(k,b),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hk,Finset.mem_univ _⟩,rfl⟩))

theorem mem_tree {n j : ℕ} (h : 1 ≤ j ∧ j ≤ n) : tree j ∈ vertices n :=
  Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inr (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr h,rfl⟩))))

theorem mem_item {n k : ℕ} (h : 1 ≤ k ∧ k ≤ n) : item k ∈ vertices n :=
  Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr h,rfl⟩))

theorem edge_endpoints {n : ℕ} {v w : Vertex} (he : (v,w) ∈ edges n) :
    v ∈ vertices n ∧ w ∈ vertices n := by
  rcases Finset.mem_union.mp he with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rcases internal_cases h with ⟨j,hj,rfl,rfl⟩|⟨k,b,hk,rfl,rfl⟩
      · exact ⟨mem_tree ⟨hj.1.le,hj.2⟩,mem_tree (parent_bounds hj)⟩
      · exact ⟨mem_tree (residual_bounds hk.1 hk.2 b),mem_item hk⟩
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨by simp [vertices],mem_tree (Finset.mem_Icc.mp hj)⟩
  obtain ⟨k,hk,h⟩ := Finset.mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨mem_item (Finset.mem_Icc.mp hk),by simp [vertices]⟩

/-- Exactly the permitted last-two pairs are connected by internal paths. -/
theorem path_iff_allowed {n j k : ℕ} (hj : 1 ≤ j ∧ j ≤ n) (hk : 1 ≤ k ∧ k ≤ n) :
    reaches n (tree j) (item k) ↔ LastTwo.allowed k j :=
  (reaches_target hk).trans (route_iff hj.1 hj.2 hk.1).symm

end Arratia.Sparse
