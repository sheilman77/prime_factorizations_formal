module

public import Arratia.SparseNetwork
public import Arratia.IntegralTransport
public import Arratia.ArcFlow

@[expose] public section

/-!
# The sparse network has an integral flow of value lcm(1,...,n)

A flow is stored as three functions, one for each group of edges.
The inflows from the origin and outflows to the sink are indexed by
Fin n. The third function is evaluated only on internal edges. Their
capacities, in that order, are Q times the probability of each source
prefix, Q/n, and Q. Here Q is the cutoff LCM.
-/

namespace Arratia.Sparse
open Vertex Hall Geometric Prefix
open scoped ENNReal

def entry {n : ℕ} (j : Fin n) : Vertex := tree (targetValue j)
def exitNode {n : ℕ} (i : Fin n) : Vertex := item (targetValue i)

structure Flow (n : ℕ) where
  supply : Fin n → ℕ
  demand : Fin n → ℕ
  current : Vertex × Vertex → ℕ

def Flow.value {n : ℕ} (f : Flow n) : ℕ := ∑ i, f.demand i

def Flow.feasible {n : ℕ} (f : Flow n) : Prop :=
  (∀ j, (f.supply j : ℝ≥0∞) ≤ (cutoffLCM n : ℝ≥0∞) *
      ((sourceLaw n).map (finiteSource n)) (targetValue j)) ∧
  (∀ i, f.demand i ≤ cutoffLCM n / n) ∧
  (∀ e ∈ internal n, f.current e ≤ cutoffLCM n) ∧
  ∀ v : Vertex,
    (∑ e ∈ internal n, if e.2 = v then f.current e else 0) +
      (∑ j, if entry j = v then f.supply j else 0) =
    (∑ e ∈ internal n, if e.1 = v then f.current e else 0) +
      (∑ i, if exitNode i = v then f.demand i else 0)

theorem value_upper {n : ℕ} {f : Flow n} (hf : f.feasible) : f.value ≤ cutoffLCM n := by
  calc
    f.value ≤ ∑ _i : Fin n, cutoffLCM n / n := Finset.sum_le_sum fun i _ => hf.2.1 i
    _ = n * (cutoffLCM n / n) := by simp
    _ ≤ cutoffLCM n := Nat.mul_div_le _ _

theorem endpoint_arcs {n : ℕ} (i : Fin n) :
    (origin,entry i) ∈ edges n ∧ (exitNode i,sink) ∈ edges n := by
  have hi : targetValue i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.succ_pos _,i.isLt⟩
  exact ⟨Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inr (Finset.mem_image.mpr ⟨_,hi,rfl⟩)))),
    Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨_,hi,rfl⟩))⟩

/-- The path weights and the network flow have the same source and
target totals. An internal path is possible exactly for a permitted
deletion. The saturated sink capacities give optimality. -/
theorem sparse_max_flow (n : ℕ) (hn : 0 < n) :
    (vertices n).card ≤ 2*n+2 ∧ (edges n).card ≤ 5*n-1 ∧
    (∀ v w, (v,w) ∈ edges n → v ∈ vertices n ∧ w ∈ vertices n) ∧
    (∀ j i : Fin n, reaches n (entry j) (exitNode i) ↔
      LastTwo.allowed (targetValue i) (targetValue j)) ∧
    ∃ (f : Flow n) (w : Fin n → Fin n → ℕ),
      f.feasible ∧ f.value = cutoffLCM n ∧
      (∀ g : Flow n, g.feasible → g.value ≤ f.value) ∧
      (∀ j, f.supply j = ∑ i, w j i) ∧
      (∀ i, f.demand i = ∑ j, w j i) ∧
      (∀ j, (f.supply j : ℝ≥0∞) = (cutoffLCM n : ℝ≥0∞) *
        ((sourceLaw n).map (finiteSource n)) (targetValue j)) ∧
      (∀ i, f.demand i = cutoffLCM n / n) ∧
      (∀ j i, 0 < w j i → reaches n (entry j) (exitNode i)) := by
  have hr (j i : Fin n) : reaches n (entry j) (exitNode i) ↔
      LastTwo.allowed (targetValue i) (targetValue j) :=
    path_iff_allowed ⟨Nat.succ_pos _,j.isLt⟩ ⟨Nat.succ_pos _,i.isLt⟩
  obtain ⟨w,hw,hc,hs⟩ := exactFlow n hn
  have hroute (j i : Fin n) (h : 0 < w j i) : reaches n (entry j) (exitNode i) :=
    (hr j i).mpr (hs j i h)
  obtain ⟨u,hu,hbal⟩ := arcFlow (internal n) entry exitNode w hroute
  let f : Flow n := ⟨fun j => ∑ i, w j i,fun i => ∑ j, w j i,u⟩
  have ht : (∑ i, ∑ j, w j i) = cutoffLCM n := by
    simp only [hc,Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    exact Nat.mul_div_cancel' (dvd_cutoffLCM hn le_rfl)
  have hcap : ∀ e ∈ internal n, u e ≤ cutoffLCM n := by
    intro e _
    exact (hu e).trans_eq (Finset.sum_comm.trans ht)
  have hf : f.feasible := ⟨fun j => (hw j).le,fun i => (hc i).le,hcap,hbal⟩
  exact ⟨small_vertices n,small_edges hn,fun _ _ h => edge_endpoints h,hr,
    f,w,hf,ht,fun _ hg => (value_upper hg).trans_eq ht.symm,
    fun _ => rfl,fun _ => rfl,hw,hc,hroute⟩

end Arratia.Sparse
