module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Ciacco, Luigi Di Puglia Pugliese,
   Francesca Guerriero, "Traveling Salesman Problem with a preprocessing method for classical
   and quantum optimization", arXiv:2603.23290 (v2), https://arxiv.org/abs/2603.23290v2, DOI:
   https://doi.org/10.1109/SmartComp-Companion70724.2026.00036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2603_23290.ProblemFormulation

/-!
# Cost-based Arc Filtering (CAF) and Feasibility Preservation (`arXiv:2603.23290v2`, §3)

This module formalizes Section 3, Algorithm 1, and
Subsection 3.1 (Theorem 1, *Feasibility of the Reduced Graph*) of Alessia Ciacco, Luigi Di
Puglia Pugliese, and Francesca Guerriero, *"Traveling Salesman Problem with a preprocessing method
for classical and quantum optimization"* (`arXiv:2603.23290v2`).

## Main declarations

- `Papers.arxiv_2603_23290.cafNeighborCount` and
  `Papers.arxiv_2603_23290.cafNeighborCount_eq_natCeil_div_two`: threshold
  `k = ⌈n / 2⌉ = (n + 1) / 2` of nearest neighbors retained per vertex.
- `Papers.arxiv_2603_23290.IsCafNeighborSelection`: specification of Algorithm 1
  retaining `k = ⌈n / 2⌉` distinct non-self neighbors of lowest travel cost for every vertex.
- `Papers.arxiv_2603_23290.cafNeighborsWithTie` and `Papers.arxiv_2603_23290.cafNeighbors`:
  concrete sorted-list construction realizing Algorithm 1 on any finite vertex
  set with `2 ≤ Fintype.card V`.
- `Papers.arxiv_2603_23290.cafDigraph`: symmetric reduced digraph `G̃ = (V, Ã)` obtained by
  inserting both `(i, j)` and `(j, i)` whenever `j` is selected for `i`.
- `Papers.arxiv_2603_23290.cafNeighborCount_le_minDegree_toSimpleGraphStrict` and
  `Papers.arxiv_2603_23290.isHamiltonian_toSimpleGraphStrict_cafDigraph`: **Theorem 1**
  (*Feasibility of the Reduced Graph*): for `3 ≤ Fintype.card V`, the undirected graph induced by
  the CAF arc set `Ã` has minimum degree `δ(G_U) ≥ ⌈n / 2⌉` and is Hamiltonian by Dirac's theorem.
- `Papers.arxiv_2603_23290.exists_isDfjFeasible_cafDigraph`,
  `Papers.arxiv_2603_23290.exists_isDfjOptimal_cafDigraph`, and
  `Papers.arxiv_2603_23290.card_mul_cafNeighborCount_le_arcCount_cafDigraph`: feasibility and
  optimal-tour existence for the reduced TSP ILP, plus arc-count bounds
  `n * ⌈n / 2⌉ ≤ |Ã| ≤ n * (n - 1)` and arc-count parity.

## Source correspondence

- `short_paper_v2.tex`:
  - §3 `\label{sec:caf}` (lines 218–235) and Algorithm 1 `\label{afgr}` (lines 236–258):
    `cafNeighborCount`, `cafNeighborCount_eq_natCeil_div_two`, `IsCafNeighborSelection`,
    `cafNeighborsWithTie`, `cafNeighbors`, and `cafDigraph`.
  - §3.1 Theorem 1 (*Feasibility of the Reduced Graph*, lines 266–280):
    `cafNeighborCount_le_degree_toSimpleGraphStrict`,
    `cafNeighborCount_le_minDegree_toSimpleGraphStrict`,
    `card_le_two_mul_degree_toSimpleGraphStrict`,
    `isHamiltonian_toSimpleGraphStrict_cafDigraph`, and
    `isHamiltonian_toSimpleGraphStrict_cafDigraph_of_sorted`.
  - §3.1 (lines 266–280) and §5.1 Table 2 (`\label{tab:milp_reduction}`, lines 322–366;
    arc-count reduction, parity, and ILP feasibility/optimality):
    `exists_isCycle_in_cafDigraph`, `exists_isDfjFeasible_cafDigraph`,
    `exists_isDfjOptimal_cafDigraph`, `card_mul_cafNeighborCount_le_arcCount_cafDigraph`,
    `arcCount_cafDigraph_le`, and `even_arcCount_cafDigraph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23290

open Finset Function Equiv Equiv.Perm

section CafDefinition

/-- Number of lowest-cost neighbors retained per vertex in Cost-based Arc Filtering:
`k = ⌈n / 2⌉ = (n + 1) / 2`. -/
def cafNeighborCount (n : ℕ) : ℕ :=
  (n + 1) / 2

/-- Definitional expansion of `cafNeighborCount`. -/
theorem cafNeighborCount_def (n : ℕ) : cafNeighborCount n = (n + 1) / 2 := rfl

/-- The integer formula `(n + 1) / 2` coincides with the real ceiling `⌈(n : ℝ) / 2⌉₊`. -/
theorem cafNeighborCount_eq_natCeil_div_two (n : ℕ) :
    cafNeighborCount n = ⌈(n : ℝ) / 2⌉₊ := by
  cases n with
  | zero => simp [cafNeighborCount_def]
  | succ m =>
    symm
    rw [cafNeighborCount_def, Nat.ceil_eq_iff (by omega : (m + 1 + 1) / 2 ≠ 0)]
    constructor
    · have hnat : 2 * ((m + 1 + 1) / 2 - 1) < m + 1 := by omega
      have hr : (2 * (((m + 1 + 1) / 2 - 1 : ℕ) : ℝ)) < ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    · have hnat : m + 1 ≤ 2 * ((m + 1 + 1) / 2) := by omega
      have hr : ((m + 1 : ℕ) : ℝ) ≤ 2 * (((m + 1 + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith

/-- Twice `cafNeighborCount n` is at least `n`, i.e., `⌈n / 2⌉ ≥ n / 2`. -/
theorem le_two_mul_cafNeighborCount (n : ℕ) : n ≤ 2 * cafNeighborCount n := by
  simp only [cafNeighborCount_def]
  omega

/-- For `2 ≤ n`, `cafNeighborCount n` is strictly less than `n`. -/
theorem cafNeighborCount_lt {n : ℕ} (hn : 2 ≤ n) : cafNeighborCount n < n := by
  simp only [cafNeighborCount_def]
  omega

/-- For `2 ≤ n`, `cafNeighborCount n ≤ n - 1` (at most the number of other vertices). -/
theorem cafNeighborCount_le_pred {n : ℕ} (hn : 2 ≤ n) : cafNeighborCount n ≤ n - 1 := by
  simp only [cafNeighborCount_def]
  omega

/-- For `1 ≤ n`, `cafNeighborCount n` is positive. -/
theorem one_le_cafNeighborCount {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cafNeighborCount n := by
  simp only [cafNeighborCount_def]
  omega

/-- Specification of Cost-based Arc Filtering neighbor selection: for every vertex `i : V`,
`N i` is a subset of `V \ {i}` of cardinality `k = ⌈|V| / 2⌉` consisting of neighbors with minimal
travel cost `c i j` (allowing arbitrary tie-breaking among equal costs). -/
def IsCafNeighborSelection {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α]
    (c : Matrix V V α) (N : V → Finset V) : Prop :=
  ∀ i : V,
    N i ⊆ Finset.univ.erase i ∧
    (N i).card = cafNeighborCount (Fintype.card V) ∧
    ∀ j ∈ N i, ∀ j' ∈ Finset.univ.erase i \ N i, c i j ≤ c i j'

/-- Definitional expansion of `IsCafNeighborSelection`. -/
theorem isCafNeighborSelection_def {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α]
    (c : Matrix V V α) (N : V → Finset V) :
    IsCafNeighborSelection c N =
      ∀ i : V,
        N i ⊆ Finset.univ.erase i ∧
        (N i).card = cafNeighborCount (Fintype.card V) ∧
        ∀ j ∈ N i, ∀ j' ∈ Finset.univ.erase i \ N i, c i j ≤ c i j' := rfl

/-- Total linear tie-breaking preorder on neighbors of `i` ordered by `(c i u, tie u)`. -/
def cafTieRel {V α : Type*} [LinearOrder α] (c : Matrix V V α) (tie : V ↪ ℕ)
    (i u v : V) : Prop :=
  c i u < c i v ∨ (c i u = c i v ∧ tie u ≤ tie v)

/-- Definitional expansion of `cafTieRel`. -/
theorem cafTieRel_def {V α : Type*} [LinearOrder α] (c : Matrix V V α) (tie : V ↪ ℕ)
    (i u v : V) :
    cafTieRel c tie i u v = (c i u < c i v ∨ (c i u = c i v ∧ tie u ≤ tie v)) := rfl

/-- Decidable relation instance for `cafTieRel`. -/
instance instDecidableRelCafTieRel {V α : Type*} [LinearOrder α]
    (c : Matrix V V α) (tie : V ↪ ℕ) (i : V) : DecidableRel (cafTieRel c tie i) := fun u v ↦
  inferInstanceAs (Decidable (c i u < c i v ∨ (c i u = c i v ∧ tie u ≤ tie v)))

/-- Transitivity instance for `cafTieRel`. -/
instance instIsTransCafTieRel {V α : Type*} [LinearOrder α]
    (c : Matrix V V α) (tie : V ↪ ℕ) (i : V) : IsTrans V (cafTieRel c tie i) where
  trans u v w huv hvw := by
    rcases huv with hlt | ⟨heq, htie⟩
    · rcases hvw with hlt' | ⟨heq', _⟩
      · exact Or.inl (hlt.trans hlt')
      · exact Or.inl (heq' ▸ hlt)
    · rcases hvw with hlt' | ⟨heq', htie'⟩
      · exact Or.inl (heq ▸ hlt')
      · exact Or.inr ⟨heq.trans heq', htie.trans htie'⟩

/-- Antisymmetry instance for `cafTieRel`. -/
instance instStdAntisymmCafTieRel {V α : Type*} [LinearOrder α]
    (c : Matrix V V α) (tie : V ↪ ℕ) (i : V) : Std.Antisymm (cafTieRel c tie i) where
  antisymm u v huv hvu := by
    rcases huv with hlt | ⟨heq, htie⟩
    · rcases hvu with hlt' | ⟨heq', _⟩
      · exact absurd (hlt.trans hlt') (lt_irrefl _)
      · exact absurd (heq' ▸ hlt) (lt_irrefl _)
    · rcases hvu with hlt' | ⟨_, htie'⟩
      · exact absurd (heq ▸ hlt') (lt_irrefl _)
      · exact tie.injective (le_antisymm htie htie')

/-- Totality instance for `cafTieRel`. -/
instance instStdTotalCafTieRel {V α : Type*} [LinearOrder α]
    (c : Matrix V V α) (tie : V ↪ ℕ) (i : V) : Std.Total (cafTieRel c tie i) where
  total u v := by
    rcases lt_trichotomy (c i u) (c i v) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (tie u) (tie v) with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Explicit sorted neighbor selection using an injective tie-breaker `tie : V ↪ ℕ`: sorts
`V \ {i}` in nondecreasing order of `(c i j, tie j)` and retains the first `k = ⌈|V| / 2⌉`
vertices. -/
def cafNeighborsWithTie {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α]
    (c : Matrix V V α) (tie : V ↪ ℕ) (i : V) : Finset V :=
  (((Finset.univ.erase i).sort (cafTieRel c tie i)).take
    (cafNeighborCount (Fintype.card V))).toFinset

/-- Definitional expansion of `cafNeighborsWithTie`. -/
theorem cafNeighborsWithTie_def {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α]
    (c : Matrix V V α) (tie : V ↪ ℕ) (i : V) :
    cafNeighborsWithTie c tie i =
      (((Finset.univ.erase i).sort (cafTieRel c tie i)).take
        (cafNeighborCount (Fintype.card V))).toFinset := rfl

/-- `cafNeighborsWithTie` satisfies `IsCafNeighborSelection` whenever `2 ≤ Fintype.card V`. -/
theorem cafNeighborsWithTie_isCafNeighborSelection {V α : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder α] (hcard : 2 ≤ Fintype.card V) (c : Matrix V V α) (tie : V ↪ ℕ) :
    IsCafNeighborSelection c (cafNeighborsWithTie c tie) := by
  intro i
  set L : List V := (Finset.univ.erase i).sort (cafTieRel c tie i)
  set k : ℕ := cafNeighborCount (Fintype.card V)
  have hL_len : L.length = Fintype.card V - 1 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hk_le : k ≤ L.length := by
    rw [hL_len]
    exact cafNeighborCount_le_pred hcard
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [cafNeighborsWithTie_def, List.mem_toFinset] at hj
    exact (Finset.mem_sort _).mp (List.mem_of_mem_take hj)
  · rw [cafNeighborsWithTie_def, List.toFinset_card_of_nodup (hL_nodup.take),
      List.length_take_of_le hk_le]
  · intro j hj j' hj'
    rw [cafNeighborsWithTie_def, List.mem_toFinset] at hj
    rw [Finset.mem_sdiff, cafNeighborsWithTie_def, List.mem_toFinset] at hj'
    have hj'_L : j' ∈ L := (Finset.mem_sort (cafTieRel c tie i)).mpr hj'.1
    have hsplit : L.take k ++ L.drop k = L := List.take_append_drop k L
    have hj'_drop : j' ∈ L.drop k := by
      rw [← hsplit, List.mem_append] at hj'_L
      exact hj'_L.resolve_left hj'.2
    have hpair : (L.take k ++ L.drop k).Pairwise (cafTieRel c tie i) := by
      rw [hsplit]
      exact Finset.pairwise_sort _ _
    have hrel : cafTieRel c tie i j j' := (List.pairwise_append.mp hpair).2.2 j hj j' hj'_drop
    rcases hrel with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- Canonical noncomputable CAF neighbor selection using `Fintype.equivFin V` as tie-breaker. -/
noncomputable def cafNeighbors {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α]
    (c : Matrix V V α) (i : V) : Finset V :=
  cafNeighborsWithTie c ((Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding) i

/-- Definitional expansion of `cafNeighbors`. -/
theorem cafNeighbors_def {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α]
    (c : Matrix V V α) (i : V) :
    cafNeighbors c i =
      cafNeighborsWithTie c ((Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding) i := rfl

/-- `cafNeighbors c` satisfies `IsCafNeighborSelection` whenever `2 ≤ Fintype.card V`. -/
theorem cafNeighbors_isCafNeighborSelection {V α : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder α] (hcard : 2 ≤ Fintype.card V) (c : Matrix V V α) :
    IsCafNeighborSelection c (cafNeighbors c) :=
  cafNeighborsWithTie_isCafNeighborSelection hcard c _

/-- Reduced directed graph `G̃ = (V, Ã)` constructed by Cost-based Arc Filtering: for each vertex
`i` and each selected neighbor `j ∈ N i`, both arcs `(i, j)` and `(j, i)` are included in `Ã`. -/
def cafDigraph {V : Type*} (N : V → Finset V) : Digraph V where
  Adj u v := v ∈ N u ∨ u ∈ N v

/-- Definitional expansion of `cafDigraph`. -/
theorem cafDigraph_def {V : Type*} (N : V → Finset V) :
    cafDigraph N = ⟨fun u v ↦ v ∈ N u ∨ u ∈ N v⟩ := rfl

/-- Adjacency characterization of `cafDigraph`. -/
@[simp, grind =]
theorem cafDigraph_adj {V : Type*} (N : V → Finset V) (u v : V) :
    (cafDigraph N).Adj u v ↔ v ∈ N u ∨ u ∈ N v := Iff.rfl

/-- Decidable adjacency instance for `cafDigraph N`. -/
instance instDecidableRelCafDigraph {V : Type*} [DecidableEq V] (N : V → Finset V) :
    DecidableRel (cafDigraph N).Adj := fun u v ↦
  inferInstanceAs (Decidable (v ∈ N u ∨ u ∈ N v))

/-- Decidable adjacency instance for `(cafDigraph N).toSimpleGraphStrict`. -/
instance instDecidableRelToSimpleGraphStrictCafDigraph {V : Type*} [DecidableEq V]
    (N : V → Finset V) : DecidableRel (cafDigraph N).toSimpleGraphStrict.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (cafDigraph N).Adj u v ∧ (cafDigraph N).Adj v u))

/-- Whenever `N i ⊆ Finset.univ.erase i`, `cafDigraph N` is a subgraph of the complete loopless
directed graph `(⊤ : SimpleGraph V).toDigraph`. -/
theorem cafDigraph_le_toDigraph_top {V : Type*} [Fintype V] [DecidableEq V]
    {N : V → Finset V} (hsub : ∀ i : V, N i ⊆ Finset.univ.erase i) :
    cafDigraph N ≤ (⊤ : SimpleGraph V).toDigraph := by
  intro u v hadj
  rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
  rcases hadj with hv | hu
  · exact (Finset.ne_of_mem_erase (hsub u hv)).symm
  · exact Finset.ne_of_mem_erase (hsub v hu)

/-- `cafDigraph N` is loopless whenever `N i ⊆ Finset.univ.erase i` for all `i`. -/
theorem isLoopless_cafDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {N : V → Finset V} (hsub : ∀ i : V, N i ⊆ Finset.univ.erase i) :
    (cafDigraph N).IsLoopless := fun _ hadj ↦
  (cafDigraph_le_toDigraph_top hsub hadj) rfl

/-- `cafDigraph N` is symmetric (`(u, v) ∈ Ã → (v, u) ∈ Ã`). -/
theorem isSymmetric_cafDigraph {V : Type*} (N : V → Finset V) :
    (cafDigraph N).IsSymmetric := fun _ _ hadj ↦ hadj.symm

/-- On `cafDigraph N`, strict and inclusive underlying undirected graphs coincide. -/
theorem toSimpleGraphStrict_cafDigraph_eq_inclusive {V : Type*} (N : V → Finset V) :
    (cafDigraph N).toSimpleGraphStrict = (cafDigraph N).toSimpleGraphInclusive := by
  ext u v
  refine ⟨fun h ↦ Digraph.toSimpleGraphStrict_subgraph_toSimpleGraphInclusive _ h, fun h ↦ ?_⟩
  rcases h with ⟨hne, huv | hvu⟩
  · exact ⟨hne, huv, (isSymmetric_cafDigraph N) huv⟩
  · exact ⟨hne, (isSymmetric_cafDigraph N) hvu, hvu⟩

end CafDefinition

section FeasibilityPreservation

variable {V α : Type*} [Fintype V] [DecidableEq V] [Preorder α]

/-- Every vertex `j ∈ N i` is adjacent to `i` in the induced undirected graph
`G_U = (cafDigraph N).toSimpleGraphStrict`. -/
theorem subset_neighborFinset_toSimpleGraphStrict_cafDigraph
    {N : V → Finset V} (hsub : ∀ i : V, N i ⊆ Finset.univ.erase i) (i : V) :
    N i ⊆ (cafDigraph N).toSimpleGraphStrict.neighborFinset i := by
  intro j hj
  rw [SimpleGraph.mem_neighborFinset]
  have hne : i ≠ j := (Finset.ne_of_mem_erase (hsub i hj)).symm
  exact ⟨hne, Or.inl hj, Or.inr hj⟩

/-- Every vertex in `G_U = (cafDigraph N).toSimpleGraphStrict` has degree at least
`k = ⌈|V| / 2⌉`. -/
theorem cafNeighborCount_le_degree_toSimpleGraphStrict
    {c : Matrix V V α} {N : V → Finset V} (hN : IsCafNeighborSelection c N) (i : V) :
    cafNeighborCount (Fintype.card V) ≤ (cafDigraph N).toSimpleGraphStrict.degree i := by
  rw [← (hN i).2.1, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card
    (subset_neighborFinset_toSimpleGraphStrict_cafDigraph (fun u ↦ (hN u).1) i)

/-- The minimum degree `δ(G_U)` of the undirected graph `G_U = (cafDigraph N).toSimpleGraphStrict`
is at least `k = ⌈|V| / 2⌉` on any nonempty finite vertex set `V`. -/
theorem cafNeighborCount_le_minDegree_toSimpleGraphStrict [Nonempty V]
    {c : Matrix V V α} {N : V → Finset V} (hN : IsCafNeighborSelection c N) :
    cafNeighborCount (Fintype.card V) ≤ (cafDigraph N).toSimpleGraphStrict.minDegree :=
  SimpleGraph.le_minDegree_of_forall_le_degree _ _
    (cafNeighborCount_le_degree_toSimpleGraphStrict hN)

/-- Every vertex in `G_U = (cafDigraph N).toSimpleGraphStrict` satisfies Dirac's degree bound
`|V| ≤ 2 * deg_{G_U}(i)`. -/
theorem card_le_two_mul_degree_toSimpleGraphStrict
    {c : Matrix V V α} {N : V → Finset V} (hN : IsCafNeighborSelection c N) (i : V) :
    Fintype.card V ≤ 2 * (cafDigraph N).toSimpleGraphStrict.degree i := by
  have h1 := le_two_mul_cafNeighborCount (Fintype.card V)
  have h2 := cafNeighborCount_le_degree_toSimpleGraphStrict hN i
  omega

/-- Feasibility of the CAF-reduced graph: for `3 ≤ |V|` and any CAF neighbor selection `N`
retaining `k = ⌈|V| / 2⌉` lowest-cost neighbors per vertex, the undirected graph
`(cafDigraph N).toSimpleGraphStrict` induced by the reduced arc set is Hamiltonian. -/
theorem isHamiltonian_toSimpleGraphStrict_cafDigraph
    (hcard : 3 ≤ Fintype.card V) {c : Matrix V V α} {N : V → Finset V}
    (hN : IsCafNeighborSelection c N) :
    (cafDigraph N).toSimpleGraphStrict.IsHamiltonian :=
  SimpleGraph.isHamiltonian_of_dirac hcard
    (card_le_two_mul_degree_toSimpleGraphStrict hN)

/-- Sorted-selection specialization of CAF feasibility: applying CAF with the concrete sorted
neighbor selection `cafNeighbors c` on `3 ≤ |V|` vertices produces a Hamiltonian undirected
graph `(cafDigraph (cafNeighbors c)).toSimpleGraphStrict`. -/
theorem isHamiltonian_toSimpleGraphStrict_cafDigraph_of_sorted {β : Type*} [LinearOrder β]
    (hcard : 3 ≤ Fintype.card V) (c : Matrix V V β) :
    (cafDigraph (cafNeighbors c)).toSimpleGraphStrict.IsHamiltonian :=
  isHamiltonian_toSimpleGraphStrict_cafDigraph hcard
    (cafNeighbors_isCafNeighborSelection (by omega) c)

/-- For `3 ≤ |V|`, the CAF reduced digraph `cafDigraph N` contains a directed Hamiltonian cycle
(`σ : Perm V` with `σ.IsCycle`, `∀ v, σ v ≠ v`, and `(cafDigraph N).Adj v (σ v)`). -/
theorem exists_isCycle_in_cafDigraph
    (hcard : 3 ≤ Fintype.card V) {c : Matrix V V α} {N : V → Finset V}
    (hN : IsCafNeighborSelection c N) :
    ∃ σ : Perm V, σ.IsCycle ∧ (∀ v : V, σ v ≠ v) ∧ ∀ v : V, (cafDigraph N).Adj v (σ v) := by
  have hH := isHamiltonian_toSimpleGraphStrict_cafDigraph hcard hN
  have hloop := isLoopless_cafDigraph (fun i ↦ (hN i).1)
  have hsym := isSymmetric_cafDigraph N
  obtain ⟨x, hx⟩ :=
    (isDfjFeasible_nonempty_iff_isHamiltonian hloop hsym hcard).mpr hH
  obtain ⟨σ, hcyc, hnofix, hadj, _⟩ := exists_isCycle_of_isDfjFeasible hloop hcard hx
  exact ⟨σ, hcyc, hnofix, hadj⟩

/-- For `3 ≤ |V|`, the DFJ TSP ILP restricted to `cafDigraph N` is feasible, and every feasible
solution on `cafDigraph N` is also feasible on the complete digraph
`(⊤ : SimpleGraph V).toDigraph`. -/
theorem exists_isDfjFeasible_cafDigraph
    (hcard : 3 ≤ Fintype.card V) {c : Matrix V V α} {N : V → Finset V}
    (hN : IsCafNeighborSelection c N) :
    ∃ x : Matrix V V ℝ,
      IsDfjFeasible (cafDigraph N) x ∧ IsDfjFeasible (⊤ : SimpleGraph V).toDigraph x := by
  have hH := isHamiltonian_toSimpleGraphStrict_cafDigraph hcard hN
  have hloop := isLoopless_cafDigraph (fun i ↦ (hN i).1)
  have hsym := isSymmetric_cafDigraph N
  obtain ⟨x, hx⟩ :=
    (isDfjFeasible_nonempty_iff_isHamiltonian hloop hsym hcard).mpr hH
  exact ⟨x, hx, hx.mono (cafDigraph_le_toDigraph_top fun i ↦ (hN i).1)⟩

/-- For `3 ≤ |V|` and any real cost matrix `c`, the DFJ TSP ILP restricted to `cafDigraph N`
admits an optimal solution achieving the minimum tour cost over all CAF-feasible tours. -/
theorem exists_isDfjOptimal_cafDigraph
    (hcard : 3 ≤ Fintype.card V) {c : Matrix V V ℝ} {N : V → Finset V}
    (hN : IsCafNeighborSelection c N) :
    ∃ x : Matrix V V ℝ, IsDfjOptimal (cafDigraph N) c x :=
  exists_isDfjOptimal_of_isHamiltonian
    (isLoopless_cafDigraph fun i ↦ (hN i).1)
    (isSymmetric_cafDigraph N)
    hcard
    (isHamiltonian_toSimpleGraphStrict_cafDigraph hcard hN)
    c

/-- Arc-count lower bound: the CAF reduced digraph `cafDigraph N` has at least
`|V| * ⌈|V| / 2⌉` directed arcs. -/
theorem card_mul_cafNeighborCount_le_arcCount_cafDigraph
    {c : Matrix V V α} {N : V → Finset V} (hN : IsCafNeighborSelection c N) :
    Fintype.card V * cafNeighborCount (Fintype.card V) ≤ (cafDigraph N).arcCount := by
  classical
  have hout : ∀ i : V, cafNeighborCount (Fintype.card V) ≤ (cafDigraph N).outDegree i := by
    intro i
    rw [Digraph.outDegree_eq_card_filter, ← (hN i).2.1]
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ j, Or.inl hj⟩
  rw [← Digraph.sum_outDegree_eq_arcCount]
  calc Fintype.card V * cafNeighborCount (Fintype.card V)
      = ∑ _ : V, cafNeighborCount (Fintype.card V) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ i : V, (cafDigraph N).outDegree i :=
          Finset.sum_le_sum fun i _ ↦ hout i

/-- Arc-count upper bound: `cafDigraph N` has at most `|V| * (|V| - 1)` directed arcs. -/
theorem arcCount_cafDigraph_le
    {c : Matrix V V α} {N : V → Finset V} (hN : IsCafNeighborSelection c N) :
    (cafDigraph N).arcCount ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← arcCount_toDigraph_top V]
  exact Digraph.arcCount_mono (cafDigraph_le_toDigraph_top fun i ↦ (hN i).1)

/-- Symmetry parity: the number of directed arcs in `cafDigraph N` is always even
(`2 * |E(G_U)|`). -/
theorem even_arcCount_cafDigraph
    {c : Matrix V V α} {N : V → Finset V} (hN : IsCafNeighborSelection c N) :
    Even (cafDigraph N).arcCount := by
  classical
  have hloop := isLoopless_cafDigraph (fun i ↦ (hN i).1)
  have hsym := isSymmetric_cafDigraph N
  have hdeg :
      ∀ v : V, (cafDigraph N).outDegree v = (cafDigraph N).toSimpleGraphStrict.degree v := by
    intro v
    rw [Digraph.outDegree_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨_, huv⟩ ↦ ⟨fun heq ↦ hloop.not_adj_self v (heq ▸ huv), huv, hsym huv⟩,
      fun h ↦ ⟨Finset.mem_univ u, h.2.1⟩⟩
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [hdeg]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

end FeasibilityPreservation

end Papers.arxiv_2603_23290
