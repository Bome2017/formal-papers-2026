module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kubra Aksoy, Adnan Rashid, Osman Hasan,
   Sofiene Tahar, "On the Formalization of Network Topology Matrices in HOL", arXiv:2603.25682
   (v1), https://arxiv.org/abs/2603.25682v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Network Systems Hierarchy and Matrix Building Blocks

Formalizes the hierarchical network-system structures of Aksoy–Rashid–Hasan–Tahar
(`arXiv:2603.25682v1`, Section `\label{sec4graph}` and Figure `\label{fig:rellocal}`), together
with the elementary square-matrix helpers (`diagMatrix`, `allOnes`) and canonical bridges to
`Digraph`.

## Main declarations

- `Papers.arxiv_2603_25682.diagMatrix`, `Papers.arxiv_2603_25682.allOnes`: diagonal projection
  of a square matrix and the `m × m` all-ones matrix.
- `Papers.arxiv_2603_25682.NetwSys`, `NonemptyNetwSys`, `NomultiNetwSys`, `SymNetwSys`,
  `SimpleNetwSys`, `WdgSys`, `SimpleWdgSys`, `BinaryWdgSys`, `PartitionedWdgSys`, `SymWdgSys`,
  `SimpleBinaryWdgSys`, `SymBinaryWdgSys`: twelve-level network-system hierarchy corresponding to
  Figure `\label{fig:rellocal}`.
- `NetwSys.toDigraph`, `NetwSys.toFinDigraph`: canonical `Digraph` representations on the vertex
  type and on `Fin G.nodes.length`.

## Source correspondence

- `NTM.tex:195–202`: `diagMatrix` (`diag_matrix`) and symmetry via `Matrix.IsSymm` (`is_symmetric`).
- `NTM.tex:220–320`, Figure `\label{fig:rellocal}` (`loc_hierch.png`): all twelve network-system
  structures (`netw_sys` through `sym_binary_wdg_sys`).

## Formalization Notes

None in this module (the TeX typo `noempty_netw_sys` at `NTM.tex:265` refers to
`nonempty_netw_sys` as shown in Figure `\label{fig:rellocal}`).
-/

public section

namespace Papers.arxiv_2603_25682

open scoped Matrix

/-! ### Elementary Square-Matrix Helpers -/

section MatrixHelpers

/-- Project a square matrix onto its main diagonal (`diag_matrix` in the source). -/
def diagMatrix {m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.diagonal (Matrix.diag A)

theorem diagMatrix_def {m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin m) R) :
    diagMatrix A = Matrix.diagonal (Matrix.diag A) := (rfl)

@[simp]
theorem diagMatrix_apply {m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    diagMatrix A i j = if i = j then A i i else 0 := by
  by_cases h : i = j
  · subst h; simp [diagMatrix_def]
  · simp [diagMatrix_def, h]

theorem diagMatrix_apply_eq {m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin m) R)
    (i : Fin m) :
    diagMatrix A i i = A i i := by simp

theorem diagMatrix_apply_ne {m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin m) R)
    {i j : Fin m} (hij : i ≠ j) :
    diagMatrix A i j = 0 := by simp [hij]

/-- The diagonal projection of any square matrix is diagonal. -/
theorem isDiag_diagMatrix {m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin m) R) :
    (diagMatrix A).IsDiag := by
  rw [diagMatrix_def]; exact Matrix.isDiag_diagonal _

/-- A diagonal matrix equals its own diagonal projection. -/
theorem diagMatrix_eq_self_of_isDiag {m : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsDiag) :
    diagMatrix A = A := by
  rw [diagMatrix_def]; exact hA.diagonal_diag

/-- The `m × m` all-ones matrix over `R` (`J_m` in the source). -/
def allOnes (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun _ _ ↦ 1

theorem allOnes_def (m : ℕ) (R : Type*) [One R] :
    allOnes m R = Matrix.of fun _ _ ↦ 1 := (rfl)

@[simp]
theorem allOnes_apply (m : ℕ) (R : Type*) [One R] (i j : Fin m) :
    allOnes m R i j = 1 := by simp [allOnes_def]

@[simp]
theorem allOnes_transpose (m : ℕ) (R : Type*) [One R] :
    (allOnes m R)ᵀ = allOnes m R := by
  ext i j; simp

end MatrixHelpers

/-! ### Hierarchical Network Systems -/

/-- Directed network system specified by a nodup node list and a well-formed edge list
(`netw_sys` in the source). -/
@[ext]
structure NetwSys (α : Type*) where
  /-- Ordered list of distinct network nodes (`Ns`). -/
  nodes : List α
  /-- Ordered list of directed edges `(head, tail)` (`Es`). -/
  edges : List (α × α)
  /-- Every edge endpoint belongs to `nodes` (`network_wf`). -/
  network_wf : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ∈ nodes
  /-- Node labels are pairwise distinct (`distincts`). -/
  distincts : nodes.Nodup

/-- Network system with a nonempty edge list (`nonempty_netw_sys`). -/
@[ext]
structure NonemptyNetwSys (α : Type*) extends NetwSys α where
  /-- The edge list is nonempty (`edges_nempty`). -/
  edges_nempty : edges ≠ []

/-- Nonempty network system with no duplicate (parallel) directed edges (`nomulti_netw_sys`). -/
@[ext]
structure NomultiNetwSys (α : Type*) extends NonemptyNetwSys α where
  /-- Edges are pairwise distinct (`no_multi_edg`). -/
  no_multi_edg : edges.Nodup

/-- Nonempty network system closed under edge reversal (`sym_netw_sys`). -/
@[ext]
structure SymNetwSys (α : Type*) extends NonemptyNetwSys α where
  /-- Every directed edge has its reverse edge in `edges` (`symmetric`). -/
  symmetric : ∀ e ∈ edges, (e.2, e.1) ∈ edges

/-- Network system without multi-edges or self-loops (`simple_netw_sys`). -/
@[ext]
structure SimpleNetwSys (α : Type*) extends NomultiNetwSys α where
  /-- No edge connects a node to itself (`no_self_loop`). -/
  no_self_loop : ∀ e ∈ edges, e.1 ≠ e.2

/-- Weighted directed graph network system with positive weights on edges and zero outside
(`wdg_sys`). -/
@[ext]
structure WdgSys (α : Type*) extends NomultiNetwSys α where
  /-- Real-valued edge weight function (`wei`). -/
  wei : α × α → ℝ
  /-- Every edge in `edges` has strictly positive weight (`positive`). -/
  positive : ∀ e ∈ edges, 0 < wei e
  /-- Non-edges are characterized by zero weight (`zero`). -/
  zero : ∀ x y, (x, y) ∉ edges ↔ wei (x, y) = 0

/-- Loopless weighted directed graph network system (`simple_wdg_sys`). -/
@[ext]
structure SimpleWdgSys (α : Type*) extends WdgSys α where
  /-- No edge connects a node to itself (`no_self_loop`). -/
  no_self_loop : ∀ e ∈ edges, e.1 ≠ e.2

/-- Forget edge weights to view a `SimpleWdgSys` as a `SimpleNetwSys`. -/
@[expose] def SimpleWdgSys.toSimpleNetwSys {α : Type*} (G : SimpleWdgSys α) : SimpleNetwSys α :=
  { toNomultiNetwSys := G.toNomultiNetwSys, no_self_loop := G.no_self_loop }

theorem SimpleWdgSys.toSimpleNetwSys_def {α : Type*} (G : SimpleWdgSys α) :
    G.toSimpleNetwSys =
      { toNomultiNetwSys := G.toNomultiNetwSys, no_self_loop := G.no_self_loop } := (rfl)

@[simp]
theorem SimpleWdgSys.toSimpleNetwSys_toNomultiNetwSys {α : Type*} (G : SimpleWdgSys α) :
    G.toSimpleNetwSys.toNomultiNetwSys = G.toNomultiNetwSys := (rfl)

theorem SimpleWdgSys.toSimpleNetwSys_nodes {α : Type*} (G : SimpleWdgSys α) :
    G.toSimpleNetwSys.nodes = G.nodes := (rfl)

/-- Coercion from `SimpleWdgSys` to `SimpleNetwSys`. -/
instance {α : Type*} : CoeOut (SimpleWdgSys α) (SimpleNetwSys α) :=
  ⟨SimpleWdgSys.toSimpleNetwSys⟩

/-- Weighted directed graph whose edges all carry unit weight (`binary_wdg_sys`). -/
@[ext]
structure BinaryWdgSys (α : Type*) extends WdgSys α where
  /-- Every edge has unit weight (`wei_1`). -/
  wei_1 : ∀ e ∈ edges, wei e = 1

/-- Weighted directed graph equipped with a partition `nodes = n1 ++ n2` for Kron reduction
(`partitioned_wdg_sys`). -/
@[ext]
structure PartitionedWdgSys (α : Type*) extends WdgSys α where
  /-- Retained boundary node list (`N1`). -/
  n1 : List α
  /-- Interior node list to be eliminated (`N2`). -/
  n2 : List α
  /-- Concatenation partition of `nodes` (`subnodes`). -/
  subnodes : nodes = n1 ++ n2
  /-- At least two boundary nodes (`sub_ge2`). -/
  sub_ge2 : 2 ≤ n1.length
  /-- Nonempty interior node list (`n2_ne`). -/
  n2_ne : n2 ≠ []

/-- Symmetric weighted directed graph (`sym_wdg_sys`, representing weighted undirected graphs). -/
@[ext]
structure SymWdgSys (α : Type*) extends WdgSys α where
  /-- Every directed edge has its reverse edge in `edges` (`symmetric`). -/
  symmetric : ∀ e ∈ edges, (e.2, e.1) ∈ edges
  /-- Edge weights are symmetric under reversal (`sym_weight`). -/
  sym_weight : ∀ e ∈ edges, wei e = wei (e.2, e.1)

/-- Forget edge weights to view a `SymWdgSys` as a `SymNetwSys`. -/
@[expose] def SymWdgSys.toSymNetwSys {α : Type*} (G : SymWdgSys α) : SymNetwSys α :=
  { toNonemptyNetwSys := G.toNonemptyNetwSys, symmetric := G.symmetric }

theorem SymWdgSys.toSymNetwSys_def {α : Type*} (G : SymWdgSys α) :
    G.toSymNetwSys = { toNonemptyNetwSys := G.toNonemptyNetwSys, symmetric := G.symmetric } :=
  (rfl)

@[simp]
theorem SymWdgSys.toSymNetwSys_toNonemptyNetwSys {α : Type*} (G : SymWdgSys α) :
    G.toSymNetwSys.toNonemptyNetwSys = G.toNonemptyNetwSys := (rfl)

theorem SymWdgSys.toSymNetwSys_nodes {α : Type*} (G : SymWdgSys α) :
    G.toSymNetwSys.nodes = G.nodes := (rfl)

/-- Coercion from `SymWdgSys` to `SymNetwSys`. -/
instance {α : Type*} : CoeOut (SymWdgSys α) (SymNetwSys α) :=
  ⟨SymWdgSys.toSymNetwSys⟩

/-- Loopless unweighted (unit-weight) directed graph (`simple_binary_wdg_sys`). -/
@[ext]
structure SimpleBinaryWdgSys (α : Type*) extends SimpleWdgSys α where
  /-- Every edge has unit weight (`wei_1`). -/
  wei_1 : ∀ e ∈ edges, wei e = 1

/-- Forget looplessness to view a `SimpleBinaryWdgSys` as a `BinaryWdgSys`. -/
@[expose] def SimpleBinaryWdgSys.toBinaryWdgSys {α : Type*}
    (G : SimpleBinaryWdgSys α) : BinaryWdgSys α :=
  { toWdgSys := G.toWdgSys, wei_1 := G.wei_1 }

theorem SimpleBinaryWdgSys.toBinaryWdgSys_def {α : Type*} (G : SimpleBinaryWdgSys α) :
    G.toBinaryWdgSys = { toWdgSys := G.toWdgSys, wei_1 := G.wei_1 } := (rfl)

@[simp]
theorem SimpleBinaryWdgSys.toBinaryWdgSys_toWdgSys {α : Type*} (G : SimpleBinaryWdgSys α) :
    G.toBinaryWdgSys.toWdgSys = G.toWdgSys := (rfl)

theorem SimpleBinaryWdgSys.toBinaryWdgSys_nodes {α : Type*} (G : SimpleBinaryWdgSys α) :
    G.toBinaryWdgSys.nodes = G.nodes := (rfl)

/-- Coercion from `SimpleBinaryWdgSys` to `BinaryWdgSys`. -/
instance {α : Type*} : CoeOut (SimpleBinaryWdgSys α) (BinaryWdgSys α) :=
  ⟨SimpleBinaryWdgSys.toBinaryWdgSys⟩

/-- Symmetric unweighted (unit-weight) graph (`sym_binary_wdg_sys`). -/
@[ext]
structure SymBinaryWdgSys (α : Type*) extends SymWdgSys α where
  /-- Every edge has unit weight (`wei_1`). -/
  wei_1 : ∀ e ∈ edges, wei e = 1

/-- Forget symmetry to view a `SymBinaryWdgSys` as a `BinaryWdgSys`. -/
@[expose] def SymBinaryWdgSys.toBinaryWdgSys {α : Type*} (G : SymBinaryWdgSys α) : BinaryWdgSys α :=
  { toWdgSys := G.toWdgSys, wei_1 := G.wei_1 }

theorem SymBinaryWdgSys.toBinaryWdgSys_def {α : Type*} (G : SymBinaryWdgSys α) :
    G.toBinaryWdgSys = { toWdgSys := G.toWdgSys, wei_1 := G.wei_1 } := (rfl)

@[simp]
theorem SymBinaryWdgSys.toBinaryWdgSys_toWdgSys {α : Type*} (G : SymBinaryWdgSys α) :
    G.toBinaryWdgSys.toWdgSys = G.toWdgSys := (rfl)

theorem SymBinaryWdgSys.toBinaryWdgSys_nodes {α : Type*} (G : SymBinaryWdgSys α) :
    G.toBinaryWdgSys.nodes = G.nodes := (rfl)

/-- Coercion from `SymBinaryWdgSys` to `BinaryWdgSys`. -/
instance {α : Type*} : CoeOut (SymBinaryWdgSys α) (BinaryWdgSys α) :=
  ⟨SymBinaryWdgSys.toBinaryWdgSys⟩

/-! ### Canonical `Digraph` Bridges and Structural Properties -/

namespace NetwSys

variable {α : Type*} (G : NetwSys α)

/-- Canonical `Digraph α` induced by the edge list of `G`. -/
def toDigraph : Digraph α where
  Adj u v := (u, v) ∈ G.edges

theorem toDigraph_def : G.toDigraph = ⟨fun u v ↦ (u, v) ∈ G.edges⟩ := (rfl)

@[simp]
theorem toDigraph_adj (u v : α) : G.toDigraph.Adj u v ↔ (u, v) ∈ G.edges := Iff.rfl

/-- Canonical `Digraph (Fin G.nodes.length)` indexed by node list positions. -/
def toFinDigraph : Digraph (Fin G.nodes.length) where
  Adj i j := (G.nodes[i], G.nodes[j]) ∈ G.edges

theorem toFinDigraph_def :
    G.toFinDigraph = ⟨fun i j ↦ (G.nodes[i], G.nodes[j]) ∈ G.edges⟩ := (rfl)

@[simp]
theorem toFinDigraph_adj (i j : Fin G.nodes.length) :
    G.toFinDigraph.Adj i j ↔ (G.nodes[i], G.nodes[j]) ∈ G.edges := Iff.rfl

/-- Injectivity of `G.nodes` indexing (`distincts`). -/
theorem get_injective : Function.Injective (fun i : Fin G.nodes.length ↦ G.nodes[i]) := by
  intro i j hij
  exact Fin.ext (G.distincts.getElem_inj_iff.mp hij)

/-- Equality of entries in `G.nodes` implies equality of `Fin` indices. -/
theorem fin_eq_of_get_eq {i j : Fin G.nodes.length} (h : G.nodes[i] = G.nodes[j]) : i = j :=
  G.get_injective h

/-- Any edge in `G.edges` admits `Fin G.nodes.length` endpoint indices. -/
theorem exists_fin_of_mem_edges {e : α × α} (he : e ∈ G.edges) :
    ∃ i j : Fin G.nodes.length, G.nodes[i] = e.1 ∧ G.nodes[j] = e.2 := by
  obtain ⟨h1, h2⟩ := G.network_wf e he
  obtain ⟨i, hi, hni⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, hnj⟩ := List.mem_iff_getElem.mp h2
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hni, hnj⟩

end NetwSys

namespace NonemptyNetwSys

variable {α : Type*} (G : NonemptyNetwSys α)

/-- A nonempty network system has a nonempty node list. -/
theorem nodes_ne_nil : G.nodes ≠ [] := by
  intro hnil
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G.edges G.edges_nempty
  have hmem := (G.network_wf e he).1
  simp [hnil] at hmem

/-- The node count of a nonempty network system is strictly positive. -/
theorem zero_lt_nodes_length : 0 < G.nodes.length :=
  List.length_pos_of_ne_nil G.nodes_ne_nil

/-- `Fin G.nodes.length` is nonempty for any `NonemptyNetwSys`. -/
theorem nonempty_fin_nodes : Nonempty (Fin G.nodes.length) :=
  ⟨⟨0, G.zero_lt_nodes_length⟩⟩

end NonemptyNetwSys

namespace SymNetwSys

variable {α : Type*} (G : SymNetwSys α)

/-- Symmetry of the canonical `Digraph α` induced by a `SymNetwSys`. -/
theorem toDigraph_isSymmetric : G.toDigraph.IsSymmetric := by
  intro u v huv
  exact G.symmetric (u, v) huv

/-- Symmetry of the index-based `Digraph (Fin G.nodes.length)` induced by a `SymNetwSys`. -/
theorem toFinDigraph_isSymmetric : G.toFinDigraph.IsSymmetric := by
  intro i j hij
  exact G.symmetric (G.nodes[i], G.nodes[j]) hij

end SymNetwSys

namespace SimpleNetwSys

variable {α : Type*} (G : SimpleNetwSys α)

/-- Looplessness of the canonical `Digraph α` induced by a `SimpleNetwSys`. -/
theorem toDigraph_isLoopless : G.toDigraph.IsLoopless := by
  intro v hv
  exact G.no_self_loop (v, v) hv rfl

/-- Looplessness of the index-based `Digraph (Fin G.nodes.length)` induced by a `SimpleNetwSys`. -/
theorem toFinDigraph_isLoopless : G.toFinDigraph.IsLoopless := by
  intro i hi
  exact G.no_self_loop (G.nodes[i], G.nodes[i]) hi rfl

end SimpleNetwSys

namespace WdgSys

variable {α : Type*} (G : WdgSys α)

/-- Every edge has nonzero weight, and every non-edge has zero weight. -/
theorem mem_edges_iff_wei_ne_zero (x y : α) : (x, y) ∈ G.edges ↔ G.wei (x, y) ≠ 0 := by
  constructor
  · intro hmem; exact (G.positive (x, y) hmem).ne'
  · intro hne; by_contra hnot; exact hne ((G.zero x y).mp hnot)

/-- Edge weights are everywhere nonnegative on `α × α`. -/
theorem wei_nonneg (x y : α) : 0 ≤ G.wei (x, y) := by
  classical
  by_cases h : (x, y) ∈ G.edges
  · exact (G.positive (x, y) h).le
  · rw [(G.zero x y).mp h]

/-- Membership in `G.edges` is equivalent to strictly positive weight. -/
theorem mem_edges_iff_wei_pos (x y : α) : (x, y) ∈ G.edges ↔ 0 < G.wei (x, y) := by
  constructor
  · intro h; exact G.positive (x, y) h
  · intro hpos; exact (G.mem_edges_iff_wei_ne_zero x y).mpr hpos.ne'

/-- Injectivity of `G.edges` indexing (`no_multi_edg`). -/
theorem edges_get_injective : Function.Injective (fun k : Fin G.edges.length ↦ G.edges[k]) := by
  intro k₁ k₂ hk
  exact Fin.ext (G.no_multi_edg.getElem_inj_iff.mp hk)

end WdgSys

namespace PartitionedWdgSys

variable {α : Type*} (G : PartitionedWdgSys α)

/-- Total node count equals `G.n1.length + G.n2.length`. -/
theorem nodes_length_eq_add : G.nodes.length = G.n1.length + G.n2.length := by
  rw [G.subnodes, List.length_append]

/-- `n1` has pairwise distinct nodes. -/
theorem n1_nodup : G.n1.Nodup := by
  have h := G.distincts; rw [G.subnodes] at h; exact (List.nodup_append.mp h).1

/-- `n2` has pairwise distinct nodes. -/
theorem n2_nodup : G.n2.Nodup := by
  have h := G.distincts; rw [G.subnodes] at h; exact (List.nodup_append.mp h).2.1

/-- `n1` and `n2` are disjoint node lists. -/
theorem disjoint_n1_n2 : List.Disjoint G.n1 G.n2 := by
  have h := G.distincts; rw [G.subnodes] at h
  exact List.disjoint_iff_ne.mpr (List.nodup_append.mp h).2.2

/-- Strict positivity of `G.n2.length`. -/
theorem zero_lt_n2_length : 0 < G.n2.length :=
  List.length_pos_of_ne_nil G.n2_ne

end PartitionedWdgSys

end Papers.arxiv_2603_25682
