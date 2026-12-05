module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junran Yu, Gregory Gutin, Hong-Jian Lai,
   Xiaoyan Zhang, "Sharp bounds and extremal structure of minimally strongly $k$-connected
   digraphs", arXiv:2610.14979, https://arxiv.org/abs/2610.14979v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Fragment

/-!
# Degree Partitions, Defect Identities, and Charge Inequalities

This module formalizes the degree-partition definitions, master arc-counting identity, defect
formulas, fixed separating triples for $k$-heavy arcs, and charge-summation inequalities from
Sections 2 and 3 of Yu, Gutin, Lai, and Zhang (`arXiv:2610.14979v1`).

## Main declarations

- `outMinSet`, `outHeavySet`, `inMinSet`, `inHeavySet`, `outHeavyCount`, `inHeavyCount`,
  `biHeavyCount`, `heavyArcCount`, `lightArcCount`, `isAcyclic_heavyBipartiteGraph`,
  `heavyArcCount_add_one_le_of_pos`
- `master_arcCount_eq_nat`, `master_arcCount_eq_int`
- `posMissingPairs`, `negMissingPairs`, `posDefect`, `negDefect`, `posDefect_eq_int`,
  `negDefect_eq_int`
- `posFrag`, `sepSet`, `negFrag`, `chosenSepTriple_isArcSepTriple`,
  `posFrag_disjoint_of_same_head`, `negFrag_disjoint_of_same_tail`,
  `heavyArcCount_le_posDefect_of_k2`, `heavyArcCount_le_negDefect_of_k2`
- `alphaCharge`, `etaCharge`, `arcCharge`, `excessParam`,
  `sum_alphaCharge_le_posDefect`, `sum_etaCharge_le_negDefect`, `sum_arcCharge_le_defect_sum`,
  `excessParam_le_arcCharge`, `excessParam_mul_heavyArcCount_le_defect_sum`

## Source correspondence

- `mader_revise.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_14979

open Finset Function Relation

section DegreePartition
variable {V : Type*} [Fintype V]

/-- The set `X = {v | D.outDegree v = k}` of vertices of minimum outdegree `k`. -/
def outMinSet (D : Digraph V) (k : ℕ) : Set V := {v | D.outDegree v = k}

/-- Definitional unfolding of `outMinSet`. -/
lemma outMinSet_def (D : Digraph V) (k : ℕ) : outMinSet D k = {v | D.outDegree v = k} := rfl

/-- Membership characterization for `outMinSet`. -/
@[simp, grind =] theorem mem_outMinSet_iff {D : Digraph V} {k : ℕ} {v : V} :
    v ∈ outMinSet D k ↔ D.outDegree v = k := .rfl

/-- The set `R = {v | k < D.outDegree v}` of out-heavy vertices. -/
def outHeavySet (D : Digraph V) (k : ℕ) : Set V := {v | k < D.outDegree v}

/-- Definitional unfolding of `outHeavySet`. -/
lemma outHeavySet_def (D : Digraph V) (k : ℕ) : outHeavySet D k = {v | k < D.outDegree v} := rfl

/-- Membership characterization for `outHeavySet`. -/
@[simp, grind =] theorem mem_outHeavySet_iff {D : Digraph V} {k : ℕ} {v : V} :
    v ∈ outHeavySet D k ↔ k < D.outDegree v := .rfl

/-- The set `Y = {v | D.inDegree v = k}` of vertices of minimum indegree `k`. -/
def inMinSet (D : Digraph V) (k : ℕ) : Set V := {v | D.inDegree v = k}

/-- Definitional unfolding of `inMinSet`. -/
lemma inMinSet_def (D : Digraph V) (k : ℕ) : inMinSet D k = {v | D.inDegree v = k} := rfl

/-- Membership characterization for `inMinSet`. -/
@[simp, grind =] theorem mem_inMinSet_iff {D : Digraph V} {k : ℕ} {v : V} :
    v ∈ inMinSet D k ↔ D.inDegree v = k := .rfl

/-- The set `C = {v | k < D.inDegree v}` of in-heavy vertices. -/
def inHeavySet (D : Digraph V) (k : ℕ) : Set V := {v | k < D.inDegree v}

/-- Definitional unfolding of `inHeavySet`. -/
lemma inHeavySet_def (D : Digraph V) (k : ℕ) : inHeavySet D k = {v | k < D.inDegree v} := rfl

/-- Membership characterization for `inHeavySet`. -/
@[simp, grind =] theorem mem_inHeavySet_iff {D : Digraph V} {k : ℕ} {v : V} :
    v ∈ inHeavySet D k ↔ k < D.inDegree v := .rfl

/-- Reversing arcs swaps `outMinSet` and `inMinSet`. -/
@[simp] theorem outMinSet_reverse (D : Digraph V) (k : ℕ) :
    outMinSet D.reverse k = inMinSet D k := by ext v; simp

/-- Reversing arcs swaps `inMinSet` and `outMinSet`. -/
@[simp] theorem inMinSet_reverse (D : Digraph V) (k : ℕ) :
    inMinSet D.reverse k = outMinSet D k := by ext v; simp

/-- Reversing arcs swaps `outHeavySet` and `inHeavySet`. -/
@[simp] theorem outHeavySet_reverse (D : Digraph V) (k : ℕ) :
    outHeavySet D.reverse k = inHeavySet D k := by ext v; simp

/-- Reversing arcs swaps `inHeavySet` and `outHeavySet`. -/
@[simp] theorem inHeavySet_reverse (D : Digraph V) (k : ℕ) :
    inHeavySet D.reverse k = outHeavySet D k := by ext v; simp

/-- Disjointness of `outMinSet D k` and `outHeavySet D k`. -/
theorem disjoint_outMinSet_outHeavySet (D : Digraph V) (k : ℕ) :
    Disjoint (outMinSet D k) (outHeavySet D k) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_outMinSet_iff] at h1; rw [mem_outHeavySet_iff] at h2; omega

/-- Disjointness of `inMinSet D k` and `inHeavySet D k`. -/
theorem disjoint_inMinSet_inHeavySet (D : Digraph V) (k : ℕ) :
    Disjoint (inMinSet D k) (inHeavySet D k) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_inMinSet_iff] at h1; rw [mem_inHeavySet_iff] at h2; omega

/-- When `D` is loopless and `k`-vertex-strong, `outMinSet D k` and `outHeavySet D k` partition
`Set.univ`. -/
theorem outMinSet_union_outHeavySet_of_isVertexStrong {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    outMinSet D k ∪ outHeavySet D k = Set.univ := by
  ext v; simp only [Set.mem_union, mem_outMinSet_iff, mem_outHeavySet_iff, Set.mem_univ, iff_true]
  have hge := hloop.le_outDegree_of_isVertexStrong hstrong v
  omega

/-- When `D` is loopless and `k`-vertex-strong, `inMinSet D k` and `inHeavySet D k` partition
`Set.univ`. -/
theorem inMinSet_union_inHeavySet_of_isVertexStrong {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    inMinSet D k ∪ inHeavySet D k = Set.univ := by
  rw [← outMinSet_reverse, ← outHeavySet_reverse]
  exact outMinSet_union_outHeavySet_of_isVertexStrong (Digraph.isLoopless_reverse_iff.mpr hloop)
    (Digraph.isVertexStrong_reverse.mpr hstrong)

/-- The number `r = |R|` of vertices of outdegree strictly greater than `k`. -/
noncomputable def outHeavyCount (D : Digraph V) (k : ℕ) : ℕ := (outHeavySet D k).ncard

/-- Definitional unfolding of `outHeavyCount`. -/
lemma outHeavyCount_def (D : Digraph V) (k : ℕ) : outHeavyCount D k = (outHeavySet D k).ncard := rfl

/-- The number `s = |C|` of vertices of indegree strictly greater than `k`. -/
noncomputable def inHeavyCount (D : Digraph V) (k : ℕ) : ℕ := (inHeavySet D k).ncard

/-- Definitional unfolding of `inHeavyCount`. -/
lemma inHeavyCount_def (D : Digraph V) (k : ℕ) : inHeavyCount D k = (inHeavySet D k).ncard := rfl

/-- The number `p = |R ∩ C|` of vertices with both outdegree and indegree greater than `k`. -/
noncomputable def biHeavyCount (D : Digraph V) (k : ℕ) : ℕ :=
  (outHeavySet D k ∩ inHeavySet D k).ncard

/-- Definitional unfolding of `biHeavyCount`. -/
lemma biHeavyCount_def (D : Digraph V) (k : ℕ) :
    biHeavyCount D k = (outHeavySet D k ∩ inHeavySet D k).ncard := rfl

/-- The number `h = |E_k^>(D)|` of heavy arcs `(u, v)` with `k < d^+(u)` and `k < d^-(v)`. -/
noncomputable def heavyArcCount (D : Digraph V) (k : ℕ) : ℕ := (D.heavyArcSet k).ncard

/-- Definitional unfolding of `heavyArcCount`. -/
lemma heavyArcCount_def (D : Digraph V) (k : ℕ) : heavyArcCount D k = (D.heavyArcSet k).ncard := rfl

/-- The number `q = |A_D(X, Y)|` of arcs from `outMinSet D k` to `inMinSet D k`. -/
noncomputable def lightArcCount (D : Digraph V) (k : ℕ) : ℕ :=
  D.setArcCountBetween (outMinSet D k) (inMinSet D k)

/-- Definitional unfolding of `lightArcCount`. -/
lemma lightArcCount_def (D : Digraph V) (k : ℕ) :
    lightArcCount D k = D.setArcCountBetween (outMinSet D k) (inMinSet D k) := rfl

@[simp] theorem outHeavyCount_reverse (D : Digraph V) (k : ℕ) :
    outHeavyCount D.reverse k = inHeavyCount D k := by
  simp [outHeavyCount, inHeavyCount]

@[simp] theorem inHeavyCount_reverse (D : Digraph V) (k : ℕ) :
    inHeavyCount D.reverse k = outHeavyCount D k := by
  simp [outHeavyCount, inHeavyCount]

@[simp] theorem biHeavyCount_reverse (D : Digraph V) (k : ℕ) :
    biHeavyCount D.reverse k = biHeavyCount D k := by
  simp [biHeavyCount, Set.inter_comm]

@[simp] theorem heavyArcCount_reverse (D : Digraph V) (k : ℕ) :
    heavyArcCount D.reverse k = heavyArcCount D k := by
  rw [heavyArcCount, heavyArcCount]
  have heq : D.reverse.heavyArcSet k = Prod.swap ⁻¹' D.heavyArcSet k := by
    ext ⟨u, v⟩
    simp only [Digraph.mem_heavyArcSet_iff, Digraph.reverse_adj, Digraph.outDegree_reverse,
      Digraph.inDegree_reverse, Set.mem_preimage, Prod.swap_prod_mk]
    tauto
  have himg : Prod.swap '' D.heavyArcSet k = Prod.swap ⁻¹' D.heavyArcSet k := by
    ext ⟨u, v⟩; simp [Prod.swap]
  rw [heq, ← himg, Set.ncard_image_of_injective _ Prod.swap_injective]

@[simp] theorem lightArcCount_reverse (D : Digraph V) (k : ℕ) :
    lightArcCount D.reverse k = lightArcCount D k := by
  simp [lightArcCount]

/-- Upper bound `outHeavyCount D k ≤ Fintype.card V`. -/
theorem outHeavyCount_le_card (D : Digraph V) (k : ℕ) :
    outHeavyCount D k ≤ Fintype.card V := by
  rw [outHeavyCount, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Upper bound `inHeavyCount D k ≤ Fintype.card V`. -/
theorem inHeavyCount_le_card (D : Digraph V) (k : ℕ) :
    inHeavyCount D k ≤ Fintype.card V := by
  simpa using outHeavyCount_le_card D.reverse k

/-- Upper bound `biHeavyCount D k ≤ outHeavyCount D k`. -/
theorem biHeavyCount_le_outHeavyCount (D : Digraph V) (k : ℕ) :
    biHeavyCount D k ≤ outHeavyCount D k :=
  Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- Upper bound `biHeavyCount D k ≤ inHeavyCount D k`. -/
theorem biHeavyCount_le_inHeavyCount (D : Digraph V) (k : ℕ) :
    biHeavyCount D k ≤ inHeavyCount D k :=
  Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)

/-- Cardinality of `outMinSet D k` when `D` is loopless and `k`-vertex-strong. -/
theorem ncard_outMinSet_add_outHeavyCount {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (outMinSet D k).ncard + outHeavyCount D k = Fintype.card V := by
  rw [outHeavyCount, ← Set.ncard_union_eq (disjoint_outMinSet_outHeavySet D k)
    (Set.toFinite _) (Set.toFinite _), outMinSet_union_outHeavySet_of_isVertexStrong hloop hstrong,
    Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Cardinality of `inMinSet D k` when `D` is loopless and `k`-vertex-strong. -/
theorem ncard_inMinSet_add_inHeavyCount {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (inMinSet D k).ncard + inHeavyCount D k = Fintype.card V := by
  simpa using ncard_outMinSet_add_outHeavyCount (Digraph.isLoopless_reverse_iff.mpr hloop)
    (Digraph.isVertexStrong_reverse.mpr hstrong)

/-- Cardinality of `outMinSet D k ∩ inHeavySet D k`. -/
theorem ncard_outMinSet_inter_inHeavySet_add_biHeavyCount {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (outMinSet D k ∩ inHeavySet D k).ncard + biHeavyCount D k = inHeavyCount D k := by
  have hdisj : Disjoint (outMinSet D k ∩ inHeavySet D k) (outHeavySet D k ∩ inHeavySet D k) :=
    (disjoint_outMinSet_outHeavySet D k).mono Set.inter_subset_left Set.inter_subset_left
  have hun : (outMinSet D k ∩ inHeavySet D k) ∪ (outHeavySet D k ∩ inHeavySet D k) =
      inHeavySet D k := by
    rw [← Set.union_inter_distrib_right,
      outMinSet_union_outHeavySet_of_isVertexStrong hloop hstrong, Set.univ_inter]
  rw [biHeavyCount, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hun,
    inHeavyCount]

/-- Cardinality of `outHeavySet D k ∩ inMinSet D k`. -/
theorem ncard_outHeavySet_inter_inMinSet_add_biHeavyCount {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (outHeavySet D k ∩ inMinSet D k).ncard + biHeavyCount D k = outHeavyCount D k := by
  have h := ncard_outMinSet_inter_inHeavySet_add_biHeavyCount
    (Digraph.isLoopless_reverse_iff.mpr hloop) (Digraph.isVertexStrong_reverse.mpr hstrong)
  simpa [Set.inter_comm] using h

/-- Cardinality of `outHeavySet D k ∪ inHeavySet D k`. -/
theorem ncard_outHeavySet_union_inHeavySet_add_biHeavyCount (D : Digraph V) (k : ℕ) :
    (outHeavySet D k ∪ inHeavySet D k).ncard + biHeavyCount D k =
      outHeavyCount D k + inHeavyCount D k := by
  rw [biHeavyCount, outHeavyCount, inHeavyCount]
  exact Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _)

/-- Cardinality of `inHeavySet D k \ outHeavySet D k`. -/
theorem ncard_inHeavySet_sdiff_outHeavySet_add_biHeavyCount (D : Digraph V) (k : ℕ) :
    (inHeavySet D k \ outHeavySet D k).ncard + biHeavyCount D k = inHeavyCount D k := by
  rw [biHeavyCount, Set.inter_comm, ← Set.ncard_union_eq
    (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
    (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter, inHeavyCount]

/-- If `outHeavyCount D k = 0`, then `heavyArcCount D k = 0`. -/
theorem heavyArcCount_eq_zero_of_outHeavyCount_eq_zero {D : Digraph V} {k : ℕ}
    (hr : outHeavyCount D k = 0) : heavyArcCount D k = 0 := by
  rw [heavyArcCount, Set.ncard_eq_zero (Set.toFinite _)]
  ext ⟨u, v⟩; simp only [Digraph.mem_heavyArcSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hu, _⟩
  have hemp : outHeavySet D k = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hr
  have : u ∈ outHeavySet D k := hu
  rw [hemp] at this; exact this

/-- Mader's heavy bipartite forest theorem (Lemma 2.2): the bipartite graph
`ℱ_D = B(D_0)[R^+ ∪ C^-]` (`D.heavyBipartiteGraph k`) is a forest. -/
theorem isAcyclic_heavyBipartiteGraph {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) :
    (D.heavyBipartiteGraph k).IsAcyclic :=
  D.isAcyclic_heavyBipartiteGraph hloop hk hmin

/-- Mader's heavy bipartite forest bound: when `0 < heavyArcCount D k`,
`heavyArcCount D k + 1 ≤ outHeavyCount D k + inHeavyCount D k`. -/
theorem heavyArcCount_add_one_le_of_pos {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) (hpos : 0 < heavyArcCount D k) :
    heavyArcCount D k + 1 ≤ outHeavyCount D k + inHeavyCount D k :=
  D.ncard_heavyArcSet_le_of_pos hloop hk hmin hpos

/-- Master arc-counting identity (natural number form):
`|A(D)| + k(r + s) + q = 2kn + h`. -/
theorem master_arcCount_eq_nat {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    D.arcCount + k * (outHeavyCount D k + inHeavyCount D k) + lightArcCount D k =
      2 * k * Fintype.card V + heavyArcCount D k := by
  classical
  have hX_split : D.setArcCountBetween (outMinSet D k) (inHeavySet D k) + lightArcCount D k =
      k * (outMinSet D k).ncard := by
    rw [lightArcCount, ← D.setArcCountBetween_union_right_of_disjoint (outMinSet D k)
      (disjoint_inMinSet_inHeavySet D k).symm, Set.union_comm,
      inMinSet_union_inHeavySet_of_isVertexStrong hloop hstrong]
    have hsum := D.sum_outDegree_mem_eq_setArcCountBetween_univ (outMinSet D k).toFinset
    rw [Set.coe_toFinset] at hsum; rw [← hsum, Set.ncard_eq_toFinset_card']
    calc ∑ u ∈ (outMinSet D k).toFinset, D.outDegree u
        = ∑ _u ∈ (outMinSet D k).toFinset, k :=
          Finset.sum_congr rfl fun u hu ↦ (Set.mem_toFinset.mp hu).out
      _ = k * #(outMinSet D k).toFinset := by simp [mul_comm]
  have hY_split : D.setArcCountBetween (outHeavySet D k) (inMinSet D k) + lightArcCount D k =
      k * (inMinSet D k).ncard := by
    have h := D.reverse.setArcCountBetween_union_right_of_disjoint (outMinSet D.reverse k)
      (disjoint_inMinSet_inHeavySet D.reverse k).symm
    have hrev : D.reverse.setArcCountBetween (outMinSet D.reverse k) (inMinSet D.reverse k) +
        D.reverse.setArcCountBetween (outMinSet D.reverse k) (inHeavySet D.reverse k) =
        k * (outMinSet D.reverse k).ncard := by
      rw [add_comm, ← h, Set.union_comm,
        inMinSet_union_inHeavySet_of_isVertexStrong (Digraph.isLoopless_reverse_iff.mpr hloop)
          (Digraph.isVertexStrong_reverse.mpr hstrong)]
      have hsum := D.reverse.sum_outDegree_mem_eq_setArcCountBetween_univ
        (outMinSet D.reverse k).toFinset
      rw [Set.coe_toFinset] at hsum; rw [← hsum, Set.ncard_eq_toFinset_card']
      calc ∑ u ∈ (outMinSet D.reverse k).toFinset, D.reverse.outDegree u
          = ∑ _u ∈ (outMinSet D.reverse k).toFinset, k :=
            Finset.sum_congr rfl fun u hu ↦ (Set.mem_toFinset.mp hu).out
        _ = k * #(outMinSet D.reverse k).toFinset := by simp [mul_comm]
    simpa [lightArcCount, add_comm] using hrev
  have h_heavy_eq :
      D.setArcCountBetween (outHeavySet D k) (inHeavySet D k) = heavyArcCount D k := by
    rw [Digraph.setArcCountBetween_def, heavyArcCount]; congr 1
    ext ⟨u, v⟩
    simp only [Digraph.mem_arcSetBetween_iff, mem_outHeavySet_iff, mem_inHeavySet_iff,
      Digraph.mem_heavyArcSet_iff]
    tauto
  have h_all : D.arcCount = D.setArcCountBetween (outMinSet D k) (inHeavySet D k) +
      lightArcCount D k + heavyArcCount D k +
      D.setArcCountBetween (outHeavySet D k) (inMinSet D k) := by
    have h1 : D.arcCount = D.setArcCountBetween (outMinSet D k) Set.univ +
        D.setArcCountBetween (outHeavySet D k) Set.univ := by
      rw [← D.setArcCountBetween_univ_univ,
        ← outMinSet_union_outHeavySet_of_isVertexStrong hloop hstrong,
        D.setArcCountBetween_union_left_of_disjoint (disjoint_outMinSet_outHeavySet D k)]
    have h2 : D.setArcCountBetween (outMinSet D k) Set.univ =
        D.setArcCountBetween (outMinSet D k) (inMinSet D k) +
        D.setArcCountBetween (outMinSet D k) (inHeavySet D k) := by
      rw [← inMinSet_union_inHeavySet_of_isVertexStrong hloop hstrong,
        D.setArcCountBetween_union_right_of_disjoint _ (disjoint_inMinSet_inHeavySet D k)]
    have h3 : D.setArcCountBetween (outHeavySet D k) Set.univ =
        D.setArcCountBetween (outHeavySet D k) (inMinSet D k) +
        D.setArcCountBetween (outHeavySet D k) (inHeavySet D k) := by
      rw [← inMinSet_union_inHeavySet_of_isVertexStrong hloop hstrong,
        D.setArcCountBetween_union_right_of_disjoint _ (disjoint_inMinSet_inHeavySet D k)]
    rw [h1, h2, h3, lightArcCount, h_heavy_eq]; ring
  have hnX := ncard_outMinSet_add_outHeavyCount hloop hstrong
  have hnY := ncard_inMinSet_add_inHeavyCount hloop hstrong
  have hkX : k * (outMinSet D k).ncard + k * outHeavyCount D k = k * Fintype.card V := by
    rw [← mul_add, hnX]
  have hkY : k * (inMinSet D k).ncard + k * inHeavyCount D k = k * Fintype.card V := by
    rw [← mul_add, hnY]
  have hmul_rs : k * (outHeavyCount D k + inHeavyCount D k) =
      k * outHeavyCount D k + k * inHeavyCount D k := mul_add _ _ _
  have hmul_2n : 2 * k * Fintype.card V = k * Fintype.card V + k * Fintype.card V := by ring
  omega

/-- Master arc-counting identity (integer form): `|A(D)| = 2kn - k(r + s) + h - q`. -/
theorem master_arcCount_eq_int {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (D.arcCount : ℤ) = 2 * (k : ℤ) * (Fintype.card V : ℤ) -
      (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) +
      (heavyArcCount D k : ℤ) - (lightArcCount D k : ℤ) := by
  have h : (D.arcCount : ℤ) + (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) +
      (lightArcCount D k : ℤ) =
      2 * (k : ℤ) * (Fintype.card V : ℤ) + (heavyArcCount D k : ℤ) := by
    exact_mod_cast master_arcCount_eq_nat hloop hstrong
  linarith

end DegreePartition

section AdmissibleMissingPairs
variable {V : Type*} [Fintype V]

/-- The set `M^+ = {(x, c) ∈ X × C | x ≠ c ∧ ¬ D.Adj x c}` of missing admissible pairs from `X`
to `C`. -/
def posMissingPairs (D : Digraph V) (k : ℕ) : Set (V × V) :=
  {p | p.1 ∈ outMinSet D k ∧ p.2 ∈ inHeavySet D k ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2}

/-- Definitional unfolding of `posMissingPairs`. -/
lemma posMissingPairs_def (D : Digraph V) (k : ℕ) :
    posMissingPairs D k =
      {p | p.1 ∈ outMinSet D k ∧ p.2 ∈ inHeavySet D k ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2} := rfl

/-- Membership characterization for `posMissingPairs`. -/
@[simp, grind =] theorem mem_posMissingPairs_iff {D : Digraph V} {k : ℕ} {p : V × V} :
    p ∈ posMissingPairs D k ↔
      p.1 ∈ outMinSet D k ∧ p.2 ∈ inHeavySet D k ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 := .rfl

/-- The set `M^- = {(r', y) ∈ R × Y | r' ≠ y ∧ ¬ D.Adj r' y}` of missing admissible pairs from `R`
to `Y`. -/
def negMissingPairs (D : Digraph V) (k : ℕ) : Set (V × V) :=
  {p | p.1 ∈ outHeavySet D k ∧ p.2 ∈ inMinSet D k ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2}

/-- Definitional unfolding of `negMissingPairs`. -/
lemma negMissingPairs_def (D : Digraph V) (k : ℕ) :
    negMissingPairs D k =
      {p | p.1 ∈ outHeavySet D k ∧ p.2 ∈ inMinSet D k ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2} := rfl

/-- Membership characterization for `negMissingPairs`. -/
@[simp, grind =] theorem mem_negMissingPairs_iff {D : Digraph V} {k : ℕ} {p : V × V} :
    p ∈ negMissingPairs D k ↔
      p.1 ∈ outHeavySet D k ∧ p.2 ∈ inMinSet D k ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 := .rfl

/-- The defect `δ_+ = |M^+|`. -/
noncomputable def posDefect (D : Digraph V) (k : ℕ) : ℕ := (posMissingPairs D k).ncard

/-- Definitional unfolding of `posDefect`. -/
lemma posDefect_def (D : Digraph V) (k : ℕ) : posDefect D k = (posMissingPairs D k).ncard := rfl

/-- The defect `δ_- = |M^-|`. -/
noncomputable def negDefect (D : Digraph V) (k : ℕ) : ℕ := (negMissingPairs D k).ncard

/-- Definitional unfolding of `negDefect`. -/
lemma negDefect_def (D : Digraph V) (k : ℕ) : negDefect D k = (negMissingPairs D k).ncard := rfl

@[simp] theorem posDefect_reverse (D : Digraph V) (k : ℕ) :
    posDefect D.reverse k = negDefect D k := by
  rw [posDefect, negDefect]
  have heq : posMissingPairs D.reverse k = Prod.swap ⁻¹' negMissingPairs D k := by
    ext ⟨u, v⟩; simp [ne_comm]; tauto
  have himg : Prod.swap '' negMissingPairs D k = Prod.swap ⁻¹' negMissingPairs D k := by
    ext ⟨u, v⟩; simp [Prod.swap]
  rw [heq, ← himg, Set.ncard_image_of_injective _ Prod.swap_injective]

@[simp] theorem negDefect_reverse (D : Digraph V) (k : ℕ) :
    negDefect D.reverse k = posDefect D k :=
  (posDefect_reverse D.reverse k).symm

/-- Exact integer formula for `δ_+`: `δ_+ = q + (n - r)(s - k) - (s - p)`. -/
theorem posDefect_eq_int {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (posDefect D k : ℤ) = (lightArcCount D k : ℤ) +
      ((Fintype.card V : ℤ) - (outHeavyCount D k : ℤ)) *
        ((inHeavyCount D k : ℤ) - (k : ℤ)) -
      ((inHeavyCount D k : ℤ) - (biHeavyCount D k : ℤ)) := by
  classical
  let X := outMinSet D k
  let C := inHeavySet D k
  let adm : Set (V × V) := {p | p.1 ∈ X ∧ p.2 ∈ C ∧ p.1 ≠ p.2}
  let diagXC : Set (V × V) := (fun v ↦ (v, v)) '' (X ∩ C)
  have hdisj_diag : Disjoint adm diagXC := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ hadm ⟨w, _, heq⟩
    injection heq with h1 h2; exact hadm.2.2 (h1.symm.trans h2)
  have hun_diag : adm ∪ diagXC = X ×ˢ C := by
    ext ⟨u, v⟩; simp only [adm, diagXC, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_inter_iff, Prod.mk.injEq, Set.mem_prod]
    refine ⟨?_, fun ⟨hu, hv⟩ ↦ ?_⟩
    · rintro (⟨hu, hv, _⟩ | ⟨w, ⟨hwX, hwC⟩, rfl, rfl⟩); exacts [⟨hu, hv⟩, ⟨hwX, hwC⟩]
    · by_cases huv : u = v
      · subst huv; exact .inr ⟨u, ⟨hu, hv⟩, rfl, rfl⟩
      · exact .inl ⟨hu, hv, huv⟩
  have hcard_prod : (X ×ˢ C).ncard = X.ncard * C.ncard := by
    have hprod : ((X.toFinset ×ˢ C.toFinset : Finset (V × V)) : Set (V × V)) = X ×ˢ C := by
      ext ⟨u, v⟩; simp
    rw [← hprod, Set.ncard_coe_finset, Finset.card_product,
      ← Set.ncard_eq_toFinset_card' X, ← Set.ncard_eq_toFinset_card' C]
  have hcard_diag : diagXC.ncard = (X ∩ C).ncard :=
    Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  have hadm_sum : adm.ncard + (X ∩ C).ncard = X.ncard * C.ncard := by
    rw [← hcard_diag, ← Set.ncard_union_eq hdisj_diag (Set.toFinite _) (Set.toFinite _),
      hun_diag, hcard_prod]
  have hdisj_arc : Disjoint (D.arcSetBetween X C) (posMissingPairs D k) := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ harc hmiss; exact hmiss.2.2.2 harc.2.2
  have hun_arc : D.arcSetBetween X C ∪ posMissingPairs D k = adm := by
    ext ⟨u, v⟩; simp only [Digraph.mem_arcSetBetween_iff, mem_posMissingPairs_iff, adm,
      Set.mem_union, Set.mem_ofPred_eq, X, C]
    refine ⟨?_, fun ⟨hu, hv, hne⟩ ↦ ?_⟩
    · rintro (⟨hu, hv, hadj⟩ | ⟨hu, hv, hne, _⟩)
      · exact ⟨hu, hv, hloop.ne_of_adj hadj⟩
      · exact ⟨hu, hv, hne⟩
    · by_cases hadj : D.Adj u v
      exacts [.inl ⟨hu, hv, hadj⟩, .inr ⟨hu, hv, hne, hadj⟩]
  have hadm_arc : D.setArcCountBetween X C + posDefect D k = adm.ncard := by
    rw [Digraph.setArcCountBetween_def, posDefect,
      ← Set.ncard_union_eq hdisj_arc (Set.toFinite _) (Set.toFinite _), hun_arc]
  have hXC_sum : (X ∩ C).ncard + biHeavyCount D k = inHeavyCount D k :=
    ncard_outMinSet_inter_inHeavySet_add_biHeavyCount hloop hstrong
  have hX_sum : X.ncard + outHeavyCount D k = Fintype.card V :=
    ncard_outMinSet_add_outHeavyCount hloop hstrong
  have hX_arc : D.setArcCountBetween X C + lightArcCount D k = k * X.ncard := by
    rw [lightArcCount, ← D.setArcCountBetween_union_right_of_disjoint X
      (disjoint_inMinSet_inHeavySet D k).symm, Set.union_comm,
      inMinSet_union_inHeavySet_of_isVertexStrong hloop hstrong]
    have hsum := D.sum_outDegree_mem_eq_setArcCountBetween_univ X.toFinset
    rw [Set.coe_toFinset] at hsum; rw [← hsum, Set.ncard_eq_toFinset_card']
    calc ∑ u ∈ X.toFinset, D.outDegree u
        = ∑ _u ∈ X.toFinset, k := Finset.sum_congr rfl fun u hu ↦ (Set.mem_toFinset.mp hu).out
      _ = k * #X.toFinset := by simp [mul_comm]
  have hC_def : C.ncard = inHeavyCount D k := rfl
  have hadm_sum_z : (adm.ncard : ℤ) + ((X ∩ C).ncard : ℤ) =
      (X.ncard : ℤ) * (C.ncard : ℤ) := by exact_mod_cast hadm_sum
  have hadm_arc_z : (D.setArcCountBetween X C : ℤ) + (posDefect D k : ℤ) =
      (adm.ncard : ℤ) := by exact_mod_cast hadm_arc
  have hX_arc_z : (D.setArcCountBetween X C : ℤ) + (lightArcCount D k : ℤ) =
      (k : ℤ) * (X.ncard : ℤ) := by exact_mod_cast hX_arc
  have hmul_sub : ((Fintype.card V : ℤ) - (outHeavyCount D k : ℤ)) *
      ((inHeavyCount D k : ℤ) - (k : ℤ)) =
      (X.ncard : ℤ) * (C.ncard : ℤ) - (k : ℤ) * (X.ncard : ℤ) := by
    have hX_eq : (Fintype.card V : ℤ) - (outHeavyCount D k : ℤ) = (X.ncard : ℤ) := by omega
    rw [hX_eq, hC_def]; ring
  omega

/-- Exact integer formula for `δ_-`: `δ_- = q + (n - s)(r - k) - (r - p)`. -/
theorem negDefect_eq_int {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    (negDefect D k : ℤ) = (lightArcCount D k : ℤ) +
      ((Fintype.card V : ℤ) - (inHeavyCount D k : ℤ)) *
        ((outHeavyCount D k : ℤ) - (k : ℤ)) -
      ((outHeavyCount D k : ℤ) - (biHeavyCount D k : ℤ)) := by
  have h := posDefect_eq_int (Digraph.isLoopless_reverse_iff.mpr hloop)
    (Digraph.isVertexStrong_reverse.mpr hstrong)
  simpa using h

end AdmissibleMissingPairs

section FixedSeparatingTriplesAndCharging
variable {V : Type*} [Fintype V]

/-- Chosen separating triple `(F_x^+(y), S_{xy}, F_x^-(y))` for a heavy arc `e = (x, y)` in a
minimally `k`-vertex-strong digraph (`1 ≤ k`). -/
noncomputable def chosenSepTriple {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : Set V × Set V × Set V :=
  let h := Digraph.exists_isArcSepTriple_of_isCriticalArc hk hmin.1 (hmin.isCriticalArc e.2.1)
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

/-- The positive fragment `F_x^+(y)` associated with a heavy arc `e = (x, y)`. -/
noncomputable def posFrag {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : Set V :=
  (chosenSepTriple hk hmin e).1

/-- The separator `S_{xy}` associated with a heavy arc `e = (x, y)`. -/
noncomputable def sepSet {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : Set V :=
  (chosenSepTriple hk hmin e).2.1

/-- The negative fragment `F_x^-(y)` associated with a heavy arc `e = (x, y)`. -/
noncomputable def negFrag {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : Set V :=
  (chosenSepTriple hk hmin e).2.2

/-- Specification of `posFrag`, `sepSet`, `negFrag` as a `k`-arc-separating triple. -/
theorem chosenSepTriple_isArcSepTriple {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) :
    D.IsArcSepTriple k e.1.1 e.1.2 (posFrag hk hmin e) (sepSet hk hmin e) (negFrag hk hmin e) := by
  let h := Digraph.exists_isArcSepTriple_of_isCriticalArc hk hmin.1 (hmin.isCriticalArc e.2.1)
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

/-- Mader's same-head fragment disjointness: if `e₁, e₂ ∈ E_k^>(D)` are distinct heavy arcs with
the same head `e₁.1.2 = e₂.1.2`, then `Disjoint (posFrag hk hmin e₁) (posFrag hk hmin e₂)`. -/
theorem posFrag_disjoint_of_same_head {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) {e₁ e₂ : ↑(D.heavyArcSet k)}
    (hhead : e₁.1.2 = e₂.1.2) (hne : e₁ ≠ e₂) :
    Disjoint (posFrag hk hmin e₁) (posFrag hk hmin e₂) := by
  have htail : e₁.1.1 ≠ e₂.1.1 := fun ht ↦ hne (Subtype.ext (Prod.ext ht hhead))
  have ht₁ := chosenSepTriple_isArcSepTriple hk hmin e₁
  have ht₂ : D.IsArcSepTriple k e₂.1.1 e₁.1.2 (posFrag hk hmin e₂)
      (sepSet hk hmin e₂) (negFrag hk hmin e₂) := hhead ▸ chosenSepTriple_isArcSepTriple hk hmin e₂
  exact ht₁.disjoint_pos_of_same_head hloop hmin.1 e₁.2.2.2 htail ht₂

/-- Mader's same-tail fragment disjointness: if `e₁, e₂ ∈ E_k^>(D)` are distinct heavy arcs with
the same tail `e₁.1.1 = e₂.1.1`, then `Disjoint (negFrag hk hmin e₁) (negFrag hk hmin e₂)`. -/
theorem negFrag_disjoint_of_same_tail {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) {e₁ e₂ : ↑(D.heavyArcSet k)}
    (htail : e₁.1.1 = e₂.1.1) (hne : e₁ ≠ e₂) :
    Disjoint (negFrag hk hmin e₁) (negFrag hk hmin e₂) := by
  have hhead : e₁.1.2 ≠ e₂.1.2 := fun hh ↦ hne (Subtype.ext (Prod.ext htail hh))
  have ht₁ := chosenSepTriple_isArcSepTriple hk hmin e₁
  have ht₂ : D.IsArcSepTriple k e₁.1.1 e₂.1.2 (posFrag hk hmin e₂)
      (sepSet hk hmin e₂) (negFrag hk hmin e₂) := htail ▸ chosenSepTriple_isArcSepTriple hk hmin e₂
  exact ht₁.disjoint_neg_of_same_tail hloop hmin.1 e₁.2.2.1 hhead ht₂

/-- For `k = 2` and a `2`-heavy arc `e`, `negFrag ... e ∩ inMinSet D 2` is nonempty. -/
theorem negFrag_inter_inMinSet_nonempty_of_k2 {D : Digraph V} (hloop : D.IsLoopless)
    (hmin : D.IsMinimallyStrong 2) (e : ↑(D.heavyArcSet 2)) :
    (negFrag (Nat.le_succ 1) hmin e ∩ inMinSet D 2).Nonempty :=
  hmin.nonempty_inter_inDegree_two_of_heavy hloop e.2.2.1
    (chosenSepTriple_isArcSepTriple (Nat.le_succ 1) hmin e)

/-- For `k = 2` and a `2`-heavy arc `e`, `posFrag ... e ∩ outMinSet D 2` is nonempty. -/
theorem posFrag_inter_outMinSet_nonempty_of_k2 {D : Digraph V} (hloop : D.IsLoopless)
    (hmin : D.IsMinimallyStrong 2) (e : ↑(D.heavyArcSet 2)) :
    (posFrag (Nat.le_succ 1) hmin e ∩ outMinSet D 2).Nonempty :=
  hmin.nonempty_inter_outDegree_two_of_heavy hloop e.2.2.2
    (chosenSepTriple_isArcSepTriple (Nat.le_succ 1) hmin e)

/-- If `D` is loopless and minimally strongly `2`-connected, then
`heavyArcCount D 2 ≤ negDefect D 2`. -/
theorem heavyArcCount_le_negDefect_of_k2 {D : Digraph V} (hloop : D.IsLoopless)
    (hmin : D.IsMinimallyStrong 2) : heavyArcCount D 2 ≤ negDefect D 2 := by
  have hex : ∀ e : ↑(D.heavyArcSet 2), ∃ y ∈ negFrag (by omega) hmin e ∩ inMinSet D 2, True :=
    fun e ↦ let ⟨y, hy⟩ := negFrag_inter_inMinSet_nonempty_of_k2 hloop hmin e; ⟨y, hy, trivial⟩
  choose y hy _ using hex
  let f : ↑(D.heavyArcSet 2) → V × V := fun e ↦ (e.1.1, y e)
  have hinj : Injective f := by
    intro e₁ e₂ heq
    have hu : e₁.1.1 = e₂.1.1 := (Prod.mk.inj heq).1
    have hy_eq : y e₁ = y e₂ := (Prod.mk.inj heq).2
    by_contra hne
    exact Set.disjoint_left.mp (negFrag_disjoint_of_same_tail hloop (by omega) hmin hu hne)
      (hy e₁).1 (hy_eq ▸ (hy e₂).1)
  have hsub : Set.range f ⊆ negMissingPairs D 2 := by
    rintro _ ⟨e, rfl⟩
    have ht := chosenSepTriple_isArcSepTriple (by omega) hmin e
    have hyN : y e ∈ negFrag (by omega) hmin e := (hy e).1
    have hyY : y e ∈ inMinSet D 2 := (hy e).2
    refine ⟨e.2.2.1, hyY, ?_, ?_⟩
    · intro heq; exact Set.disjoint_left.mp ht.disjoint_pos_neg ht.mem_pos (heq ▸ hyN)
    · intro hadj
      have hm : (e.1.1, y e) ∈ D.arcSetBetween (posFrag (by omega) hmin e)
          (negFrag (by omega) hmin e) := ⟨ht.mem_pos, hyN, hadj⟩
      rw [ht.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      have hvC : e.1.2 ∈ inHeavySet D 2 := e.2.2.2
      exact Set.disjoint_left.mp (disjoint_inMinSet_inHeavySet D 2) (hm.2 ▸ hyY) hvC
  rw [heavyArcCount, negDefect, ← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective hinj]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- If `D` is loopless and minimally strongly `2`-connected, then
`heavyArcCount D 2 ≤ posDefect D 2`. -/
theorem heavyArcCount_le_posDefect_of_k2 {D : Digraph V} (hloop : D.IsLoopless)
    (hmin : D.IsMinimallyStrong 2) : heavyArcCount D 2 ≤ posDefect D 2 := by
  have h := heavyArcCount_le_negDefect_of_k2 (Digraph.isLoopless_reverse_iff.mpr hloop)
    (Digraph.isMinimallyStrong_reverse_iff.mpr hmin)
  simpa using h

/-- Positive-fragment charge `α_{uv} = |F_u^+(v) ∩ X|` of a heavy arc `e = (u, v)`. -/
noncomputable def alphaCharge {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : ℕ :=
  (posFrag hk hmin e ∩ outMinSet D k).ncard

/-- Definitional unfolding of `alphaCharge`. -/
lemma alphaCharge_def {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) :
    alphaCharge hk hmin e = (posFrag hk hmin e ∩ outMinSet D k).ncard := rfl

/-- Negative-fragment charge `η_{uv} = |F_u^-(v) ∩ Y|` of a heavy arc `e = (u, v)`. -/
noncomputable def etaCharge {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : ℕ :=
  (negFrag hk hmin e ∩ inMinSet D k).ncard

/-- Definitional unfolding of `etaCharge`. -/
lemma etaCharge_def {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) :
    etaCharge hk hmin e = (negFrag hk hmin e ∩ inMinSet D k).ncard := rfl

/-- Total charge `w_{uv} = α_{uv} + η_{uv}` of a heavy arc `e = (u, v)`. -/
noncomputable def arcCharge {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) : ℕ :=
  alphaCharge hk hmin e + etaCharge hk hmin e

/-- Definitional unfolding of `arcCharge`. -/
lemma arcCharge_def {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) :
    arcCharge hk hmin e = alphaCharge hk hmin e + etaCharge hk hmin e := rfl

/-- When `alphaCharge hk hmin e = 0`, `posFrag hk hmin e ⊆ outHeavySet D k`. -/
theorem subset_outHeavySet_of_alphaCharge_eq_zero {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} {hk : 1 ≤ k} {hmin : D.IsMinimallyStrong k} {e : ↑(D.heavyArcSet k)}
    (hα : alphaCharge hk hmin e = 0) : posFrag hk hmin e ⊆ outHeavySet D k := by
  intro v hv
  rcases (outMinSet_union_outHeavySet_of_isVertexStrong hloop hmin.1 ▸ Set.mem_univ v :
      v ∈ outMinSet D k ∪ outHeavySet D k) with hvX | hvR
  · have hemp : posFrag hk hmin e ∩ outMinSet D k = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hα
    have hm : v ∈ posFrag hk hmin e ∩ outMinSet D k := ⟨hv, hvX⟩
    rw [hemp] at hm; exact hm.elim
  · exact hvR

/-- When `etaCharge hk hmin e = 0`, `negFrag hk hmin e ⊆ inHeavySet D k`. -/
theorem subset_inHeavySet_of_etaCharge_eq_zero {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} {hk : 1 ≤ k} {hmin : D.IsMinimallyStrong k} {e : ↑(D.heavyArcSet k)}
    (hη : etaCharge hk hmin e = 0) : negFrag hk hmin e ⊆ inHeavySet D k := by
  intro v hv
  rcases (inMinSet_union_inHeavySet_of_isVertexStrong hloop hmin.1 ▸ Set.mem_univ v :
      v ∈ inMinSet D k ∪ inHeavySet D k) with hvY | hvC
  · have hemp : negFrag hk hmin e ∩ inMinSet D k = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hη
    have hm : v ∈ negFrag hk hmin e ∩ inMinSet D k := ⟨hv, hvY⟩
    rw [hemp] at hm; exact hm.elim
  · exact hvC

/-- When `posFrag hk hmin e = outHeavySet D k` and `negFrag hk hmin e = inHeavySet D k`,
`e.1` is the unique heavy arc of `D` and `heavyArcCount D k = 1`. -/
theorem heavyArcCount_eq_one_of_frag_eq {D : Digraph V} {k : ℕ} {hk : 1 ≤ k}
    {hmin : D.IsMinimallyStrong k} {e : ↑(D.heavyArcSet k)}
    (hpos : posFrag hk hmin e = outHeavySet D k)
    (hneg : negFrag hk hmin e = inHeavySet D k) : heavyArcCount D k = 1 := by
  have ht := chosenSepTriple_isArcSepTriple hk hmin e
  have h1 : D.heavyArcSet k = D.arcSetBetween (outHeavySet D k) (inHeavySet D k) := by
    ext ⟨u, v⟩
    simp only [Digraph.mem_heavyArcSet_iff, Digraph.mem_arcSetBetween_iff,
      mem_outHeavySet_iff, mem_inHeavySet_iff]
    tauto
  rw [← hpos, ← hneg, ht.arcSetBetween_eq] at h1
  rw [heavyArcCount, h1, Set.ncard_singleton]

/-- The excess parameter `λ = n - k + 1 - r - s + p` in `ℤ`. -/
noncomputable def excessParam (D : Digraph V) (k : ℕ) : ℤ :=
  (Fintype.card V : ℤ) - (k : ℤ) + 1 - (outHeavyCount D k : ℤ) -
    (inHeavyCount D k : ℤ) + (biHeavyCount D k : ℤ)

/-- Definitional unfolding of `excessParam`. -/
lemma excessParam_def (D : Digraph V) (k : ℕ) :
    excessParam D k = (Fintype.card V : ℤ) - (k : ℤ) + 1 - (outHeavyCount D k : ℤ) -
      (inHeavyCount D k : ℤ) + (biHeavyCount D k : ℤ) := rfl

/-- The finite set of `k`-heavy arcs of `D`, using `Classical.decPred` to avoid decidability
diamonds. -/
noncomputable def heavyArcFinset (D : Digraph V) (k : ℕ) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p ↦ p ∈ D.heavyArcSet k) (Classical.decPred _) Finset.univ

/-- Coercing `heavyArcFinset D k` to `Set (V × V)` yields `D.heavyArcSet k`. -/
@[simp] theorem coe_heavyArcFinset (D : Digraph V) (k : ℕ) :
    (heavyArcFinset D k : Set (V × V)) = D.heavyArcSet k := by
  ext p; simp [heavyArcFinset]

/-- Membership in `heavyArcFinset D k` is membership in `D.heavyArcSet k`. -/
@[simp, grind =] theorem mem_heavyArcFinset_iff {D : Digraph V} {k : ℕ} {p : V × V} :
    p ∈ heavyArcFinset D k ↔ p ∈ D.heavyArcSet k := by
  simp [heavyArcFinset]

/-- The cardinality of `heavyArcFinset D k` equals `heavyArcCount D k`. -/
@[simp] theorem card_heavyArcFinset (D : Digraph V) (k : ℕ) :
    #(heavyArcFinset D k) = heavyArcCount D k := by
  rw [heavyArcCount, ← coe_heavyArcFinset, Set.ncard_coe_finset]

/-- Positive-fragment total charge bound: `∑_{uv ∈ E_k^>(D)} α_{uv} ≤ δ_+`. -/
theorem sum_alphaCharge_le_posDefect {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) :
    ∑ e : ↑(heavyArcFinset D k),
        alphaCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ≤
      posDefect D k := by
  classical
  let S := Σ e : ↑(heavyArcFinset D k),
    ↑(posFrag hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ∩ outMinSet D k)
  let f : S → V × V := fun q ↦ (q.2.1, q.1.1.2)
  have hinj : Injective f := by
    rintro ⟨e₁, x₁, hx₁⟩ ⟨e₂, x₂, hx₂⟩ heq
    have hx : x₁ = x₂ := (Prod.mk.inj heq).1
    have hv : e₁.1.2 = e₂.1.2 := (Prod.mk.inj heq).2
    have he : e₁ = e₂ := by
      by_contra hne
      have hne' : (⟨e₁.1, mem_heavyArcFinset_iff.mp e₁.2⟩ : ↑(D.heavyArcSet k)) ≠
          ⟨e₂.1, mem_heavyArcFinset_iff.mp e₂.2⟩ :=
        fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : ↑(D.heavyArcSet k) → V × V) h))
      exact Set.disjoint_left.mp (posFrag_disjoint_of_same_head hloop hk hmin hv hne')
        hx₁.1 (hx ▸ hx₂.1)
    subst he; subst hx; rfl
  have hsub : Set.range f ⊆ posMissingPairs D k := by
    rintro _ ⟨⟨e, x, hx⟩, rfl⟩
    let e' : ↑(D.heavyArcSet k) := ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
    have ht := chosenSepTriple_isArcSepTriple hk hmin e'
    refine ⟨hx.2, e'.2.2.2, ?_, ?_⟩
    · intro heq; exact Set.disjoint_left.mp ht.disjoint_pos_neg (heq ▸ hx.1) ht.mem_neg
    · intro hadj
      have hm : (x, e'.1.2) ∈ D.arcSetBetween (posFrag hk hmin e') (negFrag hk hmin e') :=
        ⟨hx.1, ht.mem_neg, hadj⟩
      rw [ht.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      exact Set.disjoint_left.mp (disjoint_outMinSet_outHeavySet D k) (hm.1 ▸ hx.2) e'.2.2.1
  have hcardS : Fintype.card S = ∑ e : ↑(heavyArcFinset D k),
      alphaCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [alphaCharge, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← hcardS, posDefect, ← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hinj]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Negative-fragment total charge bound: `∑_{uv ∈ E_k^>(D)} η_{uv} ≤ δ_-`. -/
theorem sum_etaCharge_le_negDefect {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) :
    ∑ e : ↑(heavyArcFinset D k),
        etaCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ≤
      negDefect D k := by
  classical
  let S := Σ e : ↑(heavyArcFinset D k),
    ↑(negFrag hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ∩ inMinSet D k)
  let f : S → V × V := fun q ↦ (q.1.1.1, q.2.1)
  have hinj : Injective f := by
    rintro ⟨e₁, y₁, hy₁⟩ ⟨e₂, y₂, hy₂⟩ heq
    have hu : e₁.1.1 = e₂.1.1 := (Prod.mk.inj heq).1
    have hy : y₁ = y₂ := (Prod.mk.inj heq).2
    have he : e₁ = e₂ := by
      by_contra hne
      have hne' : (⟨e₁.1, mem_heavyArcFinset_iff.mp e₁.2⟩ : ↑(D.heavyArcSet k)) ≠
          ⟨e₂.1, mem_heavyArcFinset_iff.mp e₂.2⟩ :=
        fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : ↑(D.heavyArcSet k) → V × V) h))
      exact Set.disjoint_left.mp (negFrag_disjoint_of_same_tail hloop hk hmin hu hne')
        hy₁.1 (hy ▸ hy₂.1)
    subst he; subst hy; rfl
  have hsub : Set.range f ⊆ negMissingPairs D k := by
    rintro _ ⟨⟨e, y, hy⟩, rfl⟩
    let e' : ↑(D.heavyArcSet k) := ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
    have ht := chosenSepTriple_isArcSepTriple hk hmin e'
    refine ⟨e'.2.2.1, hy.2, ?_, ?_⟩
    · intro heq; exact Set.disjoint_left.mp ht.disjoint_pos_neg ht.mem_pos (heq ▸ hy.1)
    · intro hadj
      have hm : (e'.1.1, y) ∈ D.arcSetBetween (posFrag hk hmin e') (negFrag hk hmin e') :=
        ⟨ht.mem_pos, hy.1, hadj⟩
      rw [ht.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      exact Set.disjoint_left.mp (disjoint_inMinSet_inHeavySet D k) (hm.2 ▸ hy.2) e'.2.2.2
  have hcardS : Fintype.card S = ∑ e : ↑(heavyArcFinset D k),
      etaCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [etaCharge, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← hcardS, negDefect, ← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hinj]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Combined total charge bound: `∑_{uv ∈ E_k^>(D)} w_{uv} ≤ δ_+ + δ_-`. -/
theorem sum_arcCharge_le_defect_sum {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) :
    ∑ e : ↑(heavyArcFinset D k),
        arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ≤
      posDefect D k + negDefect D k := by
  simp only [arcCharge, Finset.sum_add_distrib]
  exact Nat.add_le_add (sum_alphaCharge_le_posDefect hloop hk hmin)
    (sum_etaCharge_le_negDefect hloop hk hmin)

/-- Exact decomposition `w_{uv} + |F_u^+(v) ∩ R| + |F_u^-(v) ∩ C| = n - k + 1` in `ℕ`. -/
theorem arcCharge_add_heavy_inter_eq {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) :
    arcCharge hk hmin e + (posFrag hk hmin e ∩ outHeavySet D k).ncard +
      (negFrag hk hmin e ∩ inHeavySet D k).ncard = Fintype.card V - k + 1 := by
  have ht := chosenSepTriple_isArcSepTriple hk hmin e
  have hpos : alphaCharge hk hmin e + (posFrag hk hmin e ∩ outHeavySet D k).ncard =
      (posFrag hk hmin e).ncard := by
    rw [alphaCharge, ← Set.ncard_union_eq
      ((disjoint_outMinSet_outHeavySet D k).mono Set.inter_subset_right Set.inter_subset_right)
      (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left,
      outMinSet_union_outHeavySet_of_isVertexStrong hloop hmin.1, Set.inter_univ]
  have hneg : etaCharge hk hmin e + (negFrag hk hmin e ∩ inHeavySet D k).ncard =
      (negFrag hk hmin e).ncard := by
    rw [etaCharge, ← Set.ncard_union_eq
      ((disjoint_inMinSet_inHeavySet D k).mono Set.inter_subset_right Set.inter_subset_right)
      (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left,
      inMinSet_union_inHeavySet_of_isVertexStrong hloop hmin.1, Set.inter_univ]
  have htot := ht.ncard_pos_add_neg
  rw [arcCharge]; omega

/-- Per-arc charge lower bound: for every heavy arc `e`, `w_e ≥ λ`. -/
theorem excessParam_le_arcCharge {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (e : ↑(D.heavyArcSet k)) :
    excessParam D k ≤ (arcCharge hk hmin e : ℤ) := by
  have ht := chosenSepTriple_isArcSepTriple hk hmin e
  have hsum := arcCharge_add_heavy_inter_eq hloop hk hmin e
  have hdisj : Disjoint (posFrag hk hmin e ∩ outHeavySet D k)
      (negFrag hk hmin e ∩ inHeavySet D k) :=
    ht.disjoint_pos_neg.mono Set.inter_subset_left Set.inter_subset_left
  have hsub : (posFrag hk hmin e ∩ outHeavySet D k) ∪ (negFrag hk hmin e ∩ inHeavySet D k) ⊆
      outHeavySet D k ∪ inHeavySet D k :=
    Set.union_subset_union Set.inter_subset_right Set.inter_subset_right
  have hle : (posFrag hk hmin e ∩ outHeavySet D k).ncard +
      (negFrag hk hmin e ∩ inHeavySet D k).ncard ≤ (outHeavySet D k ∪ inHeavySet D k).ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hun := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k
  have hlt : k < Fintype.card V := (Digraph.isVertexStrong_iff_card_and_induce_compl.mp hmin.1).1
  rw [excessParam]; omega

/-- Global charging inequality: `λ * h ≤ δ_+ + δ_-`. -/
theorem excessParam_mul_heavyArcCount_le_defect_sum {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) :
    excessParam D k * (heavyArcCount D k : ℤ) ≤ (posDefect D k : ℤ) + (negDefect D k : ℤ) := by
  have hsum_le : ∑ _e : ↑(heavyArcFinset D k), excessParam D k ≤
      ∑ e : ↑(heavyArcFinset D k),
        (arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ : ℤ) :=
    Finset.sum_le_sum fun e _ ↦
      excessParam_le_arcCharge hloop hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
  have hconst : ∑ _e : ↑(heavyArcFinset D k), excessParam D k =
      excessParam D k * (heavyArcCount D k : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_heavyArcFinset,
      nsmul_eq_mul, mul_comm]
  have htot : ∑ e : ↑(heavyArcFinset D k),
      (arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ : ℤ) ≤
      (posDefect D k : ℤ) + (negDefect D k : ℤ) := by
    exact_mod_cast sum_arcCharge_le_defect_sum hloop hk hmin
  linarith

end FixedSeparatingTriplesAndCharging

end Papers.arxiv_2610_14979
