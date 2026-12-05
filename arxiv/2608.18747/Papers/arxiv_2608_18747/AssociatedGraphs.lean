module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant,
   "Characteristic adjacency matrix associated with a hypergraph", arXiv:2608.18747,
   https://arxiv.org/abs/2608.18747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18747.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Associated Graphs, Quotient Line and `2`-Section Graphs, and Hypergraph Laplacians

This module formalizes the simple graph $\Gamma_H$ associated with a hypergraph, its transpose-dual
graph isomorphism $\Gamma_H \simeq \Gamma_{H^*}$ and dual preservation of simplicity and linearity,
the edge and vertex equivalence-relation quotients $\Gamma_H / \mathcal{R} \simeq L(H)$ and
$\Gamma_H / \mathcal{R}' \simeq [H]_2$, the real/imaginary matrix decomposition
$B_H = B'_H + B''_H$ with regular and uniform all-ones eigenvalues, the complex Hermitian Laplacian
$\mathcal{L}_H = \mathcal{D} - \mathfrak{A}_H$ and real associated-graph Laplacian
$L(\Gamma_H) = D - A(\Gamma_H)$, and the Fano-plane joint benchmark from Section 6 of Alain Bretto
and Alain Faisant, *Characteristic adjacency matrix associated with a hypergraph*
(`arXiv:2608.18747`), under standard Lean axioms.

## Main declarations

- **Associated simple graph and mixed-graph underlying structure**:
  `associatedGraph`, `associatedGraph_adj`, `associatedGraph_adj_iff_adjMatrix_ne_zero`,
  `associatedGraph_eq_underlyingGraph`, `ncard_neighborSet_associatedGraph`,
  `degree_associatedGraph`.
- **Dual associated-graph isomorphism and dual simple/linear preservation**:
  `associatedGraphDualIso`, `nonempty_associatedGraph_iso_dual`,
  `injOn_incEdges_of_isLinear_of_two_le_minDegree`,
  `isSimple_and_isLinear_and_two_le_minDegree_dual`,
  `isSimple_and_isLinear_and_two_le_minDegree_dual_iff`,
  `injective_inc_prod_incEdges_of_isSimple_of_isLinear_of_two_le_minDegree`,
  `associatedGraph_adj_iff_inc_prod_incEdges`.
- **Edge-fiber quotient $\Gamma_H / \mathcal{R}$ and isomorphism with $L(H)$**:
  `edgeRelSetoid`, `quotientGraphEdgeRel`, `quotientEdgeRelProj`, `surjective_quotientEdgeRelProj`,
  `quotientEdgeRelProj_eq_or_adj`, `quotientGraphEdgeRelIsoLineGraph`,
  `nonempty_quotientGraphEdgeRel_iso_lineGraph`,
  `nonempty_quotientGraphEdgeRel_iso_lineGraph_iff`.
- **Vertex-fiber quotient $\Gamma_H / \mathcal{R}'$ and isomorphism with $[H]_2$**:
  `vertRelSetoid`, `quotientGraphVertRel`, `quotientVertRelProj`, `surjective_quotientVertRelProj`,
  `quotientVertRelProj_eq_or_adj`, `quotientGraphVertRelIsoTwoSection`,
  `nonempty_quotientGraphVertRel_iso_twoSection`,
  `nonempty_quotientGraphVertRel_iso_twoSection_iff`,
  `IsWellFormed.quotientGraphEdgeRelIsoLineGraph`,
  `IsWellFormed.quotientGraphVertRelIsoTwoSection`, `IsWellFormed.nonempty_quotientGraph_isos`,
  `nonempty_quotientGraph_isos_iff_isWellFormed`.
- **Adjacency decomposition $B_H = B'_H + B''_H$ and regular/uniform spectra**:
  `associatedGraphAdjMatrix`, `realPartAdjMatrix`, `absImagPartAdjMatrix`,
  `associatedGraphAdjMatrix_apply_eq_norm_adjMatrix`, `associatedGraphAdjMatrix_eq_add`,
  `degree_eq_sum_absImagPartAdjMatrix_add_one`, `card_inc_eq_sum_realPartAdjMatrix_add_one`,
  `mulVec_one_absImagPartAdjMatrix_of_isRegular`, `mem_spectrum_absImagPartAdjMatrix_of_isRegular`,
  `mulVec_one_realPartAdjMatrix_of_isUniform`, `mem_spectrum_realPartAdjMatrix_of_isUniform`.
- **Hypergraph Laplacian $\mathcal{L}_H$, diagonal dominance, and $L(\Gamma_H)$**:
  `flagDegreeDiag`, `flagDegreeDiag_apply_self_eq_sum_norm`, `flagDegreeEndo`, `laplacianMatrix`,
  `laplacianEndo`, `isHermitian_laplacianMatrix`, `isSymmetric_laplacianEndo`,
  `laplacianEigenvalues₀`, `laplacianEigenvalues₀_def`,
  `posSemidef_of_isHermitian_of_offDiag_sum_le_re`,
  `remarkSevenCounterexample`, `not_posSemidef_of_abs_row_sum_le_diag`,
  `posSemidef_laplacianMatrix`, `re_inner_laplacianEndo_nonneg`, `laplacianEigenvalues₀_nonneg`,
  `sum_laplacianEigenvalues₀_eq_natCast`, `sum_laplacianEigenvalues₀`,
  `flagDegreeDiagReal`, `associatedGraphLaplacian`, `posSemidef_associatedGraphLaplacian`,
  `mulVec_one_associatedGraphLaplacian`.
- **Fano-plane intended-domain joint benchmark**:
  `fanoHypergraph`, `fanoHypergraph_joint_benchmark`.

## Source correspondence

- `articleJLAAA2026.tex`:
  - Section 6, Equation (3) and Remark 7 (lines 995–1033, 1084–1086): `associatedGraph`,
    `associatedGraph_adj_iff_adjMatrix_ne_zero`, `associatedGraph_eq_underlyingGraph`.
  - Section 6, Proposition 6.1 (lines 1035–1067): `associatedGraphDualIso`,
    `nonempty_associatedGraph_iso_dual`, `injOn_incEdges_of_isLinear_of_two_le_minDegree`,
    `isSimple_and_isLinear_and_two_le_minDegree_dual`,
    `injective_inc_prod_incEdges_of_isSimple_of_isLinear_of_two_le_minDegree`.
  - Section 6.1.1, Proposition 6.3 (lines 1105–1169): `edgeRelSetoid`, `quotientGraphEdgeRel`,
    `quotientEdgeRelProj`, `surjective_quotientEdgeRelProj`, `quotientEdgeRelProj_eq_or_adj`,
    `quotientGraphEdgeRelIsoLineGraph`, `nonempty_quotientGraphEdgeRel_iso_lineGraph`.
  - Section 6.1.2, Proposition 6.4 (lines 1170–1220): `vertRelSetoid`, `quotientGraphVertRel`,
    `quotientVertRelProj`, `surjective_quotientVertRelProj`, `quotientVertRelProj_eq_or_adj`,
    `quotientGraphVertRelIsoTwoSection`, `nonempty_quotientGraphVertRel_iso_twoSection`.
  - Section 6.1.2, Proposition 6.5 (lines 1222–1238): `associatedGraphAdjMatrix`,
    `realPartAdjMatrix`, `absImagPartAdjMatrix`, `associatedGraphAdjMatrix_apply_eq_norm_adjMatrix`,
    `associatedGraphAdjMatrix_eq_add`, `degree_eq_sum_absImagPartAdjMatrix_add_one`,
    `card_inc_eq_sum_realPartAdjMatrix_add_one`, `mulVec_one_absImagPartAdjMatrix_of_isRegular`,
    `mem_spectrum_absImagPartAdjMatrix_of_isRegular`, `mulVec_one_realPartAdjMatrix_of_isUniform`,
    `mem_spectrum_realPartAdjMatrix_of_isUniform`.
  - Section 6.2, Proposition 6.6 and Remarks 8–9 (lines 1242–1289): `flagDegreeDiag`,
    `flagDegreeEndo`, `laplacianMatrix`, `laplacianEndo`, `laplacianEigenvalues₀`,
    `posSemidef_of_isHermitian_of_offDiag_sum_le_re`, `not_posSemidef_of_abs_row_sum_le_diag`,
    `posSemidef_laplacianMatrix`, `re_inner_laplacianEndo_nonneg`, `laplacianEigenvalues₀_nonneg`,
    `sum_laplacianEigenvalues₀`, `associatedGraphLaplacian`, `posSemidef_associatedGraphLaplacian`,
    `mulVec_one_associatedGraphLaplacian`.
-/

@[expose] public section

open scoped ComplexOrder Finset InnerProductSpace Matrix

namespace Papers.arxiv_2608_18747

/-! ### 1. Associated Simple Graph $\Gamma_H$ and Mixed-Graph Underlying Structure -/

section AssociatedGraph

variable {V E : Type*}

/-- The *associated simple graph* $\Gamma_H = (VE; U)$ of a multi-hypergraph `H`, with vertex set
`H.flags` and edges joining flags that either share a hyperedge with distinct vertices or share a
vertex with distinct hyperedges. -/
def associatedGraph (H : MultiHypergraph V E) : SimpleGraph H.flags where
  Adj p q := (p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨hx, he⟩ ↦ ⟨hx.symm, he.symm⟩)
    (fun ⟨hx, he⟩ ↦ ⟨hx.symm, he.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨hx, _⟩ ↦ hx rfl) (fun ⟨_, he⟩ ↦ he rfl)⟩

/-- Definitional unfolding of `(associatedGraph H).Adj`. -/
lemma associatedGraph_def (H : MultiHypergraph V E) (p q : H.flags) :
    (associatedGraph H).Adj p q =
      ((p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2)) := rfl

/-- Adjacency characterization in `associatedGraph H`. -/
@[simp, grind =] theorem associatedGraph_adj {H : MultiHypergraph V E} {p q : H.flags} :
    (associatedGraph H).Adj p q ↔
      (p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2) := Iff.rfl

/-- Adjacency in `associatedGraph H` holds if and only if the entry `adjMatrix H p q` is nonzero. -/
theorem associatedGraph_adj_iff_adjMatrix_ne_zero (H : MultiHypergraph V E) [LinearOrder E]
    {p q : H.flags} :
    (associatedGraph H).Adj p q ↔ adjMatrix H p q ≠ 0 := by
  rw [adjMatrix_ne_zero_iff, associatedMixedGraph_underlyingGraph_adj, associatedGraph_adj]

/-- The associated simple graph `associatedGraph H` equals the underlying simple graph of
`associatedMixedGraph H`. -/
theorem associatedGraph_eq_underlyingGraph (H : MultiHypergraph V E) [LinearOrder E] :
    associatedGraph H = (associatedMixedGraph H).underlyingGraph := by
  ext p q
  rw [associatedGraph_adj, associatedMixedGraph_underlyingGraph_adj]

/-- Every flag `p : H.flags` has positive vertex degree, positive hyperedge size, and
`2 ≤ H.degree p.1.1 + #(H.inc p.1.2)`. -/
theorem two_le_degree_add_card_inc_flag (H : MultiHypergraph V E) (p : H.flags) :
    1 ≤ H.degree p.1.1 ∧ 1 ≤ #(H.inc p.1.2) ∧ 2 ≤ H.degree p.1.1 + #(H.inc p.1.2) := by
  obtain ⟨he, hx⟩ := MultiHypergraph.mem_flags_iff.mp p.2
  have hdeg : 1 ≤ H.degree p.1.1 := by
    rw [MultiHypergraph.degree_def]
    exact Finset.card_pos.mpr ⟨p.1.2, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hx⟩⟩
  have hinc : 1 ≤ #(H.inc p.1.2) := Finset.card_pos.mpr ⟨p.1.1, hx⟩
  exact ⟨hdeg, hinc, by omega⟩

/-- Neighbor-set cardinality of a flag `p` in `associatedGraph H`:
$d_{\Gamma_H}(xe) = d_H(x) + |\varepsilon(e)| - 2$. -/
theorem ncard_neighborSet_associatedGraph (H : MultiHypergraph V E) (p : H.flags) :
    ((associatedGraph H).neighborSet p).ncard = H.degree p.1.1 + #(H.inc p.1.2) - 2 := by
  classical
  obtain ⟨he_p, hx_p⟩ := MultiHypergraph.mem_flags_iff.mp p.2
  have hp_inc : p.1.2 ∈ H.incEdges p.1.1 := MultiHypergraph.mem_incEdges_iff.mpr ⟨he_p, hx_p⟩
  let S₁ : Set H.flags := {q : H.flags | p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2}
  let S₂ : Set H.flags := {q : H.flags | p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2}
  have hpart : (associatedGraph H).neighborSet p = S₁ ∪ S₂ := by
    ext q; simp [SimpleGraph.mem_neighborSet, S₁, S₂]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.1 h₂.1
  have hbij₁ : S₁ ≃ (H.inc p.1.2).erase p.1.1 :=
    { toFun := fun q ↦ ⟨q.1.1.1, Finset.mem_erase.mpr
        ⟨q.2.1.symm, q.2.2 ▸ (MultiHypergraph.mem_flags_iff.mp q.1.2).2⟩⟩
      invFun := fun y ↦ ⟨⟨(y.1, p.1.2),
        MultiHypergraph.mem_flags_iff.mpr ⟨he_p, Finset.mem_of_mem_erase y.2⟩⟩,
        (Finset.ne_of_mem_erase y.2).symm, rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hq⟩ ↦ by ext : 2; exact Prod.ext rfl hq.2
      right_inv := fun _ ↦ rfl }
  have hbij₂ : S₂ ≃ (H.incEdges p.1.1).erase p.1.2 :=
    { toFun := fun q ↦ ⟨q.1.1.2, Finset.mem_erase.mpr ⟨q.2.2.symm,
        MultiHypergraph.mem_incEdges_iff.mpr
          ⟨(MultiHypergraph.mem_flags_iff.mp q.1.2).1,
           q.2.1 ▸ (MultiHypergraph.mem_flags_iff.mp q.1.2).2⟩⟩⟩
      invFun := fun a ↦
        let ha := MultiHypergraph.mem_incEdges_iff.mp (Finset.mem_of_mem_erase a.2)
        ⟨⟨(p.1.1, a.1), MultiHypergraph.mem_flags_iff.mpr ⟨ha.1, ha.2⟩⟩,
          rfl, (Finset.ne_of_mem_erase a.2).symm⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hq⟩ ↦ by ext : 2; exact Prod.ext hq.1 rfl
      right_inv := fun _ ↦ rfl }
  have hcard₁ : S₁.ncard = #(H.inc p.1.2) - 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr hbij₁, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem hx_p]
  have hcard₂ : S₂.ncard = H.degree p.1.1 - 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr hbij₂, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem hp_inc, MultiHypergraph.degree_def]
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard₁, hcard₂]
  obtain ⟨hdeg, hinc, _⟩ := two_le_degree_add_card_inc_flag H p
  omega

/-- Under decidable adjacency on `associatedGraph H`, every flag `p` has graph degree
`H.degree p.1.1 + #(H.inc p.1.2) - 2`. -/
@[simp] theorem degree_associatedGraph (H : MultiHypergraph V E)
    [DecidableRel (associatedGraph H).Adj] (p : H.flags) :
    (associatedGraph H).degree p = H.degree p.1.1 + #(H.inc p.1.2) - 2 := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_associatedGraph]

end AssociatedGraph

/-! ### 2. Dual Associated-Graph Isomorphism and Dual Simple/Linear Preservation -/

section DualAssociatedGraph

variable {V E : Type*}

/-- Canonical graph isomorphism $\Gamma_H \simeq \Gamma_{H^*}$ induced by `H.flagsDualEquiv` for
any multi-hypergraph `H`. -/
def associatedGraphDualIso (H : MultiHypergraph V E) :
    associatedGraph H ≃g associatedGraph H.dual where
  toEquiv := H.flagsDualEquiv
  map_rel_iff' {p q} := by
    simp only [associatedGraph_adj]
    change ((p.1.2 ≠ q.1.2 ∧ p.1.1 = q.1.1) ∨ (p.1.2 = q.1.2 ∧ p.1.1 ≠ q.1.1)) ↔
      (p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2)
    tauto

/-- The underlying equivalence of `associatedGraphDualIso H` is `H.flagsDualEquiv`. -/
@[simp, grind =] lemma associatedGraphDualIso_toEquiv (H : MultiHypergraph V E) :
    (associatedGraphDualIso H).toEquiv = H.flagsDualEquiv := rfl
/-- Forward coordinate evaluation of `associatedGraphDualIso H`. -/
@[grind =] lemma associatedGraphDualIso_apply (H : MultiHypergraph V E) (p : H.flags) :
    (associatedGraphDualIso H p : E × V) = p.1.swap := rfl
/-- Inverse coordinate evaluation of `associatedGraphDualIso H`. -/
@[grind =] lemma associatedGraphDualIso_symm_apply (H : MultiHypergraph V E)
    (p : H.dual.flags) :
    ((associatedGraphDualIso H).symm p : V × E) = p.1.swap := rfl
/-- The associated graphs of `H` and its transpose dual `H.dual` are always isomorphic. -/
theorem nonempty_associatedGraph_iso_dual (H : MultiHypergraph V E) :
    Nonempty (associatedGraph H ≃g associatedGraph H.dual) :=
  ⟨associatedGraphDualIso H⟩

/-- In a linear hypergraph `H` with `2 ≤ minDegree H`, distinct active vertices in `H.verts` have
distinct incident-edge stars (`Set.InjOn H.incEdges H.verts`). -/
theorem injOn_incEdges_of_isLinear_of_two_le_minDegree {H : MultiHypergraph V E}
    (hlin : IsLinear H) (hmin : 2 ≤ minDegree H) :
    Set.InjOn H.incEdges (H.verts : Set V) := by
  intro x hx y _ hxy
  have hdeg : 2 ≤ #(H.incEdges x) := by
    rw [← MultiHypergraph.degree_def]
    exact hmin.trans (minDegree_le_degree hx)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hdeg)
  have he₁' : e₁ ∈ H.incEdges y := hxy ▸ he₁
  have he₂' : e₂ ∈ H.incEdges y := hxy ▸ he₂
  obtain ⟨he₁_ed, hx₁⟩ := MultiHypergraph.mem_incEdges_iff.mp he₁
  obtain ⟨he₂_ed, hx₂⟩ := MultiHypergraph.mem_incEdges_iff.mp he₂
  exact isLinear_iff_forall.mp hlin he₁_ed he₂_ed hne hx₁ hx₂
    (MultiHypergraph.mem_incEdges_iff.mp he₁').2
    (MultiHypergraph.mem_incEdges_iff.mp he₂').2

/-- If `H` is simple and linear with `2 ≤ minDegree H`, then its transpose dual `H.dual` is also
simple and linear with `2 ≤ minDegree H.dual`. -/
theorem isSimple_and_isLinear_and_two_le_minDegree_dual {H : MultiHypergraph V E}
    (hsimple : IsSimple H) (hlin : IsLinear H) (hmin : 2 ≤ minDegree H) :
    IsSimple H.dual ∧ IsLinear H.dual ∧ 2 ≤ minDegree H.dual := by
  have hverts_ne : H.verts.Nonempty := by
    by_contra hnot
    rw [minDegree_def] at hmin
    split_ifs at hmin
    omega
  obtain ⟨x₀, hx₀⟩ := hverts_ne
  have hdeg₀ : 2 ≤ #(H.incEdges x₀) := by
    rw [← MultiHypergraph.degree_def]
    exact hmin.trans (minDegree_le_degree hx₀)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hdeg₀)
  have hedges_ne : H.dual.verts.Nonempty :=
    ⟨e₀, (MultiHypergraph.mem_incEdges_iff.mp he₀).1⟩
  refine ⟨⟨injOn_incEdges_of_isLinear_of_two_le_minDegree hlin hmin, fun x hx ↦ ?_⟩,
    hlin.dual, ?_⟩
  · change 2 ≤ #(H.incEdges x)
    rw [← MultiHypergraph.degree_def]
    exact hmin.trans (minDegree_le_degree hx)
  · rw [minDegree_def]
    split_ifs
    rw [Finset.le_inf'_iff]
    intro e he
    rw [MultiHypergraph.degree_dual]
    exact hsimple.2 e he

/-- Equivalence of simplicity, linearity, and minimum degree at least `2` across transpose
duality. -/
theorem isSimple_and_isLinear_and_two_le_minDegree_dual_iff {H : MultiHypergraph V E} :
    (IsSimple H.dual ∧ IsLinear H.dual ∧ 2 ≤ minDegree H.dual) ↔
      (IsSimple H ∧ IsLinear H ∧ 2 ≤ minDegree H) :=
  ⟨fun ⟨hs, hl, hm⟩ ↦ H.dual_dual ▸ isSimple_and_isLinear_and_two_le_minDegree_dual hs hl hm,
   fun ⟨hs, hl, hm⟩ ↦ isSimple_and_isLinear_and_two_le_minDegree_dual hs hl hm⟩

/-- Under `IsSimple H`, `IsLinear H`, and `2 ≤ minDegree H`, the extensional set-pair map
`p ↦ (H.inc p.1.2, H.incEdges p.1.1)` on `H.flags` is injective. -/
theorem injective_inc_prod_incEdges_of_isSimple_of_isLinear_of_two_le_minDegree
    {H : MultiHypergraph V E} (hsimple : IsSimple H) (hlin : IsLinear H)
    (hmin : 2 ≤ minDegree H) :
    Function.Injective (fun p : H.flags ↦ (H.inc p.1.2, H.incEdges p.1.1)) := by
  have hinj_v := injOn_incEdges_of_isLinear_of_two_le_minDegree hlin hmin
  intro p q hpq
  obtain ⟨hinc_eq, hstar_eq⟩ := Prod.mk.inj hpq
  have hp := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2
  have hq := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp q.2
  exact Subtype.ext (Prod.ext (hinj_v hp.1 hq.1 hstar_eq) (hsimple.1 hp.2.1 hq.2.1 hinc_eq))

/-- Under `IsSimple H`, `IsLinear H`, and `2 ≤ minDegree H`, adjacency in `associatedGraph H` is
characterized extensionally by equality of either `H.inc` or `H.incEdges` (and inequality of the
other). -/
theorem associatedGraph_adj_iff_inc_prod_incEdges {H : MultiHypergraph V E}
    (hsimple : IsSimple H) (hlin : IsLinear H) (hmin : 2 ≤ minDegree H) {p q : H.flags} :
    (associatedGraph H).Adj p q ↔
      (H.incEdges p.1.1 ≠ H.incEdges q.1.1 ∧ H.inc p.1.2 = H.inc q.1.2) ∨
        (H.incEdges p.1.1 = H.incEdges q.1.1 ∧ H.inc p.1.2 ≠ H.inc q.1.2) := by
  have hinj_v := injOn_incEdges_of_isLinear_of_two_le_minDegree hlin hmin
  have hp := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2
  have hq := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp q.2
  have hv_iff : p.1.1 = q.1.1 ↔ H.incEdges p.1.1 = H.incEdges q.1.1 :=
    ⟨congrArg H.incEdges, fun h ↦ hinj_v hp.1 hq.1 h⟩
  have he_iff : p.1.2 = q.1.2 ↔ H.inc p.1.2 = H.inc q.1.2 :=
    ⟨congrArg H.inc, fun h ↦ hsimple.1 hp.2.1 hq.2.1 h⟩
  simp only [associatedGraph_adj, ne_eq, hv_iff, he_iff]

end DualAssociatedGraph

/-! ### 3. Edge-Fiber Quotient $\Gamma_H / \mathcal{R}$ and Isomorphism with the Line Graph -/

section EdgeRelQuotient

variable {V E : Type*}

/-- Equivalence relation $\mathcal{R}$ on `H.flags` identifying flags in the same hyperedge
(`p.1.2 = q.1.2`). -/
def edgeRelSetoid (H : MultiHypergraph V E) : Setoid H.flags where
  r p q := p.1.2 = q.1.2
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional unfolding of `(edgeRelSetoid H).r`. -/
lemma edgeRelSetoid_def (H : MultiHypergraph V E) (p q : H.flags) :
    (edgeRelSetoid H).r p q = (p.1.2 = q.1.2) := rfl

/-- Equivalence characterization for `edgeRelSetoid H`. -/
@[simp, grind =] theorem edgeRelSetoid_rel_iff {H : MultiHypergraph V E} {p q : H.flags} :
    edgeRelSetoid H p q ↔ p.1.2 = q.1.2 :=
  Iff.rfl

/-- Well-definedness of hyperedge intersection across `edgeRelSetoid H`-equivalent flags. -/
lemma edgeRel_inter_congr {H : MultiHypergraph V E} (a₁ b₁ a₂ b₂ : H.flags)
    (ha : @HasEquiv.Equiv H.flags (@instHasEquivOfSetoid H.flags (edgeRelSetoid H)) a₁ a₂)
    (hb : @HasEquiv.Equiv H.flags (@instHasEquivOfSetoid H.flags (edgeRelSetoid H)) b₁ b₂) :
    (∃ x : V, x ∈ H.inc a₁.1.2 ∧ x ∈ H.inc b₁.1.2) =
      (∃ x : V, x ∈ H.inc a₂.1.2 ∧ x ∈ H.inc b₂.1.2) := by
  change a₁.1.2 = a₂.1.2 at ha
  change b₁.1.2 = b₂.1.2 at hb
  rw [ha, hb]

/-- Quotient simple graph $\Gamma_H / \mathcal{R}$ on `Quotient (edgeRelSetoid H)`, in which two
distinct hyperedge classes are adjacent iff their incident vertex sets intersect. -/
def quotientGraphEdgeRel (H : MultiHypergraph V E) :
    SimpleGraph (Quotient (edgeRelSetoid H)) where
  Adj u v := u ≠ v ∧ @Quotient.lift₂ H.flags H.flags Prop (edgeRelSetoid H) (edgeRelSetoid H)
    (fun p q : H.flags ↦ ∃ x : V, x ∈ H.inc p.1.2 ∧ x ∈ H.inc q.1.2) edgeRel_inter_congr u v
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    revert h
    refine Quotient.inductionOn₂ u v fun _ _ ⟨x, hx₁, hx₂⟩ ↦ ⟨x, hx₂, hx₁⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `(quotientGraphEdgeRel H).Adj`. -/
lemma quotientGraphEdgeRel_def (H : MultiHypergraph V E) (u v : Quotient (edgeRelSetoid H)) :
    (quotientGraphEdgeRel H).Adj u v =
      (u ≠ v ∧ @Quotient.lift₂ H.flags H.flags Prop (edgeRelSetoid H) (edgeRelSetoid H)
        (fun p q : H.flags ↦ ∃ x : V, x ∈ H.inc p.1.2 ∧ x ∈ H.inc q.1.2)
        edgeRel_inter_congr u v) := rfl

/-- Adjacency of two quotient classes `Quotient.mk (edgeRelSetoid H) p` and
`Quotient.mk (edgeRelSetoid H) q` in `quotientGraphEdgeRel H`. -/
@[simp, grind =] theorem quotientGraphEdgeRel_adj_mk {H : MultiHypergraph V E} {p q : H.flags} :
    (quotientGraphEdgeRel H).Adj (Quotient.mk (edgeRelSetoid H) p)
      (Quotient.mk (edgeRelSetoid H) q) ↔
      p.1.2 ≠ q.1.2 ∧ ∃ x : V, x ∈ H.inc p.1.2 ∧ x ∈ H.inc q.1.2 := by
  rw [quotientGraphEdgeRel_def, ne_eq, Quotient.eq]
  rfl

/-- Canonical quotient map $\pi_{\mathcal{R}} : VE \to VE / \mathcal{R}$. -/
def quotientEdgeRelProj (H : MultiHypergraph V E) : H.flags → Quotient (edgeRelSetoid H) :=
  Quotient.mk (edgeRelSetoid H)

/-- Definitional unfolding of `quotientEdgeRelProj`. -/
lemma quotientEdgeRelProj_def (H : MultiHypergraph V E) :
    quotientEdgeRelProj H = Quotient.mk (edgeRelSetoid H) := rfl

/-- Equality of projections under `quotientEdgeRelProj H` characterizes shared hyperedge index. -/
@[simp, grind =] theorem quotientEdgeRelProj_eq_iff {H : MultiHypergraph V E} {p q : H.flags} :
    quotientEdgeRelProj H p = quotientEdgeRelProj H q ↔ p.1.2 = q.1.2 := Quotient.eq

/-- The canonical projection `quotientEdgeRelProj H` is surjective. -/
theorem surjective_quotientEdgeRelProj (H : MultiHypergraph V E) :
    Function.Surjective (quotientEdgeRelProj H) :=
  Quotient.mk_surjective

/-- Weak simple-graph morphism property of `quotientEdgeRelProj H`: adjacent flags in
`associatedGraph H` map either to equal classes or to adjacent classes in `quotientGraphEdgeRel H`.
-/
theorem quotientEdgeRelProj_eq_or_adj (H : MultiHypergraph V E) {p q : H.flags}
    (h : (associatedGraph H).Adj p q) :
    quotientEdgeRelProj H p = quotientEdgeRelProj H q ∨
      (quotientGraphEdgeRel H).Adj (quotientEdgeRelProj H p) (quotientEdgeRelProj H q) := by
  rcases associatedGraph_adj.mp h with ⟨_, he⟩ | ⟨hx, hne⟩
  · exact .inl (quotientEdgeRelProj_eq_iff.mpr he)
  · refine .inr ?_
    rw [quotientEdgeRelProj_def, quotientGraphEdgeRel_adj_mk]
    exact ⟨hne, p.1.1, (MultiHypergraph.mem_flags_iff.mp p.2).2,
      hx ▸ (MultiHypergraph.mem_flags_iff.mp q.2).2⟩

/-- Graph isomorphism $\Gamma_H / \mathcal{R} \simeq L(H)$ between the edge-relation quotient graph
`quotientGraphEdgeRel H` and the line graph `lineGraph H`, assuming `H` has no empty hyperedges. -/
noncomputable def quotientGraphEdgeRelIsoLineGraph {H : MultiHypergraph V E}
    (hE : ∀ e ∈ H.edges, ¬ IsEmptyEdge H e) :
    quotientGraphEdgeRel H ≃g lineGraph H where
  toEquiv :=
    { toFun := Quotient.lift
        (fun p : H.flags ↦ ⟨p.1.2, (MultiHypergraph.mem_flags_iff.mp p.2).1⟩)
        (fun _ _ h ↦ Subtype.ext h)
      invFun := fun e ↦
        let hne : (H.inc e.1).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (isEmptyEdge_iff.not.mp (hE e.1 e.2))
        Quotient.mk (edgeRelSetoid H)
          ⟨(hne.choose, e.1), MultiHypergraph.mem_flags_iff.mpr ⟨e.2, hne.choose_spec⟩⟩
      left_inv := Quotient.ind fun _ ↦ Quotient.sound rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun p q ↦ by
    rw [quotientGraphEdgeRel_adj_mk, lineGraph_adj]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (Subtype.ext heq), h⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg Subtype.val heq), h⟩⟩

/-- When `H` has no empty hyperedges, `quotientGraphEdgeRel H` is isomorphic to `lineGraph H`. -/
theorem nonempty_quotientGraphEdgeRel_iso_lineGraph {H : MultiHypergraph V E}
    (hE : ∀ e ∈ H.edges, ¬ IsEmptyEdge H e) :
    Nonempty (quotientGraphEdgeRel H ≃g lineGraph H) :=
  ⟨quotientGraphEdgeRelIsoLineGraph hE⟩

/-- Sharpness characterization: `quotientGraphEdgeRel H` is isomorphic to `lineGraph H` if and only
if `H` has no empty hyperedges in `H.edges`. -/
theorem nonempty_quotientGraphEdgeRel_iso_lineGraph_iff {H : MultiHypergraph V E} :
    Nonempty (quotientGraphEdgeRel H ≃g lineGraph H) ↔ ∀ e ∈ H.edges, ¬ IsEmptyEdge H e := by
  refine ⟨fun ⟨φ⟩ e he hemp ↦ ?_, nonempty_quotientGraphEdgeRel_iso_lineGraph⟩
  classical
  let _ : Fintype (Quotient (edgeRelSetoid H)) := Fintype.ofEquiv H.edges φ.toEquiv.symm
  let f : Quotient (edgeRelSetoid H) → H.edges := Quotient.lift
    (fun p : H.flags ↦ ⟨p.1.2, (MultiHypergraph.mem_flags_iff.mp p.2).1⟩)
    (fun _ _ h ↦ Subtype.ext h)
  have hf_inj : Function.Injective f := fun u v huv ↦
    Quotient.inductionOn₂ u v (fun _ _ h ↦ Quotient.sound (congrArg Subtype.val h)) huv
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, Fintype.card_congr φ.toEquiv⟩ |>.2
  obtain ⟨u, hu⟩ := hf_surj ⟨e, he⟩
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective u
  have hp_e : p.1.2 = e := congrArg Subtype.val hu
  have hp_inc : p.1.1 ∈ H.inc e := hp_e ▸ (MultiHypergraph.mem_flags_iff.mp p.2).2
  exact Finset.notMem_empty p.1.1 (isEmptyEdge_iff.mp hemp ▸ hp_inc)

end EdgeRelQuotient

/-! ### 4. Vertex-Fiber Quotient $\Gamma_H / \mathcal{R}'$ and Isomorphism with the `2`-Section -/

section VertRelQuotient

variable {V E : Type*}

/-- Equivalence relation $\mathcal{R}'$ on `H.flags` identifying flags at the same vertex
(`p.1.1 = q.1.1`). -/
def vertRelSetoid (H : MultiHypergraph V E) : Setoid H.flags where
  r p q := p.1.1 = q.1.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional unfolding of `(vertRelSetoid H).r`. -/
lemma vertRelSetoid_def (H : MultiHypergraph V E) (p q : H.flags) :
    (vertRelSetoid H).r p q = (p.1.1 = q.1.1) := rfl

/-- Equivalence characterization for `vertRelSetoid H`. -/
@[simp, grind =] theorem vertRelSetoid_rel_iff {H : MultiHypergraph V E} {p q : H.flags} :
    vertRelSetoid H p q ↔ p.1.1 = q.1.1 :=
  Iff.rfl

/-- Well-definedness of common-hyperedge membership across `vertRelSetoid H`-equivalent flags. -/
lemma vertRel_common_edge_congr {H : MultiHypergraph V E} (a₁ b₁ a₂ b₂ : H.flags)
    (ha : @HasEquiv.Equiv H.flags (@instHasEquivOfSetoid H.flags (vertRelSetoid H)) a₁ a₂)
    (hb : @HasEquiv.Equiv H.flags (@instHasEquivOfSetoid H.flags (vertRelSetoid H)) b₁ b₂) :
    (∃ a ∈ H.edges, a₁.1.1 ∈ H.inc a ∧ b₁.1.1 ∈ H.inc a) =
      (∃ a ∈ H.edges, a₂.1.1 ∈ H.inc a ∧ b₂.1.1 ∈ H.inc a) := by
  change a₁.1.1 = a₂.1.1 at ha
  change b₁.1.1 = b₂.1.1 at hb
  rw [ha, hb]

/-- Quotient simple graph $\Gamma_H / \mathcal{R}'$ on `Quotient (vertRelSetoid H)`, in which two
distinct vertex classes are adjacent iff they belong to a common hyperedge of `H`. -/
def quotientGraphVertRel (H : MultiHypergraph V E) :
    SimpleGraph (Quotient (vertRelSetoid H)) where
  Adj u v := u ≠ v ∧ @Quotient.lift₂ H.flags H.flags Prop (vertRelSetoid H) (vertRelSetoid H)
    (fun p q : H.flags ↦ ∃ a ∈ H.edges, p.1.1 ∈ H.inc a ∧ q.1.1 ∈ H.inc a)
    vertRel_common_edge_congr u v
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    revert h
    refine Quotient.inductionOn₂ u v fun _ _ ⟨a, ha, hx₁, hx₂⟩ ↦ ⟨a, ha, hx₂, hx₁⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `(quotientGraphVertRel H).Adj`. -/
lemma quotientGraphVertRel_def (H : MultiHypergraph V E) (u v : Quotient (vertRelSetoid H)) :
    (quotientGraphVertRel H).Adj u v =
      (u ≠ v ∧ @Quotient.lift₂ H.flags H.flags Prop (vertRelSetoid H) (vertRelSetoid H)
        (fun p q : H.flags ↦ ∃ a ∈ H.edges, p.1.1 ∈ H.inc a ∧ q.1.1 ∈ H.inc a)
        vertRel_common_edge_congr u v) := rfl

/-- Adjacency of two quotient classes `Quotient.mk (vertRelSetoid H) p` and
`Quotient.mk (vertRelSetoid H) q` in `quotientGraphVertRel H`. -/
@[simp, grind =] theorem quotientGraphVertRel_adj_mk {H : MultiHypergraph V E} {p q : H.flags} :
    (quotientGraphVertRel H).Adj (Quotient.mk (vertRelSetoid H) p)
      (Quotient.mk (vertRelSetoid H) q) ↔
      p.1.1 ≠ q.1.1 ∧ ∃ a ∈ H.edges, p.1.1 ∈ H.inc a ∧ q.1.1 ∈ H.inc a := by
  rw [quotientGraphVertRel_def, ne_eq, Quotient.eq]
  rfl

/-- Canonical quotient map $\pi_{\mathcal{R}'} : VE \to VE / \mathcal{R}'$. -/
def quotientVertRelProj (H : MultiHypergraph V E) : H.flags → Quotient (vertRelSetoid H) :=
  Quotient.mk (vertRelSetoid H)

/-- Definitional unfolding of `quotientVertRelProj`. -/
lemma quotientVertRelProj_def (H : MultiHypergraph V E) :
    quotientVertRelProj H = Quotient.mk (vertRelSetoid H) := rfl

/-- Equality of projections under `quotientVertRelProj H` characterizes shared vertex. -/
@[simp, grind =] theorem quotientVertRelProj_eq_iff {H : MultiHypergraph V E} {p q : H.flags} :
    quotientVertRelProj H p = quotientVertRelProj H q ↔ p.1.1 = q.1.1 := Quotient.eq

/-- The canonical projection `quotientVertRelProj H` is surjective. -/
theorem surjective_quotientVertRelProj (H : MultiHypergraph V E) :
    Function.Surjective (quotientVertRelProj H) :=
  Quotient.mk_surjective

/-- Weak simple-graph morphism property of `quotientVertRelProj H`: adjacent flags in
`associatedGraph H` map either to equal classes or to adjacent classes in `quotientGraphVertRel H`.
-/
theorem quotientVertRelProj_eq_or_adj (H : MultiHypergraph V E) {p q : H.flags}
    (h : (associatedGraph H).Adj p q) :
    quotientVertRelProj H p = quotientVertRelProj H q ∨
      (quotientGraphVertRel H).Adj (quotientVertRelProj H p) (quotientVertRelProj H q) := by
  rcases associatedGraph_adj.mp h with ⟨hne, he⟩ | ⟨hx, _⟩
  · refine .inr ?_
    rw [quotientVertRelProj_def, quotientGraphVertRel_adj_mk]
    obtain ⟨hp_ed, hp_inc⟩ := MultiHypergraph.mem_flags_iff.mp p.2
    exact ⟨hne, p.1.2, hp_ed, hp_inc, he.symm ▸ (MultiHypergraph.mem_flags_iff.mp q.2).2⟩
  · exact .inl (quotientVertRelProj_eq_iff.mpr hx)

/-- Graph isomorphism $\Gamma_H / \mathcal{R}' \simeq [H]_2$ between the vertex-relation quotient
graph `quotientGraphVertRel H` and the `2`-section `twoSection H`, assuming `H` has no isolated
vertices. -/
noncomputable def quotientGraphVertRelIsoTwoSection {H : MultiHypergraph V E}
    (hV : ∀ x ∈ H.verts, ¬ IsIsolatedVert H x) :
    quotientGraphVertRel H ≃g twoSection H where
  toEquiv :=
    { toFun := Quotient.lift
        (fun p : H.flags ↦ ⟨p.1.1,
          (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2).1⟩)
        (fun _ _ h ↦ Subtype.ext h)
      invFun := fun x ↦
        let hne : (H.incEdges x.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr
          (isIsolatedVert_iff_incEdges_eq_empty.not.mp (hV x.1 x.2))
        let he := MultiHypergraph.mem_incEdges_iff.mp hne.choose_spec
        Quotient.mk (vertRelSetoid H)
          ⟨(x.1, hne.choose), MultiHypergraph.mem_flags_iff.mpr ⟨he.1, he.2⟩⟩
      left_inv := Quotient.ind fun _ ↦ Quotient.sound rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun p q ↦ by
    rw [quotientGraphVertRel_adj_mk, twoSection_adj]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (Subtype.ext heq), h⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg Subtype.val heq), h⟩⟩

/-- When `H` has no isolated vertices, `quotientGraphVertRel H` is isomorphic to `twoSection H`. -/
theorem nonempty_quotientGraphVertRel_iso_twoSection {H : MultiHypergraph V E}
    (hV : ∀ x ∈ H.verts, ¬ IsIsolatedVert H x) :
    Nonempty (quotientGraphVertRel H ≃g twoSection H) :=
  ⟨quotientGraphVertRelIsoTwoSection hV⟩

/-- Sharpness characterization: `quotientGraphVertRel H` is isomorphic to `twoSection H` if and
only if `H` has no isolated vertices in `H.verts`. -/
theorem nonempty_quotientGraphVertRel_iso_twoSection_iff {H : MultiHypergraph V E} :
    Nonempty (quotientGraphVertRel H ≃g twoSection H) ↔ ∀ x ∈ H.verts, ¬ IsIsolatedVert H x := by
  refine ⟨fun ⟨φ⟩ x hx hiso ↦ ?_, nonempty_quotientGraphVertRel_iso_twoSection⟩
  classical
  let _ : Fintype (Quotient (vertRelSetoid H)) := Fintype.ofEquiv H.verts φ.toEquiv.symm
  let g : Quotient (vertRelSetoid H) → H.verts := Quotient.lift
    (fun p : H.flags ↦ ⟨p.1.1,
      (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2).1⟩)
    (fun _ _ h ↦ Subtype.ext h)
  have hg_inj : Function.Injective g := fun u v huv ↦
    Quotient.inductionOn₂ u v (fun _ _ h ↦ Quotient.sound (congrArg Subtype.val h)) huv
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, Fintype.card_congr φ.toEquiv⟩ |>.2
  obtain ⟨u, hu⟩ := hg_surj ⟨x, hx⟩
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective u
  have hp_x : p.1.1 = x := congrArg Subtype.val hu
  obtain ⟨he_p, hx_p⟩ := MultiHypergraph.mem_flags_iff.mp p.2
  exact hiso p.1.2 he_p (MultiHypergraph.mem_flags_iff.mpr ⟨he_p, hp_x ▸ hx_p⟩)

/-- For a well-formed hypergraph `H`, `quotientGraphEdgeRel H` is isomorphic to `lineGraph H`. -/
noncomputable def IsWellFormed.quotientGraphEdgeRelIsoLineGraph {H : MultiHypergraph V E}
    (hH : IsWellFormed H) : quotientGraphEdgeRel H ≃g lineGraph H :=
  Papers.arxiv_2608_18747.quotientGraphEdgeRelIsoLineGraph hH.2

/-- For a well-formed hypergraph `H`, `quotientGraphVertRel H` is isomorphic to `twoSection H`. -/
noncomputable def IsWellFormed.quotientGraphVertRelIsoTwoSection {H : MultiHypergraph V E}
    (hH : IsWellFormed H) : quotientGraphVertRel H ≃g twoSection H :=
  Papers.arxiv_2608_18747.quotientGraphVertRelIsoTwoSection hH.1

/-- For any well-formed hypergraph `H`, $\Gamma_H / \mathcal{R} \simeq L(H)$ and
$\Gamma_H / \mathcal{R}' \simeq [H]_2$ simultaneously. -/
theorem IsWellFormed.nonempty_quotientGraph_isos {H : MultiHypergraph V E} (hH : IsWellFormed H) :
    Nonempty (quotientGraphEdgeRel H ≃g lineGraph H) ∧
      Nonempty (quotientGraphVertRel H ≃g twoSection H) :=
  ⟨⟨hH.quotientGraphEdgeRelIsoLineGraph⟩, ⟨hH.quotientGraphVertRelIsoTwoSection⟩⟩

/-- Both quotient isomorphisms $\Gamma_H / \mathcal{R} \simeq L(H)$ and
$\Gamma_H / \mathcal{R}' \simeq [H]_2$ hold simultaneously if and only if `IsWellFormed H`. -/
theorem nonempty_quotientGraph_isos_iff_isWellFormed {H : MultiHypergraph V E} :
    (Nonempty (quotientGraphEdgeRel H ≃g lineGraph H) ∧
      Nonempty (quotientGraphVertRel H ≃g twoSection H)) ↔ IsWellFormed H := by
  rw [nonempty_quotientGraphEdgeRel_iso_lineGraph_iff,
    nonempty_quotientGraphVertRel_iso_twoSection_iff, isWellFormed_def, and_comm]

end VertRelQuotient

/-! ### 5. Adjacency Decomposition $B_H = B'_H + B''_H$ and Regular/Uniform Spectra -/

section MatrixDecomposition

variable {V E : Type*}

/-- Real adjacency matrix $B_H = A(\Gamma_H) \in M_{VE}(\mathbb{R})$ of `associatedGraph H`. -/
noncomputable def associatedGraphAdjMatrix (H : MultiHypergraph V E) :
    Matrix H.flags H.flags ℝ :=
  let _ : DecidableRel (associatedGraph H).Adj := Classical.decRel _
  (associatedGraph H).adjMatrix ℝ

/-- Definitional unfolding of `associatedGraphAdjMatrix`. -/
lemma associatedGraphAdjMatrix_def (H : MultiHypergraph V E) :
    associatedGraphAdjMatrix H =
      (let _ : DecidableRel (associatedGraph H).Adj := Classical.decRel _
       (associatedGraph H).adjMatrix ℝ) := rfl

/-- Under decidable adjacency on `associatedGraph H`, `associatedGraphAdjMatrix H` agrees with
`(associatedGraph H).adjMatrix ℝ`. -/
theorem associatedGraphAdjMatrix_eq_adjMatrix (H : MultiHypergraph V E)
    [DecidableRel (associatedGraph H).Adj] :
    associatedGraphAdjMatrix H = (associatedGraph H).adjMatrix ℝ := by
  unfold associatedGraphAdjMatrix
  rw [Subsingleton.elim (Classical.decRel (associatedGraph H).Adj) inferInstance]

/-- Symmetry of `associatedGraphAdjMatrix H`. -/
theorem isSymm_associatedGraphAdjMatrix (H : MultiHypergraph V E) :
    (associatedGraphAdjMatrix H).IsSymm := by
  let _ : DecidableRel (associatedGraph H).Adj := Classical.decRel _
  rw [associatedGraphAdjMatrix_eq_adjMatrix]
  exact (associatedGraph H).isSymm_adjMatrix

/-- Real-part matrix $B'_H = (\mathrm{Re}(a_{xe, x'e'})) \in M_{VE}(\mathbb{R})$ of `adjMatrix H`.
-/
noncomputable def realPartAdjMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    Matrix H.flags H.flags ℝ :=
  Matrix.of fun p q ↦ (adjMatrix H p q).re

/-- Definitional unfolding of `realPartAdjMatrix`. -/
lemma realPartAdjMatrix_def (H : MultiHypergraph V E) [LinearOrder E] :
    realPartAdjMatrix H = Matrix.of fun p q ↦ (adjMatrix H p q).re := rfl

/-- Entrywise evaluation of `realPartAdjMatrix H`. -/
@[simp, grind =] theorem realPartAdjMatrix_apply (H : MultiHypergraph V E) [LinearOrder E]
    (p q : H.flags) :
    realPartAdjMatrix H p q = (adjMatrix H p q).re := rfl

/-- Absolute-imaginary-part matrix $B''_H = (|\mathrm{Im}(a_{xe, x'e'})|) \in M_{VE}(\mathbb{R})$
of `adjMatrix H`. -/
noncomputable def absImagPartAdjMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    Matrix H.flags H.flags ℝ :=
  Matrix.of fun p q ↦ |(adjMatrix H p q).im|

/-- Definitional unfolding of `absImagPartAdjMatrix`. -/
lemma absImagPartAdjMatrix_def (H : MultiHypergraph V E) [LinearOrder E] :
    absImagPartAdjMatrix H = Matrix.of fun p q ↦ |(adjMatrix H p q).im| := rfl

/-- Entrywise evaluation of `absImagPartAdjMatrix H`. -/
@[simp, grind =] theorem absImagPartAdjMatrix_apply (H : MultiHypergraph V E) [LinearOrder E]
    (p q : H.flags) :
    absImagPartAdjMatrix H p q = |(adjMatrix H p q).im| := rfl

/-- Every entry of `associatedGraphAdjMatrix H` equals the complex modulus `‖adjMatrix H p q‖`
($b_{xe, x'e'} = |a_{xe, x'e'}|$). -/
theorem associatedGraphAdjMatrix_apply_eq_norm_adjMatrix (H : MultiHypergraph V E) [LinearOrder E]
    (p q : H.flags) :
    associatedGraphAdjMatrix H p q = ‖adjMatrix H p q‖ := by
  let _ : DecidableRel (associatedGraph H).Adj := Classical.decRel _
  rw [associatedGraphAdjMatrix_eq_adjMatrix, SimpleGraph.adjMatrix_apply]
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
    · rw [adjMatrix_apply_lt_edge hx hlt]
      simp [associatedGraph_adj, hx, ne_of_lt hlt]
    · rw [adjMatrix_apply_eq_vert_eq_edge hx heq]
      simp [associatedGraph_adj, hx, heq]
    · rw [adjMatrix_apply_gt_edge hx hgt]
      simp [associatedGraph_adj, hx, ne_of_gt hgt]
  · by_cases he : p.1.2 = q.1.2
    · rw [adjMatrix_apply_same_edge hx he]
      simp [associatedGraph_adj, hx, he]
    · rw [adjMatrix_apply_diff_vert_diff_edge hx he]
      simp [associatedGraph_adj, hx, he]

/-- Matrix decomposition $B_H = B'_H + B''_H$: `associatedGraphAdjMatrix H` splits as the sum of
`realPartAdjMatrix H` and `absImagPartAdjMatrix H`. -/
theorem associatedGraphAdjMatrix_eq_add (H : MultiHypergraph V E) [LinearOrder E] :
    associatedGraphAdjMatrix H = realPartAdjMatrix H + absImagPartAdjMatrix H := by
  ext p q
  rw [associatedGraphAdjMatrix_apply_eq_norm_adjMatrix, Matrix.add_apply, realPartAdjMatrix_apply,
    absImagPartAdjMatrix_apply]
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
    · rw [adjMatrix_apply_lt_edge hx hlt]; simp
    · rw [adjMatrix_apply_eq_vert_eq_edge hx heq]; simp
    · rw [adjMatrix_apply_gt_edge hx hgt]; simp
  · by_cases he : p.1.2 = q.1.2
    · rw [adjMatrix_apply_same_edge hx he]; simp
    · rw [adjMatrix_apply_diff_vert_diff_edge hx he]; simp

/-- Vertex degree from row sums of $B''_H$: for every flag `p = (x, e)`,
$d_H(x) = \sum_{x'e'} |\mathrm{Im}(a_{xe, x'e'})| + 1$. -/
theorem degree_eq_sum_absImagPartAdjMatrix_add_one (H : MultiHypergraph V E) [LinearOrder E]
    (p : H.flags) :
    (H.degree p.1.1 : ℝ) = (∑ q : H.flags, absImagPartAdjMatrix H p q) + 1 := by
  classical
  have hterm : ∀ q : H.flags, absImagPartAdjMatrix H p q =
      if adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I then 1 else 0 := fun q ↦ by
    rw [absImagPartAdjMatrix_apply]
    by_cases hx : p.1.1 = q.1.1
    · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
      · rw [adjMatrix_apply_lt_edge hx hlt]; simp
      · rw [adjMatrix_apply_eq_vert_eq_edge hx heq]
        simp [Complex.I_ne_zero.symm, (neg_ne_zero.mpr Complex.I_ne_zero).symm]
      · rw [adjMatrix_apply_gt_edge hx hgt]; simp
    · by_cases he : p.1.2 = q.1.2
      · rw [adjMatrix_apply_same_edge hx he]
        have hI1 : (1 : ℂ) ≠ Complex.I := fun h ↦ by have := congrArg Complex.re h; norm_num at this
        have hI2 : (1 : ℂ) ≠ -Complex.I := fun h ↦ by
          have := congrArg Complex.re h; norm_num at this
        simp [hI1, hI2]
      · rw [adjMatrix_apply_diff_vert_diff_edge hx he]
        simp [Complex.I_ne_zero.symm, (neg_ne_zero.mpr Complex.I_ne_zero).symm]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard : (#(Finset.univ.filter fun q : H.flags ↦
        adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I) : ℝ) =
      ((H.degree p.1.1 - 1 : ℕ) : ℝ) := by
    rw [← ncard_row_eq_I_or_neg_I H p]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext q; simp
  rw [hcard, Nat.cast_sub (two_le_degree_add_card_inc_flag H p).1, Nat.cast_one, sub_add_cancel]

/-- Hyperedge cardinality from row sums of $B'_H$: for every flag `p = (x, e)`,
$|\varepsilon(e)| = \sum_{x'e'} \mathrm{Re}(a_{xe, x'e'}) + 1$. -/
theorem card_inc_eq_sum_realPartAdjMatrix_add_one (H : MultiHypergraph V E) [LinearOrder E]
    (p : H.flags) :
    (#(H.inc p.1.2) : ℝ) = (∑ q : H.flags, realPartAdjMatrix H p q) + 1 := by
  classical
  have hterm : ∀ q : H.flags, realPartAdjMatrix H p q =
      if adjMatrix H p q = 1 then 1 else 0 := fun q ↦ by
    rw [realPartAdjMatrix_apply]
    by_cases hx : p.1.1 = q.1.1
    · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
      · rw [adjMatrix_apply_lt_edge hx hlt]
        have hI : (Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; norm_num at this
        simp [hI]
      · rw [adjMatrix_apply_eq_vert_eq_edge hx heq]; simp
      · rw [adjMatrix_apply_gt_edge hx hgt]
        have hI : (-Complex.I : ℂ) ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; norm_num at this
        simp [hI]
    · by_cases he : p.1.2 = q.1.2
      · rw [adjMatrix_apply_same_edge hx he]; simp
      · rw [adjMatrix_apply_diff_vert_diff_edge hx he]; simp
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard : (#(Finset.univ.filter fun q : H.flags ↦ adjMatrix H p q = 1) : ℝ) =
      ((#(H.inc p.1.2) - 1 : ℕ) : ℝ) := by
    rw [← ncard_row_eq_one H p]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext q; simp
  rw [hcard, Nat.cast_sub (two_le_degree_add_card_inc_flag H p).2.1, Nat.cast_one, sub_add_cancel]

/-- If `H` is $k$-regular, the all-ones vector is an eigenvector of `absImagPartAdjMatrix H`
($B''_H(\mathbf{1}) = (k - 1)\mathbf{1}$). -/
theorem mulVec_one_absImagPartAdjMatrix_of_isRegular {H : MultiHypergraph V E} [LinearOrder E]
    {k : ℕ} (hreg : H.IsRegular k) :
    (absImagPartAdjMatrix H) *ᵥ (fun _ ↦ (1 : ℝ)) = ((k : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  have hdeg : H.degree p.1.1 = k :=
    hreg p.1.1 (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2).1
  have hrow := degree_eq_sum_absImagPartAdjMatrix_add_one H p
  rw [hdeg] at hrow
  linarith

/-- If `H` is $k$-regular and `H.flags` is nonempty, then $k - 1$ belongs to the real spectrum of
`(absImagPartAdjMatrix H).mulVecLin`. -/
theorem mem_spectrum_absImagPartAdjMatrix_of_isRegular {H : MultiHypergraph V E} [LinearOrder E]
    {k : ℕ} (hreg : H.IsRegular k) (hne : H.flags.Nonempty) :
    ((k : ℝ) - 1) ∈ spectrum ℝ (absImagPartAdjMatrix H).mulVecLin := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  let v : H.flags → ℝ := fun _ ↦ 1
  have hv0 : (algebraMap ℝ (Module.End ℝ (H.flags → ℝ)) ((k : ℝ) - 1) -
      (absImagPartAdjMatrix H).mulVecLin) v = 0 := by
    ext p
    have hmul := congrFun (mulVec_one_absImagPartAdjMatrix_of_isRegular hreg) p
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Matrix.mulVecLin_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one, v] at hmul ⊢
    linarith
  have hv_eq : v = 0 := by
    calc v = (u.inv * u.val) v := by rw [u.inv_val]; rfl
      _ = u.inv (u.val v) := rfl
      _ = 0 := by rw [hu_eq, hv0, map_zero]
  obtain ⟨p₀, hp₀⟩ := hne
  exact one_ne_zero (congrFun hv_eq ⟨p₀, hp₀⟩)

/-- Matrix-algebra version of `mem_spectrum_absImagPartAdjMatrix_of_isRegular` under
`[DecidableEq H.flags]`. -/
theorem mem_spectrum_matrix_absImagPartAdjMatrix_of_isRegular {H : MultiHypergraph V E}
    [LinearOrder E] [DecidableEq H.flags] {k : ℕ} (hreg : H.IsRegular k)
    (hne : H.flags.Nonempty) :
    ((k : ℝ) - 1) ∈ spectrum ℝ (absImagPartAdjMatrix H) := by
  have hspec := AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (Pi.basisFun ℝ H.flags))
    (absImagPartAdjMatrix H)
  rw [← hspec]
  exact mem_spectrum_absImagPartAdjMatrix_of_isRegular hreg hne

/-- If `H` is $k$-uniform, the all-ones vector is an eigenvector of `realPartAdjMatrix H`
($B'_H(\mathbf{1}) = (k - 1)\mathbf{1}$). -/
theorem mulVec_one_realPartAdjMatrix_of_isUniform {H : MultiHypergraph V E} [LinearOrder E]
    {k : ℕ} (hunif : H.IsUniform k) :
    (realPartAdjMatrix H) *ᵥ (fun _ ↦ (1 : ℝ)) = ((k : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  have hinc : #(H.inc p.1.2) = k := hunif p.1.2 (MultiHypergraph.mem_flags_iff.mp p.2).1
  have hrow := card_inc_eq_sum_realPartAdjMatrix_add_one H p
  rw [hinc] at hrow
  linarith

/-- If `H` is $k$-uniform and `H.flags` is nonempty, then $k - 1$ belongs to the real spectrum of
`(realPartAdjMatrix H).mulVecLin`. -/
theorem mem_spectrum_realPartAdjMatrix_of_isUniform {H : MultiHypergraph V E} [LinearOrder E]
    {k : ℕ} (hunif : H.IsUniform k) (hne : H.flags.Nonempty) :
    ((k : ℝ) - 1) ∈ spectrum ℝ (realPartAdjMatrix H).mulVecLin := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  let v : H.flags → ℝ := fun _ ↦ 1
  have hv0 : (algebraMap ℝ (Module.End ℝ (H.flags → ℝ)) ((k : ℝ) - 1) -
      (realPartAdjMatrix H).mulVecLin) v = 0 := by
    ext p
    have hmul := congrFun (mulVec_one_realPartAdjMatrix_of_isUniform hunif) p
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Matrix.mulVecLin_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one, v] at hmul ⊢
    linarith
  have hv_eq : v = 0 := by
    calc v = (u.inv * u.val) v := by rw [u.inv_val]; rfl
      _ = u.inv (u.val v) := rfl
      _ = 0 := by rw [hu_eq, hv0, map_zero]
  obtain ⟨p₀, hp₀⟩ := hne
  exact one_ne_zero (congrFun hv_eq ⟨p₀, hp₀⟩)

/-- Matrix-algebra version of `mem_spectrum_realPartAdjMatrix_of_isUniform` under
`[DecidableEq H.flags]`. -/
theorem mem_spectrum_matrix_realPartAdjMatrix_of_isUniform {H : MultiHypergraph V E}
    [LinearOrder E] [DecidableEq H.flags] {k : ℕ} (hunif : H.IsUniform k)
    (hne : H.flags.Nonempty) :
    ((k : ℝ) - 1) ∈ spectrum ℝ (realPartAdjMatrix H) := by
  have hspec := AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (Pi.basisFun ℝ H.flags))
    (realPartAdjMatrix H)
  rw [← hspec]
  exact mem_spectrum_realPartAdjMatrix_of_isUniform hunif hne

end MatrixDecomposition

/-! ### 6. Hypergraph Laplacian $\mathcal{L}_H$, Diagonal Dominance, and $L(\Gamma_H)$ -/

section Laplacian

variable {V E : Type*}

/-- Diagonal flag-degree matrix $D = (d_{xe, xe}) \in M_{VE}(\mathbb{C})$ with diagonal entry
$d_{xe, xe} = d_H(x) + |\varepsilon(e)| - 2$. -/
noncomputable def flagDegreeDiag (H : MultiHypergraph V E) : Matrix H.flags H.flags ℂ :=
  let _ := Classical.decEq H.flags
  Matrix.diagonal fun p : H.flags ↦ ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℂ)
/-- Definitional unfolding of `flagDegreeDiag`. -/
lemma flagDegreeDiag_def (H : MultiHypergraph V E) :
    flagDegreeDiag H = (let _ := Classical.decEq H.flags
      Matrix.diagonal fun p : H.flags ↦ ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℂ)) := rfl
/-- Under `[DecidableEq H.flags]`, `flagDegreeDiag H` is `Matrix.diagonal`. -/
theorem flagDegreeDiag_eq_diagonal (H : MultiHypergraph V E) [DecidableEq H.flags] :
    flagDegreeDiag H =
      Matrix.diagonal fun p : H.flags ↦ ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℂ) := by
  unfold flagDegreeDiag
  rw [Subsingleton.elim (Classical.decEq H.flags) inferInstance]
/-- Diagonal entries of `flagDegreeDiag H`. -/
@[simp, grind =] theorem flagDegreeDiag_apply_self (H : MultiHypergraph V E) (p : H.flags) :
    flagDegreeDiag H p p = ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℂ) := by
  let _ := Classical.decEq H.flags
  rw [flagDegreeDiag_eq_diagonal, Matrix.diagonal_apply_eq]
/-- Off-diagonal entries of `flagDegreeDiag H` vanish. -/
@[simp] theorem flagDegreeDiag_apply_of_ne (H : MultiHypergraph V E) {p q : H.flags}
    (h : p ≠ q) : flagDegreeDiag H p q = 0 := by
  let _ := Classical.decEq H.flags
  rw [flagDegreeDiag_eq_diagonal, Matrix.diagonal_apply_ne _ h]
/-- Cast-expanded diagonal entry of `flagDegreeDiag H`:
$d_{xe, xe} = d_H(x) + |\varepsilon(e)| - 2$ in $\mathbb{C}$. -/
theorem flagDegreeDiag_apply_self_eq_sub (H : MultiHypergraph V E) (p : H.flags) :
    flagDegreeDiag H p p = (H.degree p.1.1 : ℂ) + (#(H.inc p.1.2) : ℂ) - 2 := by
  rw [flagDegreeDiag_apply_self, Nat.cast_sub (two_le_degree_add_card_inc_flag H p).2.2,
    Nat.cast_add, Nat.cast_ofNat]
/-- Real row-modulus sum of `adjMatrix H` at flag `p`:
$\sum_{x'e'} \|a_{xe, x'e'}\| = d_H(x) + |\varepsilon(e)| - 2$. -/
theorem sum_norm_adjMatrix_eq_degree_add_card_sub_two (H : MultiHypergraph V E) [LinearOrder E]
    (p : H.flags) :
    ∑ q : H.flags, ‖adjMatrix H p q‖ = ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℝ) := by
  simp_rw [← associatedGraphAdjMatrix_apply_eq_norm_adjMatrix, associatedGraphAdjMatrix_eq_add,
    Matrix.add_apply]
  rw [Finset.sum_add_distrib]
  have hdeg := degree_eq_sum_absImagPartAdjMatrix_add_one H p
  have hinc := card_inc_eq_sum_realPartAdjMatrix_add_one H p
  rw [Nat.cast_sub (two_le_degree_add_card_inc_flag H p).2.2, Nat.cast_add, Nat.cast_ofNat]
  linarith
/-- Each diagonal entry of `flagDegreeDiag H` equals the complexified row-modulus sum
$\sum_{x'e'} \|a_{xe, x'e'}\|$. -/
theorem flagDegreeDiag_apply_self_eq_sum_norm (H : MultiHypergraph V E) [LinearOrder E]
    (p : H.flags) :
    flagDegreeDiag H p p = ∑ q : H.flags, (‖adjMatrix H p q‖ : ℂ) := by
  rw [← Complex.ofReal_sum, sum_norm_adjMatrix_eq_degree_add_card_sub_two,
    flagDegreeDiag_apply_self, Complex.ofReal_natCast]
/-- `flagDegreeDiag H` is Hermitian. -/
theorem isHermitian_flagDegreeDiag (H : MultiHypergraph V E) :
    (flagDegreeDiag H).IsHermitian := by
  let _ := Classical.decEq H.flags
  rw [flagDegreeDiag_eq_diagonal]
  exact Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]
/-- Flag-degree endomorphism $\mathcal{D}$ on `EuclideanSpace ℂ H.flags`. -/
noncomputable def flagDegreeEndo (H : MultiHypergraph V E) :
    Module.End ℂ (EuclideanSpace ℂ H.flags) :=
  let _ := Classical.decEq H.flags
  (flagDegreeDiag H).toEuclideanLin
/-- Definitional unfolding of `flagDegreeEndo`. -/
lemma flagDegreeEndo_def (H : MultiHypergraph V E) :
    flagDegreeEndo H =
      (let _ := Classical.decEq H.flags; (flagDegreeDiag H).toEuclideanLin) := rfl
/-- Coordinate evaluation of `flagDegreeEndo H` on `ξ : EuclideanSpace ℂ H.flags`. -/
@[simp] theorem flagDegreeEndo_apply (H : MultiHypergraph V E)
    (ξ : EuclideanSpace ℂ H.flags) (p : H.flags) :
    flagDegreeEndo H ξ p = ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℂ) * ξ p := by
  let _ := Classical.decEq H.flags
  change ((flagDegreeDiag H) *ᵥ ξ.ofLp) p = _
  rw [flagDegreeDiag_eq_diagonal, Matrix.mulVec_diagonal]
/-- Hypergraph Laplacian matrix $L_H = D - A_H \in M_{VE}(\mathbb{C})$ in the flag basis. -/
noncomputable def laplacianMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    Matrix H.flags H.flags ℂ :=
  flagDegreeDiag H - adjMatrix H
/-- Definitional unfolding of `laplacianMatrix`. -/
lemma laplacianMatrix_def (H : MultiHypergraph V E) [LinearOrder E] :
    laplacianMatrix H = flagDegreeDiag H - adjMatrix H := rfl
/-- Entrywise expansion of `laplacianMatrix H`. -/
theorem laplacianMatrix_apply (H : MultiHypergraph V E) [LinearOrder E] (p q : H.flags) :
    laplacianMatrix H p q = flagDegreeDiag H p q - adjMatrix H p q := rfl
/-- Diagonal entry of `laplacianMatrix H`: $l_{xe, xe} = d_H(x) + |\varepsilon(e)| - 2$. -/
@[simp, grind =] theorem laplacianMatrix_apply_self (H : MultiHypergraph V E) [LinearOrder E]
    (p : H.flags) :
    laplacianMatrix H p p = ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℂ) := by
  rw [laplacianMatrix_apply, flagDegreeDiag_apply_self, adjMatrix_apply_self, sub_zero]
/-- Off-diagonal entry of `laplacianMatrix H`: $l_{p, q} = -a_{p, q}$ for $p \neq q$. -/
theorem laplacianMatrix_apply_of_ne (H : MultiHypergraph V E) [LinearOrder E] {p q : H.flags}
    (h : p ≠ q) : laplacianMatrix H p q = -adjMatrix H p q := by
  rw [laplacianMatrix_apply, flagDegreeDiag_apply_of_ne H h, zero_sub]
/-- Hypergraph Laplacian endomorphism $\mathcal{L}_H = \mathcal{D} - \mathfrak{A}_H$ on
`EuclideanSpace ℂ H.flags`. -/
noncomputable def laplacianEndo (H : MultiHypergraph V E) [LinearOrder E] :
    Module.End ℂ (EuclideanSpace ℂ H.flags) :=
  flagDegreeEndo H - adjEndo H
/-- Definitional unfolding of `laplacianEndo`. -/
lemma laplacianEndo_def (H : MultiHypergraph V E) [LinearOrder E] :
    laplacianEndo H = flagDegreeEndo H - adjEndo H := rfl
/-- Under `[DecidableEq H.flags]`, `laplacianEndo H` equals `(laplacianMatrix H).toEuclideanLin`. -/
theorem laplacianEndo_eq_toEuclideanLin (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableEq H.flags] :
    laplacianEndo H = (laplacianMatrix H).toEuclideanLin := by
  rw [laplacianEndo_def, flagDegreeEndo_def, adjEndo_def,
    Subsingleton.elim (Classical.decEq H.flags) inferInstance, laplacianMatrix_def, map_sub]
/-- `laplacianMatrix H` is Hermitian. -/
theorem isHermitian_laplacianMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    (laplacianMatrix H).IsHermitian :=
  (isHermitian_flagDegreeDiag H).sub (isHermitian_adjMatrix H)
/-- `laplacianEndo H` is symmetric on `EuclideanSpace ℂ H.flags`. -/
theorem isSymmetric_laplacianEndo (H : MultiHypergraph V E) [LinearOrder E] :
    (laplacianEndo H).IsSymmetric := by
  let _ := Classical.decEq H.flags
  rw [laplacianEndo_eq_toEuclideanLin]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_laplacianMatrix H)
/-- Decreasingly sorted real eigenvalues $\nu_1 \ge \nu_2 \ge \dots \ge \nu_{|VE|}$ of
`laplacianMatrix H`, indexed by `Fin #H.flags`. -/
noncomputable def laplacianEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    Fin #H.flags → ℝ :=
  let _ := Classical.decEq H.flags
  (isHermitian_laplacianMatrix H).eigenvalues₀ ∘ finCongr (Fintype.card_coe H.flags).symm
/-- Definitional unfolding of `laplacianEigenvalues₀`. -/
lemma laplacianEigenvalues₀_def (H : MultiHypergraph V E) [LinearOrder E] :
    laplacianEigenvalues₀ H = (let _ := Classical.decEq H.flags
      (isHermitian_laplacianMatrix H).eigenvalues₀ ∘
        finCongr (Fintype.card_coe H.flags).symm) := rfl
/-- `laplacianEigenvalues₀ H` is antitone (decreasingly sorted). -/
theorem laplacianEigenvalues₀_antitone (H : MultiHypergraph V E) [LinearOrder E] :
    Antitone (laplacianEigenvalues₀ H) := by
  let _ := Classical.decEq H.flags
  intro i j hij
  exact (isHermitian_laplacianMatrix H).eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
/-- **Hermitian diagonal dominance positive semidefiniteness.** Every Hermitian matrix
`A : Matrix n n ℂ` satisfying $\sum_{j \neq i} \|A_{i,j}\| \le \mathrm{Re}(A_{i,i})$ for all `i`
is positive semidefinite. -/
theorem posSemidef_of_isHermitian_of_offDiag_sum_le_re {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hdom : ∀ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ (A i i).re) :
    A.PosSemidef := by
  refine hA.posSemidef_of_isRowDiagDominant (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hdom i)
  · exact (hdom i).trans ((le_abs_self _).trans (Complex.abs_re_le_norm (A i i)))
/-- Concrete symmetric $4 \times 4$ matrix with rows `(1, 1, -1, 0)`, `(1, 1, 0, -1)`,
`(-1, 0, 1, 1)`, and `(0, -1, 1, 1)`, showing that bounding the modulus of the un-moduled row sum
`‖∑ j, A i j‖ ≤ (A i i).re` (or `‖∑ j ≠ i, A i j‖ ≤ (A i i).re`) does not imply positive
semidefiniteness. -/
def remarkSevenCounterexample : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, -1, 0; 1, 1, 0, -1; -1, 0, 1, 1; 0, -1, 1, 1]
/-- Definitional unfolding of `remarkSevenCounterexample`. -/
lemma remarkSevenCounterexample_def :
    remarkSevenCounterexample =
      !![(1 : ℂ), 1, -1, 0; 1, 1, 0, -1; -1, 0, 1, 1; 0, -1, 1, 1] := rfl
/-- `remarkSevenCounterexample` is Hermitian, has diagonal entries equal to `1 ≥ 0`, and satisfies
both `‖∑ j, A i j‖ ≤ (A i i).re` and `‖∑ j ∈ Finset.univ.erase i, A i j‖ ≤ (A i i).re` for every
row `i`, yet is not positive semidefinite (`star v ⬝ᵥ A *ᵥ v = -4 < 0` at `v = ![1, -1, 1, -1]`). -/
theorem not_posSemidef_of_abs_row_sum_le_diag :
    remarkSevenCounterexample.IsHermitian ∧
      (∀ i : Fin 4, 0 ≤ (remarkSevenCounterexample i i).re) ∧
      (∀ i : Fin 4,
        ‖∑ j : Fin 4, remarkSevenCounterexample i j‖ ≤ (remarkSevenCounterexample i i).re) ∧
      (∀ i : Fin 4,
        ‖∑ j ∈ Finset.univ.erase i, remarkSevenCounterexample i j‖ ≤
          (remarkSevenCounterexample i i).re) ∧
      ¬ remarkSevenCounterexample.PosSemidef := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [remarkSevenCounterexample]
  · intro i; fin_cases i <;> simp [remarkSevenCounterexample]
  · intro i; fin_cases i <;> simp [Fin.sum_univ_four, remarkSevenCounterexample]
  · intro i
    have hsum : ∑ j ∈ Finset.univ.erase i, remarkSevenCounterexample i j =
        (∑ j : Fin 4, remarkSevenCounterexample i j) - remarkSevenCounterexample i i :=
      Finset.sum_erase_eq_sub (Finset.mem_univ i)
    rw [hsum]; fin_cases i <;> simp [Fin.sum_univ_four, remarkSevenCounterexample]
  · intro hpsd
    let v : Fin 4 → ℂ := ![1, -1, 1, -1]
    have hnonneg := hpsd.re_dotProduct_nonneg v
    have hval : star v ⬝ᵥ (remarkSevenCounterexample *ᵥ v) = (-4 : ℂ) := by
      simp [v, remarkSevenCounterexample, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    rw [hval] at hnonneg; norm_num at hnonneg
/-- **Positive semidefiniteness of the hypergraph Laplacian matrix $L_H$.** -/
theorem posSemidef_laplacianMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    (laplacianMatrix H).PosSemidef := by
  let _ := Classical.decEq H.flags
  refine posSemidef_of_isHermitian_of_offDiag_sum_le_re (isHermitian_laplacianMatrix H) fun p ↦ ?_
  have hoff : ∀ q ∈ Finset.univ.erase p, ‖laplacianMatrix H p q‖ = ‖adjMatrix H p q‖ :=
    fun q hq ↦ by rw [laplacianMatrix_apply_of_ne H (Finset.ne_of_mem_erase hq).symm, norm_neg]
  rw [Finset.sum_congr rfl hoff]
  have hfull : ∑ q ∈ Finset.univ.erase p, ‖adjMatrix H p q‖ =
      ∑ q : H.flags, ‖adjMatrix H p q‖ := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ p), adjMatrix_apply_self, norm_zero, sub_zero]
  rw [hfull, sum_norm_adjMatrix_eq_degree_add_card_sub_two, laplacianMatrix_apply_self,
    Complex.natCast_re]
/-- **Positive semidefiniteness of the hypergraph Laplacian endomorphism $\mathcal{L}_H$.** Every
vector `ξ : EuclideanSpace ℂ H.flags` satisfies `0 ≤ RCLike.re ⟪laplacianEndo H ξ, ξ⟫_ℂ`. -/
theorem re_inner_laplacianEndo_nonneg (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    0 ≤ RCLike.re ⟪laplacianEndo H ξ, ξ⟫_ℂ := by
  let _ := Classical.decEq H.flags
  rw [isSymmetric_laplacianEndo H ξ ξ, laplacianEndo_eq_toEuclideanLin]
  have hinner : ⟪ξ, (laplacianMatrix H).toEuclideanLin ξ⟫_ℂ =
      star ξ.ofLp ⬝ᵥ ((laplacianMatrix H) *ᵥ ξ.ofLp) := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, dotProduct, mul_comm]
  rw [hinner]
  exact (posSemidef_laplacianMatrix H).re_dotProduct_nonneg ξ.ofLp
/-- Every sorted eigenvalue `laplacianEigenvalues₀ H i` of `laplacianMatrix H` is nonnegative. -/
theorem laplacianEigenvalues₀_nonneg (H : MultiHypergraph V E) [LinearOrder E]
    (i : Fin #H.flags) :
    0 ≤ laplacianEigenvalues₀ H i := by
  let _ := Classical.decEq H.flags
  let j : Fin (Fintype.card H.flags) := finCongr (Fintype.card_coe H.flags).symm i
  let e : Fin (Fintype.card H.flags) ≃ H.flags :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card H.flags))
  have heig : (isHermitian_laplacianMatrix H).eigenvalues (e j) = laplacianEigenvalues₀ H i := by
    change (isHermitian_laplacianMatrix H).eigenvalues₀ (e.symm (e j)) =
      (isHermitian_laplacianMatrix H).eigenvalues₀ j
    rw [e.symm_apply_apply]
  rw [← heig]
  exact (posSemidef_laplacianMatrix H).eigenvalues_nonneg (e j)
/-- Trace of `laplacianMatrix H` in `ℂ`. -/
theorem trace_laplacianMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    (laplacianMatrix H).trace =
      ∑ p ∈ H.flags, ((H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, laplacianMatrix_apply_self]
  exact Finset.sum_coe_sort H.flags fun p ↦ ((H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℂ)
/-- **Sum of Laplacian eigenvalues ($\mathbb{N}$-cast form).**
$\sum_{i} \nu_i = \sum_{xe \in VE} (d_H(x) + |\varepsilon(e)| - 2)$. -/
theorem sum_laplacianEigenvalues₀_eq_natCast (H : MultiHypergraph V E) [LinearOrder E] :
    ∑ i : Fin #H.flags, laplacianEigenvalues₀ H i =
      ∑ p ∈ H.flags, ((H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ) := by
  let _ := Classical.decEq H.flags
  have hL := isHermitian_laplacianMatrix H
  let e : H.flags ≃ Fin (Fintype.card H.flags) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card H.flags))).symm
  have hsum_eigs : ∑ i : Fin #H.flags, laplacianEigenvalues₀ H i =
      ∑ p : H.flags, hL.eigenvalues p := by
    have h1 : ∑ i : Fin #H.flags, laplacianEigenvalues₀ H i =
        ∑ j : Fin (Fintype.card H.flags), hL.eigenvalues₀ j :=
      Equiv.sum_comp (finCongr (Fintype.card_coe H.flags).symm) hL.eigenvalues₀
    have h2 : ∑ p : H.flags, hL.eigenvalues p =
        ∑ j : Fin (Fintype.card H.flags), hL.eigenvalues₀ j :=
      Equiv.sum_comp e hL.eigenvalues₀
    exact h1.trans h2.symm
  have htr : ((laplacianMatrix H).trace).re = ∑ p : H.flags, hL.eigenvalues p := by
    rw [hL.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Complex.ofReal_re (hL.eigenvalues p)
  rw [hsum_eigs, ← htr, trace_laplacianMatrix, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.natCast_re _
/-- **Sum of Laplacian eigenvalues (both $\mathbb{N}$-cast and real-difference forms).** -/
theorem sum_laplacianEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    (∑ i : Fin #H.flags, laplacianEigenvalues₀ H i =
        ∑ p ∈ H.flags, ((H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ)) ∧
      (∑ i : Fin #H.flags, laplacianEigenvalues₀ H i =
        ∑ p ∈ H.flags, ((H.degree p.1 : ℝ) + (#(H.inc p.2) : ℝ) - 2)) := by
  have hnat := sum_laplacianEigenvalues₀_eq_natCast H
  refine ⟨hnat, hnat.trans (Finset.sum_congr rfl fun p hp ↦ ?_)⟩
  have h2 := (two_le_degree_add_card_inc_flag H ⟨p, hp⟩).2.2
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_ofNat]
/-- Real diagonal flag-degree matrix $D_{\mathbb{R}} \in M_{VE}(\mathbb{R})$ with diagonal entry
$d_H(x) + |\varepsilon(e)| - 2$. -/
noncomputable def flagDegreeDiagReal (H : MultiHypergraph V E) : Matrix H.flags H.flags ℝ :=
  let _ := Classical.decEq H.flags
  Matrix.diagonal fun p : H.flags ↦ ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℝ)
/-- Definitional unfolding of `flagDegreeDiagReal`. -/
lemma flagDegreeDiagReal_def (H : MultiHypergraph V E) :
    flagDegreeDiagReal H = (let _ := Classical.decEq H.flags
      Matrix.diagonal fun p : H.flags ↦ ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℝ)) := rfl
/-- Real associated-graph Laplacian $L(\Gamma_H) = D_{\mathbb{R}} - A(\Gamma_H)$. -/
noncomputable def associatedGraphLaplacian (H : MultiHypergraph V E) :
    Matrix H.flags H.flags ℝ :=
  flagDegreeDiagReal H - associatedGraphAdjMatrix H
/-- Definitional unfolding of `associatedGraphLaplacian`. -/
lemma associatedGraphLaplacian_def (H : MultiHypergraph V E) :
    associatedGraphLaplacian H = flagDegreeDiagReal H - associatedGraphAdjMatrix H := rfl
/-- Under decidable equality and adjacency, `associatedGraphLaplacian H` coincides with the
combinatorial graph Laplacian `(associatedGraph H).lapMatrix ℝ`. -/
theorem associatedGraphLaplacian_eq_lapMatrix (H : MultiHypergraph V E) [DecidableEq H.flags]
    [DecidableRel (associatedGraph H).Adj] :
    associatedGraphLaplacian H = (associatedGraph H).lapMatrix ℝ := by
  rw [associatedGraphLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    associatedGraphAdjMatrix_eq_adjMatrix]
  unfold flagDegreeDiagReal
  rw [Subsingleton.elim (Classical.decEq H.flags) inferInstance]
  have hdiag : (fun p : H.flags ↦ ((H.degree p.1.1 + #(H.inc p.1.2) - 2 : ℕ) : ℝ)) =
      fun p : H.flags ↦ ((associatedGraph H).degree p : ℝ) :=
    funext fun p ↦ congrArg Nat.cast (degree_associatedGraph H p).symm
  rw [hdiag]
/-- `associatedGraphLaplacian H` is positive semidefinite over `ℝ`. -/
theorem posSemidef_associatedGraphLaplacian (H : MultiHypergraph V E) :
    (associatedGraphLaplacian H).PosSemidef := by
  let _ := Classical.decEq H.flags
  let _ : DecidableRel (associatedGraph H).Adj := Classical.decRel _
  rw [associatedGraphLaplacian_eq_lapMatrix]
  exact SimpleGraph.posSemidef_lapMatrix ℝ (associatedGraph H)
/-- The all-ones vector lies in the kernel of `associatedGraphLaplacian H`:
$L(\Gamma_H)\mathbf{1} = 0$. -/
theorem mulVec_one_associatedGraphLaplacian (H : MultiHypergraph V E) :
    (associatedGraphLaplacian H) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  let _ := Classical.decEq H.flags
  let _ : DecidableRel (associatedGraph H).Adj := Classical.decRel _
  rw [associatedGraphLaplacian_eq_lapMatrix]
  exact SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ (associatedGraph H)

end Laplacian

/-! ### 7. Fano-Plane Intended-Domain Joint Non-Vacuity Benchmark -/

section FanoBenchmark

/-- The *Fano-plane hypergraph* $PG(2, 2)$ on `Fin 7` vertices and `Fin 7` hyperedges, realized via
cyclic translates of the `(7, 3, 1)` difference set `{0, 1, 3}`. -/
def fanoHypergraph : MultiHypergraph (Fin 7) (Fin 7) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 3}
    | 1 => {1, 2, 4}
    | 2 => {2, 3, 5}
    | 3 => {3, 4, 6}
    | 4 => {0, 4, 5}
    | 5 => {1, 5, 6}
    | 6 => {0, 2, 6}
  inc_subset_verts e _ := by fin_cases e <;> decide
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))

/-- Definitional unfolding of `fanoHypergraph`. -/
lemma fanoHypergraph_def :
    fanoHypergraph.verts = Finset.univ ∧ fanoHypergraph.edges = Finset.univ := ⟨rfl, rfl⟩

/-- `fanoHypergraph` is $3$-uniform. -/
theorem isUniform_fanoHypergraph : fanoHypergraph.IsUniform 3 := by
  intro e _; fin_cases e <;> decide

private lemma fano_degree_all_three : ∀ x : Fin 7, fanoHypergraph.degree x = 3 := by
  have hcard : ∀ x : Fin 7,
      #((Finset.univ : Finset (Fin 7)).filter fun e ↦ x ∈ fanoHypergraph.inc e) = 3 := by decide
  intro x
  rw [MultiHypergraph.degree_def]
  have heq : fanoHypergraph.incEdges x =
      (Finset.univ : Finset (Fin 7)).filter fun e ↦ x ∈ fanoHypergraph.inc e := by
    ext e; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]; rfl
  rw [heq]
  exact hcard x

/-- `fanoHypergraph` is $3$-regular. -/
theorem isRegular_fanoHypergraph : fanoHypergraph.IsRegular 3 :=
  fun x _ ↦ fano_degree_all_three x

/-- `fanoHypergraph` has `21` flags. -/
@[simp] theorem card_flags_fanoHypergraph : #fanoHypergraph.flags = 21 := by
  rw [← MultiHypergraph.sum_card_inc_eq_card_flags]; decide

/-- `fanoHypergraph` is well-formed (no isolated vertices and no empty hyperedges). -/
theorem isWellFormed_fanoHypergraph : IsWellFormed fanoHypergraph := by
  rw [isWellFormed_iff]
  refine ⟨fun x _ ↦ by rw [fano_degree_all_three x]; decide,
    fun e _ ↦ by fin_cases e <;> decide⟩

/-- `fanoHypergraph` is simple (injective `inc` and loopless). -/
theorem isSimple_fanoHypergraph : IsSimple fanoHypergraph := by
  have hinj : ∀ e₁ e₂ : Fin 7, fanoHypergraph.inc e₁ = fanoHypergraph.inc e₂ → e₁ = e₂ := by decide
  exact ⟨fun e₁ _ e₂ _ h ↦ hinj e₁ e₂ h, fun e _ ↦ by fin_cases e <;> decide⟩

/-- `fanoHypergraph` is linear (distinct lines intersect in at most `1` point). -/
theorem isLinear_fanoHypergraph : IsLinear fanoHypergraph := by
  rw [isLinear_iff_card_inter_le_one]
  have hlin : ∀ e₁ e₂ : Fin 7, e₁ ≠ e₂ →
      #(fanoHypergraph.inc e₁ ∩ fanoHypergraph.inc e₂) ≤ 1 := by decide
  exact fun e₁ _ e₂ _ hne ↦ hlin e₁ e₂ hne

/-- `minDegree fanoHypergraph = 3`. -/
@[simp] theorem minDegree_fanoHypergraph : minDegree fanoHypergraph = 3 := by
  have hdeg : fanoHypergraph.degree = fun _ ↦ 3 := funext fano_degree_all_three
  rw [minDegree_def]
  split_ifs with hne
  · rw [hdeg]
    exact Finset.inf'_const hne 3
  · exact False.elim (hne ⟨0, Finset.mem_univ 0⟩)

/-- `maxDegree fanoHypergraph = 3`. -/
@[simp] theorem maxDegree_fanoHypergraph : maxDegree fanoHypergraph = 3 := by
  have hdeg : fanoHypergraph.degree = fun _ ↦ 3 := funext fano_degree_all_three
  rw [maxDegree_def, hdeg]
  exact Finset.sup_const ⟨0, Finset.mem_univ 0⟩ 3

/-- `rank fanoHypergraph = 3`. -/
@[simp] theorem rank_fanoHypergraph : rank fanoHypergraph = 3 := by
  rw [rank_def]; decide

/-- **Joint intended-domain benchmark on the Fano plane.** `fanoHypergraph` simultaneously
satisfies `IsWellFormed`, `IsSimple`, `IsLinear`, `IsUniform 3`, `IsRegular 3`, `#flags = 21`,
`minDegree = 3 ≥ 2`, `maxDegree = 3`, and `rank = 3`, and witnesses all associated-graph duality,
quotient-isomorphism, $B'_H$/$B''_H$ spectral, and Laplacian theorems simultaneously. -/
theorem fanoHypergraph_joint_benchmark :
    IsWellFormed fanoHypergraph ∧
      IsSimple fanoHypergraph ∧
      IsLinear fanoHypergraph ∧
      fanoHypergraph.IsUniform 3 ∧
      fanoHypergraph.IsRegular 3 ∧
      #fanoHypergraph.flags = 21 ∧
      minDegree fanoHypergraph = 3 ∧
      2 ≤ minDegree fanoHypergraph ∧
      maxDegree fanoHypergraph = 3 ∧
      rank fanoHypergraph = 3 ∧
      (IsSimple fanoHypergraph.dual ∧ IsLinear fanoHypergraph.dual ∧
        2 ≤ minDegree fanoHypergraph.dual) ∧
      Function.Injective
        (fun p : fanoHypergraph.flags ↦ (fanoHypergraph.inc p.1.2, fanoHypergraph.incEdges p.1.1)) ∧
      (Nonempty (quotientGraphEdgeRel fanoHypergraph ≃g lineGraph fanoHypergraph) ∧
        Nonempty (quotientGraphVertRel fanoHypergraph ≃g twoSection fanoHypergraph)) ∧
      ((2 : ℝ) ∈ spectrum ℝ (absImagPartAdjMatrix fanoHypergraph).mulVecLin ∧
        (2 : ℝ) ∈ spectrum ℝ (realPartAdjMatrix fanoHypergraph).mulVecLin) ∧
      (laplacianMatrix fanoHypergraph).PosSemidef ∧
      ∑ i : Fin #fanoHypergraph.flags, laplacianEigenvalues₀ fanoHypergraph i = 84 := by
  have hne : fanoHypergraph.flags.Nonempty :=
    Finset.card_pos.mp (by rw [card_flags_fanoHypergraph]; decide)
  have hmin2 : 2 ≤ minDegree fanoHypergraph := by rw [minDegree_fanoHypergraph]; decide
  have h31 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  refine ⟨isWellFormed_fanoHypergraph, isSimple_fanoHypergraph, isLinear_fanoHypergraph,
    isUniform_fanoHypergraph, isRegular_fanoHypergraph, card_flags_fanoHypergraph,
    minDegree_fanoHypergraph, hmin2, maxDegree_fanoHypergraph, rank_fanoHypergraph,
    isSimple_and_isLinear_and_two_le_minDegree_dual isSimple_fanoHypergraph
      isLinear_fanoHypergraph hmin2,
    injective_inc_prod_incEdges_of_isSimple_of_isLinear_of_two_le_minDegree
      isSimple_fanoHypergraph isLinear_fanoHypergraph hmin2,
    isWellFormed_fanoHypergraph.nonempty_quotientGraph_isos,
    ⟨h31 ▸ mem_spectrum_absImagPartAdjMatrix_of_isRegular isRegular_fanoHypergraph hne,
     h31 ▸ mem_spectrum_realPartAdjMatrix_of_isUniform isUniform_fanoHypergraph hne⟩,
    posSemidef_laplacianMatrix fanoHypergraph, ?_⟩
  rw [(sum_laplacianEigenvalues₀ fanoHypergraph).1]
  have hterm : ∀ p ∈ fanoHypergraph.flags,
      ((fanoHypergraph.degree p.1 + #(fanoHypergraph.inc p.2) - 2 : ℕ) : ℝ) = 4 := fun p hp ↦ by
    rw [fano_degree_all_three p.1,
      isUniform_fanoHypergraph p.2 (MultiHypergraph.mem_flags_iff.mp hp).1]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_flags_fanoHypergraph]
  norm_num

end FanoBenchmark

end Papers.arxiv_2608_18747
