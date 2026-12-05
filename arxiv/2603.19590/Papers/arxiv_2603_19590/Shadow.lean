module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshitha A, Madhumitha K, Sabitha D'Souza,
   "Vertex energies of splitting and shadow graphs", arXiv:2603.19590 (v1),
   https://arxiv.org/abs/2603.19590v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.VertexEnergy

/-!
# Vertex Energies of Shadow and $m$-Shadow Graphs (`arXiv:2603.19590v1`, Section 3)

This module formalizes Section 3 of Harshitha A, Madhumitha K V, and Sabitha D'Souza,
*"Vertex energies of splitting and shadow graphs"* (`arXiv:2603.19590v1`, `vertex_energy.tex`),
proving vertex-energy preservation and total energy scaling for the $m$-shadow graph $D_m(G)$ and
the $2$-shadow graph $D_2(G)$.

## Main declarations

- `Papers.arxiv_2603_19590.vertexEnergy_shadowGraph`: **Theorem 2**,
  proving $\mathcal{E}_{D_m(G)}(r, v) = \mathcal{E}_G(v)$ for every copy index `r : Fin m` and
  vertex `v : V`.
- `Papers.arxiv_2603_19590.energy_shadowGraph`: **Remark 3**, proving
  $\mathcal{E}(D_m(G)) = m\,\mathcal{E}(G)$.
- `Papers.arxiv_2603_19590.vertexEnergy_shadowGraph_two`,
  `Papers.arxiv_2603_19590.vertexEnergy_doubleShadowGraph_inl`,
  `Papers.arxiv_2603_19590.vertexEnergy_doubleShadowGraph_inr`,
  `Papers.arxiv_2603_19590.vertexEnergy_doubleShadowGraph`: **Corollary 2**, specializing to
  $D_2(G)$ on both `Fin 2 × V` and `V ⊕ V`.
- `Papers.arxiv_2603_19590.energy_shadowGraph_two`,
  `Papers.arxiv_2603_19590.energy_doubleShadowGraph`: **Remark 4**, proving
  $\mathcal{E}(D_2(G)) = 2\,\mathcal{E}(G)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19590

open scoped Matrix Kronecker

/-- **Theorem 2**: for any finite simple graph `G`, integer `m : ℕ`, copy
index `r : Fin m`, and vertex `v : V`, the vertex energy of `(r, v)` in the $m$-shadow graph
`G.shadowGraph m` equals `G.vertexEnergy v`. -/
theorem vertexEnergy_shadowGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (r : Fin m) (v : V) :
    (G.shadowGraph m).vertexEnergy (r, v) = G.vertexEnergy v := by
  classical
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hJ : J.IsHermitian := by
    ext i j
    simp [J]
  rw [(G.shadowGraph m).vertexEnergy_eq_cfc_adjMatrix, G.adjMatrix_shadowGraph,
    hJ.cfc_abs_kronecker G.isHermitian_adjMatrix_real, Matrix.kronecker_apply,
    Matrix.cfc_abs_allOnes, Matrix.of_apply, one_mul, G.vertexEnergy_eq_cfc_adjMatrix]

/-- **Remark 3**: the total graph energy of the $m$-shadow graph `G.shadowGraph m` equals
`m * G.energy`. -/
theorem energy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) [DecidableRel G.Adj] :
    (G.shadowGraph m).energy = (m : ℝ) * G.energy := by
  rw [← (G.shadowGraph m).sum_vertexEnergy_eq_energy, Fintype.sum_prod_type]
  simp_rw [vertexEnergy_shadowGraph, G.sum_vertexEnergy_eq_energy, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Corollary 2 (`Fin 2 × V` form)**: for any finite simple graph `G`, copy index `r : Fin 2`,
and vertex `v : V`, the vertex energy of `(r, v)` in `G.shadowGraph 2` equals `G.vertexEnergy v`. -/
theorem vertexEnergy_shadowGraph_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : Fin 2) (v : V) :
    (G.shadowGraph 2).vertexEnergy (r, v) = G.vertexEnergy v :=
  vertexEnergy_shadowGraph G 2 r v

/-- **Corollary 2 (first copy in `V ⊕ V`)**: for any finite simple graph `G` and vertex `v : V`,
the vertex energy of `Sum.inl v` in `G.doubleShadowGraph` equals `G.vertexEnergy v`. -/
theorem vertexEnergy_doubleShadowGraph_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) :
    G.doubleShadowGraph.vertexEnergy (.inl v) = G.vertexEnergy v :=
  (G.shadowGraphTwoIso.vertexEnergy_eq (0, v)).trans (vertexEnergy_shadowGraph G 2 0 v)

/-- **Corollary 2 (second copy in `V ⊕ V`)**: for any finite simple graph `G` and vertex `v : V`,
the vertex energy of `Sum.inr v` in `G.doubleShadowGraph` equals `G.vertexEnergy v`. -/
theorem vertexEnergy_doubleShadowGraph_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) :
    G.doubleShadowGraph.vertexEnergy (.inr v) = G.vertexEnergy v :=
  (G.shadowGraphTwoIso.vertexEnergy_eq (1, v)).trans (vertexEnergy_shadowGraph G 2 1 v)

/-- **Corollary 2 (unified `V ⊕ V` statement)**: for any finite simple graph `G` and vertex
`w : V ⊕ V` in `G.doubleShadowGraph`, `G.doubleShadowGraph.vertexEnergy w` equals the vertex
energy of the underlying vertex of `G`. -/
theorem vertexEnergy_doubleShadowGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V ⊕ V) :
    G.doubleShadowGraph.vertexEnergy w =
      match w with
      | .inl v => G.vertexEnergy v
      | .inr v => G.vertexEnergy v := by
  rcases w with v | v
  · exact vertexEnergy_doubleShadowGraph_inl G v
  · exact vertexEnergy_doubleShadowGraph_inr G v

/-- **Remark 4 (`Fin 2 × V` form)**: the total graph energy of `G.shadowGraph 2` equals
`2 * G.energy`. -/
theorem energy_shadowGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.shadowGraph 2).energy = 2 * G.energy := by
  simpa using energy_shadowGraph G 2

/-- **Remark 4 (`V ⊕ V` form)**: the total graph energy of `G.doubleShadowGraph` equals
`2 * G.energy`. -/
theorem energy_doubleShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.doubleShadowGraph.energy = 2 * G.energy := by
  classical
  have hiso : G.doubleShadowGraph.energy = (G.shadowGraph 2).energy :=
    (G.shadowGraphTwoIso.energy_eq).symm
  exact hiso.trans (energy_shadowGraph_two G)

end Papers.arxiv_2603_19590
