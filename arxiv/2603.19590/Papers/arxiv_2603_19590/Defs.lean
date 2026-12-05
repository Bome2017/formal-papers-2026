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
# Section 1 Definitions and Identities (`arXiv:2603.19590v1`)

This module provides 1-to-1 transparent recalls inside `namespace Papers.arxiv_2603_19590` for
the Section 1 definitions and spectral identities of Harshitha A, Madhumitha K V, and
Sabitha D'Souza, *"Vertex energies of splitting and shadow graphs"* (`arXiv:2603.19590v1`,
`vertex_energy.tex`), backed by the canonical shared carriers in
`PaperLib.Combinatorics.SimpleGraph.Energy`,
`PaperLib.Combinatorics.SpectralGraph.ProductMatrix`, and
`PaperLib.Combinatorics.SpectralGraph.VertexEnergy`.

## Main declarations

- `Papers.arxiv_2603_19590.graphEnergy`: total graph energy $\mathcal{E}(G)$ (Section 1).
- `Papers.arxiv_2603_19590.vertexEnergy`: vertex energy $\mathcal{E}_G(v)$ (Section 1).
- `Papers.arxiv_2603_19590.vertexEnergy_eq_sum_orthonormalBasis`: orthonormal eigenbasis formula
  $\mathcal{E}_G(v_k) = \sum_{i=1}^n |\lambda_i| u_{ik}^2$ (Section 1).
- `Papers.arxiv_2603_19590.sum_vertexEnergy_eq_energy`: Note
  $\mathcal{E}(G) = \sum_{k=1}^n \mathcal{E}_G(v_k)$ (Section 1).
- `Papers.arxiv_2603_19590.splittingGraph`: **Definition 1**, splitting graph $S'(G)$.
- `Papers.arxiv_2603_19590.multiSplittingGraph`: **Definition 2**, $m$-splitting graph
  $\mathrm{Spl}_m(G)$.
- `Papers.arxiv_2603_19590.doubleShadowGraph`: **Definition 3**, shadow graph $D_2(G)$.
- `Papers.arxiv_2603_19590.shadowGraph`: **Definition 4**, $m$-shadow graph $D_m(G)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19590

open scoped Matrix

/-- **Section 1 (Graph energy)**: the total graph energy $\mathcal{E}(G) = \sum_{i=1}^n |\lambda_i|$
of a finite simple graph `G`, recalled from `SimpleGraph.energy`. -/
noncomputable abbrev graphEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.energy

/-- **Section 1 (Vertex energy)**: the vertex energy $\mathcal{E}_G(v)$ of a vertex `v` in a finite
simple graph `G`, recalled from `SimpleGraph.vertexEnergy`. -/
noncomputable abbrev vertexEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  G.vertexEnergy v

/-- **Section 1 (Spectral eigenbasis formula for vertex energy)**: for any orthonormal eigenbasis
`b` of `G.adjMatrix ℝ` with eigenvalues `lam`,
$\mathcal{E}_G(v) = \sum_i |\lambda_i| (u_i(v))^2$. -/
theorem vertexEnergy_eq_sum_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hb : ∀ i : ι, (G.adjMatrix ℝ) *ᵥ (b i).ofLp = lam i • (b i).ofLp) (v : V) :
    vertexEnergy G v = ∑ i : ι, |lam i| * ((b i).ofLp v) ^ 2 :=
  G.vertexEnergy_eq_sum_orthonormalBasis b hb v

/-- **Section 1 (Note)**: summing vertex energies over all vertices recovers the total graph energy,
$\sum_{v \in V(G)} \mathcal{E}_G(v) = \mathcal{E}(G)$. -/
theorem sum_vertexEnergy_eq_energy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, vertexEnergy G v = graphEnergy G :=
  G.sum_vertexEnergy_eq_energy

/-- **Definition 1**: the splitting graph $S'(G)$ of a simple graph `G`, recalled from
`SimpleGraph.splittingGraph`. -/
abbrev splittingGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  G.splittingGraph

/-- **Definition 2**: the $m$-splitting graph $\mathrm{Spl}_m(G)$ of a simple graph `G`, recalled
from `SimpleGraph.multiSplittingGraph`. -/
abbrev multiSplittingGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    SimpleGraph (V ⊕ (Fin m × V)) :=
  G.multiSplittingGraph m

/-- **Definition 3**: the shadow graph $D_2(G)$ of a simple graph `G`, recalled from
`SimpleGraph.doubleShadowGraph`. -/
abbrev doubleShadowGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  G.doubleShadowGraph

/-- **Definition 4**: the $m$-shadow graph $D_m(G)$ of a simple graph `G`, recalled from
`SimpleGraph.shadowGraph`. -/
abbrev shadowGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m × V) :=
  G.shadowGraph m

end Papers.arxiv_2603_19590
