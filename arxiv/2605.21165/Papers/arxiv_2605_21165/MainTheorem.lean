module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu and Bo Zhou, "On k-connected
   vertex-pancyclic graphs without pancyclic edges", arXiv:2605.21165,
   https://arxiv.org/abs/2605.21165. Original paper copyright (c) 2026 Leyou Xu and Bo Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21165.Connectivity
public import Papers.arxiv_2605_21165.NoPancyclicEdge
public import Papers.arxiv_2605_21165.VertexPancyclicity

/-!
# Main Theorem and Answer to Zhan's Question

Formalization of the headline results from Section 1 and Section 3 of Leyou Xu and Bo Zhou,
*On $k$-connected vertex-pancyclic graphs without pancyclic edges* (`arXiv:2605.21165`):

1. **Theorem 1 (`SimpleGraph.exists_isVertexConnected_isVertexPancyclic_no_isPancyclicEdge`)**:
   For every positive integer `k`, there exists a finite simple graph that is `k`-vertex-connected
   and vertex-pancyclic, yet contains no pancyclic edge.
2. **Quantitative specification for $G_k$ (`SimpleGraph.portTriangleGraph_main_spec`)**: For every
   `0 < k`, `SimpleGraph.portTriangleGraph k` has order `24 * k`, is `k`-vertex-connected with
   exact vertex connectivity `2 * k + 2`, is vertex-pancyclic (hence pancyclic and Hamiltonian),
   and has no pancyclic edge.
3. **Negative answer to Question 1
   (`SimpleGraph.not_exists_isVertexConnected_isVertexPancyclic_imp_exists_isPancyclicEdge`)**:
   There is no positive integer `k` such that every `k`-vertex-connected vertex-pancyclic finite
   simple graph contains a pancyclic edge.
4. **Connectivity-definition witness (`SimpleGraph.erratum_connectivity_min_vs_max_witness`)**:
   Concrete witness on `G₁ = portTriangleGraph 1` verifying all standing hypotheses of the note
   while separating the minimum connectivity threshold (`0`, or `1` among positive thresholds) from
   the supremum vertex connectivity `4 = 2 * 1 + 2`.

## Main declarations

- `SimpleGraph.exists_isVertexConnected_isVertexPancyclic_no_isPancyclicEdge`: Theorem 1.
- `SimpleGraph.portTriangleGraph_main_spec`: quantitative summary of all properties of
  `portTriangleGraph k` (`0 < k`).
- `SimpleGraph.not_exists_isVertexConnected_isVertexPancyclic_imp_exists_isPancyclicEdge`:
  negative resolution of Question 1.
- `SimpleGraph.erratum_connectivity_min_vs_max_witness`: concrete `G₁` witness separating the
  minimum and maximum connectivity thresholds.

## Source correspondence

`pancyclic0518.tex`:
- Section 1, Question 1 (`\label{ques:zhan}`, lines 91–93):
  `SimpleGraph.not_exists_isVertexConnected_isVertexPancyclic_imp_exists_isPancyclicEdge`.
- Section 1, Theorem 1 (`\label{thm:main}`, lines 99–101) and Section 3 proof (lines 767–771):
  `SimpleGraph.exists_isVertexConnected_isVertexPancyclic_no_isPancyclicEdge`.
- Section 1, quantitative construction summary (line 103):
  `SimpleGraph.portTriangleGraph_main_spec`.
- Section 1, line 81 and Section 3.1, Proposition 1 (lines 537–554):
  `SimpleGraph.erratum_connectivity_min_vs_max_witness`.

## Formalization Notes

See `README.md#formalization-notes` for the Section 1 (`line 81`) connectivity threshold
discrepancy ("minimum" vs. "maximum"), witnessed on `G₁` by
`SimpleGraph.erratum_connectivity_min_vs_max_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-- For every positive integer `k`, there exists a finite simple graph that is
`k`-vertex-connected, vertex-pancyclic, and contains no pancyclic edge. -/
theorem exists_isVertexConnected_isVertexPancyclic_no_isPancyclicEdge.{u}
    {k : ℕ} (hk : 0 < k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected k ∧ G.IsVertexPancyclic ∧
        ¬ ∃ e ∈ G.edgeSet, G.IsPancyclicEdge e := by
  let V := ULift.{u} ((Fin 3 → ZMod 2) × Fin 3 × Fin k)
  let G : SimpleGraph V := (portTriangleGraph k).comap ULift.down
  let e : G ≃g portTriangleGraph k :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨V, inferInstance, G, ?_, ?_, ?_⟩
  · exact e.isVertexConnected_iff.mp (isVertexConnected_portTriangleGraph hk)
  · exact e.isVertexPancyclic_iff.mpr (isVertexPancyclic_portTriangleGraph hk)
  · rintro ⟨x, hx, hpan⟩
    exact not_isPancyclicEdge_portTriangleGraph hk (e.map_mem_edgeSet_iff.mpr hx)
      ((e.isPancyclicEdge_iff x).mp hpan)

/-- Quantitative specification for the constructed family `portTriangleGraph k` (`0 < k`):
it has order `24 * k`, is `k`-vertex-connected with exact vertex connectivity `2 * k + 2`, is
vertex-pancyclic (hence pancyclic and Hamiltonian), and contains no pancyclic edge. -/
theorem portTriangleGraph_main_spec {k : ℕ} (hk : 0 < k) :
    Fintype.card ((Fin 3 → ZMod 2) × Fin 3 × Fin k) = 24 * k ∧
      (portTriangleGraph k).IsVertexConnected k ∧
      (portTriangleGraph k).vertexConnectivity = (2 * k + 2 : ℕ) ∧
      (portTriangleGraph k).IsVertexPancyclic ∧
      (portTriangleGraph k).IsPancyclic ∧
      (portTriangleGraph k).IsHamiltonian ∧
      ¬ ∃ e ∈ (portTriangleGraph k).edgeSet, (portTriangleGraph k).IsPancyclicEdge e := by
  have hvp : (portTriangleGraph k).IsVertexPancyclic :=
    isVertexPancyclic_portTriangleGraph hk
  exact ⟨card_portTriangleVertex k, isVertexConnected_portTriangleGraph hk,
    vertexConnectivity_portTriangleGraph hk, hvp, hvp.isPancyclic, hvp.isHamiltonian,
    not_exists_isPancyclicEdge_portTriangleGraph hk⟩

/-- There is no positive integer `k` such that every `k`-vertex-connected vertex-pancyclic finite
simple graph contains a pancyclic edge. -/
theorem not_exists_isVertexConnected_isVertexPancyclic_imp_exists_isPancyclicEdge.{u} :
    ¬ ∃ k : ℕ, 0 < k ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.IsVertexConnected k → G.IsVertexPancyclic →
          ∃ e ∈ G.edgeSet, G.IsPancyclicEdge e := by
  rintro ⟨k, hk, h⟩
  obtain ⟨V, _, G, hconn, hvp, hno⟩ :=
    exists_isVertexConnected_isVertexPancyclic_no_isPancyclicEdge.{u} hk
  exact hno (h G hconn hvp)

/-- Concrete witness on `portTriangleGraph 1` separating the minimum connectivity threshold
from the supremum vertex connectivity: `portTriangleGraph 1` is a `1`-vertex-connected,
vertex-pancyclic finite simple graph of order `24` with nonempty edge set and no pancyclic edge
whose minimum connectivity threshold (`0`, or `1` among positive thresholds) differs from
`2 * 1 + 2 = 4`, whereas `(portTriangleGraph 1).vertexConnectivity = 4`. -/
theorem erratum_connectivity_min_vs_max_witness :
    Fintype.card ((Fin 3 → ZMod 2) × Fin 3 × Fin 1) = 24 ∧
      (portTriangleGraph 1).IsVertexConnected 1 ∧
      (portTriangleGraph 1).IsVertexPancyclic ∧
      (portTriangleGraph 1).edgeSet.Nonempty ∧
      (¬ ∃ e ∈ (portTriangleGraph 1).edgeSet, (portTriangleGraph 1).IsPancyclicEdge e) ∧
      sInf {m : ℕ | (portTriangleGraph 1).IsVertexConnected m} ≠ 2 * 1 + 2 ∧
      sInf {m : ℕ | 0 < m ∧ (portTriangleGraph 1).IsVertexConnected m} ≠ 2 * 1 + 2 ∧
      (portTriangleGraph 1).vertexConnectivity = (2 * 1 + 2 : ℕ) := by
  refine ⟨by rw [card_portTriangleVertex, mul_one],
    isVertexConnected_portTriangleGraph one_pos,
    isVertexPancyclic_portTriangleGraph one_pos,
    edgeSet_nonempty_portTriangleGraph one_pos,
    not_exists_isPancyclicEdge_portTriangleGraph one_pos, ?_, ?_, ?_⟩
  · rw [sInf_isVertexConnected_portTriangleGraph_one]
    decide
  · rw [sInf_pos_isVertexConnected_portTriangleGraph_one]
    decide
  · simpa using vertexConnectivity_portTriangleGraph_one

end SimpleGraph
