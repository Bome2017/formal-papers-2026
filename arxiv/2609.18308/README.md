# Formalization of `arXiv:2609.18308`: An Efficient and Rigorous Criterion for the Admissible Time Step of Deforming Grids in Generalized Lagrangian and ALE Methods

## Source & Attribution

- **Title**: *An efficient and rigorous criterion for the admissible time step of deforming grids in generalized Lagrangian and ALE methods*
- **Author(s)**: Yicun Zhen, Shouxian Zhu, Shipeng Mao
- **Copyright**: Copyright © 2026 Yicun Zhen, Shouxian Zhu, Shipeng Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18308 (`arXiv:2609.18308`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves every formalizable mathematical theorem, corollary, lemma, and case analysis in `cas-sc-sample.tex` (`arXiv:2609.18308`, lines 1–258 up to `\end{document}`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`.

### Faithfulness & Modeling Notes

- **Grid regularity (`IsRegularGrid`)**: Formalizes the paper's non-tangency regularity assumption (`cas-sc-sample.tex`, line 186) in dimensions $d \le 3$ via stratified local coordinate charts (`IsInteriorInterfacePoint`, `IsBoundaryFacePoint`, `IsInteriorEdgePoint3D`, `IsBoundaryEdgePoint3D`, and vertex neighborhoods) together with Lipschitz $(d - 1)$-coverability of the grid skeleton (`HasNullSkeleton`). For $d \ge 4$, `IsRegularGrid` evaluates to `False`.
- **Deformation regularity (`IsGridDeformation`)**: Assumes that each element map $\phi_i(s_0, \cdot)$ extends as a $C^1$ map to an open neighborhood of $K_i$ with strictly positive Jacobian determinant on $K_i$, while the glued map $\phi : [0, s_0] \times \Omega \to \Omega$ is jointly continuous on $[0, s_0] \times \Omega$, starts at $\mathrm{id}_\Omega$ at $s = 0$, and preserves $\partial\Omega = \mathrm{frontier}(\Omega)$ for all $s \in [0, s_0]$. This strictly generalizes the source paper's hypotheses of elementwise $C^\infty$ spatial maps and piecewise-smooth dependence on $s$.
- **Prokhorova's Theorem**: Formalized for manifolds with boundary modeled on `EuclideanHalfSpace n` (`[NeZero n]`, $n \ge 1$). Conditions (1) and (2) are formalized cleanly (`prokhorova_isHomeomorph_of_exists_unique_preimage`, `prokhorova_isHomeomorph_of_injOn_boundary`, noting that nonemptiness of $\partial Y$ follows automatically from nonemptiness of $\partial X$ and $f(\partial X) \subseteq \partial Y$). Bullet 3 in the source preprint reads `(some other conditions that are more complicated and hard to verify)` and is unused in the paper's proofs; it is accordingly not formalized as a Lean statement.
- **Joint Non-Vacuity (`TwistWitness`, `hemisphereTwist_isHomeomorph`)**: Constructs an explicit 3D two-hemisphere grid decomposition `hemisphereGrid` of the closed unit ball `hemisphereOmega` together with the piecewise-smooth differential twist `hemisphereTwist` (rotating at speed $1$ in the upper hemisphere and $2$ in the lower hemisphere), proving all hypotheses of `criterion_isHomeomorph` jointly on a map proved non-differentiable at $(0, 1, 0)$ (`hemisphereTwist_not_differentiableAt`).

## Source-to-Lean Correspondence

| Source Result (`cas-sc-sample.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Regularity assumption (line 186) | `IsCompactDomain`, `GridDecomposition`, `HasNullSkeleton`, `IsRegularGrid` | `Defs` |
| Theorem (Prokhorova) (`\label{thm: Prokhorova}`, lines 145–154) | `prokhorova_isLocalHomeomorph`, `prokhorova_isCoveringMap`, `prokhorova_isFiniteCover`, `prokhorova_isHomeomorph_of_exists_unique_preimage`, `prokhorova_isHomeomorph_of_injOn_boundary` | `Prokhorova` |
| Corollary 1 (`\label{thm: cor Prokhorova}`, lines 157–170) | `localHomeomorph_mapsTo_interior_of_mapsTo_frontier`, `cor_prokhorova_isHomeomorph` | `Prokhorova` |
| Lemma 1 (`\label{thm: lemma1}`, lines 172–183) | `volume_skeleton_eq_zero`, `volume_singularTargetSet_eq_zero`, `lemma1_isolated_interior`, `lemma1_ae_isolated_interior`, `lemma1_card_preimage_eq_one`, `lemma1_ae_card_preimage_eq_one`, `lemma1_ae_fiber_card_eq_one` | `MeasureGeneric` |
| Theorem 1, interior & Case 1 (lines 189–196) | `isLocalHomeomorphOn_of_mem_interior_elem`, `isLocalHomeomorphOn_of_isInteriorInterfacePoint`, `isLocalHomeomorphOn_of_isBoundaryFacePoint` | `LocalTransfer`, `InterfaceGluing` |
| Theorem 1, Case 2 (lines 197–229) | `isLocalHomeomorphOn_of_isInteriorEdgePoint3D`, `isLocalHomeomorphOn_of_isBoundaryEdgePoint3D` | `EdgeGluing` |
| Theorem 1, Case 3 (lines 230–235) | `isLocalHomeomorphOn_of_interior_vertex_2D`, `isLocalHomeomorphOn_of_interior_vertex_3D`, `isLocalHomeomorphOn_of_boundary_vertex_2D`, `isLocalHomeomorphOn_of_boundary_vertex_3D` | `VertexGluing` |
| Theorem 1 (`\label{thm: criterion}`, lines 128–137) | `isLocalHomeomorph_of_isGridDeformation`, `criterion_isHomeomorph` | `MainTheorem` |
| Joint non-vacuity witness | `hemisphereCompactDomain`, `hemisphereGrid_isRegular`, `hemisphereTwist_isGridDeformation`, `hemisphereTwist_not_differentiableAt`, `hemisphereTwist_isHomeomorph` | `TwistWitness`, `MainTheorem` |

## Module Architecture

- `Papers/arxiv_2609_18308.lean`: Public umbrella module re-exporting `MainTheorem`.
- `Papers/arxiv_2609_18308/Defs.lean`: Core definitions and coordinate/chart characterizations.
- `Papers/arxiv_2609_18308/DegreeReflection.lean`: Covering degree, odd reflection, and local homological index constancy.
- `Papers/arxiv_2609_18308/HalfSpaceCharts.lean`: Half-space boundary charts and interior open-embedding step.
- `Papers/arxiv_2609_18308/BoundaryReflection.lean`: Boundary open-embedding theorem via odd reflection.
- `Papers/arxiv_2609_18308/Prokhorova.lean`: Prokhorova's covering and homeomorphism criteria and Corollary 1.
- `Papers/arxiv_2609_18308/MeasureGeneric.lean`: Sard skeleton measure-zero lemma and generic unit-fiber theorem (Lemma 1).
- `Papers/arxiv_2609_18308/LocalTransfer.lean`: Local homeomorphism transfer lemmas from ambient charts and half-balls.
- `Papers/arxiv_2609_18308/InterfaceGluing.lean`: Codimension-1 interior interface and smooth boundary-face gluing (Case 1).
- `Papers/arxiv_2609_18308/PuncturedCovering.lean`: Punctured-domain covering and generic degree-1 injectivity machinery.
- `Papers/arxiv_2609_18308/PuncturedTransfer.lean`: Interior punctured-chart local-homeomorphism transfer.
- `Papers/arxiv_2609_18308/BoundaryPunctured.lean`: Boundary half-space punctured-chart local-homeomorphism transfer.
- `Papers/arxiv_2609_18308/EdgeGluing.lean`: 3D interior and boundary edge gluing (Case 2).
- `Papers/arxiv_2609_18308/VertexGluing.lean`: 2D and 3D interior and boundary vertex gluing (Case 3).
- `Papers/arxiv_2609_18308/TwistWitness.lean`: Explicit 3D two-hemisphere regular grid and non-differentiable twist witness.
- `Papers/arxiv_2609_18308/MainTheorem.lean`: Final assembly of `isLocalHomeomorph_of_isGridDeformation`, `criterion_isHomeomorph`, and `hemisphereTwist_isHomeomorph`.
