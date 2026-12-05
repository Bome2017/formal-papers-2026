# Simplicial Subdivision of Simplices of Arbitrary Dimension in Spaces of Constant Curvature with Bounded Quality (`arXiv:2607.06801v1`)

## Formalization Notes

### 1. Negative-Curvature Edge-Length Comparison in Proof of Theorem 3.1 (`mainArXiv.tex:508–509`, `eq:bounds_fatness` at `mainArXiv.tex:522`)

#### Compiled Claim in `arXiv:2607.06801v1`
In the proof of Theorem 3.1, after establishing the positive-curvature ($\kappa > 0$) edge bound
$$\mathrm{length}(e_T) \le \frac{1}{k} \cdot \|M\| \|M^{-1}\| \frac{\sqrt{2}}{\sqrt{\kappa} h} \mathrm{length}(e_\Delta)$$
by combining the metric bound $\mathrm{length}(e_T) \le \frac{\sqrt{2}}{\sqrt{\kappa}h}\mathrm{length}(\rho^{-1}(e_T))$ with the Euclidean chord-to-spherical-geodesic inequality $\mathrm{length}(\tilde{e}) \le \mathrm{length}(\rho(\tilde{e}))$ (`mainArXiv.tex:503`), lines 508–509 state for $\kappa < 0$:
$$\mathrm{length}(e_T) \le \frac{1}{k} \cdot \|M\| \|M^{-1}\| \sqrt{\kappa} h \, \mathrm{length}(e_\Delta),$$
which leads to the constant
$$\mathscr{C} = \frac{1}{(\sqrt{|\kappa|} h)^{2d+1} \|M\|^d \|M^{-1}\|^d} = \frac{1}{\cosh^{2d+1}(\sqrt{|\kappa|} r) \|M\|^d \|M^{-1}\|^d}$$
in `eq:bounds_fatness` (`mainArXiv.tex:522`).

#### Mathematical Issue
1. **Sign typo inside the radical**: For $\kappa < 0$, $\sqrt{\kappa}$ should be $\sqrt{|\kappa|}$.
2. **Reversed chord-to-geodesic inequality**: On the hyperboloid $\mathbb{H}_\kappa^d$ ($\kappa < 0$), radial projection $\rho : D \to \mathbb{H}_\kappa^d$ expands Euclidean chords on the boundary sphere $\partial D = \{p \in \mathbb{R}^d : \|p\|^2 - h^2 = 1/\kappa\}$ rather than contracting them: for two boundary points $p, q \in \partial D$ at hyperbolic geodesic distance $\ell = d_{\mathbb{H}_\kappa^d}(\rho(p), \rho(q))$, their Euclidean chord length in the horizontal plane $\Pi$ satisfies
   $$\|p - q\| = \frac{2}{\sqrt{|\kappa|}} \sinh\!\left(\frac{\sqrt{|\kappa|}\ell}{2}\right) \ge \ell,$$
   with strict inequality whenever $\ell > 0$. Applying $\mathrm{length}(\tilde{e}) \le \mathrm{length}(\rho(\tilde{e}))$ in the $\kappa < 0$ case therefore reverses the direction of the chord-to-geodesic comparison.

#### Formalized Counterexample
`Papers.arxiv_2607_06801.neg_curv_edge_step_counterexample` (`Papers/arxiv_2607_06801/ConstantCurvatureSubdivision.lean`) instantiates $\kappa = -1$, $d = 2$, $r = 1$ ($h = \cosh 1$), and antipodal boundary points $p = (\sinh 1, 0), q = (-\sinh 1, 0) \in \partial D \subset \mathbb{R}^2$, proving that both vertices satisfy $\|p\|^2 - h^2 = \|q\|^2 - h^2 = 1/\kappa = -1$ while
$$d_{\mathbb{H}_{-1}^2}(\rho(p), \rho(q)) = 2 < 2\sinh 1 = \|p - q\|.$$

#### Sharp Amended Bound
Since $0 \le \frac{\sqrt{|\kappa|}\ell}{2} \le \sqrt{|\kappa|}r = \mathrm{arcosh}(\sqrt{|\kappa|}h)$ and $\sinh(t)/t$ is increasing for $t > 0$, every pair of boundary points $p, q \in \partial D$ satisfies the sharp chord-to-geodesic upper bound
$$\|p - q\| \le \sqrt{|\kappa|} h \cdot d_{\mathbb{H}_\kappa^d}(\rho(p), \rho(q))$$
(`Papers.arxiv_2607_06801.chord_le_hyperboloidGeodesicDist_mul`). Combining this with Lemma 2.6 (`radialSegmentLength_le_neg_curv`, factor $\sqrt{|\kappa|}h$) yields the sharp negative-curvature edge bound
$$\mathrm{length}(e_T) \le \frac{1}{k} \|M\| \|M^{-1}\| (|\kappa| h^2) \, \mathrm{length}(e_\Delta)$$
(`Papers.arxiv_2607_06801.curvedSubSimplexLongestEdgeUpper_le_neg_curv`) and the sharp negative-curvature fatness lower bound
$$\mathrm{fatness}(T) \ge \frac{1}{\cosh^{3d+1}(\sqrt{|\kappa|} r) \|M\|^d \|M^{-1}\|^d} \, \mathrm{fatness}(\Delta)$$
(`Papers.arxiv_2607_06801.main_subdivision_fatness_neg_curv`).

## Source & Attribution

- **Title**: *Simplicial subdivision of simplices of arbitrary dimension in spaces of constant curvature with bounded quality*
- **Author(s)**: Jean-Daniel Boissonnat, Hana Dal Poz Kourimska, Arijit Ghosh, Mathijs Wintraecken
- **Copyright**: Copyright © 2026 Jean-Daniel Boissonnat, Hana Dal Poz Kourimska, Arijit Ghosh, Mathijs Wintraecken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06801 (`arXiv:2607.06801v1`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and proofs in Sections 1–5 and Appendix A of Boissonnat, Dal Poz Kourimska, Ghosh, and Wintraecken (`arXiv:2607.06801v1`). All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

For a negative-curvature edge-comparison erratum in the proof of Theorem 3.1 (`mainArXiv.tex:508–509`) together with its formalized counterexample and sharp amended bound, see `## Formalization Notes`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2607_06801` and are exported by [`Papers/arxiv_2607_06801.lean`](Papers/arxiv_2607_06801/):

- [`FreudenthalKuhn.lean`](Papers/arxiv_2607_06801/FreudenthalKuhn.lean): Simplex fatness (`simplexFatness`, Definition 2.1), Coxeter–Freudenthal–Kuhn hyperplane arrangements (`IsCoxeterFreudenthalKuhnArrangement`, Definition 2.2), Kuhn simplices (`kuhnSimplex`), Freudenthal's subdivision theorem (`freudenthal_subdivision_similar_and_fatness_eq`, Theorem 2.3), affine Euclidean subdivision volume, edge-length, and fatness bounds (`euclideanSubdivisionSimplex_volume_eq`, `euclideanSubdivisionSimplex_longestEdgeLength_le`, `euclideanSubdivisionSimplex_fatness_ge`, Lemma 2.4), and the 3D regular tetrahedron fatness loss example (`exists_subsimplex_fatness_lt_regularTetrahedron3D`, Lemma 2.5 & Appendix A).
- [`RadialProjection.lean`](Papers/arxiv_2607_06801/RadialProjection.lean): Constant-curvature quadric models $\mathbb{S}_\kappa^d$ and $\mathbb{H}_\kappa^d$ (`sphereModel`, `hyperboloidModel`, `constantCurvatureModel`), horizontal affine hyperplane $\Pi$ and radial projection $\rho$ with inverse $\rho^{-1}$ (`radialProj`, `radialProjInv`, `bijOn_radialProj`, `radialProj_eq_self_of_mem_boundary`), positive cone-angle and boundary distance remark (`remark_boundary_dist_and_cone_angle_pos`, Remark 2.8), Fréchet differentiability of $\rho$ (`hasFDerivAt_radialProj`), and the pullback metric matrix $g_\rho$ (`radialMetricMatrix_eq_pos`, `radialMetricMatrix_eq_neg`, Lemma 2.6 Part One).
- [`RadialDistortion.lean`](Papers/arxiv_2607_06801/RadialDistortion.lean): Exact determinant formulas for $g_\rho$ (`det_radialMetricMatrix_pos_curv`, `det_radialMetricMatrix_neg_curv`), pointwise and integrated volume distortion bounds for $\rho$ and $\rho^{-1}$ (`radialCapVolume_bounds_pos_curv`, `radialCapVolume_inv_bounds_pos_curv`, `radialCapVolume_bounds_neg_curv`, `radialCapVolume_inv_bounds_neg_curv`, Lemma 2.6 `eq:bounds_rho` and Corollary 2.7 `eq:bounds_rho_inverse`), and line-element and geodesic segment length distortion bounds (`radialLineElementSq_le_pos_curv`, `radialLineElementSq_le_neg_curv`, `radialSegmentLength_le_pos_curv`, `radialSegmentLength_le_neg_curv`, Lemma 2.6 `eq:bounds_metric`).
- [`ConstantCurvatureSubdivision.lean`](Papers/arxiv_2607_06801/ConstantCurvatureSubdivision.lean): Spherical and hyperbolic geodesic metrics (`sphereGeodesicDist`, `hyperboloidGeodesicDist`, `curvedGeodesicDist`), horizontal plane height $h$ (`capHeight`, `capHeight_pos_of_pos_curv`, `capHeight_zero_at_hemisphere`, `capHeight_ge_of_neg_curv`, Remark 3.2), chord-to-geodesic distance comparisons (`chord_le_sphereGeodesicDist`, `chord_le_hyperboloidGeodesicDist_mul`), positive-curvature subdivision edge and fatness bounds (`curvedSubSimplexLongestEdgeUpper_le_pos_curv`, `main_subdivision_fatness_pos_curv`, Theorem 3.1), repaired negative-curvature subdivision edge and fatness bounds (`curvedSubSimplexLongestEdgeUpper_le_neg_curv`, `main_subdivision_fatness_neg_curv`, Theorem 3.1), counterexample to the intermediate hyperbolic edge step (`neg_curv_edge_step_counterexample`), and a non-vacuity witness (`nonvacuous_main_theorem_witness`).
- [`SubdivisionComparison.lean`](Papers/arxiv_2607_06801/SubdivisionComparison.lean): Section 4 comparison with recursive edge-bisection schemes (`brunckSubdivisionSimplexCount`, `brunckProjectionCount`, `one_lt_brunckProjectionCount`), non-equivalence of iterated chordal midpoint subdivision and Freudenthal–Kuhn subdivision (`chord_equal_subdivision_unequal_spherical_arcs`, `brunck_iter2_ne_freudenthal_k4`), prescribed target mesh-size subdivision factor $k = \lceil \dots / \varepsilon \rceil$ (`prescribedSubdivisionFactor`, `prescribedSubdivisionFactor_longestEdgeUpper_le_pos_curv`, `prescribedSubdivisionFactor_longestEdgeUpper_le_neg_curv`), and Section 5 Klein–Beltrami ball model projection on $\mathbb{H}_\kappa^d$ without circumradius restrictions (`kleinBeltramiBall`, `kleinBeltramiProj`, `kleinBeltramiInv`, `bijOn_kleinBeltramiProj`).
