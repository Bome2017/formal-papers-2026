# Certifying Galois/monodromy Actions via Homotopy Graphs

Lean 4 formalization of Timothy Duff and Kisun Lee, *Certifying Galois/monodromy Actions via Homotopy Graphs* (`arXiv:2603.17288v1`).

## Formalization Notes

### 1. Missing factor $d_i$ in the P3P Grunert equation

- **Source location**: `certified-galois.tex`, Section 4.5, Equation `\label{eq:grunert}` (line 848) and line 860, in `arXiv:2603.17288v1`.
- **Note**: Equation `\label{eq:grunert}` writes
  $$d_i^2 - 2 u_{ij} d_j + d_j^2 = D_{ij}, \qquad 1 \le i < j \le 3,$$
  omitting the factor $d_i$ in the middle cross term $-2 u_{ij} d_i d_j$ of the classical Grunert law-of-cosines P3P equations. Line 860 subsequently states that the solution set of `\label{eq:grunert}` admits the central sign symmetry $(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$. Without the factor $d_i$, the middle term $-2 u_{ij} d_j$ is odd in $(d_1, d_2, d_3)$ whereas $d_i^2 + d_j^2$ is even, so $(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$ does not preserve solutions whenever $u_{ij} d_j \ne 0$.
- **Lean counterexample**: In [`Examples.lean`](Papers/arxiv_2603_17288/Examples.lean), `grunert_source_sign_symmetry_counterexample` exhibits non-degenerate equilateral parameters $u_{12} = u_{13} = u_{23} = 1/2$ and $D_{12} = D_{13} = D_{23} = 1$, for which $(d_1, d_2, d_3) = (1, 1, 1)$ satisfies `grunertSourceSystem`, whereas $(-1, -1, -1)$ evaluates to $(2, 2, 2) \ne 0$.
- **Formalization**: Restoring the classical Grunert cross term $-2 u_{ij} d_i d_j$ (`grunertRepairedSystem` in [`Examples.lean`](Papers/arxiv_2603_17288/Examples.lean)) yields $d_i^2 - 2 u_{ij} d_i d_j + d_j^2 = D_{ij}$, for which `grunertRepaired_neg_symmetry` proves `grunertRepairedSystem u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ (-d) = grunertRepairedSystem u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ d` identically for all parameters and all $d \in \mathbb{C}^3$.

## Source & Attribution

- **Title**: *Certifying Galois/monodromy Actions via Homotopy Graphs*
- **Author(s)**: Timothy Duff, Kisun Lee
- **Copyright**: Copyright © 2026 Timothy Duff, Kisun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17288 (`arXiv:2603.17288v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, algorithms, lemmas, propositions, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Included**: Rectangular complex interval geometry (`Section 2.1`), the Krawczyk operator, `KrawczykTest` (`Algorithm 1`), quantitative Krawczyk root certification (`Theorem 2.1`), `Refine` (`Algorithm 2`), uniform time-interval Krawczyk certification and the topological non-jumping theorem (`Section 2.3`), `CertifiedTrack` (`Algorithm 3`), cubic Hermite predictor uniqueness (`Section 4`), unrefinable subgroup chains and Galois width monotonicity (`Proposition 3.4`), homotopy multigraph edge correspondences on `TauCeti.SerreGraph`, spanning-tree generators (`Algorithm 4`), `Lemma 3.1`, covering-space monodromy soundness (`Theorem 3.2`, `Remark 3.3`), the 4-vertex covering illustration (`Figure 1`), and the polynomial systems and symmetry structures across `Section 4.1–4.6` (including a counterexample and repair for a typographical omission in Equation `(10)`).
- **Scoped out**: Empirical Julia runtime timings (`Table 1`), floating-point rounding details (abstracted to exact real/complex interval arithmetic following `Section 2.1`), and external classification or discriminant theorems cited in `Section 4` (`M_{23}` full Galois group over `\mathbb{C}(z)`, exact 27-lines/ED-degree/P3P/5-point monodromy over `\mathbb{C}`).

## Module Map

| Module | Paper Sections & Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_17288.lean` | Umbrella export (`arXiv:2603.17288v1`) | Re-exports all 6 modules below |
| [`RectBox.lean`](Papers/arxiv_2603_17288/RectBox.lean) | Section 2.1 (complex $\infty$-norm & interval boxes) | `rectInfNorm`, `closedRectBox`, `convex_closedRectBox`, `isClosed_closedRectBox` |
| [`Krawczyk.lean`](Papers/arxiv_2603_17288/Krawczyk.lean) | Section 2.1 | `krawczykOperator`, `krawczykTest_iff_subset`, `krawczyk_unique_root` (Theorem 2.1), `RefineRun`, `refineRun_postcondition` (Algorithm 2) |
| [`PathTracking.lean`](Papers/arxiv_2603_17288/PathTracking.lean) | Section 2.3 & Section 4 | `KrawczykTimeIntervalCert`, `no_path_jumping`, `CertifiedTube`, `CertifiedTrackRun`, `certifiedTrackRun_postcondition` (Algorithm 3), `hermitePredictor`, `hermitePredictor_unique` |
| [`GaloisWidth.lean`](Papers/arxiv_2603_17288/GaloisWidth.lean) | Section 3.3 | `SubgroupChain`, `UnrefinableSubgroupChain`, `galoisWidth`, `exists_optimal_unrefinableSubgroupChain`, `galoisWidth_restrict_le_of_subgroup_invariant` (Proposition 3.4) |
| [`HomotopyGraph.lean`](Papers/arxiv_2603_17288/HomotopyGraph.lean) | Section 3.1–3.3 & Figure 1 | `EdgeCorrespondences`, `monodromyActionHom`, `treeCyclePerm`, `spanningTreeGenerators_closure_eq` (Lemma 3.1), `CertifiedCoveringGraph`, `certified_monodromy_subgroup_le` (Theorem 3.2), `certified_partial_monodromy_galoisWidth_le` (Remark 3.3), `figureOneGraph` |
| [`Examples.lean`](Papers/arxiv_2603_17288/Examples.lean) | Section 4.1–4.6 | `univariateGenericPoly_palindromic_inv`, `elkiesBelyiPoly`, `mathieuBowtieGraph`, `galoisWidth_le_max_index`, `symmetricCubicForm_perm_invariant`, `kleinFour27Perm_orbit_structure`, `edDegreeSystem_rot_invariance`, `grunert_source_sign_symmetry_counterexample`, `grunertRepaired_neg_symmetry`, `epipolar_det_elimination`, `cayleyRotation_mul_transpose`, `cayleyRotation_det` |
