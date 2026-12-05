# Convex Safety Filtering via Spectral Selection for Nonconvex Safe Sets

Lean 4 formalization of `arXiv:2610.12324v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Spectrahedron Center Coordinates in Section V.A

- **Source location**: `main.tex` (`arXiv:2610.12324v1`),
  Section V.A, lines 703 and 710.
- **Note**: Line 703 introduces the spectrahedral obstacle $\overline{\mathcal{S}}_\mathrm{Sp}$
  with center $[4, 6]^\top\text{ m}$, whereas line 710 displays the defining matrix pencil as
  $$A_0 + (p_1 - 3.5) A_1 + (p_2 - 3.5) A_2 \succeq 0,$$
  which shifts the position coordinates by $[3.5, 3.5]^\top$ rather than $[4, 6]^\top$.
- **Formalization & verification**:
  - `simSpecCenter_ne_shiftedCenter` (`Papers/arxiv-2610.12324/SimulationSetup.lean`) formally
    proves `![(4 : ℝ), 6] ≠ ![7 / 2, 7 / 2]`.
  - `simBufferedSpectrahedronBarrier` (`Papers/arxiv-2610.12324/SimulationSetup.lean`) is
    parameterized by an arbitrary center `center : Fin 2 → ℝ`. Both
    `center = ![7 / 2, 7 / 2]` and `center = ![4, 6]` define matrix concave barrier mappings
    (`isMatrixConcave_simBufferedSpectrahedronBarrier`), and initial-state safety at
    `simInitState = 0` together with joint spectral filter feasibility alongside the buffered
    regular pentagon are proved for both centers
    (`simInitState_mem_spectrahedronSafeSet_shiftedCenter`,
    `simInitState_mem_spectrahedronSafeSet_center`,
    `simInitState_mem_spectrahedronSafeSet_and_feasible`,
    `simInitState_joint_pentagon_spectrahedron_safe_and_invariant`).

## Source & Attribution

- **Title**: *Convex Safety Filtering via Spectral Selection for Nonconvex Safe Sets*
- **Author(s)**: Juan Augusto Paredes Salazar, James Usevitch, Ankit Goel
- **Copyright**: Copyright © 2026 Juan Augusto Paredes Salazar, James Usevitch, Ankit Goel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12324 (`arXiv:2610.12324v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions and theorems are formalized inside `namespace Papers.arxiv_2610_12324` and
  verified in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 2 (`spectralFilter_main`) assumes pointwise feasibility of the spectral safety filter
  constraint on $\mathbb{R}^n$, matching the standing feasibility hypothesis of Theorem 2 in
  `arXiv:2610.12324v1`.
- For Section V (`SimulationSetup.lean`), the formalization covers the discrete-time planar
  double-integrator dynamics, buffered pentagon and spectrahedron obstacle barrier matrices,
  conjunction forward invariance, the tangential-motion full-matrix filter comparison, and joint
  initial-state safety and feasibility witnesses. Empirical MATLAB/`lsqlin`/`MOSEK` runtime
  timings (`Table I`) and trajectory simulation plots (`Fig. 2`, `Fig. 3`) are numerical
  experiments rather than formal mathematical claims.

## Module Map

| Module | Source Section | Key Definitions & Theorems |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.12324.lean` | Overview | Root module re-exporting all formalization leaves |
| `Papers/arxiv-2610.12324/Preliminaries.lean` | Section II | `Matrix.IsOrthonormalCols`, `weyl_eigenvaluesInc_add`, `eigenvaluesInc_mono_of_le`, `cauchy_interlacing_orthonormal`, `IsMatrixConcave`, `isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn`, `IsMatrixConcave.comp_affine`, `IsMatrixConcave.transpose_mul_mul`, `IsMatrixConcave.convex_superlevel`, `controlAffineStep`, `IsForwardInvariant`, `IsSafeSubsetFunction`, `IsSDTEMCBF`, `sdte_mcbf_forward_invariant` |
| `Papers/arxiv-2610.12324/Obstacles.lean` | Section III | `polytopeObstacle`, `polytopeBarrierMatrix`, `polytopeSafeSet_eq_iUnion`, `spectrahedronObstacle`, `spectrahedronBarrierMatrix`, `not_posDef_spectrahedronMatrix_iff`, `spectrahedronSafeSet_eq_iUnion`, `lambda_min_concave_and_safe_set`, `unionBarrierMatrix`, `unionSafeSet_eq` |
| `Papers/arxiv-2610.12324/SpectralSelection.lean` | Section IV.A–B | `disjunctiveSafeSet`, `disjunctiveSafeSet_eq_iUnion`, `convex_orthonormalCompression_superlevel`, `topEigenvectors`, `selectedEigenvectors`, `selectedEigenvalueDiag`, `spectralSafeSubsetFn`, `spectralSafeSubsetFn_isSafeSubsetFunction`, `spectralFilterAdmissibleSet`, `convex_spectralFilterAdmissibleSet`, `convexOn_spectralFilterObjective`, `spectralFilter_forward_invariant`, `spectralFilter_eigenvalue_geometric_bound`, `spectralFilter_main` |
| `Papers/arxiv-2610.12324/Comparison.lean` | Section IV.C–D | `fullMatrixAdmissibleSet`, `convex_fullMatrixAdmissibleSet`, `fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`, `fullMatrix_eigenvalue_geometric_bound`, `fullMatrix_forward_invariant`, `leadingEigenvector`, `scalarFilterAdmissibleSet`, `spectralFilterAdmissibleSet_last_eq_scalarFilterAdmissibleSet`, `scalarFilterAdmissibleSet_polytope_eq_of_unique_max`, `spectrahedron_scalar_constraint_affine`, `scalarFilterAdmissibleSet_union_eq_lmi_of_unique_max` |
| `Papers/arxiv-2610.12324/SimulationSetup.lean` | Section V | `doubleIntegratorA`, `doubleIntegratorB`, `positionExtractMatrix`, `simBufferedSpectrahedronBarrier`, `simBufferedPolytopeBarrier`, `conjunction_disjunctiveSafeSet_forward_invariant`, `simModifiedFullMatrixAdmissibleSet`, `simModifiedFullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`, `simInitState_joint_pentagon_spectrahedron_safe_and_invariant`, `simSpecCenter_ne_shiftedCenter` |

## Statement Notes

See `## Formalization Notes` for a coordinate-center discrepancy in the
Section V.A spectrahedron specification (`arXiv:2610.12324v1`).
