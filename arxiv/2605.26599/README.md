# Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from Algorithmic Perspective (`arXiv:2605.26599v2`)

Lean 4 (`v4.36.0`) formalization of **Ruiyi Zhan, Dajun Huang, Lu Shi, and Shaoshuai Zhang**, *"Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from Algorithmic Perspective"*, `arXiv:2605.26599v2` (`CC BY 4.0`).

All theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from Algorithmic Perspective*
- **Author(s)**: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai Zhang
- **Copyright**: Copyright © 2026 Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26599 (`arXiv:2605.26599v2`); arXiv cs.DC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2605.26599v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundary

This formalization covers all mathematical definitions, algebraic invariants, rounding and compact-delta bounds, WPROD product bounds, conditioned tree error propagation, pass-count work models, balanced-tree square sums and `O(n log n)` asymptotics, and LAPACK workspace query comparisons in `arXiv:2605.26599v2` inside `namespace Papers.arxiv_2605_26599`:

1. **Boundary-Row State, Selected-Row Algebra & Algorithm 1 (`Defs.lean`, `RowSelectionAndSplit.lean`, `AlgebraicCorrectness.lean`)**:
   - First/last row extractors `blo` and `bhi`, boundary state `BoundaryState`, signed/permuted state `signedPermBoundaryState`, Frobenius norm/distance `boundaryStateNorm` and `boundaryStateDist`, and selected-row operator `rowSelect`.
   - Rank-one D&C split `dcSplitMatrix` and diagonal-plus-rank-one secular problem `SecularProblem` / `secularMatrix` / `secularEigenvalues` / `secularFun` / `secularEigenvector`.
   - Boundary sufficiency (`boundary_sufficiency`), orthogonal reduction (`dcSplit_orthogonal_reduction`), local boundary recurrence (`boundaryStateOf_blockDiag_mul`), active secular eigenpair identity (`secularMatrix_mulVec_secularEigenvector`), selected-row matrix multiplication (`rowSelect_mul`), and commutation with column permutations and `Matrix.givensMatrix` rotations (`rowSelect_mul_permMatrix`, `rowSelect_mul_givensMatrix`, `signedPermBoundaryState_eq_boundaryStateOf_mul`).
   - Inductive merge trees `MergeTree`, shared local eigensolver interface `MergeSolver`, conventional full-matrix D&C `convDC`, Boundary-Row D&C `brDC`, top-level eigenvalue driver `brDCEigenvalues`, tree-level algebraic equivalence (`brDC_spec`, `brDC_secularProblem_eq`), root eigenvalue equivalence (`brDCEigenvalues_eq_convDC`), and spectral diagonalization (`brDCEigenvalues_spectral_correct`) instantiated unconditionally on `canonicalMergeSolver` (`canonical_brDCEigenvalues_spectral_correct`).
2. **Conditioned Error Propagation & Balanced-Tree Recurrences (`ErrorPropagation.lean`)**:
   - Exact concatenation norm identity `norm_sq_concatLp`, secular-vector concatenation bound `secular_vec_concat_bound`, and secular-problem perturbation bound `secularProblemDist_concat_bound`.
   - Recursive tree error envelope `treeErrorBound`, conditioned boundary-error propagation scoped to subtrees of the merge tree (`conditional_boundary_error_propagation`, `internal_secular_vec_error_of_propagation`), unconditional Weyl perturbation bound (`norm_secularEigenvalues_sub_le_dist`), and root values-only error decompositions (`root_values_only_error_decomposition`, `root_values_only_error_of_lipschitz`, `root_values_only_error_unconditional`).
   - Loose and sharp balanced-tree recurrences (`looseErrorRec_eq`, `sharpErrorRec_eq`, `sharpErrorRec_le_looseErrorRec`) and normalized forward/backward accuracy metrics (`fwdRelErr`, `bwdRelErr`, `bwdRelErr_le_fwdRelErr`, `bwdRelErr_le_fwdRelErr_of_hermitian`).
3. **Compact Delta Reconstruction, Selected-Row Rounding & WPROD Chains (`RoundingAndDelta.lean`)**:
   - Exact denominator shifts `exactDelta`, set and index-list compact reconstructions (`compact_delta_correctness`, `compact_delta_list_correctness`), pointwise-to-`ℓ²` vector bound (`pointwise_delta_error_to_l2`), and far-entry rounding bounds (`far_entry_abs_rounding_bound`, `far_entry_abs_rounding_bound_of_floatRound`, `far_entry_rel_rounding_bound`).
   - Dot-product forward error model `DotProductErrorModel`, Higham's `FloatingPoint.gamma` bound `seq_gamma_bound`, instantiation via `FloatingPoint.flDot` (`seq_flDot_satisfies_error_model`), and selected-row Frobenius norm error bounds (`selected_row_frobenius_bound`, `selected_row_dot_product_bound`).
   - WPROD multiplicative perturbation identity (`wprod_perturbed_eq`), sharp product bound (`wprod_abs_theta_le`), and identity `gammaPM_eq_of_le_one`.
4. **Pass-Count Complexity & LAPACK Workspace Bounds (`Complexity.lean`)**:
   - Single-merge pass-count models `lazyMergeCost`, `brNonrootMergeCost`, and `brRootMergeCost`, arbitrary-tree work savings `lazyMergeWork_sub_brRootWork`, and per-level linear boundary storage `boundaryState_level_storage_le`.
   - Exact finite-height balanced binary tree square sums (`balancedMergeTree_internalSquareSum`, `balancedMergeTree_nonrootSquareSum`), leading tree work savings (`balanced_tree_work_savings`), and `O(n log n)` remainder asymptotics (`balanced_tree_work_asymptotics`).
   - Explicit LAPACK `DLAED0(ICOMPQ=0)` vs. `DLAED0_BR` real and integer workspace comparisons (`brRealWorkspace_lt_dlaed0`, `dlaed0RealWorkspace_gap_ge`, `brIntWorkspace_lt_dlaed0`, `brRealWorkspace_isBigO`, `brIntWorkspace_isBigO`).
5. **Constructive Non-Vacuity Witnesses (`Witnesses.lean`)**:
   - Complete `4 × 4` (`witnessTree`) and height-2 `8 × 8` (`witnessTree8`) symmetric tridiagonal D&C instantiations verifying `Matrix.IsTridiagonal`, `Matrix.IsHermitian`, orthogonal reduction, `canonicalMergeSolver`, multi-level boundary-row propagation in `brDC`, and `brDCEigenvalues`, together with strictly positive perturbation witnesses for tree-error propagation and root error decomposition, plus compact-delta, floating-point, WPROD, and `N = 65,536` workspace witnesses.

Empirical hardware benchmark timings on CPU/GPU (Tables 2–4 of the paper) and low-level IEEE-754 secular root-finder internals are outside formal theorem scope; local secular-solver error and conditioning enter explicitly as hypothesis bounds in the conditioned propagation theorems.

## Module Layout

- [Papers/arxiv_2605_26599.lean](Papers/arxiv_2605_26599/): Umbrella export module.
- [Defs.lean](Papers/arxiv_2605_26599/Defs.lean): Boundary rows, boundary state, row selection, rank-one D&C split, secular problems, merge trees, compact delta representations, and WPROD growth functions.
- [RowSelectionAndSplit.lean](Papers/arxiv_2605_26599/RowSelectionAndSplit.lean): Selected-row multiplication, column permutation and Givens rotation commutation, block-diagonal orthogonal matrices, local boundary recurrence, boundary sufficiency, orthogonal split reduction, and active secular eigenpair identity.
- [AlgebraicCorrectness.lean](Papers/arxiv_2605_26599/AlgebraicCorrectness.lean): Algorithm 1 (`brDC`), conventional D&C (`convDC`), tree-level algebraic equivalence, and canonical spectral correctness.
- [ErrorPropagation.lean](Papers/arxiv_2605_26599/ErrorPropagation.lean): Concatenation norm bounds, tree-level conditioned boundary-error propagation, Weyl secular eigenvalue perturbation, root values-only error decomposition, balanced-tree error recurrences, and normalized accuracy metrics.
- [RoundingAndDelta.lean](Papers/arxiv_2605_26599/RoundingAndDelta.lean): Compact delta correctness and rounding bounds, `FloatingPoint.gamma` and selected-row Frobenius error bounds, and WPROD product chain bounds.
- [Complexity.lean](Papers/arxiv_2605_26599/Complexity.lean): Pass-count work models, balanced binary merge tree square sums and `O(n log n)` asymptotics, linear levelwise boundary storage, and LAPACK `DLAED0` vs. `DLAED0_BR` workspace dominance.
- [Witnesses.lean](Papers/arxiv_2605_26599/Witnesses.lean): Concrete `4 × 4` and height-2 `8 × 8` symmetric tridiagonal D&C instantiations and strictly positive perturbation / numerical parameter witnesses.

## Formalization Notes

None.
