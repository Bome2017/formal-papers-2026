# GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding (`arXiv:2607.27042`)

Complete, `sorry`-free Lean 4 formalization of Jiale Chen, Torsten Hoefler, and Dan Alistarh,
*GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding* (`arXiv:2607.27042v1`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding*
- **Author(s)**: Jiale Chen, Torsten Hoefler, Dan Alistarh
- **Copyright**: Copyright © 2026 Jiale Chen, Torsten Hoefler, Dan Alistarh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27042 (`arXiv:2607.27042v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) — applies to the Lean 4 formalization code and documentation.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_27042.Defs` | Unit lower triangular matrices (`IsUnitLowerTriangular`), column-major vectorization (`colMajorVec`, `kronColMajor`), Gram matrices and LDL feedback factors (`rowFeedback`, `colFeedback`), 1D adaptive rounding (`alg1D`, `adaptiveRound1DByOrder`), `DependsOn`, `IsAdmissibleOrder`, `antiDiag`. |
| `Papers.arxiv_2607_27042.Algorithms` | State transitions for Algorithms 2–6 (`algDense`, `algParallel`, `gptq2dOfBases`, `algBlocked`, `algNested`, `algImplicit`) and the symmetric right-buffer mirror (`algImplicitRight`). |
| `Papers.arxiv_2607_27042.KroneckerLDL` | Two-sided Frobenius objective identity (Eq. (9)), LDL uniqueness (`ldl_unique`), Kronecker LDL factorization (Eq. (10)), rank-one update support (Eq. (13)), and anti-diagonal independence / write-disjointness. |
| `Papers.arxiv_2607_27042.OrderInvariance` | Implicit 1D feedback (Eq. (5)), **Theorem 1** (`order_invariance`), canonical anti-diagonal permutation (`antiDiagPerm`), and anti-diagonal admissibility for `Uᵀ ⊗ L`. |
| `Papers.arxiv_2607_27042.Equivalence` | **Theorem 2** (`trajectory_equivalence`), basis-matrix end-to-end equivalence (`gptq2dOfBases_equiv`), state-for-state equivalence of Blocked GPTQ-2D (`algBlocked_eq_algParallel`), equivalence of `algNested`, `algImplicit`, and `algImplicitRight`, one-sided reduction (`B = I`), and transpose symmetry. |
| `Papers.arxiv_2607_27042.SkewAndComplexity` | Padded skew layout (Section 5: bounds, injectivity, strides `1`, `r`, `r + 1`, overhang safety, `Θ((max m n)²)` storage), exact feedback operation counts (Table 1, including `blockedWork_eq_gptq2dWork`), and `3 × 3` non-vacuity witness (`main_theorems_nonvacuous`). |
| `Papers.arxiv_2607_27042` | Top-level umbrella re-exporting all six submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2607_27042` (source files under `Papers/arxiv_2607_27042/`).

| Paper item (`arXiv:2607.27042v1`) | Lean declaration(s) |
| :--- | :--- |
| Algorithm 1 & Eq. (5) | `alg1D`, `alg1D_y_eq_feedback`, `adaptiveRound1DByOrder_y_eq_feedback` |
| Two-sided objective Eqs. (1), (7)–(9) | `kronColMajor_mulVec_colMajorVec`, `frobenius_norm_sq_eq_kron_l2_sq`, `frobenius_norm_sq_eq_kron_quadForm`, `frobenius_norm_sq_eq_colMajor_quadForm` |
| Kronecker LDL Eq. (10) | `ldl_unique`, `kronColMajor_isUnitLowerTriangular`, `kronColMajor_ldl_eq` |
| Implicit feedback & rank-one update Eqs. (11), (13), (14) | `vec_feedback_eq`, `rankOneUpdate_eq`, `rankOneUpdate_support`, `antiDiag_independent`, `antiDiag_col_unique`, `antiDiag_row_unique` |
| **Theorem 1** (Order invariance) | `order_invariance`, `order_invariance_pair`, `isAdmissibleOrder_refl`, `isAdmissibleOrder_antiDiagPerm` |
| Algorithm 2 (Direct anti-diagonal dense updates) | `algDense`, `algDenseRun_invariant`, `algDense_equiv_alg1D` |
| Algorithm 3 (GPTQ-2D) | `algParallel`, `gptq2dOfBases`, `algParallelRun_invariant`, `algParallel_equiv_alg1D` |
| **Theorem 2** (Trajectory equivalence) | `trajectory_equivalence`, `algParallel_Z_eq_algDense_Z`, `gptq2dOfBases_equiv` |
| Algorithm 4 (Blocked GPTQ-2D) | `algBlocked`, `algBlockedBlock_eq_algParallelRun`, `algBlocked_eq_algParallel`, `algBlocked_equiv_alg1D` |
| Algorithm 5 (Nested column-major, Appendix A) | `algNested`, `algNestedPrefix_invariant`, `algNested_equiv_alg1D`, `algNested_Z_eq_algParallel_Z` |
| Algorithm 6 (Implicit-`Y` & right-buffer mirror `D = E U`, Appendix B) | `algImplicit`, `algImplicit_equiv_alg1D`, `algImplicitRight`, `algImplicitRight_equiv_alg1D` |
| One-sided GPTQ reduction (`B = I`, Section 1) & transpose symmetry (Section 5) | `algParallel_one_right_col`, `gptq2dOfBases_one_right_col`, `algParallel_transpose`, `gptq2dOfBases_transpose` |
| Padded Skew Layout (Section 5, Figure 2) | `skewIndex`, `skewIndex_lt`, `skewIndex_injective`, `skewIndex_antiDiag_step`, `skewIndex_col_step`, `skewIndex_row_step`, `skewExtendedCol_lt`, `skewTotalCells_bounds` |
| Complexity counts & Table 1 | `four_mul_denseWork`, `denseWork_bounds`, `two_mul_gptq2dWork`, `gptq2dWork_le`, `blockedWork_eq_gptq2dWork`, `two_mul_nestedWork`, `nestedWork_le`, `two_mul_implicitWork`, `implicitWork_le`, `antiDiagDepth_le` |
| Joint non-vacuity witness (`3 × 3`, non-diagonal bases, `antiDiagPerm 3 3 ≠ 1`) | `main_theorems_nonvacuous` |

## Upstream Reuse

This formalization directly reuses canonical upstream carriers and theorems from `Mathlib` and `TauCeti`:

- `Matrix.vec`, `Matrix.kronecker_mulVec_vec` (`Mathlib.LinearAlgebra.Matrix.Vec`)
- `Matrix.kronecker`, `Matrix.mul_kronecker_mul`, `Matrix.kroneckerMap_transpose` (`Mathlib.LinearAlgebra.Matrix.Kronecker`)
- `Matrix.Norms.Frobenius`, `Matrix.frobenius_norm_def` (`Mathlib.Analysis.Matrix.Normed`)
- `Matrix.PosDef.kronecker`, `Matrix.PosDef.conjTranspose_mul_self`, `Matrix.PosDef.mul_conjTranspose_self`, `Matrix.PosDef.inv` (`Mathlib.Analysis.Matrix.Order`, `Mathlib.LinearAlgebra.Matrix.PosDef`)
- `LDL.lower`, `LDL.diag`, `LDL.diagEntries`, `LDL.lower_conj_diag`, `LDL.isLowerTriangular_lower` (`Mathlib.Analysis.Matrix.LDL`) and `LDL.lower_apply_diag`, `LDL.diagEntries_pos` (`TauCeti.Analysis.Matrix.LDL`)
- `Matrix.IsUpperUnitriangular` and its algebra/inverse API (`TauCeti.LinearAlgebra.Matrix.Triangular`)
- `finProdFinEquiv` (`Mathlib.Logic.Equiv.Fin.Basic`), `round` / `abs_sub_round` (`Mathlib.Algebra.Order.Round`), `Tuple.sort` (`Mathlib.Data.Fin.Tuple.Sort`).

## Formalization Notes

- **Zero-based indexing:** Matrix dimensions are modeled via `Fin m × Fin n` (`0 ≤ i < m`, `0 ≤ j < n`), corresponding to 1-indexed `{1, ..., m} × {1, ..., n}` in the paper. Anti-diagonal indices `s = i + j ∈ {0, ..., m + n - 2}` correspond to 1-indexed `s + 2 ∈ {2, ..., m + n}`, and the padded skew column `(m - 1) + j` matches Figure 2.
- **Deterministic rounding operator:** Theorems 1 and 2 (`order_invariance`, `trajectory_equivalence`) and all algorithm equivalences hold for an arbitrary deterministic rounding map `rnd : ℝ → ℤ`, strictly generalizing every deterministic tie-breaking rule for nearest-integer rounding (`IsNearestIntRounding`, witnessed by Mathlib's `round` in `isNearestIntRounding_round`).
- **Positive block width:** In Algorithm 4, the block width `w` is explicitly required to satisfy `0 < w` so that the anti-diagonal blocks `[b * w, min (b * w + w - 1) (m + n - 2)]` partition `{0, ..., m + n - 2}`.
- **Source consistency:** All compiled definitions, equations, theorems, and algorithmic claims in `arXiv:2607.27042v1` were verified without discrepancies.
