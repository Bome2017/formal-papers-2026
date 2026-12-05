# Correcting Stochastic Update Bias in Preconditioned Language Model Optimizers

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Correcting Stochastic Update Bias in Preconditioned Language Model Optimizers*
- **Author(s)**: Nikhil Nayak, Julia White, Urchade Zaratiana, Kelton Zhang, Henrijs Princis, Dhruv Atreja, Henry Fawcett, Matthew Thomas, George Hurn-Maloney, Ash Lewis
- **Copyright**: Copyright © 2026 Nikhil Nayak, Julia White, Urchade Zaratiana, Kelton Zhang, Henrijs Princis, Dhruv Atreja, Henry Fawcett, Matthew Thomas, George Hurn-Maloney, Ash Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20756 (`arXiv:2605.20756v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all mathematical definitions, derivations, algorithms, convergence theorems, and optimizer instantiations in `arXiv:2605.20756v1` (Sections 2–5 and Appendices A, B, and D) inside `namespace Papers.arxiv_2605_20756` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms, external megatheorems, or open-conjecture assumptions.

Sections 6–8 and Appendices C, E, and G report empirical Qwen2.5-0.5B pretraining and instruction-tuning measurements rather than mathematical claims and fall outside the mathematical formalization.

## Module Map

- `Papers/arxiv_2605_20756.lean` — Root library file re-exporting all modules of the formalization.
- `Papers/arxiv_2605_20756/Defs.lean` — Core definitions: batch and microbatch averages, preconditioned updates, conditional update bias and variance, coupling and inverse biases, second-order delta-method inverse and inverse-root corrections, jackknife correction, spectral preconditioner bounds (`OperatorSpectralBounds`), and Assumptions 1–2 (`PrecondOptAssump`, `PLCondition`).
- `Papers/arxiv_2605_20756/BiasDecomposition.lean` — Finite-sample bias decomposition and cross-fitting factorization (scalar, elementwise matrix, and `EuclideanSpace` operator forms), strict Jensen upward bias, exact 1st–4th derivatives, $O(m^{-1})$ vs. $O(m^{-3/2})$ / $O(m^{-2})$ delta-method inverse and inverse-root reduction rates (Theorem 1 and Appendices B.1–B.2), Shampoo eigenbasis rotation error bounds, and $O(m^{-2})$ jackknife cancellation.
- `Papers/arxiv_2605_20756/Convergence.lean` — Spectral norm and matrix-inverse bridges, step-size descent lemmas, measurable filtration/L² proofs, Theorem 2 (`nonconvex_stationarity_bound`), Theorem 3 (`pl_linear_convergence`), Corollary 1 (`bc_better_contraction`, `bc_better_neighborhood`, `bc_better_convergence`), and a joint non-vacuity witness (`exists_precondOptAssump_pl_nonconvex`) instantiating `PrecondOptAssump` and `PLCondition` on a nonconvex Polyak–Łojasiewicz objective.
- `Papers/arxiv_2605_20756/Optimizers.lean` — Algorithm 1 (`bcPrecondDiagStep`, `bcPrecondMatStep`), global L2 and Frobenius norm clipping, decoupled weight decay, and exact four-way ablations (`std`, `cf`, `inv`, `full`) and step rules for AdamW (including leave-one-out fold equivalence and LOO+Jensen), Sophia-G (including the clip-sign identity and lazy $K$-step schedule), and Shampoo ($\alpha = 1/4$ inverse-root correction, EMA/cumulative PSD and PosDef invariants, and spectral clipping).
- `## Formalization Notes` — Formalization notes record (`None.`).

## Source Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Section 2.3 (`sec:problem-setup`), Eq. (5) (`eq:not-unbiased`) | `batchAvg`, `condUpdateBias`, `exists_twoPoint_sameBatch_vs_crossfit_bias` |
| Section 3.1 (`sec:coupling-bias`), Eq. (7) (`eq:coupling-bias`) | `couplingBiasScalar`, `couplingBiasMat`, `couplingBiasScalar_ae_eq_condCov`, `exists_condIndepFun_couplingBias_eq_and_ne` |
| Section 3.2 (`sec:inverse-bias`), Eq. (8)–(9) (`eq:inverse-bias`, `eq:jensen-inverse-bias`) | `inverseBiasMat`, `invDamped_lt_integral_of_variance_pos`, `invRootDamped_lt_integral_of_variance_pos`, `exists_twoPoint_invDamped_bias_strict` |
| Section 4.1 (`eq:crossfit-update`) | `condUpdateBias_scalar_crossfit_ae_eq`, `condUpdateBias_matrix_crossfit_ae_eq`, `integral_mul_sub_eq_of_indepFun`, `integral_mulVec_sub_eq_of_indepFun`, `integral_toEuclideanCLM_sub_eq_of_indepFun` |
| Section 4.2.1 (`eq:diag-correction`, `eq:variance-of-mean-estimator`) | `invDamped`, `invDampedDeriv2`, `diagCorrectedInv`, `diagCorrectedInvClipped`, `diagCorrectedInvVec` |
| Section 4.2.2 (`app:jackknife-correction`, `eq:jackknife`) | `looMicrobatchMean`, `jackknifeInvCorrected`, `integral_jackknifeInvCorrected_sub_eq_of_second_order_bias`, `norm_integral_jackknifeInvCorrected_sub_le_of_second_order_bias`, `integral_jackknifeInvCorrected_matrixInv_sub_eq` |
| Section 4.2.3 & Appendix B.2 (`app:inverse-root-proof`, `eq:invroot-correction`) | `invRootDamped`, `invRootDampedDeriv2`, `projMicrobatchDiag`, `matrixInvRootEig`, `matrixCorrectedInvRoot`, `matrixCorrectedInvRoot_sub_population_eq`, `l2_opNorm_basis_rotation_error_le`, `frobenius_norm_basis_rotation_error_le`, `l2_opNorm_matrixCorrectedInvRoot_sub_le` |
| Algorithm 1 (`alg:bc-step`) | `bcPrecondDiagStep`, `bcPrecondMatStep` |
| Theorem 1 (`thm:bias-reduction`) & Appendix B.1 (`app:delta-method-inverse`) | `abs_inv_cube_sub_le`, `abs_inv_cube_sub_linear_le`, `abs_integral_inv_sampleMean_sub_le`, `abs_integral_diagCorrectedInv_sub_le`, `abs_integral_diagCorrectedInv_sub_le_of_bounded`, `thm_bias_reduction_diagonal_integral`, `thm_bias_reduction_diagonal_cond`, `thm_bias_reduction_aligned_matrix_integral`, `thm_bias_reduction_aligned_matrix_cond` |
| Assumptions 1 & 2 (`ass:smooth`, `ass:pl`) | `OperatorSpectralBounds`, `PrecondOptAssump`, `PLCondition` |
| Theorem 2 (`thm:nonconvex`) & Appendix B.3 | `cBias`, `cBias_ge_half`, `condExp_f_succ_ae_le`, `nonconvex_stationarity_bound`, `nonconvex_stationarity_bound_const` |
| Theorem 3 (`thm:pl`) & Appendix B.3 | `condExp_sub_fStar_succ_ae_le`, `pl_linear_convergence`, `pl_linear_convergence_const` |
| Corollary 1 (`cor:bc-better`) | `bc_better_contraction`, `bc_better_neighborhood`, `bc_better_convergence` |
| Appendix A & D.2 (`app:adamw-implementation`) | `adamW_std`, `adamW_cf`, `adamW_inv`, `adamW_full`, `adamWStep`, `looFoldGrad`, `looFoldGrad_eq_looMicrobatchMean`, `microbatchMean_looFoldGrad`, `adamW_loo`, `adamW_looJensen`, `clampSameSign` |
| Appendix A & D.3 (`app:sophia-implementation`) | `clipInterval`, `sophia_clip_eq_sign_mul_min`, `sophiaLazyHessian`, `sophiaLazyInvDenom`, `sophiaCorrectedInv`, `sophiaG_std`, `sophiaG_cf`, `sophiaG_inv`, `sophiaG_full`, `sophiaGStep` |
| Appendix A & D.4 (`app:shampoo-implementation`) | `ShampooSchedule`, `shampooUpdateMat`, `shampooDamped_posDef`, `half_invRootDampedDeriv2_quarter`, `matrixInvRootEig_quarter`, `shampoo_std`, `shampoo_cf`, `shampoo_inv`, `shampoo_full`, `shampooStep` |
