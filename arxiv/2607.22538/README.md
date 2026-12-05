# Formalization of `arXiv:2607.22538`

Formalization in Lean 4 (`v4.36.0`, `module` system) of Donghan Wu and Pengcheng Xie, *Low-Rank KKT Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free Optimization*.

## Formalization Notes

Recorded strictly against the compiled LaTeX source `main.tex` (`arXiv:2607.22538v1`, submitted `2026-04-21`, updated `2026-07-28`).

### 1. Vector `w` in Section 3.2 Rank-2 Updating Formula

- **Source location**: `main.tex`, Section 3.2 ("Rank-2 Updating Mechanism"), Eq. (6) (lines 160–168), following Section 3.1 Eq. (5) (lines 150–155).
- **Note**: Eq. (5) defines $\boldsymbol{w}$ as the perturbation vector $\boldsymbol{w}_{\Delta}$ equal to the $k$-th column of $\Delta\boldsymbol{W} = \boldsymbol{W}_{\text{new}} - \boldsymbol{W}$ with its $k$-th diagonal entry halved ($\Delta\boldsymbol{W} = \boldsymbol{e}_k \boldsymbol{w}_{\Delta}^\top + \boldsymbol{w}_{\Delta} \boldsymbol{e}_k^\top$). Section 3.2 then writes:
  > *Given the explicit Rank-2 decomposition $\Delta\boldsymbol{W} = \boldsymbol{e}_k \boldsymbol{w}^\top + \boldsymbol{w} \boldsymbol{e}_k^\top$ established above, the new inverse matrix $\boldsymbol{H}_{\text{new}} = (\boldsymbol{W} + \Delta\boldsymbol{W})^{-1}$ can be analytically updated ...*

  and displays Powell's Rank-2 formula Eq. (6) using $\boldsymbol{w}$ in $\alpha = \boldsymbol{e}_k^\top \boldsymbol{H} \boldsymbol{e}_k$, $\beta = (\boldsymbol{e}_k - \boldsymbol{H}\boldsymbol{w})^\top \boldsymbol{w}$, $\tau = \boldsymbol{e}_k^\top \boldsymbol{H}\boldsymbol{w}$, and $\sigma = \alpha\beta + \tau^2$. However, Powell's column-replacement identity requires $\boldsymbol{w}$ to be the $k$-th column $\boldsymbol{w}_{\mathrm{col}} = \boldsymbol{W}_{\text{new}} \boldsymbol{e}_k$ of the **new** matrix $\boldsymbol{W}_{\text{new}}$, not the perturbation vector $\boldsymbol{w}_{\Delta}$ from Eq. (5) (Algorithm 1 lines 185 and 196 in Section 4 reflect the intended new-column meaning by extracting the updated coordinates into $\boldsymbol{w}$). When $\boldsymbol{w}_{\Delta}$ is inserted directly into Eq. (6), the resulting matrix generally fails to invert $\boldsymbol{W}_{\text{new}}$, even under poisedness and $\sigma \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2607_22538.rank2UpdateCol_eq_pertVec_mismatch_counterexample` in [`LowRankFlipping.lean`](Papers/arxiv_2607_22538/LowRankFlipping.lean). On the poised $n = 2, m = 4$ interpolation set `poisedPts4` (`(0,0), (1,0), (0,1), (1,2)`, satisfying $n + 2 \le m \le \frac{1}{2}(n+1)(n+2)$ and `IsUnit (kktMatrix poisedPts4)`) with flip axis $t = 0$ ($k = m + 1 + t = 5$), both `W = kktMatrix poisedPts4` and `W_new = kktMatrix (flipCoord poisedPts4 0)` are symmetric and invertible. Plugging `w_Δ = flipPerturbVec poisedPts4 0` into Eq. (6) yields denominator `rank2PowSigma W⁻¹ k w_Δ = 4 ≠ 0`, yet entry `(5, 5)` of `rank2UpdateCol W⁻¹ k w_Δ` equals `-1 / 8` whereas `W_new⁻¹ 5 5 = -1 / 2`, so `rank2UpdateCol W⁻¹ k w_Δ ≠ W_new⁻¹` and `W_new * rank2UpdateCol W⁻¹ k w_Δ ≠ 1`.
- **Amended statements in Lean**:
  1. Using the updated column `w_col = W_new *ᵥ e_k` in Powell's formula (`rank2UpdateCol`): `rank2UpdateCol_eq_inv_of_sigma_ne_zero`, `rank2UpdateCol_eq_inv_of_isUnit`, and `rank2UpdateCol_flipCoord_eq` (where `rank2PowSigma W⁻¹ k w_col = 1` automatically for coordinate-axis flips).
  2. Evaluating directly on any symmetric perturbation vector `u` satisfying `ΔW = e_k uᵀ + u e_kᵀ` (`u = w_Δ`) via the exact $2 \times 2$ Sherman–Morrison–Woodbury update `rank2UpdatePerturb` with denominator `δ = (1 + e_kᵀ H u)² - (e_kᵀ H e_k)(uᵀ H u)`: `rank2UpdatePerturb_eq_inv`.

## Source & Attribution

- **Title**: *Low-Rank KKT Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free Optimization*
- **Author(s)**: Donghan Wu, Pengcheng Xie
- **Copyright**: Copyright © 2026 Donghan Wu, Pengcheng Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22538 (`arXiv:2607.22538`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2607.22538v1` (submitted `2026-04-21`, updated `2026-07-28`; compiled from `main.tex`).
- **Formalized coverage**:
  - **Section 2 (Least Norm Model)**: Underdetermined quadratic interpolation models on `EuclideanSpace ℝ (Fin n)`, analytic gradients and Hessians, the symmetric KKT block system (Eq. (3)), Frobenius orthogonality, least-Frobenius-norm optimality (Eq. (1), Eq. (2)), uniqueness, and concrete poised witnesses in `ℝ²` (`m = 4` and `m = 5`).
  - **Section 3 (Low-Rank Updates of KKT System)**: Single-point replacement and coordinate-axis flipping rank-2 perturbations, geometry-matrix invariance (Theorem 1) and discriminant-based exclusion of the alternative shift branch (Eq. (4)), the explicit Rank-2 perturbation decomposition (Eq. (5)), conjugation by diagonal sign-flip involutions, Powell's column-replacement Rank-2 inverse formula (Eq. (6)), exact `2 × 2` Sherman–Morrison–Woodbury perturbation update, and a concrete counterexample for the vector `w` discrepancy noted in `## Formalization Notes`.
  - **Section 4 (Algorithm)**: Sample cardinality (`2n + 1`), initial radius `Δ₀ = max 1 ‖x₀‖_∞`, safeguarded Steihaug–Toint truncated conjugate gradient (TCG) subproblem bridge, piecewise `(γ, η₁, η₂)` trust-region radius update, parallel worker flip/update, inner trust-region loop, global synchronization (Algorithm 1, Figure 1), monotonicity of best observed objective values, KKT invertibility preservation, and an end-to-end 2D `P = 2` execution witness.
  - **Section 5 (Numerical Experiments)**: Benchmark configuration constants (53 Moré–Wild problems, 10 variations, 530 total instances, `n ∈ [2, 12]`, `τ ∈ {10⁻¹, 10⁻², 10⁻³, 10⁻⁴}`, `P ∈ {2, 4, 8}`), normalized accuracy reduction (Eq. (7)), Moré–Wild data profiles (Figure 2), Dolan–Moré performance profiles, monotonicity properties, and a concrete `Fin 3 × Fin 2` profile witness.
- **Out of scope / uncompiled source**: Empirical wall-clock benchmark runs over the 530 Moré–Wild instances on Windows hardware (`main.tex` lines 290–310) lie outside formal theorem proving. Commented-out passages in `main.tex` (e.g., draft outline lines 77, Rosenbrock figure lines 207–216, performance-profile figure lines 312–326, and concluding draft lines 333–337) are uncompiled and excluded.

## Formalization Conventions & Guards

- **Matrix transpose convention in Eq. (3)**: `main.tex` (line 119) informally writes `X = (1, x₁, ..., xₘ)ᵀ` while placing `Xᵀ` in the upper-right `m × (n + 1)` block and `X` in the lower-left `(n + 1) × m` block against a `(n + 1) × (n + 1)` zero block. Accordingly, `coordMatrix pts` has type `Matrix (Fin (n + 1)) (Fin m) ℝ` (`(coordMatrix pts)ᵀ` is `m × (n + 1)`), matching the block dimensions of `kktMatrix` and the index `k = m + 1 + t` (`Fin.natAdd m t.succ`).
- **Explicit nondegeneracy guards**: Matrix inversion (`IsUnit (kktMatrix pts)`), nonvanishing Powell denominator (`rank2PowSigma H k w ≠ 0`), positive predicted quadratic decrease (`0 < Q_old - Q_new` in `trRatio`), and initial improvement (`fBest < f0` in `fAcc`/`solvesByAcc`) are stated explicitly to guard totalized real division and matrix inverses.

## Module & Declaration Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella module | [`Papers.arxiv_2607_22538`](Papers/arxiv_2607_22538/) | Re-exports all three submodules |
| §2.1–§2.2, Eq. (1), Eq. (2), Eq. (3) | [`LeastNormModel.lean`](Papers/arxiv_2607_22538/LeastNormModel.lean) | `evalQuad`, `gradient_evalQuad`, `gradHessian_evalQuad`, `frobNormSq`, `geomMatrix`, `coordMatrix`, `kktMatrix`, `kktHessian`, `diffQuad`, `kkt_mulVec_eq_iff`, `kkt_inv_mulVec_solves`, `frobNormSq_pythagoras_of_kkt`, `kkt_minimizes_frobNormSq`, `kkt_minimizes_leastFrob_update`, `kkt_minimizes_frobNormSq_singlePoint`, `kkt_hessian_unique`, `kkt_params_unique_of_isUnit`, `poisedPts4`, `poisedPts5` |
| §3.1, Theorem 1 (and Eq. (4)) | [`LowRankFlipping.lean`](Papers/arxiv_2607_22538/LowRankFlipping.lean) | `flipCoord`, `geomMatrix_shift_eq_iff`, `alt_branch_discriminant_neg`, `alt_branch_no_real_root`, `geomMatrix_shift_self_basis_iff`, `geomMatrix_flipCoord`, `flipDiagMatrix`, `kktMatrix_flipCoord_eq_conj`, `isUnit_kktMatrix_flipCoord_iff`, `rank_kktMatrix_flipCoord_sub_eq_two_of_isUnit` |
| §3.1, Eq. (5) | [`LowRankFlipping.lean`](Papers/arxiv_2607_22538/LowRankFlipping.lean) | `singleReplace`, `kktMatrix_singleReplace_sub_eq_rank2`, `rank_kktMatrix_singleReplace_sub_le`, `kktMatrix_flipCoord_sub_eq_rank2` |
| §3.2, Eq. (6) | [`LowRankFlipping.lean`](Papers/arxiv_2607_22538/LowRankFlipping.lean) | `rank2PowAlpha`/`Beta`/`Tau`/`Sigma`, `rank2UpdateCol`, `rank2UpdateCol_eq_inv_of_sigma_ne_zero`, `rank2UpdateCol_eq_inv_of_isUnit`, `rank2UpdateCol_flipCoord_eq`, `rank2PerturbDelta`, `rank2UpdatePerturb`, `rank2UpdatePerturb_eq_inv`, `rank2UpdateCol_eq_pertVec_mismatch_counterexample` |
| §4, Algorithm 1, Figure 1 | [`ParallelFlippingTR.lean`](Papers/arxiv_2607_22538/ParallelFlippingTR.lean) | `sampleCount_ge`, `sampleCount_le_fullQuad`, `initRadius`, `TrustRegionParams`, `paperTRParams`, `tcgStep`, `tcgStep_norm_le`, `modelReduction_nonneg`, `modelReduction_pos`, `trRatio`, `updateRadius`, `GlobalTRState`, `WorkerTRState`, `initGlobalState`, `updateModelFromKKT`, `workerFlipUpdate_spec`, `workerInnerStep_accepted_spec`, `workerInnerLoop_antitone_best`, `globalSync_bestVal_le`, `parallelFlippingEpoch_bestVal_le`, `parallelFlipping_2d_execution_witness` |
| §5, Eq. (7), Figure 2 | [`ParallelFlippingTR.lean`](Papers/arxiv_2607_22538/ParallelFlippingTR.lean) | `paperNumProblems`, `paperVariations`, `paperTotalInstances`, `paperDimRange`, `paperTolerances`, `paperMachines`, `fAcc`, `solvesByAcc`, `solvesByAcc_iff_sub_le`, `paperDataProfile`, `paperDataProfile_mono_beta`, `paperDataProfile_mono_tau`, `paperPerfProfile`, `paperPerfProfile_mono_alpha`, `paperBenchmark_fin3_witness` |
