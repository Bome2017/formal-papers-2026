# QR Factorization of Tall and Very Skinny Matrices on Current GPUs (`arXiv:2603.20889v1`)

Lean 4 formalization of the mathematical models, matrix factorization algorithms, and analytical performance bounds in:

> Jonas Thies and Melven Röhrig-Zöllner, *Implementation of QR factorization of tall and very skinny matrices on current GPUs*, `arXiv:2603.20889v1` (2026).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Jonas Thies and Melven Röhrig-Zöllner, *Implementation of QR factorization of tall and very skinny matrices on current GPUs* (`arXiv:2603.20889v1`).

### 1. Strict Loop Guard in Streaming Block TSQR (`methodology_EP.tex`, Algorithm 3)

- **Source location**: `methodology_EP.tex`, Section 3.2 (*Householder TSQR*), Algorithm 3 (`\label{alg:hhTSQR1}`, lines 97–103 of `arXiv:2603.20889v1`).
- **Note**: Before entering the loop, Algorithm 3 loads the first row chunk $W \gets X_{1:b,:}$. The loop then runs over the 1-based chunk index $i = 1, \dots, p$ (where $p = (m/k)/b$) and executes:
  $$\text{if } i + 1 < p \text{ then } R \gets W_{1:n,:};\; W \gets X_{(i+1)b+1:(i+2)b,:}.$$
  With 1-based indexing, when $i = p - 1$ (so $i + 1 = p$), the strict inequality $i + 1 < p$ evaluates to $p < p$, which is false. Consequently, the final chunk $X_{(p-1)b+1:pb,:}$ is never loaded into $W$, and chunk $p - 1$ is reduced a second time instead.
- **Counterexample (`Papers/arxiv_2603_20889/HouseholderTSQR.lean`)**: For $p = 2$ chunks of size $b = 2$ and $n = 2$ columns with
  $$X_0 = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix}, \qquad X_1 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},$$
  iteration $i = 1$ reduces $\begin{pmatrix} X_0 \\ 0 \end{pmatrix}$ to $0$, skips loading $X_1$ because $1 + 1 < 2$ is false, and iteration $i = 2$ reduces $0$ again, returning $R = 0$ instead of an upper-triangular factor satisfying $Q R = X$ with $Q^{\mathsf{T}} Q = I_2$. This is proved in Lean as `Papers.arxiv_2603_20889.exists_counterexample_alg3_literalOneBased`.
- **Formalized statement**: Replacing the strict guard $i + 1 < p$ with $i + 1 \le p$ (equivalently $i < p$, or $i + 1 < p$ under 0-based indexing $i = 0, \dots, p - 1$) processes every chunk $X_0, \dots, X_{p-1}$ exactly once, yielding an upper-triangular $R \in \mathbb{R}^{n \times n}$ with $R^{\mathsf{T}} R = X^{\mathsf{T}} X$ and an orthonormal-column matrix $Q \in \mathbb{R}^{(pb) \times n}$ satisfying $X = Q R$ (`Papers.arxiv_2603_20889.streamingBlockTSQRR_gram` and `Papers.arxiv_2603_20889.streamingBlockTSQRR_exists_isUnitaryCols`).

## Source & Attribution

- **Title**: *Implementation of QR factorization of tall and very skinny matrices on current GPUs*
- **Author(s)**: Jonas Thies, Melven Röhrig-Zöllner
- **Copyright**: Copyright © 2026 Jonas Thies, Melven Röhrig-Zöllner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20889 (`arXiv:2603.20889v1`); arXiv cs.MS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All Lean 4 theorems in this formalization are proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every paper-specific declaration is scoped inside `namespace Papers.arxiv_2603_20889`.

The formalization covers the exact-arithmetic linear algebra, algorithmic invariants, and analytical Roofline bounds of the paper:

1. **Q-less QR, Rank Deficiency, Least Squares, and SVQB-to-QZ/SVD** (Section 1):
   - Gram-matrix characterization of Q-less QR factors ($X^{\mathsf{T}} X = R^{\mathsf{T}} R$ for upper-triangular $R \in \mathbb{R}^{n \times n}$ when $n \le m$), unique recovery of $Q = X R^{-1}$ when $R$ is nonsingular, and existence of a zero diagonal entry in $R$ whenever $\mathrm{rank}(X) < n$.
   - Single-pass Euclidean least squares $\min_x \|A x - b\|_2$ via the Q-less QR factorization of the augmented matrix $\begin{pmatrix} A & b \end{pmatrix}$, establishing the Pythagorean residual identity $\|A x - b\|_2^2 = \|R_{11} x - r_{12}\|_2^2 + \rho^2$ and unique minimizer $x^* = R_{11}^{-1} r_{12}$ at full column rank.
   - Algebraic conversion of an SVQB factorization $X B = Q$ ($Q^{\mathsf{T}} Q = I_n$) into the QZ factorization $X = Q B^{-1}$ and thin singular value decomposition $X = (Q U_1) \Sigma U_2^{\mathsf{T}}$.
2. **Gramian-Based QR Algorithms: CholQR2 and SVQB2** (Sections 2 & 3.1, Algorithm 1):
   - Condition-number squaring $\kappa_2(X^{\mathsf{T}} X) = \kappa_2(X)^2$ and equivalence between positive definiteness of $X^{\mathsf{T}} X$ and full column rank $\mathrm{rank}(X) = n$.
   - Algorithm 1 (`Qless_CholQR2`): upper-triangularity, diagonal positivity, invertibility, and exact column orthonormality $(X R^{-1})^{\mathsf{T}} (X R^{-1}) = I_n$, together with two-pass stabilization from any invertible upper-triangular Pass-1 factor $\tilde{R}_1$.
   - Single-pass SVQB, two-pass SVQB2 ($B = D_1 D_2$ with $(X B)^{\mathsf{T}} (X B) = I_n$), and thresholded spectral truncation for rank-deficient inputs.
3. **Householder TSQR & Paired Compact-WY Microkernels** (Section 3.2, Algorithms 2–4):
   - Paired rank-2 Householder compact-WY factorization $H(v) H(w) = I - V T V^{\mathsf{T}}$ and its $b \times 4$ microkernel transpose application.
   - Algorithm 4 (trapezoidal Householder QR), Algorithm 3 (streaming shared-memory block TSQR kernel across $p$ chunks, including a `2 × 2` counterexample for the strict 1-based loop guard in `## Formalization Notes`), and Algorithm 2 (two-stage Q-less Householder TSQR), proving $X = (\mathrm{diag}(Q_{1,0}, \dots, Q_{1,k-1}) Q_2) R$ and exact agreement with the upper Cholesky factor of $X^{\mathsf{T}} X$.
4. **Roofline Performance Model & Hardware Instantiations** (Sections 3 & 4, Tables 1–3, Figs. 1–3):
   - Roofline throughput $R_{\mathrm{roof}} = \min(R_{\mathrm{peak}}, I \cdot b)$, machine balance $M = R_{\mathrm{peak}} / b$, memory-bound/compute-bound regime characterizations, and ideal Roofline runtime $t_{\mathrm{roof}} = \max(W / R_{\mathrm{peak}}, B / b)$.
   - Exact FP64 arithmetic intensities for `tsmttsm` ($n/4$), `tsmRttsmR` ($3n/8$), `tsmmttsmm` ($n/2$), and `Qless_hhTSQR` ($n/4$), byte/flop reduction ratios (`1/2` and `1/4` transfer reductions; `1/3` flop reduction relative to naive Q-storing CholQR2), and instantiations on the NVIDIA H100 (measured mixbench bandwidth $2.15\text{ TB/s}$ and theoretical $3.4\text{ TB/s}$), NVIDIA B100, AMD MI300X, and AMD MI350X.

*(Note: Empirical GPU runtime measurements reported in Section 4 are experimental benchmarks rather than mathematical theorems; the analytical Roofline bounds and hardware parameter calculations governing those experiments are formalized in `Roofline.lean`.)*

## Module Map & Source Correspondence

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2603_20889`) |
|:--- |:--- |:--- |
| Top-level umbrella | `Papers/arxiv_2603_20889.lean` | Re-exports `Roofline`, `GramQR`, `HouseholderTSQR` |
| Section 1 (`introduction_EP.tex`): Thin QR, rank deficiency, augmented QR least squares, SVQB-to-QZ/SVD | `Papers/arxiv_2603_20889/GramQR.lean` | `IsQlessQRFactor`, `isQlessQRFactor_iff_transpose_mul_self_eq`, `exists_diag_eq_zero_of_rank_lt`, `leastSquares_of_augmented_qr`, `svqb_to_qz_and_svd` |
| Section 2 & 3.1 (`related_work_EP.tex`, `methodology_EP.tex`, Alg. 1): Condition squaring, Q-less CholQR2, SVQB/SVQB2 | `Papers/arxiv_2603_20889/GramQR.lean` | `gram_l2CondNumber_eq_sq`, `posDef_transpose_mul_self_iff_rank_eq`, `cholQR1R`, `cholQR2Step`, `cholQR2R`, `cholQR2R_orthonormal_cols`, `cholQR2Step_twoPass_correct`, `svqbFactor`, `svqb2Factor`, `svqb2Factor_orthonormal_cols`, `svqbTruncatedFactor` |
| Section 3.2 (`methodology_EP.tex`, Algs. 2–4): Paired Householder WY, trapezoidal HHQR, streaming block TSQR, 2-stage TSQR | `Papers/arxiv_2603_20889/HouseholderTSQR.lean` | `householder_mul_householder_eq_wy`, `pairedHouseholder_microkernel4`, `trapezoidalHHQR`, `trapezoidalHHQR_eq`, `streamingBlockTSQRR`, `streamingBlockTSQRR_exists_isUnitaryCols`, `exists_counterexample_alg3_literalOneBased`, `twoStageTSQRR`, `twoStageTSQRR_exists_isUnitaryCols`, `twoStageTSQRR_eq_choleskyUpper` |
| Sections 3 & 4 (`methodology_EP.tex`, `experimental_results_EP.tex`, `gpu_table.tex`, Figs. 1–3): Roofline model & kernel intensities | `Papers/arxiv_2603_20889/Roofline.lean` | `rooflinePerf`, `machineBalance`, `IsMemoryBound`, `IsComputeBound`, `rooflineTime_eq_max`, `tsmttsmIntensity_eq`, `tsmRttsmRIntensity_eq`, `tsmmttsmmIntensity_eq`, `tsqrIntensity_eq`, `GpuSpec`, `h100MeasuredGpuSpec`, `h100Measured_machineBalance_bounds` |
| Section 3.2 (`methodology_EP.tex`, Alg. 3): Loop-bound formalization note & counterexample | `## Formalization Notes` | `streamingBlockTSQRR_literalOneBased`, `exists_counterexample_alg3_literalOneBased` |
