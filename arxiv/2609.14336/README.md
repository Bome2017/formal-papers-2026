# Periodic Fixed-Points and Their Algebraic Characteristics in Discrete-Time Lur'e Feedback Systems

Formalization in Lean 4 of Kang Tong, Christian Grussler, and Michelle S. Chong, *Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e feedback systems* (`arXiv:2609.14336v1`). All definitions, theorems, lemmas, properties, corollaries, analytical examples, and counterexample witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the statement discrepancies and formalization adjustments identified during the Lean 4 formalization of Kang Tong, Christian Grussler, and Michelle S. Chong, *Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e feedback systems* (`arXiv:2609.14336v1`, `main.tex`), together with compiling counterexamples on genuine circulant Lur'e systems in `Papers/arxiv_2609_14336/AmplitudeBounds.lean` and the sharp amended statements proved in `Papers/arxiv_2609_14336/NecessaryConditions.lean` and `Papers/arxiv_2609_14336/AmplitudeBounds.lean`.

### 1. Missing Denominator Exponent in Lemma 1 (Equation (20))

- **Source location**: `main.tex`, Section V.A (Lemma 1, Equation (20), lines 403–409) and Appendix E (line 690).
- **Note**: The compiled inequality writes
  $$\frac{\|u^P\|_2^2}{\sigma_1(H_{\overline{g}^P})} \leq \|\psi(u^P)\|_2^2 - \|u_{\ker}\|_2^2 \leq \frac{\|u^P\|_2^2}{\sigma_r(H_{\overline{g}^P})},$$
  omitting the exponent $2$ on $\sigma_1(H_{\overline{g}^P})^2$ and $\sigma_r(H_{\overline{g}^P})^2$ in the denominators (whereas the square-root specialization at line 696 and Theorem 1 at line 417 use $\sigma_1(H_{\overline{g}^P})$ linearly with $\|u^P\|_2$).
- **Counterexample**: Take $P = 1$, $\overline{g}^1 = [2]$, $\psi(x) = -\frac{1}{2}x$, and $u^1 = [1]$. Then $u^1 = -H_{\overline{g}^1}\psi(u^1)$ with $\sigma_1(H_{\overline{g}^1}) = 2$, $\|u^1\|_2^2 = 1$, and $\|\psi(u^1)\|_2^2 - \|u_{\ker}\|_2^2 = \frac{1}{4}$, whereas $\|u^1\|_2^2 / \sigma_1(H_{\overline{g}^1}) = \frac{1}{2} > \frac{1}{4}$. Formalized in `Papers.arxiv_2609_14336.erratum1_counterexample`.
- **Formalized statement**:
  $$\frac{\|u^P\|_2^2}{\sigma_1(H_{\overline{g}^P})^2} \leq \|\psi(u^P)\|_2^2 - \|u_{\ker}\|_2^2 \leq \frac{\|u^P\|_2^2}{\sigma_r(H_{\overline{g}^P})^2},$$
  proved in `Papers.arxiv_2609_14336.l2_norm_range_of_matrixLureFixedPoint`.

### 2. Disconnectedness at the Origin in Theorem 1, Part 2 (Equation (22))

- **Source location**: `main.tex`, Section V.A (Theorem 1, Equation (22), lines 421–426) and Appendix F (lines 724–727).
- **Note**: For a general passive nonlinearity $\psi : \mathbb{R} \to \mathbb{R}$, the proof produces two nonzero points $(x_1, \psi(x_1))$ and $(x_2, \psi(x_2))$ on the graph of $\psi$ satisfying $x_1^2 / \sigma_1(H_{\overline{g}^P}) \leq x_1 \psi(x_1)$ and $x_2 \psi(x_2) \leq x_2^2 / \sigma_r(H_{\overline{g}^P})$. However, removing the origin disconnects $\Gamma_\psi \setminus \{(0, 0)\}$ into $\{x < 0\}$ and $\{x > 0\}$. When $x_1$ and $x_2$ have opposite signs and $\psi$ is asymmetric across $0$, $\Gamma_\psi$ can pass from $\{xy < x^2 / \sigma_1\}$ in $\{x < 0\}$ directly through $(0, 0)$ into $\{xy > x^2 / \sigma_r\}$ in $\{x > 0\}$ without intersecting the closed sector at any $x \neq 0$.
- **Counterexample**: Take $P = 3$, $M = H_{[-1, -100, -10]^\top}$, $H_{\overline{g}^3} = -M^{-1}$ (which is real invertible circulant with $\sigma_1(H_{\overline{g}^3}) = \frac{1}{9\sqrt{111}}$ and $\sigma_3(H_{\overline{g}^3}) = \frac{1}{111}$), $\psi(x) = \max(0, 999 x)$ (memoryless, passive, and continuous with $\Gamma_\psi = \mathrm{graph}(\psi)$), and $u^3 = [-10, 1, 0]^\top$. Then $u^3 = -H_{\overline{g}^3}\psi(u^3)$, yet for every $(x, y) \in \Gamma_\psi$ with $x \neq 0$, either $x < 0$ (so $xy = 0 < 9\sqrt{111}\,x^2$) or $x > 0$ (so $xy = 999 x^2 > 111 x^2$). Formalized in `Papers.arxiv_2609_14336.erratum2_counterexample`.
- **Formalized statement**: Without symmetry, $\Gamma_\psi$ admits two nonzero points straddling the lower and upper sector boundaries (`Papers.arxiv_2609_14336.exists_two_points_sector_crossing_of_passive`). Under oddness $\psi(-x) = -\psi(x)$ (covering relay feedback $\mathrm{rel}_{\chi_0}$) or same-sign straddling points, the filled-in monotone graph `Papers.arxiv_2609_14336.monotoneCompletion ψ` (see Note 5 below) contains a nonzero point $(x, y)$ with $x \neq 0$ inside the sector `x^2 / σ₁ ≤ x y ≤ x^2 / σ_r` (`Papers.arxiv_2609_14336.exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd` and `Papers.arxiv_2609_14336.exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign`); when $\psi$ is continuous on the interval between same-sign straddling points, `Papers.arxiv_2609_14336.exists_nonzero_sector_mem_continuousCompletion_of_continuous_passive_sameSign` yields the sector point directly in `Papers.arxiv_2609_14336.continuousCompletion ψ`.

### 3. Full-Rank Requirement for the Lower Bound in Corollary 1 (Equation (24))

- **Source location**: `main.tex`, Section V.B (Corollary 1, Equation (24), lines 469–479) and Appendix H (line 751).
- **Note**: In the proof at line 751, the pseudoinverse decomposition $\mathrm{rel}_{\chi_0}(u^P) = -H_{\overline{g}^P}^\dag u^P + u_{\ker}$ is evaluated as $\|\mathrm{rel}_{\chi_0}(u^P)\|_\infty = \|H_{\overline{g}^P}^\dag u^P\|_\infty$, omitting the kernel component $u_{\ker} \in \ker(H_{\overline{g}^P})$. When $\mathrm{rank}(H_{\overline{g}^P}) < P$, $u_{\ker}$ can be nonzero and $\|\tilde{g}^P\|_1^{-1} \leq \|u^P\|_\infty$ can fail.
- **Counterexample**: Take $P = 3$, $\overline{g}^3 = [-2/3, 1/3, 1/3]^\top$, $\chi_0 = \frac{1}{2}$, and $u^3 = [2/3, -1/3, -1/3]^\top$. Here $\mathrm{rank}(H_{\overline{g}^3}) = 2 < 3$, $H_{\overline{g}^3}^\dag = H_{\overline{g}^3}$, $\tilde{g}^3 = \overline{g}^3$, and $\|\tilde{g}^3\|_1^{-1} = \frac{3}{4}$, while $\mathrm{rel}_{1/2}(u^3) = [1, 0, 0]^\top$ satisfies $-H_{\overline{g}^3}\mathrm{rel}_{1/2}(u^3) = u^3$ with $\|u^3\|_\infty = \frac{2}{3} < \frac{3}{4}$. Formalized in `Papers.arxiv_2609_14336.erratum3_counterexample`.
- **Formalized statement**: The upper bounds $\|u^P\|_\infty \leq \|\overline{g}^P\|_1$ and $\|u^P\|_\infty \leq P^{1/2}\sigma_1(H_{\overline{g}^P})$ hold unconditionally (`Papers.arxiv_2609_14336.rfs_amplitude_upper_bounds`), and under the full-rank condition $\mathrm{rank}(H_{\overline{g}^P}) = P$ (equivalently $\ker(H_{\overline{g}^P}) = \{0\}$), the two-sided bounds $\|\tilde{g}^P\|_1^{-1} \leq \|u^P\|_\infty \leq \|\overline{g}^P\|_1$ and $P^{-1/2}\sigma_P(H_{\overline{g}^P}) \leq \|u^P\|_\infty \leq P^{1/2}\sigma_1(H_{\overline{g}^P})$ hold (`Papers.arxiv_2609_14336.rfs_amplitude_bounds_of_full_rank`).

### 4. Origin Condition `ψ(0) = 0` in Theorem 1, Part 1 (Equation (21))

- **Source location**: `main.tex`, Section I (line 91), Section V.A (line 397; Theorem 1, lines 413–419), and Appendix F (lines 706–711).
- **Note**: Section I (line 91) frames Section V for feedback functions passing through the origin, and Section V.A (line 397) notes that the zero sequence is a trivial fixed-point if and only if $\psi(0) = 0$. The formal statement of Theorem 1 omits $\psi(0) = 0$, yet the contradiction step $\|\psi(u^P)\|_2 < \|u^P\|_2 / \sigma_1(H_{\overline{g}^P})$ in Appendix F (lines 706–711) requires $\psi(0) = 0$ whenever $u^P$ has zero entries (otherwise a coordinate $u_i^P = 0$ contributes $|\psi(0)|^2 > 0$ to $\|\psi(u^P)\|_2^2$).
- **Formalized statement**: `Papers.arxiv_2609_14336.exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint`, `Papers.arxiv_2609_14336.no_nontrivial_matrixLureFixedPoint_of_strict_small_gain`, and `Papers.arxiv_2609_14336.exists_two_points_sector_crossing_of_passive` explicitly include the hypothesis `hψ0 : ψ 0 = 0` (matching `main.tex` line 397; in `exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd` this follows automatically from oddness).

### 5. Continuous Completion in `ℝ²` vs. Filled-In Monotone Graph (`continuousCompletion` vs. `monotoneCompletion`)

- **Source location**: `main.tex`, Section II.A (lines 162–164, Figure 2) and Section V.A (Theorem 1, Part 2, lines 421–426).
- **Note**: The paper defines the continuous completion $\Gamma_\psi \subseteq \mathbb{R}^2$ (`Papers.arxiv_2609_14336.continuousCompletion`) as the intersection of all closed connected subsets of $\mathbb{R}^2$ containing $\mathrm{graph}(\psi)$, and depicts $\Gamma_{\mathrm{rel}_{\chi_0}}$ in Figure 2 with vertical jump segments at $x = \pm \chi_0$. However, in $\mathbb{R}^2$, closed connected supersets of a discontinuous graph can join the pieces via upper or lower detour arcs that avoid the open vertical jump segments. As proved in `Papers.arxiv_2609_14336.continuousCompletion_relayFn`, `continuousCompletion (relayFn χ₀)` equals the 3-piece closure $((-\infty, -\chi_0] \times \{-1\}) \cup ([-\chi_0, \chi_0] \times \{0\}) \cup ([\chi_0, \infty) \times \{1\})$, which fails to fill the jump discontinuities at $x = \pm \chi_0$.
- **Formalized statement**: For discontinuous monotone nonlinearities (such as `relayFn χ₀`), the sector-crossing theorems `Papers.arxiv_2609_14336.exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign` and `Papers.arxiv_2609_14336.exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd` use the filled-in monotone graph `Papers.arxiv_2609_14336.monotoneCompletion ψ = {(x, y) ∈ ℝ² | (∀ z < x, ψ z ≤ y) ∧ (∀ w > x, y ≤ ψ w)}`, which satisfies `continuousCompletion_subset_monotoneCompletion` and adjoins the vertical jump segments illustrated in Figure 2. For continuous $\psi$ on the interval between same-sign straddling points, `Papers.arxiv_2609_14336.exists_nonzero_sector_mem_continuousCompletion_of_continuous_passive_sameSign` states the conclusion directly for `continuousCompletion ψ`.

### 6. Inverse DFT Factor in the Pseudoinverse Generating Vector (Equation (13))

- **Source location**: `main.tex`, Section IV, Equation (13) (line 348), compared with Section II.B, Equation (6) (line 228).
- **Note**: Equation (13) writes $\tilde{g}^P = F_P (\Lambda_G^P)^\dag \mathbf{1}_P$ for the generating vector of $H_{\overline{g}^P}^\dag = F_P^{-1} (\Lambda_G^P)^\dag F_P = H_{\tilde{g}^P}$. Because Equation (6) uses the inverse DFT $\overline{g}^P = F_P^{-1} \Lambda_G^P \mathbf{1}_P$, the generating vector of $H_{\overline{g}^P}^\dag$ requires $F_P^{-1}$ rather than $F_P$.
- **Formalized statement**: `Papers.arxiv_2609_14336.pinvCirculantVec` implements the corrected formula $\tilde{g}^P = F_P^{-1} (\Lambda_G^P)^\dag \mathbf{1}_P$, for which `Papers.arxiv_2609_14336.circulant_pinv_eq_circulant_pinvVec` proves `(Matrix.circulant (freqCirculantVec G P)).pinv = Matrix.circulant (pinvCirculantVec G P)`.

## Source & Attribution

- **Title**: *Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e feedback systems*
- **Author(s)**: Kang Tong, Christian Grussler, Michelle S. Chong
- **Copyright**: Copyright © 2026 Kang Tong, Christian Grussler, Michelle S. Chong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14336v1 (`arXiv:2609.14336v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every Lean declaration lives inside `Papers.arxiv_2609_14336`.
- **Source Discrepancies & Adjustments**: Three statement discrepancies and three formalization adjustments in `arXiv:2609.14336v1` are documented in `## Formalization Notes` with compiling counterexample witnesses in `AmplitudeBounds.lean` and sharp amended theorems proved in `NecessaryConditions.lean` and `AmplitudeBounds.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_14336.lean`](Papers/arxiv_2609_14336/) | Top-level module re-exporting all formalization leaves |
| [`Defs.lean`](Papers/arxiv_2609_14336/Defs.lean) | Periodic sequences (`IsPeriodicSeq`), truncations (`truncVec`), periodic extensions (`periodicExtend`), vector and induced matrix norms, singular values, relay nonlinearity (`relayFn`), passivity (`IsPassive`), bounded range (`HasBoundedRange`, `rangeBound`), continuous completion (`continuousCompletion`), DT-LTI transfer function (`transferFun`), convolution (`convOp`), DFT matrices (`dftMatrix`), pseudoinverse generating vector (`pinvCirculantVec`), and Lur'e fixed-points (`IsNontrivialPeriodicFixedPoint`, `IsMatrixLureFixedPoint`) |
| [`CirculantNorms.lean`](Papers/arxiv_2609_14336/CirculantNorms.lean) | DFT unitary diagonalization of circulant matrices (`circulant_eq_unitaryDft_conj`), normality (`isStarNormal_circulant`), periodic convolution equivalence (`truncVec_convOp_eq_circulant_mulVec`), Property 2 singular value formulas and unit-circle limits, Property 1 induced `ℓ₂`/`ℓ_∞`/`ℓ_p` norm inequalities, and Properties 3–4 Moore–Penrose kernel/range norm bounds |
| [`NecessaryConditions.lean`](Papers/arxiv_2609_14336/NecessaryConditions.lean) | Orthogonal pseudoinverse decomposition (`apply_eq_neg_pinv_add_kerComponent`, `dotProduct_kerComponent_eq_zero`), amended Lemma 1 (`l2_norm_range_of_matrixLureFixedPoint`), Theorem 1 Part 1 (`exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint`), `P = 1` equilibrium specialization, small-gain non-existence, filled-in monotone graph (`monotoneCompletion`), and amended Theorem 1 Part 2 sector crossing (`exists_two_points_sector_crossing_of_passive`, `exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd`) |
| [`AmplitudeBounds.lean`](Papers/arxiv_2609_14336/AmplitudeBounds.lean) | Theorem 2 amplitude upper bounds (`linftyNorm_le_l1Norm_mul_rangeBound`, `linftyNorm_le_sqrt_mul_maxSingularValue_mul_rangeBound`), relay API and continuous completion (`continuousCompletion_relayFn`), amended Corollary 1 relay bounds (`rfs_amplitude_upper_bounds`, `rfs_amplitude_bounds_of_full_rank`), Example 1 periodic orbits (`example1_system3_equilibrium`, `example1_system5_period2`, `example1_system2_period4`), and compiling counterexamples (`erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`) |

## Main Source-to-Lean Correspondence

| Compiled TeX Item (`main.tex`) | Primary Lean Declarations |
|:--- |:--- |
| Definition 1 (Section III, line 246) | `IsNontrivialPeriodicFixedPoint`, `IsSelfOscillation`, `IsMatrixLureFixedPoint` |
| Property 1 (Section IV, items 1–4, line 277) | `circulant_inducedL2Norm_eq_maxSingularValue`, `circulant_inducedLinftyNorm_eq_vecL1Norm`, `one_div_sqrt_mul_inducedLinftyNorm_le_inducedL2Norm`, `inducedL2Norm_le_sqrt_mul_inducedLinftyNorm`, `maxSingularValue_circulant_le_inducedLpNorm` |
| Property 2 (Section IV, Equations (9)–(10), line 289) & Equations (11)–(12) | `maxSingularValue_circulant_freqCirculantVec`, `minPosSingularValue_circulant_freqCirculantVec_le`, `exists_minPosSingularValue_circulant_freqCirculantVec_eq`, `tendsto_maxSingularValue_circulant_freqCirculantVec`, `tendsto_minPosSingularValue_circulant_freqCirculantVec` |
| Equation (13) (Section IV, line 348, corrected `F_P⁻¹`) & Equation (14) | `pinvCirculantVec`, `circulant_pinv_eq_circulant_pinvVec`, `maxSingularValue_circulant_pinv`, `minPosSingularValue_circulant_pinv` |
| Property 3 (Section IV, line 359) | `mulVec_pinv_eq_zero_iff_of_mem_range` |
| Property 4 (Section IV, Equations (15)–(16), line 363) | `one_div_maxSingularValue_mul_vecL2Norm_le_pinv`, `vecL2Norm_pinv_mulVec_le_one_div_minPosSingularValue` |
| Lemma 1 (Section V.A, Equation (20), line 403, repaired) | `l2_norm_range_of_matrixLureFixedPoint`, `l2_norm_range_of_matrixLureFixedPoint_of_rank_eq` |
| Theorem 1 (Section V.A, Equations (21)–(22), line 413, repaired) | `exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint`, `equilibrium_abs_eq_of_one_periodic`, `no_nontrivial_matrixLureFixedPoint_of_strict_small_gain`, `exists_two_points_sector_crossing_of_passive`, `exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign`, `exists_nonzero_sector_mem_continuousCompletion_of_continuous_passive_sameSign`, `exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd` |
| Assumption 1 (Section V.B, line 451) | `HasBoundedRange`, `rangeBound` |
| Theorem 2 (Section V.B, Equation (23), line 455) | `linftyNorm_le_l1Norm_mul_rangeBound`, `linftyNorm_le_sqrt_mul_maxSingularValue_mul_rangeBound` |
| Corollary 1 (Section V.B, Equation (24), line 469, repaired) | `rfs_amplitude_upper_bounds`, `rfs_amplitude_bounds_of_full_rank` |
| Example 1 (Section V.B, Table I & Figure 4, line 488) | `example1_system3_equilibrium`, `example1_system5_period2`, `example1_system2_period4` |
