# Traveling Waves for an SIR Model on a Two-Dimensional Lattice (`arXiv:2602.16172v1`)

Lean 4 formalization of Ran Zhang, Shunchang Su, and Xue Ren, *Traveling waves for SIR model on two-dimensional lattice* (`arXiv:2602.16172v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2602_16172`.

## Formalization Notes

The notes below record mathematical discrepancies and typographical slips identified in the compiled LaTeX source (`ZhangSuRen_Arxiv.tex`, version `arXiv:2602.16172v1`) of Ran Zhang, Shunchang Su, and Xue Ren, *Traveling waves for SIR model on two-dimensional lattice*, together with their resolutions in this formalization. All main theorems of the preprint hold once these intermediate slips are corrected.

---

### 1. Linear Damping Rate and Missing Shift Terms in the Truncated Operator ((3.1) and Lemma 3.1, `ll. 488–518, 563, 567`)

- **Source location**: Section 3.1, equation (3.1) and Lemma 3.1 (`ll. 488–518`), as well as the integral operator expressions on `ll. 563, 567`.
- **Note**:
  1. The preprint writes `+ \alpha S(\xi)` on the left-hand side of the first truncated equation and adds `+\alpha \hat{\phi}(\xi)` inside `H_1(\hat{\phi}, \hat{\psi})(\xi)`, reusing the model's saturation parameter `\alpha > 0` instead of choosing an independent linear damping constant `\gamma_1 > 0` large enough that `\gamma_1 S - \beta S I / (1 + \alpha I)` is nondecreasing in `S \in [0, S_0]` (which requires `\gamma_1 \ge \beta / \alpha`). When `\alpha < \beta / \alpha`, the integral operator fails to preserve nonnegativity of `S` on `\Gamma_X`.
  2. In `H_2(\hat{\phi}, \hat{\psi})(\xi)` (`l. 495`), the two vertical lattice shift terms `\hat{\psi}(\xi + \sin\theta) + \hat{\psi}(\xi - \sin\theta)` are omitted, leaving only the `\cos\theta` shifts.
  3. In `H_1(\hat{\phi}, \hat{\psi})(\xi)` (`l. 493`), `\phi(\xi)` appears without the extension hat `\hat{\phi}(\xi)`, and on `ll. 563, 567` the decaying exponential factors `e^{-(A/c)(\xi + X)}` outside the integrals are omitted.
- **Lean counterexample**: `Papers.arxiv_2602_16172.literal_truncOp₁_not_mapsTo_example` (`Papers/arxiv_2602_16172/TruncatedEstimates.lean`) constructs an explicit element `u \in \Gamma_X` on `exampleSIRWaveParams` (`\alpha = 1/10 < \beta/\alpha = 20`, `\theta = 0`, `c = 5`) for which the literal `\alpha`-damped operator produces a strictly negative susceptible value at `\xi = X`.
- **Resolution**: `truncRate₁` (`Papers/arxiv_2602_16172/TruncatedProblem.lean`) sets `\gamma_1 = \beta / \alpha` (`truncRate₁ P = 4 d₁ + \mu₁ + \beta / \alpha`), `truncH₂` includes all four directional shifts `\xi \pm \sin\theta` and `\xi \pm \cos\theta`, and `truncOp` includes the outside exponential boundary terms, establishing self-mapping invariance `truncOp_mapsTo` on `truncWaveSet`.

---

### 2. Subinterval Radius Notation in Uniform `C^{1,1}` Estimates (Lemma 3.4, `ll. 613, 664–694`)

- **Source location**: Section 3.1, Lemma 3.4 (`l. 613`) and Cases I–IV of its proof (`ll. 664–694`).
- **Note**: The lemma statement introduces the compact subinterval `[-T, T]` but writes `0 < Y < X` in place of `0 < T < X`, and Cases I–IV of the proof evaluate the piecewise extension `\bar{S}_X` at `\pm T` instead of the truncation endpoints `\pm X`.
- **Resolution**: `truncFixedPoint_c11_bound` (`Papers/arxiv_2602_16172/TruncatedEstimates.lean`) states the uniform `C^{1,1}([-T, T])` bound for all `0 < T < X` with `X > truncThreshold cfg`, proving global Lipschitz continuity of `(\bar{S}_X, \bar{I}_X)` across `(-\infty, -X]`, `[-X, X]`, and `[X, \infty)`.

---

### 3. Omitted `(S_0 - S(\xi)) I(\xi)` Deficit Terms in Nonlinear Incidence Bounds (Lemma 2.5, `l. 427`, and Theorem 4.1, `l. 1156`)

- **Source location**: Section 2, proof of Lemma 2.5 (`l. 427`), and Section 4, proof of Theorem 4.1 (`l. 1156`).
- **Note**: Both intermediate displays bound `\beta S_0 I(\xi) - \frac{\beta S(\xi) I(\xi)}{1 + \alpha I(\xi)}` solely in terms of `I(\xi)^2`, omitting the nonnegative deficit term `\frac{\beta (S_0 - S(\xi)) I(\xi)}{1 + \alpha I(\xi)}`. As `\xi \to -\infty`, `S_0 - S(\xi)` decays like `e^{\varepsilon_1 \xi}` (with `\varepsilon_1 < \lambda_1`), which is slower than `I(\xi)^2 \sim e^{2 \lambda_1 \xi}`.
- **Resolution**:
  - In `lowerI_subsolution_ineq_of_le` and `exists_lowerI_subsolution` (`Papers/arxiv_2602_16172/WaveSpeed.lean`), using the exact identity `sub_sirIncidence_eq` and choosing `0 < \varepsilon_2 < \min(\varepsilon_1, \lambda_1, \lambda_2 - \lambda_1)` ensures both `e^{(\varepsilon_1 - \varepsilon_2)\xi} \le 1` and `e^{(\lambda_1 - \varepsilon_2)\xi} \le 1` on `(-\infty, \mathfrak{B}_2)`, so Lemma 2.5 holds unconditionally.
  - In `exists_exp_decay_atBot` (`Papers/arxiv_2602_16172/Nonexistence.lean`), a comparison barrier on the first wave equation establishes exponential decay `S_0 - S(\xi) \le C_S e^{\sigma_0 \xi}` alongside `I(\xi) \le C_I e^{\sigma_0 \xi}` as `\xi \to -\infty`, yielding the `O(e^{2\sigma_0 \xi})` bound on `\beta S_0 I(\xi) - \mathrm{sirIncidence}(S(\xi), I(\xi))` required for analytic continuation in `no_travelingWave_of_lt_critWaveSpeed`.

---

### 4. Sign and Prefactor Slips in the Lyapunov Derivative Identity (Section 3.2 Step 4, `ll. 906, 910, 932–939, 942–944`)

- **Source location**: Section 3.2, Step 4 (`ll. 906, 910, 932–939, 942–944`).
- **Note**:
  1. Line 906 prints `\Lambda = \frac{\beta S^* I^*}{1 + \alpha I^*} - \mu_1 S^*` instead of `+ \mu_1 S^*`, and lines 910 and 942 omit the resulting nonnegative susceptible dissipation term `-\mu_1 (S(\xi) - S^*)^2 / S(\xi)` in `\frac{dL}{d\xi}`.
  2. Lines 932–939 and 943–944 omit the positive prefactors `d_1 S^*` and `d_2 I^*` in front of the eight directional shift Volterra terms `-g(S(\xi \pm \sin\theta)/S(\xi))`, `-g(S(\xi \pm \cos\theta)/S(\xi))`, `-g(I(\xi \pm \sin\theta)/I(\xi))`, and `-g(I(\xi \pm \cos\theta)/I(\xi))` (and line 937 writes `V_2` in place of `U_1 + U_2`).
- **Resolution**: `lyapunovDissipation` and `hasDerivAt_lyapunovL` (`Papers/arxiv_2602_16172/LyapunovConvergence.lean`) include both `P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ` and the `P.d₁ * P.sStar` and `P.d₂ * P.iStar` prefactors, establishing the exact derivative identity `\frac{d}{d\xi} L(\xi) = -\mathrm{lyapunovDissipation}(\xi) \le 0`.

---

### 5. Minor Typographical Slips in Intermediate Expressions (`ll. 249, 314, 346, 849–857, 1089, 1133–1137`)

- **Characteristic derivative (`l. 249`)**: The displayed formula for `\partial \Delta_c(\lambda) / \partial \lambda` retains a stray `- 4` inside the differentiated bracket; `ll. 250–251` and `hasDerivAt_charFunc` (`Papers/arxiv_2602_16172/Defs.lean`) use the exact derivative without `- 4`.
- **Subscript on `\mu_2` (`ll. 314, 346`)**: `I_0 = (\beta S_0 - \mu)/(\alpha \mu)` omits the subscript `2` on `\mu_2` (written explicitly on `l. 799`).
- **Corner exclusion in Lemma 2.3 (`ll. 326–351`)**: As in Lemma 2.4 and Lemma 2.5, the differential inequality for `I^+` holds off the corner `\xi \ne (\ln I_0)/\lambda_1` (`upperI_supersolution_ineq` in `Papers/arxiv_2602_16172/WaveSpeed.lean`).
- **Shift-ratio constants in Lemma 3.5 (`ll. 849–857`)**: The intermediate upper bounds write `\sin^2\theta` and `\sin^4\theta` in the numerator rather than the denominator (`1/\sin^2\theta` and `1/\sin^4\theta` for `\sin\theta \ne 0`). The lemma statement itself holds uniformly for all `\theta \in \mathbb{R}` (including `\sin\theta = 0` or `\cos\theta = 0`, where the corresponding ratio is identically `1`), as proved in `waveProfile_I_shift_ratio_bdd` (`Papers/arxiv_2602_16172/WaveExistence.lean`).
- **Variable and exponent labels in Section 4 (`ll. 1089, 1133–1137`)**: Line 1089 writes `c E(\eta)` in place of `c E(\xi)` on the right-hand side, and lines 1133–1137 write `e^{\pm \sin\theta}` and `e^{\pm \cos\theta}` without the factor `\lambda` in the exponent (`e^{\pm \lambda \sin\theta}`, `e^{\pm \lambda \cos\theta}`). Both identities are formalized with the exact variables and exponents in `Papers/arxiv_2602_16172/Nonexistence.lean`.

## Source & Attribution

- **Title**: *Traveling waves for SIR model on two-dimensional lattice*
- **Author(s)**: Ran Zhang, Shunchang Su, Xue Ren
- **Copyright**: Copyright © 2026 Ran Zhang, Shunchang Su, Xue Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16172 (`arXiv:2602.16172v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2602.16172v1` (Sections 1–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lattice SIR Model, Wave Profile System & Characteristic Function (`Defs.lean`, `WaveSpeed.lean`)**:
   - Defines the 4-neighbor discrete 2D Laplacian `latticeLaplacian2D` on `ℤ × ℤ`, positive parameter bundles `SIRWaveParams` and `SIRFullParams` (with concrete supercritical witnesses `exampleSIRWaveParams` and `exampleSIRFullParams`), saturated incidence `sirIncidence`, lattice ODE predicates `IsLatticeSIRSolution` and `IsLatticeSISolution`, planar wave coordinate `waveCoord`, profile differential system `IsWaveProfileSolution`, equilibria (`s0`, `basicReprodNum`, `sStar`, `iStar`), traveling wave predicate `IsTravelingWave`, and characteristic function `charFunc`.
   - Proves direction-uniform strict convexity of `charFunc`, defines the minimal wave speed `critWaveSpeed` (`c*`) and critical spatial decay rate `critLambda` (`λ*`), establishes the complete root/sign trichotomy across `c = c*`, `c < c*`, and `c > c*` (`subRootLambda₁`, `superRootLambda₂`), and constructs continuous piecewise-smooth upper and lower profiles (`upperS`, `upperI`, `lowerS`, `lowerI`) bundled in `SubSuperConfig`.
2. **Truncated Boundary-Value Problem & Uniform `C^{1,1}` Estimates (`TruncatedProblem.lean`, `TruncatedEstimates.lean`)**:
   - Constructs the truncated closed convex profile set `truncWaveSet` (`Γ_X`), continuous boundary extensions `truncExtendS` and `truncExtendI`, and repaired variation-of-constants operator `truncOp` (`truncOp_mapsTo`).
   - Proves continuity and relative compactness of `truncOp` via Arzelà–Ascoli, Schauder fixed-point existence (`exists_truncFixedPoint`), uniform `C^{1,1}([-T, T])` a priori estimates independent of `X` (`truncFixedPoint_c11_bound`), and a compiling counterexample (`literal_truncOp₁_not_mapsTo_example`) showing why reusing the saturation parameter `α` as the linear damping rate violates self-mapping invariance.
3. **Existence of Supercritical Traveling Waves (`WaveExistence.lean`, `LyapunovConvergence.lean`, Theorem 3.1)**:
   - Extracts a global `C¹` wave profile solution `(S, I)` as `X_n → ∞` via diagonal Arzelà–Ascoli (`exists_waveProfileSolution_of_critWaveSpeed_lt`), establishes strict global bounds `0 < S(ξ) < S₀` and `0 < I(ξ) < (β S₀ - μ₂) / (α μ₂)` (`exists_waveProfileSolution_strict_bounds`), and bounds the shift ratios `I(ξ ± sin θ) / I(ξ)`, `I(ξ ± cos θ) / I(ξ)`, and logarithmic derivative `|I'(ξ) / I(ξ)|` uniformly across all directions `θ ∈ ℝ` (`waveProfile_I_shift_ratio_bdd`, `waveProfile_deriv_I_div_bdd`).
   - Constructs the Volterra Lyapunov functional `lyapunovL`, proves its exact dissipation identity (`hasDerivAt_lyapunovL`), establishes positive floor bounds and Barbalat convergence `(S(ξ), I(ξ)) → (S*, I*)` as `ξ → +∞` (`tendsto_atTop_endemic_of_lyapunov`), and proves **Theorem 3.1** (`exists_travelingWave_of_critWaveSpeed_lt`): for `1 < ℜ₀` and `c > c*`, there exists a strictly positive traveling wave connecting `(S₀, 0)` at `-∞` to `(S*, I*)` at `+∞`.
4. **Wave Speed Positivity & Nonexistence of Subcritical Waves (`Nonexistence.lean`, Lemma 4.1 & Theorem 4.1)**:
   - Proves **Lemma 4.1** (`travelingWave_speed_pos`): for `1 < ℜ₀`, any traveling wave connecting `(S₀, 0)` to `(S*, I*)` necessarily has strictly positive wave speed `c > 0`.
   - Proves uniform exponential decay of `I(ξ)` and `S₀ - S(ξ)` as `ξ → -∞` (`exists_exp_decay_atBot`), derives the two-sided Laplace transform identity (`charFunc_mul_laplace_eq`), and proves **Theorem 4.1** (`no_travelingWave_of_lt_critWaveSpeed`): for `1 < ℜ₀` and `c < c*`, no traveling wave exists.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_16172.lean` | Umbrella | Re-exports all seven modules in `Papers.arxiv_2602_16172` |
| `Papers/arxiv_2602_16172/Defs.lean` | Sections 1–2 (`ll. 170–254`) | `latticeLaplacian2D`, `SIRWaveParams`, `SIRFullParams`, `sirIncidence`, `IsLatticeSIRSolution`, `IsLatticeSISolution`, `waveCoord`, `waveShiftOp`, `IsWaveProfileSolution`, `IsTravelingWave`, `dispersionKernel`, `charFunc` |
| `Papers/arxiv_2602_16172/WaveSpeed.lean` | Section 2 (`ll. 246–448`) | `critWaveSpeed`, `critLambda`, `subRootLambda₁`, `superRootLambda₂`, `upperS`, `upperI`, `lowerS`, `lowerI`, `SubSuperConfig`, `exists_subSuperConfig` |
| `Papers/arxiv_2602_16172/TruncatedProblem.lean` | Section 3.1 (`ll. 450–548`) | `truncWaveSet`, `truncExtendS`, `truncExtendI`, `truncOp`, `truncOp_mapsTo` |
| `Papers/arxiv_2602_16172/TruncatedEstimates.lean` | Section 3.1 (`ll. 488–518, 551–719`) | `continuousOn_truncOp`, `isCompact_closure_image_truncOp`, `exists_truncFixedPoint`, `truncFixedPoint_lipschitz_global`, `c11NormOn`, `truncFixedPoint_c11_bound`, `literal_truncOp₁_not_mapsTo_example` |
| `Papers/arxiv_2602_16172/WaveExistence.lean` | Section 3.2 Steps 1–3 (`ll. 735–868`) | `exists_waveProfileSolution_of_critWaveSpeed_lt`, `waveProfile_strict_bounds`, `exists_waveProfileSolution_strict_bounds`, `waveProfile_I_shift_ratio_bdd`, `waveProfile_deriv_I_div_bdd` |
| `Papers/arxiv_2602_16172/LyapunovConvergence.lean` | Section 3.2 Step 4 & Theorem 3.1 (`ll. 723–732, 871–946`) | `volterraG`, `lyapunovL`, `lyapunovDissipation`, `hasDerivAt_lyapunovL`, `tendsto_atTop_endemic_of_lyapunov`, `exists_travelingWave_of_critWaveSpeed_lt` |
| `Papers/arxiv_2602_16172/Nonexistence.lean` | Section 4 (`ll. 1027–1166`) | `travelingWave_speed_pos`, `exists_exp_decay_atBot`, `charFunc_mul_laplace_eq`, `no_travelingWave_of_lt_critWaveSpeed` |

## Source Formalization Notes

Minor typographical slips and intermediate proof gaps in `arXiv:2602.16172v1` (such as reusing the saturation parameter `α` as the linear damping rate in equation (3.1), missing prefactors in the Lyapunov derivative identity, and omitted `(S₀ - S(ξ)) I(ξ)` terms in intermediate incidence estimates) are documented with exact line citations, a compiling counterexample (`literal_truncOp₁_not_mapsTo_example`), and sharp amended formulations in `## Formalization Notes`.
