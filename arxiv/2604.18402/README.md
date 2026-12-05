# Adaptive Kernel Selection for Kernelized Diffusion Maps (`arXiv:2604.18402v1`)

Lean 4 formalization of Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi,
*"Adaptive Kernel Selection for Kernelized Diffusion Maps"*, `arXiv:2604.18402v1`
([arXiv abstract](https://arxiv.org/abs/2604.18402)), published in *Physica A: Statistical Mechanics
and its Applications* 700 (2026) 131853 (<https://doi.org/10.1016/j.physa.2026.131853>).

## Formalization Scope

- **Axioms and toolchain**: Formalized in Lean 4 (`v4.36.0`) under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero external
  axioms.
- **Covered mathematical content**: All theoretical propositions, theorems, algebraic and Galerkin
  identities, kernel derivative and infinitesimal generator formulas, variational optimality
  results, spectral perturbation bounds, cross-validation consistency theorems, and non-vacuity and
  counterexample witnesses in **Sections 2–4** and **Appendices A–F** of `arXiv:2604.18402v1`
  (`main_19042026.tex`).
- **Outside formal scope**: Section 5 empirical benchmark experiments
  (1D double-well potential, 2D Ornstein–Uhlenbeck system, circle $S^1$, Swiss Roll, high-dimensional
  manifolds, molecular-dynamics-like systems) and random Fourier feature (RFF) numerical benchmarks,
  together with narrative discussion in Sections 1, 6, and 7.

## Module Overview & Source Correspondence

All declarations live in `namespace KernelizedDiffusionMaps` and are re-exported by the root
module [`Papers/arxiv_2604_18402.lean`](Papers/arxiv_2604_18402/).

| Module | Source Sections & Labels (`arXiv:2604.18402v1`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`MixtureRKHS.lean`](Papers/arxiv_2604_18402/MixtureRKHS.lean) | §1 `\eqref{eq:kernel-mixture}`, §2.3 `\eqref{eq:rkhs-mixture-norm}`, §3.3 `\eqref{eq:softmax}`, §4.1, App. `\ref{app:theory}`, App. `\ref{app:impl}` | Probability simplex `simplex`, `softmax`, `mixtureFloor`, positive definiteness of convex kernel mixtures (`isPDKernel_mixtureKernel`), quotient RKHS `MixtureRKHS`, and infimal convolution squared-norm identity (`rkhs_mixture_norm_sq`). |
| [`NystromKDM.lean`](Papers/arxiv_2604_18402/NystromKDM.lean) | §2.2 `\eqref{eq:pv_emp_ops}`, §3.1–3.2 `\eqref{eq:kbeta}`–`\eqref{eq:rayleigh-minmax}`, §3.4 `\eqref{eq:CW-ell}`–`\eqref{eq:normalize-orth}`, §3.5 `\eqref{eq:eig-loss}`–`\eqref{eq:total-objective}`, §4.2, App. `\ref{app:spectral}`, App. `\ref{app:pde:rayleigh}` | Empirical covariance/Dirichlet operators, Nyström matrices and mixture aggregations, landmark Galerkin generalized eigenproblem equivalence (`galerkin_gen_eig_iff`, `mix_galerkin_gen_eig_iff`), outer-loop losses (`eigLoss`, `subLoss`, `rkhsLoss`, `pdeLoss`, `totalObjective`), unique closed-form Rayleigh generator estimator (`rayleighGeneratorEst`), Lipschitz bounds (`lipschitz_mixSigma`, `lipschitz_mixLReg`), and uniform positive definiteness (`uniform_pd_mixLReg`). |
| [`Identifiability.lean`](Papers/arxiv_2604_18402/Identifiability.lean) | §4.5, §5.1 (`subR2Score`), App. `\ref{app:anchoring}` | Anchor-based sign-fixing uniqueness (`sign_fixing_unique_min`), orthogonal Procrustes SVD minimizer and uniqueness (`procrustes_isLeast`, `procrustes_svd_minimizer`, `procrustes_unique_minimizer_of_det_ne_zero`), empirical centering/orthonormality gauge invariance (`IsEmpOrthonormalCentered`), and $\mathrm{SubR}^2$ orthogonal invariance (`subR2Score_mul_orthogonal`). |
| [`KernelDerivatives.lean`](Papers/arxiv_2604_18402/KernelDerivatives.lean) | §2.4 `\eqref{eq:generator}`, App. `\ref{app:kernel-derivatives}` (`\ref{app:isotropic-gaussian}`, `\ref{app:anisotropic-gaussian}`, `\ref{app:generator-on-kernels}`) | Coordinate partial derivatives and Laplacians of isotropic (`isoGaussianKernel`) and diagonal anisotropic (`anisoGaussianKernel`) Gaussian kernels, plus explicit Ornstein–Uhlenbeck (`ouGenerator_anisoGaussianKernel`) and 1D overdamped Langevin (`langevin1DGenerator_gaussian1D`) generator actions. |
| [`SpectralStability.lean`](Papers/arxiv_2604_18402/SpectralStability.lean) | §4.3, §4.4 | Matrix square-root and inverse square-root perturbation bounds, Lipschitz continuity of the symmetric reduced Nyström operator (`lipschitz_canonicalSymmReducedOp`), Davis–Kahan spectral projector continuity (`projector_continuity_nystrom`), Weierstrass global minimizer attainment on $\Delta_L$ (`exists_global_minimizer_totalObjective`), and single-mode and cluster generator residual bounds (`residual_gap_single_mode`, `residual_gap_cluster`). |
| [`CrossValidation.lean`](Papers/arxiv_2604_18402/CrossValidation.lean) | §4.6, §4.7 | Finite-dictionary cross-validation consistency (`cv_consistency_union_bound`, `cv_consistency_single_fold`, `cv_consistency_deflated_bound`, `cv_consistency_asymptotic`), spectral-gap ratio CV consistency (`gap_cv_consistency`), and held-out Rayleigh-quotient CV equivalence and consistency (`rayleigh_cv_consistency_of_rayleigh_conc`, `rkhs_rayleigh_cv_consistency_of_operator_conc`, `rkhs_rayleigh_cv_consistency_asymptotic`). |
| [`NonVacuity.lean`](Papers/arxiv_2604_18402/NonVacuity.lean) | §4.1–4.7 | Positive definiteness of `isoGaussianKernel σ` for all dimensions `d` and bandwidths `σ` (`isPDKernel_isoGaussianKernel`), non-degenerate joint Gaussian Nyström and Procrustes/sign-fixing witnesses (`witness_gaussian_nystrom_joint`, `witness_procrustes_and_sign_fixing`), and compiling counterexamples for the two statement discrepancies in `arXiv:2604.18402v1`. |

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi, *"Adaptive Kernel Selection
for Kernelized Diffusion Maps"*, `arXiv:2604.18402v1` (<https://arxiv.org/abs/2604.18402>),
compiled from `main_19042026.tex`. Each discrepancy is accompanied
by a compiling Lean 4 counterexample on genuine kernel and probability-space objects in
[`NonVacuity.lean`](Papers/arxiv_2604_18402/NonVacuity.lean) and a sharp amended theorem in
[`CrossValidation.lean`](Papers/arxiv_2604_18402/CrossValidation.lean).

---

### 1. Multi-Fold Union Bound Factor in Cross-Validation Consistency

- **Source location**: `main_19042026.tex` (`arXiv:2604.18402v1`),
  Theorem `\ref{thm:cv-consistency}` (`\eqref{eq:cv-consistency-bound}`, lines 806–836, specifically
  line 819 and line 828).
- **Note**:
  In the proof of Theorem `\ref{thm:cv-consistency}` (line 828), a union bound over $r$ eigenvalues
  and $F$ folds yields
  $$\mathbb{P}\bigl(|\widehat{R}_N(k,\sigma) - R(k,\sigma)| > r\,t\bigr) \le 2rF\exp(-c N_f t^2).$$
  The next step bounds this above by $2r\exp(-c N_f t^2)$ *"using $F \ge 1$ and absorbing constants"*,
  and substitutes $t = \Delta / (2r)$ to state (`\eqref{eq:cv-consistency-bound}`, line 819)
  $$\mathbb{P}\bigl((\hat{k}_N, \hat{\sigma}_N) \ne (k^\star, \sigma^\star)\bigr) \le 2Mr\exp\!\left(-\frac{c\,N_f\,\Delta^2}{4r^2}\right)$$
  with the same constant $c > 0$ from assumption (c) (line 811). For any multi-fold setup with
  $F \ge 2$, the inequality $F \ge 1$ runs in the opposite direction ($2rF \ge 2r$), so dropping the
  factor $F$ without adjusting $c$ makes both the intermediate bound at line 828 and the final
  bound `\eqref{eq:cv-consistency-bound}` false for finite $N_f$.
- **Compiling Lean counterexample**:
  [`KernelizedDiffusionMaps.counterexample_cv_consistency_missing_F_factor`](Papers/arxiv_2604_18402/NonVacuity.lean)
  constructs a uniform probability space on `Fin 10` with $F = 2$ folds, $M = 2$ positive-definite
  isotropic Gaussian kernel candidates (`isoGaussianKernel 1` and `isoGaussianKernel 2` on
  $\mathbb{R}$, bounded on the diagonal by $1$), $r = 1$ mode, $N_f = 1$, $c = 1$, and strict
  population risk margin $\Delta = 1$ at $c^\star = 0$. Every fold-wise estimator satisfies
  $\mathbb{P}(|\widehat{\mu}_j^{(f)}(c) - \mu_j^\infty(c)| > t) \le 2\exp(-c N_f t^2)$ for all
  $t \ge 0$, yet at $t = 1$ both $\mathbb{P}(|\widehat{R}_N(1) - R(1)| > 1)$ and
  $\mathbb{P}((\hat{k}_N, \hat{\sigma}_N) \ne (k^\star, \sigma^\star))$ equal $4/5$, strictly
  exceeding $2\exp(-1) \approx 0.7358$ (while satisfying the $F$-adjusted union bound
  $2rF\exp(-1) = 4\exp(-1) \approx 1.4715$).
- **Sharp repaired formalization**:
  In [`CrossValidation.lean`](Papers/arxiv_2604_18402/CrossValidation.lean):
  - `KernelizedDiffusionMaps.cv_consistency_union_bound` proves the exact finite-sample bound
    $$\mathbb{P}(\hat{c}_N \ne c^\star) \le 2MrF\exp\!\left(-\frac{c\,N_f\,\Delta^2}{4r^2}\right)$$
    for every $F \ge 1$.
  - `KernelizedDiffusionMaps.cv_consistency_single_fold` recovers the unadjusted prefactor $2Mr$
    when $F = 1$.
  - `KernelizedDiffusionMaps.cv_consistency_deflated_bound` shows that for any deflated rate
    $c' \in (0, c)$, the prefactor $2Mr$ holds with exponent $-c' N_f \Delta^2 / (4r^2)$ once
    $4r^2 \log F \le (c - c') \Delta^2 N_f$.
  - `KernelizedDiffusionMaps.cv_consistency_asymptotic` establishes convergence in probability
    $\mathbb{P}(\hat{c}_N \ne c^\star) \to 0$ as $N_f \to \infty$.

---

### 2. Held-Out Test-Fold Concentration in Rayleigh-Quotient Cross-Validation

- **Source location**: `main_19042026.tex` (`arXiv:2604.18402v1`),
  Proposition `\ref{prop:rayleigh-eigval-equiv}` (lines 877–887).
- **Note**:
  Proposition `\ref{prop:rayleigh-eigval-equiv}` states that *"Under the assumptions of
  Theorem~\ref{thm:cv-consistency}, the Rayleigh CV score~\eqref{eq:rayleigh-cv} converges to the
  same population risk $R$ of~\eqref{eq:pop-risk} as the eigenvalue-sum score, and the CV selector
  based on $\widehat{R}^{\mathrm{ray}}_N$ is exponentially consistent with the same rate as in~\eqref{eq:cv-consistency-bound}."*
  However, assumption (c) of Theorem `\ref{thm:cv-consistency}` (lines 810–813) constrains only
  the in-fold eigenvalue estimators $\widehat{\mu}_j^{(f)}(k,\sigma)$, placing no hypothesis on the
  held-out test-fold operators $(\widehat{\Sigma}^{(f,\mathrm{test})}, \widehat{\mathcal{L}}_\lambda^{(f,\mathrm{test})})$
  or the training-fold eigenfunctions $\widehat{\phi}_j^{(f,\mathrm{train})}$. Indeed, the proof at
  lines 883–886 invokes separate convergence of $\widehat{\phi}_j^{(f,\mathrm{train})}$ and
  $(\widehat{\Sigma}^{(f,\mathrm{test})}, \widehat{\mathcal{L}}_\lambda^{(f,\mathrm{test})})$ and
  notes that the concentration constants are inflated by operator-norm factors rather than remaining
  equal to $c$.
- **Compiling Lean counterexample**:
  [`KernelizedDiffusionMaps.counterexample_rayleigh_cv_without_test_rayleigh_conc`](Papers/arxiv_2604_18402/NonVacuity.lean)
  constructs a uniform probability space on `Fin 2` with $F = 1$ fold, $M = 2$ positive-definite
  isotropic Gaussian kernel candidates (`isoGaussianKernel 1` and `isoGaussianKernel 2` on
  $\mathbb{R}$), $r = 1$ mode, strict population risk margin $\Delta = 1$ at $c^\star = 0$, and
  $2 \times 2$ positive-semidefinite / positive-definite test-fold matrices
  $(\widehat{\Sigma}^{(0,\mathrm{test})}, \widehat{\mathcal{L}}_\lambda^{(0,\mathrm{test})})$ whose
  generalized pencil eigenvalues equal the population eigenvalues $\mu_1^\infty$ identically for
  every fold sample size $N_f \in \mathbb{N}$ (so all assumptions of Theorem `\ref{thm:cv-consistency}`
  hold with zero eigenvalue estimation error). Because the training-fold vectors
  $\widehat{\phi}_1^{(0,\mathrm{train})}$ are orthogonal to the leading test-fold eigenvector of
  candidate $0$, the held-out Rayleigh CV score evaluates to $0$ on candidate $0$ (against
  population risk $-2$) and $-1$ on candidate $1$, causing the Rayleigh CV selector to choose the
  suboptimal candidate $1 \ne 0$ with probability $1$ for all $N_f \in \mathbb{N}$.
- **Sharp repaired formalization**:
  In [`CrossValidation.lean`](Papers/arxiv_2604_18402/CrossValidation.lean):
  - `KernelizedDiffusionMaps.rayleigh_cv_consistency_of_rayleigh_conc` proves finite-sample
    exponential consistency of the held-out Rayleigh CV selector under explicit sub-Gaussian
    concentration of the held-out Rayleigh quotients around $\mu_j^\infty$.
  - `KernelizedDiffusionMaps.rayleigh_cv_consistency_of_operator_conc` and
    `KernelizedDiffusionMaps.rkhs_rayleigh_cv_consistency_of_operator_conc` derive finite-sample
    exponential consistency (with explicit deflated effective rates `rayleighEffectiveRate`,
    `quadFormEffectiveRate`, and `rkhsRayleighEffectiveRate` and union-bound prefactors $4MrF$ and
    $8MrF$) directly from concentration of the test-fold operators
    $(\widehat{\Sigma}^{(f,\mathrm{test})}, \widehat{\mathcal{L}}_\lambda^{(f,\mathrm{test})})$ and
    training-fold eigenfunctions $\widehat{\phi}_j^{(f,\mathrm{train})}$ under uniform denominator
    coercivity $\delta_L > 0$ and norm bounds $R_\phi, B_{\mathrm{op}}$.
  - `KernelizedDiffusionMaps.rkhs_rayleigh_cv_consistency_asymptotic` establishes convergence in
    probability of the RKHS held-out Rayleigh CV selector as $N_f \to \infty$.

## Source & Attribution

- **Title**: *Adaptive Kernel Selection for Kernelized Diffusion Maps*
- **Authors / Creators**: Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi
- **Copyright**: Copyright © 2026 the authors (retained under the terms of the CC BY 4.0 license)
- **Preprint & Version**: `arXiv:2604.18402v1` (<https://arxiv.org/abs/2604.18402>, submitted
  2026-04-20)
- **Journal Publication**: *Physica A: Statistical Mechanics and its Applications* 700 (2026) 131853,
  DOI `10.1016/j.physa.2026.131853` (<https://doi.org/10.1016/j.physa.2026.131853>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2604_18402.lean`,
  `Papers/arxiv_2604_18402/*.lean`, and `README.md`) is an AI-generated adaptation in
  which the mathematical definitions, theorems, and proofs of the source work were translated and
  formalized in Lean 4.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original authors or
  publisher is implied.
