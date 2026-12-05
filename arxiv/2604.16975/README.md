# Convergence Theory for Hermite Approximations under Adaptive Coordinate Transformations

Lean 4 formalization of the convergence theory for Hermite expansions composed with adaptive
coordinate transformations from Yahya Saleh, *"Convergence theory for Hermite approximations under
adaptive coordinate transformations"* (`arXiv:2604.16975v1`).

## Formalization Notes

The notes below record formalization notes and mathematical discrepancies identified while formalizing
Yahya Saleh, *"Convergence theory for Hermite approximations under adaptive coordinate
transformations"* (`arXiv:2604.16975v1`, `Schwartz.tex`). Every
discrepancy below is accompanied by a compiling Lean 4 counterexample on canonical carriers and a
formalized amended statement inside `namespace Papers.arxiv_2604_16975`.

---

### 1. Essential Surjectivity and Absolute Jacobian in the Riesz-Basis Characterization (Section 2, Theorem 2.1, lines 512–527)

- **Compiled source statement (`Schwartz.tex`, lines 512–527)**:
  For a differentiable map $g : \Omega \to \mathbb{R}$ on an open unbounded subset
  $\Omega \subseteq \mathbb{R}$ with $g'$ bounded almost everywhere, the induced sequence
  $(\phi_n)_{n=0}^\infty = (h_n \circ g)_{n=0}^\infty$ is stated to form a Riesz basis of
  $L^2(\Omega)$ if and only if $g$ is injective and $g'$ is bounded away from zero almost
  everywhere, with dual basis $(\tilde{\phi}_n)_{n=0}^\infty = (\phi_n g')_{n=0}^\infty$ in
  (2.3).
- **Note**:
  1. **Essential surjectivity onto $\mathbb{R}$**: When $\Omega = \mathbb{R}$, differentiability,
     injectivity, and $|g'(x)| \ge k > 0$ almost everywhere automatically imply $g(\mathbb{R}) =
     \mathbb{R}$ (`surjective_of_injective_deriv_lower_bound`). On a proper open unbounded subset
     $\Omega \subsetneq \mathbb{R}$, however, $g(\Omega)$ can omit a set of positive Lebesgue
     measure, in which case $(\phi_n)_{n=0}^\infty$ fails to be dense in $L^2(\Omega)$ (and the
     composition operator $C_g$ has a nontrivial kernel).
  2. **Sign of $g'$ in the dual basis**: Because $\int_\Omega (u \circ g)(x) |g'(x)| \, dx =
     \int_{g(\Omega)} u(y) \, dy$, the biorthogonal dual family is $(\phi_n |g'|)_{n=0}^\infty$;
     the signed expression $(\phi_n g')_{n=0}^\infty$ agrees with it when $g' \ge 0$ almost
     everywhere, but negates the expansion when $g' < 0$ almost everywhere.
- **Lean 4 counterexamples (`Papers/arxiv-2604.16975/AdaptiveHermiteBases.lean`)**:
  - `Papers.arxiv_2604_16975.not_isRieszBasis_inducedHermite_Ioi_id`: on the open unbounded
    half-line $\Omega = (0, \infty)$ with $g(x) = x$, all hypotheses hold ($g'(x) = 1$), yet
    $(\phi_n)_{n=0}^\infty$ is not a Riesz basis of $L^2(0, \infty)$,
    $\langle \phi_0, \phi_0 g' \rangle_{L^2(0, \infty)} = 1/2 \ne 1$, and $C_g$ has a nontrivial
    kernel.
  - `Papers.arxiv_2604_16975.hasSum_signedDual_neg_id_eq_neg`: on $\Omega = \mathbb{R}$ with
    $g(x) = -x$, $\sum_{n=0}^\infty \langle \phi_0, \phi_n g' \rangle_{\mathbb{R}} \phi_n =
    -\phi_0 \ne \phi_0$.
- **Amended formalization**:
  - `Papers.arxiv_2604_16975.isRieszBasis_inducedHermite_iff` (requiring $\mathrm{vol}(\mathbb{R}
    \setminus g(\Omega)) = 0$ on general open $\Omega \subseteq \mathbb{R}$),
  - `Papers.arxiv_2604_16975.isRieszBasis_inducedHermite_univ_iff` (without an extra surjectivity
    hypothesis when $\Omega = \mathbb{R}$), and
  - `Papers.arxiv_2604_16975.hasSum_inducedHermiteLp_expansion` /
    `Papers.arxiv_2604_16975.hasSum_inducedHermiteLp_signed_expansion`.

---

### 2. Off-Axis Growth Control and Upper-Bound Form in the Entire-Function Estimate (Section 3, Theorem 3.2, lines 653–675)

- **Compiled source statement (`Schwartz.tex`, lines 653–675)**:
  If $f \in L^2(\mathbb{R})$ admits an entire extension to $\mathbb{C}$ satisfying
  $|f(x)| \le c \exp(-\alpha |x|^\gamma)$ for all $x \in \mathbb{R}$ with $c, \alpha > 0$ and
  $\gamma \ge 1$, then $|\langle f, h_n \rangle_{\mathbb{R}}| \sim c' \exp(-\nu n^\kappa)$ for
  constants $c', \nu > 0$ and $\kappa = \gamma / 2$ ($1 \le \gamma < 2$), $\kappa = 1$
  ($\gamma = 2$), or $\kappa = \gamma / (2(\gamma - 1))$ ($\gamma > 2$).
- **Note**:
  1. **Need for off-axis growth control**: Real-axis decay $|F(x)| \le c \exp(-\alpha |x|^\gamma)$
     for an entire function $F : \mathbb{C} \to \mathbb{C}$ does not control the growth of $F$
     along vertical strips or sectors in $\mathbb{C}$. In particular,
     $F(z) = \exp(-z^2) \cos(\exp(2z^2))$ is entire on $\mathbb{C}$ and satisfies
     $|F(x)| \le \exp(-x^2)$ on $\mathbb{R}$ ($\gamma = 2$), yet its derivative grows like
     $x \exp(x^2)$ on $\mathbb{R}$, so $F|_{\mathbb{R}} \notin D(A)$ and its Hermite coefficients
     cannot satisfy any stretched-exponential upper bound $c' \exp(-\nu n^\kappa)$ ($\kappa > 0$).
  2. **Upper bound vs. two-sided asymptotic equivalence**: Even under strong off-axis control,
     individual Hermite coefficients can vanish (for example, $\langle h_0, h_n \rangle_{\mathbb{R}}
     = 0$ for all $n \ge 1$), so a universal statement holds as an upper bound
     $|\langle f, h_n \rangle_{\mathbb{R}}| \le c' \exp(-\nu n^\kappa)$ rather than a ratio
     asymptotic $|\langle f, h_n \rangle_{\mathbb{R}}| / (c' \exp(-\nu n^\kappa)) \to 1$.
- **Lean 4 counterexamples (`Papers/arxiv-2604.16975/HermiteLadder.lean`)**:
  - `Papers.arxiv_2604_16975.oscillatoryEntireGaussian_toLp_not_mem_hermiteAnnihilationPMap_domain`
    and `Papers.arxiv_2604_16975.not_exists_exp_hermite_coeff_bound_oscillatoryEntireGaussian`:
    formalizes $F(z) = \exp(-z^2) \cos(\exp(2z^2))$ and proves its Hermite coefficients admit no
    upper bound $c' \exp(-\nu n^\kappa)$ for any $c', \nu, \kappa > 0$.
  - `Papers.arxiv_2604_16975.not_exists_tendsto_ratio_hermiteFunctionLp_zero`: proves that
    $f = h_0$ satisfies the Gaussian growth condition at $\gamma = 2$, yet no $c', \nu > 0$ makes
    $|\langle h_0, h_n \rangle_{\mathbb{R}}| / (c' \exp(-\nu n)) \to 1$.
- **Amended formalization (`Papers/arxiv-2604.16975/HermiteConvergence.lean`)**:
  - `Papers.arxiv_2604_16975.HasEntireHermiteGrowth` (explicit strip/sectoral off-axis growth
    bounds in $\mathbb{C}$) and
  - `Papers.arxiv_2604_16975.exists_hermite_coeff_bound_of_hasEntireHermiteGrowth` /
    `Papers.arxiv_2604_16975.exists_hermiteProj_error_bound_of_hasEntireHermiteGrowth`.

---

### 3. Regularity and Derivative Control in Optimal-Transport Decay Matching (Section 4.2, Theorem 4.2 and Corollary 4.1, lines 759–837)

- **Compiled source statements (`Schwartz.tex`, lines 759–837)**:
  - Theorem 4.2 states that if $f : \Omega \to \mathbb{R}$, $f \in L^2(\Omega)$ has
    decay at most exponential along the real axis, there exists a diffeomorphism
    $g : \Omega \to \mathbb{R}$ such that $W_{g^{-1}} f$ has Gaussian decay along the real axis,
    with proof defining $p(x) \propto f(x)^2 + \exp(-\exp(x^2))$ on $\mathbb{R}$ and stating that
    $g = K^{-1} \circ P$ is Lipschitz continuous and smooth.
  - Corollary 4.1 deduces that for smooth $f \in L^2(\Omega)$, $W_{g^{-1}} f$ is a
    Schwartz function (giving spectral convergence) and, if $W_{g^{-1}} f$ admits an entire
    extension to $\mathbb{C}$, geometric convergence holds.
- **Note**:
  1. **Domain and regularity of $g = K^{-1} \circ P$**: The transport density $p$ is normalized
     over $\mathbb{R}$ ($\Omega = \mathbb{R}$), and the differentiability order of $g = K^{-1}
     \circ P$ matches that of $f$: continuity of $f$ yields a $C^1$ diffeomorphism
     (`contDiff_one_monotoneTransportMap`), whereas $C^\infty$ smoothness of $f$ yields a
     $C^\infty$ diffeomorphism (`contDiff_top_monotoneTransportMap`). Moreover, when $f$ decays
     algebraically (e.g., $f(x) = (1 + x^2)^{-1}$), $(g^{-1})'(y)$ is unbounded rather than
     globally Lipschitz (`not_antilipschitzWith_monotoneTransportMap_inv_one_add_sq`).
  2. **Derivative oscillations and off-axis entire growth in Corollary 4.1**: As
     illustrated by $f(x) = \exp(-x^2) \cos(\exp(2x^2))$ above, $C^\infty$ smoothness and Gaussian
     pointwise decay on $\mathbb{R}$ do not prevent rapid frequency oscillations in higher
     derivatives, so membership of $W_{g^{-1}} f$ in $\mathscr{S}(\mathbb{R})$ (or in $D(A^l)$ for
     all $l \in \mathbb{N}$) and off-axis complex growth (`HasEntireHermiteGrowth`) for an entire
     extension of $W_{g^{-1}} f$ must be stated explicitly.
- **Amended formalization (`Papers/arxiv-2604.16975/CoordinateTransforms.lean` and `Papers/arxiv-2604.16975/AdaptiveConvergence.lean`)**:
  - `Papers.arxiv_2604_16975.exists_openC1Diffeomorph_hasGaussianDecay_pullback` (with $C^1$
    regularity for continuous $f \in L^2(\mathbb{R})$ and $C^\infty$ regularity when
    `ContDiff ℝ ∞ f`) and
  - `Papers.arxiv_2604_16975.exists_openC1Diffeomorph_spectral_and_geometric_convergence`.

---

### 4. Strict Power-Law Inequality at $x = 0$ and Dual Riesz Projection Constant (`Section 4.2`, lines 857, 865; `Appendix A.1`, line 1301)

- **Compiled source statements (`Schwartz.tex`, lines 857, 865, and 1301)**:
  1. Following (4.2), for $g(x) = x / (x^2 + \varepsilon)^\beta$ with
     $\varepsilon > 0$ and $\beta < 1/2$, the text states $|g(x)| < |x|^{1 - 2\beta}$ for
     $\beta > 0$ and $|g(x)| > |x|^{1 - 2\beta}$ for $\beta < 0$ for any $x \in \mathbb{R}$.
  2. In Appendix A.1 (Remark, line 1301), for $\tilde{P}_{N,C} f:= \sum_{n=0}^{N-1}
     \langle f, C_g h_n \rangle_\Omega (C_g h_n) g'$, the error bound is written as
     $\|f - \tilde{P}_{N,C} f\|_{L^2(\Omega)} \le
     \|C_{g^{-1}}(f / g') - P_N(C_{g^{-1}}(f / g'))\|_{L^2(\mathbb{R})}$.
- **Note**:
  1. At $x = 0$, both $|g(0)|$ and $|0|^{1 - 2\beta}$ equal $0$, so strict inequalities hold for
     $x \ne 0$ and non-strict inequalities hold on all of $\mathbb{R}$.
  2. Since $f - \tilde{P}_{N,C} f = |g'| \cdot C_g \big(C_g^{-1}(f / |g'|) -
     P_N(C_g^{-1}(f / |g'|))\big)$, multiplying by $|g'|$ contributes $\|g'\|_{L^\infty(\Omega)}
     \le K$ and $C_g$ contributes $\|C_g\| \le k^{-1/2}$, yielding the sharp prefactor
     $K k^{-1/2}$ (which equals $1$ when $k = K = 1$, but exceeds $1$ in general).
- **Lean 4 counterexample & repaired formalization**:
  - `Papers.arxiv_2604_16975.abs_powerLawTransform_lt_rpow` /
    `Papers.arxiv_2604_16975.rpow_lt_abs_powerLawTransform` (for $x \ne 0$) and
    `Papers.arxiv_2604_16975.abs_powerLawTransform_le_rpow` /
    `Papers.arxiv_2604_16975.rpow_le_abs_powerLawTransform` (for all $x \in \mathbb{R}$).
  - `Papers.arxiv_2604_16975.not_norm_sub_dualRieszHermiteProjCLM_le_one`: for $\Omega =
    \mathbb{R}$, $g(x) = 2x$ ($k = K = 2$), $N = 0$, and $f(x) = 2 h_0(2x)$,
    $\|f - \tilde{P}_{0,C} f\|_{L^2(\mathbb{R})} = \sqrt{2} > 1 =
    \|C_{g^{-1}}(f / g') - P_0(C_{g^{-1}}(f / g'))\|_{L^2(\mathbb{R})}$, while
    `Papers.arxiv_2604_16975.norm_sub_dualRieszHermiteProjCLM_le` proves the sharp bound with
    factor $K k^{-1/2}$.

## Source & Attribution

- **Title**: *Convergence theory for Hermite approximations under adaptive coordinate transformations*
- **Author(s)**: Yahya Saleh
- **Copyright**: Copyright © 2026 Yahya Saleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16975 (`arXiv:2604.16975v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, constructions, lemmas, theorems, and
  corollaries from Sections 2–4 and Appendix A.1 of `Schwartz.tex`
  (`arXiv:2604.16975v1`), together with the analytic properties of the benchmark functions
  $f_1, f_2$ and one-dimensional invertible residual neural network (iResNet) blocks studied in
  Section 5. The numerical experiments (Adam optimization trajectories, quadrature discretizations,
  Morse oscillator eigenvalue computations, and empirical regression exponents in Figures 1, 2, 6
  and Tables 1, 2) are empirical computations and are outside the scope of this formalization.
- **Statement refinements**: Several statements in `arXiv:2604.16975v1` require mild additional
  hypotheses or modified constants to hold universally (such as essential surjectivity onto
  $\mathbb{R}$ on proper open subsets $\Omega \subsetneq \mathbb{R}$, off-axis growth control in
  $\mathbb{C}$ for entire-function coefficient bounds, derivative control for Schwartz regularity
  of transport pullbacks, and the $K k^{-1/2}$ prefactor in the dual Riesz projection bound).
  Each refinement is documented with a compiling Lean 4 counterexample and amended theorem in
  `## Formalization Notes`.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2604_16975` and are re-exported from
[Papers/arxiv-2604.16975.lean](Papers/arxiv_2604_16975/):

| Paper Section (`arXiv:2604.16975v1`) | Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Section 2 ((2.1), (2.2)), Appendix A.1 (Theorem A.1) | [`CompositionOperators.lean`](Papers/arxiv_2604_16975/CompositionOperators.lean) | Physicists' Hermite representation $h_n(x)$, quantum harmonic oscillator ODE, induced sequences $\phi_n = h_n \circ g$ and dual families, boundedness and invertibility of $C_g : L^2(\mathbb{R}) \to L^2(\Omega)$, automatic surjectivity on $\mathbb{R}$, and $C_g^{-1} = C_{g^{-1}}$. |
| Section 2 (Theorem 2.1, (2.3)) | [`AdaptiveHermiteBases.lean`](Papers/arxiv_2604_16975/AdaptiveHermiteBases.lean) | Necessary and sufficient Riesz-basis characterization for $(\phi_n)_{n=0}^\infty$ on open $\Omega \subseteq \mathbb{R}$ and on $\mathbb{R}$, biorthogonality and unique series expansions, orthonormality rigidity ($|g'| = 1$ a.e.), and counterexamples on $(0, \infty)$ and $g(x) = -x$. |
| Section 2 ((2.4)), Section 4.1 (Lemma 4.1) | [`WeightedComposition.lean`](Papers/arxiv_2604_16975/WeightedComposition.lean) | $C^1$ diffeomorphisms `OpenC1Diffeomorph Ω`, unitary weighted composition operators $W_g : L^2(\mathbb{R}) \simeqₗᵢ[ℝ] L^2(\Omega)$, whole-line inverse identity $W_g^{-1} = W_{g^{-1}}$, and the adaptive orthonormal Hermite Hilbert basis $(W_g h_n)_{n=0}^\infty$. |
| Section 3 (Theorem 3.1, Theorem 3.2) | [`HermiteLadder.lean`](Papers/arxiv_2604_16975/HermiteLadder.lean) | Truncated Hermite projections $P_N$, unbounded Dirac annihilation operator $A$ and iterates $A^l$, sharp $c = 1$ algebraic error bound $\|f - P_N f\|_{L^2(\mathbb{R})} \le (N^{\underline{l}})^{-1/2} \|A^l f\|_{L^2(\mathbb{R})}$, non-symmetry of $A$, and entire-function counterexamples. |
| Section 3 (Theorem 3.2), Section 5.1 ((5.1)) | [`HermiteConvergence.lean`](Papers/arxiv_2604_16975/HermiteConvergence.lean) | Off-axis complex growth class `HasEntireHermiteGrowth`, stretched-exponential Hermite coefficient and $L^2(\mathbb{R})$ projection bounds via Bargmann contour shifting, and instantiations for $h_0$ ($\gamma = 2$, $\kappa = 1$) and $f_2(x) = \sin(x + 6/5)\exp(-x^4/2 + x^2/2)$ ($\gamma = 4$, $\kappa = 2/3$). |
| Section 4.2 ((4.1), (4.2)), Section 2 ((2.5)), Section 5.1, Appendix A.1 | [`CoordinateTransforms.lean`](Papers/arxiv_2604_16975/CoordinateTransforms.lean) | Real-axis algebraic and exponential decay hierarchy, monotone optimal-transport diffeomorphism $g = K^{-1} \circ P$ and Gaussian decay of its regularized pullback, failure of bi-Lipschitzness for $(1 + x^2)^{-1}$, power-law transforms $x / (x^2 + \varepsilon)^\beta$ and temperate growth of inverses, and 1D iResNet bi-Lipschitz/derivative bounds. |
| Section 4.1 (Theorem 4.1), Section 4.2 (Theorem 4.2, Corollary 4.1), Section 5.1 ($f_1$), Appendix A.1 (Theorem A.2, Remark A.1) | [`AdaptiveConvergence.lean`](Papers/arxiv_2604_16975/AdaptiveConvergence.lean) | Equivalence principle $\|f - P_{N,W} f\|_{L^2(\Omega)} = \|W_g^{-1} f - P_N(W_g^{-1} f)\|_{L^2(\mathbb{R})}$, existence of optimal-transport diffeomorphisms yielding Gaussian pullback decay and spectral/geometric convergence, algebraic benchmark $f_1(x) = \sin(x + 6/5)/(1 + x^2)^4$, Riesz equivalence principle $\|f - P_{N,C} f\|_{L^2(\Omega)} \le k^{-1/2} \|C_g^{-1} f - P_N(C_g^{-1} f)\|_{L^2(\mathbb{R})}$, and sharp dual Riesz projection bound. |
