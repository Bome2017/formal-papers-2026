# Convex Order Beyond Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures (`arXiv:2610.07404`)

Lean 4 formalization of the definitions, counterexamples, radial order reductions, and Gaussian-mixture convex order theorems from:

- **Olivier Guéant**, *Convex Order Beyond Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures*, `arXiv:2610.07404` (2026).

## Source & Attribution

- **Title**: *Convex Order Beyond Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures*
- **Author(s)**: Olivier Guéant
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.07404 (`arXiv:2610.07404`); arXiv math.ST (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, and theorems are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Covered**:
  - **Section 1**: Scalar and multivariate convex order (`ConvexOrderRV`) and increasing convex order (`IncreasingConvexOrderRV`), scalar stop-loss/put/absolute-deviation equivalences (`tfae_convexOrderRV_real`), one-dimensional projected convex order (`ProjectedConvexOrderRV`, **Definition 1**), $L^2$/$L^1$ covariance-order consequences, radial/elliptical and Gaussian equivalence, and bidirectional comparisons between a Gaussian distribution and a two-component Gaussian mixture.
  - **Section 2.1**: Open-convex-gauge boundary-support criterion (**Lemma 1**), Pinelis's $3$-point vs. $6$-point planar counterexample separating one-dimensional projected convex order from multivariate convex order (**Theorem 1**), and coordinate embedding into $\mathbb{R}^d$ for every $d \ge 2$.
  - **Section 2.2**: Angular integral representation of even positively $1$-homogeneous convex functions on $\mathbb{R}^2$ (**Lemma 2**), equality of expectations for symmetric planar distributions under one-dimensional projected convex order on homogeneous and positively homogeneous convex test functions (**Proposition 1**), and the non-symmetric extension to translated homogeneous convex test functions (**Proposition 2**).
  - **Section 2.3.1**: Multivariate convex order equivalence $R U_d \lesssim_{\mathrm{cx}} S U_d \iff R \lesssim_{\mathrm{icx}} S$ (**Proposition 3**), symmetric real convex order equivalence (**Lemma 3**), and projected convex order equivalence $R U_d \lesssim_{\mathrm{1d-proj-cx}} S U_d \iff R |V_d| \lesssim_{\mathrm{icx}} S |V_d|$ (**Proposition 4**).
  - **Section 2.3.2**: Two-point radial distributions, multivariate threshold $p_{\mathrm{cx}} = q(b - a)/(1 - a)$ (**Proposition 5**), projected threshold $p_{\mathrm{proj}}$ (**Proposition 6**), strict threshold gap $p_{\mathrm{cx}} < p_{\mathrm{proj}}$ (**Proposition 7**), and radial counterexamples in every dimension $d \ge 2$ with explicit witness $\varphi(x) = (\|x\| - a)_+$ (**Theorem 2**).
  - **Section 2.3.3**: Degree-$8$ perturbation polynomial $P$, derivative bound $|P'(s)| \le 13/14$ and induced density on $(0, 1)$ (**Lemma 4**), dimension reduction $|V_d| \stackrel{\mathcal{D}}{=} B_d |V_2|$ and $R |V_2| \lesssim_{\mathrm{icx}} S |V_2| \implies R |V_d| \lesssim_{\mathrm{icx}} S |V_d|$ (**Lemma 5**), and the absolutely continuous radial counterexample in every dimension $d \ge 2$ (**Proposition 8**).
  - **Section 3**: Orthogonal change of basis in dimension $d = 2$ simultaneous with Cholesky factorization (**Lemma 6**), normalized positive definite two-component Gaussian mixture equivalence in $d = 2$ (**Proposition 9**), preservation under square-root regularization (**Lemma 7**), reduction to Lipschitz convex test functions (**Lemma 8**), general $d = 2$ Gaussian vs. two-component Gaussian mixture theorem (**Theorem 3**), arbitrary-dimension change of basis (**Proposition 10**), arbitrary-dimension $d \ge 2$ Gaussian vs. two-component Gaussian mixture theorem (**Theorem 4**), the Jourdain–Pagès positive semidefinite block matrix characterization, and the common radial generator extension.
- **Not formalized**: Informal discussion and open questions in Section 4 (Concluding remarks) and author/funding statements.

## Module Mapping

| Source Section / Theorem | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2610_07404.lean` | Re-exports all modules under `Papers.arxiv_2610_07404` |
| Sec. 1.1–1.2 (Remark 1) | `Papers/arxiv_2610_07404/Orders.lean` | `extendedExpectation`, `IncreasingConvexOrderRV`, `ConvexOrderRV`, `tfae_convexOrderRV_real`, `convexOrderRV_iff_exists_martingaleCoupling` |
| Sec. 1.3 (Definition 1) | `Papers/arxiv_2610_07404/ProjectedOrders.lean` | `ProjectedConvexOrderRV`, `projectedConvexOrderRV_iff_sphere`, `loewner_le_of_projectedConvexOrderRV`, `IsSymmetricRV`, `IsRadialRV`, `tfae_convexOrderRV_multivariateGaussian` |
| Sec. 2.1 (Lem. 1, Thm. 1) | `Papers/arxiv_2610_07404/PlanarCounterexample.lean` | `gauge_boundary_support_criterion`, `pinelis_triangle_counterexample`, `pinelis_counterexample_in_dim` |
| Sec. 2.2 (Lem. 2, Props. 1–2) | `Papers/arxiv_2610_07404/PlanarAngularTests.lean` | `angular_representation_even_posHom`, `IsSymmetricRV.integral_even_posHom_le_of_projectedConvexOrderRV`, `projectedConvexOrderRV_iff_forall_translate_even_posHom` |
| Sec. 2.3.1 (Remark 6) | `Papers/arxiv_2610_07404/SphereUniform.lean` | `uniformSphereMeasure`, `firstCoordSphereLaw`, `firstCoordSphereLaw_abs_two_density`, `firstCoordSphereLaw_abs_factorization` |
| Sec. 2.3.1 (Props. 3–4, Lem. 3) | `Papers/arxiv_2610_07404/RadialOrders.lean` | `radial_convexOrderRV_iff`, `symmetric_real_convexOrderRV_iff`, `radial_projectedConvexOrderRV_iff` |
| Sec. 2.3.2 (Props. 5–7, Thm. 2) | `Papers/arxiv_2610_07404/RadialCounterexamples.lean` | `twoPointRadiusLaw01`, `twoPointRadiusLawAB`, `radialCxThreshold`, `radial_cx_threshold_iff`, `radialProjThreshold`, `projected_radial_threshold_iff`, `radial_threshold_strict_gap`, `radial_two_point_counterexample`, `radial_two_point_explicit_witness`, `exists_radial_counterexample_in_dim` |
| Sec. 2.3.3 (Lems. 4–5) | `Papers/arxiv_2610_07404/RadialPolynomialDensity.lean` | `perturbationPolyQ`, `perturbationPolyP`, `radialPolynomialDensity`, `radialPolynomialRadiusMeasure`, `radial_polynomial_density`, `radial_angular_factor_law`, `radial_angular_factor_reduction` |
| Sec. 2.3.3 (Prop. 8) | `Papers/arxiv_2610_07404/RadialPolynomialCounterexample.lean` | `stopLoss_planar_radialPolynomial_sub_uniform`, `stopLoss_half_radialPolynomialRadiusMeasure_sub_uniform`, `radial_polynomial_counterexample` |
| Sec. 3.1 (Lem. 6) | `Papers/arxiv_2610_07404/CholeskyBasis.lean` | `mixtureQuadObjective`, `planarOrthogonalMatrix`, `planar_cholesky_diagonal`, `planar_cholesky_exists` |
| Sec. 3.2 (Prop. 10) | `Papers/arxiv_2610_07404/MixtureCoupling.lean` | `exists_orthogonal_cholesky_diagonal`, `exists_orthogonal_sqrt_factorization_of_directional_le`, `mixtureWeightMatrix`, `directional_sqrt_le_iff_exists_block_posSemidef` |
| Sec. 1.4 & Sec. 3 (Props. 9–10, Lems. 7–8, Thms. 3–4) | `Papers/arxiv_2610_07404/GaussianMixtures.lean` | `gaussianMixture2`, `radialMixture2`, `tfae_gaussianMixture2_le_gaussian`, `projectedConvexOrderRV_gaussian_le_gaussianMixture2_iff`, `square_root_regularisation`, `lipschitz_tests_iff_convexOrderRV`, `dimension_two_normalised`, `dimension_two_gaussian_mixture`, `tfae_two_components_arbitrary_dimension`, `two_components_arbitrary_dimension`, `tfae_two_components_common_radial` |

## Formalization Notes

- **Angular representation (Lemma 2)**: `angular_representation_smooth` establishes the explicit `(h + h'') dθ` density representation for $C^2(\mathbb{R}^2 \setminus \{0\})$ functions, while `angular_representation_even_posHom` constructs the finite nonnegative Borel measure $\mu$ on $[0, \pi)$ for general even convex positively $1$-homogeneous functions via rotational mollification and Prokhorov weak compactness without formalizing the Schwartz-distribution identity $\mu = h + h''$ in the non-smooth case.
- **Dimension embedding in Theorem 1**: `pinelis_counterexample_in_dim` constructs the embedded counterexample measures in `EuclideanSpace ℝ (Fin d)` for every $d \ge 2$ without carrying a separate finite-support predicate in its theorem signature.
- **Arbitrary-dimension generalization (Theorem 4)**: `tfae_two_components_arbitrary_dimension` and `two_components_arbitrary_dimension` are proved for arbitrary `d : ℕ` (generalizing $d \ge 2$), and `dimension_two_normalised` and `dimension_two_gaussian_mixture` are obtained as specializations.
