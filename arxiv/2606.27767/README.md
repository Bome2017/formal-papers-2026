# Difference of Convex Programming in the Wasserstein Space with Applications to MMD Optimization

Formalization in Lean 4 of:

- **Title**: *Difference of Convex Programming in the Wasserstein Space with Applications to MMD Optimization*
- **Authors**: Clément Bonet, Pierre-Cyril Aubin-Frankowski, Youssef Mroueh
- **Source**: `arXiv:2606.27767v2` (submitted 2026-11-09, updated 2026-11-10; `cs.LG`, `math.OC`), <https://arxiv.org/abs/2606.27767>
- **Namespace**: `Papers.arxiv_2606_27767`

## Source & Attribution

- **Title**: *Difference of Convex Programming in the Wasserstein Space with Applications to MMD Optimization*
- **Author(s)**: Clément Bonet, Pierre-Cyril Aubin-Frankowski, Youssef Mroueh
- **Copyright**: Copyright © 2026 Clément Bonet, Pierre-Cyril Aubin-Frankowski, Youssef Mroueh (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2606.27767> (`arXiv:2606.27767v2`); arXiv `cs.LG`, `math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, and kernel decomposition examples in Sections 1–4, Appendices B–D, the Energy Distance decomposition of Appendix E.1, and Appendix F (Proofs) of `arXiv:2606.27767v2` are formalized on `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))` ($\mathcal{P}_2(\mathbb{R}^d)$) and `MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 μ` ($L^2(\mu)$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical benchmarks and numerical experiments (Section 5 and Appendix E) and the prose limitations discussion (Appendix A) are outside the scope of this formalization. See `## Formalization Notes` for source discrepancies identified in `arXiv:2606.27767v2` (paired with compiling counterexamples and amended theorems) as well as explicit formalization guards and hypothesis conventions.

## Formalization Notes

The notes below record mathematical discrepancies identified in the LaTeX sources (`neurips_2026.tex` and `appendix.tex`) of Clément Bonet, Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the Wasserstein Space with Applications to MMD Optimization* (`arXiv:2606.27767v2`), together with compiling Lean counterexamples on genuine carriers and the amended statements and explicit hypothesis conventions formalized in `Papers.arxiv_2606_27767`.

---

### 1. Indeterminate $0/0$ denominator at $\alpha = 0$ in Proposition 10 (`appendix.tex`, Line 41)

- **Source location**: `arXiv:2606.27767v2`, `appendix.tex`, Appendix B, Proposition 10 (unlabeled, lines 37–47; convergence display equation at lines 40–42).
- **Note**: Proposition 10 allows $0 \le \alpha \le \beta \le 1$, including $\alpha = 0$. At $\alpha = 0$, the denominator $(1 - \alpha)^{-k} - 1 = 1^{-k} - 1 = 0$ in $\frac{\alpha}{(1 - \alpha)^{-k} - 1}$ vanishes, making the middle expression at `appendix.tex:41` an indeterminate $0/0$ quotient (whereas its limit as $\alpha \to 0^+$ is $1/k$, matching the outer bound $\frac{1 - \alpha}{k}\mathcal{W}_{\mathcal{F}^+}(\nu, \mu_0)$ at $\alpha = 0$).
- **Lean counterexample**: `Papers.arxiv_2606_27767.erratum_alpha_zero_indeterminate` in [`MMDErrata.lean`](Papers/arxiv_2606_27767/MMDErrata.lean).
- **Amended formalization**: `Papers.arxiv_2606_27767.prop_cv_mirror_descent_wcccp` in [`WCCCP.lean`](Papers/arxiv_2606_27767/WCCCP.lean) states the sharp geometric rate when $0 < \alpha < 1$ and the sublinear bound $\frac{1 - \alpha}{k}\mathcal{W}_{\mathcal{F}^+}(\nu, \mu_0)$ for all $0 \le \alpha \le \beta \le 1$.

---

### 2. Radial domain endpoint $S_*$ vs. $S_*^2$ and omitted $S_*$ factor in Proof of Lemma 4 (`neurips_2026.tex`, Lines 484 & 531–537; `appendix.tex`, Lines 131–175, 241–247, 306–308, 470 & 1110–1124)

- **Source location**: `arXiv:2606.27767v2`, `neurips_2026.tex`, Table 1 (line 484) and Section 4 (lines 531–537); `appendix.tex`, Appendix D / D.1 (lines 131–175, 241–247, 306–308), Appendix E.1 (line 470), and Appendix F, Proof of Lemma 4 (lines 1110–1124).
- **Notes**:
  1. For a radial function $\psi(z) = q(\|z\|_2^2)$ evaluated at $z \in \Omega - \Omega$, the squared norm $s = \|z\|_2^2$ ranges over $[0, S_*^2]$ where $S_* = \sup_{x, y \in \Omega} \|x - y\|_2$, whereas `neurips_2026.tex` (lines 484, 531–537) and `appendix.tex` (lines 131–175, 241–247, 306–308, 470, 1110–1124) write $s \in [0, S_*]$ and evaluate $\overline{\Lambda}[q_\pm]$ and $\underline{\lambda}[q_-]$ at $S_*$ rather than $S_*^2$. When $S_* > 1$ (e.g., $\Omega = [-1, 1] \subset \mathbb{R}^1$, where $S_* = 2$ and $S_*^2 = 4$), $[0, S_*]$ omits squared distances in $(2, 4]$ and strictly underestimates $\overline{\Lambda}[q_+]$.
  2. In `appendix.tex` Appendix F, Proof of Lemma 4 (lines 1119 and 1124), the factor $S_*$ multiplying $4\alpha^2 \cosh(\alpha S_*)$ in $\Lambda_+$ and $4\alpha^2 \sinh(\alpha S_*)$ in $\Lambda_-$ is omitted (contrast the statement of Lemma 4 at lines 243 and 247).
- **Lean counterexample**: `Papers.arxiv_2606_27767.erratum_radial_domain_endpoint` in [`MMDErrata.lean`](Papers/arxiv_2606_27767/MMDErrata.lean).
- **Amended formalization**: `Papers.arxiv_2606_27767.lem_radialhessian` in [`RadialHessianBounds.lean`](Papers/arxiv_2606_27767/RadialHessianBounds.lean), `Papers.arxiv_2606_27767.lem_DCGaussian`, `Papers.arxiv_2606_27767.prop_DCGaussian_Jordan`, and `Papers.arxiv_2606_27767.lem_DCRiesz` in [`RadialKernelExamples.lean`](Papers/arxiv_2606_27767/RadialKernelExamples.lean), and `Papers.arxiv_2606_27767.prop_cv_mmd_radial_kernels` in [`MMDConvergence.lean`](Papers/arxiv_2606_27767/MMDConvergence.lean) parameterize by an arbitrary interval $I \subseteq \mathbb{R}$ containing $\{\|z\|_2^2 : z \in \Omega - \Omega\}$ (such as $[0, S_*^2]$) and prove the exact bounds with the $S_*^2$ factor.

---

### 3. Non-trivial initialization guard $0 < \mathcal{F}(\mu_0)$ in Proposition 16 (`appendix.tex`, Appendix D.3)

- **Source location**: `arXiv:2606.27767v2`, `appendix.tex`, Appendix D.3, Proposition 16.
- **Note**: Proposition 16 asserts that under local quadratic growth and the local Wasserstein PL inequality $\|\nabla_{W_2}\mathcal{F}(\mu)\|_{L^2(\mu)}^2 \ge 2m\mathcal{F}(\mu)$ on $\{\mu \in B_r(\nu) : \mathcal{F}(\mu) \le E_0\}$, one necessarily has $m \le L^2/\lambda$ and $q := 1 - \lambda m / L^2 \in [0, 1)$. When $E_0 = \mathcal{F}(\mu_0) = 0$ (i.e., initialization is already at the minimizer $\mu_0 = \nu$), the PL inequality holds vacuously on $\{\mu \in B_r(\nu) : \mathcal{F}(\mu) \le 0\} = \{\nu\}$ for arbitrarily large $m > 0$, so $m \le L^2/\lambda$ and $0 \le q$ require the non-trivial initialization guard $0 < \mathcal{F}(\mu_0)$.
- **Formalization**: `Papers.arxiv_2606_27767.prop_convnoncompact` in [`MMDLocalConvergence.lean`](Papers/arxiv_2606_27767/MMDLocalConvergence.lean) explicitly guards the conclusion $m \le L^2/\lambda \wedge 0 \le q$ with $0 < \mathcal{F}(\mu_0)$, and proves ball invariance and the linear convergence bounds for all iterates (witnessed by `nonvacuous_local_convergence_moving_wcccp`).

---

### 4. Global Euclidean gradient-Lipschitz / radial-Hessian norm hypotheses in radial MMD smoothness theorems

- **Source location**: `arXiv:2606.27767v2`, `neurips_2026.tex`, Section 4 (Proposition 9); `appendix.tex`, Appendix D.1 (Corollary 1) and Appendices D.2–D.3 (Proposition 14, Theorem 1, Proposition 15).
- **Note**: In the current Lean formalization, `pro_StrongConvexMMD` (Corollary 1), `pro_LipschitzProjection` (Proposition 14), `th_cv_stationary` (Theorem 1), `prop_cv_mmd_radial_kernels` (Proposition 9), `localInitAssumption_radial_mmd`, and `prop_convcompact_radial_mmd` (Proposition 15) state global Euclidean gradient-Lipschitz or radial-Hessian operator-norm bounds over all $z \in \mathbb{R}^d$ rather than restricting the smoothness bound to $\Omega - \Omega$. This directly accommodates globally smooth decompositions such as the Gaussian Jordan split (`prop_DCGaussian_Jordan`), the smoothed Riesz kernel (`lem_DCRiesz`), and the rational quadratic kernel (`lemma_DC_rational`), while the $\cosh/\sinh$ decomposition (`lem_DCGaussian`) is bounded on compact intervals $[0, R]$ and would require $\Omega - \Omega$-localized smoothness hypotheses for direct instantiation on compact $\Omega$.

## Section-to-Module Map

| Paper Reference (`arXiv:2606.27767v2`) | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1–2, App. B | Wasserstein gradient, Bregman divergence, total convexity, relative smoothness/convexity, Bregman–Wasserstein distance | [`WassersteinCalculus.lean`](Papers/arxiv_2606_27767/WassersteinCalculus.lean) | `IsWassersteinGradAt`, `wassersteinGrad`, `wassersteinBregmanDiv`, `IsTotallyConvex`, `IsTotallyConvexOn`, `IsTotallyConvexCurve`, `IsRelativelyConvexAlong`, `IsRelativelySmoothAlong`, `bregmanWassersteinDist` |
| Sec. 3, Props. 1–6 | WCCCP scheme, mirror-descent equivalence, descent lemma, critical points, sublinear convergence rates, inner GD, Luu et al. scheme | [`WCCCP.lean`](Papers/arxiv_2606_27767/WCCCP.lean) | `IsWCCCPStep`, `IsWCCCPSeq`, `prop_wdca_equivalent_md`, `prop_descent_lemma`, `prop_critical_point`, `prop_cv_stop_criteria`, `prop_cv_convexity_on`, `prop_cv_convexity`, `wcccpInnerGDStep_descent`, `prop_scheme_luu` |
| App. B–C, Props. 10–11, Def. 1, Prop. 12 | Bregman proximal point equivalence and Wasserstein DC Polyak–Łojasiewicz rate | [`WCCCP.lean`](Papers/arxiv_2606_27767/WCCCP.lean) | `prop_cv_mirror_descent_wcccp`, `theorem_cv_dca_bpp_v3`, `SatisfiesWassersteinDCPL`, `prop_wasserstein_DC_PL` |
| Sec. 3 Prop. 5 (nonsmooth), Sec. 3.4 Prop. 7 | Nonsmooth Proposition 5 (without W-differentiability of $\mathcal{F}^+$), convergence along generalized geodesics for $\mathcal{F}^+ = \mathcal{H} + \mathcal{G}$, moving Gaussian KL witness | [`WCCCPGeneralizedGeodesics.lean`](Papers/arxiv_2606_27767/WCCCPGeneralizedGeodesics.lean) | `wcccpGap_ge_of_isTotallyConvexCurveOn`, `prop_cv_convexity_nonsmooth_on`, `prop_cv_convexity_nonsmooth`, `negEntropyP2`, `IsWCCCPStepEReal`, `IsWCCCPSeqEReal`, `IsConvexAlongGeneralizedGeodesics`, `prop_cv_generalized_geodesics`, `prop_cv_generalized_geodesics_of_lip`, `nonvacuous_cv_generalized_geodesics` |
| Sec. 2, Sec. 4, App. D | Potential energy $\mathcal{V}(\mu)$ and interaction energy $\mathcal{W}(\mu)$ calculus on $\mathcal{P}_2(\mathbb{R}^d)$ | [`MMDDecomposition.lean`](Papers/arxiv_2606_27767/MMDDecomposition.lean) | `potentialEnergyP2`, `interactionEnergyP2`, `isWDifferentiable_potentialEnergyP2`, `isTotallyConvex_potentialEnergyP2`, `isWDifferentiable_interactionEnergyP2`, `isTotallyConvex_interactionEnergyP2` |
| Sec. 4 | Curve-based total convexity, squared MMD split, Luu et al. MMD DC split | [`RadialKernels.lean`](Papers/arxiv_2606_27767/RadialKernels.lean) | `isTotallyConvexCurveOn_potentialEnergyP2`, `isTotallyConvexCurveOn_interactionEnergyP2`, `mmdHalfSq`, `luuMmdFp`, `luuMmdFm`, `luuMmd_isTotallyConvex` |
| Sec. 4 Prop. 8, App. E.1, App. F Lemmas 8–9 | Translation-invariant MMD DC decomposition and Energy Distance DC decomposition | [`TranslationInvariantMMD.lean`](Papers/arxiv_2606_27767/TranslationInvariantMMD.lean) | `lemma_potential_int_cvx`, `lemma_quadratic_growth`, `prop_DC_radial_MMD`, `prop_DC_radial_MMD_on`, `energyDistanceHalf`, `prop_DC_energy_distance` |
| Sec. 4, App. D.1 Lemmas 2–3, Cor. 1 | Jordan second-derivative split, radial Hessian bounds, sufficient convexity, strong total convexity of radial MMD | [`RadialHessianBounds.lean`](Papers/arxiv_2606_27767/RadialHessianBounds.lean) | `jordanDecompPos`, `jordanDecompNeg`, `lem_radialhessian`, `lem_sufficient`, `pro_StrongConvexMMD` |
| Sec. 4 Table 1 & Lemma 1, App. D.1 Ex. 1, Lemmas 4–7, Prop. 13 | Smooth kernels (including joint $L = 2/h$ smoothness), Gaussian ($\cosh/\sinh$ power series and Jordan split), smoothed Riesz, and rational quadratic kernel DC bounds | [`RadialKernelExamples.lean`](Papers/arxiv_2606_27767/RadialKernelExamples.lean) | `example_decomposition_luu`, `example_decomposition_luu_joint_smooth`, `lem_DCGaussian`, `lemma_dc_gaussian_jordan`, `prop_DCGaussian_Jordan`, `lem_DCRiesz`, `lemma_DC_rational` |
| Sec. 4 Prop. 9, App. D.2–D.3 Prop. 14, Thm. 1, Assump. 1, Prop. 15, App. F Lemma 10 | Integral variance identity, Lipschitz continuity of $\nabla_{W_2}\mathcal{F}^+$, stationarity of WCCCP for MMD, compactness of $\mathcal{P}_2(\Omega)$, compact local convergence, W-differentiable continuity | [`MMDConvergence.lean`](Papers/arxiv_2606_27767/MMDConvergence.lean) | `lem_interlem`, `pro_LipschitzProjection`, `th_cv_stationary`, `prop_cv_mmd_radial_kernels`, `isCompact_P2Supported`, `wcccp_summable_step_and_grad_on`, `LocalInitAssumption`, `prop_convcompact`, `IsWDifferentiable.continuous` |
| App. D.3 Props. 15–16 | Radial-MMD instantiation of Assumption 1 & Prop. 15, local linear $W_2$-convergence under local quadratic growth and a local Wasserstein PL inequality (Prop. 16), intended-domain witnesses | [`MMDLocalConvergence.lean`](Papers/arxiv_2606_27767/MMDLocalConvergence.lean) | `localInitAssumption_radial_mmd`, `prop_convcompact_radial_mmd`, `ball_invariance_of_local_quad_growth`, `prop_convnoncompact`, `nonvacuous_gaussian_jordan_domain`, `nonvacuous_stationary_wcccp_dirac`, `nonvacuous_local_convergence_moving_wcccp` |
| App. B Prop. 10, Sec. 4, App. D.1, App. E.1, App. F | Compiling counterexamples for the two remaining `arXiv:2606.27767v2` source discrepancies | [`MMDErrata.lean`](Papers/arxiv_2606_27767/MMDErrata.lean) | `erratum_alpha_zero_indeterminate`, `erratum_radial_domain_endpoint` |
