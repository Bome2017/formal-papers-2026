# Curvatures of Curves in $\mathbb{R}^{2}$ Endowed with a Canonical Linear Connection

Lean 4 formalization (under standard Lean axioms) of the differential geometry of plane curves in $\mathbb{R}^2$ endowed with a canonical linear connection (`cl-connection`), covering Sections 1–5 of Muhittin Evren Aydin and Rafael López (`arXiv:2606.26864v1`).

## Formalization Notes

The following notes document four statement discrepancies identified while formalizing the compiled source `linear-connection.tex` (`arXiv:2606.26864v1`, 2026-06-25)—each citing the source location, providing a compiling Lean counterexample on genuine Euclidean carriers, and giving the amended theorem—together with minor hypothesis refinements made explicit during formalization.

### 1. Missing Orientation Sign in Proposition 3.1

- **Source location**: Section 3, Proposition 3.1.
- **Note**: For a non-metric `cl-connection` with $\mathbf{W} = (\cos\theta_0, \sin\theta_0)$, Proposition 3.1 states that $\kappa_t \equiv 0$ if and only if
  $$\gamma(s) = (-\sin\theta_0, \cos\theta_0)s + \vec{w}, \quad \vec{w} \in \mathbb{R}^2.$$
  Because $\langle \mathbf{W}, T(s)\rangle = 0$ with $\|T(s)\| = 1$ allows both unit vectors orthogonal to $\mathbf{W}$, namely $T(s) = \pm(-\sin\theta_0, \cos\theta_0)$, the reverse-oriented line $\gamma(s) = (\sin\theta_0, -\cos\theta_0)s + \vec{w}$ is also parametrized by arc length and satisfies $\kappa_t \equiv 0$.
- **Lean counterexample**: `Papers.arxiv_2606_26864.prop31_single_sign_counterexample` in [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean).
- **Formalized statement**: `Papers.arxiv_2606_26864.tangentialCurvature_eq_zero_iff_line_normal` in [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean), classifying $\kappa_t \equiv 0$ by $\gamma(s) = \pm(-\sin\theta_0, \cos\theta_0)s + w$.

### 2. First-Coordinate Sign in Theorem 3.2, Corollary 3.3, Theorem 5.1, and Theorem 5.4

- **Source location**: Section 3, Theorem 3.2 (Eq. (9)), Corollary 3.3 (Eq. (14)), Section 5, Theorem 5.1 (Eq. (33)), and Theorem 5.4 (Eq. (34)).
- **Note**: Equation (9) writes $\pm$ in front of both coordinates inside $R_{\theta_0}(\cdot, \cdot)$:
  $$\gamma(s) = R_{\theta_0} \circ \left(\pm \int^s f(t)\,dt, \, \pm\int^s \sqrt{1 - f(t)^2}\,dt\right), \quad f(s) = \frac{k(s)}{(m+n)(\gamma(s))}.$$
  If the minus sign is taken in the first coordinate, then $T(s) = R_{\theta_0}(-f(s), \pm\sqrt{1 - f(s)^2})$ and $\langle \mathbf{W}, T(s)\rangle = -f(s)$, yielding $\kappa_t(s) = -k(s) \neq k(s)$ whenever $k(s) \neq 0$ (as noted implicitly in the paper's own proof, which differentiates with $+f(s)$ in the first coordinate). The same $\pm$ sign in the first coordinate appears in Eqs. (14), (33) ($\pm \frac{s^2}{2\lambda}$), and (34) ($\pm \frac{\log s}{\lambda}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2606_26864.thm32_minus_first_coord_counterexample` in [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean),
  - `Papers.arxiv_2606_26864.thm51_minus_first_coord_counterexample` and `Papers.arxiv_2606_26864.thm54_minus_first_coord_counterexample` in [`ModifiedSpirals.lean`](Papers/arxiv_2606_26864/ModifiedSpirals.lean).
- **Amended statements**: `tangentialCurvature_eq_integral_form` and `const_tangentialCurvature_integral_form` in [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean), and `nablaClothoidCurve_tangentialCurvature`, `tangentialCurvature_eq_id_classification`, `logNablaSpiralCurve_tangentialCurvature`, and `tangentialCurvature_eq_inv_classification` in [`ModifiedSpirals.lean`](Papers/arxiv_2606_26864/ModifiedSpirals.lean), using $+\int_{s_0}^s f(t)\,dt$ in the first coordinate and $\varepsilon \int_{s_0}^s \sqrt{1 - f(t)^2}\,dt$ ($\varepsilon \in \{1, -1\}$) in the second coordinate.

### 3. Missing $\sqrt{2}$ Factor in the Levi-Civita Case of Corollary 4.6

- **Source location**: Section 4, Corollary 4.6.
- **Note**: Corollary 4.6 states that when $m = n = 0$ ($\nabla = \nabla^0$), a curve $\gamma$ has constant geodesic curvature $\kappa_g = c > 0$ if and only if $\kappa = \pm c$. Under Definition 1.3(2) (Eq. (4)), setting $m = n = 0$ gives $\kappa_g^2 = \kappa^2 + (-\kappa)^2 = 2\kappa^2$, i.e. $\kappa_g = \sqrt{2}|\kappa|$ (as used in Remark 2.6). Consequently, $\kappa_g = c > 0$ holds if and only if $\kappa = \pm c / \sqrt{2}$.
- **Formalized statement**: `Papers.arxiv_2606_26864.geodesicCurvature_eq_const_iff_of_leviCivita` in [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean).

### 4. Trigonometric vs. Hyperbolic Tangent Substitution in Example 4.7(ii)

- **Source location**: Section 4, Example 4.7(ii) (Eq. (29)).
- **Note**: For $\mathbf{W} = (1, 0)$, $m = 1$, $n = -1$, and $\kappa_g = 1$, the angle ODE $\theta'(s) = -\sin\theta(s) + \frac{\sqrt{2}}{2}$ under $\theta(s) = 2\arctan v(s)$ separates as
  $$\frac{2v'}{1 + v^2} = -\frac{2v}{1 + v^2} + \frac{\sqrt{2}}{2} \iff v' = \frac{\sqrt{2}}{4}\bigl((v - \sqrt{2})^2 - 1\bigr).$$
  Because of the $-1$ constant term, the solution uses the hyperbolic tangent $v_{\tanh}(u) = \sqrt{2} - \tanh(\frac{\sqrt{2}}{4}u)$ rather than the circular tangent $v(u) = \sqrt{2} + \tan(\frac{\sqrt{2}}{4}u)$ in Eq. (29). Substituting the circular tangent $v(u)$ gives $\kappa_g(s) = (3 + v(s)^2)/(1 + v(s)^2) > 1$ (e.g. $\kappa_g(0) = 5/3 \neq 1$).
- **Lean verification and repair**: `Papers.arxiv_2606_26864.example46_ii_curve_geodesicCurvature` (evaluating $\kappa_g$ of the circular-tangent curve (29) and showing $\kappa_g(0) = 5/3$) and `Papers.arxiv_2606_26864.example46_ii_repaired_geodesicCurvature` (proving $\kappa_g(s) = 1$ globally on $\mathbb{R}$ for the hyperbolic-tangent parametrization) in [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean).

### 5. Minor Hypothesis Refinements in Theorem 3.2, Corollary 3.3, and Theorem 4.1

- **Theorem 3.2 and Corollary 3.3 (Strict bound and local existence)**:
  - In the integral-representation theorems (`tangentialCurvature_eq_integral_form` and `const_tangentialCurvature_integral_form` in [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean)), the formalization assumes the strict inequality $|k(s) / (m + n)(\gamma(s))| < 1$ (respectively $|c / (m + n)(\gamma(s))| < 1$) on the connected open interval $I$, rather than the non-strict $|k| \le |m + n|$. This ensures that $\sqrt{1 - f^2}$ is strictly positive and smooth, keeping the normal sign $\varepsilon \in \{1, -1\}$ constant on $I$.
  - For general position-dependent $m + n$, existence and uniqueness (`existsUnique_local_curve_with_tangentialCurvature`) are proved locally on an open interval $(s_0 - \delta, s_0 + \delta)$ via Picard–Lindelöf under the strict initial condition $|k(s_0)| < |(m + n)(p_0)|$; when $m + n = \lambda \neq 0$ is constant, global quadrature existence on $I$ (`exists_curve_with_tangentialCurvature_of_add_const`) holds under $|k| < |\lambda|$.
- **Theorem 4.1 (Metric/non-metric dichotomy along $\gamma$)**:
  - In `isCLGeodesicOn_iff` ([`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean)), the geodesic classification on a connected open interval $I$ includes an explicit dichotomy hypothesis `hdich`: along the trace of $\gamma$, either $m + n$ vanishes identically on $I$ (the metric case) or $m + n$ is non-vanishing on a dense subset of $I$ (the non-metric case). This makes explicit the paper's Section 1 convention that a non-metric connection has no open subset where $m + n$ vanishes identically.

## Source & Attribution

- **Title**: *Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection*
- **Author(s)**: Muhittin Evren Aydin, Rafael López
- **Copyright**: Copyright © 2026 Muhittin Evren Aydin, Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26864 (`arXiv:2606.26864v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, propositions, theorems, corollaries, and worked examples across Sections 1–5 of `linear-connection.tex`, stated on `EuclideanSpace ℝ (Fin 2)` inside `namespace Papers.arxiv_2606_26864`.
- **Formalization notes**: Four minor sign, constant-factor, and closed-form ODE discrepancies in the preprint (with compiling counterexamples and amended statements), together with minor regularity and dichotomy refinements in Theorems 3.2 and 4.1, are documented in `## Formalization Notes`.

## Module & Section Correspondence

| Source (`linear-connection.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1, Eqs. `(1)`–`(4)`, Def. 1.1–1.3 | [`Basic.lean`](Papers/arxiv_2606_26864/Basic.lean) | `CLConnection`, `CLConnection.covDeriv`, `CLConnection.torsion_eq`, `CLConnection.metricDeriv_eq`, `IsUnitSpeedOn`, `unitTangent`, `unitNormal`, `frenetCurvature`, `tangentialCurvature`, `geodesicCurvature`, `IsCLGeodesicOn`, `isCLGeodesicOn_iff_covDeriv` |
| §2, Prop. 2.1 | [`Preliminaries.lean`](Papers/arxiv_2606_26864/Preliminaries.lean) | `tangentialCurvature_of_m_eq_zero`, `geodesicCurvature_of_m_eq_zero`, `tangentialCurvature_of_n_eq_zero`, `geodesicCurvature_of_n_eq_zero`, `tangentialCurvature_translate`, `geodesicCurvature_translate` |
| §2, Prop. 2.2 (Eq. (5)) | [`Preliminaries.lean`](Papers/arxiv_2606_26864/Preliminaries.lean) | `scaledCurve`, `isUnitSpeedOn_scaledCurve`, `frenetCurvature_scaledCurve`, `tangentialCurvature_scaledCurve`, `geodesicCurvature_sq_scaledCurve` |
| §2, Prop. 2.3 (Eq. (6)) | [`Preliminaries.lean`](Papers/arxiv_2606_26864/Preliminaries.lean) | `total_tangentialCurvature_eq_area_integral`, `total_tangentialCurvature_eq_zero_of_add_const` |
| §2, Prop. 2.5 & Rem. 2.6 (Eqs. (7)–(8)) | [`Preliminaries.lean`](Papers/arxiv_2606_26864/Preliminaries.lean) | `total_frenetCurvature_eq_two_pi`, `total_geodesicCurvature_ge`, `total_geodesicCurvature_ge_of_m_eq_n`, `total_geodesicCurvature_unitCircle_eq` |
| §3, Prop. 3.1 | [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean) | `tangentialCurvature_eq_zero_iff_line_normal`, `prop31_single_sign_counterexample` |
| §3, Thm. 3.2 (Eq. (9)) | [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean) | `tangentialCurvature_eq_integral_form`, `existsUnique_local_curve_with_tangentialCurvature`, `exists_curve_with_tangentialCurvature_of_add_const`, `thm32_minus_first_coord_counterexample` |
| §3, Cor. 3.3 (Eq. (14)) | [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean) | `const_tangentialCurvature_integral_form`, `const_tangentialCurvature_frenetCurvature_eq_zero_iff` |
| §3, Ex. 3.4 & Rem. 3.5 (Eq. (15)) | [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean) | `example34Curve`, `example34Curve_isUnitSpeedOn`, `example34Curve_tangentialCurvature`, `example34Curve_rot_pi_div_four_not_const_tangentialCurvature` |
| §3, Cor. 3.6 & Prop. 3.7 (Eqs. (16)–(18)) | [`TangentialCurvature.lean`](Papers/arxiv_2606_26864/TangentialCurvature.lean) | `tangentialCurvature_eq_frenetCurvature_iff`, `tangentialCurvature_eq_frenetCurvature_angle_iff`, `circle_const_tangentialCurvature_iff`, `circle_const_tangentialCurvature_sq_iff` |
| §4, Thm. 4.1 & Ex. 4.2 | [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean) | `isCLGeodesicOn_iff`, `example42Conn`, `example42Circle`, `example42_circle_isCLGeodesicOn` |
| §4, Thm. 4.3 (Eqs. (22)–(24)) | [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean) | `frenetCurvature_quadratic_of_geodesicCurvature`, `discriminant_nonneg_of_geodesicCurvature`, `frenetCurvature_eq_of_geodesicCurvature` |
| §4, Thm. 4.5 (Eq. (25)) | [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean) | `existsUnique_local_curve_with_geodesicCurvature` |
| §4, Cor. 4.6 & Ex. 4.7 (Eq. (29)) | [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean) | `frenetCurvature_eq_of_const_geodesicCurvature`, `geodesicCurvature_eq_const_iff_of_leviCivita`, `example46_i_angle_ode`, `example46_ii_curve_geodesicCurvature`, `example46_ii_repaired_geodesicCurvature` |
| §4, Thm. 4.8 (Eqs. (31)–(32)) | [`GeodesicCurvature.lean`](Papers/arxiv_2606_26864/GeodesicCurvature.lean) | `tangentialCurvature_eq_relAngle`, `geodesicCurvature_eq_relAngle` |
| §5, Thm. 5.1 & Rem. 5.3 (Eq. (33)) | [`ModifiedSpirals.lean`](Papers/arxiv_2606_26864/ModifiedSpirals.lean) | `nablaClothoidCurve`, `nablaClothoidCurve_isUnitSpeedOn`, `nablaClothoidCurve_tangentialCurvature`, `tangentialCurvature_eq_id_classification`, `nablaClothoidCurve_geodesicCurvature_sq`, `thm51_minus_first_coord_counterexample` |
| §5, Thm. 5.4 (Eq. (34)) | [`ModifiedSpirals.lean`](Papers/arxiv_2606_26864/ModifiedSpirals.lean) | `logNablaSpiralCurve`, `logNablaSpiralCurve_domain_bound`, `logNablaSpiralCurve_isUnitSpeedOn`, `logNablaSpiralCurve_tangentialCurvature`, `tangentialCurvature_eq_inv_classification`, `thm54_minus_first_coord_counterexample` |
