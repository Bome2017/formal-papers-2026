# Fast Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex Fluids

Lean 4 formalization of the mathematical results in Runkai Feng, Jie Shen, and Haijun Yu, *Fast Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex Fluids* (`arXiv:2602.07752v1`).

## Formalization Notes

The following four minor, repairable mathematical discrepancies were identified while formalizing Runkai Feng, Jie Shen, and Haijun Yu, *Fast Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex Fluids* (`arXiv:2602.07752v1`, `main.tex`). None affects the validity of the main analytical theorems (Lemma 3.1, Theorem 3.1, Theorem 3.2, or the FENE-QE closure identity); each discrepancy is verified by a machine-checked counterexample and paired with a sharp amended theorem under standard Lean axioms.

---

### 1. Equilibrium Normalization Constant $C_{eq}$ (Section 2, eq. (7), `main.tex:126`)

- **Stated in paper**: In eq. (7) (`main.tex:126`), the zero-flow equilibrium probability density on the unit ball $\Omega = \{\bm{q} \in \mathbb{R}^3 : |\bm{q}| \le 1\}$ is stated as
  $$f_{eq}(\bm{q}) = C_{eq}(1 - |\bm{q}|^2)^{b/2}, \qquad C_{eq} = \frac{\Gamma(b/2 + 5/2)}{2\pi^{3/2}\Gamma(b/2 + 1)}.$$
- **Note**: Evaluating the radial Beta integral in $\mathbb{R}^3$ gives
  $$\int_{\Omega} (1 - |\bm{q}|^2)^{b/2}\,\mathrm{d}\bm{q} = 4\pi \int_0^1 r^2 (1 - r^2)^{b/2}\,\mathrm{d}r = \frac{\pi^{3/2}\Gamma(b/2 + 1)}{\Gamma(b/2 + 5/2)}$$
  for every $b > -2$. Because of the extraneous factor of $2$ in the denominator of $C_{eq}$, the stated formula integrates to $1/2$ rather than $1$.
- **Lean verification & adjusted formulation**:
  - Exact integral: `Papers.arxiv_2602_07752.integral_feneWeight_unitBall` (`MomentClosures.lean`).
  - Counterexample: `Papers.arxiv_2602_07752.integral_cEqPaper_mul_feneWeight` and `Papers.arxiv_2602_07752.integral_cEqPaper_mul_feneWeight_ne_one` (`MomentClosures.lean`), showing $\int_\Omega C_{eq}^{\mathrm{paper}}(b)(1 - |\bm{q}|^2)^{b/2}\,\mathrm{d}\bm{q} = 1/2 \ne 1$ for all $b > -2$.
  - Adjusted formulation: `Papers.arxiv_2602_07752.cEqTrue` ($C_{eq}^{\mathrm{true}}(b) = \frac{\Gamma(b/2 + 5/2)}{\pi^{3/2}\Gamma(b/2 + 1)}$) satisfies `Papers.arxiv_2602_07752.integral_cEqTrue_mul_feneWeight`, normalizing $f_{eq}$ to unit mass $1$ on $\Omega$.

---

### 2. Intermediate Mass-Splitting Choice in Proof of Theorem 3.2, Case II (Section 3, Theorem 3.2, `main.tex:268`)

- **Stated in paper**: Theorem 3.2 (`main.tex:232–247`) states that for $1 < s < b/2$, the semi-implicit BDF2 scheme is stable whenever $\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$. In the proof (`main.tex:268`), the authors write:
  > *"Specifically, we set $\frac{3}{4\Delta t} = \frac{1}{4\Delta t} + \frac{b - 2s}{\mathrm{De}}\gamma$ (implying $\gamma = \frac{\mathrm{De}}{2\Delta t(b - 2s)}$). The stability condition $\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$ ensures that $\gamma > \gamma(s)$."*
- **Note**: From $\gamma = \frac{\mathrm{De}}{2\Delta t(b - 2s)}$, the inequality $\gamma > \gamma(s)$ holds if and only if $\Delta t < \frac{\mathrm{De}}{2(b - 2s)\gamma(s)}$, which is a factor of $3$ stricter than the stated threshold $\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$. For example, at $\Delta t = \frac{\mathrm{De}}{(b - 2s)\gamma(s)}$, the stated condition $\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$ holds, yet the proof's formula produces $\gamma = \frac{1}{2}\gamma(s) < \gamma(s)$. (Also, multiplying eq. (25) (`main.tex:277`) by $4\Delta t$ yields a dissipation prefactor $\frac{4\Delta t(b - 2s)}{\mathrm{De}}\beta(\gamma)$ rather than $2\Delta t\,\beta(\gamma)$ in eq. (21) (`main.tex:243`), though the literal eq. (21) estimate follows by rescaling $C$.)
- **Lean verification & adjusted formulation**:
  - Counterexample to the proof step: `Papers.arxiv_2602_07752.paper_proof_gamma_counterexample` (`BDF2Analysis.lean`), proving for all $1 < s < b/2$ and $\mathrm{De} > 0$ that $\Delta t = \frac{\mathrm{De}}{(b - 2s)\gamma(s)}$ satisfies $0 < \Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$ while $\gamma = \frac{\mathrm{De}}{2\Delta t(b - 2s)} < \gamma(s)$.
  - Adjusted formulation (proving Theorem 3.2 as stated): Theorem 3.2 itself is completely true under the exact stated threshold $\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$. Choosing $\gamma = \frac{1}{2}\left(\gamma(s) + \frac{3\mathrm{De}}{2(b - 2s)\Delta t}\right) > \gamma(s)$ and absorbing the borrowed mass term cleanly into the discrete Gronwall argument yields both the weighted dissipation bound and the literal eq. (21) (`main.tex:243`) bound in `Papers.arxiv_2602_07752.bdf2_stability_caseII` and the uniform-in-$\Delta t$ version `Papers.arxiv_2602_07752.bdf2_stability_caseII_uniform` (`BDF2Analysis.lean`).

---

### 3. Missing Factor of 2 in the FENE-P Spring Force Term (Section 5.2, eq. (40), `main.tex:410`)

- **Stated in paper**: Starting from the exact unclosed moment equation (eq. (38), `main.tex:399`),
  $$\frac{\mathrm{d}\bm{C}}{\mathrm{d}t} = \bm{K}\cdot\bm{C} + \bm{C}\cdot\bm{K}^\top + \frac{2}{\mathrm{De}}\bm{I} - \frac{2b}{\mathrm{De}}\left\langle\frac{\bm{q}\bm{q}}{1 - |\bm{q}|^2}\right\rangle,$$
  and applying the Peterlin pre-averaging approximation $\frac{1}{1 - |\bm{q}|^2} \approx \frac{1}{1 - \mathrm{tr}(\bm{C})}$ (eq. (39), `main.tex:406`), eq. (40) (`main.tex:410`) writes
  $$\frac{\mathrm{d}\bm{C}}{\mathrm{d}t} = \bm{K}\cdot\bm{C} + \bm{C}\cdot\bm{K}^\top + \frac{2}{\mathrm{De}}\bm{I} - \frac{b}{\mathrm{De}}\frac{\bm{C}}{1 - \mathrm{tr}(\bm{C})}.$$
- **Note**: Substituting eq. (39) (`main.tex:406`) into eq. (38) (`main.tex:399`) preserves the factor of $2$, giving $-\frac{2b}{\mathrm{De}}\frac{\bm{C}}{1 - \mathrm{tr}(\bm{C})}$. Dropping the factor of $2$ shifts the zero-flow equilibrium conformation tensor: at $\bm{K} = \bm{0}$ and the exact FENE-P equilibrium $\bm{C} = \frac{1}{b + 3}\bm{I}$ (for $b > 0, \mathrm{De} > 0$), the corrected right-hand side vanishes identically whereas the literal eq. (40) (`main.tex:410`) right-hand side equals $\frac{1}{\mathrm{De}}\bm{I} \ne \bm{0}$.
- **Lean verification & adjusted formulation**:
  - Exact unclosed spring term: `Papers.arxiv_2602_07752.moment_spring_term` (`MomentClosures.lean`).
  - Comparison & counterexample: `Papers.arxiv_2602_07752.feneP_equilibrium_factor_check` (`BDF2Analysis.lean`), proving both that the corrected $-\frac{2b}{\mathrm{De}}$ RHS vanishes at $\bm{C} = \frac{1}{b + 3}\bm{I}$ and that the literal eq. (40) (`main.tex:410`) $-\frac{b}{\mathrm{De}}$ RHS equals $\frac{1}{\mathrm{De}}\bm{I} \ne \bm{0}$.

---

### 4. Polar Bandwidth-2 Claim for Off-Diagonal Azimuthal Blocks ($m \ne m'$) (Appendix A.2–A.3, `main.tex:780` & `main.tex:818`)

- **Stated in paper**: After defining the polar sub-matrices $F_{00}, F_{01}, F_{02}, F_{12}, F'_{00}, F'_{02}, F'_{12}$ (`main.tex:768–779`), Appendix A.2 (`main.tex:780`) states:
  > *"The values are non-zero only for $|l - l'| \le 2$."*
  And Appendix A.3 (`main.tex:818`) concludes:
  > *"Since all constituent matrices $E$ and $F$ are block-banded with bandwidths of at most 2, the resulting matrices $U, V, W$ are guaranteed to be sparse."*
- **Note**: Associated Legendre polynomials $\bar{P}_l^m$ and $\bar{P}_{l'}^{m'}$ are orthogonal only when $m = m'$. When $m \ne m'$, the $F$ sub-matrices and the individual matrices $V_{ij}$ and $W_{ij}$ do **not** vanish for $|l - l'| > 2$. Specifically, at the valid even-degree index tuple $(v, l, m; v', l', m') = (0, 0, 0; 0, 4, 2)$ (where $|0 - 4| = 4 > 2$),
  $$(F_{00})_{0,0}^{4,2} \ne 0, \qquad (W_{11})_{0,0,0}^{0,4,2} \ne 0, \qquad (V_{11})_{0,0,0}^{0,4,2} \ne 0.$$
  Notably, these off-band terms cancel in the sum $V_{11} + W_{11}$ appearing in $D_{11}$: $(V_{11})_{0,0,0}^{0,4,2} + (W_{11})_{0,0,0}^{0,4,2} = 0$. Meanwhile, the polar bandwidth-2 claim **does** hold on all diagonal azimuthal blocks $m = m'$ for $F_{00}, F_{02}$ and for the entire matrix $U_{ij}$ (for all $i, j$ and all valid indices $v \le m \le l, v' \le m' \le l'$), and all four matrices $U_{ij}, V_{ij}, W_{ij}, D_{ij}$ satisfy exact azimuthal bandwidth-2 sparsity ($|m - m'| \le 2$).
- **Lean verification & adjusted formulation**:
  - Counterexamples & cancellation: `Papers.arxiv_2602_07752.matF00_zero_zero_four_two_ne_zero`, `Papers.arxiv_2602_07752.angularW_zero_zero_counterexample`, `Papers.arxiv_2602_07752.angularV_zero_zero_counterexample`, and `Papers.arxiv_2602_07752.angularV_add_angularW_zero_zero_cancel` (`AngularMatrices.lean`).
  - Sharp repaired sparsity theorems: `Papers.arxiv_2602_07752.matF00_diag_eq_delta`, `Papers.arxiv_2602_07752.matF02_diag_eq_zero_of_dist_gt_two`, `Papers.arxiv_2602_07752.angularU_eq_zero_of_dist_gt_two`, `Papers.arxiv_2602_07752.angularU_eq_zero_of_azimuthal_dist_gt_two`, `Papers.arxiv_2602_07752.angularV_eq_zero_of_azimuthal_dist_gt_two`, `Papers.arxiv_2602_07752.angularW_eq_zero_of_azimuthal_dist_gt_two`, and `Papers.arxiv_2602_07752.galerkinD_eq_zero_of_azimuthal_dist_gt_two` (`AngularMatrices.lean`).

## Source & Attribution

- **Title**: *Fast Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex Fluids*
- **Author(s)**: Runkai Feng, Jie Shen, Haijun Yu
- **Copyright**: Copyright © 2026 Runkai Feng, Jie Shen, Haijun Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07752v1 (`arXiv:2602.07752v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, lemmas, theorems, remarks, analytical derivations, and Appendix A matrix assembly and sparsity results from Sections 1–5, Section 6.1 (Method of Manufactured Solutions), and Appendix A of `main.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (weighted Sobolev spaces `WeightedSobolev.WeightedH1`, Lax–Milgram `IsCoercive.existsUnique_forall_eq`, discrete Gronwall inequalities, Jacobi polynomials, and associated Legendre polynomials).
- **Empirical / numerical content**: The neural network training protocol and empirical benchmarks, convergence tables, CDF contour/slice plots, and Remark 6.1 on discrete FENE-P numerical definiteness in Sections 5.4 and 6.2–6.4 are numerical simulations rather than mathematical theorems and are outside the scope of formal proof.
- **Minor source discrepancies**: Four minor, repairable discrepancies in the source preprint (equilibrium normalization constant $C_{eq}$ in eq. (7) (`main.tex:126`), an intermediate parameter-splitting step in the proof of Theorem 3.2 Case II, a missing factor of $2$ in the FENE-P spring term in eq. (40) (`main.tex:410`), and the blanket polar bandwidth-2 claim for off-diagonal azimuthal blocks in Appendix A) are verified by explicit Lean counterexamples and amended; see `## Formalization Notes`.

## Module Map

All public declarations live in `namespace Papers.arxiv_2602_07752` and are re-exported by `Papers/arxiv_2602_07752.lean`.

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | §§1–3 | `unitBall`, `feneWeight`, `feneMeasure`, `FeneL2`, `FeneH1`, `fenePotential`, `hasGradientAt_fenePotential`, `rateOfStrain`, `vorticityTensor`, `fEqD`, `cEqTrue`, `cEqPaper`, `gammaThreshold`, `betaDissipation`, `shen_quadratic_ge_beta`, `bdf2Bilin`, `bdf2Rhs`, `IsBDF2StepSolution`, `exists_nonzero_feneH1` |
| `ShenIdentity.lean` | §3 (Lemma 3.1) | Weighted Hardy embedding (`memLp_feneMeasure_sub_two`, `weightedNormSq_sub_two_le`), exact integration-by-parts identity (`shen_identity`), positivity bound (`shen_positivity`), continuity of the potential bilinear form (`abs_fenePotentialForm_le`, `fenePotentialCLM`) |
| `BDF2Analysis.lean` | §§2, 3, 5.2, 6.1 | Coercivity (`isCoercive_bdf2BilinCLM`), **Theorem 3.1** existence and uniqueness (`bdf2_existsUnique_solution`, `exists_valid_bdf2_params`), **Theorem 3.2** stability in Case I (`bdf2_stability_caseI`) and Case II (`bdf2_stability_caseII_uniform`, `bdf2_stability_caseII`, `paper_proof_gamma_counterexample`), **Remark 3.1** low-De scaling (`dtBound_tendsto_zero_of_fixed_s`, `dtBound_of_proportional_scaling`), weighted weak-form transformation (`weighted_weak_form_transform`), irrotational steady state (`fEqD_steady_state_flux_zero`), MMS verification (`mms_time_deriv`, `mms_spatial_flux_zero`), FENE-P factor check (`feneP_equilibrium_factor_check`) |
| `SpectralDiscretization.lean` | §§2, 4.1–4.3 | Spherical frame (`rHat`, `thetaHat`, `phiHat`) and radial map (`hasDerivAt_radial_map`, `integral_radial_substitution`), real spherical harmonics orthonormality (`azimuthalBasis_orthonormal`, `sphereInner_realSphericalHarmonic`), parity (`realSphericalHarmonic_parity`), head-tail symmetry reduction to even $l$ (`headTailSymmetry_iff_odd_zero`), JG1 and JGinf radial basis bandedness 7/5/5/5 (`jg1_radial*_eq_zero_of_dist_gt_*`, `jgInf_radial*_eq_zero_of_dist_gt_*`) and Galerkin decoupling (`mappedInner_basis_eq_galerkinA`, `galerkin{A,B,C}_*`) |
| `MomentClosures.lean` | §§2, 5.1–5.3, 6.3 | Unit-ball equilibrium integral and $C_{eq}$ repair (`integral_feneWeight_unitBall`, `integral_cEqTrue_mul_feneWeight`, `integral_cEqPaper_mul_feneWeight_ne_one`), conformation tensor symmetry/PSD/trace bounds (`conformationTensor_transpose`, `conformationTensor_posSemidef`, `trace_conformationTensor_lt_one`), exact unclosed moment equation (`moment_convection_term`, `moment_diffusion_term`, `moment_spring_term`, `hasSum_moment_spring_geom`), FENE-P expansion (`isBigO_feneP_expansion`), FENE-QE closure identity (`feneQE_closure_identity`, `feneQE_closure_identity_potential`), ODE reduction (`feneQE_ode_reduction`), polymer stress (`feneQE_polymerStress`), three-plane reflection symmetry (`fQE_reflectPlane_inv`), and coaxiality (`fQE_coaxiality`) |
| `AngularMatrices.lean` | §4.2, Appendix A | Azimuthal ($E$) and polar ($F$) sub-matrices, exact azimuthal sparsity, all 27 assembly identities for $U_{ij}, V_{ij}, W_{ij}$, off-diagonal polar bandwidth counterexamples and $V + W$ cancellation (`matF00_zero_zero_four_two_ne_zero`, `angularW_zero_zero_counterexample`, `angularV_zero_zero_counterexample`, `angularV_add_angularW_zero_zero_cancel`), and exact polar/azimuthal sparsity theorems (`matF00_diag_eq_delta`, `matF02_diag_eq_zero_of_dist_gt_two`, `angularU_eq_zero_of_dist_gt_two`, `angular{U,V,W}_eq_zero_of_azimuthal_dist_gt_two`, `galerkinD_eq_zero_of_azimuthal_dist_gt_two`) |
