# Waves Within a Network of Slowly Time-Modulated Interfaces (`arXiv:2603.27641v1`)

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing the compiled source `main-unformat.tex` (`arXiv:2603.27641v1`), together with their sharp repaired Lean 4 statements and compiling physical counterexamples on genuine carriers satisfying all standing assumptions of the paper.

---

### 1. Boundary Compliance-Rate Terms in Variational Identities `(IRv)`–`(IRvii)` and First-Order Willis Coupling

- **Source location (`arXiv:2603.27641v1`)**:
  - Appendix E, variational identities `(IRv)`–`(IRvii)`.
  - Section 4.a, first-order effective wave equation, Eq. (35).
- **Note**:
  Variational identities `(IRv)`–`(IRvii)` state that
  $$\langle -\alpha \partial_t P_1 \rangle - \sum_{\ell=1}^{N} m_\ell(t) \llangle \partial_t P_1 \rrangle_\ell = 0, \qquad
    \langle -\alpha \partial_{tt}^2 P_1 \rangle - \sum_{\ell=1}^{N} m_\ell(t) \llangle \partial_{tt}^2 P_1 \rrangle_\ell = 0, \qquad
    -\sum_{\ell=1}^{N} m_\ell'(t) \llangle \partial_t P_1 \rrangle_\ell = 0,$$
  by averaging $(\mathscr{P}_3) \times \partial_t P_1 - \partial_t(\mathscr{P}_1) \times P_3$ (and similarly with $\partial_{tt}^2 P_1$ and $(\mathscr{P}_4)$). However, differentiating the jump condition $\llbracket P_1 \rrbracket_\ell = c_\ell(t) \llangle \beta(1 + \partial_y P_1) \rrangle_\ell = c_\ell(t) \beta_0(t)$ with respect to time gives
  $$\llbracket \partial_t P_1 \rrbracket_\ell = c_\ell'(t) \beta_0(t) + c_\ell(t) \llangle \beta \partial_y(\partial_t P_1) \rrangle_\ell,$$
  with an extra inhomogeneous jump term $c_\ell'(t) \beta_0(t)$ (and $c_\ell''(t) \beta_0(t) + 2 c_\ell'(t) \beta_0'(t)$ for $\partial_{tt}^2 P_1$). Applying periodic integration by parts with jumps (Lemma 1, Eq. (16)) therefore leaves boundary compliance-rate terms:
  $$\langle -\alpha \partial_t P_1 \rangle - \sum_{\ell=1}^{N} m_\ell(t) \llangle \partial_t P_1 \rrangle_\ell
    = \beta_0(t) \sum_{\ell=1}^{N} c_\ell'(t) \llangle \beta \partial_y P_3 \rrangle_\ell,$$
  $$\langle -\alpha \partial_{tt}^2 P_1 \rangle - \sum_{\ell=1}^{N} m_\ell(t) \llangle \partial_{tt}^2 P_1 \rrangle_\ell
    = \sum_{\ell=1}^{N} \bigl(c_\ell''(t) \beta_0(t) + 2 c_\ell'(t) \beta_0'(t)\bigr) \llangle \beta \partial_y P_3 \rrangle_\ell,$$
  $$-\sum_{\ell=1}^{N} m_\ell'(t) \llangle \partial_t P_1 \rrangle_\ell
    = \beta_0(t) \sum_{\ell=1}^{N} c_\ell'(t) \llangle \beta \partial_y P_4 \rrangle_\ell.$$
  Consequently, in general multi-interface or asymmetric-density time-modulated media, the right-hand side of Eq. (34) does not vanish identically; instead, the $\mathcal{O}(\eta^1)$ macroscopic wave equation takes the Willis-coupled form
  $$\partial_t\bigl(\alpha_0(t) \partial_t \overline{u}_1\bigr) - \beta_0(t) \partial_{xx}^2 \overline{u}_1
    = 2 W(t) \partial_{xt}^2 \overline{u}_0 + W'(t) \partial_x \overline{u}_0,$$
  where $W(t) = -\langle \alpha \partial_t P_1 \rangle - \sum_{\ell=1}^N m_\ell(t) \llangle \partial_t P_1 \rrangle_\ell$. Notably, in the two principal regimes studied later in the paper — static compliances ($c_\ell' = c_\ell'' = 0$) and constant bulk density with zero interface inertia ($\alpha \equiv \text{const}$, $m_\ell \equiv 0$, as in Section 4.c and Section 5) — one indeed has $W(t) = W'(t) = 0$, so Eq. (35) holds without modification there.
- **Counterexample & repaired Lean declarations**:
  - **Counterexample** (`Papers/arxiv-2603.27641/Counterexamples.lean`, `counterexample_IRv_vi_vii_and_willis`): For $N = 2$ interfaces at $y_0 = 0, y_1 = 1/4$ on $[0, 1]$ with smooth positive bulk parameters $\alpha \equiv 1, \beta \equiv 1$, smooth strictly positive compliances $c_0(t) = 1, c_1(t) = 2 + \sin t$, and smooth nonnegative interface masses $m_0(t) = 2 + 2 \sin t, m_1(t) = 0$, evaluating at $t = 0$ gives `(IRv) = 1/16 ≠ 0`, `(IRvi) = -1/32 ≠ 0`, `(IRvii) = 1/16 ≠ 0`, $2 W(0) = 1/8 \neq 0$, and $W'(0) = 1/32 \neq 0$.
  - **Amended statements** (`Papers/arxiv-2603.27641/HighOrder.lean`): `variational_IRv_repaired`, `variational_IRvi_repaired`, `variational_IRvii_repaired`, `variational_IRv_vi_vii_of_static_compliance`, `variational_IRv_vi_vii_of_const_alpha_zero_inertia`, `first_order_effective_eq_general`, and `first_order_effective_eq_homogeneous`.

---

### 2. Sign of the Stiffness-Modulation Term in Proposition 2 (Bulk Energy Balance)

- **Source location (`arXiv:2603.27641v1`)**:
  - Section 4.c.2, Proposition 2 (bulk energy balance).
- **Note**:
  For a solution $U(X, T)$ of the dimensional second-order effective PDE,
  $$\rho \partial_{TT}^2 U - \bigl(E_0(T) + h^2 \rho \mathcal{B}_1(T)\bigr) \partial_{XX}^2 U
    - h^2 \rho \partial_T\bigl(\mathcal{B}_2(T) \partial_{XXT}^3 U\bigr) = F(X, T),$$
  differentiating the bulk energy
  $$\mathcal{E}(T) = \frac{1}{2}\int_{\mathbb{R}} \rho (\partial_T U)^2\,dX
    + \frac{1}{2}\int_{\mathbb{R}} \bigl(E_0(T) + h^2 \rho \mathcal{B}_1(T)\bigr)(\partial_X U)^2\,dX
    + \frac{h^2}{2}\int_{\mathbb{R}} \rho \mathcal{B}_2(T) (\partial_{XT}^2 U)^2\,dX$$
  gives $+\frac{1}{2}\int_{\mathbb{R}} (E_0'(T) + h^2 \rho \mathcal{B}_1'(T))(\partial_X U)^2\,dX + \int_{\mathbb{R}} (E_0 + h^2 \rho \mathcal{B}_1)(\partial_X U)(\partial_{XT}^2 U)\,dX$ from the second integral, where the cross term cancels $-\int_{\mathbb{R}} (E_0 + h^2 \rho \mathcal{B}_1)(\partial_{XX}^2 U)(\partial_T U)\,dX$ after spatial integration by parts. By contrast, for the dispersive $\mathcal{B}_2$ term, expanding $\partial_T(\mathcal{B}_2 \partial_{XXT}^3 U) = \mathcal{B}_2' \partial_{XXT}^3 U + \mathcal{B}_2 \partial_{XXTT}^4 U$ and integrating by parts contributes $-\int_{\mathbb{R}} h^2 \rho \mathcal{B}_2' (\partial_{XT}^2 U)^2\,dX$, which combines with $+\frac{h^2}{2}\int_{\mathbb{R}} \rho \mathcal{B}_2' (\partial_{XT}^2 U)^2\,dX$ to leave $-\frac{h^2}{2}\int_{\mathbb{R}} \rho \mathcal{B}_2' (\partial_{XT}^2 U)^2\,dX$. The energy balance equation in Proposition 2 writes a minus sign in front of both integrals, whereas the stiffness-modulation integral carries a **plus** sign:
  $$\frac{d}{dT}\mathcal{E}(T) = \mathcal{P}(T)
    + \frac{1}{2}\int_{\mathbb{R}} \bigl(E_0'(T) + h^2 \rho \mathcal{B}_1'(T)\bigr)(\partial_X U)^2\,dX
    - \frac{h^2}{2}\int_{\mathbb{R}} \rho \mathcal{B}_2'(T) (\partial_{XT}^2 U)^2\,dX.$$
- **Counterexample & repaired Lean declarations**:
  - **Counterexample** (`Papers/arxiv-2603.27641/Counterexamples.lean`, `counterexample_energy_balance_sign`): For $\rho = 1$, $h = 1$, $E_0(T) = 2 + \sin T > 0$, $\mathcal{B}_1 = \mathcal{B}_2 = 0$, and the smooth localized stationary field $U(X, T) = e^{-X^2}$ solving the dimensional second-order effective PDE with $F(X, T) = -(2 + \sin T)(4 X^2 - 2) e^{-X^2}$, one has $\partial_T U \equiv 0$, $\mathcal{P}(0) = 0$, and $\mathcal{E}'(0) = \frac{1}{2}\int_{\mathbb{R}} (\partial_X U)^2\,dX > 0$, whereas the right-hand side written in Proposition 2 evaluates to $-\frac{1}{2}\int_{\mathbb{R}} (\partial_X U)^2\,dX < 0$.
  - **Amended statement** (`Papers/arxiv-2603.27641/EnergyAndPWE.lean`): `energy_balance_repaired` (and corollary `energy_conserved_of_unmodulated`).

---

### 3. Stiffness Weight $\beta$ in the Perfect-Contact Reduction of Remark 2

- **Source location (`arXiv:2603.27641v1`)**:
  - Section 4.b, Remark 2 (perfect-contact reduction).
- **Note**:
  Under time-independent perfect contact ($c_\ell = m_\ell = 0$), the perfect-contact forcing formula in Remark 2 gives the coefficient of $\partial_{tttt}^4 \overline{u}_0$ in $\mathcal{F}(\overline{u}_0)$ as $-\langle \alpha P_3 \rangle$. Since $(\mathscr{P}_3)$ reads $\partial_y(\beta \partial_y P_3) + \langle \alpha \rangle - \alpha = 0$ with $\llbracket P_3 \rrbracket_\ell = \llbracket \beta \partial_y P_3 \rrbracket_\ell = 0$ and $\langle P_3 \rangle = 0$, multiplying by $P_3$ and integrating by parts over the unit cell yields
  $$-\langle \alpha P_3 \rangle = \langle \beta (\partial_y P_3)^2 \rangle,$$
  which reduces for constant $\beta \equiv \beta_c > 0$ to $\beta_c \langle (\partial_y P_3)^2 \rangle$. The first reduced formula omits the factor $\beta$ (writing $\langle (\partial_y P_3)^2 \rangle$), and the constant-$\beta$ specialization squares $\beta$ (writing $\langle (\beta \partial_y P_3)^2 \rangle$).
- **Counterexample & repaired Lean declarations**:
  - **Counterexample** (`Papers/arxiv-2603.27641/Counterexamples.lean`, `counterexample_remark3_perfect_contact`): On the single-interface unit cell with perfect contact ($c_0 = m_0 = 0$), constant stiffness $\beta(y) = 2 > 0$, and smooth positive density $\alpha(y) = 2 + \cos(2\pi y) \ge 1$, the unique zero-mean solution of $(\mathscr{P}_3)$ is $P_3(y) = -\frac{\cos(2\pi y)}{8\pi^2}$. Direct integration gives $-\langle \alpha P_3 \rangle = \langle \beta (\partial_y P_3)^2 \rangle = \frac{1}{16\pi^2}$, whereas $\langle (\partial_y P_3)^2 \rangle = \frac{1}{32\pi^2}$ and $\langle (\beta \partial_y P_3)^2 \rangle = \frac{1}{8\pi^2}$.
  - **Amended statements** (`Papers/arxiv-2603.27641/HighOrder.lean`): `perfect_contact_coeffB_eq` and `perfect_contact_const_beta`.

## Source & Attribution

- **Title**: *Waves within a network of slowly time-modulated interfaces: time-dependent effective properties, reciprocity and high-order dispersion*
- **Author(s)**: Michaël Darche, Raphaël Assier, Sébastien Guenneau, Bruno Lombard, Marie Touboul
- **Copyright**: Copyright © 2026 Michaël Darche, Raphaël Assier, Sébastien Guenneau, Bruno Lombard, Marie Touboul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27641 (`arXiv:2603.27641v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, cell problems, variational identities, two-scale asymptotic homogenization models, reciprocity theorems, mechanical energy balance laws, impedance-matching relations, and Plane Wave Expansion (PWE) spectral properties of `arXiv:2603.27641v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms or open-conjecture hypotheses.

- **Formalized mathematical content**: All definitions, lemmas, propositions, remarks, and analytical derivations across Sections 2–5 and Appendices A–E of `arXiv:2603.27641v1`.
- **Computational illustrations**: Section 5 also reports finite-difference / Strang-splitting numerical experiments and empirical dispersion diagrams; the continuous governing PDEs (second-order dimensional PDE and $2 \times 2$ velocity-stress system), sinusoidal effective parameter formulas, impedance-matching identity, and exact analytical solution of the diagonal relaxation step are formalized.
- **Statement discrepancies**: Three mathematical discrepancies in `arXiv:2603.27641v1` (Appendix E `(IRv)`–`(IRvii)` and Section 4.a Eq. (35); Section 4.c.2 Proposition 2; Section 4.b Remark 2) are documented with compiling physical counterexamples and sharp amended theorems in `## Formalization Notes` and `Counterexamples.lean`.

## Paper-to-Module Mapping

All Lean declarations reside in `namespace Papers.arxiv_2603_27641` and are exported by `Papers/arxiv-2603.27641.lean`:

| Paper section (`arXiv:2603.27641v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2 (Setting), Sections 3–4 & Appendices A, C, D definitions | `Defs.lean` | `InterfacePartition`, `jump`, `ifaceMean`, `cellMean`, `PiecewiseCont`, `PiecewiseC1`, `partialX` / `partialT` operators, `effectiveAlpha0` / `effectiveBeta0` / `effectiveRho0` / `effectiveE0` / `effectiveGammaM0` / `effectiveGammaC0`, `SolvesCellBVP`, `SolvesCellP1`–`SolvesCellP8`, `SolvesCellQ`, `willisCoupling`, `secondOrderForcing`, `coeffA`–`coeffG`, `limitParamB1` / `limitParamB2`, `bulkEnergy`, `externalPower` |
| Section 3.a (Two-scale analysis): Lemma 1 (Eq. (16)), Remark 1 | `JumpCalculus.lean` | `periodic_deriv`, `jump_zero_eq_of_periodic`, `ifaceMean_zero_eq_of_periodic`, `jump_mul_pos`, `cellMean_deriv_mul`, `cellMean_deriv_mul_expanded` (Lemma 1), `cellMean_deriv` (Remark 1), `PiecewiseC1.eq_const_of_deriv_zero_jump_zero` |
| Section 3.b (Leading-order effective model), Appendix A (dissipative cell problem), Appendices C–D (cell problems) | `CellProblems.lean` | `SolvesCellBVP.green_identity`, `SolvesCellBVP.const_flux_formula`, `SolvesCellP1.characterization`, `SolvesCellP2.add_deriv_eq_zero`, `SolvesCellP5.add_deriv_eq_zero`, `SolvesCellQ.characterization`, `SolvesCellBVP.unique_on_subintervals`, `exists_solvesCellBVP_zero_source`, `exists_solvesCellP1`, `exists_solvesCellQ` |
| Sections 3.a–3.c.2, Section 5.c (Remark 4 & impedance matching), Appendix A (Dissipation) | `LeadingOrder.lean` | `nondim_hooke_iff`, `nondim_momentum_iff`, `effectiveRho0_eq_nondim`, `effectiveE0_eq_nondim`, `order_neg2_indep_of_y`, `order_neg1_representation`, `leading_order_effective_wave_eq`, `leading_order_effective_wave_eq_div`, `nondim_leading_order_iff`, `effectiveRho0_perfect_contact`, `effectiveInvE0_perfect_contact`, `effectiveRho0_single`, `effectiveInvE0_single`, `leading_order_reciprocity`, `effectiveRho0_sinusoidal_single`, `effectiveInvE0_sinusoidal_single`, `impedance_matching_single`, `dissip_leading_order_effective_system`, `effectiveGammaC0_zero_dissip`, `zero_dissip_reduces_to_waveAdim0`, `dissip_matrix_system_iff`, `hasDerivAt_relaxSol`, `relaxSol_frozen` |
| Sections 4.a–4.c.1 (including Remark 2), Section 5.a (numerical PDE), Appendix E (Variational identities) | `HighOrder.lean` | `variational_IRiii`, `variational_IRiv`, `variational_IRv_repaired`–`variational_IRvii_repaired`, `variational_IRv_vi_vii_of_static_compliance`, `variational_IRv_vi_vii_of_const_alpha_zero_inertia`, `first_order_effective_eq_general`, `first_order_effective_eq_homogeneous`, `second_order_effective_eq`, `perfect_contact_secondOrderForcing`, `perfect_contact_coeffA_eq`, `perfect_contact_coeffB_eq` (repaired Remark 2), `perfect_contact_const_alpha`, `perfect_contact_const_beta`, `second_order_reciprocity` (Proposition 1), `limit_case_cellMean_deriv_P6`–`limit_case_cellMean_deriv_P8`, `limit_case_secondOrderForcing`, `limit_case_waveTotal2_simpl`, `dim_order2_iff_waveTotal2_simpl`, `dim_order2_iff_dim_order2Num`, `dim_order2_reciprocity` |
| Section 3.c.1 ($k$-gaps), Section 4.c.2 (Proposition 2), Appendix B (PWE, Remark 5) | `EnergyAndPWE.lean` | `limitParamB2_nonneg`, `bulkEnergy_nonneg`, `energy_balance_repaired` (amended Proposition 2), `energy_conserved_of_unmodulated`, `timeFourierCoeff_conj_neg`, `periodicInner_fourier_ortho`, `pwe_projection`, `pwe_eigenvalue_eq_of_wave_eq`, `pweMatrixP_isHermitian`, `pweMatrixQ_isHermitian`, `pweMatrixQ_posDef`, `pweMatrixP_posSemidef`, `pwe_generalized_eigenbasis`, `pwe_generalized_eigenvalue_real_nonneg` |
| Counterexamples & intended-domain witnesses (`## Formalization Notes`) | `Counterexamples.lean` | `counterexample_IRv_vi_vii_and_willis`, `counterexample_energy_balance_sign`, `counterexample_remark3_perfect_contact`, `nonvacuity_single_modulated_interface`, `nonvacuity_pwe_time_modulated` |
