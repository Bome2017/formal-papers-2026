# Chaplygin and Polytropic Kantowski–Sachs Solutions in Teleparallel $F(T)$ Gravity

Lean 4 formalization of the sound mathematical definitions, covariant teleparallel field
equations, fluid conservation laws, exact $c = 1$ power-law solutions, exponential asymptotic
analyses, leading-order viability criteria, and Case 2 refutations of `arXiv:2607.08343v1`,
omitting the broken two-mode reconstructed $F(T)$ formulas that depend on the refuted
Cauchy–Euler equations `\label{EulerChapPL}` (`chaplygin_polytropic_KS_FTvarxiv.tex:716`) and
`\label{EulerX}` (`chaplygin_polytropic_KS_FTvarxiv.tex:856`) (see [Formalization Notes](#formalization-notes) and
[Refuted Key Results](#refuted-key-results)):

* Alexandre Landry, *"Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel $F(T)$
  Gravity"*, `arXiv:2607.08343v1` (2026).

---

## Formalization Notes

This document records the source discrepancies and Case 2 universal refutations identified in
the compiled LaTeX source `chaplygin_polytropic_KS_FTvarxiv.tex` of:

* Alexandre Landry, *"Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel $F(T)$
  Gravity"*, `arXiv:2607.08343v1` (2026), https://arxiv.org/abs/2607.08343.

For each item below, the formalization provides compiling counterexamples or universal no-go
theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2607_08343`, together with amended statements wherever a sharp mathematical
repair exists.

---

### 1. Sign of the Radial/Angular Pressure Field Equations and Reduced Reconstruction Relation (Section 2.3, Eqs. (16)–(20))

* **Source location (`arXiv:2607.08343v1`)**:
  `chaplygin_polytropic_KS_FTvarxiv.tex`, Subsection 2.3:
  `\label{rhoeq}` (`chaplygin_polytropic_KS_FTvarxiv.tex:414`), `\label{preq}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:418`), `\label{pteq}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:422`, Eqs. (16)–(18)), and `\label{generalreduced}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:440`, Eq. (20)).
* **Discrepancy description**:
  Equations (16)–(18) are printed with $\kappa\rho = \mathrm{RHS}_{16}$,
  $-\kappa p_r = \mathrm{RHS}_{17}$, and $-\kappa p_t = \mathrm{RHS}_{18}$, followed by the reduced
  invariant relation Eq. (20):
  $$\partial_t \ln F_T = \frac{\kappa(\rho + p_r) + F_T\,\mathcal{G}_{rp}}{2(\dot{A}_3 / A_3)}.$$
  Adding the right-hand sides of Eqs. (16) and (17) cancels the $\pm\frac{1}{2}(F - T F_T)$ and
  $\pm F_T(1/A_3^2 + \dot{A}_3^2/A_3^2)$ terms to yield
  $-2 F_{TT}\dot{T}(\dot{A}_3/A_3) + F_T\,\mathcal{G}_{rp}$. With the printed minus sign
  $-\kappa p_r$ in Eq. (17), the left-hand sum is $\kappa(\rho - p_r)$ rather than
  $\kappa(\rho + p_r)$, and similarly the Bianchi identity derived from the symmetric field
  equations requires $+\kappa p_r = \mathrm{RHS}_{17}$ and $+\kappa p_t = \mathrm{RHS}_{18}$ to
  yield the anisotropic energy-conservation law $\dot{\rho} + H_2(\rho + p_r) + 2 H_3(\rho + p_t) = 0$
  (reducing to $\dot{\rho} + (H_2 + 2 H_3)(\rho + p) = 0$ when $p_r = p_t = p$) rather than
  flipping the sign of the pressure terms.
* **Lean counterexamples**:
  * `Papers.arxiv_2607_08343.erratum_preq_reduced_sign_counterexample` in
    `Papers/arxiv_2607_08343/KantowskiSachsFieldEquations.lean` (constructed on the smooth viable
    nonlinear Lagrangian $F(T) = -2 + T^2 / 128$ with $F_T > 0$, $F_{TT} > 0$, $A_2(t) = t^2$,
    $A_3(t) = t$, $\kappa = 1$, $\rho = 2$, $p_r = 1$ at $t = 1$, where $T = 8$ and
    $\mathcal{G}_{rp} = 4 \neq 0$, giving a counterexample to both Eq. (20) formulas with and without dividing
    $-\kappa(\rho + p_r)$ by $F_T$).
  * `Papers.arxiv_2607_08343.erratum_preq_pteq_conservation_counterexample` in
    `Papers/arxiv_2607_08343/KantowskiSachsFieldEquations.lean` (showing on the exact all-3-KS
    Chaplygin-gas solution $F(T) = -2 + T^2 / 128$, $A_2(t) = t^2$, $A_3(t) = t$, $\kappa = 1$,
    $A = 1$, $B = 1$, $\alpha = 0$ over $t > 0$ that the repaired $+\kappa p = \mathrm{RHS}_{17},
    \mathrm{RHS}_{18}$ obeys `IsKSFluidConservedOn`, whereas the printed $-\kappa p_{\mathrm{lit}}$
    violates KS fluid conservation at $t = 1$).
* **Lean amended statements**:
  `Papers.arxiv_2607_08343.ksFieldRHS_bianchi_identity`,
  `Papers.arxiv_2607_08343.isKSFluidConservedOn_of_ksFieldEquations`,
  `Papers.arxiv_2607_08343.ksDensityFieldRHS_add_ksRadialPressureFieldRHS`,
  `Papers.arxiv_2607_08343.ks_reduced_reconstruction_relation`, and
  `Papers.arxiv_2607_08343.ks_reduced_reconstruction_repaired` in
  `Papers/arxiv_2607_08343/KantowskiSachsFieldEquations.lean`.

---

### 2. Exponent Sign in the Integrated Polytropic Density Profile (Section 3.2, Eqs. (35)–(36))

* **Source location (`arXiv:2607.08343v1`)**:
  `chaplygin_polytropic_KS_FTvarxiv.tex`, Subsection 3.2:
  `\label{rhopolyV}` (`chaplygin_polytropic_KS_FTvarxiv.tex:546`), `\label{rhopolyn}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:551`, Eqs. (34)–(36)).
* **Discrepancy description**:
  For the polytropic equation of state $p(\rho) = K \rho^\Gamma$ ($\Gamma \neq 1$,
  $\Gamma = 1 + 1/n$), integrating $V \frac{d\rho}{dV} = -(\rho + K\rho^\Gamma)$ is stated to yield
  $$\rho_{\mathrm{poly}}(V) = \left[C V^{1-\Gamma} - K\right]^{\frac{1}{\Gamma - 1}} = \left[C V^{-1/n} - K\right]^n.$$
  Differentiating that formula yields $V \frac{d\rho_{\mathrm{poly}}}{dV} = -(\rho_{\mathrm{poly}} + K \rho_{\mathrm{poly}}^{2-\Gamma})$,
  which solves conservation for the conjugate exponent $2 - \Gamma$ rather than $\Gamma$. The
  exact solution for exponent $\Gamma$ replaces $\Gamma - 1$ by $1 - \Gamma$:
  $$\tilde{\rho}_{\mathrm{poly}}(V) = \left[C V^{\Gamma - 1} - K\right]^{\frac{1}{1 - \Gamma}} = \left[C V^{1/n} - K\right]^{-n}.$$
* **Lean counterexample**:
  `Papers.arxiv_2607_08343.mul_deriv_polytropicDensityV_ne_neg_add_polytropicPressure` in
  `Papers/arxiv_2607_08343/PolytropicFluid.lean` ($\Gamma = 2$, $C = 3$, $K = 1$, $V = 1$).
* **Lean amended statements**:
  `Papers.arxiv_2607_08343.isVolumeConservedOn_polytropicDensityV` (conservation for the
  conjugate-exponent $2 - \Gamma$ fluid) and
  `Papers.arxiv_2607_08343.isVolumeConservedOn_polytropicDensityV_two_sub` (conservation for the
  sign-corrected profile with exponent $\Gamma$) in `Papers/arxiv_2607_08343/PolytropicFluid.lean`,
  together with `polytropicDensityV_two_sub_powerLawVolumeOfT` and
  `polytropicDensityV_two_sub_expVolumeOfX`.

---

### 3. Power-Law Cauchy–Euler Equation and Two-Mode Table 2 Solutions (Section 4, Eq. (49) & Table 2 — Case 2 Refutation)

* **Source location (`arXiv:2607.08343v1`)**:
  `chaplygin_polytropic_KS_FTvarxiv.tex`, Section 4:
  `\label{EulerChapPL}` (`chaplygin_polytropic_KS_FTvarxiv.tex:716`, Eq. (49)),
  `\label{FChapEarly}` (`chaplygin_polytropic_KS_FTvarxiv.tex:741`), `\label{FChapLate}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:751`), `\label{FpolyHigh}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:772`), `\label{FbaroPL}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:782`), and Table 2 `\label{tabPL}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:803`).
* **Discrepancy description**:
  On the $c = 1$ power-law ansatz $A_2(t) = b_0 t^b$, $A_3(t) = c_0 t$, Eq. (49) claims that
  substituting into `\label{generalreduced}` (Eq. (20)) yields a second-order inhomogeneous
  Cauchy–Euler equation $T^2 F_{TT} + \gamma_1 T F_T + \gamma_0 F = \kappa \rho(T)$ with
  branch-dependent constants $(\gamma_1, \gamma_0)$, and Subsections 4.2–4.3 and Table 2 add two
  homogeneous modes $C_1 T^{m_1} + C_2 T^{m_2}$ to particular integrals.
  However:
  1. The exact reduced combination of Eqs. (16) and (17) (`ks_reduced_cauchyEuler_powerLaw_one`)
     has $\gamma_0 = 0$, $\gamma_1 = b/2$, and source $(T_*/4)(\mathrm{RHS}_{16} + \mathrm{RHS}_{17})$
     proportional to $\kappa(\rho + p_r)$ rather than $\kappa\rho$, while Eq. (16) itself is a
     *first-order* ODE in $T$ (`ksDensityFieldRHS_powerLaw_one_firstOrder`). Without invoking
     pressure isotropy $\mathrm{RHS}_{17} = \mathrm{RHS}_{18}$, Eqs. (16) and (17) alone cannot yield `cauchyEulerOp (γ₁ b₀ c₀ b) (γ₀ b₀ c₀ b) F T = κ ρ(t)`
     over $t > 0$ even for arbitrary branch-dependent $(\gamma_1, \gamma_0)$ and viable
     ($\rho > 0, F_T > 0, F_{TT} > 0$) smooth anisotropic models
     (`erratum_powerLaw_generalreduced_two_eq_no_go`). Moreover, under $\gamma_0 = 0$, no
     branch-dependent $\gamma_1(b_0, c_0, b)$ makes `cauchyEulerOp (γ₁ b₀ c₀ b) 0 F T = κ ρ(t)`
     hold even over all $t > 0$ with pressure isotropy and `IsKSFluidConservedOn` on the exact
     $b = 2 \neq 1$ Chaplygin solution (`erratum_powerLaw_reduced_gamma0_zero_no_go`).
  2. Combining Eq. (16) with pressure isotropy $\mathrm{RHS}_{17} = \mathrm{RHS}_{18}$ on any
     open interval $I \subseteq (0,\infty)$ **does** repair Eq. (49) with $\gamma_0 = -1/2$ and
     branch-dependent $\gamma_1 = (b^2 - 1 - 1/c_0^2)/(2(1 - b)) + 2(1 + 2b)/T_*$ for $b \neq 1$
     (`cauchyEulerOp_powerLaw_one_of_ne_one`), $\gamma_1 = 0$ (with $F_T = F_{TT} = 0$) for $b = 1$
     (`cauchyEulerOp_powerLaw_one_eq_one_of_open`), unified across all $b$ in
     `cauchyEulerOp_powerLaw_one_of_open`.
  3. Even where this $\gamma_0 = -1/2$ second-order identity holds, it is strictly weaker than the
     first-order density equation Eq. (16): adding two distinct nonzero homogeneous modes
     $C_1 T^{m_1} + C_2 T^{m_2}$ when $1 + 2b \neq 0$ and $T_* > 0$ cannot preserve
     $\mathrm{RHS}_{16}$ (`erratum_powerLaw_two_mode_no_go`).
* **Lean disproofs (Case 2)**:
  * `Papers.arxiv_2607_08343.erratum_powerLaw_generalreduced_two_eq_no_go` in
    `Papers/arxiv_2607_08343/PowerLawReconstruction.lean`.
  * `Papers.arxiv_2607_08343.erratum_powerLaw_reduced_gamma0_zero_no_go` in
    `Papers/arxiv_2607_08343/PowerLawReconstruction.lean`.
  * `Papers.arxiv_2607_08343.erratum_powerLaw_two_mode_no_go` in
    `Papers/arxiv_2607_08343/PowerLawReconstruction.lean`.
* **Sound / repaired counterparts and omitted dependents**:
  `cauchyEulerOp_powerLaw_one_of_ne_one`, `cauchyEulerOp_powerLaw_one_eq_one_of_open`,
  `cauchyEulerOp_powerLaw_one_of_open`, `ks_reduced_cauchyEuler_powerLaw_one`,
  `ksDensityFieldRHS_powerLaw_one_firstOrder`, `ks_powerLaw_chaplygin_exact_solution`,
  `ks_powerLaw_modChaplygin_exact_solution`,
  `exists_jointly_viable_ks_powerLaw_chaplygin_branch`, and
  `exists_jointly_viable_ks_powerLaw_modChaplygin_branch` establish the exact first-order,
  branch-dependent Cauchy–Euler, and coupled all-3-KS solutions. The dependent two-mode `F(T)`
  expressions (`\label{FChapEarly}`–`\label{FbaroPL}`, Table 2) are omitted.

---

### 4. Shifted Cauchy–Euler Chain-Rule Sign, Equation `\label{EulerX}`, and Finite Power-Sum Table 3 Solutions (Section 5, Eqs. (68)–(77) & Table 3 — Case 2 Refutation)

* **Source location (`arXiv:2607.08343v1`)**:
  `chaplygin_polytropic_KS_FTvarxiv.tex`, Section 5:
  `\label{EulerX}` (`chaplygin_polytropic_KS_FTvarxiv.tex:856`, Eqs. (68)–(70)),
  `\label{FChapEXPearly}` (`chaplygin_polytropic_KS_FTvarxiv.tex:877`), `\label{FChapEXPlate}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:883`), `\label{FpolyEXP}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:903`), `\label{FbaroEXP}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:912`), and Table 3 `\label{tabEXP}`
  (`chaplygin_polytropic_KS_FTvarxiv.tex:937`).
* **Discrepancy description**:
  1. **Chain-rule sign in Eqs. (68)–(70)**: Because $X = T_0 - T$ satisfies $dX/dT = -1$,
     differentiating $(T_0 - T)^\mu$ in $T$ introduces a minus sign on $F_T$, so the characteristic
     polynomial in Eqs. (69)–(70) belongs to `shiftedEulerOpX` ($X^2 F_{XX} + \Gamma_1 X F_X + \Gamma_0 F$)
     rather than `shiftedEulerOpT` ($X^2 F_{TT} + \Gamma_1 X F_T + \Gamma_0 F$).
  2. **Failure of Eq. (68) and Table 3 finite shifted power sums**: Evaluating all three KS field
     equations on $A_2(t) = b_0 e^{bt}$, $A_3(t) = c_0 e^{ct}$ yields `shiftedEulerOpX_exp_reduced_eq`
     with $\Gamma_0 = 0$, $\Gamma_1 = (b - c)/(2c)$, and source $-(X/(4c^2))(\mathrm{RHS}_{16} + \mathrm{RHS}_{17})$.
     No parameter-dependent functions $\Gamma_1, \Gamma_0 : \mathbb{R}^4 \to \mathbb{R}$ make
     either `shiftedEulerOpX` or `shiftedEulerOpT` equal $\kappa\rho(t)$ across all smooth
     isotropic, fluid-conserved exponential KS solutions on open intervals $I$ (refuted on
     $(b_0, c_0, b, c) = (1, 1, 2, 1)$ using $F_1(T) = -2$ and the viable $F_T > 0, F_{TT} > 0,
     \rho > 0$ branch $F_2(T) = (4(10 - T)^2 + 32(10 - T) + 128)e^{-(10 - T)/4} - 2$ over
     $I_2 = (-\infty, -\frac{1}{2}\ln 6)$), and pressure isotropy $\mathrm{RHS}_{17} = \mathrm{RHS}_{18}$
     forces any $C^2$ finite shifted power sum $\sum_i a_i (T_0 - T)^{p_i}$ on $T < T_0$ to have
     $F_T = F_{TT} = 0$ and constant $\mathrm{RHS}_{16}$.
* **Lean disproofs (Case 2)**:
  * `Papers.arxiv_2607_08343.erratum_shiftedEuler_chain_rule_counterexample` in
    `Papers/arxiv_2607_08343/ShiftedEuler.lean`.
  * `Papers.arxiv_2607_08343.erratum_exp_euler_eq_no_go`,
    `Papers.arxiv_2607_08343.exp_isotropy_lrs_forces_deriv_eq_zero`,
    `Papers.arxiv_2607_08343.exp_isotropy_forces_deriv_eq_exp`, and
    `Papers.arxiv_2607_08343.erratum_exp_table3_no_go` in
    `Papers/arxiv_2607_08343/ExponentialReconstruction.lean`.
* **Amended ODE identities and omitted dependents**:
  `shiftedEulerOpX_*` / `shiftedEulerOpT_*` (`ShiftedEuler.lean`) and `shiftedEulerOpX_exp_reduced_eq`
  (`ExponentialReconstruction.lean`). The dependent Table 3 finite shifted power-sum `F(T)` formulas are
  omitted.

---

### 5. Anisotropic de Sitter Obstruction and Sign of the Non-Vacuum de Sitter Condition (Section 6, Eqs. (79)–(81))

* **Source location (`arXiv:2607.08343v1`)**:
  `chaplygin_polytropic_KS_FTvarxiv.tex`, Section 6:
  `\label{TdScondition}` (`chaplygin_polytropic_KS_FTvarxiv.tex:961`, Eq. (80)).
* **Discrepancy description**:
  On the expanding exponential KS branch $A_2(t) = b_0 e^{bt}$, $A_3(t) = c_0 e^{ct}$ ($c > 0$),
  as $t \to \infty$ we have $T(t) \to T_0 = 2c(c + 2b)$ and:
  1. Evaluating Eq. (16) gives $\kappa\rho_\infty = -\frac{1}{2}(F(T_0) - 2 T_0 F_T(T_0))$, so
     $F(T_0) - 2 T_0 F_T(T_0) = -2\kappa\rho_\infty$ rather than $+2\kappa\rho_\infty$ as printed
     in Eq. (80); in the vacuum case $\rho_\infty = 0$ (Eq. (81)) both agree.
  2. Combining the asymptotic limits of $\mathrm{RHS}_{16}$ and $\mathrm{RHS}_{17}$ gives
     $\lim_{t\to\infty}(\mathrm{RHS}_{16} + \mathrm{RHS}_{17}) = 2c(b - c) F_T(T_0)$, so an
     anisotropic ($b \neq c$, $c > 0$) exponential branch with $F_T(T_0) \neq 0$ cannot satisfy
     both $\mathrm{RHS}_{16} \to \kappa\rho_\infty$ and $\mathrm{RHS}_{17} \to -\kappa\rho_\infty$.
* **Lean counterexamples**:
  * `Papers.arxiv_2607_08343.erratum_exp_anisotropic_deSitter_obstruction` in
    `Papers/arxiv_2607_08343/ExponentialReconstruction.lean`.
  * `Papers.arxiv_2607_08343.erratum_tdScondition_sign_counterexample` in
    `Papers/arxiv_2607_08343/ExponentialReconstruction.lean` (constructed with the smooth viable
    Lagrangian $F(T) = T + \frac{1}{8} T^2$, $b = 1/2$, $c = 1$, $T_0 = 4$, $\kappa = 1$, $A = 25$,
    $\alpha = 1$, $\rho_\infty = 5$, satisfying $F_T(T_0) = 2 > 0$ and $F_{TT}(T_0) = 1/4 > 0$).
* **Lean amended statements**:
  `Papers.arxiv_2607_08343.ksDensityFieldRHS_expScale`,
  `Papers.arxiv_2607_08343.tendsto_ksDensityFieldRHS_expScale_atTop`,
  `Papers.arxiv_2607_08343.tendsto_ksRadialPressureFieldRHS_expScale_atTop`,
  `Papers.arxiv_2607_08343.tendsto_ksAngularPressureFieldRHS_expScale_atTop`,
  `Papers.arxiv_2607_08343.ksDensityFieldRHS_at_deSitter`,
  `Papers.arxiv_2607_08343.deSitter_existence_repaired_iff`, and
  `Papers.arxiv_2607_08343.deSitter_existence_vacuum_iff` in
  `Papers/arxiv_2607_08343/ExponentialReconstruction.lean`.

## Source & Attribution

* **Title**: *Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel $F(T)$ Gravity*
* **Author**: Alexandre Landry (Department of Mathematics and Statistics, Dalhousie University,
  Halifax, NS B3H 3J5, Canada)
* **Copyright**: Copyright © 2026 Alexandre Landry, retained under the Creative Commons Attribution
  4.0 International license.
* **Source**: https://arxiv.org/abs/2607.08343 (`arXiv:2607.08343v1`, submitted 2026-07-13,
  revised 2026-07-14)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  canonical URL https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` and is provided on
  an "as-is" and "as-available" basis without representations or warranties of any kind, as set
  forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the `CC BY 4.0`
  legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_08343/` and
  `Papers/arxiv_2607_08343.lean`, together with this `README.md`, constitute an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2607.08343v1`,
  translating its mathematical definitions, equations of state, conservation laws, differential
  equations, viability criteria, and counterexample analyses into machine-checked Lean 4 theorems.
  No endorsement by, or affiliation with, the original author or copyright holder is implied.

---

## Refuted Key Results

Two inhomogeneous second-order Cauchy–Euler equations and their associated two-mode reconstructed
$F(T)$ solution tables in `arXiv:2607.08343v1` do not hold as stated across all smooth isotropic
Kantowski–Sachs $F(T)$ models and are formally disproved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), while sound upstream identities, exact $c = 1$ solutions,
asymptotics, and viability criteria are formalized in full (see [Formalization Notes](#formalization-notes)). Because
the source manuscript states these claims in displayed `\begin{equation}` and `\begin{table}`
environments rather than `\begin{proposition}` blocks, they are indexed below by their equation
numbers (`Proposition 49`, `Proposition 68`) with exact `.tex:line` citations:

* **Displayed Eq. (49) `\label{EulerChapPL}` — Proposition 49 (chaplygin_polytropic_KS_FTvarxiv.tex:716)** (`arXiv:2607.08343v1`) and Table 2 (`\label{tabPL}`, `chaplygin_polytropic_KS_FTvarxiv.tex:803`): the derivation from `\label{generalreduced}` without pressure isotropy, the `γ₀ = 0` reduction, and the two-homogeneous-mode `F(T)` solutions are formally refuted by `Papers.arxiv_2607_08343.erratum_powerLaw_generalreduced_two_eq_no_go`, `Papers.arxiv_2607_08343.erratum_powerLaw_reduced_gamma0_zero_no_go`, and `Papers.arxiv_2607_08343.erratum_powerLaw_two_mode_no_go` in [`PowerLawReconstruction.lean`](Papers/arxiv_2607_08343/PowerLawReconstruction.lean) (while under open-interval pressure isotropy `RHS₁₇ = RHS₁₈`, `Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_of_open` repairs Eq. (49) with `γ₀ = -(1/2)`; see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted `\label{EulerChapPL}`): the two-homogeneous-mode power-law `F(T)` expressions `\label{FChapEarly}` (`chaplygin_polytropic_KS_FTvarxiv.tex:741`), `\label{FChapLate}` (`chaplygin_polytropic_KS_FTvarxiv.tex:751`), `\label{FpolyHigh}` (`chaplygin_polytropic_KS_FTvarxiv.tex:772`), `\label{FbaroPL}` (`chaplygin_polytropic_KS_FTvarxiv.tex:782`), and the Table 2 `F(T)` entries in Subsections 4.2–4.3.
* **Displayed Eq. (68) `\label{EulerX}` — Proposition 68 (chaplygin_polytropic_KS_FTvarxiv.tex:856)** (`arXiv:2607.08343v1`) and Table 3 (`\label{tabEXP}`, `chaplygin_polytropic_KS_FTvarxiv.tex:937`): formally refuted by `Papers.arxiv_2607_08343.erratum_shiftedEuler_chain_rule_counterexample` in [`ShiftedEuler.lean`](Papers/arxiv_2607_08343/ShiftedEuler.lean) and `Papers.arxiv_2607_08343.erratum_exp_euler_eq_no_go` in [`ExponentialReconstruction.lean`](Papers/arxiv_2607_08343/ExponentialReconstruction.lean) (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted `\label{EulerX}`): the two-mode / finite shifted power-sum exponential `F(T)` formulas `\label{FChapEXPearly}` (`chaplygin_polytropic_KS_FTvarxiv.tex:877`), `\label{FChapEXPlate}` (`chaplygin_polytropic_KS_FTvarxiv.tex:883`), `\label{FpolyEXP}` (`chaplygin_polytropic_KS_FTvarxiv.tex:903`), `\label{FbaroEXP}` (`chaplygin_polytropic_KS_FTvarxiv.tex:912`), and the Table 3 `F(T)` entries in Section 5.

---

## Structural Collapse, Non-Vacuity & Exact Coupled Branches

Isotropy collapse (`Papers.arxiv_2607_08343.exp_isotropy_lrs_forces_deriv_eq_zero`,
`Papers.arxiv_2607_08343.exp_isotropy_forces_deriv_eq_exp`, and
`Papers.arxiv_2607_08343.erratum_exp_table3_no_go` showing any $C^2$ finite shifted power sum
$\sum_i a_i (T_0 - T)^{p_i}$ satisfying $\mathrm{RHS}_{17} = \mathrm{RHS}_{18}$ collapses to constant
$F$), the positive $c = 1$ power-law isotropy-coupled Cauchy–Euler identities with $\gamma_0 = -1/2$
(`Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_of_ne_one` for $b \neq 1$,
`Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_eq_one_of_open` for $b = 1$ on open intervals,
and the unified theorem `Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_of_open`),
and genuine smooth anisotropic ($b \neq c$) solutions satisfying all three KS field equations
($\mathrm{RHS}_{16}, \mathrm{RHS}_{17}, \mathrm{RHS}_{18}$), fluid conservation, and leading-order
viability are established in `Papers.arxiv_2607_08343.ks_powerLaw_chaplygin_exact_solution`,
`Papers.arxiv_2607_08343.ks_powerLaw_modChaplygin_exact_solution`,
`Papers.arxiv_2607_08343.exists_jointly_viable_ks_powerLaw_chaplygin_branch`,
`Papers.arxiv_2607_08343.exists_jointly_viable_ks_powerLaw_modChaplygin_branch`,
`Papers.arxiv_2607_08343.exists_jointly_viable_ks_exp_deSitter_chaplygin_branch`, and
`Papers.arxiv_2607_08343.exists_jointly_viable_ks_exp_anisotropic_chaplygin_branch`.

## Repaired Formalization Notes

Additional sign and exponent discrepancies in `arXiv:2607.08343v1` (all detailed in [Formalization Notes](#formalization-notes)) are both formally counterexampled and amended:

* **Radial/angular pressure signs in Eqs. (17)–(20)** (`\label{preq}` (chaplygin_polytropic_KS_FTvarxiv.tex:418), `\label{pteq}` (chaplygin_polytropic_KS_FTvarxiv.tex:422), `\label{generalreduced}` (chaplygin_polytropic_KS_FTvarxiv.tex:440)): refuted by
  `Papers.arxiv_2607_08343.erratum_preq_reduced_sign_counterexample` and
  `Papers.arxiv_2607_08343.erratum_preq_pteq_conservation_counterexample` and repaired by
  `Papers.arxiv_2607_08343.ks_reduced_reconstruction_repaired` and
  `Papers.arxiv_2607_08343.ksFieldRHS_bianchi_identity`.
* **Polytropic exponent sign in Eqs. (35)–(36)** (`\label{rhopolyV}` (chaplygin_polytropic_KS_FTvarxiv.tex:546), `\label{rhopolyn}` (chaplygin_polytropic_KS_FTvarxiv.tex:551)): refuted by
  `Papers.arxiv_2607_08343.mul_deriv_polytropicDensityV_ne_neg_add_polytropicPressure` and
  repaired by `Papers.arxiv_2607_08343.isVolumeConservedOn_polytropicDensityV_two_sub`.
* **Anisotropic de Sitter radial-pressure obstruction and non-vacuum de Sitter condition sign** (`\label{TdScondition}` (chaplygin_polytropic_KS_FTvarxiv.tex:961), Eq. (80)): refuted by
  `Papers.arxiv_2607_08343.erratum_exp_anisotropic_deSitter_obstruction` and
  `Papers.arxiv_2607_08343.erratum_tdScondition_sign_counterexample` and repaired by
  `Papers.arxiv_2607_08343.deSitter_existence_repaired_iff`.

---

## Mathematical Scope

* **Carriers and calculus**: Modeled directly on $4 \times 4$ spacetime/tangent-space frame
  matrices (`Matrix (Fin 4) (Fin 4) ℝ`), real-valued scale factors $A_2, A_3 : \mathbb{R} \to \mathbb{R}$,
  real calculus (`HasDerivAt`, `deriv`, `DifferentiableAt`, `ContDiff`), real powers
  (`Real.rpow`), exponential and logarithmic functions (`Real.exp`, `Real.log`), filter limits
  (`Filter.Tendsto`), and little-$o$ asymptotics (`Asymptotics.IsLittleO`).

---

## Section-to-Module Mapping

| Source Section (`arXiv:2607.08343v1`) | Lean Module | Primary Contents |
|:--- |:--- |:--- |
| Subsection 2.1 (`\label{action}`, Eqs. (2)–(8)) | `Papers.arxiv_2607_08343.TeleparallelGravity` | Tangent-space Minkowski metric $\eta_{ab}$, coframe metric $g_{\mu\nu}$, action integrand, spin-connection curvature, torsion tensor, contortion, superpotential, torsion scalar contraction, covariant/symmetric/antisymmetric $F(T)$ field equations, and TEGR limit $F(T) = T + c_0$. |
| Section 1 (Eq. (1)) & Subsection 2.2 (`\label{KScoframe}`, Eqs. (10)–(14)) | `Papers.arxiv_2607_08343.KantowskiSachsGeometry` | KS volume $V = A_2 A_3^2$, KS coframe and determinant, compatible inertial spin connection ($\delta = \pm 1$), Hubble rates $H_2, H_3$, and KS torsion scalar $T = 2 H_3(H_3 + 2 H_2) - 2/A_3^2$ derived from tensor contraction. |
| Subsection 2.3 (`\label{rhoeq}`, Eqs. (15)–(20)) | `Papers.arxiv_2607_08343.KantowskiSachsFieldEquations` | Orthonormal fluid stress tensor, antisymmetric KS constraints, symmetric KS field equations, coordinate divergence Bianchi identity, reduced reconstruction equation, and sign counterexamples. |
| Section 1 (Eq. (9) `\label{CLfluid}`), Section 3 intro, Subsection 3.1 (Eqs. (21)–(33)) & Table 1 | `Papers.arxiv_2607_08343.FluidConservation` | Time-domain, volume-domain, and log-volume KS fluid conservation laws, generalized and modified Chaplygin gases, dustlike and $\Lambda$ asymptotics, sound speeds, and $C \to 0$ recovery. |
| Section 3, Subsection 3.2 (Eqs. (34)–(39)) & Table 1 | `Papers.arxiv_2607_08343.PolytropicFluid` | Polytropic fluid ($p = K\rho^\Gamma$), volume-domain density profiles in $\Gamma$ and $n = 1/(\Gamma - 1)$, exponent-sign analysis and repaired conservation law, barotropic limit, and stability criterion $c_s^2 \ge 0 \iff K\Gamma \ge 0$. |
| Section 4, Subsection 4.1 (Eqs. (40)–(45)) & ODE solver (Eqs. (49)–(52)) | `Papers.arxiv_2607_08343.PowerLawAnsatz` | Power-law KS ansatz $A_2(t) = b_0 t^b, A_3(t) = c_0 t^c$, volume $V(t)$, torsion scalar $T(t)$, invertible $c = 1$ branch with $t(T), V(T)$, and Cauchy–Euler operator, roots, and modes. |
| Section 4, Subsections 4.2–4.3 (Eqs. (46)–(48), (53)–(60)) & Table 2 | `Papers.arxiv_2607_08343.PowerLawReconstruction` | Density reconstructions $\rho(T)$, early-volume ratio and late-volume little-$o$ limits, first-order $c = 1$ solutions, branch-dependent $\gamma_0 = -1/2$ Cauchy–Euler identities, exact coupled Chaplygin/MCG all-3-KS solutions, and Case 2 no-go disproofs. |
| Section 5, Subsection 5.1 & fluid densities (Eqs. (61)–(67), (73)–(74), (76), (78)) | `Papers.arxiv_2607_08343.ExponentialAnsatz` | Exponential KS ansatz $A_2(t) = b_0 e^{bt}, A_3(t) = c_0 e^{ct}$, de Sitter torsion $T_0 = 2c(c+2b)$, shifted invariant $X = T_0 - T$, $t(X)$, $V(X)$, densities $\rho(X)$, and nonzero-constant `Filter.Tendsto` ratios. |
| Section 5, Subsection 5.2 (Eqs. (68)–(70)) | `Papers.arxiv_2607_08343.ShiftedEuler` | Shifted Cauchy–Euler operators `shiftedEulerOpX` and `shiftedEulerOpT`, characteristic polynomials and roots $\mu_{1,2}$, modes, and chain-rule sign counterexample. |
| Section 5 (Eqs. (71)–(72), (75), (77) & Table 3) & Section 6 (Eqs. (79)–(81)) | `Papers.arxiv_2607_08343.ExponentialReconstruction` | Late-volume remainder in $X$, exact exponential KS field equations, Case 2 no-go disproofs, expanding ($c > 0$) de Sitter and contracting ($c < 0$) interior-like asymptotics, anisotropic obstruction, and repaired de Sitter existence condition. |
| Section 7 (Eqs. (82)–(84)) | `Papers.arxiv_2607_08343.LeadingOrderViability` | Leading-order viability criteria $F_T > 0$ and $F_{TT} > 0$ (including negative-torsion parity criteria and shifted models) and four coupled KS joint non-vacuity theorems. |
| Umbrella Re-export | `Papers.arxiv_2607_08343` | Re-exports all eleven modules above. |
