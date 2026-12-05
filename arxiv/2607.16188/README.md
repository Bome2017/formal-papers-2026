# Formalization of `arXiv:2607.16188`

Lean 4 formalization of *"Optimal control of symmetry-breaking dynamics near criticality"* by
Pearson W. Miller (`arXiv:2607.16188`), verified completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *Optimal control of symmetry-breaking dynamics near criticality*
- **Author(s)**: Pearson W. Miller
- **Copyright**: Copyright © 2026 Pearson W. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16188 (`arXiv:2607.16188`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical definition, assumption, asymptotic derivation, bifurcation analysis,
matched-asymptotic boundary-layer calculation, second-order variational condition, implicit-Euler
discretization, and 2D bistable switch validation model from Sections 1–5 and Appendices A–C of
`arXiv:2607.16188` is formalized inside `namespace Papers.arxiv_2607_16188` and exported via
`Papers/arxiv-2607.16188.lean`. Section 6 (`sec6_discussion.tex`) is a prose discussion and
conclusion, and the Python/JAX numerical plots (Figs. 2–7 and 9) are empirical validations rather
than formal proofs; the analytical properties of the implicit-Euler scheme, discretized Bolza cost,
and 2D bistable switch (including exact normal-form parameters and joint satisfaction of
Assumptions 1–4) are formalized in `BistableSwitch.lean`.

Six minor repairable discrepancies in the compiled preprint source are documented with formal
counterexample witnesses and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- **`Papers/arxiv-2607.16188.lean`** — Top-level umbrella re-exporting all modules below.
- **`Papers/arxiv-2607.16188/Formulation.lean`** (Sections 1–2):
  - `Formulation/Preliminaries.lean` — Bolza tracking objective (`bolzaObjective`), admissibility
    bridge to `Dynamics.bolzaCost`, zero-cost minimizer uniqueness at $\varepsilon = 0$, critical
    Jacobian, bilinear biorthogonal eigenpairs (`IsBiorthogonalEigenpairs`), and the Section 2.1
    conjugate-biorthogonality counterexample (`eq50_erratum_no_conjugate_biorthogonal`).
  - `Formulation/CenterManifold.lean` — Bifurcation, diagonalizability, pitchfork degeneracy,
    controllability, and locality assumptions (`IsCriticalJacobian`, `IsPitchforkDegeneracy`,
    `IsCriticalControllable`, `IsLocalCriticalData`), reduced center-manifold coefficients $\mu, \nu$,
    $\mathbb{Z}_2$-equivariance (`pitchfork_degeneracy_of_z2_equivariant`), and pitchfork energy
    dissipation.
  - `Formulation/Pontryagin.lean` — Pontryagin running Hamiltonian and first-order necessary
    conditions (`pontryagin_necessity_of_local_min`, `pontryagin_necessity_of_global_min`).
- **`Papers/arxiv-2607.16188/Asymptotics.lean`** (Section 3):
  - `Asymptotics/TaylorExpansion.lean` — $C^4$ half-power Taylor expansion of $r(c, u, \varepsilon)$
    and derivative expansions $\partial_c r$, $\partial_u r$.
  - `Asymptotics/StrongRegime.lean` — Strong control regime ($u = O(\varepsilon^{1/2})$),
    linearized Pontryagin system, LQR global optimality, and uniqueness.
  - `Asymptotics/StrongRiccati.lean` — Matrix Riccati equation (Eq. 39), symmetry, affine costate
    synthesis, and critical–stable mode coupling.
  - `Asymptotics/IntermediateRegime.lean` — Intermediate control regime ($u = O(\varepsilon)$),
    slow-time rescaling, two-stage hierarchy, scalar Riccati feedback, and stable-mode slaving.
  - `Asymptotics/WeakRegime.lean` — Weak control regime ($u = O(\varepsilon^{3/2})$),
    cross-section potential bridge, slow-time rescaling, and three-stage asymptotic hierarchy.
  - `Asymptotics/WeakCenterManifold.lean` — Eigenbasis slaving, Fredholm projection to the 1D
    center-manifold system, 1D Bolza tracking equivalence, and the Eq. (241) omitted terminal
    penalty erratum (`weak_eq241_missing_terminal_penalty_erratum`).
  - `Asymptotics/WeakFeedback.lean` — Reduced Hamiltonian conservation, level-set feedback laws,
    large-$\tilde{\zeta}$ and $E \to 0$ intermediate-regime recovery, and the Freidlin–Wentzell
    large-deviation correspondence (`rem:FW`).
- **`Papers/arxiv-2607.16188/Bifurcations.lean`** (Section 4) — Conformally symplectic canonical
  transformation (with Section 4 $S$-prefactor errata witnesses), equilibrium and convexity
  classification, double fold $(1/3, 0)$, five-equilibrium regime, two cusps, parametric fold curve,
  resultant, and heteroclinic-exchange orbits.
- **`Papers/arxiv-2607.16188/BoundaryLayer.lean`** (Section 5) — Split potential $V = V_0 + \kappa V_1$,
  inner transition profiles (all 12 rows of Table 2), projection identity, repaired tridiagonal
  force-balance and backward recursion (with sign-flip erratum witness), Maupertuis integral $1/4$,
  and closed-form $n$-layer effective Lagrangian.
- **`Papers/arxiv-2607.16188/SecondOrder.lean`** (Appendix A):
  - `SecondOrder/VariationalFormula.lean` — Exact second variation of the Bolza objective along
    Pontryagin extremals (`secondDeriv_bolzaObjective_eq_secondVariation`).
  - `SecondOrder/ModalAmplitude.lean` — Modal amplitude Duhamel convolution, critical-mode history
    accumulation, exponential cutoff bound, Appendix A line-70 integral erratum, and quantitative
    $O(\varepsilon^{1/2})$ quasi-static stable-mode slaving.
  - `SecondOrder/ModalRegimes.lean` — Strong, intermediate, and weak second-variation analysis
    (positive definiteness in the strong and intermediate regimes, exact 1D weak center-manifold
    second variation, Appendix A scaling errata witnesses, and an explicit indefinite weak-regime
    extremal witness `weakSecondVariationScalar_indefinite_witness`).
- **`Papers/arxiv-2607.16188/BistableSwitch.lean`** (Appendices B–C) — Implicit-Euler fixed-point
  contraction, discretized Bolza objective, and the 2D mutual-inhibition bistable switch model with
  exact normal-form parameters and joint verification of Assumptions 1–4
  (`bistableSwitch_assumptions_joint`).

## Formalization Notes

Minor mathematical discrepancies identified in the compiled LaTeX source of Pearson W. Miller,
*"Optimal control of symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), together
with formal counterexample witnesses and sharp repairs verified under standard Lean axioms in
`Papers.arxiv_2607_16188`.

1. **Conjugate vs. bilinear biorthogonality (`sec2_preliminaries.tex:50`, `arXiv:2607.16188`)**
   - *Source statement*: Section 2.1 defines right and left eigenvectors $r^i{}_j v_m^j = \lambda_m v_m^i$
     and $w_m^i r^i{}_j = \lambda_m w_m^j$ and normalizes them by conjugate biorthogonality
     $w_m^i \overline{v_n^i} = \delta_{mn}$.
   - *Discrepancy*: Because $r^i{}_j$ is real, $\overline{v_m}$ is a right eigenvector for
     $\overline{\lambda_m}$, so $w_m \cdot \overline{v_m} = 0$ whenever $\mathrm{Im}(\lambda_m) \neq 0$,
     contradicting $w_m \cdot \overline{v_m} = 1$.
   - *Formal witness & repair*: `Papers.arxiv_2607_16188.eq50CounterexampleMatrix` and
     `Papers.arxiv_2607_16188.eq50_erratum_no_conjugate_biorthogonal` (`Formulation/Preliminaries.lean`)
     exhibit a concrete $3 \times 3$ critical diagonalizable real matrix with complex-conjugate
     stable eigenvalues for which conjugate biorthogonality fails. Replacing it with bilinear
     biorthogonality $w_m \cdot v_n = \delta_{mn}$ (`IsBiorthogonalEigenpairs`) is consistent and
     matches all downstream calculations in Section 3 and Appendix A.

2. **Omitted terminal tracking penalty in weak-regime 1D objective (`sec3_asymptotics.tex:241`, `arXiv:2607.16188`)**
   - *Source statement*: Eq. (241) writes the reduced center-manifold tracking objective as
     $\mathcal{L} = \frac{1}{2} \int_0^{T_\tau} (\tilde{\zeta}(A - A^*)^2 + u^2)\,d\tau$ without a
     terminal penalty term, while asserting that its first-order necessary conditions are Eqs. (231)–(232)
     with terminal condition $Q(T_\tau) = \tilde{\chi}(A(T_\tau) - A^*)$ (line 234).
   - *Discrepancy*: Without a terminal penalty ($\tilde{\chi} = 0$), free-endpoint Pontryagin
     transversality forces $Q(T_\tau) = 0$.
   - *Formal witness & repair*: `Papers.arxiv_2607_16188.weak_eq241_missing_terminal_penalty_erratum`
     (`Asymptotics/WeakCenterManifold.lean`) exhibits explicit parameters
     ($\mu = 1, \nu = -1, \beta_c = 1, \tilde{\zeta} = 0, \tilde{\chi} = 1, T_\tau = 1, A^* \equiv 1, A_0 = 0$)
     where $(A \equiv 0, u \equiv 0)$ is the unique global minimizer of literal Eq. (241) with
     $Q(1) = 0 \neq -1 = \tilde{\chi}(A(1) - A^*(1))$. Restoring the terminal term
     $\frac{\tilde{\chi}}{2}(A(T_\tau) - A^*(T_\tau))^2$ (`weakCenterManifoldBolza`) yields the
     exact transversality condition (`weakCenterManifoldBolza_pmp_necessity`).

3. **Omitted time-rescaling factor $S = |\mu| T_\tau$ in canonical Hamiltonian flow (`sec4_bifurcations.tex:15-21`, `arXiv:2607.16188`)**
   - *Source statement*: Lines 15–16 write
     $\mathcal{H} = H/S = [-\frac{1}{2}P^2 + \frac{\kappa}{2}(X - X_c)^2 + \frac{1}{2}(X - X^3)^2] = S[-\frac{1}{2}P^2 + V(X)]$,
     and Eqs. (20)–(21) write $\dot{X} = -P$, $\dot{P} = -V_X(X)$ with respect to $s = \tau / T_\tau$.
   - *Discrepancy*: Equating $[-\frac{1}{2}P^2 + V(X)]$ with $S[-\frac{1}{2}P^2 + V(X)]$ forces $S = 1$
     whenever the canonical Hamiltonian is nonzero, and differentiating $X(s), P(s)$ with respect to
     $s = \tau / T_\tau$ multiplies the right-hand sides by $S = |\mu| T_\tau$ (matching Section 5,
     where $S \gg 1$).
   - *Formal witnesses & repair*: `Papers.arxiv_2607_16188.sec4_eq_15_16_contradiction`,
     `Papers.arxiv_2607_16188.sec4_eq_15_16_counterexample`,
     `Papers.arxiv_2607_16188.sec4_eq_20_21_ne_corrected`,
     `Papers.arxiv_2607_16188.sec4_erratum_explicit_heteroclinic_witness`, and
     `Papers.arxiv_2607_16188.sec4_erratum_ode_witness_kappa_one` (`Bifurcations.lean`) verify the
     contradiction and explicit trajectories for $S \neq 1$. The repaired canonical flow uses
     $\dot{X} = -S P$ and $\dot{P} = -S V_X(X)$, with all equilibrium, bifurcation, cusp, and
     heteroclinic-exchange properties preserved.

4. **Sign flip in truncated rightmost-layer force balance (`sec5_boundarylayer.tex:190,195`, `arXiv:2607.16188`)**
   - *Source statement*: Passing from the rightmost-layer force balance Eq. (185),
     $\kappa [V_1]_n + 2(m_{L,n}^2 \gamma_n^L \gamma_{n-1}^R e^{-m_{L,n} S \Delta_n} - m_{R,n}^2 \gamma_n^R \gamma_{\mathrm{term}}^L e^{-m_{R,n} S(1-s_n)}) = 0$,
     to the truncated long-domain equation Eq. (190) writes
     $\kappa [V_1]_n - 2 m_{L,n}^2 \gamma_n^L \gamma_{n-1}^R e^{-m_{L,n} S \Delta_n} \approx 0$
     and Eq. (195) writes $\Delta_n = \frac{1}{m_{L,n} S} \ln\big(\frac{2 m_{L,n}^2 \gamma_n^L \gamma_{n-1}^R}{\kappa [V_1]_n}\big)$.
   - *Discrepancy*: Dropping the second exponential from Eq. (185) preserves the plus sign on the first
     term, giving $\kappa [V_1]_n + 2 m_{L,n}^2 \gamma_n^L \gamma_{n-1}^R e^{-m_{L,n} S \Delta_n} = 0$.
     Whenever $[V_1]_n < 0$ (the regime of transitions moving closer to the target) and
     $\gamma_n^L \gamma_{n-1}^R > 0$, the printed logarithm argument in Eq. (195) is strictly negative.
   - *Formal witnesses & repair*:
     `Papers.arxiv_2607_16188.paperSignFlippedLogArg_neg_of_truncatedTerminalBalance` and
     `Papers.arxiv_2607_16188.erratum_sign_flip_counterexample` (`BoundaryLayer.lean`). Replacing
     $\kappa [V_1]_n$ with $-\kappa [V_1]_n$ in the denominator of Eq. (195) restores consistency with
     Eqs. (185) and (200).

5. **Omitted minus sign in improper exponential integral (`appendix.tex:70`, `arXiv:2607.16188`)**
   - *Source statement*: Line 70 evaluates $\int_{-\infty}^0 e^{-\lambda_s \varepsilon^{-1/2} \sigma}\,d\sigma
     = \varepsilon^{1/2}/\lambda_s$ for stable eigenvalues $\mathrm{Re}(\lambda_s) < 0$.
   - *Discrepancy*: For $\mathrm{Re}(\lambda_s) < 0$ and $\varepsilon > 0$, the integral equals
     $-\varepsilon^{1/2}/\lambda_s$ (which is positive for real $\lambda_s < 0$, whereas
     $\varepsilon^{1/2}/\lambda_s < 0$). Eq. (74) immediately restores the correct minus sign.
   - *Formal witnesses & repair*: `Papers.arxiv_2607_16188.appendixA_line70_erratum`,
     `Papers.arxiv_2607_16188.appendixA_line70_erratum_witness`, and
     `Papers.arxiv_2607_16188.integral_Iic_zero_complex_exp` (`SecondOrder/ModalAmplitude.lean`).

6. **Control-weight and prefactor scaling in intermediate and weak second variations (`appendix.tex:115-126,136-162`, `arXiv:2607.16188`)**
   - *Source statement*: In the intermediate regime (lines 115–126) and weak regime (lines 136–162),
     the text writes that the control cost scales as $\chi \|\tilde{u}\|^2 = \varepsilon^{-1}\|\tilde{u}\|^2$
     (resp. $O(\varepsilon^{-2})\|\tilde{u}\|^2$) and states prefactors $\varepsilon^{-3/2}$ in Eq. (122)
     and $\varepsilon^{-3}$ in Eq. (155).
   - *Discrepancy*: In the paper's Bolza objective and second variation Eq. (11)–(21), $\chi$ is the
     terminal state penalty ($\chi = \varepsilon^{1/2}\tilde{\chi}$ or $\varepsilon\tilde{\chi}$),
     $\zeta = \varepsilon\tilde{\zeta}$ or $\varepsilon^2\tilde{\zeta}$ is the running state penalty,
     and the running control term $\|\tilde{u}\|^2$ carries unit weight $1$. Under this scaling, for
     $O(1)$ slow-time control perturbations $\tilde{u}(\tau)$ and $O(1)$ rescaled critical amplitude
     $\hat{a}_c = \varepsilon^{1/2}\tilde{a}_c$ (intermediate) or $\hat{a}_c = \varepsilon\tilde{a}_c$
     (weak), the physical second variation Eq. (11)–(21) scales as $\varepsilon^{-1/2}$ (intermediate)
     and $\varepsilon^{-1}$ (weak), with pure stable-mode contributions entering at $O(\varepsilon^{1/2})$
     and $O(\varepsilon)$, respectively. Multiplying $\delta^2 J$ by $\varepsilon^{-1}$ (intermediate)
     or $\varepsilon^{-2}$ (weak) — corresponding to rescaling $J$ by $\zeta^{-1}$ — recovers the
     printed $\varepsilon^{-3/2}$ and $\varepsilon^{-3}$ prefactors and preserves all positivity and
     indefiniteness conclusions.
   - *Formal witnesses & repair*: `Papers.arxiv_2607_16188.appendixA_intermediate_scaling_erratum`,
     `Papers.arxiv_2607_16188.appendixA_weak_scaling_erratum`,
     `Papers.arxiv_2607_16188.intermediate_quadratic_secondVariation_rescaled`, and
     `Papers.arxiv_2607_16188.weak_quadratic_secondVariation_rescaled`
     (`SecondOrder/ModalRegimes.lean`).
