# Formalization of `arXiv:2604.17165v1`

Lean 4 formalization of Maxfield Parson-Scherban, Kasra Fallah, Navid Rahbariasr, Bernard
Steyaert, James Anderson, and Matthias Preindl, *On the Unification of Optimal Current Reference
Theory for Wound Rotor Synchronous Machines* (`arXiv:2604.17165v1`).

## Formalization Notes

The notes below record verified mathematical discrepancies in `template.tex`
(`arXiv:2604.17165v1`), together with their amended formulations and compiling counterexamples in
Lean 4 under standard Lean axioms.

### 1. Appendix A (`template.tex:684–685`): Omitted Terms in $a_4$ when $\psi_q \neq 0$

- **Compiled location**: Appendix A (`template.tex:684–685`), formula for $a_4$
  in the degree-6 univariate polynomial $\sum_{k=0}^{6} a_k \mu^k = 0$ characterizing the KKT
  system $A(\mu) i = -b(\mu)$ of the torque-only cruise regime.
- **Note**: Expanding $(\det A(\mu))^2 (i(\mu)^\top Q_\tau i(\mu) + q_\tau^\top i(\mu) -
  T_p)$ yields a degree-6 polynomial whose coefficients match the printed Appendix A expressions
  `appACoeff0..appACoeff6` identically for $k \in \{0, 1, 2, 3, 5, 6\}$, and for $k = 4$ whenever
  $\psi_q = 0$. When $\psi_q \neq 0$, the printed $a_4$ differs from the exact coefficient
  `exactCruiseCoeff4` by
  $$a_4^{\mathrm{exact}} - a_4^{\mathrm{printed}} = 2 \psi_q \bigl(2 L_\delta (L_\delta^2 + 4 L_{dq}^2) R_r^2 \psi_d + L_{rd}^2 (L_{rd}^2 - 1) R_s b_d\bigr),$$
  proved in `Papers.arxiv_2604_17165.cruisePolyAppA_coeff_eq`.
- **Lean repair & counterexample**: `Papers.arxiv_2604_17165.cruisePolyExact` uses
  `exactCruiseCoeff4` and satisfies `cruise_cand_torque_eq_iff_poly_eval_zero`. On the positive-torque
  instance `appACounterexampleWRSM` ($R = 2 I_3 \succ 0$, $G = 0$, $\omega = 1$, $L_{rd} = 2$,
  $L_\delta = 1$, $L_{dq} = 0$, $\psi_d = 9$, $\psi_q = 14$, $T_p = 58 > 0$), theorem
  `Papers.arxiv_2604_17165.appA_a4_counterexample` proves that $\mu^\star = -1$ gives the
  globally optimal cruise solution $i(-1) = [1, -3, 2]^\top$ with $\det A(-1) = 44 \neq 0$ and
  `(cruisePolyExact appACounterexampleDiag).eval (-1) = 0`, whereas
  `(cruisePolyAppA appACounterexampleDiag).eval (-1) = -2016` ($\neq 0$).

### 2. Appendix B (`template.tex:722–738`): Omitted Torque Terms and Degree-4 vs. Degree-8 Clearing Factor

- **Compiled location**: Appendix B (`template.tex:722–738`), elimination of
  $i_r$ and Weierstrass substitution $t = \tan(\theta/2)$ for the forceful fast driving regime
  (Section 3.4, Equation (6)).
- **Note**:
  1. In `template.tex:723`, the torque residual $c_1(\theta)$ omits the cross-coupling and
     flux-offset terms $L_{dq} i_{s,\mathrm{r}}^2 (\sin^2\theta - \cos^2\theta) + i_{s,\mathrm{r}}
     (\psi_d \sin\theta - \psi_q \cos\theta)$ already stated in Section 3.2 (`template.tex:310–312`),
     even though $L_{dq}$ and $\psi_q$ reappear in the coefficients at `template.tex:730–737`.
  2. Clearing denominators after substituting $i_r(\theta)$ and $\cos\theta = (1 - t^2)/(1 + t^2)$,
     $\sin\theta = 2t/(1 + t^2)$ into the quadratic voltage constraint requires multiplying by
     $(1 + t^2)^4$ (clearing $(1 + t^2)^2$ for both $i_r(\theta)^2$ and the remaining quadratic
     terms in $\cos\theta, \sin\theta$), which yields a degree-$\le 8$ polynomial
     `forcefulPolyExact` rather than a degree-4 polynomial, even in the special case
     $L_d = L_q$, $\psi_d = 0$.
- **Lean repair & counterexample**: `Papers.arxiv_2604_17165.forcefulPolyExact` has degree $\le 8$
  and satisfies `forceful_feasible_weierstrass_iff` identically across all machine parameters. On the
  non-degenerate WRSM `appBCounterexampleParams` ($R = I_3 \succ 0$, $G \succeq 0$, $L_r = 3$,
  $L_d = 4$, $L_q = 3$, $L_{rd} = 2$, $L_{dq} = 0$, $\psi = 0$, $i_{s,\mathrm{r}} = 1$,
  $v_{\max} = 5$, $\omega = 1$, $T_p = 4$), theorem
  `Papers.arxiv_2604_17165.appB_degree4_counterexample` proves that at $t = 1$ ($\theta = \pi/2$,
  $i = [2, 0, 1]^\top$), all problem constraints (C1)–(C6) hold with (C3), (C4), and (C5) binding
  and `(forcefulPolyExact appBCounterexampleParams).eval 1 = 0`, whereas
  `(forcefulPolyAppB appBCounterexampleParams).eval 1 = 384` ($\neq 0$).

## Source & Attribution

- **Title**: *On the Unification of Optimal Current Reference Theory for Wound Rotor Synchronous Machines*
- **Author(s)**: Maxfield Parson-Scherban, Kasra Fallah, Navid Rahbariasr, Bernard Steyaert, James Anderson, Matthias Preindl
- **Copyright**: Copyright © 2026 Maxfield Parson-Scherban, Kasra Fallah, Navid Rahbariasr, Bernard Steyaert, James Anderson, Matthias Preindl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17165 (`arXiv:2604.17165v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic reductions, KKT stationarity theorems, polynomial
derivations, SDP duality/rank-1 exactness theorems, and regime-classification results in Sections 2
and 3 and Appendices A and B of `arXiv:2604.17165v1` are formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and
zero `megatheorem` declarations.

Two exact algebraic discrepancies in the published formulas of Appendices A and B (affecting the
$a_4$ coefficient when $\psi_q \neq 0$ in Appendix A and the Weierstrass clearing factor / omitted
torque terms in Appendix B) are documented with verified Lean counterexamples and exact repaired
polynomials in `## Formalization Notes`. Experimental motor-bench measurements, FEA
triangulation runs, numerical solver timing benchmarks (Gurobi/MOSEK comparisons in Section 4), and
empirical plots in Section 4 are outside the scope of mathematical theorem proving; the physical
prototype parameters from Tables I and II are included as a concrete non-vacuity witness in
`prototypeWRSM_posDef_and_indefinite`.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_17165.lean` | Root entry | Public re-export of all five formalization modules |
| `Papers/arxiv_2604_17165/Defs.lean` | Section 2, Tables I–II | Local inductance model, $(\mathcal{P})$, loss/voltage/torque quadratic reductions, PSD and indefiniteness, PWA partition, prototype WRSM witness |
| `Papers/arxiv_2604_17165/Cruise.lean` | Section 3.1, Appendix A | Torque-only cruise KKT stationarity, Cramer's rule system, exact degree-6 polynomial reduction, Appendix A $\psi_q$ counterexample |
| `Papers/arxiv_2604_17165/LaunchAndForceful.lean` | Sections 3.2, 3.4, Appendix B | Stator-circle elimination, launch-control degree-5 trig / degree-10 Weierstrass stationarity, forceful-fast-driving degree-8 polynomial, Appendix B degree-4 counterexample |
| `Papers/arxiv_2604_17165/FastDrivingSDP.lean` | Section 3.3 | Homogenized `4 × 4` SDP relaxation, strict dual feasibility, weak duality, Barvinok–Pataki rank bound, rank-1 exactness recovery |
| `Papers/arxiv_2604_17165/PMSMReduction.lean` | Section 3, Section 3.5 | Fixed-$i_r$ 2-DOF PMSM equivalence ($\psi_d^{\mathrm{eff}} = L_{rd} i_r + \psi_d$) and unified five-regime classification |
