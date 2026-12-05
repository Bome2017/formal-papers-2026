# H₁-ISS Analysis and Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs

Lean 4 formalization of the mathematical definitions, Lyapunov characterization, stability
analysis, and boundary control design results from *H$_1$-ISS Analysis and Boundary Control Design
for Coupled Linear ODEs and Hyperbolic PDEs* (`arXiv:2607.22881`).

## Source & Attribution

- **Title**: *H$_1$-ISS Analysis and Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs*
- **Author(s)**: Franthiescolly Vieira de Carvalho, Daniel Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem
- **Copyright**: Copyright © 2026 Franthiescolly Vieira de Carvalho, Daniel Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22881 (`arXiv:2607.22881`); arXiv math.OC; compiled LaTeX entrypoint `main_-_H1_-_final_-_2column.tex` (per `00README.json`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: All mathematical definitions, lemmas, and theorems in Sections 2–5 of `main_-_H1_-_final_-_2column.tex` are formalized:
  - Problem formulation (Section 2, equations (1)–(9)): `CoupledHyperbolicODE`, `ClassicalTrajectory`, `admissibleDisturbance`, `Matrix.IsHurwitzStable` (reused from `PaperLib.Analysis.ODE.Observability`), `h1Norm`, `supNorm`.
  - H₁-ISS characterization (Section 3, equations (10)–(20)): Definition 1 (`IsExpISS`), Definition 2 (`ultimateBoundSet`), ultimate-bound estimate `lyapunovSublevel`, Lemma 1 (`iss_of_lyapunov`, `lyapunov_sublevel_invariant`, `lyapunov_sublevel_attracting`), and the Agmon / sup-norm bounds (`agmon_ineq_unit_interval`, `supNorm_sq_le_two_mul_h1Norm_sq`, `supNorm_le_of_lyapunov_le`).
  - Stability analysis (Section 4, equations (21)–(41)): quadratic Lyapunov functional `quadraticLyapunov`, Leibniz time-derivatives (`hasDerivAt_lyapunovV1`–`hasDerivAt_lyapunovV4`), repaired Theorem 1 (`thm1_h1_iss`), counterexamples to literal proof eq. (25) (`proof_eq25_epsilon1_counterexample`) and literal Theorem 1 LMI (`thm1_literal_lmi_counterexample`), and a 2D non-vacuity witness (`thm1_nonvacuous_2d`).
  - Boundary control design (Section 5, equations (42)–(55)): Assumption **A2** (`HasDiagonalFilter`), automatic positivity/invertibility extraction from the LMI (`thm2LMI_q1_pos`, `thm2LMI_q2_pos`, `thm2LMI_P3_posDef`, `thm2LMI_g_gt_half`, `thm2_P4_posDef`), repaired Theorem 2 (`thm2_h1_iss_bcd`), counterexample to the literal printed Theorem 2 LMI (`thm2_literal_lmi_counterexample`), and a 2D non-vacuity witness (`thm2_nonvacuous_2d`).
- **Source discrepancies**: Four minor repairable discrepancies in the source preprint (proof equation (25) lower-bound factor, swapped dimension superscripts for $P_3, P_4$ in Section 4 / Theorem 1, missing $-B_u K_2 D_v B_w$ term in $\Phi_b$ of Theorem 1, and missing $B_v G$ / misplaced $B_w G$ in $\tilde{\Psi}_b$ of Theorem 2) are documented with formalized counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).
- **Numerical illustrations (Section 6)**: Section 6 (`sec:ie`, Figures 1–2) presents numerical SDP-solver computations and time-domain trajectory plots illustrating Theorems 1 and 2; these empirical plots and solver outputs are not mathematical theorems and are not formalized, while exact 2D coupled hyperbolic PDE/ODE non-vacuity witnesses for both Theorem 1 (`thm1_nonvacuous_2d`) and Theorem 2 (`thm2_nonvacuous_2d`) are proved symbolically in Lean.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2607_22881.lean`](Papers/arxiv_2607_22881/) | Top-level re-export umbrella |
| [`Papers/arxiv_2607_22881/Defs.lean`](Papers/arxiv_2607_22881/Defs.lean) | System structure, norms, `ClassicalTrajectory`, Definitions 1–2, `quadraticLyapunov` |
| [`Papers/arxiv_2607_22881/IssLyapunov.lean`](Papers/arxiv_2607_22881/IssLyapunov.lean) | Lemma 1 (`iss_of_lyapunov`, invariance/attractivity), Agmon/sup-norm bounds, norm equivalence + eq. (25) counterexample, `V₁`–`V₄` derivatives |
| [`Papers/arxiv_2607_22881/StabilityAnalysis.lean`](Papers/arxiv_2607_22881/StabilityAnalysis.lean) | Repaired Theorem 1 (`thm1_h1_iss`), literal Theorem 1 counterexample (`thm1_literal_lmi_counterexample`), 2D witness (`thm1_nonvacuous_2d`) |
| [`Papers/arxiv_2607_22881/ControlDesign.lean`](Papers/arxiv_2607_22881/ControlDesign.lean) | Assumption **A2**, Theorem 2 LMI blocks, positivity extraction, repaired Theorem 2 (`thm2_h1_iss_bcd`) |
| [`Papers/arxiv_2607_22881/ControlDesignExamples.lean`](Papers/arxiv_2607_22881/ControlDesignExamples.lean) | Literal Theorem 2 counterexample (`thm2_literal_lmi_counterexample`), 2D witness (`thm2_nonvacuous_2d`) |
| [Formalization Notes](#formalization-notes) | Minor source discrepancies, counterexamples, and repaired statements |

## Formalization Notes

All references below are to the compiled LaTeX source
`main_-_H1_-_final_-_2column.tex` (`arXiv:2607.22881`).
Each item is a minor, repairable discrepancy between the printed expression and the underlying
derivation; in every case, we formalize both a counterexample to the literal printed expression
(where non-dimensional) and the repaired theorem under standard Lean axioms.

### 1. Section 4 & Theorem 1 (`thm:h1-iss`, lines 318 and 327): Swapped dimension superscripts on $P_3$ and $P_4$

- **Source text (`main_-_H1_-_final_-_2column.tex:318, 327`)**: States
  "$P_3 \in \mathbb{S}^{n_v}$ and $P_4 \in \mathbb{S}^{n_\eta}$" (both after the Lyapunov candidate
  at line 318 and in Theorem 1 at line 327).
- **Discrepancy**: In the Lyapunov candidate (21) (`lines 307–317`) and the LMI blocks
  $\psi_{32} = P_3 S$, $\psi_{33} = \mathrm{He}\{P_3 R + \vartheta P_3\}$,
  $\psi_{44} = \mathrm{He}\{P_4 M + \vartheta P_4\}$, $\psi_{45} = P_4 B_w$ (`lines 347–350`),
  $P_3$ acts on $\eta \in \mathbb{R}^{n_\eta}$ and $P_4$ acts on $v \in \mathbb{R}^{n_v}$.
  When $n_v \neq n_\eta$ (as in Section 6.1, where $n_\eta = 2$ and $n_v = 1$), the printed matrix
  products are ill-typed.
- **Repair**: Swap the dimensions to $P_3 \in \mathbb{S}^{n_\eta}$ and
  $P_4 \in \mathbb{S}^{n_v}$ (`Papers.arxiv_2607_22881.thm1_h1_iss`).

### 2. Proof of Theorem 1 (eq. (25), lines 362–365): Lower-bound constant $\epsilon_1$

- **Source text (`main_-_H1_-_final_-_2column.tex:363`)**: Claims that
  $\epsilon_1 \|(\xi,v,\eta)\|_X^2 \le V(\xi,\partial_z \xi,v,\eta)$ holds with
  $\epsilon_1 = \min\{e^{-\mu_1} p_1, e^{-\mu_2} p_2, p_3, p_4\}$, where
  $\|(\xi,v,\eta)\|_X = \|\xi\|_{\mathcal{L}_2} + \|\partial_z \xi\|_{\mathcal{L}_2} + \|v\|_2 + \|\eta\|_2$.
- **Counterexample**: `Papers.arxiv_2607_22881.proof_eq25_epsilon1_counterexample`
  (`IssLyapunov.lean`) takes $n = n_v = n_\eta = 1$, $\mu_1 = \mu_2 = 1$,
  $P_1 = P_2 = e I_1$, $P_3 = P_4 = I_1$, $\xi = \partial_z \xi = 0$, $v = \eta = 1$, giving
  $\epsilon_1 = 1$, $\|(\xi,v,\eta)\|_X = 2$, and $V = 2 < 4 = \epsilon_1 \|(\xi,v,\eta)\|_X^2$.
- **Repair**: By Cauchy–Schwarz on the 4-term sum,
  $(\sum_{k=1}^4 a_k)^2 \le 4 \sum_{k=1}^4 a_k^2$, so the lower bound holds with the sharp factor
  $\epsilon_1 = \frac{1}{4}\min\{e^{-\mu_1} p_1, e^{-\mu_2} p_2, p_3, p_4\}$
  (`Papers.arxiv_2607_22881.quadraticLyapunov_bounds`). All downstream conclusions of Lemma 1
  and Theorems 1–2 hold unchanged.

### 3. Theorem 1 (`thm:h1-iss`, lines 339–340 and 427): Missing $-B_u K_2 D_v B_w$ term in $\Phi_b$

- **Source text (`main_-_H1_-_final_-_2column.tex:339–340, 427`)**: Block 5 (the $w$-column) of
  $\Phi_b$ is printed as $-B_v B_w$ (and line 427 also omits $B_u K_2 D_v M$ in block 4).
- **Discrepancy**: Differentiating the boundary condition
  $\xi(t,0) = (H + B_u K_2)\xi(t,1) + B_u K_1 \eta(t) + (B_v + B_u K_2 D_v) v(t)$ with respect to
  $t$ and substituting $\dot{v} = M v + B_w w$ produces
  $-(B_v + B_u K_2 D_v) B_w w(t)$ in $\Lambda \partial_z \xi(t,0)$, so the $-B_u K_2 D_v B_w$ term
  is missing from block 5 of $\Phi_b$.
- **Counterexample**: `Papers.arxiv_2607_22881.thm1_literal_lmi_counterexample`
  (`StabilityAnalysis.lean`) constructs a 1D coupled system with Hurwitz $M = -1$,
  $2\alpha + \beta \le e^{-1}\lambda$, positive-definite weights, and strictly feasible literal LMI
  `-(thm1LMILiteral ...) > 0`, together with an explicit $C^2$ trajectory driven by $w \in \mathcal{W}$
  that strictly violates the Lyapunov dissipation inequality (13) claimed in the proof (line 368).
- **Repair**: Replace block 5 of $\Phi_b$ by $-(B_v + B_u K_2 D_v) B_w$ (`thm1PhiB`, `thm1LMI`),
  under which the dissipation inequality (`thm1_dissipation`) and full Theorem 1
  (`Papers.arxiv_2607_22881.thm1_h1_iss`) hold.

### 4. Theorem 2 (`thm:h1-iss-bcd`, lines 600–601): Omitted $B_v G$ and misplaced $B_w G$ in $\tilde{\Psi}_b$

- **Source text (`main_-_H1_-_final_-_2column.tex:600–601`)**: Prints
  $\tilde{\Psi}_b = \Lambda [0, \; H G + B_u K_p, \; B_u K_1, \; B_u K_p D_v, \; B_w G, \; 0, \; 0]$,
  dropping $B_v G$ from block 4 (the $v$-column) and placing $B_w G$ in block 5 (the $w$-column).
- **Discrepancy**: From the boundary condition
  $\xi(t,0) = (H + B_u K_2)\xi(t,1) + B_u K_1 \eta(t) + (B_v + B_u K_2 D_v) v(t)$
  multiplied on the right by $G$ (with $K_p = K_2 G$), block 4 is $B_v G + B_u K_p D_v$ and block 5
  is $0$ (since $w(t)$ does not enter $\xi(t,0)$). With the printed $\tilde{\Psi}_b$, the LMI is
  insensitive to the magnitude of $B_v$ in the $V_1$ boundary term.
- **Counterexample**: `Papers.arxiv_2607_22881.thm2_literal_lmi_counterexample`
  (`ControlDesignExamples.lean`) constructs a 1D coupled system satisfying all standing assumptions
  (including Hurwitz $M$), Assumption **A2** (`HasDiagonalFilter`), $2\alpha + \beta \le e^{-1}\lambda$,
  $P_3 = P_3^\top$, $P_p > 0$, and the literal printed LMI `-(thm2LMILiteral ...) > 0`, together with
  an explicit $C^2$ trajectory starting from the zero initial condition $0 \in \mathcal{R} = \{V \le 1\}$
  under $w \in \mathcal{W}$ that strictly exits $\mathcal{R}$ at $t = 151$ ($V(151) > 1$).
- **Repair**: Restore $B_v G + B_u K_p D_v$ in block 4 and $0$ in block 5 of $\tilde{\Psi}_b$
  (`thm2PsiBTilde`, `thm2LMI`), under which full Theorem 2 (`Papers.arxiv_2607_22881.thm2_h1_iss_bcd`)
  holds.
