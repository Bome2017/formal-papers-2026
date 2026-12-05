# `arXiv:2607.11239v1`: An Augmented Lagrangian Algorithm for Constrained Nonlinear Least-Squares

Lean 4 formalization of Pierre Borie, Fabian Bastin, and Stéphane Dellacherie,
*"An augmented Lagrangian algorithm for constrained nonlinear least-squares"* (`arXiv:2607.11239v1`,
submitted 2026-07-13).

> **Important Scope Notice (Refuted Section 3.1 & Appendix A Claims + Amended Theorem 9):**
> During formalization, the Section 3.1 inner-minimization convergence analysis
> (nested active sets Eq. (3.3), Lemmas 1--3, Theorems 4--5) and Appendix A's Algorithm 4
> termination claim were found to be **not valid under the stated hypotheses** for general polyhedral constraints
> combining linear equalities and variable bounds, because active bounds along the
> projected-gradient path need not remain nested. All seven claims are formally **disproved**
> under all standing and local paper hypotheses (Assumptions 1--7, exact structured SR1/Gauss--Newton
> Hessian) in `Papers/arxiv_2607_11239/InnerCounterexamples.lean` (see
> [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).
> All sound definitions, Section 2 algorithmic/algebraic identities, and the logically independent
> Section 3.2 outer-loop global convergence theory (Lemmas 6--8 and Theorem 9, repaired with the
> sharp hypothesis `1 < μ₀` together with a counterexample for `μ₀ ≤ 1`) are formally proved under
> standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or
> megatheorems.

## Formalization Notes

This section records mathematical discrepancies identified during the Lean 4 formalization of
Pierre Borie, Fabian Bastin, and Stéphane Dellacherie, *"An augmented Lagrangian algorithm for
constrained nonlinear least-squares"* (`arXiv:2607.11239v1`, `main.tex`).
Every counterexample and amended theorem cited below is formally proved in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Refuted Key Results in Section 3.1 and Appendix A (Polyhedral Projected-Gradient Path)

When the linear constraint set $\Omega = \{x \in \mathbb{R}^n \mid Ax = b,\; l \le x \le u\}$
combines linear equalities ($m \ge 1$) with variable bounds, an active bound along the
projected-gradient path $s_k(t) = P_\Omega[x_k - t g_k] - x_k$ can become **inactive** again at a
larger step length $t' > t$ once another bound becomes active and changes the null-space
projection direction. This breaks the monotonicity of active sets that holds in the purely
bound-constrained setting ($m = 0$) and refutes the entire Section 3.1 chain of claims, including
Theorems 4 and 5, as well as the termination claim in Appendix A (Algorithm 4).

All refutations below hold simultaneously on a single non-degenerate polyhedral CNLS problem
(`n = 3`, `n_r = 3`, `n_c = 0`, `m = 1`, `A = [1, 1, 1]`, `b = 0`, `l = (-11, 0, -10)`,
`u = (12, 13, 0)`, `r(x) = x + (1, 1/2, -3/2)`, `c = 0`, `H_k = I_3`, which coincides with the
exact Hessian, the Gauss--Newton Hessian, and the structured SR1/hybrid Hessian from Section 2.4)
satisfying **all** standing and local hypotheses (Assumptions 1--7, Algorithm 2 / `InnerTRTrace`,
exact first local minimizer `IsFirstLocalMinTR`, and joint non-vacuity witness
`Papers.arxiv_2607_11239.innerAssumptions_nonvacuous`):

1. **Nested active sets (Eq. (3.3), `main.tex:683--685`, `arXiv:2607.11239v1`)
   and Lemma 1 (`main.tex:703--712`, `arXiv:2607.11239v1`)**:
   - **Claimed**: For all $0 < t < t'$, $\mathcal{A}(t) \subseteq \mathcal{A}(t')$,
     $T(t') \subseteq T(t)$, and $\|z_k(t')\| \le \|z_k(t)\|$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2607_11239.refute_eq_nested_active_sets_and_lemma1`
     (`Papers/arxiv_2607_11239/InnerCounterexamples.lean`). For $x_0 = \delta(4/5, 1/5, -1)$
     ($\delta = 1/100$), $y(t) = P_\Omega[x_0 - t g_0]$ equals $0$ on $[t_2, t_3]$ (with both
     bounds $1, 2$ active, $T(t) = \{0\}$, $z_0(t) = 0$), whereas at $t' = 1 > t_3$, bound $1$
     leaves $l_1 = 0$ so $\mathcal{A}(1) = \{2\} \subsetneq \{1, 2\} = \mathcal{A}(t)$,
     $T(1) \supsetneq T(t)$, and $\|z_0(1)\| > 0 = \|z_0(t)\|$.

2. **Lemma 2 (`main.tex:733--738`, `arXiv:2607.11239v1`)**:
   - **Claimed**: Under Assumption 5 and $h_k > 0$, $\|z_k(t_k^{(1)})\| \ge h_k / 2$, where
     $t_k^{(1)} = h_k / (2 \kappa_{ubg})$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2607_11239.refute_lemma2_majoration_reduced_gradient_norm`
     (`Papers/arxiv_2607_11239/InnerCounterexamples.lean`). At $\delta = 1/10$, $h_0 > 0$ and
     $t_0^{(1)} \in (t_2, t_3)$, where $z_0(t_0^{(1)}) = 0$, so $\|z_0(t_0^{(1)})\| = 0 < h_0 / 2$.

3. **Lemma 3 (`main.tex:800--821`, `arXiv:2607.11239v1`)**:
   - **Claimed**: Under Assumption 5 and $\alpha_k = \|z_k(t_k^{(3)})\| > 0$, at every point
     $t \in [0, t_k^{(3)}]$ where $\psi$ is differentiable,
     $\psi'(t) \le -\alpha_k^2 + t_k^{(3)} \kappa_{ubg}^2 \|H_k\|$, and
     $\psi'(t) \le -\frac{1}{2} \alpha_k^2$ on $T \cap [0, t_k^{(4)}]$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2607_11239.refute_lemma3_bound_model_proj_grad_path`
     (`Papers/arxiv_2607_11239/InnerCounterexamples.lean`). At $\delta = 1/1000$, $t_0^{(3)} = 2\delta$,
     $\alpha_0 = \|z_0(2\delta)\| > 0$, and $t_0^{(4)} = t_0^{(3)}$, the path $s_0$ is constant on
     $(t_2, t_3) \subseteq [0, t_0^{(4)}]$, so $\psi$ is differentiable at $t = \frac{4}{5}\delta$
     with $\psi'(t) = 0$, violating both $-\alpha_0^2 + t_0^{(3)} \kappa_{ubg}^2 \|H_0\| < 0$ and
     $-\frac{1}{2}\alpha_0^2 < 0$.

4. **Theorem 4 (step-decrease and successful-step-decrease bounds, `main.tex:877--891`, `arXiv:2607.11239v1`)**:
   - **Claimed**: Under Assumptions 5 and 6 and $h_k > 0$,
     $q_k(s_k) \le -\kappa_{mdc} h_k^2 \min(h_k^2 / b_k, \Delta_k)$ and, for successful iterations,
     $\varphi(x_k) - \varphi(x_k + s_k) \ge \kappa_{sdc} h_k^2 \min(h_k^2 / b_k, \Delta_k)$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2607_11239.refute_theorem1_step_decrease`
     (`Papers/arxiv_2607_11239/InnerCounterexamples.lean`). Because $s_0(t)$ is constant on
     $[t_2, t_3]$, the first local minimizer of $\psi(t) = q_0(s_0(t))$ occurs at $t_0^C = t_2$
     with Cauchy step $s_0^C = -x_0$, giving $q_0(s_0^C) = O(\delta)$ while $h_0$ remains bounded
     away from $0$. For $\delta = 2^{-22}$, $s_0 = s_0^C$, $\kappa_{fcd} = 1$, $\eta_1 = 1/4$,
     $H_k = I_3$, and $\rho_0 = 1 > \eta_1$, both inequalities fail.

5. **Theorem 5 (adapted from Theorem 11 of Conn--Gould--Toint 1988a, `main.tex:926--929`, `arXiv:2607.11239v1`)**:
   - **Claimed**: Under Assumptions 5, 6, and 7, $\lim_{k \to \infty} h_k = 0$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2607_11239.refute_theorem2_inner_convergence`
     (`Papers/arxiv_2607_11239/InnerCounterexamples.lean`). Taking
     $x_k = (2^{-10} \cdot 2^{-k})(4/5, 1/5, -1)$, $H_k = I_3$, $\Delta_k = 30$, $\kappa_{fcd} = 1/2$,
     and $s_k = \frac{1}{2} s_k^C = -\frac{1}{2} x_k$ produces an exact `InnerTRTrace` with
     $\rho_k = 1 \ge \eta_2$ at every step, satisfying Assumptions 1--7 and exact `IsFirstLocalMinTR`,
     yet $x_k \to 0$ with $h_k \to \sqrt{2}/4 > 0$.

6. **Appendix A (Algorithm 4, `main.tex:1223--1282`, `arXiv:2607.11239v1`)**:
   - **Claimed**: When $|\mathcal{A}(t_i)| = n - m$, the projected-gradient path and model are
     constant past $t_i$, so Algorithm 4 returns $s(t_i)$ as the Cauchy step (and total step).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2607_11239.refute_appendixA_cauchy_point_algo4`
     (`Papers/arxiv_2607_11239/InnerCounterexamples.lean`). At $x_0 = \frac{1}{100}(4/5, 1/5, -1)$,
     Algorithm 4 terminates at $-x_0$ with $|\mathcal{A}| = 2 = n - m$, yet $s_0(1) \neq -x_0$ and
     $q_0(s_0(1)) < q_0(-x_0)$; at $x_* = 0$, Algorithm 4 returns $0$ despite $h_* > 0$.

**Impact on Section 3.2**: Section 3.2 (Lemmas 6--8 and Theorem 9) assumes only that outer iterates
$x_K \in \Omega$ satisfy the projected-gradient criticality test (Eq. (2.6))
and is mathematically independent of Section 3.1; all Section 3.2 results are formalized in
`OuterSetup.lean`, `OuterMultipliers.lean`, and `OuterConvergence.lean`. The prose remark in
`main.tex:633` inferring that Algorithm 2 always guarantees well-definedness of line 3 of
Algorithm 1 depends on the refuted Section 3.1 theorem (Theorem 5) and is not formalized.

---

### 2. Repairable Discrepancies (Section 2.4, Section 2.5, and Section 3.2 Theorem 9)

1. **Theorem 9 (`main.tex:1089--1092`, and Algorithm 1
   parameter requirement `main.tex:226, 237`, `arXiv:2607.11239v1`) — missing hypothesis $\mu_0 > 1$**:
   - **Note**: Algorithm 1 (`main.tex:226`) requires only $\mu_0 > 0$, while successful
     outer iterations (`main.tex:237`) update $\omega_{K+1} \gets \omega_K \mu_{K+1}^{-\beta_\omega}$
     and $\eta_{K+1} \gets \eta_K \mu_{K+1}^{-\beta_\eta}$ with $\mu_{K+1} = \mu_K$. When
     $0 < \mu_0 \le 1$, $\mu_K$ can remain fixed at $\mu_0$ forever, so $\omega_K$ and $\eta_K$
     fail to converge to $0$ (and diverge to $+\infty$ when $\mu_0 < 1$), contradicting the
     convergence claim in `main.tex:248` and Theorem 9 (`main.tex:1089--1092`).
   - **Counterexample**: `Papers.arxiv_2607_11239.theorem3_mu0_le_one_counterexample`
     (`Papers/arxiv_2607_11239/OuterConvergence.lean`), with $n = 1, n_r = 1, n_c = 1, m = 0$,
     $\Omega = [-2, 2]$, $r(x) = x$, $c(x) = x - 1/2$, $\mu_0 = 1/2$, $x_K \equiv 0$, satisfying
     all standing hypotheses (Assumptions 1--4, 8, 9) and `OuterALTrace` without stopping, yet
     $c(x_*) = -1/2 \neq 0$ and $(x_*, \lambda_*)$ is not a critical point.
   - **Formalization**: Requiring $1 < \mu_0$ (matching Conn--Gould--Toint Chapter 14 and the
     paper's own implementation value $\mu_0 = 10$ in Section 4) restores $\omega_K \to 0$ and
     $\eta_K \to 0$ (when $\mu_K$ is bounded) and proves all conclusions of Theorem 9 in
     `Papers.arxiv_2607_11239.theo_global_convergence_traulls`
     (`Papers/arxiv_2607_11239/OuterConvergence.lean`).

2. **Structured secant identity (`main.tex:482--484`, `arXiv:2607.11239v1`)**:
   - **Note**: `main.tex:483` writes $B_k^{GN} s_k + \tilde{y}_k = y_k$ as an exact equality
     for general nonlinear $r, c$. In fact,
     $(g_{k+1} - g_k) - \tilde{y}_k = J_k^\top (r_{k+1} - r_k) + \mu C_k^\top (c_{k+1} - c_k)$
     (`Papers.arxiv_2607_11239.secantDiff_sub_structuredSecantY`), which equals $B_k^{GN} s_k$
     only up to first-order Taylor error unless $r$ and $c$ are affine along $s_k$.
   - **Counterexample & sharp condition**:
     `Papers.arxiv_2607_11239.line483_secant_counterexample` (using $r(x) = x^2$ at $x_0 = 1,
     x_1 = 2$, giving a counterexample to both $B_0^{GN} s + \tilde{y} = y$ and $B_1^{GN} s + \tilde{y} = y$) and
     `Papers.arxiv_2607_11239.gaussNewtonMatrix_mulVec_add_structuredSecantY_of_affine`
     (`Papers/arxiv_2607_11239/InnerAndHessian.lean`).

3. **Refined trust-region radius update (`main.tex:620--628`, `arXiv:2607.11239v1`)**:
   - **Note**: `main.tex:628` describes the explicit update rule at `main.tex:620--627` as
     refining the generic interval scheme in Eq. (2.16) (`main.tex:343--349`). When
     $\rho_k \in [0, \eta_1)$ and $\alpha_1 \|s_k\|_\infty < \gamma_1 \Delta_k$ (or
     $\alpha_1 \|s_k\|_\infty > \gamma_2 \Delta_k$), the refined update falls outside
     $[\gamma_1 \Delta_k, \gamma_2 \Delta_k]$.
   - **Counterexample & sharp condition**:
     `Papers.arxiv_2607_11239.refinedTRUpdate_not_isValidBasicTRUpdate_counterexample` and
     `Papers.arxiv_2607_11239.isValidBasicTRUpdate_refinedTRUpdate`
     (`Papers/arxiv_2607_11239/InnerAndHessian.lean`).

## Source & Attribution

- **Title**: *An augmented Lagrangian algorithm for constrained nonlinear least-squares*
- **Author(s)**: Pierre Borie, Fabian Bastin, Stéphane Dellacherie
- **Copyright**: Copyright © 2026 Pierre Borie, Fabian Bastin, Stéphane Dellacherie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11239v1 (`arXiv:2607.11239v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the following compiled
results in `main.tex` (`arXiv:2607.11239v1`) are formally refuted on a
unified 3-variable polyhedral CNLS counterexample satisfying all standing and local hypotheses
(Assumptions 1--7, Algorithm 2 / `InnerTRTrace`, exact `IsFirstLocalMinTR`, and exact structured
SR1/Gauss--Newton Hessian `H_k = I_3`; joint non-vacuity proved in
`Papers.arxiv_2607_11239.innerAssumptions_nonvacuous`). See [Formalization Notes](#formalization-notes)
for detailed mathematical explanations.

- **Nested active sets (Eq. (3.3), `main.tex:683--685`, `arXiv:2607.11239v1`)
  and Lemma 1 (`main.tex:703--712`, `arXiv:2607.11239v1`)** — disproved by
  `Papers.arxiv_2607_11239.refute_eq_nested_active_sets_and_lemma1`
  (see [Formalization Notes](#formalization-notes)).
- **Lemma 2 (`main.tex:733--738`, `arXiv:2607.11239v1`)** — disproved by
  `Papers.arxiv_2607_11239.refute_lemma2_majoration_reduced_gradient_norm`
  (see [Formalization Notes](#formalization-notes)).
- **Lemma 3 (`main.tex:800--821`, `arXiv:2607.11239v1`)** — disproved by
  `Papers.arxiv_2607_11239.refute_lemma3_bound_model_proj_grad_path`
  (see [Formalization Notes](#formalization-notes)).
- **Theorem 4 (step-decrease and successful-step-decrease bounds, `main.tex:877--891`, `arXiv:2607.11239v1`)** — disproved by
  `Papers.arxiv_2607_11239.refute_theorem1_step_decrease`
  (see [Formalization Notes](#formalization-notes)).
- **Theorem 5 (adapted from Theorem 11 of Conn--Gould--Toint 1988a, `main.tex:926--929`, `arXiv:2607.11239v1`)** —
  disproved by `Papers.arxiv_2607_11239.refute_theorem2_inner_convergence`
  (see [Formalization Notes](#formalization-notes)).
- **Appendix A Cauchy-point termination claim (Algorithm 4, `main.tex:1223--1282`, `arXiv:2607.11239v1`)** — disproved by
  `Papers.arxiv_2607_11239.refute_appendixA_cauchy_point_algo4`
  (see [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted Section 3.1 Theorem 5, disproved by
`Papers.arxiv_2607_11239.refute_theorem2_inner_convergence`): the prose claim in Section 3
(`main.tex:633`) asserting that global convergence of Algorithm 2 guarantees well-definedness of
the inner minimization phase (line 3) of Algorithm 1. (Section 3.2's Lemmas 6--8 and Theorem 9
do not depend on Section 3.1 and are formalized in full below.)

## Repairable Formalization Notes (Counterexamples & Sharp Repairs)

All three repairable discrepancies documented in [Formalization Notes](#formalization-notes) are accompanied
by both formal counterexamples and sharp amended theorems under standard Lean axioms:

- **Theorem 9 (`main.tex:1089--1092`, and Algorithm 1 `main.tex:226`)**: counterexample for `0 < μ₀ ≤ 1` in
  `Papers.arxiv_2607_11239.theorem3_mu0_le_one_counterexample`; repaired global convergence
  theorem under `1 < μ₀` in `Papers.arxiv_2607_11239.theo_global_convergence_traulls`.
- **Structured secant identity (`main.tex:483`)**: counterexample for nonlinear residuals in
  `Papers.arxiv_2607_11239.line483_secant_counterexample`; exact remainder identity in
  `Papers.arxiv_2607_11239.secantDiff_sub_structuredSecantY` and affine case in
  `Papers.arxiv_2607_11239.gaussNewtonMatrix_mulVec_add_structuredSecantY_of_affine`.
- **Refined trust-region radius update (`main.tex:620--628`)**: counterexample in
  `Papers.arxiv_2607_11239.refinedTRUpdate_not_isValidBasicTRUpdate_counterexample`; sharp
  inclusion condition in `Papers.arxiv_2607_11239.isValidBasicTRUpdate_refinedTRUpdate`.

## Module Map

All declarations reside strictly in `namespace Papers.arxiv_2607_11239` and are re-exported by
`Papers/arxiv_2607_11239.lean`:

| Module | Contents | Source Correspondence |
|---|---|---|
| `Papers/arxiv_2607_11239/Defs.lean` | `CNLSProblem`, `linearPolyhedron`, `polyhedralRepOfLinear`, `lsObj`, `lagrangian`, `augLagrangian`, `firstOrderMult`, active bounds, `tangentSubspace`, `augmentedConstraintMatrix`, Assumptions 1--4, `IsCriticalPoint`, `isCriticalPoint_tfae` | Sections 1 & 2.1 (Problem (1.1), Eq. (1.2), Assumptions 1--4, Eqs. (2.1)--(2.2), Eqs. (2.7)--(2.8)) |
| `Papers/arxiv_2607_11239/Framework.lean` | `jacobianMatrix`, `hessianMatrix`, AL gradient/Hessian identities (Eqs. (2.3)--(2.4)), closed-form tangent projector (Eq. (2.9)) and normal equations (Eqs. (2.30)--(2.31)), block Gram & Cholesky factorization (Eq. (2.32)), bound-constrained projection (Eq. (2.33)), Algorithm 1 (`OuterALParams`, `OuterALTrace`, witness) | Sections 2.1 & 2.5 (Eqs. (2.3)--(2.4), Algorithm 1, Eq. (2.9), Eqs. (2.30)--(2.33)) |
| `Papers/arxiv_2607_11239/InnerAndHessian.lean` | Quadratic models `m_k, q_k`, trust-region subproblem equivalence, Algorithm 2 (`InnerTRTrace`), projected gradient path, minor iterates, Algorithm 3 (`pcgRun`, invariance, orthogonality, conjugacy), Algorithm 4 (`cauchyPointAlgo4`, descent), Gauss--Newton/SR1/hybrid Hessians, structured secant and refined TR formalization notes | Sections 2.2--2.5 & Appendix A (Eq. (2.12), Problem (2.13), Algorithms 2--4, Eqs. (2.22)--(2.29)) |
| `Papers/arxiv_2607_11239/InnerCounterexamples.lean` | Section 3.1 definitions (Assumptions 5--7, `kappaUbg`, `hessianBoundSeq`, `projGradNorm`, `IsFirstLocalMinTR`, path active sets/tangent spaces/reduced gradient), joint non-vacuity (`innerAssumptions_nonvacuous`), and formal disproofs of Eq. (3.3), Lemmas 1--3, Theorems 4--5, and Appendix A Algorithm 4 | Section 3.1 (Assumptions 5--7, Eq. (3.3), Lemmas 1--3, Theorems 4--5) & Appendix A |
| `Papers/arxiv_2607_11239/OuterSetup.lean` | Normal cone characterization (`mem_normalCone_linearPolyhedron_iff`), orthogonality to `T(x)`, criticality equivalence, Lemma 6 (`lemma_bound_proj_algrad_sol_nullspace`), Lemma 7 (`lemma_behavior_multipliers` / CGT Lemma 14.4.1), tangent-cone vs. reduced-gradient criticality comparison and sign-condition counterexample | Section 3.2 (normal cone characterization, Lemmas 6--7, `main.tex:1101--1104`) |
| `Papers/arxiv_2607_11239/OuterMultipliers.lean` | Assumption 8 (`IteratesDomainBounded` + convergent subsequence), orthonormal tangent basis `tangentOrthonormalMatrix`, Assumption 9 (`CQNullSpaceJacobian` + full-row-rank equivalence), `rightPseudoinv`, `leastSquaresMult`, `C^1` smoothness & local Lipschitzness (CGT 1996b Lemma 2.1) | Section 3.2 (Assumptions 8--9, least-squares multipliers) |
| `Papers/arxiv_2607_11239/OuterConvergence.lean` | Lemma 8 (`lemma_key_lemma`, holding for all `K ∈ KSet` with eventual invertibility), `μ₀ ≤ 1` counterexample to Theorem 9 (`theorem3_mu0_le_one_counterexample`), tolerance convergence lemmas, amended Theorem 9 (`theo_global_convergence_traulls` for `1 < μ₀`), and joint non-vacuity (`outer_convergence_nonvacuous`) | Section 3.2 (Lemma 8, Theorem 9) |

## Scope

- **Axioms**: Every declaration across `Papers/arxiv_2607_11239.lean` and its 7 submodules is proved
  with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
  only, with no custom axioms and no external megatheorems (cited external lemmas such as
  Conn--Gould--Toint Lemma 14.4.1 and Conn--Gould--Toint 1996b Lemma 2.1 are proved directly).
- **Non-formalized sections**: Section 4 (*Numerical experiments*, performance profiles comparing
  Julia implementations of TRAULLS, IPOPT, and Percival) and the prose-only *Conclusion* contain no
  mathematical theorem statements and are outside the formalization scope.
