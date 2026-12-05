# Primal Methods for Constrained Variational Inequalities (`arXiv:2609.32981`)

This directory contains a Lean 4 formalization of *Primal Methods for Constrained Variational
Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower Bounds* by Yonghong Yao, Lateef O.
Jolaoso, Yekini Shehu, and Jen-Chih Yao (`arXiv:2609.32981`, compiled source
`main_5.tex` through `\end{document}` at line 1165).

## Scope

- Every mathematical assumption, definition, algorithm, lemma, and theorem in Sections 2–8 of
  `arXiv:2609.32981` (`main_5.tex` lines 126–900; Section 9 consists of empirical numerical
  experiments) is formalized inside `namespace Papers.arxiv_2609_32981` and proved **under
  standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
  external megatheorems.
- All carriers interoperate directly with canonical `Mathlib`, `TauCeti`, and `PaperLib`
  definitions (`EuclideanSpace ℝ (Fin d)`, `GameTheory.IsMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn`, `GameTheory.IsVariationalInequalitySol`,
  `GameTheory.planarSkew`, `MonotoneOperator.IsMaximalMonotone`, `TauCeti.HasLipschitzGrad`,
  `TauCeti.projClosedBall`, `Optimization.exists_isQPKKT_of_posDef`,
  `Optimization.sum_mul_sub_le_mul_of_bdd`, `MeasureTheory.IsMartingaleDifference`, and
  `ProbabilityTheory.chung_rate_harmonic_bigO`).
- Where theorem statements in `arXiv:2609.32981` require boundary hypotheses, `## Formalization Notes` documents
  each statement item with exact `main_5.tex` line numbers, a compiling counterexample satisfying
  all standing paper assumptions, and the corresponding amended theorem. Conversely, where a stated
  theorem holds verbatim despite intermediate proof-step slips (notably the Theorem 4.3 feasibility
  bound (9) with exact constant $g^* = \frac{3L_g V}{L} + \frac{\ell_g V^2}{4L^2}$
  and Theorem 6.1 with $\max_i g_i(\bar{x}_T) \le C_2 + C_3 / \sqrt{T}$), the
  stated bound is proved directly without extra hypotheses.

## Module Map

| Module | Sections & Source Labels | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.32981/Prelims.lean` | Sec. 2 (`ass:F`, `ass:g`, `ass:licq`, `eq:QP`, `lem:velocity`, `lem:proj_inactive`) | `feasibleSet`, `AssumpF`, `AssumpG`, `AssumpLICQ`, `IsWeakEpsSol`, `velocityPolytope`, `augVelocityPolytope`, `IsExactQP`, `IsApproxQP`, `lem_velocity`, `approxQP_vi_ineq`, `lem_proj_inactive_repaired`, `smoothedBallG`, `unitDiskStrongWitness` |
| `Papers/arxiv-2609.32981/StronglyMonotone.lean` | Sec. 3 & Sec. 7 (`alg:strong`, `thm:strong`, `eq:strong_opt`, `eq:strong_feas`, `thm:last_strong`) | `algStrongAvg`, `IsAlgStrongRun`, `exists_isAlgStrongRun`, `thm_strong_opt`, `thm_strong_feas_of_zero_mem`, `thm_last_strong_feas_of_zero_mem`, `thm_strong_feas_repaired`, `thm_last_strong_repaired`, `erratum_lem_proj_inactive`, `erratum_thm_strong_feas`, `erratum_thm_last_strong`, `unitDisk_strong_benchmark` |
| `Papers/arxiv-2609.32981/LipschitzExtragradient.lean` | Sec. 4 (`lem:qp_lip`, `alg:lipschitz`, `thm:lipschitz`, `eq:lip_opt`, `eq:lip_feas`, `thm:feas_lb`) | `erratum_lem_qp_lip`, `erratum_lem_qp_lip_scaling`, `lem_qp_lip_repaired`, `lem_qp_lip_repaired_of_isExactQP`, `algLipAvg`, `IsAlgLipRun`, `exists_isAlgLipRun`, `erratum_lip_halfstep_diff`, `thm_lip_opt_of_shared_support`, `thm_lip_feas`, `thm_lip_feas_feasible`, `thm_feas_lb`, `unitDiskStrongLipWitness`, `unitDiskActiveBoundaryLipWitness` |
| `Papers/arxiv-2609.32981/NemirovskiShift.lean` | Sec. 5 (`sec:lower` operator & prefix support) | `literalShiftOp`, `erratum_thm_lb_literal`, `nemirovskiOp`, `nemirovskiOp_monotone`, `nemirovskiOp_lipschitz`, `nemirovskiOp_assumpF`, `nemirovskiGap_of_ortho`, `IsSupportedPrefix`, `isSupportedPrefix_exactQP_step` |
| `Papers/arxiv-2609.32981/LowerBounds.lean` | Sec. 5 (`thm:lb_nonlip`, `thm:lb_lip`) | `thm_lb_lip_repaired`, `thm_lb_lip_qp_span_repaired`, `thm_lb_nonlip_repaired`, `DeterministicQueryAlg`, `runQueryAlg`, `thm_lb_lip_det_query`, `thm_lb_nonlip_det_query` |
| `Papers/arxiv-2609.32981/ParameterFree.lean` | Sec. 6 (`alg:free`, `thm:free`) | `algFreeAvg`, `IsAlgFreeRun`, `exists_isAlgFreeRun`, `thm_free`, `thm_free_witness` |
| `Papers/arxiv-2609.32981/LastIterateImpossibility.lean` | Sec. 7 (`ass:inactive`, `thm:last_impossible`) | `IsRotUnprojRun`, `exists_isRotUnprojRun`, `rotGap`, `rotGap_eq_norm`, `thm_last_impossible` |
| `Papers/arxiv-2609.32981/StochasticMonotone.lean` | Sec. 8 (`alg:stochastic`, `thm:stochastic` monotone) | `miniBatchEst`, `algStochAvg`, `IsAlgStochRun`, `isMartingaleDifference_miniBatch`, `IsAlgStochRun.integral_norm_v_sq_le`, `thm_stochastic_monotone`, `exists_isAlgStochRun_coinAdd`, `stochastic_unitDisk_witness` |
| `Papers/arxiv-2609.32981/StochasticStrong.lean` | Sec. 8 (`thm:stochastic` strongly monotone) | `algStochStrongAvg`, `thm_stochastic_strong`, `thm_stochastic_strong_chung`, `stochastic_strong_unitDisk_witness` |
| `Papers/arxiv-2609.32981/StochasticErrata.lean` | Sec. 8 formalization notes counterexamples | `erratum_stochastic_const_epsQP`, `erratum_stochastic_slow_rate`, `erratum_stochastic_global_M`, `erratum_stochastic_strong_15_112` |

## Formalization Notes

The notes below record statement-level mathematical boundary conditions identified while formalizing
*Primal Methods for Constrained Variational Inequalities: Optimal Rates, Feasibility Trade-offs, and
Lower Bounds* by Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, and Jen-Chih Yao
(`arXiv:2609.32981`, compiled file `main_5.tex` through
`\end{document}` at line 1165). Every item below refers strictly to compiled source statements and
is accompanied by a machine-checked Lean 4 counterexample satisfying all standing assumptions of
the paper, together with the amended theorem.

---

### 1. Eventual Safeguard-Projection Inactivity and Strongly Monotone Feasibility / Last-Iterate Rates (Lemma 2.6, Theorem 3.1, Theorem 7.1)

- **Source location (`arXiv:2609.32981`, `main_5.tex`)**:
  - Lemma 2.6 (lines 199–240, specifically line 213:
    $F(x_t)^\top (x_t - x^*) \ge \mu \|x_t - x^*\|^2$ applied to $x_t \in \overline{B}(0, R)$).
  - Theorem 3.1 (equation (6), lines 263–361).
  - Theorem 7.1 (lines 733–765).
- **Description**:
  At line 213 of `main_5.tex`, the proof of Lemma 2.6 lower-bounds $F(x_t)^\top (x_t - x^*)$ by
  $\mu \|x_t - x^*\|^2$ using $F(x^*)^\top (x_t - x^*) \ge 0$. Because $x^*$ is a variational
  inequality solution on $\mathcal{C}$, $F(x^*)^\top (z - x^*) \ge 0$ holds for $z \in \mathcal{C}$
  but need not hold when $x_t \in \overline{B}(0, R) \setminus \mathcal{C}$. When $0 \notin
  \mathcal{C}$ and $F(x^*)$ points inward from the safeguard boundary $\partial B(0, R)$ toward an
  unconstrained root outside $B(0, R)$, radial projection onto $\overline{B}(0, R)$ can lock the
  iterates onto an infeasible point of $\partial B(0, R)$ for all $t \ge 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2609_32981.erratum_lem_proj_inactive` (`StronglyMonotone.lean`)
  - `Papers.arxiv_2609_32981.erratum_thm_strong_feas` (`StronglyMonotone.lean`)
  - `Papers.arxiv_2609_32981.erratum_thm_last_strong` (`StronglyMonotone.lean`)
  On $\mathbb{R}^2$ with $F(p) = p - (14, 48)$ ($1$-strongly monotone), $g_0(p) = 10 - p_0$, and
  $g_1(p) = \sqrt{1 + \|p - (-100, 0)\|^2} - \sqrt{1 + 110.1^2}$ ($D = 12$, $R = 25 > 2D$,
  `AssumpF`, `AssumpG`, and `AssumpLICQ` all satisfied), starting at $x_0 = (10.05, 0) \in
  \mathcal{C}$ gives $x_t = (7, 24)$ for every $t \ge 1$, so the safeguard projection remains
  active, $g_0(x_T) = g_0(\bar{x}_T) = 3$, and $\|x_T - x^*\|^2$ stays bounded away from $0$.
  (Note that the optimality gap bound (5) in Theorem 3.1 does not depend on Lemma 2.6 and
  holds unconditionally as `thm_strong_opt`.)
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_32981.lem_proj_inactive_repaired` (`Prelims.lean`),
    `Papers.arxiv_2609_32981.thm_strong_feas_repaired`, and
    `Papers.arxiv_2609_32981.thm_last_strong_repaired` (`StronglyMonotone.lean`), under the
    exterior variational inequality condition $0 \le \langle F(x^*), z - x^* \rangle$ on
    $\overline{B}(0, R)$ (automatic e.g. when $F(x^*) = 0$).
  - `Papers.arxiv_2609_32981.thm_strong_feas_of_zero_mem` and
    `Papers.arxiv_2609_32981.thm_last_strong_feas_of_zero_mem` (`StronglyMonotone.lean`), proving
    $\mathcal{O}(1/T)$ feasibility whenever $0 \in \mathcal{C}$ without needing projection
    inactivity.

---

### 2. Parametric QP Lipschitz Continuity and Extragradient Optimality (Lemma 4.1, Theorem 4.3)

- **Source location (`arXiv:2609.32981`, `main_5.tex`)**:
  - Lemma 4.1 (lines 374–407).
  - Theorem 4.3 (optimality equation (8), lines 430–482,
    specifically line 471).
- **Description**:
  1. In Lemma 4.1, the velocity polytope $\widetilde{\mathcal{V}}_\alpha(x)$
     includes constraints $i \in I_x = \{i : g_i(x) \ge 0\}$ discontinuously at the boundary
     $g_i(x) = 0$. Crossing $g_i(x) = 0$ can activate a constraint with strictly positive KKT
     multiplier and cause $v^*(x)$ to jump discontinuously. In addition, on a fixed active set, the
     block KKT inverse norm scales as $\mathcal{O}(1/\sigma_0)$ rather than $2/\sigma_0^2$ when
     $\sigma_0$ is large.
  2. In the proof of Theorem 4.3, line 471 invokes Lemma 4.1 across
     $x_t$ and $x_{t+1/2}$ to bound $\|w_t - v_t\|$. (By contrast, the feasibility conclusion
     (9) holds unconditionally with the exact constant
     $g^* = \frac{3L_g V}{L} + \frac{\ell_g V^2}{4L^2}$ directly from $w_t \in
     \widetilde{\mathcal{V}}_L(x_{t+1/2})$, proved in `thm_lip_feas` and `thm_lip_feas_feasible`.)
- **Lean counterexamples**:
  - `Papers.arxiv_2609_32981.erratum_lem_qp_lip` (`LipschitzExtragradient.lean`): active-set
    boundary discontinuity of $v^*(x)$ under `AssumpF`, `AssumpG`, and `AssumpLICQ`.
  - `Papers.arxiv_2609_32981.erratum_lem_qp_lip_scaling` (`LipschitzExtragradient.lean`):
    fixed-active-set scaling counterexample for $2/\sigma_0^2$.
  - `Papers.arxiv_2609_32981.erratum_lip_halfstep_diff` (`LipschitzExtragradient.lean`):
    half-step velocity-difference counterexample at line 471.
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_32981.lem_qp_lip_repaired` and
    `Papers.arxiv_2609_32981.lem_qp_lip_repaired_of_isExactQP` (`LipschitzExtragradient.lean`):
    explicit Lipschitz bound on pairs sharing an active KKT multiplier support $S$.
  - `Papers.arxiv_2609_32981.thm_lip_opt_of_shared_support` (`LipschitzExtragradient.lean`):
    $\mathcal{O}(1/T)$ optimality gap rate under shared active KKT support along half-steps,
    instantiated on both interior (`unitDiskStrongLipWitness`) and active-boundary
    (`unitDiskActiveBoundaryLipWitness`, $S = \{0\} \ne \emptyset$) trajectories.

---

### 3. Deterministic Lower-Bound Construction and Dimension Scaling (Theorem 5.1, Theorem 5.2)

- **Source location (`arXiv:2609.32981`, `main_5.tex`)**:
  - Theorem 5.1 (lines 559–580) and Theorem 5.2 (lines 582–603).
- **Description**:
  In the proof of Theorems 5.1 and 5.2, the literal skew-symmetric saddle operator
  $F_U(x, y) = (L U^\top S U y, -L U^\top S^\top U x)$ satisfies $F_U(0, 0) = 0$ and
  $\langle F_U(z), 0 - z \rangle = 0$ for all $z$, so the initial point $z_0 = 0$ is already an
  exact $0$-weak-solution after $0$ queries. Furthermore, the literal constraint $g(z) = \|z\|^2 -
  1$ is not globally Lipschitz on $\mathbb{R}^d$ (`AssumpG`), the theorem headers write
  $d = \lceil 1/(2\epsilon)\rceil$ / $\lceil L/(2\epsilon)\rceil$ whereas the proofs construct
  block space $\mathbb{R}^{2n}$, and in Theorem 5.1 exhausting $T = \Omega(1/\epsilon^2)$ steps
  requires $n = \Theta(1/\epsilon^2)$ coordinates.
- **Lean counterexample**:
  - `Papers.arxiv_2609_32981.erratum_thm_lb_literal` (`NemirovskiShift.lean`).
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_32981.nemirovskiOp` (`NemirovskiShift.lean`) adds the Nemirovski shift
    $+(1/(2\sqrt{n})) U^\top e_0$ on `smoothedBallG (d := n + n)` (satisfying both `AssumpF` and
    `AssumpG`), yielding both span-preserving exact-QP lower bounds (`thm_lb_lip_repaired`,
    `thm_lb_lip_qp_span_repaired`, `thm_lb_nonlip_repaired`) and unrestricted adversarial
    deterministic $T$-query lower bounds (`thm_lb_lip_det_query`, `thm_lb_nonlip_det_query` in
    `LowerBounds.lean`).

---

### 4. Stochastic OPCGM Precision, Contraction Rate, Oracle Domain, and Safeguard Conditions (Algorithm 4, Theorem 8.1)

- **Source location (`arXiv:2609.32981`, `main_5.tex`)**:
  - Algorithm 4 (line 828) and Theorem 8.1 (lines 836–895).
- **Description**:
  1. **Decaying QP tolerance (`lines 828, 839, 851, 879`)**: line 879 retains an additive
     $\epsilon_{\mathrm{QP}} / 2$ term while line 839 states an $\mathcal{O}(1/\sqrt{T})$ gap rate;
     a constant positive tolerance $\epsilon_{\mathrm{QP}} > 0$ allows $v_t \equiv 0$ at a
     non-optimal feasible point. Decaying tolerances $\epsilon_{\mathrm{QP},t} \le c_\epsilon /
     (t+1)$ (monotone) and $\epsilon_{\mathrm{QP},t} \le c_\epsilon / (t+1)^2$ (strongly monotone)
     remove the floor, and Abel summation (`Optimization.sum_mul_sub_le_mul_of_bdd`) handles the
     time-varying inverse stepsize $1/(2\eta_t)$ at line 875.
  2. **Strongly monotone contraction factor (`lines 885–887`)**: line 885 writes contraction factor
     $1 - \mu\eta_t / 2 = 1 - 1/(2(t+1))$, whose homogeneous solution decays as
     $\Theta(1/\sqrt{T})$ rather than $\mathcal{O}(1/T)$. Using the full strong-monotonicity factor
     $1 - 2\mu\eta_t = 1 - 2/(t+1)$ yields the claimed $\mathcal{O}(1/T)$ rate.
  3. **Oracle bound domain (`line 837`)**: no globally $\mu$-strongly monotone operator on
     $\mathbb{R}^d$ ($d \ge 1$) can admit a globally bounded unbiased oracle $\|\tilde F(x, \xi)\|
     \le M$ for all $x \in \mathbb{R}^d$; restricting $\|\tilde F(x, \xi)\| \le M$ to the safeguard
     ball $x \in \overline{B}(0, R)$ makes the monotone and strongly monotone hypotheses jointly
     consistent (and matches line 894's application of Lemma 2.5 with $M$).
  4. **Safeguard feasibility and exterior VI condition (`lines 841, 883–894`)**: as in Section 3,
     radial ball projection $x_{t+1} = \min\{1, R/\|y_{t+1}\|\} y_{t+1}$ with $R = 2D + 4M/\alpha =
     6D$ preserves constraint decay when $0 \in \mathcal{C}$ (and expected distance decay to $x^*$
     when $0 \le \langle F(x^*), z - x^* \rangle$ on $\overline{B}(0, R)$), whereas for $0 \notin
     \mathcal{C}$ iterates can lock onto an infeasible boundary point.
- **Lean counterexamples** (`StochasticErrata.lean`):
  - `Papers.arxiv_2609_32981.erratum_stochastic_const_epsQP`
  - `Papers.arxiv_2609_32981.erratum_stochastic_slow_rate`
  - `Papers.arxiv_2609_32981.erratum_stochastic_global_M`
  - `Papers.arxiv_2609_32981.erratum_stochastic_strong_15_112`
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_32981.thm_stochastic_monotone` (`StochasticMonotone.lean`).
  - `Papers.arxiv_2609_32981.thm_stochastic_strong` and
    `Papers.arxiv_2609_32981.thm_stochastic_strong_chung` (`StochasticStrong.lean`).

## Source & Attribution

- **Title**: *Primal Methods for Constrained Variational Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower Bounds*
- **Author(s)**: Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, Jen-Chih Yao
- **Copyright**: Copyright © 2026 Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, Jen-Chih Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32981 (`arXiv:2609.32981`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
