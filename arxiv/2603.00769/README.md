# Inexact ADMM for Constrained Parabolic Optimal Distributed Control (`arXiv:2603.00769`)

Formalization in Lean 4 of Haiming Song, Jinda Yang, Yuran Yang, and Jianhua Yuan, *An Inexact
Alternating Direction Method of Multipliers for Constrained Parabolic Optimal Distributed Control
Problems*, `arXiv:2603.00769` ([https://arxiv.org/abs/2603.00769](https://arxiv.org/abs/2603.00769)),
from `Manuscript.tex`.

## Formalization Notes

Discrepancies identified in Haiming Song, Jinda Yang, Yuran Yang, and Jianhua Yuan, *An Inexact
Alternating Direction Method of Multipliers for Constrained Parabolic Optimal Distributed Control
Problems*, `arXiv:2603.00769` (`Manuscript.tex`), together with
formal repairs and compiling counterexamples verified under standard Lean axioms.

### 1. Infinite-product lower index in Assumption 1 bounds (Section 3.1, p. 7; Section 3.3, pp. 12–14)

- **Compiled location**: `Manuscript.tex`, Section 3.1 (p. 7,
  immediately following Assumption 2) and Section 3.3, proof of Lemma 4 (eq. (3.22)) and proof of
  Theorem 3 (pp. 12–14).
- **Note**: The manuscript writes the uniform bounds on $\{\beta_k\}_{k=0}^\infty$ as
  $\underline{\beta} = \beta_0 / \prod_{k=1}^\infty (1 + \eta_k)$ and
  $\overline{\beta} = \beta_0 \prod_{k=1}^\infty (1 + \eta_k)$ starting at $k = 1$. However,
  Assumption 1 includes $k = 0$:
  $(1 + \eta_0)^{-1} \beta_0 \le \beta_1 \le (1 + \eta_0) \beta_0$. When $\eta_0 > 0$, $\beta_1$
  can strictly exceed $\beta_0 \prod_{k=1}^\infty (1 + \eta_k)$ or fall below
  $\beta_0 / \prod_{k=1}^\infty (1 + \eta_k)$.
- **Formal repair & counterexample**: In `Papers/arxiv-2603.00769/PenaltySchedules.lean`, the product
  is indexed from $k = 0$ (`penaltyInfProd η := ∏' k : ℕ, (1 + η k)`), yielding verified bounds
  `betaLower β η ≤ β k ≤ betaUpper β η` for all $k \ge 0$ (`betaLower_le`, `le_betaUpper`). Theorem
  `exists_isPenaltySchedule_not_le_prod_from_one` gives an explicit geometric schedule satisfying
  Assumption 1 with $\eta_0 = 1$, $\beta_0 = 1$, $\beta_1 = 2$, and
  $\prod_{k=1}^\infty (1 + \eta_k) < 2 = \beta_1$.

### 2. Unstated step-$0$ dual-subgradient initialization in Lemmas 1–4 and Theorems 1–3 (Section 3.2, pp. 8–10; Section 3.3, pp. 11–14)

- **Compiled location**: `Manuscript.tex`, Section 3.2, Lemma 1 (eq. (3.11)), Lemma 2, and Theorem 1,
  and inherited by Section 3.3, Lemma 3, Lemma 4, Theorem 2, and Theorem 3 via the auxiliary exact
  step.
- **Note**: The proofs deduce $\langle \hat{z}^{k+1} - \hat{z}^k, \hat{\lambda}^{k+1} -
  \hat{\lambda}^k \rangle \le 0$ for every $k \ge 0$ from monotonicity of $\partial R$, using
  $-\hat{\lambda}^k \in \partial R(\hat{z}^k)$. While the $z$-subproblem optimality condition at step
  $k - 1$ guarantees $-\hat{\lambda}^k \in \partial R(\hat{z}^k)$ for all $k \ge 1$, the initial
  pair $(\hat{z}^0, \hat{\lambda}^0)$ is arbitrary unless $-\hat{\lambda}^0 \in \partial R(\hat{z}^0)$
  is assumed (e.g. zero initialization $\hat{z}^0 = \hat{\lambda}^0 = 0$ when $0 \in \mathcal{C}$).
  Without this assumption, eq. (3.11) in Lemma 1 can fail at $k = 0$.
- **Formal repair & counterexample**: In `Papers/arxiv-2603.00769/ExactADMM.lean` and
  `InexactADMM.lean`, step-$0$ estimates explicitly take `MemSubdiffNonsmoothReg μ γ_s a b (z 0) (-lam 0)`
  (automatically satisfied from step $k + 1$ onward via `_succ` variants), and Theorems 1–3 require this
  initialization hypothesis. Theorem `exists_exactAdmm_step_zero_counterexample` constructs an optimal
  saddle point $(0, 0, 0)$ on $[0, 1]$ with $\beta_0 = 1$, $\lambda^0 = -1 \notin -\partial R(0)$,
  where one exact ADMM step reaches $(\hat{u}^1, \hat{z}^1, \hat{\lambda}^1) = (-1/2, 1/2, 0)$ with
  LHS $+1/4 > -1/4 = \text{RHS}$ in Lemma 1.

### 3. Swapped box bounds in Example 1 control projection formula (Section 4.3, p. 17)

- **Compiled location**: `Manuscript.tex`, Section 4.3, Example 1 (p. 17).
- **Note**: For the constraint box $[-0.5, 0.5]$ ($a = -0.5 < b = 0.5$), the manuscript prints
  $\bar{u} = \min(a, \max(b, -\gamma_d \bar{p}))$. Because $a < b \le \max(b, -\gamma_d \bar{p})$,
  this expression evaluates identically to $a = -0.5$ rather than the box projection
  $P_{[a, b]}(-\gamma_d \bar{p}) = \min(b, \max(a, -\gamma_d \bar{p}))$ defined in Section 2.
- **Formal repair**: In `Papers/arxiv-2603.00769/AlgorithmsAndExamples.lean`,
  `example1_manufactured_identities` verifies the PDE, adjoint, and control variational-inequality
  identities using `scalarBoxProj (-0.5) 0.5 (-γ_d * pBar ...)` and proves simultaneously that the
  printed expression $\min(-0.5, \max(0.5, -\gamma_d \bar{p}))$ equals $-0.5$.

## Source & Attribution

- **Title**: *An Inexact Alternating Direction Method of Multipliers for Constrained Parabolic Optimal Distributed Control Problems*
- **Author(s)**: Haiming Song, Jinda Yang, Yuran Yang, Jianhua Yuan
- **Copyright**: Copyright © 2026 Haiming Song, Jinda Yang, Yuran Yang, Jianhua Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00769 (`arXiv:2603.00769`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2603_00769` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and reusable components from
`PaperLib` (soft thresholding, ADMM augmented Lagrangians, variational optimal-control tracking
reduction, variational inequalities, and Krylov/Chebyshev conjugate gradient convergence).

- **Analytical results formalized**: control constraints and $L^1$ nonsmooth regularizer $R$,
  subdifferential monotonicity, closed-form proximal $z$-subproblem solver $P_{\mathcal{C}}(S_\tau)$,
  adaptive penalty schedules (Assumption 1) and summable tolerance sequences (Assumption 2), $M_k$-weighted
  Hilbert norms, smooth tracking functional $J$ and its Fréchet gradient $DJ$, strong monotonicity and
  $L$-Lipschitz cocoercivity, KKT saddle-point characterization and unique optimal control existence,
  exact ADMM KKT/descent/contraction bounds (Lemmas 1–2, Theorem 1), executable residual $\sigma_k$,
  inexact proximity (Proposition 1), inexact descent and uniform boundedness (Lemmas 3–4), strong
  convergence (Theorem 2), nonergodic $R$-linear rate (Theorem 3), Hilbert-space conjugate gradient
  invariants and finite-dimensional termination (Algorithm 1), matrix CG Chebyshev bound, InADMM outer
  loop (Algorithm 2), adaptive $\beta_k$ update rule, Section 4.2 performance metrics (`SRD`, `Obj`,
  `PR`, `DR`), and Section 4.3 Example 1 manufactured-solution PDE/adjoint/optimality verification.
- **Computational experiments**: empirical floating-point mesh-refinement tables, wall-clock timings,
  and simulation plots in Sections 4.3–4.4 (Examples 1–4 figures and tables) are numerical benchmarks
  outside the scope of theorem-proving; the analytical structure (control box, sparse $L^1$ objective,
  Example 1 manufactured solution, and numerical metrics) is formalized, alongside a non-degenerate
  joint non-vacuity witness (`exists_joint_nondegenerate_inexactAdmm_witness`).
- **Formalization notes**: three minor discrepancies in `arXiv:2603.00769` (`Manuscript.tex`) are documented
  with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2603.00769.lean`](Papers/arxiv_2603_00769/): top-level umbrella re-exporting all six
  modules.
- [`Papers/arxiv-2603.00769/ProximalSubproblem.lean`](Papers/arxiv_2603_00769/ProximalSubproblem.lean): admissible box
  $\mathcal{C}$, $L^1$ norm functional, nonsmooth regularizer $R$, subdifferential $\partial R$, and
  closed-form proximal operator $P_{\mathcal{C}}(S_{\gamma_s/\beta_k}(\cdot))$.
- [`Papers/arxiv-2603.00769/PenaltySchedules.lean`](Papers/arxiv_2603_00769/PenaltySchedules.lean): Assumption 1
  (`IsPenaltySchedule`), infinite product $\prod_{k=0}^\infty (1+\eta_k)$, uniform bounds
  $\underline{\beta} \le \beta_k \le \overline{\beta}$, adaptive $\beta_k$ update (Section 4.1),
  Assumption 2 (`IsSummableTolerance`), $M_k$-weighted product norms, and the $k=1$ vs $k=0$
  product-index counterexample.
- [`Papers/arxiv-2603.00769/ProblemFormulation.lean`](Papers/arxiv_2603_00769/ProblemFormulation.lean): smooth tracking
  functional $J$, Fréchet derivative $DJ$, strong monotonicity, $L$-cocoercivity, space-time cylinders,
  coercive parabolic state/adjoint superposition, augmented Lagrangian $L_\beta$, saddle-point KKT
  equivalence, and existence/uniqueness of the optimal control.
- [`Papers/arxiv-2603.00769/ExactADMM.lean`](Papers/arxiv_2603_00769/ExactADMM.lean): exact ADMM step optimality, KKT
  variational bound (Lemma 1), strong-convexity and $L$-smoothness descent (Lemma 2), uniform
  $M_k$-norm linear convergence rate $q_1 \in (0, 1)$ (Theorem 1), and the step-$0$ dual-subgradient
  initialization counterexample.
- [`Papers/arxiv-2603.00769/InexactADMM.lean`](Papers/arxiv_2603_00769/InexactADMM.lean): residual $\sigma_k$, acceptance set
  $\Theta_k$, auxiliary exact step, Proposition 1, inexact descent (Lemma 3), uniform boundedness
  (Lemma 4), strong convergence (Theorem 2), and $R$-linear convergence rate (Theorem 3).
- [`Papers/arxiv-2603.00769/AlgorithmsAndExamples.lean`](Papers/arxiv_2603_00769/AlgorithmsAndExamples.lean): linear subproblem
  operator $H^k$ and right-hand side $d^k$, Algorithm 1 (Hilbert CG and finite-dimensional matrix
  Chebyshev bound), Algorithm 2 (`InADMM`), Section 4.2 performance metrics, Section 4.3 Example 1
  manufactured identities, and joint non-vacuity witness.
- `## Formalization Notes`: source discrepancies, counterexamples, and
  formal repairs.
