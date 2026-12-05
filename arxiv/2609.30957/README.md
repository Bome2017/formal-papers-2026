# Formalization of `arXiv:2609.30957v1`

## Formalization Notes

Four repairable discrepancies in the literal source of `arXiv:2609.30957v1` are formally disproved under standard Lean axioms in `Papers/arxiv_2609_30957/Errata.lean` (`ass_regularity_literal_unsatisfiable`, `lem_existence_of_projection_item3_literal_false`, `lem_change_of_projection_to_river_literal_false`, and `i4_discriminant_and_qBar_literal_false`) and repaired throughout the formalization. See the four items below for full details.

*Towards Understanding Momentum Acceleration in River-Valley Loss Landscape* (Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu, Siyu Chen, Tianhao Wang, Zhiyuan Li; `arXiv:2609.30957v1`).

All four items below are minor, repairable mathematical discrepancies identified in the compiled LaTeX source of `arXiv:2609.30957v1`. For each item, we commit a formal counterexample/disproof theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2609_30957/Errata.lean`, formulate an adjusted formulation preserving the paper's full theorem chain, and prove all downstream lemmas and main theorems under the amended statements (with joint non-vacuity verified on the explicit non-convex curved 3D landscape `landscape3D`).

---

### 1. Uniform Full-Gradient Bound in Assumption 2 (`ass: regularity`, Item 1)

- **Source location:** `tex/preliminaries.tex:44` (`arXiv:2609.30957v1`).
- **Literal statement:** Assumption 2 Item 1 simultaneously requires $\mathcal{B}(w, 6g_{\max}/\gamma) \subset \mathcal{U}$ for every $w \in \mathcal{M}$ and $\|\nabla L(u)\|_2 \le g_{\max}$ for all $u \in \mathcal{U}$.
- **Discrepancy:** Whenever $d \ge 2$ and $\mathcal{M}$ is nonempty, integrating the directional derivative of $\nabla L$ along any unit vector $u \perp v_d(w_0)$ starting at $w_0 \in \mathcal{M}$ out to distance $T = 5 g_{\max}/\gamma < 6 g_{\max}/\gamma$ yields $\langle u, \nabla L(w_0 + T u) \rangle \ge \tfrac{5}{2} g_{\max} > g_{\max}$ by the sharp-direction lower curvature bound $\lambda_{d-1}(\nabla^2 L) > \gamma + 4\gamma_{\mathrm{flat}}$ and slow spinning, contradicting $\|\nabla L\|_2 \le g_{\max}$ on $\mathcal{U}$. Thus the literal assumptions (`Papers.arxiv_2609_30957.AssumptionsLiteral`) have no nonempty model for any $d \ge 2$.
- **Formal disproof:** `Papers.arxiv_2609_30957.ass_regularity_literal_unsatisfiable` (`Papers/arxiv_2609_30957/Errata.lean`).
- **Adjusted formulation:** In `Papers.arxiv_2609_30957.RiverValleyLandscape` (`Papers/arxiv_2609_30957/Defs.lean`), replace the impossible uniform full-gradient bound on $\mathcal{U}$ by the uniform flat-direction bound $\|\mathbf{P}_{\mathrm{f}}(u)\nabla L(u)\|_2 \le g_{\max}/3$ for all $u \in \mathcal{U}$. Pointwise projection lemmas (`lem: existence of projection`, `lem: auxiliary 2`, `lem: tangent vector flat direction`, `lem: change of projection to the river`) carry the explicit local sharp-gradient hypothesis $\|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2 < g_{\max}$, and trajectory lemmas (`lem: uniform momentum bound`, `lem: sharp direction`, `lem: change sharp`) carry explicit gradient bounds along the iterate segment (which are discharged inductively for both GD and GD-M in `VanillaGD.lean` and `FlatDominance.lean`).

---

### 2. Missing Square on the Right-Hand Side of `lem: existence of projection` (Item 3)

- **Source location:** `tex/appendix/technical.tex:371` (`arXiv:2609.30957v1`).
- **Literal statement:**
  $$\|\mathbf{P}_{\mathrm{s}}(\phi(w, t))\nabla L(\phi(w, t))\|_2^2 \le \exp(-\gamma t / 2)\cdot \|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2.$$
- **Discrepancy:** Evaluating at $t = 0$ gives $\|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2^2 \le \|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2$, which fails whenever $\|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2 > 1$. On the explicit 3D landscape `landscape3D ((200 : ℝ)⁻¹ ^ 40)` at $w = (3/4, 0, 0)$ and $t = 0$, we have $\mathcal{B}(w, 2g_{\max}/\gamma) \subset \mathcal{U}$ and $8 < \|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2^2 < g_{\max}^2 = 16$, so the literal inequality fails.
- **Formal disproof:** `Papers.arxiv_2609_30957.lem_existence_of_projection_item3_literal_false` (`Papers/arxiv_2609_30957/Errata.lean`).
- **Adjusted formulation:** Square the right-hand side to match the homogeneous Lyapunov decay inequality:
  $$\|\mathbf{P}_{\mathrm{s}}(\phi(w, t))\nabla L(\phi(w, t))\|_2^2 \le \exp(-\gamma t / 2)\cdot \|\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)\|_2^2,$$
  proved in `Papers.arxiv_2609_30957.lem_existence_of_projection_1_2_3` (`Papers/arxiv_2609_30957/RiverFlow.lean`).

---

### 3. Right-Hand Side Norm in `lem: change of projection to the river`

- **Source location:** `tex/appendix/technical.tex:497` (`arXiv:2609.30957v1`).
- **Literal statement:**
  $$\|\nabla \Phi(w) u - \mathbf{P}_{\mathrm{f}}(w) u\|_2 \le 5\kappa \cdot \|\mathbf{P}_{\mathrm{f}}(w) u\|_2$$
  for every $w$ with $\mathcal{B}(w, 2g_{\max}/\gamma) \subset \mathcal{U}$ and every direction $u \in \mathbb{R}^d$.
- **Discrepancy:** When $u \in \ker(\mathbf{P}_{\mathrm{f}}(w)) \setminus \{0\}$, the right-hand side vanishes, which would force $\nabla \Phi(w) u = 0$ for every sharp perturbation $u$. In dimension $d \ge 3$ with spinning eigenspaces ($\kappa > 0$), two sharp-direction eigenvalues of distinct strengths cause the projection flow $\phi(w, t)$ to acquire a first-order drift along the river direction under a sharp perturbation. On the explicit 3D landscape $L(x, y, z) = 2x^2 + y^2 - z + \mu x y \sin z$ with $\mu = 200^{-40}$ at $w_0 = (0, 1/10, 0)$ and $u = \mathbf{P}_{\mathrm{s}}(w_0) e_0 \ne 0$, we prove $\|\nabla \Phi(w_0) u\|_2 \ge \mu / 200 > 0 = 5\kappa \|\mathbf{P}_{\mathrm{f}}(w_0) u\|_2$.
- **Formal disproof:** `Papers.arxiv_2609_30957.lem_change_of_projection_to_river_literal_false` (`Papers/arxiv_2609_30957/Errata.lean`, supported by `Errata3D.lean`, `Errata3DTrap.lean`, `Errata3DODE.lean`).
- **Adjusted formulation:** Replace $\|\mathbf{P}_{\mathrm{f}}(w) u\|_2$ on the right-hand side with the full Euclidean norm $\|u\|_2$:
  $$\|\nabla \Phi(w) u - \mathbf{P}_{\mathrm{f}}(w) u\|_2 \le 5\kappa \cdot \|u\|_2,$$
  proved in `Papers.arxiv_2609_30957.lem_change_of_projection_to_river` (`Papers/arxiv_2609_30957/RiverGeometry.lean`, via `norm_fderiv_riverProj_sub_flatProj_le` in `RiverFlow.lean`). All downstream uses in `VanillaGD.lean` and `MainTheorem.lean` go through cleanly with this amended bound.

---

### 4. Parameter Smallness Condition for $\mathcal{I}_4$ Discriminant and $\bar{q}$ Bound

- **Source location:** `tex/appendix/momentum_lemmas.tex:21, 2480-2523` (`arXiv:2609.30957v1`).
- **Literal statement:** The condition on $\beta$ in `thm: main formal` (`eq: condition on beta and eta`, line 21) is stated as $\beta \le \min\{0.99, 1 - \varsigma(\beta)\}$, which is used at lines 2489–2523 to claim that the quadratic inequality (line 2480) has real roots with nonnegative discriminant $R(\beta) \ge 0$ (`polyR (1 / ς) β`) and admits solutions $\eta \in \mathcal{I}_4$.
- **Discrepancy:** Under the literal condition $\beta \le \min\{0.99, 1 - \varsigma(\beta)\}$, the intermediate-value theorem on `landscape3D ((200 : ℝ)⁻¹ ^ 40)` yields $\beta \in (1/2, 0.99)$ with $\varsigma(\beta) = (1 - \beta)/2 < 1 - \beta$, for which
  $$R(\beta) = -(1 + \beta)(2\beta - 1)^2 < 0$$
  and the left-hand side of line 2480 (`qBarTerm β η λ`) strictly exceeds $1/\varsigma(\beta)$ for every admissible $\eta, \lambda$ with $0 < \eta \lambda < 2(1+\beta)/(1-\beta)$.
- **Formal disproof:** `Papers.arxiv_2609_30957.i4_discriminant_and_qBar_literal_false` (`Papers/arxiv_2609_30957/Errata.lean`).
- **Adjusted formulation:** Tighten $\varsigma(\beta) \le 1 - \beta$ to $4\varsigma(\beta) \le 1 - \beta$, under which $R(\beta) \ge 1 + \beta > 0$ (`Papers.arxiv_2609_30957.polyR_ge_one_add_of_four_mul_le`), the Footnote-1 exact right endpoint `i4UpperFactor` of $\mathcal{I}_4$ is well-defined and lies strictly in $(0, 2(1+\beta)/(1-\beta))$, and the required bound $\varsigma(\beta) \le \bar{q}$ holds throughout $\mathcal{I}_4$ (`Papers.arxiv_2609_30957.paramS_le_qBar_of_mem_intervalI4`, `ParameterProperties.lean`). All downstream induction lemmas and `thm_main_formal` / `thm_main` are proved under this amended condition and verified jointly non-vacuous in `thm_main_formal_nonvacuous_3D`.

## Source & Attribution

- **Title**: *Towards Understanding Momentum Acceleration in River-Valley Loss Landscape*
- **Author(s)**: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu, Siyu Chen, Tianhao Wang, Zhiyuan Li
- **Copyright**: Copyright © 2026 Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu, Siyu Chen, Tianhao Wang, Zhiyuan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30957 (`arXiv:2609.30957v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This package formalizes all mathematical definitions, technical lemmas, propositions, remarks, and theorems of Lu et al., *Towards Understanding Momentum Acceleration in River-Valley Loss Landscape* (`arXiv:2609.30957v1`), in Lean 4 inside `namespace Papers.arxiv_2609_30957`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Manifold.IsEmbeddedSubmanifold`, `ODE.existsUnique_globalForward_of_compactTrapping`, `TauCeti.flowOf`, `Matrix.IsSchurStable`, `Matrix.steinLinearMap`, `Optimization.heavyBallIter`, and unitarily invariant Davis–Kahan $\sin\Theta$ bounds).

During formalization, four minor, repairable mathematical discrepancies were discovered in the compiled LaTeX source of `arXiv:2609.30957v1`. Each literal statement is formally disproved under standard Lean axioms in `Papers/arxiv_2609_30957/Errata.lean` (with supporting 3D analysis in `Landscape3D.lean`, `Errata3D.lean`, `Errata3DTrap.lean`, and `Errata3DODE.lean`), and the entire theorem chain—including the improved vanilla GD analysis (`thm: gd`, `thm: gd formal`) and the heavy-ball momentum acceleration main theorems (`thm: main`, `thm: main formal`)—is proved cleanly under the adjusted formulations documented in `## Formalization Notes`.

Empirical experiments and numerical plots in the paper (Section 3.2 toy-landscape plots, Section 4 GPT-Neo / TinyStories experiments, and Appendix E hyperparameter sweeps) are empirical illustrations rather than theorem-proof claims and are not formalized.

---

## Module Architecture

- `Papers/arxiv_2609_30957.lean` — Umbrella module re-exporting all 16 leaf modules.
- `Papers/arxiv_2609_30957/Defs.lean` — Core Hessian/eigenvalue API, flat/sharp projections $\mathbf{P}_{\mathrm{f}}, \mathbf{P}_{\mathrm{s}}$, river tangent projection $\mathbf{P}_{\mathcal{M}}$, `AssumptionsLiteral` and repaired `RiverValleyLandscape`, GD and GD-M iterations (bridged to `Optimization.heavyBallIter`), Lyapunov matrices $\boldsymbol{T}, \boldsymbol{P}$, and parameter constants/intervals $\mathsf{A}, \mathsf{B}, \mathsf{C}, \mathsf{D}_1, \mathsf{D}_2, \varsigma, \mathcal{I}_1, \dots, \mathcal{I}_4, k_\star$.
- `Papers/arxiv_2609_30957/MatrixStability.lean` — Schur quadratic stability test (`lem: Schur`), spectral radius and discrete Lyapunov criterion (`prop: eigen values`), closed-form Lyapunov solution and sensitivity (`prop: sensitivity of P`), Weyl eigenvalue perturbation (`lem: eigen perturbation`), and Davis–Kahan $\sin\Theta$ theorem (`thm:davis-kahan-sin-theta`) for arbitrary unitarily invariant norms, operator norm, and Frobenius norm.
- `Papers/arxiv_2609_30957/RiverFlow.lean` — River spinning (`lem: river spinning`), projection ODE flow $\phi(w, t)$ and projection map $\Phi(w)$, existence, distance bound, exponential decay, and differentiability + Jacobian bound (`lem: existence of projection`).
- `Papers/arxiv_2609_30957/RiverGeometry.lean` — Jacobian bound of $\Phi$ (`lem: change of projection to the river`), projection variation along segments (`lem: change sharp`), closedness of $\mathcal{M}$, tangent direction alignment (`lem: tangent direction`), flat gradient comparison (`lem: auxiliary 2`), Riemannian reference flow $x(t)$ and continuous reparametrization $S(t)$, and tangent-vector approximation (`lem: tangent vector flat direction`).
- `Papers/arxiv_2609_30957/ParameterProperties.lean` — Useful parameter bounds (`prop: useful properties`), auxiliary scalar inequality (`lem: auxiliary inequality 1`), uniform momentum bound (`lem: uniform momentum bound`), $\mathcal{I}_4$ discriminant and $\bar{q}$ bounds, and non-emptiness of $\mathcal{I}(\beta)$ (Remark on the range of $\eta$ and $\beta$).
- `Papers/arxiv_2609_30957/SharpOperators.lean` — Block $2d \times 2d$ operators (`sharpStepTMatrix`, `stepPMatrix`, `tildePMatrix`), orthogonal congruence, positive definiteness, and Stein identity.
- `Papers/arxiv_2609_30957/SharpDirections.lean` — Weighted sharp-state norm contraction, operator/Lyapunov perturbation bounds, and the sharp-direction analysis (`lem: sharp direction`).
- `Papers/arxiv_2609_30957/InductionSteps.lean` — One-step flat-gradient variation (`lem: flat gradient one step change`) and induction arguments 1–3 (`lem: induction 1`, `lem: induction 2`, `lem: induction 3`).
- `Papers/arxiv_2609_30957/FlatDominance.lean` — Global induction and interpolation estimates establishing dominance of the flat direction (`lem: flat dominance momentum`).
- `Papers/arxiv_2609_30957/VanillaGD.lean` — Improved vanilla GD analysis: sharp/flat dominance (`lem: sharp dominance`), formal and informal GD theorems (`thm: gd formal`, `thm: gd`).
- `Papers/arxiv_2609_30957/MainTheorem.lean` — River-tracking lemma (`lem: gd momentum tracks the river closely formal`), linear time-index growth (`lem: time index grows almost linearly with learning rate formal`), coordinate shift (`rem: post-transient time shift`), main theorems (`thm: main formal`, `thm: main`), proof-outline lemmas, comparison/discussion identities (`rem: gd comparison`, two-step heavy-ball recursion, loss decay along reference flow), and the 3D joint non-vacuity witness (`thm_main_formal_nonvacuous_3D`).
- `Papers/arxiv_2609_30957/Landscape3D.lean` — Explicit non-convex curved 3D river-valley landscape `landscape3D μ hμ` for $L(x, y, z) = 2x^2 + y^2 - z + \mu x y \sin z$ ($|\mu| \le 200^{-40}$).
- `Papers/arxiv_2609_30957/Errata3D.lean`, `Errata3DTrap.lean`, `Errata3DODE.lean`, `Errata.lean` — Quantitative 3D projection-flow estimates and formal disproofs of all four literal formalization notes.

---

## Theorem Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2609_30957`.

| Source Item (`arXiv:2609.30957v1`) | Source Location | Lean Declaration | Module |
|---|---|---|---|
| Assumption 1 & 2 (`ass: existence`, `ass: regularity`) | `tex/preliminaries.tex:24-51` | `RiverValleyLandscape` (repaired); `AssumptionsLiteral` (literal) | `Defs.lean` |
| Definition (River-valley landscape) | `tex/preliminaries.tex:67-69` | `RiverValleyLandscape` | `Defs.lean` |
| Theorem (`thm: gd`, informal) | `tex/theory.tex:21-32` | `thm_gd` | `VanillaGD.lean` |
| Remark (`rem: gd comparison`) | `tex/theory.tex:63-67` | `rem_gd_comparison_lr_gt` | `MainTheorem.lean` |
| Theorem (`thm: main`, informal) | `tex/theory.tex:89-129` | `thm_main` | `MainTheorem.lean` |
| Lemma (`lem: flat dominance momentum main`) | `tex/proof.tex:78-85` | `lem_flat_dominance_momentum_main` | `MainTheorem.lean` |
| Lemma (`lem: gd momentum tracks the river closely`) | `tex/proof.tex:108-114` | `lem_gd_momentum_tracks_the_river_closely` | `MainTheorem.lean` |
| Lemma (`lem: time index grows almost linearly...`) | `tex/proof.tex:122-127` | `lem_time_index_grows_almost_linearly_with_learning_rate` | `MainTheorem.lean` |
| Theorem (`thm: main formal`) | `tex/appendix/momentum_lemmas.tex:7-57` | `thm_main_formal` | `MainTheorem.lean` |
| Remark (`rem: post-transient time shift`) | `tex/appendix/momentum_lemmas.tex:59-75` | `rem_post_transient_time_shift` | `MainTheorem.lean` |
| Remark (Range of $\eta$ and $\beta$) | `tex/appendix/momentum_lemmas.tex:77-88` | `mem_intervalI_nonempty_of_small`, `one_lt_i4UpperFactor_of_four_mul_le` | `ParameterProperties.lean` |
| Lemma (`lem: flat dominance momentum`) | `tex/appendix/momentum_lemmas.tex:257-272` | `lem_flat_dominance_momentum` | `FlatDominance.lean` |
| Proposition (`prop: useful properties`) | `tex/appendix/momentum_lemmas.tex:352-388` | `prop_useful_properties` | `ParameterProperties.lean` |
| Lemma (`lem: uniform momentum bound`) | `tex/appendix/momentum_lemmas.tex:734-740` | `lem_uniform_momentum_bound` | `ParameterProperties.lean` |
| Lemma (`lem: sharp direction`) | `tex/appendix/momentum_lemmas.tex:757-798` | `lem_sharp_direction` | `SharpDirections.lean` |
| Lemma (`lem: flat gradient one step change`) | `tex/appendix/momentum_lemmas.tex:2037-2047` | `lem_flat_gradient_one_step_change` | `InductionSteps.lean` |
| Lemma (`lem: induction 1`) | `tex/appendix/momentum_lemmas.tex:2154-2164` | `lem_induction_1` | `InductionSteps.lean` |
| Lemma (`lem: induction 2`) | `tex/appendix/momentum_lemmas.tex:2206-2220` | `lem_induction_2` | `InductionSteps.lean` |
| Lemma (`lem: induction 3`) | `tex/appendix/momentum_lemmas.tex:2282-2301` | `lem_induction_3` | `InductionSteps.lean` |
| Lemma (`lem: auxiliary inequality 1`) | `tex/appendix/momentum_lemmas.tex:2789-2794` | `lem_auxiliary_inequality_1` | `ParameterProperties.lean` |
| Lemma (`lem: gd momentum tracks the river closely formal`) | `tex/appendix/momentum_lemmas.tex:2807-2812` | `lem_gd_momentum_tracks_the_river_closely_formal` | `MainTheorem.lean` |
| Lemma (`lem: time index grows almost linearly... formal`) | `tex/appendix/momentum_lemmas.tex:2875-2882` | `lem_time_index_grows_almost_linearly_with_learning_rate_formal` | `MainTheorem.lean` |
| Lemma (`lem: Schur unit-disk stability test...`) | `tex/appendix/technical.tex:65-74` | `lem_schur_quadratic` | `MatrixStability.lean` |
| Proposition (`prop: eigen values`) | `tex/appendix/technical.tex:76-102` | `prop_stepTMatrix_isSchurStable`, `prop_lyapunov_criterion` | `MatrixStability.lean` |
| Proposition (`prop: sensitivity of P`) | `tex/appendix/technical.tex:321-333` | `prop_sensitivity_of_P`, `prop_sensitivity_of_P_of_pos` | `MatrixStability.lean` |
| Lemma (`lem: existence of projection...`) | `tex/appendix/technical.tex:360-375` | `lem_existence_of_projection_1_2_3`, `differentiableAt_riverProj` | `RiverFlow.lean` |
| Lemma (`lem: river spinning`) | `tex/appendix/technical.tex:383-389` | `lem_river_spinning` | `RiverFlow.lean` |
| Lemma (`lem: change sharp`) | `tex/appendix/technical.tex:396-404` | `lem_change_sharp`, `lem_change_sharp_of_grad_le` | `RiverGeometry.lean` |
| Lemma (`lem: tangent direction`) | `tex/appendix/technical.tex:419-424` | `lem_tangent_direction` | `RiverGeometry.lean` |
| Lemma (`lem: auxiliary 2`) | `tex/appendix/technical.tex:432-439` | `lem_auxiliary_2` | `RiverGeometry.lean` |
| Lemma (`lem: tangent vector flat direction`) | `tex/appendix/technical.tex:445-460` | `lem_tangent_vector_flat_direction` | `RiverGeometry.lean` |
| Lemma (`lem: change of projection to the river`) | `tex/appendix/technical.tex:494-499` | `lem_change_of_projection_to_river` | `RiverGeometry.lean` |
| Lemma (`lem: eigen perturbation`) | `tex/appendix/technical.tex:509-514` | `lem_eigen_perturbation`, `lem_eigen_perturbation_symm`, `lem_eigen_perturbation_op` | `MatrixStability.lean` |
| Lemma (`thm:davis-kahan-sin-theta`) | `tex/appendix/technical.tex:518-551` | `thm_davis_kahan_sin_theta`, `thm_davis_kahan_sin_theta_opNorm`, `thm_davis_kahan_sin_theta_frobenius` | `MatrixStability.lean` |
| Theorem (`thm: gd formal`) | `tex/appendix/proofs_gd.tex:9-21` | `thm_gd_formal` | `VanillaGD.lean` |
| Lemma (`lem: sharp dominance`) | `tex/appendix/proofs_gd.tex:33-39` | `lem_sharp_dominance` | `VanillaGD.lean` |
| Discussion identities (two-step heavy ball, loss decay) | `tex/appendix/discussions.tex:19-23, 61-65` | `gdmW_two_step_recursion`, `hasDerivAt_loss_refFlow` | `MainTheorem.lean` |

---

## Non-Vacuity Witnesses

- `Papers.arxiv_2609_30957.landscape3D_nonempty` (`Errata.lean`): verifies that the non-convex curved 3D landscape $L(x,y,z) = 2x^2 + y^2 - z + \mu x y \sin z$ (`landscape3D μ hμ` for $|\mu| \le 200^{-40}$) satisfies every field of `RiverValleyLandscape 3` with nonempty river manifold $\mathcal{M} = \{x = y = 0\}$.
- `Papers.arxiv_2609_30957.thm_main_formal_nonvacuous_3D` (`MainTheorem.lean`): simultaneously verifies all hypotheses and instantiates the conclusions of `thm_main_formal`, `thm_gd_formal`, and `lem_flat_dominance_momentum` on `landscape3D ((200 : ℝ)⁻¹ ^ 40)` with $w_0 = 0$, $\beta = 1/2$, and $\eta = 1/200$.

---
