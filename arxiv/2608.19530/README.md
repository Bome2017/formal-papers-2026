# On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine Systems (`arXiv:2608.19530v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in Francesco Cordiano, Kanghui He, and Bart De Schutter, *On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine Systems*, `arXiv:2608.19530v1` (`root.tex`), together with the corresponding counterexamples and corrected statements formalized in Lean 4 under `Papers.arxiv_2608_19530`.

### 1. Infinite-Horizon Coefficient $r_{1,\infty}$ in Proposition 1 (`root.tex`, line 239)

- **Source statement**: In Proposition 1 (`prop:closed_form`, `root.tex`, lines 198–241), the finite-horizon sequence $r_{1,k}$ satisfies $r_{1,0} = 1$ (line 202) and $r_{1,k} = 1 + \sum_{l=0}^{k-1} |a_1^l|$ for $k \ge 1$ (line 233). Line 239 states its limit as
  $$r_{1,\infty} = \frac{1}{1 - |a_1|}.$$
- **Note**: Taking $k \to \infty$ in $r_{1,k} = 1 + \sum_{l=0}^{k-1} |a_1|^l$ for $|a_1| < 1$ yields
  $$r_{1,\infty} = 1 + \sum_{l=0}^{\infty} |a_1|^l = 1 + \frac{1}{1 - |a_1|} = \frac{2 - |a_1|}{1 - |a_1|},$$
  omitting the leading $1 +$ in line 239. However, in the proof of Proposition 1 (`root.tex`, line 552), the sum of $|\alpha_{1,i}|$ at step $k+1$ is $\sum_{l=0}^{k-1} |c_l| = \sum_{l=0}^{k-1} |a_1|^l \le \frac{1}{1 - |a_1|}$ (without the leading $1 +$). Consequently, the weaker condition $R_1 \ge \frac{1}{1 - |a_1|}$—in particular $R_1 = 5 = \frac{1}{1 - 0.8}$ on line 246—suffices for Proposition 1, Part 2 for all $x \in \mathcal{X}$.
- **Lean formalization**: `r1Inf` in [`Counterexample.lean`](Papers/arxiv_2608_19530/Counterexample.lean) records the exact limit $1 + \frac{1}{1 - |a_1|}$, and `prop1_part2_dpValue` and `prop1_part2_infinite_horizon` prove Proposition 1, Part 2 for all $x \in \mathcal{X}$ under the sharp hypothesis $1 / (1 - |a_1|) \le R_1$.

### 2. Matrix Dimensions in Assumption 4 (`root.tex`, line 308)

- **Source statement**: Assumption 4 (`assum:M`, `root.tex`, lines 306–310) considers $Q \in \mathbb{R}^{n_Q \times n}$, $B_j \in \mathbb{R}^{n \times m}$, and $R \in \mathbb{R}^{m_R \times m}$, and requires a matrix $M \in \mathbb{R}^{n \times m}$ such that $R = M^\top Q B_j$ and $\|M\|_q \le 1$.
- **Note**: Because $Q B_j \in \mathbb{R}^{n_Q \times m}$ and $R \in \mathbb{R}^{m_R \times m}$, the product $M^\top Q B_j$ is well-typed and has dimensions $m_R \times m$ if and only if $M \in \mathbb{R}^{n_Q \times m_R}$.
- **Lean formalization**: `CitocProblem.Assumption4` in [`SufficientConditions.lean`](Papers/arxiv_2608_19530/SufficientConditions.lean) types $M$ as `Matrix (Fin nQ) (Fin mR) ℝ`.

### 3. Mode-Switch Exclusion on $\Omega_r$ in Proposition 2 (`root.tex`, lines 407–424)

- **Source statement**: In the proof of Proposition 2 (`prop:PWA`, `root.tex`, lines 407–424), for any initial state $x \in \Omega_r$ and any feasible input $u$, the proof substitutes $f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$ from Assumption 3 (`assum:interior`, `root.tex`, line 300), which only assumes $0_{n+m} \in \mathrm{int}(\mathcal{D}_j)$ and local deadbeat controllability on $\mathcal{E} \subseteq \mathrm{Proj}_{\mathbb{R}^n}(\mathcal{D}_j)$.
- **Note**: When $R$ has a nontrivial kernel (for example $R = 0$), a feasible input $(x, u) \in \mathcal{D}_i$ ($i \ne j$) with $x \in \Omega_r$ and $u \in \ker R$ can trigger a mode switch outside $\mathcal{D}_j$, so $f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$ need not hold for arbitrary feasible $u$. Thus, Proposition 2 requires mode consistency on $\Omega_r$ (e.g., $f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$ for all $x \in \Omega_r$ and feasible $(x, u) \in \mathcal{D}$, which holds automatically for single-mode systems with $f_0 = 0$).
- **Lean formalization**: `prop2_rank_deficient_R_counterexample` in [`SufficientConditions.lean`](Papers/arxiv_2608_19530/SufficientConditions.lean) constructs an explicit 1-dimensional, 3-mode PWA system with $R = 0$ satisfying Assumptions 1, 3, and 4 (`OriginEquilibrium`, `Assumption3`, `Assumption4`) that refutes `ModeConsistentOnBall` for every $r > 0$ (while in that specific 1D $R = 0$ system the two-step collapse $J_k = J_2 = \|x\|_1$ still holds); `CitocProblem.ModeConsistentOnBall` (`SufficientConditions.lean`) supplies the mode-consistency condition under which `CitocProblem.prop2_part1_two_step_collapse` (`SufficientConditions.lean`), `CitocProblem.prop2_part2_value_pwa` (`GlobalValuePwa.lean`), and `CitocProblem.prop2_part2_policy_pwa` (`PolicyPwa.lean`) hold.

### 4. Algebraic Expressions in Appendix B (`root.tex`, lines 596–598)

- **Source statement**: Appendix B (`app:explicit`, `root.tex`, lines 577–599) expresses the infinite-horizon limit $P_\infty(x) = \sum_{j=0}^\infty a^j |x_1 + j x_2|$ for $a = a_1 = a_2 \in (0, 1)$, $x_1 \ge 0$, $x_2 < 0$, and $h = \lfloor -x_1 / x_2 \rfloor$ in lines 596–598 as:
  $$P_\infty(x) = \frac{1 - 2a^{h+1}}{1 - a} x_1 + \frac{a - 2a^{h+2} + 2(h+1)a^{h+1}(a-1)}{(1-a)^2} x_2 = \frac{1 - 2a^{h+1}}{1 - a} x_1 + \frac{a + 2h a^{h+2} - 2h a^{h+1} - 2a^{h+1}}{1 - a^2} x_2$$
  on $-h x_2 \le x_1 < (-h + 1) x_2$, $h = 0, 1, \dots$.
- **Note**: Two typographical errors appear in lines 597–598:
  1. Line 597 writes $1 - a^2$ in the denominator of the second term instead of $(1 - a)^2$ (as in line 596).
  2. Line 598 writes $-h x_2 \le x_1 < (-h + 1) x_2$ instead of $-h x_2 \le x_1 < -(h + 1) x_2$, which is the cone corresponding to $h = \lfloor -x_1 / x_2 \rfloor$ for $x_2 < 0$ (since $h \le -x_1/x_2 < h + 1 \iff -h x_2 \le x_1 < -(h+1)x_2$).
- **Lean formalization**: `appB_explicit_Pinf` and `counterexample_not_isPiecewiseAffineOn` in [`Counterexample.lean`](Papers/arxiv_2608_19530/Counterexample.lean) prove the exact closed-form identity for $P_\infty(x)$ with denominator $(1 - a)^2$ on the cone $-h x_2 \le x_1 < -(h + 1) x_2$ ($x_2 < 0$) and deduce that $J^\star_\infty$ is not piecewise affine on $[-10, 10] \times [-2, 2]$.

## Source & Attribution

- **Title**: *On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine Systems*
- **Author(s)**: Francesco Cordiano, Kanghui He, Bart De Schutter
- **Copyright**: Copyright © 2026 Francesco Cordiano, Kanghui He, Bart De Schutter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19530 (`arXiv:2608.19530v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This folder formalizes the mathematical definitions, lemmas, propositions, counterexamples, and numerical illustrations of Francesco Cordiano, Kanghui He, and Bart De Schutter, *On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine Systems* (`arXiv:2608.19530v1`, `root.tex`). All declarations live inside `namespace Papers.arxiv_2608_19530` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Four minor mathematical discrepancies identified in `arXiv:2608.19530v1`—together with compiling counterexamples and amended theorem statements—are documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2608.19530.lean`](Papers/arxiv_2608_19530/): Root umbrella module re-exporting all formalization leaves.
- [`PolyhedralPwa.lean`](Papers/arxiv_2608_19530/PolyhedralPwa.lean): Mixed-inequality polyhedra (`IsMixedPolyhedron`), polyhedral partitions (`IsPolyhedralPartition`), polyhedral sets (`IsPolyhedralSet`), finite-piece piecewise affine functions (`IsPiecewiseAffineOn`, Definition 1), bridge to `TauCeti.IsPiecewiseAffineOn`, and the Section 2 PWA approximation example (`sec2Approx_uniform_bound`, `not_isPiecewiseAffineOn_sq`).
- [`CitocDynamics.lean`](Papers/arxiv_2608_19530/CitocDynamics.lean): $\ell_1$ and $\ell_\infty$ stage norms (`StageNormType`, `stageNorm`), induced dual matrix norms (`matrixDualNormOp`), singular-value coercivity (`smallestSingularValue`, `coercivityLambda`, `stageNorm_mulVec_ge_lambda`), PWA system dynamics (`PwaSystem`), dynamic programming recursion (`dpFeasibleSet`, `dpValue`), Standing Assumptions 1–2 (`OriginEquilibrium`, `WellPosed`), and Lemma 2 (`CitocProblem.lemma2_finite_entry`).
- [`ParametricLp.lean`](Papers/arxiv_2608_19530/ParametricLp.lean): Constructive Fourier–Motzkin quantifier elimination (`fmElimOne`, `exists_real_satisfies_iff_fmElimOne`), polyhedral projection (`isMixedPolyhedron_proj_fst`), lexicographic finite infimum of PWA functions (`isPiecewiseAffineOn_finsetInf`), and multiparametric linear programming value-function PWA structure (`parametricLp_isPiecewiseAffineOn`).
- [`PolyhedralSelectors.lean`](Papers/arxiv_2608_19530/PolyhedralSelectors.lean): Polyhedral complement decomposition (`exists_mixedPolyhedron_compl_decomp`), polyhedral set intersection/difference (`isPolyhedralSet_inter_mixed`, `isPolyhedralSet_sdiff_mixed`), gluing of PWA functions over finite mixed-polyhedral covers (`isPiecewiseAffineOn_glue_finset`), and existence of PWA selectors (`exists_pwa_selector_of_isMixedPolyhedron`, `exists_pwa_selector_of_fin_mixedPolyhedra`).
- [`Counterexample.lean`](Papers/arxiv_2608_19530/Counterexample.lean): Lemma 3 (`lemma3_triangle_lower_bound`, `lemma3_isLeast`), Proposition 1 (`prop1_part1_summable`, `prop1_part2_dpValue`, `prop1_part2_infinite_horizon`), Appendix B explicit formula (`appB_explicit_Pinf`), and non-PWA proof on the invariant box $[-10, 10] \times [-2, 2]$ (`counterexample_not_isPiecewiseAffineOn`).
- [`SufficientConditions.lean`](Papers/arxiv_2608_19530/SufficientConditions.lean): Norm-ball polyhedrality (`isMixedPolyhedron_normBall`), epigraph LP linearization of $\ell_1/\ell_\infty$ norms (`exists_stageNorm_lp_gadget`, `isPiecewiseAffineOn_stageNorm_mulVec`), Assumptions 3–4 (`Assumption3`, `Assumption4`), Lemma 1 (`CitocProblem.lemma1_deadbeat_optimal`, `CitocProblem.lemma1_pwa_deadbeat_selector`), mode-consistency counterexample (`prop2_rank_deficient_R_counterexample`), and Proposition 2 Part 1 two-step collapse (`CitocProblem.prop2_part1_two_step_collapse`).
- [`Examples.lean`](Papers/arxiv_2608_19530/Examples.lean): Section 4 numerical examples: threshold $\kappa \le 1$ vs. $\kappa > 1$ for Assumption 4 (`sec4_kappa_lt_one_deadbeat`, `sec4_kappa_eq_one_deadbeat`, `sec4_kappa_gt_one_no_deadbeat`), non-necessity example at $\kappa = 1.1$ (`sec4_dpValue_zero` through `sec4_dpValue_succ_three`, `sec4_nonNec_value_isPiecewiseAffineOn`), and joint satisfiability of Standing Assumptions 1–4 at $\kappa = 0.9$ (`sec4_wellPosed_witness`, `sec4_joint_satisfiability`).
- [`GlobalValuePwa.lean`](Papers/arxiv_2608_19530/GlobalValuePwa.lean): Uniform entry time bound (`CitocProblem.prop2_part2_uniform_entry_bound`) and Proposition 2 Part 2 global piecewise-affineness of $J^\star_\infty$ on polyhedral subsets of sublevel sets (`CitocProblem.prop2_part2_value_pwa`).
- [`PolicyPwa.lean`](Papers/arxiv_2608_19530/PolicyPwa.lean): Local PWA deadbeat selector (`CitocProblem.lemma1_pwa_selector`), polyhedrality of nonempty sublevel-set intersections (`CitocProblem.isPolyhedralSet_sublevelSet_inter`), and Proposition 2 Part 2 stationary PWA optimal feedback policy (`CitocProblem.prop2_part2_policy_pwa`).

## Summary of Formalized Results

| Source Reference (`root.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1 (`def:pwa`, line 145) | `IsMixedPolyhedron`, `IsPolyhedralPartition`, `IsPolyhedralSet`, `IsPiecewiseAffineOn` (`PolyhedralPwa.lean`) |
| Section 2 PWA approximation (line 152) | `sec2Approx`, `sec2Approx_uniform_bound`, `not_isPiecewiseAffineOn_sq` (`PolyhedralPwa.lean`) |
| PWA dynamics & CITOC (`eq:pwa_sys`, `citoc:cost`) | `StageNormType`, `stageNorm`, `PwaSystem`, `CitocProblem`, `CitocProblem.dpFeasibleSet`, `CitocProblem.dpValue` (`CitocDynamics.lean`) |
| Assumption 1 (`assum:origin`, line 105) | `CitocProblem.OriginEquilibrium` (`CitocDynamics.lean`) |
| Assumption 2 (`assum:Jfinite`, line 108) | `CitocProblem.WellPosed` (`CitocDynamics.lean`) |
| Lemma 3 (`lemma:aux`, line 497) | `lemma3_triangle_lower_bound`, `lemma3_isLeast` (`Counterexample.lean`) |
| Proposition 1 (`prop:closed_form`, line 198) | `prop1_part1_summable`, `prop1_part2_dpValue`, `prop1_part2_infinite_horizon` (`Counterexample.lean`) |
| Appendix B (`app:explicit`, line 573) & non-PWA proof (line 242) | `appB_explicit_Pinf`, `counterexample_not_isPiecewiseAffineOn` (`Counterexample.lean`) |
| Assumption 3 (`assum:interior`, line 300) | `CitocProblem.Assumption3` (`SufficientConditions.lean`) |
| Assumption 4 (`assum:M`, line 306) | `CitocProblem.Assumption4` (`SufficientConditions.lean`) |
| Lemma 1 (`lemma1`, line 314) | `CitocProblem.lemma1_deadbeat_optimal`, `CitocProblem.lemma1_pwa_deadbeat_selector` (`SufficientConditions.lean`), `CitocProblem.lemma1_pwa_selector` (`PolicyPwa.lean`) |
| Lemma 2 (`lemma2`, line 378) | `coercivityLambda`, `stageNorm_mulVec_ge_lambda`, `CitocProblem.lemma2_finite_entry` (`CitocDynamics.lean`) |
| Proposition 2 (`prop:PWA`, line 389) | `CitocProblem.prop2_part1_two_step_collapse` (`SufficientConditions.lean`), `CitocProblem.prop2_part2_uniform_entry_bound`, `CitocProblem.prop2_part2_value_pwa` (`GlobalValuePwa.lean`), `CitocProblem.isPolyhedralSet_sublevelSet_inter`, `CitocProblem.prop2_part2_policy_pwa` (`PolicyPwa.lean`) |
| Section 4.3 Numerical Examples (`sec:suff`, line 443) | `sec4_kappa_lt_one_deadbeat`, `sec4_kappa_eq_one_deadbeat`, `sec4_kappa_gt_one_no_deadbeat`, `sec4_dpValue_zero`–`sec4_dpValue_succ_three`, `sec4_nonNec_value_isPiecewiseAffineOn`, `sec4_wellPosed_witness`, `sec4_joint_satisfiability` (`Examples.lean`) |
