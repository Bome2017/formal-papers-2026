# Formalization of `arXiv:2605.17664v2` (`Modified_AA_NSE.tex`)

Lean 4 formalization of all mathematical definitions, algorithms, lemmas, theorems, remarks, and Appendix identities from *On a blended Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis and adaptive depth selection* by Yunhui He and Leo G. Rebholz (`arXiv:2605.17664v2`, `Modified_AA_NSE.tex`), inside `namespace Papers.arxiv_2605_17664`.

## Formalization Notes

The notes below record discrepancies and minor notational adjustments identified in the compiled LaTeX statements of `Modified_AA_NSE.tex` (`arXiv:2605.17664v2`) during formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with compiling counterexamples and the repaired Lean statements.

### 1. Depth-One Convergence Estimate (`m = 1`, Theorem 3.1)

- **Source location**: `Modified_AA_NSE.tex` (`arXiv:2605.17664v2`), Section 3.1, Theorem 3.1 and its intermediate proof inequalities.
- **Note**:
  1. **Omitted trilinear continuity constant `M`**: The quadratic remainder in Theorem 3.1 is written as
     $$\frac{2\bar\alpha^2\kappa^2}{\nu^2(1-\kappa)^2}\bigl(\|g(u_k)\|_{V'}^2 + \|g(u_{k-1})\|_{V'}^2\bigr),$$
     omitting the trilinear continuity constant $M$ from Eqs. (6)–(7) ($|(v \cdot \nabla w, \chi)| \le M \|\nabla v\|\|\nabla w\|\|\nabla \chi\|$), which appears explicitly in the general-depth Theorem 3.2. Note that $\kappa = M \nu^{-2} \|f\|_{V'}$ can remain smaller than $1$ even when $M \gg 1$ provided $\|f\|_{V'}$ is correspondingly small, so $M$ cannot be absorbed into $\kappa$ without a separate scale factor.
  2. **Explicit per-step weight bound**: Theorem 3.1 and Theorem 3.2 assume $\max_k |\alpha_k| \le \bar\alpha$; in the formalization, this weight bound is stated explicitly per step as `(hαBar : ∀ j : Fin (min k 1 + 1), |α k j| ≤ αBar)` (and analogously for general depth `m`).
- **Compiling counterexample**: [`exists_counterexample_depthOne_without_M`](Papers/arxiv_2605_17664/DepthOne.lean) constructs an explicit two-dimensional contractive steady Navier–Stokes `AAg(1)` trajectory with `ν = 1`, `M = 100` (attained sharply on unit vectors), `F = dualFormNorm A f = 1 / 200`, `κ = 1 / 2 < 1`, and `αBar = max |α 2 0| |α 2 1|`, demonstrating that both inequalities in Theorem 3.1 fail strictly at step `k = 2` if the factor `M` is omitted.
- **Amended formalization**: [`dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_theta`](Papers/arxiv_2605_17664/DepthOne.lean), [`dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_gamma`](Papers/arxiv_2605_17664/DepthOne.lean), [`IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le`](Papers/arxiv_2605_17664/DepthOne.lean), and their continuous and discrete specializations include the factor `M` in the numerator of the quadratic remainder and take `(hαBar : ∀ j : Fin (min k 1 + 1), |α k j| ≤ αBar)` explicitly.

### 2. General-Depth Difference Identity (`m > 1`, Lemma 3.2 / Appendix)

- **Source location**: `Modified_AA_NSE.tex` (`arXiv:2605.17664v2`), Section 3.2, Lemma 3.2, and the Appendix proof of Lemma 3.2 and remainder expansion of $R$.
- **Note**:
  - In the general $j < k - 1$ formula of Lemma 3.2 and its Appendix restatement, the line break drops the leading minus sign before `(1 - α_{k+1} - ... - α_j) ẽ_j`.
  - In the Appendix expansion of the remainder $R$, the generic row prints `+ (1 - α_{k+1} - ... - α_j) ẽ_j` with a plus sign rather than a minus sign, and the final row prints `+ α_{k-m+1} ẽ_{k-m+2}` with a plus sign rather than a minus sign (whereas the subsequent recombination steps use the correct negative signs).
- **Compiling counterexample**: [`exists_counterexample_ilemma_plus_sign`](Papers/arxiv_2605_17664/GeneralDepthCounterexample.lean) constructs an explicit two-dimensional contractive steady Navier–Stokes `AAg(4)` trajectory (`ν = 1`, `M = 1`, `F = 1 / 4`, `κ = 1 / 4 < 1`) at `m = 4`, `k = 5`, and `j = 3` (`i = 3`) where the `+` sign variant of the tail sum is strictly unequal to `u_{k+1} - ũ_j`.
- **Amended formalization**: [`aagConsStep_sub_picard_eq_add_sub`](Papers/arxiv_2605_17664/GeneralDepth.lean) (along with [`aagConsStep_sub_picard_eq_sum_indicator`](Papers/arxiv_2605_17664/GeneralDepth.lean), [`aagConsStep_sub_picard_zero`](Papers/arxiv_2605_17664/GeneralDepth.lean), and [`aagConsStep_sub_picard_fwd`](Papers/arxiv_2605_17664/GeneralDepth.lean)) establishes the identity with the minus sign on all tail terms `(1 - ∑_{r ≤ s} α_r) • ẽ_s`.

### 3. Minor Notational Notes (No Discrepancy in Theorem Statements)

- In Section 3, Lemma 3.1 (Eq. (19)) bounds $\|\nabla(\hat u - \hat v)\|$ for arbitrary functions $\hat u, \hat v \in V$ independently of any depth parameter $m$; [`formNorm_sub_le_of_nsNonlinearResidual`](Papers/arxiv_2605_17664/NonlinearResidual.lean) formalizes this estimate directly in that generality.
- Theorem 3.2 assumes $m > 1$ and $k > m$, and Remark 3.2 assumes $1 < k \le m$; the formalized bounds [`IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min`](Papers/arxiv_2605_17664/GeneralDepth.lean) (`m < k`), [`IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_of_le`](Papers/arxiv_2605_17664/GeneralDepth.lean) (`k ≤ m`), and [`IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth`](Papers/arxiv_2605_17664/GeneralDepth.lean) (all `m, k`) hold in full generality without the lower bounds `1 < m` or `1 < k`, strictly generalizing the source statements.
- In Section 3, the test function in deriving Eq. (20) is written as $v = e_k$ in the prose (the bound follows from testing with $v = \tilde e_k$); the stated inequality Eq. (20) is faithful and is proved in [`formNorm_picardStep_diff_le`](Papers/arxiv_2605_17664/NonlinearResidual.lean).

## Source & Attribution

- **Title**: *On a blended Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis and adaptive depth selection*
- **Author(s)**: Yunhui He, Leo G. Rebholz
- **Copyright**: Copyright © 2026 Yunhui He, Leo Rebholz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17664v2 (`arXiv:2605.17664v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical content of Sections 1–3, the discrete Stokes dual-norm identity (`‖φ_h‖_{V'}^2 = (φ_h, A_h⁻¹ φ_h)`) and adaptive depth selection rule of Section 4, and the Appendix identities are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), along with continuous `H¹₀(Ω; ℝ^d)` solenoidal and inf–sup stable mixed-FEM specializations plus non-vacuity witnesses on 2D and 3D unit balls.
- **Out of scope**: Empirical CFD experiments, mesh/plot figures, and floating-point solver timings in Section 4 (Figures 1–8) are numerical illustrations and are not formalized.
- **Statement discrepancies**: Two discrepancies in the compiled TeX statements of Section 3 and the Appendix are amended in the formalization and accompanied by explicit compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`NonlinearResidual.lean`](Papers/arxiv_2605_17664/NonlinearResidual.lean) | Dual inner-product forms, steady NSE nonlinear residual `g` (Eq. (14)), dual-norm characterization (Eq. (15)), Temam dual-norm bound (Eq. (7)), Picard bounds (Eqs. (13), (17), (18)), iterate-difference bound (Lemma 3.1, Eq. (19)), and Picard-difference bound (Eq. (20)). |
| [`AccelerationAlgorithms.lean`](Papers/arxiv_2605_17664/AccelerationAlgorithms.lean) | Dual-norm triangle inequalities, affine-vs-difference weight equivalence, classical Anderson acceleration (`AA(m)`, Algorithm 1), and nonlinear GMRES (`NGMRES(m)`, Algorithm 2) with minimizer existence. |
| [`AAgMethod.lean`](Papers/arxiv_2605_17664/AAgMethod.lean) | Unconstrained (`AAg(m)`) and unit-sum constrained (`AAg(m)`, Algorithm 3) formulations, equivalence theorems, Hilbert/finite-dimensional dual-norm minimizer existence, and real non-vacuity examples. |
| [`GainAndAdaptiveDepth.lean`](Papers/arxiv_2605_17664/GainAndAdaptiveDepth.lean) | Acceleration gain factor `θ_{k+1}` (`≤ 1`), rate predictor `γ_{k+1}` (`≤ θ_{k+1} κ`), minimum linear-rate bound, and Section 4.4 residual-ratio adaptive depth update rule. |
| [`DepthOne.lean`](Papers/arxiv_2605_17664/DepthOne.lean) | Section 3.1 identities (Eqs. (21)–(22)), weak residual identity, repaired depth-one (`m = 1`) convergence theorem (Theorem 3.1) with trilinear constant `M` and explicit coefficient bound `αBar`, and compiling counterexample without `M`. |
| [`GeneralDepth.lean`](Papers/arxiv_2605_17664/GeneralDepth.lean) | Amended Lemma 3.2 difference identities, Appendix remainder expansions and Eq. (23), quadratic remainder bounds (Eq. (24)), Theorem 3.2, Remark 3.2 (`k ≤ m`), unified `min k m` estimate, and trajectory extension/existence theorems. |
| [`GeneralDepthCounterexample.lean`](Papers/arxiv_2605_17664/GeneralDepthCounterexample.lean) | Explicit 2D contractive steady Navier–Stokes `AAg(4)` trajectory refuting the omitted-minus (`+`) tail sign variant of Lemma 3.2. |
| [`DiscreteStokesDualNorm.lean`](Papers/arxiv_2605_17664/DiscreteStokesDualNorm.lean) | Section 4 discrete Stokes dual-norm identity `‖φ_h‖_{V'}^2 = (φ_h, A_h⁻¹ φ_h)`, bijectivity/positivity properties, and bilinear dual inner-product identities. |
| [`ContinuousNavierStokes.lean`](Papers/arxiv_2605_17664/ContinuousNavierStokes.lean) | Dual-norm maximum attainment (`IsGreatest`), infinite-dimensional Hilbert `AAg(m)` trajectory existence, continuous solenoidal `H¹₀(Ω; ℝ^d)` specializations, steady NS fixed-point uniqueness, and adaptive depth stepping. |
| [`DiscreteNavierStokes.lean`](Papers/arxiv_2605_17664/DiscreteNavierStokes.lean) | Discretely divergence-free subspace `divFreeVelocitySubmodule Xh Qh` (Section 2), discrete `AAg(m)` convergence bounds, and mixed velocity–pressure existence, uniqueness, and stability under `IsGradBabuskaBrezziWith`. |
| [`UnitBallWitnesses.lean`](Papers/arxiv_2605_17664/UnitBallWitnesses.lean) | Joint non-vacuity witnesses on the 2D and 3D unit balls `B(0, 1) ⊂ ℝ², ℝ³` for both continuous solenoidal `solenoidalH10Submodule` and inf–sup stable mixed-FEM spaces `(Xh, Qh)`. |

## Upstream Mathematical Infrastructure

The formalization builds directly on canonical Sobolev, saddle-point, Oseen–Picard, and fixed-point infrastructure from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Analysis.FixedPoint.*`, `PaperLib.Analysis.PDE.SteadyNavierStokes.*`). No new `PaperLib` modules or custom axioms were added.
