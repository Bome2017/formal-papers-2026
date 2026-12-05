module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Defs
public import Papers.arxiv_2602_07770.GradientConvergence
public import Papers.arxiv_2602_07770.SemiconcaveRep
public import Papers.arxiv_2602_07770.SmoothMin
public import Papers.arxiv_2602_07770.ProbabilisticActive
public import Papers.arxiv_2602_07770.ViscosityHJB
public import Papers.arxiv_2602_07770.ReachableGradientFix
public import Papers.arxiv_2602_07770.BVInterpolationGaussGreen
public import Papers.arxiv_2602_07770.BVInterpolation
public import Papers.arxiv_2602_07770.SemiconcaveBVBound
public import Papers.arxiv_2602_07770.Approximation
public import Papers.arxiv_2602_07770.FiniteApprox
public import Papers.arxiv_2602_07770.LocalActiveError
public import Papers.arxiv_2602_07770.ActiveConvergence
public import Papers.arxiv_2602_07770.ExponentialDistance
public import Papers.arxiv_2602_07770.ExponentialDistanceMetrics
public import Papers.arxiv_2602_07770.BernsteinApprox
public import Papers.arxiv_2602_07770.ChebyshevSetting
public import Papers.arxiv_2602_07770.ChebyshevConvergence

/-!
# Structure Preserving Approximation of Semiconcave Functions (`arXiv:2602.07770v2`)

Formalization under standard Lean axioms of Karl Kunisch and Donato Vásquez-Varas,
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`, `CC BY 4.0`),
covering all analytical results in Sections 2–5 and including compiling counterexamples and sharp
repairs for minor literal source discrepancies documented in `Papers/arxiv-2602.07770/README.md`.

All declarations reside in `namespace Papers.«arxiv-2602.07770»` and state results on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `Defs`: admissible convex domains (`IsPaperDomain`), semiconcavity conventions bridging
  `TauCeti.IsSemiConcaveOn` with the paper's unit-quadratic convention (`IsSemiConcaveUnitOn`,
  Definition 2.1), positive-part regularizations (`IsPositivePartReg`, `IsPositivePartApprox`,
  `IsPositivePartUpperBound`, `HasLeftZeroGradLimit`), recursive smooth minimum (`smoothMin`),
  active-index sets (`activeIndices`, `marginActiveSet`), and Log-Sum-Exp envelopes
  (`logSumExpMin`).
* `GradientConvergence`: closure extension of semiconcavity, upper-differential paraboloid
  characterizations, and uniform-semiconcavity gradient convergence in `L^p`, `W^{1,p}`, and
  `W^{1,∞}(K)` (Proposition 2.1 `eq:kk3`–`eq:kk333` repairs).
* `SemiconcaveRep`: Section 2 Theorem 2.1 (`semiConcave_representation_iff`) and Proposition 2.1
  (`discrete_semiconcave_representation`), together with the `C¹` failure witness on `v = 0`.
* `SmoothMin`: Section 2 Remark 2.2 (`rem:kk1`, `moreauPosPart`, `sqrtPosPart`, plus the
  `sqrtPosPart` non-negativity counterexample), Proposition 2.2 (`smoothMin` concavity, error
  bound, probability weights, Lipschitz gradient, and a.e. second-order formulas), and
  Proposition 2.3 (regularized smooth-minimum envelope properties).
* `ProbabilisticActive`: Section 3 recursive probability-weight product formulas, Lemma 3.1,
  Proposition 3.1, Corollary 3.1, Proposition 3.2, and Remark 3.3 (`sqrtPosPart` `n = 2` weight
  discrepancy and Log-Sum-Exp active-set gradient convergence).
* `ViscosityHJB`: viscosity solution equivalence with `TauCeti.PDE.TouchesFromAboveOn` /
  `TouchesFromBelowOn`, Clarke convex-hull identity (`upperDiff_eq_convexHull_reachableGradient`),
  and Section 3 Remark 3.1 / Corollary 3.1 / Remark 3.3 first-order HJB evaluation.
* `ReachableGradientFix`: Section 3 Remark 3.2 (`n = 3` reachable-gradient counterexample and 1D
  bump repair) and Remark 3.4 (general Lindelöf + `C²` bump repair on `closure Ω`).
* `BVInterpolationGaussGreen`: Section 4 `IsGradBVOn`, `bvVecNorm`, `GaussGreenBound`, and the
  Lipschitz-domain Gauss–Green test-function bound (`gaussGreen_testFunction_bound`) supporting
  Proposition 4.1 (`prop:interpolation`).
* `BVInterpolation`: Section 4 Proposition 4.1 (`prop:interpolation`, `(4.2)`): `L^p` gradient
  interpolation bounds (`exists_bv_interpolation_const`, `exists_bv_interpolation_ineq`,
  `exists_bv_interpolation_diff_ineq`), uniform `C(closure Ω)` to `L^p(Ω)` gradient convergence
  (`tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_bv`), and `not_bv_interpolation_of_seminorm_only`
  addressing the omitted `L^1` term in `main.tex:264–268`.
* `SemiconcaveBVBound`: Section 4 Lemma 4.1 (`lemma:BVnormSC`, `(4.7)`): global `C`-semiconcave
  extension (`exists_extension_isSemiConcaveOn_univ`) and uniform `BV(Ω; ℝ^d)` gradient norm
  bounds (`memBV_grad_and_bound_of_isSemiConcaveOn`, `memBV_grad_and_bound_of_isSemiConcaveUnitOn`,
  `memBV_grad_and_bound_shift_of_isSemiConcaveOn`).
* `Approximation`: Section 4 Hypothesis 4.1 (`IsUniversalSettingSeq`) and Theorem 4.1
  (`Theo:errorbounds`, `(4.16)`–`(4.18)`): literal `W^{1,p}` / RHS disproofs
  (`not_hasWeakFDerivOn_grad_min_abs`, `not_errorbounds_literal_lp_bound`), repaired quantitative
  `L^p(Ω)` bounds (`errorbounds_lp_le`, `errorbounds_exact_lp_le`, `errorbounds_lp_eventually_le`),
  and joint `C(closure Ω)` / a.e. gradient / `L^p` / `W^{1,p}` convergence.
* `FiniteApprox`: Section 4 Theorem 4.2 (`exists_paramApprox_close_preserving`) with inward
  dilation plus smooth bump mollification, and counterexamples to the finite-truncation
  Lipschitz subclaim and `C¹` gradient-norm typo.
* `LocalActiveError`: Section 4 Theorem 4.3 (`eLpNorm_top_gradient_paramApprox_sub_minEnvelope_le`)
  together with counterexamples and repairs for the envelope-vs-component assumption
  (`main.tex:1184`) and the `g'_ε(δ / 2)^{n - 1}` factor (`main.tex:1190, 1196`).
* `ActiveConvergence`: Section 4 Remarks 4.3 and 4.4 (`C(closure Ω)` and `L^∞(Ω_δ)` gradient
  convergence, Moreau `(n - 1) ε ≤ δ / 2` and fixed-`ε` value counterexamples and repairs, and
  active-branch continuity on `Ω_δ`).
* `ExponentialDistance`: Section 5.1–5.2 exponential-distance test problem (`expDistEnv`, Lemma 5.1
  `expDistEnv_isViscositySol`), Moreau regularized-minimum convergence and fixed-`ε` value bias,
  and Log-Sum-Exp diagonal failure at `(-1 / 2, -1 / 2)` (`-1 / 2 * Real.exp (-5 / 2)`).
* `ExponentialDistanceMetrics`: Section 5.3 discrete numerical grid error metrics (`expDistGrid`,
  `gridMetricC`, `gridMetricW1`, `gridMetricWInf`, `gridMetricH1`, `gridMetricHInf`, and
  `gridMetricCLiteral_offset_tendsto_zero`).
* `BernsteinApprox`, `ChebyshevSetting`, and `ChebyshevConvergence`: bivariate Bernstein `C²`
  approximation on `[0, 1]^2`, universality of the bivariate tensor-product Chebyshev setting
  `chebyshevTensorSetting` on `(-1, 1)^2`, and end-to-end Chebyshev convergence plus Log-Sum-Exp
  contrast (`exists_chebyshev_moreauRegMinApprox_convergence`).
-/

@[expose] public section

namespace Papers.arxiv_2602_07770

end Papers.arxiv_2602_07770
