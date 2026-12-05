module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Vasudevarao Allu and Shobhit Kumar,
"Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions",
arXiv:2604.16833 (arXiv:2604.16833v1), https://arxiv.org/abs/2604.16833v1.
Original paper copyright (c) 2026 Vasudevarao Allu and Shobhit Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2604_16833/README.md.
-/

public import Papers.arxiv_2604_16833.BernsteinBivariate
public import Papers.arxiv_2604_16833.BernsteinTrivariate
public import Papers.arxiv_2604_16833.QuadraticMaMinda
public import Papers.arxiv_2604_16833.SchwarzSubordination
public import Papers.arxiv_2604_16833.SecondHankel
public import Papers.arxiv_2604_16833.ThirdHankel

/-!
# Sharp Estimates of Hankel Determinants for Convex Univalent Classes (`arXiv:2604.16833`)

Root umbrella module for the whole-paper Lean 4 formalization of Vasudevarao Allu and Shobhit
Kumar, *Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions*
(`arXiv:2604.16833v1`).

## Submodules

- `Papers.arxiv_2604_16833.QuadraticMaMinda`: quadratic Ma–Minda kernel
  $\varphi_t(z) = 1 + z + t z^2$ (and rational $\varphi_{m,n}(z) = 1 + z + \frac{m}{n} z^2$) on
  `Metric.ball (0 : ℂ) 1`, including necessary and sufficient conditions for univalence
  ($|t| \le 1 / 2$), starlikeness with respect to $1$ ($|t| \le 1 / 2$), positive real part
  ($t \le (2 + \sqrt{2}) / 4$), and Ma–Minda admissibility ($t \in [0, 1 / 2]$).
- `Papers.arxiv_2604_16833.SchwarzSubordination`: Taylor-coefficient expansions of $H_2(2)$ and
  $H_3(1)$, rotational invariance of `Complex.IsMaMindaConvex`, Choi–Kim–Sugawa quadratic disc
  maximization (both shared-carrier counterexamples to the two opposite-sign transcription typos in
  the printed restatement and the sharp repaired theorem), Prokhorov–Szynal fourth Schwarz
  coefficient parameterization, holomorphic integral realization `subordConvexFun`, and fifth-order
  ODE Taylor formulas.
- `Papers.arxiv_2604_16833.SecondHankel`: sharp piecewise bound `secondHankelBound t` on
  `‖taylorHankelDet f 2 2‖` over `Complex.IsMaMindaConvex (quadMaMinda t)` and explicit holomorphic
  extremal functions `extremalH2Low` and `extremalH2High` attaining equality on `Metric.ball 0 1`.
- `Papers.arxiv_2604_16833.BernsteinBivariate`: bivariate Bernstein enclosure principle,
  four-variable majorants $H$, $H_1$, $G_1$, $G_2$, endpoint $t$-convexity reduction, all eighteen
  bivariate subdivision bounds for $G_0$ and $G_{1/2}$, direct $Q_{11}$ quadratic bounds, and
  $G_1(p, x, t) \le 60$.
- `Papers.arxiv_2604_16833.BernsteinTrivariate`: trivariate Bernstein enclosure principle,
  whole-cube bound $G_2 \le 1217 / 20$, four-subregion bound $G_2 \le 39295 / 768 < 60$, and master
  inequality $H(p_1, x, y, t) \le 60$ on $[0, 1]^3 \times [0, 1 / 2]$.
- `Papers.arxiv_2604_16833.ThirdHankel`: sharp upper bound `‖taylorHankelDet f 3 1‖ ≤ 1 / 144`
  over `Complex.IsMaMindaConvex (quadMaMinda t)` and explicit cubic-subordination holomorphic
  extremal `extremalH3` attaining equality on `Metric.ball 0 1`.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

end Papers.arxiv_2604_16833
