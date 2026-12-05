module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.SamplingError.Continuous
public import Papers.arxiv_2605_10507.SamplingError.DiscreteAndVR
public import Papers.arxiv_2605_10507.SamplingError.DiscreteVariance
public import Papers.arxiv_2605_10507.SamplingError.VarianceReduction

/-!
# Equilibrium Sampling Error Estimates and Variance Reduction (§2.4–§2.5)

This module re-exports the formalization of Sections 2.4 and 2.5 (`noneq_review.tex`, lines 286
and 377–535) of `arXiv:2605.10507` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `Papers.«arxiv-2605.10507».SamplingError.Continuous`: Continuous-time trajectory averages,
  Itô–Poisson martingale decomposition, $O(1/T)$ finite-time bias, pathwise almost-sure
  ergodicity, asymptotic variance equivalences (overdamped and underdamped Dirichlet forms,
  resolvent, and Green–Kubo autocorrelation integral), asymptotic variance limit, and the
  continuous-time martingale central limit theorem (§2.4.1).
* `Papers.«arxiv-2605.10507».SamplingError.DiscreteAndVR`: Discrete-time trajectory averages,
  Doeblin almost-sure ergodicity, algebraic Talay–Tubaro weak error expansion, discrete Poisson
  martingale decomposition, $O(\Delta t^\alpha + 1/(N_{\mathrm{iter}}\Delta t))$ bias bound,
  discrete Green–Kubo series, Doeblin central limit theorem, and asymptotic variance limit (§2.4.2).
* `Papers.«arxiv-2605.10507».SamplingError.DiscreteVariance`: $O(\Delta t)$ comparison
  `discreteAsymptoticVar_isBigO_sub` between discrete and continuous asymptotic variances (§2.4.2).
* `Papers.«arxiv-2605.10507».SamplingError.VarianceReduction`: Equilibrium variance reduction
  via stratification, generator control variates, diffusion preconditioning, importance sampling
  with Kish's effective sample size, and group/momentum-reversal symmetrization (§2.5).

## Source correspondence

* `noneq_review.tex` §2.4.1 (`\label{eq:sampling_error_continuous}`, L286 & L382–416):
  `SamplingError.Continuous`.
* `noneq_review.tex` §2.4.2 (L417–510): `SamplingError.DiscreteAndVR`,
  `SamplingError.DiscreteVariance`.
* `noneq_review.tex` §2.5 (`\label{sec:equilibrium_variance_reduction}`, L513–534):
  `SamplingError.VarianceReduction`.
-/

public section

namespace Papers.arxiv_2605_10507

end Papers.arxiv_2605_10507
