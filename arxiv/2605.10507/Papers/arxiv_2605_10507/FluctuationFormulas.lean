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

public import Papers.arxiv_2605_10507.FluctuationFormulas.GreenKuboAndGirsanov
public import Papers.arxiv_2605_10507.FluctuationFormulas.ControlAndGirsanov
public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinAndCLR
public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinWick
public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinVariance
public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinVarianceLimit
public import Papers.arxiv_2605_10507.FluctuationFormulas.CLR

/-!
# Equilibrium Fluctuation Formulas (§5)

This umbrella module re-exports the formalization of Section 5 (`\label{sec:GK_and_co}`,
lines 1250–1602 of `noneq_review.tex`) of `arXiv:2605.10507` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `FluctuationFormulas.GreenKuboAndGirsanov`: Empirical Green–Kubo estimator `gkEstimator`,
   exponential truncation bias `gk_truncation_bias_le`, Itô–Poisson decomposition
   `gk_poisson_ito_ae_eq`, and linear-in-$T$ variance scaling `gk_estimator_var_limit` (§5.1.1).
2. `FluctuationFormulas.ControlAndGirsanov`: Weak-order-$a$ discrete Green–Kubo expansion
   `discrete_greenKubo_expansion_order_a` (§5.1.2), bilinear control-variate factorization and
   exact-Poisson zero-variance optimality `gkCvEstimator_exact_zero_variance` (§5.2), and
   path-space Girsanov importance sampling `girsanovGkEstimator_unbiased` (§5.3).
3. `FluctuationFormulas.EinsteinAndCLR`: Generalized Einstein fluctuation formulas
   `einsteinFormula_limit`, empirical and control-variate Einstein estimators, and all seven
   Table 3 lag-window weights (§5.4).
4. `FluctuationFormulas.EinsteinWick`, `FluctuationFormulas.EinsteinVariance`, and
   `FluctuationFormulas.EinsteinVarianceLimit`: Double-simplex Wick asymptotics, unconditional
   Markov four-point cumulant bounds, and the empirical Einstein variance limit
   `einsteinEstimator_var_limit` (§5.4).
5. `FluctuationFormulas.CLR`: Centered likelihood ratio (martingale-product) estimator
   `clrEstimator`, linear-response consistency `clr_tendsto_alpha`, and uniform-in-time variance
   bound `clrEstimator_variance_le` via the $p = 4$ Burkholder–Davis–Gundy inequality (§5.4).
-/

public section

namespace Papers.arxiv_2605_10507

end Papers.arxiv_2605_10507
