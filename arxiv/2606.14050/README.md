# Formalization of `arxiv-2606.14050`

Lean 4 formalization of Vincent Yinjun-Wang and Madeleine Udell, *Battery Bidding under Price Uncertainty in Wholesale Electricity Markets* (`arXiv:2606.14050`).

## Formalization Notes

This file records mathematical discrepancies found in the compiled LaTeX source of Vincent Yinjun-Wang and Madeleine Udell, *Battery Bidding under Price Uncertainty in Wholesale Electricity Markets* (`arXiv:2606.14050`), together with formal counterexamples and repairs verified in Lean 4 under standard Lean axioms.

### 1. Sign of the SoC Opportunity-Cost Multiplier in Theorem 3.1 and Appendix B

- **Location**:
  - `Introduction.tex:466-483` (`\label{thm:kkt_bangbang}`, Theorem 3.1)
  - `Appendix.tex:137-143`, `207-242` (Lagrangian and SoC stationarity in the proof of Theorem 3.1)
- **Statement in source (`arXiv:2606.14050`)**:
  In the Appendix B Lagrangian (`Appendix.tex:137-143`), the state-of-charge balance constraint enters with a positive sign:
  $$+\sum_{t\in[T]} \lambda_t^{\mathrm{opp}} \left( s_t - s_{t-1} - \sum_{\omega\in\Omega}\pi_\omega\left(\eta\,\mathbf{b}^{\mathrm{buy}}_{t,\omega}{}^\top \mathbf{x}^{\mathrm{buy}}_t - \frac{1}{\eta}\,\mathbf{b}^{\mathrm{sell}}_{t,\omega}{}^\top \mathbf{x}^{\mathrm{sell}}_t\right) \right).$$
  Differentiating with respect to $s_t$ (`Appendix.tex:207-242`) yields the backward sum reported in Theorem 3.1 (`Introduction.tex:466-471`):
  $$\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^{T}\bigl(\overline{\mu}_\tau^\star - \underline{\mu}_\tau^\star\bigr).$$
  However, differentiating the same written SoC term with respect to $x^{\mathrm{sell}}_{t,n}$ and $x^{\mathrm{buy}}_{t,n}$ yields $+\frac{1}{\eta}\lambda_t^{\mathrm{opp}\star}$ and $-\eta\lambda_t^{\mathrm{opp}\star}$, which is the opposite sign from the stationarity equations used in `Appendix.tex:245-340` and the bang-bang discharging/charging thresholds stated in `Introduction.tex:472-495`:
  $$\frac{1}{\eta}\lambda_t^{\mathrm{opp}\star} < \max_{n}\mathrm{CEMV\text{-}sell}_{t,n} \implies \sum_n x^{\mathrm{sell}\star}_{t,n} = \overline{x}, \qquad \eta\lambda_t^{\mathrm{opp}\star} > \min_{n}\mathrm{CEMC\text{-}buy}_{t,n} \implies \sum_n x^{\mathrm{buy}\star}_{t,n} = \overline{x}.$$
- **Formal counterexample**:
  `Papers.arxiv_2606_14050.counterexample_literal_thm_kkt_bangbang_sign` (`Papers/arxiv_2606_14050/Witnesses.lean`) constructs a one-hour, two-scenario instance satisfying all standing assumptions of `arXiv:2606.14050` ($\eta = 1/2 \in (0,1]$, $\alpha = 19/20 \in (0,1)$, $\theta = 1$, $\pi = (1/2, 1/2)$, $\lambda^{\mathrm{DA}}_0 = (80, 100)$, $\hat{p}^{\mathrm{buy}} = 80 < 100 = \hat{p}^{\mathrm{sell}}$ both in $\Lambda_0$, $\underline{s} = 0 < s_0 = 4 < \overline{s} = 32$, $\overline{x} = 8$). The unique primal optimal schedule discharges $x^{\mathrm{sell}\star} = 4 < 8 = \overline{x}$ with binding lower SoC bound $s_1^\star = 0$. For every choice of dual variables $(\underline{\mu}_0^\star, \overline{\mu}_0^\star, \gamma^\star)$ satisfying dual nonnegativity, upper-SoC complementary slackness $\overline{\mu}_0^\star(\overline{s} - s_1^\star) = 0$, and the CVaR multiplier bounds, $\overline{\mu}_0^\star = 0$ forces the literal formula $\lambda_0^{\mathrm{opp,lit}} = \overline{\mu}_0^\star - \underline{\mu}_0^\star = -\underline{\mu}_0^\star \le 0$, giving $\frac{1}{\eta}\lambda_0^{\mathrm{opp,lit}} \le 0 < 100 = \mathrm{CEMV\text{-}sell}$ while $\sum_n x^{\mathrm{sell}\star}_{0,n} = 4 \ne 8 = \overline{x}$.
- **Formalization**:
  Negating the SoC balance term in the Lagrangian (`-\sum_t \lambda_t^{\mathrm{opp}}(s_t - s_{t-1} - \Delta s_t)`) aligns the sign of $\lambda_t^{\mathrm{opp}\star}$ with the sell/buy stationarity equations (`Appendix.tex:245-340`), the bang-bang thresholds (`Introduction.tex:472-495`), and the positive opportunity-cost interpretation when energy is scarce (`Table 2`, `Introduction.tex:689`). Under this sign-consistent convention, the backward opportunity-cost sum becomes
  $$\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^{T}\bigl(\underline{\mu}_\tau^\star - \overline{\mu}_\tau^\star\bigr),$$
  and KKT sufficiency (`Papers.arxiv_2606_14050.isExactLPOptimal_of_isExactLPKKT`), KKT necessity (`Papers.arxiv_2606_14050.exists_isExactLPKKT_of_isExactLPOptimal`), and all conclusions of Theorem 3.1 (`Papers.arxiv_2606_14050.exists_bangbang_multipliers_of_isExactLPOptimal`) hold unconditionally. On the counterexample instance above, the repaired KKT system holds sharply with $\underline{\mu}_0^\star = 50$, $\overline{\mu}_0^\star = 0$, and $\lambda_0^{\mathrm{opp}\star} = 50$ (so $\frac{1}{\eta}\lambda_0^{\mathrm{opp}\star} = 100 = \mathrm{CEMV\text{-}sell}$).

## Source & Attribution

- **Title**: *Battery Bidding under Price Uncertainty in Wholesale Electricity Markets*
- **Author(s)**: Vincent Yinjun-Wang, Madeleine Udell
- **Copyright**: Copyright © 2026 Vincent Yinjun-Wang, Madeleine Udell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14050 (`arXiv:2606.14050`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical model, definition, lemma, theorem, and appendix derivation in the compiled LaTeX source (`{Main,Introduction,Appendix}.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source sign repair (`## Formalization Notes`)**: In Theorem 3.1 (`\label{thm:kkt_bangbang}`, `Introduction.tex:466-483`) and Appendix B (`Appendix.tex:137-143`, `207-242`), the printed backward sum `\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^T (\overline{\mu}_\tau^\star - \underline{\mu}_\tau^\star)` carries the opposite sign from the sell/buy stationarity equations and bang-bang threshold inequalities. `Papers.arxiv_2606_14050.counterexample_literal_thm_kkt_bangbang_sign` provides a formal counterexample to the literal sign combination on a genuine battery instance satisfying all standing assumptions, and `Papers.arxiv_2606_14050.exists_bangbang_multipliers_of_isExactLPOptimal` establishes the complete amended Theorem 3.1 with `\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^T (\underline{\mu}_\tau^\star - \overline{\mu}_\tau^\star)`. See `## Formalization Notes` for details.
- **Empirical sections**: Section 4 (`Introduction.tex:579-725`, CAISO DAM price scenario generation, Tables 1–2, Figures 1–4), Appendix C (`Appendix.tex:343-373`, Figures 5–9), and Section 5 (`Introduction.tex:727-731`, Conclusion) present numerical simulations and discussion without additional theorems; the four-hour battery parameter regime from Section 4 is instantiated in `Papers.arxiv_2606_14050.exists_fourHourBattery_active_kkt_witness`.

## Module Map

- `Papers/arxiv_2606_14050.lean`: umbrella module re-exporting all submodules under `namespace Papers.arxiv_2606_14050`.
- `Papers/arxiv_2606_14050/Model.lean`: Section 2.1 conceptual MILP formulation `\eqref{eq:milp}` (`Introduction.tex:40-184`), clearing indicators `sellClear`/`buyClear`, sampled price support `sampledPrices`, scenario revenue, Rockafellar–Uryasev CVaR loss functional, mean–CVaR objective, feasibility/optimality predicates, and strict-deadband mutual exclusion.
- `Papers/arxiv_2606_14050/ExactLP.lean`: Section 2.2 Lemma 2.1 (`\label{prop:grid}`, `Introduction.tex:208-227`) grid restriction (`exists_grid_restricted_optimal_of_isConceptualMILPOptimal`), precomputed binary clearing matrices, exact LP reformulation `\eqref{eq:lp}` (`Introduction.tex:291-338`), and exactness equivalence (`exactLP_exact_reformulation`).
- `Papers/arxiv_2606_14050/PracticalLP.lean`: Section 2.3 practical one-sided LP reformulation `\eqref{eq:lp2}` (`Introduction.tex:344-455`), hourly charge/discharge/idle mode constraints, signed precomputed clearing/SoC vectors, and exact lifting into `\eqref{eq:lp}` and `\eqref{eq:milp}`.
- `Papers/arxiv_2606_14050/KKTSystem.lean`: sign-consistent KKT optimality system `IsExactLPKKT` and Lagrangian sufficiency (`isExactLPOptimal_of_isExactLPKKT`) for `\eqref{eq:lp}`.
- `Papers/arxiv_2606_14050/KKTDuality.lean`: standard-form LP encoding and KKT necessity (`exists_isExactLPKKT_of_isExactLPOptimal`) via linear programming strong duality (`PaperLib.Optimization.LinearProgramming.UnrestrictedDual`).
- `Papers/arxiv_2606_14050/BangBang.lean`: Section 3 economic threshold functionals (`CEMV-sell`, `EMOC-discharge`, `CEMC-buy`, `EMOV-charge`), risk-neutral reduction, clearing-probability positivity on `Λ_t`, and the amended Theorem 3.1 (`kkt_lambdaOpp_eq_sum_tail`, `kkt_bangbang_sell`, `kkt_bangbang_sell_of_lt_sup`, `kkt_bangbang_buy`, `kkt_bangbang_buy_of_inf_lt`, `kkt_gamma_bounds`, `kkt_sum_gamma_eq`, `kkt_gamma_tail_eq`, `exists_bangbang_multipliers_of_isExactLPOptimal`).
- `Papers/arxiv_2606_14050/Witnesses.lean`: concrete counterexample to the literal opportunity-cost sign in Theorem 3.1 (`counterexample_literal_thm_kkt_bangbang_sign`) and four-hour battery active KKT non-vacuity witness (`exists_fourHourBattery_active_kkt_witness`).
- `Papers/arxiv_2606_14050/ExistingModels.lean`: Appendix A (`\label{app_existing_work}`, `Appendix.tex:1-115`) deterministic quantity-only MILP (`\eqref{eq:existing_milp}`), stochastic DP Bellman recursion (`\eqref{eq:existing_dp}`), and first-order discharge/charge price threshold conditions (`bellman_discharge_threshold`, `bellman_charge_threshold`).
