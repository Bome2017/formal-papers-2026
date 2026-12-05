# Sequential Conditional Independence Testing with Machine Learning Models (`arXiv:2610.11388v1`)

Lean 4 formalization of Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, *Sequential Conditional Independence Testing with Machine Learning Models* (`arXiv:2610.11388v1`). All definitions, intermediate lemmas, propositions, theorems, algorithms, and repaired source discrepancies are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sequential Conditional Independence Testing with Machine Learning Models*
- **Author(s)**: Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, Peter Grünwald
- **Copyright**: Copyright © 2026 Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, Peter Grünwald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11388 (`arXiv:2610.11388v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Axioms**: Every declaration in `Papers.arxiv_2610_11388` uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no `sorry`.
- **Repaired source discrepancies**: Two localized errors in `arXiv:2610.11388v1`—a sign error in the printed $\lambda_\star$ formula for $0\text{--}1$ loss (Appendix E.2) and the substitution of marginal variances for expected conditional / difference variances in the small-signal theorem (Theorem `\ref{thm:small_signal}` and Appendix E.3 line 2160)—are formally refuted by explicit counterexamples and proved in their sharp repaired forms. See [Formalization Notes](#formalization-notes) for details.
- **Experimental sections**: Section 5 and Appendix F report empirical simulations and HIV dataset experiments, which contain no additional mathematical theorems beyond the non-dominance and linear-Gaussian/derandomization analyses already formalized.

## Module Structure

| Module | Contents & Source Correspondence |
|---|---|
| [`Papers/arxiv_2610_11388.lean`](Papers/arxiv_2610_11388/) | Top-level export umbrella for all 13 modules |
| [`NullHierarchy.lean`](Papers/arxiv_2610_11388/NullHierarchy.lean) | Model-X CI null $\mathcal{P}_K^{\mathrm{X\text{-}CI}}$, dummy-extended characterization (`Proposition \ref{prop:mx_as_cond_exch}`), and the six-level null distillation hierarchy (`Table \ref{tab:null-distillation}`) |
| [`Defs.lean`](Papers/arxiv_2610_11388/Defs.lean) | E-variables, e-power, growth-rate optimality (GRO), regret decomposition (`Figure \ref{fig:diagram}`), exponential and coin-betting e-variables, and predictiveness signal $\Delta$ |
| [`ApproxEProcess.lean`](Papers/arxiv_2610_11388/ApproxEProcess.lean) | Approximate e-variables and e-processes (`Definition \ref{def:approx_e_process}`), time-uniform type-I error inflation (`Proposition \ref{prop:approx_e_type_I}`), and Wasserstein / TV / $\chi^2$ discrepancy bounds |
| [`DoubleRobustness.lean`](Papers/arxiv_2610_11388/DoubleRobustness.lean) | Excess-risk double robustness under Lipschitz, uniform, and $L^2$ convergence (`Proposition \ref{prop:double_robust}`) and sequential antisymmetric/coin-betting type-I error inflation (`Theorem \ref{thm:antisymmetric_type_I}`) |
| [`ZeroOneLoss.lean`](Papers/arxiv_2610_11388/ZeroOneLoss.lean) | Optimal exponential and coin-betting e-variables under $0\text{--}1$ loss (Appendix E.2, Theorem ($\ell_{0-1}$ loss)), repaired $\lambda_\star$, and counterexample to the printed sign error |
| [`SequentialAlgorithms.lean`](Papers/arxiv_2610_11388/SequentialAlgorithms.lean) | $\sigma(Y,Z)$-measurability (`Lemma \ref{lemm:y_z_measu}`), sequential exponential and coin-betting e-processes (`Algorithm \ref{alg:ml_e_value}`, Appendix A.2), and derandomized exponential e-variables |
| [`GROHierarchy.lean`](Papers/arxiv_2610_11388/GROHierarchy.lean) | Dominance of $1 + \text{antisymmetric}$ e-variables for $2$-exchangeability (Section 3.2), $2$-exchangeability GRO (`Theorem \ref{th:2_exch}`), sequential $2$-exchangeability GRO e-process (`Algorithm \ref{alg:kde_e_value}`), and GRO optimality for all six nulls in `Table \ref{tab:null-distillation}` (`Proposition \ref{prop:gro_property_proof}`) |
| [`HierarchyComparison.lean`](Papers/arxiv_2610_11388/HierarchyComparison.lean) | Data-processing coarsening inequalities, monotonic e-power improvement under Rao–Blackwell derandomization (`Proposition \ref{prop:rb_monotonically_increases_power}`), counterexample to GRO preservation under derandomization, and linear-Gaussian equivalence analysis |
| [`SmallSignal.lean`](Papers/arxiv_2610_11388/SmallSignal.lean) | Sub-Gaussian exponential e-power lower bound, CGF and coin-betting Taylor expansions, law of total variance, and repaired small-signal optimality (`Theorem \ref{thm:small_signal}`) |
| [`SmallSignalCounterexamples.lean`](Papers/arxiv_2610_11388/SmallSignalCounterexamples.lean) | Explicit counterexample refuting the literal marginal-variance formulas in `Theorem \ref{thm:small_signal}` and Appendix E.3, plus bounded-loss witnesses for mutual non-dominance of exponential and coin-betting e-variables |
| [`AsymptoticGRO.lean`](Papers/arxiv_2610_11388/AsymptoticGRO.lean) | Factorial collapse and almost-sure convergence of $E_B^{\mathrm{cond\ exch}}$ to $E^{\mathrm{PFX\text{-}CI}}$ (Appendix B.4) |
| [`CondExchEPowerSeq.lean`](Papers/arxiv_2610_11388/CondExchEPowerSeq.lean) | Monotonicity, $\mathrm{PFX\text{-}CI}$ upper bound, negative-part uniform integrability, and e-power convergence to expected conditional KL divergence (`Proposition \ref{prop:cond_exch_e_power_seq}`) |
| [`ExchangeabilityLimit.lean`](Papers/arxiv_2610_11388/ExchangeabilityLimit.lean) | Bayesian posterior rewriting, uniform SLLN on compact parameter spaces, and almost-sure convergence of $E_B^{\mathrm{exch}}$ to the fiber-conditional likelihood ratio (`Proposition \ref{prop:gro_for_exch_limit}`) |

## Main Results Index

| Paper Item (`ml_e_values_AISTATS.tex`) | Lean Declaration (`Papers.arxiv_2610_11388.*`) |
|---|---|
| `Theorem \ref{thm:small_signal}` (L422–460; repaired & counterexample) | `thm_small_signal_repaired_exp`, `thm_small_signal_repaired_cb`, `thm_small_signal_of_ae_const_condMean`, `thm_small_signal_marginal_variance_counterexample`, `cbRBEVal_beats_expEVal_concrete`, `expEVal_beats_cbRBEVal_concrete` |
| Section 3.2 `Theorem` (L501–503, $1+$ antisymmetric dominance) | `exists_antisymEVal_ge_of_isEVariableFor_exchNull` |
| `Theorem \ref{th:2_exch}` (L507–516, $2$-exchangeability GRO) | `isEVariableFor_exchGROEVal`, `isGROFor_exchGROEVal` |
| `Proposition \ref{prop:double_robust}` (L651–671, double robustness) | `prop_double_robust_lipschitz`, `prop_double_robust_uniform`, `prop_double_robust_l2`, `prop_double_robust_l2_condExp` |
| `Theorem \ref{thm:antisymmetric_type_I}` (L710–742, antisymmetric type-I error) | `thm_antisymmetric_type_I_lipschitz`, `thm_antisymmetric_type_I_uniform`, `thm_antisymmetric_type_I_l2`, `thm_antisymmetric_type_I_l2_linear`, and adaptive `_cbRBEVal`/`_cbEVal` variants |
| `Algorithm \ref{alg:ml_e_value}` & Appendix A.2 (L958–1104) | `isTestMartingale_seqExpProcess`, `isEProcess_seqExpProcess`, `isEProcess_seqCBProcess`, `isEProcess_seqCBRBProcess`, `isEProcess_seqCBCapLossProcess`, `isEProcess_seqCBClipProcess` |
| `Algorithm \ref{alg:kde_e_value}` (L1109–1144, $2$-exch GRO process) | `isTestSupermartingale_seqExchGROProcess`, `isEProcess_seqExchGROProcess` |
| `Proposition \ref{prop:mx_as_cond_exch}` (L1284–1292) | `extendModelXDummy_mem_modelXDummyNull`, `map_snd_mem_modelXNull`, `mem_modelXNull_iff_exists_mem_modelXDummyNull` |
| `Definition \ref{def:approx_e_process}` & `Proposition \ref{prop:approx_e_type_I}` (L1440–1509) | `IsApproxEVariable`, `IsApproxEProcess`, `IsApproxEProcess.measureReal_exists_Icc_one_div_le_prod`, `IsApproxEProcess.measureReal_exists_Icc_one_div_le_exp`, `IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le`, `IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear` |
| `Lemma \ref{lemm:y_z_measu}` (L1568–1575, $\sigma(Y,Z)$-measurability) | `condExp_seqExpStep_eq_one`, `isTestMartingale_seqExpProcess` |
| `Theorem` ($\ell_{0-1}$ loss, L1619–1649; repaired & counterexample) | `isMaxOn_zeroOneLoss_expEPower`, `isMaxOn_zeroOneLoss_cbRBEPower`, `zeroOneLoss_opt_expEVal_eq_cbRBEVal`, `zeroOneLoss_unrepaired_formula_counterexample` |
| `Proposition \ref{prop:gro_property_proof}` & `Table \ref{tab:null-distillation}` (L1167–1274, L2233–2236) | `isGROFor_modelXGROEVal`, `isGROFor_pfxCIGROEVal`, `isGROFor_condExchGROEVal`, `isGROFor_bExchGROEVal`, `isGROFor_exchGROEVal`, `isGROFor_symGROEVal` |
| `Proposition \ref{prop:rb_monotonically_increases_power}` (L2255–2264) | `ePower_derandAvg_mono`, `ePower_derandAvg_mono_of_compProd`, `ePower_derandAvg_mono_of_iCondIndepFun`, `realEPower_derandAvg_mono` |
| Limiting GRO for conditional exchangeability (L2278–2294) | `condExchGROEVal_prod_eq_ratio`, `ae_tendsto_condExchGROEVal_pfxCIGRO` |
| `Proposition \ref{prop:cond_exch_e_power_seq}` (L2297–2308) | `ePower_condExchGRO_mono`, `ePower_condExchGRO_le_pfxCI`, `uniformIntegrable_condExch_neg_part`, `tendsto_realEPower_condExchGRO_pfxCI` |
| `Proposition \ref{prop:gro_for_exch_limit}` (L2387–2422) | `bExchGROEVal_eq_ratio_AB_DB`, `tendsto_exchLimit_AB`, `ae_uniform_tendsto_wBar`, `tendsto_exchLimit_DB`, `ae_tendsto_bExchGROEVal_fiber` |

## Formalization Notes

The following two localized discrepancies were identified in the compiled LaTeX source `ml_e_values_AISTATS.tex` (`arXiv:2610.11388v1`). Both are repairable without affecting any downstream theorem; for each item we formalize an explicit counterexample to the literal printed statement and prove the sharp repaired version under standard Lean axioms.

### 1. Sign error in optimal coin-betting parameter for $0\text{--}1$ loss

- **Source location**: Theorem ($\ell_{0-1}$ loss), `ml_e_values_AISTATS.tex:1619–1649` (specifically line 1624), `arXiv:2610.11388v1`.
- **Printed statement**: The theorem statement prints
  $$\lambda_\star = \frac{p_1 - p_0}{p_0(1 - p_0)},$$
  where $p_0 = \mathbb{P}(m(\widetilde{X}, Z) \neq Y \mid Y, Z)$ and $p_1 = \mathbb{P}(m(X, Z) \neq Y \mid Y, Z)$, while the proof itself derives and substitutes
  $$\lambda_\star = \frac{p_1 - p_0}{p_0(p_0 - 1)} = \frac{p_0 - p_1}{p_0(1 - p_0)}.$$
- **Discrepancy**: Because the coin-betting e-variable is $E_{\mathrm{cb}}^\lambda = 1 + \lambda(\mathbb{E}_{K(\cdot\mid Z)}[l(m(\widetilde{X}, Z), Y)] - l(m(X, Z), Y))$, the printed expression has the opposite sign: whenever $p_1 \neq p_0$, it strictly lowers the e-power relative to the true maximizer and fails to coincide with $E_{\mathrm{exp}}^{\eta_\star}$.
- **Formal counterexample**: `Papers.arxiv_2610_11388.zeroOneLoss_unrepaired_formula_counterexample` (`Papers/arxiv_2610_11388/ZeroOneLoss.lean`).
- **Repaired formalization**: `Papers.arxiv_2610_11388.zeroOneLoss_lamStar`, `Papers.arxiv_2610_11388.isMaxOn_zeroOneLoss_cbRBEPower`, and `Papers.arxiv_2610_11388.zeroOneLoss_opt_expEVal_eq_cbRBEVal` (`Papers/arxiv_2610_11388/ZeroOneLoss.lean`).

### 2. Marginal vs. conditional/difference variances in the small-signal regime

- **Source location**: Theorem (Small-signal regime), `ml_e_values_AISTATS.tex:422–460`, and Appendix E.3, `ml_e_values_AISTATS.tex:2160`, `arXiv:2610.11388v1`.
- **Printed statement**: Theorem `\ref{thm:small_signal}` defines
  $$\sigma_0^2 := \mathbb{V}(l(m(\widetilde{X}, Z), Y)), \qquad \sigma_1^2 := \mathbb{V}(l(m(X, Z), Y))$$
  as marginal variances, and Appendix E.3 (line 2160) asserts $\sigma_1'^2 := \mathbb{E}[D^2] = \sigma_1^2 + \Delta^2$ for $D := \mathbb{E}_{K(\cdot\mid Z)}[l(m(\widetilde{X}, Z), Y)] - l(m(X, Z), Y)$.
- **Discrepancy**: The Appendix E.3 Taylor calculations actually evaluate the expected conditional variance
  $$\widetilde{\sigma}_0^2 := \mathbb{E}_{Y,Z}\!\left[\mathrm{Var}_{K(\cdot\mid Z)}\!\bigl(l(m(\widetilde{X}, Z), Y)\bigr)\right]$$
  for the exponential e-variable (lines 1940–2018) and the difference variance $\widetilde{\sigma}_1^2 := \mathrm{Var}[D]$ (so $\mathbb{E}[D^2] = \mathrm{Var}[D] + \Delta^2$) for the coin-betting e-variable (lines 2130–2158). By the law of total variance,
  $$\mathbb{V}(l(m(\widetilde{X}, Z), Y)) = \widetilde{\sigma}_0^2 + \mathrm{Var}\!\left(\mathbb{E}_{K(\cdot\mid Z)}[l(m(\widetilde{X}, Z), Y)]\right),$$
  so whenever the conditional mean $\mathbb{E}_{K(\cdot\mid Z)}[l(m(\widetilde{X}, Z), Y)]$ is non-constant across $(Y, Z)$, both $\widetilde{\sigma}_0^2 < \sigma_0^2$ and $\mathrm{Var}[D] \neq \sigma_1^2$ can hold simultaneously, causing all four literal marginal-variance asymptotic formulas in Theorem `\ref{thm:small_signal}` and the identity at line 2160 to fail.
- **Formal counterexample**: `Papers.arxiv_2610_11388.thm_small_signal_marginal_variance_counterexample` (`Papers/arxiv_2610_11388/SmallSignalCounterexamples.lean`), constructed on a concrete full-support `Bool × Bool × Unit` model with bounded loss $0 \le l \le 1$ and $\Delta(\varepsilon) = \varepsilon / 2 \to 0^+$.
- **Repaired formalization**:
  - Expected conditional variance and law of total variance: `Papers.arxiv_2610_11388.condLossVar_add_variance_condMean`, `Papers.arxiv_2610_11388.condLossVar_le_marginal_var` (`Papers/arxiv_2610_11388/SmallSignal.lean`).
  - Sharp repaired small-signal optimality theorems: `Papers.arxiv_2610_11388.thm_small_signal_repaired_exp` and `Papers.arxiv_2610_11388.thm_small_signal_repaired_cb` (`Papers/arxiv_2610_11388/SmallSignal.lean`).
  - Exact constant-conditional-mean specialization recovering the literal marginal-variance formulas: `Papers.arxiv_2610_11388.thm_small_signal_of_ae_const_condMean` (`Papers/arxiv_2610_11388/SmallSignal.lean`).
