# Lean 4 Formalization of `arXiv:2604.17207`

## Source & Attribution

- **Title**: *Demystifying the Unreasonable Effectiveness of Greedy Alignment Methods*
- **Author(s)**: Enoch Hyunwook Kang
- **Copyright**: Copyright © 2026 Enoch Hyunwook Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17207 (`arXiv:2604.17207`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all theoretical results of Enoch Hyunwook Kang, *Demystifying the Unreasonable Effectiveness of Greedy Alignment Methods* (`arXiv:2604.17207`; source title in `main.tex`: *Demystifying the Unreasonable Effectiveness of Online Alignment Methods*), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

The paper shows that under the decision-centric **temperature-zero regret criterion**—which evaluates only the top-ranked action induced by the learned reward model rather than the softened finite-temperature deployment policy—standard greedy online RLHF and exact pairwise online DPO achieve **constant (`O(1)`) cumulative regret** uniformly over all truths `p ∈ P` and horizons `T ≥ 1`.

## Reusable `PaperLib` Foundations

Three textbook-general modules were added to `PaperLib` and recalled by the paper modules:

- `PaperLib.MeasureTheory.Measure.SupportContinuity` — supportwise upgrade of almost-everywhere equality for continuous functions on the topological support `μ.support` in hereditarily Lindelöf spaces (generalizing Lemma `lem:support_upgrade`).
- `PaperLib.InformationTheory.Divergence.MultinomialLogit` — finite-slate multinomial logit (softmax) choice probabilities, negative log-likelihood boundedness and `2`-Lipschitzness, exact Kullback–Leibler excess-risk identity (`InformationTheory.klDiv`), and pairwise (`K = 2`) logistic Bradley–Terry / DPO equivalence.
- `PaperLib.Probability.Martingale.AzumaHoeffding` — sub-Gaussian MGF bound and one-sided, two-sided, and empirical-average Azuma–Hoeffding tail inequalities for bounded martingale-difference sequences on arbitrary measurable spaces with filtrations (requiring no `StandardBorelSpace` assumption).

## Module Structure

- `Papers.arxiv_2604_17207.Defs` (`Papers/arxiv_2604_17207/Defs.lean`): context/action setup, `BoundedReward` with `PseudoMetricSpace` induced by `lp (fun _ : supportGraph π₀ ↦ ℝ) ∞`, `essOsc`, `IsOscBounded`, `argMaxSet`, `IsSupportArgMaxSelector`, `centerReward`, `klTiltPolicy` (via Mathlib's `Measure.tilted`), `slateMeasure`, `slateKernel`, `populationLoss`, `oneStepRegret`, `cumulativeRegret`, Conditions `(C1)`–`(C2)`, and DPO objects.
- `Papers.arxiv_2604_17207.ExamplesAndFoundations` (`Papers/arxiv_2604_17207/ExamplesAndFoundations.lean`): Propositions `prop:linear_class_compact_continuous` and `prop:neural_class_compact_continuous`, and Lemmas `lem:pi0_centering_wlog_psi`, `lem:mnl_loss_basic`, `lem:excess_is_kl_support`, `lem:slate_domination_betaK`, `lem:greedy_kl_tilt_lr`, and `lem:support_upgrade`.
- `Papers.arxiv_2604_17207.RegretAndGap` (`Papers/arxiv_2604_17207/RegretAndGap.lean`): Lemmas `lem:np_regret_vs_disagreement`, `lem:np_local_stability_selector`, `prop:np_automatic_positive_regret_isolation`, `lem:np_continuity_maps`, `lem:np_zero_loss_implies_zero_regret`, and `lem:np_automatic_fixed_scale_gap`.
- `Papers.arxiv_2604_17207.OnlineConcentration` (`Papers/arxiv_2604_17207/OnlineConcentration.lean`): `OnlinePreferenceProcess`, geometric-tail bound `tsum_min_one_exp_le`, and Lemmas `lem:bt_tail_support` and `lem:eps_substantial_rounds_from_loss_gap`.
- `Papers.arxiv_2604_17207.MainTheorems` (`Papers/arxiv_2604_17207/MainTheorems.lean`): `IsGreedyOnlineRLHF`, Lemma `thm:np_online_fixed_scale_control`, Theorem `thm:np_bounded_regret` (online RLHF), DPO well-posedness and empirical-risk equivalence, and Theorem `thm:np_bounded_regret_dpo` (online DPO).
- `Papers.arxiv_2604_17207.RLHFProcess` (`Papers/arxiv_2604_17207/RLHFProcess.lean`): canonical Ionescu–Tulcea construction (`ProbabilityTheory.Kernel.trajMeasure`) realizing `IsGreedyOnlineRLHF` for any jointly measurable exact ERM selection rule.
- `Papers.arxiv_2604_17207.NonVacuity` (`Papers/arxiv_2604_17207/NonVacuity.lean`): unconditional non-degenerate joint-hypothesis witness on `X = Fin 2`, `A = WitnessAction` (`{0, 1, 2} ⊂ ℝ`, 3 actions), `K = 2`, and two distinct truths with opposite optimal actions (`G_0(R_1) = 3`), realizing `IsGreedyOnlineRLHF` via `buildOnlineRLHFProcess`.

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration |
| :--- | :--- |
| Definition (`main.tex:1253-1269`) | `Papers.arxiv_2604_17207.essOsc`, `IsOscBounded` |
| Proposition `prop:linear_class_compact_continuous` (`main.tex:1067-1101`) | `Papers.arxiv_2604_17207.linear_class_compact_continuous` |
| Proposition `prop:neural_class_compact_continuous` (`main.tex:1153-1194`) | `Papers.arxiv_2604_17207.neural_class_compact_continuous` |
| Lemma `lem:pi0_centering_wlog_psi` (`main.tex:1271-1292`) | `Papers.arxiv_2604_17207.pi0_centering_wlog_psi` |
| Lemma `lem:mnl_loss_basic` (`main.tex:1328-1339`) | `Papers.arxiv_2604_17207.mnl_loss_basic` |
| Lemma `lem:excess_is_kl_support` (`main.tex:1389-1410`) | `Papers.arxiv_2604_17207.excess_is_kl_support` |
| Lemma `lem:slate_domination_betaK` (`main.tex:1424-1438`) | `Papers.arxiv_2604_17207.slate_domination_betaK` |
| Lemma `lem:greedy_kl_tilt_lr` (`main.tex:1461-1487`) | `Papers.arxiv_2604_17207.greedy_kl_tilt_lr` |
| Lemma `lem:bt_tail_support` (`main.tex:1524-1546`) | `Papers.arxiv_2604_17207.bt_tail_support` |
| Lemma `lem:eps_substantial_rounds_from_loss_gap` (`main.tex:1627-1687`) | `Papers.arxiv_2604_17207.eps_substantial_rounds_from_loss_gap` |
| Lemma `lem:np_regret_vs_disagreement` (`main.tex:1826-1838`) | `Papers.arxiv_2604_17207.regret_vs_disagreement` |
| Lemma `lem:np_local_stability_selector` (`main.tex:1908-1920`) | `Papers.arxiv_2604_17207.local_stability_selector` |
| Lemma `prop:np_automatic_positive_regret_isolation` (`main.tex:709-719`) | `Papers.arxiv_2604_17207.automatic_positive_regret_isolation` |
| Lemma `lem:np_continuity_maps` (`main.tex:2129-2138`) | `Papers.arxiv_2604_17207.continuity_regret_and_risk_maps` |
| Lemma `lem:support_upgrade` (`main.tex:2202-2208`) | `Papers.arxiv_2604_17207.support_upgrade`, `support_upgrade_zero` |
| Lemma `lem:np_zero_loss_implies_zero_regret` (`main.tex:721-737`) | `Papers.arxiv_2604_17207.zero_loss_implies_zero_regret` |
| Lemma `lem:np_automatic_fixed_scale_gap` (`main.tex:739-752`) | `Papers.arxiv_2604_17207.automatic_fixed_scale_gap` |
| Lemma `thm:np_online_fixed_scale_control` (`main.tex:2477-2517`) | `Papers.arxiv_2604_17207.online_fixed_scale_control` |
| Theorem `thm:np_bounded_regret` (`main.tex:754-790`) | `Papers.arxiv_2604_17207.bounded_regret_online_rlhf_explicit`, `bounded_regret_online_rlhf` |
| Theorem `thm:np_bounded_regret_dpo` (`main.tex:834-862`) | `Papers.arxiv_2604_17207.bounded_regret_online_dpo_explicit`, `bounded_regret_online_dpo` |

## Representation & Scope Notes

- **Scope**: All definitions, propositions, lemmas, and theorems in Sections 2–4 and Appendix D of `main.tex` are formalized under standard Lean axioms. Section 5 and Appendix C report empirical NumPy/SciPy simulations of the linear Bradley–Terry testbed and contain no mathematical theorems.
- **Reward-space metric & totalization**: `BoundedReward π₀` is endowed with the `PseudoMetricSpace` induced by the canonical restriction to `lp (fun _ : supportGraph π₀ ↦ ℝ) ∞`, matching `‖·‖_{∞, supp(π₀)}`. `essOsc` is valued in `EReal` so that unbounded reward functions have infinite essential oscillation rather than totalizing to `0`, and Condition `(C2)` (`HasRewardGap`) uses the pointwise margin `∀ a ∈ S_X, a ≠ a_p(X) → Δ_min ≤ R_p(X, a_p(X)) - R_p(X, a)` (matching `main.tex:626-631` including singleton-support contexts).
- **Regular conditional laws**: In `OnlinePreferenceProcess` and `IsGreedyOnlineRLHF`, conditional expectations given `H_s` are evaluated using a regular conditional law `condLaw s ω`, ensuring that the `ε`-net approximation in `bt_tail_support` and the random substitution `R = R̂_t(ω)` in `eps_substantial_rounds_from_loss_gap` hold outside a single null set independent of `R ∈ F` (with `RLHFProcess.lean` constructing `condLaw` explicitly via `ProbabilityTheory.Kernel.trajMeasure`).
- **DPO density representation**: In `dpo_empirical_risk_eq_mnl` and `bounded_regret_online_dpo`, the pairwise DPO empirical risk uses the canonical KL-tilt density `klTiltDensity π₀ η R`, which `dpo_selector_well_defined` proves is intrinsically determined on `S_x` by `π_R` alone for `d₀`-a.e. `x` and matches `(π_R x).rnDeriv (π₀ x)` almost surely.
