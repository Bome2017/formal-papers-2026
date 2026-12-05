# Adaptive Auditing of AI Systems with Anytime-Valid Guarantees

## Source & Attribution

- **Title**: *Adaptive auditing of AI systems with anytime-valid guarantees*
- **Author(s)**: Siyu Zhou, Patrick Vossler, Venkatesh Sivaraman, Yifan Mai, Jean Feng
- **Copyright**: Copyright © 2026 Siyu Zhou, Patrick Vossler, Venkatesh Sivaraman, Yifan Mai, Jean Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07002 (`arXiv:2605.07002v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical framework and theorems of Siyu Zhou, Patrick Vossler,
Venkatesh Sivaraman, Yifan Mai, and Jean Feng, *"Adaptive auditing of AI systems with anytime-valid
guarantees"* (`arXiv:2605.07002v2`), in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All theoretical definitions, propositions, theorems, algorithms, and proofs from Section 3 and
Appendices A–C are formalized under `namespace Papers.arxiv_2605_07002` on canonical
`Mathlib` and `PaperLib.Statistics.Sequential.EProcess` probability and sequential-testing
carriers. Empirical benchmark evaluations on GPQA, SDoH clinical notes, and CUB-200-2011 in
Section 4 and Appendices C–E are experimental simulations outside the formal theorem scope.

## Module Map

- [`Papers/arxiv_2605_07002.lean`](Papers/arxiv_2605_07002/): root entry point re-exporting all
  project modules.
- [`Hypotheses.lean`](Papers/arxiv_2605_07002/Hypotheses.lean):
  - Measurable subgroup prevalence family $\mathcal{S}_\epsilon$ (`subgroupFamily`), expected
    subgroup performance $V(S)$ (`subgroupAccuracy`), law-of-total-expectation conditional bridge
    (`subgroupAccuracy_eq_setIntegral_preimage`), and failure modes (`IsFailureMode`).
  - Dueling hypothesis tests: the model's null and alternative (`ModelNull`, `ModelAlt`), the
    auditor's budget-$m$, simplified, and limiting hypotheses (`AuditorNullFinite`,
    `AuditorAltFinite`, `AuditorNullSimple`, `AuditorAltSimple`, `AuditorNullInf`,
    `AuditorAltInf`), logical complement identities, and mutual exclusivity of
    $H_0^{\mathrm{mod}}$ and $H_0^{\mathrm{aud}, [m]}$ / $H_0^{\mathrm{aud}, m}$.
  - Asymptotic consistency (Definition 1, `IsAsymptoticallyConsistent`) and asymptotic
    complementarity between the model's and auditor's hypotheses (Theorem 1,
    `duality_model_auditor`, `duality_model_auditor_null`, `duality_model_auditor_ae`).
- [`EProcesses.lean`](Papers/arxiv_2605_07002/EProcesses.lean):
  - Bernoulli likelihood (`bernoulliLikelihood`), single-step likelihood ratio
    (`bernoulliStepLR`), and exact algebraic drift identity (`bernoulliStepLR_expectation_eq`).
  - Sequential product likelihood-ratio processes $E_{j:t}$ (`lrWindowProcess`), test
    supermartingale and e-process validity (`isTestSupermartingale_lrWindowProcess`,
    `isEProcess_lrWindowProcess`), and Shiryaev–Roberts weighted changepoint mixtures
    $E_t^{\mathrm{SR}} = \sum_{j=1}^t w_j E_{j:t}$ (`srMixtureProcess`,
    `isEProcess_srMixtureProcess`).
  - Model-null test statistics `LR` (`modelLRProcess`), `LR-UI` (`modelLRUIProcess`), `SR-LR`
    (`modelSRLRProcess`), and `SR-LR-UI` (`modelSRLRUIProcess`), and auditor-null test statistics
    `LR` (`auditorLRProcess`) and `LR-UI` (`auditorLRUIProcess`) starting at budget time $m$.
  - Exponentially Weighted Averaging Forecaster (Appendix C, `ewafWeights`, `ewafPredictor`)
    with simplex weight invariance, interval containment (`ewafPredictor_mem_Ioo`),
    predictability (`stronglyMeasurable_ewafPredictor`), and end-to-end e-process corollaries.
- [`DualTesting.lean`](Papers/arxiv_2605_07002/DualTesting.lean):
  - Impossibility of testing the auditor's null prior to budget time $m$ (Theorem 2,
    `IsCausalTestExpectation`, `auditor_early_power_le_alpha`,
    `auditor_early_power_le_alpha_finite`).
  - Dual stopping time and terminal decision procedure (Algorithm 1,
    `DualOutcome`, `dualStoppingTime`, `isStoppingTime_dualStoppingTime`, `dualDecision`).
  - Anytime-valid family-wise error rate control at level $\alpha$ without Bonferroni correction
    (Theorem 3, `dualFalseRejectionEvent`, `dualTesting_fwer_le`, `dualTesting_fwer_real_le`).
  - Concrete intended-domain non-vacuity witness (`exists_nontrivial_dual_audit_witness`).

## Formalization Notes

- **Adaptive-strategy scope condition in Theorem 3 (`dualTesting_fwer_le`, `dualTesting_fwer_real_le`)**:
  In `DualTesting.lean`, the auditor-null e-process assumption is stated as
  `hEAud : (∃ ω, AuditorNullSimple μ v q (fun t ↦ S t ω) m) → IsEProcess EAud ℱ P`.
  This makes explicit the relationship between pathwise realizations of the auditor's null and
  distributional e-process validity: for deterministic (or almost-surely null) subgroup
  trajectories, the existence of a witness $\omega$ coincides with the global auditor null,
  whereas for a general adaptive strategy $S$ where `AuditorNullSimple` holds only on a proper
  non-null subset of $\Omega$, an unstopped likelihood-ratio process such as `auditorLRProcess`
  would not globally satisfy `IsEProcess EAud ℱ P` unless stopped or frozen upon exiting the
  auditor's null.
- **Failure-mode realizability in Theorem 2 (`auditor_early_power_le_alpha`, `auditor_early_power_le_alpha_finite`)**:
  Both theorems explicitly include `hrealizable : ModelAlt μ v ε q`, making explicit the
  assumption—used tacitly in the paper's tail-splicing proof—that at least one failure-mode
  subgroup $S_{\mathrm{fail}} \in \mathcal{S}_\epsilon$ with $V(S_{\mathrm{fail}}) < q$ exists
  so that the spliced null trajectory $S^{(0)}$ is realizable.
