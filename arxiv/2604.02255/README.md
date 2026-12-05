# Best-Arm Identification with Noisy Actuation (`arXiv:2604.02255v1`)

- **Authors**: Merve Karakas, Osama Hanna, Lin F. Yang, Christina Fragouli
- **Title**: *Best-Arm Identification with Noisy Actuation*
- **e-Print**: [`arXiv:2604.02255v1`](https://arxiv.org/abs/2604.02255) (`cs.IT`, `cs.LG`, `math.IT`)
- **Compiled Source**: `isit2026/isit_version.tex`

## Scope

This Lean 4 formalization covers all definitions, propositions, theorems, corollaries, and
appendix proofs of `arXiv:2604.02255v1` (`isit2026/isit_version.tex`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s.

Lemma 1 is formalized in its sharp amended form—restricted to
un-decoded single-shot protocols over mean-parameterized (e.g. Bernoulli) reward families with
threshold $\delta < 1/2$—together with compiling counterexamples at $\delta = 1/2$ and for
multi-round coded protocols; see `## Formalization Notes` for details.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2604_02255` and are re-exported by
[`Papers/arxiv_2604_02255.lean`](Papers/arxiv_2604_02255/Umbrella.lean):

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Clean BAI & Noisy Actuation) | [`BanditChannel.lean`](Papers/arxiv_2604_02255/BanditChannel.lean) | `BanditInstance`, `CleanBAIAlgorithm`, `ActuationProtocol`, `IsDeltaCorrectClean`, `IsDeltaCorrectActuation` |
| Section 2.3–2.4 & 4–5 (Zero-Error Capacity & Typewriter Codes) | [`ChannelZeroError.lean`](Papers/arxiv_2604_02255/ChannelZeroError.lean) | `confusabilityGraph`, `BlockCode`, `IsZeroErrorCode`, `zeroErrorCapacity`, `typewriterChannel`, `cycleFiveSlopeCode`, `cycleFivePlanPacketCode`, `cycleSixPlanPacketCode` |
| Section 2–3 (Trace Measurability) | [`MeasurableTraces.lean`](Papers/arxiv_2604_02255/MeasurableTraces.lean) | `IsMeasurableCleanAlg`, `IsMeasurableProtocol`, `measurable_cleanTrace`, `measurable_actuationTrace` |
| Section 3 (Proposition 1, Footnote 1, Remark 2) | [`BaselineConditioning.lean`](Papers/arxiv_2604_02255/BaselineConditioning.lean) | `unmixing_l2_error_le`, `unmixing_bai_identifies_best_arm_with_high_prob`, `smallestSingularValue_typewriterMatrix_two_mul`, `not_isUnit_typewriterMatrix_six_half`, `smallestSingularValue_typewriterMatrix_five_pos` |
| Section 3 (Equations (4)–(5)) | [`SingleShotMixing.lean`](Papers/arxiv_2604_02255/SingleShotMixing.lean) | `singleShotProtocol`, `mixedRewardMeasure`, `mixedBandit`, `isDeltaCorrectActuation_singleShotProtocol_iff` |
| Section 3 (Lemma 1) & Section 4 (Remark 3) | [`NonIdentifiability.lean`](Papers/arxiv_2604_02255/NonIdentifiability.lean) | `bernoulli_mixedRewardMeasure_eq_of_sum_eq`, `not_delta_correct_singleShot_bernoulli_of_sum_eq`, `exists_delta_correct_singleShot_at_half`, `effectiveBlockChannel_eq_pure_of_isZeroErrorCode` |
| Section 4 (Proposition 2, Corollaries 1–2) | [`BlockUpdateWrapper.lean`](Papers/arxiv_2604_02255/BlockUpdateWrapper.lean) | `blockUpdateProtocol`, `isDeltaCorrectActuation_blockUpdateProtocol`, `blockUpdateProtocol_stopTime_le_of_le`, `typewriter_five_six_update_wrapper` |
| Section 4 (Proposition 3) | [`ParityCalendarWrapper.lean`](Papers/arxiv_2604_02255/ParityCalendarWrapper.lean) | `scheme2ParityProtocol`, `isDeltaCorrectActuation_scheme2ParityProtocol`, `calendarStopTime_le_two_mul` |
| Section 5 & Appendix C (Algorithm 1, Lemma 5, Lemma 7) | [`PacketizedSE.lean`](Papers/arxiv_2604_02255/PacketizedSE.lean) | `pseEliminate`, `pseEliminate_sound`, `prob_pseGoodEvent_ge`, `pseProtocol`, `pseCountedSlot` |
| Section 5 & Appendix C (Lemma 6) | [`PacketizedSECoupling.lean`](Papers/arxiv_2604_02255/PacketizedSECoupling.lean) | `map_pseRawCleanOmega`, `pseCleanScheduleState`, `pse_pathwise_coupling` |
| Section 5 & Appendix C (Step 2 Concentration) | [`PacketizedSEBounds.lean`](Papers/arxiv_2604_02255/PacketizedSEBounds.lean) | `predictable_subgaussian_mgf_le`, `prob_pseScheduleGoodEvent_ge` |
| Section 5 (Theorem 1, Corollary 3) | [`PacketizedSEMain.lean`](Papers/arxiv_2604_02255/PacketizedSEMain.lean) | `pse_delta_correct`, `pse_stopTime_bound`, `pse_typewriter_five_overhead`, `pse_typewriter_six_overhead` |

## Formalization Notes

### 1. Lemma 1: Protocol Class, Reward Parameterization, and $\delta < 1/2$ Threshold

- **Source location**: `isit2026/isit_version.tex` (`arXiv:2604.02255v1`), Section 3, Lemma 1 (lines 342–346).
- **Statement in source**: Lemma 1 states that if two problem instances with mean vectors $\mu, \mu'$ have distinct best arms $a^*(\mu) \ne a^*(\mu')$ and satisfy $W\mu = W\mu'$, then no algorithm can be $\delta$-correct on both instances for any $\delta < 1$.
- **Note**: Three conditions implicit in the argument of Lemma 1 are needed for the conclusion to hold:
  1. **Un-decoded single-shot protocols**: The proof equates the learner's observation law under instance $(W, \mu)$ with that under $(W, \mu')$ using the single-shot mixing law $\tilde{\mu} = W\mu$ of Equation (4). This applies to un-decoded single-shot protocols (`singleShotProtocol`), where the learner selects a single arm symbol per round and observes the resulting mixed reward directly. Multi-round coded protocols over the same channel $W$ with $W\mu = W\mu'$ can still distinguish $\mu$ from $\mu'$ and achieve $\delta$-correctness for every $\delta \in (0, 1)$, as shown in Proposition 3 on the $C_6$ typewriter channel at $\varepsilon = 1/2$ with $\mu = (1, 0, 1, 0, 1, 0)$ and $\mu' = (0, 1, 0, 1, 0, 1)$.
  2. **Mean-parameterized reward distributions**: Equal mixed mean vectors $W\mu = W\mu'$ imply equal mixed reward distributions $W(a, \cdot) P = W(a, \cdot) P'$ when the arm reward distributions are uniquely determined by their means (for instance, Bernoulli bandits), whereas arbitrary $1$-sub-Gaussian reward distributions sharing the same mean vector can differ in higher moments.
  3. **Threshold $\delta < 1/2$ rather than $\delta < 1$**: Under the standard definition of $\delta$-correctness (requiring error probability at most $\delta$, i.e., success probability at least $1 - \delta$, on each instance individually), at $\delta = 1/2 < 1$ a trivial single-shot protocol outputting arm $0$ with probability $1/2$ and arm $1$ with probability $1/2$—or even a deterministic single-shot protocol outputting arm $0$ on $\mu = (1, 0)$ and arm $1$ on $\mu' = (0, 1)$—succeeds with probability at least $1/2 = 1 - \delta$ on both instances despite identical observation distributions under the binary symmetric channel ($\varepsilon = 1/2$).
- **Lean counterexamples and amended statements**:
  - **Counterexamples**:
    - `Papers.arxiv_2604_02255.exists_delta_correct_singleShot_at_half` and `Papers.arxiv_2604_02255.exists_deterministic_singleShot_at_half` in [`NonIdentifiability.lean`](Papers/arxiv_2604_02255/NonIdentifiability.lean) construct single-shot protocols on $K = 2$ arms under `typewriterChannel 2 (1 / 2)` that are `(1 / 2)`-correct on both `bernoulliBandit ![1, 0]` and `bernoulliBandit ![0, 1]`, even though $W\mu = W\mu' = (1/2, 1/2)$ and the best arms differ.
    - `Papers.arxiv_2604_02255.isDeltaCorrectActuation_scheme2ParityProtocol` in [`ParityCalendarWrapper.lean`](Papers/arxiv_2604_02255/ParityCalendarWrapper.lean) constructs an adaptive coded protocol on $K = 6$ arms under `typewriterChannel 6 (1 / 2)` that is $\delta$-correct for every $\delta \in (0, 1)$, including on `bernoulliBandit ![1, 0, 1, 0, 1, 0]` and `bernoulliBandit ![0, 1, 0, 1, 0, 1]` where $W\mu = W\mu' = (1/2, \dots, 1/2)$.
  - **Amended statements**:
    - `Papers.arxiv_2604_02255.bernoulli_mixedRewardMeasure_eq_of_sum_eq`, `Papers.arxiv_2604_02255.not_delta_correct_singleShot_of_mixedRewardMeasure_eq`, and `Papers.arxiv_2604_02255.not_delta_correct_singleShot_bernoulli_of_sum_eq` in [`NonIdentifiability.lean`](Papers/arxiv_2604_02255/NonIdentifiability.lean) prove that for any un-decoded single-shot protocol and any $\delta < 1/2$, equal mixed reward laws (in particular, equal row-weighted mean vectors $W\mu = W\mu'$ for Bernoulli bandits) preclude simultaneous $\delta$-correctness on two instances with distinct best arms.

## Source & Attribution

- **Title**: Best-Arm Identification with Noisy Actuation
- **Authors**: Merve Karakas, Osama Hanna, Lin F. Yang, Christina Fragouli
- **Copyright**: Copyright (c) 2026 the author(s)
- **e-Print**: <https://arxiv.org/abs/2604.02255> (`arXiv:2604.02255v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer & Adaptation Notice**: The original source work is provided by its authors without warranties as set forth in the CC BY 4.0 legal code. The Lean 4 files in this directory are an adapted work translating and formalizing the mathematical definitions, statements, and proofs into Lean 4; no endorsement by the original authors is implied.
