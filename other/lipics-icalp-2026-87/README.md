# Formalization of `lipics-icalp-2026-87`

Lean 4 (`v4.36.0`) formalization of the results in *"White-Box Adversarial Streaming Lower Bounds Beyond Two-Party Communication"* by Klim Efremenko, Gillat Kol, Raghuvansh R. Saxena, and Zhijun Zhang (LIPIcs ICALP 2026). All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero custom axioms.

## Source & Attribution

- **Title**: *White-Box Adversarial Streaming Lower Bounds Beyond Two-Party Communication*
- **Author(s)**: Klim Efremenko, Gillat Kol, Raghuvansh R. Saxena, Zhijun Zhang
- **Copyright**: Copyright © Klim Efremenko, Gillat Kol, Raghuvansh R. Saxena, and Zhijun Zhang (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2026-87`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87; LIPIcs ICALP 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Layout

Root umbrella: [`Papers/lipics_icalp_2026_87.lean`](Papers/lipics_icalp_2026_87/) (`namespace Papers.lipics_icalp_2026_87`).

- [`HypergeometricTail.lean`](Papers/lipics_icalp_2026_87/HypergeometricTail.lean): Exponential concentration inequalities (`hypergeometric_tail_lt_half`, `hypergeometric_tail_slack`) for `(S \ X').card < t * w` when `S` is uniform over `t`-element subsets of `Fin n`.
- [`Model.lean`](Papers/lipics_icalp_2026_87/Model.lean): Multi-party one-way white-box protocols (`WhiteBoxProtocol`), adaptive randomized/deterministic white-box adversaries (`WhiteBoxAdversary`, `DetWhiteBoxAdversary`), deterministic one-way protocols (`DetOneWayProtocol`), white-box insertion-only streaming (`WhiteBoxStreaming`), deterministic-adversary reduction (`exists_det_le_successProb`, `solves_iff_solvesDet`), Observation 7 (`observation_7_streaming_to_communication`), and deterministic streaming-to-communication reduction (`detStreaming_to_detOneWay`).
- [`Derandomization.lean`](Papers/lipics_icalp_2026_87/Derandomization.lean): Claim 13 (`claim_13_prefix_agree`) and Theorem 3 (`theorem_3_derandomize_total`) derandomizing any multi-party white-box protocol that computes a total function with probability strictly above `1 / 2`.
- [`SetUnionCounterexamples.lean`](Papers/lipics_icalp_2026_87/SetUnionCounterexamples.lean): Markov lower bound (`kSubsets_sdiff_lt_ge_markov`) and explicit counterexamples (`section42_binom_ineq_counterexample`, `section42_hybrid_tail_counterexample`) analyzing Section 4.2.
- [`SetUnionAdv.lean`](Papers/lipics_icalp_2026_87/SetUnionAdv.lean) & [`SetUnionBound.lean`](Papers/lipics_icalp_2026_87/SetUnionBound.lean): Adversary-hybrid argument (`setUnion_hybrid_bound`) and Lemma 11 (`lemma_11_lt_half`, `lemma_11_slack`) for multi-party Set-Union `SU_{k,n,t,w}`.
- [`MomentsAndMatching.lean`](Papers/lipics_icalp_2026_87/MomentsAndMatching.lean): White-box lower bounds for `F_p` frequency moments (`lemma_9`, `lemma_9_quarter`, `lemma_10`, `theorem_1_lt_one`, `theorem_1_gt_one_repaired`) and Maximum Matching Size (`theorem_2_mms`).
- [`Separations.lean`](Papers/lipics_icalp_2026_87/Separations.lean): Problem relations (`sdRel`, `threeSIRel`, `eneRel`, `eneStreamRel`, `twoSIRel`, `hitRel`, `hitStreamRel`) and the `O((log n * log(n * t)) / w)` white-box streaming and communication upper bounds for `ENE_{n,t,w}` (`lemma_16_ene_streaming`, `lemma_16_ene_comm`).
- [`SeparationsPart2.lean`](Papers/lipics_icalp_2026_87/SeparationsPart2.lean): General deterministic lower bound for `SD_{n,w}` (`lemma_18_sd_lower`), and `Ω(n)` one-way deterministic lower bounds for `3SI_{n,t,w}` and `ENE_{n,t,w}` (`claim_21`, `claim_22`, `lemma_20_threeSI_lower`, `lemma_20_ene_lower`).
- [`SeparationsPart3.lean`](Papers/lipics_icalp_2026_87/SeparationsPart3.lean): `O((log^2 n) / w)` white-box upper bounds for `hit_{n,w}` (`lemma_23_hit_streaming`, `lemma_23_hit_comm`), `Ω(n)` one-way deterministic lower bounds (`lemma_25_twoSI_lower`, `lemma_25_hit_lower`), and the exponential separations of Theorems 4–6 (`theorem_4_separation`, `theorem_5_threeSI_separation`, `theorem_6_twoSI_separation`).

## Upstream Library Usage

- `Cslib`: `Cslib.Foundations.Data.BitString`, `Cslib.Probability.PMF`, `Cslib.Probability.KolmogorovExtension` (via `PMF` product/event utilities).
- `CslibFrontier`: `CslibFrontier.Computability.Streaming.Basic` (`Cslib.Streaming.Algorithm`), `CslibFrontier.Computability.Communication.Protocol` (`Cslib.Communication.Protocol`), `CslibFrontier.Computability.Communication.FoolingSet` (`Cslib.Communication.IsFoolingSet`, `IsFoolingSet.card_lt_two_pow`), `CslibFrontier.Foundations.Data.Nat.Choose.Entropy`, `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.PMF.Event`, `CslibFrontier.Probability.PMF.ToReal`, `CslibFrontier.Probability.PMF.Uniform`.

## Source Mapping

| Source Item | Lean Declaration (`Papers.lipics_icalp_2026_87`) | Module |
| :--- | :--- | :--- |
| Section 3.2 (White-box model & Observation 7) | `WhiteBoxProtocol`, `WhiteBoxStreaming`, `observation_7_streaming_to_communication` | `Model` |
| Deterministic adversary equivalence | `WhiteBoxProtocol.exists_det_le_successProb`, `WhiteBoxProtocol.solves_iff_solvesDet` | `Model` |
| Lemma 11 (Set-Union, `w < 1/2`) | `lemma_11_lt_half` | `SetUnionBound` |
| Lemma 11 (Set-Union, slack `2*k*t ≤ (1-w)*n`) | `lemma_11_slack` | `SetUnionBound` |
| Lemma 9 (`F_p`, `0 ≤ p < 1`) | `lemma_9`, `lemma_9_quarter` | `MomentsAndMatching` |
| Lemma 10 (`F_p`, `p > 1`, slack) | `lemma_10` | `MomentsAndMatching` |
| Theorem 1 (`F_p`, `0 ≤ p < 1`) | `theorem_1_lt_one` | `MomentsAndMatching` |
| Theorem 1 (`F_p`, `p > 1`, repaired exponent) | `theorem_1_gt_one_repaired` | `MomentsAndMatching` |
| Theorem 2 (Maximum Matching Size) | `theorem_2_mms` | `MomentsAndMatching` |
| Claim 13 | `claim_13_prefix_agree` | `Derandomization` |
| Theorem 3 (Derandomization for total functions) | `theorem_3_derandomize_total` | `Derandomization` |
| Lemma 16 (`ENE_{n,t,w}` upper bound) | `lemma_16_ene_streaming`, `lemma_16_ene_comm` | `Separations` |
| Lemma 18 (`SD_{n,w}` lower bound) | `lemma_18_sd_lower` | `SeparationsPart2` |
| Claims 21–22 & Lemma 20 (`3SI` / `ENE` lower bound) | `claim_21`, `claim_22`, `lemma_20_threeSI_lower`, `lemma_20_ene_lower` | `SeparationsPart2` |
| Lemma 23 (`hit_{n,w}` upper bound) | `lemma_23_hit_streaming`, `lemma_23_hit_comm` | `SeparationsPart3` |
| Lemma 25 (`2SI` / `hit` lower bound, `N₀ ≤ n`) | `lemma_25_twoSI_lower`, `lemma_25_hit_lower` | `SeparationsPart3` |
| Theorems 4, 5, 6 (Separations) | `theorem_4_separation`, `theorem_5_threeSI_separation`, `theorem_6_twoSI_separation` | `SeparationsPart3` |

## Formalization Notes

1. **Section 4.2 hypergeometric tail and the `p > 1` exponent in Theorem 1**:
   - In Section 4.2, the proof of Lemma 11 drops a factor of `\binom{t}{u}` in a binomial sum over `u < \lceil t w \rceil`, asserting `\sum_{u < t w} \binom{n}{u} \binom{(k-1)t}{t-u} / \binom{n}{t} \le \sum_{u < t w} \binom{(k-1)t}{t-u} / \binom{n-u}{t-u}` and concluding that the small-remainder tail `\Pr[(S \setminus X').\mathrm{card} < t w]` is bounded by `2 / 2^{t(1-w)}` (and `o(1/k)` even when `w = 1 - k^{-(p-1)}/2` and `n = 2kt`).
   - Both steps fail numerically at intended parameters: [`section42_binom_ineq_counterexample`](Papers/lipics_icalp_2026_87/SetUnionCounterexamples.lean) exhibits `n = 12`, `k = 3`, `t = 2`, `w = 3/4` where `9/11 > 5/11`, and [`section42_hybrid_tail_counterexample`](Papers/lipics_icalp_2026_87/SetUnionCounterexamples.lean) combines Markov's inequality (`kSubsets_sdiff_lt_ge_markov`) with `k = 10`, `t = 60`, `p = 2`, `w = 19/20`, `n = 2kt = 1200` to show the true tail probability is at least `8/19`, exceeding both `2 / 2^{t(1-w)} = 1/4` and `1/k = 1/10` because for `n = 2kt` and `|X'| = (k - 1)t`, `\mathbb{E}[|S \setminus X'|] = \frac{n - |X'|}{n} t = \frac{k + 1}{2k} t < tw` whenever `w > \frac{k + 1}{2k}`.
   - Under `w < 1/2` (used in `theorem_1_lt_one` with `w = 1/4` and `theorem_2_mms`), hypergeometric sampling without replacement satisfies the negative-dependence Chernoff bound `hypergeometric_tail_lt_half` (`\le \exp(-t(1/2-w)^2/2)`), so `theorem_1_lt_one` and `theorem_2_mms` hold verbatim with exponent `-1/(1-p)`. For `p > 1` (`w = 1 - k^{-(p-1)}/2` approaching `1`), taking the slackened universe condition `2 k t \le (1 - w) n` gives `\mathbb{E}[|S \setminus X'|] \ge \frac{1+w}{2} t` and the unconditional tail bound `hypergeometric_tail_slack`, yielding `theorem_1_gt_one_repaired` with repaired approximation dependence `\alpha^{-(2p-1)/(p-1)}` (instead of `\alpha^{-p/(p-1)}`).
2. **Universe lower bound `2 ≤ n` in `hit_{n,w}` and threshold `N₀ ≤ n` in Lemma 25 / Theorem 6**:
   - The white-box algorithm for `hit_{n,w}` uses `(log_2 n)^2 / w` space and buffer cap `100 (log_2 n) / w`, so `log_2 n ≥ 1` (`2 ≤ n`) ensures positive non-trivial logarithmic capacity in `lemma_23_hit_streaming`, `lemma_23_hit_comm`, and `theorem_6_twoSI_separation`.
   - For fixed constant `w ∈ (0, 1/4)` and small `n` satisfying `(100 log_2 n) / w ≥ n`, Bob in `2SI_{n,w}` can ignore Alice's message and output `Finset.univ` with `0` bits of communication. Thus `lemma_25_twoSI_lower`, `lemma_25_hit_lower`, and the deterministic lower-bound clause of `theorem_6_twoSI_separation` explicitly record the asymptotic threshold `N₀ ≥ 2` (`N₀ ≤ n`), matching the asymptotic `\Omega(n)` claim in the paper.
3. **Stream/protocol non-vacuity**: The problem relations (`approxFreqMomentRel`, `approxMMSRel`, `setUnionRel`, `eneRel`, `eneStreamRel`, `threeSIRel`, `twoSIRel`, `hitRel`, `hitStreamRel`, `sdRel`) operate on canonical `Finset`, `Sym2`, `PMF`, `Cslib.Communication.Protocol`, `Cslib.Streaming.Algorithm`, and `Fin`-indexed tuples; Section 4.2 counterexamples inhabit non-empty `kSubsets n t` and explicit rational parameters under standard Lean axioms only.
