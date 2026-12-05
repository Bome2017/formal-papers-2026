# Plausible Deniability in Fully Homomorphic Computation (`arXiv:2605.01985`)

This package formalizes the mathematical definitions, security games, and theorems of Shahzad Ahmad, Stefan Rass, and Zahra Seyedi, *"Plausible Deniability in Fully Homomorphic Computation"* (`arXiv:2605.01985`), in Lean 4 (`v4.36.0`).

All theorems in this package are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every sound definition, lemma, and abstract theorem in `main.tex` is formalized faithfully; three repairable literal statements (Equation (3), the omitted factor `ℓ` in Theorem 1, and raw-output exchangeability in Proposition 1) are accompanied by formal counterexamples and sharp repaired theorems; and two claims whose literal quantitative bounds fail on the concrete image-based instantiation with deterministic secret bits (Corollary 1 and the image-instantiation negligibility claim in Theorem 2) are formally refuted under all standing paper hypotheses (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Plausible Deniability in Fully Homomorphic Computation*
- **Author(s)**: Shahzad Ahmad, Stefan Rass, Zahra Seyedi
- **Copyright**: Copyright © 2026 Shahzad Ahmad, Stefan Rass, Zahra Seyedi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01985v1 (`arXiv:2605.01985v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing assumptions of `arXiv:2605.01985`—witnessed unconditionally on the concrete image-based DCM `imageDCM 2 2` (`n = 12` LSB positions, `Ber(1/2)` noise, `L = 2`, `ℓ = 2`) by `Papers.arxiv_2605_01985.imageDCM_standing_hypotheses_nonvacuous`—the following quantitative image-instantiation claims do not hold for arbitrary (deterministic) secret inputs:

- **Corollary 1 (`cor:image-privacy`, `main.tex:517-533`, Appendix A.1 `main.tex:792-796`, `arXiv:2605.01985`)** — refuted under standard Lean axioms by `Papers.arxiv_2605_01985.imagePrivacy_not_negligible`, `Papers.arxiv_2605_01985.imagePrivacy_refutes_factorial_bound`, and `Papers.arxiv_2605_01985.bayesian_paper_formula_refuted`: the paper claims $\varepsilon(n) = (1 - p_b^2)/(p_b (n - 1)!) \in \Theta(1/(n-1)!)$ and negligible privacy advantage $\mathsf{Adv}_{\mathsf{priv}} \le L \cdot \Theta(1/(n-1)!)$ on $\mathcal{M}_{\mathsf{img}}$, whereas `Papers.arxiv_2605_01985.singlePos_firstMatchingPos_exact` proves the exact Bayes-optimal single-position (`L = 1, ℓ = 1`) advantage is $(1 - 2^{-(n-1)})/n \ge 1/(2n)$ (attained by `firstMatchingPosAdversary`), which is non-negligible and strictly exceeds $C/(n-1)!$ for every constant $C$ and sufficiently large $n$. In the Appendix A.1 Bayesian permutation model, `Papers.arxiv_2605_01985.bayesian_perm_zero_prob`, `Papers.arxiv_2605_01985.bayesian_posterior_M0_exact`, and `Papers.arxiv_2605_01985.bayesian_posterior_full_vector` establish $\Pr[\sigma(0) = 0] = 1/n$, $\Pr[S = b \mid M_0 = b] = p_b + (1 - p_b)/n$, and $\Pr[S = b \mid M = m] = \mathrm{wt}_b(m)/n$, while the paper's formula evaluates to $3/2 > 1$ (posterior $2 > 1$) at $n = 2, p_b = 1/2$.
- **Theorem 2, image-instantiation negligibility claim (`thm:existence`, `main.tex:547, 828`, `arXiv:2605.01985`)** — refuted under standard Lean axioms by `Papers.arxiv_2605_01985.imageExistence_not_negligible`: while the abstract hybrid bound `Papers.arxiv_2605_01985.existence_hiding_bound` ($\mathsf{Adv}_{\mathsf{exist}} \le (L - t) \cdot \ell \cdot \varepsilon$) holds, for `L = 1, t = 0, ℓ = 1` with deterministic hidden bit `true` in `Ber(1/2)` noise, `Papers.arxiv_2605_01985.existence_majority_exact` proves that `hammingThresholdDistinguisher` achieves exact advantage $\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} / 2^n \ge 1/(2n)$, which is non-negligible along `imageDCM h 1`. By contrast, if secret inputs are themselves drawn i.i.d. from `π`, both advantages vanish identically (`Papers.arxiv_2605_01985.privacyAdvantage_eq_zero_of_iid_secrets`, `Papers.arxiv_2605_01985.existence_hiding_zero_of_iid_secrets`).

Downstream results not formalized (depend on refuted Corollary 1 / image-instantiation negligibility of Theorem 2): None. No subsequent compiled theorem in `main.tex` relies on the refuted $O(1/(n-1)!)$ bound or image-instantiation negligibility for deterministic secret bits; the abstract hybrid bounds of Theorems 1 and 2, the intent-hiding analysis of Theorem 3, and the repaired exchangeability results of Proposition 1 are all proved independently under standard Lean axioms.

## Formalization Notes

1. **Fredkin NOT identity — Equation (3) (`eq:not`, `main.tex:214`, `arXiv:2605.01985`)**:
   - The source writes $F(1, x, 0) = (1, 0, x)$ and describes wire 3 as yielding $\neg x$, whereas wire 3 equals $x$.
   - `Papers.arxiv_2605_01985.fredkinGate_not_source_counterexample` records the mismatch at `x = false`; `Papers.arxiv_2605_01985.fredkinGate_not` ($F(x, 0, 1) = (x, x, \neg x)$) and `Papers.arxiv_2605_01985.fredkinGate_not_snd` ($F(x, 1, 0) = (x, \neg x, x)$) establish the standard Fredkin NOT realizations, together with `fredkinGate_and` (Eq. (4)) and `fredkinGate_or_deMorgan` / `fredkinGate_or_direct`.
2. **Factor `ℓ` in Theorem 1 (`thm:privacy`, `main.tex:503-510`, Appendix A.1 `main.tex:787-789`, `arXiv:2605.01985`)**:
   - Appendix A.1 derives the hybrid bound $L \cdot \ell \cdot \varepsilon(n)$ across the $L \cdot \ell$ secret bit positions, and then omits the factor $\ell$ in the stated theorem as a simplified bound $L \cdot \varepsilon(n)$.
   - `Papers.arxiv_2605_01985.thm_privacy_without_ell_counterexample` proves that on `imageDCM 2 1` (`n = 6`), every single-position adversary (`L = 1, ℓ = 1`) has privacy advantage at most `31 / 192`, whereas for `L = 1, ℓ = 2` with inputs `(true, true)`, `firstMatchingPosAdversary` achieves `49 / 240 > 1 * (31 / 192)`.
   - `Papers.arxiv_2605_01985.privacy_hybrid_bound`, `privacy_hybrid_bound_le`, and `privacy_negligible_of_step_negligible` prove the sharp bound $|\mathsf{Adv}_{\mathsf{priv}}| \le L \cdot \ell \cdot \varepsilon$ and its closure under polynomially bounded `L(n)` and `ℓ(n)`.
3. **Quantitative privacy and existence bounds on `imageDCM` (Corollary 1 `cor:image-privacy`, `main.tex:517-533`; Theorem 2 `thm:existence`, `main.tex:547, 828`, `arXiv:2605.01985`)**:
   - In both games, fixing a deterministic secret bit shifts the marginal probability of `true` at a uniformly random coordinate by $(1 - p_b)/n = \Theta(1/n)$ (rather than $\Theta(1/(n-1)!)$), and shifts the global Hamming weight by $+1$ with total variation distance $\binom{n-1}{\lfloor(n-1)/2\rfloor}/2^n = \Theta(1/\sqrt{n})$.
   - Specifically, under the standing assumptions witnessed by `Papers.arxiv_2605_01985.imageDCM_standing_hypotheses_nonvacuous`, `Papers.arxiv_2605_01985.singlePos_firstMatchingPos_exact`, `Papers.arxiv_2605_01985.imagePrivacy_not_negligible`, `Papers.arxiv_2605_01985.imagePrivacy_refutes_factorial_bound`, `Papers.arxiv_2605_01985.bayesian_perm_zero_prob`, `Papers.arxiv_2605_01985.bayesian_posterior_M0_exact`, `Papers.arxiv_2605_01985.bayesian_posterior_full_vector`, and `Papers.arxiv_2605_01985.bayesian_paper_formula_refuted` refute Corollary 1's $O(1/(n-1)!)$ claim and Appendix A.1 posterior formula, while `Papers.arxiv_2605_01985.existence_majority_exact` and `Papers.arxiv_2605_01985.imageExistence_not_negligible` refute the image-instantiation negligibility claim of Theorem 2 (`Papers.arxiv_2605_01985.existence_hiding_bound` remains valid as an abstract hybrid bound).
   - Complementarily, `Papers.arxiv_2605_01985.privacyAdvantage_eq_zero_of_iid_secrets` and `Papers.arxiv_2605_01985.existence_hiding_zero_of_iid_secrets` prove exact zero advantage when secret inputs are drawn i.i.d. from `π`.
4. **Symmetry condition in Proposition 1 (`prop:exchange`, `main.tex:616-626`, Appendix A.3 `main.tex:834-852`, `arXiv:2605.01985`)**:
   - The literal statement asserts $|\Pr[\mathcal{A}(\mathbf{y}) = 1] - \Pr[\mathcal{A}(\sigma(\mathbf{y})) = 1]| \le \mathsf{negl}(n)$ for the raw output vector $\mathbf{y} = (y_1, \dots, y_L)$ without assuming that the scenario inputs are exchangeable or restricting the adversary's view to the medium transcript.
   - `Papers.arxiv_2605_01985.exchangeability_raw_output_counterexample` exhibits deterministic outputs `y = ![false, true]` and `perm = Equiv.swap 0 1` distinguished with constant advantage `1` (not negligible) by projection onto coordinate `1`.
   - Two sharp zero-advantage formulations are proved: `Papers.arxiv_2605_01985.medium_transcript_exchangeable` (for arbitrary deterministic scenario inputs, the medium transcript `(M', M'')` is strictly invariant under all scenario permutations) and `Papers.arxiv_2605_01985.output_vector_exchangeable` together with `iid_scenario_perm_invariant` (for any permutation-invariant, in particular i.i.d., scenario distribution, the output vector `y` is strictly exchangeable).
5. **Scope of `δ_circuit` in Theorem 3 (`thm:intent`, `main.tex:559-588`, `arXiv:2605.01985`)**:
   - As noted explicitly in `main.tex:583`, the depth-disparity expression `circuitDepthDisparity` captures structural depth distinguishability (`0 ≤ δ ≤ 1`, `= 0` for matched depths, `≤ 1/m` for unit spread at max depth `≥ m`), while semantic distinguishability of distinct functions requires the plausibility condition of Definition 8.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2605_01985.Fredkin` | Hamming weight, Fredkin gate & circuits, Lemmas 1–2, Eq. (3) counterexample & repair, Eq. (4), i.i.d. `Ber(p)` preservation, 8-bit RGB LSB steganography (`±1` channel bound). |
| `Papers.arxiv_2605_01985.Framework` | Definitions 1–3 (`DeniableComputationMedium`, `IsSuitableDCM`, `OrderedLocations`, `locGenPMF`, `embedMedium`, `extractScenario`), correctness & non-secret distribution preservation, `imageDCM` (Section 5.1) & non-vacuity witness. |
| `Papers.arxiv_2605_01985.Privacy` | Definitions 4–5 (`privacyGame`, `privacyAdvantage`, `HasComputationalPrivacy`), repaired Theorem 1 (`privacy_hybrid_bound`, `privacy_negligible_of_step_negligible`), zero advantage for `π`-distributed secrets, exact Bayes-optimal single-position advantage `(1 - 2^{-(n-1)}) / n`. |
| `Papers.arxiv_2605_01985.ImagePrivacyRefutation` | Refutations of Corollary 1 (`imagePrivacy_not_negligible`, `imagePrivacy_refutes_factorial_bound`), literal Theorem 1 without `ℓ` (`thm_privacy_without_ell_counterexample`), and Appendix A.1 Bayesian posterior (`bayesian_perm_zero_prob`, `bayesian_posterior_M0_exact`, `bayesian_posterior_full_vector`, `bayesian_paper_formula_refuted`). |
| `Papers.arxiv_2605_01985.Deniability` | Definitions 6–7 (`existenceAdvantage`, `intentAdvantage`, `HasPlausibleDeniability`), Appendix A.2 conditional uniformity (`unrevealedLocations_cond_uniform`), Theorem 2 abstract bound + `imageExistence_not_negligible` refutation, Theorem 3 (`position_intent_analysis`, `circuitDepthDisparity*`, `constant_time_mutualInfo_zero`, `intent_hiding_of_position_game`), Definition 8 (`IsPlausibleDecoy`), Proposition 1 counterexample + repairs. |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_01985` | Status |
| :--- | :--- | :--- |
| Lemma 1 (`lem:hamming`, L195–199) | `fredkinGate_hammingWeight`, `fredkinGateVec_hammingWeight`, `applyFredkinGate_hammingWeight` | Faithful |
| Eq. (3) (`eq:not`, L214) & Eq. (4) (`eq:and`, L219) | `fredkinGate_and`; `fredkinGate_not_source_counterexample`, `fredkinGate_not`, `fredkinGate_not_snd` | Eq. (4) faithful; Eq. (3) repaired with counterexample |
| Definition 1 (`def:dcm`, L232–247) | `DeniableComputationMedium`, `DCMGateStep`, `DCMCircuit`, `applyCircuitUniform` | Faithful |
| Definition 2 (`def:suitable-dcm`, L254–256) | `PreservesBitDistribution`, `IsSuitableDCM`, `evalCircuitAtBit_preserves_iid` | Faithful |
| Definition 3 (`def:scheme`, L278–290) | `OrderedLocations`, `locGenPMF`, `embedMedium`, `extractScenario`, `dcs_correct`, `dcs_nonsecret_preserves_dist` | Faithful |
| Section 5.1 (`sec:image-dcm`, L418–449) | `RgbImage`, `lsbReadByte`, `lsbWriteByte`, `lsbWriteByte_diff_le_one`, `imageDCM`, `imageDCM_isSuitable`, `imageDCM_standing_hypotheses_nonvacuous` | Faithful |
| Definitions 4–5 (`def:privacy-game`, `def:priv-advantage`, L330–350) | `privacyGame`, `privacyWinProb`, `privacyAdvantage`, `HasComputationalPrivacy` | Faithful |
| Definitions 6–7 (`def:coercion-game`, `def:deny-advantage`, L357–397) | `residualExistenceExp`, `existenceAdvantage`, `existenceAdvantage_eq_game_advantage`, `intentAdvantage`, `HasPlausibleDeniability` | Faithful |
| Theorem 1 (`thm:privacy`, L503–510, App. A.1) | `privacyHybridGame_zero_winProb`, `privacy_hybrid_bound`, `privacy_negligible_of_step_negligible`, `thm_privacy_without_ell_counterexample`, `privacyAdvantage_eq_zero_of_iid_secrets` | Repaired with missing factor `ℓ` (counterexample for literal bound without `ℓ`) |
| Corollary 1 (`cor:image-privacy`, L517–533, App. A.1) | `singlePos_firstMatchingPos_exact`, `imagePrivacy_not_negligible`, `imagePrivacy_refutes_factorial_bound`, `bayesian_posterior_M0_exact`, `bayesian_posterior_full_vector`, `bayesian_paper_formula_refuted` | Refuted under standing hypotheses (see Refuted Key Results) |
| Theorem 2 (`thm:existence`, L542–552, App. A.2) | `unrevealedLocations_cond_uniform`, `existence_hiding_bound`, `existence_hiding_zero_of_iid_secrets`; `existence_majority_exact`, `imageExistence_not_negligible` | Abstract bound faithful; image-instantiation negligibility refuted |
| Theorem 3 (`thm:intent`, L559–588) | `position_intent_analysis`, `circuitDepthDisparity`, `circuitDepthDisparity_le_inv_of_spread_le_one`, `constant_time_mutualInfo_zero`, `intent_hiding_bound`, `intent_hiding_of_position_game` | Faithful |
| Definition 8 (`def:plausible-decoy`, L603–607) | `IsPlausibleDecoy`, `isPlausibleDecoy_iff`, `isPlausibleDecoy_nonvacuous` | Faithful |
| Proposition 1 (`prop:exchange`, L616–626, App. A.3) | `exchangeability_raw_output_counterexample`, `medium_transcript_exchangeable`, `output_vector_exchangeable`, `iid_scenario_perm_invariant` | Repaired with counterexample for raw deterministic outputs |
| Lemma 2 (`lem:hamming-composition`, L859–865) | `evalFredkinCircuit_hammingWeight`, `evalFredkinCircuit_bijective`, `evalFredkinCircuit_preserves_iidBernoulli`, `evalFredkinCircuit_preserves_uniform` | Faithful |

## Upstream Libraries Reused

- **`Mathlib`**: `hammingDist` (`Mathlib.InformationTheory.Hamming`), `BitVec`, `PMF`, `Finset`, `Fintype`, `Nat.choose`, `unitInterval`.
- **`Cslib`**: `Cslib.Crypto.Negligible` (`negligible_iff`, `Negligible.polynomiallyBounded_mul`, `negligible_of_le`), `Cslib.PolynomiallyBounded`, `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFinset`, `uniformOfFintype_map_equiv`.
- **`CslibFrontier`**: `Cslib.Crypto.not_negligible_const`, `Cslib.Crypto.Game.advantage` (`coe_advantage`), `Cslib.Probability.PMF.coin`, `Cslib.Probability.PMF.pi` (`pi_apply`, `pi_map`, `pi_bind`, `pi_map_eval`, `pi_uniformOfFintype`), `uniformOfFintype_bind_equiv`, `toOuterMeasure_apply_toReal`, `conditionalSnd` (`conditionalSnd_uniform_map`), `mutualInfo` (`mutualInfo_bind_map_prodMk`).
