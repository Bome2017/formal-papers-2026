# Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in LLM Pipelines

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, algorithm, and analytical bounds from *Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in LLM Pipelines* (`arXiv:2606.03739v1`).

## Formalization Notes

All notes below refer to the compiled source `entropy-gate-paper.tex` (`arXiv:2606.03739v1`).

### 1. Termination Guarantee (`cor:termination`, lines 555–560)

- **Source statement**: Corollary `cor:termination` states that quenching terminates at the largest $\tau$ where $S_E \geq \theta$ under the schedule $T(\tau) = T_0 / (1 + \alpha \tau)$ (`eq:quenching-schedule`, lines 480–482) and deterministic selection $k(\tau) = \lceil n \cdot T(\tau) / T_0 \rceil$ (`def:survival`, line 489).
- **Note**: Because $T(\tau) > 0$ for every $\tau \in \mathbb{N}$, we have $n \cdot T(\tau) / T_0 > 0$ whenever $n \geq 1$, so $k(\tau) = \lceil n \cdot T(\tau) / T_0 \rceil \geq 1$ at every step. Consequently, the highest-energy token always survives, and $S_E \geq \max_i E_i / \sum_{i=1}^n E_i$ for all $\tau \in \mathbb{N}$. Whenever $\theta \leq \max_i E_i / \sum_{i=1}^n E_i$, $S_E \geq \theta$ holds for all $\tau \in \mathbb{N}$ and no largest $\tau \in \mathbb{N}$ exists. (Algorithm 1, line 691, resolves this in practice via a finite horizon $\tau \leq \tau_{\max}$.)
- **Counterexample and formalization**: `erratum_termination_unbounded_counterexample` (`Errata.lean`) exhibits $n = 2$, $E = (9, 1)$, $T_0 = 1$, $\alpha = 0.3$, and $\theta = 0.85 \leq 0.9$, where $S_E \geq 0.9 \geq \theta$ for all $\tau \in \mathbb{N}$. Amended in `termination_guarantee_bounded` (for finite horizon $\tau_{\max}$) and `termination_guarantee_unbounded` (requiring $\max_i E_i / \sum_i E_i < \theta$) in `Quenching.lean`.

### 2. Compression Ratio Bound (`thm:compression-bound`, lines 565–573)

- **Source statement**: Theorem `thm:compression-bound` states $\mathrm{CR} \leq 1 - \MI(P; T) / H(P)$ for any prompt $P$ and task $T$.
- **Note**: While the bound holds for the entropy compression ratio $1 - H(\tilde{P}) / H(P)$ via the data processing inequality, interpreting $\mathrm{CR}$ as the token-count ratio $1 - k / n$ fails when tokens are correlated: dropping redundant duplicate tokens can preserve full task mutual information $\MI(\tilde{P}; T) = \MI(P; T) = H(P) > 0$ (making $1 - \MI(P; T) / H(P) = 0$) while achieving positive token-count reduction $1 - 1/2 = 1/2 > 0$.
- **Counterexample and formalization**: `erratum_compression_bound_tokenCount_counterexample` (`Errata.lean`) constructs a correlated two-bit prompt on `diagonalBoolMeasure`. Amended in `entropy_compressionRatio_le` (for entropy ratio) and `token_compressionRatio_le_of_iIndepFun` (for token-count ratio under independent tokens with equal marginal entropy) in `Bounds.lean`.

### 3. Optimal Quenching Rate (`thm:optimal-alpha`, lines 586–604 and Appendix lines 2028–2043)

- **Source statement**: Theorem `thm:optimal-alpha` states $\alpha^* \leq \frac{T_0 (1 - \theta)}{\theta \Delta E_{\min}}$, where $\Delta E_{\min}$ is the minimum energy gap between adjacent tokens in sorted energy order.
- **Note**: Placing $\Delta E_{\min}$ in the denominator gives the inverse scaling with respect to the step-resolution requirement:
  1. For strictly separated energies $E = (0.1, 0.4, 0.9)$ ($\Delta E_{\min} = 0.3$), $T_0 = 1$, and $\theta = 0.85$, the formula yields $\frac{1 \cdot 0.15}{0.85 \cdot 0.3} = \frac{10}{17} < 1$, whereas $\alpha = 1 \in (0, 1]$ at $\tau = 1$ selects $k = 2$ tokens with $S_E = 13/14 \geq 0.85$ while every subset of size $\leq 1$ has $S_E \leq 9/14 < 0.85$.
  2. When adjacent tokens tie ($E = (0.2, 0.2, 0.9)$, $\Delta E_{\min} = 0$), the denominator $\theta \Delta E_{\min}$ vanishes; for small positive gaps $E_\varepsilon = (0.2, 0.2 + \varepsilon, 0.9)$ with $\varepsilon \in (0, 0.02)$, $\frac{T_0 (1 - \theta)}{\theta \varepsilon} > 12$ diverges as $\varepsilon \to 0^+$, while the Appendix step-resolution inequality $\Delta f_\tau \frac{\mu_f}{\mu} \leq \frac{\Delta E_{\min}}{\langle E \rangle_{\text{all}}}$ (line 2039) forces $\alpha \to 0^+$ even though $\alpha = 1$ achieves the exact boundary.
- **Counterexample and formalization**: Verified in `erratum_optimal_alpha_counterexample` and `erratum_optimal_alpha_tie_counterexample` (`Errata.lean`); the sharp single-step resolution bound $\Delta f_1 \leq \delta \implies \alpha \leq \delta / (1 - \delta)$ is formalized in `quenchingRate_step_resolution_bound` and `quenchingRate_single_token_resolution` (`Bounds.lean`).

### 4. Boltzmann-Deterministic Convergence (`thm:boltzmann-convergence`, lines 606–621 and Appendix lines 2011–2026)

- **Source statement & proof**: Definition `def:survival` (`eq:boltzmann`, line 493) defines $p_i(T) = \exp(-E_i / kT)$, Theorem `thm:boltzmann-convergence` states that as $kT \to 0$ the Boltzmann survival distribution converges in probability to the deterministic top-$K$ cutoff, and Appendix line 2018 writes $\frac{p_i(T)}{p_j(T)} = \exp\!\left(\frac{E_j - E_i}{kT}\right) \to \infty$ for $E_i > E_j$.
- **Note**:
  1. In Appendix line 2018, since $E_j - E_i < 0$ and $kT > 0$, $\exp((E_j - E_i) / kT) \to 0$ (not $\infty$) as $T \to 0^+$.
  2. With unnormalized $p_i(T) = \exp(-E_i / kT)$ and $E_i > 0$, every token's survival probability $p_i(T) \to 0$ as $T \to 0^+$, concentrating mass on the empty set $\emptyset$ rather than the $k = \lceil n T / T_0 \rceil \geq 1$ deterministic top-$K$ set. Introducing a chemical potential $\mu$ via Fermi–Dirac survival probabilities $p_i(T) = (1 + \exp(-(E_i - \mu)/kT))^{-1}$ yields convergence to the exact top-$K$ set.
- **Counterexample and formalization**: Verified in `erratum_boltzmann_convergence_counterexample` (`Errata.lean`); repaired via `fermiDiracProb`, `fermiDiracProductPMF`, `tendsto_fermiDirac_exact_topK`, `tendsto_fermiDirac_symmDiff_gt_zero`, and `exists_temp_fermiDirac_symmDiff_lt` (`Bounds.lean`).

### 5. Cooling Curve Plot Values (`fig:cooling-curve`, lines 873–890)

- **Source figure**: Figure `fig:cooling-curve` (line 884) plots surviving tokens $\lceil n \cdot T(\tau) / T_0 \rceil$ for $n = 49$, $T_0 = 1$, $\alpha = 0.3$ over $\tau = 0, \dots, 20$, listing values `8` at $\tau = 13$ and `5` at $\tau = 20$.
- **Note**: Exact evaluation of $\lceil 49 / (1 + 0.3 \tau) \rceil$ gives $\lceil 49 / 4.9 \rceil = \lceil 10 \rceil = 10$ at $\tau = 13$ and $\lceil 49 / 7 \rceil = \lceil 7 \rceil = 7$ at $\tau = 20$ (whereas `49 / 4.9 = 10 > 8` and `49 / 7 = 7 > 5`).
- **Verification**: Exact ceiling values across the schedule are verified in `coolingCurve_fin49_values` (`Pipeline.lean`).

### 6. Combined Memory-Compression Bound (`thm:combined-bound`, lines 1504–1552)

- **Source statement**: Theorem `thm:combined-bound` writes $R_{\text{total}} = 1 - (1 - R_{\text{mem}})(1 - R_{\text{quench}}) = p(1 - r) + (1 - p)\mathrm{CR}$ for $R_{\text{mem}} = p(1 - r)$ and $R_{\text{quench}} = \mathrm{CR}$, and states that for $p \in [0.7, 0.9]$, $r \approx 0.01$, and $\mathrm{CR} \in [0.4, 0.6]$, one has $R_{\text{total}} \in [0.88, 0.96]$.
- **Note**:
  1. Algebraically, $1 - (1 - p(1 - r))(1 - \mathrm{CR}) = p(1 - r) + (1 - p)\mathrm{CR} + p r\,\mathrm{CR}$, differing from the disjoint-partition sum $p(1 - r) + (1 - p)\mathrm{CR}$ by $p r\,\mathrm{CR}$ (which is negligible only when $r \ll 1$, as noted in Appendix/proof lines 1544–1546).
  2. At the lower interval endpoint $(p, r, \mathrm{CR}) = (0.7, 0.01, 0.4)$, the disjoint expression evaluates to $0.7(0.99) + 0.3(0.4) = 0.813 < 0.88$ and the multiplicative expression evaluates to $0.8158 < 0.88$. On the sub-box $p \in [0.8, 0.9]$, $\mathrm{CR} \in [0.45, 0.6]$ at $r = 0.01$, $R_{\text{total}} \in [0.882, 0.951] \subseteq [0.88, 0.96]$.
- **Counterexample and formalization**: Verified in `erratum_combined_bound_counterexample` (`Errata.lean`) and `combinedReduction_sub_eq`, `combinedReduction_range_and_point` (`Pipeline.lean`).

### 7. Agentic Fidelity Requirement (`thm:agentic-fidelity`, lines 1587–1607)

- **Source statement & proof**: Theorem `thm:agentic-fidelity` states $\theta \geq 1 - \varepsilon / \log M$, and claims that for $M = 30$ tools and $\varepsilon = 0.05$, $\theta \geq 0.88$. In the proof (lines 1599–1604), the expected number of incorrect tool calls is $\E[T] = \delta / (1 - \delta)$.
- **Note**:
  1. Requiring $\E[T] = \delta / (1 - \delta) \leq \varepsilon$ is equivalent to $\delta \leq \varepsilon / (1 + \varepsilon)$, which with $\delta \leq (1 - \theta) \log M$ yields $\theta \geq 1 - \frac{\varepsilon}{(1 + \varepsilon) \log M}$ (whereas $\theta \geq 1 - \varepsilon / \log M$ bounds the per-call probability $\delta \leq \varepsilon$).
  2. Numerically, for $M = 30$ and $\varepsilon = 0.05$, since $\ln 30 \in (3.4, 4)$, we have $1 - 0.05 / \ln 30 \approx 0.9853 > 0.88$ (and $1 - (0.05 / 1.05) / \ln 30 \approx 0.9860 > 0.88$).
- **Counterexample and formalization**: Verified in `erratum_agentic_fidelity_counterexample` (`Errata.lean`) and `agentic_fidelity_eps_bound`, `agentic_fidelity_thirty_tools` (`Pipeline.lean`).

### 8. Structural Multi-Turn Compression (`thm:structural-multi-turn`, lines 1618–1657)

- **Source statement**: Equation (1628) writes $T_0^{(i)} = T_0 \cdot \max\!\big(0.05,\; \gamma^{\max(0,\, i - (T - P))}\big)$, while the accompanying prose and 7-turn example ($T = 7$, $\gamma = 0.7$, $P = 2$) state that older turns ($i < T - P$) receive decayed temperature ($T_0^{(0)} \approx 0.17$, $T_0^{(1)} \approx 0.24$) and recent turns ($i \geq T - P$) receive full temperature ($T_0^{(5)} = 1.00$).
- **Note**: Because $i - (T - P) < 0$ for older turns $i < T - P$, $\max(0, i - (T - P)) = 0$, so the literal exponent gives $T_0^{(0)} = T_0 \cdot 0.7^0 = 1$ and decays recent turns instead ($T_0^{(6)} = 0.7$). Reversing the difference to $\max(0, (T - P) - i)$ matches both the prose and the 7-turn values ($0.7^5 = 0.16807$, $0.7^4 = 0.2401$, $0.7^0 = 1$).
- **Counterexample and formalization**: Verified in `erratum_structural_multi_turn_counterexample` (`Errata.lean`) and `turnInitialTemp`, `turnInitialTemp_seven_turn_session`, `sevenTurnAgenticSession_spec` (`Pipeline.lean`).

### 9. Minimum Compression Threshold (`thm:min-threshold` and `cor:threshold-values`, lines 1855–1913)

- **Source statement**: Theorem `thm:min-threshold` defines $n_{\min} = \lceil c^2 / (1 - \theta)^2 \rceil$ and states that for all $n < n_{\min}$, $\mathrm{CR}(n) < 1 - \theta$; Corollary `cor:threshold-values` states $n_{\min} \approx 28$ at $c = 0.8$ and $\theta = 0.85$.
- **Note**:
  1. Since $c / \sqrt{n}$ decreases with $n$, the upper bound $\mathrm{CR}(n) \leq c / \sqrt{n}$ yields $\mathrm{CR}(n) < 1 - \theta$ in the opposite regime $n > n_{\min}$ (whereas for $1 \leq n < c^2 / (1 - \theta)^2$, the redundancy lower bound $1 - \rho(n) \geq c / \sqrt{n}$ gives $\rho(n) < \theta$, while $c / \sqrt{n} > 1 - \theta$, e.g., $0.8 / \sqrt{1} = 0.8 > 0.15$).
  2. At $c = 0.8$ and $\theta = 0.85$, $c^2 / (1 - \theta)^2 = 256 / 9 = 28.\overline{4}$, whose ceiling is $29$ (while $28$ is its floor).
- **Counterexample and formalization**: Verified in `erratum_min_threshold_counterexample` (`Errata.lean`) and `min_compression_threshold_repaired`, `threshold_values_corollary` (`Bounds.lean`).

## Source & Attribution

- **Title**: *Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in LLM Pipelines*
- **Author(s)**: Justice Owusu Agyemang, Jerry John Kponyo, Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum, James Dzisi Gadze
- **Copyright**: Copyright © 2026 Justice Owusu Agyemang, Jerry John Kponyo, Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum, James Dzisi Gadze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03739 (`arXiv:2606.03739v1`); arXiv cs.CL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Coverage**: Formalizes every mathematical definition, lemma, theorem, corollary, and algorithm in `entropy-gate-paper.tex` (`arXiv:2606.03739v1`), together with concrete intended-domain witnesses and compiling counterexamples + amended theorems for statement discrepancies documented in `## Formalization Notes`. (Empirical LLM benchmark evaluations and latency measurements in Sections 5–7 are experimental observations rather than mathematical theorems and are not formalized as theorem claims.)

## Module & Section Correspondence

| Module | Source Section(s) & Labels | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2606_03739.Energy`](Papers/arxiv_2606_03739/Energy.lean) | Multi-Factor Energy (`eq:multi-factor`, `def:stat-energy`, `def:struct-energy`, `def:pos-energy`, `def:frozen`, `thm:optimality`), Self-Calibrating Domain Energy (`lem:domain-energy`), Ablation Weights | `EnergyWeights`, `SyntacticRole`, `structEnergy`, `posEnergy`, `statEnergy`, `overlappingChunk`, `domainEnergy`, `effectiveStructEnergy`, `domainEnergy_gt_three_tenths`, `extendedEnergy`, `topKIndices`, `topKIndices_maximizes_sum`, `energy_optimality_mutualInfo` |
| [`Papers.arxiv_2606_03739.Quenching`](Papers/arxiv_2606_03739/Quenching.lean) | Energy-Squared Amplification (`lem:squaring`), Entropy Quenching Schedule (`def:quenching`, `def:survival`, `thm:monotonicity`), Fidelity Preservation (`def:energy-sim`, `thm:fidelity-bound`, `cor:termination`) | `meanEnergy`, `energyVariance`, `energy_second_moment_eq_mean_sq_add_var`, `energy_squaring_amplification_factor`, `energy_squaring_preserved_ratio_le`, `energy_squaring_preserved_ratio_lt`, `quenchingTemp`, `detSurvivalSet`, `boltzmannSurvivalPMF`, `detSurvivalSet_antitone`, `boltzmannExpectedCount_strictAnti`, `energySimilarity`, `subsetEnergySimilarity`, `fidelity_lower_bound_ratio`, `fidelity_lower_bound_fraction`, `termination_guarantee_bounded`, `termination_guarantee_unbounded` |
| [`Papers.arxiv_2606_03739.Bounds`](Papers/arxiv_2606_03739/Bounds.lean) | Compression Ratio Bounds (`thm:compression-bound`, `thm:optimal-alpha`, `thm:boltzmann-convergence`), Output Quenching (`thm:output-quenching`), Context Deduplication (`thm:dedup`), Minimum Compression Threshold (`def:info-density`, `thm:min-threshold`, `cor:threshold-values`) | `entropyCompressionRatio`, `tokenCompressionRatio`, `entropy_compressionRatio_le`, `token_compressionRatio_le_of_iIndepFun`, `survivalFractionAt`, `quenchingRate_step_resolution_bound`, `fermiDiracProb`, `fermiDiracProductPMF`, `tendsto_fermiDirac_symmDiff_gt_zero`, `outputQuenchingRate`, `BrusseeBrevityModel`, `output_quenching_accuracy`, `isDuplicateBlock`, `dedupSavedTokens`, `expected_dedup_saved_eq`, `infoDensity`, `minThresholdTokens`, `min_compression_threshold_repaired`, `threshold_values_corollary` |
| [`Papers.arxiv_2606_03739.Pipeline`](Papers/arxiv_2606_03739/Pipeline.lean) | Algorithm 1 (`alg:entropy-gate`), Parameter Sweeps & Profiles (`fig:param-sweep`, `fig:ablation`, `fig:cooling-curve`, `fig:theta-sensitivity`), Combined Bound (`thm:combined-bound`), Agentic Fidelity (`thm:agentic-fidelity`), Multi-Turn Compression (`thm:structural-multi-turn`) | `EntropyGateConfig`, `frozenBoostedEnergy`, `entropyGateBaseEnergy`, `entropyGateStepSet`, `entropyGateOptimalStep`, `entropyGateSurvivingSet`, `entropyGateSurvivingSet_fidelity`, `entropyGateSurvivingSet_threshold_mono`, `entropyGate_squaring_improves_compression`, `coolingCurve_fin49_values`, `combinedReductionDisjoint`, `combinedReductionMultiplicative`, `combinedReduction_sub_eq`, `expectedIncorrectToolCalls`, `agentic_fidelity_eps_bound`, `ConversationTurn`, `isFrozenTurn`, `turnInitialTemp`, `sevenTurnAgenticSession_spec`, `exists_entropyGate_endToEnd_witness` |
| [`Papers.arxiv_2606_03739.Errata`](Papers/arxiv_2606_03739/Errata.lean) | Formal counterexamples for `arXiv:2606.03739v1` statement discrepancies | `erratum_termination_unbounded_counterexample`, `erratum_compression_bound_tokenCount_counterexample`, `erratum_optimal_alpha_counterexample`, `erratum_optimal_alpha_tie_counterexample`, `erratum_boltzmann_convergence_counterexample`, `erratum_combined_bound_counterexample`, `erratum_agentic_fidelity_counterexample`, `erratum_structural_multi_turn_counterexample`, `erratum_min_threshold_counterexample` |
| [`Papers.arxiv_2606_03739`](Papers/arxiv_2606_03739/) | Top-level barrel module | Re-exports all five formalization modules |
