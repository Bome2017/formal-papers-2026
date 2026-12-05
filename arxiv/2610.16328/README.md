# More Interactions Make Communications More Efficient: A Directed Information Bottleneck Approach to Task-Oriented Communication (`arXiv:2610.16328v1`)

## Source & Attribution

- **Title**: *More Interactions Make Communications More Efficient: A Directed Information Bottleneck Approach to Task-Oriented Communication*
- **Author(s)**: Zhirun Zheng, Yiqin Deng, Phone Lin, Yuguang Fang
- **Copyright**: Copyright © 2026 Zhirun Zheng, Yiqin Deng, Phone Lin, Yuguang Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16328 (`arXiv:2610.16328v1`); arXiv cs.IT / math.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, information-theoretic decompositions, theorems, and state-space recurrences in `arXiv:2610.16328v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on discrete finite-alphabet probability spaces using `PaperLib.InformationTheory.Entropy.DirectedInformation` and `PaperLib.InformationTheory.Entropy.Conditional`.

### Formalized Results

1. **System Model & Causal Conditioning** (`Papers/arxiv-2610.16328/Defs.lean`):
   - Causally conditioned sequence products $P(z^n \| x^n)$ and $P(\widehat{y}^n \| \widehat{z}^n)$ and temporally correlated joint products $P(x^n, y^n)$ (`causalCondProd`, `jointCausalProd`).
   - Causal communication Markov chain conditions along $Y^n \to X^n \to Z^n \to \widehat{Z}^n$ (`IsCausalCommChain`, `HasNoCausalFeedback`).
   - Directed Information Bottleneck minimization objective $\mathcal{L}_{\mathrm{DIB}}$ (`dibObjective`), normalized reward (`dibNormalizedReward`), variational upper-bound objective $\mathcal{L}_{\mathrm{VDIB}}$ (`vdibObjective`), Monte Carlo empirical estimator (`vdibMonteCarloEstimator`), and linear state-space memory recurrence (`ssmMemoryUpdate`, `ssmOutput`).
2. **Information Matrix & Data Processing Inequality** (`Papers/arxiv-2610.16328/DataProcessing.lean`):
   - **Definition 1 & Eq. (8)**: Conditional entropy representation of directed information (`directedInfo_eq_sum_condEntropy`).
   - **Remark 1**: Massey's conservation decomposition $I(X^n; Z^n) = I(X^n \to Z^n) + \sum_{j=0}^{n-1} I(Z^j; X_j \mid X^j)$ (`mutualInfo_eq_directedInfo_add_reverse`), equality under no causal feedback (`mutualInfo_eq_directedInfo_of_noCausalFeedback`), diagonal plus strictly upper-triangular information matrix decomposition (`directedInfo_eq_diag_add_upper`), and comparison bounds against mutual information and instantaneous conditional mutual information (`sum_instantaneous_condMutualInfo_le_directedInfo`).
   - **Theorem 1 (Appendix A)**: Causal data processing inequality chain $I(Y^n \to \widehat{Z}^n) \le I(X^n \to \widehat{Z}^n) \le \sum_{k=0}^{n-1} I(\widehat{Z}_k; Z_k \mid \widehat{Z}^k) \le \sum_{k=0}^{n-1} I(\widehat{Z}_k; Z_k) \le n \cdot C$ (`directedInfo_dataProcessing_chain`) and time-averaged information flow inequality (`avg_directedInfo_dataProcessing_chain`).
   - **Remark 2**: Channel capacity decomposition into semantic relevance, redundant information, and residual channel capacity (`channelCapacity_decomposition`), and trade-off monotonicity in the penalty parameter $\beta$ (`dib_beta_tradeoff_monotone`).
3. **Variational Upper Bound & State-Space Unrolling** (`Papers/arxiv-2610.16328/VariationalBound.lean`):
   - Conditional entropy reformulation of $\mathcal{L}_{\mathrm{DIB}}$ (`dibObjective_eq_sum_condEntropy`).
   - **Theorem 2 (Appendix B)**: Variational upper bound $\mathcal{L}_{\mathrm{DIB}} \le \mathcal{L}_{\mathrm{VDIB}}$ for all $\beta \ge 0$ (`dibObjective_le_vdibObjective`), proved via exact conditional-entropy chain rule identities and Gibbs' inequality for the autoregressive prior, causal encoder, and variational decoder.
   - Unbiasedness of the Monte Carlo estimator of $\mathcal{L}_{\mathrm{VDIB}}$ (`expectation_vdibMonteCarloEstimator_eq`), explicit causal linear convolution unrolling of the Mamba state-space memory recurrences (`ssmMemoryUpdate_eq_sum`, `ssmOutput_eq_sum`), and a concrete binary streaming process witness establishing strict inequality separation (`exists_strict_dib_chain_witness`).

Empirical neural-network training curves and CIFAR-10 / CIFAR-100 image classification benchmarks in Section VI are experimental evaluations rather than mathematical theorems and are out of scope.

## Module Map

- `Papers/arxiv-2610.16328.lean`: Top-level umbrella importing all paper modules.
- `Papers/arxiv-2610.16328/Defs.lean`: Causal sequence products, causal Markov chain structure, DIB/VDIB objectives, Monte Carlo estimator, and linear state-space recurrences.
- `Papers/arxiv-2610.16328/DataProcessing.lean`: Definition 1, Remark 1, Theorem 1, and Remark 2.
- `Papers/arxiv-2610.16328/VariationalBound.lean`: Section IV reformulation, Theorem 2, Monte Carlo estimator unbiasedness, state-space convolution unrolling, and non-vacuity witness.
