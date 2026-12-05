# Formalization of `arXiv:2603.25914`

Lean 4 (`v4.36.0`) formalization of Young Kun Ko,
*"An $\Omega((\log n / \log\log n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures"*
(`arXiv:2603.25914v1`).

All formalized results are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An $\Omega((\log n/\log\log n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures*
- **Author(s)**: Young Kun Ko
- **Copyright**: Copyright © 2026 Young Kun Ko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25914 (`arXiv:2603.25914v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Guide

| Module | Contents |
| --- | --- |
| `PaperLib/InformationTheory/Entropy/AverageMinEntropy.lean` | Reusable textbook library: Rényi-2 entropy (`H_∞ ≤ H_2 ≤ H`), average min-entropy (`avgMinEntropy`), DORS chain rule (Lemma 2.2 of Dodis et al. 2008), event conditioning, expected collision-probability bound, KL-to-min-entropy extraction, and Bernoulli KL Chernoff bounds. |
| `Papers/arxiv_2603_25914/Defs.lean` | Multiphase Problem (`MultiphaseDataStructure` on `CslibFrontier.Computability.CellProbe.{Mem,ProbeTree,IndexedScheme}`), 2.5-round Multiphase Communication Game (`MultiphaseProtocol25`), application data structures (Dynamic Matrix-Vector Multiplication over `𝔽₂`, Dynamic `k`-Path Parity, Erickson's Problem), and product-distribution discrepancy hardness (`IsProductDiscrepancyHard`). |
| `Papers/arxiv_2603_25914/InfoTheory.lean` | Section 2, Section 3.2, and Appendix A preliminaries: Facts 2.2, 2.5–2.10, and 2.12 (`fact_conditioning_decreases_entropy`, `fact_kl_mutual_info`, `fact_pinsker_l1`, `fact_chain_rule*`, `fact_chernoff`, `fact_renyi`), Lemma 2.14 (`lemma_dors`), Claims 2.15–2.16 (`claim_conditioning_infty`, `claim_lowL2`), Lemma 3.10 (`lemma_combinatorial_impossibility`), Claim 5.1 (`claim_lindsey_hadamard`), and Proposition 5.2 (`prop_l2_min_entropy`). |
| `Papers/arxiv_2603_25914/Applications.lean` | Section 1.2 reductions: Dynamic Matrix-Vector Multiplication over `𝔽₂` (`dynamicMatVecF2_to_multiphase`), Dynamic `k`-Path Parity (`dynamicKPathParity_to_multiphase` for all `k ≥ 2`), and Erickson's Problem (`erickson_to_multiphase`). |
| `Papers/arxiv_2603_25914/Trace.lean` | Section 3.1 trace analysis: Chronogram epochs, memory-trace encoding, epoch-boundary cell-versioning, and query-path reconstruction. |
| `Papers/arxiv_2603_25914/Simulation.lean` | Section 3.1 New Simulation Theorem (`new_simulation_theorem`, Theorem 3.2 and Claim 3.3): explicit 2.5-round protocol simulation of any Multiphase cell-probe data structure with Chronogram sampling and Chernoff epoch-size concentration. |
| `Papers/arxiv_2603_25914/CommLowerBound.lean` | Section 3.2 information-theoretic lower bound steps: Claim 3.5 (`claim_advantage`), Claim 3.6 (`claim_mutual_info_s_q`), Lemma 3.7 (`lemma_min_entropy_s_q`), and Lemma 3.8 (`lemma_min_entropy_x`). |
| `Papers/arxiv_2603_25914/Correlation.lean` | Section 3.2 correlation bound & non-asymptotic communication lower bound: Lemma 3.9 (`lemma_correlation`), `advantage_le_cond_add_compl`, and `lemma_comm_lb_nonasymptotic`. |
| `Papers/arxiv_2603_25914/Main.lean` | Corollary 3.4 (`corollary_choice_parameters`), Lemma 3.11 (`lemma_comm_lb`), Theorem 1.1 (`thm_main_informal`, `thm_main_max_lower_bound`), Corollary 1.2 (`corollary_matvec_lower_bound`, `corollary_kpath_lower_bound`, `corollary_erickson_lower_bound`), and joint non-vacuity witnesses (`nonvacuity_multiphase_ds`, `nonvacuity_multiphase_protocol`). |
| `Papers/arxiv_2603_25914/Lifting.lean` | Appendix B (Section 6) lifting analysis: 2-bit-per-query counterexample disproving Equations (24), (26), and (28) of the compiled paper (`disproof_lifting_eq16_eq18_eq19`), proof that Inner Product is product-discrepancy hard (`innerProduct_isProductDiscrepancyHard`), and the sharp repaired lifting theorem for Theorem 6.4 (`liftingTheorem_repaired`, `liftingTheorem_max_repaired`). |
| `Papers/arxiv_2603_25914.lean` | Public umbrella exporting all nine paper submodules. |

## Upstream Declarations Reused

- **`CslibFrontier.Computability.CellProbe`**: `Mem`, `ProbeOp`, `ProbeTree`, `ProbeTree.depth`, `ProbeTree.run`, `ProbeTree.eval`, `ProbeTree.read`, `ProbeTree.write`, `Scheme`, `IndexedScheme`.
- **`CslibFrontier.Foundations.Data.BitString`**: `BitString`, dot product `⬝ᵥ`, `signVal`, `abs_signVal`, `signVal_mul_self`.
- **`CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles`**: Lindsey's Lemma for the `𝔽₂` inner-product Hadamard matrix.
- **`CslibFrontier.Probability`**: `PMF` product/conditioning/event/expectation API, `entropy`, `conditionalEntropy`, `minEntropy`, `collisionProbability`, `mutualInfo`, `condMutualInfo`, `klDiv`, `statisticalDistance`, and data-processing / Pinsker inequalities.
- **`PaperLib.InformationTheory.Entropy.AverageMinEntropy`**: `renyiTwoEntropy`, `avgMinEntropy`, `klDivBits`, `bernoulliKL`, `bernoulliPMF`, and all associated textbook lemmas listed above.

## Formalization Notes

1. **Claim 2.16 (`cl:lowL2`, `main.tex:795`, Appendix A `main.tex:1311–1315`, `arXiv:2603.25914`)**:
   The statement of Claim 2.16 is true (and generalizes to any reference distribution `q`), whereas the
   proof sketch in `main.tex:1311–1315` sets the bad-set threshold at `2 α' t` and bounds the
   bad-set probability via `Pr[A] · 2 α' t ≤ t`, omitting the negative KL contribution from the
   complement `Aᶜ`. Setting the threshold to `2 α' t - 1` and applying the log-sum inequality to the
   binary partition `{A, Aᶜ}` repairs the proof with the exact stated parameters (`Papers.arxiv_2603_25914.claim_lowL2`, backed by `PaperLib.InformationTheory.exists_event_minEntropy_of_klDivBits_le`).

2. **Theorem 3.2 and Claim 3.3 (New Simulation Theorem, `main.tex:857–866, 906, 946`, `arXiv:2603.25914`)**:
   Encoding a sampled memory trace of `(address, content)` pairs requires `2w` bits per probed cell
   (`w` bits for the address plus `w` bits for the cell content, with `cells ≤ 2^w`), yielding
   `4 p w t_u` in the `|Φ(U)|` bound and `(2w + 2) t_u n` in the `|U|` bound (together with
   explicit logarithmic overhead terms for encoding finite list lengths and the sampled epoch index).
   Likewise, the Chernoff tail on the sampled epoch's write-set size has exponent
   `-(2 ln 2 - 1) p t_u n_min` with `n_min = β^{⌊2ℓ/3⌋}` (`Papers.arxiv_2603_25914.new_simulation_theorem`).
   Because `β = 16 w t_u + 1` and `p = 1 / (16 w t_u)` satisfy
   `2 w t_u / (β - 1) + 4 p w t_u = 3/8 ≤ 1/2`, Corollary 3.4 (`Papers.arxiv_2603_25914.corollary_choice_parameters`)
   and Theorem 1.1 (`Papers.arxiv_2603_25914.thm_main_informal`) hold verbatim without
   changing the asymptotic lower bound.

3. **Lemma 3.11 (`lem:comm_lb`, `main.tex:1264–1276`, `arXiv:2603.25914`)**:
   Decomposing the expected absolute conditional bias directly over the good event `E_Q` and its
   complement yields the sharper additive error `+ Pr[E_Q = 0]` rather than `+ 3 Pr[E_Q = 0]`
   (`Papers.arxiv_2603_25914.advantage_le_cond_add_compl` and `Papers.arxiv_2603_25914.lemma_comm_lb_nonasymptotic`).

4. **Theorem 6.4 and Theorem 6.2 (Appendix B / Section 6 Lifting Proof, `lifting.tex:90, 111–112, 155`, `arXiv:2603.25914`)**:
   Equations (24), (26), and (28) of the compiled paper (`lifting.tex:90, 111–112, 155`) do not hold
   in general as stated: applying Skórski's chain-rule partition theorem (Theorem 6.2,
   `thm:strong_chain_rule_min`) per block `q` and then replacing the resulting blockwise
   min-entropies with average min-entropy `H̃_∞` applies Jensen's inequality in the reverse
   direction. In `Papers.arxiv_2603_25914.disproof_lifting_eq16_eq18_eq19`, we construct a unified
   2-bit-per-query counterexample protocol (`Papers.arxiv_2603_25914.counterexampleProtocol`) with
   `|U| = 0`, `|Φ(U)| = 0`, `|A_q| = 2` whose conditioned database `vecS | A_{Q_all}` is exact-flat
   with `H_∞(vecS | A_{Q_all} = a) = H̃_∞(vecS | A_{Q_all}) = (m - 1) n` (so the trivial 1-part
   partition satisfies every hypothesis of Skórski's Theorem 6.2 with `ε = δ = 0`, `|B| = 1`,
   `Pr[G_B = 1] = 1`), yet `H̃_∞(S_q | A_{Q_all}) ≤ log₂ m`,
   `H̃_∞(S_q | A_{Q_all}, S_{<q}) ≤ log₂ m`, and `H̃_∞(S_Q | Z) ≤ log₂ m` for every `q : Fin m`
   (simultaneously refuting Equations (24), (26), and (28) whenever `n > log₂ m + o(log³ n)`).
   We also prove the sharp repaired lifting theorem for Theorem 6.4
   (`Papers.arxiv_2603_25914.liftingTheorem_repaired` and
   `Papers.arxiv_2603_25914.liftingTheorem_max_repaired`) under `IsProductDiscrepancyHard` with
   min-entropy loss `loss n = n^(9/20)` (verified for Inner Product in
   `Papers.arxiv_2603_25914.innerProduct_isProductDiscrepancyHard`), obtaining the full
   `Ω((log n / log log n)²)` cell-probe lower bound directly from `lemma_min_entropy_s_q`,
   `lemma_min_entropy_x`, `lemma_correlation`, and Pinsker's inequality. Accordingly, the external
   cited **Theorem 6.2** (`thm:strong_chain_rule_min`, Skórski 2019, Theorem 1 & Corollary 1) is
   intentionally omitted from the formalization because `liftingTheorem_repaired` bypasses it under
   the `n^(9/20)` min-entropy loss hypothesis.
