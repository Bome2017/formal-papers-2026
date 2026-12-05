# Strong Invariance Principles in Deterministic Systems (`arXiv:2610.22073`)

Lean 4 formalization of Zemer Kosloff and Dalibor Volný, *"Strong invariance principles in deterministic systems"* (`arXiv:2610.22073`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2610_22073.ChandgotiaKosloffSanadhya2026Prop31` (`arXiv:2610.17516`, Chandgotia–Kosloff–Sanadhya 2026, Proposition 3.1, an unrefereed 2026 preprint), taken as an explicit universe-polymorphic `Prop` binder by `Papers.arxiv_2610_22073.exists_rademacherFamily_of_cks2026`, `Papers.arxiv_2610_22073.thm_SIP_in_deterministic`, and `Papers.arxiv_2610_22073.thm_ASIP_in_deterministic`.

## Formalization Notes

1. **Theorem 2.5(d) (`Strong_invariance_principle-2.tex`, Section 2.1, lines 261–265, together with line 201)**:
   - **Note**: In Section 2 (line 201), the constructed function is defined with the normalizing factor $1 / \sigma$:
     $$f = \frac{1}{\sigma} \sum_{k=2}^{\infty} f_k, \qquad \sigma^2 = 2 (\ln 2)^2,$$
     whereas $Z_j$ (line 235) is defined without the $1 / \sigma$ factor, so $Z_j$ converges in distribution to $N(0, \sigma^2)$ (Theorem 2.5(a)). In Section 2.1 (lines 321–328), the Birkhoff sum decomposition and tail estimates are carried out for the unnormalized sum $\sum_{k=2}^{\infty} f_k = \sigma f$ (`specialFunRaw`). Consequently, the approximation bound in Theorem 2.5(d) holds for $S_n(\sigma f) = \sum_{j=1}^n \sigma (f \circ T^j)$, whereas for the normalized $f = \frac{1}{\sigma} \sum_{k=2}^{\infty} f_k$, $S_n(f) - \sum_{j=1}^n Z_j = \frac{1 - \sigma}{\sigma} \sum_{j=1}^n Z_j + \frac{1}{\sigma} (S_n(\sigma f) - \sum_{j=1}^n Z_j)$ has macroscopic fluctuations of order $\frac{1 - \sigma}{\sigma} \sqrt{n}$ (since $\sigma = \sqrt{2} \ln 2 \approx 0.98026 \neq 1$), so $n^2 \mu(|S_n(f) - \sum_{j=1}^n Z_j| > \sqrt{n} b_n) \to \infty$ rather than $0$.
   - **Formalization**:
     - Counterexample (`Papers.arxiv_2610_22073.erratum_thm_main_unscaled_Snf_counterexample` in `Papers/arxiv-2610.22073/CouplingLemmas.lean`): instantiated on the full Bernoulli shift on $\{-1, 1\}^{\mathbb{N} \times \mathbb{N}}$, proving that the limit $n^2 \mu(|S_n(f) - \sum_{j=1}^n Z_j| > \sqrt{n} b_n) \to 0$ fails for $f = \text{specialFun}$.
     - Sharp amended statement (`Papers.arxiv_2610_22073.thm_main` in `Papers/arxiv-2610.22073/IndepZAsymptotics.lean` and `Papers.arxiv_2610_22073.ae_tendsto_birkhoffSum_sub_sum_indepZ` in `Papers/arxiv-2610.22073/CouplingLemmas.lean`): proved for $F_{\mathrm{raw}} = \sigma f$ (`specialFunRaw`), from which dividing by $\sigma$ in Section 3 (`thm_ASIP_for_f`, `thm_SIP_in_deterministic`, `thm_ASIP_in_deterministic`) yields standard $N(0, 1)$ normal approximations for $f$.

## Source & Attribution

- **Title**: *Strong invariance principles in deterministic systems*
- **Author(s)**: Zemer Kosloff, Dalibor Volny
- **Copyright**: Copyright © 2026 Zemer Kosloff, Dalibor Volny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22073v1 (`arXiv:2610.22073v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All internal arguments, logarithmic and dyadic scale estimates, Rademacher concentration bounds, active-window variance asymptotics, Birkhoff sum decompositions, finite-dimensional and sequence couplings (`berkes_philipp_gluing` and `gouezel_sequence_coupling`), central limit and sixth-moment bounds (`thm_main`), the Komlós–Major–Tusnády strong approximation for `(Z_j)` (`prop_ASIP_for_Z` in `ZStrongApproximation.lean`, proved unconditionally via `ProbabilityTheory.komlos_major_tusnady_strong_coupling`), the Lacey–Philipp deduction of the almost sure weak invariance principle (`lacey_philipp_aswip_of_asip` in `AlmostSureWIP.lean`, proved unconditionally), and reductions to the main theorems (`thm_ASIP_for_f`, `thm_SIP_bilateralBernoulliShift`, `thm_ASIP_bilateralBernoulliShift`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One external unrefereed 2026 preprint result is stated as an explicit named `Prop` hypothesis rather than an axiom:

1. `ChandgotiaKosloffSanadhya2026Prop31` — Proposition 3.1 of Chandgotia, Kosloff, and Sanadhya (2026), *Alpern Lemma Independent of a Partition for Aperiodic Systems* (`arXiv:2610.17516`), used in Section 2 to construct the independent shifted Rademacher family `KosloffVolnyRademacherFamily` for general aperiodic bi-measurable probability-preserving standard Borel systems (`exists_rademacherFamily_of_cks2026`, `thm_SIP_in_deterministic`, `thm_ASIP_in_deterministic`). Unconditional zero-hypothesis intended-domain witnesses (`bernoulliShift_rademacherFamily`, `bilateralBernoulliShift_rademacherFamily`, `exists_aperiodic_standardBorel_equiv_witness`, `thm_SIP_bilateralBernoulliShift`, `thm_ASIP_bilateralBernoulliShift`) are also proved directly under standard Lean axioms.

## Section-to-Module Map

| Source Section (`Strong_invariance_principle-2.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Definitions, Theorems 1.1 & 1.2) | `AlmostSureWIPBase`, `AlmostSureWIPEmpirical`, `AlmostSureWIP`, `MainTheorems` | `SatisfiesASIP`, `SatisfiesASWIP`, `lacey_philipp_aswip_of_asip`, `thm_SIP_in_deterministic`, `thm_ASIP_in_deterministic`, `thm_SIP_bilateralBernoulliShift`, `thm_ASIP_bilateralBernoulliShift` |
| Section 2 (Construction of $f$, Prop. 2.1, Rmk. 2.2, Thm. 2.3) | `Construction`, `MainTheorems` | `ChandgotiaKosloffSanadhya2026Prop31`, `KosloffVolnyRademacherFamily`, `bilateralBernoulliShift_rademacherFamily`, `specialFunRaw`, `specialFun`, `memLp_specialFun_two`, `thm_ASIP_for_f` |
| Section 2.1 (Claim 2.4, Thm. 2.5, Cor. 2.6, Props. 2.7 & 2.8, Thm. 2.9, Lem. 2.10) | `RademacherConcentration`, `VarianceAsymptotics`, `ScaleDecomposition`, `MainEstimates`, `IndepZAsymptotics`, `CouplingLemmas` | `iIndepFun_indepZ`, `thm_main`, `erratum_thm_main_unscaled_Snf_counterexample`, `ae_tendsto_birkhoffSum_sub_sum_indepZ`, `prop_small_and_large`, `prop_middle_tail`, `hoeffding_rademacher_sum`, `sum_norm_indepZ_sub_sigma_sq_le` |
| Section 3 (Lemmas 3.1 & 3.2, Proposition 3.3, Proof of Theorem 2.3) | `CouplingLemmas`, `NormalizedZ`, `ZStrongApproximationBase`, `ZStrongApproximation`, `MainTheorems` | `berkes_philipp_gluing`, `gouezel_sequence_coupling`, `normZ_sixth_moment_sum_le`, `approxRem_tail_bound`, `prop_ASIP_for_Z`, `thm_ASIP_for_f` |
| Appendix / Section 4 (Lemma 4.1 & Proposition 4.2) | `LogScales`, `RademacherConcentration` | `triple_log_bound_Icc_sq`, `triple_log_bound_Icc_loglog`, `sixth_moment_rademacher_sum_le` |
| Top-level re-export | `Papers.arxiv_2610_22073` | Re-exports all modules above |
