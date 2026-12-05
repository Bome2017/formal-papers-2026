# Optimal Unambiguous DNFs and Alon–Saks–Seymour

Formalization in Lean 4 (`v4.36.0`) of Chirag Pabbaraju, *Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Overview

This package formalizes all results of the paper unconditionally under standard Lean axioms, building on `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib`:

- An explicit probabilistic family of unambiguous DNFs achieving the optimal quadratic separation $C_0(f) = \Omega(u(f)^2)$ between zero-certificate complexity and unambiguous DNF width (**Theorem 1**), together with the matching quadratic upper bound $C_0(f) \le u(f)^2$.
- Optimal quadratic separations for partial-function certificate complexity (**Corollary 1.1**), monochromatic hitting sets of intersecting hypergraphs (**Corollary 1.2**), zero-certificate complexity vs. polynomial degree (**Corollary 1.4**), and certificate complexity vs. sensitivity (**Corollary 1.5**), along with the matching quadratic optimality bounds (**Claims A.1 and A.2**).
- A constant-size (3-bit) cyclic-gadget lifting theorem from unambiguous DNF width to co-nondeterministic communication complexity (**Theorem 2**), proved via discrete Fourier analysis on $\mathbb{Z}/8\mathbb{Z}$, a spectral independent-set bound (**Lemma 4.1**), and elementary symmetric polynomial bounds (**Lemma 4.2** and **Claim 4.3**), yielding optimal separations for $\mathrm{coNP}$ vs. $\mathrm{UPP}$/$\mathrm{Par}_1$ (**Corollary 4.1**) and deterministic communication vs. log-rank (**Corollary 4.2**).
- An optimal refutation of the Alon–Saks–Seymour conjecture with $\chi(G) \ge 2^{\Omega(\sqrt{\mathrm{bp}(G)})}$ (**Theorem 3**), an optimal $\Omega(\log^2 N)$ co-nondeterministic communication lower bound for Clique vs. Independent Set (**Corollary 1.3**), a quartic separation $C(f) = \widetilde{\Omega}(\widetilde{\deg}(f)^4)$ via cheat-sheet certificate verification (**Theorem 4**), and an $\Omega(\sqrt{\log c})$ lower bound for multiclass sample compression schemes of Natarajan dimension $1$ (**Theorem 5**).

## Module Structure

| Module | Contents |
|---|---|
| `Papers.arxiv_2608_02533.Defs` | Core definitions (`IsUnambiguousDNF`, `dnfWidth`, `unambiguousOneCertComplexity`, `zeroCertComplexity`, `PartialBoolFun`, `partialCertComplexity`, `FinHypergraph`, `liftFun`, `cov0`, `par1`, `commRank`, `cisFun`, `bicliquePartitionNumber`, `SampleCompressionSchemeWithSideInfo`) |
| `Papers.arxiv_2608_02533.UnambiguousDNF` | Probabilistic permutation family `goodPermFamily`, `pabbarajuDNF`, `pabbarajuFun`, **Theorem 1**, degree/term-count bounds, and quadratic upper bound $C_0(f) \le u(f)^2$ |
| `Papers.arxiv_2608_02533.PolynomialAnalysis` | `esymmFin`, Maclaurin's inequality, `polyF`, `coeffC`, **Claim 4.3**, **Lemma 4.2**, and block-level Jensen averaging |
| `Papers.arxiv_2608_02533.QueryCorollaries` | **Corollary 1.4** ($C_0(f)$ vs. $\deg(f)$), desensitization and OR-composition, and **Corollary 1.5** ($C(f)$ vs. $s(f)$) |
| `Papers.arxiv_2608_02533.PuzzlesAndOptimality` | `pabbarajuPartialFun`, **Corollary 1.1**, Puzzle II $\to$ III reduction, **Corollary 1.2**, and optimality proofs **Claims A.1 and A.2** |
| `Papers.arxiv_2608_02533.CyclicFourier` | 3-bit cyclic gadget on $\mathbb{Z}/8\mathbb{Z}$, discrete Fourier eigenbasis, **Lemma 4.1**, and the spectral independent-set bound for the lifted function |
| `Papers.arxiv_2608_02533.ConstantGadgetLifting` | **Theorem 2**, unambiguous lifting upper bound for $\mathrm{Par}_1$, **Corollary 4.1**, $\mathrm{rank}(F) \le \mathrm{Par}_1(F)$, and **Corollary 4.2** |
| `Papers.arxiv_2608_02533.AlonSaksSeymour` | `assGraph`, **Theorem 3**, Bousquet–Lagoutte–Thomassé reduction, **Corollary 1.3**, Natarajan-dimension-1 concept class, and **Theorem 5** |
| `Papers.arxiv_2608_02533.CertVerifier` | Chebyshev error-reduced conjunction of decision trees (`exists_poly_approx_and_of_decisionTrees`) and the local $O(\log n)$-depth verifier (`verifyCertTree`, `verifyCert_sound`, `verifyCert_complete`) |
| `Papers.arxiv_2608_02533.ApproxDegree` | Cheat-sheet total Boolean function `cheatSheetFun`, cell unambiguity, certificate/sensitivity/approximate-degree bounds, and **Theorem 4** |

## Main Results Correspondence

All declarations live in `namespace Papers.arxiv_2608_02533`.

| Paper Result | Source Locator | Lean Declaration |
|---|---|---|
| Theorem 1 | `intro.tex:54-56`, `dnf.tex:1-96` | `thm_unambiguous_dnf` |
| Corollary 1.1 | `intro.tex:64-67`, `dnf.tex:98-123` | `corollary_partial_functions` |
| Corollary 1.2 | `intro.tex:73-76` | `corollary_intersecting_hypergraphs` |
| Corollary 1.3 | `intro.tex:126-129` | `corollary_clique_independent_set` |
| Corollary 1.4 | `intro.tex:151-153` | `corollary_degree` |
| Corollary 1.5 | `intro.tex:157-159` | `corollary_sensitivity` |
| Theorem 2 | `intro.tex:89-93`, `lifting.tex:66-70` | `thm_constant_gadget_lifting` |
| Corollary 4.1 | `lifting.tex:71-75` | `corollary_communication_separation` |
| Corollary 4.2 | `lifting.tex:77-79` | `corollary_log_rank` |
| Lemma 4.1 | `lifting.tex:159-199` | `lemma_eig_to_independent_set` |
| Lemma 4.2 | `lifting.tex:303-336` | `lemma_elementary_polynomial_bound_a`, `lemma_elementary_polynomial_bound_b` |
| Claim 4.3 | `lifting.tex:355-397` | `claim_coefficient_ratio` |
| Theorem 3 | `intro.tex:116-119`, `lifting.tex:399-413` | `thm_alon_saks_seymour` |
| Theorem 4 | `intro.tex:141-144`, `approx-degree.tex:1-149` | `thm_approximate_degree` |
| Theorem 5 | `intro.tex:166-169`, `compression.tex:1-39` | `thm_multiclass_sample_compression_lower_bound`, `thm_multiclass_sample_compression_lower_bound_cslib` |
| Claim A.1 | `appendix.tex:5-22` | `claim_partial_functions_optimality` |
| Claim A.2 | `appendix.tex:24-40` | `claim_intersecting_hypergraphs_optimality` |

## Upstream Library Reuse

- `Cslib` & `CslibFrontier`: `BooleanFunction`, `BitString`, `DNF`, `Term`, `PartialAssignment`, `certificateComplexity`, `sensitivity`, `blockSensitivity`, `degree`, `approxDegree`, `lowDegree`, `DecisionTree`, `Protocol`, `Communication.Nondeterministic` (`coverNumberFun`, `partitionCoverNumber`, `ecomplexityFun`), `NisanSzegedy`, `Chebyshev` bounds, and `PACLearning` (`NatarajanShatters`, `natarajanDim`, `SampleCompressionScheme`).
- `PaperLib`: `PaperLib.Combinatorics.Hypergraph.CompletePartiteCover` (`SimpleGraph.IsBicliquePartition`, `IsBicliquePartition.mapIso`).
- `Mathlib`: `SimpleGraph`, `SimpleGraph.chromaticNumber`, `Matrix.rank`, `Polynomial`, `ZMod`, `Finset`, and real/complex analysis.

## Source & Attribution

- **Title**: *Optimal Unambiguous DNFs and Alon-Saks-Seymour*
- **Author(s)**: Chirag Pabbaraju
- **Copyright**: Copyright © 2026 Chirag Pabbaraju (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02533 (`arXiv:2608.02533`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
