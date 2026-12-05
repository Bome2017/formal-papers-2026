# Optimal Testing of Reed-Muller Codes with an Online Adversary

Lean 4 formalization of **Esty Kelman, Uri Meir, and Kai Zhe Zheng**, *"Optimal Testing of Reed-Muller Codes with an Online Adversary"* (`arXiv:2605.22813`).

All definitions and theorems live in `namespace Papers.arxiv_2605_22813`, exported by `Papers/arxiv_2605_22813.lean`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Optimal Testing of Reed-Muller Codes with an Online Adversary*
- **Author(s)**: Esty Kelman, Uri Meir, Kai Zhe Zheng
- **Copyright**: Copyright © 2026 Esty Kelman, Uri Meir, Kai Zhe Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22813 (`arXiv:2605.22813`); arXiv:2605.22813
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Explicit external local-testability hypotheses (not kernel axioms):** The cited Kaufman–Minzer (2025) local-testability theorems for Reed–Muller and lifted affine-invariant codes (`main.tex:430-437, 465-472`) are passed explicitly via the predicates `IsLocallyTestableViaFlatTest` and `IsLocallyTestableViaSubspaceTest` (`Defs.lean`), rather than postulated as axioms. Unconditional, zero-hypothesis instantiations for binary degree-1 Reed–Muller codes $\mathrm{RM}[n, 2, 1]$ are proved directly in Lean (`rm_binary_deg_one_flat_test`, `rm_binary_deg_one_subspace_test`, `semiSample_soundness_rm_binary_deg_one`, `rm_online_erasure_tester_binary_deg_one`, and `rm_online_corruption_tester_binary_deg_one`) via `CslibFrontier.Foundations.BooleanAnalysis.Affinity`.

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers and results:

- `Cslib.Code.reedMuller` (`CslibFrontier.Foundations.Data.Code.ReedMuller`): canonical Reed–Muller code $\mathrm{RM}[n, q, d]$ over any finite field $\mathbb{F}_q$ (wrapped as `rmCode`).
- `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Foundations.Data.Probability.PMF`): uniform probability distributions over finite coin spaces for randomized online testers.
- `CslibFrontier.Foundations.BooleanAnalysis.Affinity` and `CslibFrontier.Foundations.Data.BitString.Parity`: BLR-style linearity/affinity testing used to construct unconditional binary degree-1 Reed–Muller witnesses.
- `Mathlib`: finite-field algebra, multivariate polynomials, Grassmannian linear algebra, `hammingDist`, `PMF`, `Sym`, and asymptotic limits.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_22813.lean` | Public umbrella re-exporting all 17 submodules. |
| `Papers/arxiv_2605_22813/Defs.lean` | Fractional Hamming distance, affine-invariant families, lifted codes, `rmCode`, subspace/flat/sample-based/semi-sample-based testers, and online erasure/corruption models. |
| `Papers/arxiv_2605_22813/Grassmannian.lean` | Gaussian binomial coefficients `qBinom`, Grassmannian incidence counts, affine-invariance restriction API, and hyperplane averaging identities. |
| `Papers/arxiv_2605_22813/Prelims.lean` | Fact 2.1 (minimum distance and rate of $\mathrm{RM}[n, q, d]$) and affine invariance / restrictions of Reed–Muller and lifted codes. |
| `Papers/arxiv_2605_22813/FlatTesting.lean` | Theorem 2.3 (subspace vs. flat rejection probability) and unconditional binary degree-1 local-testability witnesses. |
| `Papers/arxiv_2605_22813/HyperplaneAgreement.lean` | Claim 3.4 (Chebyshev bound), Lemma 3.3 (Hyperplane Sampling), and Lemma 3.5 (Raz–Safra transitive subgraph). |
| `Papers/arxiv_2605_22813/HyperplaneAgreementMain.lean` | Lemma 3.6 (many edges), Lemma 3.7 (non-transitivity bound), and Lemma 3.2 (Hyperplane Agreement Lemma). |
| `Papers/arxiv_2605_22813/SampleBased.lean` | Claim 2.6, Lemma 4.1, Lemma 4.2, and Theorem 4.3 (oblivious sample-based testing). |
| `Papers/arxiv_2605_22813/GLSampling.lean` | $GL_n(\mathbb{F}_q)$ sampling equivalence, pair-incidence counts, Bonferroni bound, and linear-independence probability for random tuples. |
| `Papers/arxiv_2605_22813/SemiSampleSmallDist.lean` | Unified small-distance soundness bound (Lemmas 5.6, 5.11, and A.2). |
| `Papers/arxiv_2605_22813/SemiSampleGeneral.lean` | General induction engine, Lemma 5.12, Theorem 5.3, Appendix A product-bound equation, Lemma A.3, and Theorem A.1. |
| `Papers/arxiv_2605_22813/SemiSampleRM.lean` | Claim 5.4, Claim 5.5, Lemma 5.6, Lemma 5.7, Theorem 5.1, binary degree-1 witness, and Claim 5.5 large-$q$ witness. |
| `Papers/arxiv_2605_22813/SemiSampleLifted.lean` | Lemma 5.8, Lemma 5.9, Theorem 5.2, and rate-only counterexample witness. |
| `Papers/arxiv_2605_22813/OnlineAdversary.lean` | Repeated semi-sample online testers (`erasureSemiSampleTester`, `corruptionSemiSampleTester`) and adaptive budget-managing hitting bound (`prob_hit_budgetManaging_le`). |
| `Papers/arxiv_2605_22813/OnlineAdversaryApps.lean` | Theorems 6.4, 6.5, 6.8, and 6.9, plus unconditional binary degree-1 online tester witnesses. |
| `Papers/arxiv_2605_22813/LexCompression.lean` | Lexicographic initial segments $M_q^n(k)$, degree slices $M_q^n(k)_{\le d}$, and the 2D and $n$-dimensional Clements–Lindström down-set compression theorem (`downSet_deg_card_ge_lex`). |
| `Papers/arxiv_2605_22813/PuncturedRM.lean` | Greedy-pivot down-set construction, Lemma 6.6 (punctured Reed–Muller dimension), sharp binomial formula for $d \le q - 1$, $d = q$ boundary witness, and universal $(\lfloor \log_q t \rfloor / d)^d$ bound. |
| `Papers/arxiv_2605_22813/PuncturedLowerBound.lean` | Random-function farness, adaptive closure-erasing online adversary, exact fiber indistinguishability, and Theorem 6.7 (matching online erasure lower bound). |

## Source-to-Lean Correspondence

| Paper item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_2605_22813` | Module |
| :--- | :--- | :--- |
| Fact 2.1 (L412) | `rmCode_minDist_ge`, `rmCode_rate_le`, `finrank_rmCode_le`, `ncard_rmCode_le` | `Prelims.lean` |
| Theorem 2.2 (L430, cited) | `IsLocallyTestableViaFlatTest` (parameterized); `rm_binary_deg_one_flat_test` (witness) | `Defs.lean`, `FlatTesting.lean` |
| Theorem 2.3 (L439) | `flatRejectProb_le_subspaceRejectProb`, `rm_local_testability_of_flat_test`, `rm_binary_deg_one_subspace_test` | `FlatTesting.lean` |
| Definition 2.4 (GKS Def. 1.1, L456) | `liftedCode`, `liftedCode_isAffineInvariant`, `restrictedFamily_liftedCode` | `Defs.lean`, `Prelims.lean` |
| Theorem 2.5 (L465, cited) | `IsLocallyTestableViaSubspaceTest` (parameterized) | `Defs.lean` |
| Claim 2.6 (L478) | `distinguishProb_ge`, `unique_of_distinguishes` | `SampleBased.lean` |
| Definition 3.1 (L501) | `IsLocallyTestableViaSubspaceTest` | `Defs.lean` |
| Lemma 3.2 (L514) | `hyperplane_agreement_lemma` | `HyperplaneAgreementMain.lean` |
| Lemma 3.3 (L551) | `hyperplane_sampling_lemma` | `HyperplaneAgreement.lean` |
| Claim 3.4 (L561) | `chebyshev_hyperplaneCount` | `HyperplaneAgreement.lean` |
| Lemma 3.5 (L668) | `raz_safra_transitive_subgraph` | `HyperplaneAgreement.lean` |
| Lemma 3.6 (L675) | `consistencyGraph_many_edges` | `HyperplaneAgreementMain.lean` |
| Lemma 3.7 (L714) | `consistencyGraph_nonTransitivity_le` | `HyperplaneAgreementMain.lean` |
| Lemma 4.1 (L847) | `sampleBased_soundness_with_eps` | `SampleBased.lean` |
| Lemma 4.2 (L863) | `sampleBased_oblivious_soundness` | `SampleBased.lean` |
| Theorem 4.3 (L885) | `oblivious_sampleBased_tester` | `SampleBased.lean` |
| Theorem 5.1 (L914) | `semiSample_soundness_rm`, `semiSample_soundness_rm_binary_deg_one` | `SemiSampleRM.lean` |
| Theorem 5.2 (L934) | `semiSample_soundness_lifted` (see Formalization Notes) | `SemiSampleLifted.lean` |
| Theorem 5.3 (L952) | `semiSample_soundness_general` | `SemiSampleGeneral.lean` |
| Claim 5.4 (L994) | `rmQueryCount_small`, `rmQueryCount_asymptotic_bound` | `SemiSampleRM.lean` |
| Claim 5.5 (L1065) | `hyperplane_agreement_rm` (see Formalization Notes) | `SemiSampleRM.lean` |
| Lemma 5.6 (L1091) | `semiSample_small_distance_rm`, `semiSample_small_distance` | `SemiSampleRM.lean`, `SemiSampleSmallDist.lean` |
| Lemma 5.7 (L1152) | `semiSample_large_distance_rm` | `SemiSampleRM.lean` |
| Lemma 5.8 (L1226) | `liftedQueryCount_small` | `SemiSampleLifted.lean` |
| Lemma 5.9 (L1238) | `hyperplane_agreement_lifted` | `SemiSampleLifted.lean` |
| Lemma 5.10 (L1287) | Direct consequence of the parameter hypothesis `1000 * γ ≤ q ^ k` in `semiSample_soundness_general` | `SemiSampleGeneral.lean` |
| Lemma 5.11 (L1299) | `semiSample_small_distance` (see Formalization Notes) | `SemiSampleSmallDist.lean` |
| Lemma 5.12 (L1306) | `semiSample_large_distance_general` (see Formalization Notes) | `SemiSampleGeneral.lean` |
| Definitions 6.1–6.3 (L1376–1414) | `IsFixedRateAdversary`, `IsBudgetManagingAdversary`, `IsErasureAdversary`, `IsOnlineErasureAdversary`, `IsOnlineCorruptionAdversary`, `DetOnlineTester`, `RandOnlineTester`, `IsOnlineErasureTester`, `IsOneSidedOnlineErasureTester`, `IsOnlineCorruptionTester`, `IsFixedRateOnlineErasureTester` | `Defs.lean` |
| Theorem 6.4 (L1423) | `rm_online_erasure_tester`, `rm_online_erasure_tester_binary_deg_one` (see Formalization Notes) | `OnlineAdversaryApps.lean` |
| Theorem 6.5 (L1455) | `rm_online_corruption_tester`, `rm_online_corruption_tester_binary_deg_one` | `OnlineAdversaryApps.lean` |
| Lemma 6.6 (Golovnev et al. 2024 Cor. 1.4, L1483) | `downSet_deg_card_ge_lex`, `puncturedRM_finrank_ge`, `puncturedRM_evalSpan_finrank_ge`, `puncturedRM_evalSpan_finrank_ge_pow`, `card_lexInitialSegmentDeg_pow_of_le`, `pow_div_le_card_lexInitialSegmentDeg` | `LexCompression.lean`, `PuncturedRM.lean` |
| Theorem 6.7 (L1491) | `online_erasure_lower_bound`, `online_erasure_lower_bound_budgetManaging` | `PuncturedLowerBound.lean` |
| Theorem 6.8 (L1510) | `lifted_online_erasure_tester` (see Formalization Notes) | `OnlineAdversaryApps.lean` |
| Theorem 6.9 (L1526) | `lifted_online_corruption_tester` (see Formalization Notes) | `OnlineAdversaryApps.lean` |
| Appendix A product bound (L1565) | `semiSample_soundness_product_bound` | `SemiSampleGeneral.lean` |
| Theorem A.1 (L1587) | `semiSample_soundness_general_weak` (see Formalization Notes) | `SemiSampleGeneral.lean` |
| Lemma A.2 (L1602) | `semiSample_small_distance` (see Formalization Notes) | `SemiSampleSmallDist.lean` |
| Lemma A.3 (L1609) | `semiSample_large_distance_weak` (see Formalization Notes) | `SemiSampleGeneral.lean` |

## Formalization Notes

Several minor technical and typographical details in `arXiv:2605.22813` required explicit boundary conditions or statement-level adjustments to match the paper's proofs during formalization. The first three are accompanied by compiling Lean boundary witnesses under standard Lean axioms, and all eight have sharp, fully proved statements:

1. **Omitted dimension and margin hypotheses in Theorem 5.2 (`main.tex:934-942`):**
   In `main.tex:936-937`, the statement of Theorem 5.2 is phrased only in terms of the rate of $\mathcal{C}_k$ ($\mathrm{rate}(\mathcal{C}_k) \le \delta_0 / (10^6 \log q)$), omitting the dimension and margin requirements $k \ge 20t + 100$ and $\gamma / q^k \le 1/1000$ that are actually used in the proof (`main.tex:1258, 1273`). The compiling witnesses `counterexample_lifted_rate_only_k_one` and `exists_counterexample_lifted_rate_only_k_one` (`SemiSampleLifted.lean`) refute the literal rate-only statement at $k = 1$: they construct a finite-field lifted code with $\delta_0 = 1$ and $Q_1 / q \le 1/100$ for which $q \cdot Q_1 / q^1 = Q_1$ is large and the claimed soundness bound fails. Restoring the proof's explicit hypotheses $t + 1 \le k$ and $\gamma / q^k \le 1/1000$ yields the fully proved `semiSample_soundness_lifted` (and carries over to `lifted_online_erasure_tester` and `lifted_online_corruption_tester`).

2. **Large-field regime in the proof of Claim 5.5 (`main.tex:1065-1086`):**
   At `main.tex:1080`, the proof evaluates the Kaufman–Minzer soundness function $c(\varepsilon) = q^{-c_{\mathrm{KM}}} \min(1, q^{t_{q,d}} \varepsilon)$ at $\varepsilon = 1 / (8 s_k)$ assuming $8 s_k \ge q^{t_{q,d}}$. At degree $d = 0$, however, $t_{q,0} = 2$ and $|\mathrm{RM}[k, q, 0]| = q$, so $8 s_k = O(\log q) < q^2$ for large $q$; this is witnessed by `counterexample_rmQueryCount_lt_pow_testingDim` (`SemiSampleRM.lean`) for every finite field with $q \ge 1000$ and every $k \in \mathbb{N}$. Replacing the hyperplane multiplicity exponent $\max(4, c_{\mathrm{KM}})$ by $\max(4, c_{\mathrm{KM}} + 2)$ in `hyperplane_agreement_rm` and `semiSample_large_distance_rm` handles both regimes uniformly via `pow_testingDim_le_sq_mul_rmQueryCount` while preserving the exact dimension threshold $k \ge 8d + 3 c_{\mathrm{KM}} + 150$ of Theorem 5.1 (`semiSample_soundness_rm`).

3. **Sharp boundary $d \le q - 1$ for the exact binomial formula in Section 6.3 (`main.tex:1489`):**
   Immediately following Lemma 6.6, `main.tex:1489` writes that when $d \le q$, $|M_q^n(q^r)_{\le d}| = \binom{r + d}{d}$. Because coordinates of $M_q^n(k)$ lie in $\{0, \dots, q - 1\}$, tuples with a single coordinate equal to $q$ are excluded when $d = q$; the compiling witness `counterexample_lexInitialSegmentDeg_eq_choose` (`PuncturedRM.lean`) verifies $|M_2^2(2^2)_{\le 2}| = 4 \ne 6 = \binom{2 + 2}{2}$ at $q = d = r = 2$. We prove the exact equality `card_lexInitialSegmentDeg_pow_of_le` under the sharp condition $d \le q - 1$, and moreover prove the explicit lower bound `pow_div_le_card_lexInitialSegmentDeg` ($|M_q^n(t)_{\le d}| \ge (\lfloor \log_q t \rfloor / d)^d$) unconditionally for all $q \ge 2$, $d \ge 1$, and $1 \le t \le q^n$ by embedding $\{0, 1\}$-vectors of weight $d$, yielding Theorem 6.7 (`online_erasure_lower_bound`, `online_erasure_lower_bound_budgetManaging`) without any $d \le q$ restriction.

4. **Trailing $\ge \eta$ in Lemmas 5.11 and A.2 (`main.tex:1299-1304, 1602-1607`):**
   The statements of Lemmas 5.11 and A.2 append a trailing $\ge \eta$ to the small-distance soundness bound $\min(s \varepsilon_f / 8, \dots)$ (`main.tex:1301, 1604`). For arbitrarily small $\varepsilon_f > 0$, $s \varepsilon_f / 8$ can be strictly smaller than a fixed positive $\eta$, and the inductive step (Lemmas 5.12 and A.3) only uses the $s \varepsilon_f / 8$ lower bound. Accordingly, `semiSample_small_distance` (`SemiSampleSmallDist.lean`) omits the spurious trailing $\ge \eta$ and proves the sharp lower bound $s \varepsilon_f / 8$ under $q \cdot s / q^k \le 1/1000$.

5. **Ambient-dimension index typos in Lemmas 5.12 and A.3 (`main.tex:1306-1311, 1609-1614`):**
   In Lemma 5.12 (`main.tex:1309`), the inductive lower bound is written $\eta + \gamma / q^k$ with subspace dimension $k$ instead of the ambient dimension $n$; similarly, Lemma A.3 writes $\max\{k, k^*\}$ in place of $\max\{n, k^*\}$. The formalizations `semiSample_large_distance_general` and `semiSample_large_distance_weak` (`SemiSampleGeneral.lean`) prove the intended ambient-dimension bounds with $q^n$ and $\max\{n, k^*\}$.

6. **Parameter adjustments in Theorem A.1 (`main.tex:1587-1596`):**
   In the statement of the weaker general soundness theorem in Appendix A, `semiSample_soundness_general_weak` (`SemiSampleGeneral.lean`) aligns four minor slips with the proof: replacing $|\mathcal{C}_n|$ by $|\mathcal{C}_k|$ in the query count (since samples are drawn inside a $k$-dimensional subspace), replacing the constant $10$ by $100$, strengthening the small-query hypothesis from $s_k / q^k \le 1/100$ to $q \cdot s_k / q^k \le 1/1000$ to match Lemma A.2, and replacing $\eta = c(\varepsilon)\, c_{\mathrm{semi}, k, k}(q^{-k})$ with $\min(s \varepsilon / 8, \eta_0 / 2)$ where $\eta_0$ is evaluated at $1 / (8 s)$.

7. **Logarithmic coefficient in Theorem 6.4 (`main.tex:1423-1453`):**
   The statement of Theorem 6.4 writes $k \ge O(d) + \log_q(t/\varepsilon^2)$, where a unit coefficient on $\log_q(t/\varepsilon^2)$ is not large enough to absorb the $(k/d)^{2d}$ factor in the hitting-probability calculation as $t \to \infty$. The formalization `rm_online_erasure_tester` (`OnlineAdversaryApps.lean`) uses $k \ge 28 d + 3 c_{\mathrm{KM}} + 3 \log_q(t/\varepsilon^2) + 150$, matching the proof's $O(d + \log_q(t/\varepsilon))$ choice at `main.tex:1449` as well as Theorem 6.5.

8. **Proximity-dependent repetition term in Theorems 6.8–6.9 (`main.tex:1503-1535`):**
   In addition to inheriting the explicit $t + 1 \le k$ and $\gamma / q^k \le 1/1000$ hypotheses from Theorem 5.2, `lifted_online_erasure_tester` and `lifted_online_corruption_tester` (`OnlineAdversaryApps.lean`) include the explicit $24/\varepsilon$ repetition term in the hitting-probability hypothesis `ht_bound`, requiring $(24/\varepsilon + 385 Q_k)^2 \cdot t / q^k \le 1/5$ so that the online adversary hitting bound holds for arbitrary $\varepsilon > 0$.
