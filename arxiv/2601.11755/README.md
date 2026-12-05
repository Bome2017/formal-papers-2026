# Bicriteria Algorithms for Submodular Cover with Partition and Fairness Constraints

Lean 4 (`v4.36.0`) formalization of **arXiv:2601.11755v1** (*Bicriteria Algorithms for Submodular Cover with Partition and Fairness Constraints*). All definitions, algorithms, theorems, counterexamples, and intended-domain non-vacuity witnesses reside in `namespace Papers.arxiv_2601_11755` and are exported through [Papers/arxiv_2601_11755.lean](Papers/arxiv_2601_11755/).

## Source & Attribution

- **Title**: *Bicriteria Algorithms for Submodular Cover with Partition and Fairness Constraints*
- **Author(s)**: Wenjing Chen, Yixin Chen, Victoria G. Crawford
- **Copyright**: Copyright © 2026 Wenjing Chen, Yixin Chen, Victoria G. Crawford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11755v1 (`arXiv:2601.11755v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `Matroid`, `IndepMatroid.ofFinitary`, `PMF`, `Real.exp`, `Real.log`, `Matrix.det`, `Finset.gcd`.
- **`PaperLib`**: `Matroid.partitionMatroid` and `Matroid.partitionMatroid_indep_iff_of_subset` (`PaperLib.Combinatorics.Matroid.BasisExchange`).
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype` and `Cslib.Probability.PMF.uniformOfFintype_apply` (`Cslib.Probability.PMF`).
- **`CslibFrontier`**:
  - `Cslib.Algorithms.Lean.Submodular.{IsSubmodular, marginalGain, modularSum, weightedCoverage}` (`CslibFrontier.Algorithms.Lean.Submodular.Basic`);
  - `Cslib.Algorithms.Lean.Submodular.{submodularMatroidGreedy, submodularMatroidGreedyChain, sum_le_nsmul_sub_of_submodularMatroidGreedyChain, add_nsmul_le_succ_nsmul_submodularMatroidGreedy}` (`CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy`);
  - `Cslib.Algorithms.Lean.Matroid.{IsPSystem, isPSystem_matroid}` (`CslibFrontier.Algorithms.Lean.Matroid.PSystem`);
  - `Cslib.Probability.PMF.{iid, mem_support_iid_iff, toOuterMeasure_ne_top, toOuterMeasure_le_one, toOuterMeasure_toReal_add_compl, toOuterMeasure_bind_ge_mul_ennreal}` (`CslibFrontier.Probability.IID`, `CslibFrontier.Probability.PMF.Event`, `CslibFrontier.Probability.PMF.EventBind`).

## Module Structure & Paper Correspondence

Every compiled mathematical definition, algorithm, lemma, theorem, and corollary in `main.tex` (`arXiv:2601.11755v1`) is formalized across nine modules:

| Paper Item (`main.tex` lines) | Lean Declaration (`Papers.arxiv_2601_11755.*`) | Module |
|---|---|---|
| Partition matroid, SMP/SCP/SMKP/SCKP & Definitions 2.1–2.2 (`338–373, 428–473, 725–758`) | `DisjointPartition`, `IsSMPFeasible`, `IsSMPExtFeasible`, `IsSCPFeasible`, `IsSMPBicriteriaApprox`, `IsSMPRandBicriteriaApprox`, `IsSCPBicriteriaApprox`, `IsSMKPFeasible`, `IsSCKPFeasible`, `IsSCKP1Feasible`, `IsSCKPBicriteriaApprox`, `IsSMKPBicriteriaApprox` | `Defs.lean` |
| Appendix F application objectives (`1290–1320`) | `setCoverObj`, `graphMaxCoverObj`, `dppObj`, `graphCutObj` (+ submodularity/monotonicity/nonnegativity) | `Defs.lean` |
| Buchbinder–Feldman–Naor–Schwartz (2014) Lemma 2.2 (`702, 1095`) | `buchbinder_lemma_2_2`, `buchbinder_lemma_2_2_union` | `PMFHelpers.lean` |
| Algorithm 1 (`nonmono-bi`, `399–415`) & **Theorem 2.4** (`418–423, 667–720`) | `nonmonoBi`, `nonmonoBiQueryCount`, `nonmono_bi_guarantee` | `RandBlockGreedy.lean` |
| Algorithm 3 (`convert-rand`, `561–576`) & **Theorem 2.3** (`381–384, 578–662`) | `convertRand`, `submodular_le_mul_opt_of_ext`, `convert_rand_guarantee` | `NonMonoSCP.lean` |
| Combined non-monotone SCP corollary (`425`) | `nonmono_scp_combined_guarantee` | `NonMonoSCP.lean` |
| **Lemma C.1** (`760–802`) | `sckp_equiv_part1`, `sckp_equiv_part2` | `KnapsackSCP.lean` |
| Algorithm 2 (`greedy-knapsack-bi`, `432–459`), **Lemma C.2** (`813–863`), **Appendix C SMKP Theorem** (`806–886`) | `greedyKnapsackBi`, `knapsack_part_lemma`, `greedy_knapsack_bi_guarantee` | `KnapsackSCP.lean` |
| Appendix C `convert` algorithm (`903–917`), **Theorem C.3** (`891–935`), **Corollary 2.5** (`465–473`) | `convertKnapsack`, `convert_knapsack_guarantee`, `sckp_block_greedy_corollary` | `KnapsackSCP.lean` |
| Fairness matroid `ℳ_fair`, Algorithm `Block-Fair-Bi`, **Lemma D.1**, **Appendix D Fairness Theorem** (`937–995`) | `IsFairMatroidIndep`, `fairnessMatroid`, `blockFairBi`, `block_fair_bi_round_lemma`, `block_fair_bi_guarantee` | `FairCover.lean` |
| **Lemma E.2** (`1119–1138`) | `partial_opt_ratio` | `BlockGreedySMP.lean` |
| Appendix E non-monotone block-greedy algorithm (`1022–1033`), **Lemma E.1** (`1053–1076`), **Appendix E.3 Non-Monotone Block-Greedy Theorem** (`1036–1117`) | `blockGreedyNonmono`, `block_nonmono_part_lemma`, `block_greedy_nonmono_guarantee` | `BlockGreedySMP.lean` |
| **Appendix E.5 Monotone Block-Greedy Theorem** (`1190, 1215, 1239`), **GCD Refinement Theorem** (`1194–1211`), **Uniform-Capacity Corollary** (`1213`) | `blockGreedyMono`, `block_greedy_mono_guarantee`, `block_greedy_mono_gcd`, `block_greedy_mono_finset_gcd`, `block_greedy_mono_uniform` | `BlockGreedySMP.lean` |
| Appendix E post-processing greedy algorithm (`1220–1231`) & **Theorem E.3** (`1233–1275`) | `postGreedy`, `postGreedy_spec`, `block_greedy_then_standard_greedy_guarantee` | `BlockGreedySMP.lean` |
| **Appendix E.4 Standard Greedy Hardness Theorem** (`1144–1185`) | `hardPartition`, `hardObj`, `standard_greedy_partition_hardness` | `GreedyHardness.lean` |
| Intended-domain joint-hypothesis witnesses | `witness_nonmono_smp_and_scp`, `witness_knapsack_and_fair_cover`, `witness_block_greedy_smp_and_hardness` | `Witnesses.lean` |

## Formalization Notes

1. **Extension condition in Theorem 2.3 (`main.tex:381–384, 641–646`, `arXiv:2601.11755v1`)**:
   In the proof of Theorem 2.3 (`main.tex:641–646`), any output set $A$ satisfying the relaxed partition constraints is decomposed into $\beta$ disjoint subsets in $\mathcal{M} = \{S \subseteq U : |S \cap U_j| \le p_j g\}$ so as to deduce $f(A) \le \beta f(\mathrm{OPT}_g)$. When $p_j g$ is fractional with $p_j g < 1 \le \beta p_j g$, however, $\lfloor p_j g \rfloor = 0$ prevents $\mathcal{M}$ from selecting any element of $U_j$, whereas the literal relaxed constraint $|S \cap U_j| \le \beta p_j g$ permits elements of $U_j$ with arbitrarily large value.
   - **Compiling counterexample**: `Papers.arxiv_2601_11755.convert_rand_counterexample_fractional_cap` (`NonMonoSCP.lean`) constructs a 4-partition nonnegative monotone modular (hence submodular) instance with $\sum_j p_j = 1$, $f(\emptyset) = 0$, $\tau = 1$, $v_{\mathrm{OPT}} = 2$, and parameters $\alpha = 1/5$, $\beta = 2$, $\gamma = 1/2$, $\epsilon = 1/4$, $\delta = 1/4$, proving both that (i) $f(\{1\}) = 10000 > 2 = 2 f(\mathrm{OPT}_{g_4})$ at the bracketed guess $g_4 = (6/5)^4 \in [v_{\mathrm{OPT}}, (1+\alpha)v_{\mathrm{OPT}}]$, and (ii) there is a randomized $(1/2, 2)$-bicriteria SMP subroutine under literal relaxed capacities for which `convertRand` (Algorithm 3) produces a set admitting any valid $((1+\alpha)\beta, \gamma-\epsilon)$-bicriteria SCP budget with probability strictly less than $1 - \delta$.
   - **Sharp repair**: Requiring the SMP subroutine's output support to lie in the integer $\beta$-extension `IsSMPExtFeasible P p g β` ($|S \cap U_j| \le \beta \lfloor p_j g \rfloor$, matching the prose *"the $\beta$-extension of the matroid $\mathcal{M}$"* at `main.tex:641`) restores the decomposition bound (`submodular_le_mul_opt_of_ext`) and yields the complete Theorem 2.3 (`convert_rand_guarantee`). Algorithm 1 (`nonmonoBi`) automatically satisfies `IsSMPExtFeasible`, so the combined non-monotone SCP corollary (`nonmono_scp_combined_guarantee`, `main.tex:425`) follows without extra assumptions.

2. **Proportion sum condition in Lemma C.1 Part 2 (`main.tex:760–802`, `arXiv:2601.11755v1`)**:
   Lemma C.1 explicitly parameterizes the sum of partition weights as $\alpha = \sum_{j \in [N]} p_j$ rather than fixing $\alpha = 1$, and its proof (`main.tex:796–798`) deduces $c(A \cap U_j) \le p_j v_{\mathrm{OPT}} + c_j \le p_j c(A) + c_j$ from $\alpha v_{\mathrm{OPT}} \le c(A)$. This step holds iff $\alpha = \sum_{j \in [N]} p_j \ge 1$; when $\alpha < 1$, Problem `(P1)` can be infeasible even when `(P2)` is feasible and satisfies $p_j v_{\mathrm{OPT}} \le c(U_j)$ for every $j$.
   - **Compiling counterexample**: `Papers.arxiv_2601_11755.sckp_equiv_part2_infeasible_lt_one` (`KnapsackSCP.lean`) constructs a 4-element instance (`N = 1`, `p_0 = 1/2`, so $\alpha = 1/2 < 1$, unit costs $c \equiv 1$, $f(S) = |S|$, $\tau = 3$, $v_{\mathrm{OPT}} = 6$, $\mathrm{OPT}_2 = \{0, 1, 2\}$) satisfying $p_0 v_{\mathrm{OPT}} = 3 \le 4 = c(U_0)$ for which no subset of $U$ is feasible for `(P1)`.
   - **Sharp repair**: `sckp_equiv_part2` establishes Part 2 under the explicit hypothesis $1 \le \sum_{j \in [N]} p_j$.

3. **Affordable-cost precondition for the lower cost bound in Lemma C.2 (`main.tex:813–863`, `arXiv:2601.11755v1`)**:
   In the proof of Lemma C.2, the inner knapsack-density loop on a partition $U_j$ adds elements $x \in U_j \setminus S$ with $c(x) \le B_j$ until the accumulated block cost reaches at least $B_j$. On a finite ground set, later rounds can exhaust the affordable elements of $U_j \setminus S$ before reaching total cost $B_j$, in which case the lower cost bound $B_j \le c(S' \setminus S)$ cannot hold.
   - **Formalization**: `Papers.arxiv_2601_11755.knapsack_part_lemma` (`KnapsackSCP.lean`) proves the marginal-gain inequality and the upper cost bound $c(S' \setminus S) \le 2 B_j$ unconditionally, while guarding the lower cost bound $B_j \le c(S' \setminus S)$ with the necessary precondition $B_j \le c(\{x \in U_j \setminus S : c(x) \le B_j\})$ (`B ≤ modularSum c ((part \ S).filter (fun x => c x ≤ B))`).
   - **Downstream impact**: The main SMKP guarantee (`greedy_knapsack_bi_guarantee`) and SCKP corollary (`sckp_block_greedy_corollary`, Corollary 2.5) do not require the lower cost bound and hold unconditionally.
