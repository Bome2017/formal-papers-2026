# Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity

Lean 4 (`v4.36.0`) formalization of Susanna F. de Rezende, David Engström, Yassine Ghannane,
Duri Andrea Janett, and Artur Riazanov, *Average-Case Hardness of Binary-Encoded Clique in Proof
and Communication Complexity* (`arXiv:2605.10941v1`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms.

## Source & Attribution

- **Title**: *Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity*
- **Author(s)**: Susanna F. de Rezende, David Engström, Yassine Ghannane, Duri Andrea Janett, Artur Riazanov
- **Copyright**: Copyright © 2026 Susanna F. de Rezende, David Engström, Yassine Ghannane, Duri Andrea Janett, Artur Riazanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10941v1 (`arXiv:2605.10941v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2605_10941` and are exported through the root
module [`Papers/arxiv_2605_10941.lean`](Papers/arxiv_2605_10941/).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Multiplicative Chernoff bounds, block graphs, Erdős–Rényi random graphs `G(N, p)` and `k`-partite `G(n, p, k)`, `bCliqueCNF`, `bCliqueBlockCNF`, `bCliqueCommRel`, `bCliqueBlockCommRel`, and communication Lemma 2.5 (`bCliqueComm_to_block`). |
| `ProofSystems.lean` | `TotalSearchProblem`, `ShapeDAG`, `TriangleDAG`, `SemanticCPRefutation`, Proposition 2.3 (`SemanticCPRefutation.exists_triangleDAG`), `ResLinRefutation`, `AffineDAG`, Proposition 2.4 (`ResLinRefutation.exists_affineDAG`), and proof-system Lemma 2.5. |
| `RandomGraph.lean` | `IsAlmostComplete` (Definition 3.1), symmetric repair `IsSymAlmostComplete`, `HasBoundedCommonNeighbors` (Definition 3.3), Lemma 3.2 (`lemma_probability_concentrates`), `δ = 0` counterexample and repaired Lemma 3.4 (`lemma_neighbor_concentrates`), and clique first-moment unsatisfiability bound. |
| `CuttingPlanesAlg.lean` | Section 4 Algorithm 1, block widths, Lemma 4.3 (`lemma_many_assigned`), and Claim 4.4 (`claim_alg1_blockWidth_le_two_q`). |
| `CuttingPlanesKraft.lean` | Kraft-inequality induction, Lemma 4.5 (`lemma_few_assigned_per_node`), and repaired Theorem 4.2 (`theorem_dense_dag_bound`). |
| `CuttingPlanes.lean` | One-sided counterexample (`badOneSidedGraph`, `not_dense_dag_bound_one_sided`), Theorem 4.1 (`theorem_cutting_planes_bound`), and Theorem 1.1 (`thm_CP_informal`). |
| `ResLinSafe.lean` | Section 5.1 block-safe `𝔽₂` subspaces, closure, supermodularity, Lemma 5.3 (`lemma_safeSystem_charactarisation`), Lemma 5.4 (`lemma_safe_dimension_bound`), Lemma 5.5 (`lemma_rank_probability_relation`), and Lemma 5.6 (`lemma_conditional_chernoff`). |
| `ResLinAlg.lean` | `NonEdge_M^G` search problem (`nonEdgeSearch`), parity decision trees (`PDT`), DAG truncation (`AffineDAG.truncateToPDT`), Algorithm 3 (`alg3Step`, `alg3Run`), Lemma 5.8 (`lemma_simulation_properties`), and Lemma 5.9 (`lemma_PDTwalkRelation_le`, `lemma_PDTwalkRelation_eq`). |
| `ResLinSim.lean` | Section 5.2 simulation probability bound Lemma 5.10 (`lemma_pdtSuccessProb`) and affine lifting extraction Lemma 5.11 (`lemma_assignment_extraction`). |
| `ResLinBound.lean` | Affine DAG restriction (`AffineDAG.restrictAffine`), Lemma 5.7 (`lemma_reduction_depth_gt`, `lemma_reduction_step`), and Theorem 5.2 (`thm_reslin_bound_bcn_block`, `thm_reslin_bound_bcn`). |
| `ResLinRandom.lean` | Theorem 5.1 (`thm_reslin_bound_random_graph_low`, `_mid`, `_high`) and Theorem 1.2 (`thm_ResLin_informal`). |
| `SubcubeCleanup.lean` | Section 6.1 `γ`-spread sets (`IsSpread`), `γ`-subcube-like rectangles (`IsSubcubeLikeRect`), partition trees (`SubcubeTree`), greedy density-restoration potential bound, and unconditional proof of Theorem 6.4 (`thm_ggjl_cleanup`, Göös–Ghoshal–Jain–Luo 2025 Theorem 29). |
| `RandCommBase.lean` | Coordinate-block encoding, general spread non-edge bound (`nonEdge_count_le_of_unfixed`), first-entry antichain (`firstEntryNodes`), and repaired Claims 6.5 (`claim_some_unfixed`) and 6.6 (`claim_all_fixed`) at `γ = 0.95`. |
| `RandCommCounterexamples.lean` | Compiling counterexamples at `γ = 0.9` refuting literal Claims 6.5 (`not_claim_some_unfixed_gamma_09`) and 6.6 (`not_claim_all_fixed_gamma_09`) even for symmetrically `s`-almost-complete graphs. |
| `RandComm.lean` | Repaired Theorem 6.2 (`thm_CC_lowerbound`, `thm_CC_lowerbound_ecomplexity`), one-sided counterexample (`badOneSidedGraph_comm_le`, `not_CC_lowerbound_one_sided`), Theorem 6.1 (`thm_rand_comm_lb`), and Theorem 1.3 (`thm_Comm_informal`). |
| `NonVacuity.lean` | Unconditional non-degenerate joint-hypothesis witnesses (`nonvacuity_cutting_planes_and_rand_comm`, `nonvacuity_reslin_bcn`). |

## Formalized Results

| Paper Item (Source Location) | Lean Declaration (`Papers.arxiv_2605_10941.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1.1 (`sec-introduction.tex:59`) | `thm_CP_informal` | A.a.s. unsat + `exp(Ω(N^(1/12)))` semantic CP length for `bCliqueCNF G` |
| Theorem 1.2 (`sec-introduction.tex:69`) | `thm_ResLin_informal` | A.a.s. unsat + `exp(Ω(N^η))` `Res(⊕)` size for depth `≤ m^(3/2 - ε)` |
| Theorem 1.3 (`sec-introduction.tex:83`) | `thm_Comm_informal` | A.a.s. unsat + `Ω(N^(17/240))` randomized comm. cost for `bCliqueCommRel G` |
| Proposition 2.3 (`sec-preliminaries.tex:91`) | `SemanticCPRefutation.exists_triangleDAG` | Semantic CP refutation to `TriangleDAG` |
| Proposition 2.4 (`sec-preliminaries.tex:97`) | `ResLinRefutation.exists_affineDAG` | `Res(⊕)` refutation to `AffineDAG` |
| Lemma 2.5 (`sec-preliminaries.tex:138, 163`) | `SemanticCPRefutation.exists_bClique_to_block`, `ResLinRefutation.exists_bClique_to_block`, `bCliqueComm_to_block` | Block restriction for CP, `Res(⊕)`, and public-coin communication |
| Lemma 3.2 (`sec-RandomGraph.tex:16`) | `lemma_probability_concentrates` | Proved directly for symmetric `IsSymAlmostComplete` |
| Lemma 3.4 (`sec-RandomGraph.tex:68`) | `lemma_neighbor_concentrates`, `not_lemma_neighbor_concentrates_delta_zero` | Sharp repair `0 < δ < 1`; see Formalization Notes |
| Theorem 4.1 (`sec-binCliqueDagCP.tex:8`) | `theorem_cutting_planes_bound` | Average-case exponential CP lower bound on `G(n, p, k)` |
| Theorem 4.2 (`sec-binCliqueDagCP.tex:33`) | `theorem_dense_dag_bound`, `not_dense_dag_bound_one_sided` | Sharp repair via `IsSymAlmostComplete`; see Formalization Notes |
| Lemma 4.3 (`sec-binCliqueDagCP.tex:128`) | `lemma_many_assigned` | Algorithm 1 fraction of assigned inputs |
| Claim 4.4 (`sec-binCliqueDagCP.tex:162`) | `claim_alg1_blockWidth_le_two_q` | Block-width upper bound for Algorithm 1 |
| Lemma 4.5 (`sec-binCliqueDagCP.tex:167`) | `lemma_few_assigned_per_node` | Per-node assignment bound via Kraft inequality |
| Theorem 5.1 (`sec-binCliqueResLin.tex:9`) | `thm_reslin_bound_random_graph_low`, `_mid`, `_high` | All three regimes `0 < γ < 1/2`, `1/2 ≤ γ < 1`, `γ ≥ 1` |
| Theorem 5.2 (`sec-binCliqueResLin.tex:34`) | `thm_reslin_bound_bcn_block`, `thm_reslin_bound_bcn` | Deterministic `Res(⊕)` size-depth tradeoff under BCN |
| Lemma 5.3 (`sec-binCliqueResLin.tex:86`) | `lemma_safeSystem_charactarisation` | Column-independence characterization of safe systems |
| Lemma 5.4 (`sec-binCliqueResLin.tex:93`) | `lemma_safe_dimension_bound` | Dimension/closure bound for block-safe subspaces |
| Lemma 5.5 (`sec-binCliqueResLin.tex:106`) | `lemma_rank_probability_relation` | `(3/4)^rank` satisfaction probability bound |
| Lemma 5.6 (`sec-binCliqueResLin.tex:115`) | `lemma_conditional_chernoff` | History-dependent binomial tail bound |
| Lemma 5.7 (`sec-binCliqueResLin.tex:133`) | `lemma_reduction_depth_gt`, `lemma_reduction_step` | Depth lower bound and single depth-reduction step |
| Lemma 5.8 (`sec-binCliqueResLin.tex:211`) | `lemma_simulation_properties` | Algorithm 3 invariants and chosen-vertex count bound |
| Lemma 5.9 (`sec-binCliqueResLin.tex:221`) | `lemma_PDTwalkRelation_le`, `lemma_PDTwalkRelation_eq` | Distribution domination between Algorithm 3 and product uniform |
| Lemma 5.10 (`sec-binCliqueResLin.tex:228`) | `lemma_pdtSuccessProb` | Clean leaf termination probability of Algorithm 3 |
| Lemma 5.11 (`sec-binCliqueResLin.tex:265`) | `lemma_assignment_extraction` | Safe closure and affine lifting map extraction |
| Theorem 6.1 (`sec-binCliqueRandComm.tex:3`) | `thm_rand_comm_lb` | Average-case randomized communication lower bound on `G(n, p, k)` |
| Theorem 6.2 (`sec-binCliqueRandComm.tex:19`) | `thm_CC_lowerbound`, `thm_CC_lowerbound_ecomplexity`, `not_CC_lowerbound_one_sided` | Sharp repair via `IsSymAlmostComplete` and `γ = 0.95`; see Formalization Notes |
| Theorem 6.4 (`sec-binCliqueRandComm.tex:46`) | `thm_ggjl_cleanup` | Proved unconditionally under standard Lean axioms |
| Claim 6.5 (`sec-binCliqueRandComm.tex:70`) | `claim_some_unfixed`, `not_claim_some_unfixed_gamma_09` | Sharp repair at `γ = 0.95`; see Formalization Notes |
| Claim 6.6 (`sec-binCliqueRandComm.tex:89`) | `claim_all_fixed`, `not_claim_all_fixed_gamma_09` | Sharp repair at `γ = 0.95`; see Formalization Notes |

## Formalization Notes

During formalization of `arXiv:2605.10941v1`, three subtle technical points in the intermediate
deterministic and concentration statements required sharp refinements to make the arguments
completely rigorous; all headline average-case results (Theorems 1.1, 1.2, 1.3, 4.1, 5.1, and 6.1)
hold verbatim with their stated consequences.

1. **Two-sided symmetry in Definition 3.1 (`sec-RandomGraph.tex:9-13`, `arXiv:2605.10941v1`):**
   Definition 3.1 bounds the number of non-neighbors `y_j` of `(i, x_i, y_i)` when fixing `x_j`,
   without simultaneously bounding the number of non-neighbors `x_j` when fixing `y_j`. Both
   Section 4 (Algorithm 1 / Kraft bound in Theorem 4.2, `sec-binCliqueDagCP.tex:33-37`)
   and Section 6 (Case analysis on Alice vs. Bob nodes in Theorem 6.2,
   `sec-binCliqueRandComm.tex:19-23`) invoke this density property symmetrically on both halves.
   - *Counterexamples to the literal one-sided statements:* On the graph family
     `Papers.arxiv_2605_10941.badOneSidedGraph h` (`k = 2^h + 1` blocks of size `2^(2h)` where
     `(i, x_i, y_i) ~ (j, x_j, y_j)` iff `i ≠ j ∧ y_i ≠ y_j`), literal one-sided
     `1`-almost-completeness holds (`badOneSidedGraph_isAlmostComplete`), yet:
     - `Papers.arxiv_2605_10941.not_dense_dag_bound_one_sided` constructs a small `TriangleDAG`
       refuting literal one-sided Theorem 4.2 at `h = 16`, `s = 1`;
     - `Papers.arxiv_2605_10941.badOneSidedGraph_comm_le` and
       `Papers.arxiv_2605_10941.not_CC_lowerbound_one_sided` construct a deterministic
       communication protocol of cost at most `5 * h + 2` (Bob sends a pigeonhole collision
       `(i, j, y_i)` and Alice sends `(x_i, x_j)`), refuting literal one-sided Theorem 6.2
       for every constant `c > 0`.
   - *Sharp repair:* Strengthening `IsAlmostComplete` to symmetric `s`-almost-completeness
     `Papers.arxiv_2605_10941.IsSymAlmostComplete` (bounding non-neighbors in both halves) holds
     with the same concentration proof in Lemma 3.2 (`lemma_probability_concentrates`), and yields
     `theorem_dense_dag_bound`, `theorem_cutting_planes_bound`, `thm_CP_informal`,
     `thm_CC_lowerbound`, `thm_rand_comm_lb`, and `thm_Comm_informal`.

2. **Boundary `δ = 0` in Lemma 3.4 (`sec-RandomGraph.tex:68-71`, `arXiv:2605.10941v1`):**
   Lemma 3.4 states the range `δ ∈ [0, 1)` for `p ≥ 1 - n^(-δ)` and `β ≥ √(18 log(kn) / n^(1-δ))`.
   At the endpoint `δ = 0`, `1 - n^0 = 0` allows arbitrarily sparse `p` (e.g., `p = 1/n`, `k = 2`,
   `R = n^0 = 1`), where a vertex's expected degree in the other block is `1` and the probability of
   having `(p, β, 1)`-bounded common neighborhoods tends to `0`.
   - *Counterexample:* `Papers.arxiv_2605_10941.not_lemma_neighbor_concentrates_delta_zero`
     proves that at `δ = 0`, `k = 2`, `p = 1 / 2^b`, the probability of
     `HasBoundedCommonNeighbors G p β 1` tends to `0` as `b → ∞`.
   - *Sharp repair:* Restricting to the open interval `0 < δ < 1` makes Lemma 3.4
     (`lemma_neighbor_concentrates`) hold unconditionally, and every application in Section 5
     (Theorem 5.1 and Theorem 1.2) already uses `δ > 0`.

3. **Spreadness parameter `γ = 0.9` in Claims 6.5 and 6.6 (`sec-binCliqueRandComm.tex:52, 70-109`, `arXiv:2605.10941v1`):**
   In the proof of Claim 6.5 (`sec-binCliqueRandComm.tex:80`) and Claim 6.6
   (`sec-binCliqueRandComm.tex:108`), `y_a` and `y_b` are both coordinates of Bob's input
   `y ~ Y_v`, which is `γ`-spread as a joint distribution rather than a product across blocks.
   Conditioning on `y_b` can reduce the conditional min-entropy of `y_a` from `γ log |Σ|` to
   `(2γ - 1) log |Σ|`; at `γ = 0.9`, `2γ - 1 = 0.8` gives `s / n^0.4` rather than `s / n^0.45`.
   - *Counterexamples at `γ = 0.9`:* Even for **symmetrically** `s`-almost-complete graphs:
     - `Papers.arxiv_2605_10941.not_claim_some_unfixed_gamma_09` exhibits a symmetrically
       `16`-almost-complete graph (`parityCounterexampleGraph`, `k = 2`, `h = 5`, `n = 1024`) and
       a `0.9`-subcube-like rectangle `X × Y` with `I = J = ∅` (`D = ∅`) on which every input is
       a non-edge (`Pr[non-edge | R] = 1 > 16 / 1024^0.45 = 1 / √2`);
     - `Papers.arxiv_2605_10941.not_claim_all_fixed_gamma_09` exhibits a symmetrically
       `1024`-almost-complete graph (`doubleParityGraph`, `k = 2`, `h = 12`, `n = 2^24`) and a
       valid `0.9`-subcube-like partition tree `T` rooted at `univ × univ` whose leaves with
       `{0, 1} ⊆ D_ℓ` are nonempty and consist exclusively of non-edges
       (`Pr[non-edge | {0, 1} ⊆ D_ℓ] = 1 > 1024 / (2^24)^0.45 = 2^(-0.8)`).
   - *Sharp repair:* Invoking Theorem 6.4 (`thm_ggjl_cleanup`, valid for any constant `γ < 1`) with
     `γ = 0.95` instead of `γ = 0.9` gives `2γ - 1 = 0.9`, yielding the exact bound
     `s / (2^(2h))^(γ - 1/2) = s / n^0.45` in both `claim_some_unfixed` and `claim_all_fixed`,
     and preserving Theorems 6.2, 6.1, and 1.3 with their exact stated exponents (`n^0.45`,
     `n^0.225`, `n^0.05`, and `N^(17/240) = N^Ω(1)`).
   - *Minor editorial notes:* In `sec-binCliqueRandComm.tex:67`, the prose temporarily reverses the
     words "safe" and "dangerous" relative to Claim 6.5 (which uses safe for
     `{a, b} ⊈ D_ℓ`); in `sec-binCliqueRandComm.tex:16`, instantiating Theorem 6.1 at
     `p = 1 - n^(-1/3)` and `k = n` (`N = n^2`) yields `Ω(n^(17/120)) = Ω(N^(17/240)) = N^Ω(1)`
     (the paper writes `Ω(n^0.22) = N^Ω(1)` in the informal remark, omitting the `n^0.05` factor
     from the first term inside the minimum; the asymptotic `N^Ω(1)` statement in Theorem 1.3 is
     unaffected).
