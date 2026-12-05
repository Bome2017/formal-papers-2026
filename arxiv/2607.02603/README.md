# Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs (`arXiv:2607.02603v1`)

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the mathematical definitions, lemmas, algorithms, and theorems in
*Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs* (`arXiv:2607.02603v1`).

All definitions, algebraic and probabilistic lemmas, deterministic and randomized batched
refinement results, and worst-case expected time and space complexity bounds from Sections 3–4 and
Appendix A are formally proved under standard Lean axioms. For Theorems 1 and 2 (`thm:rsc` and
`thm:batch-correct`), the formalization establishes both the per-iteration `≤ 10⁻⁹` error guarantee,
the sharp repaired overall error bounds across multi-step refinement and multi-batch execution, and
explicit 8-vertex counterexamples showing that the literal overall `≤ 10⁻⁹` bound does not hold
uniformly at `q = 64` (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs*
- **Author(s)**: Filippo Biondi, Mirco Tribastone, Max Tschaikowski
- **Copyright**: Copyright © 2026 Filippo Biondi, Mirco Tribastone, Max Tschaikowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02603 (`arXiv:2607.02603v1`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2607_02603` and are re-exported from
`Papers/arxiv_2607_02603.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2607_02603/Background.lean` | Definitions 1–4 (stable coloring, coarseness, coarsest stable coloring, quotient graph `def:qg`/`eq:sc`), quotient preservation, linear-algebraic invariance (`eq:inv`), and Footnote 1 (`A ↦ A + I`). |
| `Papers/arxiv_2607_02603/ModularRoots.lean` | Appendix Lemma 1 (`lem:group`: linear polynomial root count over `ZMod (2^q)`) and Appendix Lemma 2 (`eq:lemma:bound`: birthday lower bound `wp (2^q) k / (2^q)^k ≥ 0.60`). |
| `Papers/arxiv_2607_02603/RSC.lean` | Algorithm 1 (`alg:rsc`), rejection sampling equivalence, per-iteration error bound, sharp repaired Theorem 1 (`thm:rsc`), and `O(nm)` expected worst-case time / `O(m)` space complexity. |
| `Papers/arxiv_2607_02603/Counterexample.lean` | Explicit 8-vertex loopless counterexample (`counterexampleGraph`) disproving the literal overall `≤ 10⁻⁹` bound in Theorem 1 (`thm:rsc`) at `q = 64`. |
| `Papers/arxiv_2607_02603/Batching.lean` | Definition 5 (`def:inner-boundary`), `eq:batch-init`, `eq:merge`, deterministic and sharp repaired probabilistic Theorem 2 (`thm:batch-correct`) with single-batch counterexample, Algorithm 2 (`alg:rbsc`), and Theorem 3 (`thm:rbsc-complexity`, `O(n^2 m)` time / `O(m)` space). |
| `Papers/arxiv_2607_02603/Witnesses.lean` | Unconditional non-degenerate intended-domain joint non-vacuity witnesses for all main definitions, lemmas, and theorems. |

Upstream mathematical carriers reused directly:

- `Mathlib`: `Setoid`, `Quotient`, `Matrix`, `ZMod`, `PMF`, `Nat.descFactorial`, `Asymptotics.IsBigO`.
- `Cslib.Probability.PMF`: `uniformOfFintype`, `uniformOfFintype_apply`.
- `CslibFrontier.Foundations.Combinatorics.SetPartition.Basic`: `Cslib.SetPartition.blocks`,
  `instFiniteSetoid`, and block-count monotonicity lemmas.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinement`:
  `SimpleGraph.IsEquitablePartition`, `SimpleGraph.stableColoring`, and
  `SimpleGraph.isGreatest_ker_stableColoring` (bridged to unweighted adjacency matrices).
- `CslibFrontier.Probability.{Product,PMF.Uniform,PMF.Event,PMF.Expect,PMF.Bind,PMF.Map}`:
  finite product distributions `Cslib.Probability.PMF.pi`, uniform outer-measure identities,
  and expectation lemmas.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_02603` |
| :--- | :--- |
| Definition 1: Stable Coloring (`L148-155`) | `IsStableColoring`, `isStableColoring_iff`, `isStableColoring_adjMatrix_iff` |
| Definition 2: Coarseness (`L161-163`) | `IsCoarser`, `isCoarser_iff_forall_block` |
| Definition 3: Coarsest Stable Coloring (`L165-167`) | `IsCoarsestStableColoringRefining`, `IsCoarsestStableColoring`, `coarsestStableColoringRefining`, `coarsestStableColoring`, `coarsestStableColoring_adjMatrix_eq_ker_stableColoring` |
| Definition 4: Quotient Graph (`def:qg`, `eq:sc`, `L170-179`) | `quotientMatrix`, `mulVec_comp_quotientMatrix`, `isStableColoring_quotientMatrix_iff`, `isCoarsestStableColoring_quotientMatrix_iff` |
| Linear-Algebraic Characterization (`eq:inv`, `L181-193`) | `blockConstSubspace`, `isStableColoring_iff_mulVec_invariant_real`, `isStableColoring_iff_mulVec_invariant_zmod` |
| Footnote 1: Positive outdegree via `A + I` (`L333-335`) | `isStableColoring_add_one_iff` |
| Appendix Lemma 1 (`lem:group`, `L890-918`) | `card_linearPolyRoots_zmod`, `lemma_group` |
| Appendix Lemma 2: Birthday Paradox (`eq:lemma:bound`, `L921-964`) | `wp`, `lemma_birthday_bound`, `expected_rejection_draws_le_two` |
| Algorithm 1: RSC (`alg:rsc`, `L267-287`) | `refineStep`, `uniformBlockEmb`, `filter_uniform_injective_eq`, `rscPMF`, `mem_support_rscPMF_bounds` |
| Theorem 1: RSC (`thm:rsc`, `L289-297`, `L864-887`) | `rsc_single_step_stall_prob_le`, `thm_rsc_error_prob_le_sharp`, `thm_rsc_error_prob_le_ten_neg_nine_of_precision`, `thm_rsc_literal_counterexample`, `thm_rsc_expected_time_le`, `thm_rsc_expected_time_le_nm`, `thm_rsc_space_le` |
| Definition 5: Inner & Boundary Nodes (`def:inner-boundary`, `L325-338`) | `EdgePartition`, `innerNodes`, `boundaryNodes`, `pairwiseDisjoint_innerNodes` |
| Batch init & merge (`eq:batch-init`, `eq:merge`, `L356-384`) | `restrictMatrix`, `batchInitPartition`, `mergePartitions`, `mergePartitions_eq_iSup` |
| Theorem 2: Batched Correctness (`thm:batch-correct`, `L386-392`, `L966-982`) | `thm_batch_correct_deterministic`, `batchedRoundPMF`, `thm_batch_correct_prob_le_sharp`, `thm_batch_correct_prob_le_ten_neg_nine_of_precision`, `thm_batch_correct_literal_counterexample` |
| Algorithm 2: RBSC (`alg:rbsc`, `L432-465`) | `chunkEdgePartition`, `rbscExact`, `isStableColoring_rbscExact`, `isCoarsestStableColoring_rbscExact_of_singleBatch`, `rbscPMF` |
| Theorem 3: Complexity of RBSC (`thm:rbsc-complexity`, `L468-472`, `L983-984`) | `rbscExpectedTime`, `rbscSpace`, `thm_rbsc_expected_time_le`, `thm_rbsc_expected_time_le_n2m`, `thm_rbsc_space_le`, `thm_rsc_and_rbsc_isBigO` |

## Formalization Notes

1. **Overall vs. per-iteration error probability in Theorem 1 (`thm:rsc`, `main.tex:289-297`,
   `arXiv:2607.02603v1`) and Theorem 2 (`thm:batch-correct`, `main.tex:386-392`, `arXiv:2607.02603v1`)**:
   - The analysis in Appendix A (`main.tex:865-878`) rigorously proves that each individual
     refinement step on a non-stable partition fails to split with probability at most
     `ε = (5 / 3) * 2^(-q/2) ≤ 10⁻⁹` for `q ≥ 64` (as summarized in Section 5.1 (Experimental
     Set-up / Implementation), `main.tex:517`, which refers to Theorem 1 as "ensuring a
     per-iteration error probability below `10⁻⁹`").
   - However, the multi-iteration aggregation step in `main.tex:880-882` asserts
     `Pr(error | T = t) ≤ ε`, which does not hold in general because conditioning on early
     termination (`T = t` before reaching the coarsest stable coloring) forces an error to have
     occurred; instead, failure probabilities accumulate across refinement iterations.
   - **Counterexamples**: Under all stated hypotheses of Theorems 1 and 2 (`q = 64`, `n = 8 ≤ 2^32`,
     every row sum `≤ 2^32`, loopless, and every vertex having an outgoing edge per Footnote 1),
     the 8-vertex weighted graph `Papers.arxiv_2607_02603.counterexampleGraph` (a directed path
     `0 → 1 → ... → 6` with edge weight `2^32` feeding into a symmetric weight-`1` 2-cycle `6 ↔ 7`)
     undergoes five sequential refinement steps each stalling with exact probability `1 / (2^32 + 1)`,
     so Algorithm 1 and single-batch Algorithm 2 fail to return any stable coloring with probability
     strictly greater than `10⁻⁹` (`≈ 1.164 × 10⁻⁹`). These counterexamples are proved under
     standard Lean axioms in `Papers.arxiv_2607_02603.thm_rsc_literal_counterexample` and
     `Papers.arxiv_2607_02603.thm_batch_correct_literal_counterexample`.
   - **Sharp repairs**:
     - Per-iteration guarantee: `Papers.arxiv_2607_02603.rsc_single_step_stall_prob_le` proves
       the exact per-iteration failure bound `≤ (5 / 3) * 2^(-q/2) ≤ 10⁻⁹`.
     - Overall RSC bound: `Papers.arxiv_2607_02603.thm_rsc_error_prob_le_sharp` proves
       `Pr(H ≠ H*) ≤ 1 - (1 - ε)^(|H*| - |H₀|) ≤ (|H*| - |H₀|) * ε ≤ (n - 1) * 10⁻⁹`.
     - Overall batched bound: `Papers.arxiv_2607_02603.thm_batch_correct_prob_le_sharp` proves
       `Pr(H not stable) ≤ (∑_k (|V_k| - 1)) * ε ≤ (n - 1) * 10⁻⁹`, together with the unconditional
       deterministic correctness theorem `Papers.arxiv_2607_02603.thm_batch_correct_deterministic`.
     - Sufficient precision threshold: `Papers.arxiv_2607_02603.thm_rsc_error_prob_le_ten_neg_nine_of_precision`
       and `Papers.arxiv_2607_02603.thm_batch_correct_prob_le_ten_neg_nine_of_precision` show
       that the overall error probability is at most `10⁻⁹` whenever
       `(n - 1) * (5 / 3) * 2^(-q/2) ≤ 10⁻⁹`.
2. **Clarified hypotheses and scope**:
   - Appendix Lemma 1 (`lem:group`, `main.tex:890-892`) is proved for all `t : ℕ` (including
     `t = 0`, which arises in the proof of Theorem 1 when block-weight differences are odd) and for
     roots in `R^k` (`(ZMod (2^q))^k`, matching the proof in `main.tex:895-917`).
   - Following Footnote 1 (`main.tex:333-335`), batched refinement and RBSC take the standing
     positive-outdegree hypothesis `∀ i, ∃ j, A i j ≠ 0`, and `isStableColoring_add_one_iff`
     verifies that `A ↦ A + I` preserves the set of stable colorings.
   - Expected worst-case time complexity bounds are proved unconditionally
     (`thm_rsc_expected_time_le`, `thm_rbsc_expected_time_le`) and specialized to `O(nm)` and
     `O(n^2 m)` under the paper's presentation assumption `n ⌈log₂ n⌉ ≤ m` (`main.tex:886`) via
     `thm_rsc_expected_time_le_nm`, `thm_rbsc_expected_time_le_n2m`, and `thm_rsc_and_rbsc_isBigO`.
   - Section 5 (`main.tex:475-800`, GPU benchmarks) and Appendix B (`main.tex:987-996`, CUDA/C++
     implementation details) are empirical/engineering descriptions without formal theorem claims.
