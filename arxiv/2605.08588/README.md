# Node-Weighted Triangles: Faster and Simpler (`arXiv:2605.08588`)

Lean 4 (`v4.36.0`) formalization of Shyan Akmal and Nick Fischer, *Node-Weighted Triangles: Faster
and Simpler* (`arXiv:2605.08588`, ICALP 2026), proving all combinatorial, asymptotic, and certified
Word-RAM results in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Node-Weighted Triangles: Faster and Simpler*
- **Author(s)**: Shyan Akmal, Nick Fischer
- **Copyright**: \Copyright{Shyan Akmal and Nick Fischer}
- **Source**: https://arxiv.org/abs/2605.08588 (`arXiv:2605.08588`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `Matrix.Mul`, `Finset`, `Fintype`, `Asymptotics.IsBigO`,
  `Real.rpow`, `Real.log`, `Nat.log`, `Nat.clog`.
- **`CslibFrontier`**: `CslibFrontier.Computability.WordRAM` (`Code`, `Program`, `Data`,
  `ExecWithin`, `WP`, `Fits`, `wram_exec`, `wram_simp`, `Signed.Encoding`, `CountingLoop`, `Call`)
  and `CslibFrontier.Algorithms.WordRAM.MergeSort`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_08588` and are exported via
`Papers/arxiv_2605_08588.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_08588.lean` | Root export module for the entire formalization. |
| `Defs.lean` | Node-weighted triangle / `Min-NWT` / subgraph-pattern definitions, `TripartiteGraph`, `IsMMMonotone` (Assumption 2), `HasMMExponentBound` / `mmExponent` (Remark), `zeroTriangleCount`. |
| `Combinatorics.lean` | Lemma 1 (`lem:one-weight-fix`), greedy weight-frequency partition, Theorem 1 (`thm:exact`) over any `[AddCommGroup W]` (`nwt_algorithm_correct`, `nwt_total_cost_le` `≤ 5 * MM(n)`), Footnote 1 (`nwt_unconditional_square_sizes`), and bit-scaling lemmas for `Min-NWT`. |
| `Counting.lean` | Section 4 Real Weights (`nwt_real_weights_correct`, `nwt_real_weights_cost_le`) and Counting Weighted Triangles (`counting_nwt_exact`, `counting_nwt_cost_le` `≤ 8 * MM(n)`, concrete 3-type `K₇` witness `counting_nwt_witness`). |
| `Extensions.lean` | Section 4 Larger Subgraph Patterns (`hasZeroWeightSubgraph_iff_blowup`, `pattern_nwt_cost_le`) and Sparse Graphs (`sparse_nwt_decomp`, `sparse_nwt_cost_le`, `sparse_nwt_exponent_bound`, `sparse_nwt_omega_two`). |
| `WordRAM/Callee.lean` | Certified Word-RAM callee interfaces (`SquareMMCallee`, `SquareIntMMCallee`, `RectMMCallee`, `TriCallee`) and concrete unconditional cubic witnesses (`naiveSquareMMCallee`, `naiveTriCallee`). |
| `WordRAM/Preprocess.lean` | Word-RAM input encoding (`encodeNWT`), signed-to-unsigned weight shifting (`ShiftWeights`), and merge-sort-based frequency grouping (`SortAndGroup`, `WeightGroups`). |
| `WordRAM/OneBlock.lean` | Word-RAM square-MM filtered-block subroutine (`OneBlock.code`, `OneBlock.exec` in `mm.time s + 100 * s^2`). |
| `WordRAM/OneWeightFixRect.lean` | Direct rectangular-MM Word-RAM implementation of Lemma 1 (`OneWeightFixRect.code`, `OneWeightFixRect.exec` in `rmm.time a b c + 50 * (a * b + b * c + a * c)`). |
| `WordRAM/TriBlock.lean` | Tripartite filtered graph construction (`tripartiteFilteredGraph`, `hasTriangle_tripartiteFilteredGraph_iff`), chunking bound (`ceilDiv_div_three_le_five`), register layout, and `s < 3` base-case routine (`bruteBlock`). |
| `WordRAM/TriBlockSub.lean` | Matrix initialization and tripartite adjacency/weight-filter materialization (`zeroMatBody`, `fillXY`, `fillXZ`, `fillYZ`). |
| `WordRAM/TriBlockExec.lean` | Certified Word-RAM reduction of a filtered block to unweighted triangle detection (`TriBlock.code`, `TriBlock.exec` in `125 * sup tri.time + 18000 * s^2`). |
| `WordRAM/BlockCallee.lean` | Unified `FilteredBlockCallee` interface bridging `OneBlock.toFilteredBlockCallee` (`SquareMMCallee`) and `TriBlock.toFilteredBlockCallee` (`TriCallee`). |
| `WordRAM/OneWeightFix.lean` | Unified Word-RAM Lemma 1 tiling `Y` and `Z` into `s × s` blocks (`OneWeightFix.code`, `OneWeightFix.exec`). |
| `WordRAM/ProcessWeightSub.lean` | Per-weight greedy-partition and two-pointer `Z`-matching subroutines (`ProcessWeight.code`, `exec_copySlice`, `exec_callOWF`, `exec_decJLoop`, `exec_matchZ`). |
| `WordRAM/ProcessWeight.lean` | Full per-weight execution theorem (`ProcessWeight.exec`) proving exactness and `O((n / f) * blk.time f + n * f)` time. |
| `WordRAM/ExactNWT.lean` | Full executable Word-RAM programs (`ExactNWT.program`, `ExactNWT.programBlock`) proving Theorem 1 (`theorem_exact_wordRAM` in `910 * mm.time n`), Footnote 1 (`theorem_exact_unconditional_wordRAM`), and concrete witness (`theorem_exact_naive_witness`). |
| `WordRAM/MinNWT.lean` | Full executable Word-RAM program (`MinNWT.program`) proving Corollary `Min-NWT` (`corollary_minNWT_wordRAM` in `3000 * mm.time n * (Nat.log 2 (2 * W) + 2)`) and concrete witness (`corollary_minNWT_naive_witness`). |
| `WordRAM/TriNWT.lean` | Full executable Word-RAM program (`TriNWT.program`) proving the Section 4 reduction to unweighted triangle detection (`theorem_tri_reduction_wordRAM` in `73100 * tri.time n`) and concrete witness (`theorem_tri_reduction_naive_witness`). |

## Source-to-Lean Correspondence

Every compiled definition, assumption, lemma, theorem, corollary, remark, and Section 4 extension
in `main.tex` is formalized 1:1 under
`namespace Papers.arxiv_2605_08588`:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2605_08588.*`) |
| :--- | :--- |
| **Theorem 1** (`thm:exact`, L334–337, L416–478): Exact `NWT` in `O(MM(n))` time | `nwt_algorithm_correct`, `nwt_total_cost_le` (`≤ 5 * MM n`), `ExactNWT.program`, `theorem_exact_wordRAM` (`910 * mm.time n`), `theorem_exact_naive_witness` |
| **Corollary** (L350–353): `Min-NWT` in `O(MM(n) · log W)` time | `isMinTriangleWeight_shifted_iff`, `minTruncWeight_step`, `isMinTriangleWeight_of_three_tests`, `MinNWT.program`, `corollary_minNWT_wordRAM` (`3000 * mm.time n * (Nat.log 2 (2 * W) + 2)`), `corollary_minNWT_naive_witness` |
| **Remark** (L355–363): Matrix multiplication exponent `ω` and `O(n^{ω+ε})` | `HasMMExponentBound`, `mmExponent`, `hasMMExponentBound_of_gt_mmExponent` |
| **Assumption 2** (`assumption:monotone`, L384–388): `MM(n)/n²` nondecreasing | `IsMMMonotone`, `isMMMonotone_iff_nat`, `IsMMMonotone.div_mul_le`, `IsMMMonotone.natDiv_mul_le`, `IsMMMonotone.sq_le`, `IsMMMonotone.mono` |
| **Footnote 1** (L386–387): `n^α (log n)^β` monotonicity & unconditional `∑ MM(n_i)` with `∑ n_i² ≤ O(n²)` | `rpow_mul_log_div_sq_mono`, `nwt_unconditional_square_sizes`, `theorem_exact_unconditional_wordRAM` |
| **Lemma 1** (`lem:one-weight-fix`, L405–412): Uniform-weight part `X` in `MM(|X|, |Y|, |Z|)` time | `TripartiteGraph.hasZeroTriangle_iff_filterYZ`, `TripartiteGraph.hasTriangle_iff_matrixMul`, `OneWeightFixRect.exec`, `OneWeightFix.exec` |
| **Section 4 — Reduction to Unweighted Triangle Detection** (L484–493): `NWT` in `O(Tri(n))` time | `tripartiteFilteredGraph`, `hasTriangle_tripartiteFilteredGraph_iff`, `TriBlock.exec`, `TriNWT.program`, `theorem_tri_reduction_wordRAM` (`73100 * tri.time n`), `theorem_tri_reduction_naive_witness` |
| **Section 4 — Real Weights** (L495–499): Algorithm applies unchanged over `ℝ` | `nwt_real_weights_correct`, `nwt_real_weights_cost_le` (instantiating general `[AddCommGroup W]` results) |
| **Section 4 — Counting Weighted Triangles** (L501–511): Exact 3-type counting in `O(MM(n))` time | `zeroTriangleCount_partition`, `countType1Alg_eq_three_mul`, `countType2Alg_eq_two_mul`, `countType3Alg_eq_six_mul`, `counting_nwt_exact`, `counting_nwt_cost_le` (`≤ 8 * MM n`), `counting_nwt_witness` |
| **Section 4 — Larger Subgraph Patterns** (L527–532): Node-weighted `H` (`k` vertices) in `O(n^{k mod 3} · MM(n^{⌊k/3⌋}))` | `tripartite_nwt_correct_and_cost`, `patternBlowupTripartite`, `hasZeroWeightSubgraph_iff_blowup`, `pattern_nwt_cost_le` |
| **Section 4 — Sparse Graphs** (L534–539): `m`-edge `NWT` in `O(m^{2ω/(ω+1)})` (and `O(m^{4/3})` when `ω = 2`) | `sparse_nwt_decomp`, `sparse_nwt_cost_le`, `sparse_nwt_exponent_bound`, `sparse_nwt_omega_two` |

## Concrete Unconditional Witnesses

To confirm joint satisfiability of all hypotheses and end-to-end executability of the Word-RAM
programs without any abstract oracle assumptions, the package proves concrete ground witnesses:

- `theorem_exact_naive_witness`: executes `ExactNWT.program naiveSquareMMCallee` on a concrete
  `K₃` instance with zero-sum node weights `(-1, 2, -1)`.
- `corollary_minNWT_naive_witness`: executes `MinNWT.program naiveSquareMMCallee` on both a
  weighted `K₄` instance with weights `(10, -3, -2, 1)` (returning `some (-4)`) and the edgeless
  graph `⊥` on `Fin 3` (returning `none`).
- `theorem_tri_reduction_naive_witness`: executes `TriNWT.program naiveTriCallee` on a concrete
  `K₃` instance with zero-sum node weights `(-1, 2, -1)`.
- `counting_nwt_witness`: evaluates the 3-type counting decomposition on a concrete 7-vertex graph
  containing triangles of all three weight-multiplicity types (distinct weights, two equal weights,
  and three zero weights).
