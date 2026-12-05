# FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort on CPU (`arXiv:2605.10390`)

Lean 4 formalization of the data structures, algorithms (Algorithms 1–5), correctness
theorems, and analytical complexity, contention, memory, and bandwidth-efficiency bounds
in Michael Dang'ana's preprint *FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort
on CPU* (`arXiv:2605.10390`). All declarations reside in `namespace Papers.arxiv_2605_10390`
and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort on CPU*
- **Author(s)**: Michael Dang'ana
- **Copyright**: Copyright © 2026 Michael Dang'ana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10390 (`arXiv:2605.10390`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2605_10390.lean` — Top-level public re-export umbrella (`Papers.arxiv_2605_10390`).
- `Papers/arxiv_2605_10390/Defs.lean` — Key bit addressing (`pathDepth`, `keyBitMSB`,
  `keyPathMSB`, `bitReverse`), the sparse binary histogram trie (`FractalTrie`) with
  commutative/associative merge and cost-tracked RMW insertion (`insertPathM`), and
  computable pointer addressing (`CompactNode`, `nodeOrTuple`, `computableAddress`).
- `Papers/arxiv_2605_10390/HistogramOps.lean` — Batch construction invariants, Fractal RMW
  step count, Algorithms 1–4 correctness and round-trip lookup inversion, computable pointer
  injectivity and bit savings, non-degenerate joint witnesses, and compiling counterexamples
  for literal pseudocode discrepancies in Algorithms 1 and 2.
- `Papers/arxiv_2605_10390/Reconstruct.lean` — Literal Algorithm 5 (`reconstructAllLiteral`,
  lossless recovery, `treeWalkKey` sortedness, and counterexample to numeric sortedness)
  and repaired MSB-first Algorithm 5 (`reconstructAllMSB`, `buildMSBBinLayout`,
  `fractalSortCPUA`) with full permutation, sortedness, and exact loop-step theorems.
- `Papers/arxiv_2605_10390/Complexity.lean` — Probabilistic contention decay under
  `Cslib.BitString.uniformList`, counter width tapering, exact piecewise sparse histogram
  storage bounds, sublinear $o(n)$ asymptotic growth, register-packing complexity, unit
  throughput, working-memory reduction, and bandwidth efficiency $b_{\mathrm{eff}}$.

## Upstream Library Reuse

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret_bind`, `TimeM.time_bind`,
  `TimeM.time_tick`) for cost-tracked RMW insertion, trie lookups, and Algorithm 5 reconstruction.
- `CslibFrontier.Foundations.Data.BitString.List.Binary` and
  `CslibFrontier.Foundations.Data.BitString.Binary` (`lowBits`, `binaryValue`, `lsbValue`,
  `binaryValue_lt_two_pow`, `binaryValue_injective_of_length_eq`, `lsbValue_lowBits`,
  `lowBits_lsbValue`) for `bitReverse`, `keyPathMSB`, and `computableAddress`.
- `CslibFrontier.Probability.BitString` and `Cslib.Probability.PMF` (`uniformList`,
  `uniformList_take`, `uniformList_succ`, `PMF.uniformOfFintype`) for uniform contention decay.
- `CslibFrontier.Foundations.Data.Nat.Log` (`Nat.pow_clog_le_mul`) for depth-$\lceil \log_2 n \rceil$
  tapered-tree bit bounds.
- `Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.isLittleO_logb_id_atTop`),
  `Mathlib.Data.List.Sort`, and `Mathlib.Data.Nat.Log` for sorting specifications and
  sublinear asymptotic growth.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_10390` |
| :--- | :--- |
| §1, §3.1–§3.2 Sparse histogram trie & parallel merge (`main.tex:117, 167-174`) | `FractalTrie`, `FractalTrie.merge_comm`, `FractalTrie.merge_assoc`, `FractalTrie.insertPath_comm`, `FractalTrie.build_append`, `FractalTrie.build_perm`, `FractalTrie.countAt_build`, `FractalTrie.levelSum_build` |
| §3.2.1 Fractal RMW depth $L = \min(p, \lceil \log_2 n \rceil)$ (`main.tex:177`) | `pathDepth`, `FractalTrie.insertPathM`, `fractalRMW_time` |
| §3.2.1 Exponential contention decay $n / 2^l$ (`main.tex:181`) | `expectedContention`, `expectedContention_zero`, `expectedContention_succ`, `average_level_updates_eq_expectedContention`, `uniformList_prefix_prob`, `expected_node_updates_eq_expectedContention`, `expectedContention_le_one`, `expectedContention_lt_one_of_gt`, `expectedContention_lt_one_at_clog_of_not_pow`, `expectedContention_power_of_two_eq_one` |
| §3.4.1 Counter width tapering (`main.tex:191, 281, 306`) | `taperedWidth`, `taperedWidth_step`, `taperedWidth_at_leaf`, `sum_taperedWidth_path`, `sum_taperedWidth_full_tree`, `sum_taperedWidth_full_tree_lt`, `sum_taperedWidth_at_clog_lt_four_mul` |
| Algorithm 1 (`\label{counter_update}`, `main.tex:195-221`) | `addItemLiteral`, `addItemLiteral_double_count_counterexample`, `FractalTrie.insertPath`, `FractalTrie.isWellFormed_insertPath`, `FractalTrie.isWellFormed_build` |
| Algorithm 2 (`\label{alg:get_value}`, `main.tex:225-248`) | `ValTrie`, `getItemLiteral`, `getItemLiteral_counterexample`, `getItem`, `getItemM`, `getItemM_time_le`, `getItem_build_eq_mergeSort`, `trieSort`, `trieSort_eq_mergeSort`, `trieSort_perm`, `trieSort_sorted` |
| Algorithm 3 (`\label{alg:get_index}`, `main.tex:250-272`) | `getIndex`, `getIndexM`, `getIndexM_time_le`, `getIndex_build_eq_count_lt`, `getItem_getIndex_eq`, `getIndex_getItem_eq_of_nodup`, `histogramOps_nondegenerate_witness` |
| Algorithm 4 (`\label{alg:new_node_or_tuple}`, `main.tex:280-299`) | `CompactNode`, `nodeOrTuple`, `nodeOrTuple_counter`, `nodeOrTuple_isInline_iff`, `computableAddress`, `computableAddress_bounds`, `computableAddress_injective`, `computableAddress_lt_of_length_le`, `nodeBitWidth`, `computable_pointer_bit_savings` |
| §3.7.1 & Table 1 Complexity (`main.tex:304-336`) | `packedRegisterRatio_eq`, `parallelComplexity`, `parallelComplexity_eq`, `pathDepth_le_table1_bound` |
| §3.7.2 & §4.5 Sparse histogram storage & sublinear growth (`main.tex:308-318, 520`) | `activeAtLevel_le_two_pow`, `activeAtLevel_build_le_min`, `histogramStorageBound`, `histogramStorageBound_eq_min`, `leafStorageBits_le_bound`, `nodeCount_build_lt_two_pow`, `nodeCount_build_le_depth_mul`, `histogramMemory_logb_isLittleO`, `histogramMemory_clog_isLittleO` |
| Algorithm 5 (`\label{alg:reconstruct}`, `main.tex:339-370`) | `bitReverse`, `encodeKeyLiteral`, `decodeKeyLiteral`, `treeWalkKey`, `reconstructAllLiteral`, `reconstructAllLiteralM_time`, `decodeKeyLiteral_encodeKeyLiteral`, `reconstructAllLiteral_perm`, `reconstructAllLiteral_sorted_by_treeWalkKey`, `reconstructAllLiteral_not_sorted_counterexample`; repaired MSB-first `encodeKeyMSB`, `decodeKeyMSB`, `reconstructAllMSB`, `reconstructAllMSBM_time`, `reconstructAllMSB_perm`, `reconstructAllMSB_sorted`, `reconstructAllMSB_eq_mergeSort`, `buildMSBBinLayout`, `fractalSortCPUA`, `fractalSortCPUA_eq_mergeSort`, `reconstructAllMSB_nondegenerate_witness` |
| §4.3–§4.5 Unit throughput, working memory & Eq. (`\label{eq:beff}`, `main.tex:439, 493, 520-531`) | `unitThroughput`, `actualThroughput`, `bandwidthEfficiency`, `bandwidthEfficiency_time_invariant`, `bandwidthEfficiency_le_one`, `bandwidthEfficiency_multipass_le`, `bandwidthEfficiency_strictAnti_traffic`, `workingMemory_reduction_quarter` |

## Formalization Notes

During formalization of `arXiv:2605.10390` (`main.tex`),
several discrepancies between the prose specifications and literal pseudocode or boundary
statements were identified and resolved with explicit counterexamples and sharp repairs:

1. **Algorithm 1 new-node initialization (`\label{counter_update}`, `main.tex:195-221`):**
   In lines 208–218 of `main.tex`, when a child pointer is `null`, `AddItem` allocates the
   child via `NodeOrTuple(i, value[i])` (initializing its counter to `value[i]`) and then
   immediately recurses into `AddItem(child, p, i + 1, value)`, where line 206 adds
   `value[i + 1]` again. For a unit-weight insertion into an empty root, a newly created child
   receives counter `2` instead of `1`, breaking subtree-count conservation; lines 201–219
   also omit a base case stopping recursion at the path length. This behavior is witnessed by
   `Papers.arxiv_2605_10390.addItemLiteral_double_count_counterexample`. The repaired
   functional insertion `FractalTrie.insertPath` (and cost-tracked `FractalTrie.insertPathM`)
   initializes newly allocated nodes to `0` prior to incrementing and terminates at the path
   length, preserving exact prefix counts (`FractalTrie.countAt_build`) and subtree-sum
   well-formedness (`FractalTrie.isWellFormed_build`).

2. **Algorithm 2 branch condition and subtree counter (`\label{alg:get_value}`, `main.tex:227-248`):**
   Line 238 of `main.tex` tests `node.counter <= index`, branching left when true and branching
   right with `index - node.counter` when false. Comparing against the total subtree count
   `node.counter` rather than `node.left.counter`, together with the inverted inequality, causes
   a lookup at `index = 0` on the two-key histogram for `[0, 1]` to descend right and return `1`
   instead of `0` (and even when the root stores `left.counter = 1`, indices `0` and `1` are
   swapped). This is formally witnessed by `Papers.arxiv_2605_10390.getItemLiteral_counterexample`.
   The repaired lookup `getItem` (and `getItemM`) compares `idx < left.rootCount` as described
   in the prose at `main.tex:225`, recovering the exact `idx`-th element of `keys.mergeSort (· ≤ ·)`
   (`getItem_build_eq_mergeSort`, `trieSort_eq_mergeSort`) in at most `min d t.height` steps
   (`getItemM_time_le`).

3. **Algorithm 3 branch guard (`\label{alg:get_index}`, `main.tex:253-272`):**
   Line 264 of `main.tex` writes `if node.cnt <= targetIndex` without referencing `value` or
   binding `targetIndex`. Following the $O(p)$ prose specification at `main.tex:250`,
   `getIndex` (and `getIndexM`) descends the MSB-first trie along the bits of `key`,
   accumulating `left.rootCount` whenever descending right, which is proved to return the exact
   starting rank `(keys.filter (· < v)).length` (`getIndex_build_eq_count_lt`), invert `getItem`
   (`getItem_getIndex_eq`, `getIndex_getItem_eq_of_nodup`), and run in at most `p` steps
   (`getIndexM_time_le`).

4. **Algorithm 5 bit-slice ordering (`\label{alg:reconstruct}`, `main.tex:339-370`):**
   Lines 353–359 of `main.tex` place `BitReverse(b, l_n - l_b)` in the low bits `[0, l_n - l_b)`,
   `BitReverse(tree_off, l_b)` in `[l_n - l_b, l_n)`, and `trailing` in the high bits `[l_n, p)`.
   While this bit-packing is an exact bijection on $p$-bit keys
   (`decodeKeyLiteral_encodeKeyLiteral`, `reconstructAllLiteral_perm`), traversing bins
   `b = 0, ..., 2^(l_n - l_b) - 1` produces keys ordered by the bit-reversed composite key
   `treeWalkKey` (`reconstructAllLiteral_sorted_by_treeWalkKey`) rather than ascending numeric
   order: e.g., at `(p, l_n, l_b) = (2, 2, 0)` on `[0, 1, 2, 3]` literal Algorithm 5 outputs
   `[0, 2, 1, 3]`, and at `(p, l_n, l_b) = (4, 2, 1)` on `[4, 1]` it outputs `[4, 1]`
   (`reconstructAllLiteral_not_sorted_counterexample`). The sharp MSB-first repair
   (`encodeKeyMSB`, `decodeKeyMSB`, `reconstructAllMSB`, `fractalSortCPUA`) places bin bits
   in the top `l_n - l_b` positions and trailing bits in the lowest `p - l_n` positions,
   producing an exact sorted permutation equal to `keys.mergeSort (· ≤ ·)`
   (`reconstructAllMSB_eq_mergeSort`, `fractalSortCPUA_eq_mergeSort`) in
   `2 ^ (l_n - l_b) + n` loop steps (`reconstructAllMSBM_time`). In addition, the prose at
   `main.tex:340` writes $l_b = \log(n_{\mathrm{bins}})$ whereas Algorithm 5 line 349 defines
   $n_{\mathrm{bins}} = 2^{l_n - l_b}$ (so $\log_2(n_{\mathrm{bins}}) = l_n - l_b$); the
   formalization follows Algorithm 5 line 349.

5. **Contention threshold boundary at powers of two (§3.2.1, `main.tex:181`):**
   The prose states that at level $l \ge \lceil \log_2 n \rceil$, expected contention $n / 2^l$
   "falls below one". For every power of two $n = 2^k$ at $l = \lceil \log_2 n \rceil = k$,
   expected contention is exactly `1` rather than strictly less than `1`
   (`expectedContention_power_of_two_eq_one`). The sharp bounds proved are
   `expectedContention n l ≤ 1` for all `l ≥ Nat.clog 2 n` (`expectedContention_le_one`),
   and strict `< 1` for `l > Nat.clog 2 n` (`expectedContention_lt_one_of_gt`) or whenever `n`
   is not a power of two (`expectedContention_lt_one_at_clog_of_not_pow`).

6. **Empirical benchmark scope (§4.1–§4.5):**
   Hardware execution-time and cache-measurement plots on Intel CPUs (§4.1–§4.5) are empirical
   benchmark results outside pure mathematical proof scope; the analytical definitions and
   inequalities introduced in §4 (`unitThroughput`, `actualThroughput`, `bandwidthEfficiency`,
   working-memory ratio `9n` vs. `12n`, and $o(n)$ histogram scaling) are formalized in
   `Complexity.lean`.
