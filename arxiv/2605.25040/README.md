# CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64

Lean 4 formalization of the mathematical foundations, algorithms, correctness proofs, and
complexity analysis of Vasiliy S. Shlyk, *"CAFS: A Cache-Aware Frequency Sort for Low-Cardinality
Integer Data on x86-64"* (`arXiv:2605.25040v1`, May 2026).

Every mathematical definition, algorithm (Algorithms 1–4), probabilistic overflow model, exact
cache-sizing calculation, functional correctness theorem, and branch-wise time/space complexity
bound from Sections 2–4 and Section 7.4 (Limitations) of the preprint is formalized and proved
without `sorry` under standard Lean axioms. Empirical x86-64 hardware measurements, implementation
notes, and benchmark plots in Sections 5–7 (outside the deterministic hash collision property in
Section 7.4) and Section 8 are outside the scope of formal proof.

## Source & Attribution

- **Title**: *CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64*
- **Author(s)**: Vasiliy S. Shlyk
- **Copyright**: Copyright © 2026 Vasiliy S. Shlyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25040v1 (`arXiv:2605.25040v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2605_25040` and are re-exported by
`Papers/arxiv_2605_25040.lean`:

| Module | Scope |
| :--- | :--- |
| `ProblemSetting.lean` | Cardinality $K$, sorted index-permutation spec (§3.1), Shannon entropy & unused-bit gap (§3.2), comparison-sort lower bound, entropy bin (Equation (2)), speedup (Equation (3)). |
| `BucketHash.lean` | Cache-line bucket layout ($C = 4, 8$), Fibonacci multiplicative hash (Equation (4)), preimage equipartition & adversarial collisions (§7.4), AVX2/BMI1 `simdEqMask`/`tzcnt` semantics, Algorithm 1, Poisson($\lambda = 0.5$) overflow & full-bucket probability bounds. |
| `RadixSort.lean` | 8-pass LSD byte radix sort on `(UInt64 × ℕ)` pairs, counting-sort stability bridge, correctness, and exact $8(K' + 256)$ `TimeM ℕ` step bound. |
| `Chao1.lean` | Strided sampling ($s = 1024$), 4096-slot linear-probing `FreqSet` (40 KB), smoothed vs. bias-corrected Chao1 (Equation (5), Algorithm 2), saturation fallback, and frequency-spectrum invariants. |
| `Algorithm.lean` | Early-exit monotonicity scan, adaptive table sizing (Equation (6) & L1d/L2/L3/DRAM examples), RLE, `TinyCount`, main-loop frequency-conservation invariant & 32-bit counter bound, Algorithm 4 (reconstruction), Algorithm 3 (dispatcher), and end-to-end correctness of `cafsSort`. |
| `Complexity.lean` | `TimeM ℕ` cost instrumentation of the full CAFS pipeline, literal Equation (1) decomposition, branch-wise time bounds (Equations (7)–(10)), unconditional $O(N \log N)$ worst-case bound, memory footprint bound, and concrete non-degenerate witnesses. |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2605_25040` |
| :--- | :--- |
| §3.1 sorting permutation (`main.tex:153`) | `cardinality`, `IsSortedPerm`, `isSortedPerm_iff`, `exists_sortedPerm_uint64`, `cafsSort_exists_sortedPerm` |
| §3.2 entropy & lower bound (`main.tex:157-160`) | `uniformKeyEntropy_eq_logb`, `unusedBitGap`, `unusedBitGap_eq`, `unusedBitGap_strictAnti`, `comparisonSort_lowerBound` |
| Eq. (1) (`main.tex:163`) | `cafsMainPathM_cost_decomposition` |
| Eq. (2) (`main.tex:172-175`) | `entropyBin`, `entropyBin_eq_iff`, `entropyBin_of_pow23_interval`, `entropyBin_pow23_counterexample` |
| Eq. (3) (`main.tex:182`) | `speedup`, `speedup_eq`, `one_lt_speedup_iff` |
| Bucket layout (`main.tex:209-215`) | `bucket64_cacheLine_layout`, `bucket32_cacheLine_layout` |
| Algorithm 1 (`main.tex:223-244`) | `simdEqMask`, `tzcnt`, `tzcnt_simdEqMask_spec`, `Bucket.update`, `Bucket.update_spec`, `Bucket.update_wellFormed` |
| Eq. (4) & §7.4 collisions (`main.tex:255, 783`) | `fastHash`, `mul_invGoldenRatio_bijective`, `fastHash_preimage_card`, `exists_five_colliding_keys` |
| Poisson($\lambda = 0.5$) bounds (`main.tex:253, 369`) | `poissonOverflowProb_eq`, `poissonOverflowProb_bounds`, `poissonFullBucketProb_eq`, `poissonFullBucketProb_bounds` |
| Eq. (5) & Algorithm 2 (`main.tex:267-302`) | `freqSet_memory_bytes`, `chao1SmoothedReal`, `chao1SmoothedReal_eq`, `chao1BiasCorrectedReal`, `chao1BiasCorrectedReal_eq`, `chao1SmoothedNat`, `chao1SmoothedNat_eq`, `chao1_smoothed_sub_biasCorrected`, `chao1Estimate`, `chao1Estimate_u_le_cardinality`, `chao1Estimate_u_le_kHat`, `chao1Estimate_saturated_fallback` |
| Algorithm 3 & Table 2 (`main.tex:312-347`) | `isMonotone_iff`, `dispatcher_tiny_guard_equiv`, `cafsSort`, `cafsSort_correct` |
| `TinyCount` & RLE (`main.tex:351-355`) | `tinyCount_isSome_iff`, `tinyCount_correct`, `rleEncode_length_eq_cardinality_of_nodup_keys` |
| Eq. (6) & cache examples (`main.tex:366-378`) | `tableLogM`, `tableSize`, `eight_le_tableSize`, `tableSize_lt_half_N`, `tableSize_cache_examples`, `bucketTableBytes`, `bucketTableBytes_eq`, `bucketTableBytes_le` |
| Algorithm 4 & radix tail (`main.tex:382-406`) | `runMainLoop_invariant`, `runMainLoop_counter_bound`, `densePairs_spec`, `radixSortPairs_perm`, `radixSortPairs_sorted`, `radixSortPairsM_time`, `reconstruct_correct` |
| Eqs. (7)–(10) (`main.tex:426-431`) | `tinyCountM_time_le`, `cafsMainPathM_comp_time_le`, `cafsMainPathM_comp_time_le_of_no_spill`, `cafsMainPathM_radix_time_le`, `cafsMainPathM_radix_time_le_of_no_spill`, `cafsSortM_fallback_time_le`, `cafsSortM_worst_case_time_le` |

## Upstream Library Reuse

- **`Cslib.Algorithms.Lean.TimeM`**: exact step-counting monad (`TimeM`, `tick`, `⟪·⟫`) for all
  instrumented CAFS stages.
- **`Cslib.Algorithms.Lean.MergeSort.MergeSort`**: comparison sort (`mergeSort`, `mergeSort_sorted`,
  `mergeSort_perm`, `mergeSort_time`) backing `compSortUInt64M` and `compSortPairsM`.
- **`Cslib.Algorithms.Lean.Query.Sort.LowerBound`**: $\Omega(N \log N)$ comparison-sort lower
  bound (`Cslib.Query.IsSort.lowerBound_infinite`).
- **`Cslib.Probability.PMF` & `CslibFrontier.Probability.Entropy`**: uniform distribution and
  Shannon entropy (`uniformOfFintype`, `entropy`) for Section 3.2.
- **`CslibFrontier.Algorithms.Sorting.Counting`**: stable counting-sort index specification
  (`Cslib.Algorithms.CountingSort.position`) bridged by `countingPass_getElem_position`.
- **`Mathlib.Probability.Distributions.Poisson.Basic`**: `ProbabilityTheory.poissonMeasure` for
  the exact Poisson($\lambda = 0.5$) bucket overflow and occupancy bounds.

## Formalization Notes

During formalization of `arXiv:2605.25040v1`, two minor discrepancies in explanatory prose
statements were identified and clarified with compiling Lean counterexamples and sharp statements
under standard Lean axioms:

1. **Entropy bin upper endpoint (`main.tex:175`, `arXiv:2605.25040v1`)**:
   Following Equation (2), $H_{\mathrm{bin}} = \lfloor \log_2 K \rfloor$, the prose
   at `main.tex:175` writes *"up to bin 24 for $[2^{23}, 2^{24})$"*. Under
   `entropyBin K = Nat.log 2 K`, every integer $K \in [2^{23}, 2^{24})$ maps to bin `23`, while
   bin `24` corresponds to $[2^{24}, 2^{25})$. Both the counterexample at $K = 2^{23}$
   (`Papers.arxiv_2605_25040.entropyBin_pow23_counterexample`) and the exact interval
   characterization (`Papers.arxiv_2605_25040.entropyBin_of_pow23_interval`,
   `Papers.arxiv_2605_25040.entropyBin_eq_iff`) are proved in `ProblemSetting.lean`.

2. **Dense pair count bound in terms of $\hat{K}$ vs. $K$ (`main.tex:380`, `arXiv:2605.25040v1`)**:
   The prose at `main.tex:380` describes the combined dense pair list after folding the spill
   buffer as having size $K' \le \hat{K} + |\mathrm{spill\ folded}|$ (whereas the memory-complexity
   paragraph at `main.tex:431` writes $K' \le K + |\mathrm{spill\ folded}|$). Because Chao1 can
   underestimate $K$ when rare keys are missed by strided sampling, unsampled keys can still be
   absorbed into non-full hash buckets without spilling, yielding
   $K' = K > \hat{K} + |\mathrm{spill\ folded}|$. The concrete 2048-element witness
   `Papers.arxiv_2605_25040.underestimatedArray` satisfies all standing conditions for entering
   the main CAFS path ($N = 2048$, unsorted, $\hat{K} = u = 9 > 8$, $2\hat{K} \le N$), produces
   zero spills, and achieves $K' = 10 > 9 + 0 = \hat{K} + |\mathrm{spill\ folded}|$
   (`Papers.arxiv_2605_25040.densePairs_exceeds_kHat_add_spill_counterexample`). The sharp bound
   is exact equality $K' = K$ (`Papers.arxiv_2605_25040.densePairs_spec`), confirming the
   $K' \le K + |\mathrm{spill\ folded}|$ bound at `main.tex:431`.

## Modeling Scope

- **Spill term in Equations (8)–(9) (`main.tex:205, 427-428, 783`, §7.4)**:
  Because `fastHash` is deterministic, adversarial key sets can collide in one bucket
  (`Papers.arxiv_2605_25040.exists_five_colliding_keys`), incurring $O(S \log S)$ spill-sorting
  work (acknowledged in `main.tex:205, 783`). We prove the exact parameterized bounds
  $O(N + S \log S + K \log K)$ (`cafsMainPathM_comp_time_le`) and
  $O(N + S \log S + 8 K)$ (`cafsMainPathM_radix_time_le`), their zero-spill specializations
  matching Equations (8)–(9)
  (`cafsMainPathM_comp_time_le_of_no_spill`, `cafsMainPathM_radix_time_le_of_no_spill`), and the
  unconditional $O(N \log N)$ worst-case bound enforced by the $|\mathrm{spill}| > N / 2$ safety
  guard (`cafsMainPathM_worst_case_time_le`, `cafsSortM_worst_case_time_le`).
- **32-bit lane counters (`main.tex:209`)**:
  Bucket counters are modeled over exact `ℕ`, paired with
  `Papers.arxiv_2605_25040.runMainLoop_counter_bound` proving every lane counter is at most $N$
  (hence wraparound-free in `uint32_t` for all $N < 2^{32}$).
- **SIMD bit-level specification (`main.tex:223-244`)**:
  The AVX2/BMI1 instructions `_mm256_cmpeq_epi64`, `_mm256_movemask_pd`, and `_tzcnt_u32` are
  modeled at the bitmask level via `simdEqMask` and `tzcnt`, proving exact correctness of
  zero-initialized Algorithm 1 for all 64-bit keys including `0`.
