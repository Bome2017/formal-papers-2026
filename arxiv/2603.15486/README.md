# Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs (`arXiv:2603.15486`)

Lean 4 (`v4.36.0`) formalization of the data layout, SWAR bitwise primitives, bucket placement
policies, parallel lock-free algorithms, concurrency invariants, and false positive rate (FPR)
analysis of *Cuckoo-GPU* (`arXiv:2603.15486`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs*
- **Author(s)**: Tim Dortmann, Markus Vieth, Bertil Schmidt
- **Copyright**: Copyright © 2026 Tim Dortmann, Markus Vieth, Bertil Schmidt (`\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2603.15486 (`arXiv:2603.15486`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

`arXiv:2603.15486` is a GPU data-structures and parallel-algorithms paper. Sections 5 and 6
present empirical hardware benchmarks on NVIDIA GH200 (HBM3), RTX PRO 6000 Blackwell (GDDR7),
and Intel Xeon systems (including a T2T-CHM13 human-genome 31-mer throughput study), which are
experimental measurements rather than formal mathematical claims.

This formalization covers all algorithmic, algebraic, bit-level, concurrent, and probabilistic
components defined in Sections 1, 2.1, and 4 of `main.tex`
inside `namespace Papers.arxiv_2603_15486`, building directly on canonical upstream types from
`CslibFrontier` and `Mathlib`.

## Module Structure

| Module | Paper Sections (`main.tex`) | Key Formalized Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2603_15486.Defs` | §§2.1, 4.2, 4.3, 4.6.2 (`169-179, 253-280, 501-522`) | `LayoutParams` (`fig2Layout`, `evalLayout`), bitwise `extractTag`/`replaceTag`/`broadcastTag`, `wordEquivLanes`, `slotEquiv`, `bucketEquivSlots`, `splitHash64Equiv`, `BucketPolicy`, `xorPolicy`, `xor_closed_iff_isPowTwo`, `ChoiceTag`, `offsetPolicy`, `powTwo_overprovisioning` |
| `Papers.arxiv_2603_15486.SWAR` | §§4.3–4.5, Algs. 1–3 (`286, 348-367, 404-427, 457-480`) | Mycroft `zeroMask`, `hasZeroSegment`, `ctzOpt`, `findFirstSetLane`, exactness despite upper-lane borrow propagation (`zeroMask_eq_zero_iff`, `findFirstSetLane_zeroMask_eq_some_iff`, `findFirstSetLane_xor_broadcast_eq_some_iff`, `zeroMask_borrow_artifact_example`), `wrapScanEquiv`, `alignedVectorScan_bijective`, `findInBucket_eq_true_iff` |
| `Papers.arxiv_2603_15486.Operations` | §§1, 2.1, 4.3–4.6.1 (`109-110, 181-188, 297-368, 389-499`) | `filterItemMultiset`, Algorithm 1 (`tryInsertBucket_spec`, `insertDFS_conservation`), Algorithm 2 (`containsKey_eq_true_iff`), Algorithm 3 (`tryRemoveBucket_spec`, `removeKey_spec`, `removeKey_preserves_colliding_key`, `false_deletion_hazard`), BFS two-step relocation (`bfsTwoStep_safety`, `bfsLookaheadInsert_spec`), `replayOps_noFalseNegatives` (`Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`), `hierarchicalOccupancyDelta_eq_card` |
| `Papers.arxiv_2603_15486.Concurrency` | §§1, 4.1, 4.3–4.6.1 (`71, 250, 358, 385, 438, 470, 492-495`) | `atomicCAS`, `cuckooProgressSystem` (`Cslib.Distributed.ConcurrentObjects.ProgressSystem`), `cuckooProgressSystem_isLockFree`, `cuckooProgressSystem_isObstructionFree`, `cuckooProgressSystem_multiset_conservation`, `bfsConcurrentRollback_safety`, `concurrent_query_false_negative_hazard` |
| `Papers.arxiv_2603_15486.FPR` | §§1, 2.1, 4.6.2, 5.3 (`190-198, 522, 657-662`) | `cuckooFPR` (Eq. 4), monotonicity/antitonicity (`cuckooFPR_strictAnti_fpBits`, `cuckooFPR_strictMono_bucketSize`, `cuckooFPR_gpu_gt_cpu`), linear upper bound (`cuckooFPR_le_linear_bound`), 1-bit choice-bit trade-off (`cuckooFPR_choiceBit_tradeoff`), `iid_uniform_collision_prob`, `pairwiseIndependent_xor_fpr_le`, `pairwiseIndependent_offset_fpr_le`, `exists_pairwiseIndependent_cuckooHash` |
| `Papers.arxiv_2603_15486.Witnesses` | §§4.2, 4.6, 5 | Unconditional non-degenerate intended-domain witnesses (`nonvacuity_xor_and_offset_policies`, `dfs_vs_bfs_depth_separation`, `nonvacuity_replayOps_amq`, `nonvacuity_lockFree_concurrent`, `nonvacuity_fpr_and_pairwiseHash`) |
| `Papers.arxiv_2603_15486` | All | Umbrella re-export module |

## Upstream Declarations Reused

- `CslibFrontier.DataStructure.ApproximateMembership.Spec`: `Op`, `Result`, `Label`, `stepSet`,
  `activeSet`, `activeSetFrom`, `ValidOp`, `ValidOpSeq`, `ValidOpSeqFrom`, `NoFalseNegatives`.
- `CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress`: `ProgressSystem`,
  `StepLabel`, `ProgressSystem.IsLockFree`, `ProgressSystem.IsObstructionFree`,
  `ProgressSystem.Reachable`, `ProgressSystem.InfiniteExec.eventually_isExec_of_no_completion`,
  `ProgressSystem.IsLockFree.isObstructionFree`.
- `CslibFrontier.Probability.IID` & `CslibFrontier.Probability.PMF.Uniform` / `Event`:
  `Cslib.Probability.PMF.iid`, `iid_uniformOfFintype`, `toOuterMeasure_uniformOfFintype_toReal`,
  `toOuterMeasure_toReal_add_compl`.
- `CslibFrontier.Probability.PairwiseIndependentHash`,
  `CslibFrontier.Probability.BitString.AffineHash`, and
  `CslibFrontier.Foundations.Data.BitString.BitVec`:
  `Cslib.Probability.IsPairwiseIndependentHash`, `Cslib.BitString.LinearHash.affineHash`,
  `Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash`, `Cslib.BitString.equivBitVec`.

## Modeling & Scope Notes

- **Vectorized load alignment precondition (Algorithm 2 `Find`, `main.tex:404-427`)**:
  Algorithm 2 aligns its starting word index via `AlignDown(start, loadWidthWords)` and steps
  around the bucket modulo `wordsPerBucket` in increments of `loadWidthWords`. For every loaded
  vector chunk `[idx, idx + loadWidthWords)` to remain within `[0, wordsPerBucket)` without
  straddling the bucket boundary and to cover every word exactly once, the formalization states
  the exact divisibility condition `0 < loadWidth` and `loadWidth ∣ p.wordsPerBucket`
  (`alignedChunkStart_add_lt`, `alignedVectorScan_bijective`, `findInBucket_eq_true_iff`), which
  is satisfied by Cuckoo-GPU's 64-, 128-, and 256-bit loads on 4-word buckets.
- **SWAR upper-lane borrow propagation (`main.tex:286, 353, 464`)**:
  In Mycroft's SWAR zero-lane formula `(w - L) &&& ~~~w &&& H`, a zero lane borrows from the
  next higher lane, which can set the MSB of an adjacent lane whose value is `1` (demonstrated on
  `w = 0x0100#64` in `zeroMask_borrow_artifact_example`). Our proofs (`ctzOpt_zeroMask_eq_some`,
  `findFirstSetLane_zeroMask_eq_some_iff`) establish that the least-significant set bit still
  identifies the exact smallest zero lane, explaining why Algorithms 1 and 3 use `FindFirstSet`
  and recompute `ZeroMask` after reloading on CAS failure.
- **DFS CAS loop reload convention (Algorithm 1, `main.tex:328-332`)**:
  In the pseudocode of Algorithm 1's Phase 2 eviction loop, `AtomicCAS(&buckets[b][wordIdx],
  word, desired)` follows CUDA/C++ `compare_exchange` semantics where `word` is updated to the
  current memory value on failure (written explicitly as a reload in `TryInsert` at
  `main.tex:362` and `TryRemove` at `main.tex:475`). The sequential `evictLoopDFS` also returns
  `.success` directly if the randomly chosen slot happens to be `0` (`EMPTY`).
- **Concurrent query and false-deletion caveats (`main.tex:188, 385`)**:
  Section 4.4 notes that non-atomic vectorized loads cannot safely execute concurrently with
  insertions or deletions without risking torn reads; `concurrent_query_false_negative_hazard`
  constructs an explicit interleaved execution witnessing a false negative under concurrent
  relocation. Similarly, Section 2.1 notes false deletions on colliding non-member keys;
  `removeKey_preserves_colliding_key` proves collision-safe deletion for present keys while
  `false_deletion_hazard` demonstrates the non-member collision hazard.
- **Empirical evaluation sections (Sections 5–6, `main.tex:542-812`)**:
  Hardware throughput measurements, empirical FPR plots, eviction percentile histograms, and the
  T2T-CHM13 31-mer case study are experimental benchmarks and are not formalized as mathematical
  theorems, while the theoretical bucket-size FPR relationship cited in Section 5.3
  (`main.tex:660-661`) is proved as `cuckooFPR_gpu_gt_cpu`.
