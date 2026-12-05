# High Probability Work Efficient Parallel Algorithms (`arXiv:2603.00898`)

Lean 4 (`v4.36.0`) formalization of Chase Hutton and Adam Melrod, *High Probability Work Efficient
Parallel Algorithms* (`arXiv:2603.00898`). Every compiled definition, lemma, theorem, corollary,
algorithm, and graph application in `main.tex` is formalized in
`namespace Papers.arxiv_2603_00898` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *High Probability Work Efficient Parallel Algorithms*
- **Author(s)**: Chase Hutton, Adam Melrod
- **Copyright**: Copyright © 2026 Chase Hutton, Adam Melrod (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00898 (`arXiv:2603.00898`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2603_00898` | Public umbrella re-exporting all 13 submodules |
| `Papers.arxiv_2603_00898.WorkDepth` | Fork-join `WorkDepth`, `ParResult`, `RandParAlg`, parallel array primitives, `IsSemisorted` |
| `Papers.arxiv_2603_00898.Concentration` | Theorems 2.1–2.4 (Chernoff, geometric sums, weighted geometric sums, McDiarmid) |
| `Papers.arxiv_2603_00898.TabulationCore` | 2-universal Carter–Wegman hashing, simple tabulation hashing, `𝔽₂` max-load bound |
| `Papers.arxiv_2603_00898.TabulationCond` | Coordinate-slice seed splitting and conditional Chernoff/Hoeffding inequalities |
| `Papers.arxiv_2603_00898.TabulationHashing` | Theorem 2.5 Part 1: Pătrașcu–Thorup small-`δ`, large-`δ`, and fixed-bin bounds |
| `Papers.arxiv_2603_00898.TabulationManyBalls` | Theorem 2.5 Part 2: Pătrașcu–Thorup many-balls concentration (`m ≤ n^{1 - 1/(2c)}`) |
| `Papers.arxiv_2603_00898.Placement` | Section 2.4 parallel placement process, Lemma 2.1, Corollary 2.1 |
| `Papers.arxiv_2603_00898.SemisortCore` | Bernoulli sampling, GSSB allocation `allocFun`, Lemmas 3.1–3.3 |
| `Papers.arxiv_2603_00898.SemisortLight` | Light-bucket bounds, local semisort work/attempts, restart probabilities (Lemmas 3.4–3.6) |
| `Papers.arxiv_2603_00898.Semisort` | Algorithm 1 (`parallelSemisortAlg`) and Theorem 3.1 (`parallel_semisort_whp`) |
| `Papers.arxiv_2603_00898.CountingSort` | Corollary 3.1: unstable parallel integer counting sort via semisort |
| `Papers.arxiv_2603_00898.CulledPartition` | Definition 4.1, Stage I/II culling & partitioning, Lemmas 4.1–4.3, Theorem 4.1, §4.3.3 |
| `Papers.arxiv_2603_00898.GraphAlgorithms` | §2.5 palette sampling & Luby MIS recall, §4.2.1 `(Δ+1)`-coloring, §4.2.2 MIS |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_00898.*`) |
| :--- | :--- |
| §2.1 Work-depth model & primitives (L213–248) | `WorkDepth`, `ParResult`, `RandParAlg`, `parScan`, `parReduce`, `parFilter`, `parPartition`, `parMergeSort`, `parCountingSort`, `parRadixSort`, `IsSemisorted` |
| Theorem 2.1 (`thm:chernoff`, L258–263) | `chernoff_upper_tail`, `chernoff_lower_tail`, `chernoff_upper_tail_pmf`, `chernoff_lower_tail_pmf`, `binomial_upper_tail`, `binomial_lower_tail` |
| Theorem 2.2 (`thm:geom-concentration`, L268–275) | `sum_shiftedGeometric_tail`, `binomial_lt_le_exp_geom` |
| Theorem 2.3 (`thm:weighted-geom`, L292–306) | `weighted_shiftedGeometric_tail`, `weighted_subgeom_tail` |
| Definition (Lipschitz property, L335–339) | `HasLipschitzProperty` |
| Theorem 2.4 (`thm:mobd`, L341–344) | `mcdiarmid_bounded_differences` |
| §2.3.1 Universal hashing (L352–354) | `twoUniversal_collision_prob_le_half`, `exists_twoUniversalHash_fin` |
| Theorem 2.5 (`thm:tab-chernoff`, L368–380) | `patrascu_thorup_small_delta` (`eq:tab-pt-1`), `patrascu_thorup_large_delta` (`eq:tab-pt-2`), `patrascu_thorup_fixed_bin`, `patrascu_thorup_many_balls` |
| Lemma 2.1 (`lem:placement-block`, L391–398) | `placement_block_tail` |
| Corollary 2.1 (`cor:placement`, L404–406) | `placement_all_blocks_whp` |
| §2.5 Luby MIS & palette sampling (L414–437) | `lubyMIS_whp`, `paletteSampleRun`, `paletteSampleRun_valid`, `paletteSampleStep_vertex_fail_le`, `paletteSampleStep_expect_uncolored_le`, `paletteSampleRun_whp` |
| Algorithm 1 (`alg:semisort`, L579–632) | `parallelSemisortAlg`, `parallelSemisortAlg_correct`, `assembleSemisortOutput` |
| Lemma 3.1 (`lem:chernoff-inversion`, L648–651) | `chernoff_inversion` |
| Lemma 3.2 (`lem:no-under`, L677–679) | `no_under_alloc`, `no_under_alloc_le_two_pow` |
| Lemma 3.3 (`lem:total-space`, L687–689) | `totalAllocatedSpace_ge_of_not_underAlloc`, `totalAllocatedSpace_le`, `totalSpace_bounds_whp` |
| Lemma 3.4 (`lem:light-bucket-size`, L728–730) | `lightKeyMult_whp`, `distinctKeysPerBucket_whp`, `light_bucket_size_whp` |
| Lemma 3.5 (`lem:light-internal-work`, L754–756) | `light_internal_work_tail`, `light_internal_work_superpoly`, `light_max_attempts_tail` |
| Lemma 3.6 (`lem:restart-probs`, L767–770) | `heavyPlacementInstance`, `lightPlacementInstance`, `restart_probs_whp` |
| Theorem 3.1 (`thm:main`, L522–525, L775–817) | `parallel_semisort_whp` |
| Corollary 3.1 (`cor:counting-sort`, L825–839) | `countingSortFromSemisort`, `parallelCountingSortAlg`, `parallel_counting_sort_whp` |
| Definition 4.1 (`def:culled-balanced-partition`, L852–855) | `CulledBalancedPartition` |
| §4.2.1 `(Δ+1)`-Vertex Coloring (L869–948) | `extenderPalette`, `card_extenderPalette_ge`, `coloring_glue_valid`, `sum_cutEdges_le_edges`, `exists_greedy_list_coloring`, `culledColoring_whp` |
| §4.2.2 Maximal Independent Set (L950–957) | `misRemaining`, `IsMaximalIndepOn`, `isMaximalIndepOn_univ_iff`, `mis_extender_correct`, `culledMIS_whp` |
| Lemma 4.1 (`lem:whp-phase-progress`, L972–976) | `cull_phase_progress`, `cullIter_maxDegree_le`, `cullIter_work_le` |
| Lemma 4.2 (`lem:whp-culled-per-phase`, L990–993) | `cull_phase_removed_le`, `cullIter_culled_card_le` |
| Lemma 4.3 (`lem:whp-fixed-bucket-conc`, L1017–1024) | `randomPartition_expect_bucketEdges`, `bucketEdgeCount_hasLipschitz`, `fixed_bucket_edge_conc` |
| Theorem 4.1 (`thm:Balanced culled partition`, L1045–1048) | `culledPartitionAlg`, `balanced_culled_partition_whp` |
| §4.3.3 Graph reorganization (L1050–1064) | `partitionIndex`, `graph_reorganization_correct` |

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph` (`degree`, `maxDegree`, `neighborFinset`, `edgeFinset`, `induce`,
  `sum_degrees_eq_twice_card_edges`, `IsIndepSet`), `ProbabilityTheory.binomial`,
  `ProbabilityTheory.geometricMeasure`, `PMF`, `convexOn_exp`, `Real.rpow`, `Nat.clog`, `List.Perm`,
  `ZMod`, `LinearIndependent`.
- **`TauCeti`**: `TauCeti.Probability.geometricMeasure_real_Ici`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Probability.IsTwoUniversal` (`toOuterMeasure_not_injOn_le`),
  `Cslib.Probability.simpleTabEval`, `Cslib.Probability.HasBoundedDifferences` &
  `CslibFrontier.Probability.BoundedDifferences` (McDiarmid),
  `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.PoissonBinomial`,
  `Cslib.Probability.PMF.pi` & `PMF.seqProcess` (`seqCount_active_toReal_Iio_le_of_support`),
  `Cslib.Algorithms.Lean.LubyMIS` (`lubyMIS`, `isIndepSet_of_mem_support_lubyMIS`,
  `toOuterMeasure_not_maximal_lubyMIS_le`, `toOuterMeasure_not_maximal_lubyMIS_le_inv_pow`).

## Modeling Conventions

- **Bucket count power of two (`main.tex:544`)**: `main.tex:544` displays
  `B := ⌈log₂(n / log² n)⌉ = Θ(n / log² n)` without the base-2 exponentiation; the formalization
  uses bit-width `w := semisortBucketBits n = ⌈log₂(max 1 ⌊n / log² n⌋)⌉` and
  `B = 2 ^ w ∈ [½ n / log² n, 2 n / log² n]` (`semisortBucketBits_bounds`), matching the `Θ(n / log² n)`
  range required for simple tabulation hashing.
- **Bucket sample counts (`main.tex:564, 610, 667–676`)**: `bucketSampleCount` counts sampled
  records in `S` hashing to bucket `b`, matching Table 1 (`main.tex:564`) and the binomial law
  `σ_b ~ Bin(N_b, p_s)` used in Lemma 3.2 (`lem:no-under`) and Lemma 3.3 (`lem:total-space`).
- **Culled-set extension (`main.tex:935–937`)**: Alongside the per-piece palette-sampling work and
  failure bounds in `culledColoring_whp`, `exists_greedy_list_coloring` together with
  `|C| ≤ 2 m` (`cullIter_culled_card_le`) yields deterministic `O(|C| + e(G[C])) = O(m)` extension
  work on the culled set `C` without requiring `m ≥ |C|² log n`.
