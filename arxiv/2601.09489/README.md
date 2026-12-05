# Formalization of `arXiv:2601.09489`: Counting Long Aggregated Visits (CLAV)

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all
definitions, algorithms, lower bounds, and upper bounds from `arXiv:2601.09489`, including a
self-contained static cell-probe proof of the optimal 2D colored dominance counting structure
(Gao–He 2023) used in Section 4.4. All declarations live under `namespace Papers.arxiv_2601_09489`
and are verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`),
with the paper's four conditional-lower-bound conjectures passed explicitly as `Prop` hypotheses.
Section 3.2 (Theorem 3.2) is formalized in its sharp repaired form paired with compiling
counterexamples for the literal `M = O(1 / ε)` additive-error and `r = 1` claims (see
`## Formalization Notes`).

## Source & Attribution

- **Title**: *How many users have been here for a long time? Efficient solutions for counting long aggregated visits*
- **Author(s)**: Peyman Afshani, Rezaul Chowdhury, Inge Li Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon
- **Copyright**: Copyright © 2026 Peyman Afshani, Rezaul Chowdhury, Inge Li Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.09489 (`arXiv:2601.09489v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):**
  - `Papers.arxiv_2601_09489.StrongSetDisjointnessConjecture` (Conjecture 1, `main.tex:376-377`), passed explicitly to `Papers.arxiv_2601_09489.thm_lowergeneral`.
  - `Papers.arxiv_2601_09489.SetIntersectionCountConjecture` (Conjecture 2, `main.tex:399-401`), passed explicitly to `Papers.arxiv_2601_09489.thm_lowergeneral_intersectionCount`.
  - `Papers.arxiv_2601_09489.FastQuerySetDisjointnessConjecture` (Conjecture 3, `main.tex:727-731`), passed explicitly to `Papers.arxiv_2601_09489.thm_condlb1`.
  - `Papers.arxiv_2601_09489.CombinatorialBMMConjecture` (Conjecture 4, `main.tex:827-829`), passed explicitly to `Papers.arxiv_2601_09489.thm_condlb2`.

## Module Architecture & Upstream Dependencies

- **`Papers/arxiv_2601_09489.lean`**: root umbrella exporting all 16 submodules.
- **`Defs.lean`**: core definitions (`CLAVInstance`, `Hyperrectangle`, `GeoCLAVInstance`,
  `SetFamilyInstance`, `boolMatMul`, `StaticCellProbeDS`, `StaticCellProbeScheme`) built directly
  on `Cslib.CellProbe` (`ProbeTree`, `Mem`).
- **`ExactCLAV.lean`**: Section 2 — Conjectures 1 & 2, cell-probe reductions, `thm_lowergeneral`,
  `thm_lowergeneral_intersectionCount`, step-counted binary search, Algorithm 1 (`ExactCLAVDS`),
  and `thm_exactalg`.
- **`SamplingApprox.lean`**: Section 3.1 — Algorithm 2 (`samplingScore`, `samplingEstimator`) and
  `thm_nqk_estimate` proved via `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge` (Hoeffding's
  inequality on product PMFs).
- **`SketchApprox.lean`**: Section 3.2 — Algorithms 3 & 4 (`tailZeros`, `regionSketch`,
  `mergedSketch`, `sketchEstimate`, `medianSketchEstimate`), sharp repaired `thm_sketch`,
  `thm_sketch_invEps`, `thm_sketch_invEpsSq`, and `sketch_space_and_queryTime`, reusing
  `Cslib.Probability.IsPairwiseIndependentHash`, `Cslib.median`, and
  `CslibFrontier.Foundations.Combinatorics.MajorityVote`.
- **`SketchCounterexamples.lean`**: compiling counterexamples (`thm_sketch_birthday_counterexample`
  and `thm_sketch_r_eq_one_counterexample`) reusing `CslibFrontier.Probability.KWiseIndependent`
  and `CslibFrontier.Probability.PairwiseIndependentHash.Retention`.
- **`GeoLowerBounds.lean`**: Section 4.1 (`uncondPts`, `validRect`, `gridHyperrect`,
  `uncondBitInstance`, `thm_geolbuncon_state`, `thm_geolbuncon`) and Section 4.3 (`bmmPts`,
  `bmmRect`, `bmmGeoInstance`, `GeoCLAV2DSolver`, `CombinatorialBMMConjecture`, `thm_condlb2`,
  `combinatorialBMMConjecture_witness`).
- **`GeoCondLB1.lean`**: Section 4.2 (`FastQuerySetDisjointnessConjecture`,
  `SolvesGeoCLAVPolyLogUsers`, `chunkPts`, `chunkGeoInstance`, `chunkQueryRect`,
  `shiftedChunkGeoInstance`, `shiftedChunkQueryRect`, and `thm_condlb1`).
- **`CellProbePrimitives.lean`**, **`WaveletTree.lean`**, **`FusionPredTree.lean`**,
  **`ColoredStaircase.lean`**, **`ColoredDomStrips.lean`**, **`ColoredDominance.lean`**:
  complete self-contained static cell-probe proof of optimal 2D colored dominance counting
  (`coloredDom2D_scheme_exists`, Gao–He 2023) using multi-scale uniform strips, staircase
  reduction to 2D dominance counting, `B`-ary wavelet trees, and fusion predecessor trees.
- **`GeoTabulation.lean`**: Section 4.4.1 (`intHyperrect`, `rankHyperrect`, `thm_tabulation_rank`,
  `thm_tabulation`).
- **`GeoUpperBounds.lean`**: Sections 4.4.2–4.4.3 (minimal intervals lemma
  `card_allMinimalIntervals_le_tripleCount`, 2D lifting `liftMinimalIntervals_coloredDomCount_eq`,
  slab projection `projCLAV`, `thm_1d`, `thm_geometric_general`, `thm_geometric`, and
  `thm_geometric_approx_threshold`).
- **`Witnesses.lean`**: unconditional non-degenerate intended-domain non-vacuity witnesses for
  every solver predicate, conjecture, lower bound, and upper bound in the paper.

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2601_09489.*`) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`main.tex:265-273`) | `CLAVInstance`, `CLAVInstance.aggTime`, `CLAVInstance.clavCount`, `CLAVInstance.tripleCount`, `CLAVInstance.queryDistinctUsers` | `Defs.lean` |
| Definition 1.2 (`main.tex:300-310`) | `Hyperrectangle`, `GeoCLAVInstance`, `GeoCLAVInstance.queryRegions`, `GeoCLAVInstance.geoClavCount` | `Defs.lean` |
| Conjecture 1 (`main.tex:376-377`) | `StrongSetDisjointnessConjecture`, `SolvesSetDisjointness` | `ExactCLAV.lean` |
| Theorem 2.1 (`main.tex:382-390`) | `thm_lowergeneral`, `setFamilyToCLAV_tripleCount`, `setFamilyToCLAV_clavCount` | `ExactCLAV.lean` |
| Conjecture 2 (`main.tex:399-404`) | `SetIntersectionCountConjecture`, `thm_lowergeneral_intersectionCount` | `ExactCLAV.lean` |
| Algorithm 1 (`main.tex:415-465`) & Theorem 2.2 (`main.tex:466-494`) | `ExactCLAVDS`, `buildExactCLAVDS`, `ExactCLAVDS.query`, `ExactCLAVDS.query_fst_eq_clavCount`, `thm_exactalg` | `ExactCLAV.lean` |
| Algorithm 2 (`main.tex:500-512`) & Theorem 3.1 (`main.tex:514-545`) | `CLAVInstance.samplingScore`, `CLAVInstance.samplingEstimator`, `thm_nqk_estimate`, `thm_nqk_estimate_empty`, `sampling_space_and_querySteps` | `SamplingApprox.lean` |
| Algorithms 3–4 (`main.tex:560-604`) & Theorem 3.2 (`main.tex:605-632`, sharp repair) | `tailZeros`, `CLAVInstance.regionSketch`, `CLAVInstance.mergedSketch`, `CLAVInstance.sketchEstimate`, `CLAVInstance.medianSketchEstimate`, `thm_sketch`, `thm_sketch_invEps`, `thm_sketch_invEpsSq`, `sketch_space_and_queryTime` | `SketchApprox.lean` |
| Counterexamples for literal Theorem 3.2 (`main.tex:605-632`) | `thm_sketch_birthday_counterexample`, `thm_sketch_r_eq_one_counterexample` | `SketchCounterexamples.lean` |
| Theorem 4.1 (`main.tex:661-715`) | `uncondPts`, `validRect`, `gridHyperrect`, `uncondBitInstance`, `uncondBitInstance_decode_injective`, `thm_geolbuncon_state`, `thm_geolbuncon` | `GeoLowerBounds.lean` |
| Conjecture 3 (`main.tex:727-731`) & Theorem 4.2 (`main.tex:741-797`) | `FastQuerySetDisjointnessConjecture`, `SolvesGeoCLAVPolyLogUsers`, `chunkPts`, `chunkGeoInstance`, `chunkQueryRect`, `shiftedChunkGeoInstance`, `shiftedChunkQueryRect`, `thm_condlb1` | `GeoCondLB1.lean` |
| Conjecture 4 (`main.tex:827-829`) & Theorem 4.4 (`main.tex:831-856`) | `boolMatMul`, `bmmPts`, `bmmRect`, `bmmGeoInstance`, `GeoCLAV2DSolver`, `CombinatorialBMMConjecture`, `thm_condlb2`, `combinatorialBMMConjecture_witness` | `GeoLowerBounds.lean` |
| Theorem 4.5 (`main.tex:866-876`) | `intHyperrect`, `rankHyperrect`, `thm_tabulation_rank`, `thm_tabulation` | `GeoTabulation.lean` |
| Lemma 4.6 (`main.tex:885-898`) | `intervalAggTime`, `isMinimalInterval`, `userMinimalIntervals`, `allMinimalIntervals`, `card_allMinimalIntervals_le_tripleCount`, `exists_minimalInterval_sub` | `GeoUpperBounds.lean` |
| 2D Colored Dominance Counting (`main.tex:904-915`, Gao–He 2023) | `coloredDomCount`, `coloredDomRankCount`, `waveletDom2D_exists`, `fusionPredTree_scheme`, `stripColoredDom_scheme`, `coloredDom2D_scheme_exists` | `ColoredStaircase.lean`, `WaveletTree.lean`, `FusionPredTree.lean`, `ColoredDomStrips.lean`, `ColoredDominance.lean` |
| Theorem 4.8 (`main.tex:916-920`) | `liftMinimalIntervals`, `liftMinimalIntervals_coloredDomCount_eq`, `thm_1d` | `GeoUpperBounds.lean` |
| Theorem 4.9 (`main.tex:926-940`) | `projCLAV`, `projCLAV_tripleCount_le`, `projCLAV_clavCount_eq`, `thm_geometric_general`, `thm_geometric` | `GeoUpperBounds.lean` |
| Variable-`k` factor-2 threshold approximation (`main.tex:952`) | `thm_geometric_approx_threshold` | `GeoUpperBounds.lean` |

## Formalization Notes

During formalization of `arXiv:2601.09489v1`, we noted and resolved the following mathematical
discrepancies and standing conventions from `main.tex`:

1. **Birthday-paradox collisions in Theorem 3.2 (`main.tex:605-632`)**:
   In Algorithm 4 (`main.tex:595-604`) and the proof of Theorem 3.2 (`main.tex:625-626`), each
   level $\ell$ uses $M = \Theta(1/\varepsilon)$ integer counters and checks whether any counter
   reaches $r^2 - r$. The proof applies Markov's inequality to bound the probability that a
   counter exceeds $r^2 - r$ by $O(\varepsilon n_Q / 2^\ell)$, concluding an additive error of
   $O(\varepsilon n_Q)$. However, when each user in $Q$ has stay time $k(1 - 1/r)/2 < \tau < k(1 - 1/r)$
   (so $n_{Q,k} = n_{Q,k}^- = 0$, while each user contributes $\ge (r^2 - r)/2$ to its counter),
   any collision of two such users in the same bucket at level $\ell$ already pushes that counter
   to $\ge r^2 - r$. By the birthday paradox, with $M$ buckets and $\Theta(n_Q / 2^\ell)$ users
   at level $\ell$, a collision occurs with constant probability as soon as
   $n_Q / 2^\ell \asymp \sqrt{M}$, i.e., at level $2^\ell \asymp n_Q / \sqrt{M} = \sqrt{\varepsilon}\,n_Q$.
   - **Disproof of the literal `O(ε n_Q)` upper bound**: `thm_sketch_birthday_counterexample`
     (`SketchCounterexamples.lean`) constructs explicit families (`r = 2`, $M = 4^s$, $\varepsilon = 1/M$,
     $n_{Q,k} = n_{Q,k}^- = 0$) where for any constant $C > 0$ and confidence $\delta \in (0, 1)$,
     the median-boosted Algorithm 4 estimate strictly exceeds $3 n_{Q,k}^- + C \varepsilon n_Q$
     with probability at least $1 - \delta$.
   - **Sharp repair**: `thm_sketch` (`SketchApprox.lean`) proves the sharp general bound
     $n_{Q,k} / 3 \le \hat{n}_Q \le \max(3 n_{Q,k}^-, 4 n_Q / \sqrt{M})$ with probability
     $\ge 1 - \delta$ for every $M \ge 1$ and $r \ge 2$. In particular:
     - `thm_sketch_invEps` (`M ≥ 1 / ε`): yields sharp additive error $4\sqrt{\varepsilon}\,n_Q$
       in $O(m \varepsilon^{-1} \log n \log r \log(1/\delta))$ bits and
       $O(r \varepsilon^{-1} \log n \log(1/\delta))$ query time.
     - `thm_sketch_invEpsSq` (`M ≥ 16 / ε²`): restores the paper's exact $\varepsilon n_Q$
       additive error (and exact 3-approximation for $\varepsilon \le 3 n_{Q,k}^- / n_Q$) in
       $O(m \varepsilon^{-2} \log n \log r \log(1/\delta))$ bits and
       $O(r \varepsilon^{-2} \log n \log(1/\delta))$ query time.

2. **Boundary case `r = 1` in Algorithm 4 (Theorem 3.2, `main.tex:603`)**:
   Algorithm 4 tests whether any merged counter is at least $r^2 - r$. When $r = 1$, this
   threshold equals $0$, which is satisfied by every zero counter at every level $\ell \le L$.
   `thm_sketch_r_eq_one_counterexample` (`SketchCounterexamples.lean`) proves that on the all-zero
   instance ($n_{Q,k} = n_Q = 0$), Algorithm 4 returns $2^L$ deterministically for all hash
   functions. The repaired theorems (`thm_sketch`, `thm_sketch_invEps`, `thm_sketch_invEpsSq`)
   accordingly include the sharp hypothesis $r \ge 2$.

3. **Query-time factor `r` and inverted ratio typo in Theorem 3.2 (`main.tex:608-609`)**:
   In Theorem 3.2 (`main.tex:609`), the query time of Algorithm 4 is written as
   $O(\varepsilon^{-1} \log n \log(1/\delta))$ (and in Table 1, `main.tex:230`, as
   $O(\varepsilon^{-1} \log^2 n)$), omitting the factor $r$ from merging $r$ region sketches that
   appears explicitly in the introduction (`main.tex:289`) and proof (`main.tex:630`). In addition,
   `main.tex:608` writes the condition for a pure $3$-approximation as
   $\varepsilon = O(n_Q / n_{Q,k})$ instead of $\varepsilon = O(n_{Q,k} / n_Q)$ (since the
   additive error $\varepsilon n_Q$ is dominated by $n_{Q,k}^-$ when
   $\varepsilon \le 3 n_{Q,k}^- / n_Q$). `sketch_space_and_queryTime` records the exact count
   $2 t \cdot r \cdot (L + 1) \cdot M$ of counter additions (`O(r M log n log(1/δ))`), and
   `thm_sketch_invEpsSq` uses the corrected ratio condition.

4. **Point count in Section 4.2 (Theorem 4.2, `main.tex:745-752`)**:
   Line 745 states $m = 4da$, whereas lines 746–751 place $2a$ points in each of the $2d - 1$
   chunks $X_1^+, X_1^-, \dots, X_d^+$ and $2da$ points in the final chunk $X_d^-$, giving
   $(2d - 1)(2a) + 2da = (6d - 2)a = \Theta(da)$ points. `GeoCondLB1.lean` formalizes the exact
   $(6d - 2)a$ construction with padding for all $m \ge (6d - 2)a$ (`chunkPts`,
   `shiftedChunkGeoInstance`), preserving the exact $\Omega(m^{2d - 1 - o(1)})$ space lower bound.

5. **Active-region rank-space convention in Section 4.4 (Theorems 4.8 and 4.9, `main.tex:916-940`)**:
   For rank-space Geometric-CLAV on $m$ points and $N$ positive-time triplets, `thm_geometric_general`
   proves the unconditional bound $O(\min\{(N + m) m^{2d-2}, m^{2d}\})$ words without assuming
   $m \le N$. Under the paper's active-location convention $m \le N$ (every point in $R$ appears in
   at least one triplet in $T$), `thm_1d` and `thm_geometric` specialize directly to the stated
   $O(\min\{N, m^2\})$ and $O(\min\{N m^{2d-2}, m^{2d}\})$ bounds.

6. **Input-sorting term in Theorem 2.2 (`main.tex:417, 466-494`)**:
   At construction time, the exact data structure $\mathcal{D}_r$ first sorts the input set $T$ of
   $N$ triplets by $(i, j)$ (`main.tex:417`), which takes $O(N \log N)$ time even when there are
   no large regions ($\min\{m, N/\lambda\} = 0$). While Theorem 2.2 states the construction time
   as $\tilde{O}((\min\{m, N/\lambda\})^r r n)$, the formalized bound in `thm_exactalg`
   (`ExactCLAV.lean`) explicitly includes the `+ N * (Nat.log 2 (N + 2) + 2)` sorting term
   alongside the subset-precomputation cost.
