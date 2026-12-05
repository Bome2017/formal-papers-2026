# Algorithmic Reductions: Network Flow and NP-Completeness in Real-World Scheduling Problems

Lean 4 (`v4.36.0`) formalization of Sections 2 and 3 of Anay Sinhal, Arpana Sinhal, Amit Sinhal,
and Amit Hirawat, *"Algorithmic Reductions: Network Flow and NP-Completeness in Real-World
Scheduling Problems"* (`arXiv:2601.06737`).

Every formalizable mathematical definition, reduction, claim, theorem, and algorithm in the paper
(Definitions 1–2, Theorems 1–2, Claim 1, and Algorithms 1–3 with their correctness, approximation,
and complexity bounds) is formalized and proved unconditionally under standard Lean axioms. Section
4 (Experimental Validation, Tables I–II and Figures 2–3) reports empirical Python timing benchmarks
and log-log regression exponents on randomly generated synthetic instances rather than mathematical
theorems, and is not formalized.

## Source & Attribution

- **Title**: *Algorithmic Reductions: Network Flow and NP-Completeness in Real-World Scheduling Problems*
- **Author(s)**: Anay Sinhal, Arpana Sinhal, Amit Sinhal, Amit Hirawat
- **Copyright**: Copyright © 2026 Anay Sinhal, Arpana Sinhal, Amit Sinhal, Amit Hirawat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06737 (`arXiv:2601.06737`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2601_06737` and are re-exported from
`Papers/arxiv_2601_06737.lean`:

- **`Papers/arxiv_2601_06737/HospitalScheduling.lean`** (Section 2, ):
  Hospital Assignment Problem, unit-capacity flow network construction, bijective correspondence
  between valid assignments and integral flows, Theorem 1 (integral and real-valued max-flow
  equality), Algorithm 1 (Edmonds–Karp solver), exact unit-capacity augmentation count and `O(VE)`
  / `O(n³)` work bounds, uniform Word-RAM polynomial-time realization, and concrete 3-patient
  witnesses (full admission and capacity bottleneck).
- **`Papers/arxiv_2601_06737/CourseScheduling.lean`** (Sections 3.1–3.3, ):
  Course Scheduling Problem (both abstract universe-polymorphic `CourseConflict` and binary-encoded
  decision language `CourseScheduling`), equivalence with `SimpleGraph.Colorable` and
  `SimpleGraph.chromaticNumber`, polynomial-time schedule verifier and `NP` membership, Claim 1,
  polynomial-time reduction from Graph Coloring (`ChromaticNumber` and `KColoring k`), Theorem 2
  (`NPComplete`), `P = NP` consequence, and positive/negative `K₃` witnesses.
- **`Papers/arxiv_2601_06737/GreedyColoring.lean`** (Section 3.4):
  Executable Welsh–Powell and DSatur greedy
  coloring algorithms over `SimpleGraph (Fin n)` with positive integer colors, validity and valid
  course-schedule theorems, `Δ + 1` color bounds (plus the sharper Welsh–Powell
  `min(deg(v_i), i) + 1` bound), exact `O(n² + m)` step bounds, and an 8-vertex bipartite tree
  witness where DSatur strictly uses fewer colors (`2`) than Welsh–Powell (`3`).

## Source Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2601_06737` |
| :--- | :--- |
| Definition 1 (`main.tex:121-136`): Hospital Assignment Problem | `HospitalInstance`, `HospitalInstance.IsValidAssignment`, `HospitalInstance.isValidAssignment_iff_card_le_one`, `admittedCount`, `HospitalInstance.IsMaxAssignment` |
| Section 2.3.1 (`main.tex:144-170`, Eqs. (1)–(4)): Flow network construction & size (`main.tex:239`) | `HospitalInstance.flowNetwork`, `card_flowNetwork_vertices`, `HospitalInstance.flowNetwork_cap_source_patient`, `HospitalInstance.flowNetwork_cap_patient_bed`, `HospitalInstance.flowNetwork_cap_bed_sink`, `HospitalInstance.card_flowNetwork_posArcs`, `HospitalInstance.card_flowNetwork_posArcs_le` |
| Theorem 1 (`main.tex:193-237`): Max flow equals max admitted patients | `HospitalInstance.assignmentToFlow`, `HospitalInstance.flowToAssignment`, `HospitalInstance.assignmentFlowEquiv`, `HospitalInstance.maxFlow_value_eq_maxAdmitted`, `HospitalInstance.exists_maxFlow_eq_maxAdmitted`, `HospitalInstance.isMaxRealFlow_of_isMaxAssignment` |
| Algorithm 1 (`main.tex:245-268`, ): Hospital Patient Assignment & `O(VE)`/`O(n³)` complexity | `hospitalAssign`, `hospitalAssign_correct`, `hospitalAssign_work_le`, `hospitalAssign_work_le_cubic`, `exists_hospitalAssign_wordRAM_program` |
| Definition 2 (`main.tex:280-290`): Course Scheduling Problem (CSP) | `CourseConflict`, `CourseConflict.IsValidSchedule`, `CourseConflict.IsValidSlotAssignment`, `CourseConflict.CanSchedule`, `CourseConflict.minTimeSlots`, `minTimeSlots_ofSimpleGraph`, `CourseSchedulingInstance`, `CourseScheduling`, `mem_courseScheduling_iff_oneBased` |
| Theorem 2, Part 1 (`main.tex:303-309`): `CSP ∈ NP` | `courseSchedulingCheck`, `computableInPolyTime_courseSchedulingCheck`, `courseScheduling_mem_NP` |
| Claim 1 (`main.tex:324-330`): `G` is `k`-colorable iff `C` schedulable in `≤ k` slots | `claim_colorable_iff_canScheduleLe`, `graphColoringToCSP_mem_iff`, `kColoring_mem_iff_graphColoringToCSP` |
| Theorem 2 (`main.tex:296-336`): CSP is NP-Complete & `P = NP` remark (`main.tex:340`) | `graphColoringToCSP`, `graphColoringToCSP_size`, `computableInPolyTime_graphColoringToCSP`, `polyTimeReducible_chromaticNumber_courseScheduling`, `courseScheduling_npHard`, `courseScheduling_npComplete`, `P_eq_NP_of_courseScheduling_mem_P` |
| Algorithm 2 (`main.tex:346-364`, ): Welsh–Powell Greedy Coloring (`Δ + 1` & `O(n² + m)`) | `welshPowellOrder`, `welshPowellOrder_pairwise_degree`, `welshPowell`, `welshPowellColoring`, `welshPowellColoring_pos`, `welshPowellColoring_valid`, `welshPowellColoring_le_maxDegree_add_one`, `card_image_welshPowellColoring_le`, `welshPowellColoring_getElem_le`, `welshPowell_isValidSlotAssignment`, `welshPowellSteps_le`, `minTimeSlots_ofSimpleGraph_le_maxDegree_add_one` |
| Algorithm 3 (`main.tex:369-393`, ): DSatur Coloring (`Δ + 1` & `O(n² + m)`) | `dsaturPick`, `dsaturPick_isMax`, `dsatur`, `dsaturColoring`, `dsaturColoring_pos`, `dsaturColoring_valid`, `dsaturColoring_le_maxDegree_add_one`, `card_image_dsaturColoring_le`, `dsatur_isValidSlotAssignment`, `dsaturSteps_le`, `dsatur_beats_welshPowell_witness` |

## Upstream Reuse

The formalization directly builds on canonical carriers and theorems from `Mathlib` and
`CslibFrontier`:

- `Cslib.Algorithms.Lean.MaxFlow` (`BipartiteVertex`, `bipartiteNetwork`, `Network.Flow`,
  `IsMatching`, `flowToMatching`, `matchingToFlow`, `edmondsKarpDense`, `edmondsKarpDense_correct`,
  `IsMaxRealFlow`) and `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_bipartiteMatching_program`.
- `Cslib.Complexity` (`Graph`, `ChromaticNumberInstance`, `ChromaticNumber`, `KColoring`,
  `NP`, `PolyTimeReducible`, `NPHard`, `NPComplete`, `ChromaticNumber_npHard`,
  `mem_NP_of_colorOf`, `NPComplete.P_eq_NP_of_mem_P`).
- `Mathlib.Combinatorics.SimpleGraph` (`SimpleGraph`, `Coloring`, `Colorable`, `chromaticNumber`,
  `maxDegree`, `sum_degrees_eq_twice_card_edges`) and
  `SimpleGraph.chromaticNumber_le_maxDegree_add_one` from `CslibFrontier`.

## Implementation Notes

- **Disjoint vertex sets in the flow network (Section 2.3.1, Eq. (1))**: The paper writes
  `V = {s, t} ∪ P ∪ B`, implicitly treating the source, sink, patient set, and bed set as pairwise
  disjoint. The formalization represents `V` using the tagged sum
  `Cslib.Algorithms.Lean.MaxFlow.BipartiteVertex P B`, making disjointness structural.
- **Integral vs. real-valued maximum flow (Theorem 1)**: The paper's bijective proof
  (`main.tex:200-236`) works with 0–1 integral flows (`main.tex:222`). We formalize both the exact
  bijection with integral flows (`HospitalInstance.assignmentFlowEquiv`) and the integrality
  theorem showing that the maximum real-valued (or ordered-field-valued) flow equals the same
  maximum number of admitted patients (`HospitalInstance.isMaxRealFlow_of_isMaxAssignment`).
- **Simple graphs in the Graph Coloring reduction (Theorem 2)**: In `Cslib.Complexity.Graph`, the
  edge list may syntactically contain self-loops `(u, u)`, which `Graph.toSimpleGraph` ignores.
  `graphColoringToCSP` filters out self-loop pairs (`e.1 ≠ e.2`) in polynomial time so that the
  equivalence `x ∈ ChromaticNumber ↔ graphColoringToCSP x ∈ CourseScheduling` holds for all
  `ChromaticNumberInstance` values while leaving loopless graphs' edge lists unchanged
  (`graphColoringToCSP_conflicts_eq_of_loopless`).
- **Deterministic tie-breaking in Algorithms 2 and 3**: Welsh–Powell uses `List.mergeSort` on
  `List.finRange n` ordered by non-increasing degree, and DSatur selects `argmax (sat[u], deg(u))`
  breaking remaining ties by smallest vertex index in `Fin n`. Both algorithms work uniformly for
  all `n : ℕ` including `n = 0`.
