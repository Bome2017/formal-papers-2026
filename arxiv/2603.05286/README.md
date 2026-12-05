# Drone Air Traffic Control: Tracking a Set of Moving Objects with Minimal Power (`arXiv:2603.05286`)

Complete Lean 4 (`v4.36.0`) formalization of the mathematical theory, complexity proofs, geometric event characterizations, and exact iterative `min-max` algorithm in *Drone Air Traffic Control: Tracking a Set of Moving Objects with Minimal Power* by Chek-Manh Loi, Michael Perk, Malte Hoffmann, and Sándor Fekete (`arXiv:2603.05286`).

Every definition, lemma, and theorem is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `megatheorem` axioms — including a self-contained, unconditional proof of NP-hardness of Stationary Disk Covering (Alt et al., 2006) under both the squared-radius-sum and exact total-disk-area objectives, reducing from `Cslib.Complexity.ThreeSAT` via `CslibFrontier`'s planar orthogonal 3-SAT drawing infrastructure.

## Source & Attribution

- **Title**: *Drone Air Traffic Control: Tracking a Set of Moving Objects with Minimal Power*
- **Author(s)**: Chek-Manh Loi, Michael Perk, Malte Hoffmann, Sándor Fekete
- **Copyright**: Copyright © 2026 Chek-Manh Loi, Michael Perk, Malte Hoffmann, Sándor Fekete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05286 (`arXiv:2603.05286`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2603_05286` and are re-exported by [`Papers/arxiv_2603_05286.lean`](Papers/arxiv_2603_05286/).

| Paper Item (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1–2 (`main.tex:335-395`) | `Point2`, `MovingPoint`, `StaticDCInstance`, `KDCInstance`, `KDCInstance.PiecewiseKDCSolution`, `totalArea`, `StaticDCInstance.SupportingAssignment` | Euclidean plane (`EuclideanSpace ℝ (Fin 2)`), linear trajectories `p(t) = (1-t)p⁰ + t p¹`, stationary/kinetic DC instances, supporting assignments, `min-max` peak area, and integral area. |
| Section 4, Alt et al. (2006) (`main.tex:342, 465`) | `staticDCSq_npHard`, `staticDCArea_npHard` (`StaticDCHardness.lean`) | Unconditional proof that Stationary Disk Covering is NP-hard under both squared-radius sum (`∑ rᵢ² ≤ c`) and exact total disk area (`∑ π rᵢ² ≤ c`). |
| Section 4, **Theorem 1** (`main.tex:473-483`) | `StaticDCInstance.originLift`, `StaticDCInstance.originLift_snapshot_zero_optimal`, `kdcExtensionArea_npHard`, `kdcExtensionSq_npHard` (`Hardness.lean`) | Given a KDC instance, a cost bound `c`, and a verified optimal static solution at `t₀`, deciding whether a cover of cost `≤ c` exists at `t₁ > t₀` is NP-hard (`NPHard`). |
| Section 5.1 (`main.tex:491-495`) | `StaticDCInstance.nearestCenter`, `StaticDCInstance.nearestNeighbor_covers` (`Defs.lean`) | Nearest-neighbor heuristic assignment and unconditional coverage guarantee. |
| Section 5.2 (`main.tex:497-528`) | `StaticDCInstance.candidateDisk_card`, `StaticDCInstance.IPFeasible`, `StaticDCInstance.ipObjective`, `StaticDCInstance.exists_covers_totalArea_le_iff_ipFeasible` (`Defs.lean`) | `m · n` candidate disks, binary integer programming formulation, and exact equivalence with continuous stationary DC. |
| Section 6.1, **Lemma 1** (`main.tex:577-598`) | `KDCInstance.supportChangeEvents`, `KDCInstance.supportChangeEvents_length_le_sq`, `supportChangeOps_le`, `KDCInstance.mem_supportChangeEvents_of_eq`, `KDCInstance.exists_constant_supporting_on_eventFree_Icc`, `right_nbhd_sqDist_le_of_lex` (`Events.lean`) | Exact `O(m n²)` enumeration and operation count for supporting-point change events on `[0, 1]`, interval constancy between events, and derivative tie-breaking for degenerate intersections. |
| Section 6.2, **Lemma 2** (`main.tex:660-675`) | `KDCInstance.handoverEventsNonempty`, `KDCInstance.handoverEvents`, `KDCInstance.handoverEventsNonempty_length_le_cube`, `KDCInstance.handoverEvents_length_le`, `handoverOps_le`, `KDCInstance.mem_handoverEventsNonempty_of_eq`, `KDCInstance.mem_handoverEvents_of_eq` (`Events.lean`) | Exact `O(m² n³)` enumeration and operation count for two-station handover events (including optional zero-radius stations). |
| Section 6.2, Exponential Chain (`main.tex:689-695`) | `chainInstance`, `chainChoice`, `chainInstance_half_all_choices_optimal`, `chainInstance_half_optimal_count` (`Events.lean`) | Explicit family of `k`-object, `2k`-station KDC instances admitting `2^k` distinct co-optimal assignments at the simultaneous transition point `t = 1/2`. |
| Section 6.3, Convexity & Endpoint Maxima (`main.tex:710-711`) | `KDCInstance.convexOn_supportAreaAt`, `KDCInstance.PiecewiseKDCSolution.areaAt_le_peakArea` (`IterativeAlgorithm.lean`) | Fixed-assignment area is an upward-opening parabola, attaining its maximum on each interval at an endpoint. |
| Section 6.3, Lower Envelope & **Lemma 3** (`main.tex:748-767`) | `KDCInstance.lowerEnvelope`, `KDCInstance.exists_lowerEnvelope_piecewiseSolution`, `KDCInstance.IterativeTrace.terminates`, `KDCInstance.IterativeTrace.terminates_by_lowerEnvelope_pieces`, `KDCInstance.IterativeTrace.optimal_of_shouldStop`, `KDCInstance.IterativeTrace.exact_optimal_of_shouldStop` (`IterativeAlgorithm.lean`) | Finite feasible-piece lower envelope `ℒ`, unconditional finite termination (`≤ m^n` iterations for any static solver), exact-IP lower-envelope piece bound (`≤ 2N + 1` iterations), and exact / `(1 + ε)`-approximate `min-max` optimality at termination. |
| Section 6.3, Duplicate Elimination (`main.tex:775-780`) | `KDCInstance.duplicate_elimination_improves` (`IterativeAlgorithm.lean`) | Shrinking a station whose supporting point is already covered by another station preserves coverage and never increases total area. |
| Non-Vacuity Witnesses | `nonvacuity_kdcExtensionArea`, `nonvacuity_staticDC_ip_and_nn`, `nonvacuity_events_lemmas`, `nonvacuity_iterativeTrace_exact` (`Hardness.lean`) | Concrete non-degenerate `n = 2, m = 2` Euclidean instances jointly inhabiting the hypotheses of Theorem 1 (both YES and NO promise-valid instances), Section 5 IP/NN, Lemmas 1–2, and Lemma 3. |

## Module Structure

- [`Defs.lean`](Papers/arxiv_2603_05286/Defs.lean): Euclidean plane geometry, stationary/kinetic DC instances, supporting assignments, piecewise KDC schedules, and Section 5 nearest-neighbor and candidate-disk IP formulations.
- [`Events.lean`](Papers/arxiv_2603_05286/Events.lean): Quadratic distance polynomials, Lemmas 1 and 2, derivative tie-breaking, and the Section 6.2 exponential simultaneous-transition chain.
- [`IterativeAlgorithm.lean`](Papers/arxiv_2603_05286/IterativeAlgorithm.lean): Section 6.3 convexity, lower envelope `ℒ`, Lemma 3 termination bounds, optimality at termination, and duplicate elimination.
- [`GridNormalization.lean`](Papers/arxiv_2603_05286/GridNormalization.lean): Global 2-invariant spaced-grid normalization reducing arbitrary continuous real disk covers on a bipartite 15-spaced grid to unit-disk covers of no greater squared-radius sum.
- [`PiApprox.lean`](Papers/arxiv_2603_05286/PiApprox.lean): Polynomial-time rational upper threshold `piAreaThreshold K ∈ (πK, π(K+1))` via Euler's identity `π/4 = arctan(1/2) + arctan(1/3)` and alternating Taylor remainder bounds.
- [`PlanarGadgets.lean`](Papers/arxiv_2603_05286/PlanarGadgets.lean): `160 × 160` macrocell variable loops, literal wires, combinatorial forcing, and macrocell geometric isolation lemmas.
- [`PlanarIsolation.lean`](Papers/arxiv_2603_05286/PlanarIsolation.lean): Unit-subdivided planar incidence route invariants and cross-gadget unit-distance isolation across variable loops, literal wires, and clause points.
- [`PlanarLayout.lean`](Papers/arxiv_2603_05286/PlanarLayout.lean): Exact equivalence between `ψ.Satisfiable` and continuous Stationary DC coverability within `layoutBudget`.
- [`StaticDCHardness.lean`](Papers/arxiv_2603_05286/StaticDCHardness.lean): Unconditional polynomial-time Karp reductions `ThreeSAT ≤_p StaticDCSq ≤_p StaticDCArea` establishing NP-hardness of Stationary Disk Covering.
- [`Hardness.lean`](Papers/arxiv_2603_05286/Hardness.lean): Section 4 geometric origin-lift construction, polynomial-time reductions establishing **Theorem 1** (`kdcExtensionArea_npHard`, `kdcExtensionSq_npHard`), and non-vacuity witnesses.
