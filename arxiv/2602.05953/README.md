# Competitive Analysis of Online Facility Assignment Algorithms on Discrete Grid Graphs (`arXiv:2602.05953`)

Lean 4 formalization of *"Competitive Analysis of Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and Remediation Strategies"* by Lamya Alif, Raian Tasnim Saoda, Sumaiya Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, and Md Manzurul Hasan (`arXiv:2602.05953`).

## Scope & Summary

Every theorem and definition in this package is formally verified in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

- **Sound definitions, formulations, and theorems formalized in full**:
  - Discrete `r × c` grid graph `gridGraph` (`SimpleGraph.pathGraph r □ SimpleGraph.pathGraph c`), equivalence of graph shortest-path distance with Manhattan `L₁` distance (`main.tex:133`), grid diameter `D = (r - 1) + (c - 1)` (`main.tex:275`), and the Online Facility Assignment (OFA) model (`main.tex:125-158`).
  - CS-Voronoi weighted distance score `D_t(u, f) = d(u, f) - α · remcap_t(f)` (`eq:cs-voronoi-score`), **Proposition (`prop:cs-best-case`, `main.tex:209-216`)**, and concrete grid realizations of the Section 3 Zone-Collapse and Boundary-Oscillation failure modes.
  - Nearest-Available Greedy and Randomized Greedy (via `Cslib.Probability.PMF.uniformOfFinset`), together with the exact Section 4.3 **Oscillation Trap** analysis (`subsec:oscillation`, `main.tex:254-277`) at arbitrary even distance `2m` and grid-diameter scale `D`.
  - **Algorithm 1 (`alg:bmcf`, `main.tex:317-333`)**, exact equivalence between capacitated batch optimality and minimum-cost maximum `s`-`t` flow on `Cslib.Algorithms.Lean.MaxFlow.{Network, CostNetwork, minCostMaxFlow}` (`main.tex:335-358`), and full verification of the worked `3 × 3` numeric example and explicit flow table (`main.tex:362-453`).
- **Refuted key result**:
  - **Lemma (`lem:bmcf-lb`, `main.tex:490-508`)** in Section 5.7 (claiming a worst-case request sequence with `BMCF(σ) ≥ C · Δ`, `OPT(σ) ≤ C`, and competitive ratio `Ω(Δ)` on the 3-facility grid setup) does not hold as stated: we prove a universal constant competitive-ratio upper bound `(Δ - 2) · BMCF(σ) ≤ (5Δ + 6) · OPT(σ)` for *every* valid BMCF execution on this 3-facility instance, formally refuting both the existence of such a sequence (for all `Δ ≥ 8`) and any `Ω(Δ)` ratio. See [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below.

## Refuted Key Results

- **Lemma (`lem:bmcf-lb`)** (`main.tex:490-508`, `arXiv:2602.05953`) — refuted by `Papers.arxiv_2602_05953.lem_bmcf_lb_refuted` and `Papers.arxiv_2602_05953.lem_bmcf_lb_literal_refuted` (no feasible request sequence and Algorithm-1 BMCF execution on the 3-facility setup satisfies `BMCF ≥ C · Δ` and `OPT ≤ C` for `C ≥ 1`, `Δ ≥ 8`, and any `(B, τ)`), derived from the universal constant competitive-ratio upper bound `Papers.arxiv_2602_05953.bmcf_threeFacility_upper_bound` (`(Δ - 2) * exec.totalCost ≤ (5 * Δ + 6) * OPT(σ)` for all `Δ ≥ 3`) and exact optimality `Papers.arxiv_2602_05953.bmcf_threeFacility_eq_opt_of_large_delta` (for `2 * C + 3 ≤ Δ`, `OPT ≤ C`).
- **Lemma (`lem:bmcf-lb`) asymptotic `Ω(Δ)` competitive-ratio claim** (`main.tex:492-493`, `arXiv:2602.05953`) — refuted by `Papers.arxiv_2602_05953.lem_bmcf_lb_not_omega_delta` (no `κ > 0` yields `κ * Δ * OPT(σ) ≤ BMCF(σ)` for arbitrarily large `Δ`), with exact proof-sequence diagnosis `Papers.arxiv_2602_05953.lem_bmcf_lb_prelude_sequence_opt_eq_bmcf` (`OPT = BMCF = C · Δ`) and unconditional standing-hypothesis non-vacuity witness `Papers.arxiv_2602_05953.lem_bmcf_lb_standing_hypotheses_nonvacuous`.

Downstream results not formalized (depend on refuted Lemma `lem:bmcf-lb`): None — no separate formal theorem or corollary in `arXiv:2602.05953` depends on Lemma `lem:bmcf-lb` (Sections 5.8–5.9 and 6 study empirical remediation heuristics H1–H3 and simulation experiments, and the lemma's immediate `Ω(Δ)` competitive-ratio statement is refuted directly by `Papers.arxiv_2602_05953.lem_bmcf_lb_not_omega_delta`).

## Formalization Notes

1. **Section 5.7, Lemma `lem:bmcf-lb` (`main.tex:490-508`, `arXiv:2602.05953`)**:
   In the three-facility grid-line setup (`d(f₀, f₁) = 1`, `d(f₁, f₂) = Δ`, uniform capacity `C ≥ 1`), the proof of Lemma `lem:bmcf-lb` constructs a 3-batch sequence consisting of a prelude of `C` requests at `f₀`, Batch 1 of `C` requests at `f₁`, and Batch 2 of `C` requests at `f₁`. Because the combined sequence contains `3C` requests—matching the total capacity `3C` of all three facilities—any feasible offline assignment on the full sequence must still assign `C` requests to `f₂`. The offline comparison at `main.tex:504-505` routes Batch 1 to `f₀` while omitting the prelude's capacity consumption at `f₀`; accounting for the prelude shows by the triangle inequality (`d(f₀, f₂) ≥ Δ - 1`) that every feasible offline solution incurs cost at least `C · Δ`, so `OPT(σ) = BMCF(σ) = C · Δ` (`Papers.arxiv_2602_05953.lem_bmcf_lb_prelude_sequence_opt_eq_bmcf`).

   More strongly, the claimed `Ω(Δ)` lower bound cannot be achieved by *any* feasible request sequence on this 3-facility setup: using per-batch swap/move optimality, signed cross-cluster imbalance telescoping, and bipartite grid parity between the adjacent facilities `f₀` and `f₁`, `Papers.arxiv_2602_05953.bmcf_threeFacility_upper_bound` proves `(Δ - 2) · exec.totalCost ≤ (5Δ + 6) · OPT(σ)` for every `Δ ≥ 3` and every valid BMCF execution (regardless of `(B, τ)`, arrival times, or tie-breaking). In particular, the competitive ratio is strictly below `8` for all `Δ ≥ 8` (and at most `21` for all `Δ ≥ 3`), and whenever `2C + 3 ≤ Δ` and `OPT(σ) ≤ C`, BMCF matches the exact offline optimum (`Papers.arxiv_2602_05953.bmcf_threeFacility_eq_opt_of_large_delta`). Thus both the literal inequality `BMCF ≥ C · Δ, OPT ≤ C` (for `Δ ≥ 8`) and the asymptotic `Ω(Δ)` competitive-ratio claim are refuted (`lem_bmcf_lb_refuted`, `lem_bmcf_lb_literal_refuted`, `lem_bmcf_lb_not_omega_delta`), with non-vacuity witnessed by `lem_bmcf_lb_standing_hypotheses_nonvacuous`.

2. **Section 4.3, Randomized Greedy on the Oscillation Trap (`main.tex:259-270`, `arXiv:2602.05953`)**:
   On the fixed oblivious two-request sequence `σ = (r₁, f_L)` with two unit-capacity facilities at even distance `2m` and equidistant `r₁`, `Papers.arxiv_2602_05953.OFAInstance.oscillationTrap_randomizedGreedy` proves that Randomized Greedy chooses `f_L` on `r₁` with probability `1/2` (triggering the full cross-distance jump `2m` on `r₂` and total cost `3m = 3 · OPT`) and `f_R` with probability `1/2` (total cost `m = OPT`), yielding exact expected cost `𝔼[RG(σ)] = 2m = 2 · OPT(σ)`. An adaptive adversary observing the first-step coin flip and placing `r₂` at the chosen facility reproduces the full jump `2m` with probability `1` (cost `3m`).

## Modules & Formalized Results

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2602_05953.Defs` | §2 (`125-158`), §4.1 (`235-243`) | `gridGraph`, `gridGraph_dist_eq_manhattanDist`, `gridGraph_diam_eq`, `OFAInstance`, `optCost`, `runOnlineRule`, `runNearestAvailable` |
| `Papers.arxiv_2602_05953.CSVoronoi` | §3 (`165-228`), `prop:cs-best-case` | `csVoronoiScore`, `runCSVoronoi`, `prop_cs_best_case`, `prop_cs_best_case_opt`, `prop_cs_best_case_unit_cap`, `prop_cs_best_case_nonvacuity`, `csVoronoi_zone_collapse`, `csVoronoi_boundary_oscillation` |
| `Papers.arxiv_2602_05953.Greedy` | §4.2–4.3 (`245-277`) | `runRandomizedGreedy`, `expectedAssignmentCost`, `oscillationTrap_optCost`, `oscillationTrap_nearestAvailable`, `oscillationTrap_randomizedGreedy`, `oscillationTrap_exists_grid_diameter_midpoint`, `oscillationTrap_nonvacuity` |
| `Papers.arxiv_2602_05953.BMCF` | §5.1–5.4 (`283-454`), `alg:bmcf` | `bufferBatches`, `BMCFExecution`, `BMCFExecution.IsAlg1Execution`, `bmcfNetwork`, `bmcfArcCost`, `isOptimalForCap_iff_bmcfFlow_isMinCostOfValue`, `bmcfMinCostMaxFlow_yields_optimal`, `workedExample_assignment_optimal`, `workedExample_explicit_flow_optimal` |
| `Papers.arxiv_2602_05953.BMCFThreeFacilityBound` | §5.7 (`480-487`) | `threeFacilityInstance`, `bmcf_threeFacility_upper_bound`, `bmcf_threeFacility_eq_opt_of_large_delta` |
| `Papers.arxiv_2602_05953.BMCFLowerBoundRefutation` | §5.7 (`490-508`), `lem:bmcf-lb` | `lem_bmcf_lb_refuted`, `lem_bmcf_lb_literal_refuted`, `lem_bmcf_lb_not_omega_delta`, `lem_bmcf_lb_prelude_sequence_opt_eq_bmcf`, `lem_bmcf_lb_standing_hypotheses_nonvacuous` |

### Upstream Carriers Reused

- **Mathlib**: `SimpleGraph.pathGraph`, `SimpleGraph.boxProd`, `SimpleGraph.edist_boxProd`, `SimpleGraph.connected_boxProd`, `SimpleGraph.diam`, `PMF`.
- **CSLib**: `Cslib.Probability.PMF.uniformOfFinset`, `uniformOfFinset_apply`, `mem_support_uniformOfFinset_iff`.
- **cslib-frontier**: `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `CostNetwork`, `Network.Flow.flowCost`, `Network.Flow.IsMinCostOfValue`, `minCostMaxFlow`, `minCostMaxFlow_correct`.

## Source & Attribution

- **Title**: *Competitive Analysis of Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and Remediation Strategies*
- **Author(s)**: Lamya Alif, Raian Tasnim Saoda, Sumaiya Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan
- **Copyright**: Copyright © 2026 Lamya Alif, Raian Tasnim Saoda, Sumaiya Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05953 (`arXiv:2602.05953`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
