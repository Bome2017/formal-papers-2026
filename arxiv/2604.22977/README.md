# A Reinforcement-learning-based Column Generation Algorithm for Integrated Operating Room Planning and Scheduling (`arXiv:2604.22977v1`)

Lean 4 formalization of the mathematical models, reformulation equivalence theorem, backward-pass room assignment algorithm, column-generation master/pricing duality, Hybrid RGA-CG genetic operators, first-fit decoder, Dynamic Multi-Armed Bandit scores, Branch-and-Cut / Benders decomposition cuts, and disruption/buffer-time robustness analysis from `arXiv:2604.22977` (`arXiv:2604.22977v1`, `2026-04-24` e-print).

## Formalization Notes

The notes below record four display-equation and pseudocode boundary discrepancies identified while
formalizing Mahdi Dolatkhah, Hossein Hashemi Doulabi, Walter Rei, and Michel Gendreau,
*A Reinforcement-learning-based Column Generation Algorithm for Integrated Operating Room Planning
and Scheduling*, `arXiv:2604.22977` (`arXiv:2604.22977v1`, `2026-04-24` e-print,
`main.tex`). Each item below is accompanied by a compiling Lean
counterexample on a multi-room `IORPSProblem` instance satisfying all standing assumptions of the
paper (disjoint mandatory and elective surgery sets, positive durations, positive 1-based time
slots, horizon-fitting Table 1 start-slot sets $T_i$, nonempty available room sets, and positive
cost parameters) together with the corresponding amended formulation proved under standard Lean
axioms.

---

### 1. Parenthesized Dual Signs in Eq. (19) and Room-Index Summation in Eq. (20) (`arXiv:2604.22977v1`, Section 6.1, `main.tex` lines 543–560)

- **Source location**:
  - Pricing subproblem objective (Eq. (19), `main.tex` lines 543–546):
    $$\min \left( \sum_{d \in D} c^{\mathrm{OR}} y_d + \sum_{i \in I}\sum_{d \in D:d \leq d_i}\sum_{t \in T_i} c_{it} x_{idt} \right) - \left( \sum_{i \in I_1} \pi^{1}_{i} \sum_{d \le d_i}\sum_{t \in T_i} x_{idt} - \sum_{i \in I_2} \pi^{2}_{i} \sum_{d \le d_i}\sum_{t \in T_i} x_{idt} - \sum_{d \in D} \pi^{3}_{d} \right)$$
  - Single-assignment pricing constraint (Eq. (20), `main.tex` line 552):
    $$\sum_{d \in D:d \leq d_i}\sum_{k \in K_d}\sum_{t \in T_i} x_{idt} \le 1 \qquad \forall\, i \in I$$
- **Note**:
  1. In Eq. (19), placing outer parentheses around the subtracted dual block without changing
     the inner minus signs to plus signs yields $+\sum_{i \in I_2} \pi^2_i (\cdots) + \sum_{d \in D}
     \pi^3_d$ upon expansion, whereas Eq. (24) (`main.tex` lines 557–560) writes the
     intended distributed reduced-cost inequality
     $-\sum_{i \in I_1} \pi^1_i (\cdots) - \sum_{i \in I_2} \pi^2_i (\cdots) - \sum_{d \in D} \pi^3_d
     \le 0$ consistent with linear programming duality of `M-CG` (Eqs. (15)–(18)).
  2. In Eq. (20), the summand $x_{idt}$ carries no operating-room index $k$, so summing over
     $k \in K_d$ multiplies the day-$d$ start indicator by $|K_d|$. On any multi-room day with
     $|K_d| \ge 2$, scheduling surgery $i$ on day $d$ produces $|K_d| \ge 2 > 1$, excluding every
     nonempty daily schedule on day $d$. In addition, daily room bounds $0 \le y_d \le |K_d|$
     (Eq. (14)) are implicit in `S-CG` so that day slices define valid `DailyPattern` columns.
- **Lean counterexample**:
  - `Papers.arxiv_2604_22977.exists_literalEq38_eq39_discrepancy` (`PricingDuality.lean`): on the
    two-room hospital instance `twoRoomHospitalProblem` ($|K_0| = 2$), exhibits dual multipliers
    satisfying $0 \le \pi^1_i$, $0 \le \pi^2_i \le c^{\mathrm{Pos}}$, and $\pi^3_d \le 0$ together
    with a valid single-day schedule satisfying `IsSCGFeasible` with strictly negative reduced cost
    `scgObjective = -200 < 0` (Eq. (24)), while simultaneously violating `satisfiesLiteralEq39`
    ($2 > 1$) and evaluating to `scgObjectiveLiteralEq38 = 600 > 0`.
- **Formalized statement**:
  - `Papers.arxiv_2604_22977.scgObjective`, `Papers.arxiv_2604_22977.IsSCGFeasible`,
    `Papers.arxiv_2604_22977.reducedCost_dayPattern`,
    `Papers.arxiv_2604_22977.exists_dayPattern_reducedCost_lt_zero`, and
    `Papers.arxiv_2604_22977.mcg_global_lp_optimal_of_pricing` (`PricingDuality.lean`).

---

### 2. Multi-Room Summation in `BCMIORPS` Benders Cuts (`arXiv:2604.22977v1`, Appendix C, `main.tex` lines 1857–1880)

- **Source location**:
  - Feasibility no-good cut (Appendix C, `main.tex` line 1858):
    $$\sum_{k \in K_d} \sum_{i \in \hat{I}_d} (1 - x_{idk}) \ge 1$$
  - Optimality cut (Appendix C, `main.tex` lines 1864 and 1874–1878):
    $$\alpha_d \ge \bar{\beta}_d - \bar{\beta}_d \left( \sum_{k \in K_d} \sum_{i \notin \hat{I}_d} x_{idk} + \sum_{k \in K_d} \sum_{i \in \hat{I}_d} (1 - x_{idk}) \right)$$
    where Table 9 (`main.tex` line 1788) defines $\hat{I}_d$ as the set of patients assigned to day
    $d$, and `main.tex` line 1874 states that reproducing the same day-$d$ allocation in the master
    problem makes Part B ($\sum (1 - x_{idk})$ for surgeries assigned to day $d$) equal to zero so
    that the optimality cut reduces to $\alpha_d \ge \bar{\beta}_d$.
- **Note**:
  Under the Appendix C master assignment constraints, each surgery $i \in \hat{I}_d$ scheduled on day $d$
  is assigned to exactly one room $k \in K_d$ ($\sum_{k \in K_d} x_{idk} = 1$), so $1 - x_{idk} = 1$
  on all $|K_d| - 1$ remaining rooms. Summing $(1 - x_{idk})$ over all $k \in K_d$ and
  $i \in \hat{I}_d$ therefore evaluates at the incumbent allocation itself to
  $|\hat{I}_d|(|K_d| - 1)$ (`sum_literalPartB_at_incumbent`). Whenever $|K_d| \ge 2$ and
  $|\hat{I}_d| \ge 1$, the incumbent already satisfies the literal feasibility no-good cut, and the literal optimality cut
  reduces at the incumbent to $\alpha_d \ge \bar{\beta}_d(1 - |\hat{I}_d|(|K_d| - 1)) \le 0$ rather
  than $\alpha_d \ge \bar{\beta}_d$.
- **Lean counterexample**:
  - `Papers.arxiv_2604_22977.sum_literalPartB_at_incumbent` and
    `Papers.arxiv_2604_22977.exists_literalBendersCut_incumbent_failure` (`BranchCut.lean`): on a
    two-room, two-surgery `IORPSProblem` and feasible `m : BCMIORPSMasterSolution P` with
    `m.α 0 = 0 < 100 = βBar`, both `satisfiesLiteralNoGoodCut` and `satisfiesLiteralBendersOptCut`
    hold at `(m.x, m.α 0)` itself.
- **Amended formulations**:
  - Day-aggregated cuts summing $1 - \sum_{k \in K_d} x_{idk}$ over $i \in \hat{I}_d$:
    `Papers.arxiv_2604_22977.satisfiesDayNoGoodCut`,
    `Papers.arxiv_2604_22977.not_satisfiesDayNoGoodCut_at_incumbent`,
    `Papers.arxiv_2604_22977.satisfiesDayBendersOptCut`, and
    `Papers.arxiv_2604_22977.satisfiesDayBendersOptCut_at_incumbent` (`BranchCut.lean`).
  - Surgery-room pair-indexed cuts summing $1 - x_{idk}$ over incumbent assigned pairs
    $S \subseteq I \times K_d$, proved valid for the concrete day-$d$ recourse value function
    `bcmiopsSubproblemValue`: `Papers.arxiv_2604_22977.satisfiesNoGoodCut_iff_ne`,
    `Papers.arxiv_2604_22977.satisfiesBendersOptCut_at_incumbent`,
    `Papers.arxiv_2604_22977.satisfiesBendersOptCut_off_incumbent`,
    `Papers.arxiv_2604_22977.bendersOptCut_rhs_eq_neg_nat_mul`, and
    `Papers.arxiv_2604_22977.isBendersCut_bcmiopsSubproblemValue` (`BranchCut.lean`).

---

### 3. Room Scoping and Overtime Coupling in the `BCMIORPS` Subproblem (`arXiv:2604.22977v1`, Appendix C, `main.tex` lines 1831–1844)

- **Source location**:
  - Room disjunctive sequencing constraints (Appendix C, `main.tex` lines
    1833–1834):
    $$c_i \ge c_{i'} + t_i - M(1 - y_{ii'} + x_i + x_{i'}), \quad c_{i'} \ge c_i + t_{i'} - M(y_{ii'} + x_i + x_{i'}) \qquad \forall\, k \in K_d,\; \forall\, i, i' \in \hat{I}_d : i > i'$$
  - Daily subproblem constraints (Appendix C, `main.tex` lines 1831–1844).
- **Note**:
  1. Quantifying the room disjunctive sequencing constraints over all pairs $i, i' \in \hat{I}_d$ rather than restricting to
     surgeries assigned to the same room $k$ ($\hat{I}_{dk}$) forces surgeries scheduled in distinct
     operating rooms on day $d$ to be sequenced non-overlappingly within $[0, |T|]$.
  2. The Appendix C daily subproblem constraints omit a linking inequality $c_i - |T_1| \le o_{dk} + M x_i$
     coupling surgery completion times to room overtime $o_{dk}$, allowing $o_{dk} = 0$ and
     $\beta_d = 0$ even when mandatory surgery durations exceed $|T_1|$.
- **Lean counterexamples**:
  - `Papers.arxiv_2604_22977.exists_literalSubproblem_multiRoom_infeasible` (`BranchCut.lean`):
    on a two-room, single-day, two-mandatory-surgery `IORPSProblem` where each surgery has duration
    $|T| = 2$ in a distinct room, `Nonempty (MIORPSSchedule P)` holds with zero overtime whereas
    `IsBCMIORPSSubproblemFeasible` has no solution for any Big-$M$ parameter.
  - `Papers.arxiv_2604_22977.exists_literalSubproblem_uncoupled_overtime` (`BranchCut.lean`):
    on a two-room `IORPSProblem` with $|T_1| = 2$, $|T_2| = 1$, and mandatory duration $3 > |T_1|$,
    `IsBCMIORPSSubproblemFeasible` admits $o = 0$ and $\beta = 0$ whereas every
    `IsBCMIORPSSubproblemRoomFeasible` solution forces $1 \le o_0$ and $c^{\mathrm{Ovt}} \le \beta$.
- **Formalized statement**:
  - `Papers.arxiv_2604_22977.IsBCMIORPSSubproblemRoomFeasible`,
    `Papers.arxiv_2604_22977.bcmiopsSubproblemRoom_nonoverlap`,
    `Papers.arxiv_2604_22977.bcmiopsSubproblemRoom_overtime_lower`, and
    `Papers.arxiv_2604_22977.bcmiopsSubproblemValue` (`BranchCut.lean`).

---

### 4. Implicit Per-Room Capacity in `APMIORPS` and Unoccupied Target Rooms in Algorithm 1 (`arXiv:2604.22977v1`, Appendix A, Algorithm 1, `main.tex` lines 1524–1583)

- **Source location**:
  - Disaggregated formulation `APMIORPS` (Appendix A, `main.tex` lines
    1524–1535) and Step 1 (`main.tex` lines 1539, 1546).
  - Room-modification pseudocode (Algorithm 1, `main.tex` lines 1568–1575), line 8:
    $i^* := \arg\{ a \in I : x'_{adk(t-t')} = 1\}$.
- **Note**:
  1. The displayed `APMIORPS` constraints (Eqs. (9)–(14) together with the Appendix A disaggregated balance and continuity equations summed
     over $k \in K$) omit explicit per-room non-overlap $\sum_{i \in I : d \le d_i} x'_{idkt} \le 1$
     and coupling to the $y_d$ opened rooms in $K_d$. While projecting `(x, x', y, z)` onto
     `(x, y, z)` still recovers `PMIORPS` whenever $K \neq \emptyset$
     (`exists_literalAPMIORPS_iff_isPMIORPSFeasible`), $x'_{idkt}$ alone can place concurrent
     surgeries into the same room $k$ at the same slot $t$, violating `MIORPS` Eq. (4).
  2. In Algorithm 1 line 8, when backward-aligning surgery $i$ to its completion-slot room $k$ at an
     earlier slot $t - t'$, room $k$ may be unoccupied at slot $t - t'$, leaving
     $\{a \in I : x'_{adk(t-t')} = 1\}$ empty.
- **Lean counterexamples**:
  - `Papers.arxiv_2604_22977.exists_literalAPMIORPS_room_collision` (`DisaggregatedModel.lean`):
    on `twoRoomHospitalProblem`, exhibits an `x'` satisfying `IsLiteralAPMIORPSFeasible` on
    `twoRoomPMIORPSWitness` in which two distinct mandatory surgeries occupy room $0$ simultaneously
    at slot $1$.
  - `Papers.arxiv_2604_22977.exists_slotwiseRoomAssign_idle_target_room`
    (`DisaggregatedModel.lean`): exhibits a valid two-room slotwise assignment where target room $1$
    is idle at preceding slot $1$.
- **Amended formulations**:
  - Room-capacitated `APMIORPS` equivalence: `Papers.arxiv_2604_22977.IsAPMIORPSFeasible`,
    `Papers.arxiv_2604_22977.exists_apmiorps_iff_exists_miorps`, and
    `Papers.arxiv_2604_22977.apmiorpsObjectiveSet_eq_miorpsObjectiveSet`
    (`DisaggregatedModel.lean`).
  - Transposition-based backward pass handling both occupied and idle target rooms and giving a
    direct constructive lift from `PMIORPS` to `MIORPS`:
    `Papers.arxiv_2604_22977.reassignSurgeryRoom`,
    `Papers.arxiv_2604_22977.backwardRoomPass_spec`,
    `Papers.arxiv_2604_22977.PMIORPSSchedule.toMIORPSScheduleAlg1`, and
    `Papers.arxiv_2604_22977.miorpsObjective_toMIORPSScheduleAlg1` (`DisaggregatedModel.lean`).

## Source & Attribution

- **Title**: *A Reinforcement-learning-based Column Generation Algorithm for Integrated Operating Room Planning and Scheduling*
- **Author(s)**: Mahdi Dolatkhah, Hossein Hashemi Doulabi, Walter Rei, Michel Gendreau
- **Copyright**: Copyright © 2026 Mahdi Dolatkhah, Hossein Hashemi Doulabi, Walter Rei, Michel Gendreau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22977 (`arXiv:2604.22977`, `arXiv:2604.22977v1`, `2026-04-24`; arXiv `math.OC` 2026; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2604_22977.lean` and `Papers/arxiv_2604_22977/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2604_22977` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` declarations and zero external megatheorem axioms:

- **Deterministic IORPS formulations (`Formulations.lean`)**: Formalizes the problem instance `IORPSProblem` (mandatory and elective surgery sets $I = I_1 \cup I_2$, surgeons $L$ with eligible subsets $I'_l$ and daily capacities $a_{ld}$, planning horizon days $D$, daily available operating rooms $K_d \subseteq K$, regular and overtime time slots $T = T_1 \cup T_2$, feasible surgery start slots $T_i$, positive durations $t_i$, due dates $d_i$, and cost parameters $c^{\mathrm{Pos}}, c^{\mathrm{OR}}, c^{\mathrm{Ovt}}$), piecewise overtime slot cost `overtimeUnits` and `IORPSProblem.surgeryCost`, the four-index MILP `MIORPS` (`IsMIORPSFeasible`, `miorpsObjective`, `MIORPSSchedule`), the three-index reduced MILP `PMIORPS` (`IsPMIORPSFeasibleInt`, `IsPMIORPSFeasible`, `isPMIORPSFeasibleInt_iff_of_allSlots_nonempty`, `pmiorpsObjective`, `PMIORPSSchedule`), and the objective-preserving forward projection `MIORPSSchedule.toPMIORPSSchedule`.
- **Theorem 5.1 reformulation equivalence & sharpness (`Reformulation.lean`)**: Proves Theorem 5.1 by constructing the daily interval conflict graph `dailyConflictGraph` on `PaperLib.Combinatorics.IntervalGraph.Basic`, bounding clique size via Helly's property and daily OR capacity (`card_le_of_isClique_dailyConflictGraph`), coloring via interval-graph perfection (`colorable_dailyConflictGraph`), and lifting any `PMIORPSSchedule` to an `MIORPSSchedule` with identical objective (`PMIORPSSchedule.toMIORPSSchedule`, `miorpsObjective_toMIORPSSchedule`). Deduced corollaries establish full equivalence of feasibility (`exists_miorps_iff_exists_pmiorps`), achievable objective sets (`miorpsObjectiveSet_eq_pmiorpsObjectiveSet`), optimal values (`sInf_pmiorpsObjective_eq_sInf_miorpsObjective`), and optimal schedules (`isMinOn_pmiorps_iff_isMinOn_miorps`), together with zero-duration sharpness (`exists_zero_duration_pmiorps_not_miorps`) and a certified optimal multi-room, multi-day, multi-surgeon hospital instance (`twoRoomHospitalProblem`, `twoRoomHospitalProblem_startSlots_eq`, `exists_twoRoomHospitalProblem_overtime_schedule`, `isMinOn_twoRoomPMIORPSWitness`).
- **Appendix A disaggregated `APMIORPS` & Algorithm 1 backward room pass (`DisaggregatedModel.lean`)**: Formalizes both the room-capacitated disaggregated model `IsAPMIORPSFeasible` (`APMIORPSSchedule`, proving full three-way equivalence with `PMIORPS` and `MIORPS`) and the literal printed constraints `IsLiteralAPMIORPSFeasible`, plus Appendix A's constructive backward-pass room-modification algorithm (`backwardRoomPass`, `backwardRoomPass_spec`) and a direct constructive lift `PMIORPSSchedule.toMIORPSScheduleAlg1` (`miorpsObjective_toMIORPSScheduleAlg1`) independent of interval-graph coloring.
- **Column generation master problem, pricing subproblem & LP duality (`ColumnGeneration.lean`, `PricingDuality.lean`)**: Formalizes daily schedule patterns (`DailyPattern`, `patternCost`, `PatternCovers`), the master problem `M-CG` and its LP relaxation (`IsMCGFeasible`, `IsMCGLPFeasible`, `MCGSchedule`), exact optimal-value agreement over the finite normalized pattern pool (`allDailyPatterns`, `sInf_mcgObjective_allDailyPatterns_eq`), weak LP duality (`mcgDualObjective_le_mcgObjective`), global LP stopping optimality when no negative-reduced-cost pattern exists (`mcg_global_lp_optimal_of_pricing`), primal-dual lower-bound and integer upper-bound sandwiches at column-generation convergence (`mcg_converged_bounds_pmiorps`, `mcg_converged_sInf_sandwich`), the multi-day pricing subproblem `S-CG` (`scgObjective`, `scgDayObjective`, `IsSCGFeasible`, `exists_dayPattern_reducedCost_lt_zero`), and a certified zero-duality-gap global LP optimality witness (`twoRoom_mcg_global_lp_optimal_witness`).
- **Hybrid RGA-CG genetic operators, heuristics & Dynamic Multi-Armed Bandit (`GeneticOperators.lean`, `GeneticBandit.lean`)**: Formalizes finite arm types `CrossoverOp` and `MutationOp`, all three permutation crossovers (`partiallyMappedCrossoverPMX`, `orderCrossoverOX1`, `orderBasedCrossoverOX2`), all four permutation mutations (`swapListPositions`, `insertListPos`, `invertListSublist`, `scrambleListSublist`), and unified dispatch (`CrossoverOp.apply`, `MutationOp.apply`) with `List.Nodup` and `List.Perm` preservation; priority dispatching rules (`dueDateDurationLe`, `lptLe`, `sptLe`, `eddLe`, `lptEddLe`), Phase 1 and Phase 2 chromosomes with crossover/mutation actions, the constructive greedy first-fit decoder (`firstFitSchedule`, `firstFitSchedule_greedy_unscheduled`, `FirstFitSchedule.toPMIORPSSchedule`), daily OR-cap local-search enhancement (`capDayRoomsProblem`, `capDayRooms_toPMIORPSSchedule`), roulette-wheel parent selection (`rouletteProb`), and D-MAB UCB / normalized MCB scores and shift-reset dominance (`meanConfidenceBound`, `ucbScore`, `normalizedMCB`, `crossoverNormalizedMCB`, `mutationNormalizedMCB`, `dominatesByHalf`).
- **Branch-and-Cut / Benders decomposition (`BranchCut.lean`)**: Formalizes the `BCMIORPS` master problem (`IsBCMIORPSMasterFeasible`, `BCMIORPSMasterSolution`, relaxation projection `MIORPSSchedule.toBCMIORPSMaster`, `bcmiopsMasterObjective_toBCMIORPSMaster`), literal and room-scoped daily sequencing subproblems (`IsBCMIORPSSubproblemFeasible`, `IsBCMIORPSSubproblemRoomFeasible`), the concrete day-$d$ subproblem recourse value function (`dayAssignedOf`, `roomAssignedOf`, `bcmiopsSubproblemValue`), and literal vs. repaired Benders feasibility and optimality cuts connected directly to `Optimization.IsBendersCut` from `PaperLib.Optimization.Benders.Basic` (`satisfiesDayNoGoodCut`, `satisfiesDayBendersOptCut`, `satisfiesNoGoodCut`, `satisfiesBendersOptCut`, `bendersOptCut_rhs_eq_neg_nat_mul`, `isBendersCut_bcmiopsSubproblemValue`).
- **Disruption & duration-buffer robustness (`Disruption.lean`)**: Formalizes exogenous same-day emergency insertions (`insertEmergencyProblem`, `insertEmergency_feasible_restrict`, `insertEmergency_objective_le`), endogenous priority escalation via due-date tightening (`tightenDueDatesProblem`, `tightenDueDates_feasible_subset`, `tightenDueDates_objective_le`), rolling-horizon near-term freezing (`IsRollingHorizonFrozen`, `rollingHorizonFreeze_elective_not_postponed`), and contiguous regular-shift time buffers together with schedule-level realized overtime and objective evaluation under stochastic surgery durations (`bufferedProblem`, `bufferedProblem_allSlots_eq_Icc`, `bufferedFeasible_antitone`, `realizedDuration`, `realizedDuration_bounds`, `realizedOvertimeUnits`, `realizedPMIORPSOvertimeCost`, `realizedPMIORPSObjective`, `realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer`, `regularShift_no_spillover_iff`).
- **Computational tables outside formalization scope**: Empirical CPLEX/Béluga cluster execution tables, Bayesian Optimization hyperparameter tuning tables, and numerical instance averages in Section 7 report experimental evaluations rather than mathematical theorems.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Sections 3–4: Problem definition & `MIORPS` (Table 1, Eqs. (1)–(7)) | `Formulations.lean` | `IORPSProblem`, `overtimeUnits`, `IORPSProblem.surgeryCost`, `IsActiveSlot`, `miorpsObjective`, `IsMIORPSFeasible`, `MIORPSSchedule` |
| Section 5: Proposed `PMIORPS` & Theorem 5.1 (Table 2, Eqs. (8)–(14), Theorem 5.1) | `Formulations.lean`, `Reformulation.lean` | `pmiorpsObjective`, `IsPMIORPSFeasibleInt`, `IsPMIORPSFeasible`, `isPMIORPSFeasibleInt_iff_of_allSlots_nonempty`, `MIORPSSchedule.toPMIORPSSchedule`, `dailyConflictGraph`, `PMIORPSSchedule.toMIORPSSchedule`, `exists_miorps_iff_exists_pmiorps`, `miorpsObjectiveSet_eq_pmiorpsObjectiveSet`, `sInf_pmiorpsObjective_eq_sInf_miorpsObjective`, `isMinOn_pmiorps_iff_isMinOn_miorps`, `twoRoomHospitalProblem` |
| Section 6.1: Column generation `M-CG` & `S-CG` (Table 3, Eqs. (15)–(24)) | `ColumnGeneration.lean`, `PricingDuality.lean` | `DailyPattern`, `patternCost`, `PatternCovers`, `IsMCGFeasible`, `IsMCGLPFeasible`, `allDailyPatterns`, `sInf_mcgObjective_allDailyPatterns_eq`, `reducedCost`, `IsMCGDualFeasibleOn`, `mcgDualObjective_le_mcgObjective`, `mcg_global_lp_optimal_of_pricing`, `mcg_converged_bounds_pmiorps`, `scgObjective`, `IsSCGFeasible`, `exists_dayPattern_reducedCost_lt_zero`, `twoRoom_mcg_global_lp_optimal_witness` |
| Sections 6.2–6.3, 7.4.1 & Appendices B, D: Hybrid RGA-CG & D-MAB (Eq. (25) and D-MAB score equations) | `GeneticOperators.lean`, `GeneticBandit.lean` | `CrossoverOp`, `MutationOp`, `partiallyMappedCrossoverPMX`, `orderCrossoverOX1`, `orderBasedCrossoverOX2`, `swapListPositions`, `insertListPos`, `invertListSublist`, `scrambleListSublist`, `CrossoverOp.apply`, `MutationOp.apply`, `dueDateDurationLe`, `lptLe`, `sptLe`, `eddLe`, `lptEddLe`, `Phase1Chromosome`, `Phase2Chromosome`, `firstFitSchedule`, `firstFitSchedule_greedy_unscheduled`, `capDayRoomsProblem`, `rouletteProb`, `meanConfidenceBound`, `ucbScore`, `normalizedMCB`, `crossoverNormalizedMCB`, `mutationNormalizedMCB`, `dominatesByHalf` |
| Sections 7.4.3–7.4.4: Disruption & buffer analysis (buffer-time formulation) | `Disruption.lean` | `insertEmergencyProblem`, `insertEmergency_feasible_restrict`, `insertEmergency_objective_le`, `tightenDueDatesProblem`, `tightenDueDates_feasible_subset`, `tightenDueDates_objective_le`, `IsRollingHorizonFrozen`, `rollingHorizonFreeze_elective_not_postponed`, `bufferedProblem`, `bufferedProblem_allSlots_eq_Icc`, `bufferedFeasible_antitone`, `realizedDuration`, `realizedDuration_bounds`, `realizedOvertimeUnits`, `realizedPMIORPSObjective`, `realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer`, `regularShift_no_spillover_iff` |
| Appendix A: Proof of Theorem 5.1 (`APMIORPS` equations, Algorithm 1) | `DisaggregatedModel.lean` | `IsAPMIORPSFeasible`, `APMIORPSSchedule`, `exists_apmiorps_iff_exists_miorps`, `apmiorpsObjectiveSet_eq_miorpsObjectiveSet`, `IsLiteralAPMIORPSFeasible`, `backwardRoomPass`, `backwardRoomPass_spec`, `PMIORPSSchedule.toMIORPSScheduleAlg1`, `miorpsObjective_toMIORPSScheduleAlg1` |
| Appendix C: `BCMIORPS` & Benders cuts (Table 9, master/subproblem/Benders-cut equations) | `BranchCut.lean` | `IsBCMIORPSMasterFeasible`, `BCMIORPSMasterSolution`, `MIORPSSchedule.toBCMIORPSMaster`, `bcmiopsMasterObjective_toBCMIORPSMaster`, `IsBCMIORPSSubproblemFeasible`, `IsBCMIORPSSubproblemRoomFeasible`, `bcmiopsSubproblemValue`, `satisfiesDayNoGoodCut`, `satisfiesDayBendersOptCut`, `satisfiesNoGoodCut`, `satisfiesBendersOptCut`, `bendersOptCut_rhs_eq_neg_nat_mul`, `isBendersCut_bcmiopsSubproblemValue` |
