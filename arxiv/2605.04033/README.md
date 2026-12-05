# Probabilistic-bit Guided CDCL for SAT Solving using Ising Consensus Assumptions

Lean 4 (`v4.36.0`) formalization of the mathematical formulation, p-bit/Ising guidance
mechanisms, assumption-based subcube and BCP analysis, attempt-retry-fallback hybrid CDCL
protocol, and explicit limitation results in Melki Bino, *"Probabilistic-bit Guided CDCL for
SAT Solving using Ising Consensus Assumptions"* (`arXiv:2605.04033`).

All definitions and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on top of canonical `CslibFrontier`, `Mathlib`,
and `TauCeti` carriers.

## Source & Attribution

- **Title**: *Probabilistic-bit Guided CDCL for SAT Solving using Ising Consensus Assumptions*
- **Author(s)**: Melki Bino
- **Copyright**: Copyright © 2026 Melki Bino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04033 (`arXiv:2605.04033`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, equations, algorithmic mechanisms, and
theoretical claims in Sections 1–3 of `main.tex`:

- Boolean-to-spin encoding, clause-violation energy `V(s)`, exact Rosenberg quadratization of
  `(≤ 3)`-CNF formulas into canonical symmetric zero-diagonal quadratic Ising Hamiltonians
  `E(y) = E₀ + hᵀ y + (1/2) yᵀ J y`, and p-bit Gibbs update dynamics (detailed balance and
  hot/cold annealing limits).
- Top-`k` replica ranking by direct CNF violation count, top-sample agreement score
  `s̄_i^(k)`, quality-weighted magnetization `m_i`, top-`H` consensus assumption extraction
  `ρ_pbit`, mean absolute weighted magnetization `q_abs`, and suitability-gate binary label `y`.
- Assumption-based CNF solving `F ∧ a₁ ∧ ⋯ ∧ a_k`, restricted subcube cardinality
  `|Ω(ρ_pbit)| = 2^{n - |ρ_pbit|}`, and unit-propagation (BCP) subcube contraction and conflict
  detection.
- Conflict-budgeted three-stage attempt (`B₁`), retry (`B₂`), and unrestricted fallback hybrid
  CDCL solver wired directly to the verified watched-literal CDCL solver in
  `CslibFrontier.Algorithms.Lean.CDCL.Watched`, with accumulated conflict/propagation counter
  accounting (`N_conf`, `N_prop`), learned-clause reuse soundness, and end-to-end SAT/UNSAT
  soundness and completeness.
- Concrete 3-CNF counterexamples establishing the paper's explicit negative claims (UNSAT under
  assumptions does not imply UNSAT of `F`; low positive energy does not guarantee SAT; full
  agreement and maximal polarization `q_abs = 1` do not guarantee satisfiable assumptions),
  together with an unconditional end-to-end joint non-vacuity witness.

Sections 4 and 5 of the paper report empirical benchmarks on 4,800 SATLIB instances (CBS, RTI,
BMS, flat, sw) run with CaDiCaL/PySAT and an exploratory random-forest classifier; those
experimental measurements are outside the scope of formal proof.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_04033.lean` | Root re-export umbrella for `Papers.arxiv_2605_04033` |
| `Papers/arxiv_2605_04033/IsingEnergy.lean` | Spin bijection, violation energy, Rosenberg `(≤ 3)`-CNF Ising Hamiltonian, p-bit Gibbs rule & detailed balance |
| `Papers/arxiv_2605_04033/Consensus.lean` | Top-`k` ranking, `s̄_i^(k)`, weights `w_r`, magnetization `m_i`, `ρ_pbit`, `q_abs`, and suitability label `y` |
| `Papers/arxiv_2605_04033/SubcubeAndBCP.lean` | Assumption formula `F ∧ ⋀ A`, subcube `Ω(ρ)` of cardinality `2^{n - |ρ|}`, and BCP extension/contraction |
| `Papers/arxiv_2605_04033/HybridCDCL.lean` | Budgeted CDCL, attempt-retry-fallback protocol, counter sums, clause reuse, and end-to-end completeness |
| `Papers/arxiv_2605_04033/Counterexamples.lean` | Concrete 3-CNF limitation proofs, strict BCP contraction witness, and joint pipeline non-vacuity witness |

## Correspondence with `main.tex`

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_04033.*`) |
| :--- | :--- |
| Eqs. (1)–(2), `L280-293`, `L698-700` (counter accumulation) | `HybridOutcome`, `hybridCDCL_counters_eq_sum` |
| Eq. (3), `L309-322` (assumption-based SAT/UNSAT) | `withAssumptions`, `eval_withAssumptions_iff`, `satisfiable_of_satisfiable_withAssumptions`, `not_satisfiable_withAssumptions_iff` |
| Eqs. (4)–(8), `L340-343`, `L453-474` (spin map & `V(s) = 0 ↔ s ⊨ F`) | `boolToSpin`, `clauseViolation`, `totalViolation`, `totalViolation_eq_sum_clauseViolation`, `totalViolation_eq_zero_iff` |
| Eq. (9), `L476-487` (Rosenberg quadratic Ising Hamiltonian) | `IsingHamiltonian`, `rosenbergPenalty`, `rosenbergQuad3`, `cnf3ToIsing`, `cnf3ToIsing_isCanonical`, `cnf3ToIsing_energy_ge_violation`, `cnf3ToIsing_min_energy_eq_violation`, `cnf3ToIsing_zero_energy_iff` |
| Eqs. (10)–(11), `L518-528` (local field & p-bit Gibbs update) | `IsingHamiltonian.localField`, `pbitUpdateProb`, `energy_diff_eq_two_mul_localField`, `pbitUpdateProb_eq_gibbsConditional`, `pbit_detailed_balance`, `pbitUpdateProb_tendsto_one_of_pos`, `pbitUpdateProb_tendsto_zero_of_neg` |
| Eq. (12), `L533-544` (top-`k` ranking & `|s̄_i^(k)| = 1` unanimity) | `topKReplicas`, `topKReplicas_card`, `topKReplicas_optimal`, `topAgreementScore`, `abs_topAgreementScore_le_one`, `abs_topAgreementScore_eq_one_iff` |
| Eq. (13), `L546-554` (quality weights & magnetization `m_i`) | `rawQualityWeight`, `replicaWeight`, `weightedMagnetization`, `replicaWeight_pos`, `sum_replicaWeight_eq_one`, `replicaWeight_lt_iff`, `abs_weightedMagnetization_le_one`, `abs_weightedMagnetization_eq_one_iff` |
| Eq. (14), `L554-559` (top-`H` assumption set `ρ_pbit`) | `consensusAssumptions`, `consensusAssumptions_length_le`, `consensusAssumptions_nodup_vars`, `consensusAssumptions_agrees_topK`, `consensusAssumptions_no_contradiction`, `consensusAssumptions_pairwise_magnetization` |
| Attempt, retry, fallback & clause reuse, `L561-575` | `budgetedCDCL`, `hybridCDCL`, `hybridCDCL_sat`, `hybridCDCL_unsat`, `isSat_hybridCDCL_iff`, `hybridCDCL_fallback_of_unsat`, `assumptionConflictClause_entailed`, `isSat_hybridCDCLWithReuse_iff`, `isSat_pbitGuidedCDCL_iff` |
| Eq. (15), `L577-594` (subcube `|Ω(ρ)| = 2^{n - |ρ|}` & BCP) | `solutionSet`, `restrictedSubcube`, `card_restrictedSubcube`, `card_restrictedSubcube_consensus`, `bcp_conflict_refutes_subcube`, `bcp_subcube_subset`, `card_bcp_subcube_eq`, `bcp_extends_subcube` |
| Eq. (16), `L607-618` (suitability gate label `y`) | `suitabilityLabel`, `suitabilityLabel_eq_true_iff`, `suitabilityLabel_anti` |
| Eq. (17), `L636-643` (mean absolute magnetization `q_abs`) | `meanAbsMagnetization`, `meanAbsMagnetization_nonneg`, `meanAbsMagnetization_le_one`, `meanAbsMagnetization_eq_one_iff` |
| Negative claims & limitations, `L318-320`, `L350-352`, `L644-649` | `unsat_under_assumptions_does_not_imply_unsat`, `low_energy_does_not_guarantee_satisfiable`, `high_agreement_and_full_polarization_do_not_guarantee_sat`, `bcp_strict_subcube_contraction_witness`, `joint_nonvacuity_pipeline_witness` |

## Upstream Reuse

The formalization directly reuses verified propositional logic, unit-propagation, CDCL, and
analysis infrastructure from the upstream libraries:

- **`CslibFrontier.Logics.Propositional.CNF`**: `Literal`, `Clause`, `CNF`, `CNF.eval`,
  `CNF.Satisfiable`, `CNF.countUnsat`, `CNF.countUnsat_eq_zero_iff`, `CNF.relabel`,
  `CNF.satisfiable_relabel`.
- **`CslibFrontier.Logics.Propositional.CNF.Restrict` & `UnitPropagation`**: `CNF.restrict`,
  `CNF.restrictList`, `CNF.applyAssignList`, `CNF.satisfiable_restrictList_iff`,
  `CNF.unitPropagate`, `CNF.unitTrail`, `CNF.eval_unitPropagate_iff`,
  `CNF.not_satisfiable_of_nil_mem_unitPropagate`, `CNF.unitTrail_nodup_vars`.
- **`CslibFrontier.Algorithms.Lean.CDCL.Watched` & `DPLL`**: `CDCL.WExec`, `CDCL.Options`,
  `CDCL.Stats`, `CDCL.loop`, `CDCL.solveWith`, `CDCL.solveWith_sat`, `CDCL.solveWith_unsat`,
  `DPLL.Result`, `DPLL.Result.isSat_iff`, `CNF.checkLRAT`, `CNF.not_satisfiable_of_checkLRAT`.
- **`Mathlib` & `TauCeti`**: `Matrix.IsSymm`, `Real.tanh`, `Real.tanh_eq`, `Real.tanh_lt_one`,
  `Real.tanh_strictMono` (`TauCeti.Analysis.SpecialFunctions.Hyperbolic`), `Real.tendsto_exp_atBot`,
  `Finset`, and `Fintype`.
