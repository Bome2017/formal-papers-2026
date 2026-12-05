# Contested Cluster Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction

## Source & Attribution

- **Title**: *Contested Cluster Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
- **Author(s)**: Karthik Sheshadri
- **Copyright**: Copyright © 2026 Karthik Sheshadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16063 (`arXiv:2606.16063`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, identities, propositions, observations,
theorems, and corollaries of Karthik Sheshadri's preprint `arXiv:2606.16063` in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
extra axioms.

Empirical DPLL experiments, random-instance traces, and benchmark tables reported in Sections 4.3,
5.1–5.5 (including Empirical finding 5.1 on the unspecified seed-7 reference instance), 6.1, and
7.1 are computational observations rather than mathematical theorems and are not formalized. The
mathematical definitions of trace metrics, static contestedness, and the CCS enumeration heuristic
in Sections 4.1, 4.2, and 5.4 are formalized in full.

## Module Structure

- `Papers/arxiv_2606_16063.lean`: Umbrella entrypoint re-exporting all modules.
- `Papers/arxiv_2606_16063/Defs.lean`: Solution sets, backbones, cluster-frozen selectors, local
  ambiguity (mutual information and total variation), local contestation, contested cluster
  selectors (Definitions 3.1–3.3 and Remark 3.4), DPLL trace metrics, static contestedness score,
  and selector-set enumeration (Sections 2.2, 3, 4, 5.4).
- `Papers/arxiv_2606_16063/Reduction.lean`: Standard variable-gadget plus clause-triangle Karp
  reduction from 3-SAT to Vertex Cover and Proposition 6.1 preserving non-backbone status and
  clause conflicts (Section 6.2).
- `Papers/arxiv_2606_16063/ControlsAndUCSC.lean`: XORSAT affine normal form and Observation 7.1,
  2-SAT implication-graph backbone characterization and equality chain `F_n`, search and
  parametric safe coordinate exposers (Definitions 8.1–8.2), unavoidable contested selector cost
  `UCSC` (Definition 8.3), and Schaefer polymorphism separation between 3-XORSAT and full 3-SAT
  (Sections 7–8).
- `Papers/arxiv_2606_16063/Feram.lean`: Free-order and ordered eraser RAMs (Definition 9.1),
  conditional min-entropy, Theorem 9.2 (deterministic and randomized ordered FERAM lower bounds),
  Corollary 9.3, and an exact tightness witness (Section 9).
- `Papers/arxiv_2606_16063/Sharpe.lean`: Mean, variance, and Proposition 11.1 showing magnitude
  invariance of the Sharpe ratio for two-point churn variables (Section 11).

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2606_16063.*`) |
| :--- | :--- |
| Solution set & backbones (§2.2, L107–111) | `solSet`, `IsBackbone`, `IsNonBackbone` |
| Definition 3.1: Cluster-frozen selector (L131–142) | `IsClusterFrozenSelector`, `mutualInfo_ge_of_isClusterFrozenSelector`, `mutualInfo_selector_le_one`, `isNonBackbone_of_isClusterFrozenSelector` |
| Local ambiguity & TV estimator bound (§3.2, L148–156) | `IsLocallyUnreconstructableMI`, `IsLocallyUnreconstructableTV`, `localEstimator_le_half_add_half_tv` |
| Definition 3.2: Local contestation (L164–174) | `IsLocallyContested`, `isLocallyContested_iff_div`, `isLocallyContested_iff_mul` |
| Definition 3.3: Contested cluster selector (L176–178) | `IsContestedClusterSelector` |
| Remark 3.4: Separation from total variation (L180–182) | `exists_tv_zero_not_locallyContested`, `exists_contestedClusterSelector_with_tv_one` |
| DPLL trace metrics & static contestedness (§4.1–4.2, L188–215) | `DPLLTrace`, `meanChurn`, `conflictFreq`, `conflictIncidence`, `cwChurn`, `staticContestedness`, `staticContestedness_eq_min` |
| CCS enumeration heuristic (§5.4, L292–310) | `restrictCNF`, `ccsEnumeration_satisfiable_iff` |
| Proposition 6.1: 3-SAT → VC reduction preservation (L342–348) | `karpGraph`, `karp_satisfiable_iff_exists_feasibleCover`, `karp_satisfiable_iff_vertexCoverNum_le`, `karp_nonBackbone_iff_literal_true`, `karp_nonBackbone_iff_literalPair`, `karp_clauseConflict_forces_full_triangle`, `karp_clauseConflict_no_feasibleCover`, `karp_clauseConflict_iff_gadget_unsat` |
| XORSAT affine normal form (§7.1, L356–360) | `XorSystem`, `XorSystem.solSet_eq_affine`, `exists_xorsat_freeCoordinates` |
| Observation 7.1: Local silence vs. contestation (L366–368) | `xorUnitProp`, `xorUnitProp_eq_none_of_unassigned`, `xorsat_freeVar_locallySilent_witness` |
| 2-SAT implication graph & chain `F_n` (§7.2, L370–380) | `twoSAT_forcedFalse_iff`, `twoSAT_forcedTrue_iff`, `twoSAT_isNonBackbone_iff`, `equalityChain`, `equalityChain_eval_iff`, `equalityChain_solSet_card`, `equalityChain_isNonBackbone`, `equalityChain_tv_zero` |
| Definition 8.1: Search SCE & search equivalence (L385–389) | `SearchSCE`, `searchFromSCE_sound_complete`, `trivialSearchSCE_of_search`, `twoSAT_searchSCE` |
| Definition 8.2: Parametric SCE & XORSAT instance (L391–393) | `ParametricSCE`, `xorsat_parametricSCE` |
| Definition 8.3: Unavoidable contested selector cost (L395–403) | `ucsc`, `expectedUCSC`, `ucsc_antitone`, `ucsc_eq_zero_iff`, `exists_ucsc_attained` |
| Schaefer polymorphism separation (§8.1, L407–412) | `xorsat_hasSchaeferPolymorphism`, `threeSAT_not_hasSchaeferPolymorphism` |
| Definition 9.1: Free-order & ordered FERAM (L417–419) | `FreeOrderERAM`, `OrderedFERAM`, `FreeOrderERAM.runFrom_congr_on_rem`, `FreeOrderERAM.run_eq_toOrderedFERAM` |
| Theorem 9.2: Ordered FERAM lower bound (L423–451) | `condMinEntropy`, `avgCondMinEntropy`, `orderedFERAM_cond_success_le`, `orderedFERAM_success_le`, `orderedFERAM_success_le_of_avgCondMinEntropy`, `randomizedOrderedFERAM_success_le` |
| Corollary 9.3: Sub-1/2 success bound (L453–455) | `orderedFERAM_success_lt_half`, `randomizedOrderedFERAM_success_lt_half` |
| Proposition 11.1: Sharpe ratio magnitude invariance (L479–489) | `sharpeRatio`, `integral_of_hasLaw_bernoulliMeasure_churn`, `variance_of_hasLaw_bernoulliMeasure_churn`, `sharpeRatio_of_hasLaw_bernoulliMeasure`, `sharpeRatio_indep_of_churn_magnitude` |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating them:

- `Mathlib`: `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.IsNIndepSet`,
  `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.variance`, `ProbabilityTheory.HasLaw`,
  `AffineSubspace`, `ZMod 2`, `Module.Dual`, and `Module.finrank`.
- `TauCeti`: `TauCeti.Probability.variance_id_bernoulliMeasure`.
- `Cslib` & `CslibFrontier`: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.Implies`,
  `Cslib.Logic.PL.CNF.satisfiable_of_width_le_two`, `Cslib.Algorithms.Lean.TwoSAT.solveFin`,
  `Cslib.Logic.PL.CSP.HasSchaeferPolymorphism`, `Cslib.Logic.PL.CSP.paritySem`,
  `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.conditionalEntropy`,
  `Cslib.Probability.PMF.mutualInfo`, `Cslib.Probability.PMF.minEntropy`,
  `Cslib.Probability.PMF.conditionalSnd`, and `Cslib.Probability.PMF.instMetricSpace`.
