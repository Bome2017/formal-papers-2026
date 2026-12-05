# Preference-Based Constraint Handling for Multi-Objective Design-Decision Optimisation

Formalization in Lean 4 of E. Özer and A. R. M. Wolfert, *Preference-Based Constraint Handling for Multi-Objective Design-Decision Optimisation: Acceptability Relaxation and Feasibility Guidance* (`arXiv:2611.12503v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 4.2 (`main.tex`, `arXiv:2611.12503v1`, Eq. `eq:scaled-total-violation`, lines 459–467) — Nonnegative vs. strictly positive violation weights**:
   - **Source statement**: The scaled total violation is defined with $s_j > 0$, $\alpha_j \ge 0$, and $\sum_{j=1}^J \alpha_j = 1$, followed by the claim that "$v(\mathbf{x}) = 0$ if and only if design $\mathbf{x}$ satisfies all hard constraints, whereas $v(\mathbf{x}) > 0$ indicates infeasibility."
   - **Note**: When $\alpha_j \ge 0$ is permitted with $J \ge 2$, a constraint $j$ assigned weight $\alpha_j = 0$ makes zero contribution to $v(\mathbf{x})$. Consequently, an infeasible design violating only zero-weighted constraints still satisfies $v(\mathbf{x}) = 0$. The forward implication ("feasible $\implies v(\mathbf{x}) = 0$") holds unconditionally for $\alpha_j \ge 0$, whereas the reverse implication ("$v(\mathbf{x}) = 0 \implies$ feasible") requires strict positivity $\alpha_j > 0$ for all $j$.
   - **Lean counterexample**: `Papers.arxiv_2611_12503.scaledViolation_zero_not_feasible_counterexample` in [FeasibilityGuidance.lean](Papers/arxiv_2611_12503/FeasibilityGuidance.lean) constructs two hard constraints with $s = (1, 1)$, $\alpha = (1, 0)$ (satisfying $s_j > 0$, $\alpha_j \ge 0$, $\sum_j \alpha_j = 1$), and $h(\mathbf{x}) = (-1, 1)$, yielding `scaledViolation h s α 0 = 0` while `0 < h 0 1`.
   - **Formalized statement**: `Papers.arxiv_2611_12503.scaledViolation_eq_zero_iff` and `Papers.arxiv_2611_12503.scaledViolation_pos_iff` prove the exact biconditionals under the strengthened hypothesis $\forall j,\, 0 < \alpha_j$.

## Source & Attribution

- **Title**: *Preference-Based Constraint Handling for Multi-Objective Design-Decision Optimisation: Acceptability Relaxation and Feasibility Guidance*
- **Author(s)**: E. Ozer, A.R.M. Wolfert
- **Copyright**: Copyright © 2026 E. Ozer, A.R.M. Wolfert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12503 (`arXiv:2611.12503v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, propositions, equivalence proofs, dominance arguments, and case-study verifications in `arXiv:2611.12503v1` under standard Lean axioms, connecting to canonical multi-objective scalarization (`Multiobjective.weightedObj`, `Multiobjective.normalizedWeightedObj`) and preference-order (`Order.IsPreferenceRel`) carriers:

- **Acceptability-limit relaxation (Sections 2.1–2.3)**: minimum required relaxation $r_i(\mathbf{x}) = \max\{0, y_i(\mathbf{x}) - L_i\}$, linear relaxation preference $p_{\Delta i}$, piecewise linear/exponential curve `modifiedPref` (range $[0, 100]$, antitonicity, strict antitonicity on $[a, U]$, and continuity), optimality of $r_i(\mathbf{x})$ in Approach 1, exact equivalence of Approach 1 and Approach 2 (`combinedCurve`), default-weight and Design C checks, and a two-design separation witness when Approach 2 uses a directly specified `modifiedPref` curve.
- **Non-stalemate opportunity and dominance (Section 3)**: dominance of costlier-and-slower designs, localization of strictly improving relaxed designs to single-limit relaxation regions, monotonicity of the achievable maximum under feasible-set widening, and verification of the five-alternative opportunity case study (`G, H, F, J, K`).
- **Hard-constraint feasibility guidance (Section 4)**: scaled total violation $v(\mathbf{x})$ (including the strict positivity condition $\alpha_j > 0$ documented in `## Formalization Notes`), constant guidance on feasible designs, bounds and trade-off behavior of the infeasible search score $\Phi(\mathbf{x})$, and proof that the modified constraint-dominance relation $\succ$ forms a strict weak order (`IsStrictWeakOrder`) whose weak companion satisfies `Order.IsPreferenceRel`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sections 2.1–2.3, 4.2–4.3 | [Defs.lean](Papers/arxiv_2611_12503/Defs.lean) | `requiredRelaxation`, `relaxPref`, `modifiedPref`, `approach1Feasible`, `approach1Obj`, `approach2Feasible`, `approach2Obj`, `combinedCurve`, `scaledViolation`, `infeasibleSearchScore`, `constraintDominance`, `constraintWeakPref` |
| Sections 2.1–2.3, 3 | [AcceptabilityRelaxation.lean](Papers/arxiv_2611_12503/AcceptabilityRelaxation.lean) | `modifiedPref_mem_Icc`, `modifiedPref_antitone`, `modifiedPref_strictAntiOn`, `modifiedPref_continuous`, `approach1_optimal_relaxation_le`, `isMaxOn_approach1_iff_approach2`, `separation_direct_modifiedPref_vs_approach1`, `dominates_score_le`, `strictly_better_design_region`, `opportunity_case_study_scores` |
| Section 4 | [FeasibilityGuidance.lean](Papers/arxiv_2611_12503/FeasibilityGuidance.lean) | `scaledViolation_nonneg`, `scaledViolation_zero_not_feasible_counterexample`, `scaledViolation_eq_zero_iff`, `infeasibleSearchScore_mem_Icc`, `infeasibleSearchScore_smaller_violation_not_dominant`, `feasible_dominates_infeasible`, `constraintDominance_feasible_iff`, `constraintWeakPref_isPreferenceRel`, `constraintDominance_isStrictWeakOrder`, `constraintDominance_nonvacuity_witness` |
| Umbrella | [arxiv-2611.12503.lean](Papers/arxiv_2611_12503/) | Re-exports all modules in `Papers.arxiv_2611_12503` |
