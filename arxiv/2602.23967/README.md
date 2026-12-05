# PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP (`arXiv:2602.23967v1`)

Lean 4 formalization under standard Lean axioms of the mathematical framework, restricted Wolfe
duality, primal–dual hybrid gradient (PDHG) operators, reflected Halpern acceleration, PID
primal–dual weight control, adaptive inner stopping tolerances, KKT and normalized $L_\infty$
termination criteria, primal/dual infeasibility certificates, and Lasso epigraph QP reformulation
from Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced
Version of PDHCG for Large-Scale Convex QP* (`arXiv:2602.23967v1`).

## Source & Attribution

- **Title**: *PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP*
- **Author(s)**: Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, Yinyu Ye
- **Copyright**: Copyright © 2026 Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, Yinyu Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23967 (`arXiv:2602.23967v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- All mathematical definitions, theorems, and proofs in this formalization are verified under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the isolated
  namespace `Papers.arxiv_2602_23967`.
- **Formalized mathematical content**:
  - Two-sided box- and affine-constrained convex quadratic program (`\eqref{eq:QP}`), sign-restriction
    cones $\mathcal{Y}$ and $\mathcal{R}$ with Euclidean metric projections, extended-real and real
    box support functionals $p(z; l, u)$, restricted Wolfe dual (`\eqref{eq:dualQP}`), weak
    duality, minimax saddle-point equivalence (`\eqref{eq:minimax}`), and sparse-plus-low-rank
    structured Hessian decomposition $Q = P + R^\top R$ (Section 2).
  - PDHG primal proximal subproblem (`\eqref{eq:primal_update}`) with closed-form diagonal Hessian
    projection, over-relaxation extrapolation (`\eqref{eq:extrapolation}`), Moreau proximal dual
    ascent (`\eqref{eq:dual_update}`), Chambolle–Pock metric positivity, and metric firm
    nonexpansiveness of the single-step PDHG operator (Section 2.1–2.2).
  - Reflected Halpern iteration scheme with Lieder's $O(1/(k+1))$ fixed-point residual rate in the
    Chambolle–Pock metric, primal–dual step-size reparameterization $\tau_k = \eta_k / \omega_k,
    \sigma_k = \eta_k \omega_k$ with PID weight update (`\eqref{eq:pid}`), and monotonic adaptive
    inner stopping tolerances (Section 3).
  - KKT optimality conditions, saddle-point ↔ KKT equivalence, polyhedral KKT necessity without
    Slater interiority, Frank–Wolfe attainment and strong duality, the natural proximal-gradient
    stationarity residual, and normalized $L_\infty$ primal, dual, and duality-gap termination
    criteria with quantitative $L_\infty$ and $L_2$ violation bounds (Section 4).
  - Farkas dual ray theorem of alternatives for primal infeasibility, the `PRIMAL_INFEASIBLE`
    termination criterion, recession cones of extended boxes, primal unboundedness characterization
    via dual infeasibility rays (Theorem 5.1, `\eqref{eq:dualinfea}`), and the `DUAL_INFEASIBLE`
    termination criterion (Section 5).
  - Shifted geometric mean $\text{SGM}_{10}$ with AM–GM upper bound, $\ell_1$-regularized Lasso
    problem, its equivalent epigraph quadratic program reformulation, and canonical embedding into
    the two-sided convex QP model (Section 6).
- **Empirical content outside formal scope**: Hardware benchmark timings and solver comparisons
  on the Maros–Mészáros, Mittelmann, LIBSVM, and SuiteSparse datasets in Section 6 are empirical
  computational experiments and are not formalized as mathematical theorems.

## Module Overview

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (`\eqref{eq:QP}`) | `Papers/arxiv_2602_23967/PrimalQP.lean` | `IsTwoSidedQPFeasible`, `twoSidedQPObj`, `convexOn_twoSidedQPObj`, `isTwoSidedQPPrimalOpt_iff_inner_nonneg`, `dualBoundCone`, `reducedCostCone`, `dualBoundConeProj`, `reducedCostConeProj` |
| Section 2 (`\eqref{eq:dualQP}`, `\eqref{eq:minimax}`) | `Papers/arxiv_2602_23967/WolfeDual.lean` | `boxPenalty`, `iSup_inner_eq_boxPenaltyEReal`, `IsWolfeDualFeasible`, `wolfeDualObj`, `wolfeDualObj_le_twoSidedQPObj`, `IsQPSaddlePoint`, `iInf_iSup_qpSaddleLagrangian_eq`, `structuredHessian`, `exists_fin2_mixed_structured_qp` |
| Sections 2.1–2.2 (`\eqref{eq:pdhcg_update}`) | `Papers/arxiv_2602_23967/PDHGScheme.lean` | `pdhgPrimalStep`, `existsUnique_pdhgPrimalStep`, `pdhgPrimalStep_diagonal`, `pdhgDualStep`, `isMaxOn_pdhgDualProxObj_pdhgDualStep`, `pdhgStep`, `isFixedPt_pdhgStep_iff_isQPSaddlePoint`, `chambollePockCLM`, `isMetricFirmlyNonexpansive_pdhgStep` |
| Section 3 (`\eqref{eq:pid}`) | `Papers/arxiv_2602_23967/AccelerationControl.lean` | `pdhcgHalpernSeq`, `metricNorm_sub_reflectedHalpernIter_pdhgStep_le`, `pdhgStepsize_default_mul_norm_sq_lt_one`, `primalDualImbalance`, `pidWeightSeq`, `log_pidWeightSeq_succ`, `adaptiveInnerTolSeq`, `adaptiveInnerTolSeq_antitone`, `exists_fin2_pdhg_diagonal_witness` |
| Section 4.1 (KKT & Natural Residual) | `Papers/arxiv_2602_23967/KKTConditions.lean` | `IsTwoSidedQPKKT`, `isQPSaddlePoint_iff_isTwoSidedQPKKT`, `exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt`, `sInf_twoSidedQPObj_eq_sSup_wolfeDualObj`, `qpNaturalResidual`, `isTwoSidedQPKKT_iff_qpNaturalResidual_eq_zero` |
| Section 4.2 (Termination Criteria) | `Papers/arxiv_2602_23967/TerminationCriteria.lean` | `eucLinfNorm`, `norm_le_sqrt_card_mul_eucLinfNorm`, `qpPrimalResidual`, `qpDualResidual`, `qpGapResidual`, `SatisfiesQPTermination`, `satisfiesQPTermination_zero_iff_isTwoSidedQPKKT`, `exists_fin2_kkt_and_termination_witness` |
| Section 5 (Theorem 5.1, `\eqref{eq:dualinfea}`) | `Papers/arxiv_2602_23967/Infeasibility.lean` | `IsPrimalInfeasibilityRay`, `exists_isPrimalInfeasibilityRay_iff_isEmpty_twoSidedQPFeasibleSet`, `SatisfiesPrimalInfeasTermination`, `recessionCone`, `IsDualInfeasibilityRay`, `isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay`, `SatisfiesDualInfeasTermination`, `exists_fin2_infeasibility_witnesses` |
| Section 6 ($\text{SGM}_{10}$ & Lasso QP) | `Papers/arxiv_2602_23967/LassoReformulation.lean` | `shiftedGeomMean10`, `shiftedGeomMean10_le_mean`, `lassoObj`, `lassoEpigraphObj`, `isLassoOpt_iff_exists_lassoEpigraphOpt`, `sInf_lassoObj_eq_sInf_lassoEpigraphObj`, `isLassoEpigraphFeasible_iff_isTwoSidedQPFeasible`, `exists_fin2_lasso_reformulation_witness` |
| Root Export | `Papers/arxiv_2602_23967.lean` | Re-exports all eight modules above |
