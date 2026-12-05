module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon, "Relative
   Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems",
   arXiv:2607.16977, https://arxiv.org/abs/2607.16977. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16977.CovarianceSteering
public import Papers.arxiv_2607_16977.EntropyGrowth
public import Papers.arxiv_2607_16977.FokkerPlanckRate
public import Papers.arxiv_2607_16977.GaussianEntropyWitness
public import Papers.arxiv_2607_16977.VariationalBound

/-!
# Relative Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems

Lean 4 formalization (under standard Lean axioms, `sorry`-free, zero `megatheorem` axioms and
zero open-conjecture hypotheses) of the mathematical theory, variational chance-constraint bounds,
Fokker–Planck and Gaussian-Hessian relative entropy growth rates, linearized covariance steering
formulation, and circular restricted three-body problem (CRTBP) benchmark definitions of Trevor N.
Wolf and Jay W. McMahon, *Relative Entropy-Bounded Ambiguous Chance Constraints for Robust Planning
in Nonlinear Systems* (`arXiv:2607.16977`, https://arxiv.org/abs/2607.16977).

## Scope

Every mathematical definition, theorem, lemma, analytical derivation, and structural identity in
Sections I–VI of `arXiv:2607.16977` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Numerical trajectory plots and 4,000-trial Monte
Carlo simulation curves (Figures 1–5 in Sections III and VI) are empirical computational
evaluations rather than deductive theorem statements, while the underlying CRTBP equations of
motion, Jacobi integral conservation, keep-out collision geometry, empirical sample moments,
multivariate Gaussian relative entropy expression, and a concrete 6D non-Gaussian perturbation
benchmark theorem are proved formally.

## Main declarations

- **Sections I-A, II & III — Moments, Drift Linearization & Variational Chance-Constraint Bound
  (`VariationalBound`)**:
  - Central moments and conservative potential-driven drift (`introduction.tex`,
    `problem_definition.tex`):
    `Papers.arxiv_2607_16977.meanVector`,
    `Papers.arxiv_2607_16977.covMatrix_apply_eq_integral`,
    `Papers.arxiv_2607_16977.conservativeDrift`,
    `Papers.arxiv_2607_16977.linearizedStateCLM`,
    `Papers.arxiv_2607_16977.linearizedStateMat`,
    `Papers.arxiv_2607_16977.linearizedResidual`,
    `Papers.arxiv_2607_16977.affineApproxDrift`,
    `Papers.arxiv_2607_16977.hasFDerivAt_sub_affineApproxDrift`.
  - Chance constraints & Donsker–Varadhan variational formula (`variational_upper_bound.tex`):
    `Papers.arxiv_2607_16977.one_sub_le_prob_iff_prob_compl_le`,
    `Papers.arxiv_2607_16977.prob_compl_eq_integral_one_sub_indicator`,
    `Papers.arxiv_2607_16977.donskerVaradhanObjective`,
    `Papers.arxiv_2607_16977.donskerVaradhan_sSup_eq`,
    `Papers.arxiv_2607_16977.donskerVaradhan_iSup_eq`,
    `Papers.arxiv_2607_16977.donskerVaradhan_ereal_iSup_eq`,
    `Papers.arxiv_2607_16977.donskerVaradhan_tilted_attains`,
    `Papers.arxiv_2607_16977.donskerVaradhan_eq_iff_eq_tilted`.
  - Variational risk bound, Gaussian halfspace specialization, unique minimizer & zero-divergence
    limit:
    `Papers.arxiv_2607_16977.variationalRiskBound`,
    `Papers.arxiv_2607_16977.prob_compl_le_variationalRiskBound`,
    `Papers.arxiv_2607_16977.halfspaceAdmissibleSet`,
    `Papers.arxiv_2607_16977.stdNormalCDF`,
    `Papers.arxiv_2607_16977.multivariateGaussian_real_halfspace`,
    `Papers.arxiv_2607_16977.prob_compl_halfspace_le_variationalRiskBound`,
    `Papers.arxiv_2607_16977.existsUnique_minimizer_variationalRiskBound`,
    `Papers.arxiv_2607_16977.tendsto_minimizer_variationalRiskBound_zero`,
    `Papers.arxiv_2607_16977.tendsto_variationalRiskBound_halfspace_zero_divergence`.
- **Section IV — Fokker–Planck Relative Entropy Rate & Drifting-Gaussian Witness
  (`FokkerPlanckRate`, `GaussianEntropyWitness`)**:
  - Fokker–Planck PDE and relative entropy growth rate (`KLD_upper_bound.tex`,
    `\label{eqn:proof_2_1}`–`\label{eqn:proof_2_final}`):
    `Papers.arxiv_2607_16977.vecDiv`, `Papers.arxiv_2607_16977.spatialGrad`,
    `Papers.arxiv_2607_16977.logScore`, `Papers.arxiv_2607_16977.fokkerPlanckRHS`,
    `Papers.arxiv_2607_16977.integral_vecDiv_mul_eq_neg_integral_inner_spatialGrad`,
    `Papers.arxiv_2607_16977.densityMeasure`,
    `Papers.arxiv_2607_16977.FokkerPlanckEntropySetup`,
    `Papers.arxiv_2607_16977.hasDerivAt_klDiv_fokkerPlanck`,
    `Papers.arxiv_2607_16977.deriv_klDiv_fokkerPlanck_le`.
  - Concrete drifting-Gaussian PDE witness and sharpness of the rate inequality:
    `Papers.arxiv_2607_16977.gaussianDriftDensity`,
    `Papers.arxiv_2607_16977.deriv_gaussianDriftDensity_eq_fokkerPlanckRHS`,
    `Papers.arxiv_2607_16977.gaussianDriftDensity_fokkerPlanckSetup`,
    `Papers.arxiv_2607_16977.deriv_klDiv_gaussianDrift_eq`.
- **Section IV & IV-A — Hoeffding Discrepancy & Gaussian Hessian Rate (`EntropyGrowth`)**:
  - Expectation discrepancy and tightest Hoeffding rate: `Papers.arxiv_2607_16977.driftDiscrepancy`,
    `Papers.arxiv_2607_16977.integral_sub_integral_le_hoeffding_klDiv`,
    `Papers.arxiv_2607_16977.optimalHoeffdingLambda`,
    `Papers.arxiv_2607_16977.isMinOn_hoeffdingRateObjective`,
    `Papers.arxiv_2607_16977.integral_sub_integral_le_sqrt_klDiv`,
    `Papers.arxiv_2607_16977.deriv_klDiv_fokkerPlanck_le_hoeffding`.
  - Gaussian fourth-moment trace formula and Hessian KLD rate:
    `Papers.arxiv_2607_16977.integral_quadForm_sub_mul_quadForm_sub_multivariateGaussian`,
    `Papers.arxiv_2607_16977.integral_quadForm_sq_sub_multivariateGaussian`,
    `Papers.arxiv_2607_16977.hessianMatrix`, `Papers.arxiv_2607_16977.quadraticHessianApprox`,
    `Papers.arxiv_2607_16977.isBigO_sub_affine_sub_quadraticHessianApprox`,
    `Papers.arxiv_2607_16977.integral_driftDiscrepancy_spherical_multivariateGaussian`,
    `Papers.arxiv_2607_16977.gaussianHessianKLDRate`,
    `Papers.arxiv_2607_16977.gaussianHessianKLDRate_pos`,
    `Papers.arxiv_2607_16977.unbounded_quadForm_sq_of_isSymm_ne_zero`.
- **Sections V & VI — Linearized Covariance Steering, Discrete Euler KLD Rollout & CRTBP
  Benchmark (`CovarianceSteering`)**:
  - FOH discretization and covariance steering (`covariance_steering.tex`):
    `Papers.arxiv_2607_16977.linearFeedback`, `Papers.arxiv_2607_16977.fohStateMat`,
    `Papers.arxiv_2607_16977.fohInputMinus`, `Papers.arxiv_2607_16977.fohInputPlus`,
    `Papers.arxiv_2607_16977.fohNoiseCov`, `Papers.arxiv_2607_16977.fohStateStep`,
    `Papers.arxiv_2607_16977.map_fohStateStep_multivariateGaussian`,
    `Papers.arxiv_2607_16977.bilateralCovStep_iff_expanded`,
    `Papers.arxiv_2607_16977.recoveredGain`, `Papers.arxiv_2607_16977.convexCovStepRHS`,
    `Papers.arxiv_2607_16977.covSteeringBlock`,
    `Papers.arxiv_2607_16977.covSteeringBlock_posSemidef_iff`,
    `Papers.arxiv_2607_16977.convexCovStepRHS_iff_bilateral_of_tight`,
    `Papers.arxiv_2607_16977.covSteeringCost`.
  - Discrete Euler relative entropy integration:
    `Papers.arxiv_2607_16977.eulerStep`, `Papers.arxiv_2607_16977.eulerRollout`,
    `Papers.arxiv_2607_16977.discreteHessianKLDRate`,
    `Papers.arxiv_2607_16977.discreteKLDRollout`,
    `Papers.arxiv_2607_16977.discreteHessianKLDRate_eq_gaussianHessianKLDRate`.
  - CRTBP dynamics, empirical moments, and 6D benchmark (`results.tex`):
    `Papers.arxiv_2607_16977.crtbpMassRatio`, `Papers.arxiv_2607_16977.crtbpAccel`,
    `Papers.arxiv_2607_16977.crtbpDrift`, `Papers.arxiv_2607_16977.crtbpJacobiConstant`,
    `Papers.arxiv_2607_16977.hasDerivAt_crtbpJacobiConstant_zero`,
    `Papers.arxiv_2607_16977.keepOutAdmissibleSet`, `Papers.arxiv_2607_16977.empiricalMean`,
    `Papers.arxiv_2607_16977.empiricalCov`,
    `Papers.arxiv_2607_16977.paperGaussianKLDSurrogate_sub_toReal_klDiv_eq`,
    `Papers.arxiv_2607_16977.crtbp_joint_variational_risk_theorem`.

## Source correspondence

Anchored to `arXiv:2607.16977` (`main.tex` and active `\input`
files `introduction.tex`, `problem_definition.tex`, `variational_upper_bound.tex`,
`KLD_upper_bound.tex`, `covariance_steering.tex`, `results.tex`, and `conclusions.tex`).

## Formalization Notes

Five mathematical statement discrepancies and minor display/prose typographical notes in
`arXiv:2607.16977` are documented with compiling counterexamples and repaired statements in
`README.md#formalization-notes`:
1. Strict versus non-strict inequality in the complement chance constraint
   (`\label{eqn:chance_constraint}`, `counterexample_chance_constraint_strict_iff`).
2. Interior regime `0 < R < -log (1 - c)` required for existence of a positive minimizer `λ*`
   (`\label{eqn:risk_upper_bound}`, `counterexample_variationalRiskBound_no_minimizer`).
3. Omitted transpose on `A_k` in `B_k^- K_k P_k A_k` in discrete covariance propagation
   (`\label{eqn:covariance_evolution}`, `counterexample_covariance_evolution_missing_transpose`).
4. Tightness condition `Y_{k+1} = U_{k+1} P_{k+1}⁻¹ U_{k+1}ᵀ` needed under first-order hold when
   `B_k^+ ≠ 0` (`\label{eqn:convex_covariance_evolution}`–`\label{eqn:psd_constraint}`,
   `counterexample_foh_convex_relaxation_gap`).
5. Omitted `-n` dimension term in the multivariate Gaussian relative entropy surrogate in Section
   VI (`counterexample_paper_gaussian_kld_missing_dim_term`).
-/

@[expose] public section

namespace Papers.arxiv_2607_16977

/-- Exact agreement between the discrete-time Hessian relative entropy rate
`discreteHessianKLDRate` (Section V-A) and the continuous-time rate `gaussianHessianKLDRate`
(Section IV-A) at identical state covariance and ambiguity bound values. -/
@[simp, grind =]
theorem discreteHessianKLDRate_eq_gaussianHessianKLDRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ γ : ℝ) (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) (R_bar : ℝ) :
    discreteHessianKLDRate σ γ H P R_bar = gaussianHessianKLDRate σ γ R_bar H P := by
  rw [discreteHessianKLDRate_def, discreteHessianTraceSum_def, gaussianHessianKLDRate_apply]
  simp_rw [sq (H _ * P)]

/-- Each step of `discreteKLDRollout` advances by `eulerStep` using `gaussianHessianKLDRate`. -/
theorem discreteKLDRollout_succ_eq_gaussianHessianKLDRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ γ : ℝ) (H : ℕ → ι → Matrix ι ι ℝ) (P : ℕ → Matrix ι ι ℝ) (dt : ℕ → ℝ) (R₀ : ℝ) (k : ℕ) :
    discreteKLDRollout σ γ H P dt R₀ (k + 1) =
      eulerStep (discreteKLDRollout σ γ H P dt R₀ k) (dt k)
        (gaussianHessianKLDRate σ γ (discreteKLDRollout σ γ H P dt R₀ k) (H k) (P k)) := by
  rw [discreteKLDRollout_succ, discreteHessianKLDRate_eq_gaussianHessianKLDRate]

end Papers.arxiv_2607_16977
