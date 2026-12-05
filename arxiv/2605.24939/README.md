# Formalization of `arXiv:2605.24939v1`

Formalization in Lean 4 (`namespace Papers.arxiv_2605_24939`) of **Global linear convergence of
entropy-regularized softmax policy gradient beyond tabular MDPs** (`arXiv:2605.24939v1`) from
`log_lin_conv_arxiv.tex`.

## Formalization Notes

Formalization notes documenting statement discrepancies identified in
`log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`, Ziyue Chen,
David Šiška, Lukasz Szpruch, *Global linear convergence of entropy-regularized softmax policy
gradient beyond tabular MDPs*). Every counterexample and repair below is verified in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers.arxiv_2605_24939`.

### 1. Mis-Cited Assumption in Simplex Fisher Information Propositions (`L2448–2520`)

- **Source locations**:
  - `prp:app:mdp:singularity_of_fim_mdp_simplex` (`log_lin_conv_arxiv.tex:2448–2459`, `arXiv:2605.24939v1`)
  - `cor:app:mdp:spectrum_of_fim` (`log_lin_conv_arxiv.tex:2472–2520`, `arXiv:2605.24939v1`)
- **Note**: Both literal statements cite Assumption `asp:app:mdp:max_set_affine`
  ("full affine span features", `L332–339`) rather than the simplex sum-to-one property
  $\sum_{i=1}^p g_i(s, a) = 1$ (which the informal proof itself invokes at `L2453`). Under
  `asp:app:mdp:max_set_affine` alone without the simplex sum-to-one constraint, both literal
  conclusions are false—indeed, the Fisher information matrix $G^{\pi_\theta}(s)$ is strictly
  positive definite for every $(\theta, s)$ whenever $\mu$ has full support (`posDef_fimAt_of_aspAffineMaxSet`).
- **Counterexamples (`Papers/arxiv_2605_24939/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_24939.gQuadErr`: quadratic polynomial feature map on
    `PUnit.{1} × Set.Icc (0 : ℝ) 1` equipped with the uniform Lebesgue probability measure
    `muHat3` (compact Polish action space `[0, 1]`, open-positive and absolutely continuous with
    respect to Lebesgue measure, with $\sum_{i=1}^2 |g_i|_{B_b}^2 = 58/144 \le 1$).
  - `Papers.arxiv_2605_24939.aspAffineMaxSet_gQuadErr`: proves `AspAffineMaxSet muHat3 gQuadErr`.
  - `Papers.arxiv_2605_24939.posDef_fimAt_of_aspAffineMaxSet`: proves positive definiteness of
    `fimAt` for every `(θ, s)` under `AspAffineMaxSet` and an open-positive probability measure.
  - `Papers.arxiv_2605_24939.disproof_singularity_of_fim_mdp_simplex_under_affine`: proves that
    at `θ = 0`, `fimAt gQuadErr (piTheta muHat3 ... 0) () *ᵥ onesVec 2 ≠ 0` and
    `0 < (isHermitian_fimAt ...).minEigenvalue` (`= 1 / 720`).
  - `Papers.arxiv_2605_24939.disproof_spectrum_of_fim_under_affine`: proves that for
    `y = (1, -1) ∈ (onesVec 2)ᗮ`, the bound of `cor:app:mdp:spectrum_of_fim` fails strictly:
    `‖fimAt *ᵥ y_⊥‖ < minEigenvalue(featureCovAt) * ‖y_⊥‖`.
- **Amended formalization (`Papers/arxiv_2605_24939/EigenvalueInterlacing.lean`)**:
  - `Papers.arxiv_2605_24939.fimAt_mulVec_onesVec_eq_zero`,
    `Papers.arxiv_2605_24939.minEigenvalue_fimAt_eq_zero_of_simplex`, and
    `Papers.arxiv_2605_24939.norm_fimRho_mulVec_ge_simplex` assume the intended simplex
    sum-to-one condition `∀ s a, ∑ i, g (s, a) i = 1`, yielding the full simplex convergence
    theorem `Papers.arxiv_2605_24939.lin_cov_simplex` and its joint non-vacuity witness
    `Papers.arxiv_2605_24939.nonvacuous_lin_cov_simplex`.

### 2. Omitted Linear Independence in Linear-MDP $Q^\pi_\tau$-Realizability Remark (`L291–297`)

- **Source location**: Section 2 linear-MDP remark (`log_lin_conv_arxiv.tex:291–297`, `arXiv:2605.24939v1`),
  referencing Assumption `asp:app:mdp:Q_realisability` (`L287–289`).
- **Note**: The remark asserts that any linear MDP satisfies
  Assumption `asp:app:mdp:Q_realisability` (`QRealizability`) via
  $\theta(\pi)_i = -\tau^{-1}\bigl(w_i + \gamma \int_S V^\pi_\tau(s')\,\psi_i(ds')\bigr)$.
  While this vector realizes $-\tau^{-1} Q^\pi_\tau(s, a) = \langle \theta(\pi), g(s, a) \rangle$,
  `asp:app:mdp:Q_realisability` (`L288`) also requires **uniqueness** of $\theta(\pi)$, which
  fails when the feature coordinate functions $\{(s, a) \mapsto g_i(s, a)\}_{i=1}^p$ are linearly
  dependent.
- **Counterexample (`Papers/arxiv_2605_24939/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_24939.gConstLinMDP`: constant simplex feature vector `(1/2, 1/2)` on
    `PUnit.{1} × Set.Icc (0 : ℝ) 1` with `muHat3`, transition kernel
    `P := Kernel.const _ (Measure.dirac PUnit.unit)`, cost `c := 0`, `γ := 1 / 2`, and `τ := 1`
    (satisfying every standing setup assumption).
  - `Papers.arxiv_2605_24939.linearMDP_decomp_gConstLinMDP`: proves that `(P, c, gConstLinMDP)`
    admits an exact linear-MDP decomposition with `w = 0` and probability measures `ψ_i = δ_{()}`.
  - `Papers.arxiv_2605_24939.not_qRealizability_gConstLinMDP` and
    `Papers.arxiv_2605_24939.disproof_linearMDP_qRealizability_without_linear_indep`: prove
    `¬ QRealizability P c (1 / 2) 1 ... muHat3 gConstLinMDP` because both `0` and `(1, -1)`
    realize `-τ⁻¹ Q^π_τ = 0` for `f = 0`.
- **Amended formalization (`Papers/arxiv_2605_24939/Examples.lean`, `NonVacuity.lean`)**:
  - `Papers.arxiv_2605_24939.qRealizability_of_isLinearMDP` proves `QRealizability` from
    `IsLinearMDP P c g w ψ` together with `LinearIndependent ℝ (fun i sa ↦ g sa i)`.
  - `Papers.arxiv_2605_24939.nonvacuous_lin_cov_simplex` constructs a non-constant linear MDP
    with degree-1 Bernstein features (`gSimNonVac`) whose coordinates are linearly independent,
    jointly realizing `QRealizability`, `AspSimplexMaxSet`, `AspInitSimplex`, and linear
    convergence.

## Source & Attribution

- **Title**: *Global linear convergence of entropy-regularized softmax policy gradient beyond tabular MDPs*
- **Author(s)**: Ziyue Chen, David Šiška, Lukasz Szpruch
- **Copyright**: Copyright © 2026 Ziyue Chen, David Šiška, Lukasz Szpruch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24939 (`arXiv:2605.24939v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, propositions, theorems, corollaries, examples,
  counterexamples, and joint non-vacuity witnesses are formalized in `Papers.arxiv_2605_24939`
  with zero `sorry`s and verified strictly under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or
  conjecture assumptions.
- **Discrepancies and repairs**: Two source statement discrepancies are documented with formal
  standard-Lean-axioms disproofs and sharp amended statements in [Formalization Notes](#formalization-notes)
  (`prp:app:mdp:singularity_of_fim_mdp_simplex` / `cor:app:mdp:spectrum_of_fim` under simplex
  sum-to-one rather than `asp:app:mdp:max_set_affine`, and linear-MDP `QRealizability` requiring
  linear independence of feature coordinate functions).
- **Scope clarification (`QRealizability` vs. `AspAffineMaxSet` for `γ > 0`)**:
  `Papers.arxiv_2605_24939.not_qRealizability_and_aspAffineMaxSet_of_pos_gamma` establishes
  that full-policy-class `QRealizability` (over all `Π_μ`) and `AspAffineMaxSet` cannot hold
  simultaneously on a nonempty state space when `γ > 0`. In the contextual bandit regime `γ = 0`
  (allowed by `γ ∈ [0, 1)`), all hypotheses of `lin_cov_affine` and `lin_cov_affine_appendix`
  hold jointly on non-degenerate trigonometric features (`nonvacuous_lin_cov_affine`,
  `nonvacuous_lin_cov_affine_appendix`); for `γ > 0`, the simplex linear-MDP regime is jointly
  witnessed by `nonvacuous_lin_cov_simplex` and `nonvacuous_lin_cov_simplex_appendix`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2605_24939.lean`](Papers/arxiv_2605_24939/) | Public root umbrella re-exporting all 15 leaves. |
| [`Defs.lean`](Papers/arxiv_2605_24939/Defs.lean) | Softmax & log-linear kernels (`softmaxPolicy`, `piTheta`), `occupancyKernel`, `occupancyMeasure`, `valueFun`, `valueRho`, `qValueFun`, `fimAt`, `featureCovAt`, `fimRho`, `objGrad`, `QRealizability`. |
| [`DPP.lean`](Papers/arxiv_2605_24939/DPP.lean) | Entropy-regularized Bellman operator, `optimalValueFun`, `optimalQFun`, `optimalPolicy`, DPP (`thm:app:dpp`), performance difference, proximal policies, and KL sandwich inequality. |
| [`PolicySmoothness.lean`](Papers/arxiv_2605_24939/PolicySmoothness.lean) | Log-policy gradients, centered-feature bounds, value/Q bounds, and TV Lipschitz continuity of `piTheta` and `occupancyKernel`. |
| [`Gradient.lean`](Papers/arxiv_2605_24939/Gradient.lean) | Policy gradient formula (`prp:app:mdp:Gradient_of_the_Objective`) and local Lipschitz continuity on `paramBall`. |
| [`KLLogit.lean`](Papers/arxiv_2605_24939/KLLogit.lean) | `HasFlatDerivative`, strong convexity of negative entropy, and affine & simplex KL-logit inequalities. |
| [`EigenvalueInterlacing.lean`](Papers/arxiv_2605_24939/EigenvalueInterlacing.lean) | Mixture variance concavity, spectral lower bounds, simplex FIM singularity, rank-one eigenvalue interlacing, and `fimRho` coercivity. |
| [`NonUniformPL.lean`](Papers/arxiv_2605_24939/NonUniformPL.lean) | Non-uniform PŁ inequalities (`nonUniform_PL_ineq`, occupancy-weighted, and appendix forms). |
| [`RadialUnboundedness.lean`](Papers/arxiv_2605_24939/RadialUnboundedness.lean) | `AspAffineMaxSet`, `AspSimplexMaxSet`, full affine span equivalence, and radial unboundedness of KL divergence. |
| [`ConvergenceAffine.lean`](Papers/arxiv_2605_24939/ConvergenceAffine.lean) | Compact sublevel sets, global gradient-flow existence (`exist_sol_gf_affine`), `AspInitAffine`, `lin_cov_affine`, `lin_cov_affine_appendix`. |
| [`ConvergenceSimplex.lean`](Papers/arxiv_2605_24939/ConvergenceSimplex.lean) | Hyperplane invariance, Grönwall non-blowup, global existence (`exist_sol_gf_simplex`), `AspInitSimplex`, `lin_cov_simplex`, `lin_cov_simplex_appendix`. |
| [`TrigFeatures.lean`](Papers/arxiv_2605_24939/TrigFeatures.lean) | Trigonometric feature basis (`ex:trig_func_mdp`) and verification of `AspAffineMaxSet`. |
| [`HatCounterexample.lean`](Papers/arxiv_2605_24939/HatCounterexample.lean) | Hat-function simplex basis, `N = 3` counterexample (`ex:hat_func_short`, `ex:hat_func`), exact asymptotics, and finite limit `log 3`. |
| [`Examples.lean`](Papers/arxiv_2605_24939/Examples.lean) | Bernstein polynomial simplex features (`ex:Bernstein_Poly_MDP`), `IsLinearMDP` → `QRealizability`, and `not_qRealizability_and_aspAffineMaxSet_of_pos_gamma`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2605_24939/ErrataCounterexamples.lean) | Formal counterexamples (`gQuadErr`, `gConstLinMDP`) and disproofs for `## Formalization Notes` items. |
| [`NonVacuity.lean`](Papers/arxiv_2605_24939/NonVacuity.lean) | Joint non-vacuity and non-degeneracy witnesses (`nonvacuous_lin_cov_affine`, `nonvacuous_lin_cov_simplex`, and appendix rates). |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2605_24939` and correspond to
`log_lin_conv_arxiv.tex`:

| Source label (`log_lin_conv_arxiv.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Standing MDP setup (`L227–284`, `L574–631`) | `softmaxPolicy`, `featureScore`, `piTheta`, `occupancyKernel`, `occupancyMeasure`, `valueFun`, `valueRho`, `qValueFun` | Feature bound `‖g (s, a)‖ ≤ 1` derived from `∑ i, ‖g_i‖_{B_b}^2 ≤ 1` via `norm_le_one_of_sum_sq_supNorm_le_one`. |
| `asp:app:mdp:Q_realisability` (`L287–289`) | `QRealizability` | Exact uniqueness + realization of `-τ⁻¹ Q^π_τ` over all bounded Borel softmax logits. |
| Linear-MDP remark (`L291–297`) | `IsLinearMDP`, `qRealizability_of_isLinearMDP`, `not_qRealizability_gConstLinMDP`, `disproof_linearMDP_qRealizability_without_linear_indep` | Repaired with linear independence of feature coordinates; disproved without it ([Formalization Notes](#formalization-notes)). |
| `thm:main: non-uniform_PL_ineq` (`L310–322`, `L1078–1193`) | `nonUniform_PL_ineq`, `nonUniform_PL_affine_occ`, `nonUniform_PL_simplex_occ`, `nonUniform_PL_appendix_affine`, `nonUniform_PL_appendix_simplex` | Covers both affine and simplex forms, without and with `M`-concentrability. |
| `asp:app:mdp:max_set_affine` (`L332–339`) | `AspAffineMaxSet` | Continuity of `a ↦ g (s, a)` and `μ(argmax) = 0` on `Metric.sphere 0 1`. |
| `thm:main:mdp:Radial_unboundedness_of_relative_entropy` (`L348–356`, `L1230–1304`) | `tendsto_klDiv_piTheta_affine` | Diverges to `+∞` as `‖θ‖ → ∞`. |
| `lem:main:mdp:exist_sol_gf_affine` (`L363–367`, `L1307–1325`) | `exist_sol_gf_affine` | Global forward gradient-flow solution with uniform `paramBall` bound. |
| `asp:app:mdp:initial_singularity_mdp` (`L371–373`) | `AspInitAffine` | Statewise positive definiteness of `fimAt` at `θ₀`. |
| `thm:main:lin_cov_affine` (`L375–384`, `L1327–1360`) | `lin_cov_affine`, `lin_cov_affine_appendix` | Witnessed jointly by `nonvacuous_lin_cov_affine` and `nonvacuous_lin_cov_affine_appendix`. |
| `ex:trig_func_mdp` (`L389–409`) | `trigFeature`, `trigFeatureNormalized`, `inner_trigFeature_eq_phase_shift`, `trigSum_eq_const_implies_zero`, `volume_argmax_trigFeature_eq_zero`, `aspAffineMaxSet_trigFeature` | Proves `AspAffineMaxSet` for non-redundant nonzero Fourier modes. |
| `asp:app:mdp:max_set_simplex` (`L417–425`) | `AspSimplexMaxSet` | Simplex `g ≥ 0`, `∑ i, g_i = 1`, continuity, and `μ(argmax) = 0` for `u ≠ 0, u ⊥ 1`. |
| `thm:main:mdp:Radial_unboundedness_of_relative_entropy_in_subspace_simplex` (`L429–437`, `L1362–1442`) | `tendsto_klDiv_piTheta_simplex` | Diverges to `+∞` as `‖θ_⊥‖ → ∞`. |
| `lem:main:mdp:exist_sol_gf_simplex` (`L443–447`, `L1444–1518`) | `exist_sol_gf_simplex` | Uses `inner_traj_onesVec_eq`, Grönwall bound `norm_sq_gronwall_bound_gf`, and hyperplane sublevel compactness. |
| `asp:app:mdp:initial_singularity_simplex` (`L451–453`) | `AspInitSimplex` | Statewise positive definiteness of `featureCovAt` at `θ₀`. |
| `thm:main:lin_cov_simplex` (`L455–464`, `L1520–1555`) | `lin_cov_simplex`, `lin_cov_simplex_appendix` | Witnessed jointly on a non-constant linear MDP by `nonvacuous_lin_cov_simplex`, `nonvacuous_lin_cov_simplex_appendix`. |
| `ex:Bernstein_Poly_MDP` (`L469–508`) | `bernsteinTildeH`, `exists_min_max_bernsteinTildeH`, `bernsteinNormH`, `bernsteinMDPFeatures`, `aspSimplexMaxSet_bernsteinMDPFeatures`, `exists_bernsteinMDPFeatures_aspSimplexMaxSet` | Verified for compact `S` and compact `A` with nonempty interior. |
| `ex:hat_func_short`, `ex:hat_func` (`L514–558`, `L1559–1735`) | `hatBasisFun`, `gHat3`, `thetaHat3`, `fHat3`, `muHat3`, `not_aspSimplexMaxSet_hat3`, `hatZ_eq`, `hatN_eq`, `klDiv_piTheta_hat3`, `hatLogZ_isBigO`, `hatBetaExp_isBigO`, `hatKL_isBigO_inv_sq`, `tendsto_hatKL_log_three`, `not_radialUnbounded_klDiv_hat3` | Full exact formulas, third-order asymptotics, and finite KL limit `log 3`. |
| `lem:app:mdp:performance_diff` (`L635–642`) | `performance_diff_state`, `performance_diff` | Pointwise and `ρ`-integrated regularized performance difference. |
| `eq:app:mdp:proximal_policy`, `lem:sandwich-inequality` (`L645–938`) | `proximalLogit`, `proximalPolicy`, `sandwich_general_bound`, `valueGap_eq_klDiv_optimal`, `sandwich_inequality` | Includes optimal policy KL-gap identity and proximal upper bound. |
| `lem:app:mdp:grad_of_log_policy` (`L942–954`) | `hasGradientAt_logPiThetaDensity` | Score-function formula `g(s, a) - meanFeature`. |
| `def:app:mdp:FIM` (`L956–963`) | `fimAt`, `fimRho`, `featureCovAt` | Fisher information and uncentered covariance matrices. |
| `lem:app:mdp:bounded_grad_of_log_policy` (`L965–970`) | `norm_gradLogPiTheta_le` | Uniform norm bound `‖∇_θ log(dπ_θ/dμ)‖ ≤ 2`. |
| `lem: smooth of log policy` (`L972–993`) | `norm_gradLogPiTheta_sub_le` | Lipschitz bound `2 * ‖θ' - θ‖`. |
| `lem:bounds` (`L995–1015`) | `norm_valueFun_le`, `norm_qValueFun_le` | Uniform bounds on `V^{π_θ}_τ` and `Q^{π_θ}_τ`. |
| `lem:app:mdp:lip_occ_kernel` (`L1018–1023`) | `tvDist_occupancyKernel_le`, `tvDist_occupancyMeasure_le` | Total-variation continuity `(γ / (1 - γ)) * sup_s tvDist`. |
| `cor:app:mdp:Lip_occ` (`L1025–1047`) | `tvDist_piTheta_le`, `tvDist_occupancyKernel_piTheta_le` | Parameter Lipschitz bounds via `2 * ‖θ' - θ‖`. |
| `prp:app:mdp:Gradient_of_the_Objective` (`L1052–1057`, `L2522–2664`) | `hasGradientAt_valueFun`, `hasGradientAt_valueRho` | Policy gradient formula with explicit `objGrad`. |
| `prp:app:mdp:local_lipchitiz_conitinuity_mdp` (`L1059–1067`, `L2666–2710`) | `norm_objGrad_sub_le` | Explicitly requires both `θ, θ' ∈ paramBall μ g hg hg_bdd R` matching `L2670–2709`. |
| `rem:app:mdp:affine_span` (`L1201–1227`) | `fullAffineSpan_iff_forall_not_const`, `AspAffineMaxSet.fullAffineSpan` | Equivalence between non-constancy along unit directions and full affine span. |
| `thm:app:dpp` (`L1741–1758`) | `bellmanOptOp`, `contractingWith_bellmanOptOp`, `optimalValueFun`, `optimalQFun`, `optimalPolicy`, `optimalValueFun_bellman`, `optimalValueFun_unique`, `optimalValueFun_eq_valueFun_optimalPolicy`, `optimalValueFun_le_valueFun`, `optimalValueFun_le_markovPolicy` | Full Banach-contraction DPP and softmax optimality over all Markov kernels. |
| `def:app:flat_derivative` (`L1761–1766`) | `HasFlatDerivative` | Linear derivative on subsets of `A → ℝ`. |
| `prp:app:Strong_convexity_of_negative_entropy` (`L1768–1911`) | `negEntropyFun`, `boundedDensitySet`, `strongConvexity_negEntropy`, `strongConvexity_negEntropy_measure` | `W`-strong convexity in `L²(μ)` density distance. |
| `lem:app:kl-logit_ineq_affine` (`L1914–2103`) | `klDiv_softmaxPolicy_le`, `klDiv_piTheta_le_affine`, `klDiv_piTheta_le_affine_exp` | Upper bound `(2 * W)⁻¹ * ‖θ - θ'‖²`. |
| `lem:app:kl-logit_ineq` (`L2105–2311`) | `onesVec`, `perpOnes`, `klDiv_piTheta_le_simplex`, `klDiv_piTheta_le_perpOnes_exp` | Projection bound `(2 * W)⁻¹ * ‖(θ - θ')_⊥‖²`. |
| `lem:app:concavity_of_var` (`L2313–2352`) | `variance_convexCombination_ge` | Mixture variance concavity. |
| `lemapp:mdp:lower_bound_log_density` (`L2359–2410`) | `integral_minEigenvalue_fimAt_ge`, `integral_minEigenvalue_fimAt_piTheta_ge` | Spectral lower bound `exp (-R - 2‖θ'‖) * ∫ λ_min(G^{π_{θ'}})`. |
| `lem:app:mdp:lower_bound_log_density_simplex` (`L2412–2445`) | `integral_minEigenvalue_featureCovAt_piTheta_ge` | Spectral lower bound for uncentered feature covariance. |
| `prp:app:mdp:singularity_of_fim_mdp_simplex` (`L2448–2459`) | `fimAt_mulVec_onesVec_eq_zero`, `minEigenvalue_fimAt_eq_zero_of_simplex`, `disproof_singularity_of_fim_mdp_simplex_under_affine` | Repaired under simplex sum-to-one; literal affine statement disproved ([Formalization Notes](#formalization-notes)). |
| `thm:app:bandit:Eigenvalue_Interlacing` (`L2462–2468`) | `eigenvalues₀_interlaces_add_vecMulVec`, `eigenvaluesInc_interlaces_add_vecMulVec` | Rank-one symmetric eigenvalue interlacing. |
| `cor:app:mdp:spectrum_of_fim` (`L2472–2520`) | `norm_fimRho_mulVec_ge_affine`, `norm_fimRho_mulVec_ge_simplex`, `disproof_spectrum_of_fim_under_affine` | Repaired under simplex sum-to-one; literal affine statement disproved ([Formalization Notes](#formalization-notes)). |

## Statement Conventions and Minor Source Notes

- **Feature norm bound (`L276`)**: `Defs.lean` parameterizes feature maps by the pointwise Euclidean
  bound `∀ s a, ‖g (s, a)‖ ≤ 1`, while `norm_le_one_of_sum_sq_supNorm_le_one` shows this follows
  immediately from $\sum_{i=1}^p |g_i|_{B_b(S \times A)}^2 \le 1$ (and directly holds for
  simplex features).
- **Local Lipschitz domain (`prp:app:mdp:local_lipchitiz_conitinuity_mdp`, `L1059–1067`)**:
  The proposition prose restricts `θ` to `Θ_R`, while its proof (`L2670–2709`) uses uniform
  radius-`R` log-density bounds for both `θ` and `θ'`. `norm_objGrad_sub_le` states this explicitly
  with `θ, θ' ∈ paramBall μ g hg hg_bdd R`.
- **Minor typographical slips in source proofs**:
  - `L1162`: writes `/ W` for `/ e^{-R̂}`.
  - `L1371`: writes `‖θ‖₂` for `‖θ_⊥‖₂`, and `L1435` cites `asp:app:mdp:max_set_affine` in place
    of `asp:app:mdp:max_set_simplex`.
  - `L1762`: `def:app:flat_derivative` writes `\mathcal{C} \times \mathbb{R}^p` for
    `\mathcal{C} \times A` and `da` for `\mu(da)`.
  - `L1904`: writes `dν/dμ` for `dπ'/dμ`.
  - `L2407–2409`: writes `\int_A` for `\int_S`.
  - `L2504`: writes `/K` for `/p`.
  - `L2701`: writes `ρ` inside the transition integral where `s'` is meant.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_24939'
lake exe axioms --module 'Papers.arxiv_2605_24939'
```
