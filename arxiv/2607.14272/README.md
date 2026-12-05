# Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows

Lean 4 (`v4.36.0`, `module` system) formalization, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), of Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang,
Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A Unified Framework for Stabilizing Generative
Flows* (`arXiv:2607.14272v1`).

## Formalization Notes

While formalizing *Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows*
(`arXiv:2607.14272v1`, `main.tex`) under standard Lean axioms, seven
groups of statement discrepancies in the compiled LaTeX source were identified, documented with
compiling counterexamples inside `namespace Papers.arxiv_2607_14272`
(`Papers/arxiv_2607_14272/Errata.lean` and `Papers/arxiv_2607_14272/Scenarios.lean`), and paired
with sharp amended statements:

1. **Multi-attractor local exponential stability (`Section IV-A, Proposition 1`,
   `main.tex` lines 296–301)**:
   - *Statement discrepancy*: writes the Lie derivative inequality using $V(x)$ rather than
     $V_{x^\ast}(x) = V(x) - V(x^\ast)$ (which cannot hold at $x^\ast$ whenever $V(x^\ast) > 0$ and
     $\delta > 0$), writes the decay bound as $\|x_t - x^\ast\| \le \|x_0\| e^{-(\delta/p)t}$
     without the $x^\ast$ offset in $\|x_0 - x^\ast\|$ or the conditioning prefactor
     $(C_0 / c_0)^{1/p}$, and omits the initial sublevel condition
     $V_{x^\ast}(x_0) < c_0 \varepsilon^p$ needed for forward invariance of
     $O(x^\ast, \varepsilon) = B_\varepsilon(x^\ast)$.
   - *Counterexamples (`Papers/arxiv_2607_14272/Errata.lean`)*:
     `erratum_prop1_nonzero_minimum` (on $\mathbb{R}$ with $V(x) = x^2 + 1$, $V(0) = 1$) and
     `erratum_prop1_anisotropic_prefactor_and_exit` (on `EuclideanSpace ℝ (Fin 2)` with
     $V(x) = x_0^2 + 100 x_1^2$ and linear spiral drift, giving a counterexample to both the un-prefactored bound and
     ball forward invariance without the sublevel hypothesis).
   - *Amended statements (`Papers/arxiv_2607_14272/Stability.lean`)*:
     `shiftedLyapunov`, `IsLocalLyapunovOn`, `local_exp_stability_of_lyapunov`,
     `local_exp_stability_of_lyapunov_upper`, and `local_exp_stability_of_lyapunov_ball`.

2. **Joint solvability of the weighted divergence PDE and local Lyapunov condition (`Section IV-A,
   Theorem 2`, `main.tex` lines 307–309 & `Appendix B-B, Theorem 4`,
   lines 876–1031)**:
   - *Statement discrepancy*: Theorem 2 asserts that for any base flow $u_t$ generating $p_t$, there
     exists a control $c_t$ that simultaneously generates the reweighted path
     $p'_t(x) = Z_t^{-1} e^{-J(x)} p_t(x)$ and satisfies the local Lyapunov exponential decay
     condition for $V \propto J + c$, arguing in Step 2 of Appendix B-B that global zero-integral
     compatibility implies solvability of the residual weighted divergence PDE for a tangential
     field $c_t^\top$ ($\langle \nabla V, c_t^\top \rangle = 0$). However, global zero-integral
     compatibility does not guarantee existence of a spatially differentiable joint controller (nor
     a tangential solution $c_t^\top$, which vanishes identically in $d = 1$ away from critical
     points). In addition, Step 2 (lines 971–978) writes $-\gamma_t(x_t) V(x_t)$ after defining the
     normal component with $\delta_t(x)$, and writes $V = -J$ whereas Theorem 2 and Step 3 use
     $V = J$ (or $V = k(J + c_0)$ with $k > 0$).
   - *Counterexamples (`Papers/arxiv_2607_14272/Errata.lean`)*:
     `erratum_thm2_stationary_no_joint_control` and
     `erratum_thm2_stationary_no_tangential_control` (on `EuclideanSpace ℝ (Fin 1)` for the
     stationary standard Gaussian $p_t(x) = (2\pi)^{-1/2} e^{-x^2/2}$ with $u_t = 0$,
     $J(x) = \frac{1}{2} x^2$, and $Z_t = 2^{-1/2}$, where positivity, normalization, the base
     continuity PDE, global zero-integral compatibility, and global $C^\infty$ smoothness of
     `normalControl` all hold, yet for every $\varepsilon > 0$ and $\delta > 0$ no spatially
     differentiable $c$ or tangential $c^\top$ solves the weighted divergence PDE at $t = 0$
     together with `IsLocalLyapunovOn` on $B_\varepsilon(0)$).
   - *Amended statements (`Papers/arxiv_2607_14272/Equivalence.lean`,
     `Papers/arxiv_2607_14272/LyapunovEquivalence.lean`)*:
     `weighted_divergence_iff`, `guided_flow_equiv_weighted_div_and_lyapunov`,
     `guided_flow_equiv_weighted_div_and_lyapunov_affine`,
     `orthogonal_decomposition_equiv_weighted_div_and_lyapunov`, and
     `nullspace_weighted_div_preserves_guidance_and_lyapunov` state the PDE and tangential
     compatibility conditions explicitly with consistent rate $\delta$, while
     `gaussian_joint_lyapunov_guidance_witness` exhibits a non-degenerate contracting Gaussian flow
     satisfying all hypotheses jointly.

3. **Energy-based model (EBM) Lyapunov potential sign (`Section IV-A, Proposition 2`,
   `main.tex` line 349 & `Appendix B-C, Proposition 3`, lines 1059 and 1086–1092)**:
   - *Statement discrepancy*: the third bullet of Proposition 2 writes $V(x) = -E(x)$ for a target
     Boltzmann distribution $p(x) \propto e^{-E(x)}$, whereas the proof in Appendix B-C (lines
     1087–1091) sets $V(x) = E(x)$ so that $p'_t(x) \propto e^{-V(x)} p_t(x) = e^{-E(x)} p_t(x)$
     and Lyapunov descent moves toward low-energy modes.
   - *Counterexample (`Papers/arxiv_2607_14272/Errata.lean`)*:
     `erratum_prop2_ebm_sign` (showing for $E(x) = \frac{1}{2} x^2$ on $\mathbb{R}$ that
     $V_{\mathrm{raw}}(x) = -E(x)$ reverses the Boltzmann density ordering and produces a
     non-integrable weight $e^{x^2/2}$, whereas $V(x) = E(x)$ preserves both).
   - *Amended statement (`Papers/arxiv_2607_14272/LyapunovEquivalence.lean`)*:
     `ebm_guidance_potential` uses $V(x) = E(x)$ in agreement with Appendix B-C.

4. **Pseudo-projection critical-point feasibility and local Lipschitz regularity (`Section IV-B,
   Theorem 3`, `main.tex` lines 383–393 & `Appendix B-C1, Theorem 5`, lines 1094–1128)**:
   - *Statement discrepancy*: (a) at critical points $\nabla V(x) = 0$, the denominator
     $\|\nabla V(x)\|^2$ vanishes and $\langle \nabla V(x), u_t(x) + c^\ast_t(x) \rangle +
     \delta V(x) \le 0$ reduces to $\delta V(x) \le 0$, which fails whenever $\delta V(x) > 0$;
     (b) near critical points $\nabla V(x_0) = 0$ (even for $C^\infty$ data $u, c, V$) or when
     $V \in C^1$ has nonvanishing but non-Lipschitz gradient $\nabla V$, `pseudoProjection` need
     not be continuous or locally Lipschitz; and (c) line 1117 contains a typographical display
     $\le \delta - V$ immediately corrected to $\le -\delta V$ on line 1125.
   - *Counterexamples (`Papers/arxiv_2607_14272/Errata.lean`)*:
     `erratum_thm3_critical_point_infeasible`, `erratum_thm3_discontinuous_at_critical_point`, and
     `erratum_thm3_not_locallyLipschitz_noncritical`.
   - *Amended statements (`Papers/arxiv_2607_14272/PseudoProjection.lean`,
     `Papers/arxiv_2607_14272/GuidedFlow.lean`)*:
     `pseudoProjection_mem_lyapunovControllerSet`,
     `pseudoProjection_mem_lyapunovControllerSet_of_ne_zero`, `locallyLipschitz_pseudoProjection`,
     `lipschitzWith_guidedField_of_global`, and `exists_localFlow_pseudoProjection`.

5. **Unconstrained linear control synthesis display in Scenario 2 (`Section IV-C2`,
   `main.tex` line 471)**:
   - *Statement discrepancy*: displays unconstrained linear minimization
     $\arg\min_c \nabla V(x) \cdot (u_t(x) + c(x, t)) + \delta V(x)$, which is unbounded below over
     $c(x, t) \in E$ whenever $\nabla V(x) \ne 0$.
   - *Counterexample & amended statements (`Papers/arxiv_2607_14272/Scenarios.lean`)*:
     `not_bddBelow_controlSynthesisObjective` proves unboundedness whenever $\nabla V(x) \ne 0$;
     `isMinOn_controlSynthesisObjective_closedBall` gives the closed-form minimizer under a norm
     budget $\|v\| \le R$, and `pseudoProjection_isMinOn_controlSynthesisFeasible` characterizes
     `pseudoProjection` as the minimum-deviation controller over the Lyapunov-feasible half-space.

6. **Coordinate-wise scaling in `LyaGuide-CS` (`Appendix A, Algorithms 1 & 2`,
   `main.tex` lines 837 & 866)**:
   - *Statement discrepancy*: divides each coordinate adjustment by the global squared norm
     $\|\nabla V(x)\|^2$ with unscaled target $\delta V(x)$. While this coincides with
     `LyaGuide-ES` when $d = 1$ (`lyaGuideCSUpdateLiteral_fin_one`), for $d \ge 2$ the resulting
     Lie derivative $\langle \nabla V(x), u_t(x) + c_t^\ast(x) \rangle$ can strictly exceed
     $-\delta V(x)$.
   - *Counterexamples (`Papers/arxiv_2607_14272/Errata.lean`,
     `Papers/arxiv_2607_14272/Algorithms.lean`)*:
     `erratum_algo_lyaguide_cs_dimension_two` and `exists_lyaGuideCSUpdateLiteral_not_le`.
   - *Amended statements (`Papers/arxiv_2607_14272/Algorithms.lean`)*:
     `lyaGuideCSUpdateRepaired` divides the $i$-th coordinate term by $(\nabla V(x)_i)^2$ with
     scaled target $(\delta / d) V(x)$, satisfying
     $\langle \nabla V(x), u(x) + c^\ast(x) \rangle \le -\delta V(x)$ whenever $d > 0$ and all
     gradient coordinates are nonzero (`inner_gradient_add_lyaGuideCSUpdateRepaired_le`).

7. **Scalar Lyapunov condition vs. pairwise contraction and gain-Hessian commutation in Wasserstein
   robustness (`Appendix B-D, Theorem 6 (*Robustness to Initial Distribution*)`, `main.tex` lines
   1154–1160 & `Lemma 1`, lines 1162–1218)**:
   - *Statement discrepancy*: (a) the first theorem in Appendix B-D (Theorem 6) states
     $W_2(p_t, p_t^\star) \le e^{-\delta t} W_2(p_0, p_0^\star)$ under only the pointwise scalar
     Lyapunov inequality $\langle \nabla V(x), f_t(x) \rangle \le -\delta V(x)$ rather than
     pairwise vector-field contraction (which is added in Theorem 7, lines 1220–1234);
     (b) the proof of Lemma 1 infers
     $K_t(x) \nabla^2 V(x) \succeq \kappa m I$ from $K_t(x) \succeq \kappa I$ and
     $\nabla^2 V(x) \succeq m I$, which fails when the symmetric positive-definite operators
     $K_t(x)$ and $\nabla^2 V(x)$ do not commute.
   - *Counterexamples (`Papers/arxiv_2607_14272/Errata.lean`)*:
     `erratum_thm_robust_scalar_lyapunov_insufficient` and
     `erratum_lem_lyap_to_contract_noncommuting`.
   - *Amended statements (`Papers/arxiv_2607_14272/Contraction.lean`,
     `Papers/arxiv_2607_14272/WassersteinStability.lean`)*:
     `contraction_of_gain_hessian`, `contraction_of_const_gain_hessian`,
     `contraction_of_scalar_gain_hessian`, `contraction_of_commuting_gain_hessian`,
     `wassersteinTwo_robustness_of_nonautonomousFlow_on_Icc`, and
     `wassersteinTwo_robustness_of_lyapunov_gain`.

## Source & Attribution

- **Title**: *Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows*
- **Author(s)**: Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, Junhong Liu
- **Copyright**: Copyright © 2026 Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, Junhong Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14272 (`arXiv:2607.14272v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, theorems, propositions, lemmas, and
  algorithmic update rules in Sections III-A, III-B, IV-A, IV-B, and IV-C and Appendices A, B-B,
  B-C, B-C1, and B-D of `arXiv:2607.14272v1` are formalized inside `namespace
  Papers.arxiv_2607_14272` (`Papers/arxiv_2607_14272.lean`) on canonical Mathlib, TauCeti, and
  PaperLib analytic, Hilbert-space, and optimal-transport carriers, paired with concrete
  non-degenerate 1D and 2D witnesses. Statement discrepancies in the compiled LaTeX source are
  documented in `## Formalization Notes` with compiling counterexamples in
  `Papers/arxiv_2607_14272/Errata.lean` (and `Papers/arxiv_2607_14272/Scenarios.lean`) alongside
  amended statements.
- **Empirical boundary**: Section V (*Experiments*) and Appendix B-E (*Experimental Configurations
  and Additional Experiments*), which report empirical neural-network and
  sampling evaluations, are empirical benchmarks outside the mathematical scope of this
  formalization.

## Module Map (`namespace Papers.arxiv_2607_14272`)

1. **`Papers/arxiv_2607_14272/FlowMatching.lean`** (Section III-A, Eq. (1), lines 230–242):
   - `flowMap` and `pushforwardPath`: probability flow ODE solution $\phi_t(x)$ via
     `ODE.nonautonomousFlow` and pushforward probability path $p_t = (\phi_t)_\# p_0$.
   - `isContinuityEquation_pushforwardPath`, `isContinuityEquation_pushforwardPath_of_norm_le`, and
     `exists_not_isContinuityEquation_pushforwardPath`: distributional continuity equation
     `TauCeti.IsContinuityEquation` under finite first moment (`TauCeti.HasFiniteMoment 1 p₀`) or
     uniformly bounded velocity, together with a heavy-tailed counterexample.
   - `marginalDensity`, `marginalVelocity`, `marginalVelocity_eq_integral_posterior`,
     `marginalDensity_smul_marginalVelocity`, and `integral_fderiv_marginal_eq_zero`: latent
     conditional marginalization and preservation of the weak continuity identity.

2. **`Papers/arxiv_2607_14272/ConditionalFlowMatching.lean`** (Section III-A, lines 238–247):
   - `flowMatchingLoss`, `condFlowMatchingLoss`, `condFlowMatchingLoss_eq_flowMatchingLoss_add`, and
     `isMinOn_condFlowMatchingLoss_iff`: exact decomposition of the Conditional Flow Matching (CFM)
     objective into the population Flow Matching objective plus a field-independent variance term,
     and coincidence of their minimizers.
   - `isContinuityEquation_witness2D` and `isMinOn_condFlowMatchingLoss_witness_iff`: concrete 2D
     flow and latent conditional flow witness on `EuclideanSpace ℝ (Fin 2)`.

3. **`Papers/arxiv_2607_14272/Stability.lean`** (Section III-B, Theorem 1;
   Section IV-A, Proposition 1):
   - `exp_stability_origin_of_lyapunov`, `limsup_ereal_log_norm_div_le_of_lyapunov`, and
     `limsup_log_norm_div_le_of_lyapunov`: exponential decay of $V(x(t))$ and $\|x(t)\|$,
     convergence $x(t) \to 0$, and `EReal`/real Lyapunov exponent bounds
     $\limsup_{t \to \infty} t^{-1} \log \|x(t)\| \le -\delta / p$.
   - `shiftedLyapunov`, `IsLocalLyapunovOn`, `local_exp_stability_of_lyapunov`,
     `local_exp_stability_of_lyapunov_upper`, and `local_exp_stability_of_lyapunov_ball`:
     multi-attractor shifted potential $V_{x^\ast}(x) = V(x) - V(x^\ast)$, forward invariance of
     $B_\varepsilon(x^\ast)$ under the sublevel barrier $V_{x^\ast}(x_0) < c_0 \varepsilon^p$, and
     exponential convergence with conditioning prefactor $(C_0 / c_0)^{1/p}$.

4. **`Papers/arxiv_2607_14272/Equivalence.lean`** (Section IV-A, Theorem 2;
   Appendix B-B, Theorem 4):
   - `divField`, `integral_divField_eq_zero`, `reweightedDensity`, and `normalControl`: spatial
     divergence, full-space divergence theorem via `MeasureTheory.integral_divergence_eq_zero`,
     reweighted density $p'_t(x) = Z_t^{-1} e^{-J(x)} p_t(x)$, and normal Lyapunov control
     $c_t^\perp(x)$.
   - `weighted_divergence_iff` and `zero_integral_compatibility`: equivalence between the
     reweighted continuity equation $\partial_t p'_t + \nabla \cdot (p'_t(u_t + c_t)) = 0$ and the
     weighted divergence PDE $\nabla \cdot (p'_t c_t) = p'_t (\langle \nabla J, u_t \rangle +
     \dot{Z}_t / Z_t)$, plus global zero-integral compatibility.
   - `orthogonal_decomposition_lyapunov_and_residual`,
     `guided_flow_equiv_weighted_div_and_lyapunov`,
     `guided_flow_equiv_weighted_div_and_lyapunov_affine`,
     `orthogonal_decomposition_equiv_weighted_div_and_lyapunov`, and
     `nullspace_weighted_div_preserves_guidance_and_lyapunov`.

5. **`Papers/arxiv_2607_14272/LyapunovEquivalence.lean`** (Section IV-A, Proposition 2,
   `LyaGuide-AS` / `LyaGuide-CS`; Appendix B-C, Proposition 3):
   - `gaussian_joint_lyapunov_guidance_witness`: contracting 1D Gaussian flow simultaneously
     satisfying positivity, Gaussian normalization $Z_t = \int e^{-J} p_t$, the base continuity
     PDE, the weighted divergence PDE, the reweighted continuity PDE, global Lyapunov decay, and
     closed-form exponentially converging guided trajectories.
   - `classifier_guidance_potential`, `reward_guidance_potential`, `ebm_guidance_potential`, and
     `inverse_problem_guidance_potential`: unified Lyapunov interpretations of classifier, reward,
     energy-based model, and Gaussian linear/nonlinear inverse-problem guidance.
   - `IsAsymptoticLyapunovOn`, `asymptotic_stability_of_lyaguide_as`,
     `asymptotic_stability_of_lyaguide_as_autonomous`, `IsComponentwiseLyapunovOn`,
     `isLocalLyapunovOn_of_componentwise`, and `local_exp_stability_of_componentwise`.

6. **`Papers/arxiv_2607_14272/PseudoProjection.lean`** (Section IV-B, Theorem 3,
   Figure 2; Appendix B-C1, Theorem 5):
   - `pseudoProjection`, `pseudoProjectionTime`, `lyapunovControllerSet`,
     `inner_gradient_add_pseudoProjection_le`, and `pseudoProjection_mem_lyapunovControllerSet`:
     closed-form half-space pseudo-projection and pointwise Lyapunov descent.
   - `pseudoProjection_pythagorean`, `norm_sub_pseudoProjection_le`,
     `eq_pseudoProjection_of_norm_sub_le`, and `sup_norm_sub_pseudoProjection_le`: pointwise
     Euclidean QP optimality, uniqueness, and uniform supremum comparison against exact projections.
   - `locallyLipschitz_pseudoProjection`, `lipschitzWith_pseudoProjection_of_global`, and
     `lipschitzWith_guidedField_of_global`: local and global Lipschitz continuity on non-critical
     domains.

7. **`Papers/arxiv_2607_14272/GuidedFlow.lean`** (Section IV-B, Theorem 3;
   Appendix B-C1, Theorem 5):
   - `guidedFlow`, `exists_guidedFlow_of_global`, `deriv_comp_guidedFlow_add_le`, and
     `exists_localFlow_pseudoProjection`: global and local ODE flow well-posedness via
     `TauCeti.flowOfLipschitz` and `TauCeti.centeredRadialRetraction`, orbit $C^1$ regularity,
     trajectory-wise Lyapunov decay, and a 2D anisotropic witness on the punctured plane.

8. **`Papers/arxiv_2607_14272/Scenarios.lean`** (Section IV-C, Scenarios 1 & 2
   (Sections IV-C1 & IV-C2), Eq. (3)):
   - `gradientCandidate`, `effectiveGradientGain`, and `pseudoProjection_gradientCandidate_eq`:
     score-based candidate guidance, gain clamping/monotonicity, and closed-form projection
     collapse.
   - `empiricalLyapunovLoss`, `softmaxImportanceWeight`, `weightedLyapunovLoss`,
     `regularizedWeightedLyapunovLoss`, `controlSynthesisObjective`,
     `not_bddBelow_controlSynthesisObjective`, `isMinOn_controlSynthesisObjective_closedBall`,
     `controlSynthesisFeasible`, and `pseudoProjection_isMinOn_controlSynthesisFeasible`.

9. **`Papers/arxiv_2607_14272/Algorithms.lean`** (Appendix A, Algorithms 1 & 2):
   - `lyaGuideESUpdate`, `lyaGuideASUpdate`, `lyaGuideCSUpdateLiteral`,
     `lyaGuideCSUpdateRepaired`, `lyaGuideCSUpdateLiteral_fin_one`,
     `inner_gradient_add_lyaGuideCSUpdateRepaired_le`, and `exists_lyaGuideCSUpdateLiteral_not_le`,
     together with a concrete 4-point 2D few-shot witness.

10. **`Papers/arxiv_2607_14272/Contraction.lean`** (Appendix B-D, Lemma 1):
    - `sublevelSet`, `contraction_of_fderiv_bound`, `contraction_of_gain_hessian`,
      `contraction_of_const_gain_hessian`, `contraction_of_scalar_gain_hessian`,
      `inner_comp_nonneg_of_commute`, `mul_norm_sq_le_inner_comp_of_commute`,
      `isSelfAdjoint_fderiv_gradient`, and `contraction_of_commuting_gain_hessian`.

11. **`Papers/arxiv_2607_14272/WassersteinStability.lean`** (Appendix B-D, Theorem 7,
    *Robustness to the Initial Distribution*):
    - `mem_sublevelSet_flowMap_of_lyapunov_nonpos`, `norm_flowMap_sub_le_exp_mul`,
      `wassersteinEDist_pushforward_le_of_contraction`,
      `wassersteinDist_pushforward_le_of_contraction`,
      `wassersteinTwo_robustness_of_nonautonomousFlow`,
      `wassersteinTwo_robustness_of_nonautonomousFlow_on_Icc`,
      `wassersteinTwo_robustness_of_lyapunov_gain`, and `wassersteinTwo_robustness_witness`.

12. **`Papers/arxiv_2607_14272/Errata.lean`**:
    - Compiling counterexamples on genuine Euclidean and measure-theoretic carriers for statement
      discrepancies in `arXiv:2607.14272v1` (see `## Formalization Notes`).
