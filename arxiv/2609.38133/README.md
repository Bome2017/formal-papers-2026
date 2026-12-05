# Multi-Agent Flow Matching with Decoupled Generative Guidance

Lean 4 formalization of **Multi-Agent Flow Matching with Decoupled Generative Guidance** (`arXiv:2609.38133v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multi-Agent Flow Matching with Decoupled Generative Guidance*
- **Author(s)**: Ruoyu Lin, Magnus Egerstedt, Fabio Pasqualetti
- **Copyright**: Copyright © 2026 Ruoyu Lin, Magnus Egerstedt, Fabio Pasqualetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38133 (`arXiv:2609.38133v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, statements, and proofs in Sections 2–3 and Appendix A of `arXiv:2609.38133v1` under standard Lean axioms:

- **Section 2 (Multi-Agent Flow Matching & Disentangled Control Guidance)**: Euclidean single-agent, joint $N$-agent, and factor-subset state spaces; marginal probability path density and marginal flow-matching vector field (`marginalDensity`, `marginalVectorField`); multi-agent conditional flow matching (MAC-FM) objective (`macfmLoss`); control-affine guided generative dynamics (`IsGuidedTrajectory`); $C^1$ trajectory chain rules (`hasDerivWithinAt_comp_subState`, `hasDerivWithinAt_comp_jointState`); shared-entangled (SE) factor-graph conditions (`SEFactorGraph`, `SatisfiesSELocal`, `SatisfiesSEAllocation`); private-entangled (PE) conditions with subadditive class-$\mathcal{K}_\infty$ dissipation (`IsSubadditiveClassKInf`, `peTotalViolation`, `peRhs`, `SatisfiesPELocal`); and existence and uniqueness of positive-definite quadratic program minimizers over nonempty closed convex sets (`existsUnique_quadObj_minimizer`).
- **Section 3.1 (SE Finite-Horizon Convergence & Adaptive Guidance)**: time-varying SE barrier and weighted allocation (`seBarrierVal`, `seZetaAlloc`); finite-horizon barrier invariance and terminal constraint satisfaction (**Theorem 3.1**: `se_finite_horizon`, `se_finite_horizon_terminal`, `se_finite_horizon_timeVarying`); explicit $C^2$ conflict-blending function (`phiDelta`, `contDiff_two_phiDelta`) and adaptive weights (`adaptiveSEWeights`); local SE quadratic program feasibility and unique positive-definite minimization (**Proposition 3.2**: `adaptive_se_guidance_pointwise`, `adaptive_se_guidance`); and a concrete two-agent competing-factor witness (`seTwoAgentWitness_thm`).
- **Section 3.2 (PE Finite-Horizon Convergence & Local Feasibility)**: subadditive power gain $\alpha^{\mathrm{PE}}(s) = c s^\rho$ (`peAlpha`, `isSubadditiveClassKInf_peAlpha`); finite-horizon decay bound and exact terminal vanishing (**Theorem 3.3**: `peFiniteHorizonConvergence`, `pePrivateSatisfaction_at_terminal`); closed-form local PE quadratic program minimizer and feasibility (**Corollary 3.4**: `peQPMinimizer`, `peQPMinimizer_isUniqueMin`, `peLocalFeasibility`); and concrete two-agent finite-time witnesses (`peGuidance_witness_half`, `peGuidance_finiteTime_witness`).
- **Section 3.3 (Distributional Deviation Bound)**: joint guidance correction (`jointGuidanceCorrection`); pointwise Grönwall trajectory deviation estimate (`norm_guided_sub_nominal_le`); $2$-Wasserstein deviation bound between terminal nominal and guided distributions and Lipschitz decoder pushforward contraction (**Theorem 3.5**: `wassersteinEDist_guided_nominal_le`, `wassersteinDist_guided_nominal_le`, `decoder_wassersteinDist_le`, `wasserstein_guidance_deviation_bound`); and a concrete two-agent non-Dirac witness (`example_wasserstein_two_agent`).

Section 4 and Appendices B–C report empirical MuJoCo simulation benchmarks for multi-robot bridge manipulation and multi-object tabletop scene generation without additional mathematical theorems.

## Modules

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_38133.lean`](Papers/arxiv_2609_38133/) | Umbrella module re-exporting all formalization modules |
| [`Papers/arxiv_2609_38133/Defs.lean`](Papers/arxiv_2609_38133/Defs.lean) | State spaces, marginal flow matching, MAC-FM loss, control-affine dynamics, $C^1$ chain rules, SE/PE predicates, and positive-definite QP minimizers |
| [`Papers/arxiv_2609_38133/SEGuidance.lean`](Papers/arxiv_2609_38133/SEGuidance.lean) | Theorem 3.1 (`thm:SE_finite_horizon`), explicit $C^2$ spline $\phi_\delta$, Proposition 3.2 (`prop:c2_feasibility`), and two-agent witness |
| [`Papers/arxiv_2609_38133/PEGuidance.lean`](Papers/arxiv_2609_38133/PEGuidance.lean) | Theorem 3.3 (`thm:private_finite_time`), closed-form QP minimizer, Corollary 3.4 (`cor:PE_local_feasibility`), and two-agent witnesses |
| [`Papers/arxiv_2609_38133/Wasserstein.lean`](Papers/arxiv_2609_38133/Wasserstein.lean) | Grönwall trajectory bound, Theorem 3.5 (`thm:wasserstein`) in latent and decoded spaces, and two-agent witness |
| `## Formalization Notes` | Formalization formalization notes for `arXiv:2609.38133v1` |
