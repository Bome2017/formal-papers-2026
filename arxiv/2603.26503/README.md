# The Adjoint State Method for Parametric Definable Optimization Without Smoothness or Uniqueness (`arXiv:2603.26503`)

## Formalization Notes

This document records statement discrepancies identified during formalization against `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot), together with compiling Lean 4 counterexamples under the paper's full standing assumptions and amended formulations verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Joint MFCQ Remark (Remark 2.2, `paper.tex:404–412`)

### Note

In Section 2.1 (Remark 2.2), the paper asserts that if MFCQ holds at a feasible point $(x, \theta)$ (Definition 2.1), then
$$\operatorname{Jac} G(x, \theta)^{\top} \lambda + \operatorname{Jac} H(x, \theta)^{\top} \mu = 0, \quad \lambda_i \ge 0 \ \forall i \in I(x, \theta) \implies \mu = 0,\ \lambda_i = 0 \ \forall i \in I(x, \theta).$$
This literal statement omits the complementarity requirement $\lambda_i = 0$ for **inactive** inequality constraints $i \notin I(x, \theta)$ (as well as $\lambda_i = 0$ in the conclusion when $i \notin I(x, \theta)$). When $I(x, \theta)$ is proper in $\{1, \dots, m\}$, arbitrary nonzero inactive multiplier components $\lambda_i$ ($i \notin I(x, \theta)$) can cancel $\operatorname{Jac} H(x, \theta)^{\top} \mu$ and force $\mu \neq 0$.

### Compiling Counterexample (`ConicKKT.lean`)

- **Example (`unrepairedCounterexNLP`)**: Take $n = q = m = p = 1$ with
  $$F(x, \theta) = 0, \qquad G(x, \theta) = -x + \theta - 1, \qquad H(x, \theta) = x - \theta.$$
  Every point with $x = \theta$ is feasible and optimal, the inequality constraint $G(x, \theta) = -1 < 0$ is strictly inactive everywhere ($I(x, \theta) = \varnothing$), and $\partial_x H(x, \theta) = 1$, so MFCQ (`ParamNLP.HasMFCQ`) and all of `SmoothStandingAssumptions` hold everywhere. At $(0, 0)$, choosing $\lambda = 1$ and $\mu = 1$ yields $\operatorname{Jac} G(0,0)^{\top} \lambda + \operatorname{Jac} H(0,0)^{\top} \mu = (-1, 1) \cdot 1 + (1, -1) \cdot 1 = (0, 0)$ with $\mu = 1 \neq 0$.
- **Theorem (`exists_smoothStandingAssumptions_not_unrepairedJointMFCQ`)**: Proves `∃ P : ParamNLP 1 1 1 1, SmoothStandingAssumptions P ∧ P.HasMFCQ 0 0 ∧ ¬ P.UnrepairedJointMFCQ 0 0`.

### Amended Statement (`ConicKKT.lean`)

Adding the inactive-multiplier condition `∀ i ∉ P.activeSet x θ, lam.ofLp i = 0` (matching the conic normal-cone characterization $\lambda \in N_K(C(x, \theta))$ used in Section 4.2) yields `lam = 0` and `mu = 0`, proved in `jointMFCQRepaired_of_hasMFCQ` (and for general proper cones in `jointRCQ_of_hasRCQ`).

---

### 2. Small-Step Subgradient Proposition (Proposition 4.11, `paper.tex:931–939`)

Proposition 4.11 reads: under Assumptions 4.4, for $\theta_{k+1} = \theta_k - s \alpha_k \operatorname{ASM}(\theta_k)$ with $s > 0$, $\alpha_k > 0$, $\alpha_k \to 0$, and $(\theta_k)_{k \in \mathbb{N}}$ bounded, for almost all $\theta_0 \in \mathbb{R}^q$ and all but finitely many $s > 0$, every accumulation point $\bar{\theta}$ satisfies $0 \in \partial^c f(\bar{\theta})$. The literal statement has two distinct mathematical gaps, each disproved under both `SmoothStandingAssumptions` and `StandingAssumptions`.

### 2(a). Omitted Non-Summability Hypothesis (`\sum_{k=0}^\infty \alpha_k = \infty`)

#### Note

The statement assumes only $\alpha_k > 0$ and $\alpha_k \to 0$ without non-summability (`¬ Summable α`). When $\sum_{k=0}^\infty \alpha_k < \infty$, steps have finite total variation and the sequence converges to a non-critical point for all nonzero initializations.

#### Compiling Counterexample (`SmallStepErrata.lean`)

- **Example (`summableCounterexNLP`)**: Take $n = q = m = 1$, $p = 0$, $F(x, \theta) = \theta^2 / 2$, and $G(x, \theta) = x^2 - 1$. Here $f(\theta) = \theta^2 / 2$, $\operatorname{ASM}(\theta) = \theta$ is the unique ASM output, and both `SmoothStandingAssumptions` and `StandingAssumptions` hold. With $\alpha_k = 2^{-(k+2)}$ ($\alpha_k > 0$, $\alpha_k \to 0$), for every $\theta_0 \neq 0$ and every $s \in (0, 1]$, the bounded sequence $\theta_k$ converges to $\bar{\theta} = \bigl(\prod_{k=0}^\infty (1 - s \alpha_k)\bigr) \theta_0 \neq 0$, where $0 \notin \partial^c f(\bar{\theta}) = \{\bar{\theta}\}$ and $0 \notin \operatorname{conv} D_f(\bar{\theta}) = \{\bar{\theta}\}$.
- **Theorem (`not_smallStepMethod_without_not_summable`)**: Refutes both quantifier orders (`¬ (∀ᵐ θ₀, ∃ finite S, ...)` and `¬ (∃ finite S, ∀ s ∉ S, ∀ᵐ θ₀, ...)`).

### 2(b). Clarke Criticality ($0 \in \partial^c f(\bar{\theta})$) vs. Conservative Criticality ($0 \in \operatorname{conv} D_f(\bar{\theta})$) and Excluded Step Sizes

#### Note

Even when non-summability `¬ Summable α` is included, an arbitrary selection $\operatorname{ASM}(\theta) \in D_f(\theta)$ is only guaranteed to be attracted to $\{ \bar{\theta} : 0 \in \operatorname{conv} D_f(\bar{\theta}) \}$, not to $\{ \bar{\theta} : 0 \in \partial^c f(\bar{\theta}) \}$, because the adjoint state formula can introduce spurious values outside $\partial^c f$ (as in Example 2.7). Moreover, a trajectory starting from a positive-measure set of initializations can land directly on a spurious point $\bar{\theta}$ with $0 \in D_f(\bar{\theta}) \setminus \partial^c f(\bar{\theta})$ for **infinitely many** step sizes $s > 0$, contradicting `"all but finitely many s > 0"` even under `¬ Summable α`.

#### Compiling Counterexample (`ClarkeStepErratum.lean`)

- **Example (`clarkeFailStepNLP`)**: Take $n = 2$, $q = 1$, $m = 5$, $p = 0$ with
  $$F(x, \theta) = \frac{(\theta + 1)^2}{2} + x_1 x_2, \qquad G(x, \theta) = (x_1,\, x_2 - \theta,\, x_2 + \theta,\, -x_1 - 2,\, -x_2 - \theta^2 - 2)^{\top}.$$
  Here `SmoothStandingAssumptions` and `StandingAssumptions` hold, $f(\theta) = (\theta + 1)^2 / 2$ has $\partial^c f(0) = \{1\}$ (so $0 \notin \partial^c f(0)$), yet at $\theta = 0$ the primal-dual KKT pair $x^* = (-1, 0)$, $\lambda^* = (0, 1, 0, 0, 0)$ gives $\operatorname{ASM}(0) = 0 \in D_f(0)$ while $\operatorname{ASM}(\theta) = \theta + 1 \in D_f(\theta)$ for $\theta \neq 0$.
- **Theorem (`not_smallStepMethod_clarke_all_but_finitely_many_s`)**: Taking the non-summable Robbins–Monro schedule $\alpha_k = 1 / (k + 2)$ (`¬ Summable α`, $\alpha_k \to 0$), for every $\theta_0 > 0$ (a set of positive Lebesgue measure), there exist infinitely many step sizes $s > 0$ (constructed via first hitting zeros for $k = 1, 2, \dots$) at which $\theta_k$ hits $0$ in finitely many steps and remains fixed at $0$, bounded, with $0 \notin \partial^c f(0)$. This refutes `∀ᵐ θ₀, ∃ finite S, ∀ s ∉ S, ... → 0 ∈ ∂^c f(θ̄)` even with `¬ Summable α`.

### Amended Statements (`SmallStepMethod.lean`)

Supplying `¬ Summable α` and replacing the target critical set by $\{ \bar{\theta} : 0 \in \operatorname{conv} D_f(\bar{\theta}) \}$, the small-step theorem holds unconditionally for **every** initialization $\theta_0$ and **every** step size $s > 0$ producing a bounded sequence, yielding nonemptiness of the conservative critical set, `Metric.infDist (θSeq k) A → 0`, and membership of every cluster point in $\{ \bar{\theta} : 0 \in \operatorname{conv} D_f(\bar{\theta}) \}$. This is proved in `smallStepMethod_repaired` (general conic `StandingAssumptions`), `smallStepMethod_repaired_ae` (matching the quantifier skeleton of Proposition 4.11), and `smallStepMethod_smooth_repaired` (`SmoothStandingAssumptionsGen`), supported by `definable_sard_finite_critical_values` (definable Morse–Sard theorem) and `isDiffInclusionLyapunov_of_conservative`.

## Source & Attribution

- **Title**: *The adjoint state method for parametric definable optimization without smoothness or uniqueness*
- **Author(s)**: Jérôme Bolte, Edouard Pauwels, Cheik Traoré
- **Copyright**: Copyright © 2026 Jérôme Bolte, Edouard Pauwels, Cheik Traoré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26503v1 (`arXiv:2603.26503v1`, 2026-04-22 snapshot); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, definition, example, and counterexample in `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot) is formalized inside `namespace Papers.arxiv_2603_26503` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Non-theorem prose boundaries**: Informal algorithmic-differentiation cost-model commentary ((2.4)–(2.6) and Remark 2.8, describing empirical software runtime heuristics) and non-mathematical acknowledgements/bibliography are not theorem statements and are not formalized.
- **Discrepancies documented in `## Formalization Notes`**: Two compiled statements in the source manuscript (Remark 2.2 and Proposition 4.11) do not hold as stated under their literal hypotheses; compiling counterexamples satisfying the paper's full standing assumptions (`exists_smoothStandingAssumptions_not_unrepairedJointMFCQ`, `not_smallStepMethod_without_not_summable`, and `not_smallStepMethod_clarke_all_but_finitely_many_s`) together with amended theorems (`jointMFCQRepaired_of_hasMFCQ`, `smallStepMethod_repaired`, `smallStepMethod_repaired_ae`, and `smallStepMethod_smooth_repaired`) are formalized and detailed in [Formalization Notes](#formalization-notes).

## Canonical Shared Infrastructure Reused

Rather than duplicating standard mathematical foundations, all objects and theorems are stated on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- Euclidean $L^2$ spaces and products: `EuclideanSpace ℝ (Fin d)` and `WithLp 2 (E₁ × E₂)`.
- Proper convex cones, polarity, and metric projection: `ProperCone ℝ E`, `K.polar`, and `K.proj` (`PaperLib.Optimization.Conic.ProperCone`).
- Nonsmooth variational analysis: `VariationalAnalysis.clarkeGradSubdiff`, `clarkeDirDeriv`, `convexNormalCone`, `clarkeNormalCone`, `HasAubinPropertyAt`, and `MetricDerivative` (`PaperLib.Optimization.VariationalAnalysis.*`) together with Ekeland's variational principle (`TauCeti.Topology.MetricSpace.Ekeland`).
- O-minimal geometry: `Real.OMinimalStructure`, `Real.semialgebraicOMinimalStructure`, Skolem selection, smooth cell decompositions, and cell parameterization (`PaperLib.Analysis.AnalyticOMinimality.*`).
- Conservative differential inclusions, Marchaud maps, and perturbed-inclusion convergence: `ODE.IsConservativeField`, `ODE.IsMarchaudMap`, `ODE.IsDiffInclusionLyapunov`, and `ODE.tendsto_infDist_zero_of_perturbed_inclusion` (`PaperLib.Analysis.ODE.{DifferentialInclusion,PerturbedInclusion}`).

## Module Map & Paper Correspondence

| Module | Source Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2603.26503.lean`](Papers/arxiv_2603_26503/) | Barrel export | Public re-export of all 17 paper submodules |
| [`Defs.lean`](Papers/arxiv_2603_26503/Defs.lean) | `prob:cpo`, `def:mfcq`, `rem:jointMFCQ`, `ass:specialcase`, `eq:solverp`, `eq:solverpd`, `alg:asm`, `def:conservative`, `def:definable`, `prob:cpoCone`, `def:mfcqCone`, `ass:standing`, `eq:KKTcone` | `JointSpace`, `ParamNLP`, `ParamConicProgram`, `ParamNLP.toConic`, `ParamNLP.HasMFCQ`, `ParamConicProgram.HasRCQ`, `IsPaperConservativeField`, `ParamConicProgram.asmOutputSet`, `StandingAssumptions`, `SmoothStandingAssumptionsGen`, `SmoothStandingAssumptions` |
| [`ConicKKT.lean`](Papers/arxiv_2603_26503/ConicKKT.lean) | `lem:normalConeCone`, `lem:eqmfcqrcq`, `rem:jointMFCQ`, `eq:adjceatwo`, `lem:complementarityCurves` | `convexNormalCone_properCone_eq`, `hasMFCQ_iff_toConic_hasRCQ`, `asmOutputSet_eq_toConic`, `cea_adjoint_eq_neg_partialGradX`, `jointMFCQRepaired_of_hasMFCQ`, `jointRCQ_of_hasRCQ`, `exists_smoothStandingAssumptions_not_unrepairedJointMFCQ`, `complementarity_deriv_eq_zero` |
| [`ValueRegularity.lean`](Papers/arxiv_2603_26503/ValueRegularity.lean) | `lem:rinnersemicontinuous`, `lem:sclosedgraph`, `lem:fcont` | `exists_local_error_bound_of_hasRCQ`, `hasAubinPropertyAt_feasibleSet_of_hasRCQ`, `isInnerSemicontinuous_feasibleSet_of_standingAssumptions`, `hasClosedGraph_primalSol_of_standingAssumptions`, `continuous_valueFun_of_standingAssumptions`, `locallyLipschitz_valueFun_of_standingAssumptions` |
| [`ClarkeKKT.lean`](Papers/arxiv_2603_26503/ClarkeKKT.lean) | `eq:KKTcone`, `ex:failclarke` | `exists_clarke_kkt_multiplier_of_mem_primalSol`, `failClarkeExample`, `failClarkeExample_valueFun_eq_zero`, `failClarkeExample_hasMFCQ`, `failClarkeExample_mem_primalDualSol`, `failClarkeExample_asmOutput_not_mem_clarkeGradSubdiff` |
| [`DefinableConservative.lean`](Papers/arxiv_2603_26503/DefinableConservative.lean) | `def:conservative`, `eq:chainrule` | `isCompact_of_isLocallyBounded_hasClosedGraph`, `IsLocallyBoundedMap.convexHull`, `HasClosedGraphMap.convexHull`, `isPaperConservativeField_iff_ode`, `IsPaperConservativeField.ae_hasDerivAt_comp_locallyLipschitz`, `IsPaperConservativeField.convexHull` |
| [`ClarkeConservative.lean`](Papers/arxiv_2603_26503/ClarkeConservative.lean) | `def:clarkesubdiff`, `rmk:consequenceasm`(iv), `ex:clarkecase` | `isPaperConservativeField_gradient_of_contDiff`, `clarkeGradSubdiff_subset_convexHull_of_conservative`, `dini_deriv_bounds_of_conservative`, `partialClarkeSubdiff_subset_partialField_clarkeGradSubdiff` |
| [`DefinableNullity.lean`](Papers/arxiv_2603_26503/DefinableNullity.lean) | `def:definable` (cell measure) | `volume_eq_zero_of_isDefinable_interior_empty`, `volume_eq_zero_of_isDefinableIn_interior_empty` |
| [`DefinableToolkit.lean`](Papers/arxiv_2603_26503/DefinableToolkit.lean) | `def:definable`, `lem:edlem8` | `IsDefinableMapIn.comp`, `IsDefinableSetValuedIn.closure`, `IsDefinableSetValuedIn.convexHull`, `IsDefinableMapIn.fderiv_of_contDiff`, `isDefinableMapIn_gradient_of_contDiff`, `exists_definable_castaing` |
| [`DefinableChainRule.lean`](Papers/arxiv_2603_26503/DefinableChainRule.lean) | `theo:main` (`[Pauwels 2023, Thm 2 & Lem 6]`) | `isPaperConservativeField_of_definable_curve_chainRule` |
| [`DefinableClarke.lean`](Papers/arxiv_2603_26503/DefinableClarke.lean) | `def:clarkesubdiff`, `ex:clarkecase` (`[Davis et al. 2020]`) | `isDefinableSetValuedIn_clarkeGradSubdiff`, `clarkeGradSubdiff_isPaperConservativeField` |
| [`ConicRegularity.lean`](Papers/arxiv_2603_26503/ConicRegularity.lean) | `prop:locboundp`, `eq:eqsvalfunct` | `nonempty_multMap_of_hasRCQ`, `nonempty_primalDualSol_of_standingAssumptions`, `nonempty_asmOutputSet_of_standingAssumptions`, `isLocallyBoundedMap_primalDualSol`, `hasClosedGraph_primalDualSol`, `isLocallyBoundedMap_asmOutputSet`, `hasClosedGraph_asmOutputSet`, `valueFun_eq_lagrangian_of_mem_primalDualSol` |
| [`ConicDefinability.lean`](Papers/arxiv_2603_26503/ConicDefinability.lean) | `theo:main`, `lem:edlem9` | `isDefinableFunIn_valueFun`, `isDefinableSetValuedIn_primalDualSol`, `isDefinableSetValuedIn_asmOutputSet`, `exists_definable_castaing_primalDualSol` |
| [`MainTheorem.lean`](Papers/arxiv_2603_26503/MainTheorem.lean) | `theo:main`, `theo:mainsmooth`, general o-minimal remark, `rmk:consequenceasm`(iv), `eq:clarkesubdiffvf`, `ex:clarkecase` | `asmOutputSet_isPaperConservativeField`, `clarkeGradSubdiff_valueFun_subset_convexHull_asmOutputSet`, `asmOutputSet_smooth_isPaperConservativeField_gen`, `asmOutputSet_smooth_isPaperConservativeField`, `ae_hasDerivAt_valueFun_of_smoothStandingAssumptions`, `asmSelection_ae_hasDerivAt_of_smoothStandingAssumptions`, `dini_deriv_bounds_of_asmOutputSet`, `standingAssumptions_clarkeGradSubdiff`, `convexHull_asmOutputSet_clarke_isPaperConservativeField`, `partialClarkeMultMap`, `partialClarkeAsmOutputSet` |
| [`SmallStepMethod.lean`](Papers/arxiv_2603_26503/SmallStepMethod.lean) | `sect:implicopt`, `cor:smallStepMethod` (repaired) | `definable_sard_finite_critical_values`, `isDiffInclusionLyapunov_of_conservative`, `smallStepMethod_repaired`, `smallStepMethod_repaired_ae`, `smallStepMethod_smooth_repaired` |
| [`SmallStepErrata.lean`](Papers/arxiv_2603_26503/SmallStepErrata.lean) | `cor:smallStepMethod` (formalization note: omitted `¬ Summable α`) | `summableCounterexNLP`, `not_smallStepMethod_without_not_summable` |
| [`ClarkeStepErratum.lean`](Papers/arxiv_2603_26503/ClarkeStepErratum.lean) | `cor:smallStepMethod` (formalization note: `∂^c f` vs `conv D_f` and quantifier on `s`) | `clarkeFailStepNLP`, `not_smallStepMethod_clarke_all_but_finitely_many_s` |
| [`FractalCounterexample.lean`](Papers/arxiv_2603_26503/FractalCounterexample.lean) | `def:setcounterexample`, `fig:fractal`, `lem:subseqtocantor`, `lem:fnctcounterex`, `theo:counterex` | `fractalStage`, `fractalSet`, `fractalSet_nonempty_closed_emptyInterior_compact`, `not_isDefinableIn_fractalSet`, `exists_seq_compl_accum_eq`, `exists_counterex_fn_of_closed_emptyInterior`, `exists_fractalSet_counterex_fn`, `exists_nondefinable_asm_counterexample` |
