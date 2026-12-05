# HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs (`arXiv:2605.00820v1`)

Lean 4 formalization of the learning-theoretic framework and PDE operator-splitting guarantees in
Jinpai Zhao, Nishant Panda, Yen Ting Lin, Eirik Valseth, Diane Oyen, and Clint Dawson,
*HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs*, `arXiv:2605.00820v1`
(`cs.CE`, `cs.LG`, `cs.NA`, `math.NA`).

## Formalization Notes

The notes below record three statement discrepancies identified during the formalization of
Jinpai Zhao, Nishant Panda, Yen Ting Lin, Eirik Valseth, Diane Oyen, and Clint Dawson,
*HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs*
(`arXiv:2605.00820v1`, `main.tex`), together with compiling
counterexamples on the canonical periodic Sobolev space `TorusSobolev 1 1`
(`Papers/arxiv-2605.00820/Errata.lean`) and amended theorem formulations.

### 1. `thm:error_decomp_appendix` and `ass:regularity` `(R2)` (`arXiv:2605.00820v1`, `main.tex:1824–1828`, `2035–2116`)

- **Compiled statement**: Assumption `(R2)` (`main.tex:1824–1828`) assumes only the single-point
  Sobolev growth bound $\|\Phi^{(i)}_t(u)\|_{H^s} \le e^{\omega |t|} \|u\|_{H^s}$ for $|t| \le T$.
  In the proof of `thm:error_decomp_appendix` (Step `(i)`, `main.tex:2082–2087`), the paper
  deduces from `(R2)` that compositions of exact sub-flows are Lipschitz in $L^2$ with constant
  $e^{\omega (T - t_j)}$, i.e.,
  $\|\Phi^{(i_k)}_{\tau_k} \circ \cdots \circ \Phi^{(i_{j+1})}_{\tau_{j+1}}(a) - \Phi^{(i_k)}_{\tau_k} \circ \cdots \circ \Phi^{(i_{j+1})}_{\tau_{j+1}}(b)\|_{L^2} \le e^{\omega (T - t_j)} \|a - b\|_{L^2}$,
  and concludes the sub-solver bound
  $\|\Psi_\theta(x) - \widehat{\Psi}_\theta(x)\|_{L^2} \le C_{\mathrm{sol}} e^{\bar{\omega} T} (\sum_{j=1}^k \tau_j^{q+1}) \|u_0\|_{H^s}$.
- **Note**: For $s > 0$, an $H^s$-bounded growth condition on $\Phi^{(i)}_t$ does not imply
  $L^2$-Lipschitz stability: a linear operator $\Phi^{(i)}_t$ can map a small $L^2$-perturbation
  of high-frequency Sobolev modes to a large low-frequency $L^2$-perturbation while still
  satisfying $\|\Phi^{(i)}_t(u)\|_{H^s} \le e^{\omega |t|} \|u\|_{H^s}$. Consequently, the
  $L^2$ sub-solver error bound of `thm:error_decomp_appendix` does not hold under `(R2)` alone,
  even for linear sub-flows solving smooth PDE sub-problems.
- **Lean counterexample**: `Papers.arxiv_2605_00820.erratum_error_decomp_appendix_counterexample`
  in `Papers/arxiv-2605.00820/Errata.lean` constructs linear sub-flows `erratumPhi` (identity and
  a high-to-low Fourier shear `e_{100} ↦ e_0` scaled by the $H^1$ mode weight $w_{100} > 600$)
  and approximate primitives `erratumPhiHat` on `TorusSobolev 1 1` with two-step strategy
  `erratumStrategy` ($\tau_1 = 1/10$, $\tau_2 = 9/10$, $T = 1$). Every assumption (`IsSubflowOf`,
  `(R2)` growth `HasExactGrowth` with $\omega = 1$, `(S1)` accuracy `HasPrimitiveAccuracy` with
  $\delta = (1/100, 0)$, $q = 1$, $C_{\mathrm{sol}} = 1/100$, and `(S2)` stability
  `HasSobolevLipschitzStability` with $\tilde{\omega} = 1$) holds, while the actual $L^2$ error
  satisfies
  `‖toL2Embed zero_le_one (evalHycop erratumPhi () erratumStrategy erratumE0) - toL2Embed zero_le_one (evalHycop erratumPhiHat () erratumStrategy erratumE0)‖ ≥ 9 / 200`
  whereas the stated upper bound evaluates strictly below `9 / 200`.
- **Formalized statement**: `thm_error_decomp_appendix` in `Papers/arxiv-2605.00820/ErrorDecomp.lean`
  (re-exported as `erratum_error_decomp_repaired` in `Papers/arxiv-2605.00820/Errata.lean`) adds
  the missing $L^2$-Lipschitz stability hypothesis `HasL2LipschitzStability` for the exact
  sub-flows, under which Step `(i)` and the stated bound hold in full.

### 2. `prop:lie` (`arXiv:2605.00820v1`, `main.tex:1943–1967`)

- **Compiled statement**: `prop:lie` (`main.tex:1943–1953`) asserts that for smooth observables $g$
  and regular initial data $u$, $g(\Phi^{(\mathcal{F})}_t(u)) = (e^{t \mathcal{L}_{\mathcal{F}}} g)(u)$
  where $e^{t \mathcal{L}_{\mathcal{F}}} = \sum_{k=0}^\infty \frac{t^k}{k!} \mathcal{L}_{\mathcal{F}}^k$
  is a strongly convergent series.
- **Note**: Smoothness ($C^\infty$) of $F$ and $g$ is not sufficient for a function along an
  integral curve to equal its Taylor series at $t = 0$; non-analytic $C^\infty$ observables can be
  flat at $t = 0$ (all iterated Lie derivatives vanish at $u$) while taking nonzero values for
  $t > 0$. (In addition, `main.tex:1964` writes the scalar trajectory derivative $\frac{d}{dt}\psi(t)$
  as $(\mathcal{L}_{\mathcal{F}} \psi)(t)$ where $\mathcal{L}_{\mathcal{F}}$ acts on state-space
  observables $X \to \mathbb{R}$; the chain rule along the flow gives
  $\frac{d}{dt}[g(\Phi^{(\mathcal{F})}_t(u))] = (\mathcal{L}_{\mathcal{F}} g)(\Phi^{(\mathcal{F})}_t(u))$.)
- **Lean counterexample**: `Papers.arxiv_2605_00820.erratum_prop_lie_counterexample` in
  `Papers/arxiv-2605.00820/Errata.lean` constructs on `TorusSobolev 1 1` the constant $C^\infty$
  vector field `F(_) = erratumE0`, integral curve `γ(t) = t • erratumE0`, and $C^\infty$ observable
  `g(u) = expNegInvGlue (Re u_0)` (`ContDiff ℝ (⊤ : ℕ∞)`). Every iterated Lie derivative
  `Dynamics.iteratedLieDeriv F k g (γ 0)` vanishes (`= 0` for all `k : ℕ`), so the Lie series at
  `t = 1` sums to `0`, whereas `g(γ 1) = exp(-1) ≠ 0`.
- **Formalized statement**: `lieTransform_taylor_remainder` gives the exact finite Taylor–Lie
  identity with integral remainder for any $C^\infty$ vector field and observable, and
  `prop_lie_transform_of_analytic_bound` in `Papers/arxiv-2605.00820/Splitting.lean` (re-exported as
  `erratum_prop_lie_repaired` in `Papers/arxiv-2605.00820/Errata.lean`) proves `HasSum` and `tsum`
  convergence under Cauchy–analytic bounds `|Dynamics.iteratedLieDeriv F k g (γ τ)| ≤ M * R^k`
  along the trajectory.

### 3. `thm:optimal_policy` Part 2 → Part 3 (`arXiv:2605.00820v1`, `main.tex:810–814`, `2154–2157`)

- **Compiled statement**: In the proof of `thm:optimal_policy` (`main.tex:2154–2157`), Part 2 invokes
  Berge's maximum theorem to obtain upper hemicontinuity and Borel measurable selection for the
  $\varepsilon$-optimal correspondence $\Theta^*_\varepsilon(x) \subseteq \bar{\Theta}$, and then
  cites approximate selection (Michael 1956) through the continuous relaxation
  $\iota(\bar{\Theta}) \subset \mathbb{R}^{K_{\max}(n+1)+1}$ before assuming a continuous
  $\varepsilon$-optimal policy $\theta^*_\varepsilon : \Lambda \to \bar{\Theta}$ for Part 3.
- **Note**: Michael's continuous selection theorem requires convex values (or appropriate
  lower-semicontinuous convex-valued structure), whereas the relaxed sublevel sets
  $\iota(\Theta^*_\varepsilon(x))$ are neither lower hemicontinuous nor convex in general (indeed,
  $\iota(\bar{\Theta})$ is disconnected across step counts $k$, and even at fixed length $k = 1$,
  nonlinear flow losses can create disconnected double-well sublevel sets across compact parameter
  intervals). Consequently, an $\varepsilon$-optimal correspondence that is nonempty and upper
  hemicontinuous on compact $\Lambda$ need not admit a continuous $\varepsilon$-optimal selector.
- **Lean counterexample**: `Papers.arxiv_2605_00820.erratum_optimal_policy_no_continuous_selector`
  in `Papers/arxiv-2605.00820/Errata.lean` exhibits `Λ = [0, 1] ⊆ ℝ`, `n = 1`, `Kmax = 1`,
  `τ_min = 1`, `τ_max = 2`, `ε = 1/4`, smooth unitary phase-rotation semigroup subflow
  `rotPhaseFlow _ _ τ u = exp(i π τ) • u` (with `rotPhaseFlow 0 0 0 u = u` and generator
  `rotPhaseGen u = (i π) • u`, explicitly proved to satisfy `IsSubflowOf`, `HasExactGrowth`,
  `HasL2LipschitzStability`, `HasSobolevLipschitzStability`, and `HasPrimitiveAccuracy`), constant
  state `erratumU0`, and continuous target `erratumUref x = ((2x - 1) + i) e_0`. By Berge's theorem,
  `epsOptimalSet` is nonempty (`nonempty_epsOptimalSet`) and upper hemicontinuous
  (`upperHemicontinuousOn_epsOptimalSet`) on `[0, 1]`, yet no continuous function
  `z_sel : ℝ → EuclideanSpace ℝ (Fin 3)` takes values in `epsOptimalSet` across `[0, 1]`.
- **Formalized statement**: `exists_measurable_epsOptimal_policy` in
  `Papers/arxiv-2605.00820/Policy.lean` proves the unconditional Borel-measurable
  $\varepsilon$-optimal selection of Part 2 via Kuratowski–Ryll–Nardzewski measurable selection on
  the continuous constant correspondence `Γ`, while `thm_optimal_policy_neural_of_continuous`
  (re-exported as `erratum_optimal_policy_repaired` in `Papers/arxiv-2605.00820/Errata.lean`)
  makes the continuous $\varepsilon$-optimal selector assumption of `main.tex:2156` explicit in Part 3.
  Additionally, `thm_fitting` in `Papers/arxiv-2605.00820/FittingAndShift.lean` establishes
  compositional universal approximation unconditionally without assuming a continuous $\arg\min$
  selector by constructing a constant-in-$x$ iterated Lie–Trotter schedule approximated directly by
  a depth-2 `Real.sigmoid` neural network.

### 4. Regularity Hypotheses, Higher-Order Splitting, and Strategy Length

- **`L²`-Lipschitz stability and displacement bounds in `thm_existence` and `thm_fitting`**:
  Both `thm_existence` (`Splitting.lean`) and `thm_fitting` (`FittingAndShift.lean`) inherit the
  `HasL2LipschitzStability` hypothesis for the exact sub-flows from the `(R2)` gap discussed in §1.
  In addition, rather than deriving Lie–Trotter splitting from the `(R1)`/`(R3)` commutator bounds
  (`HasCommutatorBound`, `HasHigherCommutatorBound`, whose predicates in `Defs.lean` take
  $H^s \to H^s$ vector fields), `thm_existence` and `thm_fitting` (via
  `lieTrotter_local_error_of_subflows`) assume $H^{s_0} \to L^2$ Lipschitz continuity of the
  sub-generators (`hFlip`), $O(\tau)$ displacement bounds (`hmove_full`, `hmove_sub`), and the
  cocycle property (`hcocycle`) for `Φ_full`. For bounded linear generators on Banach spaces,
  `thm_existence_ofBounded`, `boundedOperators_hasCommutatorBound`, and
  `boundedOperators_hasHigherCommutatorBound` (`Splitting.lean`) formalize the commutator-based
  route directly.
- **Higher-order splitting hypotheses in `cor_higher_order_splitting` and `cor_total_error`**:
  For general splitting order $p$, `cor_higher_order_splitting` (`Splitting.lean`) takes the
  one-step local truncation error $O(h^{p+1})$ (`hloc`) and $L^2$-Lipschitz stability (`hstab`) as
  explicit hypotheses (transferring them to global $O(h^p)$ error via `ladyWindermere_fan`), and
  `cor_total_error` (`ErrorDecomp.lean`) takes the global $O(h^p)$ splitting error bound (`hsplit`)
  as a hypothesis rather than deriving arbitrary-order PDE commutator expansions from `(R3)`.
  Second-order Strang splitting ($p = 2$) is derived explicitly for bounded linear generators in
  `cor_strang_ofBounded`.
- **`SplitStrategy` permits `len = 0`**: In `Defs.lean`, `SplitStrategy n Kmax` requires only
  `len ≤ Kmax` and therefore permits `len = 0` (the identity/zero-step strategy
  `emptySplitStrategy`), whereas `main.tex` restricts $k \in [2, K_{\max}]$ (or $k \ge 1$ in
  $\mathcal{C} = \bigcup_{k \ge 1} \mathcal{C}_k$). Permitting `len = 0` handles the $t = 0$ case
  in `thm_fitting` and ensures `BoundedSplitStrategySet` is nonempty for all `Kmax : ℕ`.

## Source & Attribution

- **Title**: *HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs*
- **Author(s)**: Jinpai Zhao, Nishant Panda, Yen Ting Lin, Eirik Valseth, Diane Oyen, Clint Dawson
- **Copyright**: Copyright © 2026 Jinpai Zhao, Nishant Panda, Yen Ting Lin, Eirik Valseth, Diane Oyen, Clint Dawson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00820 (`arXiv:2605.00820v1`); arXiv cs.CE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, proposition, lemma, and counterexample in this formalization is proved
  under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Theoretical coverage**: Covers all mathematical definitions, propositions, lemmas, theorems,
  and corollaries in the compiled source across §3 (`hycop_method_new.tex`),
  §4 (`main.tex`), and Appendix A (`main.tex`),
  building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  - Periodic torus Sobolev and $L^2$ spaces: `PaperLib.Analysis.Sobolev.PeriodicBox.Basic`
  - Bounded-semigroup Lie–Trotter and Strang operator splitting:
    `PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting`
  - Softmax, softplus, and Lie derivatives: `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`,
    `PaperLib.Analysis.Matrix.DissipativeExponential`,
    `PaperLib.Optimization.FeedbackLinearization.Basic`
  - Berge maximum theorem and Kuratowski–Ryll–Nardzewski measurable selection:
    `PaperLib.Topology.Semicontinuity.BergeMaximum`,
    `PaperLib.MeasureTheory.Constructions.BergeMaximum`
  - Single-hidden-layer sigmoid universal approximation:
    `PaperLib.NumericalAnalysis.NeuralNetwork.{Defs,SigmoidUniversal}`
  - Wasserstein-1 distance and Kantorovich–Rubinstein duality:
    `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.{Basic,KantorovichRubinstein}`
- **Out-of-scope empirical sections**: §5 and Appendices B–D describe numerical PDE benchmarks
  (Navier–Stokes, shallow-water, advection–diffusion–reaction, Burgers, Kuramoto–Sivashinsky),
  evolution-strategy training setups, tables, and figures; these empirical sections are not
  formalized.
- **Statement discrepancies**: Three mathematical statement discrepancies in `arXiv:2605.00820v1`
  (`thm:error_decomp_appendix` / `(R2)`, `prop:lie`, and `thm:optimal_policy` Part 2 → Part 3) have
  explicit compiling counterexamples on `TorusSobolev 1 1` and amended theorems documented in
  `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2605_00820/Errata.lean).

## Source-to-Module Mapping

| Source section / label (`arXiv:2605.00820v1`) | Lean file | Main declarations |
|:--- |:--- |:--- |
| §A.1 Function spaces, `def:stable_split`, `ass:regularity`, `ass:approx`, `def:strategy`, `def:loss`, §3 (`eq:hycop_comp`, `eq:objective`), §A.4 Lie formalism | [`Defs.lean`](Papers/arxiv_2605_00820/Defs.lean) | `TorusL2`, `TorusSobolev`, `sobolevEmbed`, `toL2Embed`, `FlowStep`, `composeFlow`, `CompositeFlowClass`, `iteratedStepProg`, `SplitStrategy`, `strategyRelaxEmbed`, `decodeSoftmaxPolicy`, `exists_rawLogits_decodeSoftmaxPolicy`, `evalHycop`, `surrogateLoss`, `expectedRisk`, `lieDeriv_lieBracket_eq`, `IsSubflowOf`, `HasCommutatorBound`, `nestedLieBracket`, `HasHigherCommutatorBound`, `HasExactGrowth`, `HasL2LipschitzStability`, `HasPrimitiveAccuracy`, `HasSobolevLipschitzStability` |
| `prop:lie`, `thm:existence` (Steps 1–3), higher-order splitting corollary | [`Splitting.lean`](Papers/arxiv_2605_00820/Splitting.lean) | `lieTransform_taylor_remainder`, `prop_lie_transform_of_analytic_bound`, `lieTrotter_n_ofBounded_global_error`, `thm_existence_ofBounded`, `cor_strang_ofBounded`, `nestedCLM`, `boundedOperators_hasCommutatorBound`, `boundedOperators_hasHigherCommutatorBound`, `lieTrotter_local_error_of_subflows`, `ladyWindermere_fan`, `cor_higher_order_splitting`, `thm_existence` |
| `thm:error_decomp`, `eq:error_decomp`, `thm:error_decomp_appendix`, `cor:total_error`, three-term mismatch bound, PDE instantiation | [`ErrorDecomp.lean`](Papers/arxiv_2605_00820/ErrorDecomp.lean) | `error_decomp_triangle`, `thm_error_decomp_appendix`, `cor_total_error`, `cor_total_error_dom`, `strangStepProg`, `cor_total_error_strang`, `error_decomp_with_mismatch`, `advectFlow`, `cosMultFlow`, `cosMultEuler`, `advect_cosMult_noncommuting`, `concrete_advect_cosMult_error_decomp` |
| `thm:optimal_policy` (Parts 1–3), `def:strategy` decoding | [`Policy.lean`](Papers/arxiv_2605_00820/Policy.lean) | `BoundedSplitStrategySet`, `strategyRelaxSet`, `isCompact_strategyRelaxSet`, `decodeStrategy`, `continuousOn_evalHycop_relax`, `continuousOn_relaxLoss`, `thm_optimal_policy_attainment`, `marginalOptimalLoss`, `epsOptimalSet`, `upperHemicontinuousOn_epsOptimalSet`, `exists_measurable_epsOptimal_policy`, `exists_singleHiddenLayerVec_sigmoid_approx_compact`, `thm_optimal_policy_neural_of_continuous` |
| `thm:fitting`, `ass:lipschitz_inputs`, `lem:lipschitz_loss`, `W₁`, `thm:shift_generalization` | [`FittingAndShift.lean`](Papers/arxiv_2605_00820/FittingAndShift.lean) | `emptySplitStrategy`, `iteratedLieTrotterStrategy`, `lieTrotter_global_error_bound`, `lieTrotter_subsolver_error_bound`, `thm_fitting`, `thm_fitting_of_continuous_epsOptimal`, `lem_lipschitzOn_loss`, `lem_lipschitz_loss`, `wassersteinEDist_one_ne_top_of_compact`, `thm_shift_generalization`, `thm_shift_generalization_compactSpace` |
| Counterexamples & amended statements (`thm:error_decomp_appendix`, `prop:lie`, `thm:optimal_policy`) | [`Errata.lean`](Papers/arxiv_2605_00820/Errata.lean) | `erratum_error_decomp_appendix_counterexample`, `erratum_error_decomp_repaired`, `erratum_prop_lie_counterexample`, `erratum_prop_lie_repaired`, `rotPhaseGen`, `rotPhaseFlow`, `erratum_optimal_policy_no_continuous_selector`, `erratum_optimal_policy_repaired` |
| Root umbrella module | [`../arxiv-2605.00820.lean`](Papers/arxiv_2605_00820/) | Re-exports all six sub-modules |
