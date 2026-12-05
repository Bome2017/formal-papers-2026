# Rethinking Individual Risk and Aggregation in Survival Analysis: A Latent Mechanism Framework

Lean 4 formalization of Xijia Liu, *"Rethinking Individual Risk and Aggregation in Survival
Analysis: A Latent Mechanism Framework"*, `arXiv:2603.24276v1` (2026), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or unproved
conjecture hypotheses.

## Formalization Notes

Source: Xijia Liu, *"Rethinking Individual Risk and Aggregation in Survival Analysis: A Latent
Mechanism Framework"*, `arXiv:2603.24276v1` (`M0_arXiv_v1_afterSS.tex`).

All three items below document compiled statement-to-proof hypothesis gaps in `arXiv:2603.24276v1`,
each paired with a compiling counterexample on genuine probability and survival-mechanism carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the
corresponding sharp amended theorem.

---

### 1. Theorem 2.3(iii) (`M0_arXiv_v1_afterSS.tex:399-407` and `934-948`): Differentiation Under Conditional Expectation

- **Compiled statement vs. proof**: Theorem 2.3(iii) (`M0_arXiv_v1_afterSS.tex:399-406`) states that
  whenever the group-level survival function $S(t \mid x)$ is differentiable, the observable hazard
  satisfies
  \[
    h_{\mathrm{obs}}(t \mid x)
    = -\frac{d}{dt}\log S(t \mid x)
    = \mathbb{E}\!\left[h_\Theta(t) \mid T \ge t,\, X = x\right].
  \]
  In Appendix A (`M0_arXiv_v1_afterSS.tex:934`), the proof explicitly introduces the additional
  regularity assumption *"Assume that differentiation and conditional expectation may be
  interchanged"*, which is omitted from the theorem statement.
- **Counterexample under Theorem 2.3(iii)'s stated hypotheses**:
  `Papers.arxiv_2603_24276.exists_differentiable_groupSurvival_observableHazard_ne`
  (`Papers/arxiv_2603_24276/Representation.lean`) constructs a probability space carrying a smooth
  nonnegative locally integrable `IndividualHazardMechanism` on `ℕ` (with geometric prior weights
  $2^{-(n+1)}$) realized via `canonicalEventTime` so that `MechanismDeterminesSurvival` and
  `MechanismSufficiency` hold, every individual hazard trajectory is continuous at $t = 1$ with
  $h_n(1) = 0$ for all $n \in \mathbb{N}$, and $S(t \mid x)$ is differentiable at $t = 1$, yet
  \[
    h_{\mathrm{obs}}(1 \mid x) = \frac{2}{31} \neq 0
    = \mathbb{E}\!\left[h_\Theta(1) \mid T \ge 1,\, X = x\right].
  \]
- **Amended statements**:
  1. `Papers.arxiv_2603_24276.riskSetHazardExpectation_eq_div` proves unconditionally for all
     $t \ge 0$ (without interchanging differentiation and integration) the Bayesian risk-set ratio
     identity
     \[
       \mathbb{E}\!\left[h_\Theta(t) \mid T \ge t,\, X = x\right]
       = \frac{\int h_\theta(t) S_\theta(t)\,\mathbb{P}_\Theta(d\theta \mid X = x)}{S(t \mid x)}.
     \]
  2. `Papers.arxiv_2603_24276.hasDerivAt_groupSurvival_and_observableHazard_eq` and
     `Papers.arxiv_2603_24276.observableHazard_eq_riskSetHazardExpectation` prove both
     differentiability of $S(\cdot \mid x)$ at $t > 0$ and the exact equality
     $h_{\mathrm{obs}}(t \mid x) = \mathbb{E}[h_\Theta(t) \mid T \ge t, X = x]$ under continuity of
     $h_\theta$ at $t$ and an integrable local dominator on $\mathbb{P}_\Theta(\cdot \mid X = x)$.

---

### 2. Theorem 3.2 (`M0_arXiv_v1_afterSS.tex:544-571` and `999-1004`): Atom Positivity at the Local-Richness Reference Mechanism

- **Compiled statement vs. proof**: Assumption 3.1 (
  `M0_arXiv_v1_afterSS.tex:514-528`) asserts the existence of a reference mechanism
  $\theta_0 \in \mathcal{M}$ and a non-trivial local perturbation family
  $S_{\theta(\varepsilon)}(t) = S_{\theta_0}(t)(1 + \varepsilon g(t))$ inside the mechanism space
  $\mathcal{M}$, without linking $\theta_0$ to the support or atoms of a specific candidate
  conditional distribution $\mu_0 = \mathbb{P}_\Theta(\cdot \mid X = x)$. In Appendix B
  (`M0_arXiv_v1_afterSS.tex:1000-1003`), the proof defines
  $\mu_\varepsilon := \mu_0 - \eta \delta_{\theta_0} + \eta \nu_\varepsilon$ with
  $0 < \eta \le \mu_0(\{\theta_0\})$, noting parenthetically that if $\mu_0(\{\theta_0\}) = 0$ one
  would first modify $\mu_0$ (which changes the baseline survival curve $S(t \mid x)$ unless
  $S_{\theta_0}$ already lies in its convex support).
- **Counterexample for an arbitrary fixed $\mu_0$ with $\mu_0(\{\theta_0\}) = 0$**:
  `Papers.arxiv_2603_24276.exists_localRichness_unique_preimage_of_zero_atom`
  (`Papers/arxiv_2603_24276/Identifiability.lean`) constructs a mechanism space
  $\mathcal{M} = \mathrm{Bool} \oplus (-1/2, 1/2)$ satisfying `ConditionalLocalRichness` around
  $\theta_0 = \mathrm{inr}(0)$ together with a non-degenerate probability measure
  $\mu_0 = \frac{1}{2}\delta_{\mathrm{inl}(\mathrm{false})} +
  \frac{1}{2}\delta_{\mathrm{inl}(\mathrm{true})}$ (exponential rates $4$ and $5$, whereas the
  $\mathrm{inr}$ branch has asymptotic decay rate $2$) such that $\mu_0(\{\theta_0\}) = 0$ and
  $\mu_0$ is the **unique** probability measure on $\mathcal{M}$ inducing the survival curve
  $t \mapsto \int_{\mathcal{M}} S_\theta(t)\,\mu_0(d\theta)$ on $[0, \infty)$.
- **Amended statements**:
  1. `Papers.arxiv_2603_24276.observationOperator_not_injective` proves unconditionally under
     `ConditionalLocalRichness M` alone that the observation operator is non-injective on
     non-degenerate probability distributions on $\mathcal{M}$, exhibiting an infinite injective
     sequence of probability laws with pairwise distinct survival-path distributions and identical
     population survival curves.
  2. `Papers.arxiv_2603_24276.structural_nonidentifiability_individual` (and
     `structural_nonidentifiability_condMechanismLaw`, `structural_nonidentifiability_hazard`)
     proves the infinite-preimage theorem at any given candidate distribution $\mu_0$ satisfying
     $0 < \mu_0(\{\theta_0\})$.

---

### 3. Proposition C.1 (`M0_arXiv_v1_afterSS.tex:1083-1101` and `1121-1169`): Dynamic Risk-Set Reweighting in Proportional Hazards Mixtures

- **Compiled statement vs. proof**: Proposition C.1 (`M0_arXiv_v1_afterSS.tex:1083-1101`) assumes
  that on a finite mechanism space $\mathcal{M} = \{\theta_1, \dots, \theta_K\}$, the observable
  hazard satisfies $h_{\mathrm{obs}}(t \mid x) = h_0(t)\exp(\beta^\top x)$ for all $t \ge 0$ and all
  $x$, and that the survivor-weighted posterior weights
  $w_k(t, x) = \mathbb{P}(\Theta = \theta_k \mid T \ge t, X = x)$ vary nontrivially with $x$, and
  concludes that there exist $h_\ast(t) \ge 0$ and $c_1, \dots, c_K > 0$ such that
  $h_k(t) = c_k h_\ast(t)$ for all $k = 1, \dots, K$. In the proof
  (`M0_arXiv_v1_afterSS.tex:1129-1166`), the matrix $W_{jk} = w_k(t, x^{(j)})$ is inverted at each
  $t$ and $a = W^{-1} c$ is treated as a fixed vector independent of $t$; however, under genuine
  mechanism heterogeneity $w_k(t, x) \propto \pi_k(x) S_k(t)$ depends on $t$ through survivor
  selection, so $W(t)^{-1} c$ is time-dependent. In addition, if an unused component $\theta_k$
  receives zero prior weight $\pi_k(x) = 0$ for all $x$, or vanishes identically ($h_k \equiv 0$),
  its trajectory is unconstrained or has $c_k = 0$.
- **Counterexamples under Proposition C.1's stated hypotheses**:
  `Papers/arxiv_2603_24276/CoxCounterexamples.lean` provides two compiling counterexamples on
  genuine finite mechanism spaces:
  1. `Papers.arxiv_2603_24276.exists_cox_nonproportional_individual_hazards`: a two-mechanism
     survival model ($K = 2$, $S_1(t) = \frac{3}{2}e^{-t} - \frac{1}{2}e^{-2t}$ with
     non-constant hazard $h_1(t) = \frac{3 - 2e^{-t}}{3 - e^{-t}}$, and $S_2(t) = e^{-2t}$ with
     constant hazard $h_2(t) = 2$) on covariate values $x^{(1)} = 0, x^{(2)} = 1$ ($\beta = \log 2$)
     where $h_{\mathrm{obs}}(t \mid x) = \exp(\beta x)$ holds for all $t \ge 0$ and the $2 \times 2$
     survivor-weighted posterior matrix $W(t)$ is invertible at every $t \ge 0$
     ($\det W(t) = 1 - \frac{1}{3}e^{-t} > 0$), yet $h_1(t) / h_2(t)$ is non-constant ($1/4$ at
     $t = 0$ versus $2/5$ at $t = \log 2$).
  2. `Papers.arxiv_2603_24276.exists_all_covariates_cox_nonproportional_mechanisms`: a
     three-mechanism model ($K = 3$, adding $h_3(t) = 1$) defined for **every** covariate vector
     $x \in \mathbb{R}^1$ via smooth mixing weights
     $\pi(x) = \bigl(\frac{1 + \cos x_1}{3}, \frac{1 + \cos x_1}{6}, \frac{1 - \cos x_1}{2}\bigr)$,
     for which $h_{\mathrm{obs}}(t \mid x) = 1 = h_0(t)\exp(0^\top x)$ holds for all $t \ge 0$ and
     all $x \in \mathbb{R}^1$ and $w_k(t, x)$ varies nontrivially with $x$, while $h_1, h_2, h_3$ do
     not share a common multiplicative time shape.
- **Amended statements**:
  `Papers/arxiv_2603_24276/CoxModel.lean` proves:
  1. The Appendix C matrix-inversion theorem
     (`Papers.arxiv_2603_24276.proportional_hazards_common_shape_of_timeInvariant_weights`,
     together with its nonnegative/positive scale refinements and effective $m$-component submixture
     reduction) when the mixture weight matrix $W$ across $x^{(1)}, \dots, x^{(K)}$ is
     time-invariant and invertible (which applies directly to the mechanism-level average hazard
     $\bar{h}(t \mid x) = \sum_k \pi_k(x) h_k(t)$ and to time-invariant risk-set weights); and
  2. At the observable survival level
     (`Papers.arxiv_2603_24276.individualSurvival_mem_span_of_invertible_prior_weights` and
     `Papers.arxiv_2603_24276.individualHazard_proportional_of_constant_cox_exponent`), if
     $\pi(x^{(1)}), \dots, \pi(x^{(K)})$ form an invertible prior weight matrix and every
     $S(t \mid x^{(j)}) = \exp(-H_0(t) e^{\beta^\top x^{(j)}})$ has identical Cox exponent
     ($\beta^\top x^{(j)}$ constant across the spanning group, or $K = 1$), then every $h_k$ is
     proportional to $h_0$, whereas for distinct exponents $\beta^\top x^{(j)}$ each individual
     survival curve $S_k(t)$ lies in the linear span of
     $\{\exp(-H_0(t) e^{\beta^\top x^{(j)}})\}_{j=1}^K$.

## Source & Attribution

- **Title**: *Rethinking Individual Risk and Aggregation in Survival Analysis: A Latent Mechanism Framework*
- **Author(s)**: Xijia Liu
- **Copyright**: Copyright © 2026 Xijia Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24276 (`arXiv:2603.24276v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All declarations live inside `namespace Papers.arxiv_2603_24276` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` probability and survival-analysis carriers (`MeasureTheory.Measure`,
`ProbabilityTheory.cond`, `ProbabilityTheory.condDistrib`, `ProbabilityTheory.CondIndepFun`,
`ProbabilityTheory.survivalFun`, `ProbabilityTheory.cumHazardFun`, `ProbabilityTheory.hazardRate`,
`ProbabilityTheory.cdf`, `ProbabilityTheory.expMeasure`, and `EuclideanSpace ℝ (Fin d)`).

Following Theorem 2.3(ii) ($\mathbb{P}(X = x) > 0$), fiberwise functionals (`groupSurvival`,
`observableHazard`, `IsCoxProportionalHazards`, and the Proposition D.1 conditional law theorems)
use atomic conditioning `P (X ⁻¹' {x}) ≠ 0`. In particular, `IsCoxProportionalHazards` quantifies
over positive-probability covariate fibers `P (X ⁻¹' {x}) ≠ 0`, so it is vacuous on atomless
covariate laws unless paired with explicit fiber positivity.

Three statement-to-proof hypothesis discrepancies in `arXiv:2603.24276v1` — local integrable
domination for interchanging differentiation and conditional expectation in Theorem 2.3(iii),
atom positivity $\mu_0(\{\theta_0\}) > 0$ for perturbing a specific candidate measure $\mu_0$ in
Theorem 3.2, and dynamic risk-set reweighting of survivor-weighted posterior mixtures $w_k(t, x)$
in Proposition C.1 — are documented in `## Formalization Notes` alongside compiling counterexamples
and sharp amended theorems.

## Module Map

| Module | Paper sections | Main mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_24276.lean` | Umbrella | Re-exports all formalized modules for `arXiv:2603.24276v1`. |
| `Papers/arxiv_2603_24276/Defs.lean` | §2.1 | `IndividualHazardMechanism`, hierarchical `(C, Φ)` and constant-rate families, deterministic cumulative hazard `individualCumHazard`, individual survival `individualSurvival`, continuity, measurability, and FTC derivative formulas. |
| `Papers/arxiv_2603_24276/ObservableInfo.lean` | §2.2.1, §2.3 | Regular conditional mechanism kernel `condMechanismKernel` (`condDistrib`), fiber conditional mechanism distribution `condMechanismLaw`, `MechanismDeterminesSurvival`, `MechanismSufficiency` (with equivalence to `CondIndepFun`), population/group survival and hazard functionals bridged to `survivalFun`/`cumHazardFun`/`hazardRate`, and universal Cox–Meyer realization `canonicalEventTime_realizes_mechanism`. |
| `Papers/arxiv_2603_24276/Representation.lean` | §2.2.2, §2.3, App. A | Theorem 2.3: population survival mixture `S(t) = 𝔼[S_Θ(t)]`, group survival `S(t \| x) = 𝔼[S_Θ(t) \| X = x]`, Bayesian risk-set posterior density, observable hazard `h_obs(t \| x) = 𝔼[h_Θ(t) \| T ≥ t, X = x]`, mechanism-level average comparisons, and local-domination counterexample. |
| `Papers/arxiv_2603_24276/Identifiability.lean` | §3, App. B | Assumption 3.1 (`ConditionalLocalRichness`), Theorem 3.2 (`observationOperator_not_injective`, `structural_nonidentifiability_individual`, `structural_nonidentifiability_hazard`), Dirac boundary identifiability, smooth intended-domain local-richness family, and zero-atom uniqueness counterexample. |
| `Papers/arxiv_2603_24276/CoxModel.lean` | §4.1, App. C | Marginal Cox proportional hazards (`IsCoxProportionalHazards`), bridges to `ProbabilityTheory.HasProportionalHazards` and `ProbabilityTheory.coxRelativeRisk`, and amended Proposition C.1 common-shape and survival-span characterizations. |
| `Papers/arxiv_2603_24276/CoxCounterexamples.lean` | §4.1, App. C | Dynamic risk-set reweighting counterexamples for Proposition C.1 and non-uniqueness of `(h₀, β)` and conditional mechanism laws. |
| `Papers/arxiv_2603_24276/FrailtyClustering.lean` | §4.2, §4.4 | Multiplicative frailty Laplace survival representations (conditional and under `IndepFun`), two-point frailty selection attenuation, and discrete survival-clustering mixtures. |
| `Papers/arxiv_2603_24276/AcceleratedFailureTime.lean` | §4.3, App. D | Proposition D.1 and Remark D.1: reference hazard scaling orbit, conditional product law `T \| X = x =_d a(x) U T₀`, log-linear decomposition `log T = log a(X) + log U + ε`, uniqueness of the induced error CDF `1 - S₀(e^z)`, and log-linear exponential-reference AFT instantiation. |
