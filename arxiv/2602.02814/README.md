# Sub-optimality Bounds for Certainty Equivalent Policies in Partially Observed Systems (`arXiv:2602.02814`)

Formalization in Lean 4 (`v4.36.0`) of Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, and Yi Ouyang, *"Sub-optimality bounds for certainty equivalent policies in partially observed systems"* (`arXiv:2602.02814v1`).

## Formalization Notes

The notes below record two minor statement discrepancies in `main_arxiv.tex` (`arXiv:2602.02814v1`), together with the amended theorem statements and compiling counterexamples in the formalization.

### 1. Stage Index in the Full-State Bellman Lipschitz Recursion (Section 2.1, Remark 1)

- **Source location**: `main_arxiv.tex`, Section 2.1, Remark 1 (`line 288`).
- **Source statement**: For a full-state MDP with stage-`t` cost Lipschitz constant $L^c_t$ and transition Lipschitz constant $L^P_t$, Remark 1 states that the Lipschitz constant $\mathrm{Lip}(V^{\mathcal{M}}_t)$ of the optimal value function $V^{\mathcal{M}}_t$ satisfies
  $$\mathrm{Lip}(V^{\mathcal{M}}_t) \le L^c_t + L^P_{t+1} \mathrm{Lip}(V^{\mathcal{M}}_{t+1}).$$
- **Note**: By Bellman's equation $V^{\mathcal{M}}_t(s) = \min_{a \in \mathcal{A}} [c_t(s, a) + \int_{\mathcal{S}} V^{\mathcal{M}}_{t+1}(s')\, P_{S,t}(ds' \mid s, a)]$, the one-step transition from stage $t$ to stage $t+1$ is governed by $P_{S,t}$ (with Lipschitz constant $L^P_t$), not $P_{S,t+1}$. Hence the backward inequality for the Lipschitz constant is
  $$\mathrm{Lip}(V^{\mathcal{M}}_t) \le L^c_t + L^P_t \mathrm{Lip}(V^{\mathcal{M}}_{t+1}).$$
- **Formalization**:
  - Amended statement: `Papers.arxiv_2602_02814.remark_1_bellman_lipschitz` in [`Papers/arxiv_2602_02814/MainTheorems.lean`](Papers/arxiv_2602_02814/MainTheorems.lean).
  - Compiling counterexample: `Papers.arxiv_2602_02814.remark_1_typo_counterexample` in [`Papers/arxiv_2602_02814/MainTheorems.lean`](Papers/arxiv_2602_02814/MainTheorems.lean) constructs a 2-stage deterministic MDP ($T = 2$, $\mathcal{S} = \mathbb{R}$, $\mathcal{A} = \{*\}$) with bounded cost $c_0(s, *) = 0$ ($L^c_0 = 0$), $c_1(s, *) = \max(0, \min(1, s))$ ($L^c_1 = 1$), $P_{S,0}(\cdot \mid s, *) = \delta_{2s}$ ($L^P_0 = 2$), and $P_{S,1}(\cdot \mid s, *) = \delta_0$ ($L^P_1 = 0$), for which $V^{\mathcal{M}}_0(s) = \max(0, \min(1, 2s))$ satisfies $\mathrm{Lip}(V^{\mathcal{M}}_0) = 2 > 0 = L^c_0 + L^P_1 \mathrm{Lip}(V^{\mathcal{M}}_1)$ (in particular $\mathrm{Lip}(V^{\mathcal{M}}_0) \ge 1 > 0$).

### 2. Omitted $+\eta_{t+1}$ Term in the Mean-Field $\delta_t$ Bound (Section 3.6)

- **Source location**: `main_arxiv.tex`, Section 3.6 (`line 722`, equation for $\delta_t$ and the display bound `eq:lemma1_bound` immediately following).
- **Source statement**: Combining Lemma 1 (`lem:mean_field`, $F^P_t(\eta) = L^{\bar{f}} \eta + 2 \bar{\gamma}$) with $\eta_t \le \bar{r} := \sum_{i=1}^n \alpha_i r^i$, Section 3.6 writes
  $$\delta_t \le L^{\bar{f}} \bar{r} + 2 \bar{\gamma}$$
  and substitutes $(L^{\bar{f}} \bar{r} + 2 \bar{\gamma}) \sum_{\tau=t}^{T-1} \mathrm{Lip}(V^{\tilde{\mathcal{M}}}_{\tau+1})$ into `eq:lemma1_bound`.
- **Note**: In Theorem 2, the transition-approximation error is defined by $\delta_t = F^P_t(\eta_t) + \eta_{t+1}$ rather than $F^P_t(\eta_t)$ alone. Substituting $\eta_t \le \bar{r}$ and $\eta_{t+1} \le \bar{r}$ yields
  $$\delta_t \le (L^{\bar{f}} + 1)\bar{r} + 2 \bar{\gamma},$$
  so the second term carries coefficient $((L^{\bar{f}} + 1)\bar{r} + 2 \bar{\gamma})$ in `eq:lemma1_bound` (and $((L^{\bar{f}} + 1)\bar{r} + 2 \bar{\gamma}) L_V$ when $\mathrm{Lip}(V^{\tilde{\mathcal{M}}}_{\tau+1}) \le L_V$ uniformly, as in `example_6_mean_field_bound`).
- **Formalization**:
  - Amended statement: `Papers.arxiv_2602_02814.example_6_mean_field_bound` in [`Papers/arxiv_2602_02814/ExamplesControl.lean`](Papers/arxiv_2602_02814/ExamplesControl.lean) (which uses a uniform bound $L_V$ on $\mathrm{Lip}(V^{\tilde{\mathcal{M}}}_{\tau+1})$ whereas `eq:lemma1_bound` keeps $\sum_{\tau=t}^{T-1} \mathrm{Lip}(V^{\tilde{\mathcal{M}}}_{\tau+1})$).
  - Compiling counterexample: `Papers.arxiv_2602_02814.example_6_delta_typo_counterexample` in [`Papers/arxiv_2602_02814/ExamplesControl.lean`](Papers/arxiv_2602_02814/ExamplesControl.lean) constructs a 1-particle ($n = 1$), 2-stage ($T = 2$) mean-field system with $Y = \mathrm{Unit}$ and an abstract estimator $E$ ($E_0 = 0$, $E_1 = 1$) satisfying the mean-field dynamics, cost, and $\eta_t \le \bar{r}$ assumptions with $L^{\bar{f}} = 0$, $\bar{\gamma} = 0$, $\bar{r} = 1$, $\eta_0 = 0 \le \bar{r}$, and $\eta_1 = 1 \le \bar{r}$, while $\delta_0 = F^P_0(\eta_0) + \eta_1 = 1 > 0 = L^{\bar{f}} \bar{r} + 2 \bar{\gamma}$.

## Source & Attribution

- **Title**: Sub-optimality bounds for certainty equivalent policies in partially observed systems
- **Authors**: Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang
- **Copyright**: Copyright © 2026 Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang (retained by the original authors under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2602.02814> (`arXiv:2602.02814v1`, submitted 2026-02-02, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the original work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2602_02814.lean`, `Papers/arxiv_2602_02814/*.lean`, and `README.md`) is an AI-generated mathematical formalization adapted from `arXiv:2602.02814v1`. No endorsement by or affiliation with the original authors is implied.

## Mathematical Overview & Scope

All mathematical definitions, assumptions, lemmas, theorems, corollaries, remarks, and worked examples in `main_arxiv.tex` (`arXiv:2602.02814v1`, Sections 2–4 and Appendix A) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Canonical Measure-Theoretic Foundation**: Finite-horizon POMDPs and MDPs are modeled over standard Borel spaces (`StandardBorelSpace`) using Mathlib Markov kernels (`ProbabilityTheory.Kernel`, `IsMarkovKernel`) and regular conditional probability disintegration (`Measure.condKernel`, `Kernel.disintegrate`). Optimal transport distances are formalized via the 1-Wasserstein metric `TauCeti.wassersteinEDist 1` and kernel-mixture convexity (`PaperLib.MeasureTheory.OptimalTransport.KernelMixtureConvexity`).
- **Policy-Independent Beliefs & Approximate Information States (Sections 4.1–4.2)**: We construct the policy-independent belief kernel `beliefState P t : Kernel (History Y A t) S`, prove that it disintegrates the joint law of `(H_t, S_t)` under any measurable history-dependent policy (`beliefState_disintegrates_trajMeasure`), and prove the backward-induction Approximate Information State (AIS) sub-optimality theorem (`theorem_3_ais`).
- **State Abstractions & Certainty Equivalent Sub-optimality Bounds (Sections 2.1–2.2, 4.3)**: We construct the abstract MDP `abstractMDP P φ` induced by a measurable state abstraction `φ : StateAbstraction S S'` with fiber-supported lifting kernels `(λ^P_t, λ^c_t)`, prove that `beliefState P t` forms an `(ε_t, δ_t)`-AIS for `abstractMDP P φ` (Lemmas 2–4: `lemma_1_ap1`, `lemma_2_dWas`, `lemma_3_ap2`), deduce the abstract certainty equivalent sub-optimality bound (`theorem_2_main_abstract`), and specialize via the identity abstraction `StateAbstraction.id` to obtain the full-state certainty equivalent bound (`theorem_1_main`), exact-state corollary (`corollary_1_eta_zero`), and full-state Bellman Lipschitz recursion (`remark_1_bellman_lipschitz`).
- **Control & Learning Applications (Sections 3.1–3.6, Appendix A)**: We formalize all six application examples:
  1. Bounded observation noise (`example_1_bounded_obs_noise`),
  2. Intermittently degraded observations (`example_2_intermittent_obs`),
  3. State quantization (`example_3_state_quantization`),
  4. Adaptive learning of unknown parameters (`example_4_adaptive_learning_estError`),
  5. Event-triggered networked control (`example_5_event_triggered_control`),
  6. Mean-field multi-agent control (Lemma 1: `lemma_4_mean_field`, `example_6_mean_field_bound`), along with a concrete continuous-state joint non-vacuity witness (`joint_nonvacuity_witness`).

## Module Map

- [`Papers/arxiv_2602_02814.lean`](Papers/arxiv_2602_02814/): Root export module re-exporting all five paper modules.
- [`Papers/arxiv_2602_02814/Model.lean`](Papers/arxiv_2602_02814/Model.lean): Histories (`History`), policies (`HistoryPolicy`, `MarkovPolicy`), finite-horizon MDPs (`MDPModel`, `mdpPolicyValue`, `SatisfiesMeasurableSelection`, `mdpOptimalValue`, `mdpOptimalValue_eq_bellman`), POMDPs (`POMDPModel`, `stateKernel`, `obsKernel`), policy-independent belief states (`beliefState`, `predBelief`, `beliefState_disintegrates_trajMeasure`), and POMDP value functions (`pomdpPolicyValue`, `pomdpOptimalValue`).
- [`Papers/arxiv_2602_02814/AIS.lean`](Papers/arxiv_2602_02814/AIS.lean): Extended-real Lipschitz seminorm bridge (`lipConst`), AIS generators (`AISGenerator`, `IsAISGenerator`), AIS value recursion (`aisOptimalValue`, `aisPolicy`, `aisBound`), and Theorem 3 (`theorem_3_ais`).
- [`Papers/arxiv_2602_02814/MainTheorems.lean`](Papers/arxiv_2602_02814/MainTheorems.lean): State abstractions (`StateAbstraction`, `abstractMDP`), smoothness and estimation error (`AbstractSmoothnessAssumption`, `abstractEstError`, `SmoothnessAssumption`, `estError`), AIS verification (Lemmas 2–4: `lemma_1_ap1`, `lemma_2_dWas`, `lemma_3_ap2`), Theorem 2 (`theorem_2_main_abstract`), Theorem 1 (`theorem_1_main`), Corollary 1 (`corollary_1_eta_zero`), and Remark 1 (`remark_1_bellman_lipschitz`, `remark_1_typo_counterexample`).
- [`Papers/arxiv_2602_02814/ExamplesBasic.lean`](Papers/arxiv_2602_02814/ExamplesBasic.lean): Linear modulus bound (`smoothnessAssumption_of_linear`, `mdpLipConst`, `aisBound_linear_le_mul_mdpLipConst`) and Sections 3.1–3.4 (`example_1_bounded_obs_noise`, `example_2_intermittent_obs`, `example_3_state_quantization`, `example_4_adaptive_learning_estError`).
- [`Papers/arxiv_2602_02814/ExamplesControl.lean`](Papers/arxiv_2602_02814/ExamplesControl.lean): Sections 3.5–3.6 (`example_5_event_triggered_control`, Lemma 1 `lemma_4_mean_field`, `example_6_mean_field_bound`, `example_6_delta_typo_counterexample`) and kernel witness tests (`joint_nonvacuity_witness`, `corollary_1_eta_zero_witness`, `lemma_4_mean_field_witness`).
