# Topological Out-of-Domain Generalization in Dynamical Systems Reconstruction (`arXiv:2606.22969v1`)

Lean 4 formalization of the mathematical definitions, structural theorems, corollaries, benchmark
system analyses, and architectural extensions in Georg Trede, Charlotte Ricarda Doll, Elias Weber,
and Daniel Durstewitz, *Topological Out-of-Domain Generalization in Dynamical Systems Reconstruction*
(`arXiv:2606.22969v1`).

## Formalization Notes

All notes below concern compiled text in `main.tex` (`arXiv:2606.22969v1`).

### 1. Exponent Range in Theorem 1 (Section 4.2, Appendix I.2)

- **Compiled statement**: Theorem 1 assumes $\|\bm{x}^*_{\text{true}}(p)\| = \Theta(p^m)$ and
  $\|\bm{J}_{\text{true}}(p)\| = \Theta(p^n)$ with $m, n \in \mathbb{R}$, $m \neq n$, and
  concludes that an affine DSR model with a bounded or polynomially bounded activation function
  cannot simultaneously satisfy both scaling laws.
- **Note**:
  1. When $m \le 0$ (in particular $m = 0$, $n = 1$), a constant fixed point is compatible with
     both the $\mathcal{O}(\ln |l|)$ bound (for bounded $\psi$) and the $\mathcal{O}(1)$ bound
     (for degree-$1$ ReLU-like $\psi$). For example, on the scalar system $\dot{x} = (1 + p)(1 - x)$,
     $x^*(p) = 1 = \Theta(p^0)$ and $|J_{\text{true}}(x^*(p), p)| = 1 + p = \Theta(p^1)$, and a
     1-unit $\tanh$ model with $W_c = W_v = -1$, $h_c = h_v = \tanh(1)$, $g(p) = p$ matches both
     scalings and exact equilibrium positions everywhere (`counterexample_thm1_nonpos_m` in
     `Papers/arxiv_2606_22969/ScalingEntanglement.lean`).
  2. When $n = 0$ and $m > 0$ (e.g., $m = 1$, $n = 0$) with a bounded smooth activation such as
     $\tanh$, the proof step in Appendix I.2 ("the affine structure of the weights rigidly
     forces $|l(p)| = \Theta(p^n)$") does not exclude a rapidly growing nonlinear feature map
     $l = g(p) = e^{2p} - 1$: because $\tanh'(p) = \operatorname{sech}^2(p)$ decays
     exponentially, $l(p)\tanh'(p) = \Theta(1) = \Theta(p^0)$ while $z^*(g(p)) = p = \Theta(p^1)$.
     On $\dot{x} = -2x + 2p$, a 1-unit $\tanh$ model with $g(p) = e^{2p} - 1$ matches both
     scalings and exact equilibrium positions for all $p \in \mathbb{R}$
     (`counterexample_thm1_exp_feature` in `Papers/arxiv_2606_22969/ScalingEntanglement.lean`).
- **Repair formalized**: Restricting to $m > 0$ and $n > 0$ with polynomial feature scaling
  $|l(p)| = \Theta(p^n)$ (or linear-regime ReLU activations where $\Theta(1)$ bounds all $m > 0$
  regardless of $g(p)$) yields exact asymptotic incompatibility (`node_equilibrium_isBigO_log`,
  `rnn_fixedPoint_isBigO_log`, `node_equilibrium_degree_one_asymp`,
  `rnn_fixedPoint_degree_one_asymp`, `feature_isTheta_of_jacobian_isTheta`, and
  `theorem_1_asymptotic_entanglement` in `Papers/arxiv_2606_22969/ScalingEntanglement.lean`).

### 2. Isolated Boundary Crossing in Corollary 1.1 (Section 4.2, Appendix I.3)

- **Compiled statement**: Corollary 1.1 states that for any finite extrapolation $\Delta p > 0$,
  there is a non-zero spatial truncation error between $\bm{z}^*_{\text{model}}(p)$ and
  $\bm{x}^*_{\text{true}}(p)$.
- **Note**: Because the Taylor expansion of $\bm{z}^*_{\text{model}}(p) - \bm{x}^*_{\text{true}}(p)$
  at $p_{\max}$ has a first non-vanishing derivative of order $\kappa \ge 2$, the error is strictly
  non-zero on a punctured right neighborhood $(p_{\max}, p_{\max} + \delta)$ and inside every
  interval $(p_{\max}, p_{\max} + \Delta p)$, but two real-analytic curves of different growth
  classes can still intersect at an isolated point $p_{\max} + \Delta p_0 > p_{\max}$. Specifically,
  with $x^*_{\text{true}}(p) = 1 + \frac{1}{2}(p-1) - \frac{2}{3}(p-1)^2 + \frac{1}{2}(p-1)^3$
  and $z^*_{\text{model}}(p) = \frac{2p}{1+p}$ (realized by a 1-unit ReLU model), both curves and
  their first derivatives agree at $p_{\max} = 1$, yet $z^*_{\text{model}}(2) = x^*_{\text{true}}(2) = 4/3$
  at $\Delta p_0 = 1$ (`counterexample_cor1_1_isolated_crossing` in
  `Papers/arxiv_2606_22969/ScalingEntanglement.lean`).
- **Repair formalized**: `cor_1_1_boundary_divergence` proves $\Theta(\Delta p^\kappa)$ scaling as
  $\Delta p \to 0^+$, strict positivity on $(0, \delta)$ for some $\delta > 0$, and non-vanishing at
  some point in $(p_{\max}, p_{\max} + \Delta p)$ for every $\Delta p > 0$.

### 3. Spectral-Norm Inequality $\|\bm{E}(p)\|_2 \ge \|\bm{E}^{\perp}(p)\|_2$ in Corollary 1.2 (Appendix I.4)

- **Compiled proof step**: Appendix I.4 writes $\|\bm{E}(p)\|_2 \ge \|\bm{E}^{\perp}(p)\|_2$ for the
  Euclidean operator (spectral) norm $\|\cdot\|_2$, where $\bm{E}(p) = \bm{E}^{\parallel}(p) + \bm{E}^{\perp}(p)$
  is an orthogonal decomposition with respect to the Frobenius inner product.
- **Note**: Orthogonal projection is non-expansive in the Frobenius norm $\|\cdot\|_F$, so
  $\|\bm{E}(p)\|_F \ge \|\bm{E}^{\perp}(p)\|_F$, **not** in the spectral norm $\|\cdot\|_2$. For
  $N = 2$ and $\mathcal{S} = \operatorname{span}\{E_{1,1}\}$, taking $\bm{E}^{\parallel} = -E_{1,1} \in \mathcal{S}$
  and $\bm{E}^{\perp} = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \in \mathcal{S}^{\perp}$ gives
  $\bm{E} = \bm{E}^{\parallel} + \bm{E}^{\perp} = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ with
  $\|\bm{E}\|_2 = \sqrt{2} < \sqrt{13/5} \le \|\bm{E}^{\perp}\|_2$ (`counterexample_cor1_2_opNorm_projection`
  and `counterexample_cor1_2_l2_opNorm_lt` in `Papers/arxiv_2606_22969/SparseJacobian.lean`).
- **Repair formalized**: Using the Frobenius-to-spectral norm equivalence
  $\|\bm{E}^{\perp}(p)\|_2 \le \|\bm{E}^{\perp}(p)\|_F \le \|\bm{E}(p)\|_F \le \sqrt{N}\,\|\bm{E}(p)\|_2$,
  `cor_1_2_orthogonal_projection_and_bounds` establishes the sharp bound
  $\|\bm{E}(p)\|_2 \ge N^{-1/2}\|\bm{E}^{\perp}(p)\|_2$, preserving the $\Theta(|p|^{\max(m,n)})$
  divergence in `cor_1_2_multi_feature_divergence`.

### 4. State-Dependent Second-Order Term in Eq. (13) / Eqs. (48)–(49) (Section 4.3, Appendix I.5)

- **Compiled expansion**: Equation (13) (Section 4.3) and Equations (48)–(49) (Appendix I.5) expand
  the discrete-time flow Jacobian to second order in $\Delta t$ as
  $\bm{I} + (\bm{J}_0 + p\bm{J}_1)\Delta t + \frac{1}{2}\bigl((\bm{J}_0 + p\bm{J}_1)^2 + \dot{\bm{J}}_0 + p\dot{\bm{J}}_1\bigr)\Delta t^2 + \mathcal{O}(\Delta t^3)$,
  treating $\dot{\bm{J}}(0) = \dot{\bm{J}}_0 + p\dot{\bm{J}}_1$ as affine in $p$.
- **Note**: Along a trajectory solving $\dot{\bm{x}} = \bm{f}_0(\bm{x}) + p\bm{f}_1(\bm{x})$,
  the total time derivative of $\bm{J}(\bm{x}(s), p) = \bm{J}_0(\bm{x}(s)) + p\bm{J}_1(\bm{x}(s))$
  at $s = 0$ is
  $$\dot{\bm{J}}(0) = D\bm{J}_0(\bm{x})[\bm{f}_0(\bm{x})] + p\bigl(D\bm{J}_0(\bm{x})[\bm{f}_1(\bm{x})] + D\bm{J}_1(\bm{x})[\bm{f}_0(\bm{x})]\bigr) + p^2 D\bm{J}_1(\bm{x})[\bm{f}_1(\bm{x})],$$
  which acquires a quadratic $p^2 D\bm{J}_1(\bm{x})[\bm{f}_1(\bm{x})]$ term whenever $\bm{J}_1$ is
  non-constant in state ($\bm{f}_1$ nonlinear). On the 1D system $\dot{x} = p x^2$ at $x_0 = 1$,
  $J_{\text{disc}}(1, p) = (1 - p\Delta t)^{-2} = 1 + 2p\Delta t + 3p^2\Delta t^2 + \mathcal{O}(\Delta t^3)$,
  whereas omitting $p^2 D\bm{J}_1[\bm{f}_1]$ gives $2p^2\Delta t^2$
  (`counterexample_eq_disc_jac_nonlinear_f1` in `Papers/arxiv_2606_22969/DiscreteTimeMismatch.lean`).
- **Repair formalized**: `discreteFlowJacobian_secondOrder_param_expansion` retains the complete
  $p^2$ coefficient $\bm{J}_1(\bm{x})^2 + D\bm{J}_1(\bm{x})[\bm{f}_1(\bm{x})]$, which reduces to
  $\bm{J}_1(\bm{x})^2$ whenever $D\bm{J}_1(\bm{x})[\bm{f}_1(\bm{x})] = \bm{0}$ (such as Lorenz-63,
  Selkov, and linear-in-state couplings; `discreteFlowJacobian_secondOrder_of_dJ1_f1_zero`).

### 5. Collinear Matrix / Scalar Case in Theorem 2 (Section 4.3, Appendix I.5)

- **Compiled statement**: Theorem 2 asserts that for every injective feature map $l = g(p)$, an
  affine discrete-time Jacobian model $\hat{\bm{J}}_0 + g(p)\hat{\bm{J}}_1$ incurs an irreducible
  $\mathcal{O}(p^2\Delta t^2)$ truncation error.
- **Note**: If the $p^2$ coefficient matrix $\bm{B} = \Delta t^2(\bm{J}_1^2 + D\bm{J}_1[\bm{f}_1])$
  lies in $\operatorname{span}_{\mathbb{R}}\{\bm{M}_1\}$ (for instance in 1D, where all $1 \times 1$
  matrices are scalar multiples of each other), a nonlinear feature map $g(p)$ with $g''(0)/g'(0)$
  matching the proportionality scalar cancels the $p^2$ residual. For 1D $\dot{x} = p x$ with
  $\Delta t > 0$, $J_{\text{disc}}(p) = e^{p\Delta t}$, and $g(p) = e^{p\Delta t} - 1$ satisfies
  $\hat{J}_0 + g(p)\hat{J}_1 = J_{\text{disc}}(p)$ identically for all $p \in \mathbb{R}$
  (`counterexample_thm2_collinear_1d` in `Papers/arxiv_2606_22969/DiscreteTimeMismatch.lean`).
- **Repair formalized**: `theorem_2_irreducible_mismatch_of_not_collinear` assumes
  $\bm{B} \notin \operatorname{span}_{\mathbb{R}}\{\bm{M}_1\}$ (which requires $\dim \ge 2$ and
  linear independence of the linear and quadratic matrix directions) and proves: (i) no affine
  model can match $\bm{J}_{\text{disc}}$ at three distinct parameter values for *any*
  $g : \mathbb{R} \to \mathbb{R}$, (ii) for any $C^2$ feature map matching up to order
  $\mathcal{O}(p)$, $\|\bm{E}(p)\|_2 = \Theta(p^2)$ as $p \to 0$, and (iii) for any affine feature
  map $g(p) = \alpha p + \beta$, $\|\bm{E}(p)\|_2 = \Theta(p^2)$ as $p \to \infty$.

### 6. Bias Subscript in Appendix D.1 (Discrete-Time Model)

- **Compiled text**: Appendix D.1 states *"Thus, the positional feature only affects the first bias
  term $\bm{h}_1$, while all other parameters depend on the dynamical feature"*, whereas Eq. (31)
  immediately below writes $\bm{h}_2(l_{\text{pos}}) = \bm{h}_{2,c} + l_{\text{pos}}\,\bm{h}_{2,v}$.
- **Note**: In $\bm{z}_{t+1} = \bm{A}\bm{z}_t + \bm{W}_1\varphi(\bm{W}_2\bm{z}_t + \bm{h}_2) + \bm{h}_1$,
  $\bm{h}_1$ is an additive output translation with $\partial \bm{J}/\partial \bm{h}_1 = \bm{0}$
  (`hasDerivAt_splitShPlrnnJacobian_h1_zero`), whereas $\bm{h}_2$ shifts the activation threshold
  $\bm{W}_2\bm{z}_t + \bm{h}_2 = \bm{0}$ and alters the Jacobian $\bm{J}(\bm{z}_t)$ whenever
  $\bm{W}_1, \bm{W}_2 \neq \bm{0}$ (`shPlrnnJacobian_h2_sensitivity` in
  `Papers/arxiv_2606_22969/DeepArchitectures.lean`). Thus the prose in Appendix D.1 is
  mathematically accurate and Eq. (31)'s $\bm{h}_2(l_{\text{pos}})$ is a subscript typo for
  $\bm{h}_1(l_{\text{pos}})$.

## Source & Attribution

- **Title**: *Topological Out-of-Domain Generalization in Dynamical Systems Reconstruction*
- **Author(s)**: Georg Trede, Charlotte Ricarda Doll, Elias Weber, Daniel Durstewitz
- **Copyright**: Copyright © 2026 Georg Trede, Charlotte Ricarda Doll, Elias Weber, Daniel Durstewitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22969 (`arXiv:2606.22969v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, corollaries, and counterexamples are proved in Lean 4 **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Formalized scope**: Every mathematical definition, proposition, theorem, corollary, proof
  derivation, and analytical benchmark model in Sections 3–4 and Appendices A–F and I
  is formalized, including sharp hypothesis refinements and explicit counterexamples for edge cases
  documented in `## Formalization Notes`.
- **Empirical / numerical sections**: Training protocols and hardware timings (Appendix D.3),
  numerical trajectory integration (Appendices E.1–E.2), nonlinear least-squares / cross-validation
  scripts (Appendix F), empirical quantile Wasserstein-1 evaluation plots, and experimental figures
  in the evaluation and additional-results appendices are empirical evaluations without formal
  theorem statements and are excluded except for their underlying analytical equations and
  parametric feature families.

## Module Structure

| Module | Source Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_22969.lean` | Umbrella | Re-exports all six submodules below |
| `Papers/arxiv_2606_22969/Defs.lean` | Sec. 3, Appx. A, Appx. C | Topological equivalence & conjugacy (`IsTopologicallyEquivalent`, `IsTopologicallyConjugate`), stationary-set homeomorphism invariance, affine & multi-parameter vector fields (`affineParamField`, `multiParamField`), single-layer RNN/Neural ODE maps and Jacobians (`dsrLayer`, `dsrJacobian`, `affineDsrJacobian`), and implicit fixed-point derivatives (`hasDerivAt_rnn_fixedPoint`, `hasDerivAt_node_equilibrium`) |
| `Papers/arxiv_2606_22969/Benchmarks.lean` | Sec. 4.2, Appx. E, Appx. F | Lorenz-63 (`lorenz63Field`, `J₁² = 0`), Selkov oscillator (`selkovField`, `m = 1 ≠ 2 = n`), supercritical pitchfork (`pitchforkField`, `m = 1/2 ≠ 1 = n`), and parametric extrapolation families (`powerLawFeature`, `signedPowerLawFeature`, `parabolaFeature`) |
| `Papers/arxiv_2606_22969/SparseJacobian.lean` | Sec. 4.1, Cor. 1.2, Appx. I.1, I.4 | Frobenius sparse subspaces (`sparseSupportSubspace`), orthogonal projection error, Bauer–Fike spectral drift (`prop_1_bauer_fike_bound`, `prop_1_exists_spurious_spectral_divergence`), low-rank & $\ell_1$ penalty (`lowRankCoupling`, `l1Penalty`), and multi-feature spectral divergence (`cor_1_2_multi_feature_divergence`) |
| `Papers/arxiv_2606_22969/ScalingEntanglement.lean` | Sec. 4.2, Thm. 1, Cor. 1.1, Appx. I.2, I.3 | Minimal singular value coercivity, logarithmic & constant fixed-point bounds (`node_equilibrium_isBigO_log`, `rnn_fixedPoint_isBigO_log`), asymptotic entanglement (`theorem_1_asymptotic_entanglement`), boundary Taylor divergence (`cor_1_1_boundary_divergence`), and orthogonal feature splitting (`splitDsrLayer`, `splitDsrLayer_decouples_arbitrary_exponents`) |
| `Papers/arxiv_2606_22969/DiscreteTimeMismatch.lean` | Sec. 4.3, Thm. 2, Cor. 2.1, Appx. I.5 | Peano–Baker / Dyson series second-order parameter expansion (`discreteFlowJacobian_secondOrder_param_expansion`), geometric mismatch of discrete-time affine models (`theorem_2_irreducible_mismatch_of_not_collinear`), and reliable extrapolation range (`secondOrderResidual`, `reliableExtrapolationSet`, `isCompact_reliableExtrapolationSet`) |
| `Papers/arxiv_2606_22969/DeepArchitectures.lean` | Appx. B, Appx. C, Appx. D | Single-hidden-layer DSR maps & Jacobians (`hiddenDsrLayer`, `hiddenDsrJacobian`), linear-subregion `Θ(l²)` Jacobian scaling (`norm_affineLinearSubregionJacobian_isTheta_sq`), `O(1)` smooth hidden-layer equilibrium saturation (`hiddenNode_equilibrium_isBigO_one`), hidden-layer feature derivative (`hiddenDsrFeatureDeriv`), and `shPLRNN` feature splitting (`shPlrnnLayer`, `splitShPlrnnLayer`) |

## Paper-to-Lean Correspondence

| Compiled Source Item | Primary Lean Declaration(s) |
|:--- |:--- |
| Definition 1 (Sec. 3.1) | `IsTopologicallyEquivalent`, `IsTopologicallyConjugate`, `IsTopologicallyEquivalent.exists_homeomorph_image_stationarySet` |
| Target families & hierarchical DSR (Eqs. (2)–(9), Sec. 3.2–3.3) | `affineParamField`, `affineParamJacobian`, `affineFeatureMap`, `dsrLayer`, `affineDsrJacobian`, `hasDerivAt_rnn_fixedPoint`, `hasDerivAt_node_equilibrium` |
| Proposition 1 (Sec. 4.1; Appx. I.1) | `prop_1_orthogonal_error_eq`, `prop_1_error_norm_theta`, `prop_1_bauer_fike_bound`, `prop_1_exists_spurious_spectral_divergence` |
| Low-rank & $\ell_1$ regularization (Eq. (10), Sec. 4.1) | `lowRankCoupling`, `l1Penalty`, `rank_lowRankCoupling_le`, `l1Penalty_orthogonal_le`, `centered_param_independent_of_feature_perturbation` |
| Theorem 1 (Sec. 4.2; Appx. I.2) | `node_equilibrium_isBigO_log`, `rnn_fixedPoint_isBigO_log`, `node_equilibrium_degree_one_asymp`, `rnn_fixedPoint_degree_one_asymp`, `feature_isTheta_of_jacobian_isTheta`, `theorem_1_asymptotic_entanglement` |
| Corollary 1.1 (Sec. 4.2; Appx. I.3) | `cor_1_1_boundary_divergence` |
| Corollary 1.2 (Sec. 4.2; Appx. I.4) | `cor_1_2_orthogonal_projection_and_bounds`, `cor_1_2_multi_feature_divergence`, `cor_1_2_bauer_fike_bound` |
| Feature splitting (Eqs. (11)–(12), Sec. 4.2) | `splitDsrLayer`, `hasDerivAt_splitDsrJacobian_lPos_zero`, `splitDsrLayer_decouples_arbitrary_exponents` |
| Theorem 2 (Eq. (13), Sec. 4.3; Eqs. (48)–(49), Appx. I.5) | `discreteFlowJacobian_secondOrder_param_expansion`, `theorem_2_irreducible_mismatch_of_not_collinear`, `theorem_2_two_by_two_instantiation` |
| Corollary 2.1 (Eq. (14), Sec. 4.3) | `secondOrderResidual`, `reliableExtrapolationSet`, `secondOrderResidual_eq_half_cont_sq`, `isCompact_reliableExtrapolationSet`, `reliableExtrapolationSet_eq_Icc_of_sub_one_eq_smul` |
| Appendices A–F (Multi-parameter systems, deeper architectures, benchmarks, feature extrapolation) | `multiParamField_eq_affineParamField`, `norm_affineLinearSubregionJacobian_isTheta_sq`, `hiddenNode_equilibrium_isBigO_one`, `hiddenDsrFeatureDeriv`, `splitShPlrnnLayer`, `lorenz63_equilibrium_and_sparse_J1`, `selkov_equilibrium_and_decoupled_scaling`, `pitchfork_equilibrium_and_decoupled_scaling`, `powerLawFeature_margin_and_scaling` |
