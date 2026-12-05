module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2610_21692.ProblemSetting

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sharp Upper Complexity Bound via Smoothed Mini-Batch Normalized SGD

Formalization of Section 5 (`\label{sec:upper-bound}`) and Appendix C (`\label{lem:sym-smooth}`,
`\label{lem:normalize}`, `\label{lem:heavy-tailed}`) of Yanpeng Liang and Luo Luo, *On the
Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization*
(`arXiv:2610.21692v1`), under standard Lean axioms:

1. **Technical lemmas for $(L_0, L_1)$-smooth normalized descent**: local quadratic upper bound
   (`l0l1_quadratic_descent`, `l0l1_quadratic_descent_of_pos`), smoothed normalization inner-product
   alignment (`inner_smoothedNormalize_lower_bound`), heavy-tailed $p$-BCM mini-batch deviation
   bound (`expected_norm_miniBatchGrad_sub_le`), one-step descent (`nsgd_one_step_descent`), and
   telescoping average expected gradient bound (`nsgd_avg_expected_norm_gradient_le`).
2. **Algorithm 1 and calibrated $\varepsilon$-stationarity**: uniform iterate-selection measure
   `unifFinMeasure`, joint output law `nsgdOutputMeasure` and output map `nsgdOutput`, calibrated
   convergence theorems `nsgd_stationary_point` and `nsgd_stationary_point_funcClass`, and explicit
   oracle-call complexity bounds `nsgd_oracle_complexity_le` and
   `nsgd_oracle_complexity_le_dominant`.
3. **Embedding into the randomized SFO protocol and minimax upper bound**: sequential single-query
   algorithm `nsgdRandAlg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))` executing $K$ mini-batches
   of size $b$ followed by a uniformly sampled iterate at query $b K + 1$, product-measure
   trajectory equivalence `integral_norm_gradient_nsgdRandAlg_eq`, minimax upper bounds
   `distComplexityDim_le_nsgd` and `distComplexity_le_nsgd`, and the degenerate $(0, 0)$-smooth
   boundary `gradient_eq_zero_of_mem_funcClass_zero_zero` and `distComplexity_zero_zero_le_one`.

## Main declarations

- **Technical lemmas**: `l0l1_quadratic_descent`, `l0l1_quadratic_descent_of_pos`,
  `inner_smoothedNormalize_lower_bound`, `expected_norm_miniBatchGrad_sub_le`,
  `nsgd_one_step_descent`, `nsgd_avg_expected_norm_gradient_le`.
- **Algorithm 1 & Theorem 5.1**: `unifFinMeasure`, `isProbabilityMeasure_unifFinMeasure`,
  `integral_unifFinMeasure`, `nsgdOutputMeasure`, `nsgdOutput`,
  `integral_norm_gradient_nsgdOutput_eq`, `nsgd_stationary_point`,
  `nsgd_stationary_point_funcClass`, `nsgd_oracle_complexity_le`,
  `nsgd_oracle_complexity_le_dominant`.
- **Protocol embedding & minimax complexity upper bound**: `nsgdRandAlg`,
  `integral_norm_gradient_nsgdRandAlg_eq`, `achievesStationarity_nsgdRandAlg`,
  `distComplexityDim_le_nsgd`, `distComplexity_le_nsgd`,
  `gradient_eq_zero_of_mem_funcClass_zero_zero`, `distComplexityDim_zero_zero_le_one`,
  `distComplexity_zero_zero_le_one`, `distComplexity_le_nsgd_of_nonneg`.

## Source correspondence

- `\label{lem:sym-smooth}`, `\eqref{eq:smooth-descent}`: `l0l1_quadratic_descent`,
  `l0l1_quadratic_descent_of_pos`.
- `\label{lem:normalize}`: `inner_smoothedNormalize_lower_bound`.
- `\label{lem:heavy-tailed}`, `\eqref{eq:exp-dk}`: `expected_norm_miniBatchGrad_sub_le`.
- `\eqref{eq:descent-f-x}`: `nsgd_one_step_descent`.
- `\eqref{eq:exp-grad}`: `nsgd_avg_expected_norm_gradient_le`.
- `\label{alg:sn-mb-sgd}`, `\label{thm:nsgd}`, `\eqref{eq:nsgd-parameter}`: `unifFinMeasure`,
  `nsgdOutputMeasure`, `nsgdOutput`, `nsgd_stationary_point`, `nsgd_stationary_point_funcClass`,
  `nsgd_oracle_complexity_le`, `nsgd_oracle_complexity_le_dominant`.
- `\eqref{eq:algorithm-protocol}`, `\eqref{eq:distributional-complexity}` upper bound:
  `nsgdRandAlg`, `integral_norm_gradient_nsgdRandAlg_eq`, `achievesStationarity_nsgdRandAlg`,
  `distComplexityDim_le_nsgd`, `distComplexity_le_nsgd`.
-/

public section

namespace Papers.arxiv_2610_21692

open Finset MeasureTheory Optimization Set
open scoped ENNReal Gradient RealInnerProductSpace

attribute [local instance] DistributionalSFO.measurableIdx DistributionalSFO.isProbIdx
  DistributionalSFO.measurableSample DistributionalSFO.isProbSample

/-! ### 1. Technical lemmas for $(L_0, L_1)$-smooth normalized stochastic descent -/

/-- **Local quadratic descent upper bound for $(L_0, L_1)$-smooth functions on $\mathbb{R}^d$**
(multiplicative radius condition $L_1 \|y - x\| \le 1$, covering both $L_1 > 0$ and $L_1 = 0$). -/
theorem l0l1_quadratic_descent {d : ℕ} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) {x y : EuclideanSpace ℝ (Fin d)} (hxy : L₁ * ‖y - x‖ ≤ 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (L₀ + L₁ * ‖gradient f x‖) / 2 * ‖y - x‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq hxy

/-- **Local quadratic descent upper bound for $(L_0, L_1)$-smooth functions on $\mathbb{R}^d$**
under $L_1 > 0$ and $\|y - x\| \le 1 / L_1$. -/
theorem l0l1_quadratic_descent_of_pos {d : ℕ} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₁ : 0 < L₁) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : ‖y - x‖ ≤ 1 / L₁) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (L₀ + L₁ * ‖gradient f x‖) / 2 * ‖y - x‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq ((le_div_iff₀' hL₁).1 hxy)

/-- **Alignment lower bound for the $\gamma$-smoothed normalization map**
$\varphi_\gamma(g) = (\|g\| + \gamma)^{-1} g$ on $\mathbb{R}^d$: for all $\gamma \ge 0$ and
$g, h \in \mathbb{R}^d$, $\langle h, \varphi_\gamma(g) \rangle \ge \|h\| - 2 \|g - h\| - \gamma$. -/
theorem inner_smoothedNormalize_lower_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (g h : EuclideanSpace ℝ (Fin d)) :
    ‖h‖ - 2 * ‖g - h‖ - γ ≤ ⟪h, smoothedNormalize γ g⟫ :=
  inner_smoothedNormalize_ge hγ g h

/-- **Expected mini-batch estimation error under heavy-tailed $(p, \sigma)$-BCM noise**: along the
NSGD rollout on $\mathbb{R}^d$, for mini-batch size $1 \le b$ and every step $t \in \{0, \dots,
T - 1\}$, $\mathbb{E}[\|g_t - \nabla f(x_t)\|] \le 2 \sqrt{2}\, \sigma / b^{1 - 1 / p}$. -/
theorem expected_norm_miniBatchGrad_sub_le {d : ℕ} {p σ η γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {b T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle : IsPBCMOracle p σ D f g) (hb : 1 ≤ b)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    ∫ ω : Fin T → Fin b → Z,
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω t.castSucc) (ω t) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω t.castSucc)‖
        ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      2 * Real.sqrt 2 * σ / (b : ℝ) ^ (1 - 1 / p) :=
  integral_norm_miniBatchGrad_iter_sub_le_two_sqrt_two horacle hb x₀ t

/-- **One-step deterministic descent inequality for Smoothed Mini-Batch Normalized SGD** on
$\mathbb{R}^d$ when $0 \le \eta$, $L_1 \eta \le 1$, and $0 \le \gamma$. -/
theorem nsgd_one_step_descent {d b : ℕ} {L₀ L₁ η γ : ℝ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (hη : 0 ≤ η) (hL₁η : L₁ * η ≤ 1) (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin d)) (batch : Fin b → Z) :
    f (smoothedMiniBatchNSGDStep g η γ x batch) ≤
      f x - η * (1 - η * L₁ / 2) * ‖gradient f x‖ +
        2 * η * ‖miniBatchGrad g x batch - gradient f x‖ + η * γ + η ^ 2 * L₀ / 2 := by
  rw [smoothedMiniBatchNSGDStep_def]
  exact hf.apply_sub_smul_smoothedNormalize_le hη hL₁η hγ x (miniBatchGrad g x batch)

/-- **Average expected gradient norm bound for Smoothed Mini-Batch Normalized SGD** over $T \ge 1$
iterations on $\mathbb{R}^d$. -/
theorem nsgd_avg_expected_norm_gradient_le {d b T : ℕ} {L₀ L₁ Δ p σ η γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hbdd : BddBelow (Set.range f)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hgap : f x₀ - sInf (Set.range f) ≤ Δ)
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle : IsPBCMOracle p σ D f g)
    (hb : 1 ≤ b) (hT : 1 ≤ T) (hη : 0 < η) (hL₁η : L₁ * η ≤ 1) (hγ : 0 ≤ γ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω : Fin T → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω t.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      (Δ / (η * (T : ℝ)) + γ + 4 * Real.sqrt 2 * σ / (b : ℝ) ^ ((p - 1) / p) + η * L₀ / 2) /
        (1 - η * L₁ / 2) :=
  avg_integral_norm_gradient_smoothedMiniBatchNSGD_le hf hbdd hgap horacle hb hT hη hL₁η hγ

/-! ### 2. Uniform output selection and calibrated convergence of Algorithm 1 -/

/-- Uniform probability measure $K^{-1} \sum_{i \in \mathrm{Fin}\;K} \delta_i$ on `Fin K`. -/
noncomputable def unifFinMeasure (K : ℕ) : Measure (Fin K) :=
  (K : ℝ≥0∞)⁻¹ • ∑ i : Fin K, Measure.dirac i

/-- Definitional unfolding of `unifFinMeasure`. -/
theorem unifFinMeasure_def (K : ℕ) :
    unifFinMeasure K = (K : ℝ≥0∞)⁻¹ • ∑ i : Fin K, Measure.dirac i := by
  rfl

private lemma finset_sum_dirac_univ (K : ℕ) :
    (∑ i : Fin K, Measure.dirac i) Set.univ = (K : ℝ≥0∞) := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp

/-- `unifFinMeasure K` is a finite measure for every `K : ℕ`. -/
scoped instance isFiniteMeasure_unifFinMeasure (K : ℕ) : IsFiniteMeasure (unifFinMeasure K) := by
  constructor
  rw [unifFinMeasure_def, FunLike.coe_smul, Pi.smul_apply, finset_sum_dirac_univ, smul_eq_mul]
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hK) (ENNReal.natCast_ne_top K)]
    exact ENNReal.one_lt_top

/-- For `1 ≤ K`, `unifFinMeasure K` is a probability measure on `Fin K`. -/
theorem isProbabilityMeasure_unifFinMeasure {K : ℕ} (hK : 1 ≤ K) :
    IsProbabilityMeasure (unifFinMeasure K) where
  measure_univ := by
    rw [unifFinMeasure_def, FunLike.coe_smul, Pi.smul_apply, finset_sum_dirac_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top K)

/-- Expectation of any real-valued function on `Fin K` under `unifFinMeasure K` equals the uniform
arithmetic mean `(K : ℝ)⁻¹ * ∑ i : Fin K, φ i`. -/
theorem integral_unifFinMeasure {K : ℕ} (φ : Fin K → ℝ) :
    ∫ i : Fin K, φ i ∂(unifFinMeasure K) = (K : ℝ)⁻¹ * ∑ i : Fin K, φ i := by
  rw [unifFinMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Joint probability law
$\mathrm{Unif}(\{0, \dots, T - 1\}) \otimes (\mathcal{D}^{\otimes b})^{\otimes T}$ governing the
output $\hat{x}$ of Smoothed Mini-Batch Normalized SGD. -/
noncomputable def nsgdOutputMeasure {Z : Type*} [MeasurableSpace Z] (D : Measure Z) (b T : ℕ) :
    Measure (Fin T × (Fin T → Fin b → Z)) :=
  (unifFinMeasure T).prod (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D)

/-- Definitional unfolding of `nsgdOutputMeasure`. -/
theorem nsgdOutputMeasure_def {Z : Type*} [MeasurableSpace Z] (D : Measure Z) (b T : ℕ) :
    nsgdOutputMeasure D b T =
      (unifFinMeasure T).prod (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) := by
  rfl

/-- `nsgdOutputMeasure D b T` is a probability measure whenever `D` is a probability measure and
`1 ≤ T`. -/
theorem isProbabilityMeasure_nsgdOutputMeasure {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {b T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (nsgdOutputMeasure D b T) := by
  have := isProbabilityMeasure_unifFinMeasure hT
  rw [nsgdOutputMeasure_def]
  infer_instance

/-- Output iterate $\hat{x} = x_\tau$ of Smoothed Mini-Batch Normalized SGD evaluated on a draw
$(\tau, \omega) \in \mathrm{Fin}\;T \times (Z^b)^T$. -/
noncomputable def nsgdOutput {d b T : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) (η γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (q : Fin T × (Fin T → Fin b → Z)) :
    EuclideanSpace ℝ (Fin d) :=
  smoothedMiniBatchNSGDIter g η γ x₀ q.2 q.1.castSucc

/-- Definitional unfolding of `nsgdOutput`. -/
theorem nsgdOutput_def {d b T : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) (η γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    nsgdOutput g η γ x₀ = fun q : Fin T × (Fin T → Fin b → Z) ↦
      smoothedMiniBatchNSGDIter g η γ x₀ q.2 q.1.castSucc := by
  rfl

/-- Pointwise evaluation of `nsgdOutput`. -/
@[simp, grind =]
theorem nsgdOutput_apply {d b T : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) (η γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (q : Fin T × (Fin T → Fin b → Z)) :
    nsgdOutput g η γ x₀ q = smoothedMiniBatchNSGDIter g η γ x₀ q.2 q.1.castSucc := by
  rfl

private lemma measurable_uncurry_fin {K : ℕ} {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {Φ : Fin K → β → γ} (hΦ : ∀ τ : Fin K, Measurable (Φ τ)) :
    Measurable (fun p : Fin K × β ↦ Φ p.1 p.2) := by
  intro s hs
  have heq : (fun p : Fin K × β ↦ Φ p.1 p.2) ⁻¹' s =
      ⋃ τ : Fin K, ({τ} : Set (Fin K)) ×ˢ (Φ τ ⁻¹' s) := by
    ext ⟨τ, y⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun τ ↦ (MeasurableSet.singleton τ).prod (hΦ τ hs)

/-- Joint Borel measurability of `nsgdOutput`. -/
theorem measurable_nsgdOutput {d b T : ℕ} {Z : Type*} [MeasurableSpace Z]
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable (Function.uncurry g)) (η γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (nsgdOutput (b := b) (T := T) g η γ x₀) := by
  rw [nsgdOutput_def]
  exact measurable_uncurry_fin fun τ ↦
    measurable_smoothedMiniBatchNSGDIter hg b η γ x₀ τ.castSucc

/-- Bochner integrability of `q ↦ ‖gradient f (nsgdOutput g η γ x₀ q)‖` under
`nsgdOutputMeasure D b T`. -/
theorem integrable_norm_gradient_nsgdOutput {d b T : ℕ} {L₀ L₁ η γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable (Function.uncurry g)) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun q : Fin T × (Fin T → Fin b → Z) ↦ ‖gradient f (nsgdOutput g η γ x₀ q)‖)
      (nsgdOutputMeasure D b T) := by
  rw [nsgdOutputMeasure_def]
  have hmeas : Measurable (fun q : Fin T × (Fin T → Fin b → Z) ↦
      ‖gradient f (nsgdOutput g η γ x₀ q)‖) :=
    continuous_norm.measurable.comp
      (hf.continuous_gradient.measurable.comp (measurable_nsgdOutput hg η γ x₀))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun τ ↦ ?_, Integrable.of_finite⟩
  simpa only [nsgdOutput_apply] using
    hf.integrable_norm_gradient_smoothedMiniBatchNSGDIter D hg hη hγ x₀ τ.castSucc

/-- Expectation of `‖gradient f (nsgdOutput g η γ x₀ q)‖` under `nsgdOutputMeasure D b T` equals
the time-averaged expected gradient norm across `t : Fin T`. -/
theorem integral_norm_gradient_nsgdOutput_eq {d b T : ℕ} {L₀ L₁ η γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable (Function.uncurry g)) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ q : Fin T × (Fin T → Fin b → Z), ‖gradient f (nsgdOutput g η γ x₀ q)‖
        ∂(nsgdOutputMeasure D b T) =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω : Fin T → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω t.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) := by
  have hint := integrable_norm_gradient_nsgdOutput D hf hg hη hγ x₀ (b := b) (T := T)
  rw [nsgdOutputMeasure_def] at hint ⊢
  rw [integral_prod _ hint, integral_unifFinMeasure]
  rfl

/-- **Calibrated $\varepsilon$-stationarity of Smoothed Mini-Batch Normalized SGD (general initial
point $x_0 \in \mathbb{R}^d$).** For any locally $(L_0, L_1)$-smooth objective $f$ bounded below
with $f(x_0) - \inf f \le \Delta$, $(p, \sigma)$-BCM oracle $g$ on $(Z, D)$, $\Delta > 0$,
$\varepsilon > 0$, $L_0 + L_1 > 0$, and $\gamma \in [0, \varepsilon / 4]$, the calibrated
parameters $\eta = \varepsilon / (4(L_0 + L_1 \varepsilon))$,
$b = \lceil (32\sqrt{2}\sigma / \varepsilon)^{p/(p-1)} + 1 \rceil$, and
$T = \lceil 4\Delta / (\eta \varepsilon) \rceil$ satisfy
$\mathbb{E}[\|\nabla f(\hat{x})\|] \le \varepsilon$. -/
theorem nsgd_stationary_point {d : ℕ} {L₀ L₁ Δ p σ ε γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hbdd : BddBelow (Set.range f)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hgap : f x₀ - sInf (Set.range f) ≤ Δ)
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle : IsPBCMOracle p σ D f g)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hL : 0 < L₀ + L₁) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 4) :
    let η := nsgdStepsize L₀ L₁ ε
    let b := nsgdBatchSize p σ ε
    let T := nsgdHorizon Δ η ε
    Integrable (fun q ↦ ‖gradient f (nsgdOutput g η γ x₀ q)‖) (nsgdOutputMeasure D b T) ∧
      ∫ q, ‖gradient f (nsgdOutput g η γ x₀ q)‖ ∂(nsgdOutputMeasure D b T) ≤ ε := by
  dsimp only
  set η := nsgdStepsize L₀ L₁ ε
  set b := nsgdBatchSize p σ ε
  set T := nsgdHorizon Δ η ε
  have hη_pos : 0 < η := nsgdStepsize_pos hf.nonneg_left hf.nonneg_right hL hε
  refine ⟨integrable_norm_gradient_nsgdOutput D hf horacle.measurable_uncurry hη_pos.le hγ₀ x₀, ?_⟩
  rw [integral_norm_gradient_nsgdOutput_eq D hf horacle.measurable_uncurry hη_pos.le hγ₀ x₀]
  exact integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le hf hbdd hgap horacle
    hΔ hε hL hγ₀ hγ

/-- **Calibrated $\varepsilon$-stationarity of Smoothed Mini-Batch Normalized SGD on
`funcClass d L₀ L₁ Δ`** starting at $x_0 = 0$. -/
theorem nsgd_stationary_point_funcClass {d : ℕ} {L₀ L₁ Δ p σ ε γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ funcClass d L₀ L₁ Δ)
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle : IsPBCMOracle p σ D f g)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hL : 0 < L₀ + L₁) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 4) :
    let η := nsgdStepsize L₀ L₁ ε
    let b := nsgdBatchSize p σ ε
    let T := nsgdHorizon Δ η ε
    Integrable (fun q ↦ ‖gradient f (nsgdOutput g η γ 0 q)‖) (nsgdOutputMeasure D b T) ∧
      ∫ q, ‖gradient f (nsgdOutput g η γ 0 q)‖ ∂(nsgdOutputMeasure D b T) ≤ ε := by
  rcases mem_funcClass_iff.mp hf with ⟨hsmooth, hbdd, hgap⟩
  exact nsgd_stationary_point hsmooth hbdd hgap horacle hΔ hε hL hγ₀ hγ

/-- **Explicit oracle-call complexity bound** on $b T$ for calibrated Smoothed Mini-Batch
Normalized SGD. -/
theorem nsgd_oracle_complexity_le (p : ℝ) {σ Δ L₀ L₁ ε : ℝ}
    (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁) :
    let η := nsgdStepsize L₀ L₁ ε
    ((nsgdBatchSize p σ ε * nsgdHorizon Δ η ε : ℕ) : ℝ) ≤
      ((32 * Real.sqrt 2) ^ (p / (p - 1)) * (σ / ε) ^ (p / (p - 1)) + 2) *
        (16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) + 1) :=
  nsgdBatchSize_mul_nsgdHorizon_le p hσ hΔ hε hL₀ hL₁ hL

/-- **Dominant-term oracle-call complexity bound** on $b T$: whenever
$1 \le 16(L_0 \Delta / \varepsilon^2 + L_1 \Delta / \varepsilon)$, the total SFO count $b T$ is
$O\big(((\sigma / \varepsilon)^{p/(p-1)} + 1)(L_0 \Delta / \varepsilon^2 +
L_1 \Delta / \varepsilon)\big)$. -/
theorem nsgd_oracle_complexity_le_dominant (p : ℝ) {σ Δ L₀ L₁ ε : ℝ}
    (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁)
    (hdom : 1 ≤ 16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) :
    let η := nsgdStepsize L₀ L₁ ε
    ((nsgdBatchSize p σ ε * nsgdHorizon Δ η ε : ℕ) : ℝ) ≤
      (32 * (32 * Real.sqrt 2) ^ (p / (p - 1)) + 64) *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
          (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) :=
  nsgdBatchSize_mul_nsgdHorizon_le_dominant p hσ hΔ hε hL₀ hL₁ hL hdom

/-! ### 3. Embedding into `RandFirstOrderAlg` and minimax distributional complexity upper bound -/

private noncomputable def nsgdFromBatches {d b : ℕ} (η γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {m : ℕ}, (Fin m → Fin b → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | m + 1, batches =>
      let prev := nsgdFromBatches η γ x₀ (fun j : Fin m ↦ batches j.castSucc)
      let gAvg := (b : ℝ)⁻¹ • ∑ k : Fin b, batches (Fin.last m) k
      prev - η • smoothedNormalize γ gAvg

private lemma measurable_nsgdFromBatches {d b m : ℕ} (η γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (nsgdFromBatches (b := b) (m := m) η γ x₀) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hprev : Measurable (fun batches : Fin (m + 1) → Fin b → EuclideanSpace ℝ (Fin d) ↦
        nsgdFromBatches η γ x₀ (fun j : Fin m ↦ batches j.castSucc)) :=
      ih.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc)
    have hgAvg : Measurable (fun batches : Fin (m + 1) → Fin b → EuclideanSpace ℝ (Fin d) ↦
        (b : ℝ)⁻¹ • ∑ k : Fin b, batches (Fin.last m) k) :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply (Fin.last m))).const_smul (b : ℝ)⁻¹
    exact hprev.sub (((measurable_smoothedNormalize γ).comp hgAvg).const_smul η)

private lemma batchIndex_lt {m b n : ℕ} (hm : m * b ≤ n) (j : Fin m) (k : Fin b) :
    j.val * b + k.val < n := by
  calc j.val * b + k.val
      < j.val * b + b := Nat.add_lt_add_left k.isLt (j.val * b)
    _ = (j.val + 1) * b := by ring
    _ ≤ m * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)
    _ ≤ n := hm

private def extractBatches {α : Type*} {n b m : ℕ} (hm : m * b ≤ n) (hist : Fin n → α) :
    Fin m → Fin b → α :=
  fun j k ↦ hist ⟨j.val * b + k.val, batchIndex_lt hm j k⟩

private lemma measurable_extractBatches {α : Type*} [MeasurableSpace α] {n b m : ℕ}
    (hm : m * b ≤ n) :
    Measurable (extractBatches (α := α) hm) :=
  measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨j.val * b + k.val, batchIndex_lt hm j k⟩ : Fin n)

private def unflattenBatches {Z : Type*} (b K : ℕ) (ξ : Fin (b * K + 1) → Z) :
    Fin K → Fin b → Z :=
  fun j k ↦ ξ ⟨j.val * b + k.val,
    Nat.lt_succ_of_lt (batchIndex_lt (Nat.mul_comm K b).le j k)⟩

private def batchIndexEmbedding (b K : ℕ) : (_ : Fin K) × Fin b ↪ Fin (b * K + 1) where
  toFun p := ⟨p.1.val * b + p.2.val,
    Nat.lt_succ_of_lt (batchIndex_lt (Nat.mul_comm K b).le p.1 p.2)⟩
  inj' := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    simp only [Fin.mk.injEq] at h
    have hj : j₁.val = j₂.val := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exfalso
        have h1 : (j₁.val + 1) * b ≤ j₂.val * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        have hk : k₁.val < b := k₁.isLt
        nlinarith
      · exact heq
      · exfalso
        have h1 : (j₂.val + 1) * b ≤ j₁.val * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
        have hk : k₂.val < b := k₂.isLt
        nlinarith
    rw [hj] at h
    have hk : k₁.val = k₂.val := by omega
    exact Sigma.ext (Fin.ext hj) (heq_of_eq (Fin.ext hk))

private lemma measurePreserving_unflattenBatches {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (b K : ℕ) :
    MeasurePreserving (unflattenBatches (Z := Z) b K)
      (Measure.pi fun _ : Fin (b * K + 1) ↦ D)
      (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ D) := by
  have h₁ := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin (b * K + 1) ↦ D) (batchIndexEmbedding b K)
  have h₂ := TauCeti.measurePreserving_piCurry (fun (_ : Fin K) (_ : Fin b) ↦ D)
  exact h₂.comp h₁

private lemma nsgdFromBatches_eq_iter {d b K : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) (η γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin b → Z) :
    ∀ (m : ℕ) (hm : m ≤ K),
      nsgdFromBatches η γ x₀
        (fun (j : Fin m) (k : Fin b) ↦
          g (smoothedMiniBatchNSGDIter g η γ x₀ ω ⟨j.val, Nat.lt_succ_of_lt (j.isLt.trans_le hm)⟩)
            (ω ⟨j.val, j.isLt.trans_le hm⟩ k)) =
      smoothedMiniBatchNSGDIter g η γ x₀ ω ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, _ => (smoothedMiniBatchNSGDIter_zero g η γ x₀ ω).symm
  | m + 1, hm => by
    simp only [nsgdFromBatches]
    have hm_le : m ≤ K := Nat.le_of_succ_le hm
    have hprev := nsgdFromBatches_eq_iter g η γ x₀ ω m hm_le
    have hprev' :
        nsgdFromBatches η γ x₀
          (fun (j : Fin m) (k : Fin b) ↦
            g (smoothedMiniBatchNSGDIter g η γ x₀ ω
                ⟨j.castSucc.val, Nat.lt_succ_of_lt (j.castSucc.isLt.trans_le hm)⟩)
              (ω ⟨j.castSucc.val, j.castSucc.isLt.trans_le hm⟩ k)) =
        smoothedMiniBatchNSGDIter g η γ x₀ ω (⟨m, hm⟩ : Fin K).castSucc := hprev
    rw [hprev']
    have hgAvg :
        (b : ℝ)⁻¹ • (∑ k : Fin b,
          g (smoothedMiniBatchNSGDIter g η γ x₀ ω
              ⟨(Fin.last m).val, Nat.lt_succ_of_lt ((Fin.last m).isLt.trans_le hm)⟩)
            (ω ⟨(Fin.last m).val, (Fin.last m).isLt.trans_le hm⟩ k)) =
        miniBatchGrad g
          (smoothedMiniBatchNSGDIter g η γ x₀ ω (⟨m, hm⟩ : Fin K).castSucc)
          (ω ⟨m, hm⟩) := by
      rw [miniBatchGrad_def]
      rfl
    rw [hgAvg, ← smoothedMiniBatchNSGDStep_def, ← smoothedMiniBatchNSGDIter_succ]
    rfl

private noncomputable def nsgdStepRule (d : ℕ) (η γ : ℝ) (b K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (τ : Fin K)
    (hist : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if _ : n < b * K then
    nsgdFromBatches η γ x₀ (extractBatches (Nat.div_mul_le_self n b) hist)
  else
    have hKn : K * b ≤ n := by rw [Nat.mul_comm]; omega
    have hτn : τ.val * b ≤ n := (Nat.mul_le_mul_right b τ.isLt.le).trans hKn
    nsgdFromBatches η γ x₀ (extractBatches hτn hist)

private lemma measurable_nsgdStepRule (d : ℕ) (η γ : ℝ) (b K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable (fun p : Fin K × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      nsgdStepRule d η γ b K x₀ n p.1 p.2) := by
  refine measurable_uncurry_fin fun τ ↦ ?_
  unfold nsgdStepRule
  by_cases hn : n < b * K
  · simp only [hn, ↓reduceDIte]
    exact (measurable_nsgdFromBatches η γ x₀).comp
      (measurable_extractBatches (Nat.div_mul_le_self n b))
  · simp only [hn, ↓reduceDIte]
    have hKn : K * b ≤ n := by rw [Nat.mul_comm]; omega
    have hτn : τ.val * b ≤ n := (Nat.mul_le_mul_right b τ.isLt.le).trans hKn
    exact (measurable_nsgdFromBatches η γ x₀).comp (measurable_extractBatches hτn)

/-- **Randomized single-query first-order algorithm `nsgdRandAlg` implementing Smoothed Mini-Batch
Normalized SGD**:
- internal random seed $\tau \sim \mathrm{Unif}(\mathrm{Fin}\;K)$;
- during queries $0 \le n < b K$, deterministically queries $x_{\lfloor n / b \rfloor}$
  reconstructed from the completed mini-batches;
- at query $n \ge b K$ (in particular 1-indexed query $b K + 1$, i.e. 0-indexed $n = b K$), outputs
  the randomly selected iterate $x_\tau$. -/
noncomputable def nsgdRandAlg (d : ℕ) (η γ : ℝ) (b K : ℕ) (_hb : 1 ≤ b) (hK : 1 ≤ K)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)) :=
  have := isProbabilityMeasure_unifFinMeasure hK
  { Seed := Fin K
    seedMeasure := unifFinMeasure K
    step := nsgdStepRule d η γ b K x₀
    measurable_step := measurable_nsgdStepRule d η γ b K x₀ }

private lemma mul_add_div_eq {b : ℕ} (j : ℕ) (k : Fin b) :
    (j * b + k.val) / b = j := by
  have hb_pos : 0 < b := Nat.zero_lt_of_lt k.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt k.isLt, Nat.zero_add]

private lemma algQueryFin_nsgdRandAlg_lt {d b K : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (η γ : ℝ) (hb : 1 ≤ b) (hK : 1 ≤ K) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : Fin K) (ξ : Fin (b * K + 1) → Z) :
    ∀ (n : ℕ) (hn : n < b * K),
      algQueryFin (nsgdRandAlg d η γ b K hb hK x₀) g τ ξ ⟨n, Nat.lt_succ_of_lt hn⟩ =
        smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ)
          ⟨n / b, Nat.lt_succ_of_lt
            (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hn))⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hm_lt : n / b < K := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hn)
    refine (algQueryFin_eq (nsgdRandAlg d η γ b K hb hK x₀) g τ ξ
      ⟨n, Nat.lt_succ_of_lt hn⟩).trans ?_
    change nsgdStepRule d η γ b K x₀ n τ _ = _
    simp only [nsgdStepRule, hn, ↓reduceDIte]
    have hextract :
        extractBatches (Nat.div_mul_le_self n b)
          (fun i : Fin n ↦
            g (algQueryFin (nsgdRandAlg d η γ b K hb hK x₀) g τ ξ
                ⟨i.val, i.isLt.trans (Nat.lt_succ_of_lt hn)⟩)
              (ξ ⟨i.val, i.isLt.trans (Nat.lt_succ_of_lt hn)⟩)) =
        fun (j : Fin (n / b)) (k : Fin b) ↦
          g (smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ)
              ⟨j.val, Nat.lt_succ_of_lt (j.isLt.trans hm_lt)⟩)
            (unflattenBatches b K ξ ⟨j.val, j.isLt.trans hm_lt⟩ k) := by
      funext j k
      simp only [extractBatches]
      have hidx_lt_n : j.val * b + k.val < n := batchIndex_lt (Nat.div_mul_le_self n b) j k
      have hidx_lt_bK : j.val * b + k.val < b * K := hidx_lt_n.trans hn
      rw [ih (j.val * b + k.val) hidx_lt_n hidx_lt_bK]
      have hdiv : (j.val * b + k.val) / b = j.val := mul_add_div_eq j.val k
      congr 1
      · congr 1
        exact Fin.ext hdiv
    rw [hextract]
    exact nsgdFromBatches_eq_iter g η γ x₀ (unflattenBatches b K ξ) (n / b) hm_lt.le

private lemma algQueryFin_nsgdRandAlg_last {d b K : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (η γ : ℝ) (hb : 1 ≤ b) (hK : 1 ≤ K) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : Fin K) (ξ : Fin (b * K + 1) → Z) :
    algQueryFin (nsgdRandAlg d η γ b K hb hK x₀) g τ ξ ⟨b * K, Nat.lt_succ_self (b * K)⟩ =
      smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ) τ.castSucc := by
  refine (algQueryFin_eq (nsgdRandAlg d η γ b K hb hK x₀) g τ ξ
    ⟨b * K, Nat.lt_succ_self (b * K)⟩).trans ?_
  change nsgdStepRule d η γ b K x₀ (b * K) τ _ =
    smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ) τ.castSucc
  have hn : ¬ (b * K < b * K) := lt_irrefl (b * K)
  simp only [nsgdStepRule, hn, ↓reduceDIte]
  have hτn : τ.val * b ≤ b * K := by
    rw [Nat.mul_comm b K]
    exact Nat.mul_le_mul_right b τ.isLt.le
  have hextract :
      extractBatches hτn
        (fun i : Fin (b * K) ↦
          g (algQueryFin (nsgdRandAlg d η γ b K hb hK x₀) g τ ξ
              ⟨i.val, i.isLt.trans (Nat.lt_succ_self (b * K))⟩)
            (ξ ⟨i.val, i.isLt.trans (Nat.lt_succ_self (b * K))⟩)) =
      fun (j : Fin τ.val) (k : Fin b) ↦
        g (smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ)
            ⟨j.val, Nat.lt_succ_of_lt (j.isLt.trans τ.isLt)⟩)
          (unflattenBatches b K ξ ⟨j.val, j.isLt.trans τ.isLt⟩ k) := by
    funext j k
    simp only [extractBatches]
    have hidx_lt_bK : j.val * b + k.val < b * K :=
      (batchIndex_lt le_rfl j k).trans_le hτn
    rw [algQueryFin_nsgdRandAlg_lt g η γ hb hK x₀ τ ξ (j.val * b + k.val) hidx_lt_bK]
    have hdiv : (j.val * b + k.val) / b = j.val := mul_add_div_eq j.val k
    congr 1
    · congr 1
      exact Fin.ext hdiv
  rw [hextract]
  exact nsgdFromBatches_eq_iter g η γ x₀ (unflattenBatches b K ξ) τ.val τ.isLt.le

private lemma integrable_comp_measurePreserving_upper {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μa : Measure α} {μb : Measure β} {e : α → β}
    (he : MeasurePreserving e μa μb) {φ : β → ℝ} (hφ : Integrable φ μb) :
    Integrable (fun a ↦ φ (e a)) μa := by
  have hφ_map : Integrable φ (μa.map e) := by rwa [he.map_eq]
  exact (integrable_map_measure hφ_map.aestronglyMeasurable he.measurable.aemeasurable).mp hφ_map

private lemma integral_comp_measurePreserving_upper {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μa : Measure α} {μb : Measure β} {e : α → β}
    (he : MeasurePreserving e μa μb) {φ : β → ℝ} (hφ : Integrable φ μb) :
    ∫ a, φ (e a) ∂μa = ∫ b, φ b ∂μb := by
  have hφ_map : Integrable φ (μa.map e) := by rwa [he.map_eq]
  exact (integral_map he.measurable.aemeasurable hφ_map.aestronglyMeasurable).symm.trans
    (by rw [he.map_eq])

/-- **Expected gradient norm of `nsgdRandAlg` at 1-indexed query $b K + 1$.** Under any locally
$(L_0, L_1)$-smooth objective $f$ and $(p, \sigma)$-BCM oracle $g$ on $(Z, D)$, the gradient norm
at query `b * K + 1` is Bochner-integrable over the seed-and-sample rollout measure and its
expectation equals the uniform average of the $K$ mini-batch NSGD gradient expectations. -/
theorem integral_norm_gradient_nsgdRandAlg_eq {d b K : ℕ} {L₀ L₁ p σ η γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle : IsPBCMOracle p σ D f g)
    (hb : 1 ≤ b) (hK : 1 ≤ K) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let alg := nsgdRandAlg d η γ b K hb hK x₀
    let P_flat := Measure.pi fun _ : Fin (b * K + 1) ↦ D
    let P_K := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ D
    Integrable
      (fun q : alg.Seed × (Fin (b * K + 1) → Z) ↦
        ‖gradient f (algQueryFin alg g q.1 q.2 ⟨b * K, Nat.lt_succ_self (b * K)⟩)‖)
      (alg.seedMeasure.prod P_flat) ∧
    ∫ q : alg.Seed × (Fin (b * K + 1) → Z),
        ‖gradient f (algQueryFin alg g q.1 q.2 ⟨b * K, Nat.lt_succ_self (b * K)⟩)‖
        ∂(alg.seedMeasure.prod P_flat) =
      (K : ℝ)⁻¹ * ∑ m : Fin K,
        ∫ ω : Fin K → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω m.castSucc)‖ ∂P_K := by
  dsimp only
  set alg := nsgdRandAlg d η γ b K hb hK x₀
  set P_flat := Measure.pi fun _ : Fin (b * K + 1) ↦ D
  set P_K := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ D
  have he : MeasurePreserving (unflattenBatches (Z := Z) b K) P_flat P_K :=
    measurePreserving_unflattenBatches D b K
  let Φ : Fin K × (Fin (b * K + 1) → Z) → ℝ := fun q ↦
    ‖gradient f (algQueryFin alg g q.1 q.2 ⟨b * K, Nat.lt_succ_self (b * K)⟩)‖
  have hΦ_eq : ∀ q : Fin K × (Fin (b * K + 1) → Z),
      Φ q = ‖gradient f
        (smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K q.2) q.1.castSucc)‖ :=
    fun q ↦ congrArg (fun v ↦ ‖gradient f v‖)
      (algQueryFin_nsgdRandAlg_last g η γ hb hK x₀ q.1 q.2)
  have hΦ_meas : Measurable Φ := by
    have hq_meas := (measurable_pi_apply ⟨b * K, Nat.lt_succ_self (b * K)⟩).comp
      (measurable_algQueryFin (N := b * K + 1) alg horacle.measurable_uncurry)
    exact continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp hq_meas)
  have hslice_int : ∀ m : Fin K,
      Integrable (fun ω : Fin K → Fin b → Z ↦
        ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω m.castSucc)‖) P_K :=
    fun m ↦ hf.integrable_norm_gradient_smoothedMiniBatchNSGDIter D horacle.measurable_uncurry
      hη hγ x₀ m.castSucc
  have hΦ_int : Integrable Φ ((unifFinMeasure K).prod P_flat) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun m ↦ ?_, Integrable.of_finite⟩
    have hcongr : (fun ξ ↦ Φ (m, ξ)) = fun ξ ↦
        ‖gradient f
          (smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ) m.castSucc)‖ :=
      funext fun ξ ↦ hΦ_eq (m, ξ)
    rw [hcongr]
    exact integrable_comp_measurePreserving_upper he (hslice_int m)
  refine ⟨hΦ_int, ?_⟩
  change ∫ q, Φ q ∂((unifFinMeasure K).prod P_flat) = _
  rw [integral_prod Φ hΦ_int, integral_unifFinMeasure]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcongr : (fun ξ ↦ Φ (m, ξ)) = fun ξ ↦
      ‖gradient f
        (smoothedMiniBatchNSGDIter g η γ x₀ (unflattenBatches b K ξ) m.castSucc)‖ :=
    funext fun ξ ↦ hΦ_eq (m, ξ)
  rw [hcongr]
  exact integral_comp_measurePreserving_upper he (hslice_int m)

/-- **Uniform achievement of $\varepsilon$-stationarity across `DistributionalSFO` by calibrated
`nsgdRandAlg` at query $b K + 1$.** -/
theorem achievesStationarity_nsgdRandAlg {d : ℕ} {L₀ L₁ Δ σ p ε γ : ℝ}
    (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 4)
    (prob : DistributionalSFO d L₀ L₁ Δ σ p) :
    let η := nsgdStepsize L₀ L₁ ε
    let b := nsgdBatchSize p σ ε
    let K := nsgdHorizon Δ η ε
    AchievesStationarity prob
      (nsgdRandAlg d η γ b K (one_le_nsgdBatchSize p hσ hε)
        (one_le_nsgdHorizon hΔ hε hL₀ hL₁ hL) 0)
      ε (b * K + 1) := by
  dsimp only
  set η := nsgdStepsize L₀ L₁ ε
  set b := nsgdBatchSize p σ ε
  set K := nsgdHorizon Δ η ε
  have hb : 1 ≤ b := one_le_nsgdBatchSize p hσ hε
  have hK : 1 ≤ K := one_le_nsgdHorizon hΔ hε hL₀ hL₁ hL
  have hη : 0 < η := nsgdStepsize_pos hL₀ hL₁ hL hε
  set alg := nsgdRandAlg d η γ b K hb hK 0
  have hT : 1 ≤ b * K + 1 := Nat.le_add_left 1 (b * K)
  rw [achievesStationarity_def]
  refine ⟨hT, ?_⟩
  have hmeas : Measurable (fun ω : prob.Idx × alg.Seed × (Fin (b * K + 1) → prob.Sample) ↦
      ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob alg (b * K + 1) hT ω)‖) :=
    ENNReal.measurable_ofReal.comp (measurable_norm_grad_rolloutQuery prob alg (b * K + 1) hT)
  set μ_alg := alg.seedMeasure.prod (Measure.pi fun _ : Fin (b * K + 1) ↦ prob.sampleMeasure)
  rw [rolloutMeasure_def, lintegral_prod _ hmeas.aemeasurable]
  calc ∫⁻ θ : prob.Idx,
        (∫⁻ q : alg.Seed × (Fin (b * K + 1) → prob.Sample),
          ENNReal.ofReal ‖gradient (prob.obj θ) (rolloutQuery prob alg (b * K + 1) hT (θ, q))‖
          ∂μ_alg)
        ∂prob.idxMeasure
      ≤ ∫⁻ _θ : prob.Idx, ENNReal.ofReal ε ∂prob.idxMeasure := by
        refine lintegral_mono fun θ ↦ ?_
        rcases mem_funcClass_iff.mp (prob.obj_mem θ) with ⟨hsmooth, hbdd, hgap⟩
        have horacle := prob.isPBCM θ
        obtain ⟨hint, heq⟩ := integral_norm_gradient_nsgdRandAlg_eq hsmooth horacle
          hb hK hη.le hγ₀ 0
        have hroll :
            (∫⁻ q : alg.Seed × (Fin (b * K + 1) → prob.Sample),
              ENNReal.ofReal ‖gradient (prob.obj θ) (rolloutQuery prob alg (b * K + 1) hT (θ, q))‖
              ∂μ_alg) =
            ∫⁻ q : alg.Seed × (Fin (b * K + 1) → prob.Sample),
              ENNReal.ofReal ‖gradient (prob.obj θ)
                (algQueryFin alg (prob.oracle θ) q.1 q.2 ⟨b * K, Nat.lt_succ_self (b * K)⟩)‖
              ∂μ_alg :=
          lintegral_congr fun q ↦ by rw [rolloutQuery_apply]; rfl
        rw [hroll, ← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (heq.trans_le ?_)
        exact integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le hsmooth hbdd hgap horacle
          hΔ hε hL hγ₀ hγ
    _ = ENNReal.ofReal ε := by simp

/-- **Dimension-fixed minimax SFO complexity upper bound** via Smoothed Mini-Batch Normalized SGD:
for any dimension $d \in \mathbb{N}$, $1 < p \le 2$, $\sigma \ge 0$, $\Delta > 0$,
$\varepsilon > 0$, $L_0, L_1 \ge 0$, and $L_0 + L_1 > 0$,
`distComplexityDim d L₀ L₁ Δ σ p ε ≤ b * T + 1`. -/
theorem distComplexityDim_le_nsgd (d : ℕ) {L₀ L₁ Δ σ p ε : ℝ}
    (_hp₁ : 1 < p) (_hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁) :
    distComplexityDim d L₀ L₁ Δ σ p ε ≤
      ((nsgdBatchSize p σ ε * nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε + 1 : ℕ) : ℕ∞) := by
  refine distComplexityDim_le_of_exists_alg ⟨nsgdRandAlg d (nsgdStepsize L₀ L₁ ε) 0
    (nsgdBatchSize p σ ε) (nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε)
    (one_le_nsgdBatchSize p hσ hε) (one_le_nsgdHorizon hΔ hε hL₀ hL₁ hL) 0, fun prob ↦ ?_⟩
  exact achievesStationarity_nsgdRandAlg hσ hΔ hε hL₀ hL₁ hL le_rfl (by positivity) prob

/-- **Dimension-free minimax distributional SFO complexity upper bound** via Smoothed Mini-Batch
Normalized SGD: for $1 < p \le 2$, $\sigma \ge 0$, $\Delta > 0$, $\varepsilon > 0$,
$L_0, L_1 \ge 0$, and $L_0 + L_1 > 0$,
`distComplexity L₀ L₁ Δ σ p ε ≤ b * T + 1`. -/
theorem distComplexity_le_nsgd {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁) :
    distComplexity L₀ L₁ Δ σ p ε ≤
      ((nsgdBatchSize p σ ε * nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε + 1 : ℕ) : ℕ∞) :=
  distComplexity_le_of_forall_dim fun d ↦
    distComplexityDim_le_nsgd d hp₁ hp₂ hσ hΔ hε hL₀ hL₁ hL

/-! ### 4. Degenerate $(0, 0)$-smoothness boundary and unconditional finiteness -/

/-- Every $(0, 0)$-smooth function in `funcClass d 0 0 Δ` has identically zero gradient on
$\mathbb{R}^d$ (since any nonzero constant gradient would make $f$ unbounded below along the
negative gradient ray). -/
theorem gradient_eq_zero_of_mem_funcClass_zero_zero {d : ℕ} {Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ funcClass d 0 0 Δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient f x = 0 := by
  rcases mem_funcClass_iff_forall_sub_le.mp hf with ⟨hsmooth, hsub⟩
  have hΔ : 0 ≤ Δ := nonneg_gap_of_mem_funcClass hf
  have hconst : ∀ y : EuclideanSpace ℝ (Fin d), gradient f y = gradient f 0 := fun y ↦ by
    have hle := hsmooth.norm_gradient_sub_le (x := y) (y := 0) (by simp)
    simp only [add_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  rw [hconst x]
  by_contra hv
  set v := gradient f 0
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let y : EuclideanSpace ℝ (Fin d) := -((Δ + 1) / ‖v‖ ^ 2) • v
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x := 0) (y := y) (by simp)
  simp only [sub_zero, add_zero, zero_div, zero_mul] at hdesc
  have hinner : ⟪v, y⟫ = -(Δ + 1) := by
    simp only [y, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_sq.ne']
  rw [hinner] at hdesc
  linarith [hsub y]

private noncomputable def zeroQueryAlg (d : ℕ) : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)) where
  Seed := Unit
  seedMeasure := Measure.dirac ()
  step _ _ _ := 0
  measurable_step _ := measurable_const

/-- At `L₀ = 0` and `L₁ = 0`, a single query at the origin achieves $\varepsilon$-stationarity for
every `ε : ℝ`, so `distComplexityDim d 0 0 Δ σ p ε ≤ 1`. -/
theorem distComplexityDim_zero_zero_le_one (d : ℕ) (Δ σ p ε : ℝ) :
    distComplexityDim d 0 0 Δ σ p ε ≤ 1 := by
  refine distComplexityDim_le_of_exists_alg (T := 1) ⟨zeroQueryAlg d, fun prob ↦ ?_⟩
  rw [achievesStationarity_def]
  refine ⟨le_rfl, ?_⟩
  have hzero : ∀ ω : prob.Idx × (zeroQueryAlg d).Seed × (Fin 1 → prob.Sample),
      ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob (zeroQueryAlg d) 1 le_rfl ω)‖ =
        0 := fun ω ↦ by
    rw [gradient_eq_zero_of_mem_funcClass_zero_zero (prob.obj_mem ω.1)]
    simp
  simp_rw [hzero]
  simp

/-- At `L₀ = 0` and `L₁ = 0`, `distComplexity 0 0 Δ σ p ε ≤ 1` for every `ε : ℝ`. -/
theorem distComplexity_zero_zero_le_one (Δ σ p ε : ℝ) :
    distComplexity 0 0 Δ σ p ε ≤ 1 :=
  distComplexity_le_of_forall_dim fun d ↦ distComplexityDim_zero_zero_le_one d Δ σ p ε

/-- **Unconditional upper bound on `distComplexity` for all $L_0, L_1 \ge 0$** (covering both
$L_0 + L_1 > 0$ and the degenerate $(0, 0)$-smooth boundary). -/
theorem distComplexity_le_nsgd_of_nonneg {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    distComplexity L₀ L₁ Δ σ p ε ≤
      ((nsgdBatchSize p σ ε * nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε + 1 : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le (add_nonneg hL₀ hL₁) with hzero | hpos
  · have h0 : L₀ = 0 := by linarith
    have h1 : L₁ = 0 := by linarith
    subst h0; subst h1
    exact (distComplexity_zero_zero_le_one Δ σ p ε).trans
      (by exact_mod_cast Nat.le_add_left 1 _)
  · exact distComplexity_le_nsgd hp₁ hp₂ hσ hΔ hε hL₀ hL₁ hpos

end Papers.arxiv_2610_21692
