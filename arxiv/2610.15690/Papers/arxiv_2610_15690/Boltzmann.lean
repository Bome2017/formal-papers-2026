module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15690.Regularity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Boltzmann Policies with Bounded Matrix Features

This module formalizes Section 4 of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and
Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"*
(`arXiv:2610.15690v1`), covering linear-preference Boltzmann policies with nuclear-norm-bounded
matrix features on general finite-measure action spaces, normalizability, differentiation under the
integral sign, the closed-form score and exponential-family covariance derivative identities, global
score boundedness and nuclear-to-operator Lipschitz continuity, the two-action scalar sharpness
witness, infinite-mass carrier non-normalizability, and the Frobenius-to-nuclear rank factor bound.

## Main declarations

- **Boltzmann kernel, normalizer, density, probability measure, and expected feature**:
  `boltzmannKernel` (`_def`, `_pos`, `_nonneg`, `_ne_zero`, `measurable_boltzmannKernel`,
  `abs_frobeniusInner_feature_le`, `exp_neg_le_boltzmannKernel`, `boltzmannKernel_le_exp`,
  `boltzmannKernel_bounds`),
  `boltzmannNormalizer` (`_def`, `_nonneg`, `integrable_boltzmannKernel`,
  `boltzmannNormalizer_bounds`, `boltzmannNormalizer_pos`, `boltzmannNormalizer_ne_zero`),
  `boltzmannDensity` (`_def`, `_pos`, `_nonneg`, `measurable_boltzmannDensity`,
  `integrable_boltzmannDensity`, `integral_boltzmannDensity_eq_one`),
  `boltzmannMeasure` (`_def`, `isProbabilityMeasure_boltzmannMeasure`),
  `boltzmannExpectFeature` (`_def`, `_apply`, `frobeniusInner_boltzmannExpectFeature`,
  `nuclearNorm_boltzmannExpectFeature_le`).
- **Log-normalizer gradient, Boltzmann score formula, and uniform score bound**:
  `boltzmannScoreFormula` (`_def`, `_apply`), `hasFDerivAt_boltzmannNormalizer`,
  `hasFrobeniusGradAt_boltzmannNormalizer`, `hasFrobeniusGradAt_log_boltzmannNormalizer`,
  `hasFrobeniusGradAt_log_boltzmannDensity`, `policyScore_boltzmannDensity`,
  `boltzmannRadius` (`_def`, `_nonneg`), `boltzmannLipschitzConst` (`_def`, `_nonneg`),
  `nuclearNorm_sub_boltzmannExpectFeature_le`, `nuclearNorm_boltzmannScore_le`,
  `nuclearNorm_policyScore_boltzmann_le`, `hasUniformScoreBound_boltzmann`.

For the exponential-family covariance derivative identities, global nuclear-to-operator score
Lipschitz continuity, the two-action scalar sharpness witness, infinite-mass carrier
non-normalizability, and the Section 6 comparison summary across all four policy classes, see
`Papers.arxiv_2610_15690.BoltzmannLipschitz`.

## Source correspondence

- Section 4 (`\section{Boltzmann policies with bounded matrix features}`, lines 382–439):
  - Feature nuclear-norm bound (`\label{eq:boltzmann-feature-bound}`, Equation (21)):
    `∀ a, (F s a).nuclearNorm ≤ B`.
  - Boltzmann policy density (`\label{eq:boltzmann-density}`, Equation (22)): `boltzmannDensity`,
    `boltzmannKernel`.
  - Boltzmann partition function / normalizer (`\label{eq:boltzmann-normalizer}`, Equation (23)):
    `boltzmannNormalizer`.
  - Proposition 3 (`\label{prop:boltzmann}`, lines 407–439):
    - Score formula (`\label{eq:boltzmann-score}`, Equation (24)): `boltzmannScoreFormula`,
      `policyScore_boltzmannDensity`.
    - Regularity constants (`\label{eq:boltzmann-constants}`, Equation (25)): `boltzmannRadius`,
      `boltzmannLipschitzConst`.
    - Normalizer bounds (`\label{eq:boltzmann-finite}`, Equation (26)):
      `boltzmannNormalizer_bounds`, `boltzmannNormalizer_pos`,
      `integral_boltzmannDensity_eq_one`.
    - Uniform nuclear-norm score bound (lines 437–438):
      `nuclearNorm_boltzmannExpectFeature_le`, `nuclearNorm_sub_boltzmannExpectFeature_le`,
      `nuclearNorm_boltzmannScore_le`, `nuclearNorm_policyScore_boltzmann_le`,
      `hasUniformScoreBound_boltzmann`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Metric
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal Topology

namespace Papers.arxiv_2610_15690

/-! ### 1. Matrix Entry, Integral Pairing, and Norm Helpers -/

section Helpers

variable {A ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma norm_unit_indicator_le_one [DecidableEq ι] (i : ι) :
    ‖WithLp.toLp 2 (fun i' : ι ↦ if i = i' then (1 : ℝ) else 0)‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 (fun i' : ι ↦ if i = i' then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i' : ι ↦ if i = i' then (1 : ℝ) else 0))]

private lemma l2_opNorm_single_one_le [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) :
    ‖Matrix.single i j (1 : ℝ)‖ ≤ 1 := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i' ↦ if i = i' then (1 : ℝ) else 0)
  let v : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j' ↦ if j = j' then (1 : ℝ) else 0)
  have heq : Matrix.single i j (1 : ℝ) = rankOneMatrix u v := by
    ext i' j'; simp only [Matrix.single, rankOneMatrix_apply, u, v]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  calc
    ‖Matrix.single i j (1 : ℝ)‖ ≤ (Matrix.single i j (1 : ℝ)).nuclearNorm :=
      Matrix.l2_opNorm_le_nuclearNorm _
    _ = ‖u‖ * ‖v‖ := by rw [heq, nuclearNorm_rankOneMatrix]
    _ ≤ 1 * 1 := mul_le_mul (norm_unit_indicator_le_one i) (norm_unit_indicator_le_one j)
          (norm_nonneg v) zero_le_one
    _ = 1 := mul_one 1

/-- Each entry of a real matrix is bounded in absolute value by its nuclear norm:
`|M i j| ≤ M.nuclearNorm`. -/
theorem abs_apply_le_nuclearNorm [DecidableEq κ] (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |M i j| ≤ M.nuclearNorm := by
  classical
  have h1 : M i j = frobeniusInner (Matrix.single i j (1 : ℝ)) M := by
    rw [frobeniusInner_single_left, one_mul]
  rw [h1]
  exact (abs_frobeniusInner_le_opNorm_mul_nuclearNorm _ M).trans
    ((mul_le_mul_of_nonneg_right (l2_opNorm_single_one_le i j)
      (Matrix.nuclearNorm_nonneg M)).trans_eq (one_mul _))

/-- Decomposition of any real matrix as a sum over standard basis matrices `Matrix.single i j 1`. -/
theorem matrix_eq_sum_single [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) :
    M = ∑ i : ι, ∑ j : κ, M i j • Matrix.single i j (1 : ℝ) := by
  ext i' j'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [hj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j'))
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i'))

private lemma norm_frobeniusInnerCLM_le [DecidableEq κ] (M : Matrix ι κ ℝ) :
    ‖frobeniusInnerCLM M‖ ≤ M.nuclearNorm := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.nuclearNorm_nonneg M) fun U ↦ ?_
  rw [frobeniusInnerCLM_apply, frobeniusInner_comm, Real.norm_eq_abs, mul_comm]
  exact abs_frobeniusInner_le_opNorm_mul_nuclearNorm U M

/-- Frobenius inner product of `V` with an entrywise Bochner integral matrix equals the Bochner
integral of the pointwise Frobenius inner products. -/
theorem frobeniusInner_matrix_integral [MeasurableSpace A]
    {μ : Measure A} {w : A → ℝ} {M : A → Matrix ι κ ℝ} (V : Matrix ι κ ℝ)
    (hint : ∀ i j, Integrable (fun a ↦ w a * M a i j) μ) :
    frobeniusInner V (Matrix.of fun i j ↦ ∫ a, w a * M a i j ∂μ) =
      ∫ a, w a * frobeniusInner V (M a) ∂μ := by
  rw [frobeniusInner_apply]
  have hterm (i : ι) (j : κ) : Integrable (fun a ↦ V i j * (w a * M a i j)) μ :=
    (hint i j).const_mul (V i j)
  have hrow (i : ι) :
      ∑ j : κ, V i j * (Matrix.of (fun i' j' ↦ ∫ a, w a * M a i' j' ∂μ)) i j =
        ∫ a, ∑ j : κ, V i j * (w a * M a i j) ∂μ := by
    rw [integral_finsetSum _ fun j _ ↦ hterm i j]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul (V i j) _).symm
  simp_rw [hrow]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  change ∑ i : ι, ∑ j : κ, V i j * (w a * M a i j) = w a * frobeniusInner V (M a)
  rw [frobeniusInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Helpers

/-! ### 2. Boltzmann Kernel, Normalizer, Density, Measure, and Expected Feature -/

section BoltzmannDefinitions

variable {S_state A ι κ : Type*}

/-- The unnormalized Boltzmann preference kernel
`\exp(\langle W, F(s, a) \rangle_{\mathrm{F}} / \tau)` for temperature `τ`, feature matrix
`F : S_state → A → Matrix ι κ ℝ`, parameter matrix `W : Matrix ι κ ℝ`, state `s`, and action `a`. -/
noncomputable def boltzmannKernel [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state) (a : A) : ℝ :=
  Real.exp (frobeniusInner W (F s a) / τ)

/-- Definitional expansion of `boltzmannKernel`. -/
theorem boltzmannKernel_def [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    boltzmannKernel τ F W s a = Real.exp (frobeniusInner W (F s a) / τ) := rfl

/-- At parameter `W = 0`, the Boltzmann kernel equals `1`. -/
@[simp, grind =] theorem boltzmannKernel_zero_left [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (s : S_state) (a : A) :
    boltzmannKernel τ F 0 s a = 1 := by simp [boltzmannKernel]

/-- Strict positivity of `boltzmannKernel`. -/
theorem boltzmannKernel_pos [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    0 < boltzmannKernel τ F W s a := Real.exp_pos _

/-- Nonnegativity of `boltzmannKernel`. -/
theorem boltzmannKernel_nonneg [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    0 ≤ boltzmannKernel τ F W s a := (boltzmannKernel_pos τ F W s a).le

/-- Nonvanishing of `boltzmannKernel`. -/
theorem boltzmannKernel_ne_zero [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    boltzmannKernel τ F W s a ≠ 0 := (boltzmannKernel_pos τ F W s a).ne'

/-- Entrywise measurability of `a ↦ F s a i j` from measurability of `F s`. -/
theorem measurable_feature_apply [MeasurableSpace A]
    {F : S_state → A → Matrix ι κ ℝ} {s : S_state} (hF : Measurable (F s)) (i : ι) (j : κ) :
    Measurable fun a ↦ F s a i j :=
  hF.eval_matrix

/-- Measurability of `a ↦ frobeniusInner W (F s a)` from measurability of `F s`. -/
theorem measurable_frobeniusInner_feature [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {F : S_state → A → Matrix ι κ ℝ} {s : S_state} (hF : Measurable (F s)) :
    Measurable fun a ↦ frobeniusInner W (F s a) := by
  simp_rw [frobeniusInner_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_feature_apply hF i j).const_mul (W i j)

/-- Measurability of `boltzmannKernel τ F W s` when `F s` is measurable. -/
theorem measurable_boltzmannKernel [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state)
    (hF : Measurable (F s)) : Measurable (boltzmannKernel τ F W s) :=
  Real.continuous_exp.measurable.comp ((measurable_frobeniusInner_feature W hF).div_const τ)

/-- Nuclear–spectral duality bound on the feature pairing:
if `\lVert F(s, a) \rVert_* \le B`, then
`|\langle W, F(s, a) \rangle_{\mathrm{F}}| \le \lVert W \rVert_{\mathrm{op}} B`. -/
theorem abs_frobeniusInner_feature_le [Fintype ι] [Fintype κ] [DecidableEq κ]
    {F : S_state → A → Matrix ι κ ℝ} {B : ℝ} {s : S_state} {a : A}
    (W : Matrix ι κ ℝ) (hF_bdd : (F s a).nuclearNorm ≤ B) :
    |frobeniusInner W (F s a)| ≤ ‖W‖ * B :=
  (abs_frobeniusInner_le_opNorm_mul_nuclearNorm W (F s a)).trans
    (mul_le_mul_of_nonneg_left hF_bdd (norm_nonneg W))

/-- Pointwise lower bound on `boltzmannKernel` from nuclear–spectral duality:
`\exp(-\lVert W \rVert_{\mathrm{op}} B / \tau) \le \mathrm{boltzmannKernel}(\tau, F, W, s, a)`. -/
theorem exp_neg_le_boltzmannKernel [Fintype ι] [Fintype κ] [DecidableEq κ]
    {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ} {s : S_state} {a : A}
    (W : Matrix ι κ ℝ) (hτ : 0 < τ) (hF_bdd : (F s a).nuclearNorm ≤ B) :
    Real.exp (-(‖W‖ * B / τ)) ≤ boltzmannKernel τ F W s a := by
  rw [boltzmannKernel_def]; apply Real.exp_le_exp.mpr; rw [← neg_div]
  exact div_le_div_of_nonneg_right (abs_le.mp (abs_frobeniusInner_feature_le W hF_bdd)).1 hτ.le

/-- Pointwise upper bound on `boltzmannKernel` from nuclear–spectral duality:
`\mathrm{boltzmannKernel}(\tau, F, W, s, a) \le \exp(\lVert W \rVert_{\mathrm{op}} B / \tau)`. -/
theorem boltzmannKernel_le_exp [Fintype ι] [Fintype κ] [DecidableEq κ]
    {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ} {s : S_state} {a : A}
    (W : Matrix ι κ ℝ) (hτ : 0 < τ) (hF_bdd : (F s a).nuclearNorm ≤ B) :
    boltzmannKernel τ F W s a ≤ Real.exp (‖W‖ * B / τ) := by
  rw [boltzmannKernel_def]; apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (abs_le.mp (abs_frobeniusInner_feature_le W hF_bdd)).2 hτ.le

/-- Two-sided pointwise nuclear–spectral sandwich on `boltzmannKernel`. -/
theorem boltzmannKernel_bounds [Fintype ι] [Fintype κ] [DecidableEq κ]
    {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ} {s : S_state} {a : A}
    (W : Matrix ι κ ℝ) (hτ : 0 < τ) (hF_bdd : (F s a).nuclearNorm ≤ B) :
    Real.exp (-(‖W‖ * B / τ)) ≤ boltzmannKernel τ F W s a ∧
      boltzmannKernel τ F W s a ≤ Real.exp (‖W‖ * B / τ) :=
  ⟨exp_neg_le_boltzmannKernel W hτ hF_bdd, boltzmannKernel_le_exp W hτ hF_bdd⟩

/-- The Boltzmann normalizer (partition function)
`Z_s(W) := \int_{\mathcal{A}} \exp(\langle W, F(s, x) \rangle_{\mathrm{F}} / \tau)
\,\nu_s(\mathrm{d}x)`. -/
noncomputable def boltzmannNormalizer [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) : ℝ :=
  ∫ x, boltzmannKernel τ F W s x ∂(ν s)

/-- Definitional expansion of `boltzmannNormalizer`. -/
theorem boltzmannNormalizer_def [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    boltzmannNormalizer ν τ F W s = ∫ x, boltzmannKernel τ F W s x ∂(ν s) := rfl

/-- At parameter `W = 0`, the Boltzmann normalizer equals `(ν s).real Set.univ`. -/
@[simp, grind =] theorem boltzmannNormalizer_zero_left [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (s : S_state) :
    boltzmannNormalizer ν τ F 0 s = (ν s).real Set.univ := by simp [boltzmannNormalizer]

/-- Nonnegativity of `boltzmannNormalizer`. -/
theorem boltzmannNormalizer_nonneg [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) : 0 ≤ boltzmannNormalizer ν τ F W s :=
  integral_nonneg fun a ↦ boltzmannKernel_nonneg τ F W s a

/-- On a finite measure space `(A, ν s)`, `boltzmannKernel τ F W s` is Bochner integrable whenever
`0 < τ`, `F s` is measurable, and `∀ a, (F s a).nuclearNorm ≤ B`. -/
theorem integrable_boltzmannKernel [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    Integrable (boltzmannKernel τ F W s) (ν s) := by
  refine Integrable.mono' (integrable_const (Real.exp (‖W‖ * B / τ)))
    (measurable_boltzmannKernel τ F W s hF_meas).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (boltzmannKernel_nonneg τ F W s a)]
  exact boltzmannKernel_le_exp W hτ (hF_bdd a)

/-- Two-sided normalizability sandwich for the Boltzmann partition function `Z_s(W)`:
`0 < \exp(-\lVert W \rVert_{\mathrm{op}} B / \tau) \nu_s(\mathcal{A}) \le Z_s(W)
\le \exp(\lVert W \rVert_{\mathrm{op}} B / \tau) \nu_s(\mathcal{A})`. -/
theorem boltzmannNormalizer_bounds [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    0 < Real.exp (-(‖W‖ * B / τ)) * (ν s).real Set.univ ∧
      Real.exp (-(‖W‖ * B / τ)) * (ν s).real Set.univ ≤ boltzmannNormalizer ν τ F W s ∧
      boltzmannNormalizer ν τ F W s ≤ Real.exp (‖W‖ * B / τ) * (ν s).real Set.univ := by
  have hint := integrable_boltzmannKernel ν W s hτ hF_meas hF_bdd
  refine ⟨mul_pos (Real.exp_pos _) hν_pos, ?_, ?_⟩
  · rw [boltzmannNormalizer_def]
    calc
      Real.exp (-(‖W‖ * B / τ)) * (ν s).real Set.univ
          = ∫ _ : A, Real.exp (-(‖W‖ * B / τ)) ∂(ν s) := by
            rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, boltzmannKernel τ F W s x ∂(ν s) :=
          integral_mono (integrable_const _) hint fun a ↦ exp_neg_le_boltzmannKernel W hτ (hF_bdd a)
  · rw [boltzmannNormalizer_def]
    calc
      ∫ x, boltzmannKernel τ F W s x ∂(ν s)
          ≤ ∫ _ : A, Real.exp (‖W‖ * B / τ) ∂(ν s) :=
            integral_mono hint (integrable_const _) fun a ↦ boltzmannKernel_le_exp W hτ (hF_bdd a)
      _ = Real.exp (‖W‖ * B / τ) * (ν s).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]

/-- Strict positivity of the Boltzmann normalizer `Z_s(W)`. -/
theorem boltzmannNormalizer_pos [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    0 < boltzmannNormalizer ν τ F W s := by
  obtain ⟨h1, h2, -⟩ := boltzmannNormalizer_bounds ν W s hν_pos hτ hF_meas hF_bdd
  exact h1.trans_le h2

/-- Nonvanishing of the Boltzmann normalizer `Z_s(W)`. -/
theorem boltzmannNormalizer_ne_zero [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    boltzmannNormalizer ν τ F W s ≠ 0 :=
  (boltzmannNormalizer_pos ν W s hν_pos hτ hF_meas hF_bdd).ne'

/-- The Boltzmann policy density with respect to the carrier measure `ν s`:
`\pi_W(a \mid s) := \exp(\langle W, F(s, a) \rangle_{\mathrm{F}} / \tau) / Z_s(W)`. -/
noncomputable def boltzmannDensity [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) : ℝ :=
  boltzmannKernel τ F W s a / boltzmannNormalizer ν τ F W s

/-- Definitional expansion of `boltzmannDensity`. -/
theorem boltzmannDensity_def [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    boltzmannDensity ν τ F W s a =
      boltzmannKernel τ F W s a / boltzmannNormalizer ν τ F W s := rfl

/-- At parameter `W = 0`, the Boltzmann density is the uniform reciprocal mass
`((ν s).real Set.univ)⁻¹`. -/
@[simp, grind =] theorem boltzmannDensity_zero_left [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (s : S_state) (a : A) :
    boltzmannDensity ν τ F 0 s a = ((ν s).real Set.univ)⁻¹ := by simp [boltzmannDensity]

/-- Nonnegativity of `boltzmannDensity`. -/
theorem boltzmannDensity_nonneg [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) : 0 ≤ boltzmannDensity ν τ F W s a :=
  div_nonneg (boltzmannKernel_nonneg τ F W s a) (boltzmannNormalizer_nonneg ν τ F W s)

/-- Strict positivity of `boltzmannDensity`. -/
theorem boltzmannDensity_pos [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    0 < boltzmannDensity ν τ F W s a :=
  div_pos (boltzmannKernel_pos τ F W s a) (boltzmannNormalizer_pos ν W s hν_pos hτ hF_meas hF_bdd)

/-- Measurability of `boltzmannDensity ν τ F W s` when `F s` is measurable. -/
theorem measurable_boltzmannDensity [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (hF_meas : Measurable (F s)) :
    Measurable (boltzmannDensity ν τ F W s) :=
  (measurable_boltzmannKernel τ F W s hF_meas).div_const (boltzmannNormalizer ν τ F W s)

/-- Integrability of `boltzmannDensity ν τ F W s` with respect to `ν s`. -/
theorem integrable_boltzmannDensity [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    Integrable (boltzmannDensity ν τ F W s) (ν s) :=
  (integrable_boltzmannKernel ν W s hτ hF_meas hF_bdd).div_const (boltzmannNormalizer ν τ F W s)

/-- **Normalizability of the Boltzmann density**:
`\int_{\mathcal{A}} \pi_W(a \mid s)\,\nu_s(\mathrm{d}a) = 1`. -/
theorem integral_boltzmannDensity_eq_one [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    ∫ a, boltzmannDensity ν τ F W s a ∂(ν s) = 1 := by
  simp only [boltzmannDensity_def]
  rw [integral_div, ← boltzmannNormalizer_def]
  exact div_self (boltzmannNormalizer_ne_zero ν W s hν_pos hτ hF_meas hF_bdd)

/-- The Boltzmann policy probability measure `(ν s).withDensity (ENNReal.ofReal ∘ π_W(· | s))`
on the action space `A`. -/
noncomputable def boltzmannMeasure [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) : Measure A :=
  (ν s).withDensity (fun a ↦ ENNReal.ofReal (boltzmannDensity ν τ F W s a))

/-- Definitional expansion of `boltzmannMeasure`. -/
theorem boltzmannMeasure_def [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    boltzmannMeasure ν τ F W s =
      (ν s).withDensity (fun a ↦ ENNReal.ofReal (boltzmannDensity ν τ F W s a)) := rfl

/-- The Boltzmann policy measure `boltzmannMeasure ν τ F W s` is a probability measure on `A`. -/
theorem isProbabilityMeasure_boltzmannMeasure [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    IsProbabilityMeasure (boltzmannMeasure ν τ F W s) := by
  constructor
  rw [boltzmannMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_boltzmannDensity ν W s hτ hF_meas hF_bdd)
      (Filter.Eventually.of_forall fun a ↦ boltzmannDensity_nonneg ν τ F W s a),
    integral_boltzmannDensity_eq_one ν W s hν_pos hτ hF_meas hF_bdd, ENNReal.ofReal_one]

/-- The expected feature matrix `\mathbb{E}_W[F(s, A)]` under the Boltzmann policy at state `s`. -/
noncomputable def boltzmannExpectFeature [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ a, boltzmannDensity ν τ F W s a * F s a i j ∂(ν s)

/-- Definitional expansion of `boltzmannExpectFeature`. -/
theorem boltzmannExpectFeature_def [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    boltzmannExpectFeature ν τ F W s =
      Matrix.of fun i j ↦ ∫ a, boltzmannDensity ν τ F W s a * F s a i j ∂(ν s) := rfl

/-- Entrywise evaluation of `boltzmannExpectFeature`. -/
@[simp, grind =] theorem boltzmannExpectFeature_apply [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (i : ι) (j : κ) :
    boltzmannExpectFeature ν τ F W s i j =
      ∫ a, boltzmannDensity ν τ F W s a * F s a i j ∂(ν s) := rfl

/-- Integrability of `a ↦ boltzmannKernel τ F W s a * g a` for any bounded measurable function `g`
on a finite measure space `(A, ν s)`. -/
theorem integrable_boltzmannKernel_mul [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B C : ℝ} {F : S_state → A → Matrix ι κ ℝ} {g : A → ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ a, |g a| ≤ C) :
    Integrable (fun a ↦ boltzmannKernel τ F W s a * g a) (ν s) := by
  refine Integrable.mono' (integrable_const (Real.exp (‖W‖ * B / τ) * max C 0))
    ((measurable_boltzmannKernel τ F W s hF_meas).mul hg_meas).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boltzmannKernel_nonneg τ F W s a)]
  exact mul_le_mul (boltzmannKernel_le_exp W hτ (hF_bdd a))
    ((hg_bdd a).trans (le_max_left C 0)) (abs_nonneg _) (Real.exp_pos _).le

/-- Integrability of `a ↦ boltzmannDensity ν τ F W s a * g a` for any bounded measurable function
`g` on a finite measure space `(A, ν s)`. -/
theorem integrable_boltzmannDensity_mul [MeasurableSpace A] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B C : ℝ} {F : S_state → A → Matrix ι κ ℝ} {g : A → ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ a, |g a| ≤ C) :
    Integrable (fun a ↦ boltzmannDensity ν τ F W s a * g a) (ν s) := by
  have heq : (fun a ↦ boltzmannDensity ν τ F W s a * g a) =
      fun a ↦ (boltzmannKernel τ F W s a * g a) / boltzmannNormalizer ν τ F W s := by
    ext a; simp only [boltzmannDensity_def, div_mul_eq_mul_div]
  rw [heq]
  exact (integrable_boltzmannKernel_mul ν W s hτ hF_meas hF_bdd hg_meas hg_bdd).div_const _

/-- Integrability of `a ↦ boltzmannDensity ν τ F W s a * F s a i j`. -/
theorem integrable_boltzmannDensity_mul_feature_apply [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (i : ι) (j : κ) :
    Integrable (fun a ↦ boltzmannDensity ν τ F W s a * F s a i j) (ν s) :=
  integrable_boltzmannDensity_mul ν W s hτ hF_meas hF_bdd (measurable_feature_apply hF_meas i j)
    fun a ↦ (abs_apply_le_nuclearNorm (F s a) i j).trans (hF_bdd a)

/-- Integrability of `a ↦ boltzmannDensity ν τ F W s a * frobeniusInner V (F s a)`. -/
theorem integrable_boltzmannDensity_mul_frobeniusInner [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    Integrable (fun a ↦ boltzmannDensity ν τ F W s a * frobeniusInner V (F s a)) (ν s) :=
  integrable_boltzmannDensity_mul ν W s hτ hF_meas hF_bdd
    (measurable_frobeniusInner_feature V hF_meas)
    fun a ↦ abs_frobeniusInner_feature_le V (hF_bdd a)

/-- Pairing `V` with the expected feature matrix `boltzmannExpectFeature ν τ F W s` commutes with
the expectation integral:
`\langle V, \mathbb{E}_W[F(s, A)] \rangle_{\mathrm{F}}
= \int_{\mathcal{A}} \pi_W(a \mid s) \langle V, F(s, a) \rangle_{\mathrm{F}}\,\nu_s(\mathrm{d}a)`.
-/
theorem frobeniusInner_boltzmannExpectFeature [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    frobeniusInner V (boltzmannExpectFeature ν τ F W s) =
      ∫ a, boltzmannDensity ν τ F W s a * frobeniusInner V (F s a) ∂(ν s) :=
  frobeniusInner_matrix_integral V
    (integrable_boltzmannDensity_mul_feature_apply ν W s hτ hF_meas hF_bdd)

/-- If `(ν s).real Set.univ > 0` and `(F s a).nuclearNorm ≤ B` for all `a`, then `0 ≤ B`. -/
theorem nonneg_bound_of_measureReal_univ_pos [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ν : S_state → Measure A} {B : ℝ} {F : S_state → A → Matrix ι κ ℝ} {s : S_state}
    (hν_pos : 0 < (ν s).real Set.univ) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) : 0 ≤ B := by
  have hne : (Set.univ : Set A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hν_pos
    exact lt_irrefl 0 hν_pos
  obtain ⟨a₀, -⟩ := hne
  exact (Matrix.nuclearNorm_nonneg (F s a₀)).trans (hF_bdd a₀)

/-- **Nuclear-norm Jensen bound for the expected feature matrix**:
`\lVert \mathbb{E}_W[F(s, A)] \rVert_* \le B`. -/
theorem nuclearNorm_boltzmannExpectFeature_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    (boltzmannExpectFeature ν τ F W s).nuclearNorm ≤ B := by
  have hB : 0 ≤ B := nonneg_bound_of_measureReal_univ_pos hν_pos hF_bdd
  refine nuclearNorm_le_of_forall_abs_frobeniusInner_le hB fun V ↦ ?_
  rw [frobeniusInner_boltzmannExpectFeature ν W V s hτ hF_meas hF_bdd]
  calc
    |∫ a, boltzmannDensity ν τ F W s a * frobeniusInner V (F s a) ∂(ν s)|
        ≤ ∫ a, |boltzmannDensity ν τ F W s a * frobeniusInner V (F s a)| ∂(ν s) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ a, boltzmannDensity ν τ F W s a * (B * ‖V‖) ∂(ν s) := by
        refine integral_mono
          (integrable_boltzmannDensity_mul_frobeniusInner ν W V s hτ hF_meas hF_bdd).norm
          ((integrable_boltzmannDensity ν W s hτ hF_meas hF_bdd).mul_const (B * ‖V‖)) fun a ↦ ?_
        rw [abs_mul, abs_of_nonneg (boltzmannDensity_nonneg ν τ F W s a), mul_comm B ‖V‖]
        exact mul_le_mul_of_nonneg_left (abs_frobeniusInner_feature_le V (hF_bdd a))
          (boltzmannDensity_nonneg ν τ F W s a)
    _ = (∫ a, boltzmannDensity ν τ F W s a ∂(ν s)) * (B * ‖V‖) := integral_mul_const _ _
    _ = B * ‖V‖ := by rw [integral_boltzmannDensity_eq_one ν W s hν_pos hτ hF_meas hF_bdd, one_mul]

end BoltzmannDefinitions

/-! ### 3. Parametric Differentiation Under the Integral, Log-Normalizer Gradient, and Score -/

section ScoreAndBoundedness

variable {S_state A ι κ : Type*}

/-- Closed-form Boltzmann policy score matrix
`S_W(s, a) := \tau^{-1} (F(s, a) - \mathbb{E}_W[F(s, A)])`. -/
noncomputable def boltzmannScoreFormula [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) : Matrix ι κ ℝ :=
  τ⁻¹ • (F s a - boltzmannExpectFeature ν τ F W s)

/-- Definitional expansion of `boltzmannScoreFormula`. -/
theorem boltzmannScoreFormula_def [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    boltzmannScoreFormula ν τ F W s a = τ⁻¹ • (F s a - boltzmannExpectFeature ν τ F W s) := rfl

/-- Entrywise evaluation of `boltzmannScoreFormula`. -/
@[simp, grind =] theorem boltzmannScoreFormula_apply [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) (i : ι) (j : κ) :
    boltzmannScoreFormula ν τ F W s a i j =
      τ⁻¹ * (F s a i j - boltzmannExpectFeature ν τ F W s i j) := rfl

/-- Exponential chain rule for `HasFrobeniusGradAt`: if `f` has Frobenius gradient `G` at `W`, then
`W' ↦ Real.exp (f W')` has Frobenius gradient `Real.exp (f W) • G` at `W`. -/
theorem HasFrobeniusGradAt.exp [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ} (h : HasFrobeniusGradAt f G W) :
    HasFrobeniusGradAt (fun W' ↦ Real.exp (f W')) (Real.exp (f W) • G) W := by
  classical
  rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_smul]
  exact (Real.hasStrictDerivAt_exp (f W)).hasDerivAt.comp_hasFDerivAt W h

/-- Pointwise Frobenius gradient of `W ↦ boltzmannKernel τ F W s a`:
`\nabla_W \exp(\langle W, F(s, a) \rangle_{\mathrm{F}} / \tau)
= (\mathrm{boltzmannKernel}(\tau, F, W, s, a) / \tau) \cdot F(s, a)`. -/
theorem hasFrobeniusGradAt_boltzmannKernel [Fintype ι] [Fintype κ]
    (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ) (W : Matrix ι κ ℝ) (s : S_state) (a : A) :
    HasFrobeniusGradAt (fun W' ↦ boltzmannKernel τ F W' s a)
      ((boltzmannKernel τ F W s a / τ) • F s a) W := by
  have h := ((hasFrobeniusGradAt_frobeniusInner_const (F s a) W).div_const τ).exp
  rwa [smul_smul, ← div_eq_mul_inv, ← boltzmannKernel_def] at h

/-- Master parametric differentiation theorem for weighted Boltzmann kernel integrals
`W ↦ ∫ a, boltzmannKernel τ F W s a * g a ∂(ν s)` on a finite measure space `(A, ν s)`. -/
theorem hasFrobeniusGradAt_integral_boltzmannKernel_mul [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B C : ℝ} {F : S_state → A → Matrix ι κ ℝ} {g : A → ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ a, |g a| ≤ C) :
    HasFrobeniusGradAt (fun W' ↦ ∫ a, boltzmannKernel τ F W' s a * g a ∂(ν s))
      (Matrix.of fun i j ↦ ∫ a, ((boltzmannKernel τ F W s a * g a) / τ) * F s a i j ∂(ν s)) W := by
  classical
  rw [hasFrobeniusGradAt_iff]
  let Φ : Matrix ι κ ℝ → A → ℝ := fun W' a ↦ boltzmannKernel τ F W' s a * g a
  let Φ' : Matrix ι κ ℝ → A → (Matrix ι κ ℝ →L[ℝ] ℝ) :=
    fun W' a ↦ ((boltzmannKernel τ F W' s a * g a) / τ) • frobeniusInnerCLM (F s a)
  let B' : ℝ := max B 0
  let C' : ℝ := max C 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hF_bdd' (a : A) : (F s a).nuclearNorm ≤ B' := (hF_bdd a).trans (le_max_left B 0)
  have hg_bdd' (a : A) : |g a| ≤ C' := (hg_bdd a).trans (le_max_left C 0)
  let bnd : ℝ := (Real.exp ((‖W‖ + 1) * B' / τ) * C' / τ) * B'
  have hΦ'_eq : Φ' W = ∑ i : ι, ∑ j : κ,
      fun a ↦ (((boltzmannKernel τ F W s a * g a) / τ) * F s a i j) •
        frobeniusInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext a U
    simp only [Φ', Finset.sum_apply, sum_apply, smul_apply,
      frobeniusInnerCLM_apply, smul_eq_mul, frobeniusInner_single_left, one_mul]
    rw [frobeniusInner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΦ'_meas : AEStronglyMeasurable (Φ' W) (ν s) := by
    rw [hΦ'_eq]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
    exact ((((measurable_boltzmannKernel τ F W s hF_meas).mul hg_meas).div_const τ).mul
      (measurable_feature_apply hF_meas i j)).aestronglyMeasurable.smul_const _
  have h_diff_all (a : A) (W' : Matrix ι κ ℝ) : HasFDerivAt (Φ · a) (Φ' W' a) W' := by
    have h1 : HasFDerivAt (fun Z ↦ boltzmannKernel τ F Z s a)
        ((boltzmannKernel τ F W' s a / τ) • frobeniusInnerCLM (F s a)) W' := by
      rw [← frobeniusInnerCLM_smul, ← hasFrobeniusGradAt_iff]
      exact hasFrobeniusGradAt_boltzmannKernel τ F W' s a
    have h2 := h1.mul_const (g a)
    have hclm : (g a) • ((boltzmannKernel τ F W' s a / τ) • frobeniusInnerCLM (F s a)) =
        Φ' W' a := by
      ext U; simp only [Φ', smul_apply, frobeniusInnerCLM_apply, smul_eq_mul]; ring
    rwa [hclm] at h2
  have h_bound : ∀ᵐ a ∂(ν s), ∀ W' ∈ ball W 1, ‖Φ' W' a‖ ≤ bnd := by
    filter_upwards with a W' hW'
    have hW'_norm : ‖W'‖ ≤ ‖W‖ + 1 := by
      rw [mem_ball, dist_eq_norm] at hW'; linarith [norm_sub_norm_le W' W]
    have hkern : boltzmannKernel τ F W' s a ≤ Real.exp ((‖W‖ + 1) * B' / τ) := by
      refine (boltzmannKernel_le_exp W' hτ (hF_bdd' a)).trans (Real.exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW'_norm hB'_nn) hτ.le
    dsimp [Φ', bnd]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (boltzmannKernel_nonneg τ F W' s a), abs_of_pos hτ]
    refine mul_le_mul ?_ ((norm_frobeniusInnerCLM_le (F s a)).trans (hF_bdd' a))
      (norm_nonneg _) (div_nonneg (mul_nonneg (Real.exp_pos _).le hC'_nn) hτ.le)
    exact div_le_div_of_nonneg_right
      (mul_le_mul hkern (hg_bdd' a) (abs_nonneg _) (Real.exp_pos _).le) hτ.le
  have hΦ'_int : Integrable (Φ' W) (ν s) := by
    refine (integrable_const bnd).mono' hΦ'_meas ?_
    filter_upwards [h_bound] with a ha; exact ha W (mem_ball_self zero_lt_one)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := Φ) (F' := Φ') (x₀ := W) (s := ball W 1) (bound := fun _ ↦ bnd) (μ := ν s)
    (ball_mem_nhds W zero_lt_one)
    (Filter.Eventually.of_forall fun W' ↦
      ((measurable_boltzmannKernel τ F W' s hF_meas).mul hg_meas).aestronglyMeasurable)
    (integrable_boltzmannKernel_mul ν W s hτ hF_meas hF_bdd hg_meas hg_bdd)
    hΦ'_meas h_bound (integrable_const bnd)
    (Filter.Eventually.of_forall fun a W' _ ↦ h_diff_all a W')
  have h_entry_int (i : ι) (j : κ) :
      Integrable (fun a ↦ ((boltzmannKernel τ F W s a * g a) / τ) * F s a i j) (ν s) := by
    have heq : (fun a ↦ ((boltzmannKernel τ F W s a * g a) / τ) * F s a i j) =
        fun a ↦ (boltzmannKernel τ F W s a * (g a * F s a i j)) / τ := by ext a; ring
    rw [heq]
    refine (integrable_boltzmannKernel_mul ν W s hτ hF_meas hF_bdd'
      (hg_meas.mul (measurable_feature_apply hF_meas i j)) (C := C' * B') fun a ↦ ?_).div_const τ
    change |g a * F s a i j| ≤ C' * B'
    rw [abs_mul]
    exact mul_le_mul (hg_bdd' a)
      ((abs_apply_le_nuclearNorm (F s a) i j).trans (hF_bdd' a)) (abs_nonneg _) hC'_nn
  have h_int_eq : ∫ a, Φ' W a ∂(ν s) =
      frobeniusInnerCLM
        (Matrix.of fun i j ↦ ∫ a, ((boltzmannKernel τ F W s a * g a) / τ) * F s a i j ∂(ν s)) := by
    ext U
    rw [ContinuousLinearMap.integral_apply hΦ'_int U, frobeniusInnerCLM_apply,
      frobeniusInner_comm, frobeniusInner_matrix_integral U h_entry_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    simp only [Φ', smul_apply, frobeniusInnerCLM_apply, smul_eq_mul, frobeniusInner_comm]
  rwa [h_int_eq] at hmain

/-- Frobenius matrix gradient of the Boltzmann normalizer `Z_s(W)`:
`\nabla_W Z_s(W) = (Z_s(W) / \tau) \cdot \mathbb{E}_W[F(s, A)]`. -/
theorem hasFrobeniusGradAt_boltzmannNormalizer [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    HasFrobeniusGradAt (fun W' ↦ boltzmannNormalizer ν τ F W' s)
      ((boltzmannNormalizer ν τ F W s / τ) • boltzmannExpectFeature ν τ F W s) W := by
  have h1 := hasFrobeniusGradAt_integral_boltzmannKernel_mul ν W s hτ hF_meas hF_bdd
    (g := fun _ ↦ (1 : ℝ)) (C := 1) measurable_const (fun _ ↦ by simp)
  have hZ := boltzmannNormalizer_ne_zero ν W s hν_pos hτ hF_meas hF_bdd
  have hfn : (fun W' ↦ ∫ a, boltzmannKernel τ F W' s a * (1 : ℝ) ∂(ν s)) =
      fun W' ↦ boltzmannNormalizer ν τ F W' s := by
    ext W'; simp [boltzmannNormalizer_def]
  have hmat : (Matrix.of fun i j ↦
      ∫ a, ((boltzmannKernel τ F W s a * (1 : ℝ)) / τ) * F s a i j ∂(ν s)) =
      (boltzmannNormalizer ν τ F W s / τ) • boltzmannExpectFeature ν τ F W s := by
    ext i j
    simp only [Matrix.smul_apply, boltzmannExpectFeature_apply, smul_eq_mul, Matrix.of_apply,
      mul_one, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    change (boltzmannKernel τ F W s a / τ) * F s a i j =
      (boltzmannNormalizer ν τ F W s / τ) * (boltzmannDensity ν τ F W s a * F s a i j)
    rw [boltzmannDensity_def]
    field_simp [hZ, hτ.ne']
  rwa [hfn, hmat] at h1

/-- Fréchet derivative of the Boltzmann normalizer `W' ↦ boltzmannNormalizer ν τ F W' s`. -/
theorem hasFDerivAt_boltzmannNormalizer [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    HasFDerivAt (fun W' ↦ boltzmannNormalizer ν τ F W' s)
      (frobeniusInnerCLM
        ((boltzmannNormalizer ν τ F W s / τ) • boltzmannExpectFeature ν τ F W s)) W :=
  hasFrobeniusGradAt_boltzmannNormalizer ν W s hν_pos hτ hF_meas hF_bdd

/-- **Log-normalizer gradient identity**:
`\nabla_W \log Z_s(W) = \tau^{-1} \mathbb{E}_W[F(s, A)]`. -/
theorem hasFrobeniusGradAt_log_boltzmannNormalizer [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    HasFrobeniusGradAt (fun W' ↦ Real.log (boltzmannNormalizer ν τ F W' s))
      (τ⁻¹ • boltzmannExpectFeature ν τ F W s) W := by
  have hZ := boltzmannNormalizer_ne_zero ν W s hν_pos hτ hF_meas hF_bdd
  have hlog := (hasFrobeniusGradAt_boltzmannNormalizer ν W s hν_pos hτ hF_meas hF_bdd).log hZ
  have hmat : (boltzmannNormalizer ν τ F W s)⁻¹ •
      ((boltzmannNormalizer ν τ F W s / τ) • boltzmannExpectFeature ν τ F W s) =
      τ⁻¹ • boltzmannExpectFeature ν τ F W s := by
    rw [smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hZ]
  rwa [hmat] at hlog

/-- Frobenius gradient of the log-density `W' ↦ Real.log (boltzmannDensity ν τ F W' s a)`:
`\nabla_W \log \pi_W(a \mid s) = \tau^{-1} (F(s, a) - \mathbb{E}_W[F(s, A)])`. -/
theorem hasFrobeniusGradAt_log_boltzmannDensity [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    HasFrobeniusGradAt (fun W' ↦ Real.log (boltzmannDensity ν τ F W' s a))
      (boltzmannScoreFormula ν τ F W s a) W := by
  have hkern : HasFrobeniusGradAt (fun W' ↦ Real.log (boltzmannKernel τ F W' s a))
      (τ⁻¹ • F s a) W := by
    have heq : (fun W' ↦ Real.log (boltzmannKernel τ F W' s a)) =
        fun W' ↦ frobeniusInner W' (F s a) / τ := by
      ext W'; simp [boltzmannKernel_def]
    rw [heq]; exact (hasFrobeniusGradAt_frobeniusInner_const (F s a) W).div_const τ
  have hlogZ := hasFrobeniusGradAt_log_boltzmannNormalizer ν W s hν_pos hτ hF_meas hF_bdd
  have hsub := hkern.sub hlogZ
  rw [boltzmannScoreFormula_def, smul_sub]
  refine HasFDerivAt.congr_of_eventuallyEq hsub ?_
  have hZ_cont : ContinuousAt (fun W' ↦ boltzmannNormalizer ν τ F W' s) W :=
    (hasFDerivAt_boltzmannNormalizer ν W s hν_pos hτ hF_meas hF_bdd).continuousAt
  have hZ_ne : ∀ᶠ W' in 𝓝 W, boltzmannNormalizer ν τ F W' s ≠ 0 :=
    hZ_cont.eventually_ne (boltzmannNormalizer_ne_zero ν W s hν_pos hτ hF_meas hF_bdd)
  filter_upwards [hZ_ne] with W' hW'
  exact Real.log_div (boltzmannKernel_ne_zero τ F W' s a) hW'

/-- **Boltzmann policy score formula**:
`policyScore (boltzmannDensity ν τ F) W s a = boltzmannScoreFormula ν τ F W s a`. -/
theorem policyScore_boltzmannDensity [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    policyScore (boltzmannDensity ν τ F) W s a = boltzmannScoreFormula ν τ F W s a :=
  (hasFrobeniusGradAt_log_boltzmannDensity ν W s a hν_pos hτ hF_meas hF_bdd).policyScore_eq

/-- Uniform nuclear-norm score bound constant `R_\pi := 2 B / \tau` for a Boltzmann policy with
nuclear-norm feature bound `B` and temperature `τ`. -/
noncomputable def boltzmannRadius (B τ : ℝ) : ℝ := 2 * B / τ

/-- Definitional expansion of `boltzmannRadius`. -/
theorem boltzmannRadius_def (B τ : ℝ) : boltzmannRadius B τ = 2 * B / τ := rfl

/-- Nonnegativity of `boltzmannRadius B τ` for `0 ≤ B` and `0 < τ`. -/
theorem boltzmannRadius_nonneg {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) :
    0 ≤ boltzmannRadius B τ := div_nonneg (mul_nonneg zero_le_two hB) hτ.le

/-- Global nuclear-to-operator score Lipschitz constant `L_\pi := B^2 / \tau^2` for a Boltzmann
policy with nuclear-norm feature bound `B` and temperature `τ`. -/
noncomputable def boltzmannLipschitzConst (B τ : ℝ) : ℝ := B ^ 2 / τ ^ 2

/-- Definitional expansion of `boltzmannLipschitzConst`. -/
theorem boltzmannLipschitzConst_def (B τ : ℝ) : boltzmannLipschitzConst B τ = B ^ 2 / τ ^ 2 := rfl

/-- Nonnegativity of `boltzmannLipschitzConst B τ`. -/
theorem boltzmannLipschitzConst_nonneg (B τ : ℝ) : 0 ≤ boltzmannLipschitzConst B τ :=
  div_nonneg (sq_nonneg B) (sq_nonneg τ)

/-- Triangle-inequality and Jensen bound on the centered feature matrix:
`\lVert F(s, a) - \mathbb{E}_W[F(s, A)] \rVert_* \le 2 B`. -/
theorem nuclearNorm_sub_boltzmannExpectFeature_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    (F s a - boltzmannExpectFeature ν τ F W s).nuclearNorm ≤ 2 * B := by
  calc
    (F s a - boltzmannExpectFeature ν τ F W s).nuclearNorm
        = (F s a + -boltzmannExpectFeature ν τ F W s).nuclearNorm := by rw [sub_eq_add_neg]
    _ ≤ (F s a).nuclearNorm + (-boltzmannExpectFeature ν τ F W s).nuclearNorm :=
          Matrix.nuclearNorm_add_le _ _
    _ = (F s a).nuclearNorm + (boltzmannExpectFeature ν τ F W s).nuclearNorm := by
          rw [Matrix.nuclearNorm_neg]
    _ ≤ B + B := add_le_add (hF_bdd a)
          (nuclearNorm_boltzmannExpectFeature_le ν W s hν_pos hτ hF_meas hF_bdd)
    _ = 2 * B := by ring

/-- **Uniform nuclear-norm bound on `boltzmannScoreFormula`**:
`\lVert S_W(s, a) \rVert_* \le 2 B / \tau = \mathrm{boltzmannRadius}(B, \tau)`. -/
theorem nuclearNorm_boltzmannScore_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    (boltzmannScoreFormula ν τ F W s a).nuclearNorm ≤ boltzmannRadius B τ := by
  rw [boltzmannScoreFormula_def, Matrix.nuclearNorm_smul, abs_inv, abs_of_pos hτ,
    boltzmannRadius_def, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (nuclearNorm_sub_boltzmannExpectFeature_le ν W s a hν_pos hτ hF_meas hF_bdd)
    (inv_nonneg.mpr hτ.le)

/-- **Uniform nuclear-norm bound on `policyScore (boltzmannDensity ν τ F)`**:
`\lVert \nabla_W \log \pi_W(a \mid s) \rVert_* \le \mathrm{boltzmannRadius}(B, \tau)`. -/
theorem nuclearNorm_policyScore_boltzmann_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    (policyScore (boltzmannDensity ν τ F) W s a).nuclearNorm ≤ boltzmannRadius B τ := by
  rw [policyScore_boltzmannDensity ν W s a hν_pos hτ hF_meas hF_bdd]
  exact nuclearNorm_boltzmannScore_le ν W s a hν_pos hτ hF_meas hF_bdd

/-- Uniform score bound `HasUniformScoreBound` for `policyScore (boltzmannDensity ν τ F)` over
`Set.univ` with radius `boltzmannRadius B τ = 2 * B / τ`. -/
theorem hasUniformScoreBound_boltzmann [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, (F s a).nuclearNorm ≤ B) :
    HasUniformScoreBound (policyScore (boltzmannDensity ν τ F)) Set.univ
      (boltzmannRadius B τ) :=
  fun W s a _ ↦
    nuclearNorm_policyScore_boltzmann_le ν W s a (hν_pos s) hτ (hF_meas s) (hF_bdd s)

end ScoreAndBoundedness

end Papers.arxiv_2610_15690
