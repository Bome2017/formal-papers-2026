module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2605_26547.Assumptions

/-!
# Stochastic Zeroth-Order Algorithm, Oracle Assumptions, and Filtrations

Algorithm 1, the same-sample two-point stochastic gradient estimator,
stochastic smoothness, unbiasedness, and conditional sub-Gaussian noise assumptions, together with
the step-level filtrations (`\mathcal{F}_t^-`, `\mathcal{F}_t^u`, `\mathcal{F}_t^+`), adaptedness,
and conditional independence properties.

## Main declarations

* `Papers.arxiv_2605_26547.twoPointStochGradEst`,
  `Papers.arxiv_2605_26547.zoStochStepsize`,
  `Papers.arxiv_2605_26547.zoStochStep`,
  `Papers.arxiv_2605_26547.zoStochIter`,
  `Papers.arxiv_2605_26547.zoStochNoise`,
  `Papers.arxiv_2605_26547.zoStochGradRem`,
  `Papers.arxiv_2605_26547.zoStochBias`,
  `Papers.arxiv_2605_26547.zoUnitDir`,
  `Papers.arxiv_2605_26547.zoDirProj`.
* `Papers.arxiv_2605_26547.HasStochasticSmoothness`,
  `Papers.arxiv_2605_26547.HasUnbiasedStochasticGrad`,
  `Papers.arxiv_2605_26547.HasCondSubGaussianNoise`.
* `Papers.arxiv_2605_26547.zoPreDirFiltration`,
  `Papers.arxiv_2605_26547.zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.zoPostStepFiltration`,
  `Papers.arxiv_2605_26547.stronglyAdapted_zoStochIter`,
  `Papers.arxiv_2605_26547.iIndep_sum_elim_of_iIndepFun_pair`,
  `Papers.arxiv_2605_26547.indep_zoPreDirFiltration_u`,
  `Papers.arxiv_2605_26547.indep_zoPostDirFiltration_xi`.

## Source correspondence

* `\label{alg:SA_1}`, `\eqref{eq:sg}`, `\eqref{eq:update_1}`:
  `Papers.arxiv_2605_26547.twoPointStochGradEst`,
  `Papers.arxiv_2605_26547.zoStochStepsize`,
  `Papers.arxiv_2605_26547.zoStochStep`,
  `Papers.arxiv_2605_26547.zoStochIter`,
  `Papers.arxiv_2605_26547.zoUnitDir`,
  `Papers.arxiv_2605_26547.zoDirProj`.
* `\label{ass:est}`, `\eqref{eq:subg_noise_assumption}`:
  `Papers.arxiv_2605_26547.zoStochNoise`,
  `Papers.arxiv_2605_26547.HasStochasticSmoothness`,
  `Papers.arxiv_2605_26547.HasUnbiasedStochasticGrad`,
  `Papers.arxiv_2605_26547.HasCondSubGaussianNoise`.
* `\label{prop:algorithm_conditional_subg}` (filtrations and independence) and
  `\eqref{eq:def}` (`\beta_t`, `\Delta_{\alpha,t}`):
  `Papers.arxiv_2605_26547.zoPreDirFiltration`,
  `Papers.arxiv_2605_26547.zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.zoPostStepFiltration`,
  `Papers.arxiv_2605_26547.zoStochGradRem`,
  `Papers.arxiv_2605_26547.zoStochBias`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

/-! ### Algorithm 1 and Two-Point Stochastic Estimator -/

section Algorithm

/-- Same-sample two-point stochastic zeroth-order gradient estimator
`((F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α)) • u`. -/
def twoPointStochGradEst {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) : EuclideanSpace ℝ (Fin d) :=
  ((F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α)) • u

/-- Evaluation formula for `Papers.arxiv_2605_26547.twoPointStochGradEst`. -/
theorem twoPointStochGradEst_apply {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (α : ℝ) (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    twoPointStochGradEst F α x u ξ = ((F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α)) • u := by
  rfl

@[simp]
theorem twoPointStochGradEst_zero_dir {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    twoPointStochGradEst F α x 0 ξ = 0 := by
  simp [twoPointStochGradEst_apply]

/-- Norm-normalized stochastic stepsize `4 * d / (μ * (t + T₀) * ‖u‖ ^ 2)`. When `u = 0`, Lean's
division by zero returns `0`, matching the null-event convention leaving `x_t` unchanged. -/
def zoStochStepsize {d : ℕ} (μ T₀ : ℝ) (t : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * (d : ℝ) / (μ * ((t : ℝ) + T₀) * ‖u‖ ^ 2)

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoStochStepsize`. -/
theorem zoStochStepsize_apply {d : ℕ} (μ T₀ : ℝ) (t : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    zoStochStepsize μ T₀ t u = 4 * (d : ℝ) / (μ * ((t : ℝ) + T₀) * ‖u‖ ^ 2) := by
  rfl

@[simp]
theorem zoStochStepsize_zero {d : ℕ} (μ T₀ : ℝ) (t : ℕ) :
    zoStochStepsize μ T₀ t (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [zoStochStepsize_apply]

/-- Nonnegativity of `zoStochStepsize μ T₀ t u` when `0 ≤ μ` and `0 ≤ T₀`. -/
theorem zoStochStepsize_nonneg {d : ℕ} {μ T₀ : ℝ} (hμ : 0 ≤ μ) (hT₀ : 0 ≤ T₀) (t : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ zoStochStepsize μ T₀ t u := by
  rw [zoStochStepsize_apply]
  positivity

/-- Deterministic normalization identity
`zoStochStepsize μ T₀ t u * ‖u‖ ^ 2 = 4 * d / (μ * (t + T₀))` whenever `u ≠ 0`. -/
theorem zoStochStepsize_mul_norm_sq {d : ℕ} (μ T₀ : ℝ) (t : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    zoStochStepsize μ T₀ t u * ‖u‖ ^ 2 = 4 * (d : ℝ) / (μ * ((t : ℝ) + T₀)) := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [zoStochStepsize_apply]
  field_simp [hu2]

/-- Stability upper bound `zoStochStepsize μ T₀ t u ≤ 1 / (8 * L * ‖u‖ ^ 2)` for `0 < μ`,
`0 < L`, `T₀ = 32 * d * L / μ`, and `u ≠ 0`. -/
theorem zoStochStepsize_le_inv_eight_L {d : ℕ} {μ L T₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hT₀ : T₀ = 32 * (d : ℝ) * L / μ) (t : ℕ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    zoStochStepsize μ T₀ t u ≤ 1 / (8 * L * ‖u‖ ^ 2) := by
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [zoStochStepsize_apply, hT₀]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    positivity
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hden : 32 * (d : ℝ) * L * ‖u‖ ^ 2 ≤ μ * ((t : ℝ) + 32 * (d : ℝ) * L / μ) * ‖u‖ ^ 2 := by
      have ht : 32 * (d : ℝ) * L ≤ μ * ((t : ℝ) + 32 * (d : ℝ) * L / μ) := by
        have hmul : μ * (32 * (d : ℝ) * L / μ) = 32 * (d : ℝ) * L := mul_div_cancel₀ _ hμ.ne'
        nlinarith [show (0 : ℝ) ≤ μ * (t : ℝ) by positivity]
      exact mul_le_mul_of_nonneg_right ht hu2.le
    calc
      4 * (d : ℝ) / (μ * ((t : ℝ) + 32 * (d : ℝ) * L / μ) * ‖u‖ ^ 2)
          ≤ 4 * (d : ℝ) / (32 * (d : ℝ) * L * ‖u‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 1 / (8 * L * ‖u‖ ^ 2) := by
        field_simp [hdpos.ne', hL.ne', hu2.ne']
        ring

/-- Single update step of Algorithm 1:
`x - zoStochStepsize μ T₀ t u • twoPointStochGradEst F α x u ξ`. -/
def zoStochStep {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ)
    (t : ℕ) (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) : EuclideanSpace ℝ (Fin d) :=
  x - zoStochStepsize μ T₀ t u • twoPointStochGradEst F α x u ξ

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoStochStep`. -/
theorem zoStochStep_apply {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ)
    (t : ℕ) (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    zoStochStep F μ T₀ α t x u ξ =
      x - zoStochStepsize μ T₀ t u • twoPointStochGradEst F α x u ξ := by
  rfl

@[simp]
theorem zoStochStep_zero_dir {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ T₀ α : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    zoStochStep F μ T₀ α t x 0 ξ = x := by
  simp [zoStochStep_apply]

/-- Iterate sequence `x_t` generated by Algorithm 1 from initial point `x₀`, Gaussian directions
`u`, and oracle samples `ξ`. -/
def zoStochIter {Ω Ξ : Type*} {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦ zoStochStep F μ T₀ α t (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) (ξ t ω)

@[simp, grind =]
theorem zoStochIter_zero {Ω Ξ : Type*} {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) :
    zoStochIter F μ T₀ α x₀ u ξ 0 = fun _ ↦ x₀ := by
  rfl

@[simp, grind =]
theorem zoStochIter_succ {Ω Ξ : Type*} {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    zoStochIter F μ T₀ α x₀ u ξ (t + 1) =
      fun ω ↦ zoStochStep F μ T₀ α t (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) (ξ t ω) := by
  rfl

/-- Stochastic gradient noise `e(x; ξ) = gradient f x - gradient (fun y ↦ F y ξ) x`. -/
def zoStochNoise {d : ℕ} {Ξ : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  gradient f x - gradient (fun y ↦ F y ξ) x

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoStochNoise`. -/
theorem zoStochNoise_apply {d : ℕ} {Ξ : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    zoStochNoise f F x ξ = gradient f x - gradient (fun y ↦ F y ξ) x := by
  rfl

/-- Stochastic finite-difference bias coefficient
`β = (F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α) - ⟪gradient (fun y ↦ F y ξ) x, u⟫_ℝ`. -/
def zoStochGradRem {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) : ℝ :=
  (F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α) - ⟪gradient (fun y ↦ F y ξ) x, u⟫_ℝ

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoStochGradRem`. -/
theorem zoStochGradRem_apply {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    zoStochGradRem F α x u ξ =
      (F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α) - ⟪gradient (fun y ↦ F y ξ) x, u⟫_ℝ := by
  rfl

/-- Decomposition of the two-point stochastic estimator into directional stochastic gradient
projection plus finite-difference remainder. -/
theorem twoPointStochGradEst_eq_decomp {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    twoPointStochGradEst F α x u ξ =
      ⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ • u + zoStochGradRem F α x u ξ • u := by
  have hquot : (F (x + α • u) ξ - F (x - α • u) ξ) / (2 * α) =
      ⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ + zoStochGradRem F α x u ξ := by
    rw [zoStochGradRem_apply, real_inner_comm u]
    ring
  rw [twoPointStochGradEst_apply, hquot, add_smul]

/-- Smoothness bound `|zoStochGradRem F α x u ξ| ≤ L * α / 2 * ‖u‖ ^ 2` when `F (·; ξ)` is
`L`-smooth (`0 ≤ L`) and `0 < α`. -/
theorem abs_zoStochGradRem_le {d : ℕ} {Ξ : Type*} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L α : ℝ} (hL : 0 ≤ L) (hα : 0 < α) {ξ : Ξ}
    (hFξ : HasLipschitzGradient L (fun y ↦ F y ξ)) (x u : EuclideanSpace ℝ (Fin d)) :
    |zoStochGradRem F α x u ξ| ≤ L * α / 2 * ‖u‖ ^ 2 := by
  have htay : zoStochGradRem F α x u ξ =
      ((F (x + α • u) ξ - F x ξ - ⟪gradient (fun y ↦ F y ξ) x, (x + α • u) - x⟫_ℝ) -
        (F (x - α • u) ξ - F x ξ - ⟪gradient (fun y ↦ F y ξ) x, (x - α • u) - x⟫_ℝ)) /
        (2 * α) := by
    rw [zoStochGradRem_apply, add_sub_cancel_left, sub_sub_cancel_left, inner_neg_right,
      real_inner_smul_right]
    field_simp [hα.ne']
    ring
  rw [htay, abs_div, abs_of_pos (by positivity : 0 < 2 * α)]
  have h1 := hFξ.abs_sub_sub_inner_gradient_le hL x (x + α • u)
  have h2 := hFξ.abs_sub_sub_inner_gradient_le hL x (x - α • u)
  have hn1 : ‖(x + α • u) - x‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  have hn2 : ‖(x - α • u) - x‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  rw [hn1] at h1
  rw [hn2] at h2
  have htri := (abs_sub _ _).trans (add_le_add h1 h2)
  rw [div_le_iff₀ (by positivity : 0 < 2 * α)]
  linarith

/-- Per-step finite-difference bias term
`Δ_{α,t} = η * β ^ 2 / 2 + L * η ^ 2 * β ^ 2 * ‖u‖ ^ 2`. -/
def zoStochBias {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (L α η : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) : ℝ :=
  η * zoStochGradRem F α x u ξ ^ 2 / 2 + L * η ^ 2 * zoStochGradRem F α x u ξ ^ 2 * ‖u‖ ^ 2

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoStochBias`. -/
theorem zoStochBias_apply {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (L α η : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    zoStochBias F L α η x u ξ =
      η * zoStochGradRem F α x u ξ ^ 2 / 2 +
        L * η ^ 2 * zoStochGradRem F α x u ξ ^ 2 * ‖u‖ ^ 2 := by
  rfl

/-- Nonnegativity of `zoStochBias F L α η x u ξ` for `0 ≤ L` and `0 ≤ η`. -/
theorem zoStochBias_nonneg {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (α : ℝ) {η : ℝ} (hη : 0 ≤ η) (x u : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    0 ≤ zoStochBias F L α η x u ξ := by
  rw [zoStochBias_apply]
  positivity

/-- Normalized gradient direction `‖gradient f x‖⁻¹ • gradient f x` when `gradient f x ≠ 0`,
falling back to `a` when `gradient f x = 0`. -/
def zoUnitDir {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if gradient f x ≠ 0 then ‖gradient f x‖⁻¹ • gradient f x else a

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoUnitDir`. -/
theorem zoUnitDir_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) :
    zoUnitDir f x a = if gradient f x ≠ 0 then ‖gradient f x‖⁻¹ • gradient f x else a := by
  rfl

/-- If `‖a‖ = 1`, then `zoUnitDir f x a` is a unit vector. -/
theorem norm_zoUnitDir {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) :
    ‖zoUnitDir f x a‖ = 1 := by
  rw [zoUnitDir_apply]
  split_ifs with hg
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  · exact ha

/-- Normalized squared directional alignment `ζ`:
`(⟪u, gradient f x⟫_ℝ / (‖u‖ * ‖gradient f x‖)) ^ 2` when `gradient f x ≠ 0`, and
`⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2` when `gradient f x = 0`. -/
def zoDirProj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if gradient f x ≠ 0 then
    (⟪u, gradient f x⟫_ℝ / (‖u‖ * ‖gradient f x‖)) ^ 2
  else
    ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoDirProj`. -/
theorem zoDirProj_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u a : EuclideanSpace ℝ (Fin d)) :
    zoDirProj f x u a =
      if gradient f x ≠ 0 then
        (⟪u, gradient f x⟫_ℝ / (‖u‖ * ‖gradient f x‖)) ^ 2
      else
        ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  rfl

/-- Representation of `zoDirProj` as `⟪u, zoUnitDir f x a⟫_ℝ ^ 2 / ‖u‖ ^ 2`. -/
theorem zoDirProj_eq_sq_inner_zoUnitDir {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u a : EuclideanSpace ℝ (Fin d)) :
    zoDirProj f x u a = ⟪u, zoUnitDir f x a⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  rw [zoDirProj_apply, zoUnitDir_apply]
  split_ifs with hg
  · rw [real_inner_smul_right, div_pow, mul_pow]
    ring
  · rfl

/-- When `gradient f x ≠ 0`, `zoDirProj f x u a` equals
`⟪u, gradient f x⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖gradient f x‖ ^ 2)`. -/
theorem zoDirProj_eq_of_gradient_ne_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : gradient f x ≠ 0) (u a : EuclideanSpace ℝ (Fin d)) :
    zoDirProj f x u a = ⟪u, gradient f x⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖gradient f x‖ ^ 2) := by
  rw [zoDirProj_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hg)), div_pow, mul_pow]

/-- Nonnegativity `0 ≤ zoDirProj f x u a`. -/
theorem zoDirProj_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u a : EuclideanSpace ℝ (Fin d)) :
    0 ≤ zoDirProj f x u a := by
  rw [zoDirProj_eq_sq_inner_zoUnitDir]
  positivity

/-- Upper bound `zoDirProj f x u a ≤ 1` when `‖a‖ = 1`. -/
theorem zoDirProj_le_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) :
    zoDirProj f x u a ≤ 1 := by
  rw [zoDirProj_eq_sq_inner_zoUnitDir]
  by_cases hu : u = 0
  · simp [hu]
  · have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [div_le_one hu2]
    have hcs := abs_real_inner_le_norm u (zoUnitDir f x a)
    rw [norm_zoUnitDir f x ha, mul_one] at hcs
    have hsq : |⟪u, zoUnitDir f x a⟫_ℝ| ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪u, zoUnitDir f x a⟫_ℝ, norm_nonneg u]
    simpa [sq_abs] using hsq

end Algorithm

/-! ### Stochastic Oracle Assumptions -/

section StochasticAssumptions

/-- Almost-sure `L`-smoothness of the stochastic objective `F (·; ξ)` under oracle measure `ν`. -/
def HasStochasticSmoothness {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) (L : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) : Prop :=
  ∀ᵐ ξ ∂ν, HasLipschitzGradient L (fun x ↦ F x ξ)

/-- Characterization of `Papers.arxiv_2605_26547.HasStochasticSmoothness`. -/
theorem hasStochasticSmoothness_iff {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} :
    HasStochasticSmoothness ν L F ↔ ∀ᵐ ξ ∂ν, HasLipschitzGradient L (fun x ↦ F x ξ) := by
  rfl

/-- Unbiasedness of the stochastic gradient `gradient (fun y ↦ F y ξ) x` under oracle measure
`ν`. -/
def HasUnbiasedStochasticGrad {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d),
    Integrable (fun ξ ↦ gradient (fun y ↦ F y ξ) x) ν ∧
      ∫ ξ, gradient (fun y ↦ F y ξ) x ∂ν = gradient f x

/-- Characterization of `Papers.arxiv_2605_26547.HasUnbiasedStochasticGrad`. -/
theorem hasUnbiasedStochasticGrad_iff {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} :
    HasUnbiasedStochasticGrad ν f F ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        Integrable (fun ξ ↦ gradient (fun y ↦ F y ξ) x) ν ∧
          ∫ ξ, gradient (fun y ↦ F y ξ) x ∂ν = gradient f x := by
  rfl

/-- Integrability of the stochastic gradient at `x` under `HasUnbiasedStochasticGrad`. -/
theorem HasUnbiasedStochasticGrad.integrable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (h : HasUnbiasedStochasticGrad ν f F) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ gradient (fun y ↦ F y ξ) x) ν :=
  (h x).1

/-- Expectation identity for the stochastic gradient at `x` under `HasUnbiasedStochasticGrad`. -/
theorem HasUnbiasedStochasticGrad.integral_eq {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (h : HasUnbiasedStochasticGrad ν f F) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, gradient (fun y ↦ F y ξ) x ∂ν = gradient f x :=
  (h x).2

/-- Under `HasUnbiasedStochasticGrad` and `[IsProbabilityMeasure ν]`, `zoStochNoise f F x` is
integrable. -/
theorem HasUnbiasedStochasticGrad.integrable_zoStochNoise {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (h : HasUnbiasedStochasticGrad ν f F)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (zoStochNoise f F x) ν := by
  have heq : zoStochNoise f F x =
      (fun _ : Ξ ↦ gradient f x) - fun ξ ↦ gradient (fun y ↦ F y ξ) x :=
    funext fun ξ ↦ zoStochNoise_apply f F x ξ
  rw [heq]
  exact (integrable_const (gradient f x)).sub (h.integrable x)

/-- Under a probability measure `ν`, unbiasedness implies `∫ ξ, zoStochNoise f F x ξ ∂ν = 0`. -/
theorem HasUnbiasedStochasticGrad.integral_zoStochNoise {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (h : HasUnbiasedStochasticGrad ν f F)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, zoStochNoise f F x ξ ∂ν = 0 := by
  simp only [zoStochNoise_apply]
  rw [integral_sub (integrable_const (gradient f x)) (h.integrable x), integral_const,
    probReal_univ, one_smul, h.integral_eq x, sub_self]

/-- Conditional sub-Gaussian stochastic-gradient noise assumption (`\label{ass:SubG}`,
`\eqref{eq:subg_noise_assumption}`). -/
def HasCondSubGaussianNoise {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) : Prop :=
  0 < σ ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ∀ lam : ℝ, 0 < lam → lam < σ⁻¹ ^ 2 →
      Integrable (fun ξ ↦ Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2)) ν ∧
        ∫ ξ, Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2) ∂ν ≤ Real.exp (lam * σ ^ 2)

/-- Characterization of `Papers.arxiv_2605_26547.HasCondSubGaussianNoise`. -/
theorem hasCondSubGaussianNoise_iff {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} :
    HasCondSubGaussianNoise ν σ f F ↔
      0 < σ ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ∀ lam : ℝ, 0 < lam → lam < σ⁻¹ ^ 2 →
          Integrable (fun ξ ↦ Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2)) ν ∧
            ∫ ξ, Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2) ∂ν ≤ Real.exp (lam * σ ^ 2) := by
  rfl

/-- Strict positivity `0 < σ` extracted from `HasCondSubGaussianNoise`. -/
theorem HasCondSubGaussianNoise.sigma_pos {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (h : HasCondSubGaussianNoise ν σ f F) :
    0 < σ :=
  h.1

/-- Integrability of `ξ ↦ Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2)` for `0 < lam < σ⁻¹ ^ 2`. -/
theorem HasCondSubGaussianNoise.integrable_exp {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (h : HasCondSubGaussianNoise ν σ f F)
    (x : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    Integrable (fun ξ ↦ Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2)) ν :=
  (h.2 x lam hlam0 hlam1).1

/-- Exponential-moment bound
`∫ ξ, Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2) ∂ν ≤ Real.exp (lam * σ ^ 2)`
for `0 < lam < σ⁻¹ ^ 2`. -/
theorem HasCondSubGaussianNoise.integral_exp_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (h : HasCondSubGaussianNoise ν σ f F)
    (x : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    ∫ ξ, Real.exp (lam * ‖zoStochNoise f F x ξ‖ ^ 2) ∂ν ≤ Real.exp (lam * σ ^ 2) :=
  (h.2 x lam hlam0 hlam1).2

end StochasticAssumptions

/-! ### Filtrations, Adaptedness, and Independence along Algorithm 1 -/

section FiltrationsAndIndependence

/-- Pre-direction filtration `ℱ_t^-` immediately before sampling `u_t`:
`zoPreDirFiltration u ξ 0 = ⊥` and
`zoPreDirFiltration u ξ (t + 1) = (⨆ s ≤ t, comap (u s) ⊔ comap (ξ s)) ⊓ mΩ`. -/
def zoPreDirFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) :
    MeasureTheory.Filtration ℕ mΩ where
  seq
    | 0 => ⊥
    | t + 1 =>
      (⨆ s ≤ t, MeasurableSpace.comap (u s) inferInstance ⊔
        MeasurableSpace.comap (ξ s) inferInstance) ⊓ mΩ
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | _ + 1 => inf_le_inf_right mΩ (biSup_mono fun _ hs ↦ Nat.le_succ_of_le hs)
  le'
    | 0 => bot_le
    | _ + 1 => inf_le_right

@[simp]
theorem zoPreDirFiltration_zero {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) :
    zoPreDirFiltration u ξ 0 = ⊥ := by
  rfl

/-- Characterization of `zoPreDirFiltration u ξ (t + 1)`. -/
theorem zoPreDirFiltration_succ {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    zoPreDirFiltration u ξ (t + 1) =
      (⨆ s ≤ t, MeasurableSpace.comap (u s) inferInstance ⊔
        MeasurableSpace.comap (ξ s) inferInstance) ⊓ mΩ := by
  rfl

/-- Post-direction filtration `ℱ_t^u := ℱ_t^- ⊔ (comap (u t) ⊓ mΩ)` after sampling `u_t` and before
sampling `ξ_t`. -/
def zoPostDirFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) :
    MeasureTheory.Filtration ℕ mΩ where
  seq t := zoPreDirFiltration u ξ t ⊔ (MeasurableSpace.comap (u t) inferInstance ⊓ mΩ)
  mono' := monotone_nat_of_le_succ fun t ↦ by
    refine sup_le ?_ ?_
    · exact ((zoPreDirFiltration u ξ).mono (Nat.le_succ t)).trans le_sup_left
    · refine le_trans ?_ le_sup_left
      rw [zoPreDirFiltration_succ]
      exact inf_le_inf_right mΩ (le_iSup₂_of_le t le_rfl le_sup_left)
  le' t := sup_le ((zoPreDirFiltration u ξ).le t) inf_le_right

/-- Evaluation formula for `Papers.arxiv_2605_26547.zoPostDirFiltration`. -/
theorem zoPostDirFiltration_apply {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    zoPostDirFiltration u ξ t =
      zoPreDirFiltration u ξ t ⊔ (MeasurableSpace.comap (u t) inferInstance ⊓ mΩ) := by
  rfl

/-- Post-step filtration `ℱ_t^+ := ℱ_{t+1}^-` after sampling `ξ_t` and updating to `x_{t+1}`. -/
def zoPostStepFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) :
    MeasureTheory.Filtration ℕ mΩ where
  seq t := zoPreDirFiltration u ξ (t + 1)
  mono' _ _ h := (zoPreDirFiltration u ξ).mono (Nat.succ_le_succ h)
  le' t := (zoPreDirFiltration u ξ).le (t + 1)

/-- Identification `zoPostStepFiltration u ξ t = zoPreDirFiltration u ξ (t + 1)`. -/
theorem zoPostStepFiltration_apply {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    zoPostStepFiltration u ξ t = zoPreDirFiltration u ξ (t + 1) := by
  rfl

/-- `ℱ_t^- ≤ ℱ_t^u`. -/
theorem zoPreDirFiltration_le_zoPostDirFiltration {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (t : ℕ) :
    zoPreDirFiltration u ξ t ≤ zoPostDirFiltration u ξ t :=
  le_sup_left

/-- `ℱ_t^u ≤ ℱ_t^+`. -/
theorem zoPostDirFiltration_le_zoPostStepFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (t : ℕ) :
    zoPostDirFiltration u ξ t ≤ zoPostStepFiltration u ξ t := by
  rw [zoPostDirFiltration_apply, zoPostStepFiltration_apply]
  refine sup_le ((zoPreDirFiltration u ξ).mono (Nat.le_succ t)) ?_
  rw [zoPreDirFiltration_succ]
  exact inf_le_inf_right mΩ (le_iSup₂_of_le t le_rfl le_sup_left)

/-- `ℱ_t^- ≤ ℱ_t^+`. -/
theorem zoPreDirFiltration_le_zoPostStepFiltration {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (t : ℕ) :
    zoPreDirFiltration u ξ t ≤ zoPostStepFiltration u ξ t :=
  (zoPreDirFiltration_le_zoPostDirFiltration u ξ t).trans
    (zoPostDirFiltration_le_zoPostStepFiltration u ξ t)

/-- `u t` is measurable with respect to `zoPostDirFiltration u ξ t` (`ℱ_t^u`). -/
theorem measurable_u_zoPostDirFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ s, Measurable (u s)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[zoPostDirFiltration u ξ t] (u t) := by
  rw [measurable_iff_comap_le, zoPostDirFiltration_apply]
  exact le_sup_of_le_right (le_inf le_rfl (hu t).comap_le)

/-- `u t` is strongly measurable with respect to `zoPostDirFiltration u ξ t` (`ℱ_t^u`). -/
theorem stronglyMeasurable_u_zoPostDirFiltration {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ s, Measurable (u s)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    StronglyMeasurable[zoPostDirFiltration u ξ t] (u t) :=
  (measurable_u_zoPostDirFiltration hu ξ t).stronglyMeasurable

/-- `ξ t` is measurable with respect to `zoPostStepFiltration u ξ t` (`ℱ_t^+`). -/
theorem measurable_xi_zoPostStepFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ s, Measurable (ξ s)) (t : ℕ) :
    Measurable[zoPostStepFiltration u ξ t] (ξ t) := by
  rw [measurable_iff_comap_le, zoPostStepFiltration_apply, zoPreDirFiltration_succ]
  exact le_inf (le_iSup₂_of_le t le_rfl le_sup_right) (hξ t).comap_le

private lemma measurable_zoStochStep_uncurry {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : Measurable (Function.uncurry F))
    (μ T₀ α : ℝ) (t : ℕ) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      zoStochStep F μ T₀ α t p.1.1 p.1.2 p.2) := by
  have hx : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      p.1.1) := measurable_fst.comp measurable_fst
  have hu : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      p.1.2) := measurable_snd.comp measurable_fst
  have hξ : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      p.2) := measurable_snd
  have hη : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      zoStochStepsize μ T₀ t p.1.2) := by
    simp only [zoStochStepsize_apply]
    exact measurable_const.div (measurable_const.mul (hu.norm.pow_const 2))
  have hpos : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      F (p.1.1 + α • p.1.2) p.2) :=
    hF.comp ((hx.add (hu.const_smul α)).prodMk hξ)
  have hneg : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      F (p.1.1 - α • p.1.2) p.2) :=
    hF.comp ((hx.sub (hu.const_smul α)).prodMk hξ)
  have hdiff : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      (F (p.1.1 + α • p.1.2) p.2 - F (p.1.1 - α • p.1.2) p.2) / (2 * α)) :=
    (hpos.sub hneg).div measurable_const
  exact hx.sub (hη.smul (hdiff.smul hu))

/-- The Algorithm 1 iterate sequence `zoStochIter F μ T₀ α x₀ u ξ` is strongly adapted to
`zoPreDirFiltration u ξ` (`x_t` is `ℱ_t^-`-strongly measurable at every step `t`). -/
theorem stronglyAdapted_zoStochIter {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hF : Measurable (Function.uncurry F)) (hu : ∀ s, Measurable (u s))
    (hξ : ∀ s, Measurable (ξ s)) :
    MeasureTheory.StronglyAdapted (zoPreDirFiltration u ξ)
      (zoStochIter F μ T₀ α x₀ u ξ) := by
  intro t
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have ih' : Measurable[zoPreDirFiltration u ξ (t + 1)] (zoStochIter F μ T₀ α x₀ u ξ t) :=
      (ih.mono ((zoPreDirFiltration u ξ).mono (Nat.le_succ t))).measurable
    have hut : Measurable[zoPreDirFiltration u ξ (t + 1)] (u t) :=
      (measurable_u_zoPostDirFiltration hu ξ t).mono
        (zoPostDirFiltration_le_zoPostStepFiltration u ξ t) le_rfl
    have hξt : Measurable[zoPreDirFiltration u ξ (t + 1)] (ξ t) :=
      measurable_xi_zoPostStepFiltration u hξ t
    have htriple : Measurable[zoPreDirFiltration u ξ (t + 1)]
        (fun ω ↦ ((zoStochIter F μ T₀ α x₀ u ξ t ω, u t ω), ξ t ω)) :=
      (ih'.prodMk hut).prodMk hξt
    exact ((measurable_zoStochStep_uncurry hF μ T₀ α t).comp htriple).stronglyMeasurable

/-- Along Algorithm 1, `ω ↦ gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω)` is strongly measurable
with respect to `zoPreDirFiltration u ξ t` (`ℱ_t^-`). -/
theorem stronglyMeasurable_gradient_zoStochIter {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} (hL : 0 ≤ L)
    (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) (t : ℕ) :
    StronglyMeasurable[zoPreDirFiltration u ξ t]
      (fun ω ↦ gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω)) :=
  (hf.continuous_gradient hL).comp_stronglyMeasurable
    (stronglyAdapted_zoStochIter hF hu hξ t)

private lemma measurable_zoUnitDir_uncurry {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if p.1 ≠ 0 then ‖p.1‖⁻¹ • p.1 else p.2) := by
  have hs : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ≠ 0} :=
    (measurable_fst (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin d)))).measurableSet).compl
  exact Measurable.ite hs (measurable_fst.norm.inv.smul measurable_fst) measurable_snd

/-- Predictable measurability of `ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ t ω) (a ω)` with
respect to `zoPreDirFiltration u ξ t` (`ℱ_t^-`). -/
theorem stronglyMeasurable_zoUnitDir_zoStochIter {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    {a : Ω → EuclideanSpace ℝ (Fin d)} (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (hF : Measurable (Function.uncurry F)) (hu : ∀ s, Measurable (u s))
    (hξ : ∀ s, Measurable (ξ s)) (ha : StronglyMeasurable[zoPreDirFiltration u ξ t] a) :
    StronglyMeasurable[zoPreDirFiltration u ξ t]
      (fun ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ t ω) (a ω)) := by
  have hg := stronglyMeasurable_gradient_zoStochIter (x₀ := x₀) (μ := μ) (T₀ := T₀) (α := α)
    hL hf hF hu hξ t
  have hpair : Measurable[zoPreDirFiltration u ξ t]
      (fun ω ↦ (gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω), a ω)) :=
    hg.measurable.prodMk ha.measurable
  exact (measurable_zoUnitDir_uncurry.comp hpair).stronglyMeasurable

/-- Construct joint σ-algebra independence on `ℕ ⊕ ℕ` across `(t, side)` from mutual independence
of the iteration pairs `t ↦ (u t,
  ξ t)` together with per-step independence `IndepFun (u t) (ξ t)`. -/
theorem iIndep_sum_elim_of_iIndepFun_pair {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} (hindep_pair : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, ξ t ω)) P)
    (hindep_each : ∀ t, ProbabilityTheory.IndepFun (u t) (ξ t) P) :
    ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P := by
  classical
  have hprob : IsProbabilityMeasure P := hindep_pair.isProbabilityMeasure
  rw [ProbabilityTheory.iIndep_iff]
  intro s A hA
  let T : Finset ℕ := s.image (Sum.elim id id)
  let Bu : ℕ → Set Ω := fun t ↦ if Sum.inl t ∈ s then A (Sum.inl t) else Set.univ
  let Bxi : ℕ → Set Ω := fun t ↦ if Sum.inr t ∈ s then A (Sum.inr t) else Set.univ
  have hBu_meas : ∀ t, MeasurableSet[MeasurableSpace.comap (u t) inferInstance] (Bu t) := by
    intro t
    by_cases ht : Sum.inl t ∈ s
    · simp only [Bu, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]; exact hA (Sum.inl t) ht
    · simp only [Bu, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h))]; exact MeasurableSet.univ
  have hBxi_meas : ∀ t, MeasurableSet[MeasurableSpace.comap (ξ t) inferInstance] (Bxi t) := by
    intro t
    by_cases ht : Sum.inr t ∈ s
    · simp only [Bxi, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]; exact hA (Sum.inr t) ht
    · simp only [Bxi, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h))]; exact MeasurableSet.univ
  have hpair_meas : ∀ t ∈ T,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ (u t ω, ξ t ω)) inferInstance]
        (Bu t ∩ Bxi t) := by
    intro t _
    have hle_u : MeasurableSpace.comap (u t) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (u t ω, ξ t ω)) inferInstance := by
      have hfst : u t = Prod.fst ∘ (fun ω ↦ (u t ω, ξ t ω)) := rfl
      rw [hfst, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    have hle_xi : MeasurableSpace.comap (ξ t) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (u t ω, ξ t ω)) inferInstance := by
      have hsnd : ξ t = Prod.snd ∘ (fun ω ↦ (u t ω, ξ t ω)) := rfl
      rw [hsnd, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    exact (hle_u _ (hBu_meas t)).inter (hle_xi _ (hBxi_meas t))
  have hinter : (⋂ i ∈ s, A i) = ⋂ t ∈ T, (Bu t ∩ Bxi t) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hω t _ ↦ ⟨?_, ?_⟩, fun hω i hi ↦ ?_⟩
    · by_cases ht : Sum.inl t ∈ s
      · simp only [Bu, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]; exact hω (Sum.inl t) ht
      · simp only [Bu, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h)), Set.mem_univ]
    · by_cases ht : Sum.inr t ∈ s
      · simp only [Bxi, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]; exact hω (Sum.inr t) ht
      · simp only [Bxi, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h)), Set.mem_univ]
    · cases i with
      | inl t => simpa [Bu, hi] using (hω t (Finset.mem_image.mpr ⟨Sum.inl t, hi, rfl⟩)).1
      | inr t => simpa [Bxi, hi] using (hω t (Finset.mem_image.mpr ⟨Sum.inr t, hi, rfl⟩)).2
  have hprod_pair : P (⋂ t ∈ T, (Bu t ∩ Bxi t)) = ∏ t ∈ T, P (Bu t ∩ Bxi t) :=
    (ProbabilityTheory.iIndep_iff _ _).mp hindep_pair.iIndep T hpair_meas
  have hprod_split : (∏ t ∈ T, P (Bu t ∩ Bxi t)) =
      (∏ t ∈ T, P (Bu t)) * (∏ t ∈ T, P (Bxi t)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ by
      simpa using ((ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp (hindep_each t))
        (Bu t) (Bxi t) (hBu_meas t) (hBxi_meas t)
  have hprod_u : (∏ t ∈ T, P (Bu t)) =
      ∏ i ∈ s.filter (fun i ↦ i.isLeft), P (A i) := by
    have h1 : (∏ t ∈ T, P (Bu t)) =
        ∏ t ∈ T.filter (fun t ↦ Sum.inl t ∈ s), P (A (Sum.inl t)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun t ↦ Sum.inl t ∈ s)]
      have hones : ∏ t ∈ T.filter (fun t ↦ ¬Sum.inl t ∈ s), P (Bu t) = 1 :=
        Finset.prod_eq_one fun t ht ↦ by simp [Bu, (Finset.mem_filter.mp ht).2, measure_univ]
      rw [hones, mul_one]
      exact Finset.prod_congr rfl fun t ht ↦ by simp [Bu, (Finset.mem_filter.mp ht).2]
    rw [h1]
    refine Finset.prod_nbij' (fun t ↦ Sum.inl t) (Sum.elim id id) ?_ ?_ (fun _ _ ↦ rfl) ?_
      (fun _ _ ↦ rfl)
    · intro t ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩
    · rintro (t | t) hi
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨Sum.inl t, (Finset.mem_filter.mp hi).1, rfl⟩,
            (Finset.mem_filter.mp hi).1⟩
      · simp at hi
    · rintro (t | t) hi
      · rfl
      · simp at hi
  have hprod_xi : (∏ t ∈ T, P (Bxi t)) =
      ∏ i ∈ s.filter (fun i ↦ ¬i.isLeft), P (A i) := by
    have h1 : (∏ t ∈ T, P (Bxi t)) =
        ∏ t ∈ T.filter (fun t ↦ Sum.inr t ∈ s), P (A (Sum.inr t)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun t ↦ Sum.inr t ∈ s)]
      have hones : ∏ t ∈ T.filter (fun t ↦ ¬Sum.inr t ∈ s), P (Bxi t) = 1 :=
        Finset.prod_eq_one fun t ht ↦ by simp [Bxi, (Finset.mem_filter.mp ht).2, measure_univ]
      rw [hones, mul_one]
      exact Finset.prod_congr rfl fun t ht ↦ by simp [Bxi, (Finset.mem_filter.mp ht).2]
    rw [h1]
    refine Finset.prod_nbij' (fun t ↦ Sum.inr t) (Sum.elim id id) ?_ ?_ (fun _ _ ↦ rfl) ?_
      (fun _ _ ↦ rfl)
    · intro t ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, by simp⟩
    · rintro (t | t) hi
      · simp at hi
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨Sum.inr t, (Finset.mem_filter.mp hi).1, rfl⟩,
            (Finset.mem_filter.mp hi).1⟩
    · rintro (t | t) hi
      · simp at hi
      · rfl
  rw [hinter, hprod_pair, hprod_split, hprod_u, hprod_xi, Finset.prod_filter_mul_prod_filter_not]

/-- Under joint independence across `(t, side)`, the pre-direction filtration
`zoPreDirFiltration u ξ t` (`ℱ_t^-`) is independent of `σ(u_t)`. -/
theorem indep_zoPreDirFiltration_u {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) :
    ProbabilityTheory.Indep (zoPreDirFiltration u ξ t)
      (MeasurableSpace.comap (u t) inferInstance) P := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  cases t with
  | zero =>
    rw [zoPreDirFiltration_zero]
    exact ProbabilityTheory.indep_bot_left _
  | succ s =>
    rw [zoPreDirFiltration_succ]
    let S : Set (ℕ ⊕ ℕ) :=
      (Sum.inl '' {k : ℕ | k ≤ s}) ∪ (Sum.inr '' {k : ℕ | k ≤ s})
    have hdisj : Disjoint S ({Sum.inl (s + 1)} : Set (ℕ ⊕ ℕ)) := by
      rw [Set.disjoint_singleton_right]
      rintro (⟨k, hk, heq⟩ | ⟨k, _hk, heq⟩)
      · cases heq; simp only [Set.mem_ofPred_eq] at hk; omega
      · cases heq
    have hm : ∀ i, Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance) i ≤ mΩ
      | Sum.inl k => (hu k).comap_le
      | Sum.inr k => (hξ k).comap_le
    have hsup := ProbabilityTheory.indep_iSup_of_disjoint hm hindep hdisj
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Sum.elim_inl] at hsup
    refine ProbabilityTheory.indep_of_indep_of_le_left hsup ?_
    refine le_trans inf_le_left (iSup₂_le fun k hk ↦ ?_)
    exact sup_le
      (le_iSup₂_of_le (Sum.inl k) (Or.inl ⟨k, hk, rfl⟩) le_rfl)
      (le_iSup₂_of_le (Sum.inr k) (Or.inr ⟨k, hk, rfl⟩) le_rfl)

/-- Under joint independence across `(t, side)`, the post-direction filtration
`zoPostDirFiltration u ξ t` (`ℱ_t^u`) is independent of `σ(ξ_t)`. -/
theorem indep_zoPostDirFiltration_xi {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) :
    ProbabilityTheory.Indep (zoPostDirFiltration u ξ t)
      (MeasurableSpace.comap (ξ t) inferInstance) P := by
  have _hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Set (ℕ ⊕ ℕ) :=
    ({Sum.inl t} : Set (ℕ ⊕ ℕ)) ∪
      ((Sum.inl '' {k : ℕ | k < t}) ∪ (Sum.inr '' {k : ℕ | k < t}))
  have hdisj : Disjoint S ({Sum.inr t} : Set (ℕ ⊕ ℕ)) := by
    rw [Set.disjoint_singleton_right]
    rintro (heq | ⟨k, _hk, heq⟩ | ⟨k, hk, heq⟩)
    · cases heq
    · cases heq
    · cases heq; simp only [Set.mem_ofPred_eq] at hk; omega
  have hm : ∀ i, Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
      (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance) i ≤ mΩ
    | Sum.inl k => (hu k).comap_le
    | Sum.inr k => (hξ k).comap_le
  have hsup := ProbabilityTheory.indep_iSup_of_disjoint hm hindep hdisj
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Sum.elim_inr] at hsup
  refine ProbabilityTheory.indep_of_indep_of_le_left hsup ?_
  rw [zoPostDirFiltration_apply]
  refine sup_le ?_ (le_trans inf_le_left (le_iSup₂_of_le (Sum.inl t) (Or.inl rfl) le_rfl))
  cases t with
  | zero => rw [zoPreDirFiltration_zero]; exact bot_le
  | succ s =>
    rw [zoPreDirFiltration_succ]
    refine le_trans inf_le_left (iSup₂_le fun k hk ↦ ?_)
    exact sup_le
      (le_iSup₂_of_le (Sum.inl k) (Or.inr (Or.inl ⟨k, Nat.lt_succ_of_le hk, rfl⟩)) le_rfl)
      (le_iSup₂_of_le (Sum.inr k) (Or.inr (Or.inr ⟨k, Nat.lt_succ_of_le hk, rfl⟩)) le_rfl)

/-- Under joint independence across `(t, side)`, the pre-direction filtration
`zoPreDirFiltration u ξ t` (`ℱ_t^-`) is independent of `σ(ξ_t)`. -/
theorem indep_zoPreDirFiltration_xi {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) :
    ProbabilityTheory.Indep (zoPreDirFiltration u ξ t)
      (MeasurableSpace.comap (ξ t) inferInstance) P :=
  ProbabilityTheory.indep_of_indep_of_le_left
    (indep_zoPostDirFiltration_xi hu hξ hindep t)
    (zoPreDirFiltration_le_zoPostDirFiltration u ξ t)

/-- Any `ℱ_t^-`-measurable function `g` is independent of `u_t`. -/
theorem indepFun_of_measurable_zoPreDirFiltration_u {Ω Ξ β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace β] {P : Measure Ω} {d : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {t : ℕ} {g : Ω → β}
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (hg : Measurable[zoPreDirFiltration u ξ t] g) :
    ProbabilityTheory.IndepFun g (u t) P := by
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le_left
    (indep_zoPreDirFiltration_u hu hξ hindep t) hg.comap_le

/-- Any `ℱ_t^u`-measurable function `g` is independent of `ξ_t`. -/
theorem indepFun_of_measurable_zoPostDirFiltration_xi {Ω Ξ β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace β] {P : Measure Ω} {d : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {t : ℕ} {g : Ω → β}
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (hg : Measurable[zoPostDirFiltration u ξ t] g) :
    ProbabilityTheory.IndepFun g (ξ t) P := by
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le_left
    (indep_zoPostDirFiltration_xi hu hξ hindep t) hg.comap_le

end FiltrationsAndIndependence

end Papers.arxiv_2605_26547

end
