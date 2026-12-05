module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Papers.arxiv_2604_25237.Defs

/-!
# Generalized Context-Aware LPR: Robust Extensions, Population Targets, and Standing Assumptions

This module formalizes the RSKLPR symmetric-density target, the GRC-LPR separable robustness
extension, conditional population quantities (`condWeight`, `smoothedMean`, `effectiveDensity`,
`residualMoment`, `residualFactor`, `popLoss`, `effectivePopLoss`), kernel moment matrices
(`kernelMomentMatrix`, `kernelSqMomentMatrix`), and the Section 5.1 regularity conditions of
`arXiv:2604.25237v1`.

## Main declarations

- `Papers.«arxiv-2604.25237».rsklprTarget`, `rsklprTarget_eq_mean_of_symmetric`:
  RSKLPR population target and its reduction to the conditional mean under symmetric conditional
  density.
- `Papers.«arxiv-2604.25237».DecomposedKernel.grcLprKernel`, `DecomposedKernel.grcLprLoss`,
  `DecomposedKernel.grcLprSimpleLoss`, `DecomposedKernel.grcLprLoss_separable_equiv`:
  GRC-LPR response-robust kernel and separable conditional-density loss equivalence.
- `Papers.«arxiv-2604.25237».DecomposedKernel.condWeight`, `DecomposedKernel.smoothedMean`,
  `DecomposedKernel.effectiveDensity`, `DecomposedKernel.residualMoment`,
  `DecomposedKernel.residualFactor`: conditional population quantities `γ_x`, `m_W`, `q_x`, `ν_x`,
  and `Φ(x★)`.
- `Papers.«arxiv-2604.25237».kernelMomentMatrix`, `kernelSqMomentMatrix`:
  kernel moment matrices `M_0` and `Ω_0`.
- `Papers.«arxiv-2604.25237».IsDesignSmoothAt`, `IsObservationRegressionModel`,
  `IsEuclideanKernelRegular`, `IsContextKernelRegularAt`, `IsContextWeightPositiveAt`,
  `IsResidualMomentRegularAt`: Section 5.1 assumptions.

## Source correspondence

- Section 2.2 (`gclpr.tex:114-144`, `\label{eq:rsk_loss}`, `\label{eq:rsk_simple_loss}`)
- Section 3.1, 3.3 (`gclpr.tex:149-168, 231-247`, `\label{eq:grc_decomp}`,
  `\label{eq:grc_simple_loss}`)
- Section 5.0–5.1 (`gclpr.tex:273-393`, `\label{ass:data}`, `\label{ass:k0}`, `\label{ass:context}`,
  `\label{ass:positivity}`, `\label{ass:variance_moment}`)

-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix

/-! ### RSKLPR symmetric-density target -/

/-- Population intercept target `μ'(z) = (∫ v f(v)^2 dv) / (∫ f(v)^2 dv)` of RSKLPR
(Section 2.2). -/
noncomputable def rsklprTarget (f : ℝ → ℝ) : ℝ :=
  (∫ v, v * (f v) ^ 2) / (∫ v, (f v) ^ 2)

lemma rsklprTarget_def (f : ℝ → ℝ) :
    rsklprTarget f = (∫ v, v * (f v) ^ 2) / (∫ v, (f v) ^ 2) := by rfl

/-- When the conditional density `f` is symmetric about `m`, the RSKLPR intercept target reduces
to `m` (Section 2.2, `gclpr.tex:143`). -/
theorem rsklprTarget_eq_mean_of_symmetric {f : ℝ → ℝ} {m : ℝ}
    (hSymm : ∀ u : ℝ, f (m - u) = f (m + u))
    (hInt1 : Integrable (fun v ↦ v * (f v) ^ 2) volume)
    (hInt0 : Integrable (fun v ↦ (f v) ^ 2) volume)
    (hPos : ∫ v, (f v) ^ 2 ≠ 0) :
    rsklprTarget f = m := by
  have hSub : Integrable (fun v ↦ (v - m) * (f v) ^ 2) volume := by
    have hEq : (fun v ↦ (v - m) * (f v) ^ 2) =
        fun v ↦ v * (f v) ^ 2 - m * (f v) ^ 2 := by
      ext v; ring
    rw [hEq]
    exact hInt1.sub (hInt0.const_mul m)
  have hShift : ∫ v, (v - m) * (f v) ^ 2 = ∫ u, u * (f (m + u)) ^ 2 := by
    have := integral_add_left_eq_self (μ := volume)
      (fun v ↦ (v - m) * (f v) ^ 2) m
    simpa [add_sub_cancel_left] using this.symm
  have hOdd : ∫ u, u * (f (m + u)) ^ 2 = 0 := by
    have hNeg := integral_neg_eq_self (μ := volume)
      (fun u ↦ u * (f (m + u)) ^ 2)
    have hSymmInt : (fun u ↦ -u * (f (m + -u)) ^ 2) = fun u ↦ -(u * (f (m + u)) ^ 2) := by
      ext u
      have hs : f (m + -u) = f (m + u) := by
        simpa [sub_eq_add_neg] using hSymm u
      rw [hs]
      ring
    rw [hSymmInt, integral_neg] at hNeg
    linarith
  have hNum : ∫ v, v * (f v) ^ 2 = m * ∫ v, (f v) ^ 2 := by
    have hDecomp : (fun v ↦ v * (f v) ^ 2) =
        fun v ↦ (v - m) * (f v) ^ 2 + m * (f v) ^ 2 := by
      ext v; ring
    rw [hDecomp, integral_add hSub (hInt0.const_mul m), hShift, hOdd, zero_add,
      integral_const_mul]
  rw [rsklprTarget_def, hNum, mul_div_cancel_right₀ m hPos]

/-! ### GRC-LPR separable robustness extension and population GC-LPR objective -/

section RobustAndPopLoss

variable {𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)

/-- GRC-LPR decomposed response-robust kernel
`𝒦_𝒟^*((x, y), (u, v)) = K_c(x, u) K_r((ψ_r(x), y), (ψ_r(u), v))` (`\label{eq:grc_decomp}`). -/
noncomputable def DecomposedKernel.grcLprKernel {d_r : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (ψr : 𝒳 → EuclideanSpace ℝ (Fin d_r))
    (Kr : (EuclideanSpace ℝ (Fin d_r) × ℝ) → (EuclideanSpace ℝ (Fin d_r) × ℝ) → ℝ)
    (xy uv : 𝒳 × ℝ) : ℝ :=
  𝒟.eval H xy.1 uv.1 * Kr (ψr xy.1, xy.2) (ψr uv.1, uv.2)

@[simp]
lemma DecomposedKernel.grcLprKernel_apply {d_r : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (ψr : 𝒳 → EuclideanSpace ℝ (Fin d_r))
    (Kr : (EuclideanSpace ℝ (Fin d_r) × ℝ) → (EuclideanSpace ℝ (Fin d_r) × ℝ) → ℝ)
    (xy uv : 𝒳 × ℝ) :
    𝒟.grcLprKernel H ψr Kr xy uv =
      𝒟.eval H xy.1 uv.1 * Kr (ψr xy.1, xy.2) (ψr uv.1, uv.2) := by rfl

/-- Full empirical GRC-LPR loss before dropping the query-side factor. -/
noncomputable def DecomposedKernel.grcLprLoss (p : ℕ) {n d_r : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (ψr : 𝒳 → EuclideanSpace ℝ (Fin d_r))
    (Kr : (EuclideanSpace ℝ (Fin d_r) × ℝ) → (EuclideanSpace ℝ (Fin d_r) × ℝ) → ℝ)
    (x : 𝒳) (y : ℝ) (X : Fin n → 𝒳) (Y : Fin n → ℝ) (β : MultiIndex d p → ℝ) : ℝ :=
  ∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β) ^ 2 *
    𝒟.grcLprKernel H ψr Kr (x, y) (X i, Y i)

/-- Simplified empirical GRC-LPR loss `\tilde{\mathcal{L}}_{\mathrm{grc\text{-}lpr}}(x)` obtained
from a separable conditional-density factor `fHat` (`\label{eq:grc_simple_loss}`). -/
noncomputable def DecomposedKernel.grcLprSimpleLoss (p : ℕ) {n d_r : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (ψr : 𝒳 → EuclideanSpace ℝ (Fin d_r))
    (fHat : EuclideanSpace ℝ (Fin d_r) → ℝ → ℝ)
    (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) (β : MultiIndex d p → ℝ) : ℝ :=
  ∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β) ^ 2 *
    𝒟.eval H x (X i) * fHat (ψr (X i)) (Y i)

/-- Under a separable conditional-density robustness kernel `K_r((u_1, y), (u_2, v)) =
fHat u_1 y * fHat u_2 v` with `0 < fHat (ψ_r x) y`, the full GRC-LPR loss is a positive scalar
multiple of `grcLprSimpleLoss` and therefore has identical global minimizers independent of `y`
(`gclpr.tex:238-245`). -/
theorem DecomposedKernel.grcLprLoss_separable_equiv (p : ℕ) {n d_r : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (ψr : 𝒳 → EuclideanSpace ℝ (Fin d_r))
    (fHat : EuclideanSpace ℝ (Fin d_r) → ℝ → ℝ)
    (x : 𝒳) (y : ℝ) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    let Kr : (EuclideanSpace ℝ (Fin d_r) × ℝ) → (EuclideanSpace ℝ (Fin d_r) × ℝ) → ℝ :=
      fun a b ↦ fHat a.1 a.2 * fHat b.1 b.2
    (∀ β, 𝒟.grcLprLoss p H ψr Kr x y X Y β =
        fHat (ψr x) y * 𝒟.grcLprSimpleLoss p H ψr fHat x X Y β) ∧
      (0 < fHat (ψr x) y → ∀ β₀,
        (∀ β, 𝒟.grcLprLoss p H ψr Kr x y X Y β₀ ≤ 𝒟.grcLprLoss p H ψr Kr x y X Y β) ↔
          (∀ β, 𝒟.grcLprSimpleLoss p H ψr fHat x X Y β₀ ≤
            𝒟.grcLprSimpleLoss p H ψr fHat x X Y β)) := by
  intro Kr
  have hScale : ∀ β, 𝒟.grcLprLoss p H ψr Kr x y X Y β =
      fHat (ψr x) y * 𝒟.grcLprSimpleLoss p H ψr fHat x X Y β := by
    intro β
    simp only [DecomposedKernel.grcLprLoss, DecomposedKernel.grcLprSimpleLoss,
      DecomposedKernel.grcLprKernel_apply, Kr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨hScale, fun hy β₀ ↦ ?_⟩
  simp only [hScale]
  exact ⟨fun h β ↦ le_of_mul_le_mul_left (h β) hy,
    fun h β ↦ mul_le_mul_of_nonneg_left (h β) hy.le⟩

/-- Population GC-LPR objective `\mathcal{J}_{\mathrm{gc\text{-}lpr}}(x; β)`
(`\label{lem:weighted_target}`, `gclpr.tex:402`). -/
noncomputable def DecomposedKernel.popLoss {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (P : Measure Ω)
    (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ) (x : 𝒳) (β : MultiIndex d p → ℝ) : ℝ :=
  ∫ ω, (Y₀ ω - localPoly (𝒟.chart x) (𝒟.chart (X₀ ω)) β) ^ 2 *
    rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
    𝒟.contextWeight x (X₀ ω) ∂P

@[simp]
lemma DecomposedKernel.popLoss_apply {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (P : Measure Ω)
    (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ) (x : 𝒳) (β : MultiIndex d p → ℝ) :
    𝒟.popLoss p H P X₀ Y₀ x β =
      ∫ ω, (Y₀ ω - localPoly (𝒟.chart x) (𝒟.chart (X₀ ω)) β) ^ 2 *
        rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
        𝒟.contextWeight x (X₀ ω) ∂P := by rfl

end RobustAndPopLoss

/-! ### Conditional population quantities -/

section PopulationAPI

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
  (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))

/-- Conditional context weight `γ_x(u) = 𝔼[W(x, X) | Z = u]` (`gclpr.tex:287`). -/
noncomputable def DecomposedKernel.condWeight (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ xy, 𝒟.contextWeight x xy.1 ∂(κ u)

lemma DecomposedKernel.condWeight_def (x : 𝒳) :
    𝒟.condWeight κ x = fun u ↦ ∫ xy, 𝒟.contextWeight x xy.1 ∂(κ u) := by rfl

@[simp]
lemma DecomposedKernel.condWeight_apply (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) :
    𝒟.condWeight κ x u = ∫ xy, 𝒟.contextWeight x xy.1 ∂(κ u) := by rfl

/-- Conditional weighted response moment `𝔼[Y W(x, X) | Z = u]`. -/
noncomputable def DecomposedKernel.condWeightedResponse (x : 𝒳)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ xy, xy.2 * 𝒟.contextWeight x xy.1 ∂(κ u)

@[simp]
lemma DecomposedKernel.condWeightedResponse_apply (x : 𝒳)
    (u : EuclideanSpace ℝ (Fin d)) :
    𝒟.condWeightedResponse κ x u = ∫ xy, xy.2 * 𝒟.contextWeight x xy.1 ∂(κ u) := by rfl

/-- Context-smoothed conditional mean `m_W(u; x) = 𝔼[Y W(x, X) | Z = u] / γ_x(u)`
(`gclpr.tex:207, 295`). -/
noncomputable def DecomposedKernel.smoothedMean (x : 𝒳)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  𝒟.condWeightedResponse κ x u / 𝒟.condWeight κ x u

lemma DecomposedKernel.smoothedMean_def (x : 𝒳) :
    𝒟.smoothedMean κ x = fun u ↦ 𝒟.condWeightedResponse κ x u / 𝒟.condWeight κ x u := by rfl

@[simp]
lemma DecomposedKernel.smoothedMean_apply (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) :
    𝒟.smoothedMean κ x u = 𝒟.condWeightedResponse κ x u / 𝒟.condWeight κ x u := by rfl

/-- Effective design density `q_x(u) = f_Z(u) γ_x(u)` (`gclpr.tex:379, 957`). -/
noncomputable def DecomposedKernel.effectiveDensity
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fZ u * 𝒟.condWeight κ x u

@[simp]
lemma DecomposedKernel.effectiveDensity_apply
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) :
    𝒟.effectiveDensity κ fZ x u = fZ u * 𝒟.condWeight κ x u := by rfl

/-- Effective residual conditional second moment
`ν_x(u) = 𝔼[W(x, X)^2 (Y - m_W(u; x))^2 | Z = u]` (`\label{ass:variance_moment}`). -/
noncomputable def DecomposedKernel.residualMoment (x : 𝒳)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ xy, (𝒟.contextWeight x xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 ∂(κ u)

@[simp]
lemma DecomposedKernel.residualMoment_apply (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) :
    𝒟.residualMoment κ x u =
      ∫ xy, (𝒟.contextWeight x xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 ∂(κ u) := by rfl

/-- Effective residual variance factor `Φ(x★) = ν_{x★}(z) / γ_{x★}(z)^2` where `z = ψ_0(x★)`
(`gclpr.tex:471, 1006`). -/
noncomputable def DecomposedKernel.residualFactor (xStar : 𝒳) : ℝ :=
  𝒟.residualMoment κ xStar (𝒟.chart xStar) /
    (𝒟.condWeight κ xStar (𝒟.chart xStar)) ^ 2

@[simp]
lemma DecomposedKernel.residualFactor_apply (xStar : 𝒳) :
    𝒟.residualFactor κ xStar =
      𝒟.residualMoment κ xStar (𝒟.chart xStar) /
        (𝒟.condWeight κ xStar (𝒟.chart xStar)) ^ 2 := by rfl

/-- Effective population LPR objective `\tilde{\mathcal{J}}_{\mathrm{gc\text{-}lpr}}(x; β)`
(`\label{lem:weighted_target}`, `gclpr.tex:407`). -/
noncomputable def DecomposedKernel.effectivePopLoss
    (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (x : 𝒳) (β : MultiIndex d p → ℝ) : ℝ :=
  ∫ u, (𝒟.smoothedMean κ x u - localPoly (𝒟.chart x) u β) ^ 2 *
    rescaledKernel 𝒟.baseKernel H (u - 𝒟.chart x) *
    𝒟.condWeight κ x u * fZ u

@[simp]
lemma DecomposedKernel.effectivePopLoss_apply
    (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (x : 𝒳) (β : MultiIndex d p → ℝ) :
    𝒟.effectivePopLoss κ p H fZ x β =
      ∫ u, (𝒟.smoothedMean κ x u - localPoly (𝒟.chart x) u β) ^ 2 *
        rescaledKernel 𝒟.baseKernel H (u - 𝒟.chart x) *
        𝒟.condWeight κ x u * fZ u := by rfl

lemma DecomposedKernel.measurable_condWeight {x : 𝒳}
    (hW : Measurable (𝒟.contextWeight x)) :
    Measurable (𝒟.condWeight κ x) := by
  have hsm : StronglyMeasurable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight x xy.1) :=
    (hW.comp measurable_fst).stronglyMeasurable
  exact hsm.integral_kernel.measurable

lemma DecomposedKernel.measurable_condWeightedResponse {x : 𝒳}
    (hW : Measurable (𝒟.contextWeight x)) :
    Measurable (𝒟.condWeightedResponse κ x) := by
  have hsm : StronglyMeasurable (fun xy : 𝒳 × ℝ ↦ xy.2 * 𝒟.contextWeight x xy.1) :=
    (measurable_snd.mul (hW.comp measurable_fst)).stronglyMeasurable
  exact hsm.integral_kernel.measurable

lemma DecomposedKernel.measurable_smoothedMean {x : 𝒳}
    (hW : Measurable (𝒟.contextWeight x)) :
    Measurable (𝒟.smoothedMean κ x) :=
  (𝒟.measurable_condWeightedResponse κ hW).div (𝒟.measurable_condWeight κ hW)

end PopulationAPI

/-! ### Kernel moment matrices and Section 5.1 regularity conditions -/

/-- Kernel moment matrix `M_0 = ∫ r_p(t) r_p(t)ᵀ K_0(t) dt` (`\label{ass:k0}`). -/
noncomputable def kernelMomentMatrix (d p : ℕ)
    (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
  Matrix.of fun α γ ↦ ∫ t, monomialBasis d p t α * monomialBasis d p t γ * K₀ t

@[simp]
lemma kernelMomentMatrix_apply (d p : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (α γ : MultiIndex d p) :
    kernelMomentMatrix d p K₀ α γ =
      ∫ t, monomialBasis d p t α * monomialBasis d p t γ * K₀ t := by rfl

lemma kernelMomentMatrix_isSymm (d p : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (kernelMomentMatrix d p K₀).IsSymm := by
  ext α γ
  simp only [Matrix.transpose_apply, kernelMomentMatrix_apply]
  congr 1; ext t; ring

/-- Squared-kernel moment matrix `Ω_0 = ∫ r_p(t) r_p(t)ᵀ K_0(t)^2 dt` (`\label{ass:k0}`). -/
noncomputable def kernelSqMomentMatrix (d p : ℕ)
    (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
  Matrix.of fun α γ ↦ ∫ t, monomialBasis d p t α * monomialBasis d p t γ * (K₀ t) ^ 2

@[simp]
lemma kernelSqMomentMatrix_apply (d p : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (α γ : MultiIndex d p) :
    kernelSqMomentMatrix d p K₀ α γ =
      ∫ t, monomialBasis d p t α * monomialBasis d p t γ * (K₀ t) ^ 2 := by rfl

lemma kernelSqMomentMatrix_isSymm (d p : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (kernelSqMomentMatrix d p K₀).IsSymm := by
  ext α γ
  simp only [Matrix.transpose_apply, kernelSqMomentMatrix_apply]
  congr 1; ext t; ring

/-- Data, design density, conditional distribution, and local smoothness condition at query `xStar`
(`\label{ass:data}`, Section 5.1). -/
structure IsDesignSmoothAt {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*}
    (P : Measure Ω) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ)
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : 𝒳) : Prop where
  /-- Measurability of the fitting coordinate chart `ψ_0`. -/
  measurable_chart : Measurable 𝒟.chart
  /-- Measurability of `X_0`. -/
  measurable_X₀ : Measurable X₀
  /-- Measurability of `Y_0`. -/
  measurable_Y₀ : Measurable Y₀
  /-- Measurability of the sample predictors `X_i`. -/
  measurable_X : ∀ i, Measurable (X i)
  /-- Measurability of the sample responses `Y_i`. -/
  measurable_Y : ∀ i, Measurable (Y i)
  /-- Mutual independence of the sample observations `(X_i, Y_i)`. -/
  iid_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P
  /-- Identical distribution of each `(X_i, Y_i)` with `(X_0, Y_0)`. -/
  iid_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P
  /-- Regular conditional distribution of `(X_0, Y_0)` given `Z_0 = ψ_0(X_0)`. -/
  hasCondDistrib : HasCondDistrib (fun ω ↦ (X₀ ω, Y₀ ω)) (fun ω ↦ 𝒟.chart (X₀ ω)) κ P
  /-- Nonnegativity of the marginal design density `f_Z`. -/
  fZ_nonneg : ∀ u, 0 ≤ fZ u
  /-- Measurability of `f_Z`. -/
  measurable_fZ : Measurable fZ
  /-- `Z_0 = ψ_0(X_0)` has Lebesgue density `f_Z`. -/
  hasLaw_Z : HasLaw (fun ω ↦ 𝒟.chart (X₀ ω))
    (volume.withDensity fun u ↦ ENNReal.ofReal (fZ u)) P
  /-- Positivity `f_Z(z) > 0` at `z = ψ_0(xStar)`. -/
  fZ_pos : 0 < fZ (𝒟.chart xStar)
  /-- Local `C^{p+1}` smoothness of `m_W(·; xStar)` and continuity of `f_Z` on an open
  neighborhood of `z = ψ_0(xStar)` (hence `z` is an interior support point). -/
  exists_local_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen U ∧ 𝒟.chart xStar ∈ U ∧ ContinuousOn fZ U ∧
    (∀ u ∈ U, Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight xStar xy.1) (κ u)) ∧
    ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) (𝒟.smoothedMean κ xStar) U

/-- Context-dependent observation regression model `Y = m_C(Z) + ε` with `𝔼[ε | Z, C] = 0` and
`Var(ε | Z, C) = σ^2(Z, C)`, factored via conditional predictor kernel `κX` and conditional
response kernel `κY` (`Section 3.1`, `\label{ass:data}`). -/
structure IsObservationRegressionModel {𝒳 𝒞₀ : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (ψC : 𝒳 → 𝒞₀)
    (mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ)
    (σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ)
    (κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳)
    (κY : Kernel 𝒳 ℝ) : Prop where
  /-- Fiber properness `ψ_0(x') = u` almost surely under `κX u`. -/
  chart_ae_eq : ∀ u, ∀ᵐ x' ∂(κX u), 𝒟.chart x' = u
  /-- Conditional square-integrability of `Y` given `X = x'`. -/
  integrable_sq : ∀ x', Integrable (fun y ↦ y ^ 2) (κY x')
  /-- Zero conditional noise mean: `𝔼[Y | X = x'] = m_{ψ_C(x')}(ψ_0(x'))`. -/
  cond_mean_eq : ∀ x', ∫ y, y ∂(κY x') = mCond (ψC x') (𝒟.chart x')
  /-- Conditional noise variance `𝔼[(Y - m_C(Z))^2 | X = x'] = σ^2(ψ_0(x'), ψ_C(x'))`. -/
  cond_var_eq : ∀ x',
    ∫ y, (y - mCond (ψC x') (𝒟.chart x')) ^ 2 ∂(κY x') = σSq (𝒟.chart x') (ψC x')

/-- Euclidean base kernel `K_0` and shrinking bandwidth sequence `H_n` condition
(`\label{ass:k0}`, Section 5.1). -/
structure IsEuclideanKernelRegular {d : ℕ} (p : ℕ)
    (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Measurability of `K_0`. -/
  measurable_K₀ : Measurable K₀
  /-- Nonnegativity `K_0 : ℝ^d → [0, ∞)`. -/
  nonneg_K₀ : ∀ t, 0 ≤ K₀ t
  /-- Evenness `K_0(-t) = K_0(t)`. -/
  even_K₀ : ∀ t, K₀ (-t) = K₀ t
  /-- Integrability with finite moments up to order `p + 2`. -/
  integrable_moment : ∀ k ≤ p + 2, Integrable (fun t ↦ ‖t‖ ^ k * K₀ t) volume
  /-- Unit mass `∫ K_0(t) dt = 1`. -/
  integral_eq_one : ∫ t, K₀ t = 1
  /-- Positive definiteness of each bandwidth matrix `H_n`. -/
  posDef_H : ∀ n, (H n).PosDef
  /-- Shrinking bandwidth `‖H_n‖ → 0`. -/
  tendsto_opNorm_zero : Tendsto (fun n ↦ bandwidthOpNorm (H n)) atTop (𝓝 0)
  /-- Effective sample-size divergence `n |det H_n| → ∞`. -/
  tendsto_nh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det|) atTop atTop
  /-- Finite entries of `M_0 = ∫ r_p(t) r_p(t)ᵀ K_0(t) dt`. -/
  integrable_M₀ : ∀ α γ : MultiIndex d p,
    Integrable (fun t ↦ monomialBasis d p t α * monomialBasis d p t γ * K₀ t) volume
  /-- Finite entries of `Ω_0 = ∫ r_p(t) r_p(t)ᵀ K_0(t)^2 dt`. -/
  integrable_Ω₀ : ∀ α γ : MultiIndex d p,
    Integrable (fun t ↦ monomialBasis d p t α * monomialBasis d p t γ * (K₀ t) ^ 2) volume
  /-- Nonsingularity of the kernel moment matrix `M_0`. -/
  isUnit_det_M₀ : IsUnit (kernelMomentMatrix d p K₀).det

lemma IsEuclideanKernelRegular.integrable_K₀ {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) :
    Integrable K₀ volume := by
  simpa using hK.integrable_moment 0 (Nat.zero_le _)

lemma IsEuclideanKernelRegular.integrable_sq_K₀ {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) :
    Integrable (fun t ↦ (K₀ t) ^ 2) volume := by
  simpa using hK.integrable_Ω₀ (zeroMultiIndex d p) (zeroMultiIndex d p)

lemma IsEuclideanKernelRegular.det_pos {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) (n : ℕ) :
    0 < (H n).det :=
  (hK.posDef_H n).det_pos

lemma IsEuclideanKernelRegular.isUnit_det_H {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) (n : ℕ) :
    IsUnit (H n).det :=
  isUnit_iff_ne_zero.mpr (hK.det_pos n).ne'

/-- Context factor symmetry, boundedness, and local Lipschitz regularity of `γ_{xStar}` at
`z = ψ_0(xStar)` (`\label{ass:context}`, Section 5.1). -/
structure IsContextKernelRegularAt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (xStar : 𝒳) : Prop where
  /-- Symmetry of each context factor `K_j(·, ·; η_j)`. -/
  symm_factor : ∀ j c₁ c₂,
    𝒟.contextFactor j (𝒟.contextBandwidth j) c₁ c₂ =
      𝒟.contextFactor j (𝒟.contextBandwidth j) c₂ c₁
  /-- Nonnegativity of each context factor `K_j(·, ·; η_j)`. -/
  nonneg_factor : ∀ j c₁ c₂,
    0 ≤ 𝒟.contextFactor j (𝒟.contextBandwidth j) c₁ c₂
  /-- Uniform upper bounds `K_j(·, ·; η_j) ≤ K̄_j < ∞`. -/
  exists_upper_bound : ∃ Kbar : Fin J → ℝ,
    ∀ j c₁ c₂, 𝒟.contextFactor j (𝒟.contextBandwidth j) c₁ c₂ ≤ Kbar j
  /-- Measurability of the query context weight `u ↦ W(xStar, u)`. -/
  measurable_weight : Measurable (𝒟.contextWeight xStar)
  /-- Local Lipschitz regularity of `γ_{xStar}` at `z = ψ_0(xStar)`. -/
  locally_lipschitz : ∃ L ≥ 0, ∃ δ > 0,
    ∀ u, ‖u - 𝒟.chart xStar‖ < δ →
      |𝒟.condWeight κ xStar u - 𝒟.condWeight κ xStar (𝒟.chart xStar)| ≤
        L * ‖u - 𝒟.chart xStar‖

lemma IsContextKernelRegularAt.exists_weight_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    {xStar : 𝒳} (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) :
    ∃ Wbar ≥ 0, ∀ x u, 0 ≤ 𝒟.contextWeight x u ∧ 𝒟.contextWeight x u ≤ Wbar := by
  rcases hCtx.exists_upper_bound with ⟨Kbar, hKbar⟩
  have hKbar_nonneg : ∀ j, 0 ≤ Kbar j := fun j ↦
    le_trans (hCtx.nonneg_factor j (𝒟.contextMap j xStar) (𝒟.contextMap j xStar))
      (hKbar j _ _)
  refine ⟨∏ j : Fin J, Kbar j, Finset.prod_nonneg fun j _ ↦ hKbar_nonneg j, fun x u ↦ ⟨?_, ?_⟩⟩
  · exact 𝒟.contextWeight_nonneg hCtx.nonneg_factor x u
  · rw [DecomposedKernel.contextWeight_apply]
    gcongr with j
    · intro i _
      exact hCtx.nonneg_factor i _ _
    · exact hKbar j _ _

/-- Pointwise positivity `0 < φ̲ ≤ φ_1(xStar) = γ_{xStar}(z)` (`\label{ass:positivity}`,
Section 5.1). -/
def IsContextWeightPositiveAt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (xStar : 𝒳) : Prop :=
  ∃ φLow : ℝ, 0 < φLow ∧ φLow ≤ 𝒟.condWeight κ xStar (𝒟.chart xStar)

lemma isContextWeightPositiveAt_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (xStar : 𝒳) :
    IsContextWeightPositiveAt 𝒟 κ xStar =
      (∃ φLow : ℝ, 0 < φLow ∧ φLow ≤ 𝒟.condWeight κ xStar (𝒟.chart xStar)) := by rfl

@[simp]
lemma isContextWeightPositiveAt_iff_pos {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (xStar : 𝒳) :
    IsContextWeightPositiveAt 𝒟 κ xStar ↔
      0 < 𝒟.condWeight κ xStar (𝒟.chart xStar) :=
  ⟨fun ⟨_, hpos, hle⟩ ↦ lt_of_lt_of_le hpos hle,
    fun hpos ↦ ⟨𝒟.condWeight κ xStar (𝒟.chart xStar), hpos, le_rfl⟩⟩

/-- Effective residual second-moment local boundedness and continuity at `z = ψ_0(xStar)`
(`\label{ass:variance_moment}`, Section 5.1). -/
structure IsResidualMomentRegularAt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (xStar : 𝒳) : Prop where
  /-- Local conditional integrability and boundedness of `ν_{xStar}` near `z = ψ_0(xStar)`. -/
  exists_local_bound : ∃ U : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen U ∧ 𝒟.chart xStar ∈ U ∧
    (∀ u ∈ U, Integrable
      (fun xy ↦ (𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar u) ^ 2)
      (κ u)) ∧
    (∃ B ≥ 0, ∀ u ∈ U, 𝒟.residualMoment κ xStar u ≤ B)
  /-- Continuity of `ν_{xStar}` at `z = ψ_0(xStar)`. -/
  continuousAt_z : ContinuousAt (𝒟.residualMoment κ xStar) (𝒟.chart xStar)

end Papers.arxiv_2604_25237
