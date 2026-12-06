module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20812.KernelTrace
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.Integration

/-!
# Functional Random Fields: Stationarity, Isotropy, Trace-Covariogram, and Trace-Variogram

This module formalizes the remaining core notions of Subsection 2.2 of
*Effective Sample Size for Functional Spatial Data* (`arXiv:2601.20812v1`) by Alfredo Alegría,
John Gómez, Jorge Mateu, and Ronny Vallejos:

1. **Weak stationarity and isotropy**:
   defines `IsWeaklyStationaryFunctionalField` and `IsIsotropicFunctionalField` together with their
   projection lemmas.
2. **Trace-covariogram and spectral/kernel/independence properties**:
   defines `traceCovPair` and `isoTraceCov`, proving symmetry (`traceCovPair_comm`), operator
   trace identification (`traceCovPair_eq_operatorTrace`), Hilbert-basis expansion
   (`traceCovPair_eq_tsum_basis`), continuous-kernel diagonal integral identities
   (`traceCovPair_eq_integral_diag`, `traceCovPair_eq_intervalIntegral_diag`), vanishing under
   Borel independence (`traceCovPair_eq_zero_of_indepFun`), Cauchy–Schwarz maximality at lag zero
   (`abs_traceCovPair_le_zero`, `abs_isoTraceCov_le_zero`, `isoTraceCov_le_zero`), and strict
   positivity for non-constant fields (`traceCovPair_zero_pos_of_not_ae_const`).
3. **Trace-variogram**:
   defines `traceVariogramPair` and `isoTraceVariogram`, proving $\gamma_{\mathrm{tr}}(h) =
   \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$ (`traceVariogramPair_eq_sub`,
   `isoTraceVariogram_eq_sub`).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `IsWeaklyStationaryFunctionalField`, `IsIsotropicFunctionalField` (`_def`, `_iff`, projection
  lemmas).
- `traceCovPair`, `traceCovPair_comm`, `traceCovPair_eq_operatorTrace`,
  `traceCovPair_eq_tsum_basis`, `traceCovPair_eq_integral_diag`,
  `traceCovPair_eq_intervalIntegral_diag`, `traceCovPair_eq_zero_of_indepFun`,
  `traceCovPair_eq_of_norm_eq`.
- `isoTraceCov`, `isoTraceCov_apply`, `isoTraceCov_zero`, `isoTraceCov_norm_sub_eq`,
  `abs_traceCovPair_le_zero`, `abs_isoTraceCov_le_zero`, `isoTraceCov_le_zero`,
  `traceCovPair_zero_nonneg`, `traceCovPair_zero_pos_of_not_ae_const`.
- `traceVariogramPair`, `isoTraceVariogram`, `traceVariogramPair_eq_sub`,
  `isoTraceVariogram_eq_sub`.

## Source correspondence (`main.tex`, lines 270–302)

- Subsection 2.2 (lines 270–302, ): `IsWeaklyStationaryFunctionalField`,
  `IsIsotropicFunctionalField`, `traceCovPair`, `traceCovPair_eq_tsum_basis`,
  `traceCovPair_eq_integral_diag`, `isoTraceCov`, `abs_isoTraceCov_le_zero`,
  `traceCovPair_zero_pos_of_not_ae_const`, `traceVariogramPair`, `isoTraceVariogram`,
  `isoTraceVariogram_eq_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2601_20812

/-! ### Section 2.2: Weak stationarity, isotropy, trace-covariogram, and trace-variogram -/

section StationarityAndTraceSummaries

/-- A functional random field $\{\chi_{\bm{s}} : \bm{s} \in \mathbb{R}^d\}$ is **weakly stationary**
if every $\chi_{\bm{s}}$ has finite second moment, its mean function $\mu_{\bm{s}}$ is constant in
$\bm{s}$, and its covariance operator $C_{\bm{s}_1, \bm{s}_2}$ depends only on
$\bm{s}_1 - \bm{s}_2$. -/
def IsWeaklyStationaryFunctionalField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) : Prop :=
  (∀ s, MemLp (χ s) 2 P) ∧ (∃ μ : FunctionalSpace, ∀ s, meanFunc P χ s = μ) ∧
    (∀ s₁ s₂ s₁' s₂', s₁ - s₂ = s₁' - s₂' → covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂')

/-- Definitional characterization of `IsWeaklyStationaryFunctionalField`. -/
theorem isWeaklyStationaryFunctionalField_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) :
    IsWeaklyStationaryFunctionalField P χ = ((∀ s, MemLp (χ s) 2 P) ∧
      (∃ μ : FunctionalSpace, ∀ s, meanFunc P χ s = μ) ∧
      (∀ s₁ s₂ s₁' s₂', s₁ - s₂ = s₁' - s₂' →
        covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂')) := by rfl

/-- Logical equivalence characterization of `IsWeaklyStationaryFunctionalField`. -/
@[simp, grind =]
theorem isWeaklyStationaryFunctionalField_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) :
    IsWeaklyStationaryFunctionalField P χ ↔ (∀ s, MemLp (χ s) 2 P) ∧
      (∃ μ : FunctionalSpace, ∀ s, meanFunc P χ s = μ) ∧
      (∀ s₁ s₂ s₁' s₂', s₁ - s₂ = s₁' - s₂' →
        covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂') := by rfl

/-- Second-moment projection for weakly stationary functional random fields. -/
theorem IsWeaklyStationaryFunctionalField.memLp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace}
    (hχ : IsWeaklyStationaryFunctionalField P χ) (s : EuclideanSpace ℝ (Fin d)) :
    MemLp (χ s) 2 P := hχ.1 s

/-- Constant-mean projection for weakly stationary functional random fields. -/
theorem IsWeaklyStationaryFunctionalField.meanFunc_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace}
    (hχ : IsWeaklyStationaryFunctionalField P χ) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    meanFunc P χ s₁ = meanFunc P χ s₂ := by obtain ⟨μ, hμ⟩ := hχ.2.1; rw [hμ s₁, hμ s₂]

/-- Shift-invariance projection for covariance operators of weakly stationary fields. -/
theorem IsWeaklyStationaryFunctionalField.covOperator_eq_of_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace}
    (hχ : IsWeaklyStationaryFunctionalField P χ) {s₁ s₂ s₁' s₂' : EuclideanSpace ℝ (Fin d)}
    (hsub : s₁ - s₂ = s₁' - s₂') :
    covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂' := hχ.2.2 s₁ s₂ s₁' s₂' hsub

/-- Translation invariance of the zero-lag covariance operator under weak stationarity. -/
theorem IsWeaklyStationaryFunctionalField.covOperator_self_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace}
    (hχ : IsWeaklyStationaryFunctionalField P χ) (s : EuclideanSpace ℝ (Fin d)) :
    covOperator P χ s s = covOperator P χ 0 0 := hχ.covOperator_eq_of_sub_eq (by simp)

/-- A weakly stationary functional random field $\{\chi_{\bm{s}} : \bm{s} \in \mathbb{R}^d\}$ is
**isotropic** if its covariance operator $C_{\bm{s}_1, \bm{s}_2}$ depends only on the Euclidean
distance $\|\bm{s}_1 - \bm{s}_2\|$. -/
def IsIsotropicFunctionalField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) : Prop :=
  IsWeaklyStationaryFunctionalField P χ ∧
    ∀ s₁ s₂ s₁' s₂', ‖s₁ - s₂‖ = ‖s₁' - s₂'‖ → covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂'

/-- Definitional characterization of `IsIsotropicFunctionalField`. -/
theorem isIsotropicFunctionalField_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) :
    IsIsotropicFunctionalField P χ = (IsWeaklyStationaryFunctionalField P χ ∧
      ∀ s₁ s₂ s₁' s₂', ‖s₁ - s₂‖ = ‖s₁' - s₂'‖ →
        covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂') := by rfl

/-- Logical equivalence characterization of `IsIsotropicFunctionalField`. -/
@[simp, grind =]
theorem isIsotropicFunctionalField_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) :
    IsIsotropicFunctionalField P χ ↔ IsWeaklyStationaryFunctionalField P χ ∧
      ∀ s₁ s₂ s₁' s₂', ‖s₁ - s₂‖ = ‖s₁' - s₂'‖ →
        covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂' := by rfl

/-- Weak-stationarity projection for isotropic functional random fields. -/
theorem IsIsotropicFunctionalField.weaklyStationary {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace}
    (hχ : IsIsotropicFunctionalField P χ) : IsWeaklyStationaryFunctionalField P χ := hχ.1

/-- Distance-invariance projection for covariance operators of isotropic fields. -/
theorem IsIsotropicFunctionalField.covOperator_eq_of_norm_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace}
    (hχ : IsIsotropicFunctionalField P χ) {s₁ s₂ s₁' s₂' : EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖s₁ - s₂‖ = ‖s₁' - s₂'‖) :
    covOperator P χ s₁ s₂ = covOperator P χ s₁' s₂' := hχ.2 s₁ s₂ s₁' s₂' hnorm

/-- Pairwise trace-covariogram
$\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) =
\mathbb{E}[\langle \chi_{\bm{s}_1} - \mu_{\bm{s}_1}, \chi_{\bm{s}_2} - \mu_{\bm{s}_2} \rangle]$.
-/
def traceCovPair {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, χ s₂ ω - meanFunc P χ s₂⟫_ℝ ∂P

/-- Definitional characterization of `traceCovPair`. -/
theorem traceCovPair_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovPair P χ s₁ s₂ = ∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, χ s₂ ω - meanFunc P χ s₂⟫_ℝ ∂P := by
  rfl

/-- Pointwise evaluation of `traceCovPair`. -/
theorem traceCovPair_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovPair P χ s₁ s₂ = ∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, χ s₂ ω - meanFunc P χ s₂⟫_ℝ ∂P := by
  rfl

/-- Symmetry of `traceCovPair` in its spatial arguments. -/
theorem traceCovPair_comm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovPair P χ s₁ s₂ = traceCovPair P χ s₂ s₁ := by
  simp only [traceCovPair_apply, real_inner_comm]

/-- Identification of `traceCovPair` with the canonical operator trace
$\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) = \mathrm{tr}(C_{\bm{s}_1, \bm{s}_2})$. -/
theorem traceCovPair_eq_operatorTrace {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P) :
    traceCovPair P χ s₁ s₂ = (covOperator P χ s₁ s₂).operatorTrace := by
  obtain ⟨b⟩ := exists_hilbertBasis_nat_functionalSpace
  let μ₁ := meanFunc P χ s₁; let μ₂ := meanFunc P χ s₂
  have hX : MemLp (fun ω ↦ χ s₁ ω - μ₁) 2 P := h₁.sub (memLp_const μ₁)
  have hY : MemLp (fun ω ↦ χ s₂ ω - μ₂) 2 P := h₂.sub (memLp_const μ₂)
  have h_summ : ∑' k : ℕ, ∫⁻ ω, ‖⟪χ s₁ ω - μ₁, b k⟫_ℝ * ⟪χ s₂ ω - μ₂, b k⟫_ℝ‖ₑ ∂P ≠ ⊤ := by
    have h_le : ∀ k : ℕ, ∫⁻ ω, ‖⟪χ s₁ ω - μ₁, b k⟫_ℝ * ⟪χ s₂ ω - μ₂, b k⟫_ℝ‖ₑ ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (⟪χ s₁ ω - μ₁, b k⟫_ℝ ^ 2) ∂P +
          ∫⁻ ω, ENNReal.ofReal (⟪χ s₂ ω - μ₂, b k⟫_ℝ ^ 2) ∂P := fun k ↦ by
      rw [← lintegral_add_left'
        ((memLp_inner_const hX (b k)).integrable_sq.aemeasurable.ennreal_ofReal)]
      refine lintegral_mono fun ω ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        have h2 := two_mul_le_add_sq ‖⟪χ s₁ ω - μ₁, b k⟫_ℝ‖ ‖⟪χ s₂ ω - μ₂, b k⟫_ℝ‖
        simp only [Real.norm_eq_abs, sq_abs] at h2 ⊢
        linarith [mul_nonneg (abs_nonneg ⟪χ s₁ ω - μ₁, b k⟫_ℝ)
          (abs_nonneg ⟪χ s₂ ω - μ₂, b k⟫_ℝ)])
    have hsum_le := (tsum_add (f := fun k ↦ ∫⁻ ω, ENNReal.ofReal (⟪χ s₁ ω - μ₁, b k⟫_ℝ ^ 2) ∂P)
      (g := fun k ↦ ∫⁻ ω, ENNReal.ofReal (⟪χ s₂ ω - μ₂, b k⟫_ℝ ^ 2) ∂P)).symm ▸ tsum_le_tsum h_le
    rw [lintegral_tsum_enorm_sq_inner hX b, lintegral_tsum_enorm_sq_inner hY b] at hsum_le
    exact (hsum_le.trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hmeas_prod : ∀ k : ℕ,
      AEStronglyMeasurable (fun ω ↦ ⟪χ s₁ ω - μ₁, b k⟫_ℝ * ⟪χ s₂ ω - μ₂, b k⟫_ℝ) P :=
    fun k ↦ (memLp_inner_const hX (b k)).aestronglyMeasurable.mul
      (memLp_inner_const hY (b k)).aestronglyMeasurable
  have hpars_all : (fun ω ↦ ∑' k : ℕ, ⟪χ s₁ ω - μ₁, b k⟫_ℝ * ⟪χ s₂ ω - μ₂, b k⟫_ℝ) =
      fun ω ↦ ⟪χ s₁ ω - μ₁, χ s₂ ω - μ₂⟫_ℝ := funext fun ω ↦
    (tsum_congr fun k ↦ by rw [real_inner_comm (b k), real_inner_comm (χ s₂ ω - μ₂) (b k)]).trans
      (b.tsum_inner_mul_inner _ _)
  rw [traceCovPair_apply, ← hpars_all, integral_tsum hmeas_prod h_summ,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (covOperator_mem_traceClass P χ h₁ h₂) b]
  exact tsum_congr fun k ↦ by rw [real_inner_comm, inner_covOperator_eq P χ h₁ h₂]

/-- Hilbert-basis trace expansion for `traceCovPair`:
for any Hilbert basis `e : HilbertBasis ι ℝ FunctionalSpace`,
$\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) =
\sum_{k} \langle C_{\bm{s}_1, \bm{s}_2} e_k, e_k \rangle$,
establishing that `traceCovPair` depends only on `covOperator P χ s₁ s₂`. -/
theorem traceCovPair_eq_tsum_basis {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    {ι : Type*} (e : HilbertBasis ι ℝ FunctionalSpace) :
    traceCovPair P χ s₁ s₂ = ∑' k : ι, ⟪covOperator P χ s₁ s₂ (e k), e k⟫_ℝ := by
  rw [traceCovPair_eq_operatorTrace P χ h₁ h₂,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (covOperator_mem_traceClass P χ h₁ h₂) e]
  exact tsum_congr fun k ↦ real_inner_comm _ _

/-- Diagonal kernel integral formula for `traceCovPair`:
when `covOperator P χ s₁ s₂` is represented by continuous kernel
$\sigma : C([0, 1] \times [0, 1], \mathbb{R})$,
$\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) = \int_{[0, 1]} \sigma(t, t)\,\mathrm{d}t$. -/
theorem traceCovPair_eq_integral_diag {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
    (hσ : ∀ f g : FunctionalSpace, ⟪covOperator P χ s₁ s₂ f, g⟫_ℝ =
      ∫ t : Set.Icc (0 : ℝ) 1,
        (∫ u : Set.Icc (0 : ℝ) 1, σ (t, u) * f u ∂unitIntervalMeas) * g t ∂unitIntervalMeas) :
    traceCovPair P χ s₁ s₂ = ∫ t : Set.Icc (0 : ℝ) 1, σ (t, t) ∂unitIntervalMeas :=
  (traceCovPair_eq_operatorTrace P χ h₁ h₂).trans
    (covOperator_eq_kernelIntegralCLM_of_inner_eq P χ h₁ h₂ σ hσ).2

/-- Interval-integral form of `traceCovPair_eq_integral_diag`:
$\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) = \int_0^1 \mathrm{diag}(t)\,\mathrm{d}t$. -/
theorem traceCovPair_eq_intervalIntegral_diag {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
    {diag : ℝ → ℝ} (hdiag : ∀ t : Set.Icc (0 : ℝ) 1, σ (t, t) = diag t)
    (hσ : ∀ f g : FunctionalSpace, ⟪covOperator P χ s₁ s₂ f, g⟫_ℝ =
      ∫ t : Set.Icc (0 : ℝ) 1,
        (∫ u : Set.Icc (0 : ℝ) 1, σ (t, u) * f u ∂unitIntervalMeas) * g t ∂unitIntervalMeas) :
    traceCovPair P χ s₁ s₂ = ∫ t in (0 : ℝ)..1, diag t :=
  (traceCovPair_eq_operatorTrace P χ h₁ h₂).trans
    (covOperator_eq_kernelIntegralCLM_of_inner_eq_intervalIntegral P χ h₁ h₂ σ hdiag hσ).2

/-- Vanishing of `traceCovPair` for independent functional random variables:
if $\chi_{\bm{s}_1}$ and $\chi_{\bm{s}_2}$ are independent with respect to the Borel
$\sigma$-algebra on `FunctionalSpace`, then $\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) = 0$. -/
theorem traceCovPair_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (hind : @ProbabilityTheory.IndepFun Ω FunctionalSpace FunctionalSpace _
      (borel FunctionalSpace) (borel FunctionalSpace) (χ s₁) (χ s₂) P) :
    traceCovPair P χ s₁ s₂ = 0 := by
  obtain ⟨b⟩ := exists_hilbertBasis_nat_functionalSpace
  rw [traceCovPair_eq_tsum_basis P χ h₁ h₂ b]
  have hterm : ∀ k : ℕ, ⟪covOperator P χ s₁ s₂ (b k), b k⟫_ℝ = 0 := fun k ↦ by
    rw [inner_covOperator_eq P χ h₁ h₂ (b k) (b k)]
    let _ : MeasurableSpace FunctionalSpace := borel FunctionalSpace
    let _ : BorelSpace FunctionalSpace := ⟨rfl⟩
    let φk : FunctionalSpace → ℝ := fun x ↦ ⟪x - meanFunc P χ s₁, b k⟫_ℝ
    let ψk : FunctionalSpace → ℝ := fun y ↦ ⟪y - meanFunc P χ s₂, b k⟫_ℝ
    have hφ_meas : Measurable φk := (by fun_prop : Continuous φk).measurable
    have hψ_meas : Measurable ψk := (by fun_prop : Continuous ψk).measurable
    have hind_k : ProbabilityTheory.IndepFun (φk ∘ χ s₁) (ψk ∘ χ s₂) P :=
      @ProbabilityTheory.IndepFun.comp _ FunctionalSpace FunctionalSpace ℝ ℝ _ P (χ s₁) (χ s₂)
        (borel FunctionalSpace) (borel FunctionalSpace) _ _ φk ψk hind hφ_meas hψ_meas
    have hX_ae : AEStronglyMeasurable (φk ∘ χ s₁) P :=
      (memLp_inner_const (h₁.sub (memLp_const _)) (b k)).aestronglyMeasurable
    have hY_ae : AEStronglyMeasurable (ψk ∘ χ s₂) P :=
      (memLp_inner_const (h₂.sub (memLp_const _)) (b k)).aestronglyMeasurable
    have hint_prod :
        (∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, b k⟫_ℝ * ⟪χ s₂ ω - meanFunc P χ s₂, b k⟫_ℝ ∂P) =
          (∫ ω, φk (χ s₁ ω) ∂P) * ∫ ω, ψk (χ s₂ ω) ∂P :=
      hind_k.integral_mul_eq_mul_integral hX_ae hY_ae
    have hzero_mean : ∫ ω, φk (χ s₁ ω) ∂P = 0 := by
      have hint1 : Integrable (fun ω ↦ χ s₁ ω - meanFunc P χ s₁) P :=
        (h₁.integrable one_le_two).sub (integrable_const _)
      change ∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, b k⟫_ℝ ∂P = 0
      rw [show (fun ω ↦ ⟪χ s₁ ω - meanFunc P χ s₁, b k⟫_ℝ) =
          fun ω ↦ ⟪b k, χ s₁ ω - meanFunc P χ s₁⟫_ℝ from funext fun _ ↦ real_inner_comm _ _,
        integral_inner hint1 (b k),
        integral_sub (h₁.integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, ← meanFunc_apply,
        sub_self, inner_zero_right]
    rw [hint_prod, hzero_mean, zero_mul]
  simp [hterm]

/-- Under isotropy, the pairwise trace-covariogram $\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2)$
depends only on the Euclidean distance $\|\bm{s}_1 - \bm{s}_2\|$. -/
theorem traceCovPair_eq_of_norm_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ)
    {s₁ s₂ s₁' s₂' : EuclideanSpace ℝ (Fin d)} (hnorm : ‖s₁ - s₂‖ = ‖s₁' - s₂'‖) :
    traceCovPair P χ s₁ s₂ = traceCovPair P χ s₁' s₂' := by
  rw [traceCovPair_eq_operatorTrace P χ
      (hχ.weaklyStationary.memLp s₁) (hχ.weaklyStationary.memLp s₂),
    traceCovPair_eq_operatorTrace P χ
      (hχ.weaklyStationary.memLp s₁') (hχ.weaklyStationary.memLp s₂'),
    hχ.covOperator_eq_of_norm_eq hnorm]

/-- Isotropic trace-covariogram $\sigma_{\mathrm{tr}}(h)$ as a function of lag distance
$h \in \mathbb{R}$. -/
def isoTraceCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (h : ℝ) : ℝ :=
  if hd : 0 < d then traceCovPair P χ (EuclideanSpace.single ⟨0, hd⟩ h) 0 else 0

/-- Definitional characterization of `isoTraceCov`. -/
theorem isoTraceCov_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (h : ℝ) :
    isoTraceCov P χ h =
      if hd : 0 < d then traceCovPair P χ (EuclideanSpace.single ⟨0, hd⟩ h) 0 else 0 := by rfl

/-- Evaluation of `isoTraceCov` when $d \ge 1$. -/
theorem isoTraceCov_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (h : ℝ) :
    isoTraceCov P χ h = traceCovPair P χ (EuclideanSpace.single (0 : Fin d) h) 0 :=
  dite_eq_left (NeZero.pos d)

/-- At lag $h = 0$ (for $d \ge 1$),
$\sigma_{\mathrm{tr}}(0) = \sigma_{\mathrm{tr}}(\bm{0}, \bm{0})$. -/
theorem isoTraceCov_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) :
    isoTraceCov P χ 0 = traceCovPair P χ 0 0 := by
  rw [isoTraceCov_apply, show EuclideanSpace.single (𝕜 := ℝ) (0 : Fin d) (0 : ℝ) = 0 by ext i; simp]

private lemma norm_single_zero_sub_zero {d : ℕ} [NeZero d] (h : ℝ) :
    ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin d) h - 0‖ = |h| := by
  rw [sub_zero, EuclideanSpace.norm_eq, Finset.sum_eq_single (0 : Fin d)]
  · simp [Real.sqrt_sq_eq_abs]
  · intro i _ hi; simp [hi]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- For an isotropic functional random field ($d \ge 1$),
$\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) = \sigma_{\mathrm{tr}}(\|\bm{s}_1 - \bm{s}_2\|)$. -/
theorem isoTraceCov_norm_sub_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (P : Measure Ω) [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovPair P χ s₁ s₂ = isoTraceCov P χ ‖s₁ - s₂‖ := by
  rw [isoTraceCov_apply]; refine traceCovPair_eq_of_norm_eq P χ hχ ?_
  rw [norm_single_zero_sub_zero, abs_of_nonneg (norm_nonneg (s₁ - s₂))]

/-- Cauchy–Schwarz bound on the pairwise trace-covariogram under weak stationarity:
$|\sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2)| \le \sigma_{\mathrm{tr}}(\bm{0}, \bm{0})$. -/
theorem abs_traceCovPair_le_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsWeaklyStationaryFunctionalField P χ) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    |traceCovPair P χ s₁ s₂| ≤ traceCovPair P χ 0 0 := by
  let μ₁ := meanFunc P χ s₁; let μ₂ := meanFunc P χ s₂
  have h1 : MemLp (fun ω ↦ ‖χ s₁ ω - μ₁‖) 2 P := ((hχ.memLp s₁).sub (memLp_const μ₁)).norm
  have h2 : MemLp (fun ω ↦ ‖χ s₂ ω - μ₂‖) 2 P := ((hχ.memLp s₂).sub (memLp_const μ₂)).norm
  let u₁ := h1.toLp (fun ω ↦ ‖χ s₁ ω - μ₁‖); let u₂ := h2.toLp (fun ω ↦ ‖χ s₂ ω - μ₂‖)
  have hnorm_eq : ∀ (s : EuclideanSpace ℝ (Fin d))
      (hs : MemLp (fun ω ↦ ‖χ s ω - meanFunc P χ s‖) 2 P),
      ‖hs.toLp (fun ω ↦ ‖χ s ω - meanFunc P χ s‖)‖ = √(traceCovPair P χ 0 0) := fun s hs ↦ by
    have hdiag : traceCovPair P χ s s = traceCovPair P χ 0 0 := by
      rw [traceCovPair_eq_operatorTrace P χ (hχ.memLp s) (hχ.memLp s),
        traceCovPair_eq_operatorTrace P χ (hχ.memLp 0) (hχ.memLp 0), hχ.covOperator_self_eq_zero s]
    have hsq : ‖hs.toLp (fun ω ↦ ‖χ s ω - meanFunc P χ s‖)‖ ^ 2 = traceCovPair P χ 0 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hdiag, traceCovPair_apply]
      refine integral_congr_ae ?_; filter_upwards [hs.coeFn_toLp] with ω hω
      change ⟪(hs.toLp _) ω, (hs.toLp _) ω⟫_ℝ = _
      rw [hω, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hint12 : Integrable (fun ω ↦ ‖χ s₁ ω - μ₁‖ * ‖χ s₂ ω - μ₂‖) P :=
    memLp_one_iff_integrable.1 (h1.mul h2)
  have hu_eq : ⟪u₁, u₂⟫_ℝ = ∫ ω, ‖χ s₁ ω - μ₁‖ * ‖χ s₂ ω - μ₂‖ ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with ω hω₁ hω₂
    change ⟪u₁ ω, u₂ ω⟫_ℝ = _; rw [hω₁, hω₂, RCLike.inner_apply, conj_trivial, mul_comm]
  have hle_int : |traceCovPair P χ s₁ s₂| ≤ ⟪u₁, u₂⟫_ℝ := by
    rw [traceCovPair_apply, ← Real.norm_eq_abs, hu_eq]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hint12
      (.of_forall fun ω ↦ norm_inner_le_norm (χ s₁ ω - μ₁) (χ s₂ ω - μ₂)))
  exact hle_int.trans ((real_inner_le_norm u₁ u₂).trans_eq (by
    rw [hnorm_eq s₁ h1, hnorm_eq s₂ h2]
    exact Real.mul_self_sqrt (integral_nonneg fun _ ↦ real_inner_self_nonneg)))

/-- Cauchy–Schwarz bound on the isotropic trace-covariogram:
$|\sigma_{\mathrm{tr}}(h)| \le \sigma_{\mathrm{tr}}(0)$ for $h \ge 0$. -/
theorem abs_isoTraceCov_le_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ) {h : ℝ} (hh : 0 ≤ h) :
    |isoTraceCov P χ h| ≤ isoTraceCov P χ 0 := by
  have hnorm : ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin d) h - 0‖ = h :=
    (norm_single_zero_sub_zero h).trans (abs_of_nonneg hh)
  rw [← hnorm, ← isoTraceCov_norm_sub_eq P χ hχ, isoTraceCov_zero]
  exact abs_traceCovPair_le_zero P χ hχ.weaklyStationary _ 0

/-- Upper bound $\sigma_{\mathrm{tr}}(h) \le \sigma_{\mathrm{tr}}(0)$ on the isotropic
trace-covariogram for $h \ge 0$. -/
theorem isoTraceCov_le_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ) {h : ℝ} (hh : 0 ≤ h) :
    isoTraceCov P χ h ≤ isoTraceCov P χ 0 :=
  (le_abs_self _).trans (abs_isoTraceCov_le_zero P χ hχ hh)

/-- Nonnegativity of the zero-lag trace-covariogram:
$0 \le \sigma_{\mathrm{tr}}(\bm{0}, \bm{0})$. -/
theorem traceCovPair_zero_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) :
    0 ≤ traceCovPair P χ 0 0 := integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- Strict positivity $0 < \sigma_{\mathrm{tr}}(\bm{0}, \bm{0})$ whenever $\chi_{\bm{0}}$ is
not $P$-almost surely constant. -/
theorem traceCovPair_zero_pos_of_not_ae_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (h0 : MemLp (χ 0) 2 P) (hnc : ¬ ∃ c : FunctionalSpace, χ 0 =ᵐ[P] fun _ ↦ c) :
    0 < traceCovPair P χ 0 0 := by
  refine lt_of_le_of_ne (traceCovPair_zero_nonneg P χ) (fun heq ↦ hnc ?_)
  let μ₀ := meanFunc P χ 0; have hX : MemLp (fun ω ↦ χ 0 ω - μ₀) 2 P := h0.sub (memLp_const μ₀)
  rw [traceCovPair_apply, show (fun ω ↦ ⟪χ 0 ω - μ₀, χ 0 ω - μ₀⟫_ℝ) = fun ω ↦ ‖χ 0 ω - μ₀‖ ^ 2
    from funext fun ω ↦ real_inner_self_eq_norm_sq _] at heq
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hX.norm.integrable_sq).1
    heq.symm
  exact ⟨μ₀, hae0.mono fun ω hω ↦ sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hω))⟩

/-- Pairwise trace-variogram
$\gamma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) =
\frac{1}{2} \mathbb{E}[\|\chi_{\bm{s}_1} - \chi_{\bm{s}_2}\|_{\mathcal{H}}^2]$. -/
def traceVariogramPair {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ∫ ω, ‖χ s₁ ω - χ s₂ ω‖ ^ 2 ∂P

/-- Definitional characterization of `traceVariogramPair`. -/
theorem traceVariogramPair_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceVariogramPair P χ s₁ s₂ = (1 / 2 : ℝ) * ∫ ω, ‖χ s₁ ω - χ s₂ ω‖ ^ 2 ∂P := by rfl

/-- Pointwise evaluation of `traceVariogramPair`. -/
theorem traceVariogramPair_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceVariogramPair P χ s₁ s₂ = (1 / 2 : ℝ) * ∫ ω, ‖χ s₁ ω - χ s₂ ω‖ ^ 2 ∂P := by rfl

/-- Isotropic trace-variogram $\gamma_{\mathrm{tr}}(h)$ as a function of lag distance
$h \in \mathbb{R}$. -/
def isoTraceVariogram {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (h : ℝ) : ℝ :=
  if hd : 0 < d then traceVariogramPair P χ (EuclideanSpace.single ⟨0, hd⟩ h) 0 else 0

/-- Definitional characterization of `isoTraceVariogram`. -/
theorem isoTraceVariogram_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (h : ℝ) :
    isoTraceVariogram P χ h =
      if hd : 0 < d then traceVariogramPair P χ (EuclideanSpace.single ⟨0, hd⟩ h) 0 else 0 := by
  rfl

/-- Evaluation of `isoTraceVariogram` when $d \ge 1$. -/
theorem isoTraceVariogram_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (h : ℝ) :
    isoTraceVariogram P χ h = traceVariogramPair P χ (EuclideanSpace.single (0 : Fin d) h) 0 :=
  dite_eq_left (NeZero.pos d)

/-- Trace-variogram / trace-covariogram identity under weak stationarity:
$\gamma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2) =
\sigma_{\mathrm{tr}}(\bm{0}, \bm{0}) - \sigma_{\mathrm{tr}}(\bm{s}_1, \bm{s}_2)$. -/
theorem traceVariogramPair_eq_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsWeaklyStationaryFunctionalField P χ) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    traceVariogramPair P χ s₁ s₂ = traceCovPair P χ 0 0 - traceCovPair P χ s₁ s₂ := by
  let μ := meanFunc P χ s₁; have hμ_eq : meanFunc P χ s₂ = μ := (hχ.meanFunc_eq s₁ s₂).symm
  have hX : MemLp (fun ω ↦ χ s₁ ω - μ) 2 P := (hχ.memLp s₁).sub (memLp_const μ)
  have hY : MemLp (fun ω ↦ χ s₂ ω - μ) 2 P := (hχ.memLp s₂).sub (memLp_const μ)
  have h_inner_int : Integrable (fun ω ↦ ⟪χ s₁ ω - μ, χ s₂ ω - μ⟫_ℝ) P :=
    (memLp_one_iff_integrable.1 (hX.norm.mul hY.norm)).mono
      (continuous_inner.comp_aestronglyMeasurable
        (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable))
      (.of_forall fun ω ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_inner_le_norm (χ s₁ ω - μ) (χ s₂ ω - μ))
  let f1 : Ω → ℝ := fun ω ↦ ‖χ s₁ ω - μ‖ ^ 2 - 2 * ⟪χ s₁ ω - μ, χ s₂ ω - μ⟫_ℝ
  let f2 : Ω → ℝ := fun ω ↦ ‖χ s₂ ω - μ‖ ^ 2
  have hexp : (fun ω ↦ ‖χ s₁ ω - χ s₂ ω‖ ^ 2) = fun ω ↦ f1 ω + f2 ω := by
    ext ω; dsimp only [f1, f2]
    have hsub : χ s₁ ω - χ s₂ ω = (χ s₁ ω - μ) - (χ s₂ ω - μ) := by abel
    rw [hsub, norm_sub_sq_real]
  have hdiag_int : ∀ s : EuclideanSpace ℝ (Fin d),
      (∫ ω, ‖χ s ω - meanFunc P χ s‖ ^ 2 ∂P) = traceCovPair P χ 0 0 := fun s ↦ by
    have htr : traceCovPair P χ s s = traceCovPair P χ 0 0 := by
      rw [traceCovPair_eq_operatorTrace P χ (hχ.memLp s) (hχ.memLp s),
        traceCovPair_eq_operatorTrace P χ (hχ.memLp 0) (hχ.memLp 0), hχ.covOperator_self_eq_zero s]
    rw [← htr, traceCovPair_apply]
    exact integral_congr_ae (.of_forall fun ω ↦ (real_inner_self_eq_norm_sq _).symm)
  have hint1 := hX.norm.integrable_sq; have hint2 := h_inner_int.const_mul 2
  have hint_f1 : Integrable f1 P := hint1.sub hint2
  rw [traceVariogramPair_apply, hexp, integral_add hint_f1 hY.norm.integrable_sq,
    integral_sub hint1 hint2, integral_const_mul, hdiag_int s₁,
    show (∫ ω, ⟪χ s₁ ω - μ, χ s₂ ω - μ⟫_ℝ ∂P) = traceCovPair P χ s₁ s₂ by
      rw [traceCovPair_apply, hμ_eq],
    show (∫ ω, f2 ω ∂P) = traceCovPair P χ 0 0 by simpa [f2, hμ_eq] using hdiag_int s₂]
  ring

/-- Isotropic trace-variogram identity:
$\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$ for $h \ge 0$. -/
theorem isoTraceVariogram_eq_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ) {h : ℝ} (hh : 0 ≤ h) :
    isoTraceVariogram P χ h = isoTraceCov P χ 0 - isoTraceCov P χ h := by
  have hnorm : ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin d) h - 0‖ = h :=
    (norm_single_zero_sub_zero h).trans (abs_of_nonneg hh)
  rw [isoTraceVariogram_apply, traceVariogramPair_eq_sub P χ hχ.weaklyStationary,
    ← isoTraceCov_zero, isoTraceCov_norm_sub_eq P χ hχ _ 0, hnorm]

end StationarityAndTraceSummaries

end Papers.arxiv_2601_20812
