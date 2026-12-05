module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04950.MildSolution
public import Papers.arxiv_2606_04950.SpatialAsymptotics
public import Papers.arxiv_2606_04950.TemporalEstimates

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Spatial Stationarity, Correlation Cusp, and Sample-Path Hölder Regularity

This module formalizes under standard Lean axioms the stochastic-process corollaries for the
mild random-field solution `tricomiMildSolution` of the stochastic Tricomi Cauchy problem in
`arXiv:2606.04950`:

1. **Spatial second-order stationarity, correlation cusp asymptotic, and continuous/Hölder
   modification** (Corollary 1.2): for every fixed `t > 0`, the spatial slice `x ↦ U(t, x)` has
   zero expectation and shift-invariant covariance `(1 / π) * ∫_0^∞ cos(ρ |x - y|) K_t(ρ) dρ`,
   its spatial correlation function satisfies `r_t(h) = 1 - α_t |h| + o(|h|)` as `h → 0` with
   `α_t = π / (2 ∫_0^∞ K_t(ρ) dρ) > 0`, its increment second moment grows at most linearly in
   `|x - y|`, and the process admits a unique continuous Gaussian modification whose sample paths
   are locally `γ`-Hölder on `ℝ` (and `γ`-Hölder on `[-K, K]`) for every `0 < γ < 1 / 2`.
2. **Temporal `p`-th moment increment scaling and Hölder regularity** (Corollary 1.3): for every
   fixed `x ∈ ℝ` and finite horizon `T ≥ 0`, the increment second moment satisfies
   `𝔼[(U(t, x) - U(s, x))^2] ≤ C |t - s|` on `[0, T]`, Gaussianity yields
   `𝔼[|U(t, x) - U(s, x)|^p] ≤ C_p |t - s|^{p / 2}` for all `p ≥ 1`, and Kolmogorov continuity
   produces a unique continuous Gaussian modification on `[0, ∞)` whose paths are `γ`-Hölder on
   every `[0, T]` (and locally `γ`-Hölder on `[0, ∞)`) for every `0 < γ < 1 / 2`.
3. **Joint intended-domain non-vacuity witness**: verifies all hypotheses and conclusions
   simultaneously on the canonical infinite Gaussian product space with the Laguerre half-line
   orthonormal basis.

## Main declarations

* `Papers.arxiv_2606_04950.covariance_tricomiMildSolution_eq_kernel`,
  `Papers.arxiv_2606_04950.covariance_tricomiMildSolution_shift`,
  `Papers.arxiv_2606_04950.covariance_tricomiMildSolution_shift'`,
  `Papers.arxiv_2606_04950.corr_tricomiMildSolution_eq`,
  `Papers.arxiv_2606_04950.isLittleO_corr_tricomiMildSolution_space`,
  `Papers.arxiv_2606_04950.exists_integral_sq_sub_tricomiMildSolution_space_le`,
  `Papers.arxiv_2606_04950.exists_continuousModification_tricomiMildSolution_space`: spatial
  stationarity, correlation cusp expansion, linear increment bound, and continuous/Hölder
  modification for fixed `t ≥ 0` (`t > 0` for the correlation ratio).
* `Papers.arxiv_2606_04950.exists_integral_sq_sub_tricomiMildSolution_time_le`,
  `Papers.arxiv_2606_04950.exists_integral_rpow_sub_tricomiMildSolution_time_le`,
  `Papers.arxiv_2606_04950.exists_holderModification_tricomiMildSolution_time`: temporal
  second-moment linear bound, `p`-th moment scaling, and continuous `γ`-Hölder modification for
  `γ < 1 / 2`.
* `Papers.arxiv_2606_04950.canon_tricomiMildSolution_corollaries`: joint canonical witness on
  `(stdGaussianArraySpace, stdGaussianArrayMeasure)` with `laguerreHalfLineBasis`.

## Source correspondence

* `Additive_Tricomi.tex`:
  - Section 1, Corollary 1.2 (`\label{corollary}`, `\eqref{cov}`, lines 298–320) and Section 3
    (`\label{proof corollary}`, `\eqref{r}`, lines 476–918):
    `covariance_tricomiMildSolution_eq_kernel`, `covariance_tricomiMildSolution_shift`,
    `covariance_tricomiMildSolution_shift'`, `corr_tricomiMildSolution_eq`,
    `isLittleO_corr_tricomiMildSolution_space`,
    `exists_integral_sq_sub_tricomiMildSolution_space_le`,
    `exists_continuousModification_tricomiMildSolution_space`.
  - Section 1, Corollary 1.3 (`\label{corollary2}`, lines 322–335) and Section 4
    (`\label{proof corollary2}`, lines 920–1100):
    `exists_integral_sq_sub_tricomiMildSolution_time_le`,
    `exists_integral_rpow_sub_tricomiMildSolution_time_le`,
    `exists_holderModification_tricomiMildSolution_time`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Asymptotics ENNReal NNReal Real

namespace Papers.arxiv_2606_04950

section SpatialCorollary
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}

/-- **Spatial covariance in terms of `tricomiEnergyKernel`**: for `t ≥ 0` and `x, y ∈ ℝ`,
`covariance (U(t, x)) (U(t, y)) P = (1 / π) * ∫ ρ in Ioi 0, cos(ρ * |x - y|) * K_t(ρ)`. -/
theorem covariance_tricomiMildSolution_eq_kernel
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    covariance (tricomiMildSolution ψ z t x) (tricomiMildSolution ψ z t y) P =
      (1 / Real.pi) *
        ∫ ρ in Set.Ioi (0 : ℝ), Real.cos (ρ * |x - y|) * tricomiEnergyKernel t ρ := by
  rw [covariance_tricomiMildSolution_space hz hψ ht x y]
  simp_rw [tricomiEnergyKernel_def]

/-- **Spatial shift invariance of covariance (origin form)**: for `t ≥ 0` and `x, h ∈ ℝ`,
`covariance (U(t, x + h)) (U(t, x)) P = covariance (U(t, h)) (U(t, 0)) P`. Combined with
`integral_tricomiMildSolution`, this establishes second-order stationarity of `x ↦ U(t, x)`. -/
theorem covariance_tricomiMildSolution_shift
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x h : ℝ) :
    covariance (tricomiMildSolution ψ z t (x + h)) (tricomiMildSolution ψ z t x) P =
      covariance (tricomiMildSolution ψ z t h) (tricomiMildSolution ψ z t 0) P := by
  rw [covariance_tricomiMildSolution_space hz hψ ht (x + h) x,
    covariance_tricomiMildSolution_space hz hψ ht h 0, add_sub_cancel_left, sub_zero]

/-- **Spatial translation invariance of two-point covariance**: for `t ≥ 0` and `x, y, h ∈ ℝ`,
`covariance (U(t, x + h)) (U(t, y + h)) P = covariance (U(t, x)) (U(t, y)) P`. -/
theorem covariance_tricomiMildSolution_shift'
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x y h : ℝ) :
    covariance (tricomiMildSolution ψ z t (x + h)) (tricomiMildSolution ψ z t (y + h)) P =
      covariance (tricomiMildSolution ψ z t x) (tricomiMildSolution ψ z t y) P := by
  rw [covariance_tricomiMildSolution_space hz hψ ht (x + h) (y + h),
    covariance_tricomiMildSolution_space hz hψ ht x y, add_sub_add_right_eq_sub]

/-- **Exact spatial correlation function identity**: for `t > 0` and `x, h ∈ ℝ`, the correlation
ratio `covariance (U(t, x + h)) (U(t, x)) P / variance (U(t, x)) P` coincides with
`tricomiSpatialCorr t h` (independent of `x`, with the `1 / π` prefactor cancelling identically). -/
theorem corr_tricomiMildSolution_eq
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 < t) (x h : ℝ) :
    covariance (tricomiMildSolution ψ z t (x + h)) (tricomiMildSolution ψ z t x) P /
        variance (tricomiMildSolution ψ z t x) P =
      tricomiSpatialCorr t h := by
  rw [covariance_tricomiMildSolution_eq_kernel hz hψ ht.le (x + h) x,
    variance_tricomiMildSolution hz hψ ht.le x, tricomiSpatialCorr_def, add_sub_cancel_left]
  simp_rw [← tricomiEnergyKernel_def]
  exact mul_div_mul_left _ _ (div_ne_zero one_ne_zero Real.pi_ne_zero)

/-- **Spatial correlation cusp asymptotic**: for every `t > 0` and `x ∈ ℝ`,
`covariance (U(t, x + h)) (U(t, x)) P / variance (U(t, x)) P = 1 - α_t |h| + o(|h|)` as
`h → 0`, where `α_t = tricomiSpatialSlope t > 0`. -/
theorem isLittleO_corr_tricomiMildSolution_space
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (fun h : ℝ ↦
      covariance (tricomiMildSolution ψ z t (x + h)) (tricomiMildSolution ψ z t x) P /
          variance (tricomiMildSolution ψ z t x) P -
        (1 - tricomiSpatialSlope t * |h|)) =o[𝓝 0]
      (fun h : ℝ ↦ |h|) := by
  simpa only [corr_tricomiMildSolution_eq hz hψ ht x] using isLittleO_tricomiSpatialCorr ht

/-- **Global linear bound in `|x - y|` on the spatial second-moment increment**: for every
`t ≥ 0`, there exists `C ≥ 0` such that
`∫ ω, (U(t, x, ω) - U(t, y, ω)) ^ 2 ∂P ≤ C * |x - y|` for all `x, y ∈ ℝ`. -/
theorem exists_integral_sq_sub_tricomiMildSolution_space_le
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ C ≥ 0, ∀ x y : ℝ,
      ∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z t y ω) ^ 2 ∂P ≤
        C * |x - y| := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_integral_one_sub_cos_mul_tricomiEnergyKernel_le ht
  refine ⟨(2 / Real.pi) * C₀, by positivity, fun x y ↦ ?_⟩
  rw [integral_sq_sub_tricomiMildSolution_space hz hψ ht x y]
  simp_rw [← tricomiEnergyKernel_def]
  have hbd := hC₀ |x - y|
  rw [abs_abs] at hbd
  calc
    (2 / Real.pi) *
        ∫ ρ in Set.Ioi (0 : ℝ), (1 - Real.cos (ρ * |x - y|)) * tricomiEnergyKernel t ρ
      ≤ (2 / Real.pi) * (C₀ * |x - y|) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((2 / Real.pi) * C₀) * |x - y| := by ring

/-- **Existence and uniqueness of continuous (and locally `γ`-Hölder, `γ < 1 / 2`) spatial
modification**: for every `t ≥ 0`, the spatial process `x ↦ U(t, x)` admits a Gaussian
`P`-modification `Y : ℝ → Ω → ℝ` whose sample paths are everywhere continuous on `ℝ` and locally
`γ`-Hölder on `ℝ` (and `γ`-Hölder on `[-K, K]` for `K ≥ 0`) for every `0 < γ < 1 / 2`, unique up
to `Indistinguishable P`. -/
theorem exists_continuousModification_tricomiMildSolution_space
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ Y : ℝ → Ω → ℝ,
      IsModification P (fun x : ℝ ↦ tricomiMildSolution ψ z t x) Y ∧
      IsGaussianProcess Y P ∧
      (∀ ω : Ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ K : ℝ, 0 ≤ K → MemHolderOn γ (Y · ω) (Set.Icc (-K) K)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ → Ω → ℝ, IsModification P (fun x : ℝ ↦ tricomiMildSolution ψ z t x) Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_integral_sq_sub_tricomiMildSolution_space_le hz hψ ht
  exact exists_holderModification_real_of_isGaussianProcess
    (isGaussianProcess_tricomiMildSolution_space hz hψ ht)
    (integral_tricomiMildSolution hz hψ ht)
    (fun _ _ ↦ ⟨C, hC_nn, fun x y _ _ ↦ hC x y⟩)

end SpatialCorollary

section TemporalCorollary
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}

/-- **Compact-horizon linear second-moment temporal increment bound**: for every `T ≥ 0` and
`x ∈ ℝ`, there exists `C ≥ 0` such that
`∫ ω, (U(t, x, ω) - U(s, x, ω)) ^ 2 ∂P ≤ C * |t - s|` for all `s, t ∈ [0, T]`. -/
theorem exists_integral_sq_sub_tricomiMildSolution_time_le
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    ∃ C ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ T → 0 ≤ t → t ≤ T →
      ∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2 ∂P ≤
        C * |t - s| := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_temporalIncrementKernel_le T hT
  refine ⟨(1 / Real.pi) * C₀, by positivity, fun s t hs0 hsT ht0 htT ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [integral_sq_sub_tricomiMildSolution_time hz hψ hs0 hst x,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    calc
      (1 / Real.pi) * ∫ ρ in Set.Ioi (0 : ℝ),
          ((∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
            (∫ r in s..t, (tricomiPropagator t r ρ) ^ 2))
        ≤ (1 / Real.pi) * (C₀ * (t - s)) :=
          mul_le_mul_of_nonneg_left (hC₀ s t hs0 hst htT) (by positivity)
      _ = ((1 / Real.pi) * C₀) * (t - s) := by ring
  · have hsq_symm :
        (fun ω ↦ (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2) =
          fun ω ↦ (tricomiMildSolution ψ z s x ω - tricomiMildSolution ψ z t x ω) ^ 2 :=
      funext fun _ ↦ sub_sq_comm _ _
    rw [hsq_symm, integral_sq_sub_tricomiMildSolution_time hz hψ ht0 hts x, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    calc
      (1 / Real.pi) * ∫ ρ in Set.Ioi (0 : ℝ),
          ((∫ r in (0 : ℝ)..t, (tricomiPropagator s r ρ - tricomiPropagator t r ρ) ^ 2) +
            (∫ r in t..s, (tricomiPropagator s r ρ) ^ 2))
        ≤ (1 / Real.pi) * (C₀ * (s - t)) :=
          mul_le_mul_of_nonneg_left (hC₀ t s ht0 hts hsT) (by positivity)
      _ = ((1 / Real.pi) * C₀) * (s - t) := by ring

/-- **Compact-horizon `p`-th moment temporal increment scaling**: for every `p ≥ 1`, `T ≥ 0`,
and `x ∈ ℝ`, there exists `C ≥ 0` such that
`∫ ω, |U(t, x, ω) - U(s, x, ω)| ^ p ∂P ≤ C * |t - s| ^ (p / 2)` for all `s, t ∈ [0, T]`. -/
theorem exists_integral_rpow_sub_tricomiMildSolution_time_le
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {p : ℝ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    ∃ C ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ T → 0 ≤ t → t ≤ T →
      ∫ ω, |tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω| ^ p ∂P ≤
        C * |t - s| ^ (p / 2) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_integral_sq_sub_tricomiMildSolution_time_le hz hψ hT x
  refine ⟨stdGaussianAbsMoment p * C₂ ^ (p / 2),
    mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hC₂_nn _),
    fun s t hs0 hsT ht0 htT ↦ ?_⟩
  let s' : ℝ≥0 := ⟨s, hs0⟩
  let t' : ℝ≥0 := ⟨t, ht0⟩
  have hmom := integral_abs_sub_rpow_of_isGaussianProcess
    (isGaussianProcess_tricomiMildSolution_time hz hψ x)
    (fun u : ℝ≥0 ↦ integral_tricomiMildSolution hz hψ u.2 x) hp_pos s' t'
  change ∫ ω, |tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω| ^ p ∂P =
    stdGaussianAbsMoment p *
      (∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2 ∂P) ^ (p / 2)
    at hmom
  have hsec_nn :
      0 ≤ ∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hrpow :
      (∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2 ∂P) ^ (p / 2) ≤
        C₂ ^ (p / 2) * |t - s| ^ (p / 2) :=
    (Real.rpow_le_rpow hsec_nn (hC₂ s t hs0 hsT ht0 htT) (half_pos hp_pos).le).trans_eq
      (Real.mul_rpow hC₂_nn (abs_nonneg _))
  rw [hmom, mul_assoc]
  exact mul_le_mul_of_nonneg_left hrpow (stdGaussianAbsMoment_nonneg p)

/-- **Existence and uniqueness of continuous `γ`-Hölder (`γ < 1 / 2`) temporal modification**:
for every fixed `x ∈ ℝ`, the temporal process `(t : ℝ≥0) ↦ U(t, x)` admits a Gaussian
`P`-modification `Y : ℝ≥0 → Ω → ℝ` whose sample paths are everywhere continuous on `ℝ≥0` and
everywhere `γ`-Hölder on `Icc 0 T` (and locally `γ`-Hölder on `ℝ≥0`) for every `0 < γ < 1 / 2`,
unique up to `Indistinguishable P`. -/
theorem exists_holderModification_tricomiMildSolution_time
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ) (x : ℝ) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      IsModification P (fun t : ℝ≥0 ↦ tricomiMildSolution ψ z (t : ℝ) x) Y ∧
      IsGaussianProcess Y P ∧
      (∀ ω : Ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ T : ℝ≥0, MemHolderOn γ (Y · ω) (Set.Icc 0 T)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ≥0 → Ω → ℝ,
        IsModification P (fun t : ℝ≥0 ↦ tricomiMildSolution ψ z (t : ℝ) x) Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  exact exists_holderModification_nnreal_of_isGaussianProcess
    (isGaussianProcess_tricomiMildSolution_time hz hψ x)
    (fun t : ℝ≥0 ↦ integral_tricomiMildSolution hz hψ t.2 x)
    (fun T : ℝ≥0 ↦
      let ⟨C, hC_nn, hC⟩ := exists_integral_sq_sub_tricomiMildSolution_time_le hz hψ T.2 x
      ⟨C, hC_nn, fun s t hs ht ↦ hC (s : ℝ) (t : ℝ) s.2 hs t.2 ht⟩)

end TemporalCorollary

/-- **Joint Canonical Intended-Domain Non-Vacuity Witness for Corollaries 1.2 and 1.3**:
on the canonical infinite Gaussian product space `(stdGaussianArraySpace, stdGaussianArrayMeasure)`
with the Laguerre half-line orthonormal basis `laguerreHalfLineBasis` and coordinate projections
`stdGaussianArrayCoord`, at `t = 1` and `x = 0`, strict positivity of the spatial correlation cusp
slope (`0 < tricomiSpatialSlope 1`), the spatial correlation cusp expansion, existence/uniqueness of
a continuous locally `γ`-Hölder (`γ < 1 / 2`) spatial modification, and existence/uniqueness of a
continuous locally `γ`-Hölder (`γ < 1 / 2`) temporal modification hold jointly. -/
theorem canon_tricomiMildSolution_corollaries :
    0 < tricomiSpatialSlope 1 ∧
    ((fun h : ℝ ↦
      covariance
          (tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord 1 (0 + h))
          (tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord 1 0)
          stdGaussianArrayMeasure /
        variance
          (tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord 1 0)
          stdGaussianArrayMeasure -
        (1 - tricomiSpatialSlope 1 * |h|)) =o[𝓝 0]
      (fun h : ℝ ↦ |h|)) ∧
    (∃ Y : ℝ → stdGaussianArraySpace → ℝ,
      IsModification stdGaussianArrayMeasure
        (fun x : ℝ ↦ tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord 1 x) Y ∧
      IsGaussianProcess Y stdGaussianArrayMeasure ∧
      (∀ ω : stdGaussianArraySpace, Continuous (Y · ω)) ∧
      (∀ (ω : stdGaussianArraySpace) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ K : ℝ, 0 ≤ K → MemHolderOn γ (Y · ω) (Set.Icc (-K) K)) ∧
      (∀ (ω : stdGaussianArraySpace) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ → stdGaussianArraySpace → ℝ,
        IsModification stdGaussianArrayMeasure
          (fun x : ℝ ↦ tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord 1 x) Z →
        (∀ᵐ ω ∂stdGaussianArrayMeasure, Continuous (Z · ω)) → Z ≡ᵐ[stdGaussianArrayMeasure] Y)) ∧
    (∃ Y : ℝ≥0 → stdGaussianArraySpace → ℝ,
      IsModification stdGaussianArrayMeasure
        (fun t : ℝ≥0 ↦
          tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord (t : ℝ) 0) Y ∧
      IsGaussianProcess Y stdGaussianArrayMeasure ∧
      (∀ ω : stdGaussianArraySpace, Continuous (Y · ω)) ∧
      (∀ (ω : stdGaussianArraySpace) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ T : ℝ≥0, MemHolderOn γ (Y · ω) (Set.Icc 0 T)) ∧
      (∀ (ω : stdGaussianArraySpace) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ≥0 → stdGaussianArraySpace → ℝ,
        IsModification stdGaussianArrayMeasure
          (fun t : ℝ≥0 ↦
            tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord (t : ℝ) 0) Z →
        (∀ᵐ ω ∂stdGaussianArrayMeasure, Continuous (Z · ω)) → Z ≡ᵐ[stdGaussianArrayMeasure] Y)) :=
  ⟨tricomiSpatialSlope_pos zero_lt_one,
    isLittleO_corr_tricomiMildSolution_space isStdGaussianArray_stdGaussianArrayCoord
      isSmoothHalfLineONB_laguerreHalfLineBasis zero_lt_one 0,
    exists_continuousModification_tricomiMildSolution_space
      isStdGaussianArray_stdGaussianArrayCoord isSmoothHalfLineONB_laguerreHalfLineBasis
      zero_le_one,
    exists_holderModification_tricomiMildSolution_time isStdGaussianArray_stdGaussianArrayCoord
      isSmoothHalfLineONB_laguerreHalfLineBasis 0⟩

end Papers.arxiv_2606_04950

end
