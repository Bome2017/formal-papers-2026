module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.WeakDerivIncrement
public import Papers.arxiv_2609_17472.VolterraResolvent
public import Papers.arxiv_2609_17472.StochasticNormsBdg
public import Papers.arxiv_2609_17472.SincTruncatedError

/-!
# Stochastic Volterra Process Definitions and Shared Kernel / Markovian Carriers

This module locks the shared definitions and assumption predicates for stochastic Volterra
equations (SVEs), Markovian approximations, and Hurst-parameterized fractional sinc quadratures
in `arXiv:2609.17472v1`:
1. Global Lipschitz drift and diffusion coefficients (`HasLipschitzSVECoeffs`) and their automatic
   continuity, Borel measurability, and linear growth bounds.
2. Deterministic drift Volterra integrals (`sveDriftIntegralOn`, `sveDriftIntegral`), localized
   pathwise-`L²` diffusion Volterra integrals (`localVolterraStochIntegral`, coinciding `P`-almost
   surely with `volterraStochIntegral` on `VolterraStochIntegrable`), and the SVE predicates
   `IsMeasurableSVE`, `IsContinuousSVE`, and `IsContinuousConvSVE`.
3. The combined Hölder convolution kernel approximation predicate `HasConvKernelHolderApprox`.
4. Exponential-sum Markovian approximation kernels (`markovApproxKernel`, `markovReconstruct`)
   and Hurst-parameterized fractional kernels and calibrated sinc approximations (`hurstFracKernel`,
   `fracSincMNeg`, `fracSincMPos1`, `fracSincMPos2`, `fracSincNodes1`, `fracSincNodes2`,
   `fracSincKernel1`, `fracSincKernel2`, `fracAlpha`, `fracEtaTilde`, `fracEta`).

## Main declarations

* `Papers.«arxiv-2609.17472».HasLipschitzSVECoeffs`
* `Papers.«arxiv-2609.17472».sveDriftIntegralOn`, `Papers.«arxiv-2609.17472».sveDriftIntegral`
* `Papers.«arxiv-2609.17472».localVolterraStochIntegral`,
  `Papers.«arxiv-2609.17472».localVolterraStochIntegral_ae_eq_volterraStochIntegral`
* `Papers.«arxiv-2609.17472».IsMeasurableSVE`, `Papers.«arxiv-2609.17472».IsContinuousSVE`,
  `Papers.«arxiv-2609.17472».IsContinuousConvSVE`
* `Papers.«arxiv-2609.17472».HasConvKernelHolderApprox`
* `Papers.«arxiv-2609.17472».markovApproxKernel`, `Papers.«arxiv-2609.17472».markovReconstruct`
* `Papers.«arxiv-2609.17472».hurstFracKernel`, `Papers.«arxiv-2609.17472».fracSincKernel1`,
  `Papers.«arxiv-2609.17472».fracSincKernel2`, `Papers.«arxiv-2609.17472».fracAlpha`,
  `Papers.«arxiv-2609.17472».fracEtaTilde`, `Papers.«arxiv-2609.17472».fracEta`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Sections 2.2, 3.3, and 5.1–5.2:

* `\label{def:SVE_definition}`, `\label{eq:SVE_def_eq}` — `IsContinuousSVE`, `IsMeasurableSVE`.
* `\label{rmk:conv_kernels}`, `\label{eq:SVE_def_eq_conv}` — `IsContinuousConvSVE`.
* `\label{ass:lipschitz_coef}` — `HasLipschitzSVECoeffs`.
* `\label{ass:convker_holder_assu}` — `HasConvKernelHolderApprox`.
* `\label{eq:fracker_hurst}`, `\label{eq:markovian_approximation_kernel}`,
  `\label{ass:fractional_sinc}`, `\label{eq:alpha-eta-fractional}`,
  `\label{eq:eta-tilde-fractional}` — `hurstFracKernel`, `markovApproxKernel`, `fracSincKernel1`,
  `fracSincKernel2`, `fracAlpha`, `fracEtaTilde`, `fracEta`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Real

/-! ### Global Lipschitz drift and diffusion coefficients -/

/-- Global Lipschitz hypothesis on drift `b : ℝ^m → ℝ^m` and diffusion `σ : ℝ^m → ℝ^{m × d}`
(with Euclidean norm on `ℝ^m` and Frobenius norm on `ℝ^{m × d}`): `0 < L` and both `b` and `σ`
are `L`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
def HasLipschitzSVECoeffs {m d : ℕ}
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ) (L : ℝ) : Prop :=
  0 < L ∧ (∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) ∧ (∀ x y, ‖σ x - σ y‖ ≤ L * ‖x - y‖)

theorem hasLipschitzSVECoeffs_def {m d : ℕ}
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ) (L : ℝ) :
    HasLipschitzSVECoeffs b σ L =
      (0 < L ∧ (∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) ∧ (∀ x y, ‖σ x - σ y‖ ≤ L * ‖x - y‖)) := by
  rfl

@[simp, grind =]
theorem hasLipschitzSVECoeffs_iff {m d : ℕ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ} :
    HasLipschitzSVECoeffs b σ L ↔
      0 < L ∧ (∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) ∧ (∀ x y, ‖σ x - σ y‖ ≤ L * ‖x - y‖) := by
  rfl

section LipschitzProps

variable {m d : ℕ} {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}

/-- Strict positivity of the Lipschitz constant `L`. -/
theorem HasLipschitzSVECoeffs.pos (h : HasLipschitzSVECoeffs b σ L) : 0 < L := h.1

/-- `b` is `L`-Lipschitz under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.lipschitzWith_drift (h : HasLipschitzSVECoeffs b σ L) :
    LipschitzWith ⟨L, h.pos.le⟩ b := by
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact h.2.1 x y

/-- `σ` is `L`-Lipschitz under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.lipschitzWith_diffusion (h : HasLipschitzSVECoeffs b σ L) :
    LipschitzWith ⟨L, h.pos.le⟩ σ := by
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact h.2.2 x y

/-- `b` is continuous under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.continuous_drift (h : HasLipschitzSVECoeffs b σ L) : Continuous b :=
  h.lipschitzWith_drift.continuous

/-- `σ` is continuous under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.continuous_diffusion (h : HasLipschitzSVECoeffs b σ L) :
    Continuous σ :=
  h.lipschitzWith_diffusion.continuous

/-- `b` is Borel measurable under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.measurable_drift (h : HasLipschitzSVECoeffs b σ L) : Measurable b :=
  h.continuous_drift.measurable

/-- `σ` is Borel measurable under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.measurable_diffusion (h : HasLipschitzSVECoeffs b σ L) :
    Measurable σ :=
  h.continuous_diffusion.measurable

/-- Linear growth bound `‖b x‖ ≤ ‖b 0‖ + L * ‖x‖`. -/
theorem HasLipschitzSVECoeffs.norm_drift_le (h : HasLipschitzSVECoeffs b σ L)
    (x : EuclideanSpace ℝ (Fin m)) : ‖b x‖ ≤ ‖b 0‖ + L * ‖x‖ := by
  calc ‖b x‖ ≤ ‖b 0‖ + ‖b x - b 0‖ := norm_le_insert' (b x) (b 0)
    _ ≤ ‖b 0‖ + L * ‖x - 0‖ := add_le_add_right (h.2.1 x 0) _
    _ = ‖b 0‖ + L * ‖x‖ := by simp

/-- Linear growth bound `‖σ x‖ ≤ ‖σ 0‖ + L * ‖x‖`. -/
theorem HasLipschitzSVECoeffs.norm_diffusion_le (h : HasLipschitzSVECoeffs b σ L)
    (x : EuclideanSpace ℝ (Fin m)) : ‖σ x‖ ≤ ‖σ 0‖ + L * ‖x‖ := by
  calc ‖σ x‖ ≤ ‖σ 0‖ + ‖σ x - σ 0‖ := norm_le_insert' (σ x) (σ 0)
    _ ≤ ‖σ 0‖ + L * ‖x - 0‖ := add_le_add_right (h.2.2 x 0) _
    _ = ‖σ 0‖ + L * ‖x‖ := by simp

end LipschitzProps

/-! ### Drift and localized diffusion Volterra integrals and SVE predicates -/

/-- Deterministic drift Volterra integral `∫_s^t K₁(t, u) b(X_u) du` on `(s, t)`. -/
def sveDriftIntegralOn {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (s t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  ∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω)

theorem sveDriftIntegralOn_def {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (s t : ℝ) (ω : Ω) :
    sveDriftIntegralOn K₁ b X s t ω = ∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω) := by
  rfl

@[simp, grind =]
theorem sveDriftIntegralOn_apply {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (s t : ℝ) (ω : Ω) :
    sveDriftIntegralOn K₁ b X s t ω = ∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω) := by
  rfl

/-- Deterministic drift Volterra integral `∫_0^t K₁(t, u) b(X_u) du` on `(0, t)`. -/
def sveDriftIntegral {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  sveDriftIntegralOn K₁ b X 0 (t : ℝ) ω

theorem sveDriftIntegral_def {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) :
    sveDriftIntegral K₁ b X t ω = sveDriftIntegralOn K₁ b X 0 (t : ℝ) ω := by
  rfl

@[simp, grind =]
theorem sveDriftIntegral_apply {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) :
    sveDriftIntegral K₁ b X t ω = ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω) := by
  rfl

/-- At `t = 0`, `sveDriftIntegral` vanishes identically. -/
theorem sveDriftIntegral_zero {Ω : Type*} {m : ℕ} (K₁ : ℝ → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sveDriftIntegral K₁ b X 0 ω = 0 := by
  simp [sveDriftIntegral_apply]

/-- Localized Volterra Brownian stochastic integral `∫_0^t K₂(t, u) Z_u dW_u` evaluated via
`multiLocalItoIntegral` on `predictableVersion`, requiring only pathwise square-integrability
rather than global `L²(Ω)` moments. -/
def localVolterraStochIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (K₂ : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    multiLocalItoIntegral hW
      (fun j ↦ predictableVersion ℱ P
        (fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0))
      t ω

theorem localVolterraStochIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (K₂ : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    localVolterraStochIntegral hW K₂ Z t ω =
      WithLp.toLp 2 fun i ↦
        multiLocalItoIntegral hW
          (fun j ↦ predictableVersion ℱ P
            (fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0))
          t ω := by
  rfl

@[simp, grind =]
theorem localVolterraStochIntegral_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (K₂ : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin m) :
    localVolterraStochIntegral hW K₂ Z t ω i =
      multiLocalItoIntegral hW
        (fun j ↦ predictableVersion ℱ P
          (fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0))
        t ω := by
  rfl

private lemma measurePreserving_coe_timeMeasure_sve (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Set.Ioc 0 (T : ℝ))) := by
  let me := NNReal.isClosedEmbedding_coe.measurableEmbedding
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc T, me.map_comap,
    Measure.restrict_restrict me.measurableSet_range]
  exact congrArg _ (Set.inter_eq_right.mpr fun u hu ↦ ⟨u.toNNReal, Real.coe_toNNReal u hu.1.le⟩)

/-- When `Z` is `VolterraStochIntegrable` on `(0, t]` and `W` has a.s.-continuous paths,
`localVolterraStochIntegral` agrees `P`-almost surely with `volterraStochIntegral`. -/
theorem localVolterraStochIntegral_ae_eq_volterraStochIntegral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {K₂ : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {t : ℝ≥0}
    (hZ : VolterraStochIntegrable ℱ P K₂ Z 0 (t : ℝ)) :
    localVolterraStochIntegral hW K₂ Z t =ᵐ[P] volterraStochIntegral hW K₂ Z t := by
  rw [volterraStochIntegrable_iff] at hZ
  have hcoord (i : Fin m) (j : Fin d) :
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
          (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0) t =ᵐ[P]
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0) t := by
    let Φ : ℝ≥0 → Ω → ℝ := fun u ω' ↦
      if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0
    have hprog_Φ : IsStronglyProgressive ℱ Φ := fun T ↦ by
      let _ : MeasurableSpace (Set.Iic T × Ω) := MeasurableSpace.prod inferInstance (ℱ T)
      have hcoe : Measurable fun p : Set.Iic T × Ω ↦ (p.1.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
      have hZij : StronglyMeasurable (fun p : Set.Iic T × Ω ↦ Z p.1.1 p.2 i j) :=
        (show Continuous fun M : Matrix (Fin m) (Fin d) ℝ ↦ M i j from
          (continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable (hZ.2.1 T)
      exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
        (((hZ.1.comp hcoe).stronglyMeasurable).mul hZij) stronglyMeasurable_const
    have hpred := isStronglyPredictable_predictableVersion ℱ P Φ
    have hbi : BrownianIntegrable ℱ P (predictableVersion ℱ P Φ) := by
      refine ⟨hpred, fun T ↦ ?_⟩
      rw [memLp_iff, NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
      have hle1 : eLpNorm (Function.uncurry (predictableVersion ℱ P Φ)) 2
          ((timeMeasure T).prod P) ≤ eLpNorm (Function.uncurry Φ) 2 ((timeMeasure T).prod P) :=
        eLpNorm_mono_ae (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable <|
          (predictableVersion_ae_prod hprog_Φ T).mono fun p hp ↦ by rw [hp]
      have hΦ_m : AEStronglyMeasurable (Function.uncurry Φ) ((timeMeasure T).prod P) :=
        (((hprog_Φ T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).comp_measurable
          (((measurable_fst.min measurable_const).subtype_mk
            (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)).aestronglyMeasurable.congr <|
          (Measure.quasiMeasurePreserving_fst.ae
            (by rw [timeMeasure_def]
                exact (ae_restrict_mem measurableSet_Ioc).mono fun _ u ↦ u.2)).mono fun _ hp ↦ by
            simp [Function.uncurry, min_eq_left hp]
      refine hle1.trans_lt ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hΦ_m,
        ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      rw [lintegral_prod _ (hΦ_m.eNorm.pow_const 2)]
      have hpt_u : ∀ᵐ u ∂timeMeasure T, ∫⁻ ω, ‖Φ u ω‖ₑ ^ (2 : ℝ) ∂P ≤
          (Set.Ioc 0 (t : ℝ)).indicator (fun r : ℝ ↦
            ENNReal.ofReal (|K₂ (t : ℝ) r| ^ 2) * eLpNorm (Z r.toNNReal) 2 P ^ 2) (u : ℝ) := by
        filter_upwards [hΦ_m.prodMk_left] with u hu
        by_cases hut : (u : ℝ) ∈ Set.Ioc 0 (t : ℝ)
        · rw [Set.indicator_of_mem hut, Real.toNNReal_coe]
          have hZu_m : AEStronglyMeasurable (fun ω ↦ Z u ω i j) P :=
            ((show Continuous fun M : Matrix (Fin m) (Fin d) ℝ ↦ M i j from
              (continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable
              (((hZ.2.1 u).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le u))).comp_measurable
                ((measurable_const (a := (⟨u, le_rfl⟩ : Set.Iic u))).prodMk
                  measurable_id))).aestronglyMeasurable
          have hbd_ω (ω : Ω) : ‖Φ u ω‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal (|K₂ (t : ℝ) (u : ℝ)| ^ 2) * ‖Z u ω i j‖ₑ ^ (2 : ℝ) := by
            dsimp [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h hut).elim, eNorm_mul,
              ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
          refine ((lintegral_mono hbd_ω).trans_eq
            (lintegral_const_mul'' _ (hZu_m.eNorm.pow_const 2))).trans (mul_le_mul_of_nonneg_left ?_
              zero_le)
          have hnorm_ij : eLpNorm (fun ω ↦ Z u ω i j) 2 P ≤ eLpNorm (Z u) 2 P :=
            eLpNorm_mono_ae hZu_m
              (.of_forall fun ω ↦ Matrix.norm_apply_le_frobenius_norm (Z u ω) i j)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hZu_m,
            ENNReal.toReal_ofNat] at hnorm_ij
          have hsq := ENNReal.rpow_le_rpow hnorm_ij zero_le_two
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
            ENNReal.rpow_two] at hsq
        · rw [Set.indicator_of_notMem hut]
          have hΦ0 : ∀ ω, Φ u ω = 0 := fun ω ↦ ite_eq_right_iff.mpr fun h ↦ (hut h).elim
          simp [hΦ0, ENNReal.zero_rpow_of_pos zero_lt_two]
      have hsub : timeMeasure T ≤ timeMeasure (max T t) := by
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (le_max_left _ _))
      have hint_le : (∫⁻ u, ∫⁻ ω, ‖Φ u ω‖ₑ ^ (2 : ℝ) ∂P ∂timeMeasure T) ≤
          ∫⁻ r in Set.Ioo 0 (t : ℝ),
            ENNReal.ofReal (|K₂ (t : ℝ) r| ^ 2) * eLpNorm (Z r.toNNReal) 2 P ^ 2 := by
        refine ((lintegral_mono_ae hpt_u).trans (lintegral_mono' hsub le_rfl)).trans ?_
        rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map,
          (measurePreserving_coe_timeMeasure_sve (max T t)).map_eq]
        exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
          (by rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc])
      exact (hint_le.trans_lt hZ.2.2).ne
    exact ((hW.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist
      (hWc j) hbi).ae_eq_eval t
  have hall : ∀ᵐ ω ∂P, ∀ (i : Fin m) (j : Fin d),
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
          (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0) t ω =
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0) t ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j
  have ht_cond : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (t : ℝ) := ⟨le_rfl, t.coe_nonneg⟩
  filter_upwards [hall] with ω hω
  ext i
  rw [localVolterraStochIntegral_apply, volterraStochIntegral_apply, volterraStochIntegralOn_apply,
    ite_eq_left_iff.mpr fun h ↦ (h ht_cond).elim, Real.toNNReal_coe, progMultiIto_apply,
    multiLocalItoIntegral_apply, indepMultiIto_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun (u : ℝ≥0) ω' ↦ (if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) • Z u ω'
      else 0) i j) = (fun (u : ℝ≥0) ω' ↦
        if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then K₂ (t : ℝ) (u : ℝ) * Z u ω' i j else 0) := by
    ext u ω'; split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  exact hω i j

/-- At `t = 0`, `localVolterraStochIntegral` vanishes `P`-almost surely. -/
theorem localVolterraStochIntegral_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (K₂ : ℝ → ℝ → ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) :
    localVolterraStochIntegral hW K₂ Z 0 =ᵐ[P] 0 := by
  have := hW.isProbabilityMeasure
  let z0 : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  have h0_prog : IsStronglyProgressive ℱ z0 := fun _ ↦ stronglyMeasurable_const
  have hbi : BrownianIntegrable ℱ P (predictableVersion ℱ P z0) := by
    have hpred := isStronglyPredictable_predictableVersion ℱ P z0
    refine ⟨hpred, fun T ↦ ?_⟩
    rw [memLp_iff, NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
    refine (eLpNorm_mono_ae (g := Function.uncurry z0)
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_).trans_lt ?_
    · filter_upwards [predictableVersion_ae_prod h0_prog T] with p hp
      rw [hp]
    · simp [z0, Function.uncurry_def]
  have hzero := hW.multiLocalItoIntegral_zero_time_ae_eq hWc
    (H := fun _ : Fin d ↦ predictableVersion ℱ P z0)
    (fun _ ↦ hbi.locallyBrownianIntegrable)
  filter_upwards [hzero] with ω hω
  ext i
  simpa [localVolterraStochIntegral_apply, z0] using hω

/-- Measurable `ℱ`-adapted stochastic Volterra process solving the SVE for Lebesgue-almost all
`t ∈ [0, ∞)` (with `VolterraStochIntegrable` diffusion integrand at a.e. `t`). -/
def IsMeasurableSVE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (K₁ K₂ : ℝ → ℝ → ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsVolterraKernel (Set.Ici 0) K₁ ∧ IsVolterraKernel (Set.Ici 0) K₂ ∧
    Measurable b ∧ Measurable σ ∧ Measurable[ℱ 0] X₀ ∧
    Measurable (Function.uncurry Y) ∧ IsStronglyProgressive ℱ Y ∧
    ∀ᵐ t : ℝ≥0 ∂nnvolume,
      (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K₁ (t : ℝ) u • b (Y u.toNNReal ω))
        (Set.Ioo 0 (t : ℝ)) volume) ∧
      VolterraStochIntegrable ℱ P K₂ (fun u ω ↦ σ (Y u ω)) 0 (t : ℝ) ∧
      Y t =ᵐ[P] fun ω ↦
        X₀ ω + sveDriftIntegral K₁ b Y t ω +
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) t ω

theorem isMeasurableSVE_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (K₁ K₂ : ℝ → ℝ → ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMeasurableSVE hW X₀ b σ K₁ K₂ Y =
      (IsVolterraKernel (Set.Ici 0) K₁ ∧ IsVolterraKernel (Set.Ici 0) K₂ ∧
        Measurable b ∧ Measurable σ ∧ Measurable[ℱ 0] X₀ ∧
        Measurable (Function.uncurry Y) ∧ IsStronglyProgressive ℱ Y ∧
        ∀ᵐ t : ℝ≥0 ∂nnvolume,
          (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K₁ (t : ℝ) u • b (Y u.toNNReal ω))
            (Set.Ioo 0 (t : ℝ)) volume) ∧
          VolterraStochIntegrable ℱ P K₂ (fun u ω ↦ σ (Y u ω)) 0 (t : ℝ) ∧
          Y t =ᵐ[P] fun ω ↦
            X₀ ω + sveDriftIntegral K₁ b Y t ω +
              volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) t ω) := by
  rfl

@[simp, grind =]
theorem isMeasurableSVE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {K₁ K₂ : ℝ → ℝ → ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} :
    IsMeasurableSVE hW X₀ b σ K₁ K₂ Y ↔
      IsVolterraKernel (Set.Ici 0) K₁ ∧ IsVolterraKernel (Set.Ici 0) K₂ ∧
        Measurable b ∧ Measurable σ ∧ Measurable[ℱ 0] X₀ ∧
        Measurable (Function.uncurry Y) ∧ IsStronglyProgressive ℱ Y ∧
        ∀ᵐ t : ℝ≥0 ∂nnvolume,
          (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K₁ (t : ℝ) u • b (Y u.toNNReal ω))
            (Set.Ioo 0 (t : ℝ)) volume) ∧
          VolterraStochIntegrable ℱ P K₂ (fun u ω ↦ σ (Y u ω)) 0 (t : ℝ) ∧
          Y t =ᵐ[P] fun ω ↦
            X₀ ω + sveDriftIntegral K₁ b Y t ω +
              volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) t ω := by
  rfl

/-- Continuous `ℱ`-adapted stochastic Volterra process with initial value `X₀`, coefficients
`b, σ`, and Volterra kernels `K₁, K₂`: `X` is `ℱ`-adapted, has continuous sample paths, and
satisfies `X_t = X₀ + ∫_0^t K₁(t, s) b(X_s) ds + ∫_0^t K₂(t, s) σ(X_s) dW_s` `P`-almost surely
for every `t ∈ [0, ∞)` (stated via `localVolterraStochIntegral` so no extra global moment binder
is imposed on `X` beyond `def:SVE_definition`). -/
def IsContinuousSVE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (K₁ K₂ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsVolterraKernel (Set.Ici 0) K₁ ∧ IsVolterraKernel (Set.Ici 0) K₂ ∧
    Measurable b ∧ Measurable σ ∧ Measurable[ℱ 0] X₀ ∧
    Adapted ℱ X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
    ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
      X₀ ω + sveDriftIntegral K₁ b X t ω +
        localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω

theorem isContinuousSVE_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (K₁ K₂ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsContinuousSVE hW X₀ b σ K₁ K₂ X =
      (IsVolterraKernel (Set.Ici 0) K₁ ∧ IsVolterraKernel (Set.Ici 0) K₂ ∧
        Measurable b ∧ Measurable σ ∧ Measurable[ℱ 0] X₀ ∧
        Adapted ℱ X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
        ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
          X₀ ω + sveDriftIntegral K₁ b X t ω +
            localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω) := by
  rfl

@[simp, grind =]
theorem isContinuousSVE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {K₁ K₂ : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} :
    IsContinuousSVE hW X₀ b σ K₁ K₂ X ↔
      IsVolterraKernel (Set.Ici 0) K₁ ∧ IsVolterraKernel (Set.Ici 0) K₂ ∧
        Measurable b ∧ Measurable σ ∧ Measurable[ℱ 0] X₀ ∧
        Adapted ℱ X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
        ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
          X₀ ω + sveDriftIntegral K₁ b X t ω +
            localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω := by
  rfl

/-- Every `IsContinuousSVE` process is strongly predictable (hence strongly progressive and
jointly measurable). -/
theorem IsContinuousSVE.isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {K₁ K₂ : ℝ → ℝ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X) : IsStronglyPredictable ℱ X :=
  hX.2.2.2.2.2.1.stronglyAdapted.isStronglyPredictable_of_continuous hX.2.2.2.2.2.2.1

/-- Continuous stochastic Volterra process with convolution kernels `k₁, k₂ : ℝ → ℝ`. -/
def IsContinuousConvSVE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (k₁ k₂ : ℝ → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  Measurable k₁ ∧ Measurable k₂ ∧
    IsContinuousSVE hW X₀ b σ (convVolterraKernel k₁) (convVolterraKernel k₂) X

theorem isContinuousConvSVE_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (k₁ k₂ : ℝ → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsContinuousConvSVE hW X₀ b σ k₁ k₂ X =
      (Measurable k₁ ∧ Measurable k₂ ∧
        IsContinuousSVE hW X₀ b σ (convVolterraKernel k₁) (convVolterraKernel k₂) X) := by
  rfl

@[simp, grind =]
theorem isContinuousConvSVE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {k₁ k₂ : ℝ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} :
    IsContinuousConvSVE hW X₀ b σ k₁ k₂ X ↔
      Measurable k₁ ∧ Measurable k₂ ∧
        IsContinuousSVE hW X₀ b σ (convVolterraKernel k₁) (convVolterraKernel k₂) X := by
  rfl

/-! ### Combined Hölder convolution kernel approximation assumption -/

/-- Full convolution-kernel Hölder approximation hypothesis (`ass:convker_holder_assu`):
`(k₁, k₂)` satisfies `HasConvKernelBounds` with `(η, α)`, `(kHat₁, kHat₂)` satisfies
`HasUnifConvKernelApprox` with the same `(η, α)`, and for every `T > 0`, both the
`L¹(0, t)`/`L²(0, t)` kernel error bounds `≤ θ T ξ * t ^ β T` and `HasConvWeakDerivTailBound`
hold on `[0, T]`. -/
def HasConvKernelHolderApprox {Ξ : Type*} (k₁ k₂ : ℝ → ℝ) (kHat₁ kHat₂ : Ξ → ℝ → ℝ)
    (η α η' β : ℝ → ℝ) (θ : ℝ → Ξ → ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  HasConvKernelBounds k₁ k₂ η α ∧
    HasUnifConvKernelApprox kHat₁ kHat₂ η α ∧
    ∀ T > 0,
      (∀ ξ : Ξ, ∀ t ∈ Set.Icc 0 T,
        MemLpSlicePair (fun u ↦ k₁ u - kHat₁ ξ u) (fun u ↦ k₂ u - kHat₂ ξ u) 0 t
          (θ T ξ * t ^ β T)) ∧
      HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T (θ T) (g T) (β T) (η' T)

theorem hasConvKernelHolderApprox_def {Ξ : Type*} (k₁ k₂ : ℝ → ℝ) (kHat₁ kHat₂ : Ξ → ℝ → ℝ)
    (η α η' β : ℝ → ℝ) (θ : ℝ → Ξ → ℝ) (g : ℝ → ℝ → ℝ) :
    HasConvKernelHolderApprox k₁ k₂ kHat₁ kHat₂ η α η' β θ g =
      (HasConvKernelBounds k₁ k₂ η α ∧
        HasUnifConvKernelApprox kHat₁ kHat₂ η α ∧
        ∀ T > 0,
          (∀ ξ : Ξ, ∀ t ∈ Set.Icc 0 T,
            MemLpSlicePair (fun u ↦ k₁ u - kHat₁ ξ u) (fun u ↦ k₂ u - kHat₂ ξ u) 0 t
              (θ T ξ * t ^ β T)) ∧
          HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T (θ T) (g T) (β T) (η' T)) := by
  rfl

@[simp, grind =]
theorem hasConvKernelHolderApprox_iff {Ξ : Type*} {k₁ k₂ : ℝ → ℝ} {kHat₁ kHat₂ : Ξ → ℝ → ℝ}
    {η α η' β : ℝ → ℝ} {θ : ℝ → Ξ → ℝ} {g : ℝ → ℝ → ℝ} :
    HasConvKernelHolderApprox k₁ k₂ kHat₁ kHat₂ η α η' β θ g ↔
      HasConvKernelBounds k₁ k₂ η α ∧
        HasUnifConvKernelApprox kHat₁ kHat₂ η α ∧
        ∀ T > 0,
          (∀ ξ : Ξ, ∀ t ∈ Set.Icc 0 T,
            MemLpSlicePair (fun u ↦ k₁ u - kHat₁ ξ u) (fun u ↦ k₂ u - kHat₂ ξ u) 0 t
              (θ T ξ * t ^ β T)) ∧
          HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T (θ T) (g T) (β T) (η' T) := by
  rfl

/-! ### Exponential-sum Markovian kernels and Hurst-parameterized fractional sinc kernels -/

/-- Finite exponential-sum Markovian kernel `k̂^{(N, w, ρ)}(t) = ∑_{n=1}^N w_n e^{-ρ_n t}`. -/
def markovApproxKernel {N : ℕ} (w ρ : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ n : Fin N, w n * Real.exp (-ρ n * t)

theorem markovApproxKernel_def {N : ℕ} (w ρ : Fin N → ℝ) :
    markovApproxKernel w ρ = fun t ↦ ∑ n : Fin N, w n * Real.exp (-ρ n * t) := by
  rfl

@[simp, grind =]
theorem markovApproxKernel_apply {N : ℕ} (w ρ : Fin N → ℝ) (t : ℝ) :
    markovApproxKernel w ρ t = ∑ n : Fin N, w n * Real.exp (-ρ n * t) := by
  rfl

/-- Linear Markovian reconstruction `X₀(ω) + Y_t(ω) w₁ + Z_t(ω) w₂` in `ℝ^m`. -/
def markovReconstruct {Ω : Type*} {m N₁ N₂ : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m)) (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ)
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  X₀ ω + WithLp.toLp 2 (Matrix.mulVec (Y t ω) w₁) + WithLp.toLp 2 (Matrix.mulVec (Z t ω) w₂)

theorem markovReconstruct_def {Ω : Type*} {m N₁ N₂ : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m)) (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ)
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ)
    (t : ℝ≥0) (ω : Ω) :
    markovReconstruct X₀ w₁ w₂ Y Z t ω =
      X₀ ω + WithLp.toLp 2 (Matrix.mulVec (Y t ω) w₁) +
        WithLp.toLp 2 (Matrix.mulVec (Z t ω) w₂) := by
  rfl

@[simp, grind =]
theorem markovReconstruct_apply {Ω : Type*} {m N₁ N₂ : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m)) (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ)
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ)
    (t : ℝ≥0) (ω : Ω) (k : Fin m) :
    markovReconstruct X₀ w₁ w₂ Y Z t ω k =
      X₀ ω k + (∑ i : Fin N₁, Y t ω k i * w₁ i) + ∑ n : Fin N₂, Z t ω k n * w₂ n := by
  simp [markovReconstruct_def, Matrix.mulVec, dotProduct]

/-- Hurst-parameterized fractional convolution kernel
`k^H(t) = Γ(H + 1/2)⁻¹ * k_{1/2 - H}(t)` (`t^{H - 1/2} / Γ(H + 1/2)` for `t > 0`, `0` else). -/
def hurstFracKernel (H t : ℝ) : ℝ :=
  (Real.Gamma (H + 1 / 2))⁻¹ * fracPowerKernel (1 / 2 - H) t

theorem hurstFracKernel_def (H : ℝ) :
    hurstFracKernel H = fun t ↦ (Real.Gamma (H + 1 / 2))⁻¹ * fracPowerKernel (1 / 2 - H) t := by
  rfl

@[simp, grind =]
theorem hurstFracKernel_apply (H t : ℝ) :
    hurstFracKernel H t = (Real.Gamma (H + 1 / 2))⁻¹ * fracPowerKernel (1 / 2 - H) t := by
  rfl

/-- Calibrated negative truncation count `M_j^-(h) = ⌈(π² - δ) / ((1/2 - H) h²)⌉`. -/
def fracSincMNeg (H δ h : ℝ) : ℕ := sincCalibMNeg (1 / 2 - H) δ h

@[simp, grind =]
theorem fracSincMNeg_def (H δ h : ℝ) : fracSincMNeg H δ h = sincCalibMNeg (1 / 2 - H) δ h := by
  rfl

/-- Calibrated positive truncation count `M_1^+(h, β)` for the drift kernel (`r = 1`). -/
def fracSincMPos1 (H₁ β δ h : ℝ) : ℕ := sincCalibMPos (1 / 2 - H₁) 1 β δ h

@[simp, grind =]
theorem fracSincMPos1_def (H₁ β δ h : ℝ) :
    fracSincMPos1 H₁ β δ h = sincCalibMPos (1 / 2 - H₁) 1 β δ h := by
  rfl

/-- Calibrated positive truncation count `M_2^+(h, β)` for the diffusion kernel (`r = 2`). -/
def fracSincMPos2 (H₂ β δ h : ℝ) : ℕ := sincCalibMPos (1 / 2 - H₂) 2 β δ h

@[simp, grind =]
theorem fracSincMPos2_def (H₂ β δ h : ℝ) :
    fracSincMPos2 H₂ β δ h = sincCalibMPos (1 / 2 - H₂) 2 β δ h := by
  rfl

/-- Total calibrated quadrature node count `N_1(h, β) = M_1^-(h) + M_1^+(h, β) + 1`. -/
def fracSincNodes1 (H₁ β δ h : ℝ) : ℕ := sincCalibNodes (1 / 2 - H₁) 1 β δ h

@[simp, grind =]
theorem fracSincNodes1_def (H₁ β δ h : ℝ) :
    fracSincNodes1 H₁ β δ h = sincCalibNodes (1 / 2 - H₁) 1 β δ h := by
  rfl

/-- Total calibrated quadrature node count `N_2(h, β) = M_2^-(h) + M_2^+(h, β) + 1`. -/
def fracSincNodes2 (H₂ β δ h : ℝ) : ℕ := sincCalibNodes (1 / 2 - H₂) 2 β δ h

@[simp, grind =]
theorem fracSincNodes2_def (H₂ β δ h : ℝ) :
    fracSincNodes2 H₂ β δ h = sincCalibNodes (1 / 2 - H₂) 2 β δ h := by
  rfl

/-- Calibrated sinc approximation `k̂_1^{(h, β)}` of the fractional drift kernel `k^{H₁}`. -/
def fracSincKernel1 (H₁ δ h β t : ℝ) : ℝ :=
  (Real.Gamma (H₁ + 1 / 2))⁻¹ *
    sincFracQuad (1 / 2 - H₁) h (fracSincMNeg H₁ δ h) (fracSincMPos1 H₁ β δ h) t

theorem fracSincKernel1_def (H₁ δ h β : ℝ) :
    fracSincKernel1 H₁ δ h β = fun t ↦ (Real.Gamma (H₁ + 1 / 2))⁻¹ *
      sincFracQuad (1 / 2 - H₁) h (fracSincMNeg H₁ δ h) (fracSincMPos1 H₁ β δ h) t := by
  rfl

@[simp, grind =]
theorem fracSincKernel1_apply (H₁ δ h β t : ℝ) :
    fracSincKernel1 H₁ δ h β t = (Real.Gamma (H₁ + 1 / 2))⁻¹ *
      sincFracQuad (1 / 2 - H₁) h (fracSincMNeg H₁ δ h) (fracSincMPos1 H₁ β δ h) t := by
  rfl

/-- Calibrated sinc approximation `k̂_2^{(h, β)}` of the fractional diffusion kernel `k^{H₂}`. -/
def fracSincKernel2 (H₂ δ h β t : ℝ) : ℝ :=
  (Real.Gamma (H₂ + 1 / 2))⁻¹ *
    sincFracQuad (1 / 2 - H₂) h (fracSincMNeg H₂ δ h) (fracSincMPos2 H₂ β δ h) t

theorem fracSincKernel2_def (H₂ δ h β : ℝ) :
    fracSincKernel2 H₂ δ h β = fun t ↦ (Real.Gamma (H₂ + 1 / 2))⁻¹ *
      sincFracQuad (1 / 2 - H₂) h (fracSincMNeg H₂ δ h) (fracSincMPos2 H₂ β δ h) t := by
  rfl

@[simp, grind =]
theorem fracSincKernel2_apply (H₂ δ h β t : ℝ) :
    fracSincKernel2 H₂ δ h β t = (Real.Gamma (H₂ + 1 / 2))⁻¹ *
      sincFracQuad (1 / 2 - H₂) h (fracSincMNeg H₂ δ h) (fracSincMPos2 H₂ β δ h) t := by
  rfl

/-- Joint Hurst regularity exponent `α = (H₁ + 1/2) ∧ H₂` (`eq:alpha-eta-fractional`). -/
def fracAlpha (H₁ H₂ : ℝ) : ℝ := min (H₁ + 1 / 2) H₂

@[simp, grind =]
theorem fracAlpha_def (H₁ H₂ : ℝ) : fracAlpha H₁ H₂ = min (H₁ + 1 / 2) H₂ := by
  rfl

/-- Auxiliary fractional kernel norm factor `η̃_T` (`eq:eta-tilde-fractional`). -/
def fracEtaTilde (H₁ H₂ T : ℝ) : ℝ :=
  max (T ^ (H₁ + 1 / 2 - fracAlpha H₁ H₂) / Real.Gamma (H₁ + 3 / 2))
    (T ^ (H₂ - fracAlpha H₁ H₂) / (Real.sqrt (2 * H₂) * Real.Gamma (H₂ + 1 / 2)))

@[simp, grind =]
theorem fracEtaTilde_def (H₁ H₂ T : ℝ) :
    fracEtaTilde H₁ H₂ T =
      max (T ^ (H₁ + 1 / 2 - fracAlpha H₁ H₂) / Real.Gamma (H₁ + 3 / 2))
        (T ^ (H₂ - fracAlpha H₁ H₂) / (Real.sqrt (2 * H₂) * Real.Gamma (H₂ + 1 / 2))) := by
  rfl

/-- Uniform fractional sinc kernel bound factor `η_T = (1 + 2 h₀) η̃_T`. -/
def fracEta (H₁ H₂ h₀ T : ℝ) : ℝ := (1 + 2 * h₀) * fracEtaTilde H₁ H₂ T

@[simp, grind =]
theorem fracEta_def (H₁ H₂ h₀ T : ℝ) :
    fracEta H₁ H₂ h₀ T = (1 + 2 * h₀) * fracEtaTilde H₁ H₂ T := by
  rfl

end Papers.arxiv_2609_17472

end

