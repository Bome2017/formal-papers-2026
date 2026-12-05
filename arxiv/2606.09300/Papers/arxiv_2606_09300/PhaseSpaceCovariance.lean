module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo De Leonardis, Alessandro
   Mazzoccoli, Pierluigi Vellucci, "Chirp-Induced Non-Separable Gabor Windows on
   $\mathbb{R}^d$", arXiv:2606.09300, https://arxiv.org/abs/2606.09300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09300.ChirpTransport
public import Papers.arxiv_2606_09300.TensorDuals
public import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticShear
public import PaperLib.Analysis.Gabor.Moyal
public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Gabor.PainlessDual
import PaperLib.Analysis.Metaplectic.Operator
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Phase-Space Covariance, Coupling Defect, and Frame Stability Invariance

Formalization of Sections 8.1 and 8.2 of De Leonardis–Mazzoccoli–Vellucci (`arXiv:2606.09300`):
- `eq:moyal`: Moyal's Plancherel identity and normalized phase-space density `p_{f, φ}`.
- `phaseSpaceMean` and `phaseSpaceCovariance` (`TauCeti.covMatrix`), finite second moments for
  `C_c^\infty` windows, and positive semidefiniteness.
- `prop:stft_chirp_cov` (`eq:stft_covariance`, `eq:energy_covariance`, `eq:density_pullback`).
- `prop:mean_cov_transform` (`eq:mean_transform`, `eq:cov_transform`, `eq:block_transform`).
- `def:coupling_defect` and `cor:coupling_created`.
- `prop:analysis_synthesis_conjugacy`: operator-norm and optimal Bessel/frame-bound invariance.
- `prop:coupling_vs_bounds` together with a `1 ≤ d` `C_c^\infty` non-vacuity witness.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2606_09300

/-! ### Moyal identity, phase-space density, and phase-space probability measure (`eq:moyal`) -/

section MoyalAndDensity

variable {d : ℕ}

/-- **Moyal identity (`eq:moyal`)**: `∫ |V_φ f(x, ω)|² dx dω = ‖f‖² ‖φ‖²`. -/
theorem moyal_stft_norm_sq
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖Gabor.Euclidean.stft φ f z.1 z.2‖ ^ 2) = ‖f‖ ^ 2 * ‖φ‖ ^ 2 :=
  Gabor.Euclidean.integral_norm_stft_sq φ f

/-- Phase-space spectrogram density `p_{f, φ}(x, ω) := |V_φ f(x, ω)|²`. -/
def phaseSpaceDensity
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖Gabor.Euclidean.stft φ f z.1 z.2‖ ^ 2

theorem phaseSpaceDensity_def
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    phaseSpaceDensity f φ = fun z ↦ ‖Gabor.Euclidean.stft φ f z.1 z.2‖ ^ 2 := by rfl

@[simp] theorem phaseSpaceDensity_apply
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseSpaceDensity f φ z = ‖Gabor.Euclidean.stft φ f z.1 z.2‖ ^ 2 := by rfl

theorem phaseSpaceDensity_nonneg
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ phaseSpaceDensity f φ z :=
  sq_nonneg _

theorem continuous_phaseSpaceDensity
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (phaseSpaceDensity f φ) :=
  (Gabor.Euclidean.continuous_stft φ f).norm.pow 2

theorem integrable_phaseSpaceDensity
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (phaseSpaceDensity f φ)
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  Gabor.Euclidean.integrable_norm_stft_sq φ f

theorem integral_phaseSpaceDensity_eq_norm_sq
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      phaseSpaceDensity f φ z) = ‖f‖ ^ 2 * ‖φ‖ ^ 2 :=
  moyal_stft_norm_sq f φ

theorem integral_phaseSpaceDensity_eq_one
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : ‖f‖ = 1) (hφ : ‖φ‖ = 1) :
    (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      phaseSpaceDensity f φ z) = 1 := by
  rw [integral_phaseSpaceDensity_eq_norm_sq, hf, hφ]
  norm_num

private lemma norm_sq_phaseSpaceEquiv_symm
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖(Metaplectic.phaseSpaceEquiv (Fin d)).symm z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Metaplectic.phaseSpaceEquiv_symm_apply, Metaplectic.phaseSpaceMk_apply_inl,
    Metaplectic.phaseSpaceMk_apply_inr, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_le_norm_sq_phaseSpaceEquiv_symm
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 ≤ ‖(Metaplectic.phaseSpaceEquiv (Fin d)).symm z‖ ^ 2 := by
  rw [norm_sq_phaseSpaceEquiv_symm, Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_sq_phaseSpaceEquiv_symm_le
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖(Metaplectic.phaseSpaceEquiv (Fin d)).symm z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  rw [norm_sq_phaseSpaceEquiv_symm, Prod.norm_def]
  have h1 : ‖z.1‖ ^ 2 ≤ max ‖z.1‖ ‖z.2‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h2 : ‖z.2‖ ^ 2 ≤ max ‖z.1‖ ‖z.2‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  linarith

/-- Phase-space measure on `EuclideanSpace ℝ (Fin d ⊕ Fin d)` with density `p_{f, φ}`. -/
def phaseSpaceMeasure
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Measure (EuclideanSpace ℝ (Fin d ⊕ Fin d)) :=
  (volume.withDensity (fun z ↦ ENNReal.ofReal (phaseSpaceDensity f φ z))).map
    (Metaplectic.phaseSpaceEquiv (Fin d)).symm

theorem phaseSpaceMeasure_def
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    phaseSpaceMeasure f φ =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (phaseSpaceDensity f φ z))).map
        (Metaplectic.phaseSpaceEquiv (Fin d)).symm := by rfl

theorem isFiniteMeasure_phaseSpaceMeasure
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (phaseSpaceMeasure f φ) := by
  have hfin : IsFiniteMeasure
      (volume.withDensity (fun z ↦ ENNReal.ofReal (phaseSpaceDensity f φ z))) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_phaseSpaceDensity f φ)
          (.of_forall fun _ ↦ phaseSpaceDensity_nonneg f φ _)]
      exact ENNReal.ofReal_lt_top⟩
  rw [phaseSpaceMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

theorem isProbabilityMeasure_phaseSpaceMeasure
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : ‖f‖ = 1) (hφ : ‖φ‖ = 1) :
    IsProbabilityMeasure (phaseSpaceMeasure f φ) :=
  ⟨by
    rw [phaseSpaceMeasure_def,
      Measure.map_apply (Metaplectic.phaseSpaceEquiv (Fin d)).symm.continuous.measurable
        MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_phaseSpaceDensity f φ)
        (.of_forall fun _ ↦ phaseSpaceDensity_nonneg f φ _),
      integral_phaseSpaceDensity_eq_one hf hφ, ENNReal.ofReal_one]⟩

theorem integral_phaseSpaceMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d ⊕ Fin d) → G}
    (hg : AEStronglyMeasurable g (phaseSpaceMeasure f φ)) :
    ∫ u, g u ∂(phaseSpaceMeasure f φ) =
      ∫ z, phaseSpaceDensity f φ z • g ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z) := by
  rw [phaseSpaceMeasure_def,
    integral_map (Metaplectic.phaseSpaceEquiv (Fin d)).symm.continuous.measurable.aemeasurable hg]
  let ρ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → NNReal :=
    fun z ↦ (phaseSpaceDensity f φ z).toNNReal
  rw [show (fun z ↦ ENNReal.ofReal (phaseSpaceDensity f φ z)) = fun z ↦ (ρ z : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul
      (continuous_phaseSpaceDensity f φ).measurable.real_toNNReal]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change (ρ z : ℝ) • g ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z) =
    phaseSpaceDensity f φ z • g ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z)
  rw [Real.coe_toNNReal _ (phaseSpaceDensity_nonneg f φ z)]

theorem integrable_phaseSpaceMeasure_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d ⊕ Fin d) → G}
    (hg : AEStronglyMeasurable g (phaseSpaceMeasure f φ)) :
    Integrable g (phaseSpaceMeasure f φ) ↔
      Integrable (fun z ↦
        phaseSpaceDensity f φ z • g ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z)) volume := by
  rw [phaseSpaceMeasure_def,
    integrable_map_measure hg
      (Metaplectic.phaseSpaceEquiv (Fin d)).symm.continuous.measurable.aemeasurable]
  let ρ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → NNReal :=
    fun z ↦ (phaseSpaceDensity f φ z).toNNReal
  rw [show (fun z ↦ ENNReal.ofReal (phaseSpaceDensity f φ z)) = fun z ↦ (ρ z : ENNReal) from rfl,
    integrable_withDensity_iff_integrable_coe_smul
      (continuous_phaseSpaceDensity f φ).measurable.real_toNNReal]
  refine integrable_congr (.of_forall fun z ↦ ?_)
  change (ρ z : ℝ) • g ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z) =
    phaseSpaceDensity f φ z • g ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z)
  rw [Real.coe_toNNReal _ (phaseSpaceDensity_nonneg f φ z)]

end MoyalAndDensity

/-! ### Phase-space moments, mean, and covariance matrix (`TauCeti.covMatrix`) -/

section MomentsAndCovariance

variable {d : ℕ}

/-- Finite second moments of the phase-space distribution `p_{f, φ}`. -/
def HasFiniteSecondMoments
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  Integrable (fun z ↦ ‖z‖ ^ 2 * phaseSpaceDensity f φ z) volume

theorem hasFiniteSecondMoments_def
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFiniteSecondMoments f φ =
      Integrable (fun z ↦ ‖z‖ ^ 2 * phaseSpaceDensity f φ z) volume := by rfl

theorem hasFiniteSecondMoments_iff
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    HasFiniteSecondMoments f φ ↔
      Integrable (fun z ↦ ‖z‖ ^ 2 * phaseSpaceDensity f φ z) volume := by rfl

theorem memLp_id_phaseSpaceMeasure
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    MemLp (id : EuclideanSpace ℝ (Fin d ⊕ Fin d) → _) 2 (phaseSpaceMeasure f φ) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id,
    integrable_phaseSpaceMeasure_iff f φ (by fun_prop)]
  refine (hmom.const_mul 2).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((continuous_phaseSpaceDensity f φ).smul
      ((Metaplectic.phaseSpaceEquiv (Fin d)).symm.continuous.norm.pow 2)).aestronglyMeasurable
  · simp only [smul_eq_mul, id_eq, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (phaseSpaceDensity_nonneg f φ z) (sq_nonneg _)), mul_comm]
    linarith [mul_le_mul_of_nonneg_right (norm_sq_phaseSpaceEquiv_symm_le z)
      (phaseSpaceDensity_nonneg f φ z)]

theorem integrable_phaseSpaceDensity_smul_id
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseSpaceDensity f φ z • z) volume := by
  refine ((integrable_phaseSpaceDensity f φ).add hmom).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((continuous_phaseSpaceDensity f φ).smul continuous_id).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (phaseSpaceDensity_nonneg f φ z)]
    have hz : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by
      rcases le_total ‖z‖ 1 with h | h <;> nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    calc phaseSpaceDensity f φ z * ‖z‖
        ≤ phaseSpaceDensity f φ z * (1 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz (phaseSpaceDensity_nonneg f φ z)
      _ = (phaseSpaceDensity f φ + fun w ↦ ‖w‖ ^ 2 * phaseSpaceDensity f φ w) z := by
          dsimp only [Pi.add_apply]; ring

private lemma hasFiniteSecondMoments_x_of_compactSupport
    {f₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_supp : HasCompactSupport f₀) (hφ_supp : HasCompactSupport φ₀)
    (hf_mem : MemLp f₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hφ_mem : MemLp φ₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1‖ ^ 2 * phaseSpaceDensity (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) z) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := (fun p : E × E ↦ p.1 - p.2) '' (tsupport f₀ ×ˢ tsupport φ₀)
  have hK : IsCompact K :=
    (hf_supp.isCompact.prod hφ_supp.isCompact).image (continuous_fst.sub continuous_snd)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hzero : ∀ x ∉ K, ∀ ω : E,
      phaseSpaceDensity (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) (x, ω) = 0 := fun x hx ω ↦ by
    rw [phaseSpaceDensity_apply, Gabor.Euclidean.stft_toLp_eq_stftFun hφ_mem hf_mem,
      Gabor.Euclidean.stftFun_apply]
    have hfun : ∀ t : E, f₀ t * star (φ₀ (t - x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) = 0 := fun t ↦ by
      by_cases ht : t ∈ tsupport f₀
      · have htx : t - x ∉ tsupport φ₀ :=
          fun hm ↦ hx ⟨(t, t - x), ⟨ht, hm⟩, sub_sub_cancel t x⟩
        rw [image_eq_zero_of_notMem_tsupport htx, star_zero, mul_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_mul]
    rw [integral_congr_ae (.of_forall hfun), integral_zero, norm_zero, sq_eq_zero_iff]
  refine ((integrable_phaseSpaceDensity (hf_mem.toLp f₀) (hφ_mem.toLp φ₀)).const_mul
    (R ^ 2)).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((continuous_fst.norm.pow 2).mul (continuous_phaseSpaceDensity _ _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (phaseSpaceDensity_nonneg _ _ z))]
    by_cases hx : z.1 ∈ K
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((hR₀ z.1 hx).trans (le_max_left _ _)) 2)
        (phaseSpaceDensity_nonneg _ _ z)
    · rw [← Prod.mk.eta (p := z), hzero z.1 hx z.2, mul_zero, mul_zero]

section OmegaMoment

open scoped SchwartzMap FourierTransform LineDeriv

private lemma hasFiniteSecondMoments_omega_coord_of_compactSupport_contDiff
    {f₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_supp : HasCompactSupport f₀) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f₀)
    (hφ_supp : HasCompactSupport φ₀) (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₀)
    (hf_mem : MemLp f₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hφ_mem : MemLp φ₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (z.2 j) ^ 2 * phaseSpaceDensity (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) z) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let m : E := EuclideanSpace.single j (1 : ℝ)
  let Φ : E → E → ℂ := fun x t ↦ f₀ t * star (φ₀ (t - x))
  have hΦ_supp : ∀ x : E, HasCompactSupport (Φ x) := fun _ ↦ hf_supp.mul_right
  have hΦ_smooth : ∀ x : E, ContDiff ℝ (⊤ : ℕ∞) (Φ x) := fun _ ↦
    hf_smooth.mul
      (Complex.conjCLE.contDiff.comp (hφ_smooth.comp (contDiff_id.sub contDiff_const)))
  let Ψ : E → 𝓢(E, ℂ) := fun x ↦ (hΦ_supp x).toSchwartzMap (hΦ_smooth x)
  let K : Set E := (fun p : E × E ↦ p.1 - p.2) '' (tsupport f₀ ×ˢ tsupport φ₀)
  have hK : IsCompact K :=
    (hf_supp.isCompact.prod hφ_supp.isCompact).image (continuous_fst.sub continuous_snd)
  have hsupp_df : HasCompactSupport fun t : E ↦ ‖fderiv ℝ f₀ t m‖ :=
    (HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ m))).norm
  have hsupp_dφ : HasCompactSupport fun t : E ↦ ‖fderiv ℝ φ₀ t m‖ :=
    (HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ m))).norm
  obtain ⟨u₀, hu₀⟩ := hf_smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport hf_supp.norm
  obtain ⟨u₁, hu₁⟩ := hφ_smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport hφ_supp.norm
  obtain ⟨v₀, hv₀⟩ :=
    ((hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).norm
      |>.exists_forall_ge_of_hasCompactSupport hsupp_df
  obtain ⟨v₁, hv₁⟩ :=
    ((hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).norm
      |>.exists_forall_ge_of_hasCompactSupport hsupp_dφ
  let M : ℝ := 2 * (‖fderiv ℝ f₀ v₀ m‖ ^ 2 * ‖φ₀ u₁‖ ^ 2 +
    ‖f₀ u₀‖ ^ 2 * ‖fderiv ℝ φ₀ v₁ m‖ ^ 2) * volume.real (tsupport f₀)
  let F : E × E → ℝ := fun z ↦ (z.2 j) ^ 2 * phaseSpaceDensity (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) z
  have hF_meas : Measurable F :=
    ((((EuclideanSpace.proj j).continuous.comp continuous_snd).pow 2).mul
      (continuous_phaseSpaceDensity _ _)).measurable
  have hslice : ∀ x : E, ∫⁻ ξ : E, ‖F (x, ξ)‖ₑ ≤
      K.indicator (fun _ ↦ ENNReal.ofReal (M / (2 * Real.pi) ^ 2)) x := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      let dΨ : 𝓢(E, ℂ) := ∂_{m} (Ψ x)
      have hfourier_pt : ∀ ξ : E,
          (2 * Real.pi) ^ 2 * F (x, ξ) = ‖𝓕 dΨ ξ‖ ^ 2 := fun ξ ↦ by
        have hlin : (fun y : E ↦ ⟪y, m⟫_ℝ).HasTemperateGrowth :=
          ((innerSL ℝ).flip m).hasTemperateGrowth
        have h1 : 𝓕 dΨ ξ =
            (2 * Real.pi * Complex.I) * (((⟪ξ, m⟫_ℝ : ℝ) : ℂ) * 𝓕 (Φ x) ξ) := by
          dsimp only [dΨ]
          rw [SchwartzMap.fourier_lineDerivOp_eq]
          change ((2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) (𝓕 (Ψ x))) ξ = _
          rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hlin,
            Complex.real_smul, SchwartzMap.fourier_coe]
          rfl
        have hI : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have hstft : Gabor.Euclidean.stft (hφ_mem.toLp φ₀) (hf_mem.toLp f₀) x ξ = 𝓕 (Φ x) ξ := by
          rw [Gabor.Euclidean.stft_toLp_eq_stftFun hφ_mem hf_mem,
            Gabor.Euclidean.stftFun_eq_fourier]
        rw [h1, norm_mul, hI, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ⟪ξ, m⟫_ℝ = ξ j by simpa [m] using EuclideanSpace.inner_single_right j (1 : ℝ) ξ,
          ← hstft]
        simp only [F, phaseSpaceDensity_apply, mul_pow, sq_abs]
      have hpi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      have h_int_ω : Integrable (fun ξ : E ↦ F (x, ξ)) volume := by
        have hint_sch : Integrable (fun ξ : E ↦ ‖𝓕 dΨ ξ‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (𝓕 dΨ).continuous.aestronglyMeasurable).mp
            ((𝓕 dΨ).memLp 2 volume)
        rw [show (fun ξ : E ↦ F (x, ξ)) = fun ξ ↦ ((2 * Real.pi) ^ 2)⁻¹ * ‖𝓕 dΨ ξ‖ ^ 2
          from funext fun ξ ↦ by rw [← hfourier_pt ξ]; field_simp [hpi]]
        exact hint_sch.const_mul _
      have hl_eq : ∫⁻ ξ : E, ‖F (x, ξ)‖ₑ = ENNReal.ofReal (∫ ξ : E, F (x, ξ)) := by
        have h0 : (∫⁻ ξ : E, ‖F (x, ξ)‖ₑ) = ∫⁻ ξ : E, ENNReal.ofReal (F (x, ξ)) :=
          lintegral_congr fun ξ ↦ by
            rw [Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (mul_nonneg (sq_nonneg _) (phaseSpaceDensity_nonneg _ _ _))]
        rw [h0, ← ofReal_integral_eq_lintegral_ofReal h_int_ω
          (.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (phaseSpaceDensity_nonneg _ _ _))]
      have hdΨ_pt : ∀ t : E, ‖dΨ t‖ ^ 2 ≤ (tsupport f₀).indicator
          (fun _ ↦ 2 * (‖fderiv ℝ f₀ v₀ m‖ ^ 2 * ‖φ₀ u₁‖ ^ 2 +
            ‖f₀ u₀‖ ^ 2 * ‖fderiv ℝ φ₀ v₁ m‖ ^ 2)) t := fun t ↦ by
        by_cases ht : t ∈ tsupport f₀
        · rw [Set.indicator_of_mem ht]
          have hd_eq : dΨ t =
              fderiv ℝ f₀ t m * star (φ₀ (t - x)) + f₀ t * star (fderiv ℝ φ₀ (t - x) m) := by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
            have hf_d : DifferentiableAt ℝ f₀ t :=
              (hf_smooth.differentiable (by simp)).differentiableAt
            have hφ_d : DifferentiableAt ℝ (fun u : E ↦ star (φ₀ (u - x))) t :=
              Complex.conjCLE.differentiableAt.comp t
                ((hφ_smooth.differentiable (by simp)).differentiableAt.comp t
                  (differentiableAt_id.sub (differentiableAt_const x)))
            have hstar_d : fderiv ℝ (fun u : E ↦ star (φ₀ (u - x))) t =
                Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ₀ (t - x)) := by
              have hc1 : HasFDerivAt (fun u : E ↦ u - x)
                  (ContinuousLinearMap.id ℝ E - 0) t :=
                (hasFDerivAt_id t).sub (hasFDerivAt_const x t)
              have hc2 := (hφ_smooth.differentiable (by simp) (t - x)).hasFDerivAt
              exact ((Complex.conjCLE.hasFDerivAt.comp t (hc2.comp t hc1)).fderiv).trans
                (by ext v; simp)
            change fderiv ℝ (fun u : E ↦ f₀ u * star (φ₀ (u - x))) t m = _
            rw [fderiv_fun_mul hf_d hφ_d, add_apply, smul_apply, smul_apply, hstar_d,
              ContinuousLinearMap.comp_apply]
            change f₀ t * Complex.conjCLE (fderiv ℝ φ₀ (t - x) m) +
                star (φ₀ (t - x)) * fderiv ℝ f₀ t m = _
            rw [Complex.conjCLE_apply, starRingEnd_apply]
            ring
          rw [hd_eq]
          have h1 : ‖fderiv ℝ f₀ t m * star (φ₀ (t - x))‖ ≤ ‖fderiv ℝ f₀ v₀ m‖ * ‖φ₀ u₁‖ := by
            rw [norm_mul, norm_star]
            exact mul_le_mul (hv₀ t) (hu₁ (t - x)) (norm_nonneg _) (norm_nonneg _)
          have h2 : ‖f₀ t * star (fderiv ℝ φ₀ (t - x) m)‖ ≤ ‖f₀ u₀‖ * ‖fderiv ℝ φ₀ v₁ m‖ := by
            rw [norm_mul, norm_star]
            exact mul_le_mul (hu₀ t) (hv₁ (t - x)) (norm_nonneg _) (norm_nonneg _)
          have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖fderiv ℝ f₀ v₀ m‖ * ‖φ₀ u₁‖ - ‖f₀ u₀‖ * ‖fderiv ℝ φ₀ v₁ m‖)]
        · have hzero_nbhd : Φ x =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
            filter_upwards [(isClosed_tsupport f₀).isOpen_compl.mem_nhds ht] with u hu
            simp [Φ, image_eq_zero_of_notMem_tsupport hu]
          have hdΨ0 : dΨ t = 0 := by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
            change fderiv ℝ (Φ x) t m = 0
            rw [hzero_nbhd.fderiv_eq, fderiv_const_apply, zero_apply]
          rw [Set.indicator_of_notMem ht, hdΨ0, norm_zero, sq, zero_mul]
      have h_int_t : ∫ t : E, ‖dΨ t‖ ^ 2 ≤ M := by
        have hint_l : Integrable (fun t : E ↦ ‖dΨ t‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm dΨ.continuous.aestronglyMeasurable).mp
            (dΨ.memLp 2 volume)
        have hint_r : Integrable (fun t : E ↦ (tsupport f₀).indicator
            (fun _ ↦ 2 * (‖fderiv ℝ f₀ v₀ m‖ ^ 2 * ‖φ₀ u₁‖ ^ 2 +
              ‖f₀ u₀‖ ^ 2 * ‖fderiv ℝ φ₀ v₁ m‖ ^ 2)) t) volume :=
          (integrableOn_const hf_supp.isCompact.measure_lt_top.ne eNorm_lt_top.ne)
            |>.integrable_indicator (isClosed_tsupport f₀).measurableSet
        calc ∫ t : E, ‖dΨ t‖ ^ 2
            ≤ ∫ t : E, (tsupport f₀).indicator (fun _ ↦ 2 *
                (‖fderiv ℝ f₀ v₀ m‖ ^ 2 * ‖φ₀ u₁‖ ^ 2 +
                  ‖f₀ u₀‖ ^ 2 * ‖fderiv ℝ φ₀ v₁ m‖ ^ 2)) t :=
              integral_mono hint_l hint_r hdΨ_pt
          _ = M := by
              rw [integral_indicator (isClosed_tsupport f₀).measurableSet, setIntegral_const,
                smul_eq_mul, mul_comm]
      have hpl : ∫ ξ : E, F (x, ξ) = (∫ t : E, ‖dΨ t‖ ^ 2) / (2 * Real.pi) ^ 2 := by
        rw [show (fun ξ : E ↦ F (x, ξ)) = fun ξ ↦ ‖𝓕 dΨ ξ‖ ^ 2 / (2 * Real.pi) ^ 2 from
          funext fun ξ ↦ by rw [← hfourier_pt ξ]; field_simp [hpi],
          integral_div, SchwartzMap.integral_norm_sq_fourier]
      rw [hl_eq, hpl]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h_int_t (sq_nonneg _))
    · rw [Set.indicator_of_notMem hx]
      have h0 : ∀ ξ : E, ‖F (x, ξ)‖ₑ = 0 := fun ξ ↦ by
        have hd0 : phaseSpaceDensity (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) (x, ξ) = 0 := by
          rw [phaseSpaceDensity_apply, Gabor.Euclidean.stft_toLp_eq_stftFun hφ_mem hf_mem,
            Gabor.Euclidean.stftFun_apply]
          have hfun : ∀ t : E, f₀ t * star (φ₀ (t - x)) *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) = 0 := fun t ↦ by
            by_cases ht : t ∈ tsupport f₀
            · have htx : t - x ∉ tsupport φ₀ :=
                fun hm ↦ hx ⟨(t, t - x), ⟨ht, hm⟩, sub_sub_cancel t x⟩
              rw [image_eq_zero_of_notMem_tsupport htx, star_zero, mul_zero, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_mul]
          rw [integral_congr_ae (.of_forall hfun), integral_zero, norm_zero, sq_eq_zero_iff]
        dsimp only [F]
        rw [hd0, mul_zero, eNorm_zero]
      simp [h0]
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ z : E × E, ‖F z‖ₑ < ⊤
  rw [Measure.volume_eq_prod, lintegral_prod _ hF_meas.eNorm.aemeasurable]
  calc ∫⁻ x : E, ∫⁻ ξ : E, ‖F (x, ξ)‖ₑ
      ≤ ∫⁻ x : E, K.indicator (fun _ ↦ ENNReal.ofReal (M / (2 * Real.pi) ^ 2)) x :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (M / (2 * Real.pi) ^ 2) * volume K := by
        rw [lintegral_indicator hK.measurableSet, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

end OmegaMoment

/-- Smooth compactly supported pairs `f₀, φ₀ ∈ C_c^\infty(ℝᵈ)` have finite phase-space second
moments (`main.tex:1643-1650`). -/
theorem hasFiniteSecondMoments_of_compactSupport_contDiff
    {f₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_supp : HasCompactSupport f₀) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f₀)
    (hφ_supp : HasCompactSupport φ₀) (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₀)
    (hf_mem : MemLp f₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hφ_mem : MemLp φ₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFiniteSecondMoments (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) := by
  let f := hf_mem.toLp f₀
  let φ := hφ_mem.toLp φ₀
  have hx := hasFiniteSecondMoments_x_of_compactSupport hf_supp hφ_supp hf_mem hφ_mem
  have hω_coord := hasFiniteSecondMoments_omega_coord_of_compactSupport_contDiff
    hf_supp hf_smooth hφ_supp hφ_smooth hf_mem hφ_mem
  have hω : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.2‖ ^ 2 * phaseSpaceDensity f φ z) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖z.2‖ ^ 2 * phaseSpaceDensity f φ z) =
        fun z ↦ ∑ j : Fin d, (z.2 j) ^ 2 * phaseSpaceDensity f φ z := by
      ext z
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦ hω_coord j
  refine (hx.add hω).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((continuous_norm.pow 2).mul (continuous_phaseSpaceDensity f φ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (phaseSpaceDensity_nonneg f φ z))]
    have hz : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
      (norm_sq_le_norm_sq_phaseSpaceEquiv_symm z).trans_eq (norm_sq_phaseSpaceEquiv_symm z)
    calc ‖z‖ ^ 2 * phaseSpaceDensity f φ z
        ≤ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * phaseSpaceDensity f φ z :=
          mul_le_mul_of_nonneg_right hz (phaseSpaceDensity_nonneg f φ z)
      _ = ((fun w ↦ ‖w.1‖ ^ 2 * phaseSpaceDensity f φ w) +
          (fun w ↦ ‖w.2‖ ^ 2 * phaseSpaceDensity f φ w)) z := by
          dsimp only [Pi.add_apply]; ring

/-- Phase-space mean vector `m_{f, φ} := ∫ z p_{f, φ}(z) dz ∈ ℝᵈ × ℝᵈ`. -/
def phaseSpaceMean
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ∫ z, phaseSpaceDensity f φ z • z

theorem phaseSpaceMean_def
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    phaseSpaceMean f φ = ∫ z, phaseSpaceDensity f φ z • z := by rfl

/-- Phase-space covariance matrix `Σ_{f, φ} := TauCeti.covMatrix (phaseSpaceMeasure f φ)` on
`Fin d ⊕ Fin d`. -/
def phaseSpaceCovariance
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  TauCeti.covMatrix (phaseSpaceMeasure f φ)

theorem phaseSpaceCovariance_def
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    phaseSpaceCovariance f φ = TauCeti.covMatrix (phaseSpaceMeasure f φ) := by rfl

private lemma integral_phaseSpaceMeasure_coord
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) (i : Fin d ⊕ Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d ⊕ Fin d), u i ∂(phaseSpaceMeasure f φ)) =
      (Metaplectic.phaseSpaceEquiv (Fin d)).symm (phaseSpaceMean f φ) i := by
  let L : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (Metaplectic.phaseSpaceEquiv (Fin d)).symm.toContinuousLinearMap
  change (∫ u : EuclideanSpace ℝ (Fin d ⊕ Fin d),
    (EuclideanSpace.proj i) u ∂(phaseSpaceMeasure f φ)) =
    (Metaplectic.phaseSpaceEquiv (Fin d)).symm (phaseSpaceMean f φ) i
  rw [integral_phaseSpaceMeasure f φ (EuclideanSpace.proj i).continuous.aestronglyMeasurable,
    phaseSpaceMean_def]
  have hcomm := L.integral_comp_comm (integrable_phaseSpaceDensity_smul_id hmom)
  simpa [L, map_smul, smul_eq_mul] using hcomm

/-- Entrywise integral representation of `phaseSpaceCovariance`:
`Σ_{f, φ} i j = ∫ z, (z - m)ᵢ (z - m)ⱼ p_{f, φ}(z) dz`. -/
theorem phaseSpaceCovariance_eq_integral
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) (i j : Fin d ⊕ Fin d) :
    phaseSpaceCovariance f φ i j =
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) i *
          (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) j *
          phaseSpaceDensity f φ z := by
  rw [phaseSpaceCovariance_def, TauCeti.covMatrix_apply, ProbabilityTheory.covariance,
    integral_phaseSpaceMeasure_coord hmom i, integral_phaseSpaceMeasure_coord hmom j]
  have hmeas : AEStronglyMeasurable
      (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
        (u i - (Metaplectic.phaseSpaceEquiv (Fin d)).symm (phaseSpaceMean f φ) i) *
          (u j - (Metaplectic.phaseSpaceEquiv (Fin d)).symm (phaseSpaceMean f φ) j))
      (phaseSpaceMeasure f φ) :=
    (((EuclideanSpace.proj i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj j).continuous.sub continuous_const)).aestronglyMeasurable
  rw [integral_phaseSpaceMeasure f φ hmeas]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul, map_sub, PiLp.sub_apply]
  ring

private lemma integrable_phaseSpaceEquiv_sub_mul_phaseSpaceDensity
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) (i j : Fin d ⊕ Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) i *
        (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) j *
        phaseSpaceDensity f φ z) volume := by
  let e := (Metaplectic.phaseSpaceEquiv (Fin d)).symm
  let m := phaseSpaceMean f φ
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      e (z - m) i * e (z - m) j * phaseSpaceDensity f φ z :=
    ((((EuclideanSpace.proj i).continuous.comp
      (e.continuous.comp (continuous_id.sub continuous_const))).mul
      ((EuclideanSpace.proj j).continuous.comp
      (e.continuous.comp (continuous_id.sub continuous_const)))).mul
      (continuous_phaseSpaceDensity f φ))
  refine ((hmom.const_mul 4).add ((integrable_phaseSpaceDensity f φ).const_mul
    (2 * ‖e m‖ ^ 2))).mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hi := PiLp.norm_apply_le (e (z - m)) i
  have hj := PiLp.norm_apply_le (e (z - m)) j
  have hsq : ‖e (z - m)‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 + 2 * ‖e m‖ ^ 2 := by
    have htri : ‖e (z - m)‖ ≤ ‖e z‖ + ‖e m‖ := by
      rw [map_sub]; exact norm_sub_le _ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖e z‖ + ‖e m‖) ^ 2 ≤
        2 * ‖e z‖ ^ 2 + 2 * ‖e m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖e z‖ - ‖e m‖)]
    linarith [norm_sq_phaseSpaceEquiv_symm_le z]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (phaseSpaceDensity_nonneg f φ z)]
  have hprod : ‖e (z - m) i‖ * ‖e (z - m) j‖ ≤ ‖e (z - m)‖ ^ 2 := by
    rw [sq]; exact mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)
  have hle :
      ‖e (z - m) i‖ * ‖e (z - m) j‖ * phaseSpaceDensity f φ z ≤
        4 * (‖z‖ ^ 2 * phaseSpaceDensity f φ z) +
          2 * ‖e m‖ ^ 2 * phaseSpaceDensity f φ z :=
    calc ‖e (z - m) i‖ * ‖e (z - m) j‖ * phaseSpaceDensity f φ z
        ≤ (4 * ‖z‖ ^ 2 + 2 * ‖e m‖ ^ 2) * phaseSpaceDensity f φ z :=
          mul_le_mul_of_nonneg_right (hprod.trans hsq) (phaseSpaceDensity_nonneg f φ z)
      _ = 4 * (‖z‖ ^ 2 * phaseSpaceDensity f φ z) +
          2 * ‖e m‖ ^ 2 * phaseSpaceDensity f φ z := by ring
  simpa only [Pi.add_apply] using hle

/-- The phase-space covariance matrix `Σ_{f, φ}` is positive semidefinite. -/
theorem posSemidef_phaseSpaceCovariance
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    (phaseSpaceCovariance f φ).PosSemidef := by
  have hfin := isFiniteMeasure_phaseSpaceMeasure f φ
  rw [phaseSpaceCovariance_def]
  exact TauCeti.posSemidef_covMatrix (phaseSpaceMeasure f φ) (memLp_id_phaseSpaceMeasure hmom)

/-- Top-left block `Σ_{xx}` of `phaseSpaceCovariance`. -/
def covBlockXX (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Matrix (Fin d) (Fin d) ℝ := (phaseSpaceCovariance f φ).toBlocks₁₁
theorem covBlockXX_def (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    covBlockXX f φ = (phaseSpaceCovariance f φ).toBlocks₁₁ := by rfl
@[simp] theorem covBlockXX_apply (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) : covBlockXX f φ i j = phaseSpaceCovariance f φ (Sum.inl i) (Sum.inl j) := by
  rfl

/-- Top-right cross block `Σ_{xω}` of `phaseSpaceCovariance`. -/
def covBlockXOmega (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Matrix (Fin d) (Fin d) ℝ := (phaseSpaceCovariance f φ).toBlocks₁₂
theorem covBlockXOmega_def (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    covBlockXOmega f φ = (phaseSpaceCovariance f φ).toBlocks₁₂ := by rfl
@[simp] theorem covBlockXOmega_apply (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) : covBlockXOmega f φ i j = phaseSpaceCovariance f φ (Sum.inl i) (Sum.inr j) := by
  rfl

/-- Bottom-left cross block `Σ_{ωx}` of `phaseSpaceCovariance`. -/
def covBlockOmegaX (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Matrix (Fin d) (Fin d) ℝ := (phaseSpaceCovariance f φ).toBlocks₂₁
theorem covBlockOmegaX_def (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    covBlockOmegaX f φ = (phaseSpaceCovariance f φ).toBlocks₂₁ := by rfl
@[simp] theorem covBlockOmegaX_apply (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) : covBlockOmegaX f φ i j = phaseSpaceCovariance f φ (Sum.inr i) (Sum.inl j) := by
  rfl

/-- Bottom-right block `Σ_{ωω}` of `phaseSpaceCovariance`. -/
def covBlockOmegaOmega (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Matrix (Fin d) (Fin d) ℝ := (phaseSpaceCovariance f φ).toBlocks₂₂
theorem covBlockOmegaOmega_def (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    covBlockOmegaOmega f φ = (phaseSpaceCovariance f φ).toBlocks₂₂ := by rfl
@[simp] theorem covBlockOmegaOmega_apply
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) :
    covBlockOmegaOmega f φ i j = phaseSpaceCovariance f φ (Sum.inr i) (Sum.inr j) := by rfl

theorem fromBlocks_covBlocks (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Matrix.fromBlocks (covBlockXX f φ) (covBlockXOmega f φ)
        (covBlockOmegaX f φ) (covBlockOmegaOmega f φ) =
      phaseSpaceCovariance f φ :=
  Matrix.fromBlocks_toBlocks (phaseSpaceCovariance f φ)

theorem posSemidef_covBlockXX
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    (covBlockXX f φ).PosSemidef :=
  (posSemidef_phaseSpaceCovariance hmom).submatrix Sum.inl

theorem phaseSpaceEquiv_symm_shearMap (C : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (Metaplectic.phaseSpaceEquiv (Fin d)).symm (shearMap C z) =
      WithLp.toLp 2 (Matrix.lowerSymplecticShear C *ᵥ
        WithLp.ofLp ((Metaplectic.phaseSpaceEquiv (Fin d)).symm z)) := by
  have hlin := Metaplectic.toEuclideanLin_lowerSymplecticShear C
    (Metaplectic.phaseSpaceMk z.1 z.2)
  rw [Metaplectic.phaseSpacePos_phaseSpaceMk, Metaplectic.phaseSpaceFreq_phaseSpaceMk,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply] at hlin
  rw [Metaplectic.phaseSpaceEquiv_symm_apply, Metaplectic.phaseSpaceEquiv_symm_apply,
    shearMap_apply]
  exact hlin.symm

end MomentsAndCovariance

/-! ### STFT, mean, covariance, and coupling defect under chirp (`prop:stft_chirp_cov`,
`prop:mean_cov_transform`, `def:coupling_defect`, `cor:coupling_created`) -/

section ChirpCovariance

variable {d : ℕ}

private lemma shearMap_measurableEquiv_coe (C : Matrix (Fin d) (Fin d) ℝ) :
    ⇑((shearEquiv C).toHomeomorph.toMeasurableEquiv) = shearMap C :=
  coe_shearEquiv C

private lemma measurePreserving_shearEquiv (C : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving ((shearEquiv C).toHomeomorph.toMeasurableEquiv) volume volume := by
  simpa only [shearMap_measurableEquiv_coe] using shearMap_measurePreserving C

/-- **STFT covariance under chirp (`prop:stft_chirp_cov`, `eq:stft_covariance`)**:
`V_{U_C φ} (U_C f)(x, ω) = exp (-π i xᵀ C x) V_φ f(x, ω - C x)`. -/
theorem stft_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    Gabor.Euclidean.stft (Metaplectic.chirpLp C φ) (Metaplectic.chirpLp C f) x ω =
      Complex.exp (-Real.pi * Complex.I *
          ((WithLp.ofLp x ⬝ᵥ (C *ᵥ WithLp.ofLp x) : ℝ) : ℂ)) *
        Gabor.Euclidean.stft φ f x (ω - WithLp.toLp 2 (C *ᵥ WithLp.ofLp x)) := by
  have hiso : ⟪Gabor.Euclidean.timeFreqShiftLp x ω (Metaplectic.chirpLp C φ),
        Metaplectic.chirpLp C f⟫_ℂ =
      ⟪(Metaplectic.chirpLp C).symm
        (Gabor.Euclidean.timeFreqShiftLp x ω (Metaplectic.chirpLp C φ)), f⟫_ℂ := by
    rw [← (Metaplectic.chirpLp C).inner_map_map
      ((Metaplectic.chirpLp C).symm
        (Gabor.Euclidean.timeFreqShiftLp x ω (Metaplectic.chirpLp C φ))) f,
      LinearIsometryEquiv.apply_symm_apply]
  rw [Gabor.Euclidean.stft_apply, hiso, chirpLp_symm_timeFreqShiftLp_chirpLp hC x ω φ,
    inner_smul_left, ← Gabor.Euclidean.stft_apply]
  have h1 : (shearMap (-C) (x, ω)).1 = x := by simp
  have h2 : (shearMap (-C) (x, ω)).2 = ω - WithLp.toLp 2 (C *ᵥ WithLp.ofLp x) := by
    simp only [shearMap_apply, Matrix.neg_mulVec]
    ext j; simp [sub_eq_add_neg]
  rw [h1, h2]
  congr 1
  rw [starRingEnd_apply, Complex.star_def, Metaplectic.star_quadraticChirpFun,
    Metaplectic.quadraticChirpFun_eq_inner, real_inner_comm]
  have hdot :
      ⟪WithLp.toLp 2 ((-C).mulVec (WithLp.ofLp x)), x⟫_ℝ =
        -(WithLp.ofLp x ⬝ᵥ (C *ᵥ WithLp.ofLp x)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.neg_mulVec,
      dotProduct_neg]
  rw [hdot]
  congr 1
  push_cast
  ring

/-- **Density pullback under chirp (`eq:energy_covariance`, `eq:density_pullback`)**:
`p_{U_C f, U_C φ}(z) = p_{f, φ}(S_C⁻¹ z)`. -/
theorem phaseSpaceDensity_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseSpaceDensity (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) z =
      phaseSpaceDensity f φ (shearMap (-C) z) := by
  rcases z with ⟨x, ω⟩
  have h1 : (shearMap (-C) (x, ω)).1 = x := by simp
  have h2 : (shearMap (-C) (x, ω)).2 = ω - WithLp.toLp 2 (C *ᵥ WithLp.ofLp x) := by
    simp only [shearMap_apply, Matrix.neg_mulVec]
    ext j; simp [sub_eq_add_neg]
  rw [phaseSpaceDensity_apply, stft_chirpLp hC, norm_mul,
    show -Real.pi * Complex.I * ((WithLp.ofLp x ⬝ᵥ (C *ᵥ WithLp.ofLp x) : ℝ) : ℂ) =
      ((-Real.pi * (WithLp.ofLp x ⬝ᵥ (C *ᵥ WithLp.ofLp x)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, phaseSpaceDensity_apply]
  exact congr_arg₂ (fun a b ↦ ‖Gabor.Euclidean.stft φ f a b‖ ^ 2) h1.symm h2.symm

/-- Preservation of finite second moments under chirp transport. -/
theorem hasFiniteSecondMoments_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    HasFiniteSecondMoments (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) := by
  rw [hasFiniteSecondMoments_iff]
  simp_rw [phaseSpaceDensity_chirpLp hC f φ]
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let Φ : E ≃ᵐ E := (shearEquiv C).toHomeomorph.toMeasurableEquiv
  rw [← (measurePreserving_shearEquiv C).integrable_comp_emb Φ.measurableEmbedding]
  have hcomp : (fun z : E ↦ ‖z‖ ^ 2 * phaseSpaceDensity f φ (shearMap (-C) z)) ∘ Φ =
      fun w : E ↦ ‖shearEquiv C w‖ ^ 2 * phaseSpaceDensity f φ w := by
    ext w
    rw [Function.comp_apply,
      show Φ w = shearMap C w from congrFun (shearMap_measurableEquiv_coe C) w,
      shearMap_neg_comp, coe_shearEquiv]
  rw [hcomp]
  let L : E →L[ℝ] E := (shearEquiv C).toContinuousLinearMap
  refine (hmom.const_mul (‖L‖ ^ 2)).mono' ?_ (.of_forall fun w ↦ ?_)
  · exact ((L.continuous.norm.pow 2).mul (continuous_phaseSpaceDensity f φ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (phaseSpaceDensity_nonneg f φ w))]
    have hbd : ‖L w‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm w) 2
    calc ‖shearEquiv C w‖ ^ 2 * phaseSpaceDensity f φ w
        ≤ (‖L‖ ^ 2 * ‖w‖ ^ 2) * phaseSpaceDensity f φ w :=
          mul_le_mul_of_nonneg_right hbd (phaseSpaceDensity_nonneg f φ w)
      _ = ‖L‖ ^ 2 * (‖w‖ ^ 2 * phaseSpaceDensity f φ w) := by ring

/-- **Mean transformation rule (`prop:mean_cov_transform`, `eq:mean_transform`)**:
`m_{U_C f, U_C φ} = S_C m_{f, φ}`. -/
theorem phaseSpaceMean_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    phaseSpaceMean (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) =
      shearMap C (phaseSpaceMean f φ) := by
  rw [phaseSpaceMean_def]
  simp_rw [phaseSpaceDensity_chirpLp hC f φ]
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  have hcomp :
      (∫ z : E, phaseSpaceDensity f φ (shearMap (-C) z) • z) =
        ∫ w : E, phaseSpaceDensity f φ w • shearEquiv C w := by
    rw [← (measurePreserving_shearEquiv C).integral_comp'
      (fun z : E ↦ phaseSpaceDensity f φ (shearMap (-C) z) • z)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [shearMap_measurableEquiv_coe, shearMap_neg_comp, coe_shearEquiv]
  rw [hcomp]
  have hcomm := (shearEquiv C).toContinuousLinearMap.integral_comp_comm
    (integrable_phaseSpaceDensity_smul_id hmom)
  simpa only [ContinuousLinearEquiv.coe_coe, coe_shearEquiv, map_smul, phaseSpaceMean_def] using
    hcomm

/-- **Covariance transformation rule (`prop:mean_cov_transform`, `eq:cov_transform`)**:
`Σ_{U_C f, U_C φ} = S_C Σ_{f, φ} S_Cᵀ`. -/
theorem phaseSpaceCovariance_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    phaseSpaceCovariance (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) =
      Matrix.lowerSymplecticShear C * phaseSpaceCovariance f φ *
        (Matrix.lowerSymplecticShear C)ᵀ := by
  ext i j
  have hmomC := hasFiniteSecondMoments_chirpLp hC hmom
  rw [phaseSpaceCovariance_eq_integral hmomC i j, phaseSpaceMean_chirpLp hC hmom]
  simp_rw [phaseSpaceDensity_chirpLp hC f φ]
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let m := phaseSpaceMean f φ
  let e := (Metaplectic.phaseSpaceEquiv (Fin d)).symm
  have hsub :
      (∫ z : E, e (z - shearMap C m) i * e (z - shearMap C m) j *
          phaseSpaceDensity f φ (shearMap (-C) z)) =
        ∫ w : E,
          (∑ k : Fin d ⊕ Fin d, Matrix.lowerSymplecticShear C i k * e (w - m) k) *
            (∑ l : Fin d ⊕ Fin d, Matrix.lowerSymplecticShear C j l * e (w - m) l) *
            phaseSpaceDensity f φ w := by
    rw [← (measurePreserving_shearEquiv C).integral_comp' (fun z : E ↦
      e (z - shearMap C m) i * e (z - shearMap C m) j *
        phaseSpaceDensity f φ (shearMap (-C) z))]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hsm : shearMap C w - shearMap C m = shearMap C (w - m) := by
      simp only [← coe_shearEquiv C, map_sub]
    dsimp only
    rw [shearMap_measurableEquiv_coe, shearMap_neg_comp, hsm, phaseSpaceEquiv_symm_shearMap]
    simp only [Matrix.mulVec, dotProduct]
    rfl
  rw [hsub]
  have hint_kl := integrable_phaseSpaceEquiv_sub_mul_phaseSpaceDensity hmom
  have hexpand :
      (fun w : E ↦
        (∑ k : Fin d ⊕ Fin d, Matrix.lowerSymplecticShear C i k * e (w - m) k) *
          (∑ l : Fin d ⊕ Fin d, Matrix.lowerSymplecticShear C j l * e (w - m) l) *
          phaseSpaceDensity f φ w) =
        fun w : E ↦ ∑ k : Fin d ⊕ Fin d, ∑ l : Fin d ⊕ Fin d,
          (Matrix.lowerSymplecticShear C i k * Matrix.lowerSymplecticShear C j l) *
            (e (w - m) k * e (w - m) l * phaseSpaceDensity f φ w) := by
    ext w
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  trans ∑ k : Fin d ⊕ Fin d, ∑ l : Fin d ⊕ Fin d,
      ∫ w : E, (Matrix.lowerSymplecticShear C i k * Matrix.lowerSymplecticShear C j l) *
        (e (w - m) k * e (w - m) l * phaseSpaceDensity f φ w)
  · rw [hexpand, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (hint_kl k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum _ fun l _ ↦ (hint_kl k l).const_mul _
  · rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, phaseSpaceCovariance_eq_integral hmom k l]
    ring

/-- **Block transformation identities (`prop:mean_cov_transform`, `eq:block_transform`)**. -/
theorem covBlocks_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) :
    covBlockXX (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) = covBlockXX f φ ∧
    covBlockXOmega (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) =
      covBlockXOmega f φ + covBlockXX f φ * Cᵀ ∧
    covBlockOmegaX (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) =
      covBlockOmegaX f φ + C * covBlockXX f φ ∧
    covBlockOmegaOmega (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) =
      covBlockOmegaOmega f φ + C * covBlockXOmega f φ + covBlockOmegaX f φ * Cᵀ +
        C * covBlockXX f φ * Cᵀ := by
  have hcov := phaseSpaceCovariance_chirpLp hC hmom
  rw [← fromBlocks_covBlocks (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ),
    ← fromBlocks_covBlocks f φ, Matrix.lowerSymplecticShear_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hcov
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_inj] at hcov
  rcases hcov with ⟨h11, h12, h21, h22⟩
  rw [Matrix.add_mul] at h22
  refine ⟨h11, h12.trans (add_comm _ _), h21.trans (add_comm _ _), ?_⟩
  rw [h22]; abel

/-- Time-frequency coupling defect `D(f, φ) := ‖Σ_{xω}‖_F` (`\label{def:coupling_defect}`). -/
def couplingDefect
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  matrixFrobeniusNorm (covBlockXOmega f φ)

theorem couplingDefect_def
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    couplingDefect f φ = matrixFrobeniusNorm (covBlockXOmega f φ) := by rfl

theorem couplingDefect_nonneg
    (f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ couplingDefect f φ :=
  matrixFrobeniusNorm_nonneg _

/-- **Chirp creates coupling from a decoupled baseline (`cor:coupling_created`, part 1)**:
if `Σ_{xω} = 0` and `C` is symmetric, then `D(U_C f, U_C φ) = ‖Σ_{xx} Cᵀ‖_F`. -/
theorem couplingDefect_chirpLp_of_decoupled {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) (hdec : covBlockXOmega f φ = 0) :
    couplingDefect (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) =
      matrixFrobeniusNorm (covBlockXX f φ * Cᵀ) := by
  rw [couplingDefect_def, (covBlocks_chirpLp hC hmom).2.1, hdec, zero_add]

/-- **Strict positivity of chirp-induced coupling (`cor:coupling_created`, part 2)**:
if `Σ_{xx}` is positive definite, `Σ_{xω} = 0`, `C = Cᵀ`, and `C ≠ 0`, then `D(U_C f, U_C φ) > 0`.
-/
theorem couplingDefect_chirpLp_pos_of_posDef {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {f φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments f φ) (hdec : covBlockXOmega f φ = 0)
    (hXX : (covBlockXX f φ).PosDef) (hC0 : C ≠ 0) :
    0 < couplingDefect (Metaplectic.chirpLp C f) (Metaplectic.chirpLp C φ) := by
  rw [couplingDefect_chirpLp_of_decoupled hC hmom hdec, matrixFrobeniusNorm_pos_iff]
  intro hmul
  apply hC0
  have hCt : Cᵀ = 0 := by
    let _ := hXX.isUnit.invertible
    calc Cᵀ = (covBlockXX f φ)⁻¹ * (covBlockXX f φ * Cᵀ) := by
          rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = 0 := by rw [hmul, Matrix.mul_zero]
  simpa using congrArg Matrix.transpose hCt

end ChirpCovariance

/-! ### Stability constants versus phase-space coupling (`prop:analysis_synthesis_conjugacy`,
`prop:coupling_vs_bounds`) -/

section StabilityVsCoupling

variable {d : ℕ}

/-- Optimal Bessel bound invariance under `(U_C, S_C)` (`prop:analysis_synthesis_conjugacy`). -/
theorem optimalGaborBesselBound_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    optimalGaborBesselBound (Metaplectic.chirpLp C g) (shearMap C '' Λ) =
      optimalGaborBesselBound g Λ := by
  rw [optimalGaborBesselBound_def, optimalGaborBesselBound_def]
  congr 1; ext B; exact isGaborBesselLp_chirpLp_image_iff hC

/-- Operator norm invariance of the Gabor analysis operator under `(U_C, S_C)`
(`prop:analysis_synthesis_conjugacy`). -/
theorem norm_analysisCLM_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) :
    ‖(hg.chirpTransport hC).analysisCLM‖ = ‖hg.analysisCLM‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← optimalGaborBesselBound_eq_opNorm_analysisCLM_sq (hg.chirpTransport hC),
    ← optimalGaborBesselBound_eq_opNorm_analysisCLM_sq hg,
    optimalGaborBesselBound_chirpTransport hC]

/-- Operator norm invariance of the Gabor synthesis operator under `(U_C, S_C)`
(`prop:analysis_synthesis_conjugacy`). -/
theorem norm_synthesisCLM_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) :
    ‖(hg.chirpTransport hC).synthesisCLM‖ = ‖hg.synthesisCLM‖ := by
  rw [IsGaborBesselLp.synthesisCLM_eq_adjoint, IsGaborBesselLp.synthesisCLM_eq_adjoint,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact norm_analysisCLM_chirpTransport hg hC

/-- **Arbitrarily large coupling at fixed frame bounds (`prop:coupling_vs_bounds`)**:
along `C_t = t C_0` (`t > 0`), the frame bounds `(A, B)` are preserved while
`D(U_{C_t} g, U_{C_t} φ) = t ‖Σ_{xx} C_0ᵀ‖_F → ∞`. Stated without requiring `‖g‖ = 1` or
`‖φ‖ = 1`, as `TauCeti.covMatrix` and `phaseSpaceCovariance_eq_integral` hold for general
finite-second-moment windows (see `isProbabilityMeasure_phaseSpaceMeasure` and
`exists_couplingDefect_vs_frame_bounds_witness` for the normalized probability-measure case). -/
theorem couplingDefect_vs_frame_bounds
    {g₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_supp : HasCompactSupport g₀) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g₀)
    (hφ_supp : HasCompactSupport φ₀) (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₀)
    (hg_mem : MemLp g₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hφ_mem : MemLp φ₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hframe : IsGaborFrameLp (hg_mem.toLp g₀) Λ A B)
    (hdec : covBlockXOmega (hg_mem.toLp g₀) (hφ_mem.toLp φ₀) = 0)
    (hXX : (covBlockXX (hg_mem.toLp g₀) (hφ_mem.toLp φ₀)).PosDef)
    {C₀ : Matrix (Fin d) (Fin d) ℝ} (hC₀ : C₀.IsSymm) (hC₀_ne : C₀ ≠ 0) :
    (∀ t : ℝ, 0 < t →
      IsGaborFrameLp (Metaplectic.chirpLp (t • C₀) (hg_mem.toLp g₀))
        (shearMap (t • C₀) '' Λ) A B) ∧
    ((∀ t : ℝ, 0 < t →
      couplingDefect (Metaplectic.chirpLp (t • C₀) (hg_mem.toLp g₀))
          (Metaplectic.chirpLp (t • C₀) (hφ_mem.toLp φ₀)) =
        t * matrixFrobeniusNorm (covBlockXX (hg_mem.toLp g₀) (hφ_mem.toLp φ₀) * C₀ᵀ)) ∧
    Tendsto (fun t : ℝ ↦
      couplingDefect (Metaplectic.chirpLp (t • C₀) (hg_mem.toLp g₀))
        (Metaplectic.chirpLp (t • C₀) (hφ_mem.toLp φ₀)))
      atTop atTop) := by
  let g := hg_mem.toLp g₀
  let φ := hφ_mem.toLp φ₀
  have hmom := hasFiniteSecondMoments_of_compactSupport_contDiff
    hg_supp hg_smooth hφ_supp hφ_smooth hg_mem hφ_mem
  have hsymm : ∀ t : ℝ, (t • C₀).IsSymm := fun t ↦ Matrix.IsSymm.ext fun i j ↦ by
    simp [hC₀.apply]
  have hlin : ∀ t : ℝ, 0 < t →
      couplingDefect (Metaplectic.chirpLp (t • C₀) g) (Metaplectic.chirpLp (t • C₀) φ) =
        t * matrixFrobeniusNorm (covBlockXX g φ * C₀ᵀ) := fun t ht ↦ by
    rw [couplingDefect_chirpLp_of_decoupled (hsymm t) hmom hdec, Matrix.transpose_smul,
      Matrix.mul_smul, matrixFrobeniusNorm_smul, abs_of_pos ht]
  refine ⟨fun t _ ↦ hframe.chirpTransport (hsymm t), hlin, ?_⟩
  have hmul_ne : covBlockXX g φ * C₀ᵀ ≠ 0 := fun h0 ↦ hC₀_ne (by
    let _ := hXX.isUnit.invertible
    have hCt : C₀ᵀ = 0 := by
      calc C₀ᵀ = (covBlockXX g φ)⁻¹ * (covBlockXX g φ * C₀ᵀ) := by
            rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = 0 := by rw [h0, Matrix.mul_zero]
    simpa using congrArg Matrix.transpose hCt)
  have hc_pos : 0 < matrixFrobeniusNorm (covBlockXX g φ * C₀ᵀ) :=
    matrixFrobeniusNorm_pos_iff.mpr hmul_ne
  refine Tendsto.congr' ?_ (tendsto_id.atTop_mul_const hc_pos)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hlin t ht).symm

end StabilityVsCoupling

/-! ### Non-vacuity witness for `prop:coupling_vs_bounds` (`1 ≤ d`, `C_c^\infty` tensor window) -/

section NonVacuityWitness

private lemma covBlockXOmega_eq_zero_of_im_eq_zero {d : ℕ}
    {f₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_mem : MemLp f₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hφ_mem : MemLp φ₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_im : ∀ t, (f₀ t).im = 0) (hφ_im : ∀ t, (φ₀ t).im = 0)
    (hmom : HasFiniteSecondMoments (hf_mem.toLp f₀) (hφ_mem.toLp φ₀)) :
    covBlockXOmega (hf_mem.toLp f₀) (hφ_mem.toLp φ₀) = 0 := by
  let f := hf_mem.toLp f₀
  let φ := hφ_mem.toLp φ₀
  let E := EuclideanSpace ℝ (Fin d)
  have hstft_conj : ∀ x ξ : E,
      Gabor.Euclidean.stft φ f x (-ξ) = star (Gabor.Euclidean.stft φ f x ξ) := fun x ξ ↦ by
    rw [Gabor.Euclidean.stft_toLp_eq_stftFun hφ_mem hf_mem,
      Gabor.Euclidean.stft_toLp_eq_stftFun hφ_mem hf_mem,
      Gabor.Euclidean.stftFun_apply, Gabor.Euclidean.stftFun_apply, Complex.star_def,
      ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hf_star : star (f₀ t) = f₀ t := Complex.ext (by simp) (by simp [hf_im t])
    have hφ_star : star (φ₀ (t - x)) = φ₀ (t - x) :=
      Complex.ext (by simp) (by simp [hφ_im (t - x)])
    have hexp :
        starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ⟫_ℝ : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (⟪t, -ξ⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        inner_neg_right, Complex.ofReal_neg]
      ring
    simp only [map_mul, ← Complex.star_def, hf_star, hφ_star, hexp]
  have hdens_symm : ∀ x ξ : E, phaseSpaceDensity f φ (x, -ξ) = phaseSpaceDensity f φ (x, ξ) :=
    fun x ξ ↦ by simp only [phaseSpaceDensity_apply, hstft_conj, norm_star]
  let Φ : E × E ≃ᵐ E × E := (MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.neg E)
  have hmp : MeasurePreserving Φ volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure E)).prod (Measure.measurePreserving_neg _)
  have hm_snd : (phaseSpaceMean f φ).2 = 0 := by
    have heq : (phaseSpaceMean f φ).2 = -(phaseSpaceMean f φ).2 := by
      have hsnd : (phaseSpaceMean f φ).2 = ∫ z : E × E, phaseSpaceDensity f φ z • z.2 := by
        rw [phaseSpaceMean_def]
        exact ((ContinuousLinearMap.snd ℝ E E).integral_comp_comm
          (integrable_phaseSpaceDensity_smul_id hmom)).symm
      rw [hsnd]
      conv_lhs => rw [← hmp.integral_comp' (fun z : E × E ↦ phaseSpaceDensity f φ z • z.2)]
      have hcomp_snd :
          (fun z : E × E ↦ phaseSpaceDensity f φ (Φ z) • (Φ z).2) =
            fun z : E × E ↦ -(phaseSpaceDensity f φ z • z.2) := by
        funext ⟨x, ξ⟩
        dsimp only
        rw [show Φ (x, ξ) = (x, -ξ) from rfl, hdens_symm, smul_neg]
      rw [hcomp_snd, integral_neg]
    have h2 : (2 : ℝ) • (phaseSpaceMean f φ).2 = 0 := by
      rw [two_smul]; nth_rw 2 [heq]; simp
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  ext i j
  rw [covBlockXOmega_apply, phaseSpaceCovariance_eq_integral hmom, Matrix.zero_apply]
  have heq :
      (∫ z : E × E,
          (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) (Sum.inl i) *
          (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) (Sum.inr j) *
          phaseSpaceDensity f φ z) =
      -(∫ z : E × E,
          (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) (Sum.inl i) *
          (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) (Sum.inr j) *
          phaseSpaceDensity f φ z) := by
    conv_lhs => rw [← hmp.integral_comp' (fun z : E × E ↦
      (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) (Sum.inl i) *
        (Metaplectic.phaseSpaceEquiv (Fin d)).symm (z - phaseSpaceMean f φ) (Sum.inr j) *
        phaseSpaceDensity f φ z)]
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    rcases z with ⟨x, ξ⟩
    dsimp only
    rw [show Φ (x, ξ) = (x, -ξ) from rfl]
    simp only [Metaplectic.phaseSpaceEquiv_symm_apply, Metaplectic.phaseSpaceMk_apply_inl,
      Metaplectic.phaseSpaceMk_apply_inr, Prod.fst_sub, Prod.snd_sub,
      PiLp.sub_apply, hm_snd, sub_zero, hdens_symm]
    change (x i - (phaseSpaceMean f φ).1 i) * (-(ξ j)) * phaseSpaceDensity f φ (x, ξ) = _
    ring
  linarith

private lemma posDef_covBlockXX_of_stft_ne_zero {d : ℕ}
    {g φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmom : HasFiniteSecondMoments g φ)
    (hne : Gabor.Euclidean.stft φ g 0 0 ≠ 0) :
    (covBlockXX g φ).PosDef := by
  let E := EuclideanSpace ℝ (Fin d)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_covBlockXX hmom).isHermitian fun v hv ↦ ?_
  simp only [star_trivial]
  let m := phaseSpaceMean g φ
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun z : E × E ↦
        (z.1 i - m.1 i) * (z.1 j - m.1 j) * phaseSpaceDensity g φ z) volume := fun i j ↦ by
    simpa only [Metaplectic.phaseSpaceEquiv_symm_apply, Metaplectic.phaseSpaceMk_apply_inl,
      Prod.fst_sub, PiLp.sub_apply] using
      integrable_phaseSpaceEquiv_sub_mul_phaseSpaceDensity hmom (Sum.inl i) (Sum.inl j)
  let vE : E := WithLp.toLp 2 v
  let h : E × E → ℝ := fun z ↦ ⟪vE, z.1 - m.1⟫_ℝ ^ 2 * phaseSpaceDensity g φ z
  have hcont : Continuous h :=
    ((continuous_const.inner (continuous_fst.sub continuous_const)).pow 2).mul
      (continuous_phaseSpaceDensity g φ)
  have hnonneg : ∀ z : E × E, 0 ≤ h z := fun _ ↦
    mul_nonneg (sq_nonneg _) (phaseSpaceDensity_nonneg g φ _)
  have hexpand : h = fun z : E × E ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (v i * v j) * ((z.1 i - m.1 i) * (z.1 j - m.1 j) * phaseSpaceDensity g φ z) := by
    ext z
    have hin : ⟪vE, z.1 - m.1⟫_ℝ = ∑ i : Fin d, v i * (z.1 i - m.1 i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_trivial, mul_comm]
      rfl
    dsimp only [h]
    rw [hin, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_h : Integrable h volume := by
    rw [hexpand]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_ij i j).const_mul _
  have hdot : v ⬝ᵥ (covBlockXX g φ *ᵥ v) = ∫ z : E × E, h z := by
    simp only [dotProduct, Matrix.mulVec]
    have h1 : (∑ i : Fin d, v i * ∑ j : Fin d, covBlockXX g φ i j * v j) =
        ∑ i : Fin d, ∑ j : Fin d,
          (v i * v j) * ∫ z : E × E,
            (z.1 i - m.1 i) * (z.1 j - m.1 j) * phaseSpaceDensity g φ z := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covBlockXX_apply, phaseSpaceCovariance_eq_integral hmom (Sum.inl i) (Sum.inl j)]
      simp only [Metaplectic.phaseSpaceEquiv_symm_apply, Metaplectic.phaseSpaceMk_apply_inl,
        Prod.fst_sub, PiLp.sub_apply]; ring
    rw [h1, hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_ij i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  rw [hdot, integral_pos_iff_support_of_nonneg_ae (.of_forall hnonneg) hint_h]
  have hp0 : 0 < phaseSpaceDensity g φ (0, 0) := by
    rw [phaseSpaceDensity_apply]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp (continuous_phaseSpaceDensity g φ).continuousAt
      (phaseSpaceDensity g φ (0, 0) / 2) (half_pos hp0)
  have hball_pos : ∀ z ∈ Metric.ball ((0, 0) : E × E) r, 0 < phaseSpaceDensity g φ z :=
    fun z hz ↦ by have := hr_ball hz; rw [Real.dist_eq, abs_lt] at this; linarith
  have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
    simpa [vE] using congrFun (congrArg WithLp.ofLp h0) i)
  have hvE_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let ε : ℝ := (r / 2) / ‖vE‖
  have hε_pos : 0 < ε := by positivity
  have hmem0 : ((0 : E), (0 : E)) ∈ Metric.ball ((0, 0) : E × E) r := by
    simpa [Metric.mem_ball] using hr_pos
  have hmem1 : (ε • vE, (0 : E)) ∈ Metric.ball ((0, 0) : E × E) r := by
    simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, norm_zero, norm_smul,
      Real.norm_of_nonneg hε_pos.le, ε, div_mul_cancel₀ _ hvE_pos.ne']
    exact max_lt (by linarith) hr_pos
  have hex : ∃ z₀ : E × E, 0 < h z₀ := by
    by_cases h0 : ⟪vE, (0 : E) - m.1⟫_ℝ = 0
    · refine ⟨(ε • vE, (0 : E)), mul_pos (sq_pos_of_ne_zero ?_) (hball_pos _ hmem1)⟩
      have hm_eq : ⟪vE, m.1⟫_ℝ = 0 := by
        simpa [zero_sub, inner_neg_right, neg_eq_zero] using h0
      rw [inner_sub_right, hm_eq, sub_zero, inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
    · exact ⟨(0, 0), mul_pos (sq_pos_of_ne_zero h0) (hball_pos _ hmem0)⟩
  obtain ⟨z₀, hz₀⟩ := hex
  have hopen : IsOpen (Function.support h) := by
    rw [show Function.support h = h ⁻¹' {0}ᶜ from rfl]
    exact isClosed_singleton.isOpen_compl.preimage hcont
  exact hopen.measure_pos volume ⟨z₀, hz₀.ne'⟩

private def smoothPou (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x

private lemma contDiff_smoothPou : ContDiff ℝ (⊤ : ℕ∞) smoothPou :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

private lemma smoothPou_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    smoothPou x = 0 := by
  simp only [Set.mem_Ioo, not_and, not_lt] at hx
  rcases le_or_gt x (-1) with hle | hgt
  · simp [smoothPou, Real.smoothTransition.zero_of_nonpos (by linarith : x + 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0)]
  · have hx1 : 1 ≤ x := hx hgt
    simp [smoothPou, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 1),
      Real.smoothTransition.one_of_one_le hx1]

private lemma smoothPou_nonneg (x : ℝ) : 0 ≤ smoothPou x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

private lemma smoothPou_le_one (x : ℝ) : smoothPou x ≤ 1 := by
  dsimp only [smoothPou]
  linarith [Real.smoothTransition.le_one (x + 1), Real.smoothTransition.nonneg x]

private lemma smoothPou_sum_eq_one (x : ℝ) : (∑' m : ℤ, smoothPou (x - m)) = 1 := by
  have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hfl2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hout : ∀ m ∉ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), smoothPou (x - m) = 0 := fun m hm ↦ by
    apply smoothPou_eq_zero_of_notMem_Ioo
    rintro ⟨h1, h2⟩
    apply hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hm1 : ⌊x⌋ - 1 < m := by exact_mod_cast (by linarith : (⌊x⌋ : ℝ) - 1 < m)
    have hm2 : m < ⌊x⌋ + 2 := by exact_mod_cast (by linarith : (m : ℝ) < (⌊x⌋ : ℝ) + 2)
    omega
  rw [tsum_eq_sum hout, Finset.sum_pair (by omega)]
  dsimp only [smoothPou]
  have h1 : Real.smoothTransition (x - (⌊x⌋ : ℝ) + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (x - ((⌊x⌋ + 1 : ℤ) : ℝ)) = 0 := by
    push_cast; exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hmid : x - ((⌊x⌋ + 1 : ℤ) : ℝ) + 1 = x - (⌊x⌋ : ℝ) := by push_cast; ring
  rw [h1, h2, hmid]; ring

/-- Non-vacuity witness for `prop:coupling_vs_bounds` in every dimension `1 ≤ d`, constructed from
a normalized real `C_c^\infty(ℝᵈ)` tensor-product window generated by `Real.smoothTransition` and
`PainlessDual.isDualGaborWindow_partitionOfUnity_symm`. -/
theorem exists_couplingDefect_vs_frame_bounds_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ (g₀ : EuclideanSpace ℝ (Fin d) → ℂ)
      (hg_mem : MemLp g₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (A B : ℝ) (C₀ : Matrix (Fin d) (Fin d) ℝ),
      HasCompactSupport g₀ ∧ ContDiff ℝ (⊤ : ℕ∞) g₀ ∧
      ‖hg_mem.toLp g₀‖ = 1 ∧
      IsGaborFrameLp (hg_mem.toLp g₀) Λ A B ∧
      covBlockXOmega (hg_mem.toLp g₀) (hg_mem.toLp g₀) = 0 ∧
      (covBlockXX (hg_mem.toLp g₀) (hg_mem.toLp g₀)).PosDef ∧
      C₀.IsSymm ∧ C₀ ≠ 0 := by
  have hsupp_R : ∀ x ∉ Set.Icc (-1 : ℝ) (-1 + (2 : ℕ)), smoothPou x = 0 := fun x hx ↦
    smoothPou_eq_zero_of_notMem_Ioo fun hmem ↦ hx (by
      simpa only [Nat.cast_ofNat, show (-1 : ℝ) + 2 = 1 by norm_num] using
        Set.Ioo_subset_Icc_self hmem)
  have hdual1 : Gabor.IsDualGaborWindow (fun x ↦ (smoothPou x : ℂ))
      (fun x ↦ (Gabor.partitionDualWindow 2 (fun _ ↦ (1 / 3 : ℝ)) smoothPou x : ℂ)) 1 (1 / 3) :=
    Gabor.isDualGaborWindow_partitionOfUnity_symm (by omega) (-1)
      contDiff_smoothPou.continuous.aestronglyMeasurable
      ⟨1, fun x ↦ by rw [abs_of_nonneg (smoothPou_nonneg x)]; exact smoothPou_le_one x⟩
      hsupp_R (.of_forall smoothPou_sum_eq_one) ⟨by norm_num, by norm_num⟩
  let g1 : ℝ → ℂ := fun x ↦ (smoothPou x : ℂ)
  let γ1 : ℝ → ℂ := fun x ↦ (Gabor.partitionDualWindow 2 (fun _ ↦ (1 / 3 : ℝ)) smoothPou x : ℂ)
  have hg1_supp : HasCompactSupport g1 :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hnot ↦ hx (by
        simp only [g1, Complex.ofReal_eq_zero]
        exact hsupp_R x (by
          simpa only [Nat.cast_ofNat, show (-1 : ℝ) + 2 = 1 by norm_num] using hnot))
  have hγ1_supp : HasCompactSupport γ1 :=
    HasCompactSupport.of_support_subset_isCompact
      (Gabor.hasCompactSupport_partitionDualWindow 2 (fun _ ↦ (1 / 3 : ℝ)) hsupp_R).isCompact
      fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by dsimp only [γ1]; rw [h0, Complex.ofReal_zero])
  have hg1_smooth : ContDiff ℝ (⊤ : ℕ∞) g1 := Complex.ofRealCLM.contDiff.comp contDiff_smoothPou
  have hγ1_smooth : ContDiff ℝ (⊤ : ℕ∞) γ1 := by
    have hr_eq : Gabor.partitionDualWindow 2 (fun _ ↦ (1 / 3 : ℝ)) smoothPou =
        fun x ↦ ∑ n ∈ Finset.Icc (-(2 : ℤ) + 1) ((2 : ℤ) - 1),
          (1 / 3 : ℝ) * smoothPou (x + n) :=
      funext fun x ↦ Gabor.partitionDualWindow_def _ _ _ x
    have hr : ContDiff ℝ (⊤ : ℕ∞)
        (Gabor.partitionDualWindow 2 (fun _ ↦ (1 / 3 : ℝ)) smoothPou) := by
      rw [hr_eq]
      exact ContDiff.sum fun n _ ↦
        contDiff_const.mul (contDiff_smoothPou.comp (contDiff_id.add contDiff_const))
    exact Complex.ofRealCLM.contDiff.comp hr
  let a : Fin d → ℝ := fun _ ↦ 1
  let b : Fin d → ℝ := fun _ ↦ 1 / 3
  let w₀ : EuclideanSpace ℝ (Fin d) → ℂ := tensorProductFun (fun _ ↦ g1)
  obtain ⟨⟨hw_mem, hγ_mem, hw_dual⟩, hw_supp, _, hw_smooth, _⟩ :=
    tensor_dual_gabor_smooth_compactSupport (d := d) (a := a) (b := b)
      (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) (fun _ ↦ hdual1)
      (fun _ ↦ hg1_supp) (fun _ ↦ hγ1_supp) (fun _ ↦ hg1_smooth) (fun _ ↦ hγ1_smooth)
  obtain ⟨A, B, hw_frame⟩ :=
    InnerProductSpace.IsDualFrame.exists_isHilbertFrame_left (isDualGaborLp_iff.mp hw_dual)
  let w := hw_mem.toLp w₀
  have hw0_at0 : w₀ 0 = 1 := by simp [w₀, tensorProductFun_apply, g1, smoothPou]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hw_ae : (w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    have hae : w₀ =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
      hw_mem.coeFn_toLp.symm.trans hw_ae
    have heq : w₀ = 0 :=
      funext (congrFun ((hw_smooth.continuous.ae_eq_iff_eq volume continuous_zero).mp hae))
    exact one_ne_zero (by rw [← hw0_at0, heq, Pi.zero_apply] : (1 : ℂ) = 0)
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let r : ℝ := ‖w‖⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hwnorm_pos
  let g₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (r : ℂ) * w₀ x
  have hg₀_mem : MemLp g₀ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hw_mem.const_smul (r : ℂ)
  have hg_eq : hg₀_mem.toLp g₀ = (r : ℂ) • w := Lp.ext (by
    filter_upwards [hg₀_mem.coeFn_toLp, Lp.coeFn_smul (r : ℂ) w, hw_mem.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3])
  have hg_norm : ‖hg₀_mem.toLp g₀‖ = 1 := by
    rw [hg_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp only [r]; exact inv_mul_cancel₀ hwnorm_pos.ne'
  have hg_frame :
      IsGaborFrameLp (hg₀_mem.toLp g₀) (productLattice a b) (r ^ 2 * A) (r ^ 2 * B) := by
    rw [isGaborFrameLp_iff, InnerProductSpace.isHilbertFrame_iff]
    obtain ⟨hA_pos, hAB, hbounds⟩ := InnerProductSpace.isHilbertFrame_iff.mp hw_frame
    refine ⟨mul_pos (sq_pos_of_pos hr_pos) hA_pos, mul_le_mul_of_nonneg_left hAB (sq_nonneg r),
      fun f ↦ ?_⟩
    obtain ⟨hs_w, hlo_w, hhi_w⟩ := hbounds f
    have hterm : (fun p : ↥(productLattice a b) ↦
        ‖⟪gaborSystemLp (hg₀_mem.toLp g₀) (productLattice a b) p, f⟫_ℂ‖ ^ 2) =
        fun p ↦ r ^ 2 * ‖⟪gaborSystemLp w (productLattice a b) p, f⟫_ℂ‖ ^ 2 := by
      ext p
      rw [gaborSystemLp_apply, gaborSystemLp_apply, hg_eq, map_smul, inner_smul_left, norm_mul,
        RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]
    rw [hterm, tsum_mul_left]
    exact ⟨hs_w.mul_left _,
      by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo_w (sq_nonneg r),
      by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi_w (sq_nonneg r)⟩
  have hg₀_im : ∀ x, (g₀ x).im = 0 := fun x ↦ by
    have hw_im : (w₀ x).im = 0 := by
      rw [show w₀ x = ((∏ j : Fin d, smoothPou (x j) : ℝ) : ℂ) by
        simp [w₀, tensorProductFun_apply, g1], Complex.ofReal_im]
    simp [g₀, Complex.mul_im, hw_im]
  have hmom := hasFiniteSecondMoments_of_compactSupport_contDiff
    hw_supp.mul_left (contDiff_const.mul hw_smooth) hw_supp.mul_left
    (contDiff_const.mul hw_smooth) hg₀_mem hg₀_mem
  have hstft0 : Gabor.Euclidean.stft (hg₀_mem.toLp g₀) (hg₀_mem.toLp g₀) 0 0 ≠ 0 := by
    rw [Gabor.Euclidean.stft_zero_zero, inner_self_eq_norm_sq_to_K, hg_norm]; norm_num
  have hI_ne : (1 : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := by
    have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact one_ne_zero
  exact ⟨g₀, hg₀_mem, productLattice a b, r ^ 2 * A, r ^ 2 * B, 1,
    hw_supp.mul_left, contDiff_const.mul hw_smooth, hg_norm, hg_frame,
    covBlockXOmega_eq_zero_of_im_eq_zero hg₀_mem hg₀_mem hg₀_im hg₀_im hmom,
    posDef_covBlockXX_of_stft_ne_zero hmom hstft0, Matrix.isSymm_one, hI_ne⟩

end NonVacuityWitness

end Papers.arxiv_2606_09300
