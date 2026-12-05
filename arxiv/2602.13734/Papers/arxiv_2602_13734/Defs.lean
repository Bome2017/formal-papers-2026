module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The $L^2$-Norm of the Cauchy
   transform on circular annuli", arXiv:2602.13734, https://arxiv.org/abs/2602.13734, DOI:
   https://doi.org/10.1112/mtk.70114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Radial.Basic
public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Complex.CauchyKernel

/-!
# Core Definitions for the $L^2$-Norm of the Cauchy Transform on Circular Annuli

This module defines the function spaces, bounded planar Cauchy transform, Bessel cross-product
determinants, and Sturm–Liouville / planar Laplacian eigenvalue problems appearing in David Kalaj,
*"The $L^2$-Norm of the Cauchy transform on circular annuli"* (`arXiv:2602.13734`).

## Main declarations

* `Papers.«arxiv-2602.13734».DomainL2`, `Papers.«arxiv-2602.13734».AnnulusL2`,
  `Papers.«arxiv-2602.13734».radialMeasure`, `Papers.«arxiv-2602.13734».RadialL2`:
  planar and weighted radial $L^2$ Hilbert spaces on `Complex.openAnnulus r R` and
  `((r, R), ρ dρ)`.
* `Papers.«arxiv-2602.13734».cauchyTransformL2`, `Papers.«arxiv-2602.13734».annulusCauchyOp`:
  bounded $L^2(\Omega) \to L^2(\Omega)$ planar Cauchy transform constructed from
  `TauCeti.cauchyTransform` via Schur's test.
* `Papers.«arxiv-2602.13734».IsSLEigenfunction`, `Papers.«arxiv-2602.13734».IsSLEigenvalue`,
  `Papers.«arxiv-2602.13734».firstSLEigenvalue`:
  the Sturm–Liouville eigenvalue problem $-(\rho^{2m-1} F')' = \mu \rho^{2m-1} F$,
  $F'(r) = 0$, $F(R) = 0$.
* `Papers.«arxiv-2602.13734».besselMixedDet`, `Papers.«arxiv-2602.13734».kappaFirst`,
  `Papers.«arxiv-2602.13734».besselDirichletDet`,
  `Papers.«arxiv-2602.13734».dirichletBesselRoot`:
  Bessel cross-product determinants and their smallest positive roots $\kappa_{m,1}$ and $k_1$.
* `Papers.«arxiv-2602.13734».IsMixedNDEigenfunction`,
  `Papers.«arxiv-2602.13734».IsMixedNDEigenvalue`,
  `Papers.«arxiv-2602.13734».firstMixedNDEigenvalue`,
  `Papers.«arxiv-2602.13734».IsWeakMixedNDEigenvalue`:
  classical and weak mixed Neumann–Dirichlet Laplacian eigenvalue problems on $A(r, R)$.
* `Papers.«arxiv-2602.13734».complexToEuclidean`, `Papers.«arxiv-2602.13734».opensToEuclidean`,
  `Papers.«arxiv-2602.13734».domainFirstDirichletEigenvalue`:
  Euclidean identification of $\mathbb{C}$ with $\mathbb{R}^2$ and the first Dirichlet eigenvalue
  $\lambda_1(\Omega)$ via `TauCeti.PDE.firstDirichletEigenvalue`.

## Source correspondence

* `main.tex` (`arXiv:2602.13734`):
  - Introduction (`\label{thm:intro-main}`): `annulusCauchyOp`, `IsMixedNDEigenvalue`,
    `firstMixedNDEigenvalue`, `domainFirstDirichletEigenvalue`.
  - Section 2 (`\label{eq:SL-m}`, `\label{lem:bessel-m}`, `\label{eq:kappa-m}`,
    `\label{eq:kappa1}`): `radialMeasure`, `RadialL2`, `IsSLEigenvalue`, `firstSLEigenvalue`,
    `besselMixedDet`, `kappaFirst`.
  - Section 3 (`\label{eq:k1def}`, `\label{eq:kEqGeneral}`): `besselDirichletDet`,
    `dirichletBesselRoot`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Bornology
open scoped ENNReal NNReal InnerProductSpace Real Topology Laplacian

namespace Papers.arxiv_2602_13734

/-! ### Planar and Radial $L^2$ Spaces and Annulus Geometry -/

/-- The complex Hilbert space $L^2(\Omega, dA)$ on a planar set $\Omega \subset \mathbb{C}$. -/
abbrev DomainL2 (Ω : Set ℂ) : Type := Lp ℂ 2 (volume.restrict Ω)

/-- The complex Hilbert space $L^2(A(r, R), dA)$ on the open circular annulus
`Complex.openAnnulus r R`. -/
abbrev AnnulusL2 (r R : ℝ) : Type := DomainL2 (Complex.openAnnulus r R)

end Papers.arxiv_2602_13734

namespace Complex

/-- The closed circular annulus `{z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}`. -/
def closedAnnulus (r R : ℝ) : Set ℂ := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- Membership characterization for `Complex.closedAnnulus`. -/
theorem mem_closedAnnulus {r R : ℝ} {z : ℂ} :
    z ∈ closedAnnulus r R ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ R := Iff.rfl

/-- `Complex.closedAnnulus r R` is compact. -/
theorem isCompact_closedAnnulus (r R : ℝ) : IsCompact (closedAnnulus r R) := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ (fun z hz ↦ ?_)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · simpa [Metric.mem_closedBall, dist_zero_right] using (mem_closedAnnulus.mp hz).2

end Complex

namespace Papers.arxiv_2602_13734

/-- `Complex.openAnnulus r R` is contained in `Complex.closedAnnulus r R`. -/
theorem openAnnulus_subset_closedAnnulus (r R : ℝ) :
    Complex.openAnnulus r R ⊆ Complex.closedAnnulus r R :=
  fun _ hz ↦ Complex.mem_closedAnnulus.mpr ⟨hz.1.le, hz.2.le⟩

/-- The weighted radial measure $\rho\,d\rho$ on the open interval $(r, R)$. -/
def radialMeasure (r R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo r R)).withDensity ENNReal.ofReal

/-- Unfolding formula for `radialMeasure`. -/
lemma radialMeasure_def (r R : ℝ) :
    radialMeasure r R = (volume.restrict (Ioo r R)).withDensity ENNReal.ofReal := by rfl

/-- The weighted radial Hilbert space $L^2((r, R), \rho\,d\rho)$. -/
abbrev RadialL2 (r R : ℝ) : Type := Lp ℂ 2 (radialMeasure r R)

/-- `radialMeasure r R` is a finite measure for all `r, R : ℝ`. -/
theorem isFiniteMeasure_radialMeasure (r R : ℝ) : IsFiniteMeasure (radialMeasure r R) := by
  constructor
  rw [radialMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ ρ in Ioo r R, ENNReal.ofReal ρ ≤ ∫⁻ _ in Ioo r R, ENNReal.ofReal (max R 0) :=
    setLIntegral_mono' measurableSet_Ioo fun ρ hρ ↦
      ENNReal.ofReal_le_ofReal (hρ.2.le.trans (le_max_left R 0))
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Lebesgue integral against `radialMeasure r R` as a weighted set integral on `Ioo r R`. -/
theorem lintegral_radialMeasure_eq (r R : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ρ, f ρ ∂radialMeasure r R = ∫⁻ ρ in Ioo r R, ENNReal.ofReal ρ * f ρ := by
  rw [radialMeasure_def, lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal hf]
  rfl

/-- Almost everywhere equality for `radialMeasure r R` agrees with `volume.restrict (Ioo r R)`
when `0 ≤ r`. -/
theorem ae_radialMeasure_iff {r R : ℝ} (hr : 0 ≤ r) {P : ℝ → Prop} :
    (∀ᵐ ρ ∂radialMeasure r R, P ρ) ↔ ∀ᵐ ρ ∂volume.restrict (Ioo r R), P ρ := by
  rw [radialMeasure_def, ae_withDensity_iff ENNReal.measurable_ofReal]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with ρ hρ hmem
    exact hρ ((ENNReal.ofReal_pos.2 (hr.trans_lt hmem.1)).ne')
  · intro h
    filter_upwards [h] with ρ hρ _
    exact hρ

/-- Bochner integral against `radialMeasure r R` as a weighted set integral on `Ioo r R` when
`0 ≤ r`. -/
theorem integral_radialMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : 0 ≤ r) (f : ℝ → E) :
    ∫ ρ, f ρ ∂radialMeasure r R = ∫ ρ in Ioo r R, ρ • f ρ := by
  rw [radialMeasure_def, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  rw [ENNReal.toReal_ofReal (hr.trans hρ.1.le)]

/-- Helper expressing `eLpNorm f 2 μ` directly via `lintegral`. -/
private lemma eLpNorm_two_eq_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]

/-- Membership in $L^2((r, R), \rho\,d\rho)$ is equivalent to membership in $L^2((r, R), d\rho)$
when `0 < r`. -/
theorem memLp_two_radialMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {r R : ℝ} (hr : 0 < r) {g : ℝ → E} :
    MemLp g 2 (radialMeasure r R) ↔ MemLp g 2 (volume.restrict (Ioo r R)) := by
  have hae : AEStronglyMeasurable g (radialMeasure r R) ↔
      AEStronglyMeasurable g (volume.restrict (Ioo r R)) := by
    constructor
    · rintro ⟨g', hg', hfg⟩
      exact ⟨g', hg', (ae_radialMeasure_iff hr.le).1 hfg⟩
    · rintro ⟨g', hg', hfg⟩
      exact ⟨g', hg', (ae_radialMeasure_iff hr.le).2 hfg⟩
  constructor
  · intro hg
    have hm := hg.aestronglyMeasurable
    have hlt := hg.eLpNorm_lt_top
    have hm' := hae.1 hm
    rw [memLp_iff, eLpNorm_two_eq_rpow hm', ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
    rw [eLpNorm_two_eq_rpow hm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hlt
    have hle : ENNReal.ofReal r * ∫⁻ ρ in Ioo r R, ‖g ρ‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ ρ, ‖g ρ‖ₑ ^ (2 : ℝ) ∂radialMeasure r R := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radialMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ ENNReal.measurable_ofReal.aemeasurable
          (hm'.eNorm.pow_const _)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ.1.le) _
    have hr_pos : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
    exact (ENNReal.mul_lt_top_iff.1 (hle.trans_lt hlt)).elim (fun h ↦ h.2)
      (fun h ↦ h.elim (fun h0 ↦ (hr_pos h0).elim) (fun h0 ↦ h0 ▸ ENNReal.zero_lt_top))
  · intro hg
    have hm := hg.aestronglyMeasurable
    have hlt := hg.eLpNorm_lt_top
    have hm' := hae.2 hm
    rw [memLp_iff, eLpNorm_two_eq_rpow hm', ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
    rw [eLpNorm_two_eq_rpow hm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hlt
    have hle : ∫⁻ ρ, ‖g ρ‖ₑ ^ (2 : ℝ) ∂radialMeasure r R ≤
        ENNReal.ofReal (max R 0) * ∫⁻ ρ in Ioo r R, ‖g ρ‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radialMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ ENNReal.measurable_ofReal.aemeasurable
          (hm.eNorm.pow_const _)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hρ.2.le.trans (le_max_left R 0))) _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)

/-- Squared norm identity in `RadialL2 r R` for `0 ≤ r`. -/
theorem norm_sq_radialL2_eq {r R : ℝ} (hr : 0 ≤ r) (g : RadialL2 r R) :
    ‖g‖ ^ 2 = ∫ ρ in Ioo r R, ‖g ρ‖ ^ 2 * ρ := by
  have hsq : ‖g‖ ^ 2 = ∫ ρ, ‖g ρ‖ ^ 2 ∂radialMeasure r R := by
    have h := L2.inner_def (𝕜 := ℂ) g g
    rw [inner_self_eq_norm_sq_to_K] at h
    have hre : ‖g‖ ^ 2 = (∫ a, ⟪g a, g a⟫_ℂ ∂radialMeasure r R).re := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re h
    rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (L2.integrable_inner g g)]
    refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
    simp [← Complex.ofReal_pow]
  rw [hsq, integral_radialMeasure_eq hr]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-! ### Bounded Planar Cauchy Transform $C_\Omega : L^2(\Omega) \to L^2(\Omega)$ -/

private lemma lintegral_enorm_cauchyKernel_le (Ω : Set ℂ) (z : ℂ) :
    ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ ≤ ENNReal.ofReal (2 * Real.pi) + volume Ω := by
  have heq : (fun w : ℂ ↦ ‖(z - w)⁻¹‖ₑ) = (fun w : ℂ ↦ ‖(w - z)⁻¹‖ₑ) := by
    ext w
    rw [show z - w = -(w - z) by ring, inv_neg, eNorm_neg]
  rw [heq]
  exact TauCeti.setLIntegral_enorm_sub_inv_le Ω z

private lemma lintegral_cauchy_sq_le {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∫⁻ z in Ω, (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ) ≤
      (ENNReal.ofReal (2 * Real.pi) + volume Ω) ^ (2 : ℝ) *
        ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ) := by
  set M : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) + volume Ω
  have hM_ne : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hΩ.measure_lt_top.ne⟩
  have hcs : ∀ z : ℂ, (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ) ≤
      M * ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) := by
    intro z
    have hK_meas : AEMeasurable (fun w : ℂ ↦ ‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ)) (volume.restrict Ω) :=
      ((measurable_const.sub measurable_id).inv.eNorm.pow_const _).aemeasurable
    have hKf_meas : AEMeasurable (fun w : ℂ ↦ ‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ) * ‖f w‖ₑ)
        (volume.restrict Ω) :=
      hK_meas.mul hf.aestronglyMeasurable.eNorm
    have hsplit : ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ =
        ∫⁻ w in Ω, (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ)) * (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ) * ‖f w‖ₑ) := by
      refine lintegral_congr fun w ↦ ?_
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := ‖(z - w)⁻¹‖ₑ) (y := 1 / 2) (z := 1 / 2)
        (by norm_num) (by norm_num)]
      norm_num
    rw [hsplit]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω)
      Real.HolderConjugate.two_two hK_meas hKf_meas
    have hsq := ENNReal.rpow_le_rpow hhold (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    have h1 : (∫⁻ w in Ω, (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ≤ M := by
      refine (lintegral_congr fun w ↦ ?_).trans_le (lintegral_enorm_cauchyKernel_le Ω z)
      rw [← ENNReal.rpow_mul, h12, ENNReal.rpow_one]
    have h2 : (∫⁻ w in Ω, (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ) * ‖f w‖ₑ) ^ (2 : ℝ)) =
        ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun w ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, h12, ENNReal.rpow_one]
    calc (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ) * (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ) * ‖f w‖ₑ)) ^
            (2 : ℝ)
        ≤ (∫⁻ w in Ω, (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) *
            ∫⁻ w in Ω, (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ) * ‖f w‖ₑ) ^ (2 : ℝ) := hsq
      _ = (∫⁻ w in Ω, (‖(z - w)⁻¹‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) *
            ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) := by rw [h2]
      _ ≤ M * ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) := mul_le_mul_left h1 _
  have hprod_meas : AEMeasurable (fun p : ℂ × ℂ ↦ ‖(p.1 - p.2)⁻¹‖ₑ * ‖f p.2‖ₑ ^ (2 : ℝ))
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    ((measurable_fst.sub measurable_snd).inv.eNorm).aemeasurable.mul
      (hf.aestronglyMeasurable.comp_snd.eNorm.pow_const _)
  have : SigmaFinite (volume.restrict Ω) := inferInstance
  calc ∫⁻ z in Ω, (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ)
      ≤ ∫⁻ z in Ω, M * ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) :=
        lintegral_mono hcs
    _ = M * ∫⁻ z in Ω, ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ hM_ne
    _ = M * ∫⁻ w in Ω, ∫⁻ z in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_lintegral_swap hprod_meas]
    _ = M * ∫⁻ w in Ω, (∫⁻ z in Ω, ‖(z - w)⁻¹‖ₑ) * ‖f w‖ₑ ^ (2 : ℝ) := by
        congr 1; refine lintegral_congr fun w ↦ ?_
        exact lintegral_mul_const _ ((measurable_id.sub measurable_const).inv.eNorm)
    _ ≤ M * ∫⁻ w in Ω, M * ‖f w‖ₑ ^ (2 : ℝ) := by
        gcongr with w
        exact TauCeti.setLIntegral_enorm_sub_inv_le Ω w
    _ = M * (M * ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ hM_ne]
    _ = M ^ (2 : ℝ) * ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ) := by
        rw [← mul_assoc, show M ^ (2 : ℝ) = M * M by norm_cast; rw [sq]]

/-- Pointwise kernel integrability for a.e. `z ∈ Ω` when `f ∈ L²(Ω)` and `Ω` is bounded. -/
theorem ae_integrableOn_cauchyKernel_mul {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∀ᵐ z ∂volume.restrict Ω, IntegrableOn (fun w ↦ (z - w)⁻¹ * f w) Ω := by
  have hfin : ∫⁻ z in Ω, (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ) < ⊤ := by
    refine (lintegral_cauchy_sq_le hΩ hf).trans_lt ?_
    have hM_lt : (ENNReal.ofReal (2 * Real.pi) + volume Ω) ^ (2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hΩ.measure_lt_top.ne⟩)
    have hf_lt : ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := hf.eLpNorm_lt_top
      rw [eLpNorm_two_eq_rpow hf.aestronglyMeasurable,
        ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h
      exact h
    exact ENNReal.mul_lt_top hM_lt hf_lt
  filter_upwards [ae_lt_top' (AEMeasurable.pow_const
    (AEMeasurable.lintegral_prod_right'
      (((measurable_fst.sub measurable_snd).inv.eNorm).aemeasurable.mul
        hf.aestronglyMeasurable.comp_snd.eNorm)) _) hfin.ne] with z hz
  refine ⟨((measurable_const.sub measurable_id).inv.aestronglyMeasurable).mul
    hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : ∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hz
  simpa only [eNorm_mul] using hlt

/-- The planar Cauchy transform `TauCeti.cauchyTransform (Ω.indicator f)` belongs to $L^2(\Omega)$
with the Schur bound `(2π + |Ω|) / π` whenever `Ω` is measurable and bounded. -/
theorem memLp_two_cauchyTransform_indicator {Ω : Set ℂ} (hΩm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z) 2 (volume.restrict Ω) ∧
      eLpNorm (fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal ((2 * Real.pi + (volume Ω).toReal) / Real.pi) *
          eLpNorm f 2 (volume.restrict Ω) := by
  have heq : ∀ z, TauCeti.cauchyTransform (Ω.indicator f) z =
      (Real.pi : ℂ)⁻¹ * ∫ w in Ω, (z - w)⁻¹ * f w := by
    intro z
    rw [TauCeti.cauchyTransform_apply, smul_eq_mul]
    congr 1
    rw [← integral_indicator hΩm]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ Ω <;> simp [hw]
  have hmeas_int : AEStronglyMeasurable (fun z ↦ ∫ w in Ω, (z - w)⁻¹ * f w) (volume.restrict Ω) :=
    AEStronglyMeasurable.integral_prod_right'
      (((measurable_fst.sub measurable_snd).inv.aestronglyMeasurable).mul
        hf.aestronglyMeasurable.comp_snd)
  have hmeas : AEStronglyMeasurable (fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z)
      (volume.restrict Ω) := by
    simp_rw [heq]
    exact aestronglyMeasurable_const.mul hmeas_int
  have hnorm_le : eLpNorm (fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z) 2
      (volume.restrict Ω) ≤
      ENNReal.ofReal ((2 * Real.pi + (volume Ω).toReal) / Real.pi) *
        eLpNorm f 2 (volume.restrict Ω) := by
    rw [eLpNorm_two_eq_rpow hmeas, eLpNorm_two_eq_rpow hf.aestronglyMeasurable]
    simp_rw [heq]
    set M : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) + volume Ω
    have hM_eq : ENNReal.ofReal ((2 * Real.pi + (volume Ω).toReal) / Real.pi) =
        ENNReal.ofReal Real.pi⁻¹ * M := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le),
        ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hΩ.measure_lt_top.ne]
    have hpt : ∀ z : ℂ, ‖(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (z - w)⁻¹ * f w‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal Real.pi⁻¹ ^ (2 : ℝ) * (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ) := by
      intro z
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hpi : ‖(Real.pi : ℂ)⁻¹‖ₑ = ENNReal.ofReal Real.pi⁻¹ := by
        rw [← ofReal_norm, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi]
      gcongr
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      exact lintegral_congr fun w ↦ eNorm_mul _ _
    have hlin : ∫⁻ z in Ω, ‖(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (z - w)⁻¹ * f w‖ₑ ^ (2 : ℝ) ≤
        (ENNReal.ofReal Real.pi⁻¹ * M) ^ (2 : ℝ) * ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ) := by
      calc ∫⁻ z in Ω, ‖(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (z - w)⁻¹ * f w‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ z in Ω, ENNReal.ofReal Real.pi⁻¹ ^ (2 : ℝ) *
              (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ) := lintegral_mono hpt
        _ = ENNReal.ofReal Real.pi⁻¹ ^ (2 : ℝ) *
              ∫⁻ z in Ω, (∫⁻ w in Ω, ‖(z - w)⁻¹‖ₑ * ‖f w‖ₑ) ^ (2 : ℝ) :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
              ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal Real.pi⁻¹ ^ (2 : ℝ) * (M ^ (2 : ℝ) * ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ)) :=
            mul_le_mul_right (lintegral_cauchy_sq_le hΩ hf) _
        _ = (ENNReal.ofReal Real.pi⁻¹ * M) ^ (2 : ℝ) * ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ) := by
            rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    calc (∫⁻ z in Ω, ‖(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (z - w)⁻¹ * f w‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((ENNReal.ofReal Real.pi⁻¹ * M) ^ (2 : ℝ) *
            ∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlin (by norm_num)
      _ = (ENNReal.ofReal Real.pi⁻¹ * M) *
            (∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
      _ = ENNReal.ofReal ((2 * Real.pi + (volume Ω).toReal) / Real.pi) *
            (∫⁻ w in Ω, ‖f w‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [hM_eq]
  have hmem : MemLp (fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z) 2 (volume.restrict Ω) :=
    memLp_iff.2 (hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))
  exact ⟨hmem, hnorm_le⟩

/-- The bounded planar Cauchy transform $C_\Omega : L^2(\Omega) \to L^2(\Omega)$,
$(C_\Omega f)(z) = \frac{1}{\pi}\int_\Omega \frac{f(w)}{z - w}\,dA(w)$, for any bounded measurable
set $\Omega \subset \mathbb{C}$. -/
def cauchyTransformL2 (Ω : Set ℂ) (hΩm : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω) :
    DomainL2 Ω →L[ℂ] DomainL2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_two_cauchyTransform_indicator hΩm hΩ (Lp.memLp f)).1.toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hf := Lp.memLp f
        have hg := Lp.memLp g
        have hfg_mem := (memLp_two_cauchyTransform_indicator hΩm hΩ (Lp.memLp (f + g))).1
        have hf_mem := (memLp_two_cauchyTransform_indicator hΩm hΩ hf).1
        have hg_mem := (memLp_two_cauchyTransform_indicator hΩm hΩ hg).1
        filter_upwards [hfg_mem.coeFn_toLp,
          Lp.coeFn_add (hf_mem.toLp _) (hg_mem.toLp _),
          hf_mem.coeFn_toLp, hg_mem.coeFn_toLp,
          ae_integrableOn_cauchyKernel_mul hΩ hf,
          ae_integrableOn_cauchyKernel_mul hΩ hg] with z hfg hadd hf_to hg_to hint_f hint_g
        rw [hfg, hadd, Pi.add_apply, hf_to, hg_to]
        simp only [TauCeti.cauchyTransform_apply, smul_eq_mul]
        rw [← mul_add]
        congr 1
        have hfg_ae : Ω.indicator (f + g : DomainL2 Ω) =ᵐ[volume]
            fun w ↦ Ω.indicator f w + Ω.indicator g w := by
          have h := (ae_restrict_iff' hΩm).1 (Lp.coeFn_add f g)
          filter_upwards [h] with w hw
          by_cases hwΩ : w ∈ Ω
          · rw [indicator_of_mem hwΩ, indicator_of_mem hwΩ, indicator_of_mem hwΩ, hw hwΩ,
              Pi.add_apply]
          · simp [hwΩ]
        rw [integral_congr_ae (hfg_ae.mono fun w hw ↦ by rw [hw, mul_add])]
        have hint_f' : Integrable (fun w ↦ (z - w)⁻¹ * Ω.indicator f w) := by
          have heq : (fun w ↦ (z - w)⁻¹ * Ω.indicator f w) =
              Ω.indicator (fun w ↦ (z - w)⁻¹ * f w) := by
            ext w; by_cases hw : w ∈ Ω <;> simp [hw]
          rw [heq]
          exact (integrable_indicator_iff hΩm).2 hint_f
        have hint_g' : Integrable (fun w ↦ (z - w)⁻¹ * Ω.indicator g w) := by
          have heq : (fun w ↦ (z - w)⁻¹ * Ω.indicator g w) =
              Ω.indicator (fun w ↦ (z - w)⁻¹ * g w) := by
            ext w; by_cases hw : w ∈ Ω <;> simp [hw]
          rw [heq]
          exact (integrable_indicator_iff hΩm).2 hint_g
        exact integral_add hint_f' hint_g'
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hf := Lp.memLp f
        have hcf_mem := (memLp_two_cauchyTransform_indicator hΩm hΩ (Lp.memLp (c • f))).1
        have hf_mem := (memLp_two_cauchyTransform_indicator hΩm hΩ hf).1
        filter_upwards [hcf_mem.coeFn_toLp,
          Lp.coeFn_smul c (hf_mem.toLp _),
          hf_mem.coeFn_toLp] with z hcf hsmul hf_to
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf_to]
        have hcf_ae : Ω.indicator (c • f : DomainL2 Ω) =ᵐ[volume] c • Ω.indicator f := by
          have h := (ae_restrict_iff' hΩm).1 (Lp.coeFn_smul c f)
          filter_upwards [h] with w hw
          by_cases hwΩ : w ∈ Ω
          · rw [indicator_of_mem hwΩ, Pi.smul_apply, indicator_of_mem hwΩ, hw hwΩ, Pi.smul_apply]
          · simp [hwΩ]
        rw [TauCeti.cauchyTransform_congr_ae hcf_ae, TauCeti.cauchyTransform_smul]
        rfl }
    ((2 * Real.pi + (volume Ω).toReal) / Real.pi)
    (fun f ↦ by
      change ‖(memLp_two_cauchyTransform_indicator hΩm hΩ (Lp.memLp f)).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := (memLp_two_cauchyTransform_indicator hΩm hΩ (Lp.memLp f)).2
      calc (eLpNorm (fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z) 2
              (volume.restrict Ω)).toReal
          ≤ (ENNReal.ofReal ((2 * Real.pi + (volume Ω).toReal) / Real.pi) *
              eLpNorm f 2 (volume.restrict Ω)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) hle
        _ = (2 * Real.pi + (volume Ω).toReal) / Real.pi *
              (eLpNorm f 2 (volume.restrict Ω)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

/-- Almost everywhere evaluation formula for `cauchyTransformL2`. -/
theorem cauchyTransformL2_apply_ae {Ω : Set ℂ} (hΩm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) (f : DomainL2 Ω) :
    (cauchyTransformL2 Ω hΩm hΩ f : ℂ → ℂ) =ᵐ[volume.restrict Ω]
      fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z :=
  (memLp_two_cauchyTransform_indicator hΩm hΩ (Lp.memLp f)).1.coeFn_toLp

/-- Almost everywhere evaluation of `cauchyTransformL2` applied to `MemLp.toLp`. -/
theorem cauchyTransformL2_toLp_apply_ae {Ω : Set ℂ} (hΩm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    (cauchyTransformL2 Ω hΩm hΩ (hf.toLp f) : ℂ → ℂ) =ᵐ[volume.restrict Ω]
      fun z ↦ TauCeti.cauchyTransform (Ω.indicator f) z := by
  filter_upwards [cauchyTransformL2_apply_ae hΩm hΩ (hf.toLp f)] with z hz
  rw [hz]
  refine congrFun (TauCeti.cauchyTransform_congr_ae (F := ℂ) ?_) z
  have h := (ae_restrict_iff' hΩm).1 hf.coeFn_toLp
  filter_upwards [h] with w hw
  by_cases hwΩ : w ∈ Ω
  · rw [indicator_of_mem hwΩ, indicator_of_mem hwΩ, hw hwΩ]
  · simp [hwΩ]

/-- The bounded planar Cauchy transform $C_{A(r, R)} : L^2(A(r, R)) \to L^2(A(r, R))$ on the open
circular annulus `Complex.openAnnulus r R`. -/
def annulusCauchyOp (r R : ℝ) : AnnulusL2 r R →L[ℂ] AnnulusL2 r R :=
  cauchyTransformL2 (Complex.openAnnulus r R) (Complex.isOpen_openAnnulus r R).measurableSet
    (Complex.isBounded_openAnnulus r R)

/-- Unfolding formula for `annulusCauchyOp`. -/
lemma annulusCauchyOp_def (r R : ℝ) :
    annulusCauchyOp r R =
      cauchyTransformL2 (Complex.openAnnulus r R) (Complex.isOpen_openAnnulus r R).measurableSet
        (Complex.isBounded_openAnnulus r R) := by rfl

/-- Almost everywhere evaluation of `annulusCauchyOp`. -/
theorem annulusCauchyOp_apply_ae (r R : ℝ) (f : AnnulusL2 r R) :
    (annulusCauchyOp r R f : ℂ → ℂ) =ᵐ[volume.restrict (Complex.openAnnulus r R)]
      fun z ↦ TauCeti.cauchyTransform ((Complex.openAnnulus r R).indicator f) z :=
  cauchyTransformL2_apply_ae _ _ f

/-! ### Sturm–Liouville Eigenvalue Problem (`eq:SL-m`) -/

/-- Classical eigenfunction predicate for the Sturm–Liouville problem
$-(\rho^{2m-1} F'(\rho))' = \mu \rho^{2m-1} F(\rho)$ on $(r, R)$ with $F'(r) = 0$ and
$F(R) = 0$. -/
def IsSLEigenfunction (r R : ℝ) (m : ℕ) (μ : ℝ) (F : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 F (Icc r R) ∧
    (∃ ρ ∈ Ioo r R, F ρ ≠ 0) ∧
    HasDerivWithinAt F 0 (Icc r R) r ∧
    F R = 0 ∧
    ∀ ρ ∈ Ioo r R, -deriv (fun t ↦ t ^ (2 * m - 1) * deriv F t) ρ = μ * ρ ^ (2 * m - 1) * F ρ

/-- Unfolding formula for `IsSLEigenfunction`. -/
lemma isSLEigenfunction_def (r R : ℝ) (m : ℕ) (μ : ℝ) (F : ℝ → ℝ) :
    IsSLEigenfunction r R m μ F =
      (ContDiffOn ℝ 2 F (Icc r R) ∧
        (∃ ρ ∈ Ioo r R, F ρ ≠ 0) ∧
        HasDerivWithinAt F 0 (Icc r R) r ∧
        F R = 0 ∧
        ∀ ρ ∈ Ioo r R,
          -deriv (fun t ↦ t ^ (2 * m - 1) * deriv F t) ρ = μ * ρ ^ (2 * m - 1) * F ρ) := by rfl

/-- Characterization of `IsSLEigenfunction`. -/
@[simp]
theorem isSLEigenfunction_iff {r R : ℝ} {m : ℕ} {μ : ℝ} {F : ℝ → ℝ} :
    IsSLEigenfunction r R m μ F ↔
      ContDiffOn ℝ 2 F (Icc r R) ∧
        (∃ ρ ∈ Ioo r R, F ρ ≠ 0) ∧
        HasDerivWithinAt F 0 (Icc r R) r ∧
        F R = 0 ∧
        ∀ ρ ∈ Ioo r R,
          -deriv (fun t ↦ t ^ (2 * m - 1) * deriv F t) ρ =
            μ * ρ ^ (2 * m - 1) * F ρ := by exact Iff.rfl

/-- `μ` is an eigenvalue of the Sturm–Liouville problem (`eq:SL-m`) on `(r, R)` for mode `m`. -/
def IsSLEigenvalue (r R : ℝ) (m : ℕ) (μ : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, IsSLEigenfunction r R m μ F

/-- Characterization of `IsSLEigenvalue`. -/
@[simp]
theorem isSLEigenvalue_iff {r R : ℝ} {m : ℕ} {μ : ℝ} :
    IsSLEigenvalue r R m μ ↔ ∃ F : ℝ → ℝ, IsSLEigenfunction r R m μ F := by exact Iff.rfl

/-- The first eigenvalue $\mu_m$ of the Sturm–Liouville problem (`eq:SL-m`). -/
def firstSLEigenvalue (r R : ℝ) (m : ℕ) : ℝ :=
  sInf {μ : ℝ | IsSLEigenvalue r R m μ}

/-- Unfolding formula for `firstSLEigenvalue`. -/
lemma firstSLEigenvalue_def (r R : ℝ) (m : ℕ) :
    firstSLEigenvalue r R m = sInf {μ : ℝ | IsSLEigenvalue r R m μ} := by rfl

/-! ### Bessel Cross-Product Determinants and Smallest Positive Roots -/

/-- Mixed Bessel cross-product determinant
$D_m(\kappa; r, R) = J_m(\kappa r) Y_{m-1}(\kappa R) - Y_m(\kappa r) J_{m-1}(\kappa R)$. -/
def besselMixedDet (m : ℕ) (r R κ : ℝ) : ℝ :=
  Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt ((m : ℤ) - 1) (κ * R) -
    Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * R)

/-- Unfolding formula for `besselMixedDet`. -/
lemma besselMixedDet_def (m : ℕ) (r R κ : ℝ) :
    besselMixedDet m r R κ =
      Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt ((m : ℤ) - 1) (κ * R) -
        Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * R) := by rfl

/-- Specialization of `besselMixedDet` at $m = 1$:
$J_1(\kappa r) Y_0(\kappa R) - Y_1(\kappa r) J_0(\kappa R)$. -/
@[simp]
theorem besselMixedDet_one (r R κ : ℝ) :
    besselMixedDet 1 r R κ =
      Real.besselJ 1 (κ * r) * Real.besselYInt 0 (κ * R) -
        Real.besselYInt 1 (κ * r) * Real.besselJ 0 (κ * R) := by
  simp [besselMixedDet_def]

/-- Scaling invariance of `besselMixedDet`: $D_m(\kappa; r, R) = D_m(\kappa R; r/R, 1)$
for $R \ne 0$. -/
theorem besselMixedDet_scale (m : ℕ) (r : ℝ) {R : ℝ} (hR : R ≠ 0) (κ : ℝ) :
    besselMixedDet m r R κ = besselMixedDet m (r / R) 1 (κ * R) := by
  simp only [besselMixedDet_def, mul_one]
  rw [mul_assoc, mul_div_cancel₀ _ hR]

/-- Smallest positive root $\kappa_{m,1}(r, R)$ of the mixed Bessel determinant equation
`besselMixedDet m r R κ = 0`. -/
def kappaFirst (m : ℕ) (r R : ℝ) : ℝ :=
  sInf {κ : ℝ | 0 < κ ∧ besselMixedDet m r R κ = 0}

/-- Unfolding formula for `kappaFirst`. -/
lemma kappaFirst_def (m : ℕ) (r R : ℝ) :
    kappaFirst m r R = sInf {κ : ℝ | 0 < κ ∧ besselMixedDet m r R κ = 0} := by rfl

/-- Dirichlet Bessel cross-product determinant
$J_0(k r) Y_0(k R) - J_0(k R) Y_0(k r)$. -/
def besselDirichletDet (r R k : ℝ) : ℝ :=
  Real.besselJ 0 (k * r) * Real.besselYInt 0 (k * R) -
    Real.besselJ 0 (k * R) * Real.besselYInt 0 (k * r)

/-- Unfolding formula for `besselDirichletDet`. -/
lemma besselDirichletDet_def (r R k : ℝ) :
    besselDirichletDet r R k =
      Real.besselJ 0 (k * r) * Real.besselYInt 0 (k * R) -
        Real.besselJ 0 (k * R) * Real.besselYInt 0 (k * r) := by rfl

/-- Scaling invariance of `besselDirichletDet`. -/
theorem besselDirichletDet_scale (r : ℝ) {R : ℝ} (hR : R ≠ 0) (k : ℝ) :
    besselDirichletDet r R k = besselDirichletDet (r / R) 1 (k * R) := by
  simp only [besselDirichletDet_def, mul_one]
  rw [mul_assoc, mul_div_cancel₀ _ hR]

/-- Smallest positive root $k_1(r, R)$ of the Dirichlet Bessel determinant equation
`besselDirichletDet r R k = 0`. -/
def dirichletBesselRoot (r R : ℝ) : ℝ :=
  sInf {k : ℝ | 0 < k ∧ besselDirichletDet r R k = 0}

/-- Unfolding formula for `dirichletBesselRoot`. -/
lemma dirichletBesselRoot_def (r R : ℝ) :
    dirichletBesselRoot r R = sInf {k : ℝ | 0 < k ∧ besselDirichletDet r R k = 0} := by rfl

/-! ### Mixed Neumann–Dirichlet and Dirichlet Laplacian Eigenvalues on Planar Domains -/

/-- Canonical $\mathbb{R}$-linear isometry identifying $\mathbb{C}$ with
`EuclideanSpace ℝ (Fin 2)` via the orthonormal basis $\{1, i\}$. -/
def complexToEuclidean : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Unfolding formula for `complexToEuclidean`. -/
lemma complexToEuclidean_def : complexToEuclidean = Complex.orthonormalBasisOneI.repr := by rfl

/-- Coordinate evaluation of `complexToEuclidean`. -/
@[simp]
theorem complexToEuclidean_apply (z : ℂ) :
    complexToEuclidean z = WithLp.toLp 2 ![z.re, z.im] := by
  rw [complexToEuclidean_def]
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

/-- Inverse evaluation of `complexToEuclidean`. -/
@[simp]
theorem complexToEuclidean_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclidean.symm p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
  rw [complexToEuclidean_def, Complex.orthonormalBasisOneI_repr_symm_apply]

/-- Transport of an open set `Ω : Opens ℂ` to `Opens (EuclideanSpace ℝ (Fin 2))`. -/
def opensToEuclidean (Ω : Opens ℂ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  Ω.comap ⟨complexToEuclidean.symm, complexToEuclidean.symm.continuous⟩

/-- Membership characterization for `opensToEuclidean`. -/
@[simp, grind =]
theorem mem_opensToEuclidean {Ω : Opens ℂ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ opensToEuclidean Ω ↔ complexToEuclidean.symm p ∈ Ω := by exact Iff.rfl

/-- `opensToEuclidean` preserves boundedness. -/
theorem isBounded_opensToEuclidean {Ω : Opens ℂ} (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    Bornology.IsBounded (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hEq : (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      complexToEuclidean '' (Ω : Set ℂ) := by
    ext p
    simp only [SetLike.mem_coe, mem_opensToEuclidean, Set.mem_image]
    exact ⟨fun hp ↦ ⟨complexToEuclidean.symm p, hp, complexToEuclidean.apply_symm_apply p⟩,
      fun ⟨z, hz, hzp⟩ ↦ by simpa [← hzp] using hz⟩
  rw [hEq]
  exact complexToEuclidean.isometry.lipschitzWith.isBounded_image hΩ

/-- `opensToEuclidean` preserves nonemptiness. -/
theorem nonempty_opensToEuclidean {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ).Nonempty) :
    (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  obtain ⟨z, hz⟩ := hΩ
  exact ⟨complexToEuclidean z, by simpa using hz⟩

/-- `opensToEuclidean` of `Complex.openAnnulus r R` equals `TauCeti.openAnnulus r R`. -/
theorem opensToEuclidean_openAnnulus (r R : ℝ) :
    opensToEuclidean ⟨Complex.openAnnulus r R, Complex.isOpen_openAnnulus r R⟩ =
      TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R := by
  ext p
  change complexToEuclidean.symm p ∈ Complex.openAnnulus r R ↔
    p ∈ TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R
  rw [Complex.mem_openAnnulus, TauCeti.mem_openAnnulus, complexToEuclidean.symm.norm_map]

/-- The first Dirichlet eigenvalue $\lambda_1(\Omega)$ of $-\Delta$ on a bounded open set
$\Omega \subset \mathbb{C}$, defined directly via `TauCeti.PDE.firstDirichletEigenvalue`. -/
def domainFirstDirichletEigenvalue (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) : ℝ :=
  let h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded
    (Omega := opensToEuclidean Ω) (isBounded_opensToEuclidean hΩ)
  TauCeti.PDE.firstDirichletEigenvalue h.choose h.choose_spec

/-- `domainFirstDirichletEigenvalue` agrees with `TauCeti.PDE.firstDirichletEigenvalue` for any
coefficient-regularity and coercivity witnesses on `opensToEuclidean Ω`. -/
theorem domainFirstDirichletEigenvalue_eq (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : EuclideanSpace ℝ (Fin 2)) 0) ⊤
      (volume.restrict (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    domainFirstDirichletEigenvalue Ω hΩ =
      TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive := by
  unfold domainFirstDirichletEigenvalue
  simp only [TauCeti.PDE.firstDirichletEigenvalue_def]

/-- Classical eigenfunction predicate for the mixed Neumann–Dirichlet Laplacian problem
$-\Delta U = \mu U$ in $A(r, R)$, $\partial_\nu U = 0$ on $|z| = r$, $U = 0$ on $|z| = R$. -/
def IsMixedNDEigenfunction (r R μ : ℝ) (U : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 2 U (Complex.openAnnulus r R) ∧
    ContDiffOn ℝ 1 U (Complex.closedAnnulus r R) ∧
    (∃ z ∈ Complex.openAnnulus r R, U z ≠ 0) ∧
    (∀ z ∈ Complex.openAnnulus r R, -(Δ U z) = μ * U z) ∧
    (∀ z : ℂ, ‖z‖ = r →
      HasDerivWithinAt (fun t : ℝ ↦ U ((t : ℂ) * (z / (‖z‖ : ℂ)))) 0 (Icc r R) r) ∧
    (∀ z : ℂ, ‖z‖ = R → U z = 0)

/-- Characterization of `IsMixedNDEigenfunction`. -/
@[simp]
theorem isMixedNDEigenfunction_iff {r R μ : ℝ} {U : ℂ → ℝ} :
    IsMixedNDEigenfunction r R μ U ↔
      ContDiffOn ℝ 2 U (Complex.openAnnulus r R) ∧
        ContDiffOn ℝ 1 U (Complex.closedAnnulus r R) ∧
        (∃ z ∈ Complex.openAnnulus r R, U z ≠ 0) ∧
        (∀ z ∈ Complex.openAnnulus r R, -(Δ U z) = μ * U z) ∧
        (∀ z : ℂ, ‖z‖ = r →
          HasDerivWithinAt (fun t : ℝ ↦ U ((t : ℂ) * (z / (‖z‖ : ℂ)))) 0 (Icc r R) r) ∧
        (∀ z : ℂ, ‖z‖ = R → U z = 0) := by exact Iff.rfl

/-- `μ` is a classical mixed Neumann–Dirichlet eigenvalue of $-\Delta$ on $A(r, R)$. -/
def IsMixedNDEigenvalue (r R μ : ℝ) : Prop :=
  ∃ U : ℂ → ℝ, IsMixedNDEigenfunction r R μ U

/-- Characterization of `IsMixedNDEigenvalue`. -/
@[simp]
theorem isMixedNDEigenvalue_iff {r R μ : ℝ} :
    IsMixedNDEigenvalue r R μ ↔ ∃ U : ℂ → ℝ, IsMixedNDEigenfunction r R μ U := by exact Iff.rfl

/-- The first mixed Neumann–Dirichlet eigenvalue $\mu_1^{ND}(r, R)$ of $-\Delta$ on $A(r, R)$. -/
def firstMixedNDEigenvalue (r R : ℝ) : ℝ :=
  sInf {μ : ℝ | IsMixedNDEigenvalue r R μ}

/-- Unfolding formula for `firstMixedNDEigenvalue`. -/
lemma firstMixedNDEigenvalue_def (r R : ℝ) :
    firstMixedNDEigenvalue r R = sInf {μ : ℝ | IsMixedNDEigenvalue r R μ} := by rfl

/-- Weak Sobolev mixed Neumann–Dirichlet eigenvalue predicate on
`TauCeti.mixedSubmodule volume (TauCeti.openAnnulus r R) (Metric.sphere 0 R)`. -/
def IsWeakMixedNDEigenvalue (r R μ : ℝ) : Prop :=
  let Ω := TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R
  let Γ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R
  ∃ u : TauCeti.W12Complex volume Ω,
    u ∈ TauCeti.mixedSubmodule volume Ω Γ ∧ u ≠ 0 ∧
      ∀ v : TauCeti.W12Complex volume Ω, v ∈ TauCeti.mixedSubmodule volume Ω Γ →
        ⟪u.gradRe, v.gradRe⟫_ℝ + ⟪u.gradIm, v.gradIm⟫_ℝ =
          μ * (⟪TauCeti.W1p.value u.re, TauCeti.W1p.value v.re⟫_ℝ +
            ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value v.im⟫_ℝ)

/-- Unfolding formula for `IsWeakMixedNDEigenvalue`. -/
lemma isWeakMixedNDEigenvalue_def (r R μ : ℝ) :
    IsWeakMixedNDEigenvalue r R μ =
      (∃ u : TauCeti.W12Complex volume (TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R),
        u ∈ TauCeti.mixedSubmodule volume
            (TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
          u ≠ 0 ∧
          ∀ v : TauCeti.W12Complex volume
              (TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R),
            v ∈ TauCeti.mixedSubmodule volume
                (TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R)
                (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) →
              ⟪u.gradRe, v.gradRe⟫_ℝ + ⟪u.gradIm, v.gradIm⟫_ℝ =
                μ * (⟪TauCeti.W1p.value u.re, TauCeti.W1p.value v.re⟫_ℝ +
                  ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value v.im⟫_ℝ)) := by rfl

end Papers.arxiv_2602_13734
