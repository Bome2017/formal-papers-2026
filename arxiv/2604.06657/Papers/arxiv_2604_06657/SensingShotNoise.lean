module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06657.SensingModel
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Angular-Sector Polar Integration and Poisson Shot-Noise Laplace Transform

This module formalizes angular-sector polar Lebesgue integration, the Rayleigh-faded planar
Poisson shot-noise aggregate interference `I(ω)` over the main-lobe sector, its extended
nonnegative and Bochner Laplace transforms, and its almost-sure finiteness (Section IV-A and
Appendix B) for `arXiv:2604.06657v1`, under standard Lean axioms.

## Main declarations

- `lintegral_sensingSector_comp_norm`: polar-coordinate `lintegral` of a radial measurable
  function over `sensingSector Θ` for `Θ ≤ π`.
- `sectorInterferenceENNReal`, `sectorInterferenceENNReal_def`,
  `sectorInterferenceENNReal_apply`, `measurable_sectorInterferenceENNReal`: extended nonnegative
  aggregate sector interference `I(ω)` and its measurability.
- `sectorInterference`, `sectorInterference_def`, `sectorInterference_apply`,
  `measurable_sectorInterference`: real-valued aggregate sector interference `(I(ω)).toReal`.
- `sectorInterferenceENNReal_laplace`, `ae_sectorInterferenceENNReal_lt_top`,
  `integral_exp_neg_sectorInterference`: exact Laplace transforms and almost-sure finiteness of
  the sector Poisson shot-noise interference under explicit scalar system parameters.

## Source correspondence

- Aggregate sector interference `I` (`bare_jrnl.tex:861`): `sectorInterferenceENNReal`,
  `sectorInterference`.
- Sector shot-noise Laplace transform `ℒ_I(s)` and polar integration (`bare_jrnl.tex:1485–1509`):
  `lintegral_sensingSector_comp_norm`, `sectorInterferenceENNReal_laplace`,
  `ae_sectorInterferenceENNReal_lt_top`, `integral_exp_neg_sectorInterference`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_06657

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability PaperLib
open scoped ENNReal NNReal Topology

/-! ### Angular-sector polar integration -/

private def toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

private lemma norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = ‖x‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq]
  simp only [toComplex, Complex.normSq_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, ← sq]

/-- Polar-coordinate `lintegral` of a radial measurable function over `sensingSector Θ` for
`Θ ≤ π`. -/
theorem lintegral_sensingSector_comp_norm {Θ : ℝ} (hΘpi : Θ ≤ Real.pi)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in sensingSector Θ, g ‖x‖ =
      ENNReal.ofReal (2 * Θ) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    Complex.measurableEquivPi.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp Complex.volume_preserving_equiv_pi
  have he_apply (z : ℂ) : toComplex (e z) = z := by apply Complex.ext <;> simp [e, toComplex]
  have he_norm (z : ℂ) : ‖e z‖ = ‖z‖ := by rw [← norm_toComplex, he_apply]
  have he_ne (z : ℂ) : e z ≠ 0 ↔ z ≠ 0 :=
    ⟨fun h hz ↦ h (by rw [hz]; ext i; fin_cases i <;> simp [e]),
      fun h hz ↦ h (by rw [← he_apply z, hz]; apply Complex.ext <;> simp [toComplex])⟩
  have he_arg (z : ℂ) : Complex.arg ⟨(e z) 0, (e z) 1⟩ = Complex.arg z :=
    congrArg Complex.arg (he_apply z)
  rw [← lintegral_indicator (measurableSet_sensingSector Θ),
    ← he_mp.lintegral_comp_emb e.measurableEmbedding]
  have hind_eq : (fun z : ℂ ↦ (sensingSector Θ).indicator (fun x ↦ g ‖x‖) (e z)) =
      fun z : ℂ ↦ {z : ℂ | z ≠ 0 ∧ |Complex.arg z| ≤ Θ}.indicator (fun z ↦ g ‖z‖) z := by
    ext z
    by_cases hz : z ≠ 0 ∧ |Complex.arg z| ≤ Θ
    · have hmem : e z ∈ sensingSector Θ :=
        (mem_sensingSector_iff Θ (e z)).mpr ⟨(he_ne z).mpr hz.1, by rw [he_arg]; exact hz.2⟩
      simp [hz, hmem, he_norm]
    · have hnot : e z ∉ sensingSector Θ := by
        rw [mem_sensingSector_iff]
        intro hmem
        exact hz ⟨(he_ne z).mp hmem.1, by rw [← he_arg]; exact hmem.2⟩
      simp [hz, hnot]
  rw [hind_eq, ← Complex.lintegral_comp_polarCoord_symm]
  have hpol_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        {z : ℂ | z ≠ 0 ∧ |Complex.arg z| ≤ Θ}.indicator (fun z ↦ g ‖z‖)
          (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (Set.Icc (-Θ) Θ).indicator (fun _ ↦ ENNReal.ofReal p.1 * g p.1) p.2)
      polarCoord.target := by
    intro p hp
    have hp_inv := Complex.polarCoord.right_inv hp
    rw [Complex.polarCoord_apply] at hp_inv
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := congrArg Prod.fst hp_inv
    have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := congrArg Prod.snd hp_inv
    have hne : Complex.polarCoord.symm p ≠ 0 := fun h0 ↦
      hp.1.ne' (by rw [h0, norm_zero] at hnorm; exact hnorm.symm)
    dsimp only
    by_cases hθ : |p.2| ≤ Θ
    · rw [Set.indicator_of_mem
          (show Complex.polarCoord.symm p ∈ {z : ℂ | z ≠ 0 ∧ |Complex.arg z| ≤ Θ} from
            ⟨hne, by rw [harg]; exact hθ⟩),
        Set.indicator_of_mem (show p.2 ∈ Set.Icc (-Θ) Θ from abs_le.mp hθ),
        smul_eq_mul, hnorm]
    · rw [Set.indicator_of_notMem (fun h ↦ hθ (by rw [← harg]; exact h.2)),
        Set.indicator_of_notMem (fun h ↦ hθ (abs_le.mpr h)), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpol_eq,
    polarCoord_target, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      (Set.Icc (-Θ) Θ).indicator (fun _ ↦ ENNReal.ofReal p.1 * g p.1) p.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).indicator
      ((measurableSet_Icc : MeasurableSet (Set.Icc (-Θ) Θ)).preimage measurable_snd)
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hslice (r : ℝ) : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      (Set.Icc (-Θ) Θ).indicator (fun _ ↦ ENNReal.ofReal r * g r) θ) =
      ENNReal.ofReal (2 * Θ) * (ENNReal.ofReal r * g r) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Measure.restrict_apply measurableSet_Icc, Set.inter_comm]
    have hvol : volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-Θ) Θ) =
        ENNReal.ofReal (2 * Θ) := by
      refine le_antisymm ?_ ?_
      · calc volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-Θ) Θ)
            ≤ volume (Set.Icc (-Θ) Θ) := measure_mono Set.inter_subset_right
          _ = ENNReal.ofReal (Θ - -Θ) := Real.volume_Icc
          _ = ENNReal.ofReal (2 * Θ) := by ring_nf
      · have hsub : Set.Ioo (-Θ) Θ ⊆ Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-Θ) Θ :=
          fun θ hθ ↦ ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hθ.1.le, hθ.2.le⟩
        calc ENNReal.ofReal (2 * Θ) = ENNReal.ofReal (Θ - -Θ) := by ring_nf
          _ = volume (Set.Ioo (-Θ) Θ) := Real.volume_Ioo.symm
          _ ≤ volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-Θ) Θ) := measure_mono hsub
    rw [hvol, mul_comm]
  simp_rw [hslice]
  exact lintegral_const_mul (ENNReal.ofReal (2 * Θ))
    (f := fun r : ℝ ↦ ENNReal.ofReal r * g r) (ENNReal.measurable_ofReal.mul hg)

/-! ### Sector Poisson shot-noise interference and Laplace transform -/

/-- Extended nonnegative aggregate interference from sensing APs in the main-lobe sector. -/
def sectorInterferenceENNReal {Ω : Type*} (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    (P α : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal P *
    ennrealShotNoise M (fun p (_ : Unit) ↦ ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖))
      ω ()

/-- Definitional equation for `sectorInterferenceENNReal`. -/
theorem sectorInterferenceENNReal_def {Ω : Type*} :
    @sectorInterferenceENNReal Ω = fun M P α ω ↦
      ENNReal.ofReal P *
        ennrealShotNoise M
          (fun p (_ : Unit) ↦ ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖))
          ω () := by rfl

/-- Pointwise evaluation of `sectorInterferenceENNReal`. -/
@[simp]
theorem sectorInterferenceENNReal_apply {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (P α : ℝ) (ω : Ω) :
    sectorInterferenceENNReal M P α ω =
      ENNReal.ofReal P *
        ennrealShotNoise M
          (fun p (_ : Unit) ↦ ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖))
          ω () := by rfl

/-- Measurability of `sectorInterferenceENNReal`. -/
theorem measurable_sectorInterferenceENNReal {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hM : Measurable M) (P α : ℝ) :
    Measurable (sectorInterferenceENNReal M P α) := by
  have hk : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖)) :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.max measurable_const).mul
      ((measurable_boundedPathLoss α).comp (continuous_norm.comp continuous_fst).measurable))
  exact measurable_const.mul (measurable_ennrealShotNoise hM hk)

/-- Real-valued aggregate interference from sensing APs in the main-lobe sector. -/
def sectorInterference {Ω : Type*} (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    (P α : ℝ) (ω : Ω) : ℝ :=
  (sectorInterferenceENNReal M P α ω).toReal

/-- Definitional equation for `sectorInterference`. -/
theorem sectorInterference_def {Ω : Type*} :
    @sectorInterference Ω = fun M P α ω ↦
      (sectorInterferenceENNReal M P α ω).toReal := by rfl

/-- Pointwise evaluation of `sectorInterference`. -/
@[simp]
theorem sectorInterference_apply {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (P α : ℝ) (ω : Ω) :
    sectorInterference M P α ω = (sectorInterferenceENNReal M P α ω).toReal := by rfl

/-- Measurability of `sectorInterference`. -/
theorem measurable_sectorInterference {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hM : Measurable M) (P α : ℝ) :
    Measurable (sectorInterference M P α) :=
  (measurable_sectorInterferenceENNReal hM P α).ennreal_toReal

private lemma expMeasure_one_sub_exp_neg {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ h : ℝ, 1 - (ENNReal.expNeg (ENNReal.ofReal (c * max h 0)) : ℝ≥0∞) ∂expMeasure 1 =
      ENNReal.ofReal (c / (1 + c)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hae : (fun h : ℝ ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (c * max h 0)) : ℝ≥0∞))
      =ᵐ[expMeasure 1] fun h : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(c * h))) := by
    filter_upwards [ae_pos_expMeasure 1] with h hh
    rw [max_eq_left hh.le, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hc hh.le), ENNReal.expNeg_coe]
    change 1 - ENNReal.ofReal (Real.exp (-(c * h))) = ENNReal.ofReal (1 - Real.exp (-(c * h)))
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  rw [lintegral_congr_ae hae]
  have hint_exp : Integrable (fun h : ℝ ↦ Real.exp (-c * h)) (expMeasure 1) :=
    (integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
  have heq_f : (fun h : ℝ ↦ 1 - Real.exp (-(c * h))) = fun h ↦ 1 - Real.exp (-c * h) := by
    ext h; ring_nf
  have hint : Integrable (fun h : ℝ ↦ 1 - Real.exp (-(c * h))) (expMeasure 1) := by
    rw [heq_f]
    exact (integrable_const (1 : ℝ)).sub hint_exp
  have hval : ∫ h : ℝ, 1 - Real.exp (-(c * h)) ∂expMeasure 1 = c / (1 + c) := by
    rw [heq_f, integral_sub (integrable_const 1) hint_exp, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hmgf : ∫ h : ℝ, Real.exp (-c * h) ∂expMeasure 1 = 1 / (1 + c) := by
      simpa [mgf, sub_neg_eq_add] using mgf_id_expMeasure one_pos (by linarith : -c < 1)
    rw [hmgf]
    field_simp [(by linarith : 1 + c ≠ 0)]
    ring
  have hnn : 0 ≤ᵐ[expMeasure 1] fun h : ℝ ↦ 1 - Real.exp (-(c * h)) := by
    filter_upwards [ae_pos_expMeasure 1] with h hh
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hh.le)))
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- Exact extended nonnegative Laplace transform of the angular-sector PPP interference under
explicit transmit power `P`, sector half-beamwidth `Θ`, AP intensity `lamS`, and path-loss
exponent `α`. -/
theorem sectorInterferenceENNReal_laplace
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {P Θ lamS α : ℝ}
    (hP : 0 < P) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) (hlamS : 0 ≤ lamS) (hα : 2 < α)
    (hM : IsPoissonRandomMeasure μ M
      ((ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ))).prod (expMeasure 1)))
    {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal s *
        sectorInterferenceENNReal M P α ω) : ℝ≥0∞) ∂μ =
      (ENNReal.expNeg (ENNReal.ofReal (2 * Θ * lamS *
        (let c := s * P
         c / (2 * (1 + c)) + (c / (α - 2)) *
           (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
             (2 - 2 / (α : ℂ)) (-(c : ℂ))).re))) : ℝ≥0∞) := by
  let kernel : EuclideanSpace ℝ (Fin 2) × ℝ → Unit → ℝ≥0∞ :=
    fun p _ ↦ ENNReal.ofReal (max p.2 0 * boundedPathLoss α ‖p.1‖)
  have hh : Measurable fun p ↦ kernel p () := ENNReal.measurable_ofReal.comp
    ((measurable_snd.max measurable_const).mul
      ((measurable_boundedPathLoss α).comp (continuous_norm.comp continuous_fst).measurable))
  have hmul (ω : Ω) : ENNReal.ofReal s * sectorInterferenceENNReal M P α ω =
      ENNReal.ofReal (s * P) * ennrealShotNoise M kernel ω () := by
    rw [sectorInterferenceENNReal_apply, ← mul_assoc, ← ENNReal.ofReal_mul hs]
  simp_rw [hmul]
  rw [hM.lintegral_expNeg_ennrealShotNoise hh (ENNReal.ofReal (s * P))]
  congr 2
  let c : ℝ := s * P
  have hc : 0 ≤ c := mul_nonneg hs hP.le
  let rlam : ℝ≥0 := ⟨lamS, hlamS⟩
  let Λ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := rlam • (volume.restrict (sensingSector Θ))
  have hΛ₁ : ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ)) = Λ₁ := by
    dsimp only [Λ₁, rlam]
    rw [ENNReal.ofReal_eq_coe_nnreal hlamS, Measure.coe_nnreal_smul]
    rfl
  have hF : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      1 - (ENNReal.expNeg (ENNReal.ofReal c * kernel p ()) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul hh)))
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [hΛ₁]
  change ∫⁻ p, (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      1 - (ENNReal.expNeg (ENNReal.ofReal c * kernel p ()) : ℝ≥0∞)) p
        ∂(Λ₁.prod (expMeasure 1)) = _
  rw [lintegral_prod _ hF.aemeasurable]
  have hslice (x : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ h : ℝ, 1 - (ENNReal.expNeg (ENNReal.ofReal c * kernel (x, h) ()) : ℝ≥0∞)
          ∂expMeasure 1) =
        ENNReal.ofReal ((c * boundedPathLoss α ‖x‖) / (1 + c * boundedPathLoss α ‖x‖)) := by
    have heq (h : ℝ) : ENNReal.ofReal c * kernel (x, h) () =
        ENNReal.ofReal ((c * boundedPathLoss α ‖x‖) * max h 0) := by
      dsimp only [kernel]; rw [← ENNReal.ofReal_mul hc]; congr 1; ring
    simp_rw [heq]
    exact expMeasure_one_sub_exp_neg (mul_nonneg hc (boundedPathLoss_nonneg (norm_nonneg x)))
  simp_rw [hslice]
  rw [← hΛ₁, lintegral_smul_measure]
  let g : ℝ → ℝ≥0∞ := fun ϱ ↦
    ENNReal.ofReal ((c * boundedPathLoss α ϱ) / (1 + c * boundedPathLoss α ϱ))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (measurable_boundedPathLoss α)).div
      (measurable_const.add (measurable_const.mul (measurable_boundedPathLoss α))))
  change ENNReal.ofReal lamS * ∫⁻ x in sensingSector Θ, g ‖x‖ = _
  rw [lintegral_sensingSector_comp_norm hΘpi hg]
  have hrad_eq : (∫⁻ ϱ in Set.Ioi (0 : ℝ), ENNReal.ofReal ϱ * g ϱ) =
      ENNReal.ofReal (∫ ϱ in Set.Ioi (0 : ℝ),
        ϱ * (c * boundedPathLoss α ϱ / (1 + c * boundedPathLoss α ϱ))) := by
    have heq_f : Set.EqOn (fun ϱ : ℝ ↦ ENNReal.ofReal ϱ * g ϱ)
        (fun ϱ : ℝ ↦ ENNReal.ofReal
          (ϱ * (c * boundedPathLoss α ϱ / (1 + c * boundedPathLoss α ϱ))))
        (Set.Ioi 0) := fun ϱ (hϱ : 0 < ϱ) ↦ by dsimp only [g]; rw [ENNReal.ofReal_mul hϱ.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq_f]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun ϱ : ℝ ↦
        ϱ * (c * boundedPathLoss α ϱ / (1 + c * boundedPathLoss α ϱ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ϱ (hϱ : 0 < ϱ)
      have hb := boundedPathLoss_nonneg (α := α) hϱ.le
      exact mul_nonneg hϱ.le (div_nonneg (mul_nonneg hc hb) (by linarith [mul_nonneg hc hb]))
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_radial_interference hα hc) hnn).symm
  rw [hrad_eq, integral_Ioi_radial_interference hα hc,
    ← mul_assoc, ← ENNReal.ofReal_mul hlamS,
    ← ENNReal.ofReal_mul (mul_nonneg hlamS (mul_nonneg two_pos.le hΘ0))]
  congr 1; ring

/-- Almost-sure finiteness of the angular-sector PPP aggregate interference. -/
theorem ae_sectorInterferenceENNReal_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {P Θ lamS α : ℝ}
    (hP : 0 < P) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) (hlamS : 0 ≤ lamS) (hα : 2 < α)
    (hM : IsPoissonRandomMeasure μ M
      ((ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ))).prod (expMeasure 1))) :
    ∀ᵐ ω ∂μ, sectorInterferenceENNReal M P α ω < ⊤ := by
  let _ := hM.isProbabilityMeasure
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos (n : ℕ) : 0 < seq n := inv_pos.mpr (by positivity)
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    (ENNReal.expNeg (ENNReal.ofReal (seq n) * sectorInterferenceENNReal M P α ω) : ℝ≥0∞)
  have hf_meas (n : ℕ) : Measurable (f n) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (measurable_const.mul
      (measurable_sectorInterferenceENNReal hM.measurable P α)))
  have hf_mono : Monotone f := fun _ _ hmn ω ↦ ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))) _))
  let limFun : Ω → ℝ≥0∞ := {ω : Ω | sectorInterferenceENNReal M P α ω < ⊤}.indicator 1
  have hexp0 : Tendsto (fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞)) (𝓝 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞)) 0 :=
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt
    simpa [ENNReal.expNeg_zero, ENNReal.coe_one] using hcont.tendsto
  have hf_tend : ∀ ω : Ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (limFun ω)) := by
    intro ω
    by_cases hlt : sectorInterferenceENNReal M P α ω < ⊤
    · dsimp only [limFun]
      rw [Set.indicator_of_mem hlt, Pi.one_apply]
      have ht0 : Tendsto (fun n ↦ ENNReal.ofReal (seq n) *
          sectorInterferenceENNReal M P α ω) atTop (𝓝 0) := by
        have hmul0 := ENNReal.Tendsto.mul_const
          (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hseq_tend)
          (Or.inr hlt.ne)
        rwa [zero_mul] at hmul0
      exact hexp0.comp ht0
    · have htop : sectorInterferenceENNReal M P α ω = ⊤ := top_unique (not_lt.mp hlt)
      dsimp only [limFun]
      rw [Set.indicator_of_notMem hlt]
      have hzero : (fun n ↦ f n ω) = fun _ ↦ 0 := by
        ext n
        dsimp only [f]
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hseq_pos n)).ne',
          ENNReal.expNeg_top, ENNReal.coe_zero]
      rw [hzero]
      exact tendsto_const_nhds
  have hlhs := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n ↦ (hf_meas n).aemeasurable) (ae_of_all μ fun ω _ _ hmn ↦ hf_mono hmn ω)
    (ae_of_all μ hf_tend)
  let expArg : ℝ → ℝ := fun c ↦ 2 * Θ * lamS *
    (c / (2 * (1 + c)) + (c / (α - 2)) *
      (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
        (2 - 2 / (α : ℂ)) (-(c : ℂ))).re)
  simp_rw [show ∀ n, ∫⁻ ω, f n ω ∂μ = (ENNReal.expNeg (ENNReal.ofReal
      (expArg (seq n * P))) : ℝ≥0∞) from
    fun n ↦ sectorInterferenceENNReal_laplace hP hΘ0 hΘpi hlamS hα hM (hseq_pos n).le] at hlhs
  have hexpArg_bound {c : ℝ} (hc : 0 ≤ c) :
      0 ≤ expArg c ∧ expArg c ≤ 2 * Θ * lamS * (c * (1 / 2 + 1 / (α - 2))) := by
    have hα2 : 0 < α - 2 := sub_pos.mpr hα
    have hhg_le : (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
        (2 - 2 / (α : ℂ)) (-(c : ℂ))).re ≤ 1 := by
      rw [ordinaryHypergeometricCut_one_sub_two_div_re hα hc]
      have hlt_exp : -1 < -2 / α := by
        rw [neg_div, neg_lt_neg_iff]
        exact (div_lt_one (by linarith)).mpr hα
      have hint_le : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 / α) / (1 + c * t) ≤
          ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 / α) := by
        refine setIntegral_mono_on (integrableOn_beta_kernel hα hc)
          (by rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc,
                ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
              exact intervalIntegral.intervalIntegrable_rpow' hlt_exp)
          measurableSet_Ioo fun t ht ↦ div_le_self (Real.rpow_nonneg ht.1.le _)
            (le_add_of_nonneg_right (mul_nonneg hc ht.1.le))
      have hint_val : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 / α) = α / (α - 2) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl hlt_exp)]
        have hadd : -2 / α + 1 = (α - 2) / α := by field_simp [(by linarith : α ≠ 0)]; ring
        have hne : -2 / α + 1 ≠ 0 := by rw [hadd]; exact div_ne_zero hα2.ne' (by linarith)
        rw [Real.zero_rpow hne, Real.one_rpow, sub_zero, hadd]
        field_simp [(by linarith : α ≠ 0), hα2.ne']
      calc ((α - 2) / α) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 / α) / (1 + c * t)
          ≤ ((α - 2) / α) * (α / (α - 2)) :=
            mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_val) (div_nonneg hα2.le (by linarith))
        _ = 1 := by field_simp [(by linarith : α ≠ 0), hα2.ne']
    have hcoeff_nn : 0 ≤ 2 * Θ * lamS := mul_nonneg (mul_nonneg two_pos.le hΘ0) hlamS
    refine ⟨mul_nonneg hcoeff_nn (add_nonneg (div_nonneg hc (by linarith))
      (mul_nonneg (div_nonneg hc hα2.le)
        (ordinaryHypergeometricCut_one_sub_two_div_nonneg hα hc))),
      mul_le_mul_of_nonneg_left ?_ hcoeff_nn⟩
    have h1 : c / (2 * (1 + c)) ≤ c * (1 / 2) := by
      rw [show c * (1 / 2) = c / 2 by ring, div_le_div_iff₀ (by linarith) two_pos]; nlinarith
    have h2 : (c / (α - 2)) * (Complex.ordinaryHypergeometricCut 1
        (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ)) (-(c : ℂ))).re ≤ c * (1 / (α - 2)) := by
      rw [show c * (1 / (α - 2)) = c / (α - 2) by ring]
      exact mul_le_of_le_one_right (div_nonneg hc hα2.le) hhg_le
    linarith
  have hexpArg_tend : Tendsto (fun n ↦ expArg (seq n * P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds.mul
        ((hseq_tend.mul_const P).mul_const (1 / 2 + 1 / (α - 2)))))
      (fun n ↦ (hexpArg_bound (mul_nonneg (hseq_pos n).le hP.le)).1)
      (fun n ↦ (hexpArg_bound (mul_nonneg (hseq_pos n).le hP.le)).2)
  have hrhs : Tendsto (fun n ↦ (ENNReal.expNeg (ENNReal.ofReal
      (expArg (seq n * P))) : ℝ≥0∞)) atTop (𝓝 1) :=
    hexp0.comp (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hexpArg_tend)
  have hmset : MeasurableSet {ω : Ω | sectorInterferenceENNReal M P α ω < ⊤} :=
    measurableSet_lt (measurable_sectorInterferenceENNReal hM.measurable P α) measurable_const
  have hlim : (∫⁻ ω, limFun ω ∂μ) = μ {ω : Ω | sectorInterferenceENNReal M P α ω < ⊤} := by
    dsimp only [limFun]
    exact lintegral_indicator_one hmset
  have hprob : μ {ω : Ω | sectorInterferenceENNReal M P α ω < ⊤} = 1 := by
    rw [← hlim]
    exact tendsto_nhds_unique hlhs hrhs
  rw [ae_iff, show {ω : Ω | ¬ sectorInterferenceENNReal M P α ω < ⊤} =
      {ω : Ω | sectorInterferenceENNReal M P α ω < ⊤}ᶜ from rfl,
    measure_compl hmset (measure_ne_top μ _), hprob, measure_univ, tsub_self 1]

/-- Exact real Bochner Laplace transform of the angular-sector PPP interference under explicit
transmit power `P`, sector half-beamwidth `Θ`, AP intensity `lamS`, and path-loss exponent `α`. -/
theorem integral_exp_neg_sectorInterference
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {P Θ lamS α : ℝ}
    (hP : 0 < P) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) (hlamS : 0 ≤ lamS) (hα : 2 < α)
    (hM : IsPoissonRandomMeasure μ M
      ((ENNReal.ofReal lamS • (volume.restrict (sensingSector Θ))).prod (expMeasure 1)))
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * sectorInterference M P α ω)) ∂μ =
      Real.exp (-2 * Θ * lamS *
        (let c := s * P
         c / (2 * (1 + c)) + (c / (α - 2)) *
           (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
             (2 - 2 / (α : ℂ)) (-(c : ℂ))).re)) := by
  let _ := hM.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦ Real.exp (-(s * sectorInterference M P α ω))
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_sectorInterference hM.measurable P α)).neg.exp
  have hae : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[μ]
      fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal s *
        sectorInterferenceENNReal M P α ω) : ℝ≥0∞) := by
    filter_upwards [ae_sectorInterferenceENNReal_lt_top hP hΘ0 hΘpi hlamS hα hM] with ω hω
    dsimp only [g]
    let x_nn : ℝ≥0 := (s * (sectorInterferenceENNReal M P α ω).toReal).toNNReal
    have hx_nn : (x_nn : ℝ) = s * (sectorInterferenceENNReal M P α ω).toReal :=
      Real.coe_toNNReal _ (mul_nonneg hs ENNReal.toReal_nonneg)
    have h_rhs : ENNReal.ofReal s * sectorInterferenceENNReal M P α ω = (x_nn : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hω.ne, ← ENNReal.ofReal_mul hs, ← hx_nn,
        ENNReal.ofReal_coe_nnreal]
    rw [sectorInterference_apply, h_rhs, ENNReal.expNeg_coe, hx_nn,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le]
  let c : ℝ := s * P
  let expVal : ℝ := 2 * Θ * lamS *
    (c / (2 * (1 + c)) + (c / (α - 2)) *
      (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
        (2 - 2 / (α : ℂ)) (-(c : ℂ))).re)
  have hexp_nn : 0 ≤ expVal := by
    have hc_nn : 0 ≤ s * P := mul_nonneg hs hP.le
    exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hΘ0) hlamS)
      (add_nonneg (div_nonneg hc_nn (by linarith))
        (mul_nonneg (div_nonneg hc_nn (sub_pos.mpr hα).le)
          (ordinaryHypergeometricCut_one_sub_two_div_nonneg hα hc_nn)))
  have hlint : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ = ENNReal.ofReal (Real.exp (-expVal)) := by
    rw [lintegral_congr_ae hae, sectorInterferenceENNReal_laplace hP hΘ0 hΘpi hlamS hα hM hs,
      ENNReal.ofReal_eq_coe_nnreal hexp_nn, ENNReal.expNeg_coe]
    rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    hg_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1; dsimp only [expVal, c]; ring

end

end

end Papers.arxiv_2604_06657
