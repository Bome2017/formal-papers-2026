module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, Adrián Llinares,
   "The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$", arXiv:2605.10469,
   https://arxiv.org/abs/2605.10469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10469.Basic
public import Papers.arxiv_2605_10469.Embeddings
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore

import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Inner Functions in $H^p(\mathbb{D})$ and Backward Shift Identities

Equivalence between `Complex.IsDiskInnerFunction` and unimodular boundary `Lp` values on
`DiskHardySpace p`, the identity `‖B I‖_4^4 = 1 - |I(0)|^4` (`eqn:NormInner`), the general
cubic decomposition `⟨f^2, f⟩` (`Arxiv_NormBH4.tex:209`), and its specialization to inner
functions (`Arxiv_NormBH4.tex:297`).

## Main declarations

* `Papers.«arxiv-2605.10469».innerToDiskHardy`: canonical lift of `IsDiskInnerFunction Θ` to
  `DiskHardySpace p` with norm `1` and a.e. unimodular `boundaryLp`.
* `Papers.«arxiv-2605.10469».isDiskInnerFunction_of_ae_norm_boundaryLp_eq_one`: converse
  characterization via the Poisson integral representation.
* `Papers.«arxiv-2605.10469».hardyTwoInner_sq_self_eq`: cubic decomposition of `⟨f^2, f⟩` in
  terms of `f 0`, `‖B f‖_2^2`, and `⟨z (B f)^2, B f⟩` (`Arxiv_NormBH4.tex:209`).
* `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four_inner`: `‖B I‖_4^4 = 1 - ‖I 0‖^4`
  (`eqn:NormInner`, `Arxiv_NormBH4.tex:267`).
* `Papers.«arxiv-2605.10469».hardyTwoInner_backwardShiftCLM_sq_of_inner`: inner function identity
  `⟨B^2 I, (B I)^2⟩ = -conj(I 0) (1 - |I 0|^2)` (`Arxiv_NormBH4.tex:297`).

## Source correspondence

* §2 (p. 5, `Arxiv_NormBH4.tex:209`): `hardyTwoInner_sq_self_eq`.
* §3 (pp. 6–7, `Arxiv_NormBH4.tex:266-268`, `Arxiv_NormBH4.tex:297`):
  `norm_backwardShiftCLM_four_inner`, `hardyTwoInner_backwardShiftCLM_sq_of_inner`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2605_10469

/-! ### Inner Functions as Elements of $H^p(\mathbb{D})$ -/

section InnerBridge

private lemma hp_pos' {p : ℝ} [Fact (1 ≤ p)] : (0 : ℝ) < p :=
  lt_of_lt_of_le zero_lt_one Fact.out

private lemma satisfiesHardyBound_of_isDiskInnerFunction (p : ℝ) [Fact (1 ≤ p)]
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    DiskHardySpace.SatisfiesHardyBound p Θ := by
  have hp : 0 < p := hp_pos'
  refine (DiskHardySpace.satisfiesHardyBound_iff p Θ).mpr ⟨1, fun r hr ↦ ?_⟩
  rw [DiskHardySpace.radialMean_def]
  have hle : ∀ θ : AddCircle (1 : ℝ),
      ‖Θ ((r : ℂ) * circleChar θ)‖ ^ p ≤ 1 := fun θ ↦ by
    have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    exact Real.rpow_le_one (norm_nonneg _) (hΘ.norm_le_one hm) hp.le
  calc ∫ θ, ‖Θ ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure
      ≤ ∫ _, (1 : ℝ) ∂unitCircleMeasure := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) p) (integrable_const _) (Eventually.of_forall hle)
    _ = 1 := by simp

/-- Lift an inner function `Θ` on the unit disc to `DiskHardySpace p` (`1 ≤ p`). -/
noncomputable def innerToDiskHardy (p : ℝ) [Fact (1 ≤ p)] (Θ : ℂ → ℂ)
    (hΘ : IsDiskInnerFunction Θ) : DiskHardySpace p :=
  DiskHardySpace.mkOfDifferentiableOn Θ hΘ.differentiableOn
    (satisfiesHardyBound_of_isDiskInnerFunction p hΘ)

@[simp]
theorem innerToDiskHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    innerToDiskHardy p Θ hΘ z = Θ z := by
  change DiskHardySpace.mkOfDifferentiableOn Θ hΘ.differentiableOn
    (satisfiesHardyBound_of_isDiskInnerFunction p hΘ) z = Θ z
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem innerToDiskHardy_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    innerToDiskHardy p Θ hΘ z = 0 := by
  change DiskHardySpace.mkOfDifferentiableOn Θ hΘ.differentiableOn
    (satisfiesHardyBound_of_isDiskInnerFunction p hΘ) z = 0
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

theorem innerToDiskHardy_apply_zero (p : ℝ) [Fact (1 ≤ p)] {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) : innerToDiskHardy p Θ hΘ 0 = Θ 0 :=
  innerToDiskHardy_apply_of_mem p hΘ (mem_ball_self zero_lt_one)

theorem toHardyTwo_innerToDiskHardy {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    toHardyTwo (innerToDiskHardy 4 Θ hΘ) = innerToDiskHardy 2 Θ hΘ := by
  ext z hz
  rw [toHardyTwo_apply_of_mem _ hz, innerToDiskHardy_apply_of_mem 4 hΘ hz,
    innerToDiskHardy_apply_of_mem 2 hΘ hz]

theorem norm_innerToDiskHardy_le_one (p : ℝ) [Fact (1 ≤ p)] {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) : ‖innerToDiskHardy p Θ hΘ‖ ≤ 1 :=
  DiskHardySpace.norm_le_of_forall_apply_le _ zero_le_one fun z hz ↦ by
    rw [innerToDiskHardy_apply_of_mem p hΘ hz]; exact hΘ.norm_le_one hz

private lemma volume_addCircle_eq_unitCircleMeasure :
    (volume : Measure (AddCircle (1 : ℝ))) = unitCircleMeasure := by
  rw [unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma coe_div_two_pi_add_zsmul (θ : ℝ) (k : ℤ) :
    (((θ + k • (2 * Real.pi)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : (θ + k • (2 * Real.pi)) / (2 * Real.pi) =
      θ / (2 * Real.pi) + (k : ℝ) := by
    rw [zsmul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [show (k : ℝ) = k • (1 : ℝ) by simp]
    change QuotientAddGroup.mk (k • (1 : ℝ)) = 0
    rw [QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
  rw [h1, AddCircle.coe_add, hk0, add_zero]

private lemma ae_unitCircleMeasure_of_ae_Ioc_two_pi {P : AddCircle (1 : ℝ) → Prop}
    (hP : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) :
    ∀ᵐ φ ∂unitCircleMeasure, P φ := by
  let S : Set ℝ := {θ : ℝ | ¬ P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))}
  have hS_ioc : volume (S ∩ Set.Ioc 0 (2 * Real.pi)) = 0 := by
    rw [ae_iff] at hP
    rwa [Measure.restrict_apply₀'] at hP
    exact measurableSet_Ioc.nullMeasurableSet
  let M : Set ℝ := toMeasurable volume (S ∩ Set.Ioc 0 (2 * Real.pi))
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hSM : S ∩ Set.Ioc 0 (2 * Real.pi) ⊆ M := subset_toMeasurable _ _
  have hM0 : volume M = 0 := by rw [measure_toMeasurable, hS_ioc]
  have hS_piece : ∀ k : ℤ,
      volume (S ∩ Set.Ioc (k • (2 * Real.pi)) ((k + 1) • (2 * Real.pi))) = 0 := by
    intro k
    have hsub : S ∩ Set.Ioc (k • (2 * Real.pi)) ((k + 1) • (2 * Real.pi)) ⊆
        (fun θ : ℝ ↦ θ + (-k) • (2 * Real.pi)) ⁻¹' M := by
      intro θ ⟨hθS, hθ1, hθ2⟩
      apply hSM
      refine ⟨?_, ?_, ?_⟩
      · change ¬ P (((θ + (-k) • (2 * Real.pi)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
        rwa [coe_div_two_pi_add_zsmul]
      · rw [neg_zsmul]; linarith
      · dsimp only
        rw [neg_zsmul, zsmul_eq_mul]
        rw [add_zsmul, one_zsmul, zsmul_eq_mul] at hθ2
        linarith
    have hpre0 : volume ((fun θ : ℝ ↦ θ + (-k) • (2 * Real.pi)) ⁻¹' M) = 0 := by
      rw [(measurePreserving_add_right volume ((-k) • (2 * Real.pi))).measure_preimage
        hM_meas.nullMeasurableSet, hM0]
    exact measure_mono_null hsub hpre0
  have hS0 : volume S = 0 := by
    have hcov : S = ⋃ k : ℤ, S ∩ Set.Ioc (k • (2 * Real.pi)) ((k + 1) • (2 * Real.pi)) := by
      rw [← Set.inter_iUnion, iUnion_Ioc_zsmul, Set.inter_univ]
      exact Real.two_pi_pos
    rw [hcov]
    exact measure_iUnion_null hS_piece
  have hS_pre : S = (· * (2 * Real.pi)⁻¹) ⁻¹'
      (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ : AddCircle (1 : ℝ) | ¬ P φ}) := by
    ext θ; simp [S, div_eq_mul_inv]
  rw [hS_pre, Real.volume_preimage_mul_right (inv_ne_zero Real.two_pi_pos.ne')] at hS0
  have hinv_ne : ENNReal.ofReal |(2 * Real.pi)⁻¹⁻¹| ≠ 0 := by
    rw [inv_inv, abs_of_pos Real.two_pi_pos, ENNReal.ofReal_ne_zero_iff]
    exact Real.two_pi_pos
  have hcoe0 : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ : AddCircle (1 : ℝ) | ¬ P φ}) = 0 :=
    (mul_eq_zero.mp hS0).resolve_left hinv_ne
  rw [← volume_addCircle_eq_unitCircleMeasure, ae_iff]
  exact (AddCircle.volume_preimage_coe_eq_zero_iff (T := 1)).mp hcoe0

private lemma ae_Ioc_two_pi_of_ae_unitCircleMeasure {P : AddCircle (1 : ℝ) → Prop}
    (hP : ∀ᵐ φ ∂unitCircleMeasure, P φ) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← volume_addCircle_eq_unitCircleMeasure, ae_iff] at hP
  have hmk : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ | ¬ P φ}) = 0 :=
    (AddCircle.volume_preimage_coe_eq_zero_iff (T := 1)).mpr hP
  have hvol : ∀ᵐ θ : ℝ ∂volume, P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [ae_iff]
    have hpre : {θ : ℝ | ¬ P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))} =
        (· * (2 * Real.pi)⁻¹) ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ | ¬ P φ}) := by
      ext θ; simp [div_eq_mul_inv]
    rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero Real.two_pi_pos.ne'), hmk, mul_zero]
  exact ae_restrict_of_ae hvol

private lemma circleChar_div_two_pi' (θ : ℝ) :
    circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [circleChar_coe_real]
  congr 1; push_cast
  field_simp [Real.pi_ne_zero]

private lemma ae_norm_radialLimit_innerToDiskHardy_eq_one (p : ℝ) [Fact (1 ≤ p)]
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ∀ᵐ φ ∂unitCircleMeasure,
      ‖DiskHardySpace.radialLimit (innerToDiskHardy p Θ hΘ) φ‖ = 1 := by
  have hp : 0 < p := hp_pos'
  let _ : Fact (0 < p) := ⟨hp⟩
  have hlim_ioc : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) *
        circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    filter_upwards [hΘ.ae_tendsto_norm_one] with θ hθ
    simpa only [circleChar_div_two_pi'] using hθ
  have hlim_norm : ∀ᵐ φ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * circleChar φ)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    ae_unitCircleMeasure_of_ae_Ioc_two_pi hlim_ioc
  filter_upwards [DiskHardySpace.ae_tendsto_radialLimit (innerToDiskHardy p Θ hΘ),
    hlim_norm] with φ hrad hnorm
  have hcongr : (fun r : ℝ ↦ ‖innerToDiskHardy p Θ hΘ ((r : ℂ) * circleChar φ)‖) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ ‖Θ ((r : ℂ) * circleChar φ)‖ := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hm : (r : ℂ) * circleChar φ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    rw [innerToDiskHardy_apply_of_mem p hΘ hm]
  exact tendsto_nhds_unique (hrad.norm.congr' hcongr) hnorm

theorem ae_norm_boundaryLp_innerToDiskHardy_eq_one (p : ℝ) [Fact (1 ≤ p)]
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ∀ᵐ φ ∂unitCircleMeasure,
      ‖(DiskHardySpace.boundaryLp p (innerToDiskHardy p Θ hΘ) :
        AddCircle (1 : ℝ) → ℂ) φ‖ = 1 := by
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp p (innerToDiskHardy p Θ hΘ),
    ae_norm_radialLimit_innerToDiskHardy_eq_one p hΘ] with φ h1 h2
  rw [← h1, h2]

theorem norm_innerToDiskHardy (p : ℝ) [Fact (1 ≤ p)] {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) : ‖innerToDiskHardy p Θ hΘ‖ = 1 := by
  have hp : 0 < p := hp_pos'
  let _ : Fact (0 < p) := ⟨hp⟩
  have hpow : ‖innerToDiskHardy p Θ hΘ‖ ^ p = 1 := by
    rw [DiskHardySpace.norm_rpow_eq_integral_radialLimit]
    have hae : (fun φ ↦ ‖DiskHardySpace.radialLimit (innerToDiskHardy p Θ hΘ) φ‖ ^ p)
        =ᵐ[unitCircleMeasure] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_norm_radialLimit_innerToDiskHardy_eq_one p hΘ] with φ hφ
      rw [hφ, Real.one_rpow]
    rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
  calc ‖innerToDiskHardy p Θ hΘ‖ = (‖innerToDiskHardy p Θ hΘ‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (1 : ℝ) ^ (1 / p) := by rw [hpow]
    _ = 1 := Real.one_rpow _

theorem isDiskInnerFunction_of_ae_norm_boundaryLp_eq_one {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p)
    (hf : ∀ᵐ θ ∂unitCircleMeasure,
      ‖(DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ = 1) :
    IsDiskInnerFunction (f : ℂ → ℂ) := by
  have hp : 0 < p := hp_pos'
  let _ : Fact (0 < p) := ⟨hp⟩
  have hp1 : 1 ≤ p := Fact.out
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  refine ⟨f.differentiableOn, fun z hz ↦ ?_, ?_⟩
  · have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let φ : AddCircle (1 : ℝ) :=
      if z = 0 then 0 else ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    have hz_eq : z = (‖z‖ : ℂ) * circleChar φ := by
      by_cases hz0 : z = 0
      · subst hz0; simp
      · dsimp only [φ]
        rw [ite_eq_right hz0, circleChar_div_two_pi', Complex.norm_mul_exp_arg_mul_I]
    let R₀ : ℝ := (‖z‖ + 1) / 2
    have hR₀_lt : R₀ < 1 := by dsimp [R₀]; linarith
    have hz_lt_R₀ : ‖z‖ < R₀ := by dsimp [R₀]; linarith
    have hR₀_pos : 0 < R₀ := by linarith [norm_nonneg z]
    have hlim_rhs : Tendsto (fun R : ℝ ↦ 1 + (2 / (1 - ‖z‖ / R₀)) *
        ‖(if hR : R ∈ Set.Ico (0 : ℝ) 1 then
            DiskHardySpace.radialSliceLp p R hR.1 hR.2 f else 0) -
          DiskHardySpace.boundaryLp p f‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp
        (DiskHardySpace.tendsto_radialSliceLp_boundaryLp p f)).const_mul (2 / (1 - ‖z‖ / R₀))
      simpa using tendsto_const_nhds.add h0
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [Ico_mem_nhdsLT hR₀_lt] with R ⟨hR₀R, hR1⟩
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR₀R
    have hR_mem : R ∈ Set.Ico (0 : ℝ) 1 := ⟨hR_pos.le, hR1⟩
    let r : ℝ := ‖z‖ / R
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg z) hR_pos.le
    have hr_le : r ≤ ‖z‖ / R₀ := div_le_div_of_nonneg_left (norm_nonneg z) hR₀_pos hR₀R
    have hzR0_lt : ‖z‖ / R₀ < 1 := (div_lt_one hR₀_pos).mpr hz_lt_R₀
    have hr1 : r < 1 := lt_of_le_of_lt hr_le hzR0_lt
    let F : ℂ → ℂ := fun w ↦ f ((R : ℂ) * w)
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) R⁻¹) :=
      f.differentiableOn.comp ((differentiable_const _).mul differentiable_id).differentiableOn
        fun w hw ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
          exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hR_pos).trans_eq
            (mul_inv_cancel₀ hR_pos.ne')
    have hpoisson := poissonIntegral_of_differentiableOn
      (by rw [inv_eq_one_div]; exact (one_lt_div hR_pos).mpr hR1)
      hF_diff hr0 hr1 φ
    have hFz : F ((r : ℂ) * circleChar φ) = f z := by
      dsimp only [F, r]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hR_pos.ne', ← hz_eq]
    rw [hFz] at hpoisson
    let bv := DiskHardySpace.boundaryLp p f
    let uR := DiskHardySpace.radialSliceLp p R hR_pos.le hR1 f
    have hK_le : ∀ ψ : AddCircle (1 : ℝ),
        poissonKernel r (φ - ψ) ≤ 2 / (1 - ‖z‖ / R₀) := fun ψ ↦ by
      refine (poissonKernel_le hr0 hr1 (φ - ψ)).trans ?_
      exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hzR0_lt) (by linarith)
    have hK_nn : ∀ ψ : AddCircle (1 : ℝ), 0 ≤ poissonKernel r (φ - ψ) := fun ψ ↦
      poissonKernel_nonneg hr0 hr1 _
    have hball_R : ∀ ψ : AddCircle (1 : ℝ), (R : ℂ) * circleChar ψ ∈ ball (0 : ℂ) 1 := fun ψ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        norm_circleChar, mul_one]; exact hR1
    have hF_cont : Continuous fun ψ : AddCircle (1 : ℝ) ↦ F (circleChar ψ) :=
      f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) hball_R
    have hK_cont : Continuous fun ψ : AddCircle (1 : ℝ) ↦ poissonKernel r (φ - ψ) :=
      (continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)
    have hint1 : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖) unitCircleMeasure :=
      (hK_cont.mul hF_cont.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        poissonKernel r (φ - ψ) * (1 + (2 / (1 - ‖z‖ / R₀) / (poissonKernel r (φ - ψ) + 0)) *
          0)) unitCircleMeasure := by
      simpa using hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff_int : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
          AddCircle (1 : ℝ) → ℂ) ψ‖) unitCircleMeasure :=
      ((Lp.memLp (uR - bv)).integrable hq1).norm
    have hint_rhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        poissonKernel r (φ - ψ) + (2 / (1 - ‖z‖ / R₀)) *
          ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) ψ‖) unitCircleMeasure :=
      (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
        (hdiff_int.const_mul _)
    have hae_bd : ∀ᵐ ψ ∂unitCircleMeasure,
        poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖ ≤
          poissonKernel r (φ - ψ) + (2 / (1 - ‖z‖ / R₀)) *
            ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) ψ‖ := by
      filter_upwards [hf, DiskHardySpace.radialSliceLp_ae_eq R hR_pos.le hR1 f,
        Lp.coeFn_sub uR bv] with ψ hbv huR hsub
      have htri : ‖F (circleChar ψ)‖ ≤
          1 + ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) ψ‖ := by
        calc ‖F (circleChar ψ)‖ = ‖(uR : AddCircle (1 : ℝ) → ℂ) ψ‖ := by
              dsimp only [F]; rw [huR]
          _ ≤ ‖(bv : AddCircle (1 : ℝ) → ℂ) ψ‖ +
                ‖(uR : AddCircle (1 : ℝ) → ℂ) ψ - (bv : AddCircle (1 : ℝ) → ℂ) ψ‖ :=
              norm_le_norm_add_norm_sub' _ _
          _ = 1 + ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
                AddCircle (1 : ℝ) → ℂ) ψ‖ := by
              rw [hbv, hsub, Pi.sub_apply]
      calc poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖
          ≤ poissonKernel r (φ - ψ) *
              (1 + ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
                AddCircle (1 : ℝ) → ℂ) ψ‖) :=
            mul_le_mul_of_nonneg_left htri (hK_nn ψ)
        _ = poissonKernel r (φ - ψ) + poissonKernel r (φ - ψ) *
              ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
                AddCircle (1 : ℝ) → ℂ) ψ‖ := by ring
        _ ≤ poissonKernel r (φ - ψ) + (2 / (1 - ‖z‖ / R₀)) *
              ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
                AddCircle (1 : ℝ) → ℂ) ψ‖ := by
            gcongr; exact hK_le ψ
    have hint_diff_le : ∫ ψ, ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
        AddCircle (1 : ℝ) → ℂ) ψ‖ ∂unitCircleMeasure ≤ ‖uR - bv‖ := by
      calc ∫ ψ, ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) ψ‖ ∂unitCircleMeasure
          = (eLpNorm (uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) 1
              unitCircleMeasure).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
              ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        _ ≤ ‖uR - bv‖ := by
            rw [Lp.norm_def]
            exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
              (eLpNorm_le_eLpNorm_of_exponent_le hq1)
    calc ‖f z‖ = ‖∫ ψ, poissonKernel r (φ - ψ) • F (circleChar ψ)
            ∂unitCircleMeasure‖ := by rw [hpoisson]
      _ ≤ ∫ ψ, ‖poissonKernel r (φ - ψ) • F (circleChar ψ)‖ ∂unitCircleMeasure :=
          norm_integral_le_integral_norm _
      _ = ∫ ψ, poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖ ∂unitCircleMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (hK_nn ψ)]
      _ ≤ ∫ ψ, (poissonKernel r (φ - ψ) + (2 / (1 - ‖z‖ / R₀)) *
            ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) ψ‖) ∂unitCircleMeasure :=
          integral_mono_ae hint1 hint_rhs hae_bd
      _ = (∫ ψ, poissonKernel r (φ - ψ) ∂unitCircleMeasure) + (2 / (1 - ‖z‖ / R₀)) *
            ∫ ψ, ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) ψ‖ ∂unitCircleMeasure := by
          rw [integral_add (hK_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (hdiff_int.const_mul _),
            integral_const_mul]
      _ = 1 + (2 / (1 - ‖z‖ / R₀)) *
            ∫ ψ, ‖((uR - bv : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) ψ‖ ∂unitCircleMeasure := by
          rw [integral_poissonKernel_sub hr0 hr1 φ]
      _ ≤ 1 + (2 / (1 - ‖z‖ / R₀)) * ‖uR - bv‖ := by
          gcongr
      _ = 1 + (2 / (1 - ‖z‖ / R₀)) *
            ‖(if hR : R ∈ Set.Ico (0 : ℝ) 1 then
                DiskHardySpace.radialSliceLp p R hR.1 hR.2 f else 0) -
              DiskHardySpace.boundaryLp p f‖ := by
          rw [dite_eq_left hR_mem]
  · have hae : ∀ᵐ φ ∂unitCircleMeasure,
        Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * circleChar φ)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      filter_upwards [DiskHardySpace.ae_tendsto_radialLimit f,
        DiskHardySpace.radialLimit_ae_eq_boundaryLp p f, hf] with φ hlim hbd h1
      have ht : Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * circleChar φ)‖)
          (𝓝[<] (1 : ℝ)) (𝓝 ‖(DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) φ‖) := by
        rw [← hbd]; exact hlim.norm
      rwa [h1] at ht
    filter_upwards [ae_Ioc_two_pi_of_ae_unitCircleMeasure hae] with θ hθ
    simpa only [circleChar_div_two_pi'] using hθ

end InnerBridge

/-! ### Cubic Decomposition and Norm Identities for Inner Functions -/

section InnerIdentities

/-- General $H^2$ cubic decomposition (`Arxiv_NormBH4.tex:209`):
`⟨f^2, f⟩ = |f(0)|^2 f(0) + 2 f(0) ‖B f‖_2^2 + ⟨z (B f)^2, B f⟩`. -/
theorem hardyTwoInner_sq_self_eq (f : DiskHardySpace 4) :
    hardyTwoInner (sqToHardyTwo f) (toHardyTwo f) =
      ((‖f 0‖ ^ 2 : ℝ) : ℂ) * f 0 +
        2 * f 0 * ((‖toHardyTwo (backwardShiftCLM 4 f)‖ ^ 2 : ℝ) : ℂ) +
        hardyTwoInner (forwardShiftCLM 2 (sqToHardyTwo (backwardShiftCLM 4 f)))
          (toHardyTwo (backwardShiftCLM 4 f)) := by
  set h : DiskHardySpace 4 := backwardShiftCLM 4 f
  set c : ℂ := f 0
  have hf_decomp : toHardyTwo f =
      c • DiskHardySpace.monomial 2 0 + forwardShiftCLM 2 (toHardyTwo h) := by
    have h4 : f = c • DiskHardySpace.monomial 4 0 + forwardShiftCLM 4 h := by
      rw [forwardShiftCLM_backwardShiftCLM_apply]; abel
    conv_lhs => rw [h4, map_add, map_smul, toHardyTwo_monomial, toHardyTwo_forwardShiftCLM]
  have hf2_decomp : sqToHardyTwo f =
      (c ^ 2) • DiskHardySpace.monomial 2 0 +
        (2 * c) • forwardShiftCLM 2 (toHardyTwo h) +
        forwardShiftCLM 2 (forwardShiftCLM 2 (sqToHardyTwo h)) := by
    ext z hz
    simp only [sqToHardyTwo_apply_of_mem _ hz, DiskHardySpace.add_apply,
      DiskHardySpace.smul_apply, DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one,
      forwardShiftCLM_apply_of_mem _ hz, toHardyTwo_apply_of_mem _ hz]
    have hmul := forwardShiftCLM_backwardShiftCLM_apply f
    have hfz : z * h z = f z - c := by
      have hpt := congrArg (fun g : DiskHardySpace 4 ↦ g z) hmul
      dsimp only [h, c] at hpt ⊢
      rw [forwardShiftCLM_apply_of_mem _ hz, DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
        DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one] at hpt
      exact hpt
    have hf_eq : f z = c + z * h z := by linear_combination -hfz
    rw [hf_eq]; ring
  rw [hf2_decomp, hf_decomp]
  have hS0 : ∀ u : DiskHardySpace 2,
      hardyTwoInner (forwardShiftCLM 2 u) (DiskHardySpace.monomial 2 0) = 0 := fun u ↦ by
    rw [hardyTwoInner_monomial_zero_right,
      forwardShiftCLM_apply_of_mem _ (mem_ball_self zero_lt_one), zero_mul]
  have h0S : ∀ u : DiskHardySpace 2,
      hardyTwoInner (DiskHardySpace.monomial 2 0) (forwardShiftCLM 2 u) = 0 := fun u ↦ by
    rw [← hardyTwoInner_conj_symm, hS0, star_zero]
  have hc_sq : c ^ 2 * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) * c := by
    have hmul : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc c ^ 2 * star c = (c * star c) * c := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * c := by rw [hmul]
  simp only [hardyTwoInner_add_left, hardyTwoInner_add_right,
    hardyTwoInner_smul_left, hardyTwoInner_smul_right]
  rw [hardyTwoInner_monomial_zero_right, DiskHardySpace.monomial_apply_of_mem 0
      (mem_ball_self zero_lt_one), pow_zero, mul_one,
    h0S, hS0, hS0, hardyTwoInner_forwardShiftCLM, hardyTwoInner_forwardShiftCLM,
    hardyTwoInner_self]
  linear_combination hc_sq

theorem hardyTwoInner_sq_toHardyTwo_of_inner {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    hardyTwoInner (sqToHardyTwo (innerToDiskHardy 4 Θ hΘ))
      (toHardyTwo (innerToDiskHardy 4 Θ hΘ)) = Θ 0 := by
  let I4 := innerToDiskHardy 4 Θ hΘ
  change hardyTwoInner (sqToHardyTwo I4) (toHardyTwo I4) = Θ 0
  rw [hardyTwoInner_def]
  have heq : ∫ θ, (DiskHardySpace.boundaryLp 2 (sqToHardyTwo I4) : AddCircle (1 : ℝ) → ℂ) θ *
      star ((DiskHardySpace.boundaryLp 2 (toHardyTwo I4) : AddCircle (1 : ℝ) → ℂ) θ)
      ∂unitCircleMeasure =
      ∫ θ, (DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ *
        star ((fourier (T := 1) ((0 : ℕ) : ℤ) θ : ℂ)) ∂unitCircleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [boundaryLp_sqToHardyTwo_ae_eq I4, boundaryLp_toHardyTwo_ae_eq I4,
      ae_norm_boundaryLp_innerToDiskHardy_eq_one 4 hΘ] with θ hsq hto h1
    have hmul : (DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ *
        star ((DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow,
        Complex.ofReal_one]
    rw [hsq, hto]
    simp only [Nat.cast_zero, fourier_zero, star_one, mul_one]
    calc (DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ ^ 2 *
          star ((DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ)
        = (DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ *
            ((DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ *
              star ((DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ)) := by ring
      _ = (DiskHardySpace.boundaryLp 4 I4 : AddCircle (1 : ℝ) → ℂ) θ := by rw [hmul, mul_one]
  rw [heq, DiskHardySpace.integral_boundaryLp_mul_star_fourier 4 0 I4,
    DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv]
  simp [I4]

theorem norm_toHardyTwo_backwardShiftCLM_four_inner {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ‖toHardyTwo (backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ))‖ ^ 2 = 1 - ‖Θ 0‖ ^ 2 := by
  let I4 := innerToDiskHardy 4 Θ hΘ
  have hnorm2 : ‖toHardyTwo I4‖ = 1 := by
    rw [toHardyTwo_innerToDiskHardy, norm_innerToDiskHardy 2 hΘ]
  have hsq := norm_sq_eq_eval_zero_sq_add_backwardShiftCLM_sq (toHardyTwo I4)
  rw [hnorm2, one_pow, toHardyTwo_apply_of_mem _ (mem_ball_self zero_lt_one),
    innerToDiskHardy_apply_zero, ← toHardyTwo_backwardShiftCLM] at hsq
  linarith

/-- Norm identity for the backward shift of an inner function (`eqn:NormInner`,
`Arxiv_NormBH4.tex:267`): `‖B I‖_4^4 = 1 - ‖I 0‖^4`. -/
theorem norm_backwardShiftCLM_four_inner {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ‖backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ)‖ ^ 4 = 1 - ‖Θ 0‖ ^ 4 := by
  let I4 := innerToDiskHardy 4 Θ hΘ
  let I2 := toHardyTwo I4
  let sqI := sqToHardyTwo I4
  let c : ℂ := Θ 0
  let o2 : DiskHardySpace 2 := DiskHardySpace.monomial 2 0
  have hI2_norm : ‖I2‖ = 1 := by
    dsimp only [I2, I4]; rw [toHardyTwo_innerToDiskHardy, norm_innerToDiskHardy 2 hΘ]
  have hsqI_norm : ‖sqI‖ = 1 := by
    dsimp only [sqI, I4]; rw [norm_sqToHardyTwo, norm_innerToDiskHardy 4 hΘ, one_pow]
  have h_decomp : sqToHardyTwo (I4 - c • DiskHardySpace.monomial 4 0) =
      (sqI - (2 * c) • I2) + (c ^ 2) • o2 := by
    rw [sqToHardyTwo_sub, mulToHardyTwo_smul_right, mulToHardyTwo_monomial_zero_right,
      sqToHardyTwo_smul, sqToHardyTwo_monomial_zero, smul_smul]
  have hnorm4 : ‖backwardShiftCLM 4 I4‖ ^ 4 =
      (hardyTwoInner (sqToHardyTwo (I4 - c • DiskHardySpace.monomial 4 0))
        (sqToHardyTwo (I4 - c • DiskHardySpace.monomial 4 0))).re := by
    rw [norm_backwardShiftCLM_eq, innerToDiskHardy_apply_zero,
      ← norm_sqToHardyTwo_sq (I4 - c • DiskHardySpace.monomial 4 0),
      ← Complex.ofReal_re (‖sqToHardyTwo (I4 - c • DiskHardySpace.monomial 4 0)‖ ^ 2),
      ← hardyTwoInner_self]
  rw [hnorm4, h_decomp]
  have h1 : hardyTwoInner sqI sqI = 1 := by rw [hardyTwoInner_self, hsqI_norm]; simp
  have h2 : hardyTwoInner I2 I2 = 1 := by rw [hardyTwoInner_self, hI2_norm]; simp
  have h3 : hardyTwoInner o2 o2 = 1 := by
    rw [hardyTwoInner_self, DiskHardySpace.norm_monomial]; simp
  have h12 : hardyTwoInner sqI I2 = c := hardyTwoInner_sq_toHardyTwo_of_inner hΘ
  have h21 : hardyTwoInner I2 sqI = star c := by
    rw [← hardyTwoInner_conj_symm, h12]
  have h13 : hardyTwoInner sqI o2 = c ^ 2 := by
    dsimp only [o2, sqI, I4]
    rw [hardyTwoInner_monomial_zero_right, sqToHardyTwo_apply_of_mem _ (mem_ball_self zero_lt_one),
      innerToDiskHardy_apply_zero]
  have h31 : hardyTwoInner o2 sqI = star c ^ 2 := by
    rw [← hardyTwoInner_conj_symm, h13, star_pow]
  have h23 : hardyTwoInner I2 o2 = c := by
    dsimp only [o2, I2, I4]
    rw [hardyTwoInner_monomial_zero_right, toHardyTwo_apply_of_mem _ (mem_ball_self zero_lt_one),
      innerToDiskHardy_apply_zero]
  have h32 : hardyTwoInner o2 I2 = star c := by
    rw [← hardyTwoInner_conj_symm, h23]
  have hcomplex : hardyTwoInner ((sqI - (2 * c) • I2) + (c ^ 2) • o2)
      ((sqI - (2 * c) • I2) + (c ^ 2) • o2) = 1 - ((‖c‖ ^ 4 : ℝ) : ℂ) := by
    simp only [hardyTwoInner_add_left, hardyTwoInner_add_right,
      hardyTwoInner_sub_left, hardyTwoInner_sub_right,
      hardyTwoInner_smul_left, hardyTwoInner_smul_right,
      h1, h2, h3, h12, h21, h13, h31, h23, h32, star_pow, star_mul', star_ofNat]
    have hcsq : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h4 : (c * star c) ^ 2 = ((‖c‖ ^ 4 : ℝ) : ℂ) := by
      rw [hcsq]; push_cast; ring
    calc _ = 1 - (c * star c) ^ 2 := by ring
      _ = 1 - ((‖c‖ ^ 4 : ℝ) : ℂ) := by rw [h4]
  rw [hcomplex, Complex.sub_re, Complex.one_re, Complex.ofReal_re]

theorem hardyTwoInner_forwardShiftCLM_sq_backwardShiftCLM_of_inner
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    hardyTwoInner (forwardShiftCLM 2 (sqToHardyTwo (backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ))))
      (toHardyTwo (backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ))) =
      -(Θ 0 * ((1 - ‖Θ 0‖ ^ 2 : ℝ) : ℂ)) := by
  let I4 := innerToDiskHardy 4 Θ hΘ
  have hdec := hardyTwoInner_sq_self_eq I4
  rw [hardyTwoInner_sq_toHardyTwo_of_inner hΘ, innerToDiskHardy_apply_zero,
    norm_toHardyTwo_backwardShiftCLM_four_inner hΘ] at hdec
  push_cast at hdec ⊢
  linear_combination -hdec

theorem hardyTwoInner_backwardShiftCLM_sq_of_inner
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    hardyTwoInner (backwardShiftCLM 2 (toHardyTwo (backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ))))
      (sqToHardyTwo (backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ))) =
      -(star (Θ 0) * ((1 - ‖Θ 0‖ ^ 2 : ℝ) : ℂ)) := by
  rw [← hardyTwoInner_conj_symm, hardyTwoInner_backwardShiftCLM_right,
    hardyTwoInner_forwardShiftCLM_sq_backwardShiftCLM_of_inner hΘ, star_neg, star_mul',
    Complex.star_def, Complex.conj_ofReal]

end InnerIdentities

end Papers.arxiv_2605_10469
