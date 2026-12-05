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

public import Papers.arxiv_2602_13734.Defs
public import Papers.arxiv_2602_13734.HardyOps
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Circle.Reciprocal
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Angular Fourier Mode Decomposition of the Annular Cauchy Transform

Polar integration, exact angular Cauchy-kernel integrals, orthogonal Fourier mode embeddings,
Parseval completeness, block-diagonal operator norm reduction, and adjoint duality
$S_m^* = -T_{1-m}$ for $C_{A(r, R)}$ in David Kalaj, *"The $L^2$-Norm of the Cauchy transform on
circular annuli"* (`arXiv:2602.13734`).

## Main declarations

* `Papers.«arxiv-2602.13734».integral_openAnnulus_eq_polar`,
  `Papers.«arxiv-2602.13734».integral_neg_pi_pi_exp_int_mul_I`,
  `Papers.«arxiv-2602.13734».integral_neg_pi_pi_cauchyKernel_mul_exp`:
  polar Fubini on `Complex.openAnnulus r R` and exact angular Cauchy-kernel Fourier integrals.
* `Papers.«arxiv-2602.13734».modeFun`, `Papers.«arxiv-2602.13734».modeProfile`,
  `Papers.«arxiv-2602.13734».modeEmbed`, `Papers.«arxiv-2602.13734».modeBlockOp`,
  `Papers.«arxiv-2602.13734».cauchyTransform_modeFun_eq_pos`,
  `Papers.«arxiv-2602.13734».cauchyTransform_modeFun_eq_nonpos`,
  `Papers.«arxiv-2602.13734».annulusCauchyOp_modeProfile`,
  `Papers.«arxiv-2602.13734».annulusCauchyOp_modeEmbed`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_comp_modeEmbed`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_comp_modeEmbed_pos`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_comp_modeEmbed_nonpos`:
  angular Fourier modes, isometric embeddings, and exact mode action (`\label{lem:mode-action}`).
* `Papers.«arxiv-2602.13734».modeEmbed_orthogonalComplement_eq_bot`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_eq_iSup_modeBlockOp`,
  `Papers.«arxiv-2602.13734».hardyOpNonpos_adjoint_eq_neg_hardyOpPos`,
  `Papers.«arxiv-2602.13734».norm_hardyOpNonpos_eq_norm_hardyOpPos`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_eq_iSup_hardyOpPos`:
  Parseval completeness, block norm reduction, adjoint duality, and reduction to
  $\sup_{m \ge 1} \|T_m\|$.

## Source correspondence

* `main.tex` (`arXiv:2602.13734`), Section 2:
  `\label{lem:mode-action}`, `\label{lem:hardy-m}`, `\label{thm:norm-annulus}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Real Topology ComplexConjugate

namespace Papers.arxiv_2602_13734

/-! ### Part 1: Polar Integration & Angular Cauchy Kernel Integrals -/

private lemma polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simpa using TauCeti.add_polarCoord_symm_eq_circleMap 0 p

private lemma slitPlane_ae_eq_univ : Complex.slitPlane =ᵐ[volume] (univ : Set ℂ) := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' _root_.polarCoord.source = Complex.slitPlane := by
    ext z; simp [Complex.mem_slitPlane_iff, _root_.polarCoord_source]
  rw [← hpre, ae_eq_univ,
    show (Complex.measurableEquivRealProd ⁻¹' _root_.polarCoord.source)ᶜ =
      Complex.measurableEquivRealProd ⁻¹' _root_.polarCoord.sourceᶜ by rfl,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      _root_.polarCoord.open_source.isClosed_compl.measurableSet.nullMeasurableSet]
  exact ae_eq_univ.1 _root_.polarCoord_source_ae_eq_univ

private lemma lintegral_openAnnulus_eq_polar {r R : ℝ} (hr : 0 ≤ r) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in Complex.openAnnulus r R, f z =
      ∫⁻ p in Ioo r R ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (circleMap 0 p.1 p.2) := by
  rw [← lintegral_indicator (Complex.isOpen_openAnnulus r R).measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hEq : EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (Complex.openAnnulus r R).indicator f (Complex.polarCoord.symm p))
      ((Ioo r R ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * f (circleMap 0 p.1 p.2)))
      _root_.polarCoord.target := by
    rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    have hmem : Complex.polarCoord.symm (ρ, φ) ∈ Complex.openAnnulus r R ↔ ρ ∈ Ioo r R := by
      simp [Complex.mem_openAnnulus, abs_of_pos hρ]
    dsimp only
    by_cases hρI : ρ ∈ Ioo r R
    · rw [indicator_of_mem (hmem.2 hρI),
        indicator_of_mem (show (ρ, φ) ∈ Ioo r R ×ˢ Ioo (-Real.pi) Real.pi from ⟨hρI, hφ⟩),
        smul_eq_mul, polarCoord_symm_eq_circleMap]
    · rw [indicator_of_notMem (mt hmem.1 hρI),
        indicator_of_notMem (show (ρ, φ) ∉ Ioo r R ×ˢ Ioo (-Real.pi) Real.pi from fun h ↦ hρI h.1),
        smul_zero]
  rw [setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 2; ext ⟨ρ, φ⟩
  simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr.trans_lt h.1.1, h.2⟩⟩

private lemma ae_polar_of_ae_openAnnulus {r R : ℝ} (hr : 0 ≤ r) {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂volume.restrict (Complex.openAnnulus r R), P z) :
    ∀ᵐ p ∂(volume.restrict (Ioo r R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)),
      P (circleMap 0 p.1 p.2) := by
  rw [ae_restrict_iff' (Complex.isOpen_openAnnulus r R).measurableSet] at hP
  obtain ⟨N, hNP, hNm, hN0⟩ := exists_measurable_superset_of_null hP
  have hzero : ∫⁻ p in Ioo r R ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 p.1 p.2) = 0 := by
    rw [← lintegral_openAnnulus_eq_polar hr (N.indicator fun _ ↦ 1),
      setLIntegral_indicator hNm, setLIntegral_one]
    exact le_antisymm ((measure_mono inter_subset_left).trans hN0.le) bot_le
  have hcm : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by simp only [circleMap]; fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 p.1 p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_const.indicator hNm).comp hcm.measurable)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 hzero,
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hpmem
  have hind0 : N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 p.1 p.2) = 0 :=
    (mul_eq_zero.1 hp).resolve_left (ENNReal.ofReal_pos.2 (hr.trans_lt hpmem.1.1)).ne'
  by_contra hnotP
  have hmemA : circleMap 0 p.1 p.2 ∈ Complex.openAnnulus r R := by
    rw [Complex.mem_openAnnulus, norm_circleMap_zero, abs_of_pos (hr.trans_lt hpmem.1.1)]
    exact hpmem.1
  have hmemN : circleMap 0 p.1 p.2 ∈ N := hNP fun h ↦ hnotP (h hmemA)
  simp [hmemN] at hind0

private lemma ae_openAnnulus_of_ae_radial {r R : ℝ} (hr : 0 ≤ r) {P : ℝ → Prop}
    (hP : ∀ᵐ ρ ∂volume.restrict (Ioo r R), P ρ) :
    ∀ᵐ z ∂volume.restrict (Complex.openAnnulus r R), P ‖z‖ := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hP
  obtain ⟨N, hNP, hNm, hN0⟩ := exists_measurable_superset_of_null hP
  have hpre : MeasurableSet ((fun z : ℂ ↦ ‖z‖) ⁻¹' N) := hNm.preimage continuous_norm.measurable
  have hzero : volume (((fun z : ℂ ↦ ‖z‖) ⁻¹' N) ∩ Complex.openAnnulus r R) = 0 := by
    rw [← setLIntegral_one, ← setLIntegral_indicator hpre, lintegral_openAnnulus_eq_polar hr,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hnotN : ∀ᵐ ρ ∂volume.restrict (Ioo r R), ρ ∉ N :=
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hN0)
    have hae0 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
        ((fun z : ℂ ↦ ‖z‖) ⁻¹' N).indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 p.1 p.2))
        =ᵐ[(volume.restrict (Ioo r R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))]
        fun _ ↦ 0 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (hnotN.and (ae_restrict_mem measurableSet_Ioo))] with p ⟨hpN, hmem⟩
      simp [norm_circleMap_zero, abs_of_pos (hr.trans_lt hmem.1), hpN]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  have hnot : ∀ᵐ z ∂volume.restrict (Complex.openAnnulus r R), ‖z‖ ∉ N := by
    rw [ae_restrict_iff' (Complex.isOpen_openAnnulus r R).measurableSet, ae_iff]
    have hset : {z : ℂ | ¬ (z ∈ Complex.openAnnulus r R → ‖z‖ ∉ N)} =
        ((fun z : ℂ ↦ ‖z‖) ⁻¹' N) ∩ Complex.openAnnulus r R := by ext z; simp; tauto
    rwa [hset]
  filter_upwards [ae_restrict_mem (Complex.isOpen_openAnnulus r R).measurableSet, hnot] with z hz hn
  by_contra hnotP
  exact hn (hNP fun h ↦ hnotP (h hz))

/-- Polar integration over the open circular annulus `Complex.openAnnulus r R`. -/
theorem integral_openAnnulus_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) {f : ℂ → E}
    (hf : IntegrableOn f (Complex.openAnnulus r R)) :
    ∫ z in Complex.openAnnulus r R, f z =
      ∫ ρ in Ioo r R, ρ • ∫ φ in (-Real.pi)..Real.pi, f (circleMap 0 ρ φ) := by
  have h0R : 0 < R := hr.trans_lt hR
  rw [← integral_indicator (Complex.isOpen_openAnnulus r R).measurableSet,
    ((integrable_indicator_iff (Complex.isOpen_openAnnulus r R).measurableSet).2
      hf).integral_eq_integral_circleMap 0]
  have hEq : EqOn
      (fun ρ : ℝ ↦ ρ • ∫ φ in (-Real.pi)..Real.pi,
        (Complex.openAnnulus r R).indicator f (circleMap 0 ρ φ))
      ((Ioo r R).indicator (fun ρ : ℝ ↦ ρ • ∫ φ in (-Real.pi)..Real.pi, f (circleMap 0 ρ φ)))
      (Ioi 0) := by
    intro ρ hρ; dsimp only
    by_cases hρI : ρ ∈ Ioo r R
    · rw [indicator_of_mem hρI]; congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ indicator_of_mem ?_ f
      rwa [Complex.mem_openAnnulus, norm_circleMap_zero, abs_of_pos hρ]
    · rw [indicator_of_notMem hρI]
      have h0 : ∀ φ, (Complex.openAnnulus r R).indicator f (circleMap 0 ρ φ) = 0 := fun φ ↦
        indicator_of_notMem (by rwa [Complex.mem_openAnnulus, norm_circleMap_zero, abs_of_pos hρ]) f
      simp only [h0, intervalIntegral.integral_zero, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioo]
  congr 2; ext ρ
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨show 0 < ρ by linarith [h.1, hr, h0R], h⟩⟩

/-- Exact angular integral of the integer complex exponential $e^{ik\phi}$ over $[-\pi, \pi]$. -/
theorem integral_neg_pi_pi_exp_int_mul_I (k : ℤ) :
    ∫ φ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]; push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hkI : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun φ ↦ ((k : ℂ) * Complex.I)⁻¹ * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)
    have hderiv : ∀ φ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)) φ := fun φ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℂ) * (x : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) φ := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((k : ℂ) * Complex.I))
      convert (h1.cexp.const_mul ((k : ℂ) * Complex.I)⁻¹) using 1
      field_simp [hkI]
    have hc : Continuous (fun φ : ℝ ↦ Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
    have hexp : Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show (k : ℂ) * (Real.pi : ℂ) * Complex.I =
            (k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hexp]

private lemma circleMap_zpow_eq (ρ φ : ℝ) (k : ℤ) :
    (circleMap 0 ρ φ) ^ k = (ρ : ℂ) ^ k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) := by
  rw [circleMap, zero_add, mul_zpow, ← Complex.exp_int_mul]; congr 2; ring

private lemma circleMap_sub_ne_zero {ρ ρ₀ θ φ : ℝ} (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    (hne : ρ ≠ ρ₀) : circleMap 0 ρ₀ θ - circleMap 0 ρ φ ≠ 0 := by
  intro h
  have hn := congrArg norm (sub_eq_zero.1 h)
  rw [norm_circleMap_zero, norm_circleMap_zero, abs_of_pos hρ₀, abs_of_pos hρ] at hn
  exact hne hn.symm

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume a b := by
  rw [show (fun x : ℝ ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext x; simp]
  exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).intervalIntegrable a b

/-- Exact angular Cauchy-kernel Fourier integral over $[-\pi, \pi]$ for $\rho \neq \rho_0$. -/
theorem integral_neg_pi_pi_cauchyKernel_mul_exp (m : ℤ) {ρ ρ₀ θ : ℝ}
    (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀) (hne : ρ ≠ ρ₀) :
    ∫ φ in (-Real.pi)..Real.pi,
        (circleMap 0 ρ₀ θ - circleMap 0 ρ φ)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) =
      if 1 ≤ m then
        (if ρ₀ < ρ then
          (-2 * Real.pi : ℂ) * ((ρ₀ : ℂ) ^ (m - 1)) *
            Complex.exp (((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * ((ρ : ℂ) ^ (-m))
        else 0)
      else
        (if ρ < ρ₀ then
          (2 * Real.pi : ℂ) * ((ρ₀ : ℂ) ^ (m - 1)) *
            Complex.exp (((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * ((ρ : ℂ) ^ (-m))
        else 0) := by
  set z : ℂ := circleMap 0 ρ₀ θ
  have hz0 : z ≠ 0 := circleMap_ne_center hρ₀.ne'
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hbase : ∫ φ in (-Real.pi)..Real.pi, (z - circleMap 0 ρ φ)⁻¹ =
      if ρ < ρ₀ then (2 * Real.pi : ℂ) / z else 0 := by
    have hne' : ‖z‖ ≠ ρ := by rw [norm_circleMap_zero, abs_of_pos hρ₀]; exact hne.symm
    simpa [z, norm_circleMap_zero, abs_of_pos hρ₀] using
      TauCeti.integral_neg_pi_pi_circleMap_sub_inv hρ hne'
  have hint_ker : IntervalIntegrable (fun φ : ℝ ↦ (z - circleMap 0 ρ φ)⁻¹)
      volume (-Real.pi) Real.pi :=
    ((continuous_const.sub (continuous_circleMap 0 ρ)).inv₀ fun φ ↦
      circleMap_sub_ne_zero hρ hρ₀ hne).intervalIntegrable _ _
  have hfactor : ∀ φ : ℝ,
      (z - circleMap 0 ρ φ)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) =
        (ρ : ℂ) ^ (-m) * ((z - circleMap 0 ρ φ)⁻¹ * (circleMap 0 ρ φ) ^ m) := fun φ ↦ by
    have h1 : (ρ : ℂ) ^ (-m) * (ρ : ℂ) ^ m = 1 := by
      rw [← zpow_add₀ hρc, neg_add_cancel, zpow_zero]
    rw [circleMap_zpow_eq]
    calc (z - circleMap 0 ρ φ)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)
        = (ρ : ℂ) ^ (-m) * (ρ : ℂ) ^ m *
            ((z - circleMap 0 ρ φ)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) := by
          rw [h1, one_mul]
      _ = _ := by ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul]
  have hzpow_m1 : z ^ (m - 1) =
      (ρ₀ : ℂ) ^ (m - 1) * Complex.exp (((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
    circleMap_zpow_eq ρ₀ θ (m - 1)
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte]
    set n : ℕ := m.toNat
    have hn_eq : (n : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have halg : ∀ φ : ℝ,
        (z - circleMap 0 ρ φ)⁻¹ * (circleMap 0 ρ φ) ^ m =
          z ^ n * (z - circleMap 0 ρ φ)⁻¹ -
            ∑ k ∈ Finset.range n, (circleMap 0 ρ φ) ^ k * z ^ (n - 1 - k) := fun φ ↦ by
      rw [← hn_eq, zpow_natCast]
      have hne_zw : z - circleMap 0 ρ φ ≠ 0 := circleMap_sub_ne_zero hρ hρ₀ hne
      apply mul_left_cancel₀ hne_zw
      rw [← mul_assoc, mul_inv_cancel₀ hne_zw, one_mul, mul_sub,
        show (z - circleMap 0 ρ φ) * (z ^ n * (z - circleMap 0 ρ φ)⁻¹) = z ^ n by
          field_simp [hne_zw],
        show (z - circleMap 0 ρ φ) * ∑ k ∈ Finset.range n, (circleMap 0 ρ φ) ^ k * z ^ (n - 1 - k) =
          -(circleMap 0 ρ φ ^ n - z ^ n) by rw [← geom_sum₂_mul (circleMap 0 ρ φ) z n]; ring]
      ring
    simp_rw [halg]
    have hcont_t : ∀ k : ℕ, Continuous (fun φ : ℝ ↦ (circleMap 0 ρ φ) ^ k * z ^ (n - 1 - k)) :=
      fun k ↦ ((continuous_circleMap 0 ρ).pow k).mul continuous_const
    rw [intervalIntegral.integral_sub (hint_ker.const_mul _)
        (intervalIntegrable_finset_sum_fun (Finset.range n) fun k _ ↦ hcont_t k),
      intervalIntegral.integral_const_mul, hbase,
      intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_t k).intervalIntegrable _ _]
    have hsum_val : ∑ k ∈ Finset.range n,
        ∫ φ in (-Real.pi)..Real.pi, (circleMap 0 ρ φ) ^ k * z ^ (n - 1 - k) =
        (2 * Real.pi : ℂ) * z ^ (n - 1) := by
      have hterm : ∀ k ∈ Finset.range n,
          ∫ φ in (-Real.pi)..Real.pi, (circleMap 0 ρ φ) ^ k * z ^ (n - 1 - k) =
            if k = 0 then (2 * Real.pi : ℂ) * z ^ (n - 1) else 0 := fun k _ ↦ by
        simp_rw [show ∀ φ : ℝ, (circleMap 0 ρ φ) ^ k * z ^ (n - 1 - k) =
            ((ρ : ℂ) ^ k * z ^ (n - 1 - k)) *
              Complex.exp (((k : ℤ) : ℂ) * (φ : ℂ) * Complex.I) from fun φ ↦ by
          have hc := circleMap_zpow_eq ρ φ (k : ℤ)
          rw [zpow_natCast, zpow_natCast] at hc; rw [hc]; ring]
        rw [intervalIntegral.integral_const_mul, integral_neg_pi_pi_exp_int_mul_I]
        by_cases hk : k = 0 <;> simp [hk, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range n) 0]
      simp [Finset.mem_range.2 (by omega : 0 < n)]
    rw [hsum_val]
    have hzn : z ^ n / z = z ^ (m - 1) := by
      rw [div_eq_mul_inv, ← zpow_natCast, hn_eq, ← zpow_neg_one, ← zpow_add₀ hz0, sub_eq_add_neg]
    have hzm1 : z ^ (n - 1) = z ^ (m - 1) := by rw [← zpow_natCast]; congr 1; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, not_lt.2 hlt.le, ↓reduceIte]
      rw [mul_div_left_comm, hzn, hzm1, sub_self, mul_zero]
    · simp only [hgt, not_lt.2 hgt.le, ↓reduceIte, mul_zero, zero_sub, hzm1, hzpow_m1]; ring
  · simp only [hm, ↓reduceIte]
    set n : ℕ := (-m).toNat
    have hn_eq : m = -(n : ℤ) := by omega
    have halg : ∀ φ : ℝ,
        (z - circleMap 0 ρ φ)⁻¹ * (circleMap 0 ρ φ) ^ m =
          z ^ m * (z - circleMap 0 ρ φ)⁻¹ +
            ∑ k ∈ Finset.range n,
              z ^ (-((n - k : ℕ) : ℤ)) * (circleMap 0 ρ φ) ^ (-((k + 1 : ℕ) : ℤ)) := fun φ ↦ by
      have hne_zw : z - circleMap 0 ρ φ ≠ 0 := circleMap_sub_ne_zero hρ hρ₀ hne
      have hw0 : circleMap 0 ρ φ ≠ 0 := circleMap_ne_center hρ.ne'
      apply mul_left_cancel₀ hne_zw
      rw [← mul_assoc, mul_inv_cancel₀ hne_zw, one_mul, mul_add,
        show (z - circleMap 0 ρ φ) * (z ^ m * (z - circleMap 0 ρ φ)⁻¹) = z ^ m by
          field_simp [hne_zw],
        Finset.mul_sum]
      let a : ℕ → ℂ := fun k ↦ z ^ (-((n - k : ℕ) : ℤ)) * (circleMap 0 ρ φ) ^ (-(k : ℤ))
      have hstep : ∀ k ∈ Finset.range n,
          (z - circleMap 0 ρ φ) *
            (z ^ (-((n - k : ℕ) : ℤ)) * (circleMap 0 ρ φ) ^ (-((k + 1 : ℕ) : ℤ))) =
          a (k + 1) - a k := fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.1 hk
        simp only [a, sub_mul]; congr 1
        · rw [← mul_assoc, ← zpow_one_add₀ hz0,
            show (1 : ℤ) + -((n - k : ℕ) : ℤ) = -((n - (k + 1) : ℕ) : ℤ) by omega]
        · rw [mul_left_comm, ← zpow_one_add₀ hw0,
            show (1 : ℤ) + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega]
      rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub a n]
      simp [a, hn_eq]
    simp_rw [halg]
    have hcont_t : ∀ k : ℕ, Continuous (fun φ : ℝ ↦
        z ^ (-((n - k : ℕ) : ℤ)) * (circleMap 0 ρ φ) ^ (-((k + 1 : ℕ) : ℤ))) := fun k ↦
      continuous_const.mul ((continuous_circleMap 0 ρ).zpow₀ _ fun _ ↦
        Or.inl (circleMap_ne_center hρ.ne'))
    rw [intervalIntegral.integral_add (hint_ker.const_mul _)
        (intervalIntegrable_finset_sum_fun (Finset.range n) fun k _ ↦ hcont_t k),
      intervalIntegral.integral_const_mul, hbase,
      intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_t k).intervalIntegrable _ _]
    have hsum0 : ∑ k ∈ Finset.range n,
        ∫ φ in (-Real.pi)..Real.pi,
          z ^ (-((n - k : ℕ) : ℤ)) * (circleMap 0 ρ φ) ^ (-((k + 1 : ℕ) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        let j : ℤ := -((k + 1 : ℕ) : ℤ)
        simp_rw [show ∀ φ : ℝ,
            z ^ (-((n - k : ℕ) : ℤ)) * (circleMap 0 ρ φ) ^ (-((k + 1 : ℕ) : ℤ)) =
              (z ^ (-((n - k : ℕ) : ℤ)) * (ρ : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) *
                Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I) from
          fun φ ↦ by rw [circleMap_zpow_eq ρ φ, ← mul_assoc]]
        rw [intervalIntegral.integral_const_mul, integral_neg_pi_pi_exp_int_mul_I j]
        simp [show j ≠ 0 by omega]
    rw [hsum0, add_zero]
    split_ifs with hlt
    · have hzm : z ^ m * z⁻¹ = z ^ (m - 1) := by
        rw [← zpow_neg_one, ← zpow_add₀ hz0, sub_eq_add_neg]
      rw [div_eq_mul_inv,
        show (ρ : ℂ) ^ (-m) * (z ^ m * ((2 * Real.pi : ℂ) * z⁻¹)) =
          (2 * Real.pi : ℂ) * (z ^ m * z⁻¹) * (ρ : ℂ) ^ (-m) by ring,
        hzm, hzpow_m1]; ring
    · simp

/-! ### Part 2: Angular Fourier Modes & Lemma `lem:mode-action` -/

/-- The $m$-th angular Fourier mode $z \mapsto g(|z|) e^{im \arg z}$ associated with a radial
profile `g : ℝ → ℂ`. -/
def modeFun (m : ℤ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  g ‖z‖ * Complex.exp ((m : ℂ) * (Complex.arg z : ℂ) * Complex.I)

/-- Unfolding formula for `modeFun`. -/
lemma modeFun_def (m : ℤ) (g : ℝ → ℂ) (z : ℂ) :
    modeFun m g z = g ‖z‖ * Complex.exp ((m : ℂ) * (Complex.arg z : ℂ) * Complex.I) := by rfl

/-- Evaluation of `modeFun` on `circleMap 0 ρ φ` for `ρ > 0` and `φ ∈ (-π, π)`. -/
lemma modeFun_circleMap (m : ℤ) (g : ℝ → ℂ) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    modeFun m g (circleMap 0 ρ φ) = g ρ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) := by
  rw [modeFun_def, norm_circleMap_zero, abs_of_pos hρ]
  have hcm : circleMap 0 ρ φ = (ρ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by
    rw [circleMap, zero_add, Complex.exp_mul_I]
  rw [hcm, Complex.arg_mul_cos_add_sin_mul_I hρ ⟨hφ.1, hφ.2.le⟩]

private lemma norm_modeFun (m : ℤ) (g : ℝ → ℂ) (z : ℂ) : ‖modeFun m g z‖ = ‖g ‖z‖‖ := by
  rw [modeFun_def, norm_mul,
    show (m : ℂ) * (Complex.arg z : ℂ) * Complex.I =
      (((m : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma lintegral_enorm_modeFun_sq {r R : ℝ} (hr : 0 < r) (m : ℤ)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioo r R))) :
    ∫⁻ z in Complex.openAnnulus r R, ‖modeFun m g z‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ, ‖g ρ‖ₑ ^ (2 : ℝ) ∂radialMeasure r R := by
  simp_rw [← ofReal_norm, norm_modeFun, ofReal_norm]
  rw [lintegral_openAnnulus_eq_polar hr.le, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_prod : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * ‖g (‖circleMap 0 p.1 p.2‖)‖ₑ ^ (2 : ℝ))
      ((volume.restrict (Ioo r R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    refine ((ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.mul
      (hg.comp_fst.eNorm.pow_const (2 : ℝ))).congr ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [norm_circleMap_zero, abs_of_pos (hr.trans hp.1.1)]; rfl
  rw [lintegral_prod _ hmeas_prod]
  have hinner : ∀ ρ ∈ Ioo r R,
      ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * ‖g (‖circleMap 0 ρ φ‖)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal ρ * ‖g ρ‖ₑ ^ (2 : ℝ)) := fun ρ hρ ↦ by
    simp_rw [norm_circleMap_zero, abs_of_pos (hr.trans hρ.1), setLIntegral_const, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radialMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ ENNReal.measurable_ofReal.aemeasurable
      (hg.eNorm.pow_const (2 : ℝ))]
  rfl

/-- Square integrability of `modeFun m g` on `Complex.openAnnulus r R` for
`g ∈ L²((r, R), ρ dρ)`. -/
theorem memLp_modeFun {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (radialMeasure r R)) :
    MemLp (modeFun m g) 2 (volume.restrict (Complex.openAnnulus r R)) := by
  have hR_pos : 0 < R := hr.trans hR
  have hg' : MemLp g 2 (volume.restrict (Ioo r R)) := (memLp_two_radialMeasure_iff hr).1 hg
  obtain ⟨g', hg'm, hgg'⟩ := hg'.aestronglyMeasurable
  have hmeas_exp : AEStronglyMeasurable
      (fun z : ℂ ↦ Complex.exp ((m : ℂ) * (Complex.arg z : ℂ) * Complex.I))
      (volume.restrict (Complex.openAnnulus r R)) := by
    have hcont : ContinuousOn
        (fun z : ℂ ↦ Complex.exp ((m : ℂ) * (Complex.arg z : ℂ) * Complex.I))
        Complex.slitPlane :=
      Complex.continuous_exp.comp_continuousOn <|
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn fun z hz ↦
          (Complex.continuousAt_arg hz).continuousWithinAt)).mul continuousOn_const
    have hm1 := hcont.aestronglyMeasurable (μ := volume) Complex.isOpen_slitPlane.measurableSet
    rw [Measure.restrict_congr_set slitPlane_ae_eq_univ, Measure.restrict_univ] at hm1
    exact hm1.restrict
  have hmeas : AEStronglyMeasurable (modeFun m g) (volume.restrict (Complex.openAnnulus r R)) :=
    AEStronglyMeasurable.mul ⟨fun z ↦ g' ‖z‖, hg'm.comp_measurable continuous_norm.measurable,
      ae_openAnnulus_of_ae_radial (by linarith [hR_pos, hr]) hgg'⟩ hmeas_exp
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num),
    lintegral_enorm_modeFun_sq hr m hg'.aestronglyMeasurable]
  have hlt := hg.eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hlt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

/-- The unnormalized $m$-th angular mode $g(\rho) e^{im\theta}$ in `AnnulusL2 r R`. -/
def modeProfile (r R : ℝ) (hr : 0 < r) (hR : r < R) (m : ℤ) (g : RadialL2 r R) :
    AnnulusL2 r R :=
  (memLp_modeFun hr hR m (Lp.memLp g)).toLp (modeFun m g)

/-- Almost everywhere evaluation of `modeProfile`. -/
theorem modeProfile_coeFn_ae {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) (g : RadialL2 r R) :
    (modeProfile r R hr hR m g : ℂ → ℂ) =ᵐ[volume.restrict (Complex.openAnnulus r R)]
      modeFun m g :=
  (memLp_modeFun hr hR m (Lp.memLp g)).coeFn_toLp

/-- Exact $L^2$ norm of `modeProfile`: `‖modeProfile m g‖ = √(2π) * ‖g‖`. -/
theorem norm_modeProfile {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) (g : RadialL2 r R) :
    ‖modeProfile r R hr hR m g‖ = Real.sqrt (2 * Real.pi) * ‖g‖ := by
  rw [modeProfile, Lp.norm_toLp, Lp.norm_def]
  have hg := Lp.memLp g
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
      (memLp_modeFun hr hR m hg).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div,
    lintegral_enorm_modeFun_sq hr m ((memLp_two_radialMeasure_iff hr).1 hg).aestronglyMeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul,
    ENNReal.ofReal_rpow_of_pos Real.two_pi_pos,
    ENNReal.toReal_ofReal (by positivity), ← one_div, ← Real.sqrt_eq_rpow]
  congr 1
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div]

/-- Exact squared $L^2$ norm of `modeProfile`: `‖modeProfile m g‖ ^ 2 = 2π * ‖g‖ ^ 2`. -/
theorem norm_sq_modeProfile {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) (g : RadialL2 r R) :
    ‖modeProfile r R hr hR m g‖ ^ 2 = 2 * Real.pi * ‖g‖ ^ 2 := by
  rw [norm_modeProfile, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]

/-- Additivity of `modeProfile`. -/
theorem modeProfile_add {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) (g h : RadialL2 r R) :
    modeProfile r R hr hR m (g + h) =
      modeProfile r R hr hR m g + modeProfile r R hr hR m h := by
  apply Lp.ext
  filter_upwards [modeProfile_coeFn_ae hr hR m (g + h),
    Lp.coeFn_add (modeProfile r R hr hR m g) (modeProfile r R hr hR m h),
    modeProfile_coeFn_ae hr hR m g, modeProfile_coeFn_ae hr hR m h,
    ae_openAnnulus_of_ae_radial hr.le ((ae_radialMeasure_iff hr.le).1 (Lp.coeFn_add g h))] with
      z hgh hp hg hh hsum
  rw [hgh, hp, Pi.add_apply, hg, hh, modeFun_def, modeFun_def, modeFun_def, hsum, Pi.add_apply,
    add_mul]

/-- Scalar homogeneity of `modeProfile`. -/
theorem modeProfile_smul {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) (c : ℂ) (g : RadialL2 r R) :
    modeProfile r R hr hR m (c • g) = c • modeProfile r R hr hR m g := by
  apply Lp.ext
  filter_upwards [modeProfile_coeFn_ae hr hR m (c • g),
    Lp.coeFn_smul c (modeProfile r R hr hR m g), modeProfile_coeFn_ae hr hR m g,
    ae_openAnnulus_of_ae_radial hr.le ((ae_radialMeasure_iff hr.le).1 (Lp.coeFn_smul c g))] with
      z hcg hp hg hsmz
  rw [hcg, hp, Pi.smul_apply, hg, modeFun_def, modeFun_def, hsmz, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- Normalized isometric embedding of `RadialL2 r R` into the $m$-th angular Fourier sector of
`AnnulusL2 r R`. -/
def modeEmbed (r R : ℝ) (hr : 0 < r) (hR : r < R) (m : ℤ) :
    RadialL2 r R →ₗᵢ[ℂ] AnnulusL2 r R where
  toFun g := (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • modeProfile r R hr hR m g
  map_add' g h := by rw [modeProfile_add, smul_add]
  map_smul' c g := by rw [RingHom.id_apply, modeProfile_smul, smul_comm]
  norm_map' g := by
    change ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • modeProfile r R hr hR m g‖ = ‖g‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_modeProfile,
      inv_mul_cancel_left₀ (Real.sqrt_pos.2 Real.two_pi_pos).ne']

/-- Relation between `modeEmbed` and `modeProfile`. -/
theorem modeEmbed_eq_smul_modeProfile {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ)
    (g : RadialL2 r R) :
    modeEmbed r R hr hR m g =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • modeProfile r R hr hR m g := by rfl

/-- Distinct angular Fourier modes are orthogonal in `AnnulusL2 r R`. -/
theorem modeEmbed_orthogonal {r R : ℝ} (hr : 0 < r) (hR : r < R) {m n : ℤ}
    (hmn : m ≠ n) (g h : RadialL2 r R) :
    ⟪modeEmbed r R hr hR m g, modeEmbed r R hr hR n h⟫_ℂ = 0 := by
  rw [modeEmbed_eq_smul_modeProfile, modeEmbed_eq_smul_modeProfile,
    inner_smul_left, inner_smul_right]
  suffices h0 : ⟪modeProfile r R hr hR m g, modeProfile r R hr hR n h⟫_ℂ = 0 by
    rw [h0, mul_zero, mul_zero]
  rw [L2.inner_def]
  have hae : (fun z : ℂ ↦ ⟪(modeProfile r R hr hR m g : ℂ → ℂ) z,
      (modeProfile r R hr hR n h : ℂ → ℂ) z⟫_ℂ)
      =ᵐ[volume.restrict (Complex.openAnnulus r R)]
      fun z : ℂ ↦ conj (modeFun m g z) * modeFun n h z := by
    filter_upwards [modeProfile_coeFn_ae hr hR m g, modeProfile_coeFn_ae hr hR n h] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply']
  rw [integral_congr_ae hae, integral_openAnnulus_eq_polar hr.le hR
    ((L2.integrable_inner (modeProfile r R hr hR m g) (modeProfile r R hr hR n h)).congr hae)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
  have hcongr : ∫ φ in (-Real.pi)..Real.pi,
      conj (modeFun m g (circleMap 0 ρ φ)) * modeFun n h (circleMap 0 ρ φ) =
      ∫ φ in (-Real.pi)..Real.pi,
        (conj (g ρ) * h ρ) * Complex.exp (((n - m : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos]) fun φ hφ ↦ ?_
    rw [modeFun_circleMap m g (hr.trans hρ.1) hφ, modeFun_circleMap n h (hr.trans hρ.1) hφ,
      map_mul, ← Complex.exp_conj,
      show conj ((m : ℂ) * (φ : ℂ) * Complex.I) = (-m : ℂ) * (φ : ℂ) * Complex.I by
        simp [mul_assoc],
      mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_neg_pi_pi_exp_int_mul_I]
  simp [sub_ne_zero.2 hmn.symm]

/-- The radial block operator on `RadialL2 r R` for angular mode `m : ℤ`: `hardyOpPos` for
`m ≥ 1` and `hardyOpNonpos` for `m ≤ 0`. -/
def modeBlockOp (r R : ℝ) (hr : 0 < r) (hR : r < R) (m : ℤ) :
    RadialL2 r R →L[ℂ] RadialL2 r R :=
  if 1 ≤ m then hardyOpPos r R hr hR m.toNat else hardyOpNonpos r R hr hR m

/-- Unfolding formula for `modeBlockOp`. -/
lemma modeBlockOp_def (r R : ℝ) (hr : 0 < r) (hR : r < R) (m : ℤ) :
    modeBlockOp r R hr hR m =
      if 1 ≤ m then hardyOpPos r R hr hR m.toNat else hardyOpNonpos r R hr hR m := by rfl

/-- Specialization of `modeBlockOp` for positive modes `m ≥ 1`. -/
theorem modeBlockOp_of_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℤ} (hm : 1 ≤ m) :
    modeBlockOp r R hr hR m = hardyOpPos r R hr hR m.toNat := by simp [modeBlockOp_def, hm]

/-- Specialization of `modeBlockOp` for nonpositive modes `m ≤ 0`. -/
theorem modeBlockOp_of_nonpos {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℤ} (hm : m ≤ 0) :
    modeBlockOp r R hr hR m = hardyOpNonpos r R hr hR m := by
  simp [modeBlockOp_def, show ¬ 1 ≤ m by omega]

private lemma cauchyTransform_modeFun_polar {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ)
    {g : ℝ → ℂ} {z : ℂ} (hint : IntegrableOn (fun w ↦ (z - w)⁻¹ * modeFun m g w)
      (Complex.openAnnulus r R)) :
    TauCeti.cauchyTransform ((Complex.openAnnulus r R).indicator (modeFun m g)) z =
      (Real.pi : ℂ)⁻¹ * ∫ ρ in Ioo r R, ρ • (g ρ * ∫ φ in (-Real.pi)..Real.pi,
        (circleMap 0 ‖z‖ (Complex.arg z) - circleMap 0 ρ φ)⁻¹ *
          Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) := by
  have hz_eq : z = circleMap 0 ‖z‖ (Complex.arg z) := by
    rw [circleMap, zero_add, Complex.exp_mul_I]; exact (Complex.norm_mul_cos_add_sin_mul_I z).symm
  simp only [TauCeti.cauchyTransform_apply, smul_eq_mul]
  rw [show ∫ w : ℂ, (z - w)⁻¹ * (Complex.openAnnulus r R).indicator (modeFun m g) w =
      ∫ w in Complex.openAnnulus r R, (z - w)⁻¹ * modeFun m g w by
    rw [← integral_indicator (Complex.isOpen_openAnnulus r R).measurableSet]
    congr 1; ext w; by_cases hw : w ∈ Complex.openAnnulus r R <;> simp [hw],
    integral_openAnnulus_eq_polar hr.le hR hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos]) fun φ hφ ↦ ?_
  rw [← hz_eq, modeFun_circleMap m g (hr.trans hρ.1) hφ]; ring

/-- Pointwise evaluation of the planar Cauchy transform on a positive angular Fourier mode
`m ≥ 1` (`\label{lem:mode-action}`). -/
theorem cauchyTransform_modeFun_eq_pos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : 1 ≤ m) {g : ℝ → ℂ} {z : ℂ} (hz : z ∈ Complex.openAnnulus r R)
    (hint : IntegrableOn (fun w ↦ (z - w)⁻¹ * modeFun m g w) (Complex.openAnnulus r R)) :
    TauCeti.cauchyTransform ((Complex.openAnnulus r R).indicator (modeFun m g)) z =
      modeFun (m - 1) (hardyFunPos R m.toNat g) z := by
  rw [cauchyTransform_modeFun_polar hr hR m hint]
  set ρ₀ : ℝ := ‖z‖; set θ : ℝ := Complex.arg z
  have hρ₀ : 0 < ρ₀ := hr.trans hz.1
  have hmn : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hm1 : ((m.toNat - 1 : ℕ) : ℤ) = m - 1 := by omega
  have hne_ae : ∀ᵐ ρ : ℝ, ρ ≠ ρ₀ := by rw [ae_iff]; simp
  have hrad_ae : (fun ρ : ℝ ↦ ρ • (g ρ * ∫ φ in (-Real.pi)..Real.pi,
        (circleMap 0 ρ₀ θ - circleMap 0 ρ φ)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)))
      =ᵐ[volume.restrict (Ioo r R)]
      (Ioi ρ₀).indicator (fun ρ : ℝ ↦
        ((Real.pi : ℂ) * (-2 : ℂ) * ((ρ₀ : ℂ) ^ (m.toNat - 1)) *
          Complex.exp (((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
            (g ρ * (ρ : ℂ) ^ (1 - (m.toNat : ℤ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne_ae] with ρ hρ hne
    rw [integral_neg_pi_pi_cauchyKernel_mul_exp m (hr.trans hρ.1) hρ₀ hne, ite_eq_left hm]
    by_cases hlt : ρ₀ < ρ
    · rw [ite_eq_left hlt, indicator_of_mem hlt, Complex.real_smul,
        show (ρ₀ : ℂ) ^ (m - 1) = (ρ₀ : ℂ) ^ (m.toNat - 1) by rw [← hm1, zpow_natCast],
        ← show (ρ : ℂ) * (ρ : ℂ) ^ (-m) = (ρ : ℂ) ^ (1 - (m.toNat : ℤ)) by
          rw [← zpow_one_add₀ (Complex.ofReal_ne_zero.2 (hr.trans hρ.1).ne'), hmn, sub_eq_add_neg]]
      ring
    · rw [ite_eq_right hlt, indicator_of_notMem hlt, mul_zero, smul_zero]
  rw [integral_congr_ae hrad_ae, setIntegral_indicator measurableSet_Ioi,
    show Ioo r R ∩ Ioi ρ₀ = Ioo ρ₀ R by
      ext ρ; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hz.1.trans h1, h2⟩, h1⟩⟩,
    integral_const_mul, modeFun_def, hardyFunPos_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  dsimp only [ρ₀, θ]; field_simp [hpi]

/-- Pointwise evaluation of the planar Cauchy transform on a nonpositive angular Fourier mode
`m ≤ 0` (`\label{lem:mode-action}`). -/
theorem cauchyTransform_modeFun_eq_nonpos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : m ≤ 0) {g : ℝ → ℂ} {z : ℂ} (hz : z ∈ Complex.openAnnulus r R)
    (hint : IntegrableOn (fun w ↦ (z - w)⁻¹ * modeFun m g w) (Complex.openAnnulus r R)) :
    TauCeti.cauchyTransform ((Complex.openAnnulus r R).indicator (modeFun m g)) z =
      modeFun (m - 1) (hardyFunNonpos r m g) z := by
  rw [cauchyTransform_modeFun_polar hr hR m hint]
  set ρ₀ : ℝ := ‖z‖; set θ : ℝ := Complex.arg z
  have hρ₀ : 0 < ρ₀ := hr.trans hz.1
  have hne_ae : ∀ᵐ ρ : ℝ, ρ ≠ ρ₀ := by rw [ae_iff]; simp
  have hrad_ae : (fun ρ : ℝ ↦ ρ • (g ρ * ∫ φ in (-Real.pi)..Real.pi,
        (circleMap 0 ρ₀ θ - circleMap 0 ρ φ)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)))
      =ᵐ[volume.restrict (Ioo r R)]
      (Iio ρ₀).indicator (fun ρ : ℝ ↦
        ((Real.pi : ℂ) * (2 : ℂ) * ((ρ₀ : ℂ) ^ (m - 1)) *
          Complex.exp (((m - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
            (g ρ * (ρ : ℂ) ^ (1 - m))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne_ae] with ρ hρ hne
    rw [integral_neg_pi_pi_cauchyKernel_mul_exp m (hr.trans hρ.1) hρ₀ hne,
      ite_eq_right (by omega : ¬ 1 ≤ m)]
    by_cases hlt : ρ < ρ₀
    · rw [ite_eq_left hlt, indicator_of_mem hlt, Complex.real_smul,
        ← show (ρ : ℂ) * (ρ : ℂ) ^ (-m) = (ρ : ℂ) ^ (1 - m) by
          rw [← zpow_one_add₀ (Complex.ofReal_ne_zero.2 (hr.trans hρ.1).ne'), sub_eq_add_neg]]
      ring
    · rw [ite_eq_right hlt, indicator_of_notMem hlt, mul_zero, smul_zero]
  rw [integral_congr_ae hrad_ae, setIntegral_indicator measurableSet_Iio,
    show Ioo r R ∩ Iio ρ₀ = Ioo r ρ₀ by
      ext ρ; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hz.2⟩, h2⟩⟩,
    integral_const_mul, modeFun_def, hardyFunNonpos_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  dsimp only [ρ₀, θ]; field_simp [hpi]

/-- **Lemma `lem:mode-action` in `AnnulusL2`**: the Cauchy transform `annulusCauchyOp` shifts
the $m$-th angular mode to the $(m - 1)$-st mode with radial profile `modeBlockOp m g`. -/
theorem annulusCauchyOp_modeProfile {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (m : ℤ) (g : RadialL2 r R) :
    annulusCauchyOp r R (modeProfile r R hr hR m g) =
      modeProfile r R hr hR (m - 1) (modeBlockOp r R hr hR m g) := by
  apply Lp.ext
  have hca : (annulusCauchyOp r R (modeProfile r R hr hR m g) : ℂ → ℂ)
      =ᵐ[volume.restrict (Complex.openAnnulus r R)]
      fun z ↦ TauCeti.cauchyTransform ((Complex.openAnnulus r R).indicator (modeFun m g)) z := by
    rw [annulusCauchyOp_def, modeProfile]
    exact cauchyTransformL2_toLp_apply_ae _ _ (memLp_modeFun hr hR m (Lp.memLp g))
  have hint := ae_integrableOn_cauchyKernel_mul (Complex.isBounded_openAnnulus r R)
    (memLp_modeFun hr hR m (Lp.memLp g))
  by_cases hm : 1 ≤ m
  · have hblk : (modeBlockOp r R hr hR m g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo r R)]
        hardyFunPos R m.toNat g := by
      rw [modeBlockOp_of_pos hr hR hm]
      exact (ae_radialMeasure_iff hr.le).1 (hardyOpPos_apply_ae hr hR m.toNat g)
    filter_upwards [hca, modeProfile_coeFn_ae hr hR (m - 1) (modeBlockOp r R hr hR m g),
      hint, ae_restrict_mem (Complex.isOpen_openAnnulus r R).measurableSet,
      ae_openAnnulus_of_ae_radial hr.le hblk] with z hz1 hz2 hiz hzmem hbz
    rw [hz1, hz2, cauchyTransform_modeFun_eq_pos hr hR hm hzmem hiz, modeFun_def, modeFun_def, hbz]
  · have hm' : m ≤ 0 := by omega
    have hblk : (modeBlockOp r R hr hR m g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo r R)]
        hardyFunNonpos r m g := by
      rw [modeBlockOp_of_nonpos hr hR hm']
      exact (ae_radialMeasure_iff hr.le).1 (hardyOpNonpos_apply_ae hr hR m g)
    filter_upwards [hca, modeProfile_coeFn_ae hr hR (m - 1) (modeBlockOp r R hr hR m g),
      hint, ae_restrict_mem (Complex.isOpen_openAnnulus r R).measurableSet,
      ae_openAnnulus_of_ae_radial hr.le hblk] with z hz1 hz2 hiz hzmem hbz
    rw [hz1, hz2, cauchyTransform_modeFun_eq_nonpos hr hR hm' hzmem hiz, modeFun_def, modeFun_def,
      hbz]

/-- Action of `annulusCauchyOp` on a positive angular mode `m ≥ 1` via `hardyOpPos`. -/
theorem annulusCauchyOp_modeProfile_pos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : 1 ≤ m) (g : RadialL2 r R) :
    annulusCauchyOp r R (modeProfile r R hr hR m g) =
      modeProfile r R hr hR (m - 1) (hardyOpPos r R hr hR m.toNat g) := by
  rw [annulusCauchyOp_modeProfile hr hR m g, modeBlockOp_of_pos hr hR hm]

/-- Action of `annulusCauchyOp` on a nonpositive angular mode `m ≤ 0` via `hardyOpNonpos`. -/
theorem annulusCauchyOp_modeProfile_nonpos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : m ≤ 0) (g : RadialL2 r R) :
    annulusCauchyOp r R (modeProfile r R hr hR m g) =
      modeProfile r R hr hR (m - 1) (hardyOpNonpos r R hr hR m g) := by
  rw [annulusCauchyOp_modeProfile hr hR m g, modeBlockOp_of_nonpos hr hR hm]

/-- Action of `annulusCauchyOp` on the normalized isometric mode embedding `modeEmbed`. -/
theorem annulusCauchyOp_modeEmbed {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (m : ℤ) (g : RadialL2 r R) :
    annulusCauchyOp r R (modeEmbed r R hr hR m g) =
      modeEmbed r R hr hR (m - 1) (modeBlockOp r R hr hR m g) := by
  rw [modeEmbed_eq_smul_modeProfile, map_smul, annulusCauchyOp_modeProfile,
    ← modeEmbed_eq_smul_modeProfile]

/-- Operator norm of `annulusCauchyOp` restricted to the $m$-th angular Fourier sector. -/
theorem norm_annulusCauchyOp_comp_modeEmbed {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) :
    ‖(annulusCauchyOp r R).comp (modeEmbed r R hr hR m).toContinuousLinearMap‖ =
      ‖modeBlockOp r R hr hR m‖ := by
  have hnorm : ∀ g : RadialL2 r R,
      ‖((annulusCauchyOp r R).comp (modeEmbed r R hr hR m).toContinuousLinearMap) g‖ =
        ‖modeBlockOp r R hr hR m g‖ := fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      annulusCauchyOp_modeEmbed, (modeEmbed r R hr hR (m - 1)).norm_map]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_)
  · rw [hnorm]; exact (modeBlockOp r R hr hR m).le_opNorm g
  · rw [← hnorm]; exact ((annulusCauchyOp r R).comp
      (modeEmbed r R hr hR m).toContinuousLinearMap).le_opNorm g

/-- Operator norm of `annulusCauchyOp` restricted to a positive angular Fourier sector `m ≥ 1`. -/
theorem norm_annulusCauchyOp_comp_modeEmbed_pos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖(annulusCauchyOp r R).comp (modeEmbed r R hr hR (m : ℤ)).toContinuousLinearMap‖ =
      ‖hardyOpPos r R hr hR m‖ := by
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rw [norm_annulusCauchyOp_comp_modeEmbed, modeBlockOp_of_pos hr hR hm1, Int.toNat_natCast]

/-- Operator norm of `annulusCauchyOp` restricted to a nonpositive angular Fourier sector
`m ≤ 0`. -/
theorem norm_annulusCauchyOp_comp_modeEmbed_nonpos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : m ≤ 0) :
    ‖(annulusCauchyOp r R).comp (modeEmbed r R hr hR m).toContinuousLinearMap‖ =
      ‖hardyOpNonpos r R hr hR m‖ := by
  rw [norm_annulusCauchyOp_comp_modeEmbed, modeBlockOp_of_nonpos hr hR hm]

/-! ### Part 3: Parseval Completeness, Operator Norm Reduction & Adjoint Duality -/

private lemma radialFourierCoeff_ae_eq_zero {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (f : AnnulusL2 r R) (m : ℤ) (hprof : ∀ g : RadialL2 r R, ⟪modeProfile r R hr hR m g, f⟫_ℂ = 0) :
    ∀ᵐ ρ ∂volume.restrict (Ioo r R),
      ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp ((-m : ℂ) * (φ : ℂ) * Complex.I) * (f : ℂ → ℂ) (circleMap 0 ρ φ) = 0 := by
  have : IsFiniteMeasure (radialMeasure r R) := isFiniteMeasure_radialMeasure r R
  have : IsFiniteMeasure (volume.restrict (Complex.openAnnulus r R)) :=
    isFiniteMeasure_restrict.2 (Complex.isBounded_openAnnulus r R).measure_lt_top.ne
  have hf1 : IntegrableOn (f : ℂ → ℂ) (Complex.openAnnulus r R) :=
    (Lp.memLp f).integrable one_le_two
  let hm_fun : ℂ → ℂ := fun z ↦
    Complex.exp ((-m : ℂ) * (Complex.arg z : ℂ) * Complex.I) * (f : ℂ → ℂ) z
  have hhm_int : IntegrableOn hm_fun (Complex.openAnnulus r R) :=
    hf1.bdd_mul (c := 1)
      (by rw [show (fun z : ℂ ↦ Complex.exp ((-m : ℂ) * (Complex.arg z : ℂ) * Complex.I)) =
            modeFun (-m) (fun _ ↦ 1) by ext z; simp [modeFun_def]]
          exact (memLp_modeFun hr hR (-m) (memLp_const 1)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [show (-m : ℂ) * (Complex.arg z : ℂ) * Complex.I =
              ((((-m : ℤ) : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ p.1 • (Complex.exp ((-m : ℂ) * (p.2 : ℂ) * Complex.I) *
        (f : ℂ → ℂ) (circleMap 0 p.1 p.2)))
      ((volume.restrict (Ioo r R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have h1 := ((integrable_indicator_iff
      (Complex.isOpen_openAnnulus r R).measurableSet).2 hhm_int).comp_complexPolarCoord_symm
    have h2 := h1.mono_set (show Ioo r R ×ˢ Ioo (-Real.pi) Real.pi ⊆ _root_.polarCoord.target
      from fun ⟨ρ, φ⟩ ⟨hρ, hφ⟩ ↦ ⟨hr.trans hρ.1, hφ⟩)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
    refine h2.congr ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hmem : circleMap 0 p.1 p.2 ∈ Complex.openAnnulus r R := by
      rw [Complex.mem_openAnnulus, norm_circleMap_zero, abs_of_pos (hr.trans hp.1.1)]; exact hp.1
    have hcm : circleMap 0 p.1 p.2 =
        (p.1 : ℂ) * (Complex.cos p.2 + Complex.sin p.2 * Complex.I) := by
      rw [circleMap, zero_add, Complex.exp_mul_I]
    rw [polarCoord_symm_eq_circleMap, indicator_of_mem hmem]
    simp only [hm_fun]
    rw [hcm, Complex.arg_mul_cos_add_sin_mul_I (hr.trans hp.1.1) ⟨hp.2.1, hp.2.2.le⟩, ← hcm]
  have houter_int : Integrable
      (fun ρ : ℝ ↦ ρ • ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp ((-m : ℂ) * (φ : ℂ) * Complex.I) * (f : ℂ → ℂ) (circleMap 0 ρ φ))
      (volume.restrict (Ioo r R)) := by
    refine hprod_int.integral_prod_left.congr (ae_of_all _ fun ρ ↦ ?_)
    dsimp only; rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hzero_set : ∀ E : Set ℝ, MeasurableSet E → volume.restrict (Ioo r R) E < ⊤ →
      ∫ ρ in E, (ρ • ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp ((-m : ℂ) * (φ : ℂ) * Complex.I) *
          (f : ℂ → ℂ) (circleMap 0 ρ φ)) ∂(volume.restrict (Ioo r R)) = 0 := by
    intro E hEm _
    let indE : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
    have hindE : MemLp indE 2 (radialMeasure r R) :=
      MemLp.of_bound (measurable_const.indicator hEm).aestronglyMeasurable 1
        (ae_of_all _ fun ρ ↦ by by_cases hρ : ρ ∈ E <;> simp [indE, hρ])
    let gE : RadialL2 r R := hindE.toLp indE
    have h0 := hprof gE; rw [L2.inner_def] at h0
    have hae_gE : (fun z : ℂ ↦ ⟪(modeProfile r R hr hR m gE : ℂ → ℂ) z, (f : ℂ → ℂ) z⟫_ℂ)
        =ᵐ[volume.restrict (Complex.openAnnulus r R)]
        fun z : ℂ ↦ conj (modeFun m indE z) * (f : ℂ → ℂ) z := by
      filter_upwards [modeProfile_coeFn_ae hr hR m gE,
        ae_openAnnulus_of_ae_radial hr.le ((ae_radialMeasure_iff hr.le).1 hindE.coeFn_toLp)] with
          z hz1 hz2
      rw [hz1, RCLike.inner_apply', modeFun_def, modeFun_def, hz2]
    rw [integral_congr_ae hae_gE, integral_openAnnulus_eq_polar hr.le hR
      ((L2.integrable_inner (modeProfile r R hr hR m gE) f).congr hae_gE)] at h0
    refine Eq.trans ?_ h0
    rw [Measure.restrict_restrict hEm, Set.inter_comm, ← setIntegral_indicator hEm]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    by_cases hρE : ρ ∈ E
    · rw [indicator_of_mem hρE]; congr 1
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos]) fun φ hφ ↦ ?_
      rw [modeFun_circleMap m indE (hr.trans hρ.1) hφ]
      simp [indE, hρE, ← Complex.exp_conj, mul_assoc]
    · rw [indicator_of_notMem hρE,
        show (∫ φ in (-Real.pi)..Real.pi,
            conj (modeFun m indE (circleMap 0 ρ φ)) * (f : ℂ → ℂ) (circleMap 0 ρ φ)) =
          ∫ _ in (-Real.pi)..Real.pi, (0 : ℂ) from
          intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos]) fun φ hφ ↦ by
            rw [modeFun_circleMap m indE (hr.trans hρ.1) hφ]; simp [indE, hρE],
        intervalIntegral.integral_zero, smul_zero]
  filter_upwards [houter_int.ae_eq_zero_of_forall_setIntegral_eq_zero hzero_set,
    ae_restrict_mem measurableSet_Ioo] with ρ hρ0 hρmem
  rw [Pi.zero_apply, Complex.real_smul] at hρ0
  exact (mul_eq_zero.1 hρ0).resolve_left (Complex.ofReal_ne_zero.2 (hr.trans hρmem.1).ne')

private lemma slice_memLp_two_ae {r R : ℝ} (hr : 0 < r) (f : AnnulusL2 r R) :
    ∀ᵐ ρ ∂volume.restrict (Ioo r R),
      MemLp (fun φ : ℝ ↦ (f : ℂ → ℂ) (circleMap 0 ρ φ)) 2
        (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  have hf2 : MemLp (f : ℂ → ℂ) 2 (volume.restrict (Complex.openAnnulus r R)) := Lp.memLp f
  obtain ⟨f', hf'm, hff'⟩ := hf2.aestronglyMeasurable
  have hprod_eq := ae_polar_of_ae_openAnnulus hr.le hff'
  have hprod_meas : ∀ᵐ ρ ∂volume.restrict (Ioo r R),
      AEStronglyMeasurable (fun φ : ℝ ↦ (f : ℂ → ℂ) (circleMap 0 ρ φ))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_eq] with ρ hρ
    exact ⟨fun φ ↦ f' (circleMap 0 ρ φ),
      hf'm.comp_measurable (continuous_circleMap 0 ρ).measurable, hρ⟩
  have hfin_tot : ∫⁻ z in Complex.openAnnulus r R, ‖(f : ℂ → ℂ) z‖ₑ ^ (2 : ℝ) < ⊤ := by
    have h := hf2.eLpNorm_lt_top
    rwa [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div,
      ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h
  rw [lintegral_openAnnulus_eq_polar hr.le, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hfin_tot
  have hc : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by simp only [circleMap]; fun_prop
  have hprod_am : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * ‖(f : ℂ → ℂ) (circleMap 0 p.1 p.2)‖ₑ ^ (2 : ℝ))
      ((volume.restrict (Ioo r R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    refine ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hf'm.measurable.comp hc.measurable).eNorm.pow_const (2 : ℝ))).aemeasurable.congr ?_
    filter_upwards [hprod_eq] with p hp; rw [hp]; rfl
  rw [lintegral_prod _ hprod_am] at hfin_tot
  filter_upwards [hprod_meas,
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hprod_am) hfin_tot.ne,
    ae_restrict_mem measurableSet_Ioo] with ρ hρm hρf hρmem
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, memLp_iff,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hρm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofNat, one_div, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hρf
  have hρpos : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 (hr.trans hρmem.1)).ne'
  exact (ENNReal.mul_lt_top_iff.1 hρf).elim (fun h ↦ h.2)
    (fun h ↦ h.elim (fun h0 ↦ (hρpos h0).elim) (fun h0 ↦ h0 ▸ ENNReal.zero_lt_top))

/-- Completeness of the angular Fourier modes in `AnnulusL2 r R`: any function orthogonal to
every mode `modeEmbed m g` vanishes identically. -/
theorem modeEmbed_orthogonalComplement_eq_bot {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (f : AnnulusL2 r R)
    (hf : ∀ m : ℤ, ∀ g : RadialL2 r R, ⟪modeEmbed r R hr hR m g, f⟫_ℂ = 0) :
    f = 0 := by
  have hprof : ∀ m : ℤ, ∀ g : RadialL2 r R, ⟪modeProfile r R hr hR m g, f⟫_ℂ = 0 := fun m g ↦ by
    have h0 := hf m g
    rw [modeEmbed_eq_smul_modeProfile, inner_smul_left] at h0
    refine (mul_eq_zero.1 h0).resolve_left ?_
    rw [Complex.conj_ofReal]
    exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 Real.two_pi_pos).ne')
  have hsq_zero : ∀ᵐ ρ ∂volume.restrict (Ioo r R),
      ∫ φ in (-Real.pi)..Real.pi, ‖(f : ℂ → ℂ) (circleMap 0 ρ φ)‖ ^ 2 = 0 := by
    have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
    filter_upwards [ae_all_iff.2 fun m ↦ radialFourierCoeff_ae_eq_zero hr hR f m (hprof m),
      slice_memLp_two_ae hr f] with ρ hρ0 hρL2
    have hpars := tsum_sq_fourierCoeffOn hpi hρL2
    have hfc0 : ∀ m : ℤ, fourierCoeffOn hpi (fun φ ↦ (f : ℂ → ℂ) (circleMap 0 ρ φ)) m = 0 := by
      intro m; rw [fourierCoeffOn_eq_integral]
      simp_rw [show ∀ φ : ℝ,
          fourier (-m) (φ : AddCircle (Real.pi - -Real.pi)) • (f : ℂ → ℂ) (circleMap 0 ρ φ) =
            Complex.exp ((-m : ℂ) * (φ : ℂ) * Complex.I) * (f : ℂ → ℂ) (circleMap 0 ρ φ) from
        fun φ ↦ by
          rw [smul_eq_mul, fourier_coe_apply, show Real.pi - -Real.pi = 2 * Real.pi by ring]
          congr 2; push_cast
          have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
          field_simp [hpi0]]
      rw [hρ0 m, smul_zero]
    simp_rw [hfc0, norm_zero, zero_pow two_ne_zero, tsum_zero, smul_eq_mul] at hpars
    exact (mul_eq_zero.1 hpars.symm).resolve_left (inv_ne_zero (sub_pos.2 hpi).ne')
  have hnorm_sq : ‖f‖ ^ 2 = 0 := by
    have h := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at h
    have hre : ‖f‖ ^ 2 = (∫ z in Complex.openAnnulus r R, ⟪(f : ℂ → ℂ) z, (f : ℂ → ℂ) z⟫_ℂ).re := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re h
    rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (L2.integrable_inner f f), show (∫ z in Complex.openAnnulus r R,
        Complex.reCLM ⟪(f : ℂ → ℂ) z, (f : ℂ → ℂ) z⟫_ℂ) =
        ∫ z in Complex.openAnnulus r R, ‖(f : ℂ → ℂ) z‖ ^ 2 from
        integral_congr_ae (ae_of_all _ fun z ↦ by simp [← Complex.ofReal_pow]),
      integral_openAnnulus_eq_polar hr.le hR (Lp.memLp f).norm.integrable_sq]
    have h0ae : (fun ρ : ℝ ↦ ρ • ∫ φ in (-Real.pi)..Real.pi,
        ‖(f : ℂ → ℂ) (circleMap 0 ρ φ)‖ ^ 2) =ᵐ[volume.restrict (Ioo r R)] fun _ ↦ 0 := by
      filter_upwards [hsq_zero] with ρ hρ; simp [hρ]
    rw [integral_congr_ae h0ae, integral_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq)

/-- Every mode block operator norm is bounded above by `‖annulusCauchyOp r R‖`. -/
theorem norm_modeBlockOp_le_norm_annulusCauchyOp {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) :
    ‖modeBlockOp r R hr hR m‖ ≤ ‖annulusCauchyOp r R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
  calc ‖modeBlockOp r R hr hR m g‖
      = ‖modeEmbed r R hr hR (m - 1) (modeBlockOp r R hr hR m g)‖ :=
        ((modeEmbed r R hr hR (m - 1)).norm_map _).symm
    _ = ‖annulusCauchyOp r R (modeEmbed r R hr hR m g)‖ := by rw [annulusCauchyOp_modeEmbed]
    _ ≤ ‖annulusCauchyOp r R‖ * ‖modeEmbed r R hr hR m g‖ := (annulusCauchyOp r R).le_opNorm _
    _ = ‖annulusCauchyOp r R‖ * ‖g‖ := by rw [(modeEmbed r R hr hR m).norm_map]

/-- The family of mode block operator norms is bounded above. -/
theorem bddAbove_norm_modeBlockOp {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    BddAbove (Set.range fun m : ℤ ↦ ‖modeBlockOp r R hr hR m‖) :=
  ⟨‖annulusCauchyOp r R‖, by
    rintro _ ⟨m, rfl⟩; exact norm_modeBlockOp_le_norm_annulusCauchyOp hr hR m⟩

private lemma norm_sq_sum_orthogonal {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (u : ι → E) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have h : ⟪∑ i ∈ s, u i, ∑ i ∈ s, u i⟫_ℂ = ∑ i ∈ s, ⟪u i, u i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
      (fun hni ↦ (hni hi).elim)]
  simp only [inner_self_eq_norm_sq_to_K] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h

/-- Operator norm reduction of `annulusCauchyOp` to the supremum of all mode block norms. -/
theorem norm_annulusCauchyOp_eq_iSup_modeBlockOp {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = ⨆ m : ℤ, ‖modeBlockOp r R hr hR m‖ := by
  refine le_antisymm ?_ (ciSup_le fun m ↦ norm_modeBlockOp_le_norm_annulusCauchyOp hr hR m)
  set M : ℝ := ⨆ m : ℤ, ‖modeBlockOp r R hr hR m‖
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_ciSup (bddAbove_norm_modeBlockOp hr hR) 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  let Φ : (ℤ →₀ RadialL2 r R) →ₗ[ℂ] AnnulusL2 r R :=
    Finsupp.lsum ℂ fun m ↦ (modeEmbed r R hr hR m).toLinearMap
  have hS_orth : (LinearMap.range Φ)ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
    exact modeEmbed_orthogonalComplement_eq_bot hr hR v fun m g ↦
      (Submodule.mem_orthogonal _ _).1 hv _ ⟨Finsupp.single m g, by simp [Φ]⟩
  have hS_dense : Dense (LinearMap.range Φ : Set (AnnulusL2 r R)) := by
    have htop : (LinearMap.range Φ).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hS_orth, Submodule.bot_orthogonal_eq_top]
    intro x; change x ∈ (LinearMap.range Φ).topologicalClosure; rw [htop]; trivial
  have hbound_S : ∀ u ∈ (LinearMap.range Φ : Set (AnnulusL2 r R)),
      ‖annulusCauchyOp r R u‖ ≤ M * ‖u‖ := by
    rintro _ ⟨c, rfl⟩
    rw [show Φ c = ∑ m ∈ c.support, modeEmbed r R hr hR m (c m) by
      simp [Φ, Finsupp.lsum_apply, Finsupp.sum]]
    have hu_sq : ‖∑ m ∈ c.support, modeEmbed r R hr hR m (c m)‖ ^ 2 =
        ∑ m ∈ c.support, ‖c m‖ ^ 2 := by
      rw [norm_sq_sum_orthogonal _ _ fun i _ j _ hij ↦ modeEmbed_orthogonal hr hR hij _ _]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [(modeEmbed r R hr hR m).norm_map]
    have hCu_sq : ‖annulusCauchyOp r R (∑ m ∈ c.support, modeEmbed r R hr hR m (c m))‖ ^ 2 =
        ∑ m ∈ c.support, ‖modeBlockOp r R hr hR m (c m)‖ ^ 2 := by
      rw [map_sum,
        show ∑ m ∈ c.support, annulusCauchyOp r R (modeEmbed r R hr hR m (c m)) =
          ∑ m ∈ c.support, modeEmbed r R hr hR (m - 1) (modeBlockOp r R hr hR m (c m)) from
          Finset.sum_congr rfl fun m _ ↦ annulusCauchyOp_modeEmbed hr hR m (c m),
        norm_sq_sum_orthogonal _ _ fun i _ j _ hij ↦ modeEmbed_orthogonal hr hR (by omega) _ _]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [(modeEmbed r R hr hR (m - 1)).norm_map]
    have hsq_le : ‖annulusCauchyOp r R (∑ m ∈ c.support, modeEmbed r R hr hR m (c m))‖ ^ 2 ≤
        (M * ‖∑ m ∈ c.support, modeEmbed r R hr hR m (c m)‖) ^ 2 := by
      rw [hCu_sq, mul_pow, hu_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hle : ‖modeBlockOp r R hr hR m (c m)‖ ≤ M * ‖c m‖ :=
        ((modeBlockOp r R hr hR m).le_opNorm (c m)).trans (mul_le_mul_of_nonneg_right
          (le_ciSup (bddAbove_norm_modeBlockOp hr hR) m) (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg (annulusCauchyOp r R (∑ m ∈ c.support, modeEmbed r R hr hR m (c m))),
      mul_nonneg hM (norm_nonneg (∑ m ∈ c.support, modeEmbed r R hr hR m (c m)))]
  have hclosed : IsClosed {u : AnnulusL2 r R | ‖annulusCauchyOp r R u‖ ≤ M * ‖u‖} :=
    isClosed_le (annulusCauchyOp r R).continuous.norm (continuous_const.mul continuous_norm)
  exact hclosed.closure_subset_iff.2 hbound_S (hS_dense f)

/-- Adjoint duality $S_m^* = -T_{1 - m}$ on `RadialL2 r R` for all nonpositive modes $m \le 0$. -/
theorem hardyOpNonpos_adjoint_eq_neg_hardyOpPos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : m ≤ 0) :
    (hardyOpNonpos r R hr hR m).adjoint = -hardyOpPos r R hr hR (1 - m).toNat := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro g h
  set k : ℕ := (1 - m).toNat
  have hk1 : ((k - 1 : ℕ) : ℤ) = -m := by omega
  have h1k : 1 - (k : ℤ) = m := by omega
  let K : ℝ → ℝ → ℂ := fun ρ t ↦
    if t < ρ then conj (g ρ) * h t * (ρ : ℂ) ^ m * (t : ℂ) ^ (1 - m) else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioo r R)).prod (volume.restrict (Ioo r R))) := by
    have hg1 : Integrable (fun ρ : ℝ ↦ conj (g ρ) * (ρ : ℂ) ^ m) (volume.restrict (Ioo r R)) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrableOn_mul_zpow_of_memLp hr m (Lp.memLp g))).congr
          (ae_of_all _ fun ρ ↦ by simp [map_zpow₀])
    have hprod := hg1.mul_prod (integrableOn_mul_zpow_of_memLp hr (1 - m) (Lp.memLp h))
    refine (hprod.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet).congr
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.2 < p.1
    · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < p.1} from hp)]
      simp only [Function.uncurry, K, ite_eq_left hp]; ring
    · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < p.1} from hp)]
      simp only [Function.uncurry, K, ite_eq_right hp]
  have hRHS : ⟪g, hardyOpNonpos r R hr hR m h⟫_ℂ =
      (2 : ℂ) * ∫ ρ in Ioo r R, ∫ t in Ioo r R, K ρ t := by
    rw [L2.inner_def]
    have hae : (fun ρ : ℝ ↦ ⟪(g : ℝ → ℂ) ρ, (hardyOpNonpos r R hr hR m h : ℝ → ℂ) ρ⟫_ℂ)
        =ᵐ[radialMeasure r R] fun ρ : ℝ ↦ conj (g ρ) * hardyFunNonpos r m h ρ := by
      filter_upwards [hardyOpNonpos_apply_ae hr hR m h] with ρ hρ; rw [hρ, RCLike.inner_apply']
    rw [integral_congr_ae hae, integral_radialMeasure_eq hr.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [Complex.real_smul, hardyFunNonpos_def]
    have hpow : (ρ : ℂ) * (ρ : ℂ) ^ (m - 1) = (ρ : ℂ) ^ m := by
      rw [← zpow_one_add₀ (Complex.ofReal_ne_zero.2 (hr.trans hρ.1).ne'), add_sub_cancel]
    have hinner : ∫ t in Ioo r R, K ρ t =
        conj (g ρ) * (ρ : ℂ) ^ m * ∫ t in Ioo r ρ, h t * (t : ℂ) ^ (1 - m) := by
      have hEq : EqOn (fun t : ℝ ↦ K ρ t)
          ((Iio ρ).indicator (fun t : ℝ ↦
            conj (g ρ) * (ρ : ℂ) ^ m * (h t * (t : ℂ) ^ (1 - m)))) (Ioo r R) := fun t _ ↦ by
        by_cases hlt : t < ρ
        · rw [indicator_of_mem (show t ∈ Iio ρ from hlt)]; simp only [K, ite_eq_left hlt]; ring
        · rw [indicator_of_notMem (show t ∉ Iio ρ from hlt)]; simp only [K, ite_eq_right hlt]
      rw [setIntegral_congr_fun measurableSet_Ioo hEq, setIntegral_indicator measurableSet_Iio,
        show Ioo r R ∩ Iio ρ = Ioo r ρ by
          ext t; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hρ.2⟩, h2⟩⟩,
        integral_const_mul]
    rw [hinner, ← hpow]; ring
  have hLHS : ⟪(-hardyOpPos r R hr hR k) g, h⟫_ℂ =
      (2 : ℂ) * ∫ t in Ioo r R, ∫ ρ in Ioo r R, K ρ t := by
    rw [neg_apply, inner_neg_left, L2.inner_def]
    have hae : (fun t : ℝ ↦ ⟪(hardyOpPos r R hr hR k g : ℝ → ℂ) t, (h : ℝ → ℂ) t⟫_ℂ)
        =ᵐ[radialMeasure r R] fun t : ℝ ↦ conj (hardyFunPos R k g t) * h t := by
      filter_upwards [hardyOpPos_apply_ae hr hR k g] with t ht; rw [ht, RCLike.inner_apply']
    rw [integral_congr_ae hae, integral_radialMeasure_eq hr.le, ← integral_neg,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Complex.real_smul, hardyFunPos_def, map_mul, map_mul, map_neg, map_ofNat,
      map_pow, Complex.conj_ofReal, ← integral_conj]
    have hpow : (t : ℂ) * (t : ℂ) ^ (k - 1) = (t : ℂ) ^ (1 - m) := by
      rw [← zpow_natCast, hk1, ← zpow_one_add₀ (Complex.ofReal_ne_zero.2 (hr.trans ht.1).ne'),
        sub_eq_add_neg]
    have hinner : ∫ ρ in Ioo r R, K ρ t =
        h t * (t : ℂ) ^ (1 - m) * ∫ ρ in Ioo t R, conj (g ρ * (ρ : ℂ) ^ (1 - (k : ℤ))) := by
      have hEq : EqOn (fun ρ : ℝ ↦ K ρ t)
          ((Ioi t).indicator (fun ρ : ℝ ↦
            h t * (t : ℂ) ^ (1 - m) * conj (g ρ * (ρ : ℂ) ^ (1 - (k : ℤ))))) (Ioo r R) := by
        intro ρ _
        by_cases hlt : t < ρ
        · rw [indicator_of_mem (show ρ ∈ Ioi t from hlt)]
          simp only [K, ite_eq_left hlt, map_mul, map_zpow₀, Complex.conj_ofReal, h1k]; ring
        · rw [indicator_of_notMem (show ρ ∉ Ioi t from hlt)]; simp only [K, ite_eq_right hlt]
      rw [setIntegral_congr_fun measurableSet_Ioo hEq, setIntegral_indicator measurableSet_Ioi,
        show Ioo r R ∩ Ioi t = Ioo t R by
          ext ρ; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1, h2⟩, h1⟩⟩,
        integral_const_mul]
    rw [hinner, ← hpow]; ring
  rw [hLHS, hRHS, integral_integral_swap hK_int]

/-- Norm equality `‖S_m‖ = ‖T_{1 - m}‖` for every nonpositive mode `m ≤ 0`. -/
theorem norm_hardyOpNonpos_eq_norm_hardyOpPos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : m ≤ 0) :
    ‖hardyOpNonpos r R hr hR m‖ = ‖hardyOpPos r R hr hR (1 - m).toNat‖ := by
  rw [← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℂ))
        (hardyOpNonpos r R hr hR m),
    hardyOpNonpos_adjoint_eq_neg_hardyOpPos hr hR hm, norm_neg]

/-- Operator norm reduction of `annulusCauchyOp` to the supremum of positive-mode weighted
Hardy operator norms $\sup_{m \ge 1} \|T_m\|$. -/
theorem norm_annulusCauchyOp_eq_iSup_hardyOpPos {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = ⨆ m : {m : ℕ // 1 ≤ m}, ‖hardyOpPos r R hr hR m.1‖ := by
  have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ ‖hardyOpPos r R hr hR m.1‖) := by
    refine ⟨‖annulusCauchyOp r R‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm1 : (1 : ℤ) ≤ (m.1 : ℤ) := by exact_mod_cast m.2
    dsimp only; rw [← Int.toNat_natCast m.1, ← modeBlockOp_of_pos hr hR hm1]
    exact norm_modeBlockOp_le_norm_annulusCauchyOp hr hR (m.1 : ℤ)
  rw [norm_annulusCauchyOp_eq_iSup_modeBlockOp hr hR]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun m ↦ ?_
    by_cases hm : 1 ≤ m
    · rw [modeBlockOp_of_pos hr hR hm]; exact le_ciSup hbdd ⟨m.toNat, by omega⟩
    · have hm' : m ≤ 0 := by omega
      rw [modeBlockOp_of_nonpos hr hR hm', norm_hardyOpNonpos_eq_norm_hardyOpPos hr hR hm']
      exact le_ciSup hbdd ⟨(1 - m).toNat, by omega⟩
  · refine ciSup_le fun m ↦ ?_
    have hm1 : (1 : ℤ) ≤ (m.1 : ℤ) := by exact_mod_cast m.2
    rw [← Int.toNat_natCast m.1, ← modeBlockOp_of_pos hr hR hm1]
    exact le_ciSup (bddAbove_norm_modeBlockOp hr hR) (m.1 : ℤ)

end Papers.arxiv_2602_13734
