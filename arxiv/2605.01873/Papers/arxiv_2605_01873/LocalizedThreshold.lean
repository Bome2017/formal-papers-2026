module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Papers.arxiv_2605_01873.Defs
public import Papers.arxiv_2605_01873.SmoothTruncation

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.Coarea.Real
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Localized and Moving-Window Finite-Interval Threshold Identities

Establishes Borel measurability of coarea Hausdorff fiber integrals across time-amplitude slabs,
the shrinking-mollifier passage to the sharp threshold limit via Lebesgue differentiation and
dominated convergence, the general localized finite-interval threshold identity, and its
moving-window specialization for `arXiv:2605.01873v3`.

## Main declarations
* `ae_localizedThresholdFunctional_eq`
* `ae_localizedThresholdFunctional_movingWindowCutoff`

## Source correspondence
* `\label{thm:localized-threshold}` — `ae_localizedThresholdFunctional_eq`,
  `ae_localizedThresholdFunctional_movingWindowCutoff`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open Convolution EuclideanSpace InnerProductSpace IncompressibleNavierStokes MeasureTheory Metric
open Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### 1. Coarea fiber measurability and slice coarea formula -/

private def locSurfaceDefect (φ : Spacetime3 → ℝ) (u : Spacetime3 → Vec3) (t s : ℝ) : ℝ :=
  ∫ x in {x : Vec3 | vorticityMag u (x, t) = s},
    φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]

private lemma continuous_posPart_real : Continuous posPart :=
  continuous_id.max continuous_const

private lemma posPart_sub_posPart_neg (r : ℝ) : posPart r - posPart (-r) = r := by
  simp only [posPart_def]
  rcases le_or_gt r 0 with hr | hr
  · rw [max_eq_right hr, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hr.le, max_eq_right (by linarith)]; ring

private lemma ofReal_eq_ofReal_posPart (r : ℝ) :
    ENNReal.ofReal r = ENNReal.ofReal (posPart r) := by
  rw [posPart_def]
  rcases le_or_gt r 0 with hr | hr
  · rw [max_eq_right hr, ENNReal.ofReal_eq_zero.mpr hr, ENNReal.ofReal_zero]
  · rw [max_eq_left hr.le]

private lemma continuousOn_spatialGrad_vorticityMag {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ ∞ u) :
    ContinuousOn (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖)
      {z : Spacetime3 | 0 < vorticityMag u z} := by
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
    isOpen_lt continuous_const (continuous_vorticityMag hu)
  refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
  have hmag_z := contDiffAt_vorticityMag_of_pos hu hz
  have hmag_z2 : ContDiffAt ℝ 2 (vorticityMag u) z := hmag_z.of_le (by simp)
  have hev : (fun w : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖) =ᶠ[𝓝 z]
      fun w ↦ Real.sqrt (∑ j : Fin 3, (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2) := by
    filter_upwards [hmag_z2.eventually (by simp)] with w hw
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, gradient_apply_eq_fderiv]
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    have h1 : fderiv ℝ (fun y ↦ vorticityMag u (y, w.2)) w.1 (single j 1) =
        fderiv ℝ (vorticityMag u) w (single j 1, 0) :=
      congr_arg (· (single j 1)) ((((hw.differentiableAt (by norm_num)).hasFDerivAt).comp w.1
        hc).fderiv)
    rw [h1]
  refine ContinuousAt.congr ?_ hev.symm
  simp_rw [Fin.sum_univ_three]
  have hterm : ∀ j : Fin 3, ContinuousAt
      (fun w ↦ (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2) z := fun j ↦
    (((hmag_z.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).continuousAt).pow 2
  exact Real.continuous_sqrt.continuousAt.comp
    (((hterm 0).fun_add (hterm 1)).fun_add (hterm 2))

private lemma isOpen_regularVorticitySet {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) :
    IsOpen {z : Spacetime3 |
      0 < vorticityMag u z ∧ 0 < ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖} := by
  let U₀ : Set Spacetime3 := {z | 0 < vorticityMag u z}
  have hU₀ : IsOpen U₀ := isOpen_lt continuous_const (continuous_vorticityMag hu)
  exact (continuousOn_spatialGrad_vorticityMag hu).isOpen_inter_preimage hU₀ isOpen_Ioi

private lemma measurable_fiber_lintegral_of_continuousOn {U : Set Spacetime3} (hU : IsOpen U)
    {W F : Spacetime3 → ℝ} (hW : ContinuousOn W U) (hW_nn : ∀ z ∈ U, 0 ≤ W z)
    (hF : Continuous F) :
    Measurable fun p : ℝ × ℝ ↦
      ∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ F (x, p.1)) ⁻¹' {p.2},
        ENNReal.ofReal (W (x, p.1)) ∂μHE[2] := by
  let A : Set (ℝ × Spacetime3) := {q | q.2 ∈ U ∧ q.1 < W q.2}
  have hA_open : IsOpen A := by
    have hU' : IsOpen {q : ℝ × Spacetime3 | q.2 ∈ U} := hU.preimage continuous_snd
    have hdiff : ContinuousOn (fun q : ℝ × Spacetime3 ↦ W q.2 - q.1)
        {q : ℝ × Spacetime3 | q.2 ∈ U} :=
      (hW.comp continuous_snd.continuousOn fun _ hq ↦ hq).sub continuous_fst.continuousOn
    convert hdiff.isOpen_inter_preimage hU' (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext q
    change (q.2 ∈ U ∧ q.1 < W q.2) ↔ q.2 ∈ U ∧ 0 < W q.2 - q.1
    exact and_congr_right fun _ ↦ sub_pos.symm
  have : LocallyCompactSpace A := hA_open.locallyCompactSpace
  have hA_sigma : IsSigmaCompact A :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace A)
  let Φ : ℝ × Spacetime3 → ℝ × (ℝ × ℝ) := fun q ↦ (q.1, (q.2.2, F q.2))
  have hΦ_cont : Continuous Φ :=
    continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk (hF.comp continuous_snd))
  have hm_H : Measurable fun r : ℝ × (ℝ × ℝ) ↦ μH[(2 : ℕ)] (A ∩ Φ ⁻¹' {r}) :=
    hA_sigma.measurable_hausdorffMeasure_inter_preimage hΦ_cont.continuousOn (2 : ℕ)
  let c₂ : ℝ≥0 := Measure.addHaarScalarFactor
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2)))
  have hm_HE : Measurable fun r : ℝ × (ℝ × ℝ) ↦ (c₂ : ℝ≥0∞) * μH[(2 : ℕ)] (A ∩ Φ ⁻¹' {r}) :=
    measurable_const.mul hm_H
  have hslice_eq : ∀ p : ℝ × ℝ,
      (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ F (x, p.1)) ⁻¹' {p.2},
        ENNReal.ofReal (W (x, p.1)) ∂μHE[2]) =
      ∫⁻ c in Ioi (0 : ℝ), (c₂ : ℝ≥0∞) * μH[(2 : ℕ)] (A ∩ Φ ⁻¹' {(c, p)}) := fun p ↦ by
    rcases p with ⟨t, s⟩
    let S_p : Set Vec3 := {x : Vec3 | (x, t) ∈ U} ∩ (fun x ↦ F (x, t)) ⁻¹' {s}
    have hS_meas : MeasurableSet S_p :=
      (hU.preimage (continuous_id.prodMk continuous_const)).measurableSet.inter
        ((isClosed_singleton.preimage
          (hF.comp (continuous_id.prodMk continuous_const))).measurableSet)
    let μ_p : Measure Vec3 := (μHE[2] : Measure Vec3).restrict S_p
    have hW_p_nn : 0 ≤ᵐ[μ_p] fun x : Vec3 ↦ S_p.indicator (fun y ↦ W (y, t)) x :=
      Eventually.of_forall fun x ↦ indicator_nonneg
        (fun y (hy : y ∈ {x : Vec3 | (x, t) ∈ U} ∩ (fun x ↦ F (x, t)) ⁻¹' {s}) ↦
          hW_nn (y, t) hy.1) x
    have hW_p_meas : AEMeasurable (fun x : Vec3 ↦ S_p.indicator (fun y ↦ W (y, t)) x) μ_p := by
      have hcont_on : ContinuousOn (fun x : Vec3 ↦ W (x, t)) S_p :=
        hW.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ hx.1
      exact (hcont_on.aemeasurable hS_meas).indicator hS_meas
    have hcongr_S : (∫⁻ x in S_p, ENNReal.ofReal (W (x, t)) ∂μHE[2]) =
        ∫⁻ x, ENNReal.ofReal (S_p.indicator (fun y ↦ W (y, t)) x) ∂μ_p :=
      setLIntegral_congr_fun hS_meas fun x hx ↦ by rw [indicator_of_mem hx]
    rw [hcongr_S, lintegral_eq_lintegral_meas_lt μ_p hW_p_nn hW_p_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
    have hc_pos : 0 < c := hc
    let E_cp : Set Vec3 := {x : Vec3 | (x, t) ∈ U ∧ c < W (x, t)} ∩ (fun x ↦ F (x, t)) ⁻¹' {s}
    have hset_eq : {x : Vec3 | c < S_p.indicator (fun y ↦ W (y, t)) x} = E_cp := by
      ext x
      by_cases hx : x ∈ S_p
      · change c < S_p.indicator (fun y ↦ W (y, t)) x ↔ ((x, t) ∈ U ∧ c < W (x, t)) ∧ F (x, t) = s
        rw [indicator_of_mem hx]
        exact ⟨fun hlt ↦ ⟨⟨hx.1, hlt⟩, hx.2⟩, fun h ↦ h.1.2⟩
      · change c < S_p.indicator (fun y ↦ W (y, t)) x ↔ ((x, t) ∈ U ∧ c < W (x, t)) ∧ F (x, t) = s
        rw [indicator_of_notMem hx]
        exact ⟨fun hlt ↦ False.elim (hc_pos.not_gt hlt),
          fun h ↦ False.elim (hx ⟨h.1.1, h.2⟩)⟩
    have hE_sub : E_cp ⊆ S_p := fun x hx ↦ ⟨hx.1.1, hx.2⟩
    rw [hset_eq, Measure.restrict_apply' hS_meas, inter_eq_left.mpr hE_sub]
    let ι : Vec3 → ℝ × Spacetime3 := fun x ↦ (c, (x, t))
    have hι_iso : Isometry ι := fun x y ↦ by simp [ι, Prod.edist_eq]
    have himg : ι '' E_cp = A ∩ Φ ⁻¹' {(c, (t, s))} := by
      ext ⟨c', ⟨x, t'⟩⟩
      change (∃ y ∈ E_cp, (c, (y, t)) = (c', (x, t'))) ↔
        ((x, t') ∈ U ∧ c' < W (x, t')) ∧ (c', (t', F (x, t'))) = (c, (t, s))
      simp only [Prod.mk.injEq, E_cp, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨⟨hyU, hyW⟩, hyF⟩, rfl, rfl, rfl⟩
        exact ⟨⟨hyU, hyW⟩, rfl, rfl, hyF⟩
      · rintro ⟨⟨hxU, hxW⟩, rfl, rfl, hxF⟩
        exact ⟨x, ⟨⟨hxU, hxW⟩, hxF⟩, rfl, rfl, rfl⟩
    rw [Measure.euclideanHausdorffMeasure_def 2, smul_apply, ENNReal.smul_def,
      smul_eq_mul, ← himg, hι_iso.hausdorffMeasure_image
        (Or.inl (by norm_num : (0 : ℝ) ≤ (2 : ℕ)))]
  simp_rw [hslice_eq]
  exact (measurable_swap_iff.mpr hm_HE).lintegral_prod_right'

private lemma locSurfaceDefect_eq_regular_fiber {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ ∞ u) (φ : Spacetime3 → ℝ) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    locSurfaceDefect φ u t s =
      ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
        (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
        φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
  let L : Set Vec3 := (fun x : Vec3 ↦ vorticityMag u (x, t)) ⁻¹' {s}
  let R_t : Set Vec3 := {x : Vec3 | 0 < vorticityMag u (x, t) ∧
    0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖}
  have hL_meas : MeasurableSet L :=
    (isClosed_singleton.preimage
      ((continuous_vorticityMag hu).comp (continuous_id.prodMk continuous_const))).measurableSet
  have hR_meas : MeasurableSet R_t :=
    ((isOpen_regularVorticitySet hu).preimage
      (continuous_id.prodMk continuous_const)).measurableSet
  let g : Vec3 → ℝ := fun x ↦ φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖
  have hind : L.indicator g = (R_t ∩ L).indicator g := by
    ext x
    by_cases hxL : x ∈ L
    · rw [indicator_of_mem hxL]
      by_cases hxR : x ∈ R_t
      · rw [indicator_of_mem (show x ∈ R_t ∩ L from ⟨hxR, hxL⟩)]
      · rw [indicator_of_notMem (fun h : x ∈ R_t ∩ L ↦ hxR h.1)]
        have hfx : vorticityMag u (x, t) = s := hxL
        have hf_pos : 0 < vorticityMag u (x, t) := by linarith
        have hgn0 : ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ = 0 :=
          le_antisymm (not_lt.mp fun hg ↦ hxR ⟨hf_pos, hg⟩) (norm_nonneg _)
        dsimp only [g]; rw [hgn0, mul_zero]
    · rw [indicator_of_notMem hxL, indicator_of_notMem (fun h : x ∈ R_t ∩ L ↦ hxL h.2)]
  change ∫ x in L, g x ∂μHE[2] = ∫ x in R_t ∩ L, g x ∂μHE[2]
  rw [← integral_indicator hL_meas, hind, integral_indicator (hR_meas.inter hL_meas)]

private lemma locSurfaceDefect_eq_if_lintegral {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {φ : Spacetime3 → ℝ} (hφ : Continuous φ) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    locSurfaceDefect φ u t s =
      if (∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
              0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
            (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
            ENNReal.ofReal (|φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
            ∂μHE[2]) < ⊤ then
        (∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
              0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
            (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
          ENNReal.ofReal (posPart (φ (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
          ∂μHE[2]).toReal -
        (∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
              0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
            (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
          ENNReal.ofReal (posPart (-φ (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
          ∂μHE[2]).toReal
      else 0 := by
  rw [locSurfaceDefect_eq_regular_fiber hu φ t hs]
  let S : Set Vec3 := {x : Vec3 | 0 < vorticityMag u (x, t) ∧
      0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
    (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s}
  have hS_meas : MeasurableSet S :=
    ((isOpen_regularVorticitySet hu).preimage
      (continuous_id'.prodMk continuous_const)).measurableSet.inter
      ((isClosed_singleton.preimage
        ((continuous_vorticityMag hu).comp
          (continuous_id'.prodMk continuous_const))).measurableSet)
  have hg_aesm : AEStronglyMeasurable
      (fun x : Vec3 ↦ φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
      ((μHE[2] : Measure Vec3).restrict S) := by
    have hslice_on : ∀ {U₀ : Set Spacetime3} (g : Spacetime3 → ℝ),
        ContinuousOn g U₀ → (∀ x ∈ S, (x, t) ∈ U₀) → ContinuousOn (fun x ↦ g (x, t)) S :=
      fun _ hg hsub ↦ hg.comp (continuous_id'.prodMk continuous_const).continuousOn hsub
    have hc_on : ContinuousOn
        (fun x : Vec3 ↦ φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) S :=
      (hslice_on φ hφ.continuousOn fun _ _ ↦ mem_univ _).mul
        (hslice_on _ (continuousOn_spatialGrad_vorticityMag hu) fun _ hx ↦ hx.1.1)
    exact (hc_on.aemeasurable hS_meas).aestronglyMeasurable
  have habs_eq : ∀ x : Vec3,
      ‖φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖‖ₑ =
        ENNReal.ofReal (|φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) := fun x ↦ by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hofReal_pos : ∀ x : Vec3,
      ENNReal.ofReal (φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) =
        ENNReal.ofReal (posPart (φ (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) := fun x ↦ by
    rw [ofReal_eq_ofReal_posPart, posPart_def, posPart_def,
      max_mul_of_nonneg _ _ (norm_nonneg _), zero_mul]
  have hofReal_neg : ∀ x : Vec3,
      ENNReal.ofReal (-(φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)) =
        ENNReal.ofReal (posPart (-φ (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) := fun x ↦ by
    rw [ofReal_eq_ofReal_posPart, posPart_def, posPart_def, neg_mul_eq_neg_mul,
      max_mul_of_nonneg _ _ (norm_nonneg _), zero_mul]
  have hfin_iff :
      IntegrableOn (fun x : Vec3 ↦ φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) S μHE[2] ↔
      (∫⁻ x in S, ENNReal.ofReal (|φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
        ∂μHE[2]) < ⊤ := by
    rw [IntegrableOn, Integrable, and_iff_right hg_aesm, hasFiniteIntegral_def]
    simp_rw [habs_eq]
  split_ifs with hlt
  · have hint := hfin_iff.mpr hlt
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    simp_rw [hofReal_pos, hofReal_neg]; rfl
  · exact integral_undef (fun hint ↦ hlt (hfin_iff.mp hint))

private lemma measurable_locSurfaceDefect_indicator {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ ∞ u) {φ : Spacetime3 → ℝ} (hφ : Continuous φ) (t₀ t₁ : ℝ)
    {b : ℝ} (hb : 0 < b) :
    Measurable fun p : ℝ × ℝ ↦
      if p.1 ∈ Icc t₀ t₁ ∧ b < p.2 then locSurfaceDefect φ u p.1 p.2 else 0 := by
  let U : Set Spacetime3 := {z | 0 < vorticityMag u z ∧
    0 < ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖}
  have hU : IsOpen U := isOpen_regularVorticitySet hu
  have hgrad_c : ContinuousOn
      (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖) U :=
    (continuousOn_spatialGrad_vorticityMag hu).mono fun _ hz ↦ hz.1
  have hm_abs := measurable_fiber_lintegral_of_continuousOn hU
    (hφ.abs.continuousOn.mul hgrad_c)
    (fun z _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (continuous_vorticityMag hu)
  have hm_pos := measurable_fiber_lintegral_of_continuousOn hU
    ((continuous_posPart_real.comp hφ).continuousOn.mul hgrad_c)
    (fun z _ ↦ mul_nonneg (posPart_nonneg _) (norm_nonneg _)) (continuous_vorticityMag hu)
  have hm_neg := measurable_fiber_lintegral_of_continuousOn hU
    ((continuous_posPart_real.comp hφ.neg).continuousOn.mul hgrad_c)
    (fun z _ ↦ mul_nonneg (posPart_nonneg _) (norm_nonneg _)) (continuous_vorticityMag hu)
  have hm_raw : Measurable (fun p : ℝ × ℝ ↦
      if (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
            ENNReal.ofReal (|φ (x, p.1)| * ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖)
            ∂μHE[2]) < ⊤ then
        (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
          ENNReal.ofReal (posPart (φ (x, p.1)) * ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖)
          ∂μHE[2]).toReal -
        (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
          ENNReal.ofReal (posPart (-φ (x, p.1)) * ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖)
          ∂μHE[2]).toReal
      else 0) :=
    Measurable.ite (measurableSet_lt hm_abs measurable_const)
      (hm_pos.ennreal_toReal.sub hm_neg.ennreal_toReal) measurable_const
  have hm_dom : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ b < p.2} :=
    measurableSet_Icc.prod measurableSet_Ioi
  have heq : (fun p : ℝ × ℝ ↦
      if p.1 ∈ Icc t₀ t₁ ∧ b < p.2 then locSurfaceDefect φ u p.1 p.2 else 0) =
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ b < p.2}.indicator (fun p : ℝ × ℝ ↦
        if (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
              ENNReal.ofReal (|φ (x, p.1)| * ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖)
              ∂μHE[2]) < ⊤ then
          (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
            ENNReal.ofReal (posPart (φ (x, p.1)) * ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖)
            ∂μHE[2]).toReal -
          (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
            ENNReal.ofReal (posPart (-φ (x, p.1)) * ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖)
            ∂μHE[2]).toReal
        else 0) := by
    ext ⟨t, s⟩
    by_cases hp : t ∈ Icc t₀ t₁ ∧ b < s
    · rw [indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ b < p.2} from hp)]
      have hcond : (if t ∈ Icc t₀ t₁ ∧ b < s then locSurfaceDefect φ u t s else 0) =
          locSurfaceDefect φ u t s := by split_ifs; rfl
      rw [hcond]
      exact locSurfaceDefect_eq_if_lintegral hu hφ t (hb.trans hp.2)
    · rw [indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ b < p.2} from hp)]
      split_ifs with h
      · exact False.elim (hp h)
      · rfl
  rw [heq]
  exact hm_raw.indicator hm_dom

private lemma continuous_mul_weight_gradSq {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {q : Vec3 → ℝ} (hq_c : Continuous q) {w : ℝ → ℝ} (hw_c : Continuous w) {b : ℝ} (hb : 0 < b)
    (hw_supp : ∀ s ≤ b, w s = 0) (t : ℝ) :
    Continuous (fun x : Vec3 ↦
      q x * w (vorticityMag u (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_or_ge (vorticityMag u (x, t)) b with hlo | hge
  · have ho : IsOpen {y : Vec3 | vorticityMag u (y, t) < b} :=
      isOpen_lt ((continuous_vorticityMag hu).comp (continuous_id.prodMk continuous_const))
        continuous_const
    have hev : (fun y : Vec3 ↦ q y * w (vorticityMag u (y, t)) *
        ‖∇ (fun p ↦ vorticityMag u (p, t)) y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
      filter_upwards [ho.mem_nhds hlo] with y hy
      change q y * w (vorticityMag u (y, t)) * ‖∇ (fun p ↦ vorticityMag u (p, t)) y‖ ^ 2 = 0
      rw [hw_supp _ hy.le, mul_zero, zero_mul]
    exact continuousAt_const.congr hev.symm
  · have hpos : 0 < vorticityMag u (x, t) := hb.trans_le hge
    have ho : IsOpen {y : Vec3 | 0 < vorticityMag u (y, t)} :=
      isOpen_lt continuous_const
        ((continuous_vorticityMag hu).comp (continuous_id.prodMk continuous_const))
    have hgc : ContinuousAt (fun y : Vec3 ↦ ‖∇ (fun p ↦ vorticityMag u (p, t)) y‖) x :=
      ((continuousOn_spatialGrad_vorticityMag hu).comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ hy).continuousAt
        (ho.mem_nhds hpos)
    exact ((hq_c.continuousAt.mul (hw_c.continuousAt.comp
      (((continuous_vorticityMag hu).comp
        (continuous_id.prodMk continuous_const)).continuousAt))).mul (hgc.pow 2))

private lemma coarea_slice_nonneg_eq {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {ψ : Vec3 → ℝ} (hψ_c : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_cs : HasCompactSupport ψ)
    {w : ℝ → ℝ} (hw_c : Continuous w) (hw_nn : ∀ s, 0 ≤ w s)
    {b : ℝ} (hb : 0 < b) (hw_supp : ∀ s ≤ b, w s = 0) (t : ℝ) :
    (Integrable (fun s : ℝ ↦ w s *
      ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
        (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
        ψ x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) volume) ∧
    (∀ᵐ s : ℝ ∂volume,
      IntegrableOn (fun x : Vec3 ↦ w s * (ψ x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖))
        ({x : Vec3 | 0 < vorticityMag u (x, t) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
          (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s}) μHE[2]) ∧
    (∫ x : Vec3, ψ x * w (vorticityMag u (x, t)) *
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 =
      ∫ s : ℝ, w s *
        ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
            0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
          (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
          ψ x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) := by
  let f_t : Vec3 → ℝ := fun x ↦ vorticityMag u (x, t)
  let R_t : Set Vec3 := {x : Vec3 | 0 < f_t x ∧ 0 < ‖∇ f_t x‖}
  have hR_open : IsOpen R_t :=
    (isOpen_regularVorticitySet hu).preimage (continuous_id.prodMk continuous_const)
  have hR_null : NullMeasurableSet R_t volume := hR_open.measurableSet.nullMeasurableSet
  have hd_t : ∀ x ∈ R_t, DifferentiableAt ℝ f_t x := fun x hx ↦ by
    have hcd : ContDiffAt ℝ ∞ f_t x := by
      change ContDiffAt ℝ ∞ (vorticityMag u ∘ fun y : Vec3 ↦ (y, t)) x
      exact (contDiffAt_vorticityMag_of_pos hu hx.1).comp x
        (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t)).contDiffAt
    exact hcd.differentiableAt (by simp)
  have hjac_eq : ∀ x : Vec3, (fderiv ℝ f_t x).adjoint.normDet = ‖∇ f_t x‖ := fun x ↦ by
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, gradient, LinearIsometryEquiv.norm_map]
  have hsurj_t : ∀ x ∈ R_t, Function.Surjective (fderiv ℝ f_t x) := fun x hx ↦ by
    have hpos : 0 < (fderiv ℝ f_t x).toLinearMap.adjoint.normDet := by
      change 0 < (fderiv ℝ f_t x).adjoint.normDet
      rw [hjac_eq]; exact hx.2
    exact LinearMap.normDet_adjoint_pos_iff.mp hpos
  have hgrad_meas : Measurable (fun x : Vec3 ↦ ‖∇ f_t x‖) := by
    have heq : (fun x : Vec3 ↦ ‖∇ f_t x‖) = fun x ↦ ‖fderiv ℝ f_t x‖ := funext fun x ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [heq]
    exact continuous_norm.measurable.comp (measurable_fderiv ℝ f_t)
  let g_nn : Vec3 → ℝ≥0 := fun x ↦
    ⟨w (f_t x) * (ψ x * ‖∇ f_t x‖), mul_nonneg (hw_nn _) (mul_nonneg (hψ_nn _) (norm_nonneg _))⟩
  have hg_meas : Measurable g_nn :=
    Measurable.subtype_mk (((hw_c.comp ((continuous_vorticityMag hu).comp
      (continuous_id.prodMk continuous_const))).measurable).mul (hψ_c.measurable.mul hgrad_meas))
  have hbulk_int : Integrable (fun x : Vec3 ↦ ψ x * w (f_t x) * ‖∇ f_t x‖ ^ 2) volume := by
    refine (continuous_mul_weight_gradSq hu hψ_c hw_c hb hw_supp t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_)
    by_contra hng
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
  have hjac_mul_eq : (fun x : Vec3 ↦ (fderiv ℝ f_t x).adjoint.normDet * (g_nn x : ℝ)) =
      fun x ↦ ψ x * w (f_t x) * ‖∇ f_t x‖ ^ 2 := funext fun x ↦ by
    rw [hjac_eq]
    change ‖∇ f_t x‖ * (w (f_t x) * (ψ x * ‖∇ f_t x‖)) = ψ x * w (f_t x) * ‖∇ f_t x‖ ^ 2
    ring
  have hint_R : IntegrableOn
      (fun x : Vec3 ↦ (fderiv ℝ f_t x).adjoint.normDet * (g_nn x : ℝ)) R_t volume := by
    rw [hjac_mul_eq]; exact hbulk_int.integrableOn
  have hcoarea :=
    MeasureTheory.integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
      hR_null hd_t hsurj_t hg_meas hint_R
  have houter :=
    MeasureTheory.integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
      hR_null hd_t hsurj_t hg_meas hint_R
  have hfiber_ae :=
    MeasureTheory.ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
      hR_null hd_t hsurj_t hg_meas hint_R
  have hdim : Module.finrank ℝ Vec3 - Module.finrank ℝ ℝ = 2 := by
    simp [finrank_euclideanSpace]
  rw [hdim] at hcoarea houter hfiber_ae
  have hpull : ∀ s : ℝ,
      (∫ x in R_t ∩ f_t ⁻¹' {s}, (g_nn x : ℝ) ∂μHE[2]) =
        w s * ∫ x in R_t ∩ f_t ⁻¹' {s}, ψ x * ‖∇ f_t x‖ ∂μHE[2] := fun s ↦ by
    have hcongr : ∫ x in R_t ∩ f_t ⁻¹' {s}, (g_nn x : ℝ) ∂μHE[2] =
        ∫ x in R_t ∩ f_t ⁻¹' {s}, w s * (ψ x * ‖∇ f_t x‖) ∂μHE[2] :=
      setIntegral_congr_fun
        (hR_open.measurableSet.inter ((isClosed_singleton.preimage
          ((continuous_vorticityMag hu).comp
            (continuous_id.prodMk continuous_const))).measurableSet))
        fun x hx ↦ by
          have hfs : f_t x = s := hx.2
          change w (f_t x) * (ψ x * ‖∇ f_t x‖) = w s * (ψ x * ‖∇ f_t x‖)
          rw [hfs]
    rw [hcongr, integral_const_mul]
  have hcompl_zero : ∫ x in R_t, ψ x * w (f_t x) * ‖∇ f_t x‖ ^ 2 =
      ∫ x : Vec3, ψ x * w (f_t x) * ‖∇ f_t x‖ ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    by_cases hf0 : 0 < f_t x
    · have hgn0 : ‖∇ f_t x‖ = 0 :=
        le_antisymm (not_lt.mp fun hg ↦ hx ⟨hf0, hg⟩) (norm_nonneg _)
      rw [hgn0]; ring
    · rw [hw_supp (f_t x) ((not_lt.mp hf0).trans hb.le)]; ring
  simp_rw [hpull] at houter hcoarea
  rw [hjac_mul_eq, hcompl_zero] at hcoarea
  refine ⟨houter, ?_, hcoarea⟩
  filter_upwards [hfiber_ae] with s hs
  refine hs.congr_fun (fun x hx ↦ ?_)
    (hR_open.measurableSet.inter ((isClosed_singleton.preimage
      ((continuous_vorticityMag hu).comp (continuous_id.prodMk continuous_const))).measurableSet))
  have hfs : f_t x = s := hx.2
  change w (f_t x) * (ψ x * ‖∇ f_t x‖) = w s * (ψ x * ‖∇ f_t x‖)
  rw [hfs]

private lemma coarea_mollified_slice_eq {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {φ : Spacetime3 → ℝ} (hφ_c : Continuous φ) {t : ℝ}
    (hφ_cs : HasCompactSupport (fun x : Vec3 ↦ φ (x, t))) {a ε : ℝ}
    (hε : 0 < ε) (hεa : ε < a / 2) :
    ∫ x : Vec3, φ (x, t) * scaledMollifier ε (vorticityMag u (x, t) - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 =
      ∫ s : ℝ, scaledMollifier ε (s - a) * locSurfaceDefect φ u t s := by
  let w : ℝ → ℝ := fun s ↦ scaledMollifier ε (s - a)
  have hw_c : Continuous w :=
    (contDiff_scaledMollifier ε).continuous.comp (continuous_id.sub continuous_const)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ scaledMollifier_nonneg hε.le (s - a)
  have hb : 0 < a / 2 := by linarith
  have hw_supp : ∀ s ≤ a / 2, w s = 0 := fun s hs ↦
    scaledMollifier_eq_zero_of_le hε (by rw [abs_of_neg (by linarith)]; linarith)
  let ψ_pos : Vec3 → ℝ := fun x ↦ posPart (φ (x, t))
  let ψ_neg : Vec3 → ℝ := fun x ↦ posPart (-φ (x, t))
  have hφ_t_c : Continuous (fun x : Vec3 ↦ φ (x, t)) :=
    hφ_c.comp (continuous_id.prodMk continuous_const)
  have hcs_pos : HasCompactSupport ψ_pos :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
      by_contra hng
      exact hx (by dsimp only [ψ_pos]; rw [image_eq_zero_of_notMem_tsupport hng]; simp)
  have hcs_neg : HasCompactSupport ψ_neg :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
      by_contra hng
      exact hx (by dsimp only [ψ_neg]; rw [image_eq_zero_of_notMem_tsupport hng]; simp)
  obtain ⟨hout_pos, hfib_pos, heq_pos⟩ := coarea_slice_nonneg_eq hu (ψ := ψ_pos)
    (continuous_posPart_real.comp hφ_t_c) (fun _ ↦ posPart_nonneg _) hcs_pos hw_c hw_nn hb hw_supp t
  obtain ⟨hout_neg, hfib_neg, heq_neg⟩ := coarea_slice_nonneg_eq hu (ψ := ψ_neg)
    (continuous_posPart_real.comp hφ_t_c.neg) (fun _ ↦ posPart_nonneg _) hcs_neg hw_c hw_nn hb
    hw_supp t
  have mk_bulk_int : ∀ (q : Vec3 → ℝ), Continuous q → (∀ x, φ (x, t) = 0 → q x = 0) →
      Integrable (fun x : Vec3 ↦ q x * w (vorticityMag u (x, t)) *
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) volume := fun q hqc hq0 ↦ by
    refine (continuous_mul_weight_gradSq hu hqc hw_c hb hw_supp t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ ?_)
    by_contra hng
    have h0 := hq0 x (image_eq_zero_of_notMem_tsupport (f := fun y : Vec3 ↦ φ (y, t)) hng)
    exact hx (by simp [h0])
  have hint_pos := mk_bulk_int ψ_pos (continuous_posPart_real.comp hφ_t_c) fun x hx ↦ by
    dsimp only [ψ_pos]; rw [hx]; simp
  have hint_neg := mk_bulk_int ψ_neg (continuous_posPart_real.comp hφ_t_c.neg) fun x hx ↦ by
    dsimp only [ψ_neg]; rw [hx]; simp
  have hL_sub : (∫ x : Vec3, φ (x, t) * w (vorticityMag u (x, t)) *
      ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) =
      (∫ x : Vec3, ψ_pos x * w (vorticityMag u (x, t)) *
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) -
      ∫ x : Vec3, ψ_neg x * w (vorticityMag u (x, t)) *
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 := by
    rw [← integral_sub hint_pos hint_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change φ (x, t) * w (vorticityMag u (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 =
      ψ_pos x * w (vorticityMag u (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 -
        ψ_neg x * w (vorticityMag u (x, t)) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2
    have hpn := posPart_sub_posPart_neg (φ (x, t))
    dsimp only [ψ_pos, ψ_neg]
    linear_combination -hpn * (w (vorticityMag u (x, t)) *
      ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2)
  rw [hL_sub, heq_pos, heq_neg, ← integral_sub hout_pos hout_neg]
  refine integral_congr_ae ?_
  filter_upwards [hfib_pos, hfib_neg] with s hs_pos hs_neg
  change (w s * ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
        0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
      (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
      ψ_pos x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) -
    (w s * ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
        0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
      (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
      ψ_neg x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
    w s * locSurfaceDefect φ u t s
  rcases le_or_gt s (a / 2) with hs_le | hs_gt
  · simp [hw_supp s hs_le]
  · have hs0 : 0 < s := hb.trans hs_gt
    rw [locSurfaceDefect_eq_regular_fiber hu φ t hs0]
    rcases eq_or_lt_of_le (hw_nn s) with hw0 | hw_pos
    · simp [← hw0]
    · let F_s : Set Vec3 := {x : Vec3 | 0 < vorticityMag u (x, t) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
        (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s}
      have hi_p : IntegrableOn
          (fun x : Vec3 ↦ ψ_pos x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) F_s μHE[2] := by
        rw [IntegrableOn]
        simpa only [inv_mul_cancel_left₀ hw_pos.ne'] using hs_pos.const_mul (w s)⁻¹
      have hi_n : IntegrableOn
          (fun x : Vec3 ↦ ψ_neg x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) F_s μHE[2] := by
        rw [IntegrableOn]
        simpa only [inv_mul_cancel_left₀ hw_pos.ne'] using hs_neg.const_mul (w s)⁻¹
      have hsub_fib : (∫ x in F_s, φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
          (∫ x in F_s, ψ_pos x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) -
          ∫ x in F_s, ψ_neg x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
        rw [← integral_sub hi_p hi_n]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ =
          ψ_pos x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ -
            ψ_neg x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖
        have hpn := posPart_sub_posPart_neg (φ (x, t))
        dsimp only [ψ_pos, ψ_neg]
        linear_combination -hpn * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖
      change w s * (∫ x in F_s, ψ_pos x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) -
          w s * (∫ x in F_s, ψ_neg x * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
        w s * ∫ x in F_s, φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]
      rw [hsub_fib]; ring

private lemma integrable_locSurfaceDefect_slab {t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) {φ : Spacetime3 → ℝ}
    (hφ_c : Continuous φ) (hφ_cs : HasCompactSpatialSupportOn t₀ t₁ φ)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.1 ∈ Icc t₀ t₁ ∧ b < p.2 then locSurfaceDefect φ u p.1 p.2 else 0)
      ((volume : Measure ℝ).prod volume) := by
  have hm := measurable_locSurfaceDefect_indicator hu hφ_c t₀ t₁ hb
  let w : ℝ → ℝ := fun s ↦ smoothStep (b / 4) (s - 3 * b / 4)
  have hεb : 0 < b / 4 := by linarith
  have hw_c : Continuous w :=
    (contDiff_smoothStep (b / 4)).continuous.comp (continuous_id.sub continuous_const)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ (smoothStep_mem_Icc hεb (s - 3 * b / 4)).1
  have hw_le1 : ∀ s, w s ≤ 1 := fun s ↦ (smoothStep_mem_Icc hεb (s - 3 * b / 4)).2
  have hw_one : ∀ s, b ≤ s → w s = 1 := fun s hs ↦ smoothStep_eq_one_of_le hεb (by linarith)
  have hw_supp : ∀ s ≤ b / 2, w s = 0 := fun s hs ↦ smoothStep_eq_zero_of_le hεb (by linarith)
  obtain ⟨R, _, hφ_zero⟩ := hasCompactSpatialSupportOn_iff.mp hφ_cs
  let B : Set Spacetime3 := closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁
  have hBc : IsCompact B := (isCompact_closedBall 0 R).prod isCompact_Icc
  let K_dom : Set Spacetime3 := {z ∈ B | b / 4 ≤ vorticityMag u z}
  have hK_closed : IsClosed {z : Spacetime3 | b / 4 ≤ vorticityMag u z} :=
    isClosed_le continuous_const (continuous_vorticityMag hu)
  have hK_comp : IsCompact K_dom := hBc.inter_right hK_closed
  have hgrad_K : ContinuousOn
      (fun z : Spacetime3 ↦ |φ z| * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) K_dom :=
    hφ_c.abs.continuousOn.mul
      (((continuousOn_spatialGrad_vorticityMag hu).mono fun z hz ↦ by
        have hbz : b / 4 ≤ vorticityMag u z := hz.2
        change 0 < vorticityMag u z; linarith [hb]).pow 2)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hgrad_K
  let C_t : ℝ := max M 0 * volume.real (closedBall (0 : Vec3) R)
  have hslice : ∀ t ∈ Icc t₀ t₁,
      (∫⁻ s : ℝ, ‖if t ∈ Icc t₀ t₁ ∧ b < s then locSurfaceDefect φ u t s else 0‖ₑ) ≤
        ENNReal.ofReal C_t := fun t ht_m ↦ by
    have hψ_cs : HasCompactSupport (fun x : Vec3 ↦ |φ (x, t)|) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hlt
        exact hx (by simp [hφ_zero (x, t) ht_m (lt_of_not_ge hlt).le])
    obtain ⟨hout_a, hfib_a, heq_a⟩ := coarea_slice_nonneg_eq hu (ψ := fun x ↦ |φ (x, t)|)
      (hφ_c.abs.comp (continuous_id'.prodMk continuous_const)) (fun _ ↦ abs_nonneg _) hψ_cs
      hw_c hw_nn (by linarith : 0 < b / 2) hw_supp t
    have hle_ae : ∀ᵐ s : ℝ ∂volume,
        ‖if t ∈ Icc t₀ t₁ ∧ b < s then locSurfaceDefect φ u t s else 0‖ₑ ≤
          ENNReal.ofReal (w s *
            ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
                0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
              (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
              |φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) := by
      filter_upwards [hfib_a] with s hs_int
      split_ifs with hbs
      · rw [hw_one s hbs.2.le, one_mul, ← ofReal_norm,
          locSurfaceDefect_eq_regular_fiber hu φ t (hb.trans hbs.2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs_int' : IntegrableOn
            (fun x : Vec3 ↦ |φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
            ({x : Vec3 | 0 < vorticityMag u (x, t) ∧
              0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
              (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s}) μHE[2] := by
          simpa [hw_one s hbs.2.le] using hs_int
        refine norm_integral_le_of_norm_le hs_int' (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      · rw [eNorm_zero]; exact bot_le
    calc
      (∫⁻ s : ℝ, ‖if t ∈ Icc t₀ t₁ ∧ b < s then locSurfaceDefect φ u t s else 0‖ₑ)
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal (w s *
            ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
                0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
              (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
              |φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) :=
          lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal (∫ s : ℝ, w s *
            ∫ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
                0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
              (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s},
              |φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hout_a
            (Eventually.of_forall fun s ↦ mul_nonneg (hw_nn s)
              (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
      _ = ENNReal.ofReal (∫ x : Vec3, |φ (x, t)| * w (vorticityMag u (x, t)) *
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by rw [heq_a]
      _ ≤ ENNReal.ofReal C_t := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hball_eq : (∫ x : Vec3, |φ (x, t)| * w (vorticityMag u (x, t)) *
              ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) =
              ∫ x in closedBall (0 : Vec3) R, |φ (x, t)| * w (vorticityMag u (x, t)) *
                ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
              have hxR : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
              simp [hφ_zero (x, t) ht_m hxR.le]).symm
          rw [hball_eq]
          have hpt : ∀ x ∈ closedBall (0 : Vec3) R,
              |φ (x, t)| * w (vorticityMag u (x, t)) *
                ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 ≤ max M 0 := fun x hx ↦ by
            rcases lt_or_ge (vorticityMag u (x, t)) (b / 2) with hlo | hge
            · rw [hw_supp _ hlo.le]; simp
            · have hmemK : (x, t) ∈ K_dom := ⟨⟨hx, ht_m⟩, by linarith⟩
              have hMK : |φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 ≤ max M 0 := by
                have h1 := hM (x, t) hmemK
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))] at h1
                exact h1.trans (le_max_left M 0)
              calc
                |φ (x, t)| * w (vorticityMag u (x, t)) *
                    ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2
                  = w (vorticityMag u (x, t)) *
                      (|φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by ring
                _ ≤ 1 * (|φ (x, t)| * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right (hw_le1 _) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
                _ ≤ max M 0 := by linarith
          have hint_ball : IntegrableOn (fun x : Vec3 ↦ |φ (x, t)| * w (vorticityMag u (x, t)) *
              ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) (closedBall 0 R) volume :=
            (continuous_mul_weight_gradSq hu
              (hφ_c.abs.comp (continuous_id.prodMk continuous_const))
              hw_c (by linarith : 0 < b / 2) hw_supp t).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 R)
          calc
            (∫ x in closedBall (0 : Vec3) R, |φ (x, t)| * w (vorticityMag u (x, t)) *
                ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2)
              ≤ ∫ _ in closedBall (0 : Vec3) R, max M 0 :=
                setIntegral_mono_on hint_ball
                  (integrableOn_const (hs := measure_closedBall_lt_top.ne)
                    (hC := ENNReal.coe_ne_top))
                  measurableSet_closedBall hpt
            _ = C_t := by simp [C_t, mul_comm]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ hm.eNorm.aemeasurable]
  have hle_t : ∀ t : ℝ,
      (∫⁻ s : ℝ, ‖if t ∈ Icc t₀ t₁ ∧ b < s then locSurfaceDefect φ u t s else 0‖ₑ) ≤
        (Icc t₀ t₁).indicator (fun _ ↦ ENNReal.ofReal C_t) t := fun t ↦ by
    by_cases ht_m : t ∈ Icc t₀ t₁
    · rw [indicator_of_mem ht_m]; exact hslice t ht_m
    · simp [ht_m]
  refine lt_of_le_of_lt (lintegral_mono hle_t) ?_
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

/-! ### 2. Shrinking-bump passage to the limit and localized threshold identities -/

private lemma ae_measure_levelSet_eq_zero {B : Set Spacetime3} (hBm : MeasurableSet B)
    {f : Spacetime3 → ℝ} (hf : Measurable f) :
    ∀ᵐ a : ℝ ∂volume, volume (B ∩ {z | f z = a}) = 0 := by
  let E : Set (Spacetime3 × ℝ) := {q | q.1 ∈ B ∧ f q.1 = q.2}
  have hEm : MeasurableSet E :=
    (hBm.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst)
      measurable_snd)
  have h1 : ∀ a : ℝ, volume (B ∩ {z | f z = a}) =
      ∫⁻ z : Spacetime3, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, a) := fun a ↦ by
    have heq : (fun z : Spacetime3 ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, a)) =
        (B ∩ {z | f z = a}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ B ∧ f z = a <;> simp [E, hz]
    have hm_a : MeasurableSet (B ∩ {z | f z = a}) := hBm.inter (hf (measurableSet_singleton a))
    rw [heq, lintegral_indicator hm_a, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hm_fn : AEMeasurable (fun a : ℝ ↦ volume (B ∩ {z | f z = a})) volume := by
    simp_rw [h1]
    exact ((measurable_const.indicator hEm).lintegral_prod_left').aemeasurable
  refine (lintegral_eq_zero_iff' hm_fn).mp ?_
  simp_rw [h1]
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure Spacetime3))
    (ν := (volume : Measure ℝ)) (f := fun z a ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, a))
    (measurable_const.indicator hEm).aemeasurable
  rw [← hswap]
  have h2 : ∀ z : Spacetime3, (∫⁻ a : ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, a)) = 0 :=
    fun z ↦ by
      by_cases hz : z ∈ B
      · have heq : (fun a : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, a)) =
            ({f z} : Set ℝ).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext a
          by_cases ha : f z = a
          · rw [indicator_of_mem (show (z, a) ∈ E from ⟨hz, ha⟩),
              indicator_of_mem (mem_singleton_iff.mpr ha.symm)]
          · rw [indicator_of_notMem (fun h : (z, a) ∈ E ↦ ha h.2),
              indicator_of_notMem (fun h : a ∈ ({f z} : Set ℝ) ↦ ha h.symm)]
        rw [heq, lintegral_indicator (measurableSet_singleton (f z)), lintegral_const,
          Measure.restrict_apply_univ, Real.volume_singleton, mul_zero]
      · have heq : (fun a : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, a)) =
            fun _ ↦ (0 : ℝ≥0∞) := by
          ext a
          exact indicator_of_notMem (fun h : (z, a) ∈ E ↦ hz h.1) (fun _ ↦ (1 : ℝ≥0∞))
        rw [heq]; exact (lintegral_const (0 : ℝ≥0∞)).trans (zero_mul _)
  simp_rw [h2]
  exact (lintegral_const (0 : ℝ≥0∞)).trans (zero_mul _)

private lemma tendsto_integral_mul_smoothPosPart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {W : α → ℝ} {ι : α → Spacetime3} {u : Spacetime3 → Vec3} {a : ℝ} {εf : ℕ → ℝ} {N₀ : ℕ}
    (hW_abs : Integrable (fun x ↦ |W x|) μ)
    (hint_lim : Integrable (fun x ↦ W x * posPart (vorticityMag u (ι x) - a)) μ)
    (hint_n : ∀ n ≥ N₀, Integrable (fun x ↦ W x * smoothPosPart a (εf n) (vorticityMag u (ι x))) μ)
    (hε_pos : ∀ n, 0 < εf n) (hε_a2 : ∀ n ≥ N₀, εf n < a / 2)
    (hε_lim : Tendsto εf atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ x, W x * smoothPosPart a (εf n) (vorticityMag u (ι x)) ∂μ)
      atTop (𝓝 (∫ x, W x * posPart (vorticityMag u (ι x) - a) ∂μ)) := by
  have hdist : ∀ n ≥ N₀,
      ‖(∫ x, W x * smoothPosPart a (εf n) (vorticityMag u (ι x)) ∂μ) -
        ∫ x, W x * posPart (vorticityMag u (ι x) - a) ∂μ‖ ≤
        (2 * ∫ x, |W x| ∂μ) * εf n := fun n hn ↦ by
    rw [← integral_sub (hint_n n hn) hint_lim]
    calc
      ‖∫ x, (W x * smoothPosPart a (εf n) (vorticityMag u (ι x)) -
          W x * posPart (vorticityMag u (ι x) - a)) ∂μ‖
        ≤ ∫ x, |W x| * (2 * εf n) ∂μ := by
          refine norm_integral_le_of_norm_le (hW_abs.mul_const (2 * εf n))
            (Eventually.of_forall fun x ↦ ?_)
          change ‖W x * smoothPosPart a (εf n) (vorticityMag u (ι x)) -
            W x * posPart (vorticityMag u (ι x) - a)‖ ≤ |W x| * (2 * εf n)
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          have hv_nn : 0 ≤ vorticityMag u (ι x) := by rw [vorticityMag_def]; exact norm_nonneg _
          exact mul_le_mul_of_nonneg_left
            (abs_smoothPosPart_sub_posPart_le (hε_pos n) (hε_a2 n hn) hv_nn) (abs_nonneg _)
      _ = (2 * ∫ x, |W x| ∂μ) * εf n := by rw [integral_mul_const]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨N₀, hdist⟩) ?_
  simpa only [mul_zero] using hε_lim.const_mul (2 * ∫ x, |W x| ∂μ)

/-- Localized finite-interval threshold identity on $\mathbb{R}^3 \times [t_0, t_1]$ for any
smooth cutoff $\varphi$ with uniform spatial compact support: for almost every threshold $a > 0$,
the localized threshold functional $\widehat{Q}_{I,\varphi}(a)$ equals the localized viscous
threshold dissipation. -/
theorem ae_localizedThresholdFunctional_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {p : Spacetime3 → ℝ} {φ : Spacetime3 → ℝ} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p)
    (ht : t₀ ≤ t₁) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSpatialSupportOn t₀ t₁ φ) :
    ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      localizedThresholdFunctional ν u φ t₀ t₁ a =
        localizedThresholdDissipation ν u φ t₀ t₁ a := by
  have hsuper_eq : ∀ s₀ s₁ a : ℝ,
      superlevelSlab u s₀ s₁ a = spacetimeSlab s₀ s₁ ∩ {z | a < vorticityMag u z} :=
    fun s₀ s₁ a ↦ by ext z; simp [superlevelSlab_def, spacetimeSlab_def]
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · refine Eventually.of_forall fun a ↦ ?_
    have hnull : volume (spacetimeSlab t₀ t₀) = 0 := by
      rw [spacetimeSlab_def, Measure.volume_eq_prod, Measure.prod_prod, Icc_self,
        Real.volume_singleton, mul_zero]
    have hnull_sup : volume (superlevelSlab u t₀ t₀ a) = 0 := by
      rw [hsuper_eq]; exact measure_mono_null inter_subset_left hnull
    have hnull_Icc : volume (Icc t₀ t₀) = 0 := by rw [Icc_self, Real.volume_singleton]
    rw [localizedThresholdFunctional_def, localizedThresholdDissipation_def, sub_self,
      Measure.restrict_eq_zero.mpr hnull, Measure.restrict_eq_zero.mpr hnull_sup,
      Measure.restrict_eq_zero.mpr hnull_Icc]
    simp
  have hcov : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioi (((m : ℝ) + 1)⁻¹) := by
    ext a; simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun ha ↦ ?_, fun ⟨m, hm⟩ ↦ lt_trans (by positivity) hm⟩
    obtain ⟨m, hm⟩ := exists_nat_gt a⁻¹
    exact ⟨m, (inv_lt_comm₀ ha (by positivity)).mp (hm.trans (by linarith))⟩
  suffices h_each : ∀ m : ℕ, ∀ᵐ a ∂volume, ((m : ℝ) + 1)⁻¹ < a →
      localizedThresholdFunctional ν u φ t₀ t₁ a =
        localizedThresholdDissipation ν u φ t₀ t₁ a by
    rw [ae_restrict_iff' measurableSet_Ioi, hcov]
    filter_upwards [ae_all_iff.mpr h_each] with a ha hm_in
    obtain ⟨m, hm⟩ := mem_iUnion.mp hm_in
    exact ha m hm
  intro m
  let b : ℝ := (((m : ℝ) + 1)⁻¹) / 2
  have hb : 0 < b := by positivity
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  obtain ⟨R, _, hφ_zero⟩ := hasCompactSpatialSupportOn_iff.mp hφ_cs
  let R₁ : ℝ := R + 1
  let B : Set Spacetime3 := closedBall (0 : Vec3) R₁ ×ˢ Icc t₀ t₁
  have hBm : MeasurableSet B := measurableSet_closedBall.prod measurableSet_Icc
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) :=
    by rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ∈ Icc t₀ t₁ ∧ b < p.2 then locSurfaceDefect φ u p.1 p.2 else 0
  have hΨ_int : Integrable Ψ ((volume : Measure ℝ).prod volume) :=
    integrable_locSurfaceDefect_slab hu hφ_cd.continuous hφ_cs hb
  let G : ℝ → ℝ := fun s ↦ ∫ t : ℝ, Ψ (t, s)
  have hG_int : Integrable G volume := hΨ_int.integral_prod_right
  have hG_eq : ∀ s : ℝ, b < s → G s = ∫ t in Icc t₀ t₁, locSurfaceDefect φ u t s :=
    fun s hs ↦ by
      have heq : (fun t : ℝ ↦ Ψ (t, s)) =
          (Icc t₀ t₁).indicator (fun t ↦ locSurfaceDefect φ u t s) := by
        ext t
        dsimp only [Ψ]
        split_ifs with hc
        · exact (indicator_of_mem hc.1 (fun t ↦ locSurfaceDefect φ u t s)).symm
        · exact (indicator_of_notMem (fun ht_m ↦ hc ⟨ht_m, hs⟩)
            (fun t ↦ locSurfaceDefect φ u t s)).symm
      dsimp only [G]; rw [heq, integral_indicator measurableSet_Icc]
  have hconv_ae : ∀ᵐ a : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ ∫ s : ℝ, scaledMollifier (((n : ℝ) + 1)⁻¹) (s - a) * G s)
        atTop (𝓝 (G a)) := by
    have hraw := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) zero_lt_one) (K := 2)
      (Eventually.of_forall fun n ↦
        (ContDiffBump.rOut_shrinking_eq_two_mul_rIn (c := (0 : ℝ)) zero_lt_one n).le)
      hG_int.locallyIntegrable
    filter_upwards [hraw] with a ha
    refine ha.congr fun n ↦ ?_
    rw [convolution_def]
    have h1 : (∫ t : ℝ, lsmul ℝ ℝ ((ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).normed
        volume t) (G (a - t))) =
        ∫ t : ℝ, scaledMollifier (((n : ℝ) + 1)⁻¹) (a - (a - t)) * G (a - t) :=
      integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only [lsmul_apply, smul_eq_mul]
        rw [sub_sub_cancel, ← scaledMollifier_inv_nat_eq_shrinking n t])
    rw [h1, integral_sub_left_eq_self
      (fun s : ℝ ↦ scaledMollifier (((n : ℝ) + 1)⁻¹) (a - s) * G s) volume a]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← scaledMollifier_neg (((n : ℝ) + 1)⁻¹) (a - s), neg_sub]
  have hlevel_ae := ae_measure_levelSet_eq_zero hBm (continuous_vorticityMag hu).measurable
  filter_upwards [hconv_ae, hlevel_ae] with a ha_conv ha_null hab_gt
  have ha_2b : 2 * b < a := by dsimp [b]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt b⁻¹
  let εf : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εf n := fun n ↦ by dsimp [εf]; positivity
  have hε_tendsto : Tendsto εf atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).congr
      fun n ↦ by simp [εf, one_div]
  have hε_lt_b : ∀ n ≥ N₀, εf n < b := fun n hn ↦ by
    dsimp [εf]
    rw [inv_lt_comm₀ (by positivity) hb]
    have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hε_lt_a2 : ∀ n ≥ N₀, εf n < a / 2 := fun n hn ↦ (hε_lt_b n hn).trans (by linarith)
  have hmoll_eq_conv : ∀ n ≥ N₀,
      (∫ z in spacetimeSlab t₀ t₁, φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      ∫ s : ℝ, scaledMollifier (εf n) (s - a) * G s := fun n hn ↦ by
    have hεn := hε_pos n
    have hεna := hε_lt_a2 n hn
    obtain ⟨_, _, hmoll_c⟩ := continuous_smoothStep_stretching hu hεn hεna
    have hint_m : IntegrableOn
        (fun z : Spacetime3 ↦ φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) (spacetimeSlab t₀ t₁) volume := by
      have heq : (fun z : Spacetime3 ↦ φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
          fun z ↦ φ z * (scaledMollifier (εf n) (vorticityMag u z - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := funext fun _ ↦ by ring
      rw [heq]
      exact integrableOn_slab_of_vanish_outside (R := R₁) (hφ_cd.continuous.mul hmoll_c)
        fun x hx t ht_m ↦ by rw [hφ_zero (x, t) ht_m (by dsimp [R₁] at hx; linarith), zero_mul]
    have hswap : (∫ z in spacetimeSlab t₀ t₁, φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
        ∫ t in Icc t₀ t₁, ∫ x : Vec3, φ (x, t) *
          scaledMollifier (εf n) (vorticityMag u (x, t) - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2 := by
      have h1 : IntegrableOn
          ((fun z : Spacetime3 ↦ φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) ∘ Prod.swap)
          (Icc t₀ t₁ ×ˢ (univ : Set Vec3)) ((volume : Measure ℝ).prod volume) := by
        have h2 : IntegrableOn
            (fun z : Spacetime3 ↦ φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
              ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
            (univ ×ˢ Icc t₀ t₁) ((volume : Measure Vec3).prod volume) := by
          rwa [← Measure.volume_eq_prod, ← spacetimeSlab_def]
        exact h2.swap
      rw [spacetimeSlab_def, Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_swap]
      change ∫ z in Icc t₀ t₁ ×ˢ (univ : Set Vec3),
        ((fun w : Spacetime3 ↦ φ w * scaledMollifier (εf n) (vorticityMag u w - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2) ∘ Prod.swap) z
        ∂(volume : Measure ℝ).prod (volume : Measure Vec3) = _
      rw [MeasureTheory.setIntegral_prod _ h1]
      simp only [Measure.restrict_univ, Function.comp_apply, Prod.swap_prod_mk]
    rw [hswap]
    have hslice_coarea : ∀ t ∈ Icc t₀ t₁,
        (∫ x : Vec3, φ (x, t) * scaledMollifier (εf n) (vorticityMag u (x, t) - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) =
        ∫ s : ℝ, scaledMollifier (εf n) (s - a) * Ψ (t, s) := fun t ht_m ↦ by
      have hφ_t_cs : HasCompactSupport (fun x : Vec3 ↦ φ (x, t)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
          rw [mem_closedBall_zero_iff]; by_contra hlt
          exact hx (hφ_zero (x, t) ht_m (lt_of_not_ge hlt).le)
      rw [coarea_mollified_slice_eq hu hφ_cd.continuous hφ_t_cs hεn hεna]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rcases le_or_gt s b with hsb | hsb
      · have hm0 : scaledMollifier (εf n) (s - a) = 0 :=
          scaledMollifier_eq_zero_of_le hεn (by
            have := hε_lt_b n hn; rw [abs_of_neg (by linarith)]; linarith)
        rw [hm0, zero_mul, zero_mul]
      · dsimp only [Ψ]
        split_ifs with hc
        · rfl
        · exact False.elim (hc ⟨ht_m, hsb⟩)
    have hIcc_eq : (∫ t in Icc t₀ t₁, ∫ x : Vec3, φ (x, t) *
          scaledMollifier (εf n) (vorticityMag u (x, t) - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) =
        ∫ t : ℝ, ∫ s : ℝ, scaledMollifier (εf n) (s - a) * Ψ (t, s) := by
      rw [setIntegral_congr_fun measurableSet_Icc hslice_coarea]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht_m ↦ by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [Pi.zero_apply, Ψ]
        split_ifs with hc
        · exact False.elim (ht_m hc.1)
        · exact mul_zero _
    obtain ⟨K_m, hKm⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
      (contDiff_scaledMollifier (εf n)).continuous.continuousOn
    have hmoll_bdd : ∀ r : ℝ, ‖scaledMollifier (εf n) r‖ ≤ max K_m 0 := fun r ↦ by
      by_cases hr : r ∈ closedBall (0 : ℝ) 1
      · exact (hKm r hr).trans (le_max_left K_m 0)
      · have hr1 : 1 < |r| := by simpa [mem_closedBall_zero_iff] using hr
        have hε1 : εf n ≤ 1 := by
          dsimp [εf]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [scaledMollifier_eq_zero_of_le hεn (hε1.trans hr1.le), norm_zero]
        exact le_max_right K_m 0
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ scaledMollifier (εf n) (p.2 - a) * Ψ p)
        ((volume : Measure ℝ).prod volume) := by
      refine (hΨ_int.norm.const_mul (max K_m 0)).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact ((((contDiff_scaledMollifier (εf n)).continuous.comp
          (continuous_snd.sub continuous_const)).measurable.mul
          (measurable_locSurfaceDefect_indicator hu hφ_cd.continuous t₀ t₁ hb))
          |>.aestronglyMeasurable)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmoll_bdd (p.2 - a)) (norm_nonneg _)
    rw [hIcc_eq, ← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
    simp_rw [integral_const_mul, G]
  have hex_c : Continuous (fun z : Spacetime3 ↦ posPart (vorticityMag u z - a)) :=
    continuous_posPart_real.comp ((continuous_vorticityMag hu).sub continuous_const)
  have hend_tendsto : ∀ t ∈ Icc t₀ t₁,
      Tendsto (fun n : ℕ ↦ ∫ x : Vec3, φ (x, t) * smoothPosPart a (εf n) (vorticityMag u (x, t)))
        atTop (𝓝 (∫ x : Vec3, φ (x, t) * posPart (vorticityMag u (x, t) - a))) :=
    fun t ht_m ↦ by
      have mk_t : ∀ (q : Spacetime3 → ℝ), Continuous q →
          Integrable (fun x : Vec3 ↦ φ (x, t) * q (x, t)) volume := fun q hqc ↦ by
        refine ((hφ_cd.continuous.mul hqc).comp
          (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_)
        rw [mem_closedBall_zero_iff]; by_contra hlt
        exact hx (by simp [hφ_zero (x, t) ht_m (lt_of_not_ge hlt).le])
      have hφ_abs : Integrable (fun x : Vec3 ↦ |φ (x, t)|) volume := by
        simpa using (mk_t (fun _ ↦ (1 : ℝ)) continuous_const).norm
      exact tendsto_integral_mul_smoothPosPart (ι := fun x : Vec3 ↦ (x, t)) hφ_abs (mk_t _ hex_c)
        (fun n hn ↦ mk_t _ (contDiff_smoothPosPart_vorticityMag hu (hε_pos n)
          (hε_lt_a2 n hn)).continuous) hε_pos hε_lt_a2 hε_tendsto
  obtain ⟨hdt_φ, hgx_φ, hlx_φ⟩ := continuous_spacetime_partials hφ_cd
  let Lφ : Spacetime3 → ℝ := fun z ↦
    deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ +
      ν * Δ (fun x ↦ φ (x, z.2)) z.1
  have hLφ_c : Continuous Lφ :=
    (hdt_φ.add (hu.continuous.inner hgx_φ)).add (continuous_const.mul hlx_φ)
  have hLφ_zero : ∀ x : Vec3, R₁ ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, Lφ (x, t) = 0 :=
    fun x hx t ht_m ↦ by
      have hxR : R < ‖x‖ := by dsimp [R₁] at hx; linarith
      have hev_x : (fun y : Vec3 ↦ φ (y, t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with y hy
        exact hφ_zero (y, t) ht_m hy.le
      have hd_cont : Continuous (fun s : ℝ ↦ deriv (fun τ ↦ φ (x, τ)) s) :=
        hdt_φ.comp (continuous_const.prodMk continuous_id)
      have hd0 : deriv (fun s ↦ φ (x, s)) t = 0 :=
        closure_minimal (fun s hs ↦ by
          have hev_s : (fun τ : ℝ ↦ φ (x, τ)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
            exact hφ_zero (x, τ) (Ioo_subset_Icc_self hτ) hxR.le
          change deriv (fun τ ↦ φ (x, τ)) s = 0
          rw [hev_s.deriv_eq, deriv_const])
          (isClosed_singleton.preimage hd_cont) (by rwa [closure_Ioo ht_lt.ne])
      dsimp only [Lφ]
      rw [hd0, gradient_eq_zero_of_eventuallyEq_const hev_x,
        laplacian_eq_zero_of_eventuallyEq_const hev_x]; simp
  have hcut_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ z in spacetimeSlab t₀ t₁,
          smoothPosPart a (εf n) (vorticityMag u z) * Lφ z)
        atTop (𝓝 (∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) * Lφ z)) := by
    have hcomm := tendsto_integral_mul_smoothPosPart (μ := volume.restrict (spacetimeSlab t₀ t₁))
      (W := Lφ) (ι := id)
      (integrableOn_slab_of_vanish_outside (R := R₁) hLφ_c.abs fun x hx t ht_m ↦ by
        simp [hLφ_zero x hx t ht_m])
      (integrableOn_slab_of_vanish_outside (R := R₁) (hLφ_c.mul hex_c) fun x hx t ht_m ↦ by
        simp [hLφ_zero x hx t ht_m])
      (fun n hn ↦ integrableOn_slab_of_vanish_outside (R := R₁)
        (hLφ_c.mul (contDiff_smoothPosPart_vorticityMag hu (hε_pos n) (hε_lt_a2 n hn)).continuous)
        fun x hx t ht_m ↦ by simp [hLφ_zero x hx t ht_m])
      hε_pos hε_lt_a2 hε_tendsto
    simpa only [mul_comm (Lφ _), id_eq] using hcomm
  have hsuper_tendsto : ∀ (Q : Spacetime3 → ℝ),
      Continuous (fun z : Spacetime3 ↦ smoothStep (b / 4) (vorticityMag u z - b) * Q z) →
      Tendsto (fun n : ℕ ↦ ∫ z in spacetimeSlab t₀ t₁,
          φ z * smoothStep (εf n) (vorticityMag u z - a) * Q z)
        atTop (𝓝 (∫ z in superlevelSlab u t₀ t₁ a, φ z * Q z)) :=
    fun Q hQ_cut_c ↦ by
      let Q_dom : Spacetime3 → ℝ := fun z ↦
        |φ z| * |smoothStep (b / 4) (vorticityMag u z - b) * Q z|
      obtain ⟨N₁, hN₁_gt⟩ := exists_nat_gt (b / 2)⁻¹
      let N₂ := max N₀ N₁
      have hε_lt_b2 : ∀ n ≥ N₂, εf n < b / 2 := fun n hn ↦ by
        dsimp [εf]
        rw [inv_lt_comm₀ (by positivity) (by positivity : 0 < b / 2)]
        have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₀ N₁).trans hn)
        linarith
      have hw₀_one : ∀ z : Spacetime3, 3 * b / 2 ≤ vorticityMag u z →
          smoothStep (b / 4) (vorticityMag u z - b) = 1 := fun z hz ↦
        smoothStep_eq_one_of_le (by positivity) (by linarith)
      have hdom_int : IntegrableOn Q_dom (spacetimeSlab t₀ t₁) volume :=
        integrableOn_slab_of_vanish_outside (R := R₁) (hφ_cd.continuous.abs.mul hQ_cut_c.abs)
          fun x hx t ht_m ↦ by
            simp [Q_dom, hφ_zero (x, t) ht_m (by dsimp [R₁] at hx; linarith)]
      have hm_super : MeasurableSet {z : Spacetime3 | a < vorticityMag u z} :=
        (isOpen_lt continuous_const (continuous_vorticityMag hu)).measurableSet
      have htarget_eq : (∫ z in superlevelSlab u t₀ t₁ a, φ z * Q z) =
          ∫ z in spacetimeSlab t₀ t₁,
            {z : Spacetime3 | a < vorticityMag u z}.indicator (fun w ↦ φ w * Q w) z := by
        rw [hsuper_eq, inter_comm, ← Measure.restrict_restrict hm_super,
          integral_indicator hm_super]
      rw [htarget_eq]
      have hae_slab : ∀ᵐ z ∂volume.restrict (spacetimeSlab t₀ t₁),
          z ∈ B → vorticityMag u z ≠ a := by
        rw [ae_restrict_iff' hm_slab]
        have hcompl : {z : Spacetime3 | z ∈ spacetimeSlab t₀ t₁ → z ∈ B → vorticityMag u z ≠ a}ᶜ
            ⊆ B ∩ {z | vorticityMag u z = a} := fun z hz ↦ by
          by_contra hnot
          exact hz fun _ hzB h_eq ↦ hnot ⟨hzB, h_eq⟩
        exact measure_mono_null hcompl ha_null
      refine (tendsto_add_atTop_iff_nat N₂).mp ?_
      have hfn_eq : ∀ k : ℕ, ∀ z : Spacetime3,
          φ z * smoothStep (εf (k + N₂)) (vorticityMag u z - a) * Q z =
          φ z * smoothStep (εf (k + N₂)) (vorticityMag u z - a) *
            (smoothStep (b / 4) (vorticityMag u z - b) * Q z) := fun k z ↦ by
        rcases lt_or_ge (vorticityMag u z) (3 * b / 2) with hlo | hhi
        · have hs0 : smoothStep (εf (k + N₂)) (vorticityMag u z - a) = 0 :=
            smoothStep_eq_zero_of_le (hε_pos _) (by
              have := hε_lt_b2 (k + N₂) (Nat.le_add_left N₂ k); linarith)
          rw [hs0]; ring
        · rw [hw₀_one z hhi]; ring
      refine tendsto_integral_of_dominated_convergence Q_dom (fun k ↦ ?_) hdom_int (fun k ↦ ?_) ?_
      · have hc : Continuous (fun z : Spacetime3 ↦
            φ z * smoothStep (εf (k + N₂)) (vorticityMag u z - a) *
              (smoothStep (b / 4) (vorticityMag u z - b) * Q z)) :=
          (hφ_cd.continuous.mul ((contDiff_smoothStep _).continuous.comp
            ((continuous_vorticityMag hu).sub continuous_const))).mul hQ_cut_c
        exact (hc.congr fun z ↦ (hfn_eq k z).symm).aestronglyMeasurable
      · refine Eventually.of_forall fun z ↦ ?_
        rw [hfn_eq k z, Real.norm_eq_abs, abs_mul, abs_mul]
        have hm := smoothStep_mem_Icc (hε_pos (k + N₂)) (vorticityMag u z - a)
        rw [abs_of_nonneg hm.1]
        calc
          |φ z| * smoothStep (εf (k + N₂)) (vorticityMag u z - a) *
              |smoothStep (b / 4) (vorticityMag u z - b) * Q z|
            ≤ |φ z| * 1 * |smoothStep (b / 4) (vorticityMag u z - b) * Q z| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm.2 (abs_nonneg _)) (abs_nonneg _)
          _ = Q_dom z := by dsimp [Q_dom]; ring
      · filter_upwards [hae_slab, ae_restrict_mem hm_slab] with z hz_ne hz_slab
        by_cases hzB : z ∈ B
        · have hne : vorticityMag u z ≠ a := hz_ne hzB
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [indicator_of_notMem (show ¬ a < vorticityMag u z from hlt.not_gt)]
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨K₁, hK₁⟩ := exists_nat_gt (a - vorticityMag u z)⁻¹
            filter_upwards [eventually_ge_atTop K₁] with k hk
            have hε_small : εf (k + N₂) < a - vorticityMag u z := by
              dsimp only [εf]
              rw [inv_lt_comm₀ (by positivity) (sub_pos.mpr hlt)]
              have hle : (K₁ : ℝ) ≤ ((k + N₂ : ℕ) : ℝ) :=
                Nat.cast_le.mpr (hk.trans (Nat.le_add_right k N₂))
              linarith
            rw [smoothStep_eq_zero_of_le (hε_pos _) (by linarith)]; ring
          · rw [indicator_of_mem (show a < vorticityMag u z from hgt)]
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨K₁, hK₁⟩ := exists_nat_gt (vorticityMag u z - a)⁻¹
            filter_upwards [eventually_ge_atTop K₁] with k hk
            have hε_small : εf (k + N₂) < vorticityMag u z - a := by
              dsimp only [εf]
              rw [inv_lt_comm₀ (by positivity) (sub_pos.mpr hgt)]
              have hle : (K₁ : ℝ) ≤ ((k + N₂ : ℕ) : ℝ) :=
                Nat.cast_le.mpr (hk.trans (Nat.le_add_right k N₂))
              linarith
            rw [smoothStep_eq_one_of_le (hε_pos _) (by linarith)]; ring
        · have hφ0 : φ z = 0 := by
            have hx_not : z.1 ∉ closedBall (0 : Vec3) R₁ :=
              fun hx ↦ hzB ⟨hx, mem_spacetimeSlab_iff.mp hz_slab⟩
            have hxR : R₁ < ‖z.1‖ := by simpa [mem_closedBall_zero_iff] using hx_not
            exact hφ_zero z (mem_spacetimeSlab_iff.mp hz_slab) (by dsimp [R₁] at hxR; linarith)
          have hind0 : {w : Spacetime3 | a < vorticityMag u w}.indicator
              (fun w ↦ φ w * Q w) z = 0 := by
            by_cases hs : a < vorticityMag u z
            · rw [indicator_of_mem hs, hφ0, zero_mul]
            · rw [indicator_of_notMem hs]
          rw [hind0]
          exact tendsto_const_nhds.congr fun k ↦ by simp [hφ0]
  obtain ⟨hstr_b_c, hbulk_b_c, _⟩ :=
    continuous_smoothStep_stretching hu (a := b) (ε := b / 4) (by positivity) (by linarith)
  have hstr_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ z in spacetimeSlab t₀ t₁,
          φ z * smoothStep (εf n) (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z)
        atTop (𝓝 (∫ z in superlevelSlab u t₀ t₁ a,
          φ z * stretchingRate u z * vorticityMag u z)) := by
    simpa only [mul_assoc] using
      hsuper_tendsto (fun z ↦ stretchingRate u z * vorticityMag u z)
        (by simpa only [mul_assoc] using hstr_b_c)
  have hbulk_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ z in spacetimeSlab t₀ t₁,
          φ z * smoothStep (εf n) (vorticityMag u z - a) * vorticityMag u z *
            velGradNormSq (spatialVelGrad (vorticityDir u) z))
        atTop (𝓝 (∫ z in superlevelSlab u t₀ t₁ a,
          φ z * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z))) := by
    simpa only [mul_assoc] using
      hsuper_tendsto (fun z ↦ vorticityMag u z *
        velGradNormSq (spatialVelGrad (vorticityDir u) z))
        (by simpa only [mul_assoc] using hbulk_b_c)
  have hmoll_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ z in spacetimeSlab t₀ t₁,
          φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
        atTop (𝓝 (∫ t in Icc t₀ t₁, locSurfaceDefect φ u t a)) := by
    rw [← hG_eq a (by linarith)]
    refine ha_conv.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    exact (hmoll_eq_conv n hn).symm
  have hLHS_tendsto :=
    (hstr_tendsto.sub ((hend_tendsto t₁ ⟨ht_lt.le, le_rfl⟩).sub
      (hend_tendsto t₀ ⟨le_rfl, ht_lt.le⟩))).add hcut_tendsto
  have hRHS_tendsto :=
    (hbulk_tendsto.const_mul ν).add (hmoll_tendsto.const_mul ν)
  have hev_eq :
      (fun n : ℕ ↦
        (∫ z in spacetimeSlab t₀ t₁,
            φ z * smoothStep (εf n) (vorticityMag u z - a) * stretchingRate u z *
              vorticityMag u z) -
          ((∫ x : Vec3, φ (x, t₁) * smoothPosPart a (εf n) (vorticityMag u (x, t₁))) -
            ∫ x : Vec3, φ (x, t₀) * smoothPosPart a (εf n) (vorticityMag u (x, t₀))) +
          ∫ z in spacetimeSlab t₀ t₁, smoothPosPart a (εf n) (vorticityMag u z) * Lφ z)
      =ᶠ[atTop]
      fun n : ℕ ↦
        ν * (∫ z in spacetimeSlab t₀ t₁, φ z * smoothStep (εf n) (vorticityMag u z - a) *
            vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
          ν * ∫ z in spacetimeSlab t₀ t₁, φ z * scaledMollifier (εf n) (vorticityMag u z - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    exact localized_smooth_threshold_slab_eq hns ht_lt hφ_cd hφ_cs (hε_pos n) (hε_lt_a2 n hn)
  rw [localizedThresholdFunctional_def, localizedThresholdDissipation_def]
  exact tendsto_nhds_unique (hLHS_tendsto.congr' hev_eq) hRHS_tendsto

/-- Moving-window finite-interval threshold identity on $\mathbb{R}^3 \times [t_0, t_1]$ for
$\varphi(x, t) = \eta(R(t)^{-1}(x - X(t)))$ with $\eta \in C_c^\infty(\mathbb{R}^3)$, smooth
center $X$, and smooth positive scale $R$, decomposing the cutoff transport-diffusion flux into
center-motion, scale-motion, and viscous profile terms. -/
theorem ae_localizedThresholdFunctional_movingWindowCutoff {ν t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ} {η : Vec3 → ℝ} {X : ℝ → Vec3} {R : ℝ → ℝ}
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (ht : t₀ ≤ t₁) (hη_cd : ContDiff ℝ ∞ η)
    (hη_cs : HasCompactSupport η) (hX : ContDiff ℝ ∞ X) (hR : ContDiff ℝ ∞ R)
    (hRpos : ∀ t ∈ Icc t₀ t₁, 0 < R t) :
    ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ z in superlevelSlab u t₀ t₁ a,
          movingWindowCutoff η X R z * stretchingRate u z * vorticityMag u z) -
        ((∫ x : Vec3, movingWindowCutoff η X R (x, t₁) * posPart (vorticityMag u (x, t₁) - a)) -
          ∫ x : Vec3, movingWindowCutoff η X R (x, t₀) * posPart (vorticityMag u (x, t₀) - a)) +
        (∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
          ((R z.2)⁻¹ * ⟪u z - deriv X z.2, ∇ η (movingWindowCoord X R z)⟫ -
            (deriv R z.2 / R z.2) *
              ⟪movingWindowCoord X R z, ∇ η (movingWindowCoord X R z)⟫ +
            ν * ((R z.2)⁻¹ ^ 2 * Δ η (movingWindowCoord X R z)))) =
      localizedThresholdDissipation ν u (movingWindowCutoff η X R) t₀ t₁ a := by
  have hne : (Icc t₀ t₁).Nonempty := nonempty_Icc.mpr ht
  obtain ⟨t_min, ht_min, hminR⟩ := isCompact_Icc.exists_isMinOn hne hR.continuous.continuousOn
  let δ : ℝ := R t_min / 2
  have hδ : 0 < δ := half_pos (hRpos t_min ht_min)
  let R_mod : ℝ → ℝ := fun t ↦ δ + smoothStep (δ / 4) (R t - 3 * δ / 2) * (R t - δ)
  have hR_mod_cd : ContDiff ℝ ∞ R_mod :=
    contDiff_const.add (((contDiff_smoothStep (δ / 4)).comp (hR.sub contDiff_const)).mul
      (hR.sub contDiff_const))
  have hR_mod_pos : ∀ t : ℝ, 0 < R_mod t := fun t ↦ by
    dsimp only [R_mod]
    rcases le_or_gt (R t) δ with hle | hgt
    · rw [smoothStep_eq_zero_of_le (by positivity) (by linarith)]; linarith
    · have hm := (smoothStep_mem_Icc (ε := δ / 4) (by positivity) (R t - 3 * δ / 2)).1
      nlinarith
  have hR_mod_eq : ∀ t : ℝ, 7 * δ / 4 < R t → R_mod t = R t := fun t hgt ↦ by
    dsimp only [R_mod]
    rw [smoothStep_eq_one_of_le (by positivity) (by linarith)]; ring
  have hR_gt_on : ∀ t ∈ Icc t₀ t₁, 7 * δ / 4 < R t := fun t ht_m ↦ by
    have : R t_min ≤ R t := hminR ht_m
    dsimp only [δ] at *; linarith
  let φ_mod : Spacetime3 → ℝ := movingWindowCutoff η X R_mod
  have hφ_mod_cd : ContDiff ℝ ∞ φ_mod := by
    change ContDiff ℝ ∞ (fun z : Spacetime3 ↦ η ((R_mod z.2)⁻¹ • (z.1 - X z.2)))
    exact hη_cd.comp (((hR_mod_cd.comp contDiff_snd).inv fun z ↦ (hR_mod_pos z.2).ne').smul
      (contDiff_fst.sub (hX.comp contDiff_snd)))
  have hφ_mod_cs : HasCompactSpatialSupportOn t₀ t₁ φ_mod :=
    hasCompactSpatialSupportOn_movingWindowCutoff ht hX.continuous.continuousOn
      hR_mod_cd.continuous.continuousOn (fun t _ ↦ hR_mod_pos t) hη_cs
  have hφ_eq_on : ∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ →
      φ_mod z = movingWindowCutoff η X R z ∧
        (fun x ↦ φ_mod (x, z.2)) = (fun x ↦ movingWindowCutoff η X R (x, z.2)) ∧
        deriv (fun s ↦ φ_mod (z.1, s)) z.2 =
          deriv (fun s ↦ movingWindowCutoff η X R (z.1, s)) z.2 := fun z hz ↦ by
    have hRt := hR_mod_eq z.2 (hR_gt_on z.2 hz)
    refine ⟨by simp [φ_mod, hRt], ?_, ?_⟩
    · funext x; simp [φ_mod, hRt]
    · have hev : (fun s : ℝ ↦ φ_mod (z.1, s)) =ᶠ[𝓝 z.2]
          fun s ↦ movingWindowCutoff η X R (z.1, s) := by
        filter_upwards [(isOpen_lt continuous_const hR.continuous).mem_nhds (hR_gt_on z.2 hz)]
          with s hs
        simp [φ_mod, hR_mod_eq s hs]
      exact hev.deriv_eq
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) :=
    by rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  filter_upwards [ae_localizedThresholdFunctional_eq hns ht hφ_mod_cd hφ_mod_cs] with a ha
  have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ a) := by
    have heq : superlevelSlab u t₀ t₁ a = spacetimeSlab t₀ t₁ ∩ {z | a < vorticityMag u z} := by
      ext z; simp [superlevelSlab_def, spacetimeSlab_def]
    rw [heq]
    exact hm_slab.inter (isOpen_lt continuous_const (continuous_vorticityMag hu)).measurableSet
  rw [localizedThresholdFunctional_def, localizedThresholdDissipation_def] at ha
  have h1 : (∫ z in superlevelSlab u t₀ t₁ a,
      φ_mod z * stretchingRate u z * vorticityMag u z) =
      ∫ z in superlevelSlab u t₀ t₁ a,
        movingWindowCutoff η X R z * stretchingRate u z * vorticityMag u z :=
    setIntegral_congr_fun hm_sup fun z hz ↦ by
      rw [(hφ_eq_on z (mem_superlevelSlab_iff.mp hz).1).1]
  have h2 : ∀ t ∈ Icc t₀ t₁,
      (∫ x : Vec3, φ_mod (x, t) * posPart (vorticityMag u (x, t) - a)) =
        ∫ x : Vec3, movingWindowCutoff η X R (x, t) * posPart (vorticityMag u (x, t) - a) :=
    fun t ht_m ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [(hφ_eq_on (x, t) ht_m).1])
  have h3 : (∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
      (deriv (fun s ↦ φ_mod (z.1, s)) z.2 + ⟪u z, ∇ (fun x ↦ φ_mod (x, z.2)) z.1⟫ +
        ν * Δ (fun x ↦ φ_mod (x, z.2)) z.1)) =
      ∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
        ((R z.2)⁻¹ * ⟪u z - deriv X z.2, ∇ η (movingWindowCoord X R z)⟫ -
          (deriv R z.2 / R z.2) *
            ⟪movingWindowCoord X R z, ∇ η (movingWindowCoord X R z)⟫ +
          ν * ((R z.2)⁻¹ ^ 2 * Δ η (movingWindowCoord X R z))) :=
    setIntegral_congr_fun hm_slab fun z hz ↦ by
      have ht_m := mem_spacetimeSlab_iff.mp hz
      obtain ⟨_, hslice, hdt⟩ := hφ_eq_on z ht_m
      rw [hdt, hslice,
        materialDeriv_movingWindowCutoff u (hX.of_le (by simp)) (hR.of_le (by simp))
          (hη_cd.of_le (by simp)) (hRpos z.2 ht_m),
        laplacian_movingWindowCutoff]
  have h4 : (∫ z in superlevelSlab u t₀ t₁ a,
      φ_mod z * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
      ∫ z in superlevelSlab u t₀ t₁ a,
        movingWindowCutoff η X R z * vorticityMag u z *
          velGradNormSq (spatialVelGrad (vorticityDir u) z) :=
    setIntegral_congr_fun hm_sup fun z hz ↦ by
      rw [(hφ_eq_on z (mem_superlevelSlab_iff.mp hz).1).1]
  have h5 : (∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
      φ_mod (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
        movingWindowCutoff η X R (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
    setIntegral_congr_fun measurableSet_Icc fun t ht_m ↦ by
      refine setIntegral_congr_fun (isClosed_singleton.preimage
        ((continuous_vorticityMag hu).comp
          (continuous_id.prodMk continuous_const))).measurableSet fun x _ ↦ ?_
      rw [(hφ_eq_on (x, t) ht_m).1]
  rw [h1, h2 t₁ ⟨ht, le_rfl⟩, h2 t₀ ⟨le_rfl, ht⟩, h3, h4, h5] at ha
  rw [localizedThresholdDissipation_def]
  exact ha

end Papers.arxiv_2605_01873
