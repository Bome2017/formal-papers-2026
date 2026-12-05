/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PaperLib.Analysis.MumfordShah.Dirichlet
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Annulus Green's identity and radial integrability estimates

Polar Green's second identity on punctured balls via `TauCeti.integral_extDeriv_annulus`, radial
Lebesgue `lintegral` and `IntegrableOn` reductions on `Metric.ball 0 r₀` via
`TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere`, and convergence / divergence of
the iterated logarithmic radial integrals appearing in Sections 3 and 4.

## Main declarations

* `Papers.arxiv_2609_02601.integral_annulus_laplacian_sub_eq_circleIntegral`: Green's second
  identity on `{z | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R}` for a test function supported in `ball c R`.
* `Papers.arxiv_2609_02601.setLIntegral_ball_radial`: exact polar `lintegral` formula for
  radial nonnegative functions on `Metric.ball 0 r₀`.
* `Papers.arxiv_2609_02601.integrableOn_ball_radial_iff`: radial `L¹` equivalence on `ball 0 r₀`.
* `Papers.arxiv_2609_02601.integrableOn_Ioo_inv_mul_log_sq`: `∫_0^{r₀} (r (log r)²)⁻¹ dr < ∞`.
* `Papers.arxiv_2609_02601.integrableOn_Ioo_inv_mul_abs_log_mul_log_sq`:
  `∫_0^{r₀} (r |log r| (log(-log r))²)⁻¹ dr < ∞`.
* `Papers.arxiv_2609_02601.integrableOn_Ioo_mul_rpow_abs_log`:
  `∫_0^{r₀} r |log(-log r)|^q dr < ∞`.
* `Papers.arxiv_2609_02601.not_integrableOn_Ioo_inv_mul_abs_log`: `p = 1` divergence for
  Theorem 1.4(4).
* `Papers.arxiv_2609_02601.not_integrableOn_Ioo_rpow_mul_log`: unified divergence for
  Theorem 1.4(1) (`p > 2`) and Theorem 1.5(1,4) (`p > 2`, `p > 1`).
-/

public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2609_02601

/-! ### Annulus Green's second identity -/

section AnnulusGreen

private def negIRotCLM : ℂ →L[ℝ] ℂ :=
  ((-Complex.I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

@[simp]
private lemma negIRotCLM_apply (v : ℂ) : negIRotCLM v = -Complex.I * v := by
  simp [negIRotCLM]

private lemma negIRotCLM_one : negIRotCLM (1 : ℂ) = -Complex.I := by
  simp

private lemma negIRotCLM_I : negIRotCLM (Complex.I : ℂ) = 1 := by
  simp

private lemma fderiv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℂ → F} {z : ℂ} (hz : z ∉ tsupport φ) : fderiv ℝ φ z = 0 := by
  have hev : φ =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  simpa using hev.fderiv_eq

/-- **Annulus Green's second identity** for a `C²` function `u : ℂ → F` on `ball c R \ {c}` and
a smooth compactly supported test function `φ : 𝓓(⟨ball c R, isOpen_ball⟩, ℝ)`. -/
theorem integral_annulus_laplacian_sub_eq_circleIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {u : ℂ → F} (hu : ContDiffOn ℝ 2 u (Metric.ball c R \ {c}))
    (φ : 𝓓(⟨Metric.ball c R, Metric.isOpen_ball⟩, ℝ)) :
    (∫ z in {z : ℂ | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R},
        Δ (φ : ℂ → ℝ) z • u z - (φ : ℂ → ℝ) z • Δ u z) =
      ε • ∫ θ in -Real.pi..Real.pi,
        ((φ : ℂ → ℝ) (circleMap c ε θ) •
            fderiv ℝ u (circleMap c ε θ) (Complex.exp (θ * I))) -
          (fderiv ℝ (φ : ℂ → ℝ) (circleMap c ε θ) (Complex.exp (θ * I)) •
            u (circleMap c ε θ)) := by
  obtain ⟨r₁, hεr₁, hr₁R, hr₁⟩ :
      ∃ r₁ : ℝ, ε < r₁ ∧ r₁ < R ∧ tsupport (φ : ℂ → ℝ) ⊆ Metric.ball c r₁ := by
    by_cases hne : (tsupport (φ : ℂ → ℝ)).Nonempty
    · obtain ⟨z₀, hz₀, hmax⟩ :=
        φ.hasCompactSupport.isCompact.exists_isMaxOn hne
          (by fun_prop : Continuous fun z : ℂ ↦ dist z c).continuousOn
      have hz₀_ball : z₀ ∈ Metric.ball c R := φ.tsupport_subset hz₀
      have hd_lt : dist z₀ c < R := Metric.mem_ball.mp hz₀_ball
      refine ⟨max ((dist z₀ c + R) / 2) ((ε + R) / 2), ?_, ?_, fun z hz ↦ ?_⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact max_lt (by linarith) (by linarith)
      · rw [Metric.mem_ball]
        exact lt_of_le_of_lt (hmax hz) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨(ε + R) / 2, by linarith, by linarith, by simp [hne]⟩
  let A_R : Set ℂ := {z : ℂ | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R}
  let A_r1 : Set ℂ := {z : ℂ | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r₁}
  have hmeasR : MeasurableSet A_R :=
    (measurableSet_le measurable_const
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_le
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable measurable_const)
  have hmeasr1 : MeasurableSet A_r1 :=
    (measurableSet_le measurable_const
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_le
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable measurable_const)
  have hsub_int :
      (∫ z in A_R, Δ (φ : ℂ → ℝ) z • u z - (φ : ℂ → ℝ) z • Δ u z) =
        ∫ z in A_r1, Δ (φ : ℂ → ℝ) z • u z - (φ : ℂ → ℝ) z • Δ u z := by
    rw [← integral_indicator hmeasR, ← integral_indicator hmeasr1]
    congr 1
    ext z
    by_cases hzr1 : z ∈ A_r1
    · have hzR : z ∈ A_R := ⟨hzr1.1, hzr1.2.trans hr₁R.le⟩
      simp [hzr1, hzR]
    · by_cases hzR : z ∈ A_R
      · have hnot : z ∉ Metric.ball c r₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          intro hlt
          exact hzr1 ⟨hzR.1, hlt.le⟩
        have hnot_ts : z ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hnot (hr₁ h)
        have hφ0 : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
        have hΔ0 : Δ (φ : ℂ → ℝ) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hnot_ts (TauCeti.tsupport_laplacian_subset (φ : ℂ → ℝ) h)
        simp [hzr1, hzR, hφ0, hΔ0]
      · simp [hzr1, hzR]
  rw [hsub_int]
  let L_of : (ℂ →L[ℝ] F) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] F) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := F)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let ω₀ : ℂ → ℂ →L[ℝ] F := fun z ↦
    ContinuousLinearMap.smulRightL ℝ ℂ F ((fderiv ℝ (φ : ℂ → ℝ) z).comp negIRotCLM) (u z) -
      (φ : ℂ → ℝ) z • ((fderiv ℝ u z).comp negIRotCLM)
  let ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F := fun z ↦ L_of (ω₀ z)
  have hω_sub : A_r1 ⊆ Metric.ball c R \ {c} := fun z hz ↦ by
    refine ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_le_of_lt hz.2 hr₁R), ?_⟩
    intro hzc
    subst hzc
    have h0 := hz.1
    rw [sub_self, norm_zero] at h0
    linarith
  have hopen_punc : IsOpen (Metric.ball c R \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hω_cd : ∀ z ∈ A_r1, ContDiffAt ℝ 1 ω z := fun z hz ↦ by
    have hz_in : z ∈ Metric.ball c R \ {c} := hω_sub hz
    have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hopen_punc.mem_nhds hz_in)
    have hDu : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu2.fderiv_right (by norm_num)
    have hφ2 : ContDiffAt ℝ 2 (φ : ℂ → ℝ) z :=
      (φ.contDiff.contDiffAt (x := z)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hDφ : ContDiffAt ℝ 1 (fderiv ℝ (φ : ℂ → ℝ)) z := hφ2.fderiv_right (by norm_num)
    have hφ1 : ContDiffAt ℝ 1 (φ : ℂ → ℝ) z :=
      (φ.contDiff.contDiffAt (x := z)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hu1 : ContDiffAt ℝ 1 u z := hu2.of_le (by norm_num)
    have hcomp_φ : ContDiffAt ℝ 1 (fun w ↦ (fderiv ℝ (φ : ℂ → ℝ) w).comp negIRotCLM) z :=
      hDφ.clm_comp contDiffAt_const
    have hcomp_u : ContDiffAt ℝ 1 (fun w ↦ (fderiv ℝ u w).comp negIRotCLM) z :=
      hDu.clm_comp contDiffAt_const
    have hterm1 : ContDiffAt ℝ 1
        (fun w ↦ ContinuousLinearMap.smulRightL ℝ ℂ F
          ((fderiv ℝ (φ : ℂ → ℝ) w).comp negIRotCLM) (u w)) z :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ F).isBoundedBilinearMap.contDiff.contDiffAt.comp₂
        hcomp_φ hu1)
    have hterm2 : ContDiffAt ℝ 1
        (fun w ↦ (φ : ℂ → ℝ) w • ((fderiv ℝ u w).comp negIRotCLM)) z :=
      hφ1.smul hcomp_u
    exact L_of.contDiff.contDiffAt.comp z (hterm1.sub hterm2)
  have hstokes := TauCeti.integral_extDeriv_annulus (ω := ω) c hε.le (hεr₁.le) hω_cd
  have hω_ext : EqOn (fun z ↦ extDeriv ω z ![1, I])
      (fun z ↦ Δ (φ : ℂ → ℝ) z • u z - (φ : ℂ → ℝ) z • Δ u z) A_r1 := fun z hz ↦ by
    have hz_in : z ∈ Metric.ball c R \ {c} := hω_sub hz
    have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hopen_punc.mem_nhds hz_in)
    have hDu_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hu_diff : DifferentiableAt ℝ u z :=
      (hu2.of_le (by norm_num)).differentiableAt one_ne_zero
    have hφ2 : ContDiffAt ℝ 2 (φ : ℂ → ℝ) z :=
      (φ.contDiff.contDiffAt (x := z)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hDφ_diff : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) z :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hφ_diff : DifferentiableAt ℝ (φ : ℂ → ℝ) z :=
      hφ2.differentiableAt (by norm_num)
    have hω_diff : DifferentiableAt ℝ ω z := (hω_cd z hz).differentiableAt one_ne_zero
    dsimp only
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hω_diff]
    have hωI : (fun y ↦ ω y (fun _ ↦ I)) =
        fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y 1 • u y - (φ : ℂ → ℝ) y • fderiv ℝ u y 1 := by
      ext y
      simp [ω, L_of, ω₀]
    have hω1 : (fun y ↦ ω y (fun _ ↦ (1 : ℂ))) =
        fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y (-I) • u y - (φ : ℂ → ℝ) y • fderiv ℝ u y (-I) := by
      ext y
      simp [ω, L_of, ω₀]
    have hdI_eval :
        fderiv ℝ (fun y ↦ ω y (fun _ ↦ I)) z 1 =
          fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y 1) z 1 • u z -
            (φ : ℂ → ℝ) z • fderiv ℝ (fun y ↦ fderiv ℝ u y 1) z 1 := by
      rw [hωI]
      have h1 := (hDφ_diff.clm_apply (differentiableAt_const (1 : ℂ))).hasFDerivAt.smul
        hu_diff.hasFDerivAt
      have h2 := hφ_diff.hasFDerivAt.smul
        (hDu_diff.clm_apply (differentiableAt_const (1 : ℂ))).hasFDerivAt
      have hsub := (h1.sub h2).fderiv
      have hsub1 := DFunLike.congr_fun hsub 1
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hsub1
      change fderiv ℝ ((fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y 1) • u -
        (φ : ℂ → ℝ) • fun y ↦ fderiv ℝ u y 1) z 1 = _
      rw [hsub1]
      abel
    have hd1_eval :
        fderiv ℝ (fun y ↦ ω y (fun _ ↦ (1 : ℂ))) z I =
          -(fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y I) z I • u z) +
            (φ : ℂ → ℝ) z • fderiv ℝ (fun y ↦ fderiv ℝ u y I) z I := by
      rw [hω1]
      have hneg : ∀ y, fderiv ℝ (φ : ℂ → ℝ) y (-I) = -fderiv ℝ (φ : ℂ → ℝ) y I := fun y ↦
        (fderiv ℝ (φ : ℂ → ℝ) y).map_neg I
      have hnegu : ∀ y, fderiv ℝ u y (-I) = -fderiv ℝ u y I := fun y ↦
        (fderiv ℝ u y).map_neg I
      simp only [hneg, hnegu, smul_neg, sub_neg_eq_add]
      have h1 := ((hDφ_diff.clm_apply (differentiableAt_const (I : ℂ))).hasFDerivAt.neg).smul
        hu_diff.hasFDerivAt
      have h2 := hφ_diff.hasFDerivAt.smul
        (hDu_diff.clm_apply (differentiableAt_const (I : ℂ))).hasFDerivAt
      have hadd := (h1.add h2).fderiv
      have haddI := DFunLike.congr_fun hadd I
      simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply,
        ContinuousLinearMap.smulRight_apply] at haddI
      change fderiv ℝ ((-(fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y I)) • u +
        (φ : ℂ → ℝ) • fun y ↦ fderiv ℝ u y I) z I = _
      rw [haddI]
      simp only [neg_smul]
      abel
    rw [hdI_eval, hd1_eval,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDφ_diff,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDu_diff,
      add_smul, smul_add]
    abel
  have h_outer :
      (∫ θ in -Real.pi..Real.pi, ω (circleMap c r₁ θ) (fun _ ↦ circleMap 0 r₁ θ * I)) = 0 := by
    have hzero : ∀ θ, ω (circleMap c r₁ θ) (fun _ ↦ circleMap 0 r₁ θ * I) = 0 := fun θ ↦ by
      have hnot : circleMap c r₁ θ ∉ Metric.ball c r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
          abs_of_nonneg (hε.le.trans hεr₁.le)]
        exact lt_irrefl r₁
      have hnot_ts : circleMap c r₁ θ ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hnot (hr₁ h)
      have hφ0 : (φ : ℂ → ℝ) (circleMap c r₁ θ) = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
      have hDφ0 : fderiv ℝ (φ : ℂ → ℝ) (circleMap c r₁ θ) = 0 :=
        fderiv_eq_zero_of_notMem_tsupport hnot_ts
      simp [ω, L_of, ω₀, hφ0, hDφ0]
    simp [hzero]
  have h_inner :
      -(∫ θ in -Real.pi..Real.pi, ω (circleMap c ε θ) (fun _ ↦ circleMap 0 ε θ * I)) =
        ε • ∫ θ in -Real.pi..Real.pi,
          ((φ : ℂ → ℝ) (circleMap c ε θ) •
              fderiv ℝ u (circleMap c ε θ) (Complex.exp (θ * I))) -
            (fderiv ℝ (φ : ℂ → ℝ) (circleMap c ε θ) (Complex.exp (θ * I)) •
              u (circleMap c ε θ)) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcirc : circleMap 0 ε θ * I = ε • (I * Complex.exp (θ * I)) := by
      simp [circleMap, Complex.real_smul]
      ring
    have hrot : negIRotCLM (circleMap 0 ε θ * I) = ε • Complex.exp (θ * I) := by
      rw [hcirc, negIRotCLM.map_smul, negIRotCLM_apply]
      have hII : -Complex.I * (Complex.I * Complex.exp (θ * I)) = Complex.exp (θ * I) := by
        calc -Complex.I * (Complex.I * Complex.exp (θ * I))
            = (-(Complex.I * Complex.I)) * Complex.exp (θ * I) := by ring
          _ = Complex.exp (θ * I) := by simp [Complex.I_mul_I]
      rw [hII]
    simp only [ω, L_of, ω₀, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousAlternatingMap.ofSubsingletonLIE_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      sub_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_apply, hrot, map_smul]
    simp only [smul_sub, neg_sub]
    rw [smul_comm ((φ : ℂ → ℝ) (circleMap c ε θ)) ε _, smul_assoc ε]
  rw [← setIntegral_congr_fun hmeasr1 hω_ext, hstokes, h_outer, zero_sub, h_inner]

end AnnulusGreen

/-! ### Polar reduction for radial functions -/

section RadialMeasures

/-- The Lebesgue `lintegral` of a radial measurable function `g ‖w‖` on `Metric.ball 0 r₀` equals
`2π * ∫⁻ r in Ioo 0 r₀, ofReal r * g r`. -/
theorem setLIntegral_ball_radial {r₀ : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in Metric.ball (0 : ℂ) r₀, g ‖w‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo 0 r₀, ENNReal.ofReal r * g r := by
  have hcomp : Measurable fun w : ℂ ↦ g ‖w‖ := hg.comp continuous_norm.measurable
  rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere 0 r₀ hcomp]
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hfin]
  simp only [Nat.add_one_sub_one]
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal r * g r) := ENNReal.measurable_ofReal.mul hg
  rw [← lintegral_const_mul (ENNReal.ofReal (2 * Real.pi)) hm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := hr.1
  have hconst : ∫⁻ y in Metric.sphere (0 : ℂ) r, g ‖y‖ ∂(μHE[1] : Measure ℂ) =
      g r * (μHE[1] : Measure ℂ) (Metric.sphere (0 : ℂ) r) := by
    have heq : EqOn (fun y : ℂ ↦ g ‖y‖) (fun _ ↦ g r) (Metric.sphere (0 : ℂ) r) := fun y hy ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hy
      dsimp only
      rw [hy]
    rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet heq, setLIntegral_const]
  rw [hconst, Measure.euclideanHausdorffMeasure_one, MeasureTheory.hausdorffMeasure_one_sphere,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- A measurable radial function `w ↦ g ‖w‖` is integrable on `Metric.ball 0 r₀` if and only if
`r ↦ r * g r` is integrable on `Ioo 0 r₀`. -/
theorem integrableOn_ball_radial_iff {r₀ : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    IntegrableOn (fun w : ℂ ↦ g ‖w‖) (Metric.ball (0 : ℂ) r₀) ↔
      IntegrableOn (fun r : ℝ ↦ r * g r) (Ioo 0 r₀) := by
  have hm1 : AEStronglyMeasurable (fun w : ℂ ↦ g ‖w‖) (volume.restrict (Metric.ball 0 r₀)) :=
    (hg.comp continuous_norm.measurable).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun r : ℝ ↦ r * g r) (volume.restrict (Ioo 0 r₀)) :=
    (measurable_id.mul hg).aestronglyMeasurable
  have hlin :
      (∫⁻ w in Metric.ball (0 : ℂ) r₀, ENNReal.ofReal ‖g ‖w‖‖) =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo 0 r₀, ENNReal.ofReal ‖r * g r‖ := by
    have h1 := setLIntegral_ball_radial (r₀ := r₀) (g := fun r ↦ ENNReal.ofReal ‖g r‖)
      (ENNReal.measurable_ofReal.comp hg.norm)
    rw [h1]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1, ENNReal.ofReal_mul hr.1.le]
  have hlt : (∫⁻ w in Metric.ball (0 : ℂ) r₀, ENNReal.ofReal ‖g ‖w‖‖ < ∞) ↔
      ∫⁻ r in Ioo 0 r₀, ENNReal.ofReal ‖r * g r‖ < ∞ := by
    rw [hlin]
    have hpi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hpi_ne : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.mul_lt_top_iff.trans
      ⟨fun h ↦ h.elim (fun h1 ↦ h1.2)
        (fun h2 ↦ h2.elim (fun h0 ↦ False.elim (hpi_pos.ne' h0))
          (fun h0 ↦ h0 ▸ zero_lt_one.trans_le le_top)),
       fun h ↦ Or.inl ⟨hpi_ne.lt_top, h⟩⟩
  exact ⟨fun h ↦ ⟨hm2, (hasFiniteIntegral_iff_norm _).mpr
      (hlt.mp ((hasFiniteIntegral_iff_norm _).mp h.hasFiniteIntegral))⟩,
    fun h ↦ ⟨hm1, (hasFiniteIntegral_iff_norm _).mpr
      (hlt.mpr ((hasFiniteIntegral_iff_norm _).mp h.hasFiniteIntegral))⟩⟩

end RadialMeasures

/-! ### Elementary 1D radial integrability and divergence lemmas -/

section RadialIntegrals

/-- `(r * (log r)^2)⁻¹` is integrable on `Ioo 0 r₀` for `0 < r₀ < 1`. -/
theorem integrableOn_Ioo_inv_mul_log_sq {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    IntegrableOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Ioo 0 r₀) := by
  let F : ℝ → ℝ := fun r ↦ -(Real.log r)⁻¹
  let f : ℝ → ℝ := fun r ↦ (r * (Real.log r) ^ 2)⁻¹
  have hF_cont : ∀ a ∈ Ioo 0 r₀, ContinuousOn F (Icc a r₀) := fun a ha x hx ↦ by
    have hx0 : 0 < x := ha.1.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hr₁
    exact ((Real.continuousAt_log hx0.ne').inv₀
      (Real.log_ne_zero_of_pos_of_ne_one hx0 hx1.ne)).neg.continuousWithinAt
  have hd : ∀ a ∈ Ioo 0 r₀, ∀ x ∈ Ioo a r₀, HasDerivAt F (f x) x := fun a ha x hx ↦ by
    have hx0 : 0 < x := ha.1.trans hx.1
    have hx1 : x < 1 := hx.2.trans hr₁
    have hlog_ne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 hx1.ne
    have hd1 := ((Real.hasDerivAt_log hx0.ne').inv hlog_ne).neg
    convert hd1 using 1
    dsimp only [f]
    field_simp [hx0.ne', hlog_ne]
  have hf_nn : ∀ x ∈ Ioc 0 r₀, 0 ≤ f x := fun x hx ↦ by
    dsimp only [f]
    positivity [hx.1]
  have hbound : ∀ a ∈ Ioo 0 r₀, F r₀ - F a ≤ -(Real.log r₀)⁻¹ := fun a ha ↦ by
    have hlog_a : Real.log a < 0 := Real.log_neg ha.1 (ha.2.trans hr₁)
    have hFa : 0 < F a := by
      dsimp only [F]
      exact neg_pos.mpr (inv_lt_zero.mpr hlog_a)
    dsimp only [F]
    linarith [hFa]
  have hn2 : ∀ n : ℕ, (1 : ℝ) < (n : ℝ) + 2 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq : ∀ n : ℕ, IntegrableOn f (Ioc (r₀ / (n + 2 : ℝ)) r₀) := fun n ↦
    intervalIntegral.integrableOn_deriv_of_nonneg
      (hF_cont _ ⟨div_pos hr₀ (by positivity), div_lt_self hr₀ (hn2 n)⟩)
      (hd _ ⟨div_pos hr₀ (by positivity), div_lt_self hr₀ (hn2 n)⟩)
      fun x hx ↦ hf_nn x ⟨lt_trans (div_pos hr₀ (by positivity)) hx.1, hx.2.le⟩
  have hnorm : ∀ n : ℕ, ∫ x in Ioc (r₀ / (n + 2 : ℝ)) r₀, ‖f x‖ ≤ -(Real.log r₀)⁻¹ := fun n ↦ by
    have ha : r₀ / (n + 2 : ℝ) ∈ Ioo 0 r₀ :=
      ⟨div_pos hr₀ (by positivity), div_lt_self hr₀ (hn2 n)⟩
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ha.2.le
      (hF_cont _ ha) (hd _ ha) fun x hx ↦ hf_nn x ⟨ha.1.trans hx.1, hx.2.le⟩
    rw [intervalIntegral.integral_of_le ha.2.le] at hftc
    have heq : ∫ x in Ioc (r₀ / (n + 2 : ℝ)) r₀, ‖f x‖ =
        ∫ x in Ioc (r₀ / (n + 2 : ℝ)) r₀, f x := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (hf_nn x ⟨ha.1.trans hx.1, hx.2⟩)]
    rw [heq, hftc]
    exact hbound _ ha
  have htend : Tendsto (fun n : ℕ ↦ r₀ / (n + 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact (MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    hseq htend (Filter.Eventually.of_forall hnorm)).mono_set Ioo_subset_Ioc_self

/-- `(r * |log r| * (log(-log r))^2)⁻¹` is integrable on `Ioo 0 r₀` for `0 < r₀ < exp (-1)`. -/
theorem integrableOn_Ioo_inv_mul_abs_log_mul_log_sq {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ < Real.exp (-1)) :
    IntegrableOn (fun r : ℝ ↦ (r * |Real.log r| * (Real.log (-Real.log r)) ^ 2)⁻¹)
      (Ioo 0 r₀) := by
  let F : ℝ → ℝ := fun r ↦ (Real.log (-Real.log r))⁻¹
  let f : ℝ → ℝ := fun r ↦ (r * |Real.log r| * (Real.log (-Real.log r)) ^ 2)⁻¹
  have hlog_gt1 : ∀ x ∈ Ioo 0 r₀, 1 < -Real.log x := fun x hx ↦ by
    have hlt : Real.log x < -1 := (Real.log_lt_iff_lt_exp hx.1).mpr (hx.2.trans hr₁)
    linarith
  have hF_cont : ∀ a ∈ Ioo 0 r₀, ContinuousOn F (Icc a r₀) := fun a ha x hx ↦ by
    have hx0 : 0 < x := ha.1.trans_le hx.1
    have hx_exp : x < Real.exp (-1) := hx.2.trans_lt hr₁
    have h1 : 1 < -Real.log x := by linarith [(Real.log_lt_iff_lt_exp hx0).mpr hx_exp]
    have hll_pos : 0 < Real.log (-Real.log x) := Real.log_pos h1
    exact ((Real.continuousAt_log (by linarith : -Real.log x ≠ 0)).comp
      (f := fun t ↦ -Real.log t) ((Real.continuousAt_log hx0.ne').neg)).inv₀
        hll_pos.ne' |>.continuousWithinAt
  have hd : ∀ a ∈ Ioo 0 r₀, ∀ x ∈ Ioo a r₀, HasDerivAt F (f x) x := fun a ha x hx ↦ by
    have hx0 : 0 < x := ha.1.trans hx.1
    have hx_exp : x < Real.exp (-1) := hx.2.trans hr₁
    have h1 : 1 < -Real.log x := by linarith [(Real.log_lt_iff_lt_exp hx0).mpr hx_exp]
    have hll_pos : 0 < Real.log (-Real.log x) := Real.log_pos h1
    have hlog_neg : Real.log x < 0 := by linarith
    have hd_l : HasDerivAt (fun t ↦ -Real.log t) (-x⁻¹) x := (Real.hasDerivAt_log hx0.ne').neg
    have hd_ll : HasDerivAt (fun t ↦ Real.log (-Real.log t)) ((-Real.log x)⁻¹ * -x⁻¹) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (by linarith : -Real.log x ≠ 0)).comp x hd_l
    have hd_inner : HasDerivAt (fun t ↦ Real.log (-Real.log t)) (-(x * (-Real.log x))⁻¹) x :=
      hd_ll.congr_deriv (by field_simp [hx0.ne', hlog_neg.ne])
    have hd_F : HasDerivAt F (-(-(x * (-Real.log x))⁻¹) / (Real.log (-Real.log x)) ^ 2) x :=
      hd_inner.inv hll_pos.ne'
    refine hd_F.congr_deriv ?_
    dsimp only [f]
    rw [abs_of_neg hlog_neg]
    field_simp [hx0.ne', hlog_neg.ne, hll_pos.ne']
  have hf_nn : ∀ x ∈ Ioc 0 r₀, 0 ≤ f x := fun x hx ↦ by
    dsimp only [f]
    positivity [hx.1]
  have hn2 : ∀ n : ℕ, (1 : ℝ) < (n : ℝ) + 2 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq : ∀ n : ℕ, IntegrableOn f (Ioc (r₀ / (n + 2 : ℝ)) r₀) := fun n ↦
    intervalIntegral.integrableOn_deriv_of_nonneg
      (hF_cont _ ⟨div_pos hr₀ (by positivity), div_lt_self hr₀ (hn2 n)⟩)
      (hd _ ⟨div_pos hr₀ (by positivity), div_lt_self hr₀ (hn2 n)⟩)
      fun x hx ↦ hf_nn x ⟨lt_trans (div_pos hr₀ (by positivity)) hx.1, hx.2.le⟩
  have hnorm : ∀ n : ℕ,
      ∫ x in Ioc (r₀ / (n + 2 : ℝ)) r₀, ‖f x‖ ≤ (Real.log (-Real.log r₀))⁻¹ := fun n ↦ by
    have ha : r₀ / (n + 2 : ℝ) ∈ Ioo 0 r₀ :=
      ⟨div_pos hr₀ (by positivity), div_lt_self hr₀ (hn2 n)⟩
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ha.2.le
      (hF_cont _ ha) (hd _ ha) fun x hx ↦ hf_nn x ⟨ha.1.trans hx.1, hx.2.le⟩
    rw [intervalIntegral.integral_of_le ha.2.le] at hftc
    have heq : ∫ x in Ioc (r₀ / (n + 2 : ℝ)) r₀, ‖f x‖ =
        ∫ x in Ioc (r₀ / (n + 2 : ℝ)) r₀, f x := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (hf_nn x ⟨ha.1.trans hx.1, hx.2⟩)]
    rw [heq, hftc]
    have h1a : 1 < -Real.log (r₀ / (n + 2 : ℝ)) := hlog_gt1 _ ha
    have hlla : 0 < Real.log (-Real.log (r₀ / (n + 2 : ℝ))) := Real.log_pos h1a
    have hinv_pos : 0 < F (r₀ / (n + 2 : ℝ)) := inv_pos.mpr hlla
    dsimp only [F] at hinv_pos ⊢
    linarith [hinv_pos]
  have htend : Tendsto (fun n : ℕ ↦ r₀ / (n + 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact (MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    hseq htend (Filter.Eventually.of_forall hnorm)).mono_set Ioo_subset_Ioc_self

private lemma tendsto_neg_log_rpow_mul_rpow_nhdsGT_zero {α k : ℝ} (hα : 0 < α) (hk : 0 ≤ k) :
    Tendsto (fun r : ℝ ↦ r ^ α * (-Real.log r) ^ k) (𝓝[>] 0) (𝓝 0) := by
  by_cases hk0 : k = 0
  · subst hk0
    simpa [Real.zero_rpow hα.ne'] using
      ((continuous_id.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr hα.le)).tendsto.mono_left
        nhdsWithin_le_nhds
  · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero (r := α / k) (div_pos hα hkpos)
    have h2 := (h1.neg.rpow_const (Or.inr hk)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      simp only [neg_mul_eq_neg_mul]
      have hneg_r : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
      rw [Real.mul_rpow hneg_r (Real.rpow_nonneg hr.1.le _),
        ← Real.rpow_mul hr.1.le, div_mul_cancel₀ α hkpos.ne', mul_comm])
    simpa [Real.zero_rpow hkpos.ne'] using h2

/-- `r * |log(-log r)|^q` is integrable on `Ioo 0 r₀` for `0 < r₀ < exp (-1)` and `0 ≤ q`. -/
theorem integrableOn_Ioo_mul_rpow_abs_log_log {r₀ q : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ < Real.exp (-1)) (hq : 0 ≤ q) :
    IntegrableOn (fun r : ℝ ↦ r * |Real.log (-Real.log r)| ^ q) (Ioo 0 r₀) := by
  have hlim : Tendsto (fun r : ℝ ↦ r * (-Real.log r) ^ q) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_neg_log_rpow_mul_rpow_nhdsGT_zero (α := 1) one_pos hq
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 zero_lt_one
  let δ₀ := min r₀ δ
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀ hδ0
  have hbdd_left : ∀ r ∈ Ioo 0 δ₀, ‖r * |Real.log (-Real.log r)| ^ q‖ ≤ 1 := fun r hr ↦ by
    have hr1 : 1 < -Real.log r := by
      linarith [(Real.log_lt_iff_lt_exp hr.1).mpr ((hr.2.trans_le (min_le_left r₀ δ)).trans hr₁)]
    have hll_pos : 0 < Real.log (-Real.log r) := Real.log_pos hr1
    have hll_le : Real.log (-Real.log r) ≤ -Real.log r :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hnorm : ‖r * |Real.log (-Real.log r)| ^ q‖ = r * (Real.log (-Real.log r)) ^ q := by
      rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (by positivity)), abs_of_pos hll_pos]
    rw [hnorm]
    calc r * (Real.log (-Real.log r)) ^ q
        ≤ r * (-Real.log r) ^ q :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hll_pos.le hll_le hq) hr.1.le
      _ ≤ ‖r * (-Real.log r) ^ q‖ := le_abs_self _
      _ ≤ 1 := by
        have hrδ : r < δ := hr.2.trans_le (show δ₀ ≤ δ from min_le_right r₀ δ)
        have hdist := hδ hr.1 (by simpa [Real.dist_eq, abs_of_pos hr.1] using hrδ)
        simpa [Real.dist_eq, sub_zero, Real.norm_eq_abs] using hdist.le
  have hcont : ContinuousOn (fun r : ℝ ↦ r * |Real.log (-Real.log r)| ^ q)
      (Ioo 0 (Real.exp (-1))) := by
    intro r hr
    have h1 : 1 < -Real.log r := by linarith [(Real.log_lt_iff_lt_exp hr.1).mpr hr.2]
    have hll_pos : 0 < Real.log (-Real.log r) := Real.log_pos h1
    have hc0 : ContinuousAt (fun t : ℝ ↦ -Real.log t) r := (Real.continuousAt_log hr.1.ne').neg
    have hc1 : ContinuousAt (fun t : ℝ ↦ Real.log (-Real.log t)) r := by
      simpa only [Function.comp_def] using
        ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ -Real.log t)
          (Real.continuousAt_log (by linarith : -Real.log r ≠ 0)) hc0
    exact (continuousAt_id.mul (hc1.abs.rpow_const
      (Or.inl (abs_ne_zero.mpr hll_pos.ne')))).continuousWithinAt
  have hsplit : Ioo 0 r₀ = Ioo 0 δ₀ ∪ Ico δ₀ r₀ := by
    ext r
    simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro hr
      by_cases h : r < δ₀
      · exact Or.inl ⟨hr.1, h⟩
      · exact Or.inr ⟨not_lt.mp h, hr.2⟩
    · rintro (hr | hr)
      · exact ⟨hr.1, hr.2.trans_le (min_le_left r₀ δ)⟩
      · exact ⟨hδ₀_pos.trans_le hr.1, hr.2⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have : IsFiniteMeasure (volume.restrict (Ioo 0 δ₀)) := ⟨by simp [Real.volume_Ioo]⟩
    refine ⟨(hcont.mono (Ioo_subset_Ioo_right
      ((min_le_left r₀ δ).trans hr₁.le))).aestronglyMeasurable measurableSet_Ioo,
      HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    exact ae_restrict_of_forall_mem measurableSet_Ioo hbdd_left
  · have hsub_cc : Icc δ₀ r₀ ⊆ Ioo 0 (Real.exp (-1)) := fun r hr ↦
      ⟨hδ₀_pos.trans_le hr.1, hr.2.trans_lt hr₁⟩
    exact ((hcont.mono hsub_cc).integrableOn_Icc).mono_set Ico_subset_Icc_self

/-- `(r * |log r|)⁻¹` is NOT integrable on `Ioo 0 r₀` for `0 < r₀ < 1`. -/
theorem not_integrableOn_Ioo_inv_mul_abs_log {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    ¬ IntegrableOn (fun r : ℝ ↦ (r * |Real.log r|)⁻¹) (Ioo 0 r₀) := by
  intro hint
  let f : ℝ → ℝ := fun r ↦ (r * |Real.log r|)⁻¹
  let F : ℝ → ℝ := fun r ↦ -Real.log (-Real.log r)
  have hlog_r0_neg : Real.log r₀ < 0 := Real.log_neg hr₀ hr₁
  let M : ℝ := max 1 (∫ x in Ioo 0 r₀, f x)
  let K : ℝ := M + max 0 (Real.log (-Real.log r₀)) + 1 + (-Real.log r₀)
  let a : ℝ := Real.exp (-Real.exp K)
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hlog_a : Real.log a = -Real.exp K := Real.log_exp _
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt_r0 : a < r₀ := by
    rw [← Real.log_lt_log_iff ha_pos hr₀, hlog_a]
    have h1 : K + 1 ≤ Real.exp K := Real.add_one_le_exp K
    have hK_ge : -Real.log r₀ + 1 ≤ K := by
      dsimp only [K]
      linarith [le_max_left (0 : ℝ) (Real.log (-Real.log r₀)),
        le_max_left (1 : ℝ) (∫ x in Ioo 0 r₀, f x)]
    linarith
  have hF_cont : ContinuousOn F (Icc a r₀) := fun x hx ↦ by
    have hx0 : 0 < x := ha_pos.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hr₁
    have hneg : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx1)
    exact ((Real.continuousAt_log hneg.ne').comp (f := fun t ↦ -Real.log t)
      ((Real.continuousAt_log hx0.ne').neg)).neg.continuousWithinAt
  have hd : ∀ x ∈ Ioo a r₀, HasDerivAt F (f x) x := fun x hx ↦ by
    have hx0 : 0 < x := ha_pos.trans hx.1
    have hx1 : x < 1 := hx.2.trans hr₁
    have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
    have hd_l : HasDerivAt (fun t ↦ -Real.log t) (-x⁻¹) x := (Real.hasDerivAt_log hx0.ne').neg
    have hd_ll : HasDerivAt (fun t ↦ Real.log (-Real.log t)) ((-Real.log x)⁻¹ * -x⁻¹) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (by linarith : -Real.log x ≠ 0)).comp x hd_l
    have hd_F : HasDerivAt F (-((-Real.log x)⁻¹ * -x⁻¹)) x :=
      hd_ll.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hd_F.congr_deriv ?_
    dsimp only [f]
    rw [abs_of_neg hlog_neg]
    field_simp [hx0.ne', hlog_neg.ne]
  have hf_nn : ∀ x ∈ Ioo a r₀, 0 ≤ f x := fun x hx ↦ by
    dsimp only [f]
    positivity [ha_pos.trans hx.1]
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ha_lt_r0.le
    hF_cont hd hf_nn
  rw [intervalIntegral.integral_of_le ha_lt_r0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
  have hmono : ∫ x in Ioo a r₀, f x ≤ ∫ x in Ioo 0 r₀, f x :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      dsimp only [f]; positivity [hx.1]) (Eventually.of_forall (Ioo_subset_Ioo_left ha_pos.le))
  have hval : M + 1 ≤ F r₀ - F a := by
    dsimp only [F]
    rw [hlog_a, neg_neg, Real.log_exp]
    dsimp only [K]
    linarith [le_max_right (0 : ℝ) (Real.log (-Real.log r₀))]
  linarith [le_max_right (1 : ℝ) (∫ x in Ioo 0 r₀, f x)]

/-- Unified divergence for radial weighted integrals with denominator
`r ^ (1 + α) * |log r| ^ β * (log (-log r)) ^ γ` where `α > 0`. -/
theorem not_integrableOn_Ioo_rpow_mul_log {r₀ α β γ : ℝ} (hr₀ : 0 < r₀) (hα : 0 < α) :
    ¬ IntegrableOn
      (fun r : ℝ ↦ (r ^ (1 + α) * |Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ)⁻¹)
      (Ioo 0 r₀) := by
  intro hint
  let k : ℝ := max β 0 + max γ 0
  have hk_nn : 0 ≤ k := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hlim := tendsto_neg_log_rpow_mul_rpow_nhdsGT_zero hα hk_nn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 zero_lt_one
  let δ₀ := min r₀ (min δ (Real.exp (-Real.exp 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀ (lt_min hδ0 (Real.exp_pos _))
  have hδ₀_le_r0 : δ₀ ≤ r₀ := min_le_left _ _
  have hint_δ : IntegrableOn
      (fun r : ℝ ↦ (r ^ (1 + α) * |Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ)⁻¹)
      (Ioo 0 δ₀) :=
    hint.mono_set (Ioo_subset_Ioo_right hδ₀_le_r0)
  have hnot : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioo 0 δ₀) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ₀_pos]
    norm_num
  apply hnot
  refine hint_δ.mono'
    (((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 δ₀)).rpow_const
      (fun x hx ↦ Or.inl (ne_of_gt hx.1))).aestronglyMeasurable measurableSet_Ioo) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
  have hr_e1 : r < Real.exp (-Real.exp 1) :=
    hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr_δ : r < δ := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlog_lt : Real.log r < -Real.exp 1 := (Real.log_lt_iff_lt_exp hr.1).mpr hr_e1
  have h1_lt_exp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hneg_log_gt1 : 1 < -Real.log r := by linarith
  have hlog_neg : Real.log r < 0 := by linarith
  have hll_gt1 : 1 < Real.log (-Real.log r) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have hll_le : Real.log (-Real.log r) ≤ -Real.log r :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have habs_log : |Real.log r| = -Real.log r := abs_of_neg hlog_neg
  have hpow1 : |Real.log r| ^ β ≤ (-Real.log r) ^ max β 0 := by
    rw [habs_log]
    exact Real.rpow_le_rpow_of_exponent_le hneg_log_gt1.le (le_max_left _ _)
  have hpow2 : (Real.log (-Real.log r)) ^ γ ≤ (-Real.log r) ^ max γ 0 := by
    calc (Real.log (-Real.log r)) ^ γ
        ≤ (Real.log (-Real.log r)) ^ max γ 0 :=
          Real.rpow_le_rpow_of_exponent_le hll_gt1.le (le_max_left _ _)
      _ ≤ (-Real.log r) ^ max γ 0 :=
          Real.rpow_le_rpow (by linarith) hll_le (le_max_right _ _)
  have hprod_le : r ^ α * (|Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ) ≤ 1 := by
    calc r ^ α * (|Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ)
        ≤ r ^ α * ((-Real.log r) ^ max β 0 * (-Real.log r) ^ max γ 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (-Real.log r)) _)
              (Real.rpow_nonneg (by linarith : 0 ≤ -Real.log r) _))
            (Real.rpow_nonneg hr.1.le _)
      _ = r ^ α * (-Real.log r) ^ k := by
          rw [← Real.rpow_add (by linarith : 0 < -Real.log r) (max β 0) (max γ 0)]
      _ ≤ ‖r ^ α * (-Real.log r) ^ k‖ := le_abs_self _
      _ ≤ 1 := by
          have hdist := hδ hr.1 (by simpa [Real.dist_eq, abs_of_pos hr.1] using hr_δ)
          simpa [Real.dist_eq, sub_zero, Real.norm_eq_abs] using hdist.le
  have hden_pos : 0 < r ^ (1 + α) * |Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ := by
    positivity [hr.1, abs_pos.mpr hlog_neg.ne, hll_gt1]
  have hden_le : r ^ (1 + α) * |Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ ≤ r := by
    calc r ^ (1 + α) * |Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ
        = r * (r ^ α * (|Real.log r| ^ β * (Real.log (-Real.log r)) ^ γ)) := by
          rw [Real.rpow_add hr.1, Real.rpow_one]; ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hprod_le hr.1.le
      _ = r := mul_one r
  have hnorm_lhs : ‖r ^ (-1 : ℝ)‖ = r⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _), Real.rpow_neg hr.1.le, Real.rpow_one]
  rw [hnorm_lhs]
  exact inv_anti₀ hden_pos hden_le

end RadialIntegrals

end Papers.arxiv_2609_02601
