module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.MultiscaleSurfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection
public import Papers.arxiv_2605_31109.MultiscaleOperator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Standing-Hypothesis Non-Vacuity Witnesses and Structural Errata

Constructs a concrete non-degenerate physical tuple `(sinHeightSurface, uniformNormalDensity,
arctanShadowingSystem, ballKernel, ballKernelImp)` jointly witnessing the single-scale,
single-reflection, and multi-reflection results of `arXiv:2605.31109v2` under standard Lean
axioms, and formalizes the Case-1 structural errata (`def:global_frame`, `def:local_frame`,
`def:shadowing_single_scale`, `def:visible_flux`, `def:scattering_kernel_set`,
`eq:shadowing_single_scale_condition_3`).

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`):
  `\label{def:surface_height}`,
  `\label{lemma:reciprocity_multi_refl}` (`n = 1`).
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology InnerProductSpace Matrix

noncomputable section

/-! ### 1. Non-degenerate height surface, uniform normal density, and arctan shadowing system -/

/-- Smooth sinusoidal surface `ξ(x, y, t) = sin x` (`def:surface_height`). -/
def sinHeightSurface : HeightSurface where
  ξ p := Real.sin (p.1 0)
  contDiff_ξ := Real.contDiff_sin.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).contDiff

theorem sinHeightSurface_nonflat :
    sinHeightSurface.toLevelSetSurface.localNormal
      (vec3OfXY 0 (sinHeightSurface.ξ (0, 0))) 0 ≠ stdE2 := by
  have hx : deriv (fun x : ℝ ↦ sinHeightSurface.ξ (WithLp.toLp 2 ![x, 0], 0)) 0 = 1 := by
    have hfun : (fun x : ℝ ↦ sinHeightSurface.ξ (WithLp.toLp 2 ![x, 0], 0)) = Real.sin := by
      ext x; simp [sinHeightSurface]
    rw [hfun, (Real.hasDerivAt_sin 0).deriv, Real.cos_zero]
  have hy : deriv (fun y : ℝ ↦ sinHeightSurface.ξ (WithLp.toLp 2 ![0, y], 0)) 0 = 0 := by
    have hfun : (fun y : ℝ ↦ sinHeightSurface.ξ (WithLp.toLp 2 ![0, y], 0)) = fun _ ↦ 0 := by
      ext y; simp [sinHeightSurface]
    rw [hfun, deriv_const]
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [localNormal_heightSurface_eq_sqrt]
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp only [h00, h01, hx, hy, HeightSurface.rawNormal_zero, PiLp.smul_apply, smul_eq_mul,
    stdE2_apply] at h0
  norm_num at h0

/-- Uniform probability density `(sphereArea 3)⁻¹` on `S²`. -/
def uniformNormalDensity : NormalDensity where
  toFun _ := (sphereArea 3)⁻¹
  nonneg _ := inv_nonneg.mpr (sphereArea_pos (by omega)).le
  integrable := integrable_const _
  integral_eq_one := by
    rw [integral_const, smul_eq_mul, ← sphereArea_def]
    exact mul_inv_cancel₀ (sphereArea_pos (by omega)).ne'

@[simp]
theorem uniformNormalDensity_apply (nL : UnitSphere 3) :
    uniformNormalDensity nL = (sphereArea 3)⁻¹ := by
  rw [uniformNormalDensity]

theorem visibleFlux_uniformNormalDensity_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < visibleFlux uniformNormalDensity v := by
  rw [visibleFlux_def]
  simp_rw [uniformNormalDensity_apply]
  have hcont : Continuous (fun nL : UnitSphere 3 ↦
      visibleFluxSmooth v nL.1 * (sphereArea 3)⁻¹) := by
    have heq : (fun nL : UnitSphere 3 ↦ visibleFluxSmooth v nL.1 * (sphereArea 3)⁻¹) =
        fun nL ↦ max (-⟪v, nL.1⟫_ℝ) 0 * (sphereArea 3)⁻¹ := by
      ext nL; rw [visibleFluxSmooth_eq_max]
    rw [heq]
    exact (((continuous_const.inner continuous_subtype_val).neg).max continuous_const).mul
      continuous_const
  let n0 : UnitSphere 3 := ⟨-(‖v‖⁻¹ • v), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩
  have hn0_pos : 0 < visibleFluxSmooth v n0.1 * (sphereArea 3)⁻¹ := by
    have hlt : ⟪v, n0.1⟫_ℝ < 0 := by
      simp only [n0, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      calc -(‖v‖⁻¹ * ‖v‖ ^ 2) = -‖v‖ := by field_simp
        _ < 0 := neg_neg_of_pos hn
    rw [visibleFluxSmooth_eq_neg_of_neg hlt]
    exact mul_pos (neg_pos.mpr hlt) (inv_pos.mpr (sphereArea_pos (by omega)))
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun nL ↦ mul_nonneg (visibleFluxSmooth_nonneg _ _)
      (inv_nonneg.mpr (sphereArea_pos (by omega)).le))
    hn0_pos.ne'

/-- Smooth physical single-scale `ShadowingSystem` parameterized by `c > 0`:
`S(φ_i | φ_r) = exp (-c |arctan t_i - arctan t_r|)`. -/
def arctanShadowingSystem (c : ℝ) (hc : 0 < c) : ShadowingSystem where
  twoPoint φi φr := Real.exp (-c * |Real.arctan φi.2.2 - Real.arctan φr.2.2|)
  onePoint φ := Real.exp (-c * (Real.pi / 2 - Real.arctan φ.2.2))
  masking φ := Real.exp (-c * (Real.pi / 2 + Real.arctan φ.2.2))
  hazard φ := c / (1 + φ.2.2 ^ 2)
  twoPoint_nonneg _ _ := (Real.exp_pos _).le
  twoPoint_le_one _ _ := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))
  onePoint_nonneg _ := (Real.exp_pos _).le
  onePoint_le_one φ := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (sub_nonneg.mpr (Real.arctan_lt_pi_div_two φ.2.2).le))
  masking_nonneg _ := (Real.exp_pos _).le
  masking_le_one φ := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (by linarith [Real.neg_pi_div_two_lt_arctan φ.2.2]))
  hazard_nonneg φ := div_nonneg hc.le (by positivity)

/-- Canonical decay rate `c = (log 2) / (π / 2)` making `S(0, 0, 0) = 1 / 2`. -/
def halfArctanRate : ℝ := Real.log 2 / (Real.pi / 2)

theorem halfArctanRate_pos : 0 < halfArctanRate := by
  rw [halfArctanRate]
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem arctanShadowingSystem_twoPoint_apply (c : ℝ) (hc : 0 < c) (φi φr : PhaseState) :
    (arctanShadowingSystem c hc).twoPoint φi φr =
      Real.exp (-c * |Real.arctan φi.2.2 - Real.arctan φr.2.2|) := by
  rw [arctanShadowingSystem]

theorem arctanShadowingSystem_onePoint_apply (c : ℝ) (hc : 0 < c) (φ : PhaseState) :
    (arctanShadowingSystem c hc).onePoint φ =
      Real.exp (-c * (Real.pi / 2 - Real.arctan φ.2.2)) := by
  rw [arctanShadowingSystem]

theorem arctanShadowingSystem_masking_apply (c : ℝ) (hc : 0 < c) (φ : PhaseState) :
    (arctanShadowingSystem c hc).masking φ =
      Real.exp (-c * (Real.pi / 2 + Real.arctan φ.2.2)) := by
  rw [arctanShadowingSystem]

theorem arctanShadowingSystem_hazard_apply (c : ℝ) (hc : 0 < c) (φ : PhaseState) :
    (arctanShadowingSystem c hc).hazard φ = c / (1 + φ.2.2 ^ 2) := by
  rw [arctanShadowingSystem]

theorem arctanShadowingSystem_onePoint_ge_exp_neg_pi (c : ℝ) (hc : 0 < c) (φ : PhaseState) :
    Real.exp (-c * Real.pi) ≤ (arctanShadowingSystem c hc).onePoint φ := by
  rw [arctanShadowingSystem_onePoint_apply, Real.exp_le_exp]
  have h1 := Real.neg_pi_div_two_lt_arctan φ.2.2
  nlinarith

theorem halfArctanShadowing_onePoint_zero :
    (arctanShadowingSystem halfArctanRate halfArctanRate_pos).onePoint (0, 0, 0) = 1 / 2 := by
  rw [arctanShadowingSystem_onePoint_apply]
  simp only [Real.arctan_zero, sub_zero, halfArctanRate]
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  rw [neg_mul, div_mul_cancel₀ _ hpi, Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem halfArctanShadowing_masking_zero :
    (arctanShadowingSystem halfArctanRate halfArctanRate_pos).masking (0, 0, 0) = 1 / 2 := by
  rw [arctanShadowingSystem_masking_apply]
  simp only [Real.arctan_zero, add_zero, halfArctanRate]
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  rw [neg_mul, div_mul_cancel₀ _ hpi, Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem halfArctanShadowing_onePoint_neg_one_lt :
    (arctanShadowingSystem halfArctanRate halfArctanRate_pos).onePoint (0, 0, -1) < 1 / 2 := by
  rw [← halfArctanShadowing_onePoint_zero]
  rw [arctanShadowingSystem_onePoint_apply, arctanShadowingSystem_onePoint_apply, Real.exp_lt_exp]
  have hlt : Real.arctan (-1 : ℝ) < Real.arctan 0 := Real.arctan_lt_arctan_iff.mpr (by norm_num)
  exact mul_lt_mul_of_neg_left (sub_lt_sub_left hlt _) (neg_neg_of_pos halfArctanRate_pos)

theorem arctanShadowingSystem_hasTimeReversalSymmetry (c : ℝ) (hc : 0 < c) :
    HasTimeReversalSymmetry (arctanShadowingSystem c hc) := by
  rw [HasTimeReversalSymmetry_def]
  intro φ
  simp [arctanShadowingSystem_onePoint_apply, arctanShadowingSystem_masking_apply,
    timeReverseState_def, sub_eq_add_neg]

theorem arctanShadowingSystem_hasShadowingReciprocity (c : ℝ) (hc : 0 < c) :
    HasShadowingReciprocity (arctanShadowingSystem c hc) := by
  rw [HasShadowingReciprocity_def]
  intro φi φr
  simp only [arctanShadowingSystem_twoPoint_apply, timeReverseState_snd, Real.arctan_neg]
  congr 2; rw [neg_sub_neg, abs_sub_comm]

theorem arctanShadowingSystem_hasShadowingLimits (c : ℝ) (hc : 0 < c) :
    HasShadowingLimits (arctanShadowingSystem c hc) := by
  rw [HasShadowingLimits_def]
  constructor
  · intro φr
    let lF : Filter PhaseState :=
      comap (fun φi : PhaseState ↦ (‖φi.1 - φr.1‖, φi.2.2 - φr.2.2)) (atTop ×ˢ atTop)
    have ht : Tendsto (fun φi : PhaseState ↦ φi.2.2) lF atTop := by
      have hdiff : Tendsto (fun φi : PhaseState ↦ φi.2.2 - φr.2.2) lF atTop :=
        tendsto_snd.comp tendsto_comap
      simpa [sub_add_cancel] using hdiff.atTop_add (tendsto_const_nhds (x := φr.2.2))
    have harctan : Tendsto (fun φi : PhaseState ↦ Real.arctan φi.2.2) lF (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht
    have hcont : Tendsto (fun φi : PhaseState ↦
        Real.exp (-c * |Real.arctan φi.2.2 - Real.arctan φr.2.2|)) lF
        (nhds (Real.exp (-c * |Real.pi / 2 - Real.arctan φr.2.2|))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((harctan.sub tendsto_const_nhds).abs))
    have hpi : |Real.pi / 2 - Real.arctan φr.2.2| = Real.pi / 2 - Real.arctan φr.2.2 :=
      abs_of_pos (sub_pos.mpr (Real.arctan_lt_pi_div_two φr.2.2))
    simpa only [arctanShadowingSystem_twoPoint_apply, arctanShadowingSystem_onePoint_apply, hpi]
      using hcont
  · intro φi
    let lF : Filter PhaseState :=
      comap (fun φr : PhaseState ↦ (‖φi.1 - φr.1‖, φi.2.2 - φr.2.2)) (atTop ×ˢ atTop)
    have ht : Tendsto (fun φr : PhaseState ↦ φr.2.2) lF atBot := by
      have hdiff : Tendsto (fun φr : PhaseState ↦ φi.2.2 - φr.2.2) lF atTop :=
        tendsto_snd.comp tendsto_comap
      have hneg : Tendsto (fun φr : PhaseState ↦ -(φi.2.2 - φr.2.2)) lF atBot :=
        tendsto_neg_atTop_atBot.comp hdiff
      have heq : (fun φr : PhaseState ↦ φr.2.2) = fun φr ↦ φi.2.2 + -(φi.2.2 - φr.2.2) := by
        ext φr; ring
      rw [heq]
      exact (tendsto_const_nhds (x := φi.2.2)).add_atBot hneg
    have harctan : Tendsto (fun φr : PhaseState ↦ Real.arctan φr.2.2) lF (nhds (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht
    have hcont : Tendsto (fun φr : PhaseState ↦
        Real.exp (-c * |Real.arctan φr.2.2 - Real.arctan φi.2.2|)) lF
        (nhds (Real.exp (-c * |-(Real.pi / 2) - Real.arctan φi.2.2|))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((harctan.sub tendsto_const_nhds).abs))
    have hpi : |-(Real.pi / 2) - Real.arctan φi.2.2| = Real.pi / 2 + Real.arctan φi.2.2 := by
      rw [abs_of_neg (by linarith [Real.neg_pi_div_two_lt_arctan φi.2.2])]; ring
    simpa only [arctanShadowingSystem_twoPoint_apply, arctanShadowingSystem_masking_apply, hpi]
      using hcont

private theorem hasDerivAt_arctan_exp (c : ℝ) (t0 τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-c * (Real.arctan (t0 + s) - Real.arctan t0)))
      (-Real.exp (-c * (Real.arctan (t0 + τ) - Real.arctan t0)) * (c / (1 + (t0 + τ) ^ 2))) τ := by
  have ht : HasDerivAt (fun s : ℝ ↦ t0 + s) 1 τ := (hasDerivAt_id τ).const_add t0
  have ha : HasDerivAt (fun s : ℝ ↦ Real.arctan (t0 + s) - Real.arctan t0)
      (1 / (1 + (t0 + τ) ^ 2) * 1) τ :=
    ((Real.hasDerivAt_arctan (t0 + τ)).comp τ ht).sub_const (Real.arctan t0)
  have hm : HasDerivAt (fun s : ℝ ↦ -c * (Real.arctan (t0 + s) - Real.arctan t0))
      (-c * (1 / (1 + (t0 + τ) ^ 2) * 1)) τ := ha.const_mul (-c)
  convert hm.exp using 1
  ring

theorem arctanShadowingSystem_hasCorrectedHazardRate (c : ℝ) (hc : 0 < c) :
    HasCorrectedHazardRate (arctanShadowingSystem c hc) := by
  rw [HasCorrectedHazardRate_def]
  intro φr τ hτ
  have hev : (fun s : ℝ ↦ (arctanShadowingSystem c hc).twoPoint (ballisticState φr s) φr) =ᶠ[𝓝 τ]
      fun s : ℝ ↦ Real.exp (-c * (Real.arctan (φr.2.2 + s) - Real.arctan φr.2.2)) := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    have hlt : Real.arctan φr.2.2 < Real.arctan (φr.2.2 + s) :=
      Real.arctan_lt_arctan_iff.mpr (by linarith [hs.out])
    simp only [arctanShadowingSystem_twoPoint_apply, ballisticState_snd,
      abs_of_pos (sub_pos.mpr hlt)]
  have hd : HasDerivAt (fun s : ℝ ↦ (arctanShadowingSystem c hc).twoPoint (ballisticState φr s) φr)
      (-Real.exp (-c * (Real.arctan (φr.2.2 + τ) - Real.arctan φr.2.2)) *
        (c / (1 + (φr.2.2 + τ) ^ 2))) τ :=
    (hasDerivAt_arctan_exp c φr.2.2 τ).congr_of_eventuallyEq hev
  rw [hd.deriv]
  have hlt : Real.arctan φr.2.2 < Real.arctan (φr.2.2 + τ) :=
    Real.arctan_lt_arctan_iff.mpr (by linarith)
  simp [arctanShadowingSystem_twoPoint_apply, arctanShadowingSystem_hazard_apply,
    ballisticState_snd, abs_of_pos (sub_pos.mpr hlt)]

theorem arctanShadowingSystem_hasShadowingIntegralCondition (c : ℝ) (hc : 0 < c) :
    HasShadowingIntegralCondition (arctanShadowingSystem c hc) := by
  rw [HasShadowingIntegralCondition_iff]
  intro φr
  let g : ℝ → ℝ := fun τ ↦ -Real.exp (-c * (Real.arctan (φr.2.2 + τ) - Real.arctan φr.2.2))
  let g' : ℝ → ℝ := fun τ ↦
    Real.exp (-c * (Real.arctan (φr.2.2 + τ) - Real.arctan φr.2.2)) * (c / (1 + (φr.2.2 + τ) ^ 2))
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_arctan.comp (continuous_const.add continuous_id)).sub
        continuous_const))).neg).continuousWithinAt
  have hg_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' τ) τ := fun τ _ ↦ by
    have hn := (hasDerivAt_arctan_exp c φr.2.2 τ).neg
    convert hn using 1
    dsimp [g']
    ring
  have hg'_nn : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ g' τ := fun τ _ ↦
    mul_nonneg (Real.exp_pos _).le (div_nonneg hc.le (by positivity))
  have hg_tend : Tendsto g atTop (nhds (-((arctanShadowingSystem c hc).onePoint φr))) := by
    have hadd : Tendsto (fun τ : ℝ ↦ φr.2.2 + τ) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have harctan : Tendsto (fun τ : ℝ ↦ Real.arctan (φr.2.2 + τ)) atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hadd
    have hexp : Tendsto (fun τ : ℝ ↦ -Real.exp (-c * (Real.arctan (φr.2.2 + τ) -
        Real.arctan φr.2.2))) atTop (nhds (-Real.exp (-c * (Real.pi / 2 - Real.arctan φr.2.2)))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (harctan.sub tendsto_const_nhds))).neg
    simpa only [g, arctanShadowingSystem_onePoint_apply] using hexp
  have hint_Ioi : IntegrableOn g' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg'_nn hg_tend
  have heq_Ici : ∀ τ ∈ Set.Ici (0 : ℝ),
      (arctanShadowingSystem c hc).twoPoint (ballisticState φr τ) φr *
        (arctanShadowingSystem c hc).hazard (ballisticState φr τ) = g' τ := fun τ hτ ↦ by
    have hle : Real.arctan φr.2.2 ≤ Real.arctan (φr.2.2 + τ) := by
      rcases eq_or_lt_of_le (by linarith [hτ.out] : φr.2.2 ≤ φr.2.2 + τ) with heq | hlt
      · rw [← heq]
      · exact (Real.arctan_lt_arctan_iff.mpr hlt).le
    simp [g', arctanShadowingSystem_twoPoint_apply, arctanShadowingSystem_hazard_apply,
      ballisticState_snd, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hint_Ioi_orig : IntegrableOn
      (fun τ ↦ (arctanShadowingSystem c hc).twoPoint (ballisticState φr τ) φr *
        (arctanShadowingSystem c hc).hazard (ballisticState φr τ)) (Set.Ioi 0) :=
    hint_Ioi.congr_fun (fun τ hτ ↦ (heq_Ici τ (Set.Ioi_subset_Ici_self hτ)).symm)
      measurableSet_Ioi
  have hint_Ici : IntegrableOn
      (fun τ ↦ (arctanShadowingSystem c hc).twoPoint (ballisticState φr τ) φr *
        (arctanShadowingSystem c hc).hazard (ballisticState φr τ)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi_orig
  refine ⟨?_, hint_Ici⟩
  rw [recollisionProb_def, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun τ hτ ↦ heq_Ici τ (Set.Ioi_subset_Ici_self hτ))]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg'_nn hg_tend]
  simp only [g, add_zero, sub_self, mul_zero, Real.exp_zero]
  ring

/-! ### 2. Smooth rotation-invariant normalized local kernel `ballKernel` -/

/-- Unit-volume box `{r ∈ ℝ³ | ∀ i, r i ∈ (-1/2, 1/2)}`. -/
def unitCube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | ∀ i : Fin 3, r i ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)}

theorem mem_unitCube3_iff (r : EuclideanSpace ℝ (Fin 3)) :
    r ∈ unitCube3 ↔ ∀ i : Fin 3, r i ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [unitCube3]; rfl

theorem zero_mem_unitCube3 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ unitCube3 := by
  rw [mem_unitCube3_iff]; intro i; simp

theorem mem_unitCube3_of_norm_lt {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 1 / 2) :
    r ∈ unitCube3 := by
  rw [mem_unitCube3_iff]; intro i
  have h1 : |r i| ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) r i
  exact abs_lt.mp (lt_of_le_of_lt h1 hr)

theorem measurableSet_unitCube3 : MeasurableSet unitCube3 := by
  have heq : unitCube3 = ⋂ i : Fin 3, (fun r : EuclideanSpace ℝ (Fin 3) ↦ r i) ⁻¹'
      Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    ext r; simp [unitCube3]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable

theorem unitCube3_neg_mem_iff (r : EuclideanSpace ℝ (Fin 3)) : -r ∈ unitCube3 ↔ r ∈ unitCube3 := by
  simp only [unitCube3, Set.mem_ofPred_eq, PiLp.neg_apply, Set.mem_Ioo]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

theorem volume_unitCube3 : (volume : Measure (EuclideanSpace ℝ (Fin 3))) unitCube3 = 1 := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let s : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have hpre : unitCube3 = e ⁻¹' s := by
    ext r; simp [unitCube3, s, e]
  rw [hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet]
  change volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) = 1
  rw [Real.volume_pi_Ioo]
  simp
  norm_num

theorem integrable_unitCube3_sub (r0 : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦
        unitCube3.indicator (fun _ ↦ (1 : ℝ)) (r - r0)) ∧
      ∫ r : EuclideanSpace ℝ (Fin 3),
        unitCube3.indicator (fun _ ↦ (1 : ℝ)) (r - r0) = 1 := by
  have h1 : Integrable (unitCube3.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_unitCube3]
    exact integrableOn_const (by rw [volume_unitCube3]; exact ENNReal.one_ne_top)
  refine ⟨h1.comp_sub_right r0, ?_⟩
  rw [integral_sub_right_eq_self (unitCube3.indicator (fun _ ↦ (1 : ℝ))) r0]
  rw [integral_indicator measurableSet_unitCube3, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, volume_unitCube3, ENNReal.toReal_one]

/-- Time Cauchy probability density `π⁻¹ * (1 + t ^ 2)⁻¹` on `ℝ`. -/
def cauchyTimeDensity (t : ℝ) : ℝ := Real.pi⁻¹ * (1 + t ^ 2)⁻¹

theorem cauchyTimeDensity_apply (t : ℝ) : cauchyTimeDensity t = Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
  rw [cauchyTimeDensity]

theorem cauchyTimeDensity_nonneg (t : ℝ) : 0 ≤ cauchyTimeDensity t := by
  rw [cauchyTimeDensity]
  positivity

@[simp]
theorem cauchyTimeDensity_neg (t : ℝ) : cauchyTimeDensity (-t) = cauchyTimeDensity t := by
  simp [cauchyTimeDensity]

theorem measurable_cauchyTimeDensity : Measurable cauchyTimeDensity := by
  have heq : cauchyTimeDensity = fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
    ext t; rw [cauchyTimeDensity]
  rw [heq]
  exact (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
    (fun t : ℝ ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'))).measurable

theorem integrable_cauchyTimeDensity :
    Integrable cauchyTimeDensity ∧ ∫ t : ℝ, cauchyTimeDensity t = 1 := by
  have heq : cauchyTimeDensity = fun t ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
    ext t; rw [cauchyTimeDensity]
  rw [heq]
  refine ⟨integrable_inv_one_add_sq.const_mul _, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_pos.ne']

/-- Rotation-invariant velocity cutoff `1_{‖v‖ ∈ (1, 2)}` used as equilibrium factor. -/
def ballVelCutoff (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖v‖ ∈ Set.Ioo (1 : ℝ) 2 then 1 else 0

theorem measurable_ballVelCutoff : Measurable ballVelCutoff :=
  Measurable.ite (measurableSet_Ioo.preimage continuous_norm.measurable) measurable_const
    measurable_const

@[simp]
theorem ballVelCutoff_neg (v : EuclideanSpace ℝ (Fin 3)) :
    ballVelCutoff (-v) = ballVelCutoff v := by
  simp [ballVelCutoff]

@[simp]
theorem ballVelCutoff_map_isometry (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : ballVelCutoff (e v) = ballVelCutoff v := by
  simp [ballVelCutoff]

theorem ballVelCutoff_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ ballVelCutoff v := by
  rw [ballVelCutoff]; split_ifs <;> norm_num

/-- Flux normalization constant `∫_{v 2 > 0} v 2 * ballVelCutoff v dv` on `ℝ³`. -/
def ballVelFluxNorm : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), visibleFluxSmooth (-v) stdE2 * ballVelCutoff v

theorem measurable_visibleFluxSmooth_smul_ballVelCutoff (s : ℝ) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      visibleFluxSmooth (s • v) stdE2 * ballVelCutoff v) := by
  have hv : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth (s • v) stdE2) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth (s • v) stdE2) =
        fun v ↦ max (-⟪s • v, stdE2⟫_ℝ) 0 := funext fun v ↦ visibleFluxSmooth_eq_max _ _
    rw [heq]
    have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ s • v) :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ s).smul continuous_id
    exact ((h1.inner (𝕜 := ℝ)
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ stdE2))).neg).max
      continuous_const
  exact hv.measurable.mul measurable_ballVelCutoff

theorem integrable_visibleFluxSmooth_ballVelCutoff (s : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      visibleFluxSmooth (s • v) stdE2 * ballVelCutoff v) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ visibleFluxSmooth (s • v) stdE2 * ballVelCutoff v
  let b : EuclideanSpace ℝ (Fin 3) → ℝ := (Metric.closedBall 0 2).indicator (fun _ ↦ 2 * |s|)
  have hb : Integrable b := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  refine hb.mono' (measurable_visibleFluxSmooth_smul_ballVelCutoff s).aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2
  · simp only [b, Set.indicator_of_mem hv]
    simp only [Metric.mem_closedBall, dist_zero_right] at hv
    have hv1 : 0 ≤ visibleFluxSmooth (s • v) stdE2 := visibleFluxSmooth_nonneg _ _
    have hv2 : visibleFluxSmooth (s • v) stdE2 ≤ ‖s • v‖ := by
      rw [visibleFluxSmooth_def]; split_ifs
      · calc |⟪s • v, stdE2⟫_ℝ| ≤ ‖s • v‖ * ‖stdE2‖ := abs_real_inner_le_norm _ _
          _ = ‖s • v‖ := by rw [norm_stdE2, mul_one]
      · exact norm_nonneg _
    have hbc : ballVelCutoff v ≤ 1 := by rw [ballVelCutoff]; split_ifs <;> norm_num
    rw [Real.norm_of_nonneg (mul_nonneg hv1 (ballVelCutoff_nonneg v))]
    calc visibleFluxSmooth (s • v) stdE2 * ballVelCutoff v
        ≤ ‖s • v‖ * 1 := mul_le_mul hv2 hbc (ballVelCutoff_nonneg v) (norm_nonneg _)
      _ = |s| * ‖v‖ := by rw [mul_one, norm_smul, Real.norm_eq_abs]
      _ ≤ |s| * 2 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = 2 * |s| := mul_comm _ _
  · simp only [b, Set.indicator_of_notMem hv]
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    have hnot : ‖v‖ ∉ Set.Ioo (1 : ℝ) 2 := fun hmem ↦ hv.not_ge hmem.2.le
    simp [ballVelCutoff, hnot]

theorem ballVelFluxNorm_pos : 0 < ballVelFluxNorm := by
  rw [ballVelFluxNorm]
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball ((3 / 2 : ℝ) • stdE2) (1 / 4)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_ne : B.Nonempty := ⟨(3 / 2 : ℝ) • stdE2, Metric.mem_ball_self (by norm_num)⟩
  have hB_pos : 0 < (volume B).toReal := by
    refine ENNReal.toReal_pos (hB_open.measure_pos volume hB_ne).ne' ?_
    exact (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall _ _).measure_lt_top).ne
  have hintB : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff hB_open.measurableSet]
    exact integrableOn_const (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall _ _).measure_lt_top).ne
  have hle : ∀ v, B.indicator (fun _ ↦ (1 : ℝ)) v ≤
      visibleFluxSmooth (-v) stdE2 * ballVelCutoff v := fun v ↦ by
    by_cases hv : v ∈ B
    · rw [Set.indicator_of_mem hv]
      simp only [B, Metric.mem_ball, dist_eq_norm] at hv
      have hsub2 : |v 2 - 3 / 2| < 1 / 4 := by
        have hcomp : |v 2 - ((3 / 2 : ℝ) • stdE2) 2| ≤ ‖v - (3 / 2 : ℝ) • stdE2‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (p := 2) (v - (3 / 2 : ℝ) • stdE2) 2
        have hstd : ((3 / 2 : ℝ) • stdE2) 2 = 3 / 2 := by simp
        rw [hstd] at hcomp
        exact lt_of_le_of_lt hcomp hv
      have hv2 : 5 / 4 < v 2 := (abs_lt.mp hsub2).1 |> fun h ↦ by linarith
      have hnorm_lo : 1 < ‖v‖ := by
        have h1 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v 2
        have h2 : 5 / 4 < |v 2| := by rw [abs_of_pos (by linarith)]; exact hv2
        linarith
      have hnorm_hi : ‖v‖ < 2 := by
        calc ‖v‖ = ‖(v - (3 / 2 : ℝ) • stdE2) + (3 / 2 : ℝ) • stdE2‖ := by simp
          _ ≤ ‖v - (3 / 2 : ℝ) • stdE2‖ + ‖(3 / 2 : ℝ) • stdE2‖ := norm_add_le _ _
          _ < 1 / 4 + 3 / 2 := by
            rw [norm_smul, norm_stdE2, mul_one, Real.norm_of_nonneg (by norm_num)]
            linarith
          _ < 2 := by norm_num
      have hcut : ballVelCutoff v = 1 := by
        rw [ballVelCutoff, ite_eq_left ⟨hnorm_lo, hnorm_hi⟩]
      have hinner : ⟪-v, stdE2⟫_ℝ < 0 := by
        rw [inner_neg_left, stdE2_def, EuclideanSpace.inner_single_right]; simp; linarith
      rw [hcut, mul_one, visibleFluxSmooth_eq_neg_of_neg hinner, inner_neg_left, neg_neg, stdE2_def,
        EuclideanSpace.inner_single_right]
      simp; linarith
    · rw [Set.indicator_of_notMem hv]
      exact mul_nonneg (visibleFluxSmooth_nonneg _ _) (ballVelCutoff_nonneg v)
  have hintF : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      visibleFluxSmooth (-v) stdE2 * ballVelCutoff v) := by
    simpa [neg_one_smul] using integrable_visibleFluxSmooth_ballVelCutoff (-1)
  have hmono := integral_mono hintB hintF hle
  rw [integral_indicator hB_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real] at hmono
  linarith

/-- Separable normalized pointwise-reciprocal local kernel `ballKernel` wrt `ballVelCutoff` and
`arctanShadowingSystem.hazard`. -/
def ballKernel (φi φr : PhaseState) : ℝ :=
  unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φr.1 - φi.1) *
    ((if ⟪φi.2.1, stdE2⟫_ℝ < 0 then visibleFluxSmooth (-φr.2.1) stdE2
      else visibleFluxSmooth φr.2.1 stdE2) *
      ballVelCutoff φr.2.1 * ballVelFluxNorm⁻¹) *
    cauchyTimeDensity φr.2.2

/-- Impermeable restriction of `ballKernel` vanishing on grazing incidence `⟪v_i, e₂⟫ = 0`. -/
def ballKernelImp (φi φr : PhaseState) : ℝ :=
  if ⟪φi.2.1, stdE2⟫_ℝ = 0 then 0 else ballKernel φi φr

theorem ballKernel_nonneg : IsNonneg ballKernel := by
  rw [IsNonneg_iff]; intro φi φr; rw [ballKernel]
  refine mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (mul_nonneg (mul_nonneg ?_ (ballVelCutoff_nonneg _))
      (inv_nonneg.mpr ballVelFluxNorm_pos.le))) (cauchyTimeDensity_nonneg _)
  split_ifs <;> exact visibleFluxSmooth_nonneg _ _

theorem ballKernelImp_nonneg : IsNonneg ballKernelImp := by
  rw [IsNonneg_iff]; intro φi φr; rw [ballKernelImp]
  split_ifs
  · exact le_rfl
  · exact ballKernel_nonneg.apply φi φr

theorem ballKernelImp_impermeable : IsImpermeable ballKernelImp stdE2 := by
  rw [IsImpermeable_iff]; intro φi φr hsign
  rw [ballKernelImp]
  split_ifs with h0
  · rfl
  · rw [ballKernel]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hge : 0 ≤ ⟪-φr.2.1, stdE2⟫_ℝ := by
        by_contra! hr
        apply hsign
        rw [Real.sign_of_neg hlt, Real.sign_of_neg hr]
      have hf : visibleFluxSmooth (-φr.2.1) stdE2 = 0 := visibleFluxSmooth_eq_zero_of_nonneg hge
      simp [hlt, hf]
    · have hlt' : ¬ ⟪φi.2.1, stdE2⟫_ℝ < 0 := not_lt_of_gt hgt
      have hle : ⟪-φr.2.1, stdE2⟫_ℝ ≤ 0 := by
        by_contra! hr
        apply hsign
        rw [Real.sign_of_pos hgt, Real.sign_of_pos hr]
      have hge : 0 ≤ ⟪φr.2.1, stdE2⟫_ℝ := by
        rw [inner_neg_left] at hle; linarith
      have hf : visibleFluxSmooth φr.2.1 stdE2 = 0 := visibleFluxSmooth_eq_zero_of_nonneg hge
      simp [hlt', hf]

theorem ballKernel_normalised : IsNormalised ballKernel := by
  rw [IsNormalised_iff]; intro φi
  let f1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ unitCube3.indicator (fun _ ↦ (1 : ℝ)) (r - φi.1)
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    (if ⟪φi.2.1, stdE2⟫_ℝ < 0 then visibleFluxSmooth (-v) stdE2 else visibleFluxSmooth v stdE2) *
      ballVelCutoff v * ballVelFluxNorm⁻¹
  let f3 : ℝ → ℝ := cauchyTimeDensity
  have hf1 := integrable_unitCube3_sub φi.1
  have hf3 := integrable_cauchyTimeDensity
  have hf2 : Integrable f2 ∧ ∫ v, f2 v = 1 := by
    by_cases hlt : ⟪φi.2.1, stdE2⟫_ℝ < 0
    · have heq : f2 = fun v ↦ (visibleFluxSmooth (-v) stdE2 * ballVelCutoff v) *
          ballVelFluxNorm⁻¹ := by
        ext v; simp [f2, hlt]
      rw [heq]
      refine ⟨(by simpa [neg_one_smul] using
          (integrable_visibleFluxSmooth_ballVelCutoff (-1)).mul_const ballVelFluxNorm⁻¹), ?_⟩
      rw [integral_mul_const]
      exact mul_inv_cancel₀ ballVelFluxNorm_pos.ne'
    · have heq : f2 = fun v ↦ (visibleFluxSmooth v stdE2 * ballVelCutoff v) *
          ballVelFluxNorm⁻¹ := by
        ext v; simp [f2, hlt]
      rw [heq]
      refine ⟨(by simpa [one_smul] using
          (integrable_visibleFluxSmooth_ballVelCutoff 1).mul_const ballVelFluxNorm⁻¹), ?_⟩
      rw [integral_mul_const]
      have hneg : ∫ v : EuclideanSpace ℝ (Fin 3), visibleFluxSmooth v stdE2 * ballVelCutoff v =
          ballVelFluxNorm := by
        rw [ballVelFluxNorm, ← integral_neg_eq_self
          (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth (-v) stdE2 * ballVelCutoff v)]
        simp
      rw [hneg]
      exact mul_inv_cancel₀ ballVelFluxNorm_pos.ne'
  have hprod : Integrable (fun φr : PhaseState ↦ f1 φr.1 * (f2 φr.2.1 * f3 φr.2.2))
      (volume.prod (volume.prod volume)) :=
    hf1.1.mul_prod (hf2.1.mul_prod hf3.1)
  have heqK : ballKernel φi = fun φr : PhaseState ↦ f1 φr.1 * (f2 φr.2.1 * f3 φr.2.2) := by
    ext φr; rw [ballKernel]; ring
  rw [heqK]
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ]
    exact hprod
  · rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ,
      integral_prod_mul (f := f1) (g := fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f2 q.1 * f3 q.2),
      integral_prod_mul (f := f2) (g := f3), hf1.2, hf2.2, hf3.2, mul_one, mul_one]

theorem ballKernel_pointwiseReciprocal (c : ℝ) (hc : 0 < c) :
    IsPointwiseReciprocal ballKernel (fun v ↦ visibleFluxSmooth v stdE2)
      (fun φ ↦ (arctanShadowingSystem c hc).hazard φ * ballVelCutoff φ.2.1) := by
  rw [IsPointwiseReciprocal_iff]; intro φi φr
  rcases lt_or_ge ⟪φi.2.1, stdE2⟫_ℝ 0 with hi | hi <;>
    rcases lt_or_ge ⟪-φr.2.1, stdE2⟫_ℝ 0 with hr | hr
  · have hr' : ⟪-φr.2.1, stdE2⟫_ℝ < 0 := hr
    have heq : cauchyTimeDensity φr.2.2 * (c / (1 + φi.2.2 ^ 2)) =
        cauchyTimeDensity (-φi.2.2) * (c / (1 + (-φr.2.2) ^ 2)) := by
      simp only [cauchyTimeDensity, neg_sq]
      have h1 : 0 < 1 + φr.2.2 ^ 2 := by positivity
      have h2 : 0 < 1 + φi.2.2 ^ 2 := by positivity
      field_simp
    have hcube : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φr.1 - φi.1) =
        unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) := by
      have hsub : φi.1 - φr.1 = -(φr.1 - φi.1) := by simp [sub_eq_add_neg]
      by_cases hm : φr.1 - φi.1 ∈ unitCube3
      · have hm' : φi.1 - φr.1 ∈ unitCube3 := by
          rw [hsub, unitCube3_neg_mem_iff]; exact hm
        simp [hm, hm']
      · have hm' : φi.1 - φr.1 ∉ unitCube3 := by
          rw [hsub, unitCube3_neg_mem_iff]; exact hm
        simp [hm, hm']
    simp only [ballKernel, timeReverseState_fst, timeReverseState_snd, hi, hr', ↓reduceIte,
      neg_neg, ballVelCutoff_neg, arctanShadowingSystem_hazard_apply, hcube]
    calc
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          (visibleFluxSmooth (-φr.2.1) stdE2 * ballVelCutoff φr.2.1 * ballVelFluxNorm⁻¹) *
          cauchyTimeDensity φr.2.2 * visibleFluxSmooth φi.2.1 stdE2 *
          (c / (1 + φi.2.2 ^ 2) * ballVelCutoff φi.2.1)
        = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
            (visibleFluxSmooth φi.2.1 stdE2 * ballVelCutoff φi.2.1 * ballVelFluxNorm⁻¹) *
            (cauchyTimeDensity φr.2.2 * (c / (1 + φi.2.2 ^ 2))) *
            visibleFluxSmooth (-φr.2.1) stdE2 * ballVelCutoff φr.2.1 := by ring
      _ = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
            (visibleFluxSmooth φi.2.1 stdE2 * ballVelCutoff φi.2.1 * ballVelFluxNorm⁻¹) *
            (cauchyTimeDensity (-φi.2.2) * (c / (1 + (-φr.2.2) ^ 2))) *
            visibleFluxSmooth (-φr.2.1) stdE2 * ballVelCutoff φr.2.1 := by rw [heq]
      _ = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
            (visibleFluxSmooth φi.2.1 stdE2 * ballVelCutoff φi.2.1 * ballVelFluxNorm⁻¹) *
            cauchyTimeDensity (-φi.2.2) * visibleFluxSmooth (-φr.2.1) stdE2 *
            (c / (1 + (-φr.2.2) ^ 2) * ballVelCutoff φr.2.1) := by ring
  · have hf_rhs : visibleFluxSmooth (-φr.2.1) stdE2 = 0 := visibleFluxSmooth_eq_zero_of_nonneg hr
    simp [ballKernel, hi, hf_rhs]
  · have hf_lhs : visibleFluxSmooth φi.2.1 stdE2 = 0 := visibleFluxSmooth_eq_zero_of_nonneg hi
    rw [ballKernel, ballKernel]
    simp only [timeReverseState_snd, neg_neg, hr, ↓reduceIte, hf_lhs, zero_mul, mul_zero]
  · have hf_lhs : visibleFluxSmooth φi.2.1 stdE2 = 0 := visibleFluxSmooth_eq_zero_of_nonneg hi
    have hf_rhs : visibleFluxSmooth (-φr.2.1) stdE2 = 0 := visibleFluxSmooth_eq_zero_of_nonneg hr
    simp [hf_lhs, hf_rhs]

theorem ballKernelImp_pointwiseReciprocal (c : ℝ) (hc : 0 < c) :
    IsPointwiseReciprocal ballKernelImp (fun v ↦ visibleFluxSmooth v stdE2)
      (fun φ ↦ (arctanShadowingSystem c hc).hazard φ * ballVelCutoff φ.2.1) := by
  have hrec := (IsPointwiseReciprocal_iff _ _ _).mp (ballKernel_pointwiseReciprocal c hc)
  rw [IsPointwiseReciprocal_iff]; intro φi φr
  by_cases hi0 : ⟪φi.2.1, stdE2⟫_ℝ = 0
  · have hl : ballKernelImp φi φr = 0 := by
      rw [ballKernelImp, ite_eq_left_iff.mpr fun h ↦ absurd hi0 h]
    have hf1 : visibleFluxSmooth φi.2.1 stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg hi0.ge
    have hf1' : visibleFluxSmooth (-φi.2.1) stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [inner_neg_left, hi0, neg_zero])
    have hr_ball : ballKernel (timeReverseState φr) (timeReverseState φi) = 0 := by
      rw [ballKernel]
      simp only [timeReverseState_snd, neg_neg]
      split_ifs <;> simp [hf1, hf1']
    have hr_imp : ballKernelImp (timeReverseState φr) (timeReverseState φi) = 0 := by
      rw [ballKernelImp]
      split_ifs <;> [rfl; exact hr_ball]
    rw [hl, hr_imp]
    simp
  · by_cases hr0 : ⟪-φr.2.1, stdE2⟫_ℝ = 0
    · have hr_imp : ballKernelImp (timeReverseState φr) (timeReverseState φi) = 0 := by
        rw [ballKernelImp, timeReverseState_snd, ite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
      have hf2 : visibleFluxSmooth (-φr.2.1) stdE2 = 0 :=
        visibleFluxSmooth_eq_zero_of_nonneg hr0.ge
      have hf2' : visibleFluxSmooth φr.2.1 stdE2 = 0 :=
        visibleFluxSmooth_eq_zero_of_nonneg (by rw [inner_neg_left] at hr0; linarith)
      have hl_ball : ballKernel φi φr = 0 := by
        rw [ballKernel]
        split_ifs <;> simp [hf2, hf2']
      have hl_imp : ballKernelImp φi φr = 0 := by
        rw [ballKernelImp]
        split_ifs <;> [rfl; exact hl_ball]
      rw [hl_imp, hr_imp]
      simp
    · have hl_imp : ballKernelImp φi φr = ballKernel φi φr := by
        rw [ballKernelImp, ite_eq_right_iff]; exact fun h ↦ absurd h hi0
      have hr_imp : ballKernelImp (timeReverseState φr) (timeReverseState φi) =
          ballKernel (timeReverseState φr) (timeReverseState φi) := by
        rw [ballKernelImp, timeReverseState_snd, ite_eq_right_iff]
        exact fun h ↦ absurd h hr0
      rw [hl_imp, hr_imp]
      exact hrec φi φr

theorem ballKernelImp_normalisedOn :
    IsNormalisedOn ballKernelImp (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) := by
  rw [IsNormalisedOn_iff]; intro φi hi0
  have heq : ballKernelImp φi = ballKernel φi := by
    ext φr; simp [ballKernelImp, hi0]
  rw [heq]
  exact ⟨ballKernel_normalised.integrable φi, ballKernel_normalised.integral_eq_one φi⟩

/-! ### 3. Measurability of local-frame transforms and joint non-vacuity witness -/

private theorem measurable_euclidCross_right (w : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ euclidCross v w) := by
  let e : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ euclidCross v w) =
      fun v ↦ e (v.ofLp ⨯₃ w.ofLp) := by
    funext v; ext i; simp [e, euclidCross_apply]
  rw [heq]
  refine e.measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simp only [cross_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.mul measurable_const).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.mul measurable_const)
  · simp only [cross_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.mul measurable_const).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.mul measurable_const)
  · simp only [cross_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.mul measurable_const).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.mul measurable_const)

private theorem measurable_euclidCross_pair :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      euclidCross p.1 p.2) := by
  let e : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      euclidCross p.1 p.2) = fun p ↦ e (p.1.ofLp ⨯₃ p.2.ofLp) := by
    funext p; ext i; simp [e, euclidCross_apply]
  rw [heq]
  refine e.measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simp only [cross_apply]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_fst).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_snd).measurable).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_fst).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_snd).measurable)
  · simp only [cross_apply]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_fst).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_snd).measurable).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_fst).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_snd).measurable)
  · simp only [cross_apply]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_fst).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_snd).measurable).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_fst).measurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_snd).measurable)

theorem measurable_localFrameX :
    Measurable (fun nL : UnitSphere 3 ↦ localFrameX nL.1) := by
  have hc_sub : Continuous (fun nL : UnitSphere 3 ↦ nL.1) := continuous_subtype_val
  have hc_e2 : Continuous (fun _ : UnitSphere 3 ↦ stdE2) := continuous_const
  have hm_cross : Measurable (fun nL : UnitSphere 3 ↦ euclidCross nL.1 stdE2) :=
    (measurable_euclidCross_right stdE2).comp hc_sub.measurable
  have hs : MeasurableSet {nL : UnitSphere 3 | euclidCross nL.1 stdE2 ≠ 0} :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).compl.preimage hm_cross
  have hp : Continuous (fun nL : UnitSphere 3 ↦ stdE2 - ⟪stdE2, nL.1⟫_ℝ • nL.1) :=
    hc_e2.sub ((hc_e2.inner (𝕜 := ℝ) hc_sub).smul hc_sub)
  have hm_perp : Measurable (fun nL : UnitSphere 3 ↦
      -(‖stdE2 - ⟪stdE2, nL.1⟫_ℝ • nL.1‖⁻¹ • (stdE2 - ⟪stdE2, nL.1⟫_ℝ • nL.1))) :=
    ((hp.measurable.norm.inv).smul hp.measurable).neg
  have heq : (fun nL : UnitSphere 3 ↦ localFrameX nL.1) = fun nL ↦
      if nL ∈ {nL : UnitSphere 3 | euclidCross nL.1 stdE2 ≠ 0} then
        -(‖stdE2 - ⟪stdE2, nL.1⟫_ℝ • nL.1‖⁻¹ • (stdE2 - ⟪stdE2, nL.1⟫_ℝ • nL.1))
      else stdE0 := by
    ext nL; rw [localFrameX_def]; rfl
  rw [heq]
  exact Measurable.ite hs hm_perp measurable_const

theorem measurable_localFrameY :
    Measurable (fun nL : UnitSphere 3 ↦ localFrameY nL.1) := by
  have heq : (fun nL : UnitSphere 3 ↦ localFrameY nL.1) =
      fun nL ↦ euclidCross nL.1 (localFrameX nL.1) := by
    ext nL; rw [localFrameY_def]
  rw [heq]
  exact measurable_euclidCross_pair.comp
    (continuous_subtype_val.measurable.prodMk measurable_localFrameX)

theorem measurable_localFrameIsoOfNormal_apply :
    Measurable (fun p : UnitSphere 3 × EuclideanSpace ℝ (Fin 3) ↦
      localFrameIsoOfNormal p.1 p.2) := by
  let e : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hm_x : Measurable (fun p : UnitSphere 3 × EuclideanSpace ℝ (Fin 3) ↦
      ⟪localFrameX p.1.1, p.2⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((measurable_localFrameX.comp measurable_fst).prodMk measurable_snd)
  have hm_y : Measurable (fun p : UnitSphere 3 × EuclideanSpace ℝ (Fin 3) ↦
      ⟪localFrameY p.1.1, p.2⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((measurable_localFrameY.comp measurable_fst).prodMk measurable_snd)
  have hm_z : Measurable (fun p : UnitSphere 3 × EuclideanSpace ℝ (Fin 3) ↦
      ⟪p.1.1, p.2⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((continuous_subtype_val.measurable.comp measurable_fst).prodMk measurable_snd)
  have heq : (fun p : UnitSphere 3 × EuclideanSpace ℝ (Fin 3) ↦
      localFrameIsoOfNormal p.1 p.2) = fun p ↦ e ![⟪localFrameX p.1.1, p.2⟫_ℝ,
      ⟪localFrameY p.1.1, p.2⟫_ℝ, ⟪p.1.1, p.2⟫_ℝ] := by
    funext p; ext i
    fin_cases i <;> simp [e]
  rw [heq]
  refine e.measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i <;> simpa using ‹_›

theorem measurable_transformPhaseState_localFrame :
    Measurable (fun p : UnitSphere 3 × PhaseState ↦
      transformPhaseState (localFrameIsoOfNormal p.1) p.2) := by
  have heq : (fun p : UnitSphere 3 × PhaseState ↦
      transformPhaseState (localFrameIsoOfNormal p.1) p.2) = fun p ↦
      (localFrameIsoOfNormal p.1 p.2.1, localFrameIsoOfNormal p.1 p.2.2.1, p.2.2.2) := by
    ext1 p; exact transformPhaseState_def (localFrameIsoOfNormal p.1) p.2
  rw [heq]
  exact (measurable_localFrameIsoOfNormal_apply.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_localFrameIsoOfNormal_apply.comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem measurable_ballKernel : Measurable (Function.uncurry ballKernel) := by
  have hm_cube : Measurable (fun q : PhaseState × PhaseState ↦
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (q.2.1 - q.1.1)) :=
    (measurable_const.indicator measurableSet_unitCube3).comp
      ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))
  have hc_e2 : Continuous (fun _ : PhaseState × PhaseState ↦ stdE2) := continuous_const
  have hc_v : Continuous (fun q : PhaseState × PhaseState ↦ q.1.2.1) := by fun_prop
  have hm_sign : MeasurableSet {q : PhaseState × PhaseState | ⟪q.1.2.1, stdE2⟫_ℝ < 0} :=
    measurableSet_Iio.preimage (hc_v.inner (𝕜 := ℝ) hc_e2).measurable
  have hm_vis : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth v stdE2) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth v stdE2) =
        fun v ↦ max (-⟪v, stdE2⟫_ℝ) 0 := funext fun v ↦ visibleFluxSmooth_eq_max v stdE2
    rw [heq]
    exact ((continuous_id.inner (continuous_const :
      Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ stdE2))).neg).max continuous_const
  have hm_vr : Measurable (fun q : PhaseState × PhaseState ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_branch : Measurable (fun q : PhaseState × PhaseState ↦
      if ⟪q.1.2.1, stdE2⟫_ℝ < 0 then visibleFluxSmooth (-q.2.2.1) stdE2
      else visibleFluxSmooth q.2.2.1 stdE2) :=
    Measurable.ite hm_sign (hm_vis.measurable.comp hm_vr.neg) (hm_vis.measurable.comp hm_vr)
  have heq : Function.uncurry ballKernel = fun q : PhaseState × PhaseState ↦
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (q.2.1 - q.1.1) *
        ((if ⟪q.1.2.1, stdE2⟫_ℝ < 0 then visibleFluxSmooth (-q.2.2.1) stdE2
          else visibleFluxSmooth q.2.2.1 stdE2) *
          ballVelCutoff q.2.2.1 * ballVelFluxNorm⁻¹) *
        cauchyTimeDensity q.2.2.2 := by
    ext ⟨φi, φr⟩; rw [Function.uncurry_apply_pair, ballKernel]
  rw [heq]
  exact (hm_cube.mul ((hm_branch.mul (measurable_ballVelCutoff.comp hm_vr)).mul_const _)).mul
    (measurable_cauchyTimeDensity.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem measurable_singleReflectionIntegrand_ballKernel :
    Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      singleReflectionIntegrand ballKernel (fun _ ↦ uniformNormalDensity) p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      singleReflectionIntegrand ballKernel (fun _ ↦ uniformNormalDensity) p.1.1 p.1.2 p.2) =
      fun p ↦ ballKernel (transformPhaseState (localFrameIsoOfNormal p.2) p.1.1)
          (transformPhaseState (localFrameIsoOfNormal p.2) p.1.2) *
        (visibleFluxSmooth p.1.1.2.1 p.2.1 / visibleFlux uniformNormalDensity p.1.1.2.1) *
        (sphereArea 3)⁻¹ := by
    ext p; rw [singleReflectionIntegrand_def, uniformNormalDensity_apply]
  rw [heq]
  have hm_tf1 : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      transformPhaseState (localFrameIsoOfNormal p.2) p.1.1) :=
    measurable_transformPhaseState_localFrame.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hm_tf2 : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      transformPhaseState (localFrameIsoOfNormal p.2) p.1.2) :=
    measurable_transformPhaseState_localFrame.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm_vis_pair : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      visibleFluxSmooth p.1.1.2.1 p.2.1) := by
    have hcont : Continuous (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
        visibleFluxSmooth p.1.1.2.1 p.2.1) := by
      have heq' : (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
          visibleFluxSmooth p.1.1.2.1 p.2.1) =
          fun p ↦ max (-⟪p.1.1.2.1, p.2.1⟫_ℝ) 0 := by
        ext p; exact visibleFluxSmooth_eq_max _ _
      rw [heq']
      have hc1 : Continuous (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦ p.1.1.2.1) :=
        by fun_prop
      exact ((hc1.inner (continuous_subtype_val.comp continuous_snd)).neg).max continuous_const
    exact hcont.measurable
  have hm_Q : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      visibleFlux uniformNormalDensity v) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
        visibleFluxSmooth p.1 p.2.1 * (sphereArea 3)⁻¹) := by
      have heq' : (fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
          visibleFluxSmooth p.1 p.2.1 * (sphereArea 3)⁻¹) =
          fun p ↦ max (-⟪p.1, p.2.1⟫_ℝ) 0 * (sphereArea 3)⁻¹ := by
        ext p; rw [visibleFluxSmooth_eq_max]
      rw [heq']
      exact (((continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).neg).max
        continuous_const).mul continuous_const
    let f : UnitSphere 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun nL v ↦
      visibleFluxSmooth v nL.1 * (sphereArea 3)⁻¹
    have hstr : StronglyMeasurable (Function.uncurry f) :=
      (hcont.measurable.comp measurable_swap).stronglyMeasurable
    have hfun : visibleFlux uniformNormalDensity = fun v ↦
        ∫ nL : UnitSphere 3, f nL v ∂(sphereMeasure 3) := by
      ext v; simp [visibleFlux_def, uniformNormalDensity_apply, f]
    rw [hfun]
    exact hstr.integral_prod_left.measurable
  have hm_Q_p : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      visibleFlux uniformNormalDensity p.1.1.2.1) :=
    hm_Q.comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  exact ((measurable_ballKernel.comp (hm_tf1.prodMk hm_tf2)).mul
    (hm_vis_pair.div hm_Q_p)).mul_const _

/-- Joint non-vacuity theorem: a single concrete non-degenerate physical tuple satisfies all
standing single-scale shadowing axioms, `pointwiseScatteringKernelSet` admissibility,
`singleReflectionKernel` normalisation & reciprocity, and `multiReflectionKernel` normalisation and
`n = 1` global reciprocity simultaneously under standard Lean axioms. -/
theorem joint_standing_hypotheses_nonvacuous :
    let H : HeightSurface := sinHeightSurface
    let p : NormalDensity := uniformNormalDensity
    let S : ShadowingSystem := arctanShadowingSystem halfArctanRate halfArctanRate_pos
    let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * ballVelCutoff φ.2.1
    H.toLevelSetSurface.localNormal (vec3OfXY 0 (H.ξ (0, 0))) 0 ≠ stdE2 ∧
      (∃! ξ, ContDiff ℝ 2 ξ ∧
        ∀ xy t, H.toLevelSetSurface.gamma (vec3OfXY xy (ξ (xy, t)), t) = 0) ∧
      HasShadowingLimits S ∧
      HasTimeReversalSymmetry S ∧
      HasShadowingReciprocity S ∧
      HasCorrectedHazardRate S ∧
      HasShadowingIntegralCondition S ∧
      ballKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 ∧
      IsNormalisedOn (singleReflectionKernel ballKernel (fun _ ↦ p))
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsNormalisedOn (multiReflectionKernel (singleReflectionKernel ballKernel (fun _ ↦ p)) S)
        (fun φ ↦ 0 < visibleFlux p φ.2.1) ∧
      IsImpermeable ballKernelImp stdE2 ∧
      IsNormalisedOn ballKernelImp (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) ∧
      IsPointwiseReciprocal (singleReflectionKernel ballKernelImp (fun _ ↦ p))
        (visibleFlux p) fφ0 ∧
      IsGlobalReciprocal
        (multiReflectionTerm (singleReflectionKernel ballKernelImp (fun _ ↦ p)) S 0)
        (visibleFlux p) fφ0 S.masking := by
  intro H p S fφ0
  have hS_lim := arctanShadowingSystem_hasShadowingLimits halfArctanRate halfArctanRate_pos
  have hS_sym := arctanShadowingSystem_hasTimeReversalSymmetry halfArctanRate halfArctanRate_pos
  have hS_rec := arctanShadowingSystem_hasShadowingReciprocity halfArctanRate halfArctanRate_pos
  have hS_haz := arctanShadowingSystem_hasCorrectedHazardRate halfArctanRate halfArctanRate_pos
  have hS_int := arctanShadowingSystem_hasShadowingIntegralCondition
    halfArctanRate halfArctanRate_pos
  have hKL_mem : ballKernel ∈
      pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 :=
    (mem_pointwiseScatteringKernelSet_iff _ _ _).mpr
      ⟨ballKernel_pointwiseReciprocal halfArctanRate halfArctanRate_pos,
        ballKernel_normalised, ballKernel_nonneg⟩
  have hS_cont2 : Continuous (Function.uncurry S.twoPoint) := by
    have heq : Function.uncurry S.twoPoint = fun q : PhaseState × PhaseState ↦
        Real.exp (-halfArctanRate * |Real.arctan q.1.2.2 - Real.arctan q.2.2.2|) := by
      ext ⟨a, b⟩; exact arctanShadowingSystem_twoPoint_apply _ _ a b
    rw [heq]
    have ht1 : Continuous (fun q : PhaseState × PhaseState ↦ q.1.2.2) := by fun_prop
    have ht2 : Continuous (fun q : PhaseState × PhaseState ↦ q.2.2.2) := by fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_arctan.comp ht1).sub (Real.continuous_arctan.comp ht2)).abs)
  have hS_cont1 : Continuous S.onePoint := by
    have heq : S.onePoint = fun φ : PhaseState ↦
        Real.exp (-halfArctanRate * (Real.pi / 2 - Real.arctan φ.2.2)) := by
      ext φ; exact arctanShadowingSystem_onePoint_apply _ _ φ
    rw [heq]
    have ht : Continuous (fun φ : PhaseState ↦ φ.2.2) := by fun_prop
    exact Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (Real.continuous_arctan.comp ht)))
  have hS_contf : Continuous S.hazard := by
    have heq : S.hazard = fun φ : PhaseState ↦ halfArctanRate / (1 + φ.2.2 ^ 2) := by
      ext φ; exact arctanShadowingSystem_hazard_apply _ _ φ
    rw [heq]
    have ht : Continuous (fun φ : PhaseState ↦ φ.2.2) := by fun_prop
    exact continuous_const.div (continuous_const.add (ht.pow 2)) (fun φ ↦ by positivity)
  let ε : ℝ := Real.exp (-halfArctanRate * Real.pi) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 := by
    dsimp [ε]
    have hexp : Real.exp (-halfArctanRate * Real.pi) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [halfArctanRate_pos, Real.pi_pos])
    linarith
  have hsingle_norm : IsNormalisedOn (singleReflectionKernel ballKernel (fun _ ↦ p))
      (fun φ ↦ 0 < visibleFlux p φ.2.1) := by
    refine singleReflectionKernel_normalisedOn_of_aesm ballKernel_nonneg ballKernel_normalised
      (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) (fun _ hQ ↦ hQ) fun φi _ ↦ ?_
    exact (measurable_singleReflectionIntegrand_ballKernel.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  have hcond_esc : ∀ φi : PhaseState, 0 < visibleFlux p φi.2.1 → ε < ∫ φr : PhaseState,
      (∫ nL : UnitSphere 3, singleReflectionIntegrand ballKernel (fun _ ↦ p) φi φr nL
        ∂(sphereMeasure 3)) * S.onePoint φr := by
    intro φi hQi
    have hint_k : Integrable (singleReflectionKernel ballKernel (fun _ ↦ p) φi) :=
      ((IsNormalisedOn_iff _ _).mp hsingle_norm φi hQi).1
    have h1_k : ∫ φr : PhaseState, singleReflectionKernel ballKernel (fun _ ↦ p) φi φr = 1 :=
      ((IsNormalisedOn_iff _ _).mp hsingle_norm φi hQi).2
    have h2ε : ∫ φr : PhaseState,
        (2 * ε) * singleReflectionKernel ballKernel (fun _ ↦ p) φi φr = 2 * ε := by
      rw [integral_const_mul, h1_k, mul_one]
    have hle : ∫ φr : PhaseState,
        (2 * ε) * singleReflectionKernel ballKernel (fun _ ↦ p) φi φr ≤
        ∫ φr : PhaseState, singleReflectionKernel ballKernel (fun _ ↦ p) φi φr * S.onePoint φr := by
      refine integral_mono (hint_k.const_mul _) ?_ fun φr ↦ ?_
      · exact (hint_k.bdd_mul hS_cont1.aestronglyMeasurable (ae_of_all _ fun φr ↦ by
          rw [Real.norm_of_nonneg (S.onePoint_nonneg φr)]; exact S.onePoint_le_one φr)).congr
          (ae_of_all _ fun φr ↦ mul_comm _ _)
      · have hk_nn :=
          (singleReflectionKernel_nonneg ballKernel_nonneg (fun _ nL ↦ p.apply_nonneg nL)).apply
            φi φr
        have hs_ge : 2 * ε ≤ S.onePoint φr := by
          dsimp [ε]; rw [mul_div_cancel₀ _ (by norm_num)]
          exact arctanShadowingSystem_onePoint_ge_exp_neg_pi halfArctanRate halfArctanRate_pos φr
        calc (2 * ε) * singleReflectionKernel ballKernel (fun _ ↦ p) φi φr
            = singleReflectionKernel ballKernel (fun _ ↦ p) φi φr * (2 * ε) := mul_comm _ _
          _ ≤ singleReflectionKernel ballKernel (fun _ ↦ p) φi φr * S.onePoint φr :=
              mul_le_mul_of_nonneg_left hs_ge hk_nn
    have hfun_lhs : (fun φr ↦ (∫ nL : UnitSphere 3,
        singleReflectionIntegrand ballKernel (fun _ ↦ p) φi φr nL ∂(sphereMeasure 3)) *
        S.onePoint φr) =
        fun φr ↦ singleReflectionKernel ballKernel (fun _ ↦ p) φi φr * S.onePoint φr := by
      ext φr
      rw [singleReflectionKernel_def]
    rw [hfun_lhs]
    linarith
  have hmulti_norm : IsNormalisedOn
      (multiReflectionKernel (singleReflectionKernel ballKernel (fun _ ↦ p)) S)
      (fun φ ↦ 0 < visibleFlux p φ.2.1) :=
    multiReflectionKernel_normalisedOn_singleReflection ballKernel_nonneg ballKernel_normalised
      (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable)
      (fun v hv ↦ visibleFlux_uniformNormalDensity_pos hv)
      measurable_singleReflectionIntegrand_ballKernel
      hS_cont2.measurable hS_cont1.measurable hS_contf.measurable hS_int hε_pos hε_le hcond_esc
  have hfφ0_inv : ∀ (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (φ : PhaseState), fφ0 (transformPhaseState e φ) = fφ0 φ := fun e φ ↦ by
    simp [fφ0, S, arctanShadowingSystem_hazard_apply, transformPhaseState_def]
  have hsingle_rec : IsPointwiseReciprocal (singleReflectionKernel ballKernelImp (fun _ ↦ p))
      (visibleFlux p) fφ0 := by
    rw [IsPointwiseReciprocal_iff]; intro φi φr
    exact singleReflectionKernel_pointwiseReciprocal_of_rotInv ballKernelImp_impermeable
      (ballKernelImp_pointwiseReciprocal halfArctanRate halfArctanRate_pos) hfφ0_inv
      (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) (fun _ ↦ rfl)
  have hmulti0_rec : IsGlobalReciprocal
      (multiReflectionTerm (singleReflectionKernel ballKernelImp (fun _ ↦ p)) S 0)
      (visibleFlux p) fφ0 S.masking := by
    refine isGlobalReciprocal_multiReflectionTerm_zero_of_normalDensity p ballKernelImp_nonneg
      ballKernelImp_impermeable (fun nL ↦ ?_) hS_sym
    rw [show (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)) = fφ0 from
      funext fun φ ↦ hfφ0_inv _ φ]
    exact ballKernelImp_pointwiseReciprocal halfArctanRate halfArctanRate_pos
  exact ⟨sinHeightSurface_nonflat, existsUnique_height_of_levelSet H.heightLevelSetCondition,
    hS_lim, hS_sym, hS_rec, hS_haz, hS_int, hKL_mem, hsingle_norm, hmulti_norm,
    ballKernelImp_impermeable, ballKernelImp_normalisedOn, hsingle_rec, hmulti0_rec⟩

/-! ### 4. Case-1 Structural Errata Disproofs -/

/-- Erratum 1 (`def:global_frame`, `sn-article.tex:596-611`): averaging two unit surface normals
can yield a nonzero vector `n_G` with `‖n_G‖ < 1`, violating unit normalization. -/
theorem erratum_global_frame_norm_lt_one :
    ∃ (n1 n2 : UnitSphere 3) (nG : EuclideanSpace ℝ (Fin 3)),
      nG = (1 / 2 : ℝ) • (n1.1 + n2.1) ∧
      HasGlobalNormalAvg (fun _ _ ↦ nG) (fun _ _ ↦ 1) nG ∧ nG ≠ 0 ∧ ‖nG‖ < 1 := by
  let n1 : UnitSphere 3 := ⟨stdE2, mem_sphere_zero_iff_norm.mpr norm_stdE2⟩
  let n2 : UnitSphere 3 := ⟨stdE0, mem_sphere_zero_iff_norm.mpr norm_stdE0⟩
  let nG : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (n1.1 + n2.1)
  have havg : HasGlobalNormalAvg (fun _ _ ↦ nG) (fun _ _ ↦ 1) nG := by
    rw [HasGlobalNormalAvg_def]
    simp only [inv_one, one_smul]
    exact tendsto_const_nhds
  have h0 : nG 0 = 1 / 2 := by simp [nG, n1, n2]
  have h1 : nG 1 = 0 := by simp [nG, n1, n2]
  have h2 : nG 2 = 1 / 2 := by simp [nG, n1, n2]
  have hne : nG ≠ 0 := by intro hz; rw [hz] at h0; simp at h0
  have hsq : ‖nG‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [h0, h1, h2]; norm_num
  have hlt : ‖nG‖ < 1 := by nlinarith [norm_nonneg nG]
  exact ⟨n1, n2, nG, rfl, havg, hne, hlt⟩

/-- Erratum 2a (`def:local_frame`, `sn-article.tex:693-701`): literal raw local basis has
`det = -1` (left-handed). -/
theorem erratum_local_frame_raw_left_handed {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : θ₁ < Real.pi / 2) :
    let nL : UnitSphere 3 :=
      ⟨sphericalNormal θ₁ θ₂, mem_sphere_zero_iff_norm.mpr (norm_sphericalNormal θ₁ θ₂)⟩
    Matrix.det ![(localFrameXRaw nL.1).ofLp, (localFrameYRaw nL.1).ofLp, nL.1.ofLp] = -1 := by
  intro nL
  have hs : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hcross : euclidCross nL.1 stdE2 ≠ 0 := by
    intro hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    simp only [euclidCross_apply, nL, sphericalNormal_apply, stdE2_apply, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, PiLp.zero_apply] at h0 h1'
    have hsin : Real.sin θ₁ * Real.sin θ₂ = 0 := by simpa using h0
    have hcos : Real.sin θ₁ * Real.cos θ₂ = 0 := by
      have h' : -(Real.sin θ₁ * Real.cos θ₂) = 0 := by simpa using h1'
      linarith
    have hs2 : Real.sin θ₂ = 0 := (mul_eq_zero.mp hsin).resolve_left hs.ne'
    have hc2 : Real.cos θ₂ = 0 := (mul_eq_zero.mp hcos).resolve_left hs.ne'
    have hsc := Real.sin_sq_add_cos_sq θ₂
    rw [hs2, hc2] at hsc; norm_num at hsc
  have hx_raw : localFrameXRaw nL.1 = -localFrameX nL.1 := by
    rw [localFrameXRaw_def, localFrameX_def, ite_eq_left hcross, ite_eq_left hcross, neg_neg]
  have hy_raw : localFrameYRaw nL.1 = localFrameY nL.1 := by
    rw [localFrameYRaw_def, hx_raw, localFrameY_def, ← euclidCross_anticomm]
    ext i; fin_cases i <;> simp [euclidCross_apply, cross_apply] <;> ring
  have hmat : ![(localFrameXRaw nL.1).ofLp, (localFrameYRaw nL.1).ofLp, nL.1.ofLp] =
      ![-(localFrameX nL.1).ofLp, (localFrameY nL.1).ofLp, nL.1.ofLp] := by
    rw [hx_raw, hy_raw]; rfl
  rw [hmat, ← triple_product_euclid_eq_det]
  have hso3 := (Matrix.mem_specialOrthogonalGroup_iff.mp
    (localFrameOfUnitNormal nL).toMatrix_mem_SO3).2
  rw [localFrameOfUnitNormal_toMatrix, ← triple_product_euclid_eq_det] at hso3
  have hneg : (WithLp.toLp 2 (-(localFrameX nL.1).ofLp) : EuclideanSpace ℝ (Fin 3)) =
      -(localFrameX nL.1) := rfl
  change ⟪WithLp.toLp 2 (-(localFrameX nL.1).ofLp), _⟫_ℝ = -1
  rw [hneg, inner_neg_left]
  change -⟪localFrameX nL.1, euclidCross (localFrameY nL.1) nL.1⟫_ℝ = -1
  linarith

/-- Erratum 2b (`def:local_frame` vs `pp2:eq:global_local_vector_trans`): literal raw basis row
matrix disagrees in the sign of row 0 with `T_y(θ₁) T_z(θ₂)`. -/
theorem erratum_local_frame_raw_ne_transform {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : θ₁ < Real.pi / 2) :
    let nL : UnitSphere 3 :=
      ⟨sphericalNormal θ₁ θ₂, mem_sphere_zero_iff_norm.mpr (norm_sphericalNormal θ₁ θ₂)⟩
    ![(localFrameXRaw nL.1).ofLp, (localFrameYRaw nL.1).ofLp, nL.1.ofLp] ≠
      localTransformMatrix θ₁ θ₂ := by
  intro nL heq
  have hdet := congrArg Matrix.det heq
  have hdet1 : Matrix.det (localTransformMatrix θ₁ θ₂) = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (localTransformMatrix_mem_SO3 θ₁ θ₂)).2
  rw [erratum_local_frame_raw_left_handed h1 h2, hdet1] at hdet
  norm_num at hdet

/-- Erratum 3a (`def:shadowing_single_scale`): `arctanShadowingSystem` violates the unsigned
literal hazard equation `HasLiteralHazardRate`. -/
theorem erratum_arctan_not_hasLiteralHazardRate (c : ℝ) (hc : 0 < c) :
    ¬ HasLiteralHazardRate (arctanShadowingSystem c hc) := by
  intro hlit
  have hcorr := (HasCorrectedHazardRate_def _).mp
    (arctanShadowingSystem_hasCorrectedHazardRate c hc) (0, 0, 0) 1 one_pos
  have hlit1 := (HasLiteralHazardRate_def _).mp hlit (0, 0, 0) 1 one_pos
  rw [hcorr] at hlit1
  have h2p : 0 < (arctanShadowingSystem c hc).twoPoint (ballisticState (0, 0, 0) 1) (0, 0, 0) := by
    rw [arctanShadowingSystem_twoPoint_apply]; exact Real.exp_pos _
  have hhaz : 0 < (arctanShadowingSystem c hc).hazard (ballisticState (0, 0, 0) 1) := by
    rw [arctanShadowingSystem_hazard_apply]; positivity
  linarith [mul_pos h2p hhaz]

/-- Erratum 3b (`def:shadowing_single_scale`): `HasLiteralHazardRate` is mathematically
incompatible with `HasShadowingLimits` and `HasShadowingIntegralCondition` on any smooth
system with `S(φ_r) < 1 / 2` along a non-zero velocity ray. -/
theorem erratum_shadowing_literal_hazard_contradicts_limits {S : ShadowingSystem}
    (hlim : HasShadowingLimits S) (hint : HasShadowingIntegralCondition S)
    {φr : PhaseState} (hv : φr.2.1 ≠ 0) (hs : S.onePoint φr < 1 / 2)
    (hdiff : ∀ τ : ℝ, 0 < τ →
      DifferentiableAt ℝ (fun s ↦ S.twoPoint (ballisticState φr s) φr) τ) :
    ¬ HasLiteralHazardRate S := by
  intro hlit
  let g : ℝ → ℝ := fun s ↦ S.twoPoint (ballisticState φr s) φr
  let g' : ℝ → ℝ := fun s ↦ S.twoPoint (ballisticState φr s) φr * S.hazard (ballisticState φr s)
  have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hd : HasDerivAt g (deriv (fun s ↦ S.twoPoint (ballisticState φr s) φr) τ) τ :=
      (hdiff τ hτ).hasDerivAt
    have heq := (HasLiteralHazardRate_def S).mp hlit φr τ hτ
    rwa [heq] at hd
  have hmono_g : MonotoneOn g (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun τ hτ ↦ (hdiff τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hdiff τ (by rw [interior_Ioi] at hτ; exact hτ)).differentiableWithinAt)
      (fun τ hτ ↦ by
        have hτ' : τ ∈ Set.Ioi (0 : ℝ) := by rw [interior_Ioi] at hτ; exact hτ
        rw [(hderiv τ hτ').deriv]
        exact mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))
  have htend : Tendsto g atTop (nhds (S.onePoint φr)) := by
    have hmap : Tendsto (fun τ : ℝ ↦ ballisticState φr τ) atTop
        (comap (fun φi : PhaseState ↦ (‖φi.1 - φr.1‖, φi.2.2 - φr.2.2)) (atTop ×ˢ atTop)) := by
      rw [tendsto_comap_iff]
      refine Tendsto.prodMk ?_ ?_
      · have hnorm : (fun τ : ℝ ↦ ‖(ballisticState φr τ).1 - φr.1‖) = fun τ ↦ |τ| * ‖φr.2.1‖ := by
          ext τ; simp [ballisticState_fst, norm_smul, Real.norm_eq_abs]
        rw [hnorm]
        exact (tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hv))
      · have hid : (fun τ : ℝ ↦ (ballisticState φr τ).2.2 - φr.2.2) = id := by ext τ; simp
        rw [hid]
        exact tendsto_id
    exact ((HasShadowingLimits_def S).mp hlim).1 φr |>.comp hmap
  have hg_le : ∀ τ ∈ Set.Ioi (0 : ℝ), g τ ≤ S.onePoint φr := fun τ hτ ↦
    ge_of_tendsto htend (eventually_atTop.mpr ⟨τ, fun b hb ↦ by
      have hτ0 : (0 : ℝ) < τ := hτ
      have hb0 : (0 : ℝ) < b := lt_of_lt_of_le hτ0 hb
      exact hmono_g hτ0 hb0 hb⟩)
  have hint_pos : ∀ a b : ℝ, 0 < a → a ≤ b → ∫ τ in a..b, g' τ ≤ S.onePoint φr :=
    fun a b ha hab ↦ by
      have hintab : IntervalIntegrable g' volume a b := by
        rcases (HasShadowingIntegralCondition_iff S).mp hint φr with ⟨_, hIci⟩
        refine (hIci.mono_set ?_).intervalIntegrable
        rw [Set.uIcc_of_le hab]
        exact fun x hx ↦ le_trans ha.le hx.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x
        (by rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1)) hintab]
      have hgb := hg_le b (lt_of_lt_of_le ha hab)
      have hga : 0 ≤ g a := S.twoPoint_nonneg _ _
      linarith
  obtain ⟨heq_rec, hint_Ici⟩ := (HasShadowingIntegralCondition_iff S).mp hint φr
  rw [recollisionProb_def, MeasureTheory.integral_Ici_eq_integral_Ioi] at heq_rec
  have hIoi_int : IntegrableOn g' (Set.Ioi 0) := hint_Ici.mono_set Set.Ioi_subset_Ici_self
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  let F : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioc (a n) (b n)).indicator g'
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    dsimp [a, b]
    have hge : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (inv_le_one_of_one_le₀ hge).trans hge
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    hIoi_int.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bound : ∀ n : ℕ, ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ‖F n τ‖ ≤ ‖g' τ‖ := fun n ↦
    ae_of_all _ fun τ ↦ norm_indicator_le_norm_self g' τ
  have hF_lim : ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun n ↦ F n τ) atTop (nhds (g' τ)) := by
    refine ae_restrict_mem measurableSet_Ioi |>.mono fun τ hτ ↦ ?_
    have hτ' : 0 < τ := hτ
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hτ'
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt τ
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
    have h1 : a n < τ := by
      dsimp [a]
      have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((N₁ : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by
          have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
          linarith)
      exact lt_of_le_of_lt hle hN₁
    have h2 : τ ≤ b n := by
      dsimp [b]
      have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      linarith
    have hmem : τ ∈ Set.Ioc (a n) (b n) := ⟨h1, h2⟩
    exact (Set.indicator_of_mem hmem g').symm
  have htend_int : Tendsto (fun n ↦ ∫ τ in Set.Ioi (0 : ℝ), F n τ) atTop
      (nhds (∫ τ in Set.Ioi (0 : ℝ), g' τ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖g' τ‖)
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hIoi_int.norm hF_lim
  have hF_le : ∀ n : ℕ, ∫ τ in Set.Ioi (0 : ℝ), F n τ ≤ S.onePoint φr := fun n ↦ by
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (a n) (b n) = Set.Ioc (a n) (b n) := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, and_iff_right_iff_imp]
      intro h; exact lt_trans (ha_pos n) h.1
    rw [setIntegral_indicator measurableSet_Ioc, hsub,
      ← intervalIntegral.integral_of_le (hab n)]
    exact hint_pos (a n) (b n) (ha_pos n) (hab n)
  have hle_lim : ∫ τ in Set.Ioi (0 : ℝ), g' τ ≤ S.onePoint φr :=
    le_of_tendsto htend_int (Eventually.of_forall hF_le)
  rw [heq_rec] at hle_lim
  linarith

/-- Erratum 4 (`def:visible_flux`, `sn-article.tex:445-447`): on a smooth surface with normal `n_G`,
`Q(n_G | n_G) = 0 ≠ 1 = |⟪n_G, n_G⟫|`. -/
theorem erratum_visible_flux_dirac_ne_abs (nG : UnitSphere 3) :
    visibleFluxOfMeasure (Measure.dirac nG) nG.1 = 0 ∧ |⟪nG.1, nG.1⟫_ℝ| = 1 ∧
      visibleFluxOfMeasure (Measure.dirac nG) nG.1 ≠ |⟪nG.1, nG.1⟫_ℝ| := by
  have h1 : visibleFluxOfMeasure (Measure.dirac nG) nG.1 = 0 := by
    rw [visibleFluxOfMeasure_dirac, visibleFluxSmooth_eq_zero_of_nonneg (real_inner_self_nonneg)]
  have h2 : |⟪nG.1, nG.1⟫_ℝ| = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp nG.2]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Erratum 5 (`def:impermeability` + `def:normalisation` in `def:scattering_kernel_set`):
no scattering kernel can be simultaneously normalised on all `v_i ∈ ℝ³` and impermeable wrt a
nonzero normal `n_G`. -/
theorem erratum_admissibleScatteringKernelSet_empty {nG : EuclideanSpace ℝ (Fin 3)}
    (hnG : nG ≠ 0) (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 M : PhaseState → ℝ) :
    admissibleScatteringKernelSet nG Q fφ0 M = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro K hK
  rw [mem_admissibleScatteringKernelSet_iff] at hK
  rcases hK with ⟨himp, _, hnorm, _⟩
  let v0 : EuclideanSpace ℝ (Fin 3) := euclidCross nG (globalRefVec nG)
  let φi : PhaseState := (0, v0, 0)
  have hv0 : ⟪φi.2.1, nG⟫_ℝ = 0 := euclidCross_inner_left nG (globalRefVec nG)
  have hW_ne_top : (Submodule.span ℝ ({nG} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ ≠ ⊤ := by
    intro htop
    have hmem : nG ∈ (Submodule.span ℝ ({nG} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ := by
      rw [htop]; trivial
    have h0 : ⟪nG, nG⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hmem
    exact hnG (inner_self_eq_zero.mp h0)
  have hvolW : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ((Submodule.span ℝ ({nG} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ : Set _) = 0 :=
    Measure.addHaar_submodule volume _ hW_ne_top
  have hvol_zero : (volume : Measure PhaseState) {φr : PhaseState | ⟪-φr.2.1, nG⟫_ℝ = 0} = 0 := by
    let W : Set (EuclideanSpace ℝ (Fin 3)) :=
      ((Submodule.span ℝ ({nG} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ : Set _)
    have heq : {φr : PhaseState | ⟪-φr.2.1, nG⟫_ℝ = 0} =
        Set.univ ×ˢ (W ×ˢ Set.univ) := by
      ext φr
      simp [W, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_left]
    rw [heq, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      hvolW, zero_mul, mul_zero]
  have hae : K φi =ᵐ[volume] 0 := by
    have hne : ∀ᵐ φr : PhaseState, ⟪-φr.2.1, nG⟫_ℝ ≠ 0 := by
      rw [ae_iff]; simpa using hvol_zero
    filter_upwards [hne] with φr hr
    refine (IsImpermeable_iff K nG).mp himp φi φr ?_
    rw [hv0, Real.sign_zero]
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have hint0 : ∫ φr : PhaseState, K φi φr = 0 := integral_eq_zero_of_ae hae
  have hint1 : ∫ φr : PhaseState, K φi φr = 1 := hnorm.integral_eq_one φi
  linarith

/-- Erratum 6 (`eq:shadowing_single_scale_condition_3`, `sn-article.tex:2408-2415`): the uniform
escape-probability lower bound fails for every `KL, pn, S, ε > 0` at `v_i = 0`. -/
theorem erratum_escape_lower_bound_fails_at_zero_vel (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ) (S : ShadowingSystem)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ HasEscapeLowerBound (singleReflectionKernel KL pn) S ε := by
  intro h
  have h0 := (HasEscapeLowerBound_iff _ _ _).mp h (0, 0, 0)
  have hzero : ∫⁻ φr : PhaseState,
      ENNReal.ofReal (singleReflectionKernel KL pn (0, 0, 0) φr) *
        ENNReal.ofReal (S.onePoint φr) = 0 := by
    simp [singleReflectionKernel_vel_zero]
  rw [hzero] at h0
  exact (ENNReal.ofReal_pos.mpr hε).not_ge h0

end

end Papers.arxiv_2605_31109

end
