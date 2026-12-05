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
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection
public import Papers.arxiv_2605_31109.Witnesses
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleKernel
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleSetup
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleSplitting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Two-Reflection Reciprocity Remainder and Lower Bounds (`n = 2`)

Establishes the quantitative off-collar remainder upper bounds and the strictly positive
two-reflection (`k = 1`, `n = 2`) lower bound for `recGlobalKernel η` and
`arctanShadowingSystem c hc`:

- Off-collar remainder bounds `RHS_Rem1 ≤ C1 * η * c^2` (`recRHS_Rem1_le`) and
  `RHS_Rem2 ≤ C2 * η * c^2` (`recRHS_Rem2_le`).
- Strictly positive two-reflection lower bound `LHS_1 ≥ L₀ * c^2` for `L₀ > 0` independent of
  `η ∈ (0, 1 / 100]` and `c ∈ (0, 1 / (6 * π)]` (`recWeightedTerm1ENN_LHS_ge`).

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 1886–2340):
  `\label{lemma:reciprocity_multi_refl}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology InnerProductSpace

noncomputable section

/-! ### 1. Off-collar remainder upper bounds (`RHS_Rem1`, `RHS_Rem2`) -/

theorem recRHS_Rem1_le :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (c : ℝ) (hc : 0 < c),
      recRHS_Rem1 η hη.le (by linarith) c hc ≤ ENNReal.ofReal (C1 * η * c ^ 2) := by
  obtain ⟨M_rec, hM_rec_nn, hM_rec_le⟩ := recGlobalKernel_le_bound
  let C1 : ℝ := (49 / 4 : ℝ) * recEqWeight 0 * max M_rec 1 * Real.pi
  have hC1_pos : 0 < C1 := by
    dsimp only [C1]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (recEqWeight_pos 0))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) Real.pi_pos
  refine ⟨C1, hC1_pos, fun η hη hη1 c hc ↦ ?_⟩
  let hη_le : η ≤ 1 := by linarith
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη.le hη_le
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hQ_le : visibleFlux p (-recPhiR.2.1) ≤ 7 / 4 := by
    calc visibleFlux p (-recPhiR.2.1) ≤ ‖-recPhiR.2.1‖ := visibleFlux_le_norm _
      _ = 7 / 4 := by
          rw [recPhiR_vel, norm_neg, norm_smul, norm_stdE2, mul_one,
            Real.norm_of_nonneg (by norm_num)]
  have hfφ0_le : fφ0 (timeReverseState recPhiR) ≤ c * recEqWeight 0 := by
    dsimp only [fφ0, S]
    rw [arctanShadowingSystem_hazard_apply, timeReverseState_def]
    simp only [recPhiR_time, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, div_one, recEqWeight_neg]
    exact mul_le_mul_of_nonneg_left (recEqWeight_le_zero _) hc.le
  have hmask_le : S.masking (timeReverseState recPhiR) ≤ 1 := S.masking_le_one _
  have hone_le : S.onePoint (timeReverseState recPhiI) ≤ 1 := S.onePoint_le_one _
  have hM_rec' : ∀ a b, ENNReal.ofReal (K a b) ≤ ENNReal.ofReal (max M_rec 1) := fun a b ↦
    ENNReal.ofReal_le_ofReal ((hM_rec_le η hη.le hη_le a b).trans (le_max_left _ _))
  have hinner_tau : ∀ ψ1 : PhaseState,
      (∫⁻ τ in Set.Ici (0 : ℝ),
        recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
          ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
          ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
            S.hazard (ballisticState ψ1 τ)) *
          ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
          ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) ≤
        recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 * (c * Real.pi)) :=
    fun ψ1 ↦ by
      have hconst_le :
          ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
              ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) ≤
            ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) := by
        have h1 := mul_le_mul (mul_le_mul (mul_le_mul (ENNReal.ofReal_le_ofReal hQ_le)
          (ENNReal.ofReal_le_ofReal hfφ0_le) bot_le bot_le)
          (ENNReal.ofReal_le_one.mpr hmask_le) bot_le bot_le)
          (ENNReal.ofReal_le_one.mpr hone_le) bot_le bot_le
        simpa only [mul_one, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7 / 4)] using h1
      have hm_cw : Measurable (fun τ : ℝ ↦ collisionWeightENN S ψ1 τ) := by
        have heq_cw : (fun τ ↦ collisionWeightENN S ψ1 τ) = fun τ ↦
            ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
              S.hazard (ballisticState ψ1 τ)) :=
          funext (collisionWeightENN_def S ψ1)
        rw [heq_cw]
        have hmeas := arctanShadowingSystem_meas c hc
        have hc_bal : Continuous (fun τ : ℝ ↦ ballisticState ψ1 τ) := by
          have heq : (fun τ ↦ ballisticState ψ1 τ) =
              fun τ ↦ (ψ1.1 + τ • ψ1.2.1, ψ1.2.1, ψ1.2.2 + τ) := by
            ext1 τ; rw [ballisticState_def]
          rw [heq]; fun_prop
        exact ENNReal.measurable_ofReal.comp
          ((hmeas.1.comp (hc_bal.measurable.prodMk measurable_const)).mul
            (hmeas.2.2.comp hc_bal.measurable))
      calc (∫⁻ τ in Set.Ici (0 : ℝ),
              recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                  S.hazard (ballisticState ψ1 τ)) *
                ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
                ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)))
          ≤ ∫⁻ τ in Set.Ici (0 : ℝ),
              (recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                ENNReal.ofReal (max M_rec 1)) * collisionWeightENN S ψ1 τ := by
            refine lintegral_mono fun τ ↦ ?_
            rw [collisionWeightENN_def]
            have hle_pt :
                ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                    ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                    ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
                    ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                    ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) ≤
                  ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                    ENNReal.ofReal (max M_rec 1) := by
              calc _ = (ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                      ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                      ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                      ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) *
                    ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) := by ring
                _ ≤ ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                      ENNReal.ofReal (max M_rec 1) :=
                    mul_le_mul hconst_le (hM_rec' _ _) bot_le bot_le
            calc _ = recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                    (ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                      ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                      ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
                      ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                      ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) *
                    ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                      S.hazard (ballisticState ψ1 τ)) := by ring
              _ ≤ (recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                    (ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                      ENNReal.ofReal (max M_rec 1))) *
                    ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                      S.hazard (ballisticState ψ1 τ)) := by gcongr
              _ = _ := by ring
        _ = (recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
              ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
              ENNReal.ofReal (max M_rec 1)) * recollisionProbENN S ψ1 := by
            rw [lintegral_const_mul _ hm_cw, recollisionProbENN_def]
        _ ≤ recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
              ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 * (c * Real.pi)) := by
            have h_inner : ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                  ENNReal.ofReal (max M_rec 1) * recollisionProbENN S ψ1 ≤
                ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 *
                  (c * Real.pi)) := by
              have hrec := recollisionProbENN_arctan_le hc ψ1
              calc ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                    ENNReal.ofReal (max M_rec 1) * recollisionProbENN S ψ1
                  ≤ ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                      ENNReal.ofReal (max M_rec 1) * ENNReal.ofReal (c * Real.pi) := by gcongr
                _ = ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 *
                      (c * Real.pi)) := by
                    rw [← ENNReal.ofReal_mul (by positivity [recEqWeight_pos 0]),
                      ← ENNReal.ofReal_mul (by positivity [recEqWeight_pos 0])]
            calc (recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                    ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                    ENNReal.ofReal (max M_rec 1)) * recollisionProbENN S ψ1
                = recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                    (ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                      ENNReal.ofReal (max M_rec 1) * recollisionProbENN S ψ1) := by ring
              _ ≤ recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                    ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 *
                      (c * Real.pi)) := by gcongr
  have hQ_ge : (1 / 4 : ℝ) ≤ visibleFlux p (timeReverseState recPhiR).2.1 := by
    rw [timeReverseState_snd, recPhiR_vel, show -((7 / 4 : ℝ) • stdE2) = -(7 / 4 : ℝ) • stdE2 from
      by simp]
    exact visibleFlux_recNormalDensity_neg_seven_fourths_ge hη.le hη1
  have hrem_int :
      ∫⁻ ψ1 : PhaseState, recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 ≤
        ENNReal.ofReal (7 * η) := by
    have hm_prod : Measurable (Function.uncurry fun (ψ1 : PhaseState) (n2 : UnitSphere 3) ↦
        ENNReal.ofReal (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
          (timeReverseState recPhiR) ψ1 n2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_singleReflectionIntegrand_recKernelImp η hη.le
        hη_le).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    simp_rw [recKernelRem_def]
    have : SigmaFinite ((sphereMeasure 3).restrict recWᶜ) := by infer_instance
    rw [MeasureTheory.lintegral_lintegral_swap hm_prod.aemeasurable]
    calc ∫⁻ n2 in recWᶜ, ∫⁻ ψ1 : PhaseState, ENNReal.ofReal
            (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
              (timeReverseState recPhiR) ψ1 n2) ∂volume ∂(sphereMeasure 3)
        ≤ ∫⁻ _ in recWᶜ, ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) ∂(sphereMeasure 3) := by
          refine lintegral_mono_ae
            (ae_restrict_mem isOpen_recW.measurableSet.compl |>.mono fun n2 hn2 ↦ ?_)
          have hp2 : p n2 = η * (sphereArea 3)⁻¹ := recNormalDensity_eq_on_compl hη.le hη_le hn2
          have hvis2 : visibleFluxSmooth (timeReverseState recPhiR).2.1 n2.1 /
              visibleFlux p (timeReverseState recPhiR).2.1 ≤ 7 := by
            have hvis_le : visibleFluxSmooth (timeReverseState recPhiR).2.1 n2.1 ≤ 7 / 4 := by
              rw [visibleFluxSmooth_def]; split_ifs
              · calc |⟪(timeReverseState recPhiR).2.1, n2.1⟫_ℝ|
                    ≤ ‖(timeReverseState recPhiR).2.1‖ * ‖n2.1‖ := abs_real_inner_le_norm _ _
                  _ = 7 / 4 := by
                      rw [mem_sphere_zero_iff_norm.mp n2.2, mul_one, timeReverseState_snd,
                        recPhiR_vel, norm_neg, norm_smul, norm_stdE2, mul_one,
                        Real.norm_of_nonneg (by norm_num)]
              · norm_num
            exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hQ_ge)).mpr (by linarith)
          have hle_pt : ∀ ψ1 : PhaseState,
              ENNReal.ofReal (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
                  (timeReverseState recPhiR) ψ1 n2) ≤
                ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) *
                  ENNReal.ofReal (recKernel
                    (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1)) := fun ψ1 ↦ by
            rw [← ENNReal.ofReal_mul (by positivity [sphereArea_pos (by omega : 1 ≤ 3)])]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [recKernel_integrand_eq_recKernelImp, singleReflectionIntegrand_def, hp2]
            have hfac_le : (visibleFluxSmooth (timeReverseState recPhiR).2.1 n2.1 /
                  visibleFlux p (timeReverseState recPhiR).2.1) * (η * (sphereArea 3)⁻¹) ≤
                7 * η * (sphereArea 3)⁻¹ := by
              have hnn : 0 ≤ η * (sphereArea 3)⁻¹ :=
                mul_nonneg hη.le (inv_nonneg.mpr (sphereArea_pos (by omega)).le)
              calc _ ≤ 7 * (η * (sphereArea 3)⁻¹) := mul_le_mul_of_nonneg_right hvis2 hnn
                _ = 7 * η * (sphereArea 3)⁻¹ := by ring
            calc _ = recKernel (transformPhaseState (localFrameIsoOfNormal n2)
                    (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1) *
                  ((visibleFluxSmooth (timeReverseState recPhiR).2.1 n2.1 /
                    visibleFlux p (timeReverseState recPhiR).2.1) * (η * (sphereArea 3)⁻¹)) := by
                  ring
              _ ≤ recKernel (transformPhaseState (localFrameIsoOfNormal n2)
                    (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1) *
                  (7 * η * (sphereArea 3)⁻¹) :=
                  mul_le_mul_of_nonneg_left hfac_le (recKernel_nonneg.apply _ _)
              _ = (7 * η * (sphereArea 3)⁻¹) * recKernel (transformPhaseState
                    (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1) := mul_comm _ _
          have hint_ker : ∫⁻ ψ1 : PhaseState,
              ENNReal.ofReal (recKernel
                (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                (transformPhaseState (localFrameIsoOfNormal n2) ψ1)) ∂volume = 1 := by
            let e : PhaseState ≃ᵐ PhaseState :=
              (Homeomorph.prodCongr (localFrameIsoOfNormal n2).toHomeomorph
                (Homeomorph.prodCongr (localFrameIsoOfNormal n2).toHomeomorph
                  (Homeomorph.refl ℝ))).toMeasurableEquiv
            have he_coe : (e : PhaseState → PhaseState) =
                transformPhaseState (localFrameIsoOfNormal n2) := by
              ext φ <;> simp [e, transformPhaseState_def]
            have hmp : MeasurePreserving e volume volume := by
              rw [he_coe]; exact measurePreserving_transformPhaseState (localFrameIsoOfNormal n2)
            calc ∫⁻ ψ1 : PhaseState,
                  ENNReal.ofReal (recKernel
                    (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1)) ∂volume
                = ∫⁻ ψ1 : PhaseState,
                    ENNReal.ofReal (recKernel
                      (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                      (e ψ1)) ∂volume := by
                  congr 1 with ψ1; rw [he_coe]
              _ = ∫⁻ ψ : PhaseState,
                    ENNReal.ofReal (recKernel
                      (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                      ψ) ∂volume :=
                  hmp.lintegral_comp_emb e.measurableEmbedding
                    (fun ψ ↦ ENNReal.ofReal (recKernel
                      (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                      ψ))
              _ = 1 := by
                  rw [← ofReal_integral_eq_lintegral_ofReal (recKernel_normalised.integrable _)
                      (ae_of_all _ fun ψ ↦ recKernel_nonneg.apply _ _),
                    recKernel_normalised.integral_eq_one _, ENNReal.ofReal_one]
          calc ∫⁻ ψ1 : PhaseState, ENNReal.ofReal
                  (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
                    (timeReverseState recPhiR) ψ1 n2) ∂volume
              ≤ ∫⁻ ψ1 : PhaseState, ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) *
                  ENNReal.ofReal (recKernel
                    (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1)) ∂volume :=
                lintegral_mono hle_pt
            _ = ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) *
                  ∫⁻ ψ1 : PhaseState, ENNReal.ofReal (recKernel
                    (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
                    (transformPhaseState (localFrameIsoOfNormal n2) ψ1)) ∂volume :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) := by rw [hint_ker, mul_one]
      _ ≤ ∫⁻ _ : UnitSphere 3, ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) ∂(sphereMeasure 3) :=
          setLIntegral_le_lintegral recWᶜ _
      _ = ENNReal.ofReal (7 * η * (sphereArea 3)⁻¹) * sphereMeasure 3 Set.univ :=
          lintegral_const _
      _ = ENNReal.ofReal (7 * η) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure 3) Set.univ),
            ← Measure.real, ← sphereArea_def,
            ← ENNReal.ofReal_mul (by positivity [sphereArea_pos (by omega : 1 ≤ 3)])]
          congr 1
          have hs := (sphereArea_pos (by omega : 1 ≤ 3)).ne'
          field_simp
  rw [recRHS_Rem1_def]
  dsimp only
  refine (lintegral_mono hinner_tau).trans ?_
  calc (∫⁻ ψ1 : PhaseState,
          recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1 *
            ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 * (c * Real.pi)))
      = (∫⁻ ψ1 : PhaseState, recKernelRem η hη.le hη_le (timeReverseState recPhiR) ψ1) *
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 * (c * Real.pi)) :=
        lintegral_mul_const _ ((measurable_recKernelRem η hη.le hη_le).comp
          (measurable_const.prodMk measurable_id))
    _ ≤ ENNReal.ofReal (7 * η) *
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * max M_rec 1 * (c * Real.pi)) := by
        gcongr
    _ = ENNReal.ofReal (C1 * η * c ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C1]; ring

theorem recRHS_Rem2_le :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (c : ℝ) (hc : 0 < c),
      recRHS_Rem2 η hη.le (by linarith) c hc ≤ ENNReal.ofReal (C2 * η * c ^ 2) := by
  obtain ⟨M_imp, hM_imp_nn, hM_imp_le⟩ := recKernelImp_bound
  let C2 : ℝ := 21 * recEqWeight 0 * max M_imp 1 * Real.pi
  have hC2_pos : 0 < C2 := by
    dsimp only [C2]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (recEqWeight_pos 0))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) Real.pi_pos
  refine ⟨C2, hC2_pos, fun η hη hη1 c hc ↦ ?_⟩
  let hη_le : η ≤ 1 := by linarith
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hQ_le : visibleFlux p (-recPhiR.2.1) ≤ 7 / 4 := by
    calc visibleFlux p (-recPhiR.2.1) ≤ ‖-recPhiR.2.1‖ := visibleFlux_le_norm _
      _ = 7 / 4 := by
          rw [recPhiR_vel, norm_neg, norm_smul, norm_stdE2, mul_one,
            Real.norm_of_nonneg (by norm_num)]
  have hfφ0_le : fφ0 (timeReverseState recPhiR) ≤ c * recEqWeight 0 := by
    dsimp only [fφ0, S]
    rw [arctanShadowingSystem_hazard_apply, timeReverseState_def]
    simp only [recPhiR_time, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, div_one, recEqWeight_neg]
    exact mul_le_mul_of_nonneg_left (recEqWeight_le_zero _) hc.le
  have hmask_le : S.masking (timeReverseState recPhiR) ≤ 1 := S.masking_le_one _
  have hone_le : S.onePoint (timeReverseState recPhiI) ≤ 1 := S.onePoint_le_one _
  have hinner_psi : ∀ ψ1 : PhaseState,
      (∫⁻ τ in Set.Ici (0 : ℝ),
        recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
          ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
          ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
            S.hazard (ballisticState ψ1 τ)) *
          recKernelRem η hη.le hη_le (ballisticState ψ1 τ) (timeReverseState recPhiI) *
          ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) ≤
        recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
            (c * Real.pi)) := fun ψ1 ↦ by
    by_cases hKW0 : recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 = 0
    · simp [hKW0]
    have hex_n2 : ∃ n2 ∈ recW,
        recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
          (transformPhaseState (localFrameIsoOfNormal n2) ψ1) ≠ 0 := by
      by_contra! hall
      apply hKW0
      rw [recKernelW_def]
      refine lintegral_eq_zero_of_ae_eq_zero
        (ae_restrict_mem isOpen_recW.measurableSet |>.mono fun n2 hn2 ↦ ?_)
      simp only [singleReflectionIntegrand_def, hall n2 hn2, zero_mul, ENNReal.ofReal_zero,
        Pi.zero_apply]
    obtain ⟨n2, hn2, hker_ne⟩ := hex_n2
    have hC2_mem : -(transformPhaseState (localFrameIsoOfNormal n2)
        (timeReverseState recPhiR)).2.1 ∈ boxC2 := by
      have h74 := recW_tf_seven_fourths_mem_boxC2 hn2
      simpa [transformPhaseState_snd, timeReverseState_snd, recPhiR_vel] using h74
    have hU2_mem : localFrameIsoOfNormal n2 ψ1.2.1 ∈ boxU2 := by
      by_contra hnot
      exact hker_ne (recKernelImp_eq_zero_of_neg_fst_mem_boxC2 hC2_mem
        (by simpa [transformPhaseState_snd] using hnot))
    have ⟨hnorm_ψ, hQ_ψ⟩ := visibleFlux_recNormalDensity_boxU2_ge hη.le hη1 hn2 hU2_mem
    have hrem2_bound : ∀ τ : ℝ,
        recKernelRem η hη.le hη_le (ballisticState ψ1 τ) (timeReverseState recPhiI) ≤
          ENNReal.ofReal (12 * max M_imp 1 * η) := fun τ ↦ by
      rw [recKernelRem_def]
      calc ∫⁻ n1 in recWᶜ, ENNReal.ofReal
              (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
                (ballisticState ψ1 τ) (timeReverseState recPhiI) n1) ∂(sphereMeasure 3)
          ≤ ∫⁻ _ in recWᶜ, ENNReal.ofReal (12 * max M_imp 1 * η * (sphereArea 3)⁻¹)
              ∂(sphereMeasure 3) := by
            refine lintegral_mono_ae
              (ae_restrict_mem isOpen_recW.measurableSet.compl |>.mono fun n1 hn1 ↦ ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            rw [singleReflectionIntegrand_def, ballisticState_snd,
              recNormalDensity_eq_on_compl hη.le hη_le hn1]
            have hker_le : recKernelImp
                (transformPhaseState (localFrameIsoOfNormal n1) (ballisticState ψ1 τ))
                (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) ≤
                max M_imp 1 := (hM_imp_le _ _).trans (le_max_left _ _)
            have hvis_le : visibleFluxSmooth ψ1.2.1 n1.1 ≤ 6 := by
              rw [visibleFluxSmooth_def]; split_ifs
              · calc |⟪ψ1.2.1, n1.1⟫_ℝ| ≤ ‖ψ1.2.1‖ * ‖n1.1‖ := abs_real_inner_le_norm _ _
                  _ = ‖ψ1.2.1‖ := by rw [mem_sphere_zero_iff_norm.mp n1.2, mul_one]
                  _ ≤ 6 := hnorm_ψ
              · norm_num
            have hdiv_le : visibleFluxSmooth ψ1.2.1 n1.1 / visibleFlux p ψ1.2.1 ≤ 12 :=
              (div_le_iff₀ (by linarith)).mpr (by linarith)
            have hfac_nn : 0 ≤ (visibleFluxSmooth ψ1.2.1 n1.1 / visibleFlux p ψ1.2.1) *
                (η * (sphereArea 3)⁻¹) :=
              mul_nonneg (div_nonneg (visibleFluxSmooth_nonneg _ _) (by linarith))
                (mul_nonneg hη.le (inv_nonneg.mpr (sphereArea_pos (by omega)).le))
            have hfac_le : (visibleFluxSmooth ψ1.2.1 n1.1 / visibleFlux p ψ1.2.1) *
                  (η * (sphereArea 3)⁻¹) ≤
                12 * (η * (sphereArea 3)⁻¹) :=
              mul_le_mul_of_nonneg_right hdiv_le
                (mul_nonneg hη.le (inv_nonneg.mpr (sphereArea_pos (by omega)).le))
            calc _ = recKernelImp (transformPhaseState (localFrameIsoOfNormal n1)
                    (ballisticState ψ1 τ))
                    (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
                  ((visibleFluxSmooth ψ1.2.1 n1.1 / visibleFlux p ψ1.2.1) *
                    (η * (sphereArea 3)⁻¹)) := by ring
              _ ≤ max M_imp 1 * (12 * (η * (sphereArea 3)⁻¹)) :=
                  mul_le_mul hker_le hfac_le hfac_nn (by positivity)
              _ = 12 * max M_imp 1 * η * (sphereArea 3)⁻¹ := by ring
        _ ≤ ∫⁻ _ : UnitSphere 3, ENNReal.ofReal (12 * max M_imp 1 * η * (sphereArea 3)⁻¹)
              ∂(sphereMeasure 3) := setLIntegral_le_lintegral recWᶜ _
        _ = ENNReal.ofReal (12 * max M_imp 1 * η) := by
            rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure 3) _),
              ← Measure.real, ← sphereArea_def,
              ← ENNReal.ofReal_mul (by positivity [sphereArea_pos (by omega : 1 ≤ 3)])]
            congr 1
            have hs := (sphereArea_pos (by omega : 1 ≤ 3)).ne'
            field_simp
    have hconst_le :
        ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
            ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
            ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
            ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) ≤
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) := by
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul (ENNReal.ofReal_le_ofReal hQ_le)
        (ENNReal.ofReal_le_ofReal hfφ0_le) bot_le bot_le)
        (ENNReal.ofReal_le_one.mpr hmask_le) bot_le bot_le)
        (ENNReal.ofReal_le_one.mpr hone_le) bot_le bot_le
      simpa only [mul_one, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7 / 4)] using h1
    have hm_cw : Measurable (fun τ : ℝ ↦ collisionWeightENN S ψ1 τ) := by
      have heq_cw : (fun τ ↦ collisionWeightENN S ψ1 τ) = fun τ ↦
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
            S.hazard (ballisticState ψ1 τ)) :=
        funext (collisionWeightENN_def S ψ1)
      rw [heq_cw]
      have hmeas := arctanShadowingSystem_meas c hc
      have hc_bal : Continuous (fun τ : ℝ ↦ ballisticState ψ1 τ) := by
        have heq : (fun τ ↦ ballisticState ψ1 τ) =
            fun τ ↦ (ψ1.1 + τ • ψ1.2.1, ψ1.2.1, ψ1.2.2 + τ) := by
          ext1 τ; rw [ballisticState_def]
        rw [heq]; fun_prop
      exact ENNReal.measurable_ofReal.comp
        ((hmeas.1.comp (hc_bal.measurable.prodMk measurable_const)).mul
          (hmeas.2.2.comp hc_bal.measurable))
    calc (∫⁻ τ in Set.Ici (0 : ℝ),
            recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
              ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
              ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                S.hazard (ballisticState ψ1 τ)) *
              recKernelRem η hη.le hη_le (ballisticState ψ1 τ) (timeReverseState recPhiI) *
              ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)))
        ≤ ∫⁻ τ in Set.Ici (0 : ℝ),
            (recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
              ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
              ENNReal.ofReal (12 * max M_imp 1 * η)) * collisionWeightENN S ψ1 τ := by
          refine lintegral_mono fun τ ↦ ?_
          rw [collisionWeightENN_def]
          have hle_pt :
              ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                  ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                  recKernelRem η hη.le hη_le (ballisticState ψ1 τ) (timeReverseState recPhiI) *
                  ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                  ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) ≤
                ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                  ENNReal.ofReal (12 * max M_imp 1 * η) := by
            calc _ = (ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                    ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                    ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                    ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) *
                  recKernelRem η hη.le hη_le (ballisticState ψ1 τ) (timeReverseState recPhiI) := by
                  ring
              _ ≤ ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                    ENNReal.ofReal (12 * max M_imp 1 * η) :=
                  mul_le_mul hconst_le (hrem2_bound τ) bot_le bot_le
          calc _ = recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                  (ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
                    ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
                    recKernelRem η hη.le hη_le (ballisticState ψ1 τ) (timeReverseState recPhiI) *
                    ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
                    ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) *
                  ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                    S.hazard (ballisticState ψ1 τ)) := by ring
              _ ≤ (recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                    (ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                      ENNReal.ofReal (12 * max M_imp 1 * η))) *
                    ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                      S.hazard (ballisticState ψ1 τ)) := by gcongr
              _ = _ := by ring
      _ = (recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
            ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
            ENNReal.ofReal (12 * max M_imp 1 * η)) * recollisionProbENN S ψ1 := by
          rw [lintegral_const_mul _ hm_cw, recollisionProbENN_def]
      _ ≤ recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
            ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
              (c * Real.pi)) := by
          have h_inner : ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                ENNReal.ofReal (12 * max M_imp 1 * η) * recollisionProbENN S ψ1 ≤
              ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
                (c * Real.pi)) := by
            have hrec := recollisionProbENN_arctan_le hc ψ1
            calc ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                  ENNReal.ofReal (12 * max M_imp 1 * η) * recollisionProbENN S ψ1
                ≤ ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                    ENNReal.ofReal (12 * max M_imp 1 * η) * ENNReal.ofReal (c * Real.pi) := by
                  gcongr
              _ = ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
                    (c * Real.pi)) := by
                  rw [← ENNReal.ofReal_mul (by positivity [recEqWeight_pos 0]),
                    ← ENNReal.ofReal_mul (by positivity [recEqWeight_pos 0])]
          calc (recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                  ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                  ENNReal.ofReal (12 * max M_imp 1 * η)) * recollisionProbENN S ψ1
              = recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                  (ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0)) *
                    ENNReal.ofReal (12 * max M_imp 1 * η) * recollisionProbENN S ψ1) := by ring
            _ ≤ recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
                  ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
                    (c * Real.pi)) := by gcongr
  have hKW_int :
      ∫⁻ ψ1 : PhaseState, recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 ≤ 1 := by
    calc ∫⁻ ψ1 : PhaseState, recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1
        ≤ ∫⁻ ψ1 : PhaseState, ENNReal.ofReal (recGlobalKernel η hη.le hη_le
            (timeReverseState recPhiR) ψ1) ∂volume :=
          lintegral_mono (fun ψ1 ↦ recKernelW_le_recGlobalKernel η hη.le hη_le _ ψ1)
      _ ≤ 1 := lintegral_recGlobalKernel_le_one hη hη_le (timeReverseState recPhiR)
  rw [recRHS_Rem2_def]
  dsimp only
  refine (lintegral_mono hinner_psi).trans ?_
  calc (∫⁻ ψ1 : PhaseState,
          recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1 *
            ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
              (c * Real.pi)))
      = (∫⁻ ψ1 : PhaseState, recKernelW η hη.le hη_le (timeReverseState recPhiR) ψ1) *
          ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
            (c * Real.pi)) :=
        lintegral_mul_const _ ((measurable_recKernelW η hη.le hη_le).comp
          (measurable_const.prodMk measurable_id))
    _ ≤ 1 * ENNReal.ofReal ((7 / 4 : ℝ) * (c * recEqWeight 0) * (12 * max M_imp 1 * η) *
          (c * Real.pi)) := by
        gcongr
    _ = ENNReal.ofReal (C2 * η * c ^ 2) := by
        rw [one_mul]; congr 1; dsimp only [C2]; ring

/-! ### 2. Two-reflection lower bound (`LHS_1 ≥ L₀ * c^2`) -/

theorem recWeightedTerm1ENN_LHS_ge :
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
      (c : ℝ) (hc : 0 < c) (hc_le : c ≤ 1 / (6 * Real.pi)),
      ENNReal.ofReal (L0 * c ^ 2) ≤
        recWeightedTerm1ENN η hη.le (by linarith) c hc recPhiI recPhiR := by
  obtain ⟨δ₁, hδ₁, hlb1⟩ := recKernelImp_pos_lower_bound_1
  obtain ⟨δ₂, hδ₂, hlb2⟩ := recKernelImp_pos_lower_bound_2
  let B0 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 16 : ℝ)
  let I_t : Set ℝ := Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)
  let I_τ : Set ℝ := Set.Ioo (0 : ℝ) (1 / 32)
  have hB0_pos : 0 < (volume B0).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self
      (by norm_num)⟩).ne' (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall _ _).measure_lt_top).ne
  have hBv_pos : 0 < (volume recBv).toReal := recBv_pos_measure
  have hIt_pos : 0 < (volume I_t).toReal := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hIτ_pos : 0 < (volume I_τ).toReal := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  let L0 : ℝ :=
    ((1 / 2 : ℝ) * (99 / 200) * δ₁ * recEqWeight stdE2) *
      ((1 / 2 : ℝ) * (1 / 2)) *
      ((1 / 50 : ℝ) * (99 / 200) * δ₂) *
      ((1 / 2 : ℝ) * (volume B0).toReal * (volume recBv).toReal * (volume I_t).toReal *
        (volume I_τ).toReal)
  have hL0_pos : 0 < L0 := by
    dsimp only [L0]
    positivity [hδ₁, hδ₂, recEqWeight_pos stdE2, hB0_pos, hBv_pos, hIt_pos, hIτ_pos]
  refine ⟨L0, hL0_pos, fun η hη hη1 c hc hc_le ↦ ?_⟩
  let hη_le : η ≤ 1 := by linarith
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη.le hη_le
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  let P1 : Set PhaseState := B0 ×ˢ (recBv ×ˢ I_t)
  have hm_B0 : MeasurableSet B0 := Metric.isOpen_ball.measurableSet
  have hm_Bv : MeasurableSet recBv := isOpen_recBv.measurableSet
  have hm_It : MeasurableSet I_t := measurableSet_Ioo
  have hm_Iτ : MeasurableSet I_τ := measurableSet_Ioo
  have hm_P1 : MeasurableSet P1 := hm_B0.prod (hm_Bv.prod hm_It)
  have hP1_vol :
      ENNReal.ofReal ((volume B0).toReal * (volume recBv).toReal * (volume I_t).toReal) =
        volume P1 := by
    dsimp only [P1]
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall _ _).measure_lt_top).ne,
      ENNReal.ofReal_toReal (by
        have hsub : recBv ⊆ Metric.closedBall recVAVec 1 := fun v hv ↦ by
          have hd := (recBv_props recNA_mem_recWA recNB_mem_recWB hv).1
          rw [Metric.mem_closedBall, dist_eq_norm]; linarith
        exact (lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top).ne),
      ENNReal.ofReal_toReal (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
    ring
  have hIτ_vol : ENNReal.ofReal (volume I_τ).toReal = volume I_τ :=
    ENNReal.ofReal_toReal (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hQI_pos : 0 < visibleFlux p recPhiI.2.1 :=
    visibleFlux_recNormalDensity_pos hη hη_le recPhiI_vel_ne
  have hfφ0_I : fφ0 recPhiI = c * recEqWeight stdE2 := by
    dsimp only [fφ0, S]
    rw [arctanShadowingSystem_hazard_apply, recPhiI_time, recPhiI_vel]
    simp [recEqWeight_neg]
  have hLHS_sub :
      ∫⁻ φ1 in P1, ∫⁻ τ in I_τ,
          ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) *
            ENNReal.ofReal (fφ0 recPhiI) *
            ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
              S.hazard (ballisticState φ1 τ)) *
            ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) *
            ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) ≤
        recWeightedTerm1ENN η hη.le hη_le c hc recPhiI recPhiR := by
    rw [recWeightedTerm1ENN_eq_lintegral]
    refine le_trans (setLIntegral_mono_ae' hm_P1 (ae_of_all _ fun φ1 _ ↦
      lintegral_mono_set (fun τ hτ ↦ (hτ.1.le : (0 : ℝ) ≤ τ)))) (setLIntegral_le_lintegral P1 _)
  refine le_trans ?_ hLHS_sub
  let c_lb : ℝ := ((1 / 2 : ℝ) * (99 / 200) * δ₁ * recEqWeight stdE2) *
    ((1 / 2 : ℝ) * (1 / 2)) * ((1 / 50 : ℝ) * (99 / 200) * δ₂) * (1 / 2 : ℝ) * c ^ 2
  have hc_lb_nn : 0 ≤ c_lb := by
    dsimp only [c_lb]
    positivity [hδ₁, hδ₂, recEqWeight_pos stdE2]
  have hpt : ∀ φ1 ∈ P1, ∀ τ ∈ I_τ,
      ENNReal.ofReal c_lb ≤
        ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) *
          ENNReal.ofReal (fφ0 recPhiI) *
          ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
            S.hazard (ballisticState φ1 τ)) *
          ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) *
          ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) :=
    fun φ1 hφ1 τ hτ ↦ by
      rcases hφ1 with ⟨hr1, hv1, ht1⟩
      have hK1 : ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁) *
            (ENNReal.ofReal (visibleFlux p recPhiI.2.1))⁻¹ ≤
          ENNReal.ofReal (K recPhiI φ1) := by
        have hsub_lb :
            ∫⁻ n1 in recWA, ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁ *
                (visibleFlux p recPhiI.2.1)⁻¹ * recMuA⁻¹) ∂(sphereMeasure 3) ≤
              ENNReal.ofReal (K recPhiI φ1) := by
          calc ∫⁻ n1 in recWA, ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁ *
                  (visibleFlux p recPhiI.2.1)⁻¹ * recMuA⁻¹) ∂(sphereMeasure 3)
              ≤ ∫⁻ n1 in recWA, ENNReal.ofReal
                  (singleReflectionIntegrand recKernelImp (fun _ ↦ p) recPhiI φ1 n1)
                  ∂(sphereMeasure 3) := by
                refine lintegral_mono_ae
                  (ae_restrict_mem isOpen_recWA.measurableSet |>.mono fun n1 hn1 ↦ ?_)
                refine ENNReal.ofReal_le_ofReal ?_
                rw [singleReflectionIntegrand_def]
                have hker_n1 : δ₁ ≤ recKernelImp
                    (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
                    (transformPhaseState (localFrameIsoOfNormal n1) φ1) := by
                  refine hlb1 _ _ ?_ ?_ ?_ ?_
                  · rw [transformPhaseState_fst, transformPhaseState_fst, recPhiI_fst,
                      map_zero, sub_zero]
                    refine mem_unitCube3_of_norm_lt ?_
                    rw [(localFrameIsoOfNormal n1).norm_map]
                    have := Metric.mem_ball.mp hr1
                    rw [dist_zero_right] at this; linarith
                  · have hmem := recW_neg_tf_neg_stdE2_mem_boxU1 (recWA_subset_recW hn1)
                    simpa [transformPhaseState_snd, recPhiI_vel] using hmem
                  · rw [transformPhaseState_snd]
                    exact (recBv_props hn1 recNB_mem_recWB hv1).2.1
                  · rw [transformPhaseState_snd]
                    have htb := abs_lt.mpr ht1
                    linarith
                have hvis_n1 : (1 / 2 : ℝ) ≤ visibleFluxSmooth recPhiI.2.1 n1.1 := by
                  have hz := recW_coord2_gt_half (recWA_subset_recW hn1)
                  have hlt : ⟪recPhiI.2.1, n1.1⟫_ℝ < -(1 / 2 : ℝ) := by
                    rw [recPhiI_vel, inner_neg_left, stdE2_def, EuclideanSpace.inner_single_left]
                    simp only [conj_trivial, one_mul]; linarith
                  rw [visibleFluxSmooth_eq_neg_of_neg (by linarith)]; linarith
                have hp_n1 : ((99 / 200 : ℝ) * recMuA⁻¹) ≤ p n1 := by
                  have h1 := recNormalDensity_ge_on_recWA hη.le hη_le hn1
                  have h2 : (99 / 200 : ℝ) ≤ (1 - η) / 2 := by linarith
                  have h3 : 0 ≤ recMuA⁻¹ := inv_nonneg.mpr recMuA_pos.le
                  linarith [mul_le_mul_of_nonneg_right h2 h3]
                have hfac_n1 : (1 / 2 : ℝ) * (visibleFlux p recPhiI.2.1)⁻¹ ≤
                    visibleFluxSmooth recPhiI.2.1 n1.1 / visibleFlux p recPhiI.2.1 := by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul_of_nonneg_right hvis_n1 (inv_nonneg.mpr hQI_pos.le)
                calc (1 / 2 : ℝ) * (99 / 200) * δ₁ * (visibleFlux p recPhiI.2.1)⁻¹ * recMuA⁻¹
                    = δ₁ * ((1 / 2 : ℝ) * (visibleFlux p recPhiI.2.1)⁻¹) *
                        ((99 / 200 : ℝ) * recMuA⁻¹) := by ring
                  _ ≤ recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
                          (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
                        (visibleFluxSmooth recPhiI.2.1 n1.1 / visibleFlux p recPhiI.2.1) *
                        p n1 :=
                      mul_le_mul (mul_le_mul hker_n1 hfac_n1
                          (mul_nonneg (by norm_num) (inv_nonneg.mpr hQI_pos.le))
                          (recKernelImp_nonneg.apply _ _))
                        hp_n1 (by positivity [recMuA_pos])
                        (mul_nonneg (recKernelImp_nonneg.apply _ _)
                          (div_nonneg (visibleFluxSmooth_nonneg _ _) hQI_pos.le))
            _ ≤ ∫⁻ n1 in recW, ENNReal.ofReal
                  (singleReflectionIntegrand recKernelImp (fun _ ↦ p) recPhiI φ1 n1)
                  ∂(sphereMeasure 3) := lintegral_mono_set recWA_subset_recW
            _ ≤ ENNReal.ofReal (K recPhiI φ1) := by
                rw [← recKernelW_def]
                exact recKernelW_le_recGlobalKernel η hη.le hη_le recPhiI φ1
        rw [setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure 3) recWA),
          ← ENNReal.ofReal_mul (by positivity [hQI_pos, recMuA_pos])] at hsub_lb
        have hcalc : ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁ * (visibleFlux p recPhiI.2.1)⁻¹ *
              recMuA⁻¹ * (sphereMeasure 3 recWA).toReal) =
            ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁) *
              (ENNReal.ofReal (visibleFlux p recPhiI.2.1))⁻¹ := by
          rw [← recMuA_def,
            ← ENNReal.ofReal_inv_of_pos hQI_pos, ← ENNReal.ofReal_mul (by positivity [hδ₁])]
          congr 1
          field_simp [recMuA_pos.ne']
        rwa [hcalc] at hsub_lb
      have hK1_q : ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁) ≤
          ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) := by
        have hm : ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁) *
              (ENNReal.ofReal (visibleFlux p recPhiI.2.1))⁻¹ *
              ENNReal.ofReal (visibleFlux p recPhiI.2.1) ≤
            ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) := by
          gcongr
        rwa [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hQI_pos).ne'
          ENNReal.ofReal_ne_top, mul_one] at hm
      have hK2 : ENNReal.ofReal ((1 / 50 : ℝ) * (99 / 200) * δ₂) ≤
          ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) := by
        have hsub_lb :
            ∫⁻ n2 in recWB, ENNReal.ofReal ((1 / 50 : ℝ) * (99 / 200) * δ₂ * recMuB⁻¹)
                ∂(sphereMeasure 3) ≤
              ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) := by
          calc ∫⁻ n2 in recWB, ENNReal.ofReal ((1 / 50 : ℝ) * (99 / 200) * δ₂ * recMuB⁻¹)
                  ∂(sphereMeasure 3)
              ≤ ∫⁻ n2 in recWB, ENNReal.ofReal
                  (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
                    (ballisticState φ1 τ) recPhiR n2) ∂(sphereMeasure 3) := by
                refine lintegral_mono_ae
                  (ae_restrict_mem isOpen_recWB.measurableSet |>.mono fun n2 hn2 ↦ ?_)
                refine ENNReal.ofReal_le_ofReal ?_
                rw [singleReflectionIntegrand_def, ballisticState_snd]
                have hv1_props := recBv_props recNA_mem_recWA hn2 hv1
                have hnorm_v1 : ‖φ1.2.1‖ < 5 := by
                  have hrec : ‖recVAVec‖ = 9 / 2 := norm_recVAVec
                  calc ‖φ1.2.1‖ = ‖(φ1.2.1 - recVAVec) + recVAVec‖ := by congr 1; abel
                    _ ≤ ‖φ1.2.1 - recVAVec‖ + ‖recVAVec‖ := norm_add_le _ _
                    _ < 1 / 4 + 9 / 2 := by linarith [hv1_props.1]
                    _ < 5 := by norm_num
                have hker_n2 : δ₂ ≤ recKernelImp
                    (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
                    (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) := by
                  refine hlb2 _ _ ?_ ?_ ?_ (by rw [transformPhaseState_snd, recPhiR_time])
                  · rw [transformPhaseState_fst, transformPhaseState_fst, recPhiR_fst,
                      ballisticState_fst, ← map_sub]
                    refine mem_unitCube3_of_norm_lt ?_
                    rw [(localFrameIsoOfNormal n2).norm_map, zero_sub, norm_neg]
                    have hr_lt : ‖φ1.1‖ < 1 / 16 := by
                      simpa [dist_zero_right] using Metric.mem_ball.mp hr1
                    have hτ_pos : 0 < τ := hτ.1
                    have hτ_lt : τ < 1 / 32 := hτ.2
                    calc ‖φ1.1 + τ • φ1.2.1‖ ≤ ‖φ1.1‖ + ‖τ • φ1.2.1‖ := norm_add_le _ _
                      _ = ‖φ1.1‖ + τ * ‖φ1.2.1‖ := by
                          rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
                      _ < 1 / 16 + (1 / 32 : ℝ) * 5 := by nlinarith
                      _ < 1 / 2 := by norm_num
                  · rw [transformPhaseState_snd, ballisticState_snd]
                    exact hv1_props.2.2.1
                  · rw [transformPhaseState_snd, recPhiR_vel]
                    exact recW_tf_seven_fourths_mem_boxC2 (recWB_subset_recW hn2)
                have hvis_n2 : (1 / 10 : ℝ) ≤ visibleFluxSmooth φ1.2.1 n2.1 := by
                  have hlt := hv1_props.2.2.2
                  rw [visibleFluxSmooth_eq_neg_of_neg (by linarith)]; linarith
                have hQ_ub : visibleFlux p φ1.2.1 ≤ 5 :=
                  (visibleFlux_le_norm φ1.2.1).trans hnorm_v1.le
                have hQ_v1_pos : 0 < visibleFlux p φ1.2.1 := by
                  apply visibleFlux_recNormalDensity_pos hη hη_le
                  intro h0; rw [h0, inner_zero_left] at hv1_props; linarith [hv1_props.2.2.2]
                have hdiv_n2 : (1 / 50 : ℝ) ≤
                    visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p φ1.2.1 :=
                  (le_div_iff₀ hQ_v1_pos).mpr (by linarith)
                have hp_n2 : ((99 / 200 : ℝ) * recMuB⁻¹) ≤ p n2 := by
                  have h1 := recNormalDensity_ge_on_recWB hη.le hη_le hn2
                  have h2 : (99 / 200 : ℝ) ≤ (1 - η) / 2 := by linarith
                  have h3 : 0 ≤ recMuB⁻¹ := inv_nonneg.mpr recMuB_pos.le
                  linarith [mul_le_mul_of_nonneg_right h2 h3]
                calc (1 / 50 : ℝ) * (99 / 200) * δ₂ * recMuB⁻¹
                    = δ₂ * (1 / 50 : ℝ) * ((99 / 200 : ℝ) * recMuB⁻¹) := by ring
                  _ ≤ recKernelImp
                          (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
                          (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
                        (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p φ1.2.1) * p n2 :=
                      mul_le_mul (mul_le_mul hker_n2 hdiv_n2 (by norm_num)
                          (recKernelImp_nonneg.apply _ _)) hp_n2 (by positivity [recMuB_pos])
                        (mul_nonneg (recKernelImp_nonneg.apply _ _)
                          (div_nonneg (visibleFluxSmooth_nonneg _ _) hQ_v1_pos.le))
            _ ≤ ∫⁻ n2 in recW, ENNReal.ofReal
                  (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
                    (ballisticState φ1 τ) recPhiR n2) ∂(sphereMeasure 3) :=
                lintegral_mono_set recWB_subset_recW
            _ ≤ ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) := by
                rw [← recKernelW_def]
                exact recKernelW_le_recGlobalKernel η hη.le hη_le (ballisticState φ1 τ) recPhiR
        rw [setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure 3) recWB),
          ← ENNReal.ofReal_mul (by positivity [hδ₂, recMuB_pos])] at hsub_lb
        have hcalc : (1 / 50 : ℝ) * (99 / 200) * δ₂ * recMuB⁻¹ * (sphereMeasure 3 recWB).toReal =
            (1 / 50 : ℝ) * (99 / 200) * δ₂ := by
          rw [← recMuB_def]
          field_simp [recMuB_pos.ne']
        rwa [hcalc] at hsub_lb
      have hcw_lb : ENNReal.ofReal ((1 / 2 : ℝ) * (c / 2)) ≤
          ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
            S.hazard (ballisticState φ1 τ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2p := arctanShadowingSystem_twoPoint_ge_half hc hc_le (ballisticState φ1 τ) φ1
        have hhaz : c / 2 ≤ S.hazard (ballisticState φ1 τ) := by
          rw [arctanShadowingSystem_hazard_apply, ballisticState_snd]
          have hsq : (φ1.2.2 + τ) ^ 2 ≤ 1 := by
            have h1 := ht1.1; have h2 := ht1.2; have h3 := hτ.1; have h4 := hτ.2
            nlinarith
          exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
        exact mul_le_mul h2p hhaz (by positivity) (S.twoPoint_nonneg _ _)
      have hf_lb : ENNReal.ofReal (c * recEqWeight stdE2) ≤ ENNReal.ofReal (fφ0 recPhiI) := by
        rw [hfφ0_I]
      have hms_lb : ENNReal.ofReal (1 / 2 : ℝ) ≤
          ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) := by
        rw [← ENNReal.ofReal_mul (S.masking_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm_val : S.masking recPhiI = Real.exp (-c * (Real.pi / 2)) := by
          simp [S, arctanShadowingSystem_masking_apply, recPhiI_time]
        have ho_val : S.onePoint recPhiR = Real.exp (-c * (Real.pi / 2)) := by
          simp [S, arctanShadowingSystem_onePoint_apply, recPhiR_time]
        have hpi : c * Real.pi ≤ 1 / 6 := by
          calc c * Real.pi ≤ (1 / (6 * Real.pi)) * Real.pi :=
                mul_le_mul_of_nonneg_right hc_le Real.pi_pos.le
            _ = 1 / 6 := by field_simp [Real.pi_pos.ne']
        have hexp := Real.add_one_le_exp (-c * Real.pi)
        rw [hm_val, ho_val, ← Real.exp_add,
          show -c * (Real.pi / 2) + -c * (Real.pi / 2) = -c * Real.pi by ring]
        linarith
      calc ENNReal.ofReal c_lb
          = ENNReal.ofReal ((1 / 2 : ℝ) * (99 / 200) * δ₁) *
              ENNReal.ofReal (c * recEqWeight stdE2) *
              ENNReal.ofReal ((1 / 2 : ℝ) * (c / 2)) *
              ENNReal.ofReal ((1 / 50 : ℝ) * (99 / 200) * δ₂) *
              ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [← ENNReal.ofReal_mul (by positivity [hδ₁]),
              ← ENNReal.ofReal_mul (by positivity [hδ₁, recEqWeight_pos stdE2]),
              ← ENNReal.ofReal_mul (by positivity [hδ₁, recEqWeight_pos stdE2]),
              ← ENNReal.ofReal_mul (by positivity [hδ₁, recEqWeight_pos stdE2, hδ₂])]
            congr 1; dsimp only [c_lb]; ring
        _ ≤ (ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1)) *
              ENNReal.ofReal (fφ0 recPhiI) *
              ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
                S.hazard (ballisticState φ1 τ)) *
              ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) *
              (ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR)) := by
            gcongr
        _ = ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) *
              ENNReal.ofReal (fφ0 recPhiI) *
              ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
                S.hazard (ballisticState φ1 τ)) *
              ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) *
              ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) := by
            ring
  have htau : ∀ φ1 ∈ P1,
      ENNReal.ofReal c_lb * volume I_τ ≤
        ∫⁻ τ in I_τ,
          ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) *
            ENNReal.ofReal (fφ0 recPhiI) *
            ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
              S.hazard (ballisticState φ1 τ)) *
            ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) *
            ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) := by
    intro φ1 hφ1
    rw [← setLIntegral_const I_τ (ENNReal.ofReal c_lb)]
    exact lintegral_mono_ae (ae_restrict_mem hm_Iτ |>.mono fun τ hτ ↦ hpt φ1 hφ1 τ hτ)
  have hphi :
      ENNReal.ofReal c_lb * volume I_τ * volume P1 ≤
        ∫⁻ φ1 in P1, ∫⁻ τ in I_τ,
          ENNReal.ofReal (K recPhiI φ1) * ENNReal.ofReal (visibleFlux p recPhiI.2.1) *
            ENNReal.ofReal (fφ0 recPhiI) *
            ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
              S.hazard (ballisticState φ1 τ)) *
            ENNReal.ofReal (K (ballisticState φ1 τ) recPhiR) *
            ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) := by
    rw [← setLIntegral_const P1 (ENNReal.ofReal c_lb * volume I_τ)]
    exact lintegral_mono_ae (ae_restrict_mem hm_P1 |>.mono fun φ1 hφ1 ↦ htau φ1 hφ1)
  have hvol_eq : ENNReal.ofReal (L0 * c ^ 2) = ENNReal.ofReal c_lb * volume I_τ * volume P1 := by
    rw [← hIτ_vol, ← hP1_vol,
      ← ENNReal.ofReal_mul hc_lb_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hc_lb_nn ENNReal.toReal_nonneg)]
    congr 1; dsimp only [L0, c_lb]; ring
  rw [hvol_eq]
  exact hphi

end

end Papers.arxiv_2605_31109

end
