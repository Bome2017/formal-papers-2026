/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Ou, Xiao Wang, "Revisiting AdaGrad
   in Stochastic Convex Optimization: Last Iterates, High Probability, and Lower Bounds",
   arXiv:2609.32729, https://arxiv.org/abs/2609.32729. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2609_32729.LogLowerBoundSetup

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Probability.ConditionalExpectation

/-!
# Logarithmic Average-Error Lower Bounds and SGD Stepsize Comparisons

Formalization of Section 2.4 (`thm:log-lb`, `rem:sgd-consequence`, `rem:sgd-schedule`) and
Appendix `app:log-lb` of arXiv:2609.32729 under standard Lean axioms:

* **Logarithmic lower bound**:
  `logLowerBinaryIter`, `logLowerBinaryOracle`, `logLowerBinaryOracleFinOne`, `thm_log_lb`,
  `thm_log_lb_finOne` — for fixed `L, σ, b₀, η > 0` and sufficiently large `T`, both AdaGrad-Norm
  and coordinate-wise AdaGrad initialized at `0` satisfy
  `𝔼[f_T(\bar x_T) - f_T(0)] ≥ (k² / 32) η σ (log T / √T)` with `k = √3 / 192`.
* **Inverse-square-root SGD lower bound**: `invSqrtSgdIter`, `invSqrtSgdIter_eq_adaGradNormIter`,
  `rademacherNoise`, `invSqrtSgdRademacherIter`, `invSqrtSgdRademacherOracle`,
  `invSqrtSgdRademacherOracleFinOne`, `rem_sgd_consequence`, `rem_sgd_consequence_finOne`.
* **Constant-stepsize SGD comparison**:
  `constStepSgdIter`, `constStepSgd_fixedHorizon_bound`, `constStepSgd_sqrtHorizon_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Shared martingale-to-objective lower bound and 1D lifting helpers -/

section SharedHelpers

private lemma condExp_smul_eq_zero_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) {Y : Ω → ℝ} (c : ℝ)
    (hY : P[Y | m₂] =ᵐ[P] 0) : P[fun ω ↦ c * Y ω | m₁] =ᵐ[P] 0 := by
  have hY₁ : P[Y | m₁] =ᵐ[P] 0 := by
    filter_upwards [condExp_condExp_of_le hm₁₂ hm₂ (f := Y) (μ := P),
      condExp_congr_ae (m := m₁) hY] with ω ht hc
    rw [← ht, hc, condExp_zero]
  filter_upwards [condExp_smul (μ := P) c Y m₁, hY₁] with ω hs hz
  change P[c • Y | m₁] ω = 0
  rw [hs, Pi.smul_apply, hz, Pi.zero_apply, smul_zero]

private lemma logLower_drift_and_alg_aux {L γ η : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    {T : ℕ} (hT4 : 4 ≤ T)
    (hN₂ : dist (((logLowerConst / 8) * γ / L) *
      Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) / Real.sqrt (Real.log (T : ℝ))) 0 <
      (logLowerConst / 4) * η) :
    let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
    a / L ≤ (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ)) ∧
      2 * η * a * Real.sqrt (T : ℝ) / γ ≤
        (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ)) ∧
      (logLowerConst ^ 2 / 16) * η * γ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) =
        a * ((logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ))) := by
  have hTpos : (0 : ℝ) < T := by positivity
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hc := logLowerConst_pos
  have hd2 := hN₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd2
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))) / L =
      ((logLowerConst / 8) * γ / L) * Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) by ring]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hlog_pos)).mp hd2.le
  · refine le_of_eq ?_
    rw [Real.sqrt_div hlog_pos.le]
    have hne : Real.sqrt (T : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hTpos
    field_simp [hγ.ne', hne]; ring
  · have hsq := Real.mul_self_sqrt hlog_pos.le
    rw [Real.sqrt_div hlog_pos.le]
    calc (logLowerConst ^ 2 / 16) * η * γ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ))
        = (logLowerConst ^ 2 / 16) * η * γ *
            ((Real.sqrt (Real.log (T : ℝ)) * Real.sqrt (Real.log (T : ℝ))) /
              Real.sqrt (T : ℝ)) := by rw [hsq]
      _ = (logLowerConst / 8 * γ * (Real.sqrt (Real.log (T : ℝ)) / Real.sqrt (T : ℝ))) *
            ((logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ))) := by ring

private lemma lowerBound_of_martingale_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L a γ η b₀ : ℝ} (hL : 0 < L) (ha : 0 < a) (hγ : 0 < γ) (hη : 0 < η)
    {T : ℕ} (hT4 : 4 ≤ T)
    (haL_le : a / L ≤ (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ)))
    (hharm : (η ^ 2 / 16) * Real.log (T : ℝ) ≤ logLowerWeightSqSum η b₀ γ T)
    {x : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ}
    (hx_sm : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hdecomp : ∀ ω, avgIter x T ω = martingaleSum X (T - 1) ω -
      ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s * logLowerObjDeriv L a (x s ω))
    (hmd : IsMartingaleDifference X ℱ P)
    (hbdd : ∀ s ω, |X s ω| ≤ (3 / 2 : ℝ) * γ * logLowerWeight η b₀ γ T s)
    (hvar : (3 / 4 : ℝ) * logLowerWeightSqSum η b₀ γ T ≤
      ∫ ω, martingaleSum X (T - 1) ω ^ 2 ∂P)
    (hdrift_max : 2 * η * a * Real.sqrt (T : ℝ) / γ ≤
      (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ))) :
    a * ((logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ))) ≤
      ∫ ω, logLowerObj L a (avgIter x T ω) - logLowerObj L a 0 ∂P := by
  have hpos_fluct := integral_martingaleSum_max_zero_ge hmd
    (fun s ↦ logLowerWeight_nonneg hη.le b₀ γ T s) hγ.le hη.le (T - 1) T (by omega) hbdd hvar hharm
  let drift : Ω → ℝ := fun ω ↦
    ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s * logLowerObjDeriv L a (x s ω)
  have hdrift_nn : ∀ ω, 0 ≤ drift ω := fun ω ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (logLowerWeight_nonneg hη.le b₀ γ T s) (logLowerObjDeriv_mem_Icc hL ha.le (x s ω)).1
  have hdrift_le : ∀ ω, drift ω ≤ (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ)) := fun ω ↦
    (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (logLowerObjDeriv_mem_Icc hL ha.le (x s ω)).2 (logLowerWeight_nonneg hη.le b₀ γ T s)).trans
      ((logLowerWeight_drift_sum_le hη.le hγ ha.le T).trans hdrift_max)
  have hpt_hinge : ∀ ω,
      max (martingaleSum X (T - 1) ω) 0 -
          (logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ)) ≤
        max (avgIter x T ω - a / L) 0 := fun ω ↦
    sub_le_iff_le_add.mpr (max_le
      (by linarith [hdrift_le ω, hdecomp ω, le_max_left (avgIter x T ω - a / L) 0])
      (by
        have hnn : 0 ≤ (logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ)) :=
          mul_nonneg (mul_nonneg (by linarith [logLowerConst_pos]) hη.le) (Real.sqrt_nonneg _)
        linarith [le_max_right (avgIter x T ω - a / L) 0]))
  have hS_sm : StronglyMeasurable (martingaleSum X (T - 1)) := by
    rw [show martingaleSum X (T - 1) = fun ω ↦ ∑ s ∈ Finset.range (T - 1), X s ω from
      funext (martingaleSum_def X (T - 1))]
    exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
      (hmd.stronglyMeasurable_succ s).mono (ℱ.le (s + 1))
  let B_S : ℝ := ∑ s ∈ Finset.range (T - 1), (3 / 2 : ℝ) * γ * logLowerWeight η b₀ γ T s
  have hB_nn : 0 ≤ B_S := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (by norm_num) hγ.le) (logLowerWeight_nonneg hη.le b₀ γ T s)
  have hS_bdd : ∀ ω, |martingaleSum X (T - 1) ω| ≤ B_S := fun ω ↦ by
    rw [martingaleSum_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ hbdd s ω)
  have hmax_S_int : Integrable (fun ω ↦ max (martingaleSum X (T - 1) ω) 0) P :=
    Integrable.of_bound (hS_sm.sup stronglyMeasurable_const).aestronglyMeasurable B_S
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hS_bdd ω)) hB_nn)
  have havg_sm : StronglyMeasurable (avgIter x T) :=
    (stronglyMeasurable_avgIter hx_sm T).mono (ℱ.le T)
  have haL_nn : 0 ≤ a / L := div_nonneg ha.le hL.le
  have hmax_avg_int : Integrable (fun ω ↦ max (avgIter x T ω - a / L) 0) P :=
    Integrable.of_bound
      ((havg_sm.sub stronglyMeasurable_const).sup stronglyMeasurable_const).aestronglyMeasurable
      (B_S + a / L) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [hdecomp ω, (le_abs_self _).trans (hS_bdd ω), hdrift_nn ω])
          (add_nonneg hB_nn haL_nn))
  have hobj_int : Integrable (fun ω ↦ logLowerObj L a (avgIter x T ω) - logLowerObj L a 0) P :=
    Integrable.of_bound
      (((continuous_logLowerObj hL ha.le).comp_stronglyMeasurable havg_sm).sub
        stronglyMeasurable_const).aestronglyMeasurable
      (a * (B_S + (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ))) + a ^ 2 / (2 * L))
      (Eventually.of_forall fun ω ↦ by
        rw [logLowerObj_zero, sub_zero, Real.norm_eq_abs,
          abs_of_nonneg (logLowerObj_nonneg hL ha.le _)]
        have havg_abs : |avgIter x T ω| ≤
            B_S + (logLowerConst / 4) * η * Real.sqrt (Real.log (T : ℝ)) := by
          rw [hdecomp ω]
          exact (abs_sub _ _).trans (add_le_add (hS_bdd ω)
            (by rw [abs_of_nonneg (hdrift_nn ω)]; exact hdrift_le ω))
        exact (logLowerObj_le hL ha.le (avgIter x T ω)).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left havg_abs ha.le) _))
  have hint_hinge :
      (logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ)) ≤
        ∫ ω, max (avgIter x T ω - a / L) 0 ∂P := by
    have hmono := integral_mono (hmax_S_int.sub (integrable_const _)) hmax_avg_int hpt_hinge
    have hsub := integral_sub hmax_S_int
      (integrable_const ((logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ))))
    rw [integral_const] at hsub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hsub
    change ∫ ω, max (martingaleSum X (T - 1) ω) 0 -
        (logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ)) ∂P ≤ _ at hmono
    linarith
  calc a * ((logLowerConst / 2) * η * Real.sqrt (Real.log (T : ℝ)))
      ≤ a * ∫ ω, max (avgIter x T ω - a / L) 0 ∂P := mul_le_mul_of_nonneg_left hint_hinge ha.le
    _ = ∫ ω, a * max (avgIter x T ω - a / L) 0 ∂P := (integral_const_mul a _).symm
    _ ≤ ∫ ω, logLowerObj L a (avgIter x T ω) - logLowerObj L a 0 ∂P :=
        integral_mono (hmax_avg_int.const_mul a) hobj_int fun ω ↦ by
          rw [logLowerObj_zero, sub_zero]; exact logLowerObj_ge_mul_max_sub hL ha.le _

private lemma lift_finOne_oracle_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {L a σ : ℝ} (_hL : 0 < L) (_ha : 0 ≤ a)
    {g₀ : ℕ → Ω → ℝ} (hg₀ : ∀ t, Measurable (g₀ t))
    {x₀ : ℕ → Ω → ℝ} {x₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hx_coord : ∀ t ω, x₁ t ω 0 = x₀ t ω)
    (hunb₀ : IsUnbiasedOracle P (oracleFiltration g₀ hg₀) (logLowerObjDeriv L a) x₀ g₀)
    (hsg₀ : IsSubGaussianNoise P (oracleFiltration g₀ hg₀) σ (logLowerObjDeriv L a) x₀ g₀) :
    let g₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ g₀ t ω
    have hg₁ : ∀ t, Measurable (g₁ t) := fun t ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun _ ↦ hg₀ t)
    IsUnbiasedOracle P (oracleFiltration g₁ hg₁) (logLowerObjGradFinOne L a) x₁ g₁ ∧
      IsSubGaussianNoise P (oracleFiltration g₁ hg₁) σ (logLowerObjGradFinOne L a) x₁ g₁ ∧
      ∀ T : ℕ,
        ∫ ω, logLowerObjFinOne L a (avgIter x₁ T ω) - logLowerObjFinOne L a 0 ∂P =
          ∫ ω, logLowerObj L a (avgIter x₀ T ω) - logLowerObj L a 0 ∂P := by
  intro g₁ hg₁
  let Lmap : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r
      map_add' := fun _ _ ↦ by ext i; fin_cases i; rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; rfl
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id) }
  have hfilt : oracleFiltration g₁ hg₁ = oracleFiltration g₀ hg₀ := by
    have hcomap : ∀ k, MeasurableSpace.comap (g₁ k) inferInstance =
        MeasurableSpace.comap (g₀ k) inferInstance := fun k ↦ le_antisymm
      (by
        rw [show g₁ k = Lmap ∘ g₀ k from funext fun _ ↦ by ext i; fin_cases i; rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono Lmap.continuous.measurable.comap_le)
      (by
        rw [show g₀ k = (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘ g₁ k from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comap_le))
    refine Filtration.ext (funext fun t ↦ ?_)
    cases t with
    | zero => rfl
    | succ k =>
      rw [oracleFiltration_succ, oracleFiltration_succ]
      exact iSup_congr fun k' ↦ iSup_congr fun _ ↦ hcomap k'
  have hgrad_eq : ∀ t ω,
      logLowerObjGradFinOne L a (x₁ t ω) = Lmap (logLowerObjDeriv L a (x₀ t ω)) := fun t ω ↦ by
    ext i; fin_cases i
    rw [logLowerObjGradFinOne_def]; simp [Lmap, hx_coord t ω]
  rcases hunb₀ with ⟨hg₀_int, hgrad₀_int, hunb₀_ce⟩
  rcases hsg₀ with ⟨hσ, hexp₀_int, hsg₀_ce⟩
  have hg₁_int : ∀ t, Integrable (g₁ t) P := fun t ↦ Lmap.integrable_comp (hg₀_int t)
  have hgrad₁_int : ∀ t, Integrable (fun ω ↦ logLowerObjGradFinOne L a (x₁ t ω)) P := fun t ↦ by
    rw [show (fun ω ↦ logLowerObjGradFinOne L a (x₁ t ω)) =
      Lmap ∘ fun ω ↦ logLowerObjDeriv L a (x₀ t ω) from funext (hgrad_eq t)]
    exact Lmap.integrable_comp (hgrad₀_int t)
  have hunb₁ : IsUnbiasedOracle P (oracleFiltration g₁ hg₁)
      (logLowerObjGradFinOne L a) x₁ g₁ := by
    refine ⟨hg₁_int, hgrad₁_int, fun t ↦ ?_⟩
    rw [hfilt]
    have hm := (oracleFiltration g₀ hg₀).le t
    have hce_comm :
        (fun ω ↦ Lmap (P[g₀ t | (oracleFiltration g₀ hg₀) t] ω)) =ᵐ[P]
          P[g₁ t | (oracleFiltration g₀ hg₀) t] := by
      refine @ae_eq_condExp_of_forall_setIntegral_eq Ω (EuclideanSpace ℝ (Fin 1))
        ((oracleFiltration g₀ hg₀) t) mΩ P _ _ _ hm _
        (g₁ t) (fun ω ↦ Lmap (P[g₀ t | (oracleFiltration g₀ hg₀) t] ω)) (hg₁_int t)
        (fun _ _ _ ↦ (Lmap.integrable_comp integrable_condExp).integrableOn)
        (fun s hs _ ↦ ?_)
        (Lmap.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
      simp_rw [show ∀ x, g₁ t x = Lmap (g₀ t x) from fun _ ↦ by ext i; fin_cases i; rfl]
      rw [Lmap.integral_comp_comm integrable_condExp.integrableOn,
        setIntegral_condExp hm (hg₀_int t) hs,
        ← Lmap.integral_comp_comm (hg₀_int t).integrableOn]
    filter_upwards [hce_comm, hunb₀_ce t] with ω hc hu
    rw [← hc, hu, hgrad_eq t ω]
  have hnorm_diff : ∀ t ω,
      ‖g₁ t ω - logLowerObjGradFinOne L a (x₁ t ω)‖ =
        ‖g₀ t ω - logLowerObjDeriv L a (x₀ t ω)‖ := fun t ω ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [show g₁ t ω 0 = g₀ t ω from rfl,
      show logLowerObjGradFinOne L a (x₁ t ω) 0 = logLowerObjDeriv L a (x₀ t ω) by
        rw [hgrad_eq]; rfl]
    exact Real.sqrt_sq_eq_abs _
  have hsg₁ : IsSubGaussianNoise P (oracleFiltration g₁ hg₁) σ
      (logLowerObjGradFinOne L a) x₁ g₁ := by
    rw [isSubGaussianNoise_iff]; simp_rw [hnorm_diff]; rw [hfilt]; exact ⟨hσ, hexp₀_int, hsg₀_ce⟩
  refine ⟨hunb₁, hsg₁, fun T ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)⟩
  dsimp only
  rw [logLowerObjFinOne_zero, logLowerObjFinOne_def]
  simp only [avgIter_def, PiLp.smul_apply, smul_eq_mul, logLowerObj_zero, sub_zero]
  have hsum0 : (∑ t ∈ Finset.range T, x₁ t ω) 0 = ∑ t ∈ Finset.range T, x₁ t ω 0 := by
    induction T with | zero => simp | succ k ih => simp [Finset.sum_range_succ, ih]
  rw [hsum0]
  exact congrArg (fun z ↦ logLowerObj L a ((T : ℝ)⁻¹ * z))
    (Finset.sum_congr rfl fun t _ ↦ hx_coord t ω)

end SharedHelpers

/-! ### Conditional binary oracle and Theorem 2.4 (`thm:log-lb`) -/

section BinaryOracleLowerBound

/-- Scalar iterate sequence driven by the constant-magnitude conditional binary oracle
`g_t ∈ {-γ, γ}` (`eq:log-oracle`, `eq:log-accumulator`). -/
def logLowerBinaryIter (L a γ η b₀ : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | t + 1, ω =>
    let x_t := logLowerBinaryIter L a γ η b₀ t ω
    let g_t := if ω t ≤ (1 + logLowerObjDeriv L a x_t / γ) / 2 then γ else -γ
    x_t - (η / Real.sqrt (b₀ ^ 2 + ((t + 1 : ℕ) : ℝ) * γ ^ 2)) * g_t

@[simp, grind =]
theorem logLowerBinaryIter_zero (L a γ η b₀ : ℝ) (ω : ℕ → ℝ) :
    logLowerBinaryIter L a γ η b₀ 0 ω = 0 := rfl

@[simp, grind =]
theorem logLowerBinaryIter_succ (L a γ η b₀ : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    logLowerBinaryIter L a γ η b₀ (t + 1) ω =
      logLowerBinaryIter L a γ η b₀ t ω -
        (η / Real.sqrt (b₀ ^ 2 + ((t + 1 : ℕ) : ℝ) * γ ^ 2)) *
          (if ω t ≤ (1 + logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ) / 2 then
            γ else -γ) := rfl

/-- Constant-magnitude conditional binary oracle `g_t ∈ {-γ, γ}` with conditional mean
`logLowerObjDeriv L a x_t` (`eq:log-oracle`). -/
def logLowerBinaryOracle (L a γ η b₀ : ℝ) (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if ω t ≤ (1 + logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ) / 2 then γ else -γ

/-- Lift of `logLowerBinaryOracle` to `EuclideanSpace ℝ (Fin 1)`. -/
def logLowerBinaryOracleFinOne (L a γ η b₀ : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ logLowerBinaryOracle L a γ η b₀ t ω

private lemma logLowerBinaryOracle_sq (L a γ η b₀ : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    logLowerBinaryOracle L a γ η b₀ t ω ^ 2 = γ ^ 2 := by
  dsimp only [logLowerBinaryOracle]; split_ifs <;> ring

private lemma logLowerBinaryOracle_abs (L a γ η b₀ : ℝ) {γ_nn : 0 ≤ γ} (t : ℕ) (ω : ℕ → ℝ) :
    |logLowerBinaryOracle L a γ η b₀ t ω| = γ := by
  dsimp only [logLowerBinaryOracle]; split_ifs <;> simp [abs_of_nonneg, γ_nn]

private lemma logLowerBinaryAccum_eq (L a γ η b₀ : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    adaGradNormAccum b₀ (logLowerBinaryOracle L a γ η b₀) t ω =
      Real.sqrt (b₀ ^ 2 + (t : ℝ) * γ ^ 2) := by
  rw [adaGradNormAccum_def, adaGradNormAccumSq_def]
  congr 1
  have hsq : ∀ s ∈ Finset.range t, ‖logLowerBinaryOracle L a γ η b₀ s ω‖ ^ 2 = γ ^ 2 := fun s _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, logLowerBinaryOracle_sq]
  rw [Finset.sum_congr rfl hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma logLowerBinaryIter_eq_adaGradNormIter (L a γ η b₀ : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    adaGradNormIter η b₀ 0 (logLowerBinaryOracle L a γ η b₀) t ω =
      logLowerBinaryIter L a γ η b₀ t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adaGradNormIter_succ, logLowerBinaryIter_succ, ih, logLowerBinaryAccum_eq, smul_eq_mul]
    rfl

private lemma measurable_logLowerBinaryIter_past (L a γ η b₀ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (t : ℕ) : Measurable[coordPastSigma t] (logLowerBinaryIter L a γ η b₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hthresh :
        Measurable[coordPastSigma (k + 1)]
          (fun ω ↦ (1 + logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ k ω) / γ) / 2) :=
      (((measurable_const.add (((continuous_logLowerObjDeriv hL ha).measurable.comp ih).div_const
        γ)).div_const 2).mono (coordPastSigma_mono (Nat.le_succ k)) le_rfl)
    have hcoord : Measurable[coordPastSigma (k + 1)] (fun ω : ℕ → ℝ ↦ ω k) :=
      (Measurable.of_comap_le le_rfl).mono (coordSigma_le_coordPastSigma_succ k) le_rfl
    exact (ih.mono (coordPastSigma_mono (Nat.le_succ k)) le_rfl).sub
      (measurable_const.mul (Measurable.ite (measurableSet_le hcoord hthresh)
        measurable_const measurable_const))

private lemma measurable_logLowerBinaryOracle_past (L a γ η b₀ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (t : ℕ) : Measurable[coordPastSigma (t + 1)] (logLowerBinaryOracle L a γ η b₀ t) := by
  have hthresh :
      Measurable[coordPastSigma (t + 1)]
        (fun ω ↦ (1 + logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ) / 2) :=
    (((measurable_const.add (((continuous_logLowerObjDeriv hL ha).measurable.comp
      (measurable_logLowerBinaryIter_past L a γ η b₀ hL ha t)).div_const γ)).div_const 2).mono
      (coordPastSigma_mono (Nat.le_succ t)) le_rfl)
  have hcoord : Measurable[coordPastSigma (t + 1)] (fun ω : ℕ → ℝ ↦ ω t) :=
    (Measurable.of_comap_le le_rfl).mono (coordSigma_le_coordPastSigma_succ t) le_rfl
  exact Measurable.ite (measurableSet_le hcoord hthresh) measurable_const measurable_const

private lemma measurable_logLowerBinaryOracle (L a γ η b₀ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (t : ℕ) : Measurable (logLowerBinaryOracle L a γ η b₀ t) :=
  (measurable_logLowerBinaryOracle_past L a γ η b₀ hL ha t).mono
    (coordPastSigma_le (t + 1)) le_rfl

private lemma oracleFiltration_logLowerBinary_le (L a γ η b₀ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (t : ℕ) :
    oracleFiltration (logLowerBinaryOracle L a γ η b₀)
      (measurable_logLowerBinaryOracle L a γ η b₀ hL ha) t ≤ coordPastSigma t := by
  cases t with
  | zero => exact bot_le
  | succ k =>
    rw [oracleFiltration_succ]
    refine iSup₂_le fun s hs ↦ ?_
    exact (measurable_iff_comap_le.mp
      (measurable_logLowerBinaryOracle_past L a γ η b₀ hL ha s)).trans
      (coordPastSigma_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))

private lemma logLowerBinaryOracle_unbiased (L a γ η b₀ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (hγ : 0 < γ) (haγ : a ≤ γ / 2) :
    IsUnbiasedOracle logLowerProb
      (oracleFiltration (logLowerBinaryOracle L a γ η b₀)
        (measurable_logLowerBinaryOracle L a γ η b₀ hL ha))
      (logLowerObjDeriv L a)
      (adaGradNormIter η b₀ 0 (logLowerBinaryOracle L a γ η b₀))
      (logLowerBinaryOracle L a γ η b₀) := by
  let g := logLowerBinaryOracle L a γ η b₀
  let hg := measurable_logLowerBinaryOracle L a γ η b₀ hL ha
  let ℱ := oracleFiltration g hg
  let x := adaGradNormIter η b₀ 0 g
  have hg_int : ∀ t, Integrable (g t) logLowerProb := fun t ↦
    Integrable.of_bound (hg t).aestronglyMeasurable γ (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, logLowerBinaryOracle_abs L a γ η b₀ (γ_nn := hγ.le)])
  have hx_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    stronglyMeasurable_adaGradNormIter (stronglyMeasurable_oracleFiltration g hg)
  have hgrad_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ logLowerObjDeriv L a (x t ω)) := fun t ↦
    (continuous_logLowerObjDeriv hL ha).comp_stronglyMeasurable (hx_sm t)
  have hgrad_int : ∀ t, Integrable (fun ω ↦ logLowerObjDeriv L a (x t ω)) logLowerProb := fun t ↦
    Integrable.of_bound ((hgrad_sm t).mono (ℱ.le t)).aestronglyMeasurable a
      (Eventually.of_forall fun ω ↦ by
        obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x t ω)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact ha')
  refine ⟨hg_int, hgrad_int, fun t ↦ ?_⟩
  let p : (ℕ → ℝ) → ℝ := fun ω ↦
    (1 + logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ) / 2
  have hp_meas : Measurable[coordPastSigma t] p :=
    ((measurable_const.add (((continuous_logLowerObjDeriv hL ha).measurable.comp
      (measurable_logLowerBinaryIter_past L a γ η b₀ hL ha t)).div_const γ)).div_const 2)
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω ↦ by
    have h0 := (logLowerObjDeriv_mem_Icc hL ha (logLowerBinaryIter L a γ η b₀ t ω)).1
    have : 0 ≤ logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ := div_nonneg h0 hγ.le
    dsimp only [p]; linarith
  have hp1 : ∀ ω, p ω ≤ 1 := fun ω ↦ by
    have ha' := (logLowerObjDeriv_mem_Icc hL ha (logLowerBinaryIter L a γ η b₀ t ω)).2
    have hdiv : logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hγ (by norm_num)]; linarith
    dsimp only [p]; linarith
  have hpast_ce :
      logLowerProb[g t | coordPastSigma t] =ᵐ[logLowerProb]
        fun ω ↦ logLowerObjDeriv L a (x t ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (coordPastSigma_le t) (hg_int t)
      (fun _ _ _ ↦ (hgrad_int t).integrableOn) (fun s hs _ ↦ ?_)
      ((hgrad_sm t).mono
        (oracleFiltration_logLowerBinary_le L a γ η b₀ hL ha t)).aestronglyMeasurable).symm
    have hgt_eq : ∀ ω, g t ω =
        -γ + (2 * γ) * Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      dsimp only [g, logLowerBinaryOracle, p]
      by_cases hω : ω t ≤
          (1 + logLowerObjDeriv L a (logLowerBinaryIter L a γ η b₀ t ω) / γ) / 2
      · simp [hω]; ring
      · simp [hω]
    have hgrad_eq : ∀ ω, logLowerObjDeriv L a (x t ω) = -γ + (2 * γ) * p ω := fun ω ↦ by
      dsimp only [g, x]; rw [logLowerBinaryIter_eq_adaGradNormIter]; dsimp only [p]
      field_simp [hγ.ne']; ring
    have hind_int :
        IntegrableOn (Set.indicator {ω' | ω' t ≤ p ω'} (fun _ ↦ (1 : ℝ))) s logLowerProb :=
      (Integrable.of_bound (aestronglyMeasurable_const.indicator
        (measurableSet_le (measurable_pi_apply t) (hp_meas.mono (coordPastSigma_le t) le_rfl))) 1
        (Eventually.of_forall fun ω ↦ by by_cases hω : ω t ≤ p ω <;> simp [hω])).integrableOn
    have hp_int_s : IntegrableOn p s logLowerProb :=
      (Integrable.of_bound (hp_meas.mono (coordPastSigma_le t) le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hp0 ω)]; exact hp1 ω)).integrableOn
    simp_rw [hgt_eq, hgrad_eq]
    rw [integral_add (integrableOn_const (measure_ne_top _ _)) (hind_int.const_mul (2 * γ)),
      integral_add (integrableOn_const (measure_ne_top _ _)) (hp_int_s.const_mul (2 * γ)),
      integral_const_mul, integral_const_mul,
      setIntegral_indicator_coord_le t hp_meas hp0 hp1 hs]
  have htower := condExp_condExp_of_le (oracleFiltration_logLowerBinary_le L a γ η b₀ hL ha t)
    (coordPastSigma_le t) (f := g t) (μ := logLowerProb)
  have hcongr := condExp_congr_ae (m := ℱ t) hpast_ce
  have hself := condExp_of_stronglyMeasurable (ℱ.le t) (hgrad_sm t) (hgrad_int t)
  filter_upwards [htower, hcongr] with ω ht hc
  rw [← ht, hc, hself]

private lemma logLowerBinaryOracle_subGaussian (L a γ η b₀ σ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (hσ : 0 < σ) (hγ : γ = σ / 2) (haγ : a ≤ γ / 2) :
    IsSubGaussianNoise logLowerProb
      (oracleFiltration (logLowerBinaryOracle L a γ η b₀)
        (measurable_logLowerBinaryOracle L a γ η b₀ hL ha))
      σ (logLowerObjDeriv L a)
      (adaGradNormIter η b₀ 0 (logLowerBinaryOracle L a γ η b₀))
      (logLowerBinaryOracle L a γ η b₀) := by
  let g := logLowerBinaryOracle L a γ η b₀
  let hg := measurable_logLowerBinaryOracle L a γ η b₀ hL ha
  let ℱ := oracleFiltration g hg
  let x := adaGradNormIter η b₀ 0 g
  have hnoise_bdd : ∀ t ω, |g t ω - logLowerObjDeriv L a (x t ω)| ≤ (3 / 4 : ℝ) * σ := fun t ω ↦ by
    obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x t ω)
    exact (abs_sub _ _).trans (by
      rw [logLowerBinaryOracle_abs L a γ η b₀ (γ_nn := by linarith), abs_of_nonneg h0]; linarith)
  have hexp_le_one : ∀ t ω,
      Real.exp (‖g t ω - logLowerObjDeriv L a (x t ω)‖ ^ 2 / σ ^ 2) ≤ Real.exp 1 := fun t ω ↦ by
    apply Real.exp_le_exp.mpr
    rw [Real.norm_eq_abs, sq_abs, div_le_one (sq_pos_of_pos hσ)]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hnoise_bdd t ω) 2
    rw [sq_abs] at h0; nlinarith [sq_pos_of_pos hσ]
  have hx_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    stronglyMeasurable_adaGradNormIter (stronglyMeasurable_oracleFiltration g hg)
  have hexp_int : ∀ t,
      Integrable (fun ω ↦ Real.exp (‖g t ω - logLowerObjDeriv L a (x t ω)‖ ^ 2 / σ ^ 2))
        logLowerProb := fun t ↦
    Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
      (((continuous_pow 2).comp_stronglyMeasurable ((hg t).stronglyMeasurable.sub
        ((continuous_logLowerObjDeriv hL ha).comp_stronglyMeasurable
          ((hx_sm t).mono (ℱ.le t)))).norm).mul_const (σ ^ 2)⁻¹)).aestronglyMeasurable
      (Real.exp 1) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; exact hexp_le_one t ω)
  refine ⟨hσ, hexp_int, fun t ↦ ?_⟩
  simpa only [condExp_const (ℱ.le t)] using
    condExp_mono (μ := logLowerProb) (m := ℱ t) (hexp_int t) (integrable_const _)
      (Eventually.of_forall (hexp_le_one t))

private lemma avgIter_logLowerBinary_decomp (L a γ η b₀ : ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → ℝ) :
    let g := logLowerBinaryOracle L a γ η b₀
    let x := adaGradNormIter η b₀ 0 g
    let X : ℕ → (ℕ → ℝ) → ℝ := fun s ω' ↦
      -logLowerWeight η b₀ γ T s * (g s ω' - logLowerObjDeriv L a (x s ω'))
    avgIter x T ω =
      martingaleSum X (T - 1) ω -
        ∑ s ∈ Finset.range (T - 1), logLowerWeight η b₀ γ T s * logLowerObjDeriv L a (x s ω) := by
  intro g x X
  have hx_sum : ∀ t, x t ω =
      -∑ s ∈ Finset.range t, (η / Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2)) * g s ω := by
    intro t
    induction t with
    | zero => simp [x, adaGradNormIter_zero]
    | succ k ih =>
      dsimp only [x] at ih ⊢
      rw [adaGradNormIter_succ, logLowerBinaryAccum_eq, smul_eq_mul, ih, Finset.sum_range_succ]
      ring
  rw [avgIter_def, smul_eq_mul]
  simp_rw [hx_sum]
  rw [Finset.sum_neg_distrib, mul_neg,
    sum_range_sum_range_eq
      (fun s ↦ (η / Real.sqrt (b₀ ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2)) * g s ω) hT,
    martingaleSum_def, ← neg_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [X]; rw [logLowerWeight_def, hx_sum s]; ring

private lemma logLowerBinary_martingale_and_var (L a γ η b₀ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hη : 0 < η) (haγ : a ≤ γ / 2) (T : ℕ) :
    let g := logLowerBinaryOracle L a γ η b₀
    let hg := measurable_logLowerBinaryOracle L a γ η b₀ hL ha
    let ℱ := oracleFiltration g hg
    let x := adaGradNormIter η b₀ 0 g
    let X : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦
      -logLowerWeight η b₀ γ T s * (g s ω - logLowerObjDeriv L a (x s ω))
    IsMartingaleDifference X ℱ logLowerProb ∧
      (∀ s ω, |X s ω| ≤ (3 / 2 : ℝ) * γ * logLowerWeight η b₀ γ T s) ∧
      (3 / 4 : ℝ) * logLowerWeightSqSum η b₀ γ T ≤
        ∫ ω, martingaleSum X (T - 1) ω ^ 2 ∂logLowerProb := by
  intro g hg ℱ x X
  obtain ⟨hg_int, hgrad_int, hunb_ce⟩ :=
    logLowerBinaryOracle_unbiased L a γ η b₀ hL ha hγ haγ
  have hx_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    stronglyMeasurable_adaGradNormIter (stronglyMeasurable_oracleFiltration g hg)
  have hgrad_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ logLowerObjDeriv L a (x t ω)) := fun t ↦
    (continuous_logLowerObjDeriv hL ha).comp_stronglyMeasurable (hx_sm t)
  have hξ_int : ∀ s, Integrable (fun ω ↦ g s ω - logLowerObjDeriv L a (x s ω)) logLowerProb :=
    fun s ↦ (hg_int s).sub (hgrad_int s)
  have hX_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s) := fun s ↦
    ((stronglyMeasurable_oracleFiltration g hg s).sub
      ((hgrad_sm s).mono (ℱ.mono (Nat.le_succ s)))).const_mul (-logLowerWeight η b₀ γ T s)
  have hξ_ce :
      ∀ s, logLowerProb[fun ω ↦ g s ω - logLowerObjDeriv L a (x s ω) | ℱ s] =ᵐ[logLowerProb]
        0 := fun s ↦ by
    have hgrad_ce := condExp_of_stronglyMeasurable (ℱ.le s) (hgrad_sm s) (hgrad_int s)
    filter_upwards [condExp_sub (hg_int s) (hgrad_int s) (ℱ s), hunb_ce s] with ω hsub hu
    change logLowerProb[g s - fun ω' ↦ logLowerObjDeriv L a (x s ω') | ℱ s] ω = 0
    rw [hsub, Pi.sub_apply, hgrad_ce, hu, sub_self]
  have hX_ce : ∀ s, logLowerProb[X s | ℱ s] =ᵐ[logLowerProb] 0 := fun s ↦
    condExp_smul_eq_zero_of_le le_rfl (ℱ.le s) (-logLowerWeight η b₀ γ T s) (hξ_ce s)
  have hmd : IsMartingaleDifference X ℱ logLowerProb := by
    rw [isMartingaleDifference_iff]
    exact ⟨hX_sm, fun s ↦ (hξ_int s).const_mul (-logLowerWeight η b₀ γ T s), hX_ce⟩
  have hξ_bdd : ∀ s ω, |g s ω - logLowerObjDeriv L a (x s ω)| ≤ (3 / 2 : ℝ) * γ := fun s ω ↦ by
    obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x s ω)
    exact (abs_sub _ _).trans
      (by rw [logLowerBinaryOracle_abs L a γ η b₀ (γ_nn := hγ.le), abs_of_nonneg h0]; linarith)
  have hbdd : ∀ s ω, |X s ω| ≤ (3 / 2 : ℝ) * γ * logLowerWeight η b₀ γ T s := fun s ω ↦ by
    have hw_nn := logLowerWeight_nonneg hη.le b₀ γ T s
    dsimp only [X]; rw [abs_mul, abs_neg, abs_of_nonneg hw_nn]; nlinarith [hξ_bdd s ω]
  have hL2 : ∀ s, MemLp (X s) 2 logLowerProb := fun s ↦
    MemLp.of_bound ((hξ_int s).const_mul (-logLowerWeight η b₀ γ T s)).aestronglyMeasurable
      ((3 / 2 : ℝ) * γ * logLowerWeight η b₀ γ T s)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd s ω)
  have horth := hmd.integral_norm_martingaleSum_sq_eq hL2 (T - 1)
  simp only [Real.norm_eq_abs, sq_abs] at horth
  have hstep_var : ∀ s,
      (3 / 4 : ℝ) * (γ ^ 2 * logLowerWeight η b₀ γ T s ^ 2) ≤ ∫ ω, X s ω ^ 2 ∂logLowerProb := by
    intro s
    set h_s : (ℕ → ℝ) → ℝ := fun ω ↦ logLowerObjDeriv L a (x s ω)
    have h_s_sq_int : Integrable (fun ω ↦ h_s ω ^ 2) logLowerProb :=
      Integrable.of_bound (((hgrad_sm s).mono (ℱ.le s)).pow 2).aestronglyMeasurable (a ^ 2)
        (Eventually.of_forall fun ω ↦ by
          obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x s ω)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ h0 ha' 2)
    have hcross_int1 : Integrable (fun ω ↦ h_s ω * (g s ω - h_s ω)) logLowerProb :=
      Integrable.of_bound
        (((hgrad_sm s).mono (ℱ.le s)).mul
          ((hg s).stronglyMeasurable.sub ((hgrad_sm s).mono (ℱ.le s)))).aestronglyMeasurable
        (a * ((3 / 2 : ℝ) * γ)) (Eventually.of_forall fun ω ↦ by
          obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x s ω)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
          exact mul_le_mul ha' (hξ_bdd s ω) (abs_nonneg _) (by positivity))
    have hcross0 : ∫ ω, 2 * (h_s ω * (g s ω - h_s ω)) ∂logLowerProb = 0 := by
      have hinner_int : Integrable (fun ω ↦ innerSL ℝ (h_s ω) (g s ω - h_s ω)) logLowerProb := by
        simpa only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
          hcross_int1
      have hpull :
          logLowerProb[fun ω ↦ ⟪h_s ω, g s ω - h_s ω⟫ | ℱ s] =ᵐ[logLowerProb]
            fun ω ↦ ⟪h_s ω, logLowerProb[fun ω' ↦ g s ω' - h_s ω' | ℱ s] ω⟫ :=
        condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hgrad_sm s) hinner_int (hξ_int s)
      have hcongr : logLowerProb[fun ω ↦ h_s ω * (g s ω - h_s ω) | ℱ s] =ᵐ[logLowerProb] 0 := by
        filter_upwards [hpull, hξ_ce s] with ω hp hz
        dsimp only [h_s] at hp
        simp only [RCLike.inner_apply, conj_trivial, hz, Pi.zero_apply, zero_mul, mul_comm] at hp
        exact hp
      rw [integral_const_mul, ← integral_condExp (ℱ.le s),
        (integral_congr_ae hcongr).trans (integral_zero _ _), mul_zero]
    have hξ_var : (3 / 4 : ℝ) * γ ^ 2 ≤ ∫ ω, (g s ω - h_s ω) ^ 2 ∂logLowerProb := by
      simp_rw [show ∀ ω, (g s ω - h_s ω) ^ 2 =
          (γ ^ 2 - 2 * (h_s ω * (g s ω - h_s ω))) - h_s ω ^ 2 from fun ω ↦ by
        have hg2 := logLowerBinaryOracle_sq L a γ η b₀ s ω
        linarith [show (g s ω - h_s ω) ^ 2 =
          g s ω ^ 2 - 2 * (h_s ω * (g s ω - h_s ω)) - h_s ω ^ 2 by ring]]
      rw [integral_sub (f := fun ω ↦ γ ^ 2 - 2 * (h_s ω * (g s ω - h_s ω)))
          (g := fun ω ↦ h_s ω ^ 2) ((integrable_const _).sub (hcross_int1.const_mul 2)) h_s_sq_int,
        integral_sub (f := fun _ ↦ γ ^ 2) (g := fun ω ↦ 2 * (h_s ω * (g s ω - h_s ω)))
          (integrable_const _) (hcross_int1.const_mul 2), integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hcross0, sub_zero]
      have hmono := integral_mono h_s_sq_int (integrable_const (a ^ 2)) fun ω ↦ by
        obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x s ω); exact pow_le_pow_left₀ h0 ha' 2
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
      nlinarith [pow_le_pow_left₀ ha haγ 2]
    rw [show (fun ω ↦ X s ω ^ 2) = fun ω ↦ logLowerWeight η b₀ γ T s ^ 2 * (g s ω - h_s ω) ^ 2 by
        ext ω; dsimp only [X, h_s]; ring, integral_const_mul]
    nlinarith [sq_nonneg (logLowerWeight η b₀ γ T s)]
  refine ⟨hmd, hbdd, ?_⟩
  rw [horth, logLowerWeightSqSum_def, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦ by rw [mul_assoc]; exact hstep_var s

private lemma logLowerBinary_obj_lowerBound {L σ b₀ η : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (_hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let γ := σ / 2
      let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
      let g := logLowerBinaryOracle L a γ η b₀
      let x := adaGradNormIter η b₀ 0 g
      0 < a ∧ a ≤ γ / 2 ∧
        (logLowerConst ^ 2 / 32) * η * σ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, logLowerObj L a (avgIter x T ω) - logLowerObj L a 0 ∂logLowerProb := by
  let γ := σ / 2
  have hγ : 0 < γ := by positivity
  let c₀ := logLowerConst / 8
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; linarith [logLowerConst_pos]
  obtain ⟨T₁, hT₁⟩ := exists_logLowerWeightSqSum_ge (b₀ := b₀) hη hγ
  have htend_sqrt := tendsto_sqrt_log_div_nat
  have htend_prod := tendsto_const_mul_sqrt_log_div_sqrt_nat (c₀ * γ / L)
  rw [Metric.tendsto_atTop] at htend_sqrt htend_prod
  obtain ⟨N₁, hN₁⟩ := htend_sqrt (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := htend_prod ((logLowerConst / 4) * η)
    (mul_pos (by linarith [logLowerConst_pos]) hη)
  refine ⟨max (max (max 4 T₁) N₁) N₂, fun T hT ↦ ?_⟩
  have hT4 : 4 ≤ T := by omega
  have hTT₁ : T₁ ≤ T := by omega
  have hTN₁ : N₁ ≤ T := by omega
  have hTN₂ : N₂ ≤ T := by omega
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set a : ℝ := c₀ * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
  have ha_pos : 0 < a :=
    mul_pos (mul_pos hc₀ hγ) (Real.sqrt_pos.mpr (div_pos hlog_pos (by positivity)))
  have haγ : a ≤ γ / 2 := by
    have hd1 := hN₁ T hTN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hd1
    have hc₀1 : c₀ ≤ 1 := by
      dsimp only [c₀]; rw [logLowerConst_def]
      have hs3 : Real.sqrt 3 ≤ 2 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      linarith
    nlinarith [Real.sqrt_nonneg (Real.log (T : ℝ) / (T : ℝ)),
      mul_le_mul_of_nonneg_right hc₀1 hγ.le]
  obtain ⟨haL_le, hdrift_max, halg⟩ := logLower_drift_and_alg_aux hL hγ hT4 (hN₂ T hTN₂)
  obtain ⟨hmd, hbdd, hvar⟩ := logLowerBinary_martingale_and_var L a γ η b₀ hL ha_pos.le hγ hη haγ T
  refine ⟨ha_pos, haγ, ?_⟩
  rw [show (logLowerConst ^ 2 / 32) * η * σ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) =
    (logLowerConst ^ 2 / 16) * η * γ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) by
      dsimp only [γ]; ring, halg]
  exact lowerBound_of_martingale_decomp hL ha_pos hγ hη hT4 haL_le (hT₁ T hTT₁)
    (stronglyMeasurable_adaGradNormIter
      (stronglyMeasurable_oracleFiltration _
        (measurable_logLowerBinaryOracle L a γ η b₀ hL ha_pos.le)))
    (avgIter_logLowerBinary_decomp L a γ η b₀ (by omega)) hmd hbdd hvar hdrift_max

/-- **Theorem 2.4 (Scalar logarithmic average-error lower bound, `thm:log-lb`, `eq:log-lower`)**:
Fix `L, σ, b₀, η > 0`. For every sufficiently large horizon `T`, there exist a probability space
`(Ω, mΩ, P)`, a convex `L`-smooth scalar objective `f_T : ℝ → ℝ` with `f_T 0 = 0` and
`IsMinOn f_T Set.univ 0`, and an infinite-horizon stochastic gradient oracle `g` satisfying
`IsUnbiasedOracle` and `IsSubGaussianNoise` such that AdaGrad-Norm initialized at `0` satisfies
`𝔼[f_T(\bar x_T) - f_T(0)] ≥ (k² / 32) η σ (log T / √T)` with `k = √3 / 192`. -/
theorem thm_log_lb {L σ b₀ η : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (f_T : ℝ → ℝ) (gradF_T : ℝ → ℝ) (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t)),
        ConvexOn ℝ Set.univ f_T ∧
        TauCeti.HasLipschitzGrad L f_T gradF_T ∧
        f_T 0 = 0 ∧
        IsMinOn f_T Set.univ 0 ∧
        IsUnbiasedOracle P (oracleFiltration g hg) gradF_T (adaGradNormIter η b₀ 0 g) g ∧
        IsSubGaussianNoise P (oracleFiltration g hg) σ gradF_T (adaGradNormIter η b₀ 0 g) g ∧
        (logLowerConst ^ 2 / 32) * η * σ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, f_T (avgIter (adaGradNormIter η b₀ 0 g) T ω) - f_T 0 ∂P := by
  obtain ⟨T₀, hT₀⟩ := logLowerBinary_obj_lowerBound hL hσ hb₀ hη
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rcases hT₀ T hT with ⟨ha_pos, haγ, hbound⟩
  let γ := σ / 2
  let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
  exact ⟨ℕ → ℝ, inferInstance, logLowerProb, inferInstance,
    logLowerObj L a, logLowerObjDeriv L a,
    logLowerBinaryOracle L a γ η b₀, measurable_logLowerBinaryOracle L a γ η b₀ hL ha_pos.le,
    convexOn_logLowerObj hL ha_pos.le, hasLipschitzGrad_logLowerObj hL ha_pos.le,
    logLowerObj_zero L a, isMinOn_logLowerObj_zero hL ha_pos.le,
    logLowerBinaryOracle_unbiased L a γ η b₀ hL ha_pos.le (by positivity) haγ,
    logLowerBinaryOracle_subGaussian L a γ η b₀ σ hL ha_pos.le hσ rfl haγ, hbound⟩

/-- **Theorem 2.4 on `EuclideanSpace ℝ (Fin 1)` (joint AdaGrad-Norm and coordinate-wise AdaGrad
lower bound, `thm:log-lb`, `eq:log-lower`)**: on `EuclideanSpace ℝ (Fin 1)`, a single convex
`L`-smooth objective `f_T` (`f_T 0 = 0`, `IsMinOn f_T Set.univ 0`) and single constant-magnitude
infinite-horizon oracle `g` satisfy `IsUnbiasedOracle`, `IsSubGaussianNoise`, and
`𝔼[f_T(\bar x_T) - f_T(0)] ≥ (k² / 32) η σ (log T / √T)` simultaneously for both AdaGrad-Norm
and coordinate-wise AdaGrad initialized at `0`. -/
theorem thm_log_lb_finOne {L σ b₀ η : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (f_T : EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradF_T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (hg : ∀ t, Measurable (g t)),
        ConvexOn ℝ Set.univ f_T ∧
        TauCeti.HasLipschitzGrad L f_T gradF_T ∧
        f_T 0 = 0 ∧
        IsMinOn f_T Set.univ 0 ∧
        IsUnbiasedOracle P (oracleFiltration g hg) gradF_T (adaGradNormIter η b₀ 0 g) g ∧
        IsSubGaussianNoise P (oracleFiltration g hg) σ gradF_T (adaGradNormIter η b₀ 0 g) g ∧
        IsUnbiasedOracle P (oracleFiltration g hg) gradF_T
          (adaGradCoordIter η (fun _ ↦ b₀) 0 g) g ∧
        IsSubGaussianNoise P (oracleFiltration g hg) σ gradF_T
          (adaGradCoordIter η (fun _ ↦ b₀) 0 g) g ∧
        (logLowerConst ^ 2 / 32) * η * σ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, f_T (avgIter (adaGradNormIter η b₀ 0 g) T ω) - f_T 0 ∂P ∧
        (logLowerConst ^ 2 / 32) * η * σ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, f_T (avgIter (adaGradCoordIter η (fun _ ↦ b₀) 0 g) T ω) - f_T 0 ∂P := by
  obtain ⟨T₀, hT₀⟩ := logLowerBinary_obj_lowerBound hL hσ hb₀ hη
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rcases hT₀ T hT with ⟨ha_pos, haγ, hbound⟩
  let γ := σ / 2
  let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
  let g₁ := logLowerBinaryOracleFinOne L a γ η b₀
  have hg₀ := measurable_logLowerBinaryOracle L a γ η b₀ hL ha_pos.le
  have hg₁ : ∀ t, Measurable (g₁ t) := fun t ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (Measurable.of_eval fun _ ↦ hg₀ t)
  have hcoord_eq : adaGradCoordIter η (fun _ ↦ b₀) 0 g₁ = adaGradNormIter η b₀ 0 g₁ := by
    ext t ω i; exact congrFun (congrArg WithLp.ofLp
      (adaGradCoordIter_finOne_eq_adaGradNormIter η b₀ 0 g₁ t ω)) i
  rcases lift_finOne_oracle_props hL ha_pos.le hg₀
      (fun t ω ↦ by simpa [g₁, logLowerBinaryOracleFinOne] using
        adaGradNormIter_finOne_eq_real η b₀ 0 g₁ t ω)
      (logLowerBinaryOracle_unbiased L a γ η b₀ hL ha_pos.le (by positivity) haγ)
      (logLowerBinaryOracle_subGaussian L a γ η b₀ σ hL ha_pos.le hσ rfl haγ) with
    ⟨hunb₁, hsg₁, hobj_eq⟩
  exact ⟨ℕ → ℝ, inferInstance, logLowerProb, inferInstance,
    logLowerObjFinOne L a, logLowerObjGradFinOne L a, g₁, hg₁,
    convexOn_logLowerObjFinOne hL ha_pos.le, hasLipschitzGrad_logLowerObjFinOne hL ha_pos.le,
    logLowerObjFinOne_zero L a, isMinOn_logLowerObjFinOne_zero hL ha_pos.le,
    hunb₁, hsg₁, by rw [hcoord_eq]; exact hunb₁, by rw [hcoord_eq]; exact hsg₁,
    (hobj_eq T).trans_ge hbound, by rw [hcoord_eq, hobj_eq T]; exact hbound⟩

end BinaryOracleLowerBound

/-! ### Inverse-square-root SGD lower bound (`rem:sgd-consequence`) -/

section InvSqrtSgdLowerBound

/-- Inverse-square-root SGD iterate sequence `x 0 = x₁` and
`x (t + 1) = x t - (lam / √((t + 1) + τ)) • g t` (`eq:sgd-schedule`, `rem:sgd-consequence`). -/
def invSqrtSgdIter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam τ : ℝ) (x₁ : E)
    (g : ℕ → Ω → E) : ℕ → Ω → E
  | 0, _ => x₁
  | t + 1, ω =>
    invSqrtSgdIter lam τ x₁ g t ω - (lam / Real.sqrt (((t + 1 : ℕ) : ℝ) + τ)) • g t ω

@[simp, grind =]
theorem invSqrtSgdIter_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam τ : ℝ)
    (x₁ : E) (g : ℕ → Ω → E) (ω : Ω) :
    invSqrtSgdIter lam τ x₁ g 0 ω = x₁ := rfl

@[simp, grind =]
theorem invSqrtSgdIter_succ {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam τ : ℝ)
    (x₁ : E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    invSqrtSgdIter lam τ x₁ g (t + 1) ω =
      invSqrtSgdIter lam τ x₁ g t ω - (lam / Real.sqrt (((t + 1 : ℕ) : ℝ) + τ)) • g t ω := rfl

/-- Trajectory coincidence between inverse-square-root SGD (`lam`, `τ`) and AdaGrad-Norm
(`η = lam * γ`, `b₀ = γ * √τ`) whenever `‖g s ω‖ = γ` for all `s, ω` (`rem:sgd-consequence`). -/
theorem invSqrtSgdIter_eq_adaGradNormIter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (x₁ : E) {g : ℕ → Ω → E}
    (hnorm : ∀ s ω, ‖g s ω‖ = γ) (t : ℕ) (ω : Ω) :
    invSqrtSgdIter lam τ x₁ g t ω =
      adaGradNormIter (lam * γ) (γ * Real.sqrt τ) x₁ g t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [invSqrtSgdIter_succ, adaGradNormIter_succ, ih]
    congr 1
    have hacc : adaGradNormAccum (γ * Real.sqrt τ) g (k + 1) ω =
        γ * Real.sqrt (((k + 1 : ℕ) : ℝ) + τ) := by
      rw [adaGradNormAccum_def, adaGradNormAccumSq_def,
        show ∑ s ∈ Finset.range (k + 1), ‖g s ω‖ ^ 2 = ((k + 1 : ℕ) : ℝ) * γ ^ 2 by
          simp_rw [hnorm]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul],
        show (γ * Real.sqrt τ) ^ 2 + ((k + 1 : ℕ) : ℝ) * γ ^ 2 =
          γ ^ 2 * (((k + 1 : ℕ) : ℝ) + τ) by rw [mul_pow, Real.sq_sqrt hτ]; ring,
        Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
    rw [hacc]; field_simp [hγ.ne']

/-- Independent Rademacher noise variable `ξ_t(ω) = if ω t then γ else -γ`. -/
def rademacherNoise (γ : ℝ) (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω t then γ else -γ

/-- Inverse-square-root SGD trajectory driven by `f_T'(x_t) + ξ_t` with independent Rademacher
noise `ξ_t ∈ {-γ, γ}`. -/
def invSqrtSgdRademacherIter (L a γ lam τ : ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 0
  | t + 1, ω =>
    let x_t := invSqrtSgdRademacherIter L a γ lam τ t ω
    x_t - (lam / Real.sqrt (((t + 1 : ℕ) : ℝ) + τ)) *
      (logLowerObjDeriv L a x_t + rademacherNoise γ t ω)

/-- Independent additive Rademacher gradient oracle `g_t = f_T'(x_t) + ξ_t`. -/
def invSqrtSgdRademacherOracle (L a γ lam τ : ℝ) (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  logLowerObjDeriv L a (invSqrtSgdRademacherIter L a γ lam τ t ω) + rademacherNoise γ t ω

/-- Lift of `invSqrtSgdRademacherOracle` to `EuclideanSpace ℝ (Fin 1)`. -/
def invSqrtSgdRademacherOracleFinOne (L a γ lam τ : ℝ) (t : ℕ) (ω : ℕ → Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ invSqrtSgdRademacherOracle L a γ lam τ t ω

private lemma invSqrtSgdRademacherIter_eq_invSqrtSgdIter (L a γ lam τ : ℝ) (t : ℕ)
    (ω : ℕ → Bool) :
    invSqrtSgdIter lam τ 0 (invSqrtSgdRademacherOracle L a γ lam τ) t ω =
      invSqrtSgdRademacherIter L a γ lam τ t ω := by
  induction t with
  | zero => rfl
  | succ k ih => rw [invSqrtSgdIter_succ, invSqrtSgdRademacherIter, ih, smul_eq_mul]; rfl

private lemma measurable_rademacherNoise_past (γ : ℝ) (t : ℕ) :
    Measurable[coordPastSigma (t + 1)] (rademacherNoise γ t) :=
  Measurable.ite (((Measurable.of_comap_le le_rfl : Measurable[coordSigma t] fun ω : ℕ → Bool ↦
    ω t).mono (coordSigma_le_coordPastSigma_succ t) le_rfl) (measurableSet_singleton true))
    measurable_const measurable_const

private lemma measurable_invSqrtSgdRademacherIter_past (L a γ lam τ : ℝ) (hL : 0 < L)
    (ha : 0 ≤ a) (t : ℕ) :
    Measurable[coordPastSigma t] (invSqrtSgdRademacherIter L a γ lam τ t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    exact (ih.mono (coordPastSigma_mono (Nat.le_succ k)) le_rfl).sub (measurable_const.mul
      ((((continuous_logLowerObjDeriv hL ha).measurable.comp ih).mono
        (coordPastSigma_mono (Nat.le_succ k)) le_rfl).add (measurable_rademacherNoise_past γ k)))

private lemma measurable_invSqrtSgdRademacherOracle_past (L a γ lam τ : ℝ) (hL : 0 < L)
    (ha : 0 ≤ a) (t : ℕ) :
    Measurable[coordPastSigma (t + 1)] (invSqrtSgdRademacherOracle L a γ lam τ t) :=
  (((continuous_logLowerObjDeriv hL ha).measurable.comp
    (measurable_invSqrtSgdRademacherIter_past L a γ lam τ hL ha t)).mono
    (coordPastSigma_mono (Nat.le_succ t)) le_rfl).add (measurable_rademacherNoise_past γ t)

private lemma measurable_invSqrtSgdRademacherOracle (L a γ lam τ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (t : ℕ) : Measurable (invSqrtSgdRademacherOracle L a γ lam τ t) :=
  (measurable_invSqrtSgdRademacherOracle_past L a γ lam τ hL ha t).mono
    (coordPastSigma_le (t + 1)) le_rfl

private lemma oracleFiltration_rademacher_le (L a γ lam τ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (t : ℕ) :
    oracleFiltration (invSqrtSgdRademacherOracle L a γ lam τ)
      (measurable_invSqrtSgdRademacherOracle L a γ lam τ hL ha) t ≤ coordPastSigma t := by
  cases t with
  | zero => exact bot_le
  | succ k =>
    rw [oracleFiltration_succ]
    refine iSup₂_le fun s hs ↦ ?_
    exact (measurable_iff_comap_le.mp
      (measurable_invSqrtSgdRademacherOracle_past L a γ lam τ hL ha s)).trans
      (coordPastSigma_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))

private lemma rademacherNoise_integral_zero (γ : ℝ) (t : ℕ) :
    ∫ ω, rademacherNoise γ t ω ∂rademacherProb = 0 := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherStepMeasure) t
  have hmap : Measure.map (Function.eval t) rademacherProb = rademacherStepMeasure := hmp.map_eq
  change ∫ ω, (fun b : Bool ↦ if b then γ else -γ) (Function.eval t ω) ∂rademacherProb = 0
  rw [← integral_map (f := fun b : Bool ↦ if b then γ else -γ)
    hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    hmap, rademacherStepMeasure_def, integral_smul_measure,
    integral_fintype Integrable.of_finite]
  simp

private lemma rademacherNoise_sq (γ : ℝ) (t : ℕ) (ω : ℕ → Bool) :
    rademacherNoise γ t ω ^ 2 = γ ^ 2 := by
  dsimp only [rademacherNoise]; split_ifs <;> ring

private lemma rademacherNoise_abs {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) (ω : ℕ → Bool) :
    |rademacherNoise γ t ω| = γ := by
  dsimp only [rademacherNoise]; split_ifs <;> simp [abs_of_nonneg, hγ]

private lemma rademacherNoise_stronglyMeasurable_coord (γ : ℝ) (t : ℕ) :
    StronglyMeasurable[coordSigma t] (rademacherNoise γ t) :=
  (Measurable.ite ((Measurable.of_comap_le le_rfl : Measurable[coordSigma t] fun ω : ℕ → Bool ↦
    ω t) (measurableSet_singleton true)) measurable_const measurable_const).stronglyMeasurable

private lemma rademacherNoise_integrable {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    Integrable (rademacherNoise γ t) rademacherProb :=
  Integrable.of_bound ((rademacherNoise_stronglyMeasurable_coord γ t).mono
    (coordSigma_le t)).aestronglyMeasurable γ
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, rademacherNoise_abs hγ])

private lemma rademacherNoise_condExp_smul_zero {m : MeasurableSpace (ℕ → Bool)} (γ c : ℝ) (t : ℕ)
    (hm : m ≤ coordPastSigma t) :
    rademacherProb[fun ω ↦ c * rademacherNoise γ t ω | m] =ᵐ[rademacherProb] 0 := by
  have hce := condExp_indep_eq (coordSigma_le t) (coordPastSigma_le t)
    (rademacherNoise_stronglyMeasurable_coord γ t)
    (indep_coordSigma_coordPastSigma rademacherStepMeasure t)
  change rademacherProb[rademacherNoise γ t | coordPastSigma t] =ᵐ[rademacherProb]
    fun _ ↦ ∫ ω, rademacherNoise γ t ω ∂rademacherProb at hce
  rw [rademacherNoise_integral_zero γ t] at hce
  exact condExp_smul_eq_zero_of_le hm (coordPastSigma_le t) c hce

private lemma stronglyMeasurable_invSqrtSgdIter_oracle (L a γ lam τ : ℝ) (hL : 0 < L)
    (ha : 0 ≤ a) (t : ℕ) :
    let g := invSqrtSgdRademacherOracle L a γ lam τ
    let hg := measurable_invSqrtSgdRademacherOracle L a γ lam τ hL ha
    StronglyMeasurable[(oracleFiltration g hg) t] (invSqrtSgdIter lam τ 0 g t) := by
  intro g hg
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    rw [show invSqrtSgdIter lam τ 0 g (k + 1) =
      fun ω ↦ invSqrtSgdIter lam τ 0 g k ω - (lam / Real.sqrt (((k + 1 : ℕ) : ℝ) + τ)) * g k ω from
      funext (invSqrtSgdIter_succ lam τ 0 g k)]
    exact (ih.mono ((oracleFiltration g hg).mono (Nat.le_succ k))).sub
      (stronglyMeasurable_const.mul (stronglyMeasurable_oracleFiltration g hg k))

private lemma invSqrtSgdRademacher_oracle_props (L a γ lam τ σ : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (hσ : 0 < σ) (hγ : γ = σ / 2) :
    let g := invSqrtSgdRademacherOracle L a γ lam τ
    let hg := measurable_invSqrtSgdRademacherOracle L a γ lam τ hL ha
    let x := invSqrtSgdIter lam τ 0 g
    IsUnbiasedOracle rademacherProb (oracleFiltration g hg) (logLowerObjDeriv L a) x g ∧
      IsSubGaussianNoise rademacherProb (oracleFiltration g hg) σ (logLowerObjDeriv L a) x g := by
  intro g hg x
  have hγ_pos : 0 < γ := by linarith
  have hx_eq := invSqrtSgdRademacherIter_eq_invSqrtSgdIter L a γ lam τ
  have hx_sm := stronglyMeasurable_invSqrtSgdIter_oracle L a γ lam τ hL ha
  have hgrad_sm : ∀ t, StronglyMeasurable[(oracleFiltration g hg) t]
      (fun ω ↦ logLowerObjDeriv L a (x t ω)) := fun t ↦
    (continuous_logLowerObjDeriv hL ha).comp_stronglyMeasurable (hx_sm t)
  have hgrad_int : ∀ t, Integrable (fun ω ↦ logLowerObjDeriv L a (x t ω)) rademacherProb :=
    fun t ↦ Integrable.of_bound
      ((hgrad_sm t).mono ((oracleFiltration g hg).le t)).aestronglyMeasurable
      a (Eventually.of_forall fun ω ↦ by
        obtain ⟨h0, ha'⟩ := logLowerObjDeriv_mem_Icc hL ha (x t ω)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact ha')
  have hg_eq : ∀ t ω, g t ω = logLowerObjDeriv L a (x t ω) + rademacherNoise γ t ω := fun t ω ↦ by
    dsimp only [g, invSqrtSgdRademacherOracle, x]; rw [hx_eq t ω]
  have hg_int : ∀ t, Integrable (g t) rademacherProb := fun t ↦ by
    rw [show g t = fun ω ↦ logLowerObjDeriv L a (x t ω) + rademacherNoise γ t ω from
      funext (hg_eq t)]
    exact (hgrad_int t).add (rademacherNoise_integrable hγ_pos.le t)
  refine ⟨⟨hg_int, hgrad_int, fun t ↦ ?_⟩, ?_⟩
  · have hxi_filt :
        rademacherProb[rademacherNoise γ t | (oracleFiltration g hg) t] =ᵐ[rademacherProb] 0 := by
      simpa using rademacherNoise_condExp_smul_zero γ 1 t
        (oracleFiltration_rademacher_le L a γ lam τ hL ha t)
    have hgrad_ce := condExp_of_stronglyMeasurable ((oracleFiltration g hg).le t)
      (hgrad_sm t) (hgrad_int t)
    rw [show g t = (fun ω ↦ logLowerObjDeriv L a (x t ω)) + rademacherNoise γ t from
      funext (hg_eq t)]
    filter_upwards [condExp_add (hgrad_int t) (rademacherNoise_integrable hγ_pos.le t)
      ((oracleFiltration g hg) t), hxi_filt] with ω ha' hz
    rw [ha', Pi.add_apply, hgrad_ce, hz, Pi.zero_apply, add_zero]
  · have hexp_eq : ∀ t ω,
        Real.exp (‖g t ω - logLowerObjDeriv L a (x t ω)‖ ^ 2 / σ ^ 2) =
          Real.exp (1 / 4) := fun t ω ↦ by
      rw [show g t ω - logLowerObjDeriv L a (x t ω) = rademacherNoise γ t ω by rw [hg_eq t ω]; ring,
        Real.norm_eq_abs, sq_abs, rademacherNoise_sq, hγ]
      congr 1; field_simp [hσ.ne']; ring
    refine ⟨hσ, fun t ↦ by simp_rw [hexp_eq]; exact integrable_const _, fun t ↦ ?_⟩
    simp_rw [hexp_eq]; rw [condExp_const ((oracleFiltration g hg).le t)]
    exact Eventually.of_forall fun _ ↦ Real.exp_le_exp.mpr (by norm_num)

private lemma invSqrtSgdRademacher_obj_lowerBound {L σ lam τ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hlam : 0 < lam) (hτ : 0 < τ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let γ := σ / 2
      let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
      let g := invSqrtSgdRademacherOracle L a γ lam τ
      let x := invSqrtSgdIter lam τ 0 g
      0 < a ∧
        (logLowerConst ^ 2 / 64) * lam * σ ^ 2 * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, logLowerObj L a (avgIter x T ω) - logLowerObj L a 0 ∂rademacherProb := by
  let γ := σ / 2
  have hγ : 0 < γ := by positivity
  let etaTilde := lam * γ
  have hetaTilde : 0 < etaTilde := by positivity
  let b0Tilde := γ * Real.sqrt τ
  let c₀ := logLowerConst / 8
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; linarith [logLowerConst_pos]
  obtain ⟨T₁, hT₁⟩ := exists_logLowerWeightSqSum_ge (b₀ := b0Tilde) hetaTilde hγ
  have htend_prod := tendsto_const_mul_sqrt_log_div_sqrt_nat (c₀ * γ / L)
  rw [Metric.tendsto_atTop] at htend_prod
  obtain ⟨N₂, hN₂⟩ := htend_prod ((logLowerConst / 4) * etaTilde)
    (mul_pos (by linarith [logLowerConst_pos]) hetaTilde)
  refine ⟨max (max 4 T₁) N₂, fun T hT ↦ ?_⟩
  have hT4 : 4 ≤ T := by omega
  have hTT₁ : T₁ ≤ T := by omega
  have hTN₂ : N₂ ≤ T := by omega
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set a : ℝ := c₀ * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
  have ha_pos : 0 < a :=
    mul_pos (mul_pos hc₀ hγ) (Real.sqrt_pos.mpr (div_pos hlog_pos (by positivity)))
  obtain ⟨haL_le, hdrift_max, halg⟩ := logLower_drift_and_alg_aux hL hγ hT4 (hN₂ T hTN₂)
  let g := invSqrtSgdRademacherOracle L a γ lam τ
  let hg := measurable_invSqrtSgdRademacherOracle L a γ lam τ hL ha_pos.le
  let ℱ := oracleFiltration g hg
  let x := invSqrtSgdIter lam τ 0 g
  let w : ℕ → ℝ := fun s ↦ logLowerWeight etaTilde b0Tilde γ T s
  have hw_eq : ∀ s, w s =
      lam * ((T - (s + 1) : ℕ) : ℝ) / ((T : ℝ) * Real.sqrt (((s + 1 : ℕ) : ℝ) + τ)) := fun s ↦ by
    dsimp only [w, etaTilde, b0Tilde]; rw [logLowerWeight_def]
    have hsq : (γ * Real.sqrt τ) ^ 2 + ((s + 1 : ℕ) : ℝ) * γ ^ 2 =
        γ ^ 2 * (((s + 1 : ℕ) : ℝ) + τ) := by rw [mul_pow, Real.sq_sqrt hτ.le]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]; field_simp [hγ.ne']
  let X : ℕ → (ℕ → Bool) → ℝ := fun s ω ↦ -w s * rademacherNoise γ s ω
  have hdecomp : ∀ ω, avgIter x T ω = martingaleSum X (T - 1) ω -
      ∑ s ∈ Finset.range (T - 1), w s * logLowerObjDeriv L a (x s ω) := fun ω ↦ by
    have hx_sum : ∀ t, x t ω =
        -∑ s ∈ Finset.range t, (lam / Real.sqrt (((s + 1 : ℕ) : ℝ) + τ)) * g s ω := fun t ↦ by
      induction t with
      | zero => simp [x, invSqrtSgdIter_zero]
      | succ k ih =>
        dsimp only [x] at ih ⊢
        rw [invSqrtSgdIter_succ, smul_eq_mul, ih, Finset.sum_range_succ]; ring
    rw [avgIter_def, smul_eq_mul]
    simp_rw [hx_sum]
    rw [Finset.sum_neg_distrib, mul_neg,
      sum_range_sum_range_eq (fun s ↦ (lam / Real.sqrt (((s + 1 : ℕ) : ℝ) + τ)) * g s ω)
        (by omega),
      martingaleSum_def, ← neg_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hg_val : g s ω = logLowerObjDeriv L a (x s ω) + rademacherNoise γ s ω := by
      dsimp only [g, invSqrtSgdRademacherOracle, x]; rw [invSqrtSgdRademacherIter_eq_invSqrtSgdIter]
    dsimp only [X]; rw [hg_val, hw_eq s, hx_sum s]; ring
  have hx_sm := stronglyMeasurable_invSqrtSgdIter_oracle L a γ lam τ hL ha_pos.le
  have hX_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s) := fun s ↦ by
    have hfun : rademacherNoise γ s = fun ω ↦ g s ω - logLowerObjDeriv L a (x s ω) :=
      funext fun ω ↦ by
        change rademacherNoise γ s ω =
          logLowerObjDeriv L a (invSqrtSgdRademacherIter L a γ lam τ s ω) +
            rademacherNoise γ s ω - logLowerObjDeriv L a (x s ω)
        dsimp only [x]; rw [invSqrtSgdRademacherIter_eq_invSqrtSgdIter]; ring
    rw [show X s = fun ω ↦ (-w s) * rademacherNoise γ s ω from rfl, hfun]
    exact ((stronglyMeasurable_oracleFiltration g hg s).sub
      (((continuous_logLowerObjDeriv hL ha_pos.le).comp_stronglyMeasurable (hx_sm s)).mono
        (ℱ.mono (Nat.le_succ s)))).const_mul (-w s)
  have hmd : IsMartingaleDifference X ℱ rademacherProb := by
    rw [isMartingaleDifference_iff]
    exact ⟨hX_sm, fun s ↦ (rademacherNoise_integrable hγ.le s).const_mul (-w s),
      fun s ↦ rademacherNoise_condExp_smul_zero γ (-w s) s
        (oracleFiltration_rademacher_le L a γ lam τ hL ha_pos.le s)⟩
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ logLowerWeight_nonneg hetaTilde.le b0Tilde γ T s
  have hbdd : ∀ s ω, |X s ω| ≤ (3 / 2 : ℝ) * γ * w s := fun s ω ↦ by
    dsimp only [X]; rw [abs_mul, abs_neg, abs_of_nonneg (hw_nn s), rademacherNoise_abs hγ.le]
    nlinarith [hw_nn s, hγ]
  have hL2 : ∀ s, MemLp (X s) 2 rademacherProb := fun s ↦
    MemLp.of_bound ((rademacherNoise_integrable hγ.le s).const_mul (-w s)).aestronglyMeasurable
      ((3 / 2 : ℝ) * γ * w s)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd s ω)
  have horth := hmd.integral_norm_martingaleSum_sq_eq hL2 (T - 1)
  simp only [Real.norm_eq_abs, sq_abs] at horth
  have hvar : (3 / 4 : ℝ) * logLowerWeightSqSum etaTilde b0Tilde γ T ≤
      ∫ ω, martingaleSum X (T - 1) ω ^ 2 ∂rademacherProb := by
    have hstep_sq : ∀ s, ∫ ω, X s ω ^ 2 ∂rademacherProb = γ ^ 2 * w s ^ 2 := fun s ↦ by
      rw [show (fun ω ↦ X s ω ^ 2) = fun _ ↦ γ ^ 2 * w s ^ 2 by
          ext ω; dsimp only [X]; rw [mul_pow, neg_sq, rademacherNoise_sq]; ring,
        integral_const]; simp
    rw [horth, logLowerWeightSqSum_def]; simp_rw [hstep_sq]; rw [← Finset.mul_sum]
    nlinarith [mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun s (_ : s ∈ Finset.range (T - 1)) ↦
      sq_nonneg (w s))]
  refine ⟨ha_pos, ?_⟩
  rw [show (logLowerConst ^ 2 / 64) * lam * σ ^ 2 * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) =
    (logLowerConst ^ 2 / 16) * etaTilde * γ * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) by
      dsimp only [etaTilde, γ]; ring, halg]
  exact lowerBound_of_martingale_decomp hL ha_pos hγ hetaTilde hT4 haL_le
    (hT₁ T hTT₁) hx_sm hdecomp hmd hbdd hvar hdrift_max

/-- **Remark `rem:sgd-consequence` (Scalar inverse-square-root SGD lower bound under independent
additive Rademacher noise, `eq:sgd-schedule`, `eq:sgd-lower`)**:
Fix `L, σ, lam, τ > 0`. For every sufficiently large horizon `T`, there exist a probability space
`(Ω, mΩ, P)`, a convex `L`-smooth scalar objective `f_T : ℝ → ℝ` (`f_T 0 = 0`,
`IsMinOn f_T Set.univ 0`), and independent additive Rademacher noise `ξ_t ∈ {-σ/2, σ/2}` with
oracle `g_t = f_T'(x_t) + ξ_t` satisfying `IsUnbiasedOracle` and `IsSubGaussianNoise` such that
`invSqrtSgdIter lam τ 0 g` satisfies
`𝔼[f_T(\bar x_T) - f_T(0)] ≥ (k² / 64) lam σ² (log T / √T)` with `k = √3 / 192`. -/
theorem rem_sgd_consequence {L σ lam τ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hlam : 0 < lam)
    (hτ : 0 < τ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (f_T : ℝ → ℝ) (gradF_T : ℝ → ℝ) (g ξ : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t)),
        ConvexOn ℝ Set.univ f_T ∧
        TauCeti.HasLipschitzGrad L f_T gradF_T ∧
        f_T 0 = 0 ∧
        IsMinOn f_T Set.univ 0 ∧
        (∀ t ω, g t ω = gradF_T (invSqrtSgdIter lam τ 0 g t ω) + ξ t ω) ∧
        (∀ t ω, |ξ t ω| = σ / 2) ∧
        IsUnbiasedOracle P (oracleFiltration g hg) gradF_T (invSqrtSgdIter lam τ 0 g) g ∧
        IsSubGaussianNoise P (oracleFiltration g hg) σ gradF_T (invSqrtSgdIter lam τ 0 g) g ∧
        (logLowerConst ^ 2 / 64) * lam * σ ^ 2 * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, f_T (avgIter (invSqrtSgdIter lam τ 0 g) T ω) - f_T 0 ∂P := by
  obtain ⟨T₀, hT₀⟩ := invSqrtSgdRademacher_obj_lowerBound hL hσ hlam hτ
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rcases hT₀ T hT with ⟨ha_pos, hbound⟩
  let γ := σ / 2
  let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
  rcases invSqrtSgdRademacher_oracle_props L a γ lam τ σ hL ha_pos.le hσ rfl with ⟨hunb, hsg⟩
  exact ⟨ℕ → Bool, inferInstance, rademacherProb, inferInstance,
    logLowerObj L a, logLowerObjDeriv L a,
    invSqrtSgdRademacherOracle L a γ lam τ, rademacherNoise γ,
    measurable_invSqrtSgdRademacherOracle L a γ lam τ hL ha_pos.le,
    convexOn_logLowerObj hL ha_pos.le, hasLipschitzGrad_logLowerObj hL ha_pos.le,
    logLowerObj_zero L a, isMinOn_logLowerObj_zero hL ha_pos.le,
    fun t ω ↦ by
      dsimp only [invSqrtSgdRademacherOracle]; rw [invSqrtSgdRademacherIter_eq_invSqrtSgdIter],
    fun t ω ↦ rademacherNoise_abs (by positivity) t ω, hunb, hsg, hbound⟩

/-- **Remark `rem:sgd-consequence` on `EuclideanSpace ℝ (Fin 1)` (`eq:sgd-lower`)**:
lifted version of `rem_sgd_consequence` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem rem_sgd_consequence_finOne {L σ lam τ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hlam : 0 < lam)
    (hτ : 0 < τ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (f_T : EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradF_T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (g ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (hg : ∀ t, Measurable (g t)),
        ConvexOn ℝ Set.univ f_T ∧
        TauCeti.HasLipschitzGrad L f_T gradF_T ∧
        f_T 0 = 0 ∧
        IsMinOn f_T Set.univ 0 ∧
        (∀ t ω, g t ω = gradF_T (invSqrtSgdIter lam τ 0 g t ω) + ξ t ω) ∧
        (∀ t ω, ‖ξ t ω‖ = σ / 2) ∧
        IsUnbiasedOracle P (oracleFiltration g hg) gradF_T (invSqrtSgdIter lam τ 0 g) g ∧
        IsSubGaussianNoise P (oracleFiltration g hg) σ gradF_T (invSqrtSgdIter lam τ 0 g) g ∧
        (logLowerConst ^ 2 / 64) * lam * σ ^ 2 * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) ≤
          ∫ ω, f_T (avgIter (invSqrtSgdIter lam τ 0 g) T ω) - f_T 0 ∂P := by
  obtain ⟨T₀, hT₀⟩ := invSqrtSgdRademacher_obj_lowerBound hL hσ hlam hτ
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rcases hT₀ T hT with ⟨ha_pos, hbound⟩
  let γ := σ / 2
  let a := (logLowerConst / 8) * γ * Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
  let g₁ := invSqrtSgdRademacherOracleFinOne L a γ lam τ
  let ξ₁ : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ rademacherNoise γ t ω
  have hg₀ := measurable_invSqrtSgdRademacherOracle L a γ lam τ hL ha_pos.le
  have hg₁ : ∀ t, Measurable (g₁ t) := fun t ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (Measurable.of_eval fun _ ↦ hg₀ t)
  have hx0_eq : ∀ t ω, invSqrtSgdIter lam τ (0 : EuclideanSpace ℝ (Fin 1)) g₁ t ω 0 =
      invSqrtSgdIter lam τ (0 : ℝ) (invSqrtSgdRademacherOracle L a γ lam τ) t ω := fun t ω ↦ by
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [invSqrtSgdIter_succ, invSqrtSgdIter_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, ih]; rfl
  rcases invSqrtSgdRademacher_oracle_props L a γ lam τ σ hL ha_pos.le hσ rfl with ⟨hunb₀, hsg₀⟩
  rcases lift_finOne_oracle_props hL ha_pos.le hg₀ hx0_eq hunb₀ hsg₀ with ⟨hunb₁, hsg₁, hobj_eq⟩
  exact ⟨ℕ → Bool, inferInstance, rademacherProb, inferInstance,
    logLowerObjFinOne L a, logLowerObjGradFinOne L a, g₁, ξ₁, hg₁,
    convexOn_logLowerObjFinOne hL ha_pos.le, hasLipschitzGrad_logLowerObjFinOne hL ha_pos.le,
    logLowerObjFinOne_zero L a, isMinOn_logLowerObjFinOne_zero hL ha_pos.le,
    fun t ω ↦ by
      ext i; fin_cases i
      rw [logLowerObjGradFinOne_def]
      simp only [g₁, ξ₁, invSqrtSgdRademacherOracleFinOne, invSqrtSgdRademacherOracle,
        PiLp.add_apply, WithLp.ofLp_toLp, hx0_eq t ω]
      rw [invSqrtSgdRademacherIter_eq_invSqrtSgdIter],
    fun t ω ↦ by
      rw [PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        ξ₁, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact rademacherNoise_abs (by positivity) t ω,
    hunb₁, hsg₁, (hobj_eq T).trans_ge hbound⟩

end InvSqrtSgdLowerBound

/-! ### Constant-stepsize SGD finite-horizon upper bound (`rem:sgd-schedule`) -/

section ConstStepSgdUpperBound

/-- Constant-stepsize SGD iterate sequence `x 0 = x₁` and `x (t + 1) = x t - α • g t`
(`rem:sgd-schedule`, `eq:sgd-fixed-horizon`). -/
def constStepSgdIter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) (x₁ : E)
    (g : ℕ → Ω → E) : ℕ → Ω → E
  | 0, _ => x₁
  | t + 1, ω => constStepSgdIter α x₁ g t ω - α • g t ω

@[simp, grind =]
theorem constStepSgdIter_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (x₁ : E) (g : ℕ → Ω → E) (ω : Ω) :
    constStepSgdIter α x₁ g 0 ω = x₁ := rfl

@[simp, grind =]
theorem constStepSgdIter_succ {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (x₁ : E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    constStepSgdIter α x₁ g (t + 1) ω = constStepSgdIter α x₁ g t ω - α • g t ω := rfl

private lemma stronglyMeasurable_constStepSgdIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ mΩ} {α : ℝ} {x₁ : E}
    {g : ℕ → Ω → E} (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (constStepSgdIter α x₁ g t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub ((hg k).const_smul α)

private lemma memLp_constStepSgdIter_sub {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L σ α : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hbv : HasBoundedVarianceNoise P ℱ σ gradF (constStepSgdIter α x₁ g) g) (t : ℕ) :
    MemLp (fun ω ↦ constStepSgdIter α x₁ g t ω - xStar) 2 P := by
  induction t with
  | zero => exact memLp_const (x₁ - xStar)
  | succ k ih =>
    have hgrad_sm : StronglyMeasurable (fun ω ↦ gradF (constStepSgdIter α x₁ g k ω)) :=
      hf_smooth.continuous_grad.comp_stronglyMeasurable
        ((stronglyMeasurable_constStepSgdIter hg k).mono (ℱ.le k))
    have hgrad_L2 : MemLp (fun ω ↦ gradF (constStepSgdIter α x₁ g k ω)) 2 P := by
      refine ih.of_le_mul hgrad_sm.aestronglyMeasurable (c := L) (Eventually.of_forall fun ω ↦ ?_)
      rw [← sub_zero (gradF (constStepSgdIter α x₁ g k ω)), ← hf_smooth.grad_eq_zero_of_isMin hmin]
      exact hf_smooth.lipschitz _ _
    have hxi_L2 := (memLp_two_iff_integrable_sq_norm
      (((hg k).mono (ℱ.le (k + 1))).sub hgrad_sm).aestronglyMeasurable).mpr (hbv.2.1 k)
    have hg_L2 : MemLp (g k) 2 P := by
      rw [show g k = (fun ω ↦ gradF (constStepSgdIter α x₁ g k ω)) +
        fun ω ↦ g k ω - gradF (constStepSgdIter α x₁ g k ω) by ext ω; simp]
      exact hgrad_L2.add hxi_L2
    rw [show (fun ω ↦ constStepSgdIter α x₁ g (k + 1) ω - xStar) =
      (fun ω ↦ constStepSgdIter α x₁ g k ω - xStar) - α • g k by
        ext ω; simp only [Pi.sub_apply, Pi.smul_apply, constStepSgdIter_succ]; abel]
    exact ih.sub (hg_L2.const_smul α)

/-- **Remark `rem:sgd-schedule` (Constant-stepsize SGD finite-horizon upper bound,
`eq:sgd-fixed-horizon`)**:
On any real Hilbert space `E`, for any convex `L`-smooth function `f` (`0 < L`) with global
minimizer `xStar`, constant stepsize `0 < α ≤ 1 / (2 L)`, horizon `1 ≤ T`, and adapted oracle `g`
satisfying `IsUnbiasedOracle` and `HasBoundedVarianceNoise`, the uniform iterate average
`\bar x_T` satisfies
`𝔼[f(\bar x_T) - f(xStar)] ≤ ‖x₁ - xStar‖² / (α T) + α σ²`. -/
theorem constStepSgd_fixedHorizon_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L σ α : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (2 * L))
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (constStepSgdIter α x₁ g) g)
    (hbv : HasBoundedVarianceNoise P ℱ σ gradF (constStepSgdIter α x₁ g) g)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (constStepSgdIter α x₁ g) T ω) - f xStar ∂P ≤
      ‖x₁ - xStar‖ ^ 2 / (α * (T : ℝ)) + α * σ ^ 2 := by
  let x := constStepSgdIter α x₁ g
  let z : ℕ → Ω → E := fun t ω ↦ x t ω - xStar
  have hz_L2 : ∀ t, MemLp (z t) 2 P := memLp_constStepSgdIter_sub hf_smooth hmin hg hbv
  have hz_sq_int : ∀ t, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P := fun t ↦
    (hz_L2 t).integrable_norm_pow (by norm_num)
  have hsub_int : ∀ t, Integrable (fun ω ↦ f (x t ω) - f xStar) P := fun t ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ f (x t ω) - f xStar) :=
      (hf_smooth.continuous.comp_stronglyMeasurable
        ((stronglyMeasurable_constStepSgdIter hg t).mono (ℱ.le t))).sub stronglyMeasurable_const
    refine ((hz_sq_int t).const_mul (L / 2)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ (x t ω))))]
    exact hf_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (x t ω)
  have hstep : ∀ t,
      ∫ ω, ‖z (t + 1) ω‖ ^ 2 ∂P + α * ∫ ω, (f (x t ω) - f xStar) ∂P ≤
        ∫ ω, ‖z t ω‖ ^ 2 ∂P + α ^ 2 * σ ^ 2 := by
    intro t
    let grad_t : Ω → E := fun ω ↦ gradF (x t ω)
    let ξ_t : Ω → E := fun ω ↦ g t ω - grad_t ω
    let u_t : Ω → E := fun ω ↦ z t ω - α • grad_t ω
    have hgrad_sm : StronglyMeasurable[ℱ t] grad_t :=
      hf_smooth.continuous_grad.comp_stronglyMeasurable (stronglyMeasurable_constStepSgdIter hg t)
    have hgrad_L2 : MemLp grad_t 2 P := by
      refine (hz_L2 t).of_le_mul (hgrad_sm.mono (ℱ.le t)).aestronglyMeasurable (c := L)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [show grad_t ω = gradF (x t ω) - gradF xStar by
        rw [hf_smooth.grad_eq_zero_of_isMin hmin, sub_zero]]
      exact hf_smooth.lipschitz (x t ω) xStar
    have hu_sm : StronglyMeasurable[ℱ t] u_t :=
      ((stronglyMeasurable_constStepSgdIter hg t).sub stronglyMeasurable_const).sub
        (hgrad_sm.const_smul α)
    have hu_sq_int : Integrable (fun ω ↦ ‖u_t ω‖ ^ 2) P :=
      ((hz_L2 t).sub (hgrad_L2.const_smul α)).integrable_norm_pow (by norm_num)
    have hξ_int : Integrable ξ_t P := (hunb.1 t).sub (hunb.2.1 t)
    have hinner_int : Integrable (fun ω ↦ ⟪u_t ω, ξ_t ω⟫) P := by
      refine (hu_sq_int.add (hbv.2.1 t)).mono'
        ((hu_sm.mono (ℱ.le t)).aestronglyMeasurable.inner hξ_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (u_t ω) (ξ_t ω)
      nlinarith [sq_nonneg (‖u_t ω‖ - ‖ξ_t ω‖)]
    have hcross0 : ∫ ω, ⟪u_t ω, ξ_t ω⟫ ∂P = 0 := by
      have hpull : P[fun ω ↦ ⟪u_t ω, ξ_t ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪u_t ω, P[ξ_t | ℱ t] ω⟫ :=
        condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_sm hinner_int hξ_int
      have hgrad_ce := condExp_of_stronglyMeasurable (ℱ.le t) hgrad_sm (hunb.2.1 t)
      have hξ_ce : P[ξ_t | ℱ t] =ᵐ[P] 0 := by
        filter_upwards [condExp_sub (hunb.1 t) (hunb.2.1 t) (ℱ t), hunb.2.2 t] with ω hsub hu
        change P[g t - grad_t | ℱ t] ω = 0
        rw [hsub, Pi.sub_apply, hgrad_ce, hu, sub_self]
      have hcongr : P[fun ω ↦ ⟪u_t ω, ξ_t ω⟫ | ℱ t] =ᵐ[P] 0 := by
        filter_upwards [hpull, hξ_ce] with ω hp hz
        rw [hp, hz, Pi.zero_apply, inner_zero_right]; rfl
      rw [← integral_condExp (ℱ.le t)]
      exact (integral_congr_ae hcongr).trans (integral_zero _ _)
    have hexp : ∀ ω, ‖z (t + 1) ω‖ ^ 2 =
        (‖u_t ω‖ ^ 2 - 2 * α * ⟪u_t ω, ξ_t ω⟫) + α ^ 2 * ‖ξ_t ω‖ ^ 2 := fun ω ↦ by
      rw [show z (t + 1) ω = u_t ω - α • ξ_t ω by
          dsimp only [z, u_t, ξ_t, grad_t, x]; rw [constStepSgdIter_succ, smul_sub]; abel,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]; ring
    have hu_det : ∀ ω, ‖u_t ω‖ ^ 2 + α * (f (x t ω) - f xStar) ≤ ‖z t ω‖ ^ 2 := fun ω ↦ by
      have hu_exp : ‖u_t ω‖ ^ 2 =
          ‖z t ω‖ ^ 2 - 2 * α * ⟪grad_t ω, z t ω⟫ + α ^ 2 * ‖grad_t ω‖ ^ 2 := by
        dsimp only [u_t]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
          real_inner_comm (z t ω) (grad_t ω), mul_pow, sq_abs]; ring
      have hconv_pt := hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt (x t ω)) xStar
      rw [show xStar - x t ω = -z t ω by dsimp only [z]; abel, inner_neg_right] at hconv_pt
      have hself_pt := hf_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (x t ω)
      have hΔ_nn : 0 ≤ f (x t ω) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ (x t ω)))
      have h2Lα : 2 * L * α ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hα_le; linarith
      have hquad_coeff : 2 * α ^ 2 * L ≤ α := by nlinarith
      have hmul_self : α ^ 2 * ‖grad_t ω‖ ^ 2 ≤ α ^ 2 * (2 * L * (f (x t ω) - f xStar)) :=
        mul_le_mul_of_nonneg_left hself_pt (sq_nonneg α)
      nlinarith
    have hvar_le : ∫ ω, ‖ξ_t ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
      rw [← integral_condExp (ℱ.le t)]
      simpa using integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hbv.2.2 t)
    have hz_succ_int : ∫ ω, ‖z (t + 1) ω‖ ^ 2 ∂P =
        ∫ ω, ‖u_t ω‖ ^ 2 ∂P + α ^ 2 * ∫ ω, ‖ξ_t ω‖ ^ 2 ∂P := by
      simp_rw [hexp]
      rw [integral_add (f := fun ω ↦ ‖u_t ω‖ ^ 2 - 2 * α * ⟪u_t ω, ξ_t ω⟫)
          (g := fun ω ↦ α ^ 2 * ‖ξ_t ω‖ ^ 2)
          (hu_sq_int.sub (hinner_int.const_mul (2 * α))) ((hbv.2.1 t).const_mul (α ^ 2)),
        integral_sub (f := fun ω ↦ ‖u_t ω‖ ^ 2) (g := fun ω ↦ 2 * α * ⟪u_t ω, ξ_t ω⟫)
          hu_sq_int (hinner_int.const_mul (2 * α)),
        integral_const_mul, integral_const_mul, hcross0]; ring
    have hu_int_le : ∫ ω, ‖u_t ω‖ ^ 2 ∂P + α * ∫ ω, (f (x t ω) - f xStar) ∂P ≤
        ∫ ω, ‖z t ω‖ ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_add hu_sq_int ((hsub_int t).const_mul α)]
      exact integral_mono (hu_sq_int.add ((hsub_int t).const_mul α)) (hz_sq_int t) hu_det
    nlinarith [mul_le_mul_of_nonneg_left hvar_le (sq_nonneg α)]
  have htelescoping : ∀ M : ℕ,
      ∫ ω, ‖z M ω‖ ^ 2 ∂P + α * ∑ t ∈ Finset.range M, ∫ ω, (f (x t ω) - f xStar) ∂P ≤
        ‖x₁ - xStar‖ ^ 2 + (M : ℝ) * α ^ 2 * σ ^ 2 := fun M ↦ by
    induction M with
    | zero => simp [z, x]
    | succ k ih =>
      have hk := hstep k; rw [Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one]; linarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hjensen : ∀ ω, f (avgIter x T ω) - f xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t ω) - f xStar) := fun ω ↦ by
    have hconv_sum := hf_conv.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun t ↦ x t ω) (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_range, mul_inv_cancel₀ hTpos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    rw [show ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • x t ω = avgIter x T ω by
      rw [avgIter_def, ← Finset.smul_sum]] at hconv_sum
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv_sum
    have hsum_sub :
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t ω) - f xStar) =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (x t ω) - f xStar := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      congr 1; field_simp [hTpos.ne']
    linarith
  have hsum_props : ∀ M : ℕ,
      Integrable (fun ω ↦ ∑ t ∈ Finset.range M, (f (x t ω) - f xStar)) P ∧
        ∫ ω, (∑ t ∈ Finset.range M, (f (x t ω) - f xStar)) ∂P =
          ∑ t ∈ Finset.range M, ∫ ω, (f (x t ω) - f xStar) ∂P := fun M ↦ by
    induction M with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ⟨ih.1.add (hsub_int k), by rw [integral_add ih.1 (hsub_int k), ih.2]⟩
  have havg_int : Integrable (fun ω ↦ f (avgIter x T ω) - f xStar) P := by
    have hsm : StronglyMeasurable (fun ω ↦ f (avgIter x T ω) - f xStar) :=
      (hf_smooth.continuous.comp_stronglyMeasurable
        ((stronglyMeasurable_avgIter
          (stronglyMeasurable_constStepSgdIter hg) T).mono (ℱ.le T))).sub stronglyMeasurable_const
    refine ((hsum_props T).1.const_mul (T : ℝ)⁻¹).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ (avgIter x T ω))))]
    exact hjensen ω
  have havg_le : ∫ ω, f (avgIter x T ω) - f xStar ∂P ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (x t ω) - f xStar) ∂P :=
    (integral_mono havg_int ((hsum_props T).1.const_mul _) hjensen).trans_eq
      (by rw [integral_const_mul, (hsum_props T).2])
  have hαT_pos : 0 < α * (T : ℝ) := mul_pos hα_pos hTpos
  rw [← sub_le_iff_le_add, le_div_iff₀ hαT_pos]
  have hmul_le := (mul_le_mul_of_nonneg_right havg_le hαT_pos.le).trans_eq
    (by field_simp [hTpos.ne'] :
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (x t ω) - f xStar) ∂P) * (α * (T : ℝ)) =
        α * ∑ t ∈ Finset.range T, ∫ ω, (f (x t ω) - f xStar) ∂P)
  have hzT_nn : 0 ≤ ∫ ω, ‖z T ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  linarith [htelescoping T,
    show α * σ ^ 2 * (α * (T : ℝ)) = (T : ℝ) * α ^ 2 * σ ^ 2 by ring]

/-- **Remark `rem:sgd-schedule` (`O(T^{-1/2})` horizon-tuned constant-stepsize SGD corollary)**:
Choosing `α = min (1 / (2 L)) (c / √T)` (`0 < c`, `1 ≤ T`) in `constStepSgd_fixedHorizon_bound`
yields the explicit `O(T^{-1/2})` expected average suboptimality bound. -/
theorem constStepSgd_sqrtHorizon_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L σ c : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hc : 0 < c) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar)
    {T : ℕ} (hT : 1 ≤ T)
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF
      (constStepSgdIter (min (1 / (2 * L)) (c / Real.sqrt (T : ℝ))) x₁ g) g)
    (hbv : HasBoundedVarianceNoise P ℱ σ gradF
      (constStepSgdIter (min (1 / (2 * L)) (c / Real.sqrt (T : ℝ))) x₁ g) g) :
    ∫ ω, f (avgIter (constStepSgdIter (min (1 / (2 * L)) (c / Real.sqrt (T : ℝ))) x₁ g) T ω) -
        f xStar ∂P ≤
      (2 * L * ‖x₁ - xStar‖ ^ 2 + ‖x₁ - xStar‖ ^ 2 / c + c * σ ^ 2) / Real.sqrt (T : ℝ) := by
  set α := min (1 / (2 * L)) (c / Real.sqrt (T : ℝ))
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hbase := constStepSgd_fixedHorizon_bound hL hf_conv hf_smooth hmin
    (lt_min (by positivity) (by positivity)) (min_le_left _ _) hg hunb hbv hT
  have hT1_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_le_T : Real.sqrt (T : ℝ) ≤ (T : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hTpos.le)
  have hinv_α : 1 / (α * (T : ℝ)) ≤ (2 * L + 1 / c) / Real.sqrt (T : ℝ) := by
    rcases le_total (1 / (2 * L)) (c / Real.sqrt (T : ℝ)) with hle | hle
    · dsimp only [α]
      rw [min_eq_left hle, show 1 / ((1 / (2 * L)) * (T : ℝ)) = 2 * L / (T : ℝ) by
        field_simp [hL.ne', hTpos.ne']]
      exact (div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_T).trans
        (div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / c by positivity]) hsqrt_pos.le)
    · dsimp only [α]; rw [min_eq_right hle]
      have h1 : 1 / ((c / Real.sqrt (T : ℝ)) * (T : ℝ)) = (1 / c) / Real.sqrt (T : ℝ) := by
        conv_lhs => enter [2, 2]; rw [← Real.sq_sqrt hTpos.le]
        field_simp [hc.ne', hsqrt_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) < 2 * L by positivity]) hsqrt_pos.le
  have hfirst : ‖x₁ - xStar‖ ^ 2 / (α * (T : ℝ)) ≤
      (2 * L * ‖x₁ - xStar‖ ^ 2 + ‖x₁ - xStar‖ ^ 2 / c) / Real.sqrt (T : ℝ) :=
    (show ‖x₁ - xStar‖ ^ 2 / (α * (T : ℝ)) =
        ‖x₁ - xStar‖ ^ 2 * (1 / (α * (T : ℝ))) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hinv_α (sq_nonneg _)).trans_eq (by ring))
  have hsecond : α * σ ^ 2 ≤ (c * σ ^ 2) / Real.sqrt (T : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg σ)).trans_eq (by ring)
  linarith [show (2 * L * ‖x₁ - xStar‖ ^ 2 + ‖x₁ - xStar‖ ^ 2 / c) / Real.sqrt (T : ℝ) +
      (c * σ ^ 2) / Real.sqrt (T : ℝ) =
    (2 * L * ‖x₁ - xStar‖ ^ 2 + ‖x₁ - xStar‖ ^ 2 / c + c * σ ^ 2) / Real.sqrt (T : ℝ) by ring]

end ConstStepSgdUpperBound

end Papers.arxiv_2609_32729

end
