module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.Defs
public import Papers.arxiv_2604_22946.AwarenessDefs
public import Papers.arxiv_2604_22946.AwarenessCharacterization
public import Papers.arxiv_2604_22946.AwarenessBangBang

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Population-Awareness Single-Agent Best-Response Bang-Bang Structure and Joint Witnesses

Unconditional fixed-environment `(Z, P_I)` single-agent HJB backward ODE existence, verification,
unique at-most-one-jump bang-bang best-response vaccination characterization, and monotonicity of
the best-response vaccination jump time in the awareness intensity `θ ∈ [0, 1]` (in particular
comparing the population-awareness model `θ = 1` against the baseline model `θ = 0`), together
with concrete non-degenerate joint witnesses inhabiting `ModelRegularity`, `IsAwareShortTime`,
`IsClampedAwareFBODESolution`, `IsAwareFBODESolution`, interior-jump `IsAwareMFNE`, and the
Section 4.1 single-population benchmark.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Single-agent best-response bang-bang existence and jump-time comparison**:
  `existsUnique_bestResponse_jump_time`, `aware_best_response_jump_time_mono`,
  `aware_best_response_jump_time_ge_baseline`.
- **Concrete non-degenerate joint awareness witnesses**:
  `awareWitnessSIR`, `awareWitnessCoeffs`, `awareWitnessP`, `awareWitnessU`,
  `modelRegularity_awareWitnessSIR`, `isAwareShortTime_awareWitness`,
  `isClampedAwareFBODESolution_awareWitness`, `isAwareFBODESolution_awareWitness`,
  `awareWitness_bang_bang_mfne`, `tableOne_aware_best_response_jump_time_ge_baseline`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Theorem 3.2 Part (ii) (`\label{thm:aware_bang_bang}`, lines 559–562 and Appendix lines
  1147–1165): `existsUnique_bestResponse_jump_time`, `aware_best_response_jump_time_mono`,
  `aware_best_response_jump_time_ge_baseline`.
- Section 3 & Section 4.1: joint non-vacuity witnesses
  `awareWitness_bang_bang_mfne` and `tableOne_aware_best_response_jump_time_ge_baseline`.

## Formalization Notes

None (see `AwarenessBangBang.lean` and `README.md#formalization-notes` for the `[0, 1]` clamping
analysis of
Theorem 3.1).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Private Helpers -/

section PrivateHelpers

private noncomputable def constEpidemicControl (T : ℝ) : EpidemicControl T :=
  EpidemicControl.ofContinuous (fun _ _ ↦ 1) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ 0) continuousOn_const
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_abs_self (x - y), le_max_left y 0])
        (by linarith [abs_nonneg (x - y), le_max_right y 0])),
      sub_le_iff_le_add.mpr (max_le (by linarith [neg_le_abs (x - y), le_max_left x 0])
        (by linarith [abs_nonneg (x - y), le_max_right x 0]))⟩

end PrivateHelpers

/-! ### Single-Agent Backward HJB ODE Solution and Verification -/

section SingleAgentHJB

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def entryMatCLM (e₀ e : EpidemicState) : Matrix EpidemicState EpidemicState ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M e₀ e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply e₀ e }

private noncomputable def brValI {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  ∫ s in t..G.horizon, Real.exp (-G.recoveryRate k * (s - t)) *
    (G.infectionCost k + θ * A.infectedWeight k * P_I s)

private lemma brValI_eq_exp_mul {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t : ℝ) :
    brValI G A k P_I θ t = Real.exp (G.recoveryRate k * t) *
      ∫ s in t..G.horizon, Real.exp (-G.recoveryRate k * s) *
        (G.infectionCost k + θ * A.infectedWeight k * P_I s) := by
  dsimp only [brValI]; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma brValI_terminal {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ : ℝ) : brValI G A k P_I θ G.horizon = 0 := by
  simp [brValI]

private lemma brValI_ac_and_deriv {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ) :
    AbsolutelyContinuousOnInterval (brValI G A k P_I θ) 0 G.horizon ∧
    ContinuousOn (brValI G A k P_I θ) (Set.Icc (0 : ℝ) G.horizon) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) G.horizon, HasDerivAt (brValI G A k P_I θ)
      (G.recoveryRate k * brValI G A k P_I θ t - G.infectionCost k -
        θ * A.infectedWeight k * P_I t) t := by
  set γ := G.recoveryRate k; have hT := G.horizon_pos.le
  let g : ℝ → ℝ := fun s ↦ Real.exp (-γ * s) * (G.infectionCost k + θ * A.infectedWeight k * P_I s)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) G.horizon) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.add (continuousOn_const.mul hP_cont))
  have hg_int : IntervalIntegrable g volume 0 G.horizon := hg_cont.intervalIntegrable_of_Icc hT
  let J : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..G.horizon, g s) - ∫ s in (0 : ℝ)..t, g s
  have hJ_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∫ s in t..G.horizon, g s = J t := fun t ht ↦ by
    have ht_u : t ∈ Set.uIcc (0 : ℝ) G.horizon := Set.uIcc_of_le hT ▸ ht
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht_u))
      (hg_int.mono_set (Set.uIcc_subset_uIcc ht_u right_mem_uIcc))]
  have hac : AbsolutelyContinuousOnInterval (brValI G A k P_I θ) 0 G.horizon :=
    ((((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval).mul
      (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (hg_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc))).congr
      fun t ht ↦ by rw [brValI_eq_exp_mul, hJ_eq t (Set.uIcc_of_le hT ▸ ht)]; rfl
  refine ⟨hac, by simpa only [uIcc_of_le hT] using hac.continuousOn, fun t ht ↦ ?_⟩
  have ht_Icc := Set.Ioo_subset_Icc_self ht
  have hd_J := (intervalIntegral.integral_hasDerivAt_right
      (hg_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht_Icc)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self) t ht)
      (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_sub (∫ s in (0 : ℝ)..G.horizon, g s)
  have hd_exp : HasDerivAt (fun r ↦ Real.exp (γ * r)) (γ * Real.exp (γ * t)) t := by
    simpa only [mul_comm (Real.exp (γ * t)) γ] using
      ((hasDerivAt_id' t).const_mul γ |>.congr_deriv (mul_one _)).exp
  have heq_ev : (fun r ↦ Real.exp (γ * r) * J r) =ᶠ[𝓝 t] brValI G A k P_I θ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [brValI_eq_exp_mul, hJ_eq r (Set.Ioo_subset_Icc_self hr)]
  refine ((hd_exp.mul hd_J).congr_of_eventuallyEq heq_ev.symm).congr_deriv ?_
  rw [brValI_eq_exp_mul, hJ_eq t ht_Icc]
  have hcancel : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
    rw [← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero]
  rw [show γ * Real.exp (γ * t) * J t + Real.exp (γ * t) * -g t =
      γ * (Real.exp (γ * t) * J t) - (Real.exp (γ * t) * Real.exp (-γ * t)) *
        (G.infectionCost k + θ * A.infectedWeight k * P_I t) by dsimp only [g]; ring, hcancel]
  ring

private lemma brValI_upper {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    G.recoveryRate k * brValI G A k P_I θ t ≤
      (G.infectionCost k + A.infectedWeight k) *
        (1 - Real.exp (-G.recoveryRate k * G.horizon)) := by
  set γ := G.recoveryRate k; have hγ : 0 < γ := G.recoveryRate_pos k
  have hsub := Set.Icc_subset_Icc_left ht.1 (b := G.horizon)
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-γ * (s - t))) (Set.Icc t G.horizon) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn
  have hmono : brValI G A k P_I θ t ≤
      ∫ s in t..G.horizon, Real.exp (-γ * (s - t)) * (G.infectionCost k + A.infectedWeight k) :=
    intervalIntegral.integral_mono_on ht.2
      ((hexp_cont.mul (continuousOn_const.add (continuousOn_const.mul (hP_cont.mono hsub))))
        |>.intervalIntegrable_of_Icc ht.2)
      ((hexp_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht.2) fun s hs ↦ by
        have hP := hP_mem s (hsub hs)
        have hθP : θ * P_I s ≤ 1 := by nlinarith [hθ.1, hθ.2, hP.1, hP.2]
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (by rw [mul_right_comm]; exact mul_le_of_le_one_left (A.infectedWeight_pos k).le hθP) _)
          (Real.exp_pos _).le
  have hftc : (∫ s in t..G.horizon, Real.exp (-γ * (s - t))) =
      (1 - Real.exp (-γ * (G.horizon - t))) / γ := by
    have hd : ∀ s ∈ Set.uIcc t G.horizon, HasDerivAt
        (fun r : ℝ ↦ -(Real.exp (-γ * (r - t)) / γ)) (Real.exp (-γ * (s - t))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -γ * (r - t)) (-γ) s := by
        convert ((hasDerivAt_id' s).sub_const t).const_mul (-γ) using 1; ring
      convert (hlin.exp.div_const γ).neg using 1; field_simp [hγ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hexp_cont.intervalIntegrable_of_Icc ht.2), sub_self, mul_zero, Real.exp_zero]; ring
  have hmul : γ * brValI G A k P_I θ t ≤
      (G.infectionCost k + A.infectedWeight k) * (1 - Real.exp (-γ * (G.horizon - t))) :=
    (mul_le_mul_of_nonneg_left hmono hγ.le).trans_eq (by
      rw [intervalIntegral.integral_mul_const, hftc]; field_simp [hγ.ne'])
  have hexp_le : Real.exp (-γ * G.horizon) ≤ Real.exp (-γ * (G.horizon - t)) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1, hγ])
  exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith)
    (add_pos (G.infectionCost_pos k) (A.infectedWeight_pos k)).le)

private noncomputable def brOptAlpha {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (θ t y : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (G.guideline k .S t +
    G.transmissionRate k * Z k t * (y - brValI G A k P_I θ t) / (2 * G.socialCost k)) : ℝ)

private noncomputable def brHjbRHS {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (θ t y : ℝ) : ℝ :=
  let α := brOptAlpha G A k Z P_I θ t y
  G.transmissionRate k * α * Z k t * (y - brValI G A k P_I θ t) +
    max (G.vaccineEfficacy k * y - G.vaccineCost k) 0 -
    G.socialCost k * (G.guideline k .S t - α) ^ 2 -
    θ * A.susceptibleWeight k * P_I t

private lemma brOptAlpha_min {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (θ t y : ℝ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    G.socialCost k * (G.guideline k .S t - brOptAlpha G A k Z P_I θ t y) ^ 2 +
        G.transmissionRate k * brOptAlpha G A k Z P_I θ t y * Z k t *
          (brValI G A k P_I θ t - y) ≤
      G.socialCost k * (G.guideline k .S t - a) ^ 2 +
        G.transmissionRate k * a * Z k t * (brValI G A k P_I θ t - y) := by
  let u₀ : Fin K → EpidemicState → ℝ → ℝ := fun _ e _ ↦
    match e with | .S => y | .I => brValI G A k P_I θ t | .R => 0
  have hgap := clampedAware_hamiltonianS_gap_nonneg G k Z u₀ (s := t) ha (optVac_mem_Icc G k u₀ t)
  rw [sub_self, mul_zero, add_zero] at hgap
  have hα : clampedOptAlpha G k Z u₀ t = brOptAlpha G A k Z P_I θ t y := rfl
  rw [hα] at hgap; linarith

private lemma brHjbRHS_comp_continuousOn {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) G.horizon)) :
    ContinuousOn (fun t ↦ brHjbRHS G A k Z P_I θ t (y t)) (Set.Icc (0 : ℝ) G.horizon) := by
  have huI_cont := (brValI_ac_and_deriv G A k hP_cont θ).2.1
  have hα_cont : ContinuousOn (fun t ↦ brOptAlpha G A k Z P_I θ t (y t))
      (Set.Icc (0 : ℝ) G.horizon) :=
    (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn
      ((G.guideline_continuousOn k .S).add
        (((continuousOn_const.mul hZ_cont).mul (hy_cont.sub huI_cont)).div_const _))
  exact (((((continuousOn_const.mul hα_cont).mul hZ_cont).mul (hy_cont.sub huI_cont)).add
      ((continuous_id.max continuous_const).comp_continuousOn
        ((continuousOn_const.mul hy_cont).sub continuousOn_const))).sub
    (continuousOn_const.mul (((G.guideline_continuousOn k .S).sub hα_cont).pow 2))).sub
    (continuousOn_const.mul hP_cont)

private lemma isCaratheodoryLipschitzOn_brHjbRHS {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ) :
    ODE.IsCaratheodoryLipschitzOn (brHjbRHS G A k Z P_I θ) 0 G.horizon
      (fun t ↦ G.transmissionRate k * Z k t + G.vaccineEfficacy k) := by
  have hRHS_cont (y : ℝ) :=
    brHjbRHS_comp_continuousOn G A k hZ_cont hP_cont θ (y := fun _ ↦ y) continuousOn_const
  refine ⟨G.horizon_pos.le,
    ((continuousOn_const.mul hZ_cont).add continuousOn_const).integrableOn_Icc,
    ?_, fun y ↦ (hRHS_cont y).aestronglyMeasurable measurableSet_Icc,
    (hRHS_cont 0).integrableOn_Icc, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact add_nonneg (mul_nonneg (G.transmissionRate_pos k).le (hZ_nn t ht))
      (G.vaccineEfficacy_pos k).le
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y₁ y₂
    set uI := brValI G A k P_I θ t
    let h (y : ℝ) : ℝ :=
      G.socialCost k * (G.guideline k .S t - brOptAlpha G A k Z P_I θ t y) ^ 2 +
        G.transmissionRate k * brOptAlpha G A k Z P_I θ t y * Z k t * (uI - y)
    have hα_mem (y : ℝ) : brOptAlpha G A k Z P_I θ t y ∈ Set.Icc (0 : ℝ) 1 :=
      (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
    have hlip_side (a b : ℝ) : h a - h b ≤ G.transmissionRate k * Z k t * |a - b| := by
      have hmin := brOptAlpha_min G A k Z P_I θ t a (hα_mem b)
      have h1 : h a - h b ≤
          G.transmissionRate k * brOptAlpha G A k Z P_I θ t b * Z k t * (b - a) := by
        dsimp only [h]; linarith
      have hcoef_nn : 0 ≤ G.transmissionRate k * brOptAlpha G A k Z P_I θ t b * Z k t :=
        mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le (hα_mem b).1) (hZ_nn t ht)
      have hcoef_le : G.transmissionRate k * brOptAlpha G A k Z P_I θ t b * Z k t ≤
          G.transmissionRate k * Z k t := by
        rw [mul_right_comm]
        exact mul_le_of_le_one_right (mul_nonneg (G.transmissionRate_pos k).le (hZ_nn t ht))
          (hα_mem b).2
      have hba : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self (b - a)
      exact h1.trans ((mul_le_mul_of_nonneg_left hba hcoef_nn).trans
        (mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)))
    have hh_abs : |h y₂ - h y₁| ≤ G.transmissionRate k * Z k t * |y₁ - y₂| :=
      abs_sub_le_iff.mpr ⟨by rw [abs_sub_comm]; exact hlip_side y₂ y₁, hlip_side y₁ y₂⟩
    have hmax_abs : |max (G.vaccineEfficacy k * y₁ - G.vaccineCost k) 0 -
        max (G.vaccineEfficacy k * y₂ - G.vaccineCost k) 0| ≤
        G.vaccineEfficacy k * |y₁ - y₂| := by
      refine (abs_max_zero_sub_le _ _).trans_eq ?_
      rw [show (G.vaccineEfficacy k * y₁ - G.vaccineCost k) -
            (G.vaccineEfficacy k * y₂ - G.vaccineCost k) =
          G.vaccineEfficacy k * (y₁ - y₂) by ring,
        abs_mul, abs_of_pos (G.vaccineEfficacy_pos k)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hdiff : brHjbRHS G A k Z P_I θ t y₁ - brHjbRHS G A k Z P_I θ t y₂ =
        (h y₂ - h y₁) + (max (G.vaccineEfficacy k * y₁ - G.vaccineCost k) 0 -
          max (G.vaccineEfficacy k * y₂ - G.vaccineCost k) 0) := by
      dsimp only [brHjbRHS, h, uI]; ring
    rw [hdiff]; exact (abs_add_le _ _).trans (by linarith)

private noncomputable def brValS {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ) : ℝ → ℝ :=
  (isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ).backwardSol 0

private lemma brValS_hasDerivAt {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ) :
    ∀ t ∈ Set.Ioo (0 : ℝ) G.horizon,
      HasDerivAt (brValS G A k hZ_cont hZ_nn hP_cont θ)
        (brHjbRHS G A k Z P_I θ t (brValS G A k hZ_cont hZ_nn hP_cont θ t)) t := by
  have hT := G.horizon_pos.le
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ
  let F : ℝ → ℝ := fun s ↦ brHjbRHS G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s)
  have hF_cont := brHjbRHS_comp_continuousOn G A k hZ_cont hP_cont θ
    (hcar.continuousOn_backwardSol 0)
  have hF_int : IntervalIntegrable F volume 0 G.horizon := hF_cont.intervalIntegrable_of_Icc hT
  have hEq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      (∫ s in (0 : ℝ)..t, F s) - (∫ s in (0 : ℝ)..G.horizon, F s) =
        brValS G A k hZ_cont hZ_nn hP_cont θ t := fun t ht ↦ by
    have ht_u : t ∈ Set.uIcc (0 : ℝ) G.horizon := Set.uIcc_of_le hT ▸ ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht_u))
      (hF_int.mono_set (Set.uIcc_subset_uIcc ht_u right_mem_uIcc))
    have hback := hcar.backwardSol_eq_sub_intervalIntegral 0 t ht
    change brValS G A k hZ_cont hZ_nn hP_cont θ t = 0 - ∫ s in t..G.horizon, F s at hback
    linarith
  intro t ht
  have hd : HasDerivAt (fun r ↦ (∫ s in (0 : ℝ)..r, F s) - ∫ s in (0 : ℝ)..G.horizon, F s)
      (F t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (hF_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ Set.Ioo_subset_Icc_self ht)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hF_cont.mono Ioo_subset_Icc_self) t ht)
      (hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).sub_const _
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hEq r (Ioo_subset_Icc_self hr)).symm)

private noncomputable def brValVec {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ) :
    Fin K → EpidemicState → ℝ → ℝ :=
  fun _ e t ↦ match e with
    | .S => brValS G A k hZ_cont hZ_nn hP_cont θ t
    | .I => brValI G A k P_I θ t
    | .R => 0

private lemma brHjbRHS_eq_opt {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ s : ℝ) :
    let u := brValVec G A k hZ_cont hZ_nn hP_cont θ
    brHjbRHS G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s) =
      G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
        G.vaccineEfficacy k * optVac G k u s * u k .S s -
        G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
        G.vaccineCost k * optVac G k u s - θ * A.susceptibleWeight k * P_I s := by
  let u := brValVec G A k hZ_cont hZ_nn hP_cont θ
  have hα : brOptAlpha G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s) =
      clampedOptAlpha G k Z u s := rfl
  have hvac : max (G.vaccineEfficacy k * brValS G A k hZ_cont hZ_nn hP_cont θ s -
        G.vaccineCost k) 0 =
      G.vaccineEfficacy k * optVac G k u s * brValS G A k hZ_cont hZ_nn hP_cont θ s -
      G.vaccineCost k * optVac G k u s := by
    change _ = G.vaccineEfficacy k *
        (if G.vaccineCost k < G.vaccineEfficacy k * brValS G A k hZ_cont hZ_nn hP_cont θ s
          then 1 else 0) * brValS G A k hZ_cont hZ_nn hP_cont θ s -
      G.vaccineCost k *
        (if G.vaccineCost k < G.vaccineEfficacy k * brValS G A k hZ_cont hZ_nn hP_cont θ s
          then 1 else 0)
    split_ifs with hlt
    · rw [mul_one, mul_one, max_eq_left (sub_pos.mpr hlt).le]
    · rw [mul_zero, zero_mul, mul_zero, sub_self, max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
  dsimp only [brHjbRHS]; rw [hα, hvac]
  change _ = G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s *
      (brValS G A k hZ_cont hZ_nn hP_cont θ s - brValI G A k P_I θ s) +
    G.vaccineEfficacy k * optVac G k u s * brValS G A k hZ_cont hZ_nn hP_cont θ s -
    G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
    G.vaccineCost k * optVac G k u s - θ * A.susceptibleWeight k * P_I s
  ring

private lemma brValS_lt_brValI {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ∈ Set.Ico (0 : ℝ) G.horizon,
      brValS G A k hZ_cont hZ_nn hP_cont θ t < brValI G A k P_I θ t := by
  have hT := G.horizon_pos.le
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ
  have huI := brValI_ac_and_deriv G A k hP_cont θ
  have huS_deriv := brValS_hasDerivAt G A k hZ_cont hZ_nn hP_cont θ
  let u := brValVec G A k hZ_cont hZ_nn hP_cont θ
  set ε : ℝ := awareDelta G A k -
    (G.infectionCost k + A.infectedWeight k) * (1 - Real.exp (-G.recoveryRate k * G.horizon))
  have hε : 0 < ε := sub_pos.mpr (hshort k)
  let a : ℝ → ℝ := fun s ↦ G.transmissionRate k * G.guideline k .S s * Z k s
  have ha_cont : ContinuousOn a (Set.Icc (0 : ℝ) G.horizon) :=
    (continuousOn_const.mul (G.guideline_continuousOn k .S)).mul hZ_cont
  have ha_int : IntervalIntegrable a volume 0 G.horizon := ha_cont.intervalIntegrable_of_Icc hT
  let Ia : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, a r
  have hIa_cont : ContinuousOn Ia (Set.Icc (0 : ℝ) G.horizon) := by
    simpa only [Ia, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' ha_int left_mem_uIcc
  let ψ : ℝ → ℝ := fun s ↦
    (brValI G A k P_I θ s - brValS G A k hZ_cont hZ_nn hP_cont θ s) * Real.exp (-Ia s)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) G.horizon) :=
    (huI.2.1.sub (hcar.continuousOn_backwardSol 0)).mul
      (Real.continuous_exp.comp_continuousOn hIa_cont.neg)
  let ψ' : ℝ → ℝ := fun s ↦
    ((G.recoveryRate k * brValI G A k P_I θ s - G.infectionCost k -
        θ * A.infectedWeight k * P_I s) -
      brHjbRHS G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s) -
      a s * (brValI G A k P_I θ s - brValS G A k hZ_cont hZ_nn hP_cont θ s)) * Real.exp (-Ia s)
  have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) G.horizon, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have hs_T := Set.Ioo_subset_Icc_self hs
    have hdIa : HasDerivAt Ia (a s) s := intervalIntegral.integral_hasDerivAt_right
      (ha_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ hs_T)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (ha_cont.mono Ioo_subset_Icc_self) s hs)
      (ha_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-Ia r)) (Real.exp (-Ia s) * -a s) s :=
      hdIa.neg.exp
    exact (((huI.2.2 s hs).sub (huS_deriv s hs)).mul hd_exp).congr_deriv
      (by dsimp only [ψ', Pi.sub_apply]; ring)
  intro t ht
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht.2
    (hψ_cont.mono (Set.Icc_subset_Icc_left ht.1))
    (fun s hs ↦ hψ_deriv s ⟨ht.1.trans_lt hs.1, hs.2⟩)
  have hc_T : c ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht.1.trans hc.1.le, hc.2.le⟩
  have hgap := clampedAware_hamiltonianS_gap_nonneg G k Z u (s := c)
    ⟨(G.guideline_mem_Ioc k .S c hc_T).1.le, (G.guideline_mem_Ioc k .S c hc_T).2⟩
    ⟨le_rfl, zero_le_one⟩
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, zero_sub] at hgap
  have hθP : θ * P_I c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hθ.1 (hP_mem c hc_T).1, by
      have := hP_mem c hc_T; nlinarith [hθ.1, hθ.2, this.1, this.2]⟩
  have hdelta := awareDelta_le_sub_mul G A k hθP
  have huI_c := brValI_upper G A k hP_cont hP_mem hθ hc_T
  have hψ'_neg : ψ' c < 0 := by
    dsimp only [ψ']; rw [brHjbRHS_eq_opt G A k hZ_cont hZ_nn hP_cont θ c]
    refine mul_neg_of_neg_of_pos ?_ (Real.exp_pos (-Ia c))
    dsimp only [u, brValVec] at hgap ⊢
    dsimp only [a, ε] at hdelta hε ⊢; linarith
  have hψT : ψ G.horizon = 0 := by
    change (brValI G A k P_I θ G.horizon - hcar.backwardSol 0 G.horizon) * _ = 0
    rw [brValI_terminal, hcar.backwardSol_terminal, sub_self, zero_mul]
  rw [hψT, zero_sub] at hslope
  have hneg := (div_lt_iff₀ (sub_pos.mpr ht.2)).mp (hslope.symm.trans_lt hψ'_neg)
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith : 0 < ψ t) (Real.exp_pos (-Ia t)).le)

private lemma brValS_le_threshold_of_le_at {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon)
    (hle : brValS G A k hZ_cont hZ_nn hP_cont θ t₀ ≤ G.vaccineCost k / G.vaccineEfficacy k) :
    ∀ t ∈ Set.Icc t₀ G.horizon,
      brValS G A k hZ_cont hZ_nn hP_cont θ t ≤ G.vaccineCost k / G.vaccineEfficacy k := by
  have huS_cont := (isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ)
    |>.continuousOn_backwardSol 0
  have huS_deriv := brValS_hasDerivAt G A k hZ_cont hZ_nn hP_cont θ
  have huSI := brValS_lt_brValI G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ
  set c := G.vaccineCost k / G.vaccineEfficacy k
  intro t ht; by_contra hgt; push Not at hgt
  let A_set : Set ℝ := Set.Icc t₀ t ∩ (brValS G A k hZ_cont hZ_nn hP_cont θ) ⁻¹' Set.Iic c
  have hA_closed : IsClosed A_set :=
    (huS_cont.mono (Set.Icc_subset_Icc ht₀.1 ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hA_bdd : BddAbove A_set := ⟨t, fun _ h ↦ h.1.2⟩
  set s₀ : ℝ := sSup A_set
  have hs₀_mem : s₀ ∈ A_set := hA_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht.1⟩, hle⟩ hA_bdd
  have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul hs₀_mem.1.2
    (f := fun r ↦ brValS G A k hZ_cont hZ_nn hP_cont θ r - c)
    (f' := fun r ↦ brHjbRHS G A k Z P_I θ r (brValS G A k hZ_cont hZ_nn hP_cont θ r))
    (q := fun _ ↦ G.vaccineEfficacy k)
    ((huS_cont.mono (Set.Icc_subset_Icc (ht₀.1.trans hs₀_mem.1.1) ht.2)).sub continuousOn_const)
    continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (huS_deriv s ⟨(ht₀.1.trans hs₀_mem.1.1).trans_lt hs.1,
      hs.2.trans_le ht.2⟩).sub_const c)
    (fun s hs ↦ by
      have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon :=
        ⟨(ht₀.1.trans hs₀_mem.1.1).trans hs.1.le, hs.2.le.trans ht.2⟩
      have hgt_s : c < brValS G A k hZ_cont hZ_nn hP_cont θ s := by_contra fun hle_s ↦
        not_le.mpr hs.1 (le_csSup hA_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hle_s⟩)
      have hα_nn : 0 ≤ brOptAlpha G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s) :=
        (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1
      have h1 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le hα_nn) (hZ_nn s hs_T))
        (sub_nonpos.mpr (huSI s ⟨hs_T.1, hs.2.trans_le ht.2⟩).le)
      have h2 := mul_nonneg (G.socialCost_pos k).le
        (sq_nonneg (G.guideline k .S s -
          brOptAlpha G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s)))
      have h3 := mul_nonneg (mul_nonneg hθ.1 (A.susceptibleWeight_pos k).le) (hP_mem s hs_T).1
      have hκc : G.vaccineEfficacy k * c = G.vaccineCost k :=
        mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne'
      have hpos_sub : 0 < G.vaccineEfficacy k * brValS G A k hZ_cont hZ_nn hP_cont θ s -
          G.vaccineCost k := by nlinarith [G.vaccineEfficacy_pos k, hgt_s]
      dsimp only [brHjbRHS]; rw [max_eq_left hpos_sub.le]; linarith)
  have hnonpos : (brValS G A k hZ_cont hZ_nn hP_cont θ s₀ - c) *
      Real.exp (∫ _ in s₀..t, G.vaccineEfficacy k) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs₀_mem.2) (Real.exp_pos _).le
  linarith

private lemma brValS_threshold {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t₁ ∈ Set.Ico (0 : ℝ) G.horizon,
      ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        (G.vaccineCost k < G.vaccineEfficacy k * brValS G A k hZ_cont hZ_nn hP_cont θ t ↔
          t < t₁) := by
  have hT := G.horizon_pos
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ
  set c := G.vaccineCost k / G.vaccineEfficacy k
  have hc : 0 < c := div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)
  have huS_cont := hcar.continuousOn_backwardSol 0
  have huS_T : brValS G A k hZ_cont hZ_nn hP_cont θ G.horizon = 0 := hcar.backwardSol_terminal 0
  let S_set : Set ℝ := Set.Icc (0 : ℝ) G.horizon ∩
    (brValS G A k hZ_cont hZ_nn hP_cont θ) ⁻¹' Set.Iic c
  have hS_closed : IsClosed S_set :=
    huS_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hT_mem : G.horizon ∈ S_set := ⟨Set.right_mem_Icc.mpr hT.le, by
    rw [Set.mem_preimage, Set.mem_Iic, huS_T]; exact hc.le⟩
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousWithinAt_iff.mp
    (huS_cont G.horizon (Set.right_mem_Icc.mpr hT.le))) c hc
  set t₀ : ℝ := max 0 (G.horizon - δ / 2)
  have ht₀_lt : t₀ < G.horizon := max_lt hT (by linarith)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) G.horizon := ⟨le_max_left _ _, ht₀_lt.le⟩
  have hval := hclose ht₀_mem (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
    linarith [le_max_right 0 (G.horizon - δ / 2)])
  change |brValS G A k hZ_cont hZ_nn hP_cont θ t₀ -
    brValS G A k hZ_cont hZ_nn hP_cont θ G.horizon| < c at hval
  rw [huS_T, sub_zero] at hval
  have hS_bdd : BddBelow S_set := ⟨0, fun _ h ↦ h.1.1⟩
  set t₁ : ℝ := sInf S_set
  have ht₁_mem := hS_closed.csInf_mem ⟨G.horizon, hT_mem⟩ hS_bdd
  have ht₁_lt := (csInf_le hS_bdd ⟨ht₀_mem, ((le_abs_self _).trans_lt hval).le⟩).trans_lt ht₀_lt
  refine ⟨t₁, ⟨ht₁_mem.1.1, ht₁_lt⟩, fun t ht ↦ ?_⟩
  rw [← div_lt_iff₀' (G.vaccineEfficacy_pos k)]
  refine ⟨fun hlt ↦ by_contra fun ht_ge ↦ by
      linarith [brValS_le_threshold_of_le_at G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ
        ht₁_mem.1 ht₁_mem.2 t ⟨not_lt.mp ht_ge, ht.2⟩],
    fun ht_lt ↦ by_contra fun hle ↦ not_le.mpr ht_lt (csInf_le hS_bdd ⟨ht, not_lt.mp hle⟩)⟩

private lemma brVal_verification {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon)) (θ : ℝ) :
    let u := brValVec G A k hZ_cont hZ_nn hP_cont θ
    (∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
      ∀ v : MeasurableControl G.horizon, u k e₀ t₀ ≤ awareCostFrom G A k Z P_I v θ t₀ e₀) ∧
    (∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
      ∀ u_m : MeasurableControl G.horizon,
        (∀ s, u_m.social .S s = clampedOptAlpha G k Z u s ∧ u_m.social .I s = G.guideline k .I s ∧
          u_m.social .R s = G.guideline k .R s ∧ u_m.vaccine s = optVac G k u s) →
        awareCostFrom G A k Z P_I u_m θ t₀ e₀ = u k e₀ t₀) := by
  have hT := G.horizon_pos.le
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ
  have huI_props := brValI_ac_and_deriv G A k hP_cont θ
  have huS_deriv := brValS_hasDerivAt G A k hZ_cont hZ_nn hP_cont θ
  let u := brValVec G A k hZ_cont hZ_nn hP_cont θ
  let gap (v : MeasurableControl G.horizon) (s : ℝ) (e' : EpidemicState) : ℝ :=
    match e' with
    | .S => (G.socialCost k * (G.guideline k .S s - v.social .S s) ^ 2 +
          G.transmissionRate k * v.social .S s * Z k s * (u k .I s - u k .S s)) -
          (G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 +
          G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .I s - u k .S s)) +
        (G.vaccineCost k - G.vaccineEfficacy k * u k .S s) * (v.vaccine s - optVac G k u s)
    | .I => (G.guideline k .I s - v.social .I s) ^ 2
    | .R => (G.guideline k .R s - v.social .R s) ^ 2
  have hu_ac : ∀ e : EpidemicState, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon := fun e ↦ by
    cases e <;> [exact hcar.absolutelyContinuousOnInterval_backwardSol 0; exact huI_props.1;
      exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval]
  have hu_T : ∀ e : EpidemicState, u k e G.horizon = 0 := fun e ↦ by
    cases e <;> [exact hcar.backwardSol_terminal 0; exact brValI_terminal G A k P_I θ; rfl]
  have h_identity : ∀ (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) G.horizon →
      ∀ (e₀ : EpidemicState) (v : MeasurableControl G.horizon),
      awareCostFrom G A k Z P_I v θ t₀ e₀ - u k e₀ t₀ =
        ∫ s in t₀..G.horizon, ∑ e' : EpidemicState,
          Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ s e₀ e' * gap v s e' := by
    intro t₀ ht₀ e₀ v
    have hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := hZ_cont.integrableOn_Icc
    have hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon) := hP_cont.integrableOn_Icc
    have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v
    let P := Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀
    let Φ : ℝ → ℝ := fun s ↦ ∑ e : EpidemicState, P s e₀ e * u k e s
    have hP_ac := Matrix.absolutelyContinuousOnInterval_markovEvolution ha ht₀.1 ht₀.2
    have hP_entry_ac (e : EpidemicState) :
        AbsolutelyContinuousOnInterval (fun s ↦ P s e₀ e) t₀ G.horizon :=
      (entryMatCLM e₀ e).lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac
    have hsub_uIcc : uIcc t₀ G.horizon ⊆ uIcc 0 G.horizon := by
      rw [uIcc_of_le ht₀.2, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht₀.1
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ G.horizon :=
      (((hP_entry_ac .S).mul ((hu_ac .S).mono hsub_uIcc)).add
        ((hP_entry_ac .I).mul ((hu_ac .I).mono hsub_uIcc))).add
        ((hP_entry_ac .R).mul ((hu_ac .R).mono hsub_uIcc)) |>.congr fun s _ ↦ by
        simp only [Φ, sum_epidemicState]; rfl
    have hΦ_t0 : Φ t₀ = u k e₀ t₀ := by
      simp only [Φ, P, Matrix.markovEvolution_self]; cases e₀ <;> simp [sum_epidemicState]
    have hΦ_T : Φ G.horizon = 0 := by simp only [Φ, hu_T, mul_zero, Finset.sum_const_zero]
    let Φ' : ℝ → ℝ := fun s ↦
      ∑ e : EpidemicState, ((P s * agentGenerator G k (Z k) v s) e₀ e * u k e s) +
      P s e₀ .S * brHjbRHS G A k Z P_I θ s (brValS G A k hZ_cont hZ_nn hP_cont θ s) +
      P s e₀ .I * (G.recoveryRate k * u k .I s - G.infectionCost k -
        θ * A.infectedWeight k * P_I s)
    have hΦ_deriv : ∀ᵐ s, s ∈ uIoc t₀ G.horizon → HasDerivAt Φ (Φ' s) s := by
      have h1 := (ae_restrict_iff' measurableSet_Icc).mp
        (Matrix.ae_hasDerivAt_markovEvolution ha ht₀.1 ht₀.2)
      have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      have hneT : ∀ᵐ s : ℝ, s ≠ G.horizon := by simp [ae_iff, measure_singleton]
      filter_upwards [h1, hne0, hneT] with s hdsP hs0 hsT hs_mem
      have hsIcc := Ioc_subset_Icc_self (uIoc_of_le ht₀.2 ▸ hs_mem)
      have hs0T := Set.Icc_subset_Icc_left ht₀.1 hsIcc
      have hs_oo : s ∈ Set.Ioo (0 : ℝ) G.horizon := ⟨hs0T.1.lt_of_ne' hs0, hs0T.2.lt_of_ne hsT⟩
      have hP_d (e : EpidemicState) :
          HasDerivAt (fun r ↦ P r e₀ e) ((P s * agentGenerator G k (Z k) v s) e₀ e) s :=
        (entryMatCLM e₀ e).hasFDerivAt.comp_hasDerivAt s (hdsP hsIcc)
      refine (((hP_d .S).mul (huS_deriv s hs_oo)).add
        ((hP_d .I).mul (huI_props.2.2 s hs_oo))).add
        ((hP_d .R).mul (hasDerivAt_const s (0 : ℝ))) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp only [Φ, sum_epidemicState]; rfl)
        |>.congr_deriv (by
          dsimp only [Φ', u, brValVec]; simp only [sum_epidemicState, mul_zero, add_zero]; ring)
    have h_ftc : ∫ s in t₀..G.horizon, Φ' s = -u k e₀ t₀ := by
      have h := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_deriv
      rw [hΦ_T, hΦ_t0, zero_sub] at h; exact h
    have hint_cost := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
      (integrable_awareCostIntegrand G A k hZ_int hP_int v θ ht₀ e₀)
    have h_sub_int : awareCostFrom G A k Z P_I v θ t₀ e₀ - u k e₀ t₀ =
        ∫ s in t₀..G.horizon, ((∑ e : EpidemicState,
          P s e₀ e * awareRunningCost G A k P_I θ s e (v.social e s) (v.vaccine s)) + Φ' s) := by
      rw [awareCostFrom_def, show (∫ s in t₀..G.horizon, ∑ e : EpidemicState,
            P s e₀ e * awareRunningCost G A k P_I θ s e (v.social e s) (v.vaccine s)) - u k e₀ t₀ =
          (∫ s in t₀..G.horizon, ∑ e : EpidemicState,
            P s e₀ e * awareRunningCost G A k P_I θ s e (v.social e s) (v.vaccine s)) +
          ∫ s in t₀..G.horizon, Φ' s by rw [h_ftc]; ring]
      exact (intervalIntegral.integral_add hint_cost
        (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ_deriv)).symm
    rw [h_sub_int]; refine intervalIntegral.integral_congr_ae ?_
    have ha_ae := (ae_restrict_iff' measurableSet_Icc).mp
      (agentGenerator_ae_eq G k hZ_int.aestronglyMeasurable hZ_nn v)
    filter_upwards [ha_ae] with s ha_s hs_mem
    have hs0T : s ∈ Set.Icc (0 : ℝ) G.horizon :=
      Set.Icc_subset_Icc_left ht₀.1 (Ioc_subset_Icc_self (uIoc_of_le ht₀.2 ▸ hs_mem))
    dsimp only [Φ', gap]
    rw [ha_s hs0T, brHjbRHS_eq_opt G A k hZ_cont hZ_nn hP_cont θ s]
    have huR : u k .R s = 0 := rfl
    simp only [sum_epidemicState, awareRunningCost_S, awareRunningCost_I, awareRunningCost_R,
      Matrix.mul_apply, epidemicMatrix_SS, epidemicMatrix_IS, epidemicMatrix_RS,
      epidemicMatrix_SI, epidemicMatrix_II, epidemicMatrix_RI, epidemicMatrix_SR,
      epidemicMatrix_IR, epidemicMatrix_RR, huR]
    ring
  refine ⟨fun t₀ ht₀ e₀ v ↦ ?_, fun t₀ ht₀ e₀ u_m hu_m ↦ ?_⟩
  · have h_nn : 0 ≤ awareCostFrom G A k Z P_I v θ t₀ e₀ - u k e₀ t₀ := by
      rw [h_identity t₀ ht₀ e₀ v]
      refine intervalIntegral.integral_nonneg ht₀.2 fun s hs ↦ ?_
      have hstoc := Matrix.isStochasticMatrix_markovEvolution
        (isLocallyIntegrableGenerator_agentGenerator G k hZ_cont.integrableOn_Icc v) ht₀.1 hs.1
      have hs0T := Set.Icc_subset_Icc_left ht₀.1 hs
      refine Finset.sum_nonneg fun e' _ ↦ mul_nonneg (hstoc.nonneg e₀ e') ?_
      cases e' <;> [exact clampedAware_hamiltonianS_gap_nonneg G k Z u
        (v.social_mem_Icc .S s hs0T) (v.vaccine_mem_Icc s hs0T); exact sq_nonneg _;
        exact sq_nonneg _]
    linarith
  · have h_z : awareCostFrom G A k Z P_I u_m θ t₀ e₀ - u k e₀ t₀ = 0 := by
      rw [h_identity t₀ ht₀ e₀ u_m, ← intervalIntegral.integral_zero (a := t₀) (b := G.horizon)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hs := hu_m s
      simp only [gap, sum_epidemicState]; rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]; ring
    linarith

private lemma brVal_eq_awareValueFunction {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
      brValVec G A k hZ_cont hZ_nn hP_cont θ k e t = awareValueFunction G A k Z P_I θ t e := by
  have hT := G.horizon_pos.le
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS G A k hZ_cont hZ_nn hP_cont θ
  have huI_cont := (brValI_ac_and_deriv G A k hP_cont θ).2.1
  obtain ⟨t₁, ht₁_mem, ht₁_iff⟩ := brValS_threshold G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ
  obtain ⟨h_ver_le, h_ver_eq⟩ := brVal_verification G A k hZ_cont hZ_nn hP_cont θ
  let u := brValVec G A k hZ_cont hZ_nn hP_cont θ
  have hα_cont : ContinuousOn (clampedOptAlpha G k Z u) (Set.Icc (0 : ℝ) G.horizon) :=
    (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn
      ((G.guideline_continuousOn k .S).add
        (((continuousOn_const.mul hZ_cont).mul
          ((hcar.continuousOn_backwardSol 0).sub huI_cont)).div_const _))
  let uHat : EpidemicControl G.horizon := EpidemicControl.ofContinuousUpperCut
    (fun e t ↦ match e with
      | .S => clampedOptAlpha G k Z u t | .I => G.guideline k .I t | .R => G.guideline k .R t)
    (fun e ↦ by cases e <;> [exact hα_cont; exact G.guideline_continuousOn k .I;
      exact G.guideline_continuousOn k .R])
    (fun e t ht ↦ by cases e <;> [exact clampedOptAlpha_mem_Icc G k Z u t;
      exact ⟨(G.guideline_mem_Ioc k .I t ht).1.le, (G.guideline_mem_Ioc k .I t ht).2⟩;
      exact ⟨(G.guideline_mem_Ioc k .R t ht).1.le, (G.guideline_mem_Ioc k .R t ht).2⟩])
    (fun t ↦ G.vaccineEfficacy k * u k .S t) (G.vaccineCost k) ht₁_mem.2 ht₁_iff
  intro t ht e
  have hbdd : BddBelow {c : ℝ | ∃ v : EpidemicControl G.horizon,
      c = awareCostFrom G A k Z P_I (v.toMeasurableControl hT) θ t e} :=
    ⟨u k e t, fun _ ⟨v, hv⟩ ↦ hv ▸ h_ver_le t ht e (v.toMeasurableControl hT)⟩
  rw [awareValueFunction_def]
  exact le_antisymm
    (le_csInf ⟨_, constEpidemicControl G.horizon, rfl⟩ fun _ ⟨v, hv⟩ ↦
      hv ▸ h_ver_le t ht e (v.toMeasurableControl hT))
    ((csInf_le hbdd ⟨uHat, rfl⟩).trans_eq
      (h_ver_eq t ht e (uHat.toMeasurableControl hT) fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩))

end SingleAgentHJB

/-! ### Unconditional Fixed-Environment Bang-Bang Existence and Jump-Time Comparison -/

section BestResponseJumpTime

/-- Under `IsAwareShortTime G A`, for any fixed continuous nonnegative aggregate `Z k`, continuous
`[0, 1]`-valued composite infected path `P_I`, and awareness intensity `θ ∈ [0, 1]`, there exists a
unique switching time `t₁ ∈ [0, G.horizon)` characterizing the best-response vaccination trigger
`G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ t .S` as `t < t₁`. -/
theorem existsUnique_bestResponse_jump_time {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃! t₁ : ℝ, t₁ ∈ Set.Ico (0 : ℝ) G.horizon ∧
      ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        (G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ t .S ↔
          t < t₁) := by
  obtain ⟨t₁, ht₁_mem, ht₁_iff⟩ := brValS_threshold G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ
  have hval := brVal_eq_awareValueFunction G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ
  have hvalS (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
      brValS G A k hZ_cont hZ_nn hP_cont θ t = awareValueFunction G A k Z P_I θ t .S :=
    hval t ht .S
  refine ⟨t₁, ⟨ht₁_mem, fun t ht ↦ ?_⟩, fun t₂ ⟨ht₂_mem, ht₂_iff⟩ ↦ ?_⟩
  · rw [← hvalS t ht]; exact ht₁_iff t ht
  · refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have h1 := (ht₂_iff t₁ ⟨ht₁_mem.1, ht₁_mem.2.le⟩).mpr hlt
      rw [← hvalS t₁ ⟨ht₁_mem.1, ht₁_mem.2.le⟩] at h1
      exact lt_irrefl t₁ ((ht₁_iff t₁ ⟨ht₁_mem.1, ht₁_mem.2.le⟩).mp h1)
    · have h1 := (ht₁_iff t₂ ⟨ht₂_mem.1, ht₂_mem.2.le⟩).mpr hlt
      rw [hvalS t₂ ⟨ht₂_mem.1, ht₂_mem.2.le⟩] at h1
      exact lt_irrefl t₂ ((ht₂_iff t₂ ⟨ht₂_mem.1, ht₂_mem.2.le⟩).mp h1)

/-- Monotonicity of the best-response vaccination jump time in the awareness intensity
`θ ∈ [0, 1]`: under `IsAwareShortTime G A`, for fixed continuous `Z k ≥ 0`, continuous
`P_I ∈ [0, 1]`, and `0 ≤ θ₁ ≤ θ₂ ≤ 1`, the unique best-response switching times `t₁, t₂ ∈ [0, T)`
satisfy `t₁ ≤ t₂`. -/
theorem aware_best_response_jump_time_mono {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ₁ ≤ θ₂) :
    ∃ t₁ ∈ Set.Ico (0 : ℝ) G.horizon, ∃ t₂ ∈ Set.Ico (0 : ℝ) G.horizon,
      (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ₁ t .S ↔
          t < t₁) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ₂ t .S ↔
          t < t₂) ∧
      t₁ ≤ t₂ := by
  obtain ⟨t₁, ⟨ht₁_mem, ht₁_iff⟩, -⟩ :=
    existsUnique_bestResponse_jump_time G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ₁
  obtain ⟨t₂, ⟨ht₂_mem, ht₂_iff⟩, -⟩ :=
    existsUnique_bestResponse_jump_time G A hshort k hZ_cont hZ_nn hP_cont hP_mem hθ₂
  refine ⟨t₁, ht₁_mem, t₂, ht₂_mem, ht₁_iff, ht₂_iff, not_lt.mp fun hlt ↦ ?_⟩
  have ht₂_Icc : t₂ ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₂_mem.1, ht₂_mem.2.le⟩
  have h1 := (ht₁_iff t₂ ht₂_Icc).mpr hlt
  have hmono := awareValueFunction_mono_theta G A k hZ_cont.integrableOn_Icc
    hP_cont.integrableOn_Icc (fun s hs ↦ (hP_mem s hs).1) hθ ht₂_Icc .S
  have h2 : G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ₂ t₂ .S :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hmono (G.vaccineEfficacy_pos k).le)
  exact lt_irrefl t₂ ((ht₂_iff t₂ ht₂_Icc).mp h2)

/-- Comparison between the population-awareness (`θ = 1`) and baseline (`θ = 0`) best-response
vaccination jump times for a fixed continuous nonnegative aggregate `Z k` and continuous
`[0, 1]`-valued composite infected path `P_I`: under `IsAwareShortTime G A`, both best-response
vaccination rules have unique jump times `t_base, t_aware ∈ [0, G.horizon)` satisfying
`t_base ≤ t_aware`. -/
theorem aware_best_response_jump_time_ge_baseline {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) (hshort : IsAwareShortTime G A) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    {P_I : ℝ → ℝ} (hP_cont : ContinuousOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, P_I s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t_base ∈ Set.Ico (0 : ℝ) G.horizon, ∃ t_aware ∈ Set.Ico (0 : ℝ) G.horizon,
      (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.vaccineCost k < G.vaccineEfficacy k * valueFunction G k Z t .S ↔ t < t_base) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I 1 t .S ↔
          t < t_aware) ∧
      t_base ≤ t_aware := by
  simpa only [awareValueFunction_zero] using
    aware_best_response_jump_time_mono G A hshort k hZ_cont hZ_nn hP_cont hP_mem
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

end BestResponseJumpTime

/-! ### Concrete Non-Degenerate Joint Awareness Witnesses -/

section JointWitnesses

/-- Concrete single-population game instance (`T = 1`, `m = 1`, `w = 1`, `β = 1`, `γ = 1`, `κ = 1`,
`c_λ = 2`, `c_ν = 1/10`, `c_I = 2`, `λ = (1, 1, 1)`, `π₀ = (0, 1, 0)`) jointly inhabiting
`ModelRegularity`, `IsAwareShortTime`, `IsClampedAwareFBODESolution`, `IsAwareFBODESolution`, and
an interior-jump bang-bang `IsAwareMFNE`. -/
@[expose] noncomputable def awareWitnessSIR : MultiPopSIR 1 where
  horizon := 1
  horizon_pos := by norm_num
  groupMass := fun _ ↦ 1
  groupMass_pos := fun _ ↦ by norm_num
  groupMass_sum := by simp
  transmissionRate := fun _ ↦ 1
  transmissionRate_pos := fun _ ↦ by norm_num
  vaccineEfficacy := fun _ ↦ 1
  vaccineEfficacy_pos := fun _ ↦ by norm_num
  recoveryRate := fun _ ↦ 1
  recoveryRate_pos := fun _ ↦ by norm_num
  socialCost := fun _ ↦ 2
  socialCost_pos := fun _ ↦ by norm_num
  vaccineCost := fun _ ↦ 1 / 10
  vaccineCost_pos := fun _ ↦ by norm_num
  infectionCost := fun _ ↦ 2
  infectionCost_pos := fun _ ↦ by norm_num
  connectivity := fun _ _ ↦ 1
  connectivity_mem_Icc := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  guideline := fun _ _ _ ↦ 1
  guideline_mem_Ioc := fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩
  guideline_continuousOn := fun _ _ ↦ continuousOn_const
  initDist := fun _ ↦ WithLp.toLp 2 fun | .S => 0 | .I => 1 | .R => 0
  initDist_mem_simplex := fun _ ↦
    ⟨fun e ↦ by cases e <;> norm_num, by simp only [sum_epidemicState]; norm_num⟩

/-- Symmetric population-awareness coefficients `c_p^S = c_p^I = 1/10` for `awareWitnessSIR`. -/
@[expose] noncomputable def awareWitnessCoeffs : AwarenessCoeffs 1 where
  susceptibleWeight := fun _ ↦ 1 / 10
  susceptibleWeight_pos := fun _ ↦ by norm_num
  infectedWeight := fun _ ↦ 1 / 10
  infectedWeight_pos := fun _ ↦ by norm_num

/-- `awareWitnessSIR` satisfies `ModelRegularity`. -/
theorem modelRegularity_awareWitnessSIR : ModelRegularity awareWitnessSIR := fun _ ↦
  ⟨0, by norm_num [awareWitnessSIR], by norm_num [awareWitnessSIR]⟩

/-- `awareWitnessSIR` with `awareWitnessCoeffs` satisfies `IsAwareShortTime`. -/
theorem isAwareShortTime_awareWitness : IsAwareShortTime awareWitnessSIR awareWitnessCoeffs := by
  intro k
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    exact Real.exp_one_lt_three.le
  rw [awareDelta_def]
  change ((2 : ℝ) + 1 / 10) * (1 - Real.exp (-1 * 1)) < 2 - max (1 / 10 - 1 / 10) 0
  rw [neg_mul, one_mul, sub_self, max_self, sub_zero]; linarith

/-- Explicit state distribution `awareWitnessP _ t = (0, exp (-t), 1 - exp (-t))` on `[0, 1]`. -/
@[expose] noncomputable def awareWitnessP : Fin 1 → ℝ → EuclideanSpace ℝ EpidemicState :=
  fun _ t ↦ WithLp.toLp 2 fun | .S => 0 | .I => Real.exp (-t) | .R => 1 - Real.exp (-t)

private lemma awareWitnessP_S (k : Fin 1) (t : ℝ) : awareWitnessP k t .S = 0 := rfl
private lemma awareWitnessP_I (k : Fin 1) (t : ℝ) : awareWitnessP k t .I = Real.exp (-t) := rfl
private lemma awareWitnessP_R (k : Fin 1) (t : ℝ) : awareWitnessP k t .R = 1 - Real.exp (-t) := rfl

private noncomputable def awareWitnessZ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.exp (-t)
private noncomputable def awareWitnessPI : ℝ → ℝ := fun t ↦ Real.exp (-t)

private lemma awareWitnessZ_cont :
    ContinuousOn (awareWitnessZ 0) (Set.Icc (0 : ℝ) awareWitnessSIR.horizon) :=
  (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma awareWitnessZ_nn :
    ∀ s ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon, 0 ≤ awareWitnessZ 0 s :=
  fun _ _ ↦ (Real.exp_pos _).le

private lemma awareWitnessPI_cont :
    ContinuousOn awareWitnessPI (Set.Icc (0 : ℝ) awareWitnessSIR.horizon) :=
  (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma awareWitnessPI_mem :
    ∀ s ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon, awareWitnessPI s ∈ Set.Icc (0 : ℝ) 1 :=
  fun s hs ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hs.1])⟩

private lemma awareWitness_agg_eq (t : ℝ) :
    meanFieldAggregate awareWitnessSIR (fun l ↦ awareWitnessSIR.guideline l .I)
      awareWitnessP t 0 = Real.exp (-t) := by
  change ∑ l : Fin 1, 1 * 1 * (awareWitnessP l t .I) * 1 = Real.exp (-t)
  simp [awareWitnessP_I]

private lemma awareWitness_compI_eq (t : ℝ) :
    compositeInfected awareWitnessSIR awareWitnessP t = Real.exp (-t) := by
  rw [compositeInfected_def]
  change ∑ l : Fin 1, 1 * awareWitnessP l t .I = Real.exp (-t)
  simp [awareWitnessP_I]

/-- Explicit value-function curve `awareWitnessU` solving both the clamped and unclamped
population-awareness FBODE systems on `(awareWitnessSIR, awareWitnessCoeffs)`. -/
noncomputable def awareWitnessU : Fin 1 → EpidemicState → ℝ → ℝ :=
  brValVec awareWitnessSIR awareWitnessCoeffs 0
    awareWitnessZ_cont awareWitnessZ_nn awareWitnessPI_cont 1

/-- `(awareWitnessU, awareWitnessP)` solves the clamped population-awareness FBODE system
`IsClampedAwareFBODESolution awareWitnessSIR awareWitnessCoeffs`. -/
theorem isClampedAwareFBODESolution_awareWitness :
    IsClampedAwareFBODESolution awareWitnessSIR awareWitnessCoeffs awareWitnessU awareWitnessP := by
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
    awareWitnessZ_cont awareWitnessZ_nn awareWitnessPI_cont 1
  have huS_deriv := brValS_hasDerivAt awareWitnessSIR awareWitnessCoeffs 0
    awareWitnessZ_cont awareWitnessZ_nn awareWitnessPI_cont 1
  have huI := brValI_ac_and_deriv awareWitnessSIR awareWitnessCoeffs 0 awareWitnessPI_cont 1
  refine ⟨fun k e ↦ ?_, fun k ↦ ?_, fun k e ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    cases e <;> [exact hcar.absolutelyContinuousOnInterval_backwardSol 0; exact huI.1;
      exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval]
  · obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (awareWitnessP 0) 0 1
    have hpi : ContDiff ℝ 1 (fun t : ℝ ↦ (fun e : EpidemicState ↦ match e with
        | .S => (0 : ℝ) | .I => Real.exp (-t) | .R => 1 - Real.exp (-t))) := by
      rw [contDiff_pi]; intro e
      cases e <;> [exact contDiff_const; exact contDiff_id.neg.exp;
        exact contDiff_const.sub contDiff_id.neg.exp]
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : EpidemicState ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn.absolutelyContinuousOnInterval
  · obtain rfl : k = 0 := Fin.eq_zero k
    cases e <;> [exact hcar.backwardSol_terminal 0;
      exact brValI_terminal awareWitnessSIR awareWitnessCoeffs 0 awareWitnessPI 1; rfl]
  · obtain rfl : k = 0 := Fin.eq_zero k; ext e; cases e
    · exact awareWitnessP_S 0 0
    · rw [awareWitnessP_I]; change Real.exp (-0) = 1; simp
    · rw [awareWitnessP_R]; change 1 - Real.exp (-0) = 0; simp
  · obtain rfl : k = 0 := Fin.eq_zero k
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t _ ↦ ?_)
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id' t).neg.exp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    refine ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (awareWitnessP_S 0 s).symm) |>.congr_deriv
        (by rw [awareWitnessP_S]; ring),
      hexp_d.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (awareWitnessP_I 0 s).symm) |>.congr_deriv
        (by rw [awareWitnessP_S, awareWitnessP_I]
            change -Real.exp (-t) = _ * 0 - 1 * Real.exp (-t); ring),
      ((hasDerivAt_const t (1 : ℝ)).sub hexp_d).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (awareWitnessP_R 0 s).symm) |>.congr_deriv
        (by rw [awareWitnessP_S, awareWitnessP_I]
            change 0 - -Real.exp (-t) = 1 * Real.exp (-t) + _ * 0; ring)⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne0, hne1] with t ht0 ht1 ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) awareWitnessSIR.horizon :=
      ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
    have hZ_eq : (fun l s ↦ meanFieldAggregate awareWitnessSIR
        (fun j ↦ awareWitnessSIR.guideline j .I) awareWitnessP s l) = awareWitnessZ := by
      ext l s; obtain rfl : l = 0 := Fin.eq_zero l; exact awareWitness_agg_eq s
    refine ⟨(huS_deriv t ht_oo).congr_deriv ?_, (huI.2.2 t ht_oo).congr_deriv ?_,
        hasDerivAt_const t (0 : ℝ)⟩
    · have hbr := brHjbRHS_eq_opt awareWitnessSIR awareWitnessCoeffs 0 awareWitnessZ_cont
        awareWitnessZ_nn awareWitnessPI_cont 1 t
      have hu_eq : brValVec awareWitnessSIR awareWitnessCoeffs 0
          awareWitnessZ_cont awareWitnessZ_nn awareWitnessPI_cont 1 = awareWitnessU := rfl
      have hPI_eq : awareWitnessPI t = compositeInfected awareWitnessSIR awareWitnessP t :=
        (awareWitness_compI_eq t).symm
      have huR : awareWitnessU 0 .R t = 0 := rfl
      rw [hbr, hu_eq, ← hZ_eq, hPI_eq, huR, sub_zero, one_mul]
    · have huR : awareWitnessU 0 .R t = 0 := rfl
      rw [awareWitness_compI_eq t, huR, sub_zero, one_mul]; rfl

private lemma unclampedOptAlpha_awareWitness_mem_Icc (k : Fin 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon) :
    unclampedOptAlpha awareWitnessSIR k
      (fun j s ↦ meanFieldAggregate awareWitnessSIR
        (fun l ↦ awareWitnessSIR.guideline l .I) awareWitnessP s j)
      awareWitnessU t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain rfl : k = 0 := Fin.eq_zero k
  have hsol := isClampedAwareFBODESolution_awareWitness
  have huS_le_uI : awareWitnessU 0 .S t ≤ awareWitnessU 0 .I t := by
    rcases ht.2.eq_or_lt with hT | hlt
    · rw [hT, hsol.2.2.1 0 .S, hsol.2.2.1 0 .I]
    · exact (uS_lt_uI_of_isClampedAwareFBODESolution awareWitnessSIR awareWitnessCoeffs
        isAwareShortTime_awareWitness hsol 0 t ⟨ht.1, hlt⟩).le
  have huS_nn : 0 ≤ awareWitnessU 0 .S t := by
    rw [awareValueFunction_eq_of_isClampedAwareFBODESolution awareWitnessSIR awareWitnessCoeffs
      hsol 0 t ht .S, awareValueFunction_def]
    refine le_csInf ⟨_, constEpidemicControl awareWitnessSIR.horizon, rfl⟩ fun _ ⟨v, hv⟩ ↦ ?_
    obtain ⟨-, -, hZ_cont, -, -, hP_bd, -, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
    exact hv ▸ awareCostFrom_nonneg awareWitnessSIR awareWitnessCoeffs 0
      (hZ_cont 0).integrableOn_Icc (fun s hs ↦ (hP_bd s hs).1)
      (v.toMeasurableControl awareWitnessSIR.horizon_pos.le) zero_le_one ht .S
  have huI_le : awareWitnessU 0 .I t ≤ 21 / 10 := by
    have hbd := (uI_bound_of_isClampedAwareFBODESolution awareWitnessSIR awareWitnessCoeffs
      hsol 0 t ht).2
    have h1 : awareWitnessSIR.recoveryRate 0 = 1 := rfl
    have h2 : awareWitnessSIR.infectionCost 0 = 2 := rfl
    have h3 : awareWitnessCoeffs.infectedWeight 0 = 1 / 10 := rfl
    have h4 : awareWitnessSIR.horizon = 1 := rfl
    rw [h1, h2, h3, h4, one_mul, neg_mul, one_mul] at hbd
    linarith [Real.exp_pos (-1 : ℝ)]
  have hz_mem : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 := awareWitnessPI_mem t ht
  change 1 + 1 * meanFieldAggregate awareWitnessSIR
      (fun l ↦ awareWitnessSIR.guideline l .I) awareWitnessP t 0 *
      (awareWitnessU 0 .S t - awareWitnessU 0 .I t) / (2 * 2) ∈ Set.Icc (0 : ℝ) 1
  rw [awareWitness_agg_eq t]
  constructor <;> nlinarith [hz_mem.1, hz_mem.2, huS_nn, huS_le_uI, huI_le]

/-- `(awareWitnessU, awareWitnessP)` also solves the unclamped population-awareness FBODE system
`IsAwareFBODESolution awareWitnessSIR awareWitnessCoeffs`, since its optimal susceptible
socialization stays strictly inside `[0, 1]` on `[0, 1]`. -/
theorem isAwareFBODESolution_awareWitness :
    IsAwareFBODESolution awareWitnessSIR awareWitnessCoeffs awareWitnessU awareWitnessP := by
  obtain ⟨hu_ac, hp_ac, huT, hp0, hp_ode, hu_ode⟩ := isClampedAwareFBODESolution_awareWitness
  refine ⟨hu_ac, hp_ac, huT, hp0, fun k ↦ ?_, fun k ↦ ?_⟩
  · filter_upwards [hp_ode k, ae_restrict_mem measurableSet_Icc] with t hpt ht
    have hα := clampedOptAlpha_eq_unclamped awareWitnessSIR k
      (unclampedOptAlpha_awareWitness_mem_Icc k ht)
    simpa only [hα] using hpt
  · filter_upwards [hu_ode k, ae_restrict_mem measurableSet_Icc] with t hut ht
    have hα := clampedOptAlpha_eq_unclamped awareWitnessSIR k
      (unclampedOptAlpha_awareWitness_mem_Icc k ht)
    simpa only [hα] using hut

private lemma awareWitnessU_S_zero_gt : (1 / 10 : ℝ) < awareWitnessU 0 .S 0 := by
  by_contra hle; push Not at hle
  have hsol := isClampedAwareFBODESolution_awareWitness
  have hcar := isCaratheodoryLipschitzOn_brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
    awareWitnessZ_cont awareWitnessZ_nn awareWitnessPI_cont 1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon := ⟨le_rfl, zero_le_one⟩
  have huS_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, awareWitnessU 0 .S s ≤ 1 / 10 := fun s hs ↦ by
    have hle' : brValS awareWitnessSIR awareWitnessCoeffs 0 awareWitnessZ_cont
        awareWitnessZ_nn awareWitnessPI_cont 1 0 ≤
        awareWitnessSIR.vaccineCost 0 / awareWitnessSIR.vaccineEfficacy 0 := by
      change awareWitnessU 0 .S 0 ≤ (1 / 10 : ℝ) / 1; linarith
    exact (brValS_le_threshold_of_le_at awareWitnessSIR awareWitnessCoeffs
      isAwareShortTime_awareWitness 0 awareWitnessZ_cont awareWitnessZ_nn awareWitnessPI_cont
      awareWitnessPI_mem ⟨zero_le_one, le_rfl⟩ h0_mem hle' s hs).trans_eq
      (by change (1 / 10 : ℝ) / 1 = 1 / 10; ring)
  have huS_eq : awareWitnessU 0 .S 0 =
      ∫ s in (0 : ℝ)..1, -brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
        awareWitnessZ awareWitnessPI 1 s (awareWitnessU 0 .S s) := by
    have hback := hcar.backwardSol_eq_sub_intervalIntegral 0 0 h0_mem
    rw [zero_sub, ← intervalIntegral.integral_neg] at hback; exact hback
  have hf_int : IntervalIntegrable (fun s ↦ -brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
      awareWitnessZ awareWitnessPI 1 s (awareWitnessU 0 .S s)) volume 0 1 :=
    ((brHjbRHS_comp_continuousOn awareWitnessSIR awareWitnessCoeffs 0 awareWitnessZ_cont
      awareWitnessPI_cont 1 (hcar.continuousOn_backwardSol 0)).intervalIntegrable_of_Icc
      zero_le_one).neg
  have hf_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ -brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
        awareWitnessZ awareWitnessPI 1 s (awareWitnessU 0 .S s) := fun s hs ↦ by
    have hu_le : awareWitnessU 0 .S s ≤ awareWitnessU 0 .I s := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · change awareWitnessU 0 .S awareWitnessSIR.horizon ≤
          awareWitnessU 0 .I awareWitnessSIR.horizon
        rw [hsol.2.2.1 0 .S, hsol.2.2.1 0 .I]
      · exact (uS_lt_uI_of_isClampedAwareFBODESolution awareWitnessSIR awareWitnessCoeffs
          isAwareShortTime_awareWitness hsol 0 s ⟨hs.1, hlt⟩).le
    set α := brOptAlpha awareWitnessSIR awareWitnessCoeffs 0 awareWitnessZ awareWitnessPI 1
      s (awareWitnessU 0 .S s)
    have h1 : 0 ≤ α * Real.exp (-s) * (awareWitnessU 0 .I s - awareWitnessU 0 .S s) :=
      mul_nonneg (mul_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1 (Real.exp_pos _).le)
        (sub_nonneg.mpr hu_le)
    dsimp only [brHjbRHS]
    change 0 ≤ -(1 * α * Real.exp (-s) * (awareWitnessU 0 .S s - awareWitnessU 0 .I s) +
      max (1 * awareWitnessU 0 .S s - 1 / 10) 0 - 2 * (1 - α) ^ 2 - 1 * (1 / 10) * Real.exp (-s))
    rw [max_eq_right (by linarith [huS_le s hs])]
    nlinarith [Real.exp_pos (-s), sq_nonneg (1 - α), h1]
  have hexp_ge (x : ℝ) (hx : x ≤ 1 / 2) : (1 / 2 : ℝ) ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hge : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      (49 / 200 : ℝ) ≤ -brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
        awareWitnessZ awareWitnessPI 1 s (awareWitnessU 0 .S s) := fun s hs ↦ by
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have huI_ge : (1 / 2 : ℝ) ≤ awareWitnessU 0 .I s := by
      let g : ℝ → ℝ := fun r ↦ Real.exp (-1 * (r - s)) * (2 + 1 * (1 / 10 : ℝ) * Real.exp (-r))
      have hg_int : IntervalIntegrable g volume s 1 :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousOn.mul
          (continuousOn_const.add (continuousOn_const.mul
            (awareWitnessPI_cont.mono (Set.Icc_subset_Icc_left hs1.1))))).intervalIntegrable_of_Icc
          hs1.2
      have h1 : (∫ r in s..(s + 1 / 2), g r) ≤ awareWitnessU 0 .I s :=
        intervalIntegral.integral_mono_interval le_rfl (by linarith)
          (by change s + 1 / 2 ≤ 1; linarith [hs.2])
          (Eventually.of_forall fun r ↦ mul_nonneg (Real.exp_pos _).le
            (by linarith [Real.exp_pos (-r)])) hg_int
      have h2 : (∫ r in s..(s + 1 / 2), (1 : ℝ)) ≤ ∫ r in s..(s + 1 / 2), g r :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hg_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
            (Set.uIcc_of_le hs1.2 ▸ ⟨by linarith, by linarith [hs.2]⟩))) fun r hr ↦ by
          have he : (1 / 2 : ℝ) ≤ Real.exp (-1 * (r - s)) := by
            rw [neg_one_mul]; exact hexp_ge (r - s) (by linarith [hr.2])
          dsimp only [g]; nlinarith [Real.exp_pos (-r)]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2; linarith
    set α := brOptAlpha awareWitnessSIR awareWitnessCoeffs 0 awareWitnessZ awareWitnessPI 1
      s (awareWitnessU 0 .S s)
    dsimp only [brHjbRHS]
    change (49 / 200 : ℝ) ≤
      -(1 * α * Real.exp (-s) * (awareWitnessU 0 .S s - awareWitnessU 0 .I s) +
        max (1 * awareWitnessU 0 .S s - 1 / 10) 0 - 2 * (1 - α) ^ 2 -
        1 * (1 / 10) * Real.exp (-s))
    rw [max_eq_right (by linarith [huS_le s hs1])]
    have hexp_s : (1 / 2 : ℝ) ≤ Real.exp (-s) := hexp_ge s hs.2
    have hmul : (1 / 5 : ℝ) ≤ Real.exp (-s) * (awareWitnessU 0 .I s - awareWitnessU 0 .S s) := by
      have : (2 / 5 : ℝ) ≤ awareWitnessU 0 .I s - awareWitnessU 0 .S s := by linarith [huS_le s hs1]
      nlinarith
    have hα_nn : 0 ≤ α := (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1
    have hprod : (1 / 5 : ℝ) * α ≤
        α * Real.exp (-s) * (awareWitnessU 0 .I s - awareWitnessU 0 .S s) := by
      nlinarith
    nlinarith [sq_nonneg (α - 19 / 20)]
  have hsub_le : (∫ s in (0 : ℝ)..(1 / 2), -brHjbRHS awareWitnessSIR awareWitnessCoeffs 0
      awareWitnessZ awareWitnessPI 1 s (awareWitnessU 0 .S s)) ≤ awareWitnessU 0 .S 0 := by
    rw [huS_eq]
    refine intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num) ?_ hf_int
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hf_nn s ⟨hs.1.le, hs.2⟩
  have hlow := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
    intervalIntegrable_const (hf_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
      (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨by norm_num, by norm_num⟩))) hge
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow; linarith

/-- Joint non-vacuity witness for the population-awareness MFNE and bang-bang theorems: on
`(awareWitnessSIR, awareWitnessCoeffs)`, `(awareWitnessU, awareWitnessP)` induces an admissible
bang-bang `IsAwareMFNE` with a strictly interior switching time `t₁ 0 ∈ (0, 1)`, exact threshold
hitting `u_S(t₁ 0) = c_ν / κ`, unclamped optimal socialization, and value-function equality. -/
theorem awareWitness_bang_bang_mfne :
    let Z : Fin 1 → ℝ → ℝ := fun k t ↦
      meanFieldAggregate awareWitnessSIR (fun l ↦ awareWitnessSIR.guideline l .I)
        awareWitnessP t k
    ∃ (uHat : Fin 1 → EpidemicControl awareWitnessSIR.horizon) (t₁ : Fin 1 → ℝ),
      (∀ k, t₁ k ∈ Set.Ioo (0 : ℝ) awareWitnessSIR.horizon) ∧
      (∀ k, awareWitnessU k .S (t₁ k) =
        awareWitnessSIR.vaccineCost k / awareWitnessSIR.vaccineEfficacy k) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon,
        (uHat k).vaccine t = if t < t₁ k then 1 else 0) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon,
        (uHat k).social .S t = unclampedOptAlpha awareWitnessSIR k Z awareWitnessU t) ∧
      IsAwareMFNE awareWitnessSIR awareWitnessCoeffs uHat Z awareWitnessP ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) awareWitnessSIR.horizon, ∀ e : EpidemicState,
        awareWitnessU k e t =
          awareValueFunction awareWitnessSIR awareWitnessCoeffs k Z
            (compositeInfected awareWitnessSIR awareWitnessP) 1 t e) := by
  have hsol := isClampedAwareFBODESolution_awareWitness
  obtain ⟨-, -, t₁, ht₁_mem, hopt, hhit, -⟩ :=
    aware_charac_bang_bang awareWitnessSIR awareWitnessCoeffs isAwareShortTime_awareWitness hsol
  obtain ⟨uHat, huHat_eq, hmfne, hval⟩ := mfne_of_isClampedAwareFBODESolution_of_bang_bang
    awareWitnessSIR awareWitnessCoeffs isAwareShortTime_awareWitness hsol
  have ht₁_pos : 0 < t₁ 0 := by
    have h0 := hopt 0 0 ⟨le_rfl, zero_le_one⟩
    have hvac0 : optVac awareWitnessSIR 0 awareWitnessU 0 = 1 :=
      ite_eq_left (by
        change (1 / 10 : ℝ) < 1 * awareWitnessU 0 .S 0; linarith [awareWitnessU_S_zero_gt])
    rw [hvac0] at h0
    by_contra hle; rw [ite_eq_right hle] at h0; norm_num at h0
  refine ⟨uHat, t₁, fun k ↦ ?_, fun k ↦ ?_, fun k t ht ↦ ?_, fun k t ht ↦ ?_, hmfne, hval⟩
  · obtain rfl : k = 0 := Fin.eq_zero k; exact ⟨ht₁_pos, (ht₁_mem 0).2⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    exact hhit 0 (by
      change (1 / 10 : ℝ) / 1 ≤ awareWitnessU 0 .S 0; linarith [awareWitnessU_S_zero_gt])
  · rw [(huHat_eq k).2.2.2]; exact hopt k t ht
  · rw [(huHat_eq k).1]
    exact clampedOptAlpha_eq_unclamped awareWitnessSIR k
      (unclampedOptAlpha_awareWitness_mem_Icc k ht)

/-- Instantiation of the unconditional best-response jump-time comparison on the single-population
benchmark `tableOneShortHorizonSIR 1 zero_lt_one` with awareness coefficients
`tableOneAwarenessCoeffs (1 / 10)` and constant positive prevalence `(Z, P_I) = (1/100, 1/100)`. -/
theorem tableOne_aware_best_response_jump_time_ge_baseline :
    let G := tableOneShortHorizonSIR 1 zero_lt_one
    let A := tableOneAwarenessCoeffs (1 / 10) (by norm_num)
    let Z : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1 / 100
    let P_I : ℝ → ℝ := fun _ ↦ 1 / 100
    ∃ t_base ∈ Set.Ico (0 : ℝ) G.horizon, ∃ t_aware ∈ Set.Ico (0 : ℝ) G.horizon,
      (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.vaccineCost 0 < G.vaccineEfficacy 0 * valueFunction G 0 Z t .S ↔ t < t_base) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.vaccineCost 0 < G.vaccineEfficacy 0 * awareValueFunction G A 0 Z P_I 1 t .S ↔
          t < t_aware) ∧
      t_base ≤ t_aware :=
  aware_best_response_jump_time_ge_baseline (tableOneShortHorizonSIR 1 zero_lt_one)
    (tableOneAwarenessCoeffs (1 / 10) (by norm_num)) isAwareShortTime_tableOne_tenth 0
    continuousOn_const (fun _ _ ↦ by norm_num) continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)

end JointWitnesses

end Papers.arxiv_2604_22946
