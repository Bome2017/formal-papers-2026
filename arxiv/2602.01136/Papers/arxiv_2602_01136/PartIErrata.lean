module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "A Unified Matrix-Spectral
   Framework for Stability and Interpretability in Deep Learning", arXiv:2602.01136 (v1),
   https://arxiv.org/abs/2602.01136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01136.Errata
public import Papers.arxiv_2602_01136.StabilityProfile

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Source Discrepancy Counterexample for Theorem 4.1 Part (i)

This module formalizes a Lean 4 counterexample, in Lean with standard axioms, to Theorem 4.1 Part
(i) of `preprint.tex`
(`arXiv:2602.01136v1`). Using an everywhere-differentiable hidden activation `oscAct` with bounded
first derivative `|oscAct'(t)| ≤ 2` whose second derivative blows up as `t → 0`, together with
quadratic loss and compact convex input support `closedBall 0 1`, the parameter loss Hessian
`H_\theta(x, y)` has unbounded top eigenvalue near `x = 0`, forcing
`\mathfrak{S}(f_\theta; \mu, \nu) = +\infty`.

## Main declarations

* `Papers.arxiv_2602_01136.oscAct`, `Papers.arxiv_2602_01136.differentiable_oscAct`, and
  `Papers.arxiv_2602_01136.abs_deriv_oscAct_le` — everywhere-differentiable oscillatory
  activation with uniformly bounded first derivative and unbounded second derivative near `0`.
* `Papers.arxiv_2602_01136.oscSpec` and `Papers.arxiv_2602_01136.oscParams` — depth-2
  `1 → 1 → 1` MLP specification and unit-weight zero-bias parameters.
* `Papers.arxiv_2602_01136.thm_unified_matrix_stability_part_i_non_c2_counterexample` —
  witness showing `globalStabilityIndexENN oscSpec oscParams quadLoss1D ![0] μ ν = ⊤` under all
  standing regularity and bounded-support assumptions when hidden activations are not `C^2`.

## Source correspondence

Addresses Theorem 4.1 Part (i) (`\label{thm:unified-matrix-stability}`, Section 4.1) of
`preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### Oscillatory `C^1` activation with unbounded second derivative near `0` -/

/-- Everywhere-differentiable activation `t ↦ (t^2 / (1 + t^2)) * sin(1 / t)` (extended by `0` at
`0`) with bounded first derivative and unbounded second derivative near `0`. -/
noncomputable def oscAct (t : ℝ) : ℝ :=
  if t = 0 then 0 else (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t)

/-- Definitional equation for `oscAct`. -/
theorem oscAct_def (t : ℝ) :
    oscAct t = if t = 0 then 0 else (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t) := rfl

private lemma oscAct_zero : oscAct 0 = 0 := by simp [oscAct_def]

private lemma oscAct_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    oscAct t = (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t) := by simp [oscAct_def, ht]

private noncomputable def oscActFormula (t : ℝ) : ℝ :=
  (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t)

private noncomputable def oscActDerivFormula (t : ℝ) : ℝ :=
  ((2 * t) / (1 + t ^ 2) ^ 2) * Real.sin (1 / t) - (1 / (1 + t ^ 2)) * Real.cos (1 / t)

private noncomputable def oscActSecondDerivFormula (t : ℝ) : ℝ :=
  (2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3) * Real.sin (1 / t) -
    ((2 * t) / (1 + t ^ 2) ^ 2) * (Real.cos (1 / t) / t ^ 2) +
    ((2 * t) / (1 + t ^ 2) ^ 2) * Real.cos (1 / t) -
    (1 / (1 + t ^ 2)) * (Real.sin (1 / t) / t ^ 2)

private lemma abs_oscAct_le_one (t : ℝ) : |oscAct t| ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht, oscAct_zero]
  · rw [oscAct_of_ne_zero ht, abs_mul, abs_div, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    have h1 : t ^ 2 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
      (by simpa using Real.abs_sin_le_one (1 / t))

private lemma hasDerivAt_one_div {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
  simpa only [one_div] using (hasDerivAt_inv ht).congr_deriv (by ring)

private lemma hasDerivAt_sin_one_div {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s)) (Real.cos (1 / t) * (-1 / t ^ 2)) t :=
  (Real.hasDerivAt_sin (1 / t)).comp t (hasDerivAt_one_div ht)

private lemma hasDerivAt_cos_one_div {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (1 / s)) (Real.sin (1 / t) / t ^ 2) t :=
  ((Real.hasDerivAt_cos (1 / t)).comp t (hasDerivAt_one_div ht)).congr_deriv (by ring)

private lemma hasDerivAt_oscActFormula {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscActFormula (oscActDerivFormula t) t := by
  have hden0 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hrat : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2)) ((2 * t) / (1 + t ^ 2) ^ 2) t :=
    (hnum.div hden hden0).congr_deriv (by field_simp [hden0]; ring)
  refine (hrat.mul (hasDerivAt_sin_one_div ht)).congr_deriv ?_
  dsimp only [oscActDerivFormula]; field_simp [ht, hden0]; ring

private lemma hasDerivAt_oscActDerivFormula {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscActDerivFormula (oscActSecondDerivFormula t) t := by
  have hden0 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : ((1 + t ^ 2) ^ 2 : ℝ) ≠ 0 := by positivity
  have h1num : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h1den : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
    have hsq : (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) = fun s ↦ (1 + s ^ 2) * (1 + s ^ 2) :=
      funext fun s ↦ sq _
    rw [hsq]; exact (hd.mul hd).congr_deriv (by ring)
  have h1rat : HasDerivAt (fun s : ℝ ↦ (2 * s) / (1 + s ^ 2) ^ 2)
      (2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3) t :=
    (h1num.div h1den hden2).congr_deriv (by field_simp [hden0]; ring)
  have h2rat : HasDerivAt (fun s : ℝ ↦ 1 / (1 + s ^ 2)) (-(2 * t) / (1 + t ^ 2) ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).div hd hden0).congr_deriv (by field_simp [hden0]; ring)
  refine ((h1rat.mul (hasDerivAt_sin_one_div ht)).sub
    (h2rat.mul (hasDerivAt_cos_one_div ht))).congr_deriv ?_
  dsimp only [oscActSecondDerivFormula]; field_simp [ht, hden0]; ring

private lemma hasDerivAt_oscAct_zero : HasDerivAt oscAct 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [smul_eq_mul, zero_add, oscAct_zero, sub_zero, oscAct_of_ne_zero hh, Real.norm_eq_abs]
    have heq : h⁻¹ * ((h ^ 2 / (1 + h ^ 2)) * Real.sin (1 / h)) =
        h * (1 / (1 + h ^ 2)) * Real.sin (1 / h) := by field_simp [hh]
    rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + h ^ 2))]
    have h1 : 1 / (1 + h ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [sq_nonneg h])
    calc |h| * (1 / (1 + h ^ 2)) * |Real.sin (1 / h)| ≤ |h| * 1 * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = |h| := by ring
  · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma contDiffAt_oscAct_of_ne_zero {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ⊤ oscAct t := by
  have hrat : ContDiff ℝ ⊤ (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2)) :=
    (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun _ ↦ by positivity
  have hsin : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ Real.sin (1 / s)) t :=
    (Real.contDiff_sin.contDiffAt).comp t (contDiffAt_const.div contDiffAt_id ht)
  refine (hrat.contDiffAt.mul hsin).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs; exact oscAct_of_ne_zero hs

private lemma hasDerivAt_oscAct_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscAct (oscActDerivFormula t) t :=
  (hasDerivAt_oscActFormula ht).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_ne.mem_nhds ht) fun _ hs ↦ oscAct_of_ne_zero hs)

/-- `oscAct` is differentiable everywhere on `ℝ`. -/
theorem differentiable_oscAct : Differentiable ℝ oscAct := by
  intro t
  by_cases ht : t = 0
  · subst ht; exact hasDerivAt_oscAct_zero.differentiableAt
  · exact (contDiffAt_oscAct_of_ne_zero ht).differentiableAt (by simp)

/-- The first derivative of `oscAct` satisfies `|deriv oscAct t| ≤ 2` everywhere on `ℝ`. -/
theorem abs_deriv_oscAct_le (t : ℝ) : |deriv oscAct t| ≤ 2 := by
  by_cases ht : t = 0
  · subst ht; rw [hasDerivAt_oscAct_zero.deriv]; norm_num
  · rw [(hasDerivAt_oscAct_of_ne_zero ht).deriv, oscActDerivFormula]
    have h1 : |2 * t| ≤ (1 + t ^ 2) ^ 2 := by
      have h2t : |2 * t| ≤ 1 + t ^ 2 := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (t - 1)]
        · rw [abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg (t + 1)]
      nlinarith [sq_nonneg t]
    have h2 : |2 * t| / (1 + t ^ 2) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h1
    have h3 : 1 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [sq_nonneg t])
    calc |((2 * t) / (1 + t ^ 2) ^ 2) * Real.sin (1 / t) - (1 / (1 + t ^ 2)) * Real.cos (1 / t)|
        ≤ |((2 * t) / (1 + t ^ 2) ^ 2) * Real.sin (1 / t)| +
            |(1 / (1 + t ^ 2)) * Real.cos (1 / t)| := abs_sub _ _
      _ = (|2 * t| / (1 + t ^ 2) ^ 2) * |Real.sin (1 / t)| +
            (1 / (1 + t ^ 2)) * |Real.cos (1 / t)| := by
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2),
            abs_of_pos (by positivity : 0 < 1 + t ^ 2), abs_one]
      _ ≤ 1 * 1 + 1 * 1 :=
          add_le_add (mul_le_mul h2 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
            (mul_le_mul h3 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
      _ = 2 := by norm_num

/-! ### Depth-2 MLP specification and counterexample to Theorem 4.1 Part (i) -/

/-- Depth-2 `1 → 1 → 1` MLP specification with oscillatory `C^1` hidden activation `oscAct`. -/
noncomputable abbrev oscSpec : MLPSpec ℝ 2 where
  width _ := 1
  activation _ := oscAct

/-- Unit-weight zero-bias parameters for `oscSpec`. -/
noncomputable def oscParams : oscSpec.Parameters := fun _ ↦ (1, 0)

private noncomputable abbrev oW1 : oscSpec.ParameterIndex := ⟨0, .inl (0, 0)⟩
private noncomputable abbrev oB1 : oscSpec.ParameterIndex := ⟨0, .inr 0⟩
private noncomputable abbrev oW2 : oscSpec.ParameterIndex := ⟨1, .inl (0, 0)⟩
private noncomputable abbrev oB2 : oscSpec.ParameterIndex := ⟨1, .inr 0⟩

private lemma mlpEuclidean_osc_toParameters (η : EuclideanSpace ℝ oscSpec.ParameterIndex)
    (x : EuclideanSpace ℝ (Fin 1)) :
    mlpEuclidean oscSpec (toParameters oscSpec η) x 0 =
      η oW2 * oscAct (η oW1 * x 0 + η oB1) + η oB2 := by
  rw [mlpEuclidean_succ]
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, toParameters_apply_fst, toParameters_apply_snd]
  have h1 : evalPrefixEuclidean oscSpec (toParameters oscSpec η) (Fin.last 1).castSucc x 0 =
      oscAct (η oW1 * x 0 + η oB1) := by
    change evalPrefixEuclidean oscSpec (toParameters oscSpec η) (Fin.succ 0) x 0 = _
    rw [evalPrefixEuclidean_succ, PiLp.toLp_apply,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, MLPSpec.layerActivation_castSucc]
    simp [preActivation_apply, Matrix.mulVec, dotProduct]
  rw [h1]; rfl

private lemma mlpEuclidean_oscParams (x : EuclideanSpace ℝ (Fin 1)) :
    mlpEuclidean oscSpec oscParams x 0 = oscAct (x 0) := by
  have h := mlpEuclidean_osc_toParameters (ofParameters oscSpec oscParams) x
  rw [toParameters_ofParameters] at h; simpa [oscParams] using h

private lemma mlpEuclidean_oscParams_add_b1 (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    mlpEuclidean oscSpec
      (toParameters oscSpec (ofParameters oscSpec oscParams + s • EuclideanSpace.single oB1 1))
      x 0 = oscAct (x 0 + s) := by
  rw [mlpEuclidean_osc_toParameters]
  have hne1 : oW1 ≠ oB1 := by intro h; simp at h
  have hne2 : oW2 ≠ oB1 := by intro h; simp at h
  have hne3 : oB2 ≠ oB1 := by intro h; simp at h
  simp [oscParams, hne1, hne2, hne3]

private lemma support_volume_restrict_closedBall_fin1 :
    ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.closedBall 0 1)).support =
      Metric.closedBall 0 1 := by
  apply Set.Subset.antisymm
  · intro x hx; by_contra hxnot
    have ho : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hp := (Measure.mem_support_iff_forall x).mp hx _ (ho.mem_nhds hxnot)
    rw [Measure.restrict_apply ho.measurableSet, Set.compl_inter_self, measure_empty] at hp
    exact hp.ne rfl
  · intro x hx; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVopen x hxV
    let m : ℝ := min (r / 2) (1 / 2)
    have hm_pos : 0 < m := lt_min (half_pos hr_pos) (by norm_num)
    have hx_le : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    let z : EuclideanSpace ℝ (Fin 1) := (1 - m) • x
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      have hm_le : m ≤ 1 / 2 := min_le_right _ _
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    have hz_V : z ∈ V := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, show z - x = (-m) • x from by
        dsimp [z]; rw [sub_smul, one_smul, neg_smul]; abel]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hm_pos.le]
      exact ((mul_le_mul_of_nonneg_left hx_le hm_pos.le).trans_eq (mul_one m)).trans_lt
        ((min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos))
    exact ((Metric.isOpen_ball.inter hVopen).measure_pos volume ⟨z, hz_ball, hz_V⟩).trans_le
      ((measure_mono (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ V)
        (t := V ∩ Metric.closedBall 0 1) fun w hw ↦
          ⟨hw.2, Metric.ball_subset_closedBall hw.1⟩).trans
        ((Measure.restrict_apply hVopen.measurableSet).symm.trans_le (measure_mono hVU)))

private lemma quadLoss1D_eq (yhat y : EuclideanSpace ℝ (Fin 1)) :
    quadLoss1D yhat y = (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 := rfl

private lemma quadLoss1D_contDiff_and_bounds (y : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ ⊤ (fun yhat ↦ quadLoss1D yhat y) ∧
      (∀ yhat, ‖fderiv ℝ (fun z ↦ quadLoss1D z y) yhat‖ ≤ ‖yhat - y‖) ∧
      (∀ yhat, ‖fderiv ℝ (fderiv ℝ (fun z ↦ quadLoss1D z y)) yhat‖ ≤ 1) := by
  have hquad : (fun yhat : EuclideanSpace ℝ (Fin 1) ↦ quadLoss1D yhat y) =
      fun yhat ↦ (1 / 2 : ℝ) * ⟪yhat - y, yhat - y⟫_ℝ := by
    ext yhat; rw [quadLoss1D_eq, real_inner_self_eq_norm_sq]
  have hcd : ContDiff ℝ ⊤ (fun yhat ↦ quadLoss1D yhat y) := by
    rw [hquad]
    exact contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
  have hfderiv : ∀ yhat, HasFDerivAt (fun z ↦ quadLoss1D z y) (innerSL ℝ (yhat - y)) yhat := by
    intro yhat
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z - y)
        (ContinuousLinearMap.id ℝ _) yhat := (hasFDerivAt_id yhat).sub_const y
    refine (((hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ congrFun hquad z)).congr_fderiv ?_
    ext v
    simp [inner_sub_left, inner_sub_right, real_inner_comm yhat v, real_inner_comm y v]; ring
  refine ⟨hcd, fun yhat ↦ ?_, fun yhat ↦ ?_⟩
  · rw [(hfderiv yhat).fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      abs_real_inner_le_norm (yhat - y) v
  · have heq : fderiv ℝ (fun z ↦ quadLoss1D z y) = fun z ↦ innerSL ℝ (z - y) :=
      funext fun z ↦ (hfderiv z).fderiv
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ innerSL ℝ (z - y))
        (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) yhat :=
      (((innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt).sub_const _).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ show innerSL ℝ (z - y) = innerSL ℝ z - innerSL ℝ y from
          map_sub (innerSL ℝ) z y)
    rw [heq, h2.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [innerSL_apply_norm, one_mul]

private noncomputable def oscNode (k : ℕ) : ℝ :=
  1 / ((2 * (k : ℝ) + 1 / 2) * Real.pi)

private lemma oscNode_pos_and_le_half {k : ℕ} (hk : 1 ≤ k) :
    0 < oscNode k ∧ oscNode k ≤ 1 / 2 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : 2 ≤ (2 * (k : ℝ) + 1 / 2) * Real.pi := by nlinarith
  refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
  rw [oscNode, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith

private lemma oscNode_trig (k : ℕ) :
    Real.sin (1 / oscNode k) = 1 ∧ Real.cos (1 / oscNode k) = 0 := by
  have harg : 1 / oscNode k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
    rw [oscNode, one_div_one_div]; ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  exact ⟨rfl, rfl⟩

private lemma oscAct_second_deriv_at_node {k : ℕ} (hk : 1 ≤ k) :
    deriv (deriv oscAct) (oscNode k) =
      2 * (1 - 3 * oscNode k ^ 2) / (1 + oscNode k ^ 2) ^ 3 -
        1 / (oscNode k ^ 2 * (1 + oscNode k ^ 2)) := by
  have ht0 : oscNode k ≠ 0 := (oscNode_pos_and_le_half hk).1.ne'
  obtain ⟨hsin, hcos⟩ := oscNode_trig k
  have hev : deriv oscAct =ᶠ[𝓝 (oscNode k)] oscActDerivFormula :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ht0) fun _ hs ↦
      (hasDerivAt_oscAct_of_ne_zero hs).deriv
  rw [hev.deriv_eq, (hasDerivAt_oscActDerivFormula ht0).deriv, oscActSecondDerivFormula, hsin, hcos]
  field_simp [ht0, show (1 + oscNode k ^ 2 : ℝ) ≠ 0 by positivity]; ring

private lemma lossHessian_symmMaxEigenvalue_ge_node {k : ℕ} (hk : 1 ≤ k) :
    let x_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![oscNode k]
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    1 / (2 * oscNode k ^ 2) - 2 ≤
      symmMaxEigenvalue (lossHessian oscSpec oscParams quadLoss1D x_k y₀) := by
  intro x_k y₀
  obtain ⟨ht_pos, ht_half⟩ := oscNode_pos_and_le_half hk
  have ht0 : oscNode k ≠ 0 := ht_pos.ne'
  have hx0 : x_k.ofLp 0 = oscNode k := rfl
  have hy0' : y₀.ofLp 0 = 2 := rfl
  let P := EuclideanSpace ℝ oscSpec.ParameterIndex
  let η₀ : P := ofParameters oscSpec oscParams
  let e₀ : P := EuclideanSpace.single oB1 1
  let F : P → ℝ := exampleLossParam oscSpec quadLoss1D x_k y₀
  let U : Set P := {η : P | η oW1 * oscNode k + η oB1 ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) oW1).mul continuous_const).add
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) oB1))
  have hη₀_U : η₀ ∈ U := by
    change η₀ oW1 * oscNode k + η₀ oB1 ≠ 0
    simp [η₀, oscParams, ofParameters_apply_inl, ofParameters_apply_inr, ht0]
  have hF_c2_on : ∀ η ∈ U, ContDiffAt ℝ 2 F η := by
    intro η hη
    change η oW1 * oscNode k + η oB1 ≠ 0 at hη
    let G : P → ℝ := fun ζ ↦
      (1 / 2 : ℝ) * (ζ oW2 * oscActFormula (ζ oW1 * oscNode k + ζ oB1) + ζ oB2 - 2) ^ 2
    have hact_form : ContDiffAt ℝ ⊤ oscActFormula (η oW1 * oscNode k + η oB1) :=
      ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun _ ↦ by
        positivity).contDiffAt.mul
        ((Real.contDiff_sin.contDiffAt).comp _ (contDiffAt_const.div contDiffAt_id hη))
    have hpre_cd : ContDiff ℝ ⊤ (fun ζ : P ↦ ζ oW1 * oscNode k + ζ oB1) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : oscSpec.ParameterIndex ↦ ℝ) oW1).contDiff.mul
        contDiff_const).add
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : oscSpec.ParameterIndex ↦ ℝ) oB1).contDiff
    have hG_cd : ContDiffAt ℝ 2 G η :=
      (contDiffAt_const.mul
        (((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : oscSpec.ParameterIndex ↦ ℝ) oW2).contDiff.contDiffAt).mul
          (hact_form.comp η hpre_cd.contDiffAt)).add
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : oscSpec.ParameterIndex ↦ ℝ) oB2).contDiff.contDiffAt)).sub
          contDiffAt_const |>.pow 2)).of_le (by simp)
    refine hG_cd.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hη] with ζ (hζ : ζ oW1 * oscNode k + ζ oB1 ≠ 0)
    dsimp only [F, G]
    rw [exampleLossParam_def, quadLoss1D_eq, PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply,
      mlpEuclidean_osc_toParameters, hx0, hy0', oscAct_of_ne_zero hζ]
    simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]; rfl
  have hF_diff_nhds : ∀ᶠ η in 𝓝 η₀, DifferentiableAt ℝ F η :=
    Filter.Eventually.mono (hU_open.mem_nhds hη₀_U) fun η hη ↦
      (hF_c2_on η hη).differentiableAt (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (gradient F) η₀ :=
    ((hF_c2_on η₀ hη₀_U).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heig := inner_toEuclideanLin_le_symmMaxEigenvalue
    (lossHessian_isSymm oscSpec oscParams quadLoss1D x_k y₀ hF_diff_nhds hgrad_diff) e₀
  have he₀ : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
  rw [he₀, one_pow, mul_one] at heig
  let γ : ℝ → P := fun s ↦ η₀ + s • e₀
  have hγ : ∀ s : ℝ, HasDerivAt γ e₀ s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const e₀).const_add η₀
  have hFγ_eq : (F ∘ γ) = fun s : ℝ ↦ (1 / 2 : ℝ) * (oscAct (oscNode k + s) - 2) ^ 2 := by
    ext s; change exampleLossParam oscSpec quadLoss1D x_k y₀ (η₀ + s • e₀) = _
    rw [exampleLossParam_def, quadLoss1D_eq, PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply,
      mlpEuclidean_oscParams_add_b1]
    simp [x_k, y₀, Real.sq_sqrt (sq_nonneg _)]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = η₀ := by simp [γ]
  have hd1_ev : deriv (F ∘ γ) =ᶠ[𝓝 0] fun s : ℝ ↦ ⟪e₀, gradient F (γ s)⟫_ℝ := by
    filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (hγ0 ▸ hF_diff_nhds)] with s hs
    have hcomp : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ s) e₀) s :=
      hs.hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [hcomp.deriv, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have hd2_line : HasDerivAt (fun s : ℝ ↦ gradient F (γ s))
      ((lossHessian oscSpec oscParams quadLoss1D x_k y₀).toEuclideanLin e₀) 0 := by
    have h1 : HasFDerivAt (gradient F)
        (lossHessian oscSpec oscParams quadLoss1D x_k y₀).toEuclideanLin.toContinuousLinearMap
        (γ 0) := by
      rw [hγ0, toContinuousLinearMap_toEuclideanLin_lossHessian]; exact hgrad_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 (hγ 0)
  have hd2_inner : HasDerivAt (fun s : ℝ ↦ ⟪e₀, gradient F (γ s)⟫_ℝ)
      ⟪e₀, (lossHessian oscSpec oscParams quadLoss1D x_k y₀).toEuclideanLin e₀⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ e₀).hasFDerivAt.comp_hasDerivAt 0 hd2_line
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (oscAct (oscNode k + s) - 2) ^ 2
  have hquad_form : ⟪e₀, (lossHessian oscSpec oscParams quadLoss1D x_k y₀).toEuclideanLin e₀⟫_ℝ =
      deriv (deriv g) 0 := by
    change ⟪e₀, (lossHessian oscSpec oscParams quadLoss1D x_k y₀).toEuclideanLin e₀⟫_ℝ =
      deriv (deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * (oscAct (oscNode k + s) - 2) ^ 2)) 0
    rw [← hFγ_eq, hd1_ev.deriv_eq, hd2_inner.deriv]
  have hshift : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ oscNode k + u) 1 s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_add (oscNode k)
  have hg_d1 : ∀ s : ℝ, HasDerivAt g ((oscAct (oscNode k + s) - 2) * deriv oscAct (oscNode k +
    s)) s :=
    fun s ↦ (((((differentiable_oscAct (oscNode k + s)).hasDerivAt.comp s (hshift s)).sub_const
      2).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp; ring)
  have hd_osc_at : HasDerivAt (deriv oscAct) (deriv (deriv oscAct) (oscNode k)) (oscNode k) := by
    have hd_ev : deriv oscAct =ᶠ[𝓝 (oscNode k)] oscActDerivFormula :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds ht0) fun _ hs ↦
        (hasDerivAt_oscAct_of_ne_zero hs).deriv
    have hd := (hasDerivAt_oscActDerivFormula ht0).congr_of_eventuallyEq hd_ev
    rwa [hd.deriv]
  have hd_osc2 : HasDerivAt (fun s : ℝ ↦ deriv oscAct (oscNode k + s))
      (deriv (deriv oscAct) (oscNode k)) 0 := by
    have hd0 : HasDerivAt (deriv oscAct) (deriv (deriv oscAct) (oscNode k)) (oscNode k + 0) := by
      simpa only [add_zero] using hd_osc_at
    simpa [Function.comp_def] using hd0.comp 0 (hshift 0)
  have hg_d2 : HasDerivAt (deriv g)
      (deriv oscAct (oscNode k) * deriv oscAct (oscNode k) +
        (oscAct (oscNode k) - 2) * deriv (deriv oscAct) (oscNode k)) 0 := by
    have ha0 : HasDerivAt (fun u : ℝ ↦ oscAct (oscNode k +
      u) - 2) (deriv oscAct (oscNode k)) 0 := by
      have hd0 : HasDerivAt oscAct (deriv oscAct (oscNode k)) (oscNode k + 0) := by
        simpa only [add_zero] using (differentiable_oscAct (oscNode k)).hasDerivAt
      simpa [Function.comp_def] using (hd0.comp 0 (hshift 0)).sub_const 2
    refine ((ha0.mul hd_osc2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [Pi.mul_apply]; exact (hg_d1 s).deriv)).congr_deriv ?_
    simp
  have hg_val : deriv (deriv g) 0 =
      deriv oscAct (oscNode k) ^ 2 +
        (oscAct (oscNode k) - 2) * deriv (deriv oscAct) (oscNode k) := by
    rw [hg_d2.deriv, sq]
  have hact_le : oscAct (oscNode k) - 2 ≤ -1 := by
    linarith [(abs_le.mp (abs_oscAct_le_one (oscNode k))).2]
  have hd2_formula := oscAct_second_deriv_at_node hk
  have hterm1_le : 2 * (1 - 3 * oscNode k ^ 2) / (1 + oscNode k ^ 2) ^ 3 ≤ 2 := by
    have hnum_le : 2 * (1 - 3 * oscNode k ^ 2) ≤ 2 := by nlinarith [sq_nonneg (oscNode k)]
    have hden_ge : 1 ≤ (1 + oscNode k ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg (oscNode k)])
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsq : oscNode k ^ 2 ≤ 1 / 4 := by nlinarith
  have hterm2_ge : 1 / (2 * oscNode k ^ 2) ≤ 1 / (oscNode k ^ 2 * (1 + oscNode k ^ 2)) :=
    one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (by nlinarith [ht_half] : 1 + oscNode k ^ 2 ≤ 2)
        (sq_nonneg (oscNode k))).trans_eq (mul_comm _ 2))
  have hneg_d2 : 1 / (2 * oscNode k ^ 2) - 2 ≤ -deriv (deriv oscAct) (oscNode k) := by linarith
  have hpos_rhs : 0 ≤ 1 / (2 * oscNode k ^ 2) - 2 := by
    have h2 : (2 : ℝ) ≤ 1 / (2 * oscNode k ^ 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hprod_ge : 1 / (2 * oscNode k ^ 2) - 2 ≤
      (oscAct (oscNode k) - 2) * deriv (deriv oscAct) (oscNode k) := by
    have hrew : (oscAct (oscNode k) - 2) * deriv (deriv oscAct) (oscNode k) =
        (2 - oscAct (oscNode k)) * (-deriv (deriv oscAct) (oscNode k)) := by ring
    rw [hrew]; nlinarith
  have hsq_nn : 0 ≤ deriv oscAct (oscNode k) ^ 2 := sq_nonneg _
  linarith

/-- Non-`C^2` counterexample to Theorem 4.1 Part (i):
under bounded-derivative differentiable activations, bounded convex input support `closedBall 0 1`,
and `C^2` loss with bounded gradient and Hessian on the data support,
`globalStabilityIndexENN` can equal `⊤`. -/
theorem thm_unified_matrix_stability_part_i_non_c2_counterexample :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (Metric.closedBall 0 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (WithLp.toLp 2 ![(2 : ℝ)])
    (∀ j, Differentiable ℝ (oscSpec.activation j)) ∧
    (∀ j t, |deriv (oscSpec.activation j) t| ≤ 2) ∧
    (μ.support = Metric.closedBall 0 1 ∧ Bornology.IsBounded μ.support ∧ Convex ℝ μ.support) ∧
    (∀ x y, (x, y) ∈ (μ.prod ν).support →
      ContDiffAt ℝ 2 (fun yhat ↦ quadLoss1D yhat y) (mlpEuclidean oscSpec oscParams x)) ∧
    (∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fun yhat ↦ quadLoss1D yhat y) (mlpEuclidean oscSpec oscParams x)‖ ≤ 3 ∧
        ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ quadLoss1D yhat y)) (mlpEuclidean oscSpec oscParams x)‖ ≤
          1) ∧
    globalStabilityIndexENN oscSpec oscParams quadLoss1D ![0] μ ν = ⊤ := by
  intro μ ν
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hsupp_μ : μ.support = Metric.closedBall 0 1 := support_volume_restrict_closedBall_fin1
  have hsupp_prod : (μ.prod ν).support =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ
        ({WithLp.toLp 2 ![(2 : ℝ)]} : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [support_prod_eq_of_sfinite μ ν, hsupp_μ, Measure.support_dirac, closure_singleton]
  refine ⟨fun _ ↦ differentiable_oscAct, fun _ t ↦ abs_deriv_oscAct_le t,
    ⟨hsupp_μ, hsupp_μ ▸ Metric.isBounded_closedBall, hsupp_μ ▸ convex_closedBall 0 1⟩,
    fun x y _ ↦ ((quadLoss1D_contDiff_and_bounds y).1.contDiffAt).of_le (by simp),
    fun x y hxy ↦ ?_, ?_⟩
  · rw [hsupp_prod] at hxy
    have hy : y = WithLp.toLp 2 ![(2 : ℝ)] := by simpa using hxy.2
    subst hy
    obtain ⟨_, hgrad_b, hhess_b⟩ := quadLoss1D_contDiff_and_bounds (WithLp.toLp 2 ![(2 : ℝ)])
    refine ⟨(hgrad_b _).trans ?_, hhess_b _⟩
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, abs_abs, mlpEuclidean_oscParams]
    simp only [Matrix.cons_val_zero]
    have ha1 := abs_oscAct_le_one (x 0)
    calc |oscAct (x 0) - 2| ≤ |oscAct (x 0)| + |2| := abs_sub _ _
      _ ≤ 1 + 2 := by linarith [show |(2 : ℝ)| = 2 by norm_num]
      _ = 3 := by norm_num
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    let k : ℕ := Nat.ceil ((r : ℝ) ^ 2 + 3) + 1
    have hk1 : 1 ≤ k := by omega
    let x_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![oscNode k]
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    have hx_mem : (x_k, y₀) ∈ (μ.prod ν).support := by
      rw [hsupp_prod]
      refine ⟨?_, by simp [y₀]⟩
      obtain ⟨ht0, ht_half⟩ := oscNode_pos_and_le_half hk1
      rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp [x_k, abs_of_pos ht0]
      linarith
    have hge : 1 / (2 * oscNode k ^ 2) - 2 ≤
        symmMaxEigenvalue (lossHessian oscSpec oscParams quadLoss1D x_k y₀) :=
      lossHessian_symmMaxEigenvalue_ge_node hk1
    have hinv_ge : 2 * ((r : ℝ) ^ 2 + 2) ≤ 1 / (2 * oscNode k ^ 2) := by
      have hk_ge : (r : ℝ) ^ 2 + 3 ≤ (k : ℝ) := by
        dsimp [k]; push_cast; linarith [Nat.le_ceil ((r : ℝ) ^ 2 + 3)]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hbase : 2 * (k : ℝ) ≤ (2 * (k : ℝ) + 1 / 2) * Real.pi := by nlinarith
      have hinv : 1 / (2 * oscNode k ^ 2) = ((2 * (k : ℝ) + 1 / 2) * Real.pi) ^ 2 / 2 := by
        rw [oscNode]; field_simp
      rw [hinv]; nlinarith
    have hr_le : (r : ℝ) ≤
        Real.sqrt (symmMaxEigenvalue (lossHessian oscSpec oscParams quadLoss1D x_k y₀)) := by
      rw [← Real.sqrt_sq (NNReal.coe_nonneg r)]
      have hr2_nn : (0 : ℝ) ≤ (r : ℝ) ^ 2 + 2 := by positivity
      exact Real.sqrt_le_sqrt (by linarith)
    have hscale : (r : ℝ) ≤ pointwiseStabilityScale oscSpec oscParams quadLoss1D ![0] x_k y₀ := by
      rw [pointwiseStabilityScale_def]
      exact hr_le.trans (le_max_of_le_right (le_max_right _ _))
    rw [← ENNReal.ofReal_coe_nnreal, globalStabilityIndexENN_def]
    exact (ENNReal.ofReal_le_ofReal hscale).trans (le_sSup ⟨(x_k, y₀), hx_mem, rfl⟩)

end Papers.arxiv_2602_01136
