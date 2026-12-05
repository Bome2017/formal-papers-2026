module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.LimitingMirrorFlow
public import Papers.arxiv_2606_23198.MirrorFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Running Example: Logistic Differential Equation

This module formalizes under standard Lean axioms the five running-example installments for the
logistic differential equation `x'(t) = x(t) * (1 - x(t))` (`x ≥ 0`), realizing it both as a
smooth entropic mirror flow on `EuclideanSpace ℝ (Fin 1)` and as a singular-initialization limit
converging to the indicator mirror flow on `[0, ∞)` (both via `limiting_mirrorFlow_of_ker_eq_bot`
and via direct closed-form asymptotics).

## Main declarations

* `Papers.arxiv_2606_23198.logisticLoss`,
  `Papers.arxiv_2606_23198.entropicPotential1D`,
  `Papers.arxiv_2606_23198.logisticSigmoid`: 1D quadratic loss `ℓ(x) = (x - 1)^2 / 2`, entropic
  potential `h(x) = x log x - x + ι_{[0,∞)}(x)`, Fenchel conjugate `h^*(w) = exp w`, and logistic
  sigmoid `f(t) = (1 + e^{-t})⁻¹`.
* `Papers.arxiv_2606_23198.isSmoothMirrorFlowWithPrimal_logisticSigmoid`: verification of the
  smooth entropic mirror flow along `w(t) = log (f(t - t₀))`, `x(t) = f(t - t₀)`.
* `Papers.arxiv_2606_23198.subdiff_indicatorFun_Ici`,
  `Papers.arxiv_2606_23198.isMirrorFlowWithPrimal_indicator_Ici_iff`,
  `Papers.arxiv_2606_23198.logisticLimitDual`,
  `Papers.arxiv_2606_23198.logisticLimitPrimal`,
  `Papers.arxiv_2606_23198.isMirrorFlowWithPrimal_logisticLimit`: complementarity characterization
  of the limiting indicator mirror flow and verification of the piecewise-linear/piecewise-constant
  solution `w̄(t) = min(-1 + t, 0)`, `x̄(t) = 1_{t ≥ 1}`.
* `Papers.arxiv_2606_23198.supportFun_Ici`,
  `Papers.arxiv_2606_23198.subdiff_supportFun_Ici`,
  `Papers.arxiv_2606_23198.ae_eq_logisticLimitPrimal_of_isMirrorFlow`: support-function
  dual minimization characterization of the limiting primal variable.
* `Papers.arxiv_2606_23198.tendsto_norm_log_nhdsGT`,
  `Papers.arxiv_2606_23198.limiting_mirrorFlow_logistic`,
  `Papers.arxiv_2606_23198.tendsto_rescaled_logisticSigmoid_nhdsGT`: verification of the
  `x₀^ε = ε` scaling limit both via the general limiting theorem and directly.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{ex:logistic-1}` (lines 126–142): `logisticLoss`, `entropicPotential1D`,
  `logisticSigmoid`, `isSmoothMirrorFlowWithPrimal_logisticSigmoid`.
* `\label{ex:logistic-2}` (lines 155–180) and `\label{eq:logistic-primal}` (line 171):
  `subdiff_indicatorFun_Ici`, `isMirrorFlowWithPrimal_indicator_Ici_iff`, `logisticLimitDual`,
  `logisticLimitPrimal`, `isMirrorFlowWithPrimal_logisticLimit`.
* `\label{ex:logistic-3}` (lines 227–245): `supportFun_Ici`, `subdiff_supportFun_Ici`,
  `ae_eq_logisticLimitPrimal_of_isMirrorFlow`.
* `\label{sec:limiting}` / `\label{ex:logistic-4}` (lines 254–258) and `\label{ex:logistic-5}`
  (lines 310–320): `tendsto_norm_log_nhdsGT`, `limiting_mirrorFlow_logistic`,
  `tendsto_rescaled_logisticSigmoid_nhdsGT`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

section LogisticExample

private noncomputable def proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma proj0_apply (x : EuclideanSpace ℝ (Fin 1)) : proj0 x = x 0 := rfl

private lemma toEuclideanLin_one_fin1 :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id := by
  ext v i; simp [Matrix.toEuclideanLin]

private lemma inner_fin1 (a b : EuclideanSpace ℝ (Fin 1)) : ⟪a, b⟫_ℝ = a 0 * b 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma norm_fin1 (a : EuclideanSpace ℝ (Fin 1)) : ‖a‖ = |a 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma convex_nonneg_fin1 : Convex ℝ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
  (convex_Ici (0 : ℝ)).linear_preimage proj0.toLinearMap

private lemma isClosed_nonneg_fin1 : IsClosed {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
  isClosed_Ici.preimage proj0.continuous

/-- The 1D logistic quadratic loss `ℓ(x) = (1/2) * (x - 1)^2` on `EuclideanSpace ℝ (Fin 1)`,
expressed via `quadLoss` with `M = 1`, `q = 1`, `c = 1/2`. -/
noncomputable def logisticLoss : EuclideanSpace ℝ (Fin 1) → ℝ :=
  quadLoss (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) (1 / 2)

/-- Evaluation of `logisticLoss` on `x : EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =] theorem logisticLoss_apply (x : EuclideanSpace ℝ (Fin 1)) :
    logisticLoss x = (1 / 2 : ℝ) * (x 0 - 1) ^ 2 := by
  simp only [logisticLoss, quadLoss_apply, toEuclideanLin_one_fin1, LinearMap.id_apply, inner_fin1]
  change (1 / 2 : ℝ) * (x 0 * x 0) - 1 * x 0 + 1 / 2 = (1 / 2 : ℝ) * (x 0 - 1) ^ 2
  ring

/-- The 1D entropic mirror potential `h(x) = x₀ log x₀ - x₀` on `{x | 0 ≤ x₀}` and `⊤` outside,
embedded on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def entropicPotential1D : EuclideanSpace ℝ (Fin 1) → EReal :=
  fun x ↦ if 0 ≤ x 0 then ((x 0 * Real.log (x 0) - x 0 : ℝ) : EReal) else ⊤

/-- Explicit evaluation of `entropicPotential1D` when `0 ≤ x 0`. -/
@[simp] theorem entropicPotential1D_of_nonneg {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 ≤ x 0) :
    entropicPotential1D x = ((x 0 * Real.log (x 0) - x 0 : ℝ) : EReal) :=
  ite_eq_left_iff.2 fun h ↦ absurd hx h

/-- Explicit evaluation of `entropicPotential1D` when `x 0 < 0`. -/
@[simp] theorem entropicPotential1D_of_neg {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 < 0) :
    entropicPotential1D x = ⊤ :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)

/-- Effective domain of `entropicPotential1D`: `effDom entropicPotential1D = {x | 0 ≤ x 0}`. -/
@[simp] theorem effDom_entropicPotential1D :
    effDom entropicPotential1D = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by
  ext x; by_cases hx : 0 ≤ x 0
  · rw [mem_effDom_iff, entropicPotential1D_of_nonneg hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [mem_effDom_iff, entropicPotential1D_of_neg (not_le.1 hx)]
    simp [hx]

/-- Closedness of `effDom entropicPotential1D`. -/
theorem isClosed_effDom_entropicPotential1D : IsClosed (effDom entropicPotential1D) := by
  rw [effDom_entropicPotential1D]; exact isClosed_nonneg_fin1

/-- `entropicPotential1D` belongs to `Γ₀(EuclideanSpace ℝ (Fin 1))`. -/
theorem isGammaZero_entropicPotential1D : IsGammaZero entropicPotential1D := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r * Real.log r - r) (Ici 0) :=
    (Real.continuous_mul_log.sub continuous_id).continuousOn
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun r ↦ r * Real.log r - r) :=
    Real.convexOn_mul_log.sub (concaveOn_id (convex_Ici 0))
  have hconv_E : ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}
      (fun x ↦ x 0 * Real.log (x 0) - x 0) :=
    ⟨convex_nonneg_fin1, fun _ hx _ hy _ _ ha hb hab ↦ hconv.2 hx hy ha hb hab⟩
  have hcont_E : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * Real.log (x 0) - x 0)
      {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    hcont.comp proj0.continuous.continuousOn (fun _ hx ↦ hx)
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩, ?_, ?_⟩
  · by_cases hx : 0 ≤ x 0
    · rw [entropicPotential1D_of_nonneg hx]; exact EReal.coe_ne_bot _
    · rw [entropicPotential1D_of_neg (not_le.1 hx)]; exact ne_of_beq_false rfl
  · rw [entropicPotential1D_of_nonneg (by simp)]; exact EReal.coe_ne_top _
  · have hrew : {p : EuclideanSpace ℝ (Fin 1) × ℝ | entropicPotential1D p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ (Fin 1) × ℝ | p.1 ∈ {x | 0 ≤ x 0} ∧
          p.1 0 * Real.log (p.1 0) - p.1 0 ≤ p.2} := by
      ext ⟨x, r⟩; by_cases hx : 0 ≤ x 0
      · rw [Set.mem_ofPred_eq, entropicPotential1D_of_nonneg hx, EReal.coe_le_coe_iff]
        simp [hx]
      · rw [Set.mem_ofPred_eq, entropicPotential1D_of_neg (not_le.1 hx)]
        simp [hx]
    rw [hrew]
    exact hconv_E.convex_epigraph
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    induction y with
    | bot =>
        have hmt : entropicPotential1D ⁻¹' Iic ⊥ = ∅ := by
          ext x; by_cases hx : 0 ≤ x 0
          · rw [Set.mem_preimage, Set.mem_Iic, le_bot_iff, entropicPotential1D_of_nonneg hx,
              Set.mem_empty_iff_false, iff_false]
            exact EReal.coe_ne_bot _
          · rw [Set.mem_preimage, Set.mem_Iic, le_bot_iff, entropicPotential1D_of_neg (not_le.1 hx)]
            simp
        rw [hmt]; exact isClosed_empty
    | top => rw [Iic_top, preimage_univ]; exact isClosed_univ
    | coe r =>
        have hpre : entropicPotential1D ⁻¹' Iic (r : EReal) =
            {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} ∩
              (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * Real.log (x 0) - x 0) ⁻¹' Iic r := by
          ext x; by_cases hx : 0 ≤ x 0
          · rw [Set.mem_preimage, Set.mem_Iic, entropicPotential1D_of_nonneg hx,
              EReal.coe_le_coe_iff]
            simp [hx]
          · rw [Set.mem_preimage, Set.mem_Iic, entropicPotential1D_of_neg (not_le.1 hx)]
            simp [hx]
        rw [hpre]
        exact hcont_E.preimage_isClosed_of_isClosed isClosed_nonneg_fin1 isClosed_Iic

/-- Fenchel conjugate of `entropicPotential1D`: `(entropicPotential1D)^*(w) = exp (w 0)`. -/
@[simp] theorem fenchelConj_entropicPotential1D (w : EuclideanSpace ℝ (Fin 1)) :
    fenchelConj entropicPotential1D w = (Real.exp (w 0) : EReal) := by
  rw [fenchelConj_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : 0 ≤ x 0
    · rw [entropicPotential1D_of_nonneg hx, inner_fin1, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      by_cases hx0 : x 0 = 0
      · simp [hx0, (Real.exp_pos _).le]
      · have hx_pos : 0 < x 0 := lt_of_le_of_ne hx (Ne.symm hx0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (w 0)) hx_pos)
        have hexp_eq : Real.log (Real.exp (w 0) / x 0) = w 0 - Real.log (x 0) := by
          rw [Real.log_div (Real.exp_pos _).ne' hx_pos.ne', Real.log_exp]
        rw [hexp_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
        rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hx_pos.ne'] at hmul
        linarith
    · rw [entropicPotential1D_of_neg (not_le.1 hx)]
      simp
  · let x_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Real.exp (w 0))
    have hx_nn : 0 ≤ x_star 0 := (Real.exp_pos _).le
    have hval : ((⟪w, x_star⟫_ℝ : EReal) - entropicPotential1D x_star) =
        (Real.exp (w 0) : EReal) := by
      rw [entropicPotential1D_of_nonneg hx_nn, inner_fin1]
      have hx0 : x_star 0 = Real.exp (w 0) := rfl
      rw [hx0, Real.log_exp, ← EReal.coe_sub]
      norm_cast; ring
    exact hval ▸ le_iSup (fun x ↦ (⟪w, x⟫_ℝ : EReal) - entropicPotential1D x) x_star

/-- `effDom (fenchelConj entropicPotential1D) = Set.univ`. -/
@[simp] theorem effDom_fenchelConj_entropicPotential1D :
    effDom (fenchelConj entropicPotential1D) = Set.univ := by
  ext w; simp

/-- Logistic sigmoid function `f(t) = (1 + exp (-t))⁻¹`. -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Positivity of `logisticSigmoid`. -/
theorem logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t := by
  unfold logisticSigmoid; positivity

/-- Strict upper bound `logisticSigmoid t < 1`. -/
theorem logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 := by
  unfold logisticSigmoid
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (-t)))

/-- Derivative ODE `logisticSigmoid' t = logisticSigmoid t * (1 - logisticSigmoid t)`. -/
theorem hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid t * (1 - logisticSigmoid t)) t := by
  have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (0 + Real.exp (-t) * -1) t :=
      (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_neg t).exp)
    convert h1 using 1; ring
  change HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-s))⁻¹) _ t
  convert hd.inv hne using 1
  dsimp only [logisticSigmoid]
  field_simp [hne]; ring

private lemma hasDerivAt_log_logisticSigmoid_vec (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log (logisticSigmoid (s - t₀))))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - logisticSigmoid (t - t₀))) t := by
  have hs_pos : 0 < logisticSigmoid (t - t₀) := logisticSigmoid_pos (t - t₀)
  have hsub : HasDerivAt (fun s : ℝ ↦ logisticSigmoid (s - t₀))
      (logisticSigmoid (t - t₀) * (1 - logisticSigmoid (t - t₀))) t := by
    have h := (hasDerivAt_logisticSigmoid (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)
    change HasDerivAt (fun s ↦ logisticSigmoid (s - t₀)) _ t at h
    simpa only [mul_one] using h
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (logisticSigmoid (s - t₀)))
      (1 - logisticSigmoid (t - t₀)) t := by
    have h1 := hsub.log hs_pos.ne'
    convert h1 using 1
    field_simp [hs_pos.ne']
  have hlin : (fun s : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log (logisticSigmoid (s - t₀)))) =
      fun s ↦ Real.log (logisticSigmoid (s - t₀)) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext s i; simp
  rw [hlin]
  convert hlog.smul_const (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) using 1
  ext i; simp

/-- For any `t₀ : ℝ`, `w(t) = log (logisticSigmoid (t - t₀))` and `x(t) = logisticSigmoid (t - t₀)`
satisfy the smooth mirror flow with entropic potential `entropicPotential1D` and quadratic loss
`logisticLoss`. -/
theorem isSmoothMirrorFlowWithPrimal_logisticSigmoid (t₀ : ℝ) :
    IsSmoothMirrorFlowWithPrimal entropicPotential1D
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
      (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
      (fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.log (logisticSigmoid (t - t₀))))
      (fun t ↦ WithLp.toLp 2 (fun _ ↦ logisticSigmoid (t - t₀))) := by
  rw [isSmoothMirrorFlowWithPrimal_def]
  intro t _
  have hs_pos : 0 < logisticSigmoid (t - t₀) := logisticSigmoid_pos (t - t₀)
  have hder_w := hasDerivAt_log_logisticSigmoid_vec t₀ t
  refine ⟨hder_w.differentiableAt, ?_, ?_⟩
  · rw [hder_w.deriv]
    ext i
    simp [gradQuadLoss_apply]
  · have hnhds : effDom entropicPotential1D ∈
        𝓝 (WithLp.toLp 2 (fun _ : Fin 1 ↦ logisticSigmoid (t - t₀))) := by
      rw [effDom_entropicPotential1D]
      have hopen : IsOpen (proj0 ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage proj0.continuous
      have hmem : proj0 ⁻¹' Ioi (0 : ℝ) ∈
          𝓝 (WithLp.toLp 2 (fun _ : Fin 1 ↦ logisticSigmoid (t - t₀))) :=
        hopen.mem_nhds (by simpa [proj0_apply] using hs_pos)
      exact Filter.mem_of_superset hmem fun y hy ↦ (mem_Ioi.1 hy).le
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (entropicPotential1D y).toReal)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log (logisticSigmoid (t - t₀))))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ logisticSigmoid (t - t₀))) := by
      have h1d : HasDerivAt (fun r : ℝ ↦ r * Real.log r - r) (Real.log (logisticSigmoid (t - t₀)))
          (logisticSigmoid (t - t₀)) := by
        have hmul := (Real.hasDerivAt_mul_log hs_pos.ne').sub (hasDerivAt_id _)
        convert hmul using 1
        · ext r; simp only [Pi.sub_apply, id_eq]
        · ring
      have hcomp := h1d.comp_hasFDerivAt
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ logisticSigmoid (t - t₀)))
        proj0.hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      have hEq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (entropicPotential1D y).toReal) =ᶠ[
          𝓝 (WithLp.toLp 2 (fun _ : Fin 1 ↦ logisticSigmoid (t - t₀)))]
          fun y ↦ y 0 * Real.log (y 0) - y 0 := by
        refine eventually_of_mem hnhds fun y hy ↦ ?_
        have hy0 : 0 ≤ y 0 := by simpa [effDom_entropicPotential1D] using hy
        change (entropicPotential1D y).toReal = y 0 * Real.log (y 0) - y 0
        rw [entropicPotential1D_of_nonneg hy0, EReal.toReal_coe]
      refine (hcomp.congr_of_eventuallyEq hEq).congr_fderiv ?_
      ext y; simp [inner_fin1, proj0_apply]
    refine ⟨?_, hgrad⟩
    rw [effDom_entropicPotential1D]; exact hs_pos.le

/-- Explicit subdifferential of the nonnegative half-line indicator `ι_{[0,∞)}` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem subdiff_indicatorFun_Ici (x : EuclideanSpace ℝ (Fin 1)) :
    subdiff (indicatorFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) x =
      if 0 < x 0 then {0} else if x 0 = 0 then {w | w 0 ≤ 0} else ∅ := by
  ext w; rw [mem_subdiff_iff]
  split_ifs with hx_pos hx_zero
  · have hx_nn : 0 ≤ x 0 := hx_pos.le
    rw [indicatorFun_of_mem (Set.mem_ofPred_eq ▸ hx_nn), Set.mem_singleton_iff]
    constructor
    · intro h
      ext i; fin_cases i
      have h1 := h.2.2 (WithLp.toLp 2 (fun _ ↦ 2 * x 0))
      have h2 := h.2.2 (WithLp.toLp 2 (fun _ ↦ (0 : ℝ)))
      have hy1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x 0)) ∈
          {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := by simp; linarith
      have hy2 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) ∈
          {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := by simp
      rw [indicatorFun_of_mem hy1, zero_add, inner_fin1, PiLp.sub_apply] at h1
      rw [indicatorFun_of_mem hy2, zero_add, inner_fin1, PiLp.sub_apply] at h2
      have h1' : w 0 * (2 * x 0 - x 0) ≤ 0 := by exact_mod_cast h1
      have h2' : w 0 * (0 - x 0) ≤ 0 := by exact_mod_cast h2
      have hw0 : w 0 = 0 := by nlinarith
      exact hw0
    · rintro rfl
      refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ ?_⟩
      by_cases hy : 0 ≤ y 0
      · rw [indicatorFun_of_mem (Set.mem_ofPred_eq ▸ hy)]; simp
      · rw [indicatorFun_of_notMem (show y ∉ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} from hy)]
        exact le_top
  · rw [indicatorFun_of_mem (Set.mem_ofPred_eq ▸ hx_zero.ge), Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 := h.2.2 (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
      have hy1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
          {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := by simp
      rw [indicatorFun_of_mem hy1, zero_add, inner_fin1, PiLp.sub_apply] at h1
      have h1' : w 0 * (1 - x 0) ≤ 0 := by exact_mod_cast h1
      rw [hx_zero, sub_zero, mul_one] at h1'
      exact h1'
    · intro hw
      refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ ?_⟩
      by_cases hy : 0 ≤ y 0
      · rw [indicatorFun_of_mem (Set.mem_ofPred_eq ▸ hy), zero_add, inner_fin1, PiLp.sub_apply,
          hx_zero, sub_zero]
        exact EReal.coe_le_coe_iff.2 (mul_nonpos_of_nonpos_of_nonneg hw hy)
      · rw [indicatorFun_of_notMem (show y ∉ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} from hy)]
        exact le_top
  · have hx_lt : x 0 < 0 := lt_of_le_of_ne (not_lt.1 hx_pos) hx_zero
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro _ htop
    exact absurd (indicatorFun_of_notMem (show x ∉ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} from
      not_le.2 hx_lt)) htop

/-- **Complementarity characterization of the limiting indicator mirror flow:**
`IsMirrorFlowWithPrimal` for `ι_{[0,∞)}` and `logisticLoss` holds iff for a.e. `t ≥ 0`,
`w'(t) = 1 - x(t)`, `w(t) ≤ 0`, `x(t) ≥ 0`, and `w(t) * x(t) = 0`. -/
theorem isMirrorFlowWithPrimal_indicator_Ici_iff (w x : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsMirrorFlowWithPrimal (indicatorFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0})
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
        (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) w x ↔
      ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        DifferentiableAt ℝ w t ∧ deriv w t 0 = 1 - x t 0 ∧
          w t 0 ≤ 0 ∧ 0 ≤ x t 0 ∧ w t 0 * x t 0 = 0 := by
  rw [isMirrorFlowWithPrimal_def]
  refine eventually_congr (Eventually.of_forall fun t ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨hd, hw⟩
    rw [subdiff_indicatorFun_Ici] at hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp) hd) 0
      simpa [gradQuadLoss_apply, toEuclideanLin_one_fin1] using h1
    · split_ifs at hw with hx1 hx2
      · simp only [Set.mem_singleton_iff] at hw; simp [hw]
      · exact hw
      · simp at hw
    · split_ifs at hw with hx1 hx2
      · exact hx1.le
      · exact hx2.ge
      · simp at hw
    · split_ifs at hw with hx1 hx2
      · simp only [Set.mem_singleton_iff] at hw; simp [hw]
      · simp [hx2]
      · simp at hw
  · rintro ⟨hd0, hw0, hx0, hmul⟩
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i; simpa [gradQuadLoss_apply, toEuclideanLin_one_fin1] using hd0
    · rw [subdiff_indicatorFun_Ici]
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd hx_eq h.ne),
          ite_eq_left_iff.2 (fun h ↦ absurd hx_eq.symm h)]
        exact hw0
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hx_pos h), Set.mem_singleton_iff]
        ext i; fin_cases i
        exact (mul_eq_zero.1 hmul).resolve_right hx_pos.ne'

/-- Explicit piecewise-linear limiting dual trajectory `w̄(t) = min (-1 + t) 0`. -/
noncomputable def logisticLimitDual (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ min (-1 + t) 0)

/-- Explicit piecewise-constant limiting primal trajectory `x̄(t) = if t < 1 then 0 else 1`. -/
noncomputable def logisticLimitPrimal (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if t < 1 then 0 else 1)

/-- `logisticLimitDual` is `1`-Lipschitz on `[0, ∞)` and solves `IsMirrorFlowWithPrimal` for
`ι_{[0,∞)}` and `logisticLoss` with primal `logisticLimitPrimal`. -/
theorem isMirrorFlowWithPrimal_logisticLimit :
    LipschitzOnWith 1 logisticLimitDual (Ici 0) ∧
      logisticLimitDual 0 = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) ∧
      IsMirrorFlowWithPrimal (indicatorFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0})
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
        (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) logisticLimitDual logisticLimitPrimal := by
  refine ⟨LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ ?_, by ext i; simp [logisticLimitDual], ?_⟩
  · rw [dist_eq_norm, norm_fin1, NNReal.coe_one, one_mul, Real.dist_eq]
    have hdiff : (logisticLimitDual s - logisticLimitDual t) 0 =
        min (-1 + s) 0 - min (-1 + t) 0 := rfl
    rw [hdiff]
    rcases le_total (-1 + s) 0 with hs | hs <;> rcases le_total (-1 + t) 0 with ht | ht
    · rw [min_eq_left hs, min_eq_left ht]; ring_nf; rfl
    · rw [min_eq_left hs, min_eq_right ht, abs_le]
      have hst : s ≤ t := by linarith
      rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hs, min_eq_left ht, abs_le]
      have hts : t ≤ s := by linarith
      rw [abs_of_nonneg (sub_nonneg.2 hts)]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hs, min_eq_right ht, sub_self, abs_zero]; exact abs_nonneg _
  · rw [isMirrorFlowWithPrimal_indicator_Ici_iff, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      ae_restrict_iff' measurableSet_Ioi]
    have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) :=
      ae_iff.2 (by simp [measure_singleton])
    filter_upwards [hne1] with t ht_ne _
    rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
    · have hlin : logisticLimitDual =ᶠ[𝓝 t] fun s ↦ WithLp.toLp 2 (fun _ ↦ -1 + s) := by
        filter_upwards [isOpen_Iio.mem_nhds ht_lt] with s hs
        ext i; simp [logisticLimitDual, min_eq_left (by linarith [mem_Iio.1 hs] : -1 + s ≤ 0)]
      have hder : HasDerivAt (fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -1 + s))
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) t := by
        have heq : (fun s : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -1 + s)) =
            fun s ↦ (-1 + s) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext s i; simp
        rw [heq]
        convert ((hasDerivAt_const t (-1 : ℝ)).add (hasDerivAt_id t)).smul_const
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) using 1
        · simp
        · ext i; simp
      have hdw := hder.congr_of_eventuallyEq hlin
      refine ⟨hdw.differentiableAt, ?_, ?_, ?_, ?_⟩
      · simp [hdw.deriv, logisticLimitPrimal, ht_lt]
      · exact min_le_right _ _
      · simp [logisticLimitPrimal, ht_lt]
      · simp [logisticLimitPrimal, ht_lt]
    · have hlin : logisticLimitDual =ᶠ[𝓝 t] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht_gt] with s hs
        ext i; simp [logisticLimitDual, min_eq_right (by linarith [mem_Ioi.1 hs] : 0 ≤ -1 + s)]
      have hdw : HasDerivAt logisticLimitDual 0 t :=
        (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).congr_of_eventuallyEq hlin
      refine ⟨hdw.differentiableAt, ?_, ?_, ?_, ?_⟩
      · simp [hdw.deriv, logisticLimitPrimal, not_lt.2 ht_gt.le]
      · exact min_le_right _ _
      · simp [logisticLimitPrimal, not_lt.2 ht_gt.le]
      · simp [logisticLimitDual, min_eq_right (by linarith : 0 ≤ -1 + t)]

/-- Explicit support function `σ_{[0,∞)} = ι_{(-∞,0]}` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem supportFun_Ici (w : EuclideanSpace ℝ (Fin 1)) :
    supportFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} w = if w 0 ≤ 0 then 0 else ⊤ := by
  rw [supportFun_apply]
  split_ifs with hw
  · refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
    · rw [inner_fin1]
      exact EReal.coe_le_coe_iff.2 (mul_nonpos_of_nonpos_of_nonneg hw hy)
    · have h0 := le_biSup (fun y : EuclideanSpace ℝ (Fin 1) ↦ (⟪w, y⟫_ℝ : EReal))
        (show (0 : EuclideanSpace ℝ (Fin 1)) ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} by simp)
      simpa using h0
  · rw [not_le] at hw
    by_contra hne
    have h0 : (0 : EReal) ≤ ⨆ y ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}, (⟪w, y⟫_ℝ : EReal) := by
      have hb := le_biSup (fun y : EuclideanSpace ℝ (Fin 1) ↦ (⟪w, y⟫_ℝ : EReal))
        (show (0 : EuclideanSpace ℝ (Fin 1)) ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} by simp)
      simpa using hb
    have hlt_top : (⨆ y ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}, (⟪w, y⟫_ℝ : EReal)) < ⊤ :=
      lt_top_iff_ne_top.2 hne
    set S := ⨆ y ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}, (⟪w, y⟫_ℝ : EReal)
    have hS_eq : S = (S.toReal : EReal) :=
      (EReal.coe_toReal hne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)).symm
    let N : ℝ := max 0 ((S.toReal + 1) / w 0)
    have hN : (WithLp.toLp 2 (fun _ : Fin 1 ↦ N)) ∈
        {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := by simp [N]
    have h1 := le_biSup (fun y : EuclideanSpace ℝ (Fin 1) ↦ (⟪w, y⟫_ℝ : EReal)) hN
    change (⟪w, WithLp.toLp 2 (fun _ : Fin 1 ↦ N)⟫_ℝ : EReal) ≤ S at h1
    rw [hS_eq, inner_fin1, EReal.coe_le_coe_iff] at h1
    have hmul : w 0 * ((S.toReal + 1) / w 0) ≤ w 0 * N :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hw.le
    rw [mul_div_cancel₀ _ hw.ne'] at hmul
    change S.toReal + 1 ≤ w 0 * N at hmul
    linarith

/-- Explicit subdifferential of the support function `σ_{[0,∞)}` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem subdiff_supportFun_Ici (w : EuclideanSpace ℝ (Fin 1)) :
    subdiff (supportFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) w =
      if w 0 < 0 then {0} else if w 0 = 0 then {x | 0 ≤ x 0} else ∅ := by
  have hGamma : IsGammaZero (indicatorFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) :=
    isGammaZero_indicatorFun ⟨0, by simp⟩ convex_nonneg_fin1 isClosed_nonneg_fin1
  ext x
  have hrec := hGamma.mem_subdiff_iff_mem_subdiff_fenchelConj (x := x) (w := w)
  rw [fenchelConj_indicatorFun] at hrec
  change x ∈ subdiff (supportFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) w ↔ _
  by_cases hw_lt : w 0 < 0
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hw_lt h), Set.mem_singleton_iff,
      ← hrec, subdiff_indicatorFun_Ici]
    split_ifs with hx_pos hx_zero
    · simp only [Set.mem_singleton_iff]; constructor
      · rintro rfl; simp at hw_lt
      · rintro rfl; simp at hx_pos
    · simp only [Set.mem_ofPred_eq]; constructor
      · intro _; ext i; fin_cases i; exact hx_zero
      · rintro rfl; exact hw_lt.le
    · simp only [Set.mem_empty_iff_false, false_iff]
      rintro rfl; exact hx_zero rfl
  · by_cases hw_zero : w 0 = 0
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hw_lt),
        ite_eq_left_iff.2 (fun h ↦ absurd hw_zero h)]
      change (x ∈ subdiff (supportFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) w ↔ 0 ≤ x 0)
      rw [← hrec, subdiff_indicatorFun_Ici]
      split_ifs with hx_pos hx_zero
      · simp only [Set.mem_singleton_iff]; constructor
        · intro _; exact hx_pos.le
        · intro _; ext i; fin_cases i; exact hw_zero
      · simp only [Set.mem_ofPred_eq]; constructor
        · intro _; exact hx_zero.ge
        · intro _; exact hw_zero.le
      · simp only [Set.mem_empty_iff_false, false_iff, not_le]
        exact lt_of_le_of_ne (not_lt.1 hx_pos) hx_zero
    · have hw_pos : 0 < w 0 := lt_of_le_of_ne (not_lt.1 hw_lt) (Ne.symm hw_zero)
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hw_lt),
        ite_eq_right_iff.2 (fun h ↦ absurd h hw_zero)]
      simp only [Set.mem_empty_iff_false, iff_false]
      rw [← hrec, subdiff_indicatorFun_Ici]
      split_ifs with hx_pos hx_zero
      · simp only [Set.mem_singleton_iff]; intro h; rw [h] at hw_pos; simp at hw_pos
      · simp only [Set.mem_ofPred_eq]; linarith
      · simp

/-- **Uniqueness of the limiting primal trajectory:** any primal trajectory associated with a
Lipschitz mirror flow for `ι_{[0,∞)}` and `logisticLoss` starting at `w₀ = -1` equals `0` a.e. on
`[0, 1)` and `1` a.e. on `[1, ∞)`, i.e. coincides a.e. with `logisticLimitPrimal`. -/
theorem ae_eq_logisticLimitPrimal_of_isMirrorFlow {w x : ℝ → EuclideanSpace ℝ (Fin 1)}
    {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0))
    (hw0 : w 0 = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)))
    (hx : IsMirrorFlowWithPrimal (indicatorFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0})
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
      (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) w x) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), x t = logisticLimitPrimal t := by
  have hM : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hker : LinearMap.ker (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = ⊥ := by
    rw [toEuclideanLin_one_fin1]; exact LinearMap.ker_id
  have hC_gamma : IsGammaZero
      (indicatorFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) :=
    isGammaZero_indicatorFun ⟨0, by simp⟩ convex_nonneg_fin1 isClosed_nonneg_fin1
  have hlim := isMirrorFlowWithPrimal_logisticLimit
  exact ae_eq_primal_of_ker_eq_bot_euclidean hC_gamma hM hker
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)))
    hLip hlim.1 hw0 hlim.2.1 hx hlim.2.2

/-- Singular-initialization scaling asymptotics `‖log ε‖ → +∞` and `‖log ε‖⁻¹ • log ε → -1` as
`ε → 0⁺` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem tendsto_norm_log_nhdsGT :
    Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖) (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖⁻¹ •
          WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)))) := by
  have hnorm_eq : ∀ ε : ℝ, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖ = |Real.log ε| :=
    fun ε ↦ norm_fin1 _
  have hlog_bot : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖)
      (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [hnorm_eq]
    exact tendsto_abs_atBot_atTop.comp hlog_bot
  refine ⟨h1, ?_⟩
  have hev : (fun ε : ℝ ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖⁻¹ •
      WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, hnorm_eq]
    have hdiv : |Real.log ε|⁻¹ * Real.log ε = -1 := by
      rw [abs_of_neg hlog_neg]; field_simp [hlog_neg.ne]
    exact hdiv
  exact tendsto_const_nhds.congr' hev.symm

/-- **General limiting mirror-flow theorem instantiated on the logistic differential equation:**
direct instantiation of `limiting_mirrorFlow_of_ker_eq_bot` on `entropicPotential1D` and
`logisticLoss` from `x₀^ε = ε` (`w₀^ε = log ε`), yielding uniform convergence of the rescaled dual
flow to `logisticLimitDual` and `L²([0, S], s ds)` primal convergence to `logisticLimitPrimal`. -/
theorem limiting_mirrorFlow_logistic {S : ℝ} (hS : 0 < S) :
    TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖)
        (fun ε t ↦ WithLp.toLp 2
          (fun _ : Fin 1 ↦ Real.log (logisticSigmoid (t - Real.log (ε⁻¹ - 1))))))
      logisticLimitDual (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
        s * ‖rescaledPrimal (fun ε ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε)‖)
          (fun ε t ↦ WithLp.toLp 2
            (fun _ : Fin 1 ↦ logisticSigmoid (t - Real.log (ε⁻¹ - 1)))) ε s -
          logisticLimitPrimal s‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hM : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hker : LinearMap.ker (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = ⊥ := by
    rw [toEuclideanLin_one_fin1]; exact LinearMap.ker_id
  have hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
          Real.log (logisticSigmoid (t - Real.log (ε⁻¹ - 1))))) (Ici 0)) ∧
        WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log (logisticSigmoid (0 - Real.log (ε⁻¹ - 1)))) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.log ε) ∧
        IsMirrorFlowWithPrimal entropicPotential1D (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
          (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
          (fun t ↦ WithLp.toLp 2
            (fun _ ↦ Real.log (logisticSigmoid (t - Real.log (ε⁻¹ - 1)))))
          (fun t ↦ WithLp.toLp 2 (fun _ ↦ logisticSigmoid (t - Real.log (ε⁻¹ - 1)))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have h1m : 0 < ε⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hε.1).2 hε.2)
    refine ⟨⟨1, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩, ?_,
      (isSmoothMirrorFlowWithPrimal_logisticSigmoid (Real.log (ε⁻¹ - 1))).isMirrorFlowWithPrimal
        isGammaZero_entropicPotential1D.convex_epigraph isGammaZero_entropicPotential1D.ne_bot⟩
    · have hder_b : ∀ r ∈ Ici (0 : ℝ),
          ‖deriv (fun τ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
            Real.log (logisticSigmoid (τ - Real.log (ε⁻¹ - 1))))) r‖ ≤ (1 : ℝ) := by
        intro r _
        have hs_pos := logisticSigmoid_pos (r - Real.log (ε⁻¹ - 1))
        have hs_lt := logisticSigmoid_lt_one (r - Real.log (ε⁻¹ - 1))
        rw [(hasDerivAt_log_logisticSigmoid_vec (Real.log (ε⁻¹ - 1)) r).deriv, norm_fin1]
        change |1 - logisticSigmoid (r - Real.log (ε⁻¹ - 1))| ≤ 1
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hmv := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun τ _ ↦ (hasDerivAt_log_logisticSigmoid_vec (Real.log (ε⁻¹ - 1)) τ).differentiableAt)
        hder_b ht hs
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hmv
    · ext i; simp only [logisticSigmoid, zero_sub, neg_neg, Real.exp_log h1m]
      have heq : (1 + (ε⁻¹ - 1))⁻¹ = ε := by
        have hne : ε ≠ 0 := hε.1.ne'
        field_simp [hne]; ring
      exact congrArg Real.log heq
  have hwBar₀_sub : WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈
      subdiffDom (supportFun (effDom entropicPotential1D)) := by
    rw [effDom_entropicPotential1D, mem_subdiffDom_iff, subdiff_supportFun_Ici,
      ite_eq_left_iff.2 (fun h ↦ absurd (by simp : (-1 : ℝ) < 0) h)]
    exact Set.singleton_nonempty 0
  have haff_top : affineSpan ℝ (effDom (supportFun (effDom entropicPotential1D))) = ⊤ := by
    rw [effDom_entropicPotential1D]
    have hdom_sub : effDom (supportFun {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) =
        {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ 0} := by
      ext w; rw [mem_effDom_iff, supportFun_Ici]; split_ifs with hw
      · simp [hw]
      · simp [not_le.1 hw]
    rw [hdom_sub, eq_top_iff]
    intro v _
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ 0} := by simp
    have hneg1 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈
        {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ 0} := by simp
    have hmem_span : ∀ r : ℝ,
        r • ((WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) -ᵥ (0 : EuclideanSpace ℝ (Fin 1))) ∈
          (affineSpan ℝ {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ 0}).direction := fun r ↦
      Submodule.smul_mem _ r (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hneg1) (subset_affineSpan ℝ _ h0))
    have hv_eq : v = (-v 0) •
        ((WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) -ᵥ (0 : EuclideanSpace ℝ (Fin 1))) +ᵥ
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      ext i; fin_cases i; simp
    rw [hv_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction (hmem_span (-v 0)) (subset_affineSpan ℝ _ h0)
  have hres := limiting_mirrorFlow_of_ker_eq_bot isGammaZero_entropicPotential1D
    isClosed_effDom_entropicPotential1D effDom_fenchelConj_entropicPotential1D
    (isSymmPSD_toEuclideanLin hM) hker (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) (1 / 2)
    tendsto_norm_log_nhdsGT.1 hflow_fam tendsto_norm_log_nhdsGT.2 hwBar₀_sub
    (eventually_sub_mem_affineSpan_of_eq_top haff_top _ _ _)
  have hlim := isMirrorFlowWithPrimal_logisticLimit
  have hspec := hres.2 hlim.1 hlim.2.1 (by simpa [effDom_entropicPotential1D] using hlim.2.2) hS
  exact ⟨hspec.1, hspec.2.2.2.2.1⟩

/-- Elementary closed-form asymptotic convergence
`logisticSigmoid ((-log ε) * s - log (ε⁻¹ - 1)) → 0/1` as `ε → 0⁺` for `s ≠ 1`. -/
theorem tendsto_rescaled_logisticSigmoid_nhdsGT {s : ℝ} (hs : s ≠ 1) :
    Tendsto (fun ε : ℝ ↦ logisticSigmoid ((-Real.log ε) * s - Real.log (ε⁻¹ - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if s < 1 then 0 else 1)) := by
  have hev : (fun ε : ℝ ↦ (-Real.log ε) * s - Real.log (ε⁻¹ - 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ (s - 1) * (-Real.log ε) - Real.log (1 - ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have h1m : 1 - ε ≠ 0 := by linarith [hε.2]
    have hfac : ε⁻¹ - 1 = (1 - ε) * ε⁻¹ := by field_simp [hε.1.ne']
    rw [hfac, Real.log_mul h1m (inv_ne_zero hε.1.ne'), Real.log_inv]
    ring
  have hexp_lim : Tendsto (fun ε : ℝ ↦ -((-Real.log ε) * s - Real.log (ε⁻¹ - 1)))
      (𝓝[>] (0 : ℝ)) (if s < 1 then atTop else atBot) := by
    have hev_neg : (fun ε : ℝ ↦ -((-Real.log ε) * s - Real.log (ε⁻¹ - 1))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε ↦ (1 - s) * (-Real.log ε) + Real.log (1 - ε) :=
      hev.mono fun ε hε ↦ by linarith
    have hlog1 : Tendsto (fun ε : ℝ ↦ Real.log (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (1 - ε)) 0 :=
        ((continuousAt_const.sub continuousAt_id).log (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hneglog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    split_ifs with hs_lt
    · rw [tendsto_congr' hev_neg]
      exact (hneglog.const_mul_atTop (sub_pos.2 hs_lt)).atTop_add hlog1
    · have hs_gt : s - 1 > 0 := sub_pos.2 (lt_of_le_of_ne (not_lt.1 hs_lt) hs.symm)
      rw [tendsto_congr' hev_neg]
      have hneg : Tendsto (fun ε : ℝ ↦ (1 - s) * (-Real.log ε)) (𝓝[>] (0 : ℝ)) atBot := by
        have h1 := tendsto_neg_atTop_atBot.comp (hneglog.const_mul_atTop hs_gt)
        refine h1.congr fun ε ↦ ?_
        change -((s - 1) * (-Real.log ε)) = (1 - s) * (-Real.log ε)
        ring
      exact hneg.atBot_add hlog1
  split_ifs with hs_lt
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hs_lt h)] at hexp_lim
    have h1 := Real.tendsto_exp_atTop.comp hexp_lim
    have h2 : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-((-Real.log ε) * s - Real.log (ε⁻¹ - 1))))
        (𝓝[>] (0 : ℝ)) atTop := tendsto_atTop_add_const_left _ 1 h1
    exact tendsto_inv_atTop_zero.comp h2
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hs_lt)] at hexp_lim
    have h1 : Tendsto (fun ε : ℝ ↦ Real.exp (-((-Real.log ε) * s - Real.log (ε⁻¹ - 1))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := Real.tendsto_exp_atBot.comp hexp_lim
    have h2 : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-((-Real.log ε) * s - Real.log (ε⁻¹ - 1))))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using tendsto_const_nhds.add h1
    simpa [logisticSigmoid] using h2.inv₀ one_ne_zero

end LogisticExample

end Papers.arxiv_2606_23198
