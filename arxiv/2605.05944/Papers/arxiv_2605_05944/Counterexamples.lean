module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang, Alp Yurtsever, "Universal
   Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation", arXiv:2605.05944 (v1),
   https://arxiv.org/abs/2605.05944v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Papers.arxiv_2605_05944.Accelerated
public import Papers.arxiv_2605_05944.AcceleratedSmooth
public import Papers.arxiv_2605_05944.Convex
public import Papers.arxiv_2605_05944.ConvexSmooth
public import Papers.arxiv_2605_05944.Nonconvex

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Positivity

/-!
# Edge-Case Disproofs at `t = 1` and Joint Non-Vacuity Witnesses

This module formalizes exact, standard-Lean-axioms disproofs of the `t = 1` boundary claims in the
four convex `G`-Lipschitz bounds (`cor:cvx-ns-deter`, `cor:lip-acc-deter`,
`thm:stoch-convex-nonsmooth`, `thm:cvx-lip-acc`), together with joint non-vacuity witnesses showing
that all standing hypotheses of the deterministic, stochastic, nonconvex, convex, and accelerated
convergence theorems hold simultaneously on a concrete composite problem with nontrivial
constraints, nontrivial initial optimality gap, and strictly positive noise variance `σ > 0`.

## Main declarations

* `Papers.arxiv_2605_05944.proxGradStep_erealIndicator_of_mem`: interior fixed-step formula
  for the proximal-gradient operator with an extended-real indicator regularizer `erealIndicator s`.
* `Papers.arxiv_2605_05944.counterexample_cor_cvx_ns_deter_t1`,
  `Papers.arxiv_2605_05944.counterexample_cor_lip_acc_deter_t1`: deterministic `t = 1`
  disproofs of `\label{cor:cvx-ns-deter}` and `\label{cor:lip-acc-deter}` where `log 1 = 0`.
* `Papers.arxiv_2605_05944.counterexample_thm_stoch_convex_nonsmooth_t1`,
  `Papers.arxiv_2605_05944.counterexample_thm_stoch_convex_nonsmooth_t1_sigma_zero`,
  `Papers.arxiv_2605_05944.counterexample_thm_cvx_lip_acc_t1`,
  `Papers.arxiv_2605_05944.counterexample_thm_cvx_lip_acc_t1_sigma_zero`: disproofs at `t = 1`
  of any `(t, σ)`-uniform bound with `log((1 + σ^2) * t)` or `log((1 + σ^2) * t^3)`, both for
  `σ = 0` and uniformly over `σ > 0` as `σ → 0^+`.
* `Papers.arxiv_2605_05944.nonvacuity_adaProx_det_and_stoch`,
  `Papers.arxiv_2605_05944.nonvacuity_accAdaProx_det_and_stoch`: joint non-vacuity witnesses
  satisfying every hypothesis of the repaired deterministic and stochastic convergence theorems.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{thm:stoch-convex-nonsmooth}` (`main.tex:776-782`), `\label{cor:cvx-ns-deter}`
  (`main.tex:886-891`), `\label{thm:cvx-lip-acc}` (`main.tex:1152-1157`), and
  `\label{cor:lip-acc-deter}` (`main.tex:1266-1271`): Case-1 `t = 1` boundary counterexamples and
  non-vacuity certifications.

## Formalization Notes

* All four `G`-Lipschitz bounds fail literally at `t = 1` (at `σ = 0`, and uniformly as `σ → 0^+`
  in the two stochastic statements) and are repaired in `Convex` and `Accelerated` both by
  restricting the unshifted bound to `2 ≤ t` and by proving a shifted-logarithm bound valid for all
  `1 ≤ t`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

section IndicatorProxHelpers

/-- When the unconstrained forward step `z - (τ : ℝ) • c` lies inside a closed convex nonempty
set `s`, the proximal-gradient step with regularizer `erealIndicator s` equals `z - (τ : ℝ) • c`.
-/
theorem proxGradStep_erealIndicator_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} (hs_ne : s.Nonempty)
    (hs_cl : IsClosed s) (hs_conv : Convex ℝ s) {τ : ℝ≥0} (hτ : 0 < τ) (c z : H)
    (hmem : z - (τ : ℝ) • c ∈ s) :
    proxGradStep (fun _ ↦ c) (erealIndicator s) τ z = z - (τ : ℝ) • c := by
  set p := z - (τ : ℝ) • c
  have hp_mem : p ∈ s := hmem
  symm
  rw [← isMinOn_model_iff_eq_proxGradStep (isProper_erealIndicator_iff.2 hs_ne)
    (lowerSemicontinuous_erealIndicator_iff.2 hs_cl)
    (convex_epigraph_erealIndicator_iff.2 hs_conv) hτ c z p]
  intro w _
  simp only [Set.mem_ofPred_eq]
  by_cases hw : w ∈ s
  · simp only [erealIndicator_of_mem hp_mem, erealIndicator_of_mem hw, add_zero,
      EReal.coe_le_coe_iff]
    have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hwz : w - z = (w - p) - (τ : ℝ) • c := by simp only [p]; abel
    have hpz : p - z = -((τ : ℝ) • c) := by simp only [p]; abel
    have hsq : ‖w - z‖ ^ 2 =
        ‖w - p‖ ^ 2 - 2 * (τ : ℝ) * ⟪w - p, c⟫ + ‖(τ : ℝ) • c‖ ^ 2 := by
      rw [hwz, norm_sub_sq_real, inner_smul_right]
      ring
    have hsq_p : ‖p - z‖ ^ 2 = ‖(τ : ℝ) • c‖ ^ 2 := by rw [hpz, norm_neg]
    have hip_eq : ⟪c, w⟫ - ⟪c, p⟫ = ⟪w - p, c⟫ := by
      rw [← inner_sub_right, real_inner_comm]
    have hdiff : (⟪c, w⟫ + ‖w - z‖ ^ 2 / (2 * (τ : ℝ))) -
        (⟪c, p⟫ + ‖p - z‖ ^ 2 / (2 * (τ : ℝ))) = ‖w - p‖ ^ 2 / (2 * (τ : ℝ)) := by
      rw [hsq, hsq_p]
      have h2τ : (2 * (τ : ℝ)) ≠ 0 := by positivity
      calc (⟪c, w⟫ + (‖w - p‖ ^ 2 - 2 * (τ : ℝ) * ⟪w - p, c⟫ + ‖(τ : ℝ) • c‖ ^ 2) /
              (2 * (τ : ℝ))) -
            (⟪c, p⟫ + ‖(τ : ℝ) • c‖ ^ 2 / (2 * (τ : ℝ)))
          = (⟪c, w⟫ - ⟪c, p⟫) - 2 * (τ : ℝ) * ⟪w - p, c⟫ / (2 * (τ : ℝ)) +
              ‖w - p‖ ^ 2 / (2 * (τ : ℝ)) := by ring
        _ = ⟪w - p, c⟫ - ⟪w - p, c⟫ + ‖w - p‖ ^ 2 / (2 * (τ : ℝ)) := by
              rw [hip_eq, mul_div_cancel_left₀ _ h2τ]
        _ = ‖w - p‖ ^ 2 / (2 * (τ : ℝ)) := by ring
    have hnn : 0 ≤ ‖w - p‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    linarith
  · simp only [erealIndicator_of_notMem hw, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), le_top]

end IndicatorProxHelpers

section OneDimIntervalProblem

/-- Linear objective `f x = x` on `ℝ` (simultaneously `1`-Lipschitz, `1`-smooth, and convex). -/
private def unitLinF (x : ℝ) : ℝ := x

/-- Extended-real indicator `ι_{[0, 1]}` on `ℝ`. -/
private def unitIntervalReg : ℝ → EReal := erealIndicator (Icc (0 : ℝ) 1)

private lemma proxGradStep_unitIntervalReg_of_mem {τ : ℝ≥0} (hτ : 0 < τ) (c z : ℝ)
    (hmem : z - (τ : ℝ) • c ∈ Icc (0 : ℝ) 1) :
    proxGradStep (fun _ ↦ c) unitIntervalReg τ z = z - (τ : ℝ) • c :=
  proxGradStep_erealIndicator_of_mem ⟨0, by simp⟩ isClosed_Icc (convex_Icc 0 1) hτ c z hmem

private lemma unitLinF_convex : ConvexOn ℝ univ unitLinF :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [unitLinF, smul_eq_mul]⟩

private lemma unitLinF_lipschitz : ∀ x y : ℝ, |unitLinF y - unitLinF x| ≤ 1 * ‖y - x‖ := by
  intro x y; simp [unitLinF, Real.norm_eq_abs]

private lemma unitLinF_hasLipschitzGrad : HasLipschitzGrad 1 unitLinF (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun _ _ ↦ by simp⟩
  have hclm : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [hclm]
  exact hasFDerivAt_id x

private lemma unitLinF_subgrad (x : ℝ) :
    (1 : ℝ) ∈ subdifferential (innerₗ ℝ) (fun y ↦ (unitLinF y : EReal)) x :=
  subdifferential_mem_of_convexOn_hasFDerivAt unitLinF_convex
    unitLinF_hasLipschitzGrad.hasFDerivAt x

private lemma unitIntervalReg_proper : IsProper unitIntervalReg :=
  isProper_erealIndicator_iff.2 ⟨0, by simp⟩

private lemma unitIntervalReg_lsc : LowerSemicontinuous unitIntervalReg :=
  lowerSemicontinuous_erealIndicator_iff.2 isClosed_Icc

private lemma unitIntervalReg_convex :
    Convex ℝ {p : ℝ × ℝ | unitIntervalReg p.1 ≤ p.2} :=
  convex_epigraph_erealIndicator_iff.2 (convex_Icc 0 1)

private lemma unitIntervalReg_one_ne_top : unitIntervalReg 1 ≠ ⊤ := by
  simp [unitIntervalReg]

private lemma unitLinF_unitIntervalReg_isMinOn :
    IsMinOn (erealCompositeObj unitLinF unitIntervalReg) univ (0 : ℝ) := by
  intro y _
  simp only [Set.mem_ofPred_eq]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [erealCompositeObj_def, erealCompositeObj_def, unitIntervalReg,
      erealIndicator_of_mem hy, erealIndicator_of_mem h0, add_zero, add_zero,
      EReal.coe_le_coe_iff]
    exact hy.1
  · rw [erealCompositeObj_def, erealCompositeObj_def, unitIntervalReg,
      erealIndicator_of_notMem hy, erealIndicator_of_mem h0, add_zero,
      EReal.coe_add_top]
    exact le_top

private lemma unitLinF_unitIntervalReg_optVal : optVal unitLinF unitIntervalReg = 0 := by
  rw [optVal_eq_of_isMinOn_erealCompositeObj unitIntervalReg_proper
    unitLinF_unitIntervalReg_isMinOn]
  simp [compositeObj_def, unitLinF, unitIntervalReg]

private lemma mem_Icc_of_ne_top {x : ℝ} (hx : unitIntervalReg x ≠ ⊤) : x ∈ Icc (0 : ℝ) 1 :=
  (not_not.1 (erealIndicator_eq_top_iff.not.1 hx))

private lemma norm_sub_le_one_of_Icc {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖u - v‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

private lemma adaProxIter_mem_Icc (stepGrad : ℕ → ℝ → ℝ) (k : ℕ) :
    adaProxIter stepGrad unitIntervalReg 2 1 1 k ∈ Icc (0 : ℝ) 1 :=
  mem_Icc_of_ne_top (apply_adaProxIter_ne_top unitIntervalReg_proper unitIntervalReg_lsc
    unitIntervalReg_convex two_pos one_pos unitIntervalReg_one_ne_top k)

private lemma adaProxIter_step_bd (stepGrad : ℕ → ℝ → ℝ) (k : ℕ) :
    ‖adaProxIter stepGrad unitIntervalReg 2 1 1 (k + 1) -
      adaProxIter stepGrad unitIntervalReg 2 1 1 k‖ ≤ 1 :=
  norm_sub_le_one_of_Icc (adaProxIter_mem_Icc stepGrad (k + 1)) (adaProxIter_mem_Icc stepGrad k)

private lemma adaProxIter_dist_bd (stepGrad : ℕ → ℝ → ℝ) (k : ℕ) :
    ‖adaProxIter stepGrad unitIntervalReg 2 1 1 k - 0‖ ≤ 1 :=
  norm_sub_le_one_of_Icc (adaProxIter_mem_Icc stepGrad k) ⟨le_rfl, zero_le_one⟩

private lemma accAdaProxZ_mem_Icc (stepGrad : ℕ → ℝ → ℝ) (k : ℕ) :
    accAdaProxZ stepGrad unitIntervalReg 2 1 1 k ∈ Icc (0 : ℝ) 1 :=
  mem_Icc_of_ne_top ((apply_accAdaProx_ne_top_and_convex_le unitIntervalReg_proper
    unitIntervalReg_lsc unitIntervalReg_convex two_pos one_pos unitIntervalReg_one_ne_top).1 k)

private lemma accAdaProxZ_step_bd (stepGrad : ℕ → ℝ → ℝ) (k : ℕ) :
    ‖accAdaProxZ stepGrad unitIntervalReg 2 1 1 (k + 1) -
      accAdaProxZ stepGrad unitIntervalReg 2 1 1 k‖ ≤ 1 :=
  norm_sub_le_one_of_Icc (accAdaProxZ_mem_Icc stepGrad (k + 1)) (accAdaProxZ_mem_Icc stepGrad k)

private lemma accAdaProxZ_dist_bd (stepGrad : ℕ → ℝ → ℝ) (k : ℕ) :
    ‖accAdaProxZ stepGrad unitIntervalReg 2 1 1 k - 0‖ ≤ 1 :=
  norm_sub_le_one_of_Icc (accAdaProxZ_mem_Icc stepGrad k) ⟨le_rfl, zero_le_one⟩

private lemma adaProxAvgIter_one_eq (stepGrad : ℕ → ℝ → ℝ)
    (hc : 1 - (1 / 2 : ℝ) * stepGrad 0 1 ∈ Icc (0 : ℝ) 1) :
    adaProxAvgIter stepGrad unitIntervalReg 2 1 1 1 = 1 - (1 / 2 : ℝ) * stepGrad 0 1 := by
  have hτ : 0 < adaProxStepSize stepGrad unitIntervalReg 2 1 1 0 :=
    adaProxStepSize_pos stepGrad unitIntervalReg two_pos one_pos 1 0
  have hcoe : (adaProxStepSize stepGrad unitIntervalReg 2 1 1 0 : ℝ) = 1 / 2 := by
    rw [coe_adaProxStepSize stepGrad unitIntervalReg two_pos zero_le_one 1 0, adaProxScale_zero]
  have hx1 : adaProxIter stepGrad unitIntervalReg 2 1 1 1 = 1 - (1 / 2 : ℝ) * stepGrad 0 1 := by
    rw [adaProxIter_succ, adaProxIter_zero]
    have hmem : (1 : ℝ) - (adaProxStepSize stepGrad unitIntervalReg 2 1 1 0 : ℝ) • stepGrad 0 1 ∈
        Icc (0 : ℝ) 1 := by
      simpa [hcoe, smul_eq_mul] using hc
    rw [proxGradStep_unitIntervalReg_of_mem hτ _ 1 hmem]
    simp [hcoe, smul_eq_mul]
  simp [adaProxAvgIter_apply, hx1]

private lemma accAdaProxY_one_eq (stepGrad : ℕ → ℝ → ℝ)
    (hc : 1 - (1 / 2 : ℝ) * stepGrad 0 1 ∈ Icc (0 : ℝ) 1) :
    accAdaProxY stepGrad unitIntervalReg 2 1 1 1 = 1 - (1 / 2 : ℝ) * stepGrad 0 1 := by
  have hτ : 0 < accAdaProxMirrorStep stepGrad unitIntervalReg 2 1 1 0 :=
    accAdaProxMirrorStep_pos stepGrad unitIntervalReg two_pos one_pos 1 0
  have hcoe : (accAdaProxMirrorStep stepGrad unitIntervalReg 2 1 1 0 : ℝ) = 1 / 2 := by
    rw [coe_accAdaProxMirrorStep stepGrad unitIntervalReg two_pos zero_le_one 1 0,
      accAdaProxScale_zero, nesterovWeight_zero]; norm_num
  have hz1 : accAdaProxZ stepGrad unitIntervalReg 2 1 1 1 = 1 - (1 / 2 : ℝ) * stepGrad 0 1 := by
    rw [accAdaProxZ_succ, accAdaProxZ_zero, accAdaProxX_zero]
    have hmem : (1 : ℝ) -
        (accAdaProxMirrorStep stepGrad unitIntervalReg 2 1 1 0 : ℝ) • stepGrad 0 1 ∈
        Icc (0 : ℝ) 1 := by
      simpa [hcoe, smul_eq_mul] using hc
    rw [proxGradStep_unitIntervalReg_of_mem hτ _ 1 hmem]
    simp [hcoe, smul_eq_mul]
  rw [accAdaProxY_succ, accAdaProxX_zero, accAdaProxZ_zero, nesterovWeight_zero, hz1]
  simp only [inv_one, one_smul]
  ring

private lemma gap_at_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    compositeObj unitLinF unitIntervalReg x - optVal unitLinF unitIntervalReg = x := by
  rw [unitLinF_unitIntervalReg_optVal, sub_zero, compositeObj_def]
  simp [unitLinF, unitIntervalReg, hx]

end OneDimIntervalProblem

section RademacherProbabilitySpace

/-- Symmetric Bernoulli probability measure on `Bool` assigning probability `1 / 2` to `true` and
`false`. -/
private def μBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_μBool : IsProbabilityMeasure μBool := by
  rw [isProbabilityMeasure_iff]
  simp [μBool, ENNReal.inv_two_add_inv_two]

private lemma integral_μBool (φ : Bool → ℝ) :
    ∫ ω, φ ω ∂μBool = (1 / 2 : ℝ) * (φ true + φ false) := by
  have ht : Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp : ‖φ true‖ₑ < ∞)).smul_measure (by simp)
  have hf : Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp : ‖φ false‖ₑ < ∞)).smul_measure (by simp)
  rw [μBool, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [smul_eq_mul]; ring

/-- Two-step filtration on `Bool` with `ℱ 0 = ⊥` and `ℱ (k + 1) = inferInstance`. -/
private def boolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else (inferInstance : MeasurableSpace Bool)
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' k := by
    split_ifs <;> simp

/-- Stochastic gradient sequence on `Bool`: `g 0 true = 1 + σ`, `g 0 false = 1 - σ`, and
`g (k + 1) _ = 1`. -/
private def boolStepGrad (σ : ℝ) : ℕ → Bool → ℝ
  | 0, true => 1 + σ
  | 0, false => 1 - σ
  | _ + 1, _ => 1

private lemma boolStepGrad_meas (σ : ℝ) (k : ℕ) :
    StronglyMeasurable[boolFiltration (k + 1)] (boolStepGrad σ k) := by
  have htop : boolFiltration (k + 1) = (inferInstance : MeasurableSpace Bool) := by
    dsimp only [boolFiltration]
    simp
  rw [htop]
  have heq : boolStepGrad σ k =
      fun ω ↦ if ω = true then boolStepGrad σ k true else boolStepGrad σ k false := by
    ext ω; cases ω <;> rfl
  rw [heq]
  exact stronglyMeasurable_const.ite measurableSet_eq stronglyMeasurable_const

private lemma boolStepGrad_L2 {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) (k : ℕ) :
    MemLp (boolStepGrad σ k) 2 μBool := by
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_μBool
  refine MemLp.of_bound
    ((boolStepGrad_meas σ k).mono (boolFiltration.le (k + 1))).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  cases k with
  | zero =>
    cases ω <;> simp [boolStepGrad, Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
  | succ k => simp [boolStepGrad]

private lemma boolStepGrad_unbiased_and_var {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) (k : ℕ) :
    μBool[boolStepGrad σ k | boolFiltration k] =ᵐ[μBool] (fun _ ↦ (1 : ℝ)) ∧
      μBool[fun ω ↦ ‖boolStepGrad σ k ω - 1‖ ^ 2 | boolFiltration k] ≤ᵐ[μBool]
        (fun _ ↦ σ ^ 2) := by
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_μBool
  have _ := boolStepGrad_L2 hσ0 hσ1 k
  cases k with
  | zero =>
    have hbot : boolFiltration 0 = ⊥ := by dsimp only [boolFiltration]; simp
    have hunb : μBool[boolStepGrad σ 0 | ⊥] = fun _ ↦ (1 : ℝ) := by
      rw [condExp_bot]; ext ω
      rw [integral_μBool]; simp [boolStepGrad]; ring
    have hvar_eq : (fun ω : Bool ↦ ‖boolStepGrad σ 0 ω - 1‖ ^ 2) = fun _ ↦ σ ^ 2 := by
      ext ω; cases ω <;> simp [boolStepGrad]
    constructor
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [hbot]; simp [congrFun hunb ω]
    · rw [hbot, hvar_eq, condExp_const bot_le]
  | succ k =>
    have hconst : boolStepGrad σ (k + 1) = fun _ ↦ (1 : ℝ) := rfl
    have hzero : (fun ω : Bool ↦ ‖boolStepGrad σ (k + 1) ω - 1‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [boolStepGrad]
    constructor
    · rw [hconst, condExp_const (boolFiltration.le (k + 1))]
    · rw [hzero, condExp_const (boolFiltration.le (k + 1))]
      exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg σ

private lemma sqrt_two_div_two_lt_one : Real.sqrt 2 * (1 : ℝ) / 2 < 1 := by
  have hsq : Real.sqrt 2 < 2 := by
    have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
    rw [h2]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end RademacherProbabilitySpace

section BoundaryCounterexamples

/-- Deterministic `t = 1` disproof of `\label{cor:cvx-ns-deter}` (`main.tex:886-891`,
`arXiv:2605.05944v1`): on `H = ℝ`, `f x = x` (`G = 1`), `h = ι_{[0,1]}`, `x₀ = 1`, `xStar = 0`,
`γ = 2`, `η = 1`, `D = 1`, all standing and local hypotheses hold, yet `F(x̄₁) - F^* = 1 / 2 > 0`
strictly exceeds `C * (√(log 1) / √1) = 0` for every constant `C : ℝ`. -/
theorem counterexample_cor_cvx_ns_deter_t1 :
    ∃ (f : ℝ → ℝ) (subgradF : ℝ → ℝ) (h : ℝ → EReal) (xStar γ η D x₀ : ℝ),
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, subgradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < η ∧ 0 < D ∧ h x₀ ≠ ⊤ ∧
      (∀ k, ‖adaProxIter (fun _ ↦ subgradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ subgradF) h γ η x₀ k‖ ≤ D) ∧
      (∀ k, ‖adaProxIter (fun _ ↦ subgradF) h γ η x₀ k - xStar‖ ≤ D) ∧
      ∀ C : ℝ,
        C * (Real.sqrt (Real.log ((1 : ℕ) : ℝ)) / Real.sqrt ((1 : ℕ) : ℝ)) <
          compositeObj f h (adaProxAvgIter (fun _ ↦ subgradF) h γ η x₀ 1) - optVal f h := by
  refine ⟨unitLinF, fun _ ↦ 1, unitIntervalReg, 0, 2, 1, 1, 1, unitLinF_convex,
    unitLinF_lipschitz, unitLinF_subgrad, unitIntervalReg_proper, unitIntervalReg_lsc,
    unitIntervalReg_convex, unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos, one_pos,
    unitIntervalReg_one_ne_top, adaProxIter_step_bd _, adaProxIter_dist_bd _, fun C ↦ ?_⟩
  have hxbar : adaProxAvgIter (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 1 = 1 / 2 := by
    rw [adaProxAvgIter_one_eq _ (by norm_num)]
    norm_num
  rw [hxbar, gap_at_Icc (by norm_num)]
  simp

/-- Deterministic `t = 1` disproof of `\label{cor:lip-acc-deter}` (`main.tex:1266-1271`,
`arXiv:2605.05944v1`): under all standing and local hypotheses including `√2 * D / 2 < η`
(`H = ℝ`, `f x = x`, `G = 1`, `h = ι_{[0,1]}`, `z₀ = 1`, `xStar = 0`, `γ = 2`, `η = 1`, `D = 1`),
`F(y₂) - F^* = 1 / 2 > 0` strictly exceeds `C * (√(log 1) / √1) = 0` for every `C : ℝ`. -/
theorem counterexample_cor_lip_acc_deter_t1 :
    ∃ (f : ℝ → ℝ) (subgradF : ℝ → ℝ) (h : ℝ → EReal) (xStar γ η D z₀ : ℝ),
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, subgradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < D ∧ Real.sqrt 2 * D / 2 < η ∧ h z₀ ≠ ⊤ ∧
      (∀ k, ‖accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ (k + 1) -
        accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ k‖ ≤ D) ∧
      (∀ k, ‖accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ k - xStar‖ ≤ D) ∧
      ∀ C : ℝ,
        C * (Real.sqrt (Real.log ((1 : ℕ) : ℝ)) / Real.sqrt ((1 : ℕ) : ℝ)) <
          compositeObj f h (accAdaProxY (fun _ ↦ subgradF) h γ η z₀ 1) - optVal f h := by
  refine ⟨unitLinF, fun _ ↦ 1, unitIntervalReg, 0, 2, 1, 1, 1, unitLinF_convex,
    unitLinF_lipschitz, unitLinF_subgrad, unitIntervalReg_proper, unitIntervalReg_lsc,
    unitIntervalReg_convex, unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos,
    sqrt_two_div_two_lt_one, unitIntervalReg_one_ne_top, accAdaProxZ_step_bd _,
    accAdaProxZ_dist_bd _, fun C ↦ ?_⟩
  have hy1 : accAdaProxY (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 1 = 1 / 2 := by
    rw [accAdaProxY_one_eq _ (by norm_num)]
    norm_num
  rw [hy1, gap_at_Icc (by norm_num)]
  simp

/-- Stochastic `t = 1` non-uniformity disproof of `\label{thm:stoch-convex-nonsmooth}`
(`main.tex:776-782`, `arXiv:2605.05944v1`): on a fixed bounded problem
`(G = 1, γ = 2, η = 1, D = 1)` and probability space, no constant `C : ℝ` independent of `σ`
satisfies `𝔼[F(x̄₁) - F^*] ≤ C * ((1 + σ) * √(log ((1 + σ^2) * 1)) / √1)` uniformly over
`σ > 0`. -/
theorem counterexample_thm_stoch_convex_nonsmooth_t1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (f : ℝ → ℝ) (subgradF : ℝ → ℝ) (h : ℝ → EReal)
      (xStar γ η D x₀ : ℝ),
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, subgradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < η ∧ 0 < D ∧ h x₀ ≠ ⊤ ∧
      ∀ C : ℝ, ∃ (σ : ℝ) (g : ℕ → Ω → ℝ),
        0 < σ ∧
        (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
        (∀ k, MemLp (g k) 2 μ) ∧
        (∀ k, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)) ∧
        (∀ k, μ[fun ω ↦ ‖g k ω -
          subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
        (∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) ∧
        (∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D) ∧
        C * ((1 + σ) * Real.sqrt (Real.log ((1 + σ ^ 2) * (1 : ℝ))) / Real.sqrt (1 : ℝ)) <
          ∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ 1) - optVal f h)
            ∂μ := by
  refine ⟨Bool, inferInstance, μBool, isProbabilityMeasure_μBool, boolFiltration, unitLinF,
    fun _ ↦ 1, unitIntervalReg, 0, 2, 1, 1, 1, unitLinF_convex, unitLinF_lipschitz,
    unitLinF_subgrad, unitIntervalReg_proper, unitIntervalReg_lsc, unitIntervalReg_convex,
    unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos, one_pos, unitIntervalReg_one_ne_top,
    fun C ↦ ?_⟩
  let σ : ℝ := min (1 / 2) (1 / (4 * max C 1))
  have hC1_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ_half : σ ≤ 1 / 2 := min_le_left _ _
  have hσ_C : σ ≤ 1 / (4 * max C 1) := min_le_right _ _
  refine ⟨σ, boolStepGrad σ, hσ_pos, boolStepGrad_meas σ, boolStepGrad_L2 hσ_pos.le hσ_half,
    fun k ↦ (boolStepGrad_unbiased_and_var hσ_pos.le hσ_half k).1,
    fun k ↦ (boolStepGrad_unbiased_and_var hσ_pos.le hσ_half k).2,
    fun ω k ↦ adaProxIter_step_bd _ k, fun ω k ↦ adaProxIter_dist_bd _ k, ?_⟩
  have hxbar_true : adaProxAvgIter (fun j _ ↦ boolStepGrad σ j true) unitIntervalReg 2 1 1 1 =
      (1 - σ) / 2 := by
    have hmem : 1 - (1 / 2 : ℝ) * boolStepGrad σ 0 true ∈ Icc (0 : ℝ) 1 := by
      simp [boolStepGrad]; constructor <;> linarith
    rw [adaProxAvgIter_one_eq _ hmem]; simp [boolStepGrad]; ring
  have hxbar_false : adaProxAvgIter (fun j _ ↦ boolStepGrad σ j false) unitIntervalReg 2 1 1 1 =
      (1 + σ) / 2 := by
    have hmem : 1 - (1 / 2 : ℝ) * boolStepGrad σ 0 false ∈ Icc (0 : ℝ) 1 := by
      simp [boolStepGrad]; constructor <;> linarith
    rw [adaProxAvgIter_one_eq _ hmem]; simp [boolStepGrad]; ring
  have hint_eq : ∫ ω, (compositeObj unitLinF unitIntervalReg
      (adaProxAvgIter (fun j _ ↦ boolStepGrad σ j ω) unitIntervalReg 2 1 1 1) -
      optVal unitLinF unitIntervalReg) ∂μBool = 1 / 2 := by
    rw [integral_μBool, hxbar_true, hxbar_false,
      gap_at_Icc (by constructor <;> linarith : (1 - σ) / 2 ∈ Icc (0 : ℝ) 1),
      gap_at_Icc (by constructor <;> linarith : (1 + σ) / 2 ∈ Icc (0 : ℝ) 1)]
    ring
  rw [hint_eq, mul_one, Real.sqrt_one, div_one]
  have hlog : Real.log (1 + σ ^ 2) ≤ σ ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + σ ^ 2)]
  have hsqrt : Real.sqrt (Real.log (1 + σ ^ 2)) ≤ σ := by
    calc Real.sqrt (Real.log (1 + σ ^ 2)) ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hlog
      _ = σ := Real.sqrt_sq hσ_pos.le
  have hfac_nn : 0 ≤ (1 + σ) * Real.sqrt (Real.log (1 + σ ^ 2)) := by positivity
  have hC_ub : C * ((1 + σ) * Real.sqrt (Real.log (1 + σ ^ 2))) ≤
      max C 1 * ((1 + σ) * σ) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hfac_nn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hC1_pos.le)
  have hprod : max C 1 * ((1 + σ) * σ) ≤ 3 / 8 := by
    have h1 : (1 + σ) * σ ≤ (3 / 2 : ℝ) * (1 / (4 * max C 1)) :=
      mul_le_mul (by linarith) hσ_C hσ_pos.le (by positivity)
    calc max C 1 * ((1 + σ) * σ) ≤ max C 1 * ((3 / 2 : ℝ) * (1 / (4 * max C 1))) :=
          mul_le_mul_of_nonneg_left h1 hC1_pos.le
      _ = 3 / 8 := by field_simp [hC1_pos.ne']; ring
  linarith

/-- Degenerate `σ = 0` specialization of `\label{thm:stoch-convex-nonsmooth}` at `t = 1`. -/
theorem counterexample_thm_stoch_convex_nonsmooth_t1_sigma_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (f : ℝ → ℝ) (subgradF : ℝ → ℝ) (h : ℝ → EReal)
      (xStar γ η D x₀ : ℝ) (g : ℕ → Ω → ℝ),
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, subgradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < η ∧ 0 < D ∧ h x₀ ≠ ⊤ ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k, MemLp (g k) 2 μ) ∧
      (∀ k, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)) ∧
      (∀ k, μ[fun ω ↦ ‖g k ω -
        subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 0 ^ 2) ∧
      (∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) ∧
      (∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D) ∧
      ∀ C : ℝ,
        C * ((1 + (0 : ℝ)) * Real.sqrt (Real.log ((1 + (0 : ℝ) ^ 2) * (1 : ℝ))) /
            Real.sqrt (1 : ℝ)) <
          ∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ 1) - optVal f h)
            ∂μ := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl, unitLinF, fun _ ↦ 1, unitIntervalReg,
    0, 2, 1, 1, 1, fun _ _ ↦ 1, unitLinF_convex, unitLinF_lipschitz, unitLinF_subgrad,
    unitIntervalReg_proper, unitIntervalReg_lsc, unitIntervalReg_convex,
    unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos, one_pos, unitIntervalReg_one_ne_top,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ memLp_const _,
    fun k ↦ by
      rw [condExp_const ((Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl).le k) _],
    fun k ↦ by
      have hzero : (fun _ : Unit ↦ ‖(1 : ℝ) - 1‖ ^ 2) = 0 := by ext; simp
      change (Measure.dirac () : Measure Unit)[fun _ ↦ ‖(1 : ℝ) - 1‖ ^ 2 |
        (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) k] ≤ᵐ[Measure.dirac ()] _
      rw [hzero, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num,
    fun _ k ↦ adaProxIter_step_bd (fun _ _ ↦ (1 : ℝ)) k,
    fun _ k ↦ adaProxIter_dist_bd (fun _ _ ↦ (1 : ℝ)) k, fun C ↦ ?_⟩
  have hxbar : adaProxAvgIter (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 1 = 1 / 2 := by
    rw [adaProxAvgIter_one_eq _ (by norm_num)]
    norm_num
  rw [integral_dirac, hxbar, gap_at_Icc (by norm_num)]
  simp

/-- Stochastic `t = 1` non-uniformity disproof of `\label{thm:cvx-lip-acc}`
(`main.tex:1152-1157`, `arXiv:2605.05944v1`): on a fixed bounded problem
`(G = 1, γ = 2, η = 1, D = 1)` with `√2 * D / 2 < η` and fixed probability space, no constant
`C : ℝ` independent of `σ` satisfies the unshifted `t = 1` bound
`𝔼[F(y₂) - F^*] ≤ C * ((1 + σ) * √(log ((1 + σ^2) * 1^3)) / √1)` uniformly over `σ > 0`. -/
theorem counterexample_thm_cvx_lip_acc_t1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (f : ℝ → ℝ) (subgradF : ℝ → ℝ) (h : ℝ → EReal)
      (xStar γ η D z₀ : ℝ),
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, subgradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < D ∧ Real.sqrt 2 * D / 2 < η ∧ h z₀ ≠ ⊤ ∧
      ∀ C : ℝ, ∃ (σ : ℝ) (g : ℕ → Ω → ℝ),
        0 < σ ∧
        (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
        (∀ k, MemLp (g k) 2 μ) ∧
        (∀ k, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)) ∧
        (∀ k, μ[fun ω ↦ ‖g k ω -
          subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
        (∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
          accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D) ∧
        (∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D) ∧
        C * ((1 + σ) * Real.sqrt (Real.log ((1 + σ ^ 2) * (1 : ℝ) ^ 3)) / Real.sqrt (1 : ℝ)) <
          ∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ 1) - optVal f h) ∂μ := by
  refine ⟨Bool, inferInstance, μBool, isProbabilityMeasure_μBool, boolFiltration, unitLinF,
    fun _ ↦ 1, unitIntervalReg, 0, 2, 1, 1, 1, unitLinF_convex, unitLinF_lipschitz,
    unitLinF_subgrad, unitIntervalReg_proper, unitIntervalReg_lsc, unitIntervalReg_convex,
    unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos, sqrt_two_div_two_lt_one,
    unitIntervalReg_one_ne_top, fun C ↦ ?_⟩
  let σ : ℝ := min (1 / 2) (1 / (4 * max C 1))
  have hC1_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ_half : σ ≤ 1 / 2 := min_le_left _ _
  have hσ_C : σ ≤ 1 / (4 * max C 1) := min_le_right _ _
  refine ⟨σ, boolStepGrad σ, hσ_pos, boolStepGrad_meas σ, boolStepGrad_L2 hσ_pos.le hσ_half,
    fun k ↦ (boolStepGrad_unbiased_and_var hσ_pos.le hσ_half k).1,
    fun k ↦ (boolStepGrad_unbiased_and_var hσ_pos.le hσ_half k).2,
    fun ω k ↦ accAdaProxZ_step_bd _ k, fun ω k ↦ accAdaProxZ_dist_bd _ k, ?_⟩
  have hy_true : accAdaProxY (fun j _ ↦ boolStepGrad σ j true) unitIntervalReg 2 1 1 1 =
      (1 - σ) / 2 := by
    have hmem : 1 - (1 / 2 : ℝ) * boolStepGrad σ 0 true ∈ Icc (0 : ℝ) 1 := by
      simp [boolStepGrad]; constructor <;> linarith
    rw [accAdaProxY_one_eq _ hmem]; simp [boolStepGrad]; ring
  have hy_false : accAdaProxY (fun j _ ↦ boolStepGrad σ j false) unitIntervalReg 2 1 1 1 =
      (1 + σ) / 2 := by
    have hmem : 1 - (1 / 2 : ℝ) * boolStepGrad σ 0 false ∈ Icc (0 : ℝ) 1 := by
      simp [boolStepGrad]; constructor <;> linarith
    rw [accAdaProxY_one_eq _ hmem]; simp [boolStepGrad]; ring
  have hint_eq : ∫ ω, (compositeObj unitLinF unitIntervalReg
      (accAdaProxY (fun j _ ↦ boolStepGrad σ j ω) unitIntervalReg 2 1 1 1) -
      optVal unitLinF unitIntervalReg) ∂μBool = 1 / 2 := by
    rw [integral_μBool, hy_true, hy_false,
      gap_at_Icc (by constructor <;> linarith : (1 - σ) / 2 ∈ Icc (0 : ℝ) 1),
      gap_at_Icc (by constructor <;> linarith : (1 + σ) / 2 ∈ Icc (0 : ℝ) 1)]
    ring
  rw [hint_eq, one_pow, mul_one, Real.sqrt_one, div_one]
  have hlog : Real.log (1 + σ ^ 2) ≤ σ ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + σ ^ 2)]
  have hsqrt : Real.sqrt (Real.log (1 + σ ^ 2)) ≤ σ := by
    calc Real.sqrt (Real.log (1 + σ ^ 2)) ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hlog
      _ = σ := Real.sqrt_sq hσ_pos.le
  have hfac_nn : 0 ≤ (1 + σ) * Real.sqrt (Real.log (1 + σ ^ 2)) := by positivity
  have hC_ub : C * ((1 + σ) * Real.sqrt (Real.log (1 + σ ^ 2))) ≤
      max C 1 * ((1 + σ) * σ) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hfac_nn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hC1_pos.le)
  have hprod : max C 1 * ((1 + σ) * σ) ≤ 3 / 8 := by
    have h1 : (1 + σ) * σ ≤ (3 / 2 : ℝ) * (1 / (4 * max C 1)) :=
      mul_le_mul (by linarith) hσ_C hσ_pos.le (by positivity)
    calc max C 1 * ((1 + σ) * σ) ≤ max C 1 * ((3 / 2 : ℝ) * (1 / (4 * max C 1))) :=
          mul_le_mul_of_nonneg_left h1 hC1_pos.le
      _ = 3 / 8 := by field_simp [hC1_pos.ne']; ring
  linarith

/-- Degenerate `σ = 0` specialization of `\label{thm:cvx-lip-acc}` at `t = 1`. -/
theorem counterexample_thm_cvx_lip_acc_t1_sigma_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (f : ℝ → ℝ) (subgradF : ℝ → ℝ) (h : ℝ → EReal)
      (xStar γ η D z₀ : ℝ) (g : ℕ → Ω → ℝ),
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, subgradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < D ∧ Real.sqrt 2 * D / 2 < η ∧ h z₀ ≠ ⊤ ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k, MemLp (g k) 2 μ) ∧
      (∀ k, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)) ∧
      (∀ k, μ[fun ω ↦ ‖g k ω -
        subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 0 ^ 2) ∧
      (∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D) ∧
      (∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D) ∧
      ∀ C : ℝ,
        C * ((1 + (0 : ℝ)) * Real.sqrt (Real.log ((1 + (0 : ℝ) ^ 2) * (1 : ℝ) ^ 3)) /
            Real.sqrt (1 : ℝ)) <
          ∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ 1) - optVal f h)
            ∂μ := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl, unitLinF, fun _ ↦ 1, unitIntervalReg,
    0, 2, 1, 1, 1, fun _ _ ↦ 1, unitLinF_convex, unitLinF_lipschitz, unitLinF_subgrad,
    unitIntervalReg_proper, unitIntervalReg_lsc, unitIntervalReg_convex,
    unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos, sqrt_two_div_two_lt_one,
    unitIntervalReg_one_ne_top, fun _ ↦ stronglyMeasurable_const, fun _ ↦ memLp_const _,
    fun k ↦ by
      rw [condExp_const ((Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl).le k) _],
    fun k ↦ by
      have hzero : (fun _ : Unit ↦ ‖(1 : ℝ) - 1‖ ^ 2) = 0 := by ext; simp
      change (Measure.dirac () : Measure Unit)[fun _ ↦ ‖(1 : ℝ) - 1‖ ^ 2 |
        (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) k] ≤ᵐ[Measure.dirac ()] _
      rw [hzero, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num,
    fun _ k ↦ accAdaProxZ_step_bd (fun _ _ ↦ (1 : ℝ)) k,
    fun _ k ↦ accAdaProxZ_dist_bd (fun _ _ ↦ (1 : ℝ)) k, fun C ↦ ?_⟩
  have hy1 : accAdaProxY (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 1 = 1 / 2 := by
    rw [accAdaProxY_one_eq _ (by norm_num)]
    norm_num
  rw [integral_dirac, hy1, gap_at_Icc (by norm_num)]
  simp

end BoundaryCounterexamples

section NonVacuityWitnesses

/-- Joint non-vacuity witness for Algorithm 1 across all deterministic and stochastic nonconvex,
convex Lipschitz, and convex smooth theorems, with nontrivial constraints (`[0, 1]`), non-zero
initial gap (`F(x₀) - F^* = 1`), non-zero initial gradient mapping, and strictly positive noise
variance `σ = 1 / 2`. -/
theorem nonvacuity_adaProx_det_and_stoch :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (f : ℝ → ℝ) (gradF : ℝ → ℝ) (h : ℝ → EReal)
      (xStar γ η D x₀ σ : ℝ) (b : ℕ → ℕ) (g : ℕ → Ω → ℝ),
      0 < σ ∧
      compositeObj f h x₀ - optVal f h = 1 ∧
      adaProxFullGradMap gradF (fun _ ↦ gradF) h γ η x₀ 0 ≠ 0 ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      HasLipschitzGrad 1 f gradF ∧
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, gradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      BddBelow (compositeObj f h '' {x : ℝ | h x ≠ ⊤}) ∧
      0 < γ ∧ 0 < η ∧ 0 < D ∧ h x₀ ≠ ⊤ ∧
      (∀ k, 1 ≤ b k) ∧
      (∀ k : ℕ, σ * Real.sqrt ((k : ℝ) + 1) ≤ (b k : ℝ)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k, MemLp (g k) 2 μ) ∧
      (∀ k, MemLp (fun ω ↦ gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ) ∧
      (∀ k, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)) ∧
      (∀ k, μ[fun ω ↦ ‖g k ω -
        gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
      (∀ k, ∫ ω, ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 ∂μ ≤
        σ ^ 2 / (b k : ℝ)) ∧
      (∀ k, ‖adaProxIter (fun _ ↦ gradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ gradF) h γ η x₀ k‖ ≤ D) ∧
      (∀ k, ‖adaProxIter (fun _ ↦ gradF) h γ η x₀ k - xStar‖ ≤ D) ∧
      (∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) ∧
      (∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D) ∧
      (compositeObj f h (adaProxAvgIter (fun _ ↦ gradF) h γ η x₀ 2) - optVal f h ≤
        cvxLipConst 1 γ η D (compositeObj f h x₀ - optVal f h) *
          (Real.sqrt (Real.log (2 : ℝ)) / Real.sqrt (2 : ℝ))) ∧
      (compositeObj f h (adaProxAvgIter (fun _ ↦ gradF) h γ η x₀ 2) - optVal f h ≤
        cvxSmoothConst 1 γ η D (compositeObj f h x₀ - optVal f h) / (2 : ℝ)) ∧
      ((2 : ℝ)⁻¹ * ∑ k ∈ range 2, ‖adaProxFullGradMap gradF (fun _ ↦ gradF) h γ η x₀ k‖ ^ 2 ≤
        (2 : ℝ)⁻¹ * ((adaProxDetGapBound 1 γ η D (compositeObj f h x₀ - optVal f h) / η +
          1 * η + 1 * D / 2) ^ 2 +
          2 * adaProxDetGapBound 1 γ η D (compositeObj f h x₀ - optVal f h) * γ / η)) ∧
      (∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ 2) - optVal f h) ∂μ ≤
        cvxLipConst 1 γ η D (compositeObj f h x₀ - optVal f h) *
          ((1 + σ) * Real.sqrt (Real.log ((1 + σ ^ 2) * (2 : ℝ))) / Real.sqrt (2 : ℝ))) ∧
      (∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ 2) - optVal f h) ∂μ ≤
        cvxSmoothConst 1 γ η D (compositeObj f h x₀ - optVal f h) *
          ((1 + Real.log (1 + σ * Real.sqrt (2 : ℝ))) / (2 : ℝ) +
            σ * Real.log (1 + σ * Real.sqrt (2 : ℝ)) / Real.sqrt (2 : ℝ))) ∧
      (ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
        μ {ω | (2 : ℝ)⁻¹ *
            ∑ k ∈ range 2, ‖adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k‖ ^ 2 ≤
          ncStochConst 1 γ η D (compositeObj f h x₀ - optVal f h) *
            ((1 / (2 : ℝ) + 2 * σ / Real.sqrt (2 : ℝ)) / (1 / 2 : ℝ) ^ 2) *
              (1 + (Real.log (1 + Real.sqrt (2 * σ * Real.sqrt (2 : ℝ)))) ^ 2)}) := by
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_μBool
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj unitIntervalReg_proper
    unitLinF_unitIntervalReg_isMinOn
  have hx1_det : adaProxIter (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 1 = 1 / 2 := by
    have hτ := adaProxStepSize_pos (fun _ _ ↦ (1 : ℝ)) unitIntervalReg two_pos one_pos 1 0
    have hcoe : (adaProxStepSize (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 0 : ℝ) = 1 / 2 := by
      rw [coe_adaProxStepSize (fun _ _ ↦ (1 : ℝ)) unitIntervalReg two_pos zero_le_one 1 0,
        adaProxScale_zero]
    rw [adaProxIter_succ, adaProxIter_zero]
    have hmem : (1 : ℝ) - (adaProxStepSize (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 0 : ℝ) •
        (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      simp [hcoe]; norm_num
    rw [proxGradStep_unitIntervalReg_of_mem hτ _ 1 hmem]
    simp [hcoe]; norm_num
  have hG0 : adaProxFullGradMap (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) unitIntervalReg 2 1 1 0 ≠ 0 := by
    intro hzero
    have hsub := adaProxIter_sub_succ (fun _ _ ↦ (1 : ℝ)) unitIntervalReg two_pos one_pos 1 0
    rw [adaProxIter_zero, hx1_det, ← adaProxFullGradMap_eq_modelGradMap (fun _ ↦ (1 : ℝ))
      unitIntervalReg 2 1 1 0, hzero, smul_zero] at hsub
    norm_num at hsub
  have hL2 : ∀ k, MemLp (fun ω ↦
      (1 : ℝ) - boolStepGrad (1 / 2) k ω) 2 μBool := fun k ↦
    (memLp_const 1).sub (boolStepGrad_L2 (by norm_num) le_rfl k)
  have hvar : ∀ k, ∫ ω, ‖(1 : ℝ) - boolStepGrad (1 / 2) k ω‖ ^ 2 ∂μBool ≤
      (1 / 2 : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    cases k with
    | zero =>
      rw [integral_μBool]; simp [boolStepGrad]; norm_num
    | succ k =>
      rw [integral_μBool, show boolStepGrad (1 / 2) (k + 1) true = 1 from rfl,
        show boolStepGrad (1 / 2) (k + 1) false = 1 from rfl]
      norm_num; positivity
  have hinc : ∀ k : ℕ, (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    have hsqrt : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 :=
      (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
    push_cast
    linarith
  refine ⟨Bool, inferInstance, μBool, isProbabilityMeasure_μBool, boolFiltration, unitLinF,
    fun _ ↦ 1, unitIntervalReg, 0, 2, 1, 1, 1, 1 / 2, fun k ↦ k + 1, boolStepGrad (1 / 2),
    by norm_num, gap_at_Icc ⟨zero_le_one, le_rfl⟩, hG0, unitIntervalReg_proper, unitIntervalReg_lsc,
    unitIntervalReg_convex, unitLinF_hasLipschitzGrad, unitLinF_convex, unitLinF_lipschitz,
    unitLinF_subgrad, unitLinF_unitIntervalReg_isMinOn, hbdd, two_pos, one_pos, one_pos,
    unitIntervalReg_one_ne_top, fun k ↦ Nat.succ_le_succ (Nat.zero_le k), hinc,
    boolStepGrad_meas (1 / 2), boolStepGrad_L2 (by norm_num) le_rfl, hL2,
    fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).1,
    fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).2,
    hvar, adaProxIter_step_bd _, adaProxIter_dist_bd _, fun _ k ↦ adaProxIter_step_bd _ k,
    fun _ k ↦ adaProxIter_dist_bd _ k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact adaProx_det_convex_lipschitz_rate unitLinF_convex one_pos unitLinF_lipschitz
      unitLinF_subgrad unitIntervalReg_proper unitIntervalReg_lsc unitIntervalReg_convex
      unitLinF_unitIntervalReg_isMinOn two_pos one_pos one_pos unitIntervalReg_one_ne_top
      (adaProxIter_step_bd _) (adaProxIter_dist_bd _) le_rfl
  · exact adaProx_det_convex_smooth_rate unitLinF_convex one_pos unitLinF_hasLipschitzGrad
      unitIntervalReg_proper unitIntervalReg_lsc unitIntervalReg_convex
      unitLinF_unitIntervalReg_isMinOn two_pos one_pos one_pos unitIntervalReg_one_ne_top
      (adaProxIter_step_bd _) (adaProxIter_dist_bd _) (by norm_num : 1 ≤ 2)
  · exact adaProx_det_nonconvex_rate unitIntervalReg_proper unitIntervalReg_lsc
      unitIntervalReg_convex one_pos unitLinF_hasLipschitzGrad hbdd two_pos one_pos one_pos
      unitIntervalReg_one_ne_top (adaProxIter_step_bd _) (by norm_num : 1 ≤ 2)
  · exact adaProx_stoch_convex_lipschitz_rate boolFiltration unitLinF_convex one_pos
      unitLinF_lipschitz unitLinF_subgrad unitIntervalReg_proper unitIntervalReg_lsc
      unitIntervalReg_convex unitLinF_unitIntervalReg_isMinOn (boolStepGrad_meas (1 / 2))
      (boolStepGrad_L2 (by norm_num) le_rfl) two_pos one_pos one_pos unitIntervalReg_one_ne_top
      (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).1)
      (by norm_num)
      (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).2)
      (fun _ k ↦ adaProxIter_step_bd _ k) (fun _ k ↦ adaProxIter_dist_bd _ k) le_rfl
  · exact adaProx_stoch_convex_smooth_rate boolFiltration unitLinF_convex one_pos
      unitLinF_hasLipschitzGrad unitIntervalReg_proper unitIntervalReg_lsc unitIntervalReg_convex
      unitLinF_unitIntervalReg_isMinOn (boolStepGrad_meas (1 / 2))
      (boolStepGrad_L2 (by norm_num) le_rfl) two_pos one_pos one_pos unitIntervalReg_one_ne_top
      (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).1)
      (by norm_num)
      (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).2)
      (fun _ k ↦ adaProxIter_step_bd _ k) (fun _ k ↦ adaProxIter_dist_bd _ k) (by norm_num : 1 ≤ 2)
  · exact adaProx_stoch_nonconvex_inc_batch boolFiltration unitIntervalReg_proper
      unitIntervalReg_lsc unitIntervalReg_convex one_pos unitLinF_hasLipschitzGrad hbdd
      (boolStepGrad_meas (1 / 2)) two_pos one_pos one_pos unitIntervalReg_one_ne_top hL2
      (by norm_num) (fun k ↦ Nat.succ_le_succ (Nat.zero_le k)) hinc hvar
      (fun _ k ↦ adaProxIter_step_bd _ k) (by norm_num : 1 ≤ 2) ⟨by norm_num, by norm_num⟩

/-- Joint non-vacuity witness for Algorithm 2 across all deterministic and stochastic accelerated
convex Lipschitz and convex smooth theorems (`η > √2 * D / 2`, nontrivial `[0, 1]` constraint,
initial gap `F(z₀) - F^* = 1`, and strictly positive noise variance `σ = 1 / 2`). -/
theorem nonvacuity_accAdaProx_det_and_stoch :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (f : ℝ → ℝ) (gradF : ℝ → ℝ) (h : ℝ → EReal)
      (xStar γ η D z₀ σ : ℝ) (g : ℕ → Ω → ℝ),
      0 < σ ∧
      compositeObj f h z₀ - optVal f h = 1 ∧
      IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧
      HasLipschitzGrad 1 f gradF ∧
      ConvexOn ℝ univ f ∧
      (∀ x y : ℝ, |f y - f x| ≤ 1 * ‖y - x‖) ∧
      (∀ x : ℝ, gradF x ∈ subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) x) ∧
      IsMinOn (erealCompositeObj f h) univ xStar ∧
      0 < γ ∧ 0 < D ∧ Real.sqrt 2 * D / 2 < η ∧ h z₀ ≠ ⊤ ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k, MemLp (g k) 2 μ) ∧
      (∀ k, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)) ∧
      (∀ k, μ[fun ω ↦ ‖g k ω -
        gradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
      (∀ k, ‖accAdaProxZ (fun _ ↦ gradF) h γ η z₀ (k + 1) -
        accAdaProxZ (fun _ ↦ gradF) h γ η z₀ k‖ ≤ D) ∧
      (∀ k, ‖accAdaProxZ (fun _ ↦ gradF) h γ η z₀ k - xStar‖ ≤ D) ∧
      (∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D) ∧
      (∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D) ∧
      (compositeObj f h (accAdaProxY (fun _ ↦ gradF) h γ η z₀ 2) - optVal f h ≤
        (Real.sqrt 3 * accLipConst 1 γ η D) *
          (Real.sqrt (Real.log (2 : ℝ)) / Real.sqrt (2 : ℝ))) ∧
      (compositeObj f h (accAdaProxY (fun _ ↦ gradF) h γ η z₀ 2) - optVal f h ≤
        accSmoothConst 1 γ η D / (2 : ℝ) ^ 2) ∧
      (∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ 2) - optVal f h) ∂μ ≤
        accLipConst 1 γ η D *
          ((1 + σ) * Real.sqrt (Real.log ((1 + σ ^ 2) * (2 : ℝ) ^ 3)) / Real.sqrt (2 : ℝ))) ∧
      (∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ 2) - optVal f h) ∂μ ≤
        accSmoothConst 1 γ η D *
          ((1 + Real.log (1 + σ * (2 : ℝ) ^ ((3 : ℝ) / 2))) / (2 : ℝ) ^ 2 +
            σ * Real.log (1 + σ * (2 : ℝ) ^ ((3 : ℝ) / 2)) / Real.sqrt (2 : ℝ))) := by
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_μBool
  refine ⟨Bool, inferInstance, μBool, isProbabilityMeasure_μBool, boolFiltration, unitLinF,
    fun _ ↦ 1, unitIntervalReg, 0, 2, 1, 1, 1, 1 / 2, boolStepGrad (1 / 2),
    by norm_num, gap_at_Icc ⟨zero_le_one, le_rfl⟩, unitIntervalReg_proper, unitIntervalReg_lsc,
    unitIntervalReg_convex, unitLinF_hasLipschitzGrad, unitLinF_convex, unitLinF_lipschitz,
    unitLinF_subgrad, unitLinF_unitIntervalReg_isMinOn, two_pos, one_pos,
    sqrt_two_div_two_lt_one, unitIntervalReg_one_ne_top, boolStepGrad_meas (1 / 2),
    boolStepGrad_L2 (by norm_num) le_rfl,
    fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).1,
    fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).2,
    accAdaProxZ_step_bd _, accAdaProxZ_dist_bd _, fun _ k ↦ accAdaProxZ_step_bd _ k,
    fun _ k ↦ accAdaProxZ_dist_bd _ k, ?_, ?_, ?_, ?_⟩
  · exact accAdaProx_det_convex_lipschitz_rate unitLinF_convex one_pos unitLinF_lipschitz
      unitLinF_subgrad unitIntervalReg_proper unitIntervalReg_lsc unitIntervalReg_convex
      unitLinF_unitIntervalReg_isMinOn two_pos one_pos sqrt_two_div_two_lt_one
      unitIntervalReg_one_ne_top (accAdaProxZ_step_bd _) (accAdaProxZ_dist_bd _) le_rfl
  · exact accAdaProx_det_convex_smooth_rate unitLinF_convex one_pos unitLinF_hasLipschitzGrad
      unitIntervalReg_proper unitIntervalReg_lsc unitIntervalReg_convex
      unitLinF_unitIntervalReg_isMinOn two_pos one_pos sqrt_two_div_two_lt_one
      unitIntervalReg_one_ne_top (accAdaProxZ_step_bd _) (accAdaProxZ_dist_bd _)
      (by norm_num : 1 ≤ 2)
  · exact accAdaProx_stoch_convex_lipschitz_rate boolFiltration unitLinF_convex one_pos
      unitLinF_lipschitz unitLinF_subgrad unitIntervalReg_proper unitIntervalReg_lsc
      unitIntervalReg_convex unitLinF_unitIntervalReg_isMinOn (boolStepGrad_meas (1 / 2))
      (boolStepGrad_L2 (by norm_num) le_rfl) two_pos one_pos sqrt_two_div_two_lt_one
      unitIntervalReg_one_ne_top (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).1)
      (by norm_num)
      (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).2)
      (fun _ k ↦ accAdaProxZ_step_bd _ k) (fun _ k ↦ accAdaProxZ_dist_bd _ k) le_rfl
  · exact accAdaProx_stoch_convex_smooth_rate boolFiltration unitLinF_convex one_pos
      unitLinF_hasLipschitzGrad unitIntervalReg_proper unitIntervalReg_lsc unitIntervalReg_convex
      unitLinF_unitIntervalReg_isMinOn (boolStepGrad_meas (1 / 2))
      (boolStepGrad_L2 (by norm_num) le_rfl) two_pos one_pos sqrt_two_div_two_lt_one
      unitIntervalReg_one_ne_top (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).1)
      (by norm_num)
      (fun k ↦ (boolStepGrad_unbiased_and_var (by norm_num) le_rfl k).2)
      (fun _ k ↦ accAdaProxZ_step_bd _ k) (fun _ k ↦ accAdaProxZ_dist_bd _ k)
      (by norm_num : 1 ≤ 2)

end NonVacuityWitnesses

end Papers.arxiv_2605_05944
