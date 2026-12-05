module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_29635.AuxiliaryExpectation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Oracle Complexity Analysis of MoSSP-P (`arXiv:2605.29635`)

This module formalizes Appendix C.4 (Lemmas C.7–C.9) of Luxuan Li, Chunfeng Cui, and Xiao Wang,
*"MoSSP: A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
DC-Regularized Optimization"* (`arXiv:2605.29635`), under standard Lean axioms. Lemma 3.1,
Theorem 3.2, and Corollary 3.4 are formalized in `Papers.arxiv_2605_29635.PolyakMain`.

## Main declarations

- `Papers.arxiv_2605_29635.indepFun_mosspPIter_polyakMomentum`,
  `Papers.arxiv_2605_29635.measurable_memLp_mosspP`: prefix independence, measurability, `L²`
  propagation, trajectory integrability bridges, and base error bound for **MoSSP-P**.
- `Papers.arxiv_2605_29635.expected_norm_mosspPError_succ_le`: Lemma C.7 (recursive gradient
  error inequality for Polyak momentum).
- `Papers.arxiv_2605_29635.avg_weighted_expected_norm_mosspPError_sq_le`,
  `Papers.arxiv_2605_29635.avg_expected_norm_mosspPError_sq_le_const`: Lemma C.8 (weighted and
  constant-parameter error accumulation bounds for **MoSSP-P**).
- `Papers.arxiv_2605_29635.polyak_criticality_measure_const_le`,
  `Papers.arxiv_2605_29635.polyak_infeasible_stationarity_const_le`,
  `Papers.arxiv_2605_29635.polyak_feasibility_const_le`: Lemma C.9 (constant-parameter bounds
  on criticality, infeasible stationarity, and constraint violation).

## Source correspondence

- Lemma `\label{Lemma: Recursive gradient error with Polyak momentum}`
  (`sections/appendices/complexity_analysis.tex:543-579`): `expected_norm_mosspPError_succ_le`.
- Lemma `\label{Lemma: Weighted error accumulation of Polyak}`
  (`sections/appendices/complexity_analysis.tex:586-648`):
  `avg_weighted_expected_norm_mosspPError_sq_le` and `avg_expected_norm_mosspPError_sq_le_const`
  (making constant `(ρ, μ, α)` explicit for `k ≥ 0`, matching `complexity_analysis.tex:600,647`
  where `:597` writes `k ≥ 1`).
- Lemma `\label{Lemma: the error bound of the infeasible stationarity in expectation for Polyak}`
  (`sections/appendices/complexity_analysis.tex:651-697`): `polyak_criticality_measure_const_le`,
  `polyak_infeasible_stationarity_const_le`, `polyak_feasibility_const_le`.

## Formalization notes

None (see `Papers/arxiv_2605_29635/README.md` under `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory ProbabilityTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### 1. Prefix Measurability, Independence, `MemLp 2`, and Integrability along MoSSP-P -/

section PrefixAndMemLp

variable {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ}
  {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
  {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
  {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}

private def polyakRecPrefix (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) :
    (k : ℕ) → (Fin (k + 1) → Ξ) → JointSpace n × PrimalSpace n
  | 0, z => (w₀, ∇ (fun y ↦ tf y (z 0)) w₀.fst)
  | k + 1, z =>
      let prev := polyakRecPrefix tf c h g ρ μ α β w₀ k (fun i : Fin (k + 1) ↦ z i.castSucc)
      let S_k := prev.2 + ρ k • constraintAdjoint c prev.1.fst (c prev.1.fst)
      let wNext := mosspJointStep h g (μ k) β prev.1 S_k
      let sNext :=
        (1 - α k) • prev.2 + α k • ∇ (fun y ↦ tf y (z (Fin.last (k + 1)))) wNext.fst
      (wNext, sNext)

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private lemma polyakRecPrefix_eq (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakRecPrefix tf c h g ρ μ α β w₀ k (fun i : Fin (k + 1) ↦ ξ i ω) =
      (mosspPIter tf c h g ρ μ α β w₀ ξ k ω,
        polyakMomentum tf c h g ρ μ α β w₀ ξ k ω) := by
  induction k with
  | zero => ext <;> simp [polyakRecPrefix, mosspPIter_zero, polyakMomentum_zero]
  | succ k ih =>
      dsimp only [polyakRecPrefix]
      rw [show (fun i : Fin (k + 1) ↦ ξ (Fin.castSucc i).val ω) =
        fun i : Fin (k + 1) ↦ ξ i.val ω from rfl, ih, ← polyakPenaltyEst_def, ← mosspPIter_succ]
      simp [polyakMomentum_succ]

private lemma measurable_joint_fst_p {n' : ℕ} :
    Measurable (fun w : JointSpace n' ↦ w.fst) :=
  (continuous_fst.comp
    (WithLp.prod_continuous_ofLp 2 (PrimalSpace n') (PrimalSpace n'))).measurable

private lemma measurable_polyakRecPrefix [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    Measurable (polyakRecPrefix tf c h g ρ μ α β w₀ k) := by
  induction k with
  | zero =>
      exact measurable_const.prodMk
        (horacle.measurable_grad.comp (measurable_const.prodMk (measurable_pi_apply 0)))
  | succ k ih =>
      let prevFn : (Fin (k + 2) → Ξ) → JointSpace n × PrimalSpace n :=
        fun z ↦ polyakRecPrefix tf c h g ρ μ α β w₀ k (fun i : Fin (k + 1) ↦ z i.castSucc)
      have hprev : Measurable prevFn :=
        ih.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc)
      have hx : Measurable (fun z ↦ (prevFn z).1.fst) := measurable_joint_fst_p.comp hprev.fst
      let SFn : (Fin (k + 2) → Ξ) → PrimalSpace n := fun z ↦
        (prevFn z).2 + ρ k • constraintAdjoint c (prevFn z).1.fst (c (prevFn z).1.fst)
      have hS : Measurable SFn :=
        hprev.snd.add
          (((continuous_constraintAdjoint_self hAss).measurable.comp hx).const_smul (ρ k))
      let wFn : (Fin (k + 2) → Ξ) → JointSpace n :=
        fun z ↦ mosspJointStep h g (μ k) β (prevFn z).1 (SFn z)
      have hwNext : Measurable wFn :=
        (continuous_mosspJointStep hAss (hμ k) β).measurable.comp (hprev.fst.prodMk hS)
      have hxNext : Measurable (fun z ↦ (wFn z).fst) := measurable_joint_fst_p.comp hwNext
      have hsNext : Measurable (fun z : Fin (k + 2) → Ξ ↦ (1 - α k) • (prevFn z).2 +
          α k • ∇ (fun y ↦ tf y (z (Fin.last (k + 1)))) (wFn z).fst) :=
        (hprev.snd.const_smul (1 - α k)).add ((horacle.measurable_grad.comp
          (hxNext.prodMk (measurable_pi_apply (Fin.last (k + 1))))).const_smul (α k))
      exact hwNext.prodMk hsNext

/-- Prefix independence for **MoSSP-P**: at every step `k`, `(x^{k+1}, s^k)` is independent of
the fresh sample `ξ^{k+1}` under `P`. -/
theorem indepFun_mosspPIter_polyakMomentum
    [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    IndepFun (fun ω ↦ ((mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst,
        polyakMomentum tf c h g ρ μ α β w₀ ξ k ω))
      (fun ω ↦ ξ (k + 1) ω) P := by
  let φ : (Fin (k + 1) → Ξ) → PrimalSpace n × PrimalSpace n := fun z ↦
    let p := polyakRecPrefix tf c h g ρ μ α β w₀ k z
    let S_k := p.2 + ρ k • constraintAdjoint c p.1.fst (c p.1.fst)
    ((mosspJointStep h g (μ k) β p.1 S_k).fst, p.2)
  have hrec := measurable_polyakRecPrefix hAss horacle hμ β w₀ k (ρ := ρ) (α := α)
  have hS : Measurable (fun z : Fin (k + 1) → Ξ ↦
      (polyakRecPrefix tf c h g ρ μ α β w₀ k z).2 +
      ρ k • constraintAdjoint c (polyakRecPrefix tf c h g ρ μ α β w₀ k z).1.fst
        (c (polyakRecPrefix tf c h g ρ μ α β w₀ k z).1.fst)) :=
    hrec.snd.add (((continuous_constraintAdjoint_self hAss).measurable.comp
      (measurable_joint_fst_p.comp hrec.fst)).const_smul (ρ k))
  have hφ : Measurable φ :=
    (measurable_joint_fst_p.comp ((continuous_mosspJointStep hAss (hμ k) β).measurable.comp
      (hrec.fst.prodMk hS))).prodMk hrec.snd
  have hcomp := (hiid.indep.indepFun_prefix hiid.measurable (k + 1)).comp hφ measurable_id
  have heq : (fun ω ↦ φ (fun (i : Fin (k + 1)) ↦ ξ i ω)) =
      fun ω ↦ ((mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst,
        polyakMomentum tf c h g ρ μ α β w₀ ξ k ω) := by
    funext ω; dsimp only [φ]; rw [polyakRecPrefix_eq, ← polyakPenaltyEst_def, ← mosspPIter_succ]
  change IndepFun (fun ω ↦ φ (fun (i : Fin (k + 1)) ↦ ξ i ω)) (fun ω ↦ ξ (k + 1) ω) P at hcomp
  rwa [heq] at hcomp

private lemma norm_grad_tf_sq_integral_le [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ) (x : PrimalSpace n) :
    ∫ z, ‖∇ (fun y ↦ tf y z) x‖ ^ 2 ∂ν ≤ 2 * σ ^ 2 + 2 * G ^ 2 := by
  have hmem := (horacle.memLp_grad x).sub (memLp_const (∇ f x))
  have hint_diff : Integrable (fun z ↦ ‖∇ (fun y ↦ tf y z) x - ∇ f x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint_g : Integrable (fun z ↦ ‖∇ (fun y ↦ tf y z) x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (horacle.memLp_grad x).aestronglyMeasurable).mp
      (horacle.memLp_grad x)
  have hpt : ∀ z, ‖∇ (fun y ↦ tf y z) x‖ ^ 2 ≤
      2 * ‖∇ (fun y ↦ tf y z) x - ∇ f x‖ ^ 2 + 2 * G ^ 2 := fun z ↦ by
    have htri : ‖∇ (fun y ↦ tf y z) x‖ ≤ ‖∇ (fun y ↦ tf y z) x - ∇ f x‖ + ‖∇ f x‖ := by
      simpa [sub_add_cancel] using norm_add_le (∇ (fun y ↦ tf y z) x - ∇ f x) (∇ f x)
    nlinarith [norm_nonneg (∇ (fun y ↦ tf y z) x), norm_nonneg (∇ (fun y ↦ tf y z) x - ∇ f x),
      norm_nonneg (∇ f x), hAss.bound_grad_f x,
      sq_nonneg (‖∇ (fun y ↦ tf y z) x - ∇ f x‖ - ‖∇ f x‖)]
  have hint := integral_mono hint_g ((hint_diff.const_mul 2).add (integrable_const (2 * G ^ 2)))
    hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hint_diff.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at hint
  simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
  linarith [horacle.var_le x]

private lemma integrable_prod_bound_of_indepFun
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {α' : Type*} [MeasurableSpace α'] {X : Ω → α'} {Y : Ω → Ξ}
    (hX : Measurable X) (hY : Measurable Y) (hY_map : P.map Y = ν) (hind : IndepFun X Y P)
    {F : α' × Ξ → ℝ} (hF_meas : Measurable F) (hF_nn : ∀ p, 0 ≤ F p) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ a, Integrable (fun z ↦ F (a, z)) ν ∧ ∫ z, F (a, z) ∂ν ≤ B) :
    Integrable (fun ω ↦ F (X ω, Y ω)) P ∧ ∫ ω, F (X ω, Y ω) ∂P ≤ B := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod ν := by
    rw [← hY_map]; exact hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have h_isProb : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have h_lint : ∫⁻ p, ‖F p‖ₑ ∂((P.map X).prod ν) ≤ ENNReal.ofReal B := by
    have h_enorm : (fun p ↦ ‖F p‖ₑ) = fun p ↦ ENNReal.ofReal (F p) :=
      funext fun p ↦ Real.eNorm_eq_ofReal (hF_nn p)
    rw [h_enorm, lintegral_prod (fun p ↦ ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    have h_in : ∀ a, ∫⁻ z, ENNReal.ofReal (F (a, z)) ∂ν ≤ ENNReal.ofReal B := fun a ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hB a).1
        (Filter.Eventually.of_forall fun z ↦ hF_nn (a, z))]
      exact ENNReal.ofReal_le_ofReal (hB a).2
    calc ∫⁻ a, ∫⁻ z, ENNReal.ofReal (F (a, z)) ∂ν ∂(P.map X)
        ≤ ∫⁻ _a, ENNReal.ofReal B ∂(P.map X) := lintegral_mono h_in
      _ = ENNReal.ofReal B := by simp [MeasureTheory.lintegral_const]
  have hF_prod : Integrable F ((P.map X).prod ν) :=
    ⟨hF_meas.aestronglyMeasurable, h_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hF_P : Integrable (fun ω ↦ F (X ω, Y ω)) P := by
    change Integrable (F ∘ fun ω ↦ (X ω, Y ω)) P
    refine (integrable_map_measure (by rw [hprod]; exact hF_meas.aestronglyMeasurable)
      (hX.prodMk hY).aemeasurable).mp ?_
    rwa [hprod]
  have hint_eq : ∫ ω, F (X ω, Y ω) ∂P = ∫ p, F p ∂((P.map X).prod ν) := by
    rw [← integral_map (hX.prodMk hY).aemeasurable
      (by rw [hprod]; exact hF_meas.aestronglyMeasurable), hprod]
  have h_le : ∫ p, F p ∂((P.map X).prod ν) ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
      ofReal_integral_eq_lintegral_ofReal hF_prod (Filter.Eventually.of_forall hF_nn)]
    calc ∫⁻ p, ENNReal.ofReal (F p) ∂((P.map X).prod ν)
        = ∫⁻ p, ‖F p‖ₑ ∂((P.map X).prod ν) := by
            congr 1; funext p; exact (Real.eNorm_eq_ofReal (hF_nn p)).symm
      _ ≤ ENNReal.ofReal B := h_lint
  exact ⟨hF_P, hint_eq ▸ h_le⟩

private lemma memLp_grad_tf_comp [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {xNext : Ω → PrimalSpace n} {Y : Ω → Ξ}
    (hx_meas : Measurable xNext) (hY_meas : Measurable Y) (hY_map : P.map Y = ν)
    (hind : IndepFun xNext Y P) :
    MemLp (fun ω ↦ ∇ (fun y ↦ tf y (Y ω)) (xNext ω)) 2 P := by
  have hm : Measurable (fun ω ↦ ∇ (fun y ↦ tf y (Y ω)) (xNext ω)) :=
    horacle.measurable_grad.comp (hx_meas.prodMk hY_meas)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  exact (integrable_prod_bound_of_indepFun hx_meas hY_meas hY_map hind
    (horacle.measurable_grad.norm.pow_const 2) (fun _ ↦ sq_nonneg _) (by positivity) (fun x ↦
      ⟨(memLp_two_iff_integrable_sq_norm (horacle.memLp_grad x).aestronglyMeasurable).mp
        (horacle.memLp_grad x), norm_grad_tf_sq_integral_le hAss horacle x⟩)).1

private lemma memLp_mosspJointStep_one [IsProbabilityMeasure P]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {μ_k : ℝ} (hμ_k : 0 < μ_k) (β : ℝ) {w : Ω → JointSpace n} {G_est : Ω → PrimalSpace n}
    (hw_meas : Measurable w) (hw_mem : MemLp w 2 P)
    (hG_meas : Measurable G_est) (hG_mem : MemLp G_est 2 P) :
    Measurable (fun ω ↦ mosspJointStep h g μ_k β (w ω) (G_est ω)) ∧
      MemLp (fun ω ↦ mosspJointStep h g μ_k β (w ω) (G_est ω)) 2 P := by
  have hm : Measurable (fun ω ↦ mosspJointStep h g μ_k β (w ω) (G_est ω)) :=
    (continuous_mosspJointStep hAss hμ_k β).measurable.comp (hw_meas.prodMk hG_meas)
  let x₀' := proxOp μ_k h 0; let y₀' := proxOp μ_k (realToEReal g) 0
  let C₀ : ℝ := (1 + |β|) * ‖x₀'‖ + |β| * ‖y₀'‖
  let C₁ : ℝ := 1 + 2 * |β| + 1; let C₂ : ℝ := (1 + |β|) * μ_k
  refine ⟨hm, (((memLp_const C₀).add (hw_mem.norm.const_mul C₁)).add
    (hG_mem.norm.const_mul C₂)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  set xN := mosspStepX h μ_k (w ω).snd (G_est ω); set zN := mosspStepZ g μ_k β (w ω).snd xN
  have hwf : ‖(w ω).fst‖ ≤ ‖w ω‖ := by
    have := WithLp.prod_norm_sq_eq_of_L2 (w ω)
    nlinarith [norm_nonneg (w ω), norm_nonneg (w ω).fst, sq_nonneg ‖(w ω).snd‖]
  have hws : ‖(w ω).snd‖ ≤ ‖w ω‖ := by
    have := WithLp.prod_norm_sq_eq_of_L2 (w ω)
    nlinarith [norm_nonneg (w ω), norm_nonneg (w ω).snd, sq_nonneg ‖(w ω).fst‖]
  have hx_lip : ‖xN - x₀'‖ ≤ ‖(w ω).snd - μ_k • G_est ω‖ := by
    simpa [xN, x₀', mosspStepX_apply, dist_eq_norm] using
      (lipschitzWith_proxOp_h_of_Ass hAss hμ_k).dist_le_mul ((w ω).snd - μ_k • G_est ω) 0
  have hx_le : ‖xN‖ ≤ ‖x₀'‖ + ‖w ω‖ + μ_k * ‖G_est ω‖ := by
    have := (norm_sub_le (w ω).snd (μ_k • G_est ω)).trans
      (add_le_add hws (by rw [norm_smul, Real.norm_of_nonneg hμ_k.le]))
    linarith [norm_le_norm_sub_add xN x₀']
  have hy_lip : ‖proxOp μ_k (realToEReal g) (w ω).snd - y₀'‖ ≤ ‖(w ω).snd‖ := by
    simpa [y₀', dist_eq_norm] using
      (lipschitzWith_proxOp_g_of_Ass hAss hμ_k).dist_le_mul (w ω).snd 0
  have hz_le : ‖zN‖ ≤ ‖w ω‖ + |β| * (‖y₀'‖ + ‖w ω‖ + ‖xN‖) := by
    dsimp [zN]; rw [mosspStepZ_apply]
    have h1 := norm_sub_le (w ω).snd (β • (proxOp μ_k (realToEReal g) (w ω).snd - xN))
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hy : ‖proxOp μ_k (realToEReal g) (w ω).snd‖ ≤ ‖y₀'‖ + ‖w ω‖ := by
      linarith [norm_le_norm_sub_add (proxOp μ_k (realToEReal g) (w ω).snd) y₀', hws]
    have h2 := norm_sub_le (proxOp μ_k (realToEReal g) (w ω).snd) xN
    nlinarith [abs_nonneg β]
  have hw_le : ‖mosspJointStep h g μ_k β (w ω) (G_est ω)‖ ≤ ‖xN‖ + ‖zN‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (mosspJointStep h g μ_k β (w ω) (G_est ω))
    rw [mosspJointStep_fst, mosspJointStep_snd] at hsq
    nlinarith [norm_nonneg (mosspJointStep h g μ_k β (w ω) (G_est ω)), norm_nonneg xN,
      norm_nonneg zN]
  dsimp [C₀, C₁, C₂]
  nlinarith [abs_nonneg β, norm_nonneg (w ω), norm_nonneg (G_est ω), hwf]

private lemma penaltyEst_memLp_one [IsProbabilityMeasure P]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (ρ_k : ℝ) {w : Ω → JointSpace n} {s : Ω → PrimalSpace n}
    (hw_meas : Measurable w) (hs_meas : Measurable s) (hs_mem : MemLp s 2 P) :
    Measurable (fun ω ↦ s ω + ρ_k • constraintAdjoint c (w ω).fst (c (w ω).fst)) ∧
      MemLp (fun ω ↦ s ω + ρ_k • constraintAdjoint c (w ω).fst (c (w ω).fst)) 2 P := by
  have hm := (continuous_constraintAdjoint_self hAss).measurable.comp
    (measurable_joint_fst_p.comp hw_meas)
  have hmem : MemLp (fun ω ↦ constraintAdjoint c (w ω).fst (c (w ω).fst)) 2 P :=
    MemLp.of_bound hm.aestronglyMeasurable (G * C)
      (Filter.Eventually.of_forall fun ω ↦ norm_constraintAdjoint_self_le hAss _)
  exact ⟨hs_meas.add (hm.const_smul ρ_k), hs_mem.add (hmem.const_smul ρ_k)⟩

/-- Measurability and `L²(P)` integrability of all **MoSSP-P** iterates `mosspPIter ... k` and
momentum estimators `polyakMomentum ... k`. -/
theorem measurable_memLp_mosspP
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) :
    ∀ k, Measurable (mosspPIter tf c h g ρ μ α β w₀ ξ k) ∧
      MemLp (mosspPIter tf c h g ρ μ α β w₀ ξ k) 2 P ∧
      Measurable (polyakMomentum tf c h g ρ μ α β w₀ ξ k) ∧
      MemLp (polyakMomentum tf c h g ρ μ α β w₀ ξ k) 2 P := fun k ↦ by
  induction k with
  | zero =>
      have hw0 : mosspPIter tf c h g ρ μ α β w₀ ξ 0 = fun _ ↦ w₀ :=
        funext (mosspPIter_zero tf c h g ρ μ α β w₀ ξ)
      have hs0 : polyakMomentum tf c h g ρ μ α β w₀ ξ 0 =
          fun ω ↦ ∇ (fun y ↦ tf y (ξ 0 ω)) w₀.fst :=
        funext (polyakMomentum_zero tf c h g ρ μ α β w₀ ξ)
      have hmem_map : MemLp (fun z ↦ ∇ (fun y ↦ tf y z) w₀.fst) 2 (P.map (ξ 0)) := by
        rw [hiid.map_eq 0]; exact horacle.memLp_grad w₀.fst
      exact ⟨by rw [hw0]; exact measurable_const, by rw [hw0]; exact memLp_const w₀,
        by
          rw [hs0]
          exact horacle.measurable_grad.comp (measurable_const.prodMk (hiid.measurable 0)),
        by rw [hs0]; exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable
          (hiid.measurable 0).aemeasurable).mp hmem_map⟩
  | succ k ih =>
      rcases ih with ⟨hw_meas, hw_mem, hs_meas, hs_mem⟩
      obtain ⟨hS_meas, hS_mem⟩ := penaltyEst_memLp_one hAss (ρ k) hw_meas hs_meas hs_mem
      have hS_eq : polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k = fun ω ↦
          polyakMomentum tf c h g ρ μ α β w₀ ξ k ω +
            ρ k • constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst
              (c (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) :=
        funext (polyakPenaltyEst_def tf c h g ρ μ α β w₀ ξ k)
      rw [← hS_eq] at hS_meas hS_mem
      have hw1_eq : mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) = fun ω ↦
          mosspJointStep h g (μ k) β (mosspPIter tf c h g ρ μ α β w₀ ξ k ω)
            (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω) :=
        funext (mosspPIter_succ tf c h g ρ μ α β w₀ ξ k)
      obtain ⟨hw1_meas, hw1_mem⟩ :=
        memLp_mosspJointStep_one hAss (hμ k) β hw_meas hw_mem hS_meas hS_mem
      rw [← hw1_eq] at hw1_meas hw1_mem
      have hx1_meas := measurable_joint_fst_p.comp hw1_meas
      have hg_mem := memLp_grad_tf_comp hAss horacle hx1_meas (hiid.measurable (k + 1))
        (hiid.map_eq (k + 1)) ((indepFun_mosspPIter_polyakMomentum (ρ := ρ) (α := α)
          hAss horacle hiid hμ β w₀ k).comp measurable_fst measurable_id)
      have hg_meas := horacle.measurable_grad.comp (hx1_meas.prodMk (hiid.measurable (k + 1)))
      have hs1_eq : polyakMomentum tf c h g ρ μ α β w₀ ξ (k + 1) = fun ω ↦
          (1 - α k) • polyakMomentum tf c h g ρ μ α β w₀ ξ k ω +
            α k • ∇ (fun y ↦ tf y (ξ (k + 1) ω))
              (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst :=
        funext (polyakMomentum_succ tf c h g ρ μ α β w₀ ξ k)
      exact ⟨hw1_meas, hw1_mem,
        by rw [hs1_eq]; exact (hs_meas.const_smul (1 - α k)).add (hg_meas.const_smul (α k)),
        by rw [hs1_eq]; exact (hs_mem.const_smul (1 - α k)).add (hg_mem.const_smul (α k))⟩

private lemma measurable_memLp_polyakPenaltyEst [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    Measurable (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k) ∧
      MemLp (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k) 2 P := by
  have hall := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  rw [show polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k = fun ω ↦
      polyakMomentum tf c h g ρ μ α β w₀ ξ k ω +
        ρ k • constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) from
    funext (polyakPenaltyEst_def tf c h g ρ μ α β w₀ ξ k)]
  exact penaltyEst_memLp_one hAss (ρ k) hall.1 hall.2.2.1 hall.2.2.2

/-- Integrability of `potentialVal` along **MoSSP-P** under `HasMonotoneStepBounds`. -/
theorem integrable_potentialVal_mosspP
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (w₀ : JointSpace n)
    (hw₀ : h w₀.fst ≠ ⊤) (k : ℕ) :
    Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k)
      (mosspPIter tf c h g ρ μ α β w₀ ξ k ω)) P :=
  integrable_potentialVal_of_step hAss hb w₀ hw₀ (mosspPIter_zero tf c h g ρ μ α β w₀ ξ)
    (mosspPIter_succ tf c h g ρ μ α β w₀ ξ)
    (fun j ↦ (measurable_memLp_polyakPenaltyEst hAss horacle hiid hb.pos_mu β w₀ j).1)
    (fun j ↦ (measurable_memLp_polyakPenaltyEst hAss horacle hiid hb.pos_mu β w₀ j).2) k

/-- Integrability of `smoothingDrift` along **MoSSP-P**. -/
theorem integrable_smoothingDrift_mosspP
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C
      (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω)) P :=
  have hall := measurable_memLp_mosspP hAss horacle hiid hμ β w₀ (k + 1)
  integrable_smoothingDrift_of_step C hall.1 hall.2.1

/-- Integrability of `‖mosspPError ... k‖²` along **MoSSP-P** when `0 ≤ ρ k`. -/
theorem integrable_norm_mosspPError_sq
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} {k : ℕ} (hρ : 0 ≤ ρ k) (hμ : ∀ j, 0 < μ j)
    (β : ℝ) (w₀ : JointSpace n) :
    Integrable (fun ω ↦ ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2) P := by
  have hall := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  have hS := measurable_memLp_polyakPenaltyEst (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  exact (integrable_norm_grad_error_sq_of_step hAss hρ hall.1 hS.1 hS.2).congr
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspPError_def])

/-- Integrability of `‖mosspPResidual ... k‖²` along **MoSSP-P** when `0 ≤ ρ k`. -/
theorem integrable_norm_mosspPResidual_sq
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} {k : ℕ} (hρ : 0 ≤ ρ k) (hμ : ∀ j, 0 < μ j)
    (β : ℝ) (w₀ : JointSpace n) :
    Integrable (fun ω ↦ ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2) P := by
  have hk := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  have hk1 := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ (k + 1)
  have hS := measurable_memLp_polyakPenaltyEst (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  exact (integrable_norm_unifiedResidual_sq_of_step hAss hρ (hμ k) hk.1 hk.2.1 hk1.1 hk1.2.1
    hS.1 hS.2).congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspPResidual_def])

/-- Integrability of `‖x^{k+1} - prox_{μ_k g}(z^k)‖²` along **MoSSP-P**. -/
theorem integrable_norm_mosspP_prox_diff_sq
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    Integrable (fun ω ↦ ‖(mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst -
      proxOp (μ k) (realToEReal g) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd‖ ^ 2) P :=
  have hk := measurable_memLp_mosspP hAss horacle hiid hμ β w₀ k
  have hk1 := measurable_memLp_mosspP hAss horacle hiid hμ β w₀ (k + 1)
  integrable_norm_prox_diff_sq_of_step hAss (hμ k) hk.1 hk.2.1 hk1.1 hk1.2.1

/-- Integrability of `‖c(x^{k+1})‖²` along **MoSSP-P**. -/
theorem integrable_norm_mosspP_c_sq
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    Integrable (fun ω ↦ ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst‖ ^ 2) P :=
  integrable_norm_c_sq_of_step hAss
    (measurable_memLp_mosspP hAss horacle hiid hμ β w₀ (k + 1)).1

/-- Integrability of `‖∇c(x^{k+1}) c(x^{k+1})‖²` along **MoSSP-P**. -/
theorem integrable_norm_mosspP_constraintAdjoint_self_sq
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) (k : ℕ) :
    Integrable (fun ω ↦ ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
      (c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst)‖ ^ 2) P :=
  integrable_norm_constraintAdjoint_self_sq_of_step hAss
    (measurable_memLp_mosspP hAss horacle hiid hμ β w₀ (k + 1)).1

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private lemma mosspPError_eq_polyakMomentum_sub_grad
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspPError f tf c h g ρ μ α β w₀ ξ k ω =
      polyakMomentum tf c h g ρ μ α β w₀ ξ k ω -
        ∇ f (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst := by
  rw [mosspPError_def, polyakPenaltyEst_def, gradient_quadPenalty hf hc (ρ k)]
  abel

/-- Initial error variance bound `𝔼[‖e⁰‖²] ≤ σ²` for **MoSSP-P**. -/
theorem expected_norm_mosspPError_zero_le
    [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) :
    ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have heq : (fun ω ↦ ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2) =
      fun ω ↦ ‖∇ (fun y ↦ tf y (ξ 0 ω)) w₀.fst - ∇ f w₀.fst‖ ^ 2 := by
    funext ω; rw [mosspPError_eq_polyakMomentum_sub_grad hAss.diff_f hAss.diff_c,
      polyakMomentum_zero, mosspPIter_zero]
  have hmeas : Measurable (fun z : Ξ ↦ ‖∇ (fun y ↦ tf y z) w₀.fst - ∇ f w₀.fst‖ ^ 2) :=
    (((horacle.measurable_grad.comp (measurable_const.prodMk measurable_id)).sub
      measurable_const).norm).pow_const 2
  rw [heq, ← integral_map (hiid.measurable 0).aemeasurable hmeas.aestronglyMeasurable,
    hiid.map_eq 0]
  exact horacle.var_le w₀.fst

omit [MeasurableSpace Ξ] in
/-- Almost-everywhere KKT inclusion for `mosspPResidual` at every step `k`. -/
theorem ae_mosspPResidual_inKKTInclusionAt
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    ∀ᵐ ω ∂P, InKKTInclusionAt f c h g
      (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
      (proxOp (μ k) (realToEReal g) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd)
      (mosspPResidual f tf c h g ρ μ α β w₀ ξ k ω)
      (ρ k • c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst) :=
  Filter.Eventually.of_forall (mosspPResidual_inKKTInclusionAt hAss.proper_h hAss.lsc_h
    hAss.convex_h hAss.convex_g hAss.diff_f hAss.diff_c hμ β w₀ ξ k)

end PrefixAndMemLp

/-! ### 2. Lemma C.7: Recursive Gradient Error with Polyak Momentum -/

section LemmaC7

variable {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ}
  {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
  {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
  {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}

private lemma continuous_grad_f_of_ass (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) :
    Continuous (fun x ↦ ∇ f x) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal L_f hAss.nonneg_Lf, dist_eq_norm, dist_eq_norm]
    exact hAss.lip_grad_f x y).continuous

private lemma integral_var_comp_of_indepFun [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {α' : Type*} [MeasurableSpace α'] {X : Ω → α'} {xOf : α' → PrimalSpace n}
    {Y : Ω → Ξ} (hX_meas : Measurable X) (hxOf_meas : Measurable xOf)
    (hY_meas : Measurable Y) (hY_map : P.map Y = ν) (hind : IndepFun X Y P) :
    Integrable (fun ω ↦ ‖∇ (fun y ↦ tf y (Y ω)) (xOf (X ω)) - ∇ f (xOf (X ω))‖ ^ 2) P ∧
      ∫ ω, ‖∇ (fun y ↦ tf y (Y ω)) (xOf (X ω)) - ∇ f (xOf (X ω))‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have hg_f_meas : Measurable (fun x ↦ ∇ f x) := (continuous_grad_f_of_ass hAss).measurable
  refine integrable_prod_bound_of_indepFun hX_meas hY_meas hY_map hind
    (((horacle.measurable_grad.comp ((hxOf_meas.comp measurable_fst).prodMk measurable_snd)).sub
      (hg_f_meas.comp (hxOf_meas.comp measurable_fst))).norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) (sq_nonneg _) fun a ↦ ?_
  have hmem := (horacle.memLp_grad (xOf a)).sub (memLp_const (∇ f (xOf a)))
  exact ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem,
    horacle.var_le (xOf a)⟩

private lemma integral_cross_comp_of_indepFun [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {α' : Type*} [MeasurableSpace α'] {X : Ω → α'}
    {xOf vOf : α' → PrimalSpace n} {Y : Ω → Ξ}
    (hX_meas : Measurable X) (hxOf_meas : Measurable xOf) (hvOf_meas : Measurable vOf)
    (hv_mem : MemLp (fun ω ↦ vOf (X ω)) 2 P)
    (hY_meas : Measurable Y) (hY_map : P.map Y = ν) (hind : IndepFun X Y P) :
    Integrable (fun ω ↦ ⟪vOf (X ω), ∇ (fun y ↦ tf y (Y ω)) (xOf (X ω)) - ∇ f (xOf (X ω))⟫) P ∧
      ∫ ω, ⟪vOf (X ω), ∇ (fun y ↦ tf y (Y ω)) (xOf (X ω)) - ∇ f (xOf (X ω))⟫ ∂P = 0 := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod ν := by
    rw [← hY_map]; exact hind.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable
  have h_isProb : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hg_f_meas : Measurable (fun x ↦ ∇ f x) := (continuous_grad_f_of_ass hAss).measurable
  let F : α' × Ξ → ℝ := fun p ↦ ⟪vOf p.1, ∇ (fun y ↦ tf y p.2) (xOf p.1) - ∇ f (xOf p.1)⟫
  have hF_meas : Measurable F := continuous_inner.measurable.comp ((hvOf_meas.comp
    measurable_fst).prodMk ((horacle.measurable_grad.comp ((hxOf_meas.comp measurable_fst).prodMk
    measurable_snd)).sub (hg_f_meas.comp (hxOf_meas.comp measurable_fst))))
  have hv_sq_int : Integrable (fun a ↦ ‖vOf a‖ ^ 2) (P.map X) :=
    (memLp_two_iff_integrable_sq_norm hvOf_meas.aestronglyMeasurable).mp
      ((memLp_map_measure_iff hvOf_meas.aestronglyMeasurable hX_meas.aemeasurable).mpr hv_mem)
  have hv_sq_prod : Integrable (fun p : α' × Ξ ↦ ‖vOf p.1‖ ^ 2) ((P.map X).prod ν) :=
    hv_sq_int.comp_fst ν
  have hvar := integral_var_comp_of_indepFun hAss horacle hX_meas hxOf_meas hY_meas hY_map hind
  have hg_sq_prod : Integrable
      (fun p : α' × Ξ ↦ ‖∇ (fun y ↦ tf y p.2) (xOf p.1) - ∇ f (xOf p.1)‖ ^ 2)
      ((P.map X).prod ν) := by
    have hmeas2 := (((horacle.measurable_grad.comp ((hxOf_meas.comp measurable_fst).prodMk
      measurable_snd)).sub (hg_f_meas.comp (hxOf_meas.comp measurable_fst))).norm).pow_const 2
    rw [← hprod]
    exact (integrable_map_measure (by rw [hprod]; exact hmeas2.aestronglyMeasurable)
      (hX_meas.prodMk hY_meas).aemeasurable).mpr hvar.1
  have hF_int_prod : Integrable F ((P.map X).prod ν) := by
    refine ((hv_sq_prod.add hg_sq_prod).div_const 2).mono' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hcs := abs_real_inner_le_norm (vOf p.1)
      (∇ (fun y ↦ tf y p.2) (xOf p.1) - ∇ f (xOf p.1))
    simp only [F, Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖vOf p.1‖ - ‖∇ (fun y ↦ tf y p.2) (xOf p.1) - ∇ f (xOf p.1)‖)]
  have hF_int_P : Integrable (fun ω ↦ F (X ω, Y ω)) P := by
    change Integrable (F ∘ fun ω ↦ (X ω, Y ω)) P
    exact (integrable_map_measure (by rw [hprod]; exact hF_meas.aestronglyMeasurable)
      (hX_meas.prodMk hY_meas).aemeasurable).mp (by rwa [hprod])
  have hint_eq : ∫ ω, F (X ω, Y ω) ∂P = ∫ p, F p ∂((P.map X).prod ν) := by
    rw [← integral_map (hX_meas.prodMk hY_meas).aemeasurable
      (by rw [hprod]; exact hF_meas.aestronglyMeasurable), hprod]
  rw [hint_eq, integral_prod _ hF_int_prod]
  have h_inner_zero : ∀ a : α', ∫ z, F (a, z) ∂ν = 0 := fun a ↦ by
    have h_int_z : Integrable (fun z ↦ ∇ (fun y ↦ tf y z) (xOf a) - ∇ f (xOf a)) ν :=
      ((horacle.memLp_grad (xOf a)).sub (memLp_const (∇ f (xOf a)))).integrable one_le_two
    have h_comm := (innerSL ℝ (vOf a)).integral_comp_comm h_int_z
    simp only [F, innerSL_apply_apply] at h_comm ⊢
    rw [h_comm, integral_sub ((horacle.memLp_grad (xOf a)).integrable one_le_two)
      (integrable_const _), horacle.unbiased (xOf a), integral_const]
    simp [measureReal_def]
  exact ⟨hF_int_P, by simp_rw [h_inner_zero, integral_zero]⟩

private lemma polyak_young_sq_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a b : PrimalSpace n) :
    (1 - α) ^ 2 * ‖a + b‖ ^ 2 ≤ (1 - α) * ‖a‖ ^ 2 + α⁻¹ * ‖b‖ ^ 2 := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have htri := sq_le_sq' (by linarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b])
    (norm_add_le a b)
  have hmul := mul_le_mul_of_nonneg_left htri (sq_nonneg (1 - α))
  have hid : (1 - α) * ‖a‖ ^ 2 + ((1 - α) ^ 2 / α) * ‖b‖ ^ 2 - (1 - α) ^ 2 * (‖a‖ + ‖b‖) ^ 2 =
      ((1 - α) / α) * (α * ‖a‖ - (1 - α) * ‖b‖) ^ 2 := by field_simp; ring
  have hdiff : 0 ≤ (1 - α) * ‖a‖ ^ 2 + ((1 - α) ^ 2 / α) * ‖b‖ ^ 2 -
      (1 - α) ^ 2 * (‖a‖ + ‖b‖) ^ 2 := by
    rw [hid]; exact mul_nonneg (div_nonneg h1m.le hα0.le) (sq_nonneg _)
  have h_inv : (1 - α) ^ 2 / α ≤ α⁻¹ := by
    rw [div_eq_mul_inv]; refine mul_le_of_le_one_left (inv_nonneg.mpr hα0.le) ?_
    nlinarith [sq_nonneg (1 - α)]
  linarith [mul_le_mul_of_nonneg_right h_inv (sq_nonneg ‖b‖)]

/-- **Lemma C.7**:
one-step expected squared error recursion for **MoSSP-P** under `0 < α_k < 1`. -/
theorem expected_norm_mosspPError_succ_le
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) {k : ℕ}
    (hα0 : 0 < α k) (hα1 : α k < 1) :
    ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ (k + 1) ω‖ ^ 2 ∂P ≤
      (1 - α k) * ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P +
        (α k)⁻¹ * L_f ^ 2 *
          ∫ ω, ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
            mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P +
        α k ^ 2 * σ ^ 2 := by
  have hk := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  have hk1 := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ (k + 1)
  let x₀ := fun ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst
  let x₁ := fun ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
  let s₀ := polyakMomentum tf c h g ρ μ α β w₀ ξ k
  let g₁ := fun ω ↦ ∇ f (x₁ ω)
  let gs := fun ω ↦ ∇ (fun y ↦ tf y (ξ (k + 1) ω)) (x₁ ω)
  have hx1_meas : Measurable x₁ := measurable_joint_fst_p.comp hk1.1
  have hind := indepFun_mosspPIter_polyakMomentum (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  have hg_f_cont := continuous_grad_f_of_ass hAss
  have hg1_meas : Measurable g₁ := hg_f_cont.measurable.comp hx1_meas
  have hg1_mem : MemLp g₁ 2 P := MemLp.of_bound hg1_meas.aestronglyMeasurable G
    (Filter.Eventually.of_forall fun ω ↦ hAss.bound_grad_f _)
  have hv_mem : MemLp (fun ω ↦ s₀ ω - g₁ ω) 2 P := hk.2.2.2.sub hg1_mem
  have hvar := integral_var_comp_of_indepFun hAss horacle (hx1_meas.prodMk hk.2.2.1) measurable_fst
    (hiid.measurable (k + 1)) (hiid.map_eq (k + 1)) hind
  have hcross := integral_cross_comp_of_indepFun hAss horacle (hx1_meas.prodMk hk.2.2.1)
    measurable_fst (measurable_snd.sub (hg_f_cont.measurable.comp measurable_fst)) hv_mem
    (hiid.measurable (k + 1)) (hiid.map_eq (k + 1)) hind
  have hterm1 : Integrable (fun ω ↦ (1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm (hk.2.2.1.sub hg1_meas).aestronglyMeasurable).mp
      hv_mem).const_mul _
  have hterm2 : Integrable (fun ω ↦ (2 * (1 - α k) * α k) * ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫) P :=
    hcross.1.const_mul _
  have hterm3 : Integrable (fun ω ↦ α k ^ 2 * ‖gs ω - g₁ ω‖ ^ 2) P := hvar.1.const_mul _
  have h_exp : ∀ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ (k + 1) ω‖ ^ 2 =
      (1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2 +
        (2 * (1 - α k) * α k) * ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫ + α k ^ 2 * ‖gs ω - g₁ ω‖ ^ 2 :=
    fun ω ↦ by
    rw [mosspPError_eq_polyakMomentum_sub_grad hAss.diff_f hAss.diff_c, polyakMomentum_succ]
    have hsp : (1 - α k) • s₀ ω + α k • gs ω - g₁ ω =
        (1 - α k) • (s₀ ω - g₁ ω) + α k • (gs ω - g₁ ω) := by
      simp_rw [smul_sub, sub_smul, one_smul]; abel
    rw [hsp, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hα1).le,
      Real.norm_of_nonneg hα0.le, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have h_ek_int : Integrable (fun ω ↦ ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2) P := by
    have hg0_m : Measurable (fun ω ↦ ∇ f (x₀ ω)) :=
      hg_f_cont.measurable.comp (measurable_joint_fst_p.comp hk.1)
    have hg0_mem : MemLp (fun ω ↦ ∇ f (x₀ ω)) 2 P :=
      MemLp.of_bound hg0_m.aestronglyMeasurable G (Filter.Eventually.of_forall fun _ ↦
        hAss.bound_grad_f _)
    exact ((memLp_two_iff_integrable_sq_norm (hk.2.2.1.sub hg0_m).aestronglyMeasurable).mp
      (hk.2.2.2.sub hg0_mem)).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.sub_apply]
        rw [mosspPError_eq_polyakMomentum_sub_grad hAss.diff_f hAss.diff_c])
  have hw_int : Integrable (fun ω ↦ ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
      mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hk1.1.sub hk.1).aestronglyMeasurable).mp (hk1.2.1.sub hk.2.1)
  have h_pt1 : ∀ ω, (1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2 ≤
      (1 - α k) * ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 + (α k)⁻¹ * L_f ^ 2 *
        ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
          mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 := fun ω ↦ by
    have hsp : s₀ ω - g₁ ω = mosspPError f tf c h g ρ μ α β w₀ ξ k ω +
        (∇ f (x₀ ω) - g₁ ω) := by
      simp only [s₀, g₁, x₀]
      rw [mosspPError_eq_polyakMomentum_sub_grad hAss.diff_f hAss.diff_c]; abel
    have hyoung := hsp ▸ polyak_young_sq_le hα0 hα1
      (mosspPError f tf c h g ρ μ α β w₀ ξ k ω) (∇ f (x₀ ω) - g₁ ω)
    have h2 : ‖x₀ ω - x₁ ω‖ ^ 2 ≤ ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
        mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 := by
      rw [norm_sub_rev (x₀ ω), norm_sub_joint_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hnn_lip : 0 ≤ L_f * ‖x₀ ω - x₁ ω‖ := mul_nonneg hAss.nonneg_Lf (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∇ f (x₀ ω) - g₁ ω)])
      (hAss.lip_grad_f (x₀ ω) (x₁ ω))
    rw [mul_pow] at hsq
    have hlip := hsq.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hα0.le)]
  have hint1 : ∫ ω, (1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2 ∂P ≤
      (1 - α k) * ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P +
        (α k)⁻¹ * L_f ^ 2 * ∫ ω, ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
          mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P := by
    have hm := integral_mono hterm1 ((h_ek_int.const_mul _).add (hw_int.const_mul _)) h_pt1
    simp only [Pi.add_apply] at hm
    rwa [integral_add (h_ek_int.const_mul _) (hw_int.const_mul _),
      integral_const_mul (1 - α k), integral_const_mul ((α k)⁻¹ * L_f ^ 2)] at hm
  have hint2 : ∫ ω, (2 * (1 - α k) * α k) * ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫ ∂P = 0 := by
    have hcross2 : ∫ ω, ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫ ∂P = 0 := hcross.2
    rw [integral_const_mul, hcross2, mul_zero]
  have hint3 : ∫ ω, α k ^ 2 * ‖gs ω - g₁ ω‖ ^ 2 ∂P ≤ α k ^ 2 * σ ^ 2 := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hvar.2 (sq_nonneg _)
  have hint_eq : ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ (k + 1) ω‖ ^ 2 ∂P =
      (∫ ω, (1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2 ∂P +
        ∫ ω, (2 * (1 - α k) * α k) * ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫ ∂P) +
        ∫ ω, α k ^ 2 * ‖gs ω - g₁ ω‖ ^ 2 ∂P := by
    have ha1 : ∫ ω, ((1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2 +
        (2 * (1 - α k) * α k) * ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫) ∂P =
        ∫ ω, (1 - α k) ^ 2 * ‖s₀ ω - g₁ ω‖ ^ 2 ∂P +
          ∫ ω, (2 * (1 - α k) * α k) * ⟪s₀ ω - g₁ ω, gs ω - g₁ ω⟫ ∂P :=
      integral_add hterm1 hterm2
    rw [funext h_exp, ← ha1]
    exact integral_add (hterm1.add hterm2) hterm3
  linarith

end LemmaC7

/-! ### 3. Lemma C.8: Weighted Error Accumulation of Polyak Momentum -/

section LemmaC8

variable {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ}
  {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
  {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
  {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}

private lemma sum_range_sub_succ (F : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (F k - F (k + 1)) = F 0 - F K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Lemma C.8, Eq. (44)**:
weighted average error accumulation bound for **MoSSP-P** under `HasMonotoneStepBounds` and
`HasPolyakCoupling` for all `K ≥ 1`. -/
theorem avg_weighted_expected_norm_mosspPError_sq_le
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hc : HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        μ k * ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P ≤
      3 * (potentialVal f c h g (ρ 0) (μ 0) w₀ - potentialLowerBound f h g G (μ 0)) / K +
        2 * (∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P) / K +
        3 / K * ∑ k ∈ Finset.range K, (C ^ 2 / 2 * (ρ (k + 1) - ρ k) +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C
            (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω) ∂P) +
        2 / K * ∑ k ∈ Finset.range K, α k ^ 2 * σ ^ 2 := by
  let Φ : ℕ → ℝ := fun k ↦ ∫ ω, potentialVal f c h g (ρ k) (μ k)
    (mosspPIter tf c h g ρ μ α β w₀ ξ k ω) ∂P
  let E : ℕ → ℝ := fun k ↦ ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P
  let W : ℕ → ℝ := fun k ↦ ∫ ω, ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
    mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P
  let D : ℕ → ℝ := fun k ↦ ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C
    (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω) ∂P
  have hdom : ∀ k ω, h (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst ≠ ⊤ :=
    apply_wSeq_fst_ne_top hAss.proper_h hAss.lsc_h hAss.convex_h hb.pos_mu
      (fun ω ↦ by rw [mosspPIter_zero]; exact hw₀) (mosspPIter_succ tf c h g ρ μ α β w₀ ξ)
  have hstep : ∀ k : ℕ, μ k * E k ≤
      3 * (Φ k - Φ (k + 1) + (C ^ 2 / 2 * (ρ (k + 1) - ρ k) + D k)) +
        2 * (E k - E (k + 1)) + 2 * (α k ^ 2 * σ ^ 2) := fun k ↦ by
    have hρk : 0 ≤ ρ k := (hb.pos_rho0.trans_le (hb.rho0_le k)).le
    have hIntPot_k := integrable_potentialVal_mosspP (α := α) hAss horacle hiid hb w₀ hw₀ k
    have hIntPot_k1 := integrable_potentialVal_mosspP (α := α) hAss horacle hiid hb w₀ hw₀ (k + 1)
    have hIntD := integrable_smoothingDrift_mosspP (ρ := ρ) (α := α)
      hAss horacle hiid hb.pos_mu β w₀ k
    have hIntE := integrable_norm_mosspPError_sq (α := α) (k := k) hAss horacle hiid hρk
      hb.pos_mu β w₀
    have hk_m := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hb.pos_mu β w₀ k
    have hk1_m := measurable_memLp_mosspP (ρ := ρ) (α := α) hAss horacle hiid hb.pos_mu β w₀
      (k + 1)
    have hIntW : Integrable (fun ω ↦ ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω -
        mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hk1_m.1.sub hk_m.1).aestronglyMeasurable).mp
        (hk1_m.2.1.sub hk_m.2.1)
    let L_k := penaltySmoothConst (ρ k) ρ₀ L_f G C L_c
    let P_k := fun ω ↦ potentialVal f c h g (ρ k) (μ k) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω)
    let P_1 := fun ω ↦
      potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω)
    let W_k := fun ω ↦
      ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω - mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2
    let D_k := fun ω ↦
      smoothingDrift (μ k) (μ (k + 1)) C (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω)
    let E_k := fun ω ↦ ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2
    let c_w := ((2 * μ k)⁻¹ - L_k) / 2; let d_k := (ρ (k + 1) - ρ k) / 2 * C ^ 2
    have hdesc_int : Φ (k + 1) ≤ Φ k - c_w * W k + d_k + D k + μ k * E k := by
      have h1 := hIntPot_k.sub (hIntW.const_mul c_w); have h2 := h1.add (integrable_const d_k)
      have h3 := h2.add hIntD; have h4 := h3.add (hIntE.const_mul (μ k))
      have hm := integral_mono hIntPot_k1 h4 fun ω ↦ by
        have hd := potentialVal_descent_step hAss (hdom k ω) hb.pos_rho0 (hb.rho0_le k)
          (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k)
          hb.pos_beta hb.beta_le_one (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω)
        rwa [← mosspPIter_succ, ← mosspPError_def] at hd
      have he1 : ∫ ω, P_k ω - c_w * W_k ω ∂P = Φ k - c_w * W k :=
        (integral_sub hIntPot_k (hIntW.const_mul c_w)).trans
          (congrArg (_ - ·) (integral_const_mul c_w W_k))
      have he2 : ∫ ω, (P_k ω - c_w * W_k ω) + d_k ∂P = (Φ k - c_w * W k) + d_k := by
        rw [← he1]
        exact (integral_add h1 (integrable_const d_k)).trans
          (congrArg (_ + ·) (by simp [measureReal_def]))
      have he3 : ∫ ω, ((P_k ω - c_w * W_k ω) + d_k) + D_k ω ∂P =
          ((Φ k - c_w * W k) + d_k) + D k := by
        rw [← he2]; exact integral_add h2 hIntD
      have he4 : ∫ ω, (((P_k ω - c_w * W_k ω) + d_k) + D_k ω) + μ k * E_k ω ∂P =
          (((Φ k - c_w * W k) + d_k) + D k) + μ k * E k := by
        rw [← he3]
        exact (integral_add h3 (hIntE.const_mul (μ k))).trans
          (congrArg (_ + ·) (integral_const_mul (μ k) E_k))
      change Φ (k + 1) ≤ ∫ ω, (((P_k ω - c_w * W_k ω) + d_k) + D_k ω) + μ k * E_k ω ∂P at hm
      rwa [he4] at hm
    have hrec := expected_norm_mosspPError_succ_le (ρ := ρ) hAss horacle hiid hb.pos_mu β w₀
      (hc.pos_alpha k) (hc.alpha_lt_one k)
    have hW_nn : 0 ≤ W k := integral_nonneg fun _ ↦ sq_nonneg _
    have hμk := hb.pos_mu k; have hαk := hc.pos_alpha k
    have h2μ_le_α : 2 * μ k ≤ α k := by
      have hmul := mul_le_mul_of_nonneg_left (hc.inv_alpha_le k) (by positivity : 0 ≤ 2 * μ k * α k)
      have h1 : 2 * μ k * α k * (α k)⁻¹ = 2 * μ k := by field_simp
      have h2 : 2 * μ k * α k * (2 * μ k)⁻¹ = α k := by field_simp
      linarith
    have hW_coeff : -c_w + (α k)⁻¹ * L_f ^ 2 ≤ 0 := by
      have hs := hc.smooth_add_le k; have : 0 < (2 * μ k)⁻¹ := by positivity
      rw [div_eq_mul_inv] at hs; dsimp only [c_w, L_k] at hs ⊢; linarith
    have hW_drop : (-c_w + (α k)⁻¹ * L_f ^ 2) * W k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hW_coeff hW_nn
    have hE_k_nn : 0 ≤ E k := integral_nonneg fun _ ↦ sq_nonneg _
    have h_step_A : μ k * E k ≤ (Φ k - Φ (k + 1) + (C ^ 2 / 2 * (ρ (k + 1) - ρ k) + D k)) +
        (E k - E (k + 1)) + α k ^ 2 * σ ^ 2 := by
      have : d_k = C ^ 2 / 2 * (ρ (k + 1) - ρ k) := by dsimp [d_k]; ring
      have : (μ k - α k) * E k ≤ -(μ k * E k) := by nlinarith
      dsimp only [Φ, E, W, D] at hdesc_int hrec ⊢; linarith
    have h_gap_nn : 0 ≤ (Φ k - Φ (k + 1) + (C ^ 2 / 2 * (ρ (k + 1) - ρ k) + D k)) +
        μ k * E k := by
      have h1 := hIntPot_k.sub hIntPot_k1; have h2 := h1.add hIntD
      have h3 := h2.add (integrable_const d_k)
      have hpt : ∀ ω, (0 : ℝ) ≤ P_k ω - P_1 ω + D_k ω + d_k + μ k * E_k ω := fun ω ↦ by
        have hd := norm_jointStep_sub_sq_le hAss (hdom k ω) hb.pos_rho0 (hb.rho0_le k)
          (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k) (hb.mu_mul_smooth_le k)
          hb.pos_beta hb.beta_le_one (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω)
        rw [← mosspPIter_succ, ← mosspPError_def] at hd
        have hden : 0 < 4 * μ k / (1 - 2 * μ k * L_k) := by
          have : 0 < 1 - 2 * μ k * L_k := by linarith [hb.mu_mul_smooth_le k]
          positivity
        dsimp only [P_k, P_1, D_k, d_k, E_k, L_k] at hden ⊢
        nlinarith [sq_nonneg
          ‖mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω - mosspPIter tf c h g ρ μ α β w₀ ξ k ω‖]
      have hm : 0 ≤ ∫ ω, (((P_k ω - P_1 ω) + D_k ω) + d_k) + μ k * E_k ω ∂P :=
        integral_nonneg hpt
      have he1 : ∫ ω, P_k ω - P_1 ω ∂P = Φ k - Φ (k + 1) := integral_sub hIntPot_k hIntPot_k1
      have he2 : ∫ ω, (P_k ω - P_1 ω) + D_k ω ∂P = (Φ k - Φ (k + 1)) + D k := by
        rw [← he1]; exact integral_add h1 hIntD
      have he3 : ∫ ω, ((P_k ω - P_1 ω) + D_k ω) + d_k ∂P = ((Φ k - Φ (k + 1)) + D k) + d_k := by
        rw [← he2]
        exact (integral_add h2 (integrable_const d_k)).trans
          (congrArg (_ + ·) (by simp [measureReal_def]))
      have he4 : ∫ ω, (((P_k ω - P_1 ω) + D_k ω) + d_k) + μ k * E_k ω ∂P =
          (((Φ k - Φ (k + 1)) + D k) + d_k) + μ k * E k := by
        rw [← he3]
        exact (integral_add h3 (hIntE.const_mul (μ k))).trans
          (congrArg (_ + ·) (integral_const_mul (μ k) E_k))
      rw [he4] at hm
      linarith [show d_k = C ^ 2 / 2 * (ρ (k + 1) - ρ k) by dsimp [d_k]; ring]
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep k
  have hPhi0 : Φ 0 = potentialVal f c h g (ρ 0) (μ 0) w₀ := by dsimp [Φ]; simp [mosspPIter_zero]
  have hPhiK_lo : potentialLowerBound f h g G (μ 0) ≤ Φ K := by
    have hIntPot_K := integrable_potentialVal_mosspP (α := α) hAss horacle hiid hb w₀ hw₀ K
    simpa [Φ] using integral_mono (integrable_const _) hIntPot_K fun ω ↦
      potentialVal_ge_potentialLowerBound hAss (hb.pos_rho0.trans_le (hb.rho0_le K)).le
        (hb.pos_mu K) (antitone_nat_of_succ_le hb.anti_mu (Nat.zero_le K)) (hdom K ω)
  have hEK_nn : 0 ≤ E K := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, show ∑ k ∈ Finset.range K,
      (Φ k - Φ (k + 1) + (C ^ 2 / 2 * (ρ (k + 1) - ρ k) + D k)) =
      (∑ k ∈ Finset.range K, (Φ k - Φ (k + 1))) +
        ∑ k ∈ Finset.range K, (C ^ 2 / 2 * (ρ (k + 1) - ρ k) + D k) from Finset.sum_add_distrib,
    sum_range_sub_succ Φ K, sum_range_sub_succ E K] at hsum
  have havg := mul_le_mul_of_nonneg_left (show ∑ k ∈ Finset.range K, μ k * E k ≤
      3 * (potentialVal f c h g (ρ 0) (μ 0) w₀ - potentialLowerBound f h g G (μ 0)) + 2 * E 0 +
        3 * ∑ k ∈ Finset.range K, (C ^ 2 / 2 * (ρ (k + 1) - ρ k) + D k) +
        2 * ∑ k ∈ Finset.range K, α k ^ 2 * σ ^ 2 by linarith)
    (inv_nonneg.mpr (Nat.cast_pos.mpr hK).le)
  refine havg.trans_eq (by ring)

/-- **Lemma C.8, Eq. (45)**:
constant-parameter average error bound for **MoSSP-P** when `ρ_k ≡ ρConst`, `μ_k ≡ μConst`,
`α_k ≡ αConst` for all `k ≥ 0`. -/
theorem avg_expected_norm_mosspPError_sq_le_const
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hc : HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P ≤
      3 * (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) /
          (μConst * K) +
        2 * (∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P) / (μConst * K) +
        2 * αConst ^ 2 * σ ^ 2 / μConst := by
  have hw := avg_weighted_expected_norm_mosspPError_sq_le hAss horacle hiid hb hc w₀ hw₀ hK
  have hμ_pos : 0 < μConst := hμ_const 0 ▸ hb.pos_mu 0
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_eq : ∑ k ∈ Finset.range K,
        μ k * ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P =
      μConst * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hμ_const k]
  have hdrift0 : ∑ k ∈ Finset.range K, (C ^ 2 / 2 * (ρ (k + 1) - ρ k) +
      ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C
        (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω) ∂P) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hρ_const (k + 1), hρ_const k, sub_self, mul_zero, zero_add]
      simp [hμ_const k, hμ_const (k + 1), smoothingDrift_self]
  have hα_sum : ∑ k ∈ Finset.range K, α k ^ 2 * σ ^ 2 = (K : ℝ) * (αConst ^ 2 * σ ^ 2) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hα_const k], Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hsum_eq, hρ_const 0, hμ_const 0, hdrift0, hα_sum, mul_zero, add_zero] at hw
  have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hμ_pos.le)
  have h_lhs : μConst⁻¹ * ((K : ℝ)⁻¹ * (μConst * ∑ k ∈ Finset.range K,
      ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P)) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P := by field_simp
  let A := potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst
  let B := ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P
  rw [h_lhs] at hmul
  exact hmul.trans_eq (by change μConst⁻¹ * (3 * A / K + 2 * B / K + 2 / K * ((K : ℝ) *
    (αConst ^ 2 * σ ^ 2))) = 3 * A / (μConst * K) + 2 * B / (μConst * K) +
      2 * αConst ^ 2 * σ ^ 2 / μConst; field_simp)

end LemmaC8

/-! ### 4. Lemma C.9: Constant-Parameter Criticality, Stationarity, and Feasibility Bounds -/

section LemmaC9

variable {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ}
  {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
  {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
  {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}

private lemma integrable_mosspP_err_unfolded
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (w₀ : JointSpace n) (k : ℕ) :
    Integrable (fun ω ↦ ‖polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω -
      ∇ (quadPenalty f c (ρ k)) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst‖ ^ 2) P :=
  (integrable_norm_mosspPError_sq (α := α) (k := k) hAss horacle hiid
    (hb.pos_rho0.trans_le (hb.rho0_le k)).le hb.pos_mu β w₀).congr
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspPError_def])

private lemma integrable_mosspP_res_unfolded
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (w₀ : JointSpace n) (k : ℕ) :
    Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd
      (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
      (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω)‖ ^ 2) P :=
  (integrable_norm_mosspPResidual_sq (α := α) (k := k) hAss horacle hiid
    (hb.pos_rho0.trans_le (hb.rho0_le k)).le hb.pos_mu β w₀).congr
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspPResidual_def])

/-- **Lemma C.9, Eq. (49)**: constant-parameter bound on the criticality residuals for
**MoSSP-P** with exact coefficients `96 M₀ + 9`, `48 M₀ + 6`, and `48 M₀ + 6`. -/
theorem polyak_criticality_measure_const_le
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hc : HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K) :
    let M₀ : ℝ := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2
    max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst -
          proxOp μConst (realToEReal g)
            (mosspPIter tf c h g ρ μ α β w₀ ξ p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤
      (96 * M₀ + 9) / (μConst * K) *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) +
        (48 * M₀ + 6) / (μConst * K) *
          (∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P) +
        (48 * M₀ + 6) * αConst ^ 2 * σ ^ 2 / μConst := by
  intro M₀
  have hμ_pos : 0 < μConst := hμ_const 0 ▸ hb.pos_mu 0
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmax := max_expected_norm_residual_sq_le_const_mu hAss hb hμ_const hK
    (wSeq := mosspPIter tf c h g ρ μ α β w₀ ξ) (GSeq := polyakPenaltyEst tf c h g ρ μ α β w₀ ξ)
    (fun ω ↦ by rw [mosspPIter_zero]; exact hw₀)
    (fun k _ ω ↦ mosspPIter_succ tf c h g ρ μ α β w₀ ξ k ω)
    (fun k _ ↦ integrable_potentialVal_mosspP hAss horacle hiid hb w₀ hw₀ k)
    (fun k _ ↦ integrable_mosspP_err_unfolded hAss horacle hiid hb w₀ k)
    (fun k _ ↦ integrable_mosspP_res_unfolded hAss horacle hiid hb w₀ k)
    (fun k _ ↦ integrable_norm_mosspP_prox_diff_sq hAss horacle hiid hb.pos_mu β w₀ k)
  have hρ_sum : ∑ k ∈ Finset.range K, (ρ (k + 1) - ρ k) / 2 * C ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hρ_const (k + 1), hρ_const k, sub_self, zero_div, zero_mul]
  have hpot0 : ∫ ω, potentialVal f c h g (ρ 0) μConst
      (mosspPIter tf c h g ρ μ α β w₀ ξ 0 ω) ∂P = potentialVal f c h g ρConst μConst w₀ := by
    simp [mosspPIter_zero, hρ_const 0]
  have he_eq : (24 * M₀ + 3) / K * ∑ k ∈ Finset.range K,
      ∫ ω, ‖polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω -
        ∇ (quadPenalty f c (ρ k)) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst‖ ^ 2 ∂P =
      (24 * M₀ + 3) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P) := by
    simp_rw [← mosspPError_def]; ring
  rw [hρ_sum, mul_zero, add_zero, hpot0, show (∫ p, ‖mosspUnifiedResidual f c g (ρ p.2.val)
      (μ p.2.val) (mosspPIter tf c h g ρ μ α β w₀ ξ p.2.val p.1).snd
      (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
      (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ p.2.val p.1)‖ ^ 2 ∂(randomizedOutputMeasure P K)) =
      (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂(randomizedOutputMeasure P K))
      from by congr 1; funext p; rw [mosspPResidual_def],
    show (∫ p, ‖(mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst -
      proxOp (μ p.2.val) (realToEReal g) (mosspPIter tf c h g ρ μ α β w₀ ξ p.2.val p.1).snd‖ ^ 2
      ∂(randomizedOutputMeasure P K)) = (∫ p, ‖(mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1)
      p.1).fst - proxOp μConst (realToEReal g) (mosspPIter tf c h g ρ μ α β w₀ ξ
      p.2.val p.1).snd‖ ^ 2 ∂(randomizedOutputMeasure P K)) from by
      congr 1; funext p; rw [hμ_const p.2.val], he_eq] at hmax
  have hmul := mul_le_mul_of_nonneg_left (avg_expected_norm_mosspPError_sq_le_const hAss horacle
    hiid hb hc hρ_const hμ_const hα_const w₀ hw₀ hK) (by dsimp [M₀]; positivity : 0 ≤ 24 * M₀ + 3)
  let A := potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst
  let B := ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P
  have hrhs : 24 * M₀ / (μConst * K) * A + (24 * M₀ + 3) * (3 * A / (μConst * K) +
      2 * B / (μConst * K) + 2 * αConst ^ 2 * σ ^ 2 / μConst) = (96 * M₀ + 9) / (μConst * K) * A +
      (48 * M₀ + 6) / (μConst * K) * B + (48 * M₀ + 6) * αConst ^ 2 * σ ^ 2 / μConst := by
    field_simp; ring
  dsimp only [M₀] at hmax hmul hrhs ⊢; linarith

/-- **Lemma C.9, Eq. (50)**: constant-parameter bound on the infeasible stationarity residual
for **MoSSP-P** with exact coefficients `192 M₁ + 18`, `12 + 96 M₁`, `12 + 96 M₁`, and
`18 G² / ρ²`. -/
theorem polyak_infeasible_stationarity_const_le
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hc : HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K) :
    let M₁ : ℝ := 1 / 16 + β⁻¹ ^ 2
    ∫ p, ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
        (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤
      (192 * M₁ + 18) / (μConst * ρConst ^ 2 * K) *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) +
        (12 + 96 * M₁) / (μConst * ρConst ^ 2 * K) *
          (∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P) +
        (12 + 96 * M₁) * αConst ^ 2 * σ ^ 2 / (μConst * ρConst ^ 2) +
        18 * G ^ 2 / ρConst ^ 2 := by
  intro M₁
  have hρ_pos : 0 < ρConst := hρ_const 0 ▸ (hb.pos_rho0.trans_le (hb.rho0_le 0))
  have hμ_pos : 0 < μConst := hμ_const 0 ▸ hb.pos_mu 0
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hadj := expected_norm_constraintAdjoint_self_sq_le_const_mu hAss hb hμ_const hK
    (wSeq := mosspPIter tf c h g ρ μ α β w₀ ξ) (GSeq := polyakPenaltyEst tf c h g ρ μ α β w₀ ξ)
    (fun ω ↦ by rw [mosspPIter_zero]; exact hw₀)
    (fun k _ ω ↦ mosspPIter_succ tf c h g ρ μ α β w₀ ξ k ω)
    (fun k _ ↦ integrable_potentialVal_mosspP hAss horacle hiid hb w₀ hw₀ k)
    (fun k _ ↦ integrable_mosspP_err_unfolded hAss horacle hiid hb w₀ k)
    (fun k _ ↦ integrable_mosspP_res_unfolded hAss horacle hiid hb w₀ k)
    (fun k _ ↦ integrable_norm_mosspP_constraintAdjoint_self_sq hAss horacle hiid hb.pos_mu β w₀ k)
  have hρ_sum : ∑ k ∈ Finset.range K, (ρ (k + 1) - ρ k) / 2 * C ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hρ_const (k + 1), hρ_const k, sub_self, zero_div, zero_mul]
  have hpot0 : ∫ ω, potentialVal f c h g (ρ 0) μConst
      (mosspPIter tf c h g ρ μ α β w₀ ξ 0 ω) ∂P = potentialVal f c h g ρConst μConst w₀ := by
    simp [mosspPIter_zero, hρ_const 0]
  have he_eq : (6 + 48 * M₁) / (ρConst ^ 2 * K) * ∑ k ∈ Finset.range K,
      ∫ ω, ‖polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω -
        ∇ (quadPenalty f c (ρ k)) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst‖ ^ 2 ∂P =
      (6 + 48 * M₁) / ρConst ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ k ω‖ ^ 2 ∂P) := by
    simp_rw [← mosspPError_def]; ring
  rw [show minPenalty ρ K = ρConst from by rw [show ρ = fun _ ↦ ρConst from funext hρ_const,
    minPenalty_const ρConst hK], hρ_sum, add_zero, hpot0, he_eq] at hadj
  have hmul := mul_le_mul_of_nonneg_left (avg_expected_norm_mosspPError_sq_le_const hAss horacle
    hiid hb hc hρ_const hμ_const hα_const w₀ hw₀ hK)
    (by dsimp [M₁]; positivity : 0 ≤ (6 + 48 * M₁) / ρConst ^ 2)
  let A := potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst
  let B := ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P
  have hrhs : 48 * M₁ / (ρConst ^ 2 * μConst * K) * A + 18 * G ^ 2 / ρConst ^ 2 +
      (6 + 48 * M₁) / ρConst ^ 2 * (3 * A / (μConst * K) + 2 * B / (μConst * K) +
        2 * αConst ^ 2 * σ ^ 2 / μConst) = (192 * M₁ + 18) / (μConst * ρConst ^ 2 * K) * A +
        (12 + 96 * M₁) / (μConst * ρConst ^ 2 * K) * B +
        (12 + 96 * M₁) * αConst ^ 2 * σ ^ 2 / (μConst * ρConst ^ 2) + 18 * G ^ 2 / ρConst ^ 2 := by
    field_simp; ring
  dsimp only [M₁] at hadj hmul hrhs ⊢; linarith

/-- **Lemma C.9** (feasibility bound under `IsNonsingularAlongIterates`): constant-parameter
expected squared constraint violation `𝔼[‖c(x^{R+1})‖²]` for **MoSSP-P**. -/
theorem polyak_feasibility_const_le
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β δ ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hc : HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K)
    (hns : IsNonsingularAlongIterates P c
      (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) δ) :
    let M₁ : ℝ := 1 / 16 + β⁻¹ ^ 2
    ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤
      (192 * M₁ + 18) / (δ ^ 2 * μConst * ρConst ^ 2 * K) *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) +
        (12 + 96 * M₁) / (δ ^ 2 * μConst * ρConst ^ 2 * K) *
          (∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P) +
        (12 + 96 * M₁) * αConst ^ 2 * σ ^ 2 / (δ ^ 2 * μConst * ρConst ^ 2) +
        18 * G ^ 2 / (δ ^ 2 * ρConst ^ 2) := by
  intro M₁
  obtain ⟨hδ, hns_ae⟩ := (isNonsingularAlongIterates_def P c _ δ).mp hns
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hadj := polyak_infeasible_stationarity_const_le hAss horacle hiid hb hc hρ_const hμ_const
    hα_const w₀ hw₀ hK
  have hcsq_le : δ ^ 2 * ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
      ∂(randomizedOutputMeasure P K) ≤
      ∫ p, ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
        (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
        ∂(randomizedOutputMeasure P K) := by
    have hmono : ∀ k < K, δ ^ 2 * ∫ ω,
        ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst‖ ^ 2 ∂P ≤
        ∫ ω, ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst)‖ ^ 2 ∂P := fun k _ ↦ by
      rw [← integral_const_mul]
      refine integral_mono_ae ((integrable_norm_mosspP_c_sq hAss horacle hiid hb.pos_mu β w₀
        k).const_mul _) (integrable_norm_mosspP_constraintAdjoint_self_sq hAss horacle hiid
        hb.pos_mu β w₀ k) ?_
      filter_upwards [hns_ae (k + 1)] with ω hω
      have hsq := sq_le_sq' (by linarith [mul_nonneg hδ.le (norm_nonneg
        (c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst)), norm_nonneg (constraintAdjoint c
        (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
        (c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst))]) hω
      rwa [mul_pow] at hsq
    rw [integral_randomizedOutputMeasure hK (fun k _ ↦
        integrable_norm_mosspP_c_sq hAss horacle hiid hb.pos_mu β w₀ k),
      integral_randomizedOutputMeasure hK (fun k _ ↦
        integrable_norm_mosspP_constraintAdjoint_self_sq hAss horacle hiid hb.pos_mu β w₀ k)]
    have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range K) ↦
      hmono k (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)
    linarith [show δ ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω,
      ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst‖ ^ 2 ∂P) =
      (K : ℝ)⁻¹ * (δ ^ 2 * ∑ k ∈ Finset.range K, ∫ ω,
        ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst‖ ^ 2 ∂P) by ring]
  have hmul := mul_le_mul_of_nonneg_left (hcsq_le.trans hadj) (inv_nonneg.mpr (sq_nonneg δ))
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hlhs : (δ ^ 2)⁻¹ * (δ ^ 2 * ∫ p,
      ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K)) =
      ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) := by field_simp
  rw [hlhs] at hmul
  exact hmul.trans_eq (by dsimp only [M₁]; field_simp)

end LemmaC9

end Papers.arxiv_2605_29635

end
