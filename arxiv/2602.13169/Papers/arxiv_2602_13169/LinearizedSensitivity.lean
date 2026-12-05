module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.LinearizedMFG

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic Fréchet Remainder and Parameter Sensitivity for Linearized MFGs

Uniform quadratic remainder (`valueSolOn_measureSolOn_quadratic_remainder`), `η`-Lipschitz
sensitivity (`linSolOn_lipschitz_eta`), linearized semigroup property (`linSolOn_semigroup`), and
initial-time `t₀`-Lipschitz sensitivity (`linSolOn_lipschitz_initTime`) for `arXiv:2602.13169v1`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2602_13169

/-! ## 4. Quadratic Fréchet Remainder and `(t₀, η)`-Lipschitz Sensitivity -/

private theorem norm_sub_fderiv_le_sq_of_lipschitzOnWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {L : ℝ≥0} (hS : Convex ℝ S)
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z) (hf_lip : LipschitzOnWith L (fderiv ℝ f) S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 :=
  (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (s := S ∩ closedBall x ‖y - x‖)
    (fun z hz ↦ (hf_diff z hz.1).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (hf_lip.norm_sub_le hz.1 hx).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz.2) (NNReal.coe_nonneg L)))
    (hS.inter (convex_closedBall x ‖y - x‖))
    ⟨hx, mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, by simp [dist_eq_norm]⟩).trans_eq (by ring)

/-- **Uniform quadratic Fréchet remainder** for `(M.valueSolOn, M.measureSolOn)` with respect to
initial-measure perturbations `h = (η₂ : EuclideanSpace ℝ (Fin d)) - η₁`. -/
theorem FiniteStateMFG.valueSolOn_measureSolOn_quadratic_remainder {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) :
    ∃ C_quad > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d, ∀ t ∈ Icc t₀ M.horizon,
      let h : EuclideanSpace ℝ (Fin d) := (η₂ : EuclideanSpace ℝ (Fin d)) - η₁
      ‖M.valueSolOn t₀ η₂ t - M.valueSolOn t₀ η₁ t - M.linValueSolOn t₀ η₁ h t‖ ≤
          C_quad * ‖h‖ ^ 2 ∧
        ‖M.measureSolOn t₀ η₂ t - M.measureSolOn t₀ η₁ t - M.linMeasureSolOn t₀ η₁ h t‖ ≤
          C_quad * ‖h‖ ^ 2 := by
  obtain ⟨W, W', _, _, _, _, _, B_H2, L_F, L_g, L_γ, L_dγ, _, hWW', _, _, _, _, hBH2_nn,
    hbox, _, hLγ, hHc2, _, hLdγ, _, hBH2, hF_lip, hg_lip, _, _⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨C_stab, hCs_pos, hstab⟩ := M.final_stability hreg
  obtain ⟨C_forced, hCf_pos, hforced⟩ := M.forced_linearized_stability hreg
  have hreg_c := hreg
  obtain ⟨_, hA_ne, hA_comp, _, hf_cont, hγ, hF_diff, hg_diff, _, _, _, _, _⟩ := hreg_c
  obtain ⟨_, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  let K_T : ℝ := Real.sqrt (d : ℝ) * (L_g : ℝ) * C_stab ^ 2
  let K_u : ℝ := Real.sqrt (d : ℝ) * (4 * (d : ℝ) * B_H2 + (L_F : ℝ)) * C_stab ^ 2
  let K_μ : ℝ := (2 * (d : ℝ) * Real.sqrt (d : ℝ) * (L_γ : ℝ) +
    4 * (d : ℝ) * (L_dγ : ℝ)) * C_stab ^ 2
  let C_quad : ℝ := C_forced * (K_T + K_u + K_μ) + 1
  refine ⟨C_quad, by positivity, fun t₀ ht₀ η₁ η₂ t ht ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin d) := (η₂ : EuclideanSpace ℝ (Fin d)) - η₁
  let u₁ := M.valueSolOn t₀ η₁; let μ₁ := M.measureSolOn t₀ η₁
  let u₂ := M.valueSolOn t₀ η₂; let μ₂ := M.measureSolOn t₀ η₂
  let v := M.linValueSolOn t₀ η₁ h; let ρ := M.linMeasureSolOn t₀ η₁ h
  have hsol₁ := M.isMFGSystemSolutionOn_sol hreg ht₀ η₁
  have hsol₂ := M.isMFGSystemSolutionOn_sol hreg ht₀ η₂
  have hlin := M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η₁ h
  have hvec := hlin.vec_eqs
  have h_stab : ∀ s ∈ Icc t₀ M.horizon,
      ‖u₂ s - u₁ s‖ ≤ C_stab * ‖h‖ ∧ ‖μ₂ s - μ₁ s‖ ≤ C_stab * ‖h‖ := fun s hs ↦ by
    have hb := hstab t₀ ht₀ η₂ η₁ u₂ μ₂ u₁ μ₁ hsol₂ hsol₁ s hs
    exact ⟨hb.1, hb.2.1⟩
  have hdg_bd : ∀ s ∈ Icc t₀ M.horizon, ∀ y : Fin d,
      ‖discreteGrad (u₂ s) y - discreteGrad (u₁ s) y‖ ≤ 2 * Real.sqrt (d : ℝ) * C_stab * ‖h‖ :=
    fun s hs y ↦ by
      rw [← discreteGrad_sub]
      exact (norm_discreteGrad_le (norm_nonneg (u₂ s - u₁ s))
        (fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₂ s - u₁ s) z) y).trans
        ((mul_le_mul_of_nonneg_left (h_stab s hs).1 (by positivity)).trans_eq (by ring))
  have hdg_sq : ∀ s ∈ Icc t₀ M.horizon, ∀ y : Fin d,
      ‖discreteGrad (u₂ s) y - discreteGrad (u₁ s) y‖ ^ 2 ≤ 4 * (d : ℝ) * C_stab ^ 2 * ‖h‖ ^ 2 :=
    fun s hs y ↦ (pow_le_pow_left₀ (norm_nonneg _) (hdg_bd s hs y) 2).trans_eq (by
      calc (2 * Real.sqrt (d : ℝ) * C_stab * ‖h‖) ^ 2
        _ = 4 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * C_stab ^ 2 * ‖h‖ ^ 2 := by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)])
  let r_u : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ u₂ s - u₁ s - v s
  let r_μ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ μ₂ s - μ₁ s - ρ s
  let R_u : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 fun x : Fin d ↦
    -(M.hamiltonian x (discreteGrad (u₂ s) x) - M.hamiltonian x (discreteGrad (u₁ s) x) -
      ⟪M.rateSelector x (discreteGrad (u₁ s) x),
        discreteGrad (u₂ s) x - discreteGrad (u₁ s) x⟫) -
      (M.runningMeanFieldCost x (μ₂ s) - M.runningMeanFieldCost x (μ₁ s) -
        fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s) (μ₂ s - μ₁ s))
  let R_μ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 fun x : Fin d ↦ ∑ y : Fin d,
    (((μ₂ s).ofLp y - (μ₁ s).ofLp y) *
      ((M.rateSelector y (discreteGrad (u₂ s) y)).ofLp x -
        (M.rateSelector y (discreteGrad (u₁ s) y)).ofLp x) +
      (μ₁ s).ofLp y * ((M.rateSelector y (discreteGrad (u₂ s) y)).ofLp x -
        (M.rateSelector y (discreteGrad (u₁ s) y)).ofLp x -
        (fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)
          (discreteGrad (u₂ s) y - discreteGrad (u₁ s) y)).ofLp x))
  have hRu_cont : ContinuousOn R_u (Icc t₀ M.horizon) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn <| continuousOn_pi.2 fun x ↦
      (((((hLH x).continuous.comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn
        hsol₂.2.1)).sub ((hLH x).continuous.comp_continuousOn ((continuous_discreteGrad
        x).comp_continuousOn hsol₁.2.1))).sub (((continuous_of_isOptimalRateSelector hA_comp
        (hf_cont x) (hγ x)).comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn
        hsol₁.2.1)).inner (((continuous_discreteGrad x).comp_continuousOn hsol₂.2.1).sub
        ((continuous_discreteGrad x).comp_continuousOn hsol₁.2.1)))).neg).sub
        ((((ContinuousOn.comp (fun η₁ hη₁ ↦ (hF_diff x η₁ hη₁).continuousAt.continuousWithinAt)
            hsol₂.2.2.1 hsol₂.2.2.2.1)).sub
          ((ContinuousOn.comp (fun η₁ hη₁ ↦ (hF_diff x η₁ hη₁).continuousAt.continuousWithinAt)
            hsol₁.2.2.1 hsol₁.2.2.2.1))).sub
          (((hF_lip x).continuousOn.comp hsol₁.2.2.1 hsol₁.2.2.2.1).clm_apply
            (hsol₂.2.2.1.sub hsol₁.2.2.1)))
  have hRμ_cont : ContinuousOn R_μ (Icc t₀ M.horizon) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn <|
      continuousOn_pi.2 fun x ↦ continuousOn_finsetSum _ fun y _ ↦ by
        have hcγ := fun u (hu : ContinuousOn u (Icc t₀ M.horizon)) ↦
          (EuclideanSpace.proj x).continuous.comp_continuousOn
            ((continuous_of_isOptimalRateSelector hA_comp (hf_cont y) (hγ y)).comp_continuousOn
              ((continuous_discreteGrad y).comp_continuousOn hu))
        exact ((((EuclideanSpace.proj y).continuous.comp_continuousOn hsol₂.2.2.1).sub
          ((EuclideanSpace.proj y).continuous.comp_continuousOn hsol₁.2.2.1)).mul
            ((hcγ u₂ hsol₂.2.1).sub (hcγ u₁ hsol₁.2.1))).add
          (((EuclideanSpace.proj y).continuous.comp_continuousOn hsol₁.2.2.1).mul
            (((hcγ u₂ hsol₂.2.1).sub (hcγ u₁ hsol₁.2.1)).sub
              ((EuclideanSpace.proj x).continuous.comp_continuousOn
                (((hLdγ y).continuousOn.comp ((continuous_discreteGrad y).comp_continuousOn
                  hsol₁.2.1) fun s hs ↦ (hbox t₀ ht₀ η₁ s hs y).1).clm_apply
                    (((continuous_discreteGrad y).comp_continuousOn hsol₂.2.1).sub
                      ((continuous_discreteGrad y).comp_continuousOn hsol₁.2.1))))))
  have hRμ_zero : ∀ s ∈ Ioo t₀ M.horizon, R_μ s ∈ zeroSumSubspace d := fun s _ ↦ by
    rw [mem_zeroSumSubspace_iff]; dsimp only [R_μ]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ y _).1,
      mem_zeroSumSubspace_iff.mp (M.fderiv_rateApprox_mem_zeroSumSubspace y _ _),
      sub_zero, mul_zero, add_zero]
  have hru_deriv : ∀ s ∈ Ioo t₀ M.horizon,
      HasDerivAt r_u (linHJBField M u₁ μ₁ s (r_u s) (r_μ s) + R_u s) s := fun s hs ↦ by
    have hs_m := Ioo_subset_Icc_self hs
    refine ((((M.valueSolOn_hasDerivWithinAt hreg ht₀ η₂ hs_m).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).sub ((M.valueSolOn_hasDerivWithinAt hreg ht₀ η₁ hs_m).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))).sub (hvec.2.2.2.1 s hs)).congr_deriv ?_
    ext x; dsimp only [r_u, r_μ, R_u, u₁, μ₁, u₂, μ₂, v, ρ]
    simp only [PiLp.sub_apply, PiLp.add_apply, linHJBField_ofLp, discreteGrad_sub,
      inner_sub_right, map_sub]
    rw [show (hjbFieldOfMeasure M μ₂ s (u₂ s)).ofLp x =
        -(M.hamiltonian x (discreteGrad (u₂ s) x) + M.runningMeanFieldCost x (μ₂ s)) from rfl,
      show (hjbFieldOfMeasure M μ₁ s (u₁ s)).ofLp x =
        -(M.hamiltonian x (discreteGrad (u₁ s) x) + M.runningMeanFieldCost x (μ₁ s)) from rfl]
    ring
  have hrμ_deriv : ∀ s ∈ Ioo t₀ M.horizon,
      HasDerivAt r_μ (linKFPField M u₁ μ₁ s (r_u s) (r_μ s) + R_μ s) s := fun s hs ↦ by
    have hs_m := Ioo_subset_Icc_self hs
    refine ((((M.measureSolOn_hasDerivWithinAt hreg ht₀ η₂ hs_m).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).sub ((M.measureSolOn_hasDerivWithinAt hreg ht₀ η₁ hs_m).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))).sub (hvec.2.2.2.2 s hs)).congr_deriv ?_
    ext x; dsimp only [r_u, r_μ, R_μ, u₁, μ₁, u₂, μ₂, v, ρ]
    simp only [PiLp.sub_apply, PiLp.add_apply, kfpField_ofLp,
      FiniteStateMFG.equilibriumControl_apply, linKFPField_ofLp, discreteGrad_sub, map_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hET_bd : ‖r_u M.horizon - linTerminalVal M (μ₁ M.horizon) (r_μ M.horizon)‖ ≤
      K_T * ‖h‖ ^ 2 := by
    have hT_m : M.horizon ∈ Icc t₀ M.horizon := ⟨ht₀.2, le_rfl⟩
    rw [show K_T * ‖h‖ ^ 2 = Real.sqrt (d : ℝ) * ((L_g : ℝ) * C_stab ^ 2 * ‖h‖ ^ 2) by
      dsimp [K_T]; ring]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have heqx : (r_u M.horizon - linTerminalVal M (μ₁ M.horizon) (r_μ M.horizon)).ofLp x =
        M.terminalCost x (μ₂ M.horizon) - M.terminalCost x (μ₁ M.horizon) -
          fderiv ℝ (M.terminalCost x) (μ₁ M.horizon) (μ₂ M.horizon - μ₁ M.horizon) := by
      dsimp only [r_u, r_μ, u₁, μ₁, u₂, μ₂, v, ρ]
      simp only [PiLp.sub_apply, linTerminalVal_ofLp, hsol₂.2.2.2.2.2.1 x,
        hsol₁.2.2.2.2.2.1 x, hlin.2.2.2.2.1 x, map_sub]
      ring
    rw [heqx, ← Real.norm_eq_abs]
    exact (norm_sub_fderiv_le_sq_of_lipschitzOnWith (convex_probSimplexSet d)
      (fun z hz ↦ hg_diff x z hz) (hg_lip x) (hsol₁.2.2.2.1 _ hT_m)
      (hsol₂.2.2.2.1 _ hT_m)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h_stab _ hT_m).2 2)
        (NNReal.coe_nonneg L_g)).trans_eq (by ring))
  have hEu_bd : ∀ s ∈ Icc t₀ M.horizon, ‖R_u s‖ ≤ K_u * ‖h‖ ^ 2 := fun s hs ↦ by
    rw [show K_u * ‖h‖ ^ 2 =
        Real.sqrt (d : ℝ) * ((4 * (d : ℝ) * B_H2 + (L_F : ℝ)) * C_stab ^ 2 * ‖h‖ ^ 2) by
      dsimp [K_u]; ring]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have hK_sub : closedGradBox d W x ∩ gradSubspace x ⊆ openGradBox d W' x :=
      inter_subset_left.trans (closedGradBox_subset_openGradBox hWW' x)
    have hp₁ := hbox t₀ ht₀ η₁ s hs x; have hp₂ := hbox t₀ ht₀ η₂ s hs x
    have hconv := (convex_closedGradBox d W x).inter (gradSubspace x).convex
    have hc1_H : ContDiffOn ℝ 1 (fderiv ℝ (M.hamiltonian x)) (openGradBox d W' x) :=
      (hHc2 x).fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)
    have hH_lip : LipschitzOnWith B_H2.toNNReal (fderiv ℝ (M.hamiltonian x))
        (closedGradBox d W x ∩ gradSubspace x) :=
      hconv.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun p hp ↦ (hc1_H.differentiableOn one_ne_zero p (hK_sub hp)).differentiableAt
          ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp)))
        fun p hp ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hBH2_nn]; exact hBH2 x p hp
    have hH_in : ⟪M.rateSelector x (discreteGrad (u₁ s) x),
        discreteGrad (u₂ s) x - discreteGrad (u₁ s) x⟫ =
        fderiv ℝ (M.hamiltonian x) (discreteGrad (u₁ s) x)
          (discreteGrad (u₂ s) x - discreteGrad (u₁ s) x) :=
      (M.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hp₁.2
        ((gradSubspace x).sub_mem hp₂.2 hp₁.2) (hγ x _)
        (((hHc2 x).differentiableOn two_ne_zero _ (hK_sub hp₁)).differentiableAt
          ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp₁)))).symm
    have hH_tay : |M.hamiltonian x (discreteGrad (u₂ s) x) -
        M.hamiltonian x (discreteGrad (u₁ s) x) -
        ⟪M.rateSelector x (discreteGrad (u₁ s) x),
          discreteGrad (u₂ s) x - discreteGrad (u₁ s) x⟫| ≤
        4 * (d : ℝ) * B_H2 * C_stab ^ 2 * ‖h‖ ^ 2 := by
      rw [hH_in, ← Real.norm_eq_abs]
      have ht1 := norm_sub_fderiv_le_sq_of_lipschitzOnWith hconv
        (fun p hp ↦ (((hHc2 x).differentiableOn two_ne_zero p (hK_sub hp)).differentiableAt
          ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp)))) hH_lip hp₁ hp₂
      rw [Real.coe_toNNReal _ hBH2_nn] at ht1
      exact ht1.trans ((mul_le_mul_of_nonneg_left (hdg_sq s hs x) hBH2_nn).trans_eq (by ring))
    have hF_tay : |M.runningMeanFieldCost x (μ₂ s) - M.runningMeanFieldCost x (μ₁ s) -
        fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s) (μ₂ s - μ₁ s)| ≤
        (L_F : ℝ) * C_stab ^ 2 * ‖h‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_fderiv_le_sq_of_lipschitzOnWith (convex_probSimplexSet d)
        (fun z hz ↦ hF_diff x z hz) (hF_lip x) (hsol₁.2.2.2.1 s hs)
        (hsol₂.2.2.2.1 s hs)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h_stab s hs).2 2)
          (NNReal.coe_nonneg L_F)).trans_eq (by ring))
    dsimp only [R_u]
    rw [show -(M.hamiltonian x (discreteGrad (u₂ s) x) - M.hamiltonian x (discreteGrad (u₁ s) x) -
        ⟪M.rateSelector x (discreteGrad (u₁ s) x),
          discreteGrad (u₂ s) x - discreteGrad (u₁ s) x⟫) -
        (M.runningMeanFieldCost x (μ₂ s) - M.runningMeanFieldCost x (μ₁ s) -
          fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s) (μ₂ s - μ₁ s)) =
        -((M.hamiltonian x (discreteGrad (u₂ s) x) - M.hamiltonian x (discreteGrad (u₁ s) x) -
          ⟪M.rateSelector x (discreteGrad (u₁ s) x),
            discreteGrad (u₂ s) x - discreteGrad (u₁ s) x⟫) +
          (M.runningMeanFieldCost x (μ₂ s) - M.runningMeanFieldCost x (μ₁ s) -
            fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s) (μ₂ s - μ₁ s))) by ring, abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add hH_tay hF_tay).trans_eq (by ring))
  have hEμ_bd : ∀ s ∈ Icc t₀ M.horizon, ‖R_μ s‖ ≤ K_μ * ‖h‖ ^ 2 := fun s hs ↦ by
    have hμ₁_sim := hsol₁.2.2.2.1 s hs
    have hsplit_Rμ : R_μ s = ∑ y : Fin d, (((μ₂ s - μ₁ s).ofLp y) •
        (M.rateSelector y (discreteGrad (u₂ s) y) - M.rateSelector y (discreteGrad (u₁ s) y)) +
      (μ₁ s).ofLp y • (M.rateSelector y (discreteGrad (u₂ s) y) -
        M.rateSelector y (discreteGrad (u₁ s) y) -
        fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)
          (discreteGrad (u₂ s) y - discreteGrad (u₁ s) y))) := by
      ext x; rw [ofLp_finset_sum]; simp [R_μ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    rw [hsplit_Rμ]
    refine (norm_sum_le _ _).trans ?_
    have hsum_split : ∑ y : Fin d, ‖((μ₂ s - μ₁ s).ofLp y) •
        (M.rateSelector y (discreteGrad (u₂ s) y) - M.rateSelector y (discreteGrad (u₁ s) y)) +
        (μ₁ s).ofLp y • (M.rateSelector y (discreteGrad (u₂ s) y) -
          M.rateSelector y (discreteGrad (u₁ s) y) -
          fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)
            (discreteGrad (u₂ s) y - discreteGrad (u₁ s) y))‖ ≤
        ∑ y : Fin d, (2 * Real.sqrt (d : ℝ) * (L_γ : ℝ) * C_stab ^ 2 * ‖h‖ ^ 2 +
          (μ₁ s).ofLp y * (4 * (d : ℝ) * (L_dγ : ℝ) * C_stab ^ 2 * ‖h‖ ^ 2)) :=
      Finset.sum_le_sum fun y _ ↦ by
        have hp₁ := hbox t₀ ht₀ η₁ s hs y; have hp₂ := hbox t₀ ht₀ η₂ s hs y
        have hK_sub : closedGradBox d W y ⊆ openGradBox d W' y :=
          closedGradBox_subset_openGradBox hWW' y
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          have hc1' : |(μ₂ s - μ₁ s).ofLp y| ≤ ‖μ₂ s - μ₁ s‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (μ₂ s - μ₁ s) y
          have hc1 : |(μ₂ s - μ₁ s).ofLp y| ≤ C_stab * ‖h‖ := hc1'.trans (h_stab s hs).2
          have hc2 : ‖M.rateSelector y (discreteGrad (u₂ s) y) -
              M.rateSelector y (discreteGrad (u₁ s) y)‖ ≤
              (L_γ : ℝ) * (2 * Real.sqrt (d : ℝ) * C_stab * ‖h‖) :=
            ((hLγ y).norm_sub_le hp₂ hp₁).trans
              (mul_le_mul_of_nonneg_left (hdg_bd s hs y) (NNReal.coe_nonneg L_γ))
          exact (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        · rw [norm_smul, Real.norm_of_nonneg (hμ₁_sim.1 y)]
          refine mul_le_mul_of_nonneg_left ?_ (hμ₁_sim.1 y)
          rw [← M.rateApprox_eq_rateSelector_of_mem_openGradBox hA_comp hf_cont (hγ y _) (hHc2 y)
              ⟨hK_sub hp₂.1, hp₂.2⟩,
            ← M.rateApprox_eq_rateSelector_of_mem_openGradBox hA_comp hf_cont (hγ y _) (hHc2 y)
              ⟨hK_sub hp₁.1, hp₁.2⟩]
          exact (norm_sub_fderiv_le_sq_of_lipschitzOnWith (convex_closedGradBox d W y)
            (fun p hp ↦ (((M.contDiffOn_rateApprox (hHc2 y)).differentiableOn one_ne_zero p
              (hK_sub hp)).differentiableAt ((isOpen_openGradBox d W' y).mem_nhds (hK_sub hp))))
            (hLdγ y) hp₁.1 hp₂.1).trans
            ((mul_le_mul_of_nonneg_left (hdg_sq s hs y) (NNReal.coe_nonneg L_dγ)).trans_eq
              (by ring))
    refine hsum_split.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, hμ₁_sim.2, one_mul]
    exact le_of_eq (by dsimp [K_μ]; ring)
  have hrμ_init : r_μ t₀ = 0 := by
    dsimp only [r_μ, μ₂, μ₁, ρ, h]
    rw [hsol₂.2.2.2.2.1, hsol₁.2.2.2.2.1, hlin.2.2.2.1, sub_self]
  have hbd := hforced t₀ ht₀ η₁ r_u r_μ R_u R_μ 0 (K_T * ‖h‖ ^ 2) (K_u * ‖h‖ ^ 2) (K_μ * ‖h‖ ^ 2)
    le_rfl (by positivity) (by positivity) (by positivity)
    ((hsol₂.2.1.sub hsol₁.2.1).sub hlin.2.1) ((hsol₂.2.2.1.sub hsol₁.2.2.1).sub hlin.2.2.1)
    hRu_cont hRμ_cont (by rw [hrμ_init]; exact (zeroSumSubspace d).zero_mem)
    hRμ_zero hru_deriv hrμ_deriv (by rw [hrμ_init, norm_zero])
    hET_bd hEu_bd hEμ_bd t ht
  exact ⟨hbd.1.trans (by dsimp [C_quad]; nlinarith [sq_nonneg ‖h‖]),
    hbd.2.trans (by dsimp [C_quad]; nlinarith [sq_nonneg ‖h‖])⟩

/-- **Uniform `η`-Lipschitz continuity** of `(M.linValueSolOn, M.linMeasureSolOn)` across all
`t₀ ∈ [0, M.horizon]`, `η₁, η₂ : ProbSimplex d`, `h : EuclideanSpace ℝ (Fin d)`, and
`t ∈ [t₀, M.horizon]`. -/
theorem FiniteStateMFG.linSolOn_lipschitz_eta {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_lip > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d, ∀ h : EuclideanSpace ℝ (Fin d),
      ∀ t ∈ Icc t₀ M.horizon,
        ‖M.linValueSolOn t₀ η₂ h t - M.linValueSolOn t₀ η₁ h t‖ ≤
          C_lip * ‖(η₂ : EuclideanSpace ℝ (Fin d)) - η₁‖ * ‖h‖ ∧
        ‖M.linMeasureSolOn t₀ η₂ h t - M.linMeasureSolOn t₀ η₁ h t‖ ≤
          C_lip * ‖(η₂ : EuclideanSpace ℝ (Fin d)) - η₁‖ * ‖h‖ := by
  obtain ⟨W, _, _, _, _, _, B_dγ, _, L_F, L_g, L_γ, L_dγ, _, _, _, _, _, hBdγ_nn, _,
    hbox, _, hLγ, _, _, hLdγ, hBdγ, _, hF_lip, hg_lip, _, _⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨C_stab, hCs_pos, hstab⟩ := M.final_stability hreg
  obtain ⟨C_lin, hCl_pos, hClin⟩ := M.norm_linSolOn_le hreg
  obtain ⟨C_forced, hCf_pos, hforced⟩ := M.forced_linearized_stability hreg
  have hreg_c := hreg; obtain ⟨_, _, hA_comp, _, hf_cont, hγ, _, _, _, _, _, _, _⟩ := hreg_c
  let K_T : ℝ := Real.sqrt (d : ℝ) * (L_g : ℝ) * C_stab * C_lin
  let K_u : ℝ := Real.sqrt (d : ℝ) * (4 * (d : ℝ) * (L_γ : ℝ) + (L_F : ℝ)) * C_stab * C_lin
  let K_μ : ℝ := (2 * (d : ℝ) * Real.sqrt (d : ℝ) * ((L_γ : ℝ) + B_dγ) +
    4 * (d : ℝ) * (L_dγ : ℝ)) * C_stab * C_lin
  let C_lip : ℝ := C_forced * (K_T + K_u + K_μ) + 1
  refine ⟨C_lip, by positivity, fun t₀ ht₀ η₁ η₂ h t ht ↦ ?_⟩
  let dη : ℝ := ‖(η₂ : EuclideanSpace ℝ (Fin d)) - η₁‖
  let u₁ := M.valueSolOn t₀ η₁; let μ₁ := M.measureSolOn t₀ η₁
  let u₂ := M.valueSolOn t₀ η₂; let μ₂ := M.measureSolOn t₀ η₂
  let v₁ := M.linValueSolOn t₀ η₁ h; let ρ₁ := M.linMeasureSolOn t₀ η₁ h
  let v₂ := M.linValueSolOn t₀ η₂ h; let ρ₂ := M.linMeasureSolOn t₀ η₂ h
  have hsol₁ := M.isMFGSystemSolutionOn_sol hreg ht₀ η₁
  have hsol₂ := M.isMFGSystemSolutionOn_sol hreg ht₀ η₂
  have hlin₁ := M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η₁ h
  have hlin₂ := M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η₂ h
  have hv₁_eq := hlin₁.vec_eqs; have hv₂_eq := hlin₂.vec_eqs
  have h_stab : ∀ s ∈ Icc t₀ M.horizon, ‖u₂ s - u₁ s‖ ≤ C_stab * dη ∧ ‖μ₂ s - μ₁ s‖ ≤ C_stab * dη :=
    fun s hs ↦ ⟨(hstab t₀ ht₀ η₂ η₁ u₂ μ₂ u₁ μ₁ hsol₂ hsol₁ s hs).1,
      (hstab t₀ ht₀ η₂ η₁ u₂ μ₂ u₁ μ₁ hsol₂ hsol₁ s hs).2.1⟩
  have hdg_u : ∀ s ∈ Icc t₀ M.horizon, ∀ y : Fin d,
      ‖discreteGrad (u₂ s) y - discreteGrad (u₁ s) y‖ ≤ 2 * Real.sqrt (d : ℝ) * C_stab * dη :=
    fun s hs y ↦ by
      rw [← discreteGrad_sub]
      exact (norm_discreteGrad_le (norm_nonneg (u₂ s - u₁ s))
        (fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₂ s - u₁ s) z) y).trans
        ((mul_le_mul_of_nonneg_left (h_stab s hs).1 (by positivity)).trans_eq (by ring))
  have hdg_v₂ : ∀ s ∈ Icc t₀ M.horizon, ∀ y : Fin d,
      ‖discreteGrad (v₂ s) y‖ ≤ 2 * Real.sqrt (d : ℝ) * C_lin * ‖h‖ := fun s hs y ↦
    (norm_discreteGrad_le (norm_nonneg (v₂ s))
      (fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v₂ s) z) y).trans
      ((mul_le_mul_of_nonneg_left (hClin t₀ ht₀ η₂ h s hs).1 (by positivity)).trans_eq (by ring))
  let w_v : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ v₂ s - v₁ s
  let w_ρ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ρ₂ s - ρ₁ s
  let R_u : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ linHJBField M u₂ μ₂ s (v₂ s) (ρ₂ s) - linHJBField M u₁ μ₁ s (v₂ s) (ρ₂ s)
  let R_μ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ linKFPField M u₂ μ₂ s (v₂ s) (ρ₂ s) - linKFPField M u₁ μ₁ s (v₂ s) (ρ₂ s)
  have hRu_cont : ContinuousOn R_u (Icc t₀ M.horizon) :=
    (continuousOn_linHJBField hreg ht₀ η₂ hlin₂.2.1 hlin₂.2.2.1).sub
      (continuousOn_linHJBField hreg ht₀ η₁ hlin₂.2.1 hlin₂.2.2.1)
  have hRμ_cont : ContinuousOn R_μ (Icc t₀ M.horizon) :=
    (continuousOn_linKFPField hreg ht₀ η₂ hlin₂.2.1 hlin₂.2.2.1).sub
      (continuousOn_linKFPField hreg ht₀ η₁ hlin₂.2.1 hlin₂.2.2.1)
  have hRμ_zero : ∀ s ∈ Ioo t₀ M.horizon, R_μ s ∈ zeroSumSubspace d := fun s _ ↦
    (zeroSumSubspace d).sub_mem (linKFPField_mem_zeroSumSubspace hγ u₂ μ₂ s (v₂ s) (ρ₂ s))
      (linKFPField_mem_zeroSumSubspace hγ u₁ μ₁ s (v₂ s) (ρ₂ s))
  have hwv_deriv : ∀ s ∈ Ioo t₀ M.horizon,
      HasDerivAt w_v (linHJBField M u₁ μ₁ s (w_v s) (w_ρ s) + R_u s) s := fun s hs ↦
    ((hv₂_eq.2.2.2.1 s hs).sub (hv₁_eq.2.2.2.1 s hs)).congr_deriv (by
      dsimp only [w_v, w_ρ, R_u]; rw [linHJBField_sub]; abel)
  have hwρ_deriv : ∀ s ∈ Ioo t₀ M.horizon,
      HasDerivAt w_ρ (linKFPField M u₁ μ₁ s (w_v s) (w_ρ s) + R_μ s) s := fun s hs ↦
    ((hv₂_eq.2.2.2.2 s hs).sub (hv₁_eq.2.2.2.2 s hs)).congr_deriv (by
      dsimp only [w_v, w_ρ, R_μ]; rw [linKFPField_sub]; abel)
  have hET_bd : ‖w_v M.horizon - linTerminalVal M (μ₁ M.horizon) (w_ρ M.horizon)‖ ≤
      K_T * dη * ‖h‖ := by
    have hT_m : M.horizon ∈ Icc t₀ M.horizon := ⟨ht₀.2, le_rfl⟩
    rw [show K_T * dη * ‖h‖ = Real.sqrt (d : ℝ) * ((L_g : ℝ) * C_stab * C_lin * dη * ‖h‖) by
      dsimp [K_T]; ring]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have heqx : (w_v M.horizon - linTerminalVal M (μ₁ M.horizon) (w_ρ M.horizon)).ofLp x =
        (fderiv ℝ (M.terminalCost x) (μ₂ M.horizon) -
          fderiv ℝ (M.terminalCost x) (μ₁ M.horizon)) (ρ₂ M.horizon) := by
      dsimp only [w_v, w_ρ, u₁, μ₁, u₂, μ₂, v₁, ρ₁, v₂, ρ₂]
      simp only [PiLp.sub_apply, linTerminalVal_ofLp, hlin₂.2.2.2.2.1 x,
        hlin₁.2.2.2.2.1 x, map_sub, sub_apply]
      ring
    rw [heqx, ← Real.norm_eq_abs]
    have h1 := ((hg_lip x).norm_sub_le (hsol₂.2.2.2.1 _ hT_m) (hsol₁.2.2.2.1 _ hT_m)).trans
      (mul_le_mul_of_nonneg_left (h_stab _ hT_m).2 (NNReal.coe_nonneg L_g))
    exact ((fderiv ℝ (M.terminalCost x) (μ₂ M.horizon) -
      fderiv ℝ (M.terminalCost x) (μ₁ M.horizon)).le_opNorm _).trans
      ((mul_le_mul h1 (hClin t₀ ht₀ η₂ h _ hT_m).2 (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hEu_bd : ∀ s ∈ Icc t₀ M.horizon, ‖R_u s‖ ≤ K_u * dη * ‖h‖ := fun s hs ↦ by
    rw [show K_u * dη * ‖h‖ =
        Real.sqrt (d : ℝ) * ((4 * (d : ℝ) * (L_γ : ℝ) + (L_F : ℝ)) * C_stab * C_lin * dη * ‖h‖) by
      dsimp [K_u]; ring]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have heqx : (R_u s).ofLp x =
        -(⟪M.rateSelector x (discreteGrad (u₂ s) x) - M.rateSelector x (discreteGrad (u₁ s) x),
            discreteGrad (v₂ s) x⟫ +
          (fderiv ℝ (M.runningMeanFieldCost x) (μ₂ s) -
            fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s)) (ρ₂ s)) := by
      simp only [R_u, PiLp.sub_apply, linHJBField_ofLp, inner_sub_left, sub_apply]
      ring
    rw [heqx, abs_neg]
    have hi1 : |⟪M.rateSelector x (discreteGrad (u₂ s) x) -
        M.rateSelector x (discreteGrad (u₁ s) x), discreteGrad (v₂ s) x⟫| ≤
        4 * (d : ℝ) * (L_γ : ℝ) * C_stab * C_lin * dη * ‖h‖ := by
      have hg_lip_s : ‖M.rateSelector x (discreteGrad (u₂ s) x) -
          M.rateSelector x (discreteGrad (u₁ s) x)‖ ≤
          (L_γ : ℝ) * (2 * Real.sqrt (d : ℝ) * C_stab * dη) :=
        ((hLγ x).norm_sub_le (hbox t₀ ht₀ η₂ s hs x) (hbox t₀ ht₀ η₁ s hs x)).trans
          (mul_le_mul_of_nonneg_left (hdg_u s hs x) (NNReal.coe_nonneg L_γ))
      refine (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hg_lip_s (hdg_v₂ s hs x) (norm_nonneg _) (by positivity)).trans_eq ?_)
      calc (L_γ : ℝ) * (2 * Real.sqrt (d : ℝ) * C_stab * dη) *
            (2 * Real.sqrt (d : ℝ) * C_lin * ‖h‖)
        _ = 4 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (L_γ : ℝ) * C_stab * C_lin * dη * ‖h‖ :=
          by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have hi2 : |(fderiv ℝ (M.runningMeanFieldCost x) (μ₂ s) -
        fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s)) (ρ₂ s)| ≤
        (L_F : ℝ) * C_stab * C_lin * dη * ‖h‖ := by
      rw [← Real.norm_eq_abs]
      have hf1 := ((hF_lip x).norm_sub_le (hsol₂.2.2.2.1 s hs) (hsol₁.2.2.2.1 s hs)).trans
        (mul_le_mul_of_nonneg_left (h_stab s hs).2 (NNReal.coe_nonneg L_F))
      exact ((fderiv ℝ (M.runningMeanFieldCost x) (μ₂ s) -
        fderiv ℝ (M.runningMeanFieldCost x) (μ₁ s)).le_opNorm _).trans
        ((mul_le_mul hf1 (hClin t₀ ht₀ η₂ h s hs).2 (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
    exact (abs_add_le _ _).trans ((add_le_add hi1 hi2).trans_eq (by ring))
  have hEμ_bd : ∀ s ∈ Icc t₀ M.horizon, ‖R_μ s‖ ≤ K_μ * dη * ‖h‖ := fun s hs ↦ by
    have hμ₁_sim := hsol₁.2.2.2.1 s hs
    have hsplit_Rμ : R_μ s = ∑ y : Fin d, ((ρ₂ s).ofLp y •
        (M.rateSelector y (discreteGrad (u₂ s) y) - M.rateSelector y (discreteGrad (u₁ s) y)) +
      ((μ₂ s - μ₁ s).ofLp y) •
        (fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) (discreteGrad (v₂ s) y)) +
      (μ₁ s).ofLp y • ((fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) -
        fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)) (discreteGrad (v₂ s) y))) := by
      ext x; rw [ofLp_finset_sum]
      simp only [R_μ, PiLp.sub_apply, linKFPField_ofLp, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit_Rμ]
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : ∑ y : Fin d, ‖(ρ₂ s).ofLp y •
        (M.rateSelector y (discreteGrad (u₂ s) y) - M.rateSelector y (discreteGrad (u₁ s) y)) +
        ((μ₂ s - μ₁ s).ofLp y) •
          (fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) (discreteGrad (v₂ s) y)) +
        (μ₁ s).ofLp y • ((fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) -
          fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)) (discreteGrad (v₂ s) y))‖ ≤
        ∑ y : Fin d, (2 * Real.sqrt (d : ℝ) * ((L_γ : ℝ) + B_dγ) * C_stab * C_lin * dη * ‖h‖ +
          (μ₁ s).ofLp y * (4 * (d : ℝ) * (L_dγ : ℝ) * C_stab * C_lin * dη * ‖h‖)) :=
      Finset.sum_le_sum fun y _ ↦ by
        have hp₁ := hbox t₀ ht₀ η₁ s hs y; have hp₂ := hbox t₀ ht₀ η₂ s hs y
        have hb₁ : ‖(ρ₂ s).ofLp y • (M.rateSelector y (discreteGrad (u₂ s) y) -
            M.rateSelector y (discreteGrad (u₁ s) y))‖ ≤
            2 * Real.sqrt (d : ℝ) * (L_γ : ℝ) * C_stab * C_lin * dη * ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hc1' : |(ρ₂ s).ofLp y| ≤ ‖ρ₂ s‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ρ₂ s) y
          have hc1 : |(ρ₂ s).ofLp y| ≤ C_lin * ‖h‖ := hc1'.trans (hClin t₀ ht₀ η₂ h s hs).2
          have hc2 := ((hLγ y).norm_sub_le hp₂ hp₁).trans
            (mul_le_mul_of_nonneg_left (hdg_u s hs y) (NNReal.coe_nonneg L_γ))
          exact (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hb₂ : ‖((μ₂ s - μ₁ s).ofLp y) •
            (fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) (discreteGrad (v₂ s) y))‖ ≤
            2 * Real.sqrt (d : ℝ) * B_dγ * C_stab * C_lin * dη * ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hc1' : |(μ₂ s - μ₁ s).ofLp y| ≤ ‖μ₂ s - μ₁ s‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (μ₂ s - μ₁ s) y
          have hc1 : |(μ₂ s - μ₁ s).ofLp y| ≤ C_stab * dη := hc1'.trans (h_stab s hs).2
          have hc2 := ((fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y)).le_opNorm _).trans
            (mul_le_mul (hBdγ y _ hp₂) (hdg_v₂ s hs y) (norm_nonneg _) hBdγ_nn)
          exact (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hb₃ : ‖(μ₁ s).ofLp y • ((fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) -
            fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)) (discreteGrad (v₂ s) y))‖ ≤
            (μ₁ s).ofLp y * (4 * (d : ℝ) * (L_dγ : ℝ) * C_stab * C_lin * dη * ‖h‖) := by
          rw [norm_smul, Real.norm_of_nonneg (hμ₁_sim.1 y)]
          refine mul_le_mul_of_nonneg_left ?_ (hμ₁_sim.1 y)
          have hc1 := ((hLdγ y).norm_sub_le hp₂.1 hp₁.1).trans
            (mul_le_mul_of_nonneg_left (hdg_u s hs y) (NNReal.coe_nonneg L_dγ))
          refine ((fderiv ℝ (M.rateApprox y) (discreteGrad (u₂ s) y) -
            fderiv ℝ (M.rateApprox y) (discreteGrad (u₁ s) y)).le_opNorm _).trans
            ((mul_le_mul hc1 (hdg_v₂ s hs y) (norm_nonneg _) (by positivity)).trans_eq ?_)
          calc (L_dγ : ℝ) * (2 * Real.sqrt (d : ℝ) * C_stab * dη) *
                (2 * Real.sqrt (d : ℝ) * C_lin * ‖h‖)
            _ = 4 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (L_dγ : ℝ) *
                  C_stab * C_lin * dη * ‖h‖ := by ring
            _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add hb₁ hb₂) hb₃).trans_eq (by ring))
    refine hsum_le.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, hμ₁_sim.2, one_mul]
    exact le_of_eq (by dsimp [K_μ]; ring)
  have hdη_nn : 0 ≤ dη := norm_nonneg _
  have hwρ_init : w_ρ t₀ = 0 := by
    dsimp only [w_ρ, ρ₂, ρ₁]; rw [hlin₂.2.2.2.1, hlin₁.2.2.2.1, sub_self]
  have hbd := hforced t₀ ht₀ η₁ w_v w_ρ R_u R_μ 0 (K_T * dη * ‖h‖) (K_u * dη * ‖h‖)
    (K_μ * dη * ‖h‖) le_rfl (by positivity) (by positivity) (by positivity)
    (hlin₂.2.1.sub hlin₁.2.1) (hlin₂.2.2.1.sub hlin₁.2.2.1) hRu_cont hRμ_cont
    (by rw [hwρ_init]; exact (zeroSumSubspace d).zero_mem)
    hRμ_zero hwv_deriv hwρ_deriv (by rw [hwρ_init, norm_zero])
    hET_bd hEu_bd hEμ_bd t ht
  exact ⟨hbd.1.trans (by dsimp [C_lip]; nlinarith [mul_nonneg hdη_nn (norm_nonneg h)]),
    hbd.2.trans (by dsimp [C_lip]; nlinarith [mul_nonneg hdη_nn (norm_nonneg h)])⟩

/-- **Linearized semigroup consistency**: for `t₀ ∈ [0, M.horizon]` and `t₁ ∈ [t₀, M.horizon]`,
restricting `(M.linValueSolOn t₀ η h, M.linMeasureSolOn t₀ η h)` to `[t₁, M.horizon]` agrees with
`(M.linValueSolOn t₁ μ_{t₁} ρ_{t₁}, M.linMeasureSolOn t₁ μ_{t₁} ρ_{t₁})`. -/
theorem FiniteStateMFG.linSolOn_semigroup {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon)
    (ht₁ : t₁ ∈ Icc t₀ M.horizon) (η : ProbSimplex d) (h : EuclideanSpace ℝ (Fin d)) :
    ∃ hμ : M.measureSolOn t₀ η t₁ ∈ probSimplexSet d,
      EqOn (M.linValueSolOn t₁ ⟨M.measureSolOn t₀ η t₁, hμ⟩ (M.linMeasureSolOn t₀ η h t₁))
        (M.linValueSolOn t₀ η h) (Icc t₁ M.horizon) ∧
      EqOn (M.linMeasureSolOn t₁ ⟨M.measureSolOn t₀ η t₁, hμ⟩ (M.linMeasureSolOn t₀ η h t₁))
        (M.linMeasureSolOn t₀ η h) (Icc t₁ M.horizon) := by
  obtain ⟨hμ, hu_eq, hμ_eq, _⟩ := M.masterField_consistency hreg ht₀ ht₁ η
  have hlin := M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h
  have hsub : Icc t₁ M.horizon ⊆ Icc t₀ M.horizon := Icc_subset_Icc_left ht₁.1
  have hrestr : IsLinearizedMFGSolutionOn M t₁ ⟨M.measureSolOn t₀ η t₁, hμ⟩
      (M.linMeasureSolOn t₀ η h t₁) (M.linValueSolOn t₀ η h) (M.linMeasureSolOn t₀ η h) :=
    ⟨ht₁.2, hlin.2.1.mono hsub, hlin.2.2.1.mono hsub, rfl,
      fun x ↦ by rw [hμ_eq ⟨ht₁.2, le_rfl⟩]; exact hlin.2.2.2.2.1 x,
      fun s hs x ↦ by
        rw [hu_eq hs, hμ_eq hs]; exact (hlin.2.2.2.2.2.1 s (hsub hs) x).mono hsub,
      fun s hs x ↦ by
        rw [hu_eq hs, hμ_eq hs]; exact (hlin.2.2.2.2.2.2 s (hsub hs) x).mono hsub⟩
  have heq := M.eqOn_linSol_of_isLinearizedMFGSolutionOn hreg ⟨ht₀.1.trans ht₁.1, ht₁.2⟩ hrestr
  exact ⟨hμ, heq.1.symm, heq.2.symm⟩

/-- **Uniform initial-time `t₀`-Lipschitz continuity** of `(M.linValueSolOn, M.linMeasureSolOn)`
both at common future times `t ∈ [max t₀ t₁, M.horizon]` and at their initial times `t₁` vs `t₀`. -/
theorem FiniteStateMFG.linSolOn_lipschitz_initTime {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_lip > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ t₁ ∈ Icc 0 M.horizon,
      ∀ η : ProbSimplex d, ∀ h : EuclideanSpace ℝ (Fin d),
        (∀ t ∈ Icc (max t₀ t₁) M.horizon,
          ‖M.linValueSolOn t₁ η h t - M.linValueSolOn t₀ η h t‖ ≤ C_lip * |t₁ - t₀| * ‖h‖ ∧
          ‖M.linMeasureSolOn t₁ η h t - M.linMeasureSolOn t₀ η h t‖ ≤ C_lip * |t₁ - t₀| * ‖h‖) ∧
        ‖M.linValueSolOn t₁ η h t₁ - M.linValueSolOn t₀ η h t₀‖ ≤ C_lip * |t₁ - t₀| * ‖h‖ := by
  obtain ⟨L_bg, hLbg_pos, hbg_lip⟩ := M.exists_lipschitzOnWith_solOn_time hreg
  obtain ⟨C_η, hCη_pos, hη_lip⟩ := M.linSolOn_lipschitz_eta hreg
  obtain ⟨C_lin, hClin_pos, hClin⟩ := M.norm_linSolOn_le hreg
  obtain ⟨C_tlin, hCt_pos, htlin⟩ := M.linSolOn_lipschitz_time hreg
  let C_mid : ℝ := C_η * (L_bg : ℝ) + C_lin * C_tlin
  let C_lip : ℝ := C_mid + C_tlin + 1
  have haux : ∀ a ∈ Icc 0 M.horizon, ∀ b ∈ Icc 0 M.horizon, a ≤ b →
      ∀ η : ProbSimplex d, ∀ h : EuclideanSpace ℝ (Fin d),
        (∀ t ∈ Icc b M.horizon,
          ‖M.linValueSolOn b η h t - M.linValueSolOn a η h t‖ ≤ C_mid * |b - a| * ‖h‖ ∧
          ‖M.linMeasureSolOn b η h t - M.linMeasureSolOn a η h t‖ ≤ C_mid * |b - a| * ‖h‖) ∧
        ‖M.linValueSolOn b η h b - M.linValueSolOn a η h a‖ ≤ C_lip * |b - a| * ‖h‖ :=
    fun a ha b hb hab η h ↦ by
      have hb_in : b ∈ Icc a M.horizon := ⟨hab, hb.2⟩
      have ha_in : a ∈ Icc a M.horizon := ⟨le_rfl, ha.2⟩
      obtain ⟨hμb, hv_sg, hρ_sg⟩ := M.linSolOn_semigroup hreg ha hb_in η h
      let η_b : ProbSimplex d := ⟨M.measureSolOn a η b, hμb⟩
      let h_b : EuclideanSpace ℝ (Fin d) := M.linMeasureSolOn a η h b
      have hdη : ‖(η : EuclideanSpace ℝ (Fin d)) - η_b‖ ≤ (L_bg : ℝ) * |b - a| := by
        have hsol_a := M.isMFGSystemSolutionOn_sol hreg ha η
        have hm := (hbg_lip a ha η).2.norm_sub_le ha_in hb_in
        rwa [hsol_a.2.2.2.2.1, Real.norm_eq_abs, abs_sub_comm] at hm
      have hdh : ‖h - h_b‖ ≤ C_tlin * |b - a| * ‖h‖ := by
        have hm := (htlin a ha η h a ha_in b hb_in).2
        rwa [M.linMeasureSolOn_init hreg ha η h, abs_sub_comm] at hm
      have hmid : ∀ t ∈ Icc b M.horizon,
          ‖M.linValueSolOn b η h t - M.linValueSolOn a η h t‖ ≤ C_mid * |b - a| * ‖h‖ ∧
          ‖M.linMeasureSolOn b η h t - M.linMeasureSolOn a η h t‖ ≤ C_mid * |b - a| * ‖h‖ :=
        fun t ht ↦ by
          have hsub_lin := M.linSolOn_sub hreg hb η_b h h_b ht
          have heta := hη_lip b hb η_b η h t ht
          have hrem := hClin b hb η_b (h - h_b) t ht
          have hv_id : M.linValueSolOn b η h t - M.linValueSolOn a η h t =
              (M.linValueSolOn b η h t - M.linValueSolOn b η_b h t) +
                M.linValueSolOn b η_b (h - h_b) t := by
            rw [← hv_sg ht, hsub_lin.1]; abel
          have hρ_id : M.linMeasureSolOn b η h t - M.linMeasureSolOn a η h t =
              (M.linMeasureSolOn b η h t - M.linMeasureSolOn b η_b h t) +
                M.linMeasureSolOn b η_b (h - h_b) t := by
            rw [← hρ_sg ht, hsub_lin.2]; abel
          have hb1 : C_η * ‖(η : EuclideanSpace ℝ (Fin d)) - η_b‖ * ‖h‖ ≤
              C_η * (L_bg : ℝ) * |b - a| * ‖h‖ :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdη hCη_pos.le)
              (norm_nonneg h)).trans_eq (by ring)
          have hb2 : C_lin * ‖h - h_b‖ ≤ C_lin * C_tlin * |b - a| * ‖h‖ :=
            (mul_le_mul_of_nonneg_left hdh hClin_pos.le).trans_eq (by ring)
          refine ⟨?_, ?_⟩
          · rw [hv_id]
            exact (norm_add_le _ _).trans
              ((add_le_add (heta.1.trans hb1) (hrem.1.trans hb2)).trans_eq (by dsimp [C_mid]; ring))
          · rw [hρ_id]
            exact (norm_add_le _ _).trans
              ((add_le_add (heta.2.trans hb1) (hrem.2.trans hb2)).trans_eq (by dsimp [C_mid]; ring))
      refine ⟨hmid, ?_⟩
      have h1 := (hmid b ⟨le_rfl, hb.2⟩).1
      have h2 := (htlin a ha η h b hb_in a ha_in).1
      have htri : ‖M.linValueSolOn b η h b - M.linValueSolOn a η h a‖ ≤
          ‖M.linValueSolOn b η h b - M.linValueSolOn a η h b‖ +
            ‖M.linValueSolOn a η h b - M.linValueSolOn a η h a‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      dsimp only [C_lip]
      nlinarith only [htri, h1, h2, mul_nonneg (abs_nonneg (b - a)) (norm_nonneg h)]
  refine ⟨C_lip, by positivity, fun t₀ ht₀ t₁ ht₁ η h ↦ ?_⟩
  rcases le_total t₀ t₁ with hle | hle
  · obtain ⟨hm, hi⟩ := haux t₀ ht₀ t₁ ht₁ hle η h
    refine ⟨fun t ht ↦ ?_, hi⟩
    rw [max_eq_right hle] at ht
    have hmt := hm t ht
    have hnn := mul_nonneg (abs_nonneg (t₁ - t₀)) (norm_nonneg h)
    exact ⟨hmt.1.trans (by dsimp [C_lip]; nlinarith only [hnn, hCt_pos]),
      hmt.2.trans (by dsimp [C_lip]; nlinarith only [hnn, hCt_pos])⟩
  · obtain ⟨hm, hi⟩ := haux t₁ ht₁ t₀ ht₀ hle η h
    rw [norm_sub_rev, abs_sub_comm] at hi
    refine ⟨fun t ht ↦ ?_, hi⟩
    rw [max_eq_left hle] at ht
    have hmt := hm t ht
    rw [norm_sub_rev, abs_sub_comm] at hmt
    rw [norm_sub_rev (M.linMeasureSolOn t₀ η h t)] at hmt
    have hnn := mul_nonneg (abs_nonneg (t₁ - t₀)) (norm_nonneg h)
    exact ⟨hmt.1.trans (by dsimp [C_lip]; nlinarith only [hnn, hCt_pos]),
      hmt.2.trans (by dsimp [C_lip]; nlinarith only [hnn, hCt_pos])⟩

end Papers.arxiv_2602_13169
