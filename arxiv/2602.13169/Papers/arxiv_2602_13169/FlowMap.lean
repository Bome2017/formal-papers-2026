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

public import Papers.arxiv_2602_13169.ParametricStability

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Final Stability, Uniqueness, Master Field Consistency, and Flow Map Lipschitz Regularity

This module completes the continuous-time MFG regularity chain for `arXiv:2602.13169v1`:
joint initial-measure and parameter stability via Lasry–Lions monotonicity duality (Lemma E.4),
uniqueness of classical solutions, canonical solution trajectories `(valueSolOn, measureSolOn)`
and the master field semigroup consistency relation (Eqs. C.3–C.4), and Definition 2.2 /
Theorem 4.1 (`flowMap` and its joint Lipschitz continuity on `[0, T] × ProbSimplex d × paramSet`).

## Main declarations

- `Papers.arxiv_2602_13169.ParametricMFGFamily.final_stability`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.final_stability`:
  uniform Lipschitz stability with respect to `(η, κ)` and `η` (Lemma E.4).
- `Papers.arxiv_2602_13169.FiniteStateMFG.existsUnique_mfgSystemSolutionOn`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.valueSolOn`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.measureSolOn`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.isMFGSystemSolutionOn_sol`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.eqOn_sol_of_isMFGSystemSolutionOn`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.valueSol`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.measureSol`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.isMFGSystemSolution_sol`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.masterField`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.masterField_consistency`:
  uniqueness, canonical equilibrium flows, and master field semigroup consistency (Prop. C.1).
- `Papers.arxiv_2602_13169.ParametricMFGFamily.flowMap`,
  `Papers.arxiv_2602_13169.ParametricMFGFamily.norm_flowMap_le`,
  `Papers.arxiv_2602_13169.ParametricMFGFamily.flowMap_jointly_lipschitz`:
  flow map (Def. 2.2), uniform norm bound, and joint Lipschitz continuity (Theorem 4.1).

## Source correspondence

- Section 2.2, Definition 2.2:
  `ParametricMFGFamily.flowMap`, `ParametricMFGFamily.flowMap_def`.
- Section 4, Theorem 4.1:
  `ParametricMFGFamily.flowMap_jointly_lipschitz`.
- Appendix C, Proposition C.1, Eqs. (C.3)–(C.4):
  `FiniteStateMFG.existsUnique_mfgSystemSolutionOn`, `FiniteStateMFG.valueSolOn`,
  `FiniteStateMFG.measureSolOn`, `FiniteStateMFG.masterField`,
  `FiniteStateMFG.masterField_consistency`.
- Appendix E.1, Lemma E.4:
  `ParametricMFGFamily.final_stability`, `FiniteStateMFG.final_stability`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global scope notes.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace intervalIntegral

namespace Papers.arxiv_2602_13169

/-- **Joint initial-measure and parameter stability**: for any
two solutions `(u₁, μ₁)` and `(u₂, μ₂)` on `[t₀, family.horizon]`, both `‖u₁ t - u₂ t‖` and
`‖μ₁ t - μ₂ t‖` are bounded uniformly by a constant times
`‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖`. -/
theorem ParametricMFGFamily.final_stability {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) :
    ∃ C > 0,
      ∀ t₀ ∈ Icc 0 family.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ κ₁ ∈ family.paramSet, ∀ κ₂ ∈ family.paramSet,
      ∀ u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin d),
      IsMFGSystemSolutionOn (family.toMFG κ₁) t₀ η₁ u₁ μ₁ →
      IsMFGSystemSolutionOn (family.toMFG κ₂) t₀ η₂ u₂ μ₂ →
      ∀ t ∈ Icc t₀ family.horizon,
        ‖u₁ t - u₂ t‖ ≤
          C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖) ∧
        ‖μ₁ t - μ₂ t‖ ≤
          C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖) ∧
        (∀ x : Fin d, |(u₁ t - u₂ t).ofLp x| ≤
          C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖)) ∧
        (∀ x : Fin d, |(μ₁ t - μ₂ t).ofLp x| ≤
          C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖)) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ _ κ₁ hκ₁ ↦ absurd ⟨κ₁, hκ₁⟩ hne⟩
  obtain ⟨κ₀, hκ₀⟩ := id hne
  have hreg_c := hreg
  obtain ⟨_, hT_pos, hA_ne, hA_comp, _, hf_cont, hγ, hF_diff, _, hF_mono, _, hg_mono,
    _, ⟨C_κ, hCκ_pos, hκ_lip⟩⟩ := hreg_c
  obtain ⟨W, W', C2H, r₀, hr₀, _, hC2H, hWW', hr₀W, _, hH_reg⟩ :=
    exists_lipschitzOnWith_rateSelector_of_parametricRegular hreg hne
  obtain ⟨C_u, hCu_pos, hCu⟩ := family.u_stability_term_condition hreg
  obtain ⟨C_m, hCm_pos, hCm⟩ := family.mu_intermediate_bound hreg
  let M₀ := family.toMFG κ₀
  obtain ⟨_, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M₀ hA_ne hA_comp hf_cont
  have hγ_cont : ∀ y : Fin d, Continuous (family.rateSelector y) :=
    fun y ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont y) (hγ y)
  let B_lin : ℝ := 2 * C_m ^ 2 * family.horizon * max C_u ((d : ℝ) * C_κ) / C2H
  let A_quad : ℝ := 2 * C_m ^ 2 + 2 * C_m ^ 2 * family.horizon * C_u / C2H
  let K_μ : ℝ := Real.sqrt (2 * A_quad + B_lin ^ 2) + 1
  let C : ℝ := max K_μ (C_u * (1 + K_μ))
  refine ⟨C, by positivity, fun t₀ ht₀ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ u₁ μ₁ u₂ μ₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  have hsol₁_c := hsol₁; have hsol₂_c := hsol₂
  obtain ⟨_, hu₁_cont, hμ₁_cont, hμ₁_simp, hμ₁_0, hu₁_T, hu₁_deriv, hμ₁_deriv⟩ := hsol₁_c
  obtain ⟨_, hu₂_cont, hμ₂_cont, hμ₂_simp, hμ₂_0, hu₂_T, hu₂_deriv, hμ₂_deriv⟩ := hsol₂_c
  let dη : ℝ := ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖; let dκ : ℝ := ‖κ₁ - κ₂‖
  let M_μ : ℝ := sSup ((fun s ↦ ‖μ₁ s - μ₂ s‖) '' Icc t₀ family.horizon)
  have hbdd := (isCompact_Icc.image_of_continuousOn (hμ₁_cont.sub hμ₂_cont).norm).bddAbove
  have hMμ_nn : 0 ≤ M_μ := (norm_nonneg (μ₁ t - μ₂ t)).trans (le_csSup hbdd ⟨t, ht, rfl⟩)
  have hμ_bd : ∀ s ∈ Icc t₀ family.horizon, ‖μ₁ s - μ₂ s‖ ≤ M_μ :=
    fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩
  let g₁ := fun s ↦ ∑ y : Fin d, (μ₁ s).ofLp y *
    ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2
  let gradW := fun s ↦ ∑ y : Fin d, ((μ₁ s).ofLp y + (μ₂ s).ofLp y) *
    ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2
  have hg₁_cont : ContinuousOn g₁ (Icc t₀ family.horizon) :=
    continuousOn_finsetSum _ fun y _ ↦
      ((EuclideanSpace.proj y).continuous.comp_continuousOn hμ₁_cont).mul
        ((((continuous_discreteGrad y).comp_continuousOn hu₁_cont).sub
          ((continuous_discreteGrad y).comp_continuousOn hu₂_cont)).norm.pow 2)
  have hgradW_cont : ContinuousOn gradW (Icc t₀ family.horizon) :=
    continuousOn_finsetSum _ fun y _ ↦
      (((EuclideanSpace.proj y).continuous.comp_continuousOn hμ₁_cont).add
        ((EuclideanSpace.proj y).continuous.comp_continuousOn hμ₂_cont)).mul
        ((((continuous_discreteGrad y).comp_continuousOn hu₁_cont).sub
          ((continuous_discreteGrad y).comp_continuousOn hu₂_cont)).norm.pow 2)
  let I_sqrt := ∫ s in t₀..family.horizon, Real.sqrt (g₁ s)
  let I_grad := ∫ s in t₀..family.horizon, gradW s
  have hI_sqrt_nn : 0 ≤ I_sqrt :=
    intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ Real.sqrt_nonneg _
  have hI_grad_nn : 0 ≤ I_grad := intervalIntegral.integral_nonneg ht₀.2 fun s hs ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (add_nonneg ((hμ₁_simp s hs).1 y)
      ((hμ₂_simp s hs).1 y)) (sq_nonneg _)
  have hIsq_le : I_sqrt ^ 2 ≤ family.horizon * I_grad := by
    rcases eq_or_lt_of_le hI_sqrt_nn with hI0 | hI_pos
    · rw [← hI0, zero_pow two_ne_zero]; exact mul_nonneg hT_pos.le hI_grad_nn
    · have ht₀_lt : t₀ < family.horizon := lt_of_le_of_ne ht₀.2 fun heq ↦ by
        dsimp only [I_sqrt] at hI_pos; rw [heq, intervalIntegral.integral_same] at hI_pos; linarith
      let Δt := family.horizon - t₀
      have hΔt : 0 < Δt := sub_pos.mpr ht₀_lt
      have hpw : ∀ s ∈ Icc t₀ family.horizon,
          Real.sqrt (g₁ s) ≤ I_sqrt / (2 * Δt) + (Δt / (2 * I_sqrt)) * gradW s := fun s hs ↦ by
        have hg_le : g₁ s ≤ gradW s := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ((hμ₂_simp s hs).1 y)) (sq_nonneg _)
        have hsq : 0 ≤ (Real.sqrt (g₁ s) - I_sqrt / Δt) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt (Finset.sum_nonneg fun y _ ↦
          mul_nonneg ((hμ₁_simp s hs).1 y) (sq_nonneg _))] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hΔt.le (mul_pos two_pos hI_pos).le)
        have h1 : Δt / (2 * I_sqrt) * (2 * Real.sqrt (g₁ s) * (I_sqrt / Δt)) = Real.sqrt (g₁ s) :=
          by field_simp
        have h2 : Δt / (2 * I_sqrt) * (I_sqrt / Δt) ^ 2 = I_sqrt / (2 * Δt) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hg_le (div_nonneg hΔt.le (mul_pos two_pos hI_pos).le)]
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ I_sqrt / (2 * Δt)) volume t₀ family.horizon :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s ↦ (Δt / (2 * I_sqrt)) * gradW s)
          volume t₀ family.horizon :=
        (hgradW_cont.const_mul (Δt / (2 * I_sqrt))).intervalIntegrable_of_Icc ht₀.2
      have hmono := intervalIntegral.integral_mono_on ht₀.2
        (hg₁_cont.sqrt.intervalIntegrable_of_Icc (μ := volume) ht₀.2) (hi1.add hi2) hpw
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul,
        show (family.horizon - t₀) * (I_sqrt / (2 * Δt)) = I_sqrt / 2 by
          dsimp only [Δt]; field_simp] at hmono
      have hm2 := mul_le_mul_of_nonneg_left hmono (mul_pos two_pos hI_pos).le
      have hcanc : 2 * I_sqrt * (Δt / (2 * I_sqrt) * I_grad) = Δt * I_grad := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right
        (show Δt ≤ family.horizon by dsimp only [Δt]; linarith [ht₀.1]) hI_grad_nn]
  have hMμ_le : M_μ ≤ C_m * (dη + I_sqrt) := csSup_le ⟨_, ⟨t, ht, rfl⟩⟩ fun _ ⟨s, hs, h_eq⟩ ↦
    h_eq ▸ (hCm t₀ ht₀ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ u₁ μ₁ u₂ μ₂ hsol₁ hsol₂ s hs).1
  let ψ := fun s ↦ ∑ x : Fin d, ((u₁ s).ofLp x - (u₂ s).ofLp x) * ((μ₁ s).ofLp x - (μ₂ s).ofLp x)
  let du := fun s (x : Fin d) ↦ -(family.toMFG κ₁).extHamiltonian x (μ₁ s) (discreteGrad (u₁ s) x) -
    (-(family.toMFG κ₂).extHamiltonian x (μ₂ s) (discreteGrad (u₂ s) x))
  let dμ := fun s (x : Fin d) ↦ ∑ y : Fin d,
    ((μ₁ s).ofLp y * (family.rateSelector y (discreteGrad (u₁ s) y)).ofLp x -
      (μ₂ s).ofLp y * (family.rateSelector y (discreteGrad (u₂ s) y)).ofLp x)
  let dψ := fun s ↦ ∑ x : Fin d,
    (du s x * ((μ₁ s).ofLp x - (μ₂ s).ofLp x) + ((u₁ s).ofLp x - (u₂ s).ofLp x) * dμ s x)
  have hψ_cont : ContinuousOn ψ (Icc t₀ family.horizon) :=
    continuousOn_finsetSum _ fun x _ ↦
      (((EuclideanSpace.proj x).continuous.comp_continuousOn hu₁_cont).sub
        ((EuclideanSpace.proj x).continuous.comp_continuousOn hu₂_cont)).mul
        (((EuclideanSpace.proj x).continuous.comp_continuousOn hμ₁_cont).sub
          ((EuclideanSpace.proj x).continuous.comp_continuousOn hμ₂_cont))
  have hdψ_cont : ContinuousOn dψ (Icc t₀ family.horizon) := by
    have hdu_c : ∀ x : Fin d, ContinuousOn (fun s ↦ du s x) (Icc t₀ family.horizon) := fun x ↦ by
      have hext : ∀ u μ, ContinuousOn u (Icc t₀ family.horizon) →
          ContinuousOn μ (Icc t₀ family.horizon) →
          (∀ s ∈ Icc t₀ family.horizon, μ s ∈ probSimplexSet d) →
          ContinuousOn (fun s ↦ -(M₀.hamiltonian x (discreteGrad (u s) x) +
            family.runningMeanFieldCost x (μ s))) (Icc t₀ family.horizon) :=
        fun u μ hu hμ hμ_s ↦
          (((hLH x).continuous.comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn
            hu)).add (ContinuousOn.comp
              (fun η₁ hη₁ ↦ (hF_diff x η₁ hη₁).continuousAt.continuousWithinAt) hμ hμ_s)).neg
      exact (hext u₁ μ₁ hu₁_cont hμ₁_cont hμ₁_simp).sub (hext u₂ μ₂ hu₂_cont hμ₂_cont hμ₂_simp)
    have hdμ_c : ∀ x : Fin d, ContinuousOn (fun s ↦ dμ s x) (Icc t₀ family.horizon) := fun x ↦
      continuousOn_finsetSum _ fun y _ ↦
        (((EuclideanSpace.proj y).continuous.comp_continuousOn hμ₁_cont).mul
          ((EuclideanSpace.proj x).continuous.comp_continuousOn ((hγ_cont y).comp_continuousOn
            ((continuous_discreteGrad y).comp_continuousOn hu₁_cont)))).sub
          (((EuclideanSpace.proj y).continuous.comp_continuousOn hμ₂_cont).mul
            ((EuclideanSpace.proj x).continuous.comp_continuousOn ((hγ_cont y).comp_continuousOn
              ((continuous_discreteGrad y).comp_continuousOn hu₂_cont))))
    exact continuousOn_finsetSum _ fun x _ ↦
      ((hdu_c x).mul (((EuclideanSpace.proj x).continuous.comp_continuousOn hμ₁_cont).sub
        ((EuclideanSpace.proj x).continuous.comp_continuousOn hμ₂_cont))).add
        ((((EuclideanSpace.proj x).continuous.comp_continuousOn hu₁_cont).sub
          ((EuclideanSpace.proj x).continuous.comp_continuousOn hu₂_cont)).mul (hdμ_c x))
  have hψ_deriv : ∀ s ∈ Ioo t₀ family.horizon, HasDerivAt ψ (dψ s) s := fun s hs ↦ by
    have hs_m := Ioo_subset_Icc_self hs
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    convert (((hu₁_deriv s hs_m x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
      ((hu₂_deriv s hs_m x).hasDerivAt (Icc_mem_nhds hs.1 hs.2))).mul
      (((hμ₁_deriv s hs_m x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
        ((hμ₂_deriv s hs_m x).hasDerivAt (Icc_mem_nhds hs.1 hs.2))) using 1
    dsimp only [du, dμ]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ParametricMFGFamily.toMFG_rateSelector]
  have hdψ_le : ∀ s ∈ Icc t₀ family.horizon, dψ s ≤ -C2H * gradW s := fun s hs ↦ by
    have hkfp_id : ∀ y : Fin d, ∀ a ∈ AdmissibleRateVec family.rateSet y,
        ∑ x : Fin d, ((u₁ s).ofLp x - (u₂ s).ofLp x) * a.ofLp x =
          ⟪a, discreteGrad (u₁ s) y - discreteGrad (u₂ s) y⟫ := fun y a ha ↦ by
      rw [PiLp.inner_apply, ← sub_zero (∑ x : Fin d, ((u₁ s).ofLp x - (u₂ s).ofLp x) * a.ofLp x),
        ← mul_zero ((u₁ s).ofLp y - (u₂ s).ofLp y), ← sum_ofLp_eq_zero_of_mem_admissibleRateVec ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [PiLp.sub_apply, discreteGrad_ofLp, RCLike.inner_apply, conj_trivial]; ring
    have hkfp_sum : ∑ x : Fin d, ((u₁ s).ofLp x - (u₂ s).ofLp x) * dμ s x =
        ∑ y : Fin d, ((μ₁ s).ofLp y * ⟪family.rateSelector y (discreteGrad (u₁ s) y),
          discreteGrad (u₁ s) y - discreteGrad (u₂ s) y⟫ -
          (μ₂ s).ofLp y * ⟪family.rateSelector y (discreteGrad (u₂ s) y),
            discreteGrad (u₁ s) y - discreteGrad (u₂ s) y⟫) := by
      simp_rw [dμ, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hrw : ∀ a : EuclideanSpace ℝ (Fin d), ∀ m : ℝ,
          ∑ x : Fin d, ((u₁ s).ofLp x - (u₂ s).ofLp x) * (m * a.ofLp x) =
            m * ∑ x : Fin d, ((u₁ s).ofLp x - (u₂ s).ofLp x) * a.ofLp x := fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrw _ ((μ₁ s).ofLp y), hrw _ ((μ₂ s).ofLp y),
        hkfp_id y _ (hγ y (discreteGrad (u₁ s) y)).1, hkfp_id y _ (hγ y (discreteGrad (u₂ s) y)).1]
    have hconc₁ : ∀ y : Fin d,
        M₀.hamiltonian y (discreteGrad (u₂ s) y) - M₀.hamiltonian y (discreteGrad (u₁ s) y) -
          ⟪family.rateSelector y (discreteGrad (u₁ s) y),
            discreteGrad (u₂ s) y - discreteGrad (u₁ s) y⟫ ≤
          -C2H * ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2 := fun y ↦ by
      have hc := M₀.hamiltonian_sub_inner_rateSelector_le hA_comp hf_cont hγ hWW'
        (hH_reg κ₀ hκ₀ y).1 (hH_reg κ₀ hκ₀ y).2
        (discreteGrad_mem_box_of_sol hreg hr₀ hr₀W ht₀.1 hκ₁ hsol₁ hs y)
        (discreteGrad_mem_box_of_sol hreg hr₀ hr₀W ht₀.1 hκ₂ hsol₂ hs y)
      rwa [norm_sub_rev] at hc
    have hconc₂ : ∀ y : Fin d,
        M₀.hamiltonian y (discreteGrad (u₁ s) y) - M₀.hamiltonian y (discreteGrad (u₂ s) y) -
          ⟪family.rateSelector y (discreteGrad (u₂ s) y),
            discreteGrad (u₁ s) y - discreteGrad (u₂ s) y⟫ ≤
          -C2H * ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2 := fun y ↦
      M₀.hamiltonian_sub_inner_rateSelector_le hA_comp hf_cont hγ hWW'
        (hH_reg κ₀ hκ₀ y).1 (hH_reg κ₀ hκ₀ y).2
        (discreteGrad_mem_box_of_sol hreg hr₀ hr₀W ht₀.1 hκ₂ hsol₂ hs y)
        (discreteGrad_mem_box_of_sol hreg hr₀ hr₀W ht₀.1 hκ₁ hsol₁ hs y)
    have hF_nn := hF_mono ⟨μ₁ s, hμ₁_simp s hs⟩ ⟨μ₂ s, hμ₂_simp s hs⟩
    have hdψ_split : dψ s =
        ∑ y : Fin d, (μ₁ s).ofLp y *
          (M₀.hamiltonian y (discreteGrad (u₂ s) y) - M₀.hamiltonian y (discreteGrad (u₁ s) y) -
            ⟪family.rateSelector y (discreteGrad (u₁ s) y),
              discreteGrad (u₂ s) y - discreteGrad (u₁ s) y⟫) +
        ∑ y : Fin d, (μ₂ s).ofLp y *
          (M₀.hamiltonian y (discreteGrad (u₁ s) y) - M₀.hamiltonian y (discreteGrad (u₂ s) y) -
            ⟪family.rateSelector y (discreteGrad (u₂ s) y),
              discreteGrad (u₁ s) y - discreteGrad (u₂ s) y⟫) -
        ∑ y : Fin d, (family.runningMeanFieldCost y (μ₁ s) -
          family.runningMeanFieldCost y (μ₂ s)) * ((μ₁ s).ofLp y - (μ₂ s).ofLp y) := by
      dsimp only [dψ]
      rw [Finset.sum_add_distrib, hkfp_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hdu_y : du s y =
          (M₀.hamiltonian y (discreteGrad (u₂ s) y) - M₀.hamiltonian y (discreteGrad (u₁ s) y)) -
            (family.runningMeanFieldCost y (μ₁ s) - family.runningMeanFieldCost y (μ₂ s)) := by
        change -(M₀.hamiltonian y (discreteGrad (u₁ s) y) +
          family.runningMeanFieldCost y (μ₁ s)) -
          (-(M₀.hamiltonian y (discreteGrad (u₂ s) y) +
            family.runningMeanFieldCost y (μ₂ s))) = _; ring
      have hneg_y : ⟪family.rateSelector y (discreteGrad (u₁ s) y),
          discreteGrad (u₁ s) y - discreteGrad (u₂ s) y⟫ =
          -⟪family.rateSelector y (discreteGrad (u₁ s) y),
            discreteGrad (u₂ s) y - discreteGrad (u₁ s) y⟫ := by rw [← inner_neg_right, neg_sub]
      rw [hdu_y, hneg_y]; ring
    have hs1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hconc₁ y) ((hμ₁_simp s hs).1 y)
    have hs2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hconc₂ y) ((hμ₂_simp s hs).1 y)
    have hs_comb : ∑ y : Fin d, (μ₁ s).ofLp y *
          (-C2H * ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2) +
        ∑ y : Fin d, (μ₂ s).ofLp y *
          (-C2H * ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2) = -C2H * gradW s := by
      dsimp only [gradW]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hdψ_split, hs1, hs2, hs_comb, hF_nn]
  have hftc_ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀.2 hψ_cont hψ_deriv
    (hdψ_cont.intervalIntegrable_of_Icc (μ := volume) ht₀.2)
  have hmono_ψ := intervalIntegral.integral_mono_on ht₀.2
    (hdψ_cont.intervalIntegrable_of_Icc (μ := volume) ht₀.2)
    ((hgradW_cont.const_mul (-C2H)).intervalIntegrable_of_Icc (μ := volume) ht₀.2) hdψ_le
  rw [intervalIntegral.integral_const_mul] at hmono_ψ
  have hψ_t₀ : ψ t₀ ≤ C_u * (dκ + M_μ) * dη := by
    rw [show ψ t₀ = ⟪u₁ t₀ - u₂ t₀, (η₁ : EuclideanSpace ℝ (Fin d)) - η₂⟫ by
      dsimp only [ψ]; rw [hμ₁_0, hμ₂_0, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hCu t₀ ht₀ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ u₁ μ₁ u₂ μ₂ hsol₁ hsol₂ t₀ ⟨le_rfl, ht₀.2⟩).1
      (norm_nonneg _))
  have hψ_T : -(d : ℝ) * C_κ * dκ * M_μ ≤ ψ family.horizon := by
    have hT_mem : family.horizon ∈ Icc t₀ family.horizon := ⟨ht₀.2, le_rfl⟩
    have h_eq : ψ family.horizon =
        ∑ x : Fin d, (family.paramTerminalCost κ₁ x (μ₁ family.horizon) -
          family.paramTerminalCost κ₁ x (μ₂ family.horizon)) *
          ((μ₁ family.horizon).ofLp x - (μ₂ family.horizon).ofLp x) +
        ∑ x : Fin d, (family.paramTerminalCost κ₁ x (μ₂ family.horizon) -
          family.paramTerminalCost κ₂ x (μ₂ family.horizon)) *
          ((μ₁ family.horizon).ofLp x - (μ₂ family.horizon).ofLp x) := by
      dsimp only [ψ]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 := hu₁_T x; have h2 := hu₂_T x
      simp only [ParametricMFGFamily.toMFG_horizon, ParametricMFGFamily.toMFG_terminalCost]
        at h1 h2
      rw [h1, h2]; ring
    have hg_nn := hg_mono κ₁ hκ₁ ⟨μ₁ family.horizon, hμ₁_simp _ hT_mem⟩
      ⟨μ₂ family.horizon, hμ₂_simp _ hT_mem⟩
    have hpert_T : |∑ x : Fin d, (family.paramTerminalCost κ₁ x (μ₂ family.horizon) -
          family.paramTerminalCost κ₂ x (μ₂ family.horizon)) *
          ((μ₁ family.horizon).ofLp x - (μ₂ family.horizon).ofLp x)| ≤
        (d : ℝ) * C_κ * dκ * M_μ := by
      have h1 : |∑ x : Fin d, (family.paramTerminalCost κ₁ x (μ₂ family.horizon) -
            family.paramTerminalCost κ₂ x (μ₂ family.horizon)) *
            ((μ₁ family.horizon).ofLp x - (μ₂ family.horizon).ofLp x)| ≤
          ∑ x : Fin d, |family.paramTerminalCost κ₁ x (μ₂ family.horizon) -
            family.paramTerminalCost κ₂ x (μ₂ family.horizon)| *
            |(μ₁ family.horizon - μ₂ family.horizon).ofLp x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
        rw [abs_mul, ← PiLp.sub_apply]
      have hsum_le : ∑ x : Fin d,
          |family.paramTerminalCost κ₁ x (μ₂ family.horizon) -
            family.paramTerminalCost κ₂ x (μ₂ family.horizon)| *
            |(μ₁ family.horizon - μ₂ family.horizon).ofLp x| ≤
          ∑ _x : Fin d, (C_κ * dκ) * M_μ := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hμ_coord : |(μ₁ family.horizon - μ₂ family.horizon).ofLp x| ≤ M_μ :=
          (show |(μ₁ family.horizon - μ₂ family.horizon).ofLp x| ≤
              ‖μ₁ family.horizon - μ₂ family.horizon‖ from by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (μ₁ family.horizon - μ₂ family.horizon) x).trans (hμ_bd _ hT_mem)
        exact mul_le_mul (hκ_lip κ₁ hκ₁ κ₂ hκ₂ x _ (hμ₂_simp _ hT_mem)) hμ_coord
          (abs_nonneg _) (by positivity)
      exact h1.trans (hsum_le.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
    have hneg_abs := neg_abs_le (∑ x : Fin d,
      (family.paramTerminalCost κ₁ x (μ₂ family.horizon) -
        family.paramTerminalCost κ₂ x (μ₂ family.horizon)) *
        ((μ₁ family.horizon).ofLp x - (μ₂ family.horizon).ofLp x))
    linarith only [h_eq, hg_nn, hneg_abs, hpert_T]
  have hI_grad_bd : I_grad ≤ (C_u * (dκ + M_μ) * dη + (d : ℝ) * C_κ * dκ * M_μ) / C2H := by
    change ∫ u in t₀..family.horizon, dψ u ≤ -C2H * I_grad at hmono_ψ
    rw [le_div_iff₀ hC2H]
    linarith only [hftc_ψ, hmono_ψ, hψ_t₀, hψ_T]
  have hdη_nn : 0 ≤ dη := norm_nonneg _
  have hdκ_nn : 0 ≤ dκ := norm_nonneg _
  have hMμ_sq : M_μ ^ 2 ≤ K_μ ^ 2 * (dη + dκ) ^ 2 := by
    have hsq1 : M_μ ^ 2 ≤ 2 * C_m ^ 2 * dη ^ 2 + 2 * C_m ^ 2 * I_sqrt ^ 2 := by
      have hm := pow_le_pow_left₀ hMμ_nn hMμ_le 2
      have h2ab : (dη + I_sqrt) ^ 2 ≤ 2 * dη ^ 2 + 2 * I_sqrt ^ 2 := by
        nlinarith only [sq_nonneg (dη - I_sqrt)]
      have hc := mul_le_mul_of_nonneg_left h2ab (sq_nonneg C_m)
      nlinarith only [hm, hc]
    have hsq2 : M_μ ^ 2 ≤ 2 * C_m ^ 2 * dη ^ 2 +
        (2 * C_m ^ 2 * family.horizon / C2H) *
          (C_u * dκ * dη + (C_u * dη + (d : ℝ) * C_κ * dκ) * M_μ) := by
      have hi1 := mul_le_mul_of_nonneg_left hIsq_le (by positivity : 0 ≤ 2 * C_m ^ 2)
      have hi2 := mul_le_mul_of_nonneg_left hI_grad_bd
        (by positivity : 0 ≤ 2 * C_m ^ 2 * family.horizon)
      have heq_alg : 2 * C_m ^ 2 * family.horizon *
          ((C_u * (dκ + M_μ) * dη + (d : ℝ) * C_κ * dκ * M_μ) / C2H) =
          (2 * C_m ^ 2 * family.horizon / C2H) *
            (C_u * dκ * dη + (C_u * dη + (d : ℝ) * C_κ * dκ) * M_μ) := by ring
      linarith only [hsq1, hi1, hi2, heq_alg]
    have hlin_le : (2 * C_m ^ 2 * family.horizon / C2H) *
        (C_u * dη + (d : ℝ) * C_κ * dκ) ≤ B_lin * (dη + dκ) := by
      have hsum : C_u * dη + (d : ℝ) * C_κ * dκ ≤ max C_u ((d : ℝ) * C_κ) * (dη + dκ) := by
        nlinarith only [le_max_left C_u ((d : ℝ) * C_κ), le_max_right C_u ((d : ℝ) * C_κ),
          hdη_nn, hdκ_nn]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [B_lin]; ring)
    have hq_le : 2 * C_m ^ 2 * dη ^ 2 + (2 * C_m ^ 2 * family.horizon / C2H) * (C_u * dκ * dη) ≤
        A_quad * (dη + dκ) ^ 2 := by
      have hfac : 0 ≤ 2 * C_m ^ 2 * family.horizon * C_u / C2H := by positivity
      have hdk : dκ * dη ≤ (dη + dκ) ^ 2 := by
        rw [add_sq]; linarith only [sq_nonneg dη, sq_nonneg dκ, mul_nonneg hdη_nn hdκ_nn]
      have hde : dη ^ 2 ≤ (dη + dκ) ^ 2 := by
        rw [add_sq]; linarith only [sq_nonneg dκ, mul_nonneg hdη_nn hdκ_nn]
      have h1 := mul_le_mul_of_nonneg_left hde (by positivity : 0 ≤ 2 * C_m ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hdk hfac
      have heq_alg : 2 * C_m ^ 2 * (dη + dκ) ^ 2 +
          (2 * C_m ^ 2 * family.horizon * C_u / C2H) * (dη + dκ) ^ 2 =
          A_quad * (dη + dκ) ^ 2 := by dsimp only [A_quad]; ring
      have heq_prod : (2 * C_m ^ 2 * family.horizon / C2H) * (C_u * dκ * dη) =
          (2 * C_m ^ 2 * family.horizon * C_u / C2H) * (dκ * dη) := by ring
      linarith only [h1, h2, heq_alg, heq_prod]
    have hM_half : (1 / 2) * M_μ ^ 2 ≤ (A_quad + (1 / 2) * B_lin ^ 2) * (dη + dκ) ^ 2 := by
      have hm_lin := mul_le_mul_of_nonneg_right hlin_le hMμ_nn
      have hsq_mb := sq_nonneg (M_μ - B_lin * (dη + dκ))
      linarith only [hsq2, hm_lin, hsq_mb, hq_le]
    have hK_sq : 2 * A_quad + B_lin ^ 2 ≤ K_μ ^ 2 := by
      have hpos_arg : 0 ≤ 2 * A_quad + B_lin ^ 2 := by dsimp only [A_quad]; positivity
      have hsq_k : Real.sqrt (2 * A_quad + B_lin ^ 2) ^ 2 = 2 * A_quad + B_lin ^ 2 :=
        Real.sq_sqrt hpos_arg
      have hrt_nn := Real.sqrt_nonneg (2 * A_quad + B_lin ^ 2)
      change 2 * A_quad + B_lin ^ 2 ≤ (Real.sqrt (2 * A_quad + B_lin ^ 2) + 1) ^ 2
      nlinarith only [hsq_k, hrt_nn]
    have hm2 : (2 * A_quad + B_lin ^ 2) * (dη + dκ) ^ 2 ≤ K_μ ^ 2 * (dη + dκ) ^ 2 :=
      mul_le_mul_of_nonneg_right hK_sq (sq_nonneg (dη + dκ))
    linarith only [hM_half, hm2]
  have hMμ_fin : M_μ ≤ K_μ * (dη + dκ) := by
    have hsq := Real.sqrt_le_sqrt hMμ_sq
    rwa [Real.sqrt_sq hMμ_nn, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by positivity) (add_nonneg hdη_nn hdκ_nn))] at hsq
  have hμ_t : ‖μ₁ t - μ₂ t‖ ≤ C * (dη + dκ) :=
    (hμ_bd t ht).trans (hMμ_fin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg hdη_nn hdκ_nn)))
  have hu_t : ‖u₁ t - u₂ t‖ ≤ C * (dη + dκ) :=
    (hCu t₀ ht₀ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ u₁ μ₁ u₂ μ₂ hsol₁ hsol₂ t ht).1.trans
      ((show C_u * (dκ + M_μ) ≤ C_u * (1 + K_μ) * (dη + dκ) by
        nlinarith only [hMμ_fin, hCu_pos, hdη_nn, hdκ_nn]).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hdη_nn hdκ_nn)))
  exact ⟨hu_t, hμ_t,
    fun x ↦ (show |(u₁ t - u₂ t).ofLp x| ≤ ‖u₁ t - u₂ t‖ from by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₁ t - u₂ t) x).trans hu_t,
    fun x ↦ (show |(μ₁ t - μ₂ t).ofLp x| ≤ ‖μ₁ t - μ₂ t‖ from by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (μ₁ t - μ₂ t) x).trans hμ_t⟩

/-- **Initial-distribution stability for a single regular MFG**: solutions `(u₁, μ₁)` and
`(u₂, μ₂)` on `[t₀, M.horizon]` satisfy uniform Lipschitz stability with respect to
`‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖`. -/
theorem FiniteStateMFG.final_stability {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C > 0,
      ∀ t₀ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin d),
      IsMFGSystemSolutionOn M t₀ η₁ u₁ μ₁ →
      IsMFGSystemSolutionOn M t₀ η₂ u₂ μ₂ →
      ∀ t ∈ Icc t₀ M.horizon,
        ‖u₁ t - u₂ t‖ ≤ C * ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ ∧
        ‖μ₁ t - μ₂ t‖ ≤ C * ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ ∧
        (∀ x : Fin d, |(u₁ t - u₂ t).ofLp x| ≤ C * ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) ∧
        (∀ x : Fin d, |(μ₁ t - μ₂ t).ofLp x| ≤ C * ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) := by
  let fam : ParametricMFGFamily d 1 :=
    { horizon := M.horizon
      rateSet := M.rateSet
      runningActionCost := M.runningActionCost
      runningMeanFieldCost := M.runningMeanFieldCost
      rateSelector := M.rateSelector
      paramSet := {0}
      paramTerminalCost := fun _ ↦ M.terminalCost }
  have hreg_c := hreg
  obtain ⟨hT, hAne, hAc, hAnn, hfc, hγ, hFd, hgd, hFlip, ⟨Lg, hglip⟩, hFm, hgm,
    ⟨W, W', C2H, LH2, hC2H, hWW', ⟨r₀, hr₀, hr₀W⟩, hH_reg⟩⟩ := hreg_c
  have hfam_reg : IsParametricRegular fam :=
    ⟨isCompact_singleton, hT, hAne, hAc, hAnn, hfc, hγ, hFd, hFlip, hFm,
      ⟨Lg, fun _ _ x ↦ ⟨hgd x, hglip x⟩⟩, fun _ _ ↦ hgm,
      ⟨W, W', C2H, LH2, hC2H, hWW', ⟨r₀, hr₀, fun _ _ ↦ hr₀W⟩, fun _ _ ↦ hH_reg⟩,
      ⟨1, zero_lt_one, fun κ₁ hκ₁ κ₂ hκ₂ x η _ ↦ by subst hκ₁; subst hκ₂; simp [fam]⟩⟩
  obtain ⟨C, hC_pos, hC⟩ := fam.final_stability hfam_reg
  refine ⟨C, hC_pos, fun t₀ ht₀ η₁ η₂ u₁ μ₁ u₂ μ₂ hs₁ hs₂ t ht ↦ ?_⟩
  simpa [sub_self, norm_zero, add_zero] using
    hC t₀ ht₀ η₁ η₂ 0 rfl 0 rfl u₁ μ₁ u₂ μ₂ hs₁ hs₂ t ht

/-! ## 4. Uniqueness, Master Field Consistency, and Flow Map Lipschitz Regularity -/

/-- **Existence and uniqueness of classical solutions** to the forward-backward MFG ODE system on
`[t₀, M.horizon]` under `IsRegularMFG M`. -/
theorem FiniteStateMFG.existsUnique_mfgSystemSolutionOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d) :
    ∃ u μ : ℝ → EuclideanSpace ℝ (Fin d),
      IsMFGSystemSolutionOn M t₀ η u μ ∧
      ∀ u' μ' : ℝ → EuclideanSpace ℝ (Fin d),
        IsMFGSystemSolutionOn M t₀ η u' μ' →
          EqOn u' u (Icc t₀ M.horizon) ∧ EqOn μ' μ (Icc t₀ M.horizon) := by
  obtain ⟨u, μ, hsol⟩ := M.exists_mfgSystemSolutionOn hreg ht₀ η
  obtain ⟨C, _, hstab⟩ := M.final_stability hreg
  refine ⟨u, μ, hsol, fun u' μ' hsol' ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have h := (hstab t₀ ht₀ η η u' μ' u μ hsol' hsol t ht).1
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · have h := (hstab t₀ ht₀ η η u' μ' u μ hsol' hsol t ht).2.1
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Canonical value trajectory `u^{t₀, η}` solving the MFG system on `[t₀, M.horizon]`. -/
noncomputable def FiniteStateMFG.valueSolOn {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ)
    (η : ProbSimplex d) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ u μ, IsMFGSystemSolutionOn M t₀ η u μ then Classical.choose h else 0

/-- Canonical measure flow `μ^{t₀, η}` solving the MFG system on `[t₀, M.horizon]`. -/
noncomputable def FiniteStateMFG.measureSolOn {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ)
    (η : ProbSimplex d) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ u μ, IsMFGSystemSolutionOn M t₀ η u μ then
    Classical.choose (Classical.choose_spec h)
  else fun _ ↦ (η : EuclideanSpace ℝ (Fin d))

/-- Under `IsRegularMFG M` and `t₀ ∈ [0, M.horizon]`, `(M.valueSolOn t₀ η, M.measureSolOn t₀ η)`
solves `IsMFGSystemSolutionOn M t₀ η`. -/
theorem FiniteStateMFG.isMFGSystemSolutionOn_sol {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d) :
    IsMFGSystemSolutionOn M t₀ η (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) := by
  classical
  have hex : ∃ u μ, IsMFGSystemSolutionOn M t₀ η u μ := M.exists_mfgSystemSolutionOn hreg ht₀ η
  simp only [FiniteStateMFG.valueSolOn, FiniteStateMFG.measureSolOn, hex, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- Uniqueness characterization: every solution `(u, μ)` on `[t₀, M.horizon]` agrees on
`Icc t₀ M.horizon` with `(M.valueSolOn t₀ η, M.measureSolOn t₀ η)`. -/
theorem FiniteStateMFG.eqOn_sol_of_isMFGSystemSolutionOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) {η : ProbSimplex d}
    {u μ : ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsMFGSystemSolutionOn M t₀ η u μ) :
    EqOn u (M.valueSolOn t₀ η) (Icc t₀ M.horizon) ∧
      EqOn μ (M.measureSolOn t₀ η) (Icc t₀ M.horizon) := by
  obtain ⟨u₀, μ₀, hsol₀, huniq⟩ := M.existsUnique_mfgSystemSolutionOn hreg ht₀ η
  have h1 := huniq u μ hsol
  have h2 := huniq (M.valueSolOn t₀ η) (M.measureSolOn t₀ η)
    (M.isMFGSystemSolutionOn_sol hreg ht₀ η)
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Canonical value trajectory `u^η := u^{0, η}` on `[0, M.horizon]`. -/
noncomputable def FiniteStateMFG.valueSol {d : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  M.valueSolOn 0 η

/-- Canonical measure trajectory `μ^η := μ^{0, η}` on `[0, M.horizon]`. -/
noncomputable def FiniteStateMFG.measureSol {d : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  M.measureSolOn 0 η

/-- Under `IsRegularMFG M`, `(M.valueSol η, M.measureSol η)` solves `IsMFGSystemSolution M η`. -/
theorem FiniteStateMFG.isMFGSystemSolution_sol {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) (η : ProbSimplex d) :
    IsMFGSystemSolution M η (M.valueSol η) (M.measureSol η) :=
  M.isMFGSystemSolutionOn_sol hreg ⟨le_rfl, hreg.1.le⟩ η

/-- **Master field** `U(t₀, x, η) := u^{t₀, η}(t₀, x)`. -/
noncomputable def FiniteStateMFG.masterField {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ) (x : Fin d)
    (η : ProbSimplex d) : ℝ :=
  (M.valueSolOn t₀ η t₀).ofLp x

/-- Defining equality for `FiniteStateMFG.masterField`. -/
@[simp, grind =]
theorem FiniteStateMFG.masterField_def {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ) (x : Fin d)
    (η : ProbSimplex d) :
    M.masterField t₀ x η = (M.valueSolOn t₀ η t₀).ofLp x := rfl

/-- **Master field semigroup consistency relation**: along the
equilibrium measure flow `μ_t = M.measureSolOn t₀ η t`,
`U(t, x, μ_t) = u^{t, μ_t}(t, x) = u^{t₀, η}(t, x)` for all `t ∈ [t₀, M.horizon]`. -/
theorem FiniteStateMFG.masterField_consistency {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (ht : t ∈ Icc t₀ M.horizon)
    (η : ProbSimplex d) :
    ∃ hμt : M.measureSolOn t₀ η t ∈ probSimplexSet d,
      EqOn (M.valueSolOn t ⟨M.measureSolOn t₀ η t, hμt⟩) (M.valueSolOn t₀ η) (Icc t M.horizon) ∧
      EqOn (M.measureSolOn t ⟨M.measureSolOn t₀ η t, hμt⟩) (M.measureSolOn t₀ η)
        (Icc t M.horizon) ∧
      ∀ x : Fin d, M.masterField t x ⟨M.measureSolOn t₀ η t, hμt⟩ =
        (M.valueSolOn t₀ η t).ofLp x := by
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  have hμt : M.measureSolOn t₀ η t ∈ probSimplexSet d := hsol.2.2.2.1 t ht
  have hsub : Icc t M.horizon ⊆ Icc t₀ M.horizon := Icc_subset_Icc_left ht.1
  have hsol_restr : IsMFGSystemSolutionOn M t ⟨M.measureSolOn t₀ η t, hμt⟩
      (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) :=
    ⟨ht.2, hsol.2.1.mono hsub, hsol.2.2.1.mono hsub, fun s hs ↦ hsol.2.2.2.1 s (hsub hs), rfl,
      hsol.2.2.2.2.2.1, fun s hs x ↦ (hsol.2.2.2.2.2.2.1 s (hsub hs) x).mono hsub,
      fun s hs x ↦ (hsol.2.2.2.2.2.2.2 s (hsub hs) x).mono hsub⟩
  have heq := M.eqOn_sol_of_isMFGSystemSolutionOn hreg ⟨ht₀.1.trans ht.1, ht.2⟩ hsol_restr
  exact ⟨hμt, heq.1.symm, heq.2.symm, fun x ↦ by
    rw [FiniteStateMFG.masterField_def, heq.1.symm ⟨le_rfl, ht.2⟩]⟩

/-- **Flow map** `Φ(t, η, κ) := u^{η, κ}(t)` mapping time `t`, initial
distribution `η`, and terminal-cost parameter `κ` to the equilibrium value vector
`(family.toMFG κ).valueSol η t`. -/
noncomputable def ParametricMFGFamily.flowMap {d k : ℕ} (family : ParametricMFGFamily d k)
    (t : ℝ) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin d) :=
  (family.toMFG κ).valueSol η t

/-- Defining equality for `ParametricMFGFamily.flowMap`. -/
@[simp, grind =]
theorem ParametricMFGFamily.flowMap_def {d k : ℕ} (family : ParametricMFGFamily d k)
    (t : ℝ) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    family.flowMap t η κ = (family.toMFG κ).valueSol η t := rfl

/-- Uniform norm bound on `ParametricMFGFamily.flowMap` over `[0, T] × ProbSimplex d × paramSet`. -/
theorem ParametricMFGFamily.norm_flowMap_le {d k : ℕ} {family : ParametricMFGFamily d k} [NeZero d]
    (hreg : IsParametricRegular family) :
    ∃ B > 0, ∀ t ∈ Icc 0 family.horizon, ∀ η : ProbSimplex d, ∀ κ ∈ family.paramSet,
      ‖family.flowMap t η κ‖ ≤ B := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ κ hκ ↦ absurd ⟨κ, hκ⟩ hne⟩
  obtain ⟨κ₀, hκ₀⟩ := hne
  have hreg_c := hreg
  obtain ⟨hK_comp, hT_pos, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, ⟨r₀, hr₀, _⟩, _⟩, _⟩ := hreg_c
  obtain ⟨R_κ, hRκ⟩ := hK_comp.isBounded.subset_closedBall κ₀
  obtain ⟨C_stab, _, hstab⟩ := family.final_stability hreg
  let B₀ : ℝ := Real.sqrt (d : ℝ) * max ((family.toMFG κ₀).aprioriBoundAt r₀) 0
  let B : ℝ := B₀ + C_stab * max R_κ 0 + 1
  refine ⟨B, by positivity, fun t ht η κ hκ ↦ ?_⟩
  have hr₀_reg := hreg.isRegularMFG hκ₀
  have hsol₀ := (family.toMFG κ₀).isMFGSystemSolution_sol hr₀_reg η
  have hr_reg := hreg.isRegularMFG hκ
  have hsol := (family.toMFG κ).isMFGSystemSolution_sol hr_reg η
  have hnorm₀ : ‖family.flowMap t η κ₀‖ ≤ B₀ :=
    norm_le_sqrt_mul_of_abs_ofLp_le (le_max_right _ _) fun x ↦ by
      have habs := (family.toMFG κ₀).abs_val_le_aprioriBoundAt hr₀ hr₀_reg.2.2.1 hr₀_reg.2.2.2.1
        hr₀_reg.2.2.2.2.1
        (fun z η₁ hη₁ ↦ (hr₀_reg.2.2.2.2.2.2.1 z η₁ hη₁).continuousAt.continuousWithinAt)
        (fun z η₁ hη₁ ↦ (hr₀_reg.2.2.2.2.2.2.2.1 z η₁ hη₁).continuousAt.continuousWithinAt)
        le_rfl hsol₀ ht x
      exact habs.trans (le_max_left _ _)
  have hdiff : ‖family.flowMap t η κ - family.flowMap t η κ₀‖ ≤ C_stab * max R_κ 0 := by
    have hst := (hstab 0 ⟨le_rfl, hT_pos.le⟩ η η κ hκ κ₀ hκ₀ _ _ _ _ hsol hsol₀ t ht).1
    have hk_le : ‖κ - κ₀‖ ≤ max R_κ 0 :=
      (show ‖κ - κ₀‖ ≤ R_κ from by simpa [dist_eq_norm] using hRκ hκ).trans (le_max_left R_κ 0)
    rw [sub_self, norm_zero, zero_add] at hst
    exact hst.trans (mul_le_mul_of_nonneg_left hk_le (by linarith))
  have htri : ‖family.flowMap t η κ‖ ≤
      ‖family.flowMap t η κ - family.flowMap t η κ₀‖ + ‖family.flowMap t η κ₀‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (family.flowMap t η κ) (family.flowMap t η κ₀) 0
  linarith

/-- **Joint Lipschitz regularity of the flow map** on
`[0, T] × ProbSimplex d × paramSet`: there exists `C > 0` such that
`‖family.flowMap t η₁ κ₁ - family.flowMap s η₂ κ₂‖ ≤ C * (|t - s| + ‖↑η₁ - ↑η₂‖ + ‖κ₁ - κ₂‖)`. -/
theorem ParametricMFGFamily.flowMap_jointly_lipschitz {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) :
    ∃ C > 0, ∀ t ∈ Icc 0 family.horizon, ∀ s ∈ Icc 0 family.horizon,
      ∀ η₁ η₂ : ProbSimplex d, ∀ κ₁ ∈ family.paramSet, ∀ κ₂ ∈ family.paramSet,
        ‖family.flowMap t η₁ κ₁ - family.flowMap s η₂ κ₂‖ ≤
          C * (|t - s| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ κ₁ hκ₁ ↦ absurd ⟨κ₁, hκ₁⟩ hne⟩
  obtain ⟨κ₀, _⟩ := id hne
  have hreg_c := hreg
  obtain ⟨_, hT_pos, hA_ne, hA_comp, _, hf_cont, _, hF_diff, _, _, _, _, _, _⟩ := hreg_c
  obtain ⟨W, _, _, r₀, hr₀, _, _, _, hr₀W, _, _⟩ :=
    exists_lipschitzOnWith_rateSelector_of_parametricRegular hreg hne
  obtain ⟨C_stab, _, hstab⟩ := family.final_stability hreg
  let M₀ := family.toMFG κ₀
  obtain ⟨L_H, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M₀ hA_ne hA_comp hf_cont
  choose M_Fx hMFx using fun x : Fin d ↦
    (isCompact_probSimplexSet d).exists_bound_of_continuousOn
      fun η₁ hη₁ ↦ (hF_diff x η₁ hη₁).continuousAt.continuousWithinAt
  let B_H0 : ℝ := max (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |M₀.hamiltonian x 0|)) 0
  let B_F : ℝ := max (Finset.univ.sup' Finset.univ_nonempty M_Fx) 0
  let B_rhs : ℝ := B_H0 + (L_H : ℝ) * (Real.sqrt (d : ℝ) * max W 0) + B_F
  let C_t : ℝ≥0 := (Real.sqrt (d : ℝ) * B_rhs).toNNReal
  let C : ℝ := max (C_t : ℝ) C_stab + 1
  refine ⟨C, by positivity, fun t ht s hs η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ ↦ ?_⟩
  have hr₁ := hreg.isRegularMFG hκ₁
  have hsol₁ := (family.toMFG κ₁).isMFGSystemSolution_sol hr₁ η₁
  have hr₂ := hreg.isRegularMFG hκ₂
  have hsol₂ := (family.toMFG κ₂).isMFGSystemSolution_sol hr₂ η₂
  have htime_lip : LipschitzOnWith C_t ((family.toMFG κ₁).valueSol η₁) (Icc 0 family.horizon) := by
    refine (convex_Icc 0 family.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun r ↦ hjbFieldOfMeasure (family.toMFG κ₁) ((family.toMFG κ₁).measureSol η₁) r
        ((family.toMFG κ₁).valueSol η₁ r))
      (fun r hr ↦ hasDerivWithinAt_of_coord_hasDerivWithinAt _
        fun x ↦ hsol₁.2.2.2.2.2.2.1 r hr x) fun r hr ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    change |-(M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x) +
      family.runningMeanFieldCost x ((family.toMFG κ₁).measureSol η₁ r))| ≤ B_rhs
    rw [abs_neg]
    have hp_box := discreteGrad_mem_box_of_sol hreg hr₀ hr₀W le_rfl hκ₁ hsol₁ hr x
    have hp_norm : ‖discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x‖ ≤
        Real.sqrt (d : ℝ) * max W 0 :=
      norm_le_sqrt_mul_of_abs_ofLp_le (le_max_right W 0) fun y ↦ by
        by_cases hy : y = x
        · subst hy; rw [show (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) y).ofLp y = 0 from
            hp_box.2, abs_zero]; exact le_max_right W 0
        · exact (hp_box.1 y hy).trans (le_max_left W 0)
    have hH_le : |M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x)| ≤
        B_H0 + (L_H : ℝ) * (Real.sqrt (d : ℝ) * max W 0) := by
      have h0 : |M₀.hamiltonian x 0| ≤ B_H0 :=
        (Finset.le_sup' (fun z ↦ |M₀.hamiltonian z 0|) (Finset.mem_univ x)).trans (le_max_left _ _)
      have hd_lip : |M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x) -
          M₀.hamiltonian x 0| ≤ (L_H : ℝ) * (Real.sqrt (d : ℝ) * max W 0) := by
        have h1 : |M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x) -
            M₀.hamiltonian x 0| ≤
            (L_H : ℝ) * ‖discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using
            (hLH x).dist_le_mul (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x) 0
        exact h1.trans (mul_le_mul_of_nonneg_left hp_norm L_H.2)
      have htri : |M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x)| ≤
          |M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x) -
            M₀.hamiltonian x 0| + |M₀.hamiltonian x 0| := by
        simpa using abs_sub_le
          (M₀.hamiltonian x (discreteGrad ((family.toMFG κ₁).valueSol η₁ r) x))
          (M₀.hamiltonian x 0) 0
      linarith
    have hF_le : |family.runningMeanFieldCost x ((family.toMFG κ₁).measureSol η₁ r)| ≤ B_F :=
      ((hMFx x _ (hsol₁.2.2.2.1 r hr)).trans
        (Finset.le_sup' M_Fx (Finset.mem_univ x))).trans (le_max_left _ _)
    exact (abs_add_le _ _).trans (add_le_add hH_le hF_le)
  have h_ts : ‖family.flowMap t η₁ κ₁ - family.flowMap s η₁ κ₁‖ ≤ (C_t : ℝ) * |t - s| := by
    simpa [ParametricMFGFamily.flowMap_def, dist_eq_norm, Real.dist_eq] using
      htime_lip.dist_le_mul t ht s hs
  have h_ek := (hstab 0 ⟨le_rfl, hT_pos.le⟩ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ _ _ _ _ hsol₁ hsol₂ s hs).1
  calc ‖family.flowMap t η₁ κ₁ - family.flowMap s η₂ κ₂‖
    _ ≤ ‖family.flowMap t η₁ κ₁ - family.flowMap s η₁ κ₁‖ +
          ‖family.flowMap s η₁ κ₁ - family.flowMap s η₂ κ₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (C_t : ℝ) * |t - s| + C_stab * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖) :=
        add_le_add h_ts h_ek
    _ ≤ C * (|t - s| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖) := by
        dsimp only [C]
        nlinarith [le_max_left (C_t : ℝ) C_stab, le_max_right (C_t : ℝ) C_stab,
          abs_nonneg (t - s), norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂),
          norm_nonneg (κ₁ - κ₂)]

/-- **Characterization of measurable Nash equilibria for regular MFGs** (`\label{fig:diagram}`,
Section 2.1): under `IsRegularMFG M`, `(α, μ)` is an `IsMFGEquilibrium` over measurable
controls iff `α` is admissible, `μ` agrees with `M.measureSol η` on `[0, M.horizon]`, and
`α t x y = M.equilibriumControl (M.valueSol η) t x y` almost everywhere on positive-mass states
`0 < (M.measureSol η t).ofLp x`. -/
theorem FiniteStateMFG.isMFGEquilibrium_iff_eq_sol_of_isRegular {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) (η : ProbSimplex d)
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsMFGEquilibrium M η α μ ↔
      IsAdmissibleControl M.rateSet 0 M.horizon α ∧
      EqOn μ (M.measureSol η) (Icc 0 M.horizon) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), ∀ x y : Fin d,
        0 < (M.measureSol η t).ofLp x → α t x y = M.equilibriumControl (M.valueSol η) t x y := by
  have hT_nn : 0 ≤ M.horizon := hreg.1.le
  have hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d) :=
    fun x η₁ hη₁ ↦ (hreg.2.2.2.2.2.2.1 x η₁ hη₁).continuousAt.continuousWithinAt
  constructor
  · intro heq
    obtain ⟨u, hsol, hae⟩ := M.isMFGSystemSolution_of_isMFGEquilibrium hT_nn hreg.2.2.1
      hreg.2.2.2.1 hreg.2.2.2.2.1 hF_cont hreg.2.2.2.2.2.1 heq
    obtain ⟨hu_eq, hμ_eq⟩ :=
      M.eqOn_sol_of_isMFGSystemSolutionOn hreg ⟨le_rfl, hT_nn⟩ hsol
    refine ⟨heq.1, hμ_eq, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht hae_t x y hx_pos
    have hμ_t : μ t = M.measureSol η t := hμ_eq ht
    have hu_t : u t = M.valueSol η t := hu_eq ht
    rw [← hμ_t] at hx_pos
    simpa only [FiniteStateMFG.equilibriumControl_apply, hu_t] using hae_t x y hx_pos
  · rintro ⟨hα, hμ_eq, hae⟩
    let α_eq := M.equilibriumControl (M.valueSol η)
    have hsol := M.isMFGSystemSolution_sol hreg η
    have heq_can := (M.isMFGEquilibrium_of_solution hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2.1
      hF_cont hreg.2.2.2.2.2.1 hsol).1
    have hlaw_can := isStateLawFrom_stateLawFrom hT_nn hreg.2.2.2.1 hreg.2.2.1.bddAbove η
      heq_can.1
    have hlaw_α : IsStateLawFrom 0 M.horizon η α (M.measureSol η) := by
      refine ⟨hsol.2.2.1, hsol.2.2.2.2.1, hsol.2.2.2.1, fun t ht x ↦ ?_⟩
      have hμ_can : (M.measureSol η t).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x +
          ∫ s in (0 : ℝ)..t, ∑ y : Fin d, (M.measureSol η s).ofLp y * α_eq s y x := by
        rw [heq_can.2.2 t ht, hlaw_can.2.2.2 t ht x]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [heq_can.2.2 s ⟨hs.1, hs.2.trans ht.2⟩]
      rw [hμ_can]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs hs_ioc
      rw [uIoc_of_le ht.1] at hs_ioc
      have hs_m : s ∈ Icc 0 M.horizon := ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases eq_or_lt_of_le ((hsol.2.2.2.1 s hs_m).1 y) with hy0 | hy_pos
      · rw [← hy0, zero_mul, zero_mul]
      · rw [hs hs_m y x hy_pos]
    have hν_α_eq : EqOn (M.measureSol η) (stateLawFrom 0 M.horizon η α) (Icc 0 M.horizon) :=
      eqOn_stateLawFrom_of_isStateLawFrom hT_nn hreg.2.2.2.1 hreg.2.2.1.bddAbove η hα hlaw_α
    have hcost_α : M.costFunctional η α μ = M.costFunctional η α_eq (M.measureSol η) := by
      rw [FiniteStateMFG.costFunctional_def, FiniteStateMFG.costFunctional_def]
      have hμ_T : μ M.horizon = M.measureSol η M.horizon := hμ_eq ⟨hT_nn, le_rfl⟩
      have hν_eq_can : stateLawFrom 0 M.horizon η α M.horizon =
          stateLawFrom 0 M.horizon η α_eq M.horizon := by
        rw [← hν_α_eq ⟨hT_nn, le_rfl⟩, heq_can.2.2 M.horizon ⟨hT_nn, le_rfl⟩]
      have hint_eq :
          ∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d, (stateLawFrom 0 M.horizon η α t).ofLp x *
            (M.runningActionCost x (WithLp.toLp 2 (α t x)) +
              M.runningMeanFieldCost x (μ t)) =
          ∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d, (stateLawFrom 0 M.horizon η α_eq t).ofLp x *
            (M.runningActionCost x (WithLp.toLp 2 (α_eq t x)) +
              M.runningMeanFieldCost x (M.measureSol η t)) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hae
        filter_upwards [hae] with t ht ht_ioc
        rw [uIoc_of_le hT_nn] at ht_ioc
        have ht_m : t ∈ Icc 0 M.horizon := ⟨ht_ioc.1.le, ht_ioc.2⟩
        rw [← hν_α_eq ht_m, hμ_eq ht_m,
          show stateLawFrom 0 M.horizon η α_eq t = M.measureSol η t from
            (heq_can.2.2 t ht_m).symm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases eq_or_lt_of_le ((hsol.2.2.2.1 t ht_m).1 x) with hx0 | hx_pos
        · rw [← hx0, zero_mul, zero_mul]
        · have hrow : WithLp.toLp 2 (α t x) = WithLp.toLp 2 (α_eq t x) := by
            ext y; exact ht ht_m x y hx_pos
          rw [hrow]
      rw [hint_eq, hν_eq_can, hμ_T]
    refine ⟨hα, fun α' hα' ↦ ?_, fun t ht ↦ (hμ_eq ht).trans (hν_α_eq ht)⟩
    have hopt := heq_can.2.1 α' hα'
    have hcost_α' : M.costFunctional η α' μ = M.costFunctional η α' (M.measureSol η) := by
      rw [FiniteStateMFG.costFunctional_def, FiniteStateMFG.costFunctional_def,
        hμ_eq ⟨hT_nn, le_rfl⟩]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT_nn] at ht
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hμ_eq ht]
    rw [hcost_α, hcost_α']
    exact hopt

end Papers.arxiv_2602_13169
