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

public import Papers.arxiv_2602_13169.LinearizedSensitivity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.ODE.Gronwall

/-!
# Master Equation `C^{1,1}` Regularity, PDE Satisfaction, Uniqueness, and Sign Counterexample

This module formalizes Appendix C and Lemma E.1 of `arXiv:2602.13169v1`:
`C^{1,1}` regularity of `M.valueSol` and `M.masterField`, classical Master Equation PDE
satisfaction with true simplex-tangent directional derivatives `e_z - e_y`, uniqueness of classical
Master Equation solutions via Schauder's fixed-point theorem and Arzelà–Ascoli compactness, and
the erratum counterexamples for Eqs. `eqn:dir-derivative` and `master_equation:finite_horizon`.
-/

public section

open Filter Function MeasureTheory Metric Real Set
open scoped BoundedContinuousFunction NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2602_13169

/-! ## 1. Analytical and Lipschitz Taylor Helpers -/

private theorem norm_sub_deriv_le_sq_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {a b L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'_lip : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ‖f' t₁ - f' t₂‖ ≤ L * |t₁ - t₂|)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    ‖f t₂ - f t₁ - (t₂ - t₁) • f' t₁‖ ≤ L * |t₂ - t₁| ^ 2 := by
  let S : Set ℝ := Icc a b ∩ closedBall t₁ |t₂ - t₁|
  have hS : Convex ℝ S := (convex_Icc a b).inter (convex_closedBall t₁ |t₂ - t₁|)
  have hg : ∀ s ∈ S, HasDerivWithinAt (fun s ↦ f s - s • f' t₁) (f' s - f' t₁) S s := fun s hs ↦
    ((hf s hs.1).mono inter_subset_left).sub (by simpa using (hasDerivWithinAt_id s S).smul_const _)
  have hbd : ∀ s ∈ S, ‖f' s - f' t₁‖ ≤ L * |t₂ - t₁| := fun s hs ↦ (hf'_lip s hs.1 t₁ ht₁).trans
    (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using mem_closedBall.mp hs.2) hL)
  have hmv := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbd
    ⟨ht₁, mem_closedBall_self (abs_nonneg _)⟩ ⟨ht₂, by simp [Real.dist_eq]⟩
  rw [show (f t₂ - t₂ • f' t₁) - (f t₁ - t₁ • f' t₁) = f t₂ - f t₁ - (t₂ - t₁) • f' t₁ by
    rw [sub_smul]; abel, Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by ring)

private theorem abs_ofLp_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    |v.ofLp x| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x

private theorem continuousOn_prod_of_lipschitz {d : ℕ} {T : ℝ} {f : ℝ → ProbSimplex d → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hf : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ η₁ η₂ : ProbSimplex d,
      |f t₁ η₁ - f t₂ η₂| ≤ C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖)) :
    ContinuousOn (fun p : ℝ × ProbSimplex d ↦ f p.1 p.2) (Icc 0 T ×ˢ univ) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₁, η₁⟩ ⟨ht₁, _⟩ ε hε
  refine ⟨ε / (2 * C), by positivity, fun ⟨t₂, η₂⟩ ⟨ht₂, _⟩ hd ↦ ?_⟩
  have h1 : |t₂ - t₁| < ε / (2 * C) := by
    simpa [Real.dist_eq] using (le_max_left (dist t₂ t₁) (dist η₂ η₁)).trans_lt hd
  have h2 : ‖(η₂ : EuclideanSpace ℝ (Fin d)) - η₁‖ < ε / (2 * C) := by
    simpa [Subtype.dist_eq, dist_eq_norm] using (le_max_right (dist t₂ t₁) (dist η₂ η₁)).trans_lt hd
  rw [Real.dist_eq]
  exact (hf t₂ ht₂ t₁ ht₁ η₂ η₁).trans_lt
    ((mul_lt_mul_of_pos_left (add_lt_add h1 h2) hC).trans_eq (by field_simp [hC.ne']; ring))

private theorem norm_hjbFieldOfMeasure_sub_le {d : ℕ} {M : FiniteStateMFG d}
    {L_H C_F : ℝ≥0} (hLH : ∀ x : Fin d, LipschitzWith L_H (M.hamiltonian x))
    (hCF : ∀ x : Fin d, LipschitzOnWith C_F (M.runningMeanFieldCost x) (probSimplexSet d))
    {μ₁ μ₂ : ℝ → EuclideanSpace ℝ (Fin d)} {s₁ s₂ : ℝ}
    (hμ₁ : μ₁ s₁ ∈ probSimplexSet d) (hμ₂ : μ₂ s₂ ∈ probSimplexSet d)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ‖hjbFieldOfMeasure M μ₁ s₁ u₁ - hjbFieldOfMeasure M μ₂ s₂ u₂‖ ≤
      2 * (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖ + Real.sqrt (d : ℝ) * (C_F : ℝ) * ‖μ₁ s₁ - μ₂ s₂‖ := by
  have hs : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  rw [show 2 * (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖ + Real.sqrt (d : ℝ) * (C_F : ℝ) * ‖μ₁ s₁ - μ₂ s₂‖ =
      Real.sqrt (d : ℝ) * ((L_H : ℝ) * (2 * Real.sqrt (d : ℝ) * ‖u₁ - u₂‖) +
        (C_F : ℝ) * ‖μ₁ s₁ - μ₂ s₂‖) by linear_combination 2 * (L_H : ℝ) * ‖u₁ - u₂‖ * hs.symm]
  refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
  have hdiff : (hjbFieldOfMeasure M μ₁ s₁ u₁ - hjbFieldOfMeasure M μ₂ s₂ u₂).ofLp x =
      (M.hamiltonian x (discreteGrad u₂ x) - M.hamiltonian x (discreteGrad u₁ x)) +
        (M.runningMeanFieldCost x (μ₂ s₂) - M.runningMeanFieldCost x (μ₁ s₁)) := by
    change -M.extHamiltonian x (μ₁ s₁) (discreteGrad u₁ x) -
      (-M.extHamiltonian x (μ₂ s₂) (discreteGrad u₂ x)) = _
    rw [FiniteStateMFG.extHamiltonian_def, FiniteStateMFG.extHamiltonian_def]; ring
  have hdg : ‖discreteGrad u₂ x - discreteGrad u₁ x‖ ≤ 2 * Real.sqrt (d : ℝ) * ‖u₁ - u₂‖ := by
    rw [← discreteGrad_sub, ← norm_sub_rev u₂ u₁]
    exact norm_discreteGrad_le (norm_nonneg _) (abs_ofLp_le_norm (u₂ - u₁)) x
  have hL : |M.hamiltonian x (discreteGrad u₂ x) - M.hamiltonian x (discreteGrad u₁ x)| ≤
      (L_H : ℝ) * ‖discreteGrad u₂ x - discreteGrad u₁ x‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using (hLH x).dist_le_mul _ _
  have h1 := hL.trans (mul_le_mul_of_nonneg_left hdg L_H.2)
  have h2 : |M.runningMeanFieldCost x (μ₂ s₂) - M.runningMeanFieldCost x (μ₁ s₁)| ≤
      (C_F : ℝ) * ‖μ₁ s₁ - μ₂ s₂‖ := by
    rw [← Real.dist_eq, dist_comm]
    simpa [dist_eq_norm] using (hCF x).dist_le_mul (μ₁ s₁) hμ₁ (μ₂ s₂) hμ₂
  rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem norm_eqKFP_sub_le {d : ℕ} {M : FiniteStateMFG d} {W R_A : ℝ}
    {L_γ : ℝ≥0} (hRA_nn : 0 ≤ R_A)
    (hRA : ∀ y : Fin d, ∀ a ∈ AdmissibleRateVec M.rateSet y, ‖a‖ ≤ R_A)
    (hγ : ∀ y p, IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector y p)
    (hLγ : ∀ y : Fin d,
      LipschitzOnWith L_γ (M.rateSelector y) (closedGradBox d W y ∩ gradSubspace y))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d)} {s₁ s₂ : ℝ} {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    (hμ₂ : μ₂ ∈ probSimplexSet d)
    (hbox₁ : ∀ y : Fin d, discreteGrad (u₁ s₁) y ∈ closedGradBox d W y ∩ gradSubspace y)
    (hbox₂ : ∀ y : Fin d, discreteGrad (u₂ s₂) y ∈ closedGradBox d W y ∩ gradSubspace y) :
    ‖kfpField (M.equilibriumControl u₁) s₁ μ₁ - kfpField (M.equilibriumControl u₂) s₂ μ₂‖ ≤
      (d : ℝ) * Real.sqrt (d : ℝ) * R_A * ‖μ₁ - μ₂‖ + 2 * (d : ℝ) * (L_γ : ℝ) * ‖u₁ s₁ - u₂ s₂‖
      := by
  have hs : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  rw [show (d : ℝ) * Real.sqrt (d : ℝ) * R_A * ‖μ₁ - μ₂‖ +
        2 * (d : ℝ) * (L_γ : ℝ) * ‖u₁ s₁ - u₂ s₂‖ = Real.sqrt (d : ℝ) * ((d : ℝ) * R_A *
        ‖μ₁ - μ₂‖ + (L_γ : ℝ) * (2 * Real.sqrt (d : ℝ) * ‖u₁ s₁ - u₂ s₂‖)) by
      linear_combination 2 * (L_γ : ℝ) * ‖u₁ s₁ - u₂ s₂‖ * hs.symm]
  refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
  rw [show (kfpField (M.equilibriumControl u₁) s₁ μ₁ -
      kfpField (M.equilibriumControl u₂) s₂ μ₂).ofLp x =
      ∑ y : Fin d, ((μ₁ - μ₂).ofLp y * (M.rateSelector y (discreteGrad (u₁ s₁) y)).ofLp x +
        μ₂.ofLp y * ((M.rateSelector y (discreteGrad (u₁ s₁) y)).ofLp x -
          (M.rateSelector y (discreteGrad (u₂ s₂) y)).ofLp x)) by
    simp only [PiLp.sub_apply, kfpField_ofLp, FiniteStateMFG.equilibriumControl_apply,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun y ↦ R_A * ‖μ₁ - μ₂‖
    + μ₂.ofLp y * ((L_γ : ℝ) * (2 * Real.sqrt (d : ℝ) * ‖u₁ s₁ - u₂ s₂‖))) fun y _ ↦
    (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul]; exact (mul_le_mul (abs_ofLp_le_norm (μ₁ - μ₂) y) ((abs_ofLp_le_norm _ x).trans
        (hRA y _ (hγ y _).1)) (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)) (by
      rw [abs_mul, abs_of_nonneg (hμ₂.1 y)]; refine mul_le_mul_of_nonneg_left ?_ (hμ₂.1 y)
      have h3 : ‖discreteGrad (u₁ s₁) y - discreteGrad (u₂ s₂) y‖ ≤
          2 * Real.sqrt (d : ℝ) * ‖u₁ s₁ - u₂ s₂‖ := by
        rw [← discreteGrad_sub]
        exact norm_discreteGrad_le (norm_nonneg _) (abs_ofLp_le_norm (u₁ s₁ - u₂ s₂)) y
      exact (abs_ofLp_le_norm (_ - _) x).trans (((hLγ y).norm_sub_le (hbox₁ y) (hbox₂ y)).trans
        (mul_le_mul_of_nonneg_left h3 L_γ.2))))).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, hμ₂.2, one_mul]; ring

/-! ## 2. Lemma E.1: `C^{1,1}` Regularity of `M.valueSol` -/

/-- Joint Lipschitz continuity of the HJB time derivative
`(t, η) ↦ hjbFieldOfMeasure M (M.measureSol η) t (M.valueSol η t)` on
`[0, M.horizon] × ProbSimplex d`. -/
theorem FiniteStateMFG.valueSol_timeDeriv_lipschitz {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ‖hjbFieldOfMeasure M (M.measureSol η₁) t₁ (M.valueSol η₁ t₁) -
          hjbFieldOfMeasure M (M.measureSol η₂) t₂ (M.valueSol η₂ t₂)‖ ≤
        C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) := by
  have hreg_c := hreg
  obtain ⟨hT_pos, hA_ne, hA_comp, _, hf_cont, _, hF_diff, _, ⟨L_F, hF_lip⟩, _, _, _, _⟩ := hreg_c
  obtain ⟨L_H, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  obtain ⟨C_F, hCF⟩ := exists_lipschitzOnWith_of_fderiv_compact_convex hF_diff ⟨L_F, hF_lip⟩
  obtain ⟨C_time, _, htime⟩ := M.exists_lipschitzOnWith_solOn_time hreg
  obtain ⟨C_stab, _, hstab⟩ := M.final_stability hreg
  let C : ℝ := (2 * (d : ℝ) * (L_H : ℝ) + Real.sqrt (d : ℝ) * (C_F : ℝ)) *
    max (C_time : ℝ) C_stab + 1
  refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η₁ η₂ ↦ ?_⟩
  have hsol₁ := M.isMFGSystemSolution_sol hreg η₁
  have hsol₂ := M.isMFGSystemSolution_sol hreg η₂
  have ht₀ : (0 : ℝ) ∈ Icc 0 M.horizon := ⟨le_rfl, hT_pos.le⟩
  have htri_max : ∀ a b c : EuclideanSpace ℝ (Fin d), ‖a - b‖ ≤ (C_time : ℝ) * |t₁ - t₂| →
      ‖b - c‖ ≤ C_stab * ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ → ‖a - c‖ ≤
        max (C_time : ℝ) C_stab * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) :=
    fun a b c h1 h2 ↦ by
      nlinarith [norm_sub_le_norm_sub_add_norm_sub a b c, h1, h2, le_max_left (C_time : ℝ) C_stab,
        le_max_right (C_time : ℝ) C_stab, abs_nonneg (t₁ - t₂),
        norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂)]
  have hu_diff := htri_max (M.valueSol η₁ t₁) (M.valueSol η₁ t₂) (M.valueSol η₂ t₂) (by
    have h := (htime 0 ht₀ η₁).1.norm_sub_le ht₁ ht₂; rw [Real.norm_eq_abs] at h; exact h)
    (hstab 0 ht₀ η₁ η₂ _ _ _ _ hsol₁ hsol₂ t₂ ht₂).1
  have hμ_diff := htri_max (M.measureSol η₁ t₁) (M.measureSol η₁ t₂) (M.measureSol η₂ t₂) (by
    have h := (htime 0 ht₀ η₁).2.norm_sub_le ht₁ ht₂; rw [Real.norm_eq_abs] at h; exact h)
    (hstab 0 ht₀ η₁ η₂ _ _ _ _ hsol₁ hsol₂ t₂ ht₂).2.1
  have hfield := norm_hjbFieldOfMeasure_sub_le hLH hCF (hsol₁.2.2.2.1 t₁ ht₁)
    (hsol₂.2.2.2.1 t₂ ht₂) (M.valueSol η₁ t₁) (M.valueSol η₂ t₂)
  dsimp [C]; nlinarith [hfield, mul_le_mul_of_nonneg_left hu_diff (by positivity :
      0 ≤ 2 * (d : ℝ) * (L_H : ℝ)), mul_le_mul_of_nonneg_left hμ_diff (by positivity :
      0 ≤ Real.sqrt (d : ℝ) * (C_F : ℝ)), abs_nonneg (t₁ - t₂),
    norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂)]

/-- **Lemma E.1**: under `IsRegularMFG M`, the
canonical flow `(t, η) ↦ M.valueSol η t` is `C^{1,1}` on `[0, M.horizon] × ProbSimplex d`, with
time derivative `hjbFieldOfMeasure M (M.measureSol η) t (M.valueSol η t)`, tangent spatial Fréchet
derivative `h ↦ M.linValueSolOn 0 η h t`, jointly Lipschitz derivatives, and joint quadratic
Taylor remainder. -/
theorem FiniteStateMFG.valueSol_c11_regularity {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    (∀ η : ProbSimplex d, ∀ t ∈ Icc 0 M.horizon, HasDerivWithinAt (M.valueSol η)
      (hjbFieldOfMeasure M (M.measureSol η) t (M.valueSol η t)) (Icc 0 M.horizon) t) ∧
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ‖hjbFieldOfMeasure M (M.measureSol η₁) t₁ (M.valueSol η₁ t₁) -
          hjbFieldOfMeasure M (M.measureSol η₂) t₂ (M.valueSol η₂ t₂)‖ ≤
        C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) ∧
      (∀ h : EuclideanSpace ℝ (Fin d),
        ‖M.linValueSolOn 0 η₁ h t₁ - M.linValueSolOn 0 η₂ h t₂‖ ≤
          C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) * ‖h‖) ∧
      ‖M.valueSol η₂ t₂ - M.valueSol η₁ t₁ -
          ((t₂ - t₁) • hjbFieldOfMeasure M (M.measureSol η₁) t₁ (M.valueSol η₁ t₁) +
            M.linValueSolOn 0 η₁ ((η₂ : EuclideanSpace ℝ (Fin d)) - η₁) t₁)‖ ≤
        C * (|t₂ - t₁| + ‖(η₂ : EuclideanSpace ℝ (Fin d)) - η₁‖) ^ 2 := by
  have ht₀ : (0 : ℝ) ∈ Icc 0 M.horizon := ⟨le_rfl, hreg.1.le⟩
  refine ⟨fun η t ht ↦ M.valueSolOn_hasDerivWithinAt hreg ht₀ η ht, ?_⟩
  obtain ⟨C_td, hCtd_pos, htd_lip⟩ := M.valueSol_timeDeriv_lipschitz hreg
  obtain ⟨C_quad, _, hquad⟩ := M.valueSolOn_measureSolOn_quadratic_remainder hreg
  obtain ⟨C_η, hCη_pos, hη_lip⟩ := M.linSolOn_lipschitz_eta hreg
  obtain ⟨C_tlin, hCt_pos, htlin⟩ := M.linSolOn_lipschitz_time hreg
  let C : ℝ := C_td + (C_tlin + C_η) + C_quad + 1
  refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η₁ η₂ ↦ ⟨(htd_lip t₁ ht₁ t₂ ht₂ η₁ η₂).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)), fun h ↦ ?_, ?_⟩⟩
  · have ha := (htlin 0 ht₀ η₁ h t₁ ht₁ t₂ ht₂).1
    have hb := (hη_lip 0 ht₀ η₁ η₂ h t₂ ht₂).1
    rw [norm_sub_rev, norm_sub_rev (η₂ : EuclideanSpace ℝ (Fin d))] at hb
    refine ((norm_sub_le_norm_sub_add_norm_sub _ (M.linValueSolOn 0 η₁ h t₂) _).trans
      (add_le_add ha hb)).trans (by
        rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        dsimp [C]; nlinarith [hCt_pos, hCη_pos, hCtd_pos, abs_nonneg (t₁ - t₂),
          norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂)])
  · let dt := t₂ - t₁; let dη : EuclideanSpace ℝ (Fin d) := (η₂ : EuclideanSpace ℝ (Fin d)) - η₁
    let td₁ := hjbFieldOfMeasure M (M.measureSol η₁) t₁ (M.valueSol η₁ t₁)
    let td₂ := hjbFieldOfMeasure M (M.measureSol η₂) t₁ (M.valueSol η₂ t₁)
    have hpiece1 : ‖M.valueSol η₂ t₂ - M.valueSol η₂ t₁ - dt • td₂‖ ≤ C_td * |dt| ^ 2 :=
      norm_sub_deriv_le_sq_of_lipschitzOnWith hCtd_pos.le (fun s hs ↦ M.valueSolOn_hasDerivWithinAt
        hreg ht₀ η₂ hs) (fun s₁ hs₁ s₂ hs₂ ↦ (htd_lip s₁ hs₁ s₂ hs₂ η₂ η₂).trans_eq
          (by rw [sub_self, norm_zero, add_zero])) ht₁ ht₂
    have hpiece2 : ‖dt • (td₂ - td₁)‖ ≤ C_td * |dt| * ‖dη‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (by
        simpa [td₂, td₁, dη] using htd_lip t₁ ht₁ t₁ ht₁ η₂ η₁) (abs_nonneg dt)).trans_eq (by ring)
    have htot := ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hpiece1 hpiece2) (hquad 0 ht₀ η₁ η₂ t₁ ht₁).1)
    rw [show M.valueSol η₂ t₂ - M.valueSol η₁ t₁ - (dt • td₁ + M.linValueSolOn 0 η₁ dη t₁) =
        (M.valueSol η₂ t₂ - M.valueSol η₂ t₁ - dt • td₂) + dt • (td₂ - td₁) +
          (M.valueSol η₂ t₁ - M.valueSol η₁ t₁ - M.linValueSolOn 0 η₁ dη t₁) by
      rw [smul_sub]; abel]
    refine htot.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : C_td ≤ C) (sq_nonneg |dt|),
      mul_nonneg (abs_nonneg dt) (norm_nonneg dη), hCtd_pos,
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : C_quad ≤ C) (sq_nonneg ‖dη‖),
      show C * (|dt| + ‖dη‖) ^ 2 = C * |dt| ^ 2 + 2 * C * |dt| * ‖dη‖ + C * ‖dη‖ ^ 2 by ring]

/-! ## 3. Proposition C.1: Directional Derivatives, Master Equation Regularity & PDE -/

/-- Zero-extension of a function on `ProbSimplex d` to `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def simplexExtend {d : ℕ} (φ : ProbSimplex d → ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h : ν ∈ probSimplexSet d then φ ⟨ν, h⟩ else 0

/-- Defining equality for `simplexExtend`. -/
theorem simplexExtend_def {d : ℕ} (φ : ProbSimplex d → ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    simplexExtend φ ν = @dite ℝ (ν ∈ probSimplexSet d) (Classical.propDecidable _)
      (fun h ↦ φ ⟨ν, h⟩) (fun _ ↦ 0) := rfl

/-- Evaluation of `simplexExtend φ` on `ν ∈ probSimplexSet d`. -/
@[simp, grind =] theorem simplexExtend_of_mem {d : ℕ} (φ : ProbSimplex d → ℝ)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ν ∈ probSimplexSet d) :
    simplexExtend φ ν = φ ⟨ν, hν⟩ := by
  classical
  dsimp [simplexExtend]; split_ifs; rfl

/-- Evaluation of `simplexExtend φ` at `η : ProbSimplex d`. -/
@[grind =] theorem simplexExtend_coe {d : ℕ} (φ : ProbSimplex d → ℝ) (η : ProbSimplex d) :
    simplexExtend φ (η : EuclideanSpace ℝ (Fin d)) = φ η := simplexExtend_of_mem φ η.2

/-- Simplex-tangent directional derivative of `φ : ProbSimplex d → ℝ` at `η` along the
mass-transfer direction `e_z - e_y` (increasing `z`, decreasing `y`). -/
@[expose] noncomputable def simplexDirDeriv {d : ℕ} (φ : ProbSimplex d → ℝ) (η : ProbSimplex d)
    (y z : Fin d) : ℝ := by
  classical
  exact limUnder (𝓝[>] (0 : ℝ)) fun h : ℝ ↦
    if hmem : (η : EuclideanSpace ℝ (Fin d)) + h • ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        basisSimplex y) ∈ probSimplexSet d then
      (φ ⟨(η : EuclideanSpace ℝ (Fin d)) + h • ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        basisSimplex y), hmem⟩ - φ η) / h else 0

/-- Defining equality for `simplexDirDeriv`. -/
theorem simplexDirDeriv_def {d : ℕ} (φ : ProbSimplex d → ℝ) (η : ProbSimplex d) (y z : Fin d) :
    simplexDirDeriv φ η y z = limUnder (𝓝[>] (0 : ℝ)) fun h : ℝ ↦ @dite ℝ ((η : EuclideanSpace ℝ
        (Fin d)) + h • ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y) ∈
        probSimplexSet d) (Classical.propDecidable _) (fun hmem ↦ (φ ⟨(η : EuclideanSpace ℝ
        (Fin d)) + h • ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y), hmem⟩ -
        φ η) / h) (fun _ ↦ 0) := rfl

/-- Paper's Eq. `eqn:dir-derivative` directional derivative of `φ : ProbSimplex d → ℝ` at `η`
along `e_y - e_z`. -/
@[expose] noncomputable def paperDirDeriv {d : ℕ} (φ : ProbSimplex d → ℝ) (η : ProbSimplex d)
    (y z : Fin d) : ℝ := simplexDirDeriv φ η z y

/-- Defining equality relating `paperDirDeriv` and `simplexDirDeriv`. -/
theorem paperDirDeriv_def {d : ℕ} (φ : ProbSimplex d → ℝ) (η : ProbSimplex d) (y z : Fin d) :
    paperDirDeriv φ η y z = simplexDirDeriv φ η z y := rfl

/-- Master-equation time derivative `∂_t U(t, x, η)` (`masterTimeDeriv M t x η`). -/
@[expose] noncomputable def masterTimeDeriv {d : ℕ} (M : FiniteStateMFG d) (t : ℝ) (x : Fin d)
    (η : ProbSimplex d) : ℝ :=
  -(M.extHamiltonian x (η : EuclideanSpace ℝ (Fin d)) (discreteGrad (M.valueSolOn t η t) x)) -
    ∑ y : Fin d, ∑ z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y *
      (M.rateSelector y (discreteGrad (M.valueSolOn t η t) y)).ofLp z *
      ((M.linValueSolOn t η ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        (basisSimplex y : EuclideanSpace ℝ (Fin d))) t).ofLp x)

/-- Defining equality for `masterTimeDeriv`. -/
theorem masterTimeDeriv_def {d : ℕ} (M : FiniteStateMFG d) (t : ℝ) (x : Fin d)
    (η : ProbSimplex d) :
    masterTimeDeriv M t x η = -(M.extHamiltonian x (η : EuclideanSpace ℝ (Fin d))
      (discreteGrad (M.valueSolOn t η t) x)) - ∑ y : Fin d, ∑ z : Fin d,
        (η : EuclideanSpace ℝ (Fin d)).ofLp y * (M.rateSelector y (discreteGrad
          (M.valueSolOn t η t) y)).ofLp z * ((M.linValueSolOn t η
            ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y) t).ofLp x) := rfl

/-- Simplex invariance along the mass-transfer direction `e_z - e_y` whenever `0 ≤ h ≤ η_y`. -/
theorem add_smul_basisSimplex_sub_mem_probSimplexSet {d : ℕ} (η : ProbSimplex d) (y z : Fin d)
    {h : ℝ} (hh0 : 0 ≤ h) (hhη : h ≤ (η : EuclideanSpace ℝ (Fin d)).ofLp y) :
    (η : EuclideanSpace ℝ (Fin d)) + h • ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        (basisSimplex y : EuclideanSpace ℝ (Fin d))) ∈ probSimplexSet d := by
  rw [mem_probSimplexSet_iff]; refine ⟨fun w ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisSimplex_ofLp]
    by_cases h1 : w = z <;> by_cases h2 : w = y
    · subst h2; simp only [h1, ↓reduceIte, sub_self, mul_zero, add_zero]; exact η.nonneg _
    · subst h1; simp only [h2, ↓reduceIte, sub_zero, mul_one]; exact add_nonneg (η.nonneg _) hh0
    · subst h2; simp only [h1, ↓reduceIte, zero_sub, mul_neg, mul_one]; linarith
    · simp only [h1, h2, ↓reduceIte, sub_self, mul_zero, add_zero]; exact η.nonneg _
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, η.sum_eq_one,
      (basisSimplex z).sum_eq_one, (basisSimplex y).sum_eq_one, sub_self, mul_zero, add_zero]

private theorem simplexDirDeriv_eq_of_hasFDerivWithinAt {d : ℕ} {φ : ProbSimplex d → ℝ}
    {η : ProbSimplex d} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hφ : HasFDerivWithinAt (simplexExtend φ) L (probSimplexSet d) η)
    {y z : Fin d} (hy : y = z ∨ 0 < (η : EuclideanSpace ℝ (Fin d)).ofLp y) :
    simplexDirDeriv φ η y z =
      L ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        (basisSimplex y : EuclideanSpace ℝ (Fin d))) := by
  classical
  let v : EuclideanSpace ℝ (Fin d) :=
    (basisSimplex z : EuclideanSpace ℝ (Fin d)) - (basisSimplex y : EuclideanSpace ℝ (Fin d))
  rcases hy with rfl | hy_pos
  · have hv0 : v = 0 := sub_self _
    have hfun : (fun h : ℝ ↦ if hmem : (η : EuclideanSpace ℝ (Fin d)) + h • v ∈
        probSimplexSet d then (φ ⟨(η : EuclideanSpace ℝ (Fin d)) + h • v, hmem⟩ - φ η) / h
        else 0) = fun _ ↦ 0 := funext fun h ↦ by
      have hm : (η : EuclideanSpace ℝ (Fin d)) + h • v ∈ probSimplexSet d := by simp [hv0]
      split_ifs; rw [show (⟨(η : EuclideanSpace ℝ (Fin d)) + h • v, hm⟩ : ProbSimplex d) = η from
        Subtype.ext (by simp [hv0]), sub_self, zero_div]
    rw [simplexDirDeriv_def]; change limUnder (𝓝[>] (0 : ℝ)) _ = L v
    rw [hfun, hv0, map_zero]; exact tendsto_const_nhds.limUnder_eq
  · let g : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ (η : EuclideanSpace ℝ (Fin d)) + h • v
    have hg_maps : MapsTo g (Icc 0 ((η : EuclideanSpace ℝ (Fin d)).ofLp y)) (probSimplexSet d) :=
      fun h hh ↦ add_smul_basisSimplex_sub_mem_probSimplexSet η y z hh.1 hh.2
    have hg_deriv : HasDerivWithinAt g v (Icc 0 ((η : EuclideanSpace ℝ (Fin d)).ofLp y)) 0 :=
      (((hasDerivAt_const (0 : ℝ) (η : EuclideanSpace ℝ (Fin d))).add ((hasDerivAt_id'
        (0 : ℝ)).smul_const v)).congr_deriv (by simp)).hasDerivWithinAt
    have hcomp := (show HasFDerivWithinAt (simplexExtend φ) L (probSimplexSet d) (g 0) by
      simpa [g] using hφ).comp_hasDerivWithinAt 0 hg_deriv hg_maps
    have hsl : Tendsto (fun h : ℝ ↦ (simplexExtend φ (g h) - simplexExtend φ η) / h)
        (𝓝[>] 0) (𝓝 (L v)) := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hcomp.mono Ioo_subset_Icc_self)
      have h0_nmem : (0 : ℝ) ∉ Ioo 0 ((η : EuclideanSpace ℝ (Fin d)).ofLp y) := fun h0 ↦ h0.1.false
      rw [Set.sdiff_singleton_eq_self h0_nmem, nhdsWithin_Ioo_eq_nhdsGT hy_pos] at hs
      exact hs.congr fun h ↦ by simp [slope_def_field, g]
    have hev : (fun h : ℝ ↦ (simplexExtend φ (g h) - simplexExtend φ η) / h) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ if hmem : (η : EuclideanSpace ℝ (Fin d)) + h • v ∈ probSimplexSet d then
          (φ ⟨(η : EuclideanSpace ℝ (Fin d)) + h • v, hmem⟩ - φ η) / h else 0 := by
      filter_upwards [Ioo_mem_nhdsGT hy_pos] with h hh
      have hm : g h ∈ probSimplexSet d := hg_maps ⟨hh.1.le, hh.2.le⟩
      split_ifs with hmem'
      · change (simplexExtend φ (g h) - simplexExtend φ (η : EuclideanSpace ℝ (Fin d))) / h = _
        rw [simplexExtend_of_mem φ hmem', simplexExtend_coe]
      · exact absurd hm hmem'
    rw [simplexDirDeriv_def]; exact (hsl.congr' hev).limUnder_eq

private theorem valueSolOn_diag_lipschitz {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ‖M.valueSolOn t₁ η₁ t₁ - M.valueSolOn t₂ η₂ t₂‖ ≤
        C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) := by
  obtain ⟨C_time, _, htime⟩ := M.exists_lipschitzOnWith_solOn_time hreg
  obtain ⟨C_stab, hCs_pos, hstab⟩ := M.final_stability hreg
  let C_t : ℝ := C_stab * (C_time : ℝ) + (C_time : ℝ); let C : ℝ := C_t + C_stab + 1
  have haux : ∀ a ∈ Icc 0 M.horizon, ∀ b ∈ Icc 0 M.horizon, a ≤ b → ∀ η : ProbSimplex d,
      ‖M.valueSolOn a η a - M.valueSolOn b η b‖ ≤ C_t * |a - b| := fun a ha b hb hab η ↦ by
    obtain ⟨hμ, hu_eq, _, _⟩ := M.masterField_consistency hreg ha ⟨hab, hb.2⟩ η
    let η_b : ProbSimplex d := ⟨M.measureSolOn a η b, hμ⟩
    have h1 : ‖M.valueSolOn a η a - M.valueSolOn a η b‖ ≤ (C_time : ℝ) * |a - b| := by
      simpa [Real.norm_eq_abs] using (htime a ha η).1.norm_sub_le ⟨le_rfl, ha.2⟩ ⟨hab, hb.2⟩
    have h2 : ‖M.measureSolOn a η b - η‖ ≤ (C_time : ℝ) * |a - b| := by
      have hm := (htime a ha η).2.norm_sub_le ⟨hab, hb.2⟩ ⟨le_rfl, ha.2⟩
      rwa [(M.isMFGSystemSolutionOn_sol hreg ha η).2.2.2.2.1, Real.norm_eq_abs, abs_sub_comm] at hm
    have hs := (hstab b hb η_b η _ _ _ _ (M.isMFGSystemSolutionOn_sol hreg hb η_b)
      (M.isMFGSystemSolutionOn_sol hreg hb η) b ⟨le_rfl, hb.2⟩).1
    rw [hu_eq ⟨le_rfl, hb.2⟩] at hs
    exact (norm_sub_le_norm_sub_add_norm_sub _ (M.valueSolOn a η b) _).trans ((add_le_add h1
      (hs.trans (mul_le_mul_of_nonneg_left h2 hCs_pos.le))).trans_eq (by dsimp [C_t]; ring))
  refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η₁ η₂ ↦ ?_⟩
  have hfix_t := (hstab t₁ ht₁ η₁ η₂ _ _ _ _ (M.isMFGSystemSolutionOn_sol hreg ht₁ η₁)
    (M.isMFGSystemSolutionOn_sol hreg ht₁ η₂) t₁ ⟨le_rfl, ht₁.2⟩).1
  have hfix_η : ‖M.valueSolOn t₁ η₂ t₁ - M.valueSolOn t₂ η₂ t₂‖ ≤ C_t * |t₁ - t₂| := by
    rcases le_total t₁ t₂ with hle | hle
    · exact haux t₁ ht₁ t₂ ht₂ hle η₂
    · rw [norm_sub_rev, abs_sub_comm]; exact haux t₂ ht₂ t₁ ht₁ hle η₂
  have htri := (norm_sub_le_norm_sub_add_norm_sub _ (M.valueSolOn t₁ η₂ t₁) _).trans
    (add_le_add hfix_t hfix_η)
  dsimp [C]; nlinarith [htri, show 0 ≤ C_t by dsimp [C_t]; positivity, hCs_pos.le,
    abs_nonneg (t₁ - t₂), norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂)]

private theorem linValueSolOn_diag_lipschitz {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ h : EuclideanSpace ℝ (Fin d), ‖M.linValueSolOn t₁ η₁ h t₁ - M.linValueSolOn t₂ η₂ h t₂‖ ≤
        C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) * ‖h‖ := by
  obtain ⟨C_η, hCη_pos, hη_lip⟩ := M.linSolOn_lipschitz_eta hreg
  obtain ⟨C_t₀, hCt₀_pos, ht₀_lip⟩ := M.linSolOn_lipschitz_initTime hreg
  let C : ℝ := C_η + C_t₀ + 1; refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η₁ η₂ h ↦ ?_⟩
  have h1 := (hη_lip t₁ ht₁ η₁ η₂ h t₁ ⟨le_rfl, ht₁.2⟩).1
  rw [norm_sub_rev, norm_sub_rev (η₂ : EuclideanSpace ℝ (Fin d))] at h1
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (M.linValueSolOn t₁ η₂ h t₁) _).trans
    (add_le_add h1 (ht₀_lip t₂ ht₂ t₁ ht₁ η₂ h).2)).trans (by
      rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      dsimp [C]; nlinarith [hCη_pos, hCt₀_pos, abs_nonneg (t₁ - t₂),
        norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂)])

private noncomputable def masterSpatialCLM {d : ℕ} (M : FiniteStateMFG d) [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (x : Fin d)
    (η : ProbSimplex d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (M.linValueSolOn t₀ η h t₀).ofLp x,
      map_add' := fun h₁ h₂ ↦ by rw [(M.linSolOn_add hreg ht₀ η h₁ h₂ ⟨le_rfl, ht₀.2⟩).1]; rfl
      map_smul' := fun c h ↦ by rw [(M.linSolOn_smul hreg ht₀ η c h ⟨le_rfl, ht₀.2⟩).1]; rfl }
    (M.norm_linSolOn_le hreg).choose fun h ↦ (abs_ofLp_le_norm _ x).trans
      ((M.norm_linSolOn_le hreg).choose_spec.2 t₀ ht₀ η h t₀ ⟨le_rfl, ht₀.2⟩).1

private theorem masterSpatialCLM_apply {d : ℕ} (M : FiniteStateMFG d) [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (x : Fin d)
    (η : ProbSimplex d) (h : EuclideanSpace ℝ (Fin d)) :
    masterSpatialCLM M hreg ht₀ x η h = (M.linValueSolOn t₀ η h t₀).ofLp x := rfl

private theorem masterField_hasFDerivWithinAt {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (x : Fin d)
    (η : ProbSimplex d) :
    HasFDerivWithinAt (simplexExtend (M.masterField t₀ x))
      (masterSpatialCLM M hreg ht₀ x η) (probSimplexSet d) η := by
  obtain ⟨C_quad, _, hquad⟩ := M.valueSolOn_measureSolOn_quadratic_remainder hreg
  rw [hasFDerivWithinAt_iff_tendsto]
  have htend : Tendsto (fun ν : EuclideanSpace ℝ (Fin d) ↦ C_quad * ‖ν - η‖)
      (𝓝[probSimplexSet d] η) (𝓝 0) := by
    simpa [sub_self, mul_zero] using (tendsto_const_nhds (x := C_quad)).mul
      (((continuousWithinAt_id (x := (η : EuclideanSpace ℝ (Fin d))) (s := probSimplexSet d)
        ).tendsto.sub (tendsto_const_nhds (x := (η : EuclideanSpace ℝ (Fin d))))).norm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [simplexExtend_of_mem _ hν, simplexExtend_coe, FiniteStateMFG.masterField_def,
    FiniteStateMFG.masterField_def, masterSpatialCLM_apply]
  have hcoord : ‖(M.valueSolOn t₀ ⟨ν, hν⟩ t₀).ofLp x - (M.valueSolOn t₀ η t₀).ofLp x -
      (M.linValueSolOn t₀ η (ν - η) t₀).ofLp x‖ ≤ C_quad * ‖ν - η‖ ^ 2 := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      (abs_ofLp_le_norm _ x).trans (hquad t₀ ht₀ η ⟨ν, hν⟩ t₀ ⟨le_rfl, ht₀.2⟩).1
  by_cases h0 : ‖ν - (η : EuclideanSpace ℝ (Fin d))‖ = 0
  · simp [h0]
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact (mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hpos.le)).trans_eq (by
      field_simp [hpos.ne'])

private theorem linValueSolOn_finset_sum {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    M.linValueSolOn t₀ η (∑ i ∈ s, f i) t = ∑ i ∈ s, M.linValueSolOn t₀ η (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (M.linSolOn_zero hreg ht₀ η ht).1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (M.linSolOn_add hreg ht₀ η _ _ ht).1, ih]

private theorem kfpField_eq_sum_basis_sub {d : ℕ} {M : FiniteStateMFG d}
    (hγ : ∀ y p, IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector y p)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (η : ProbSimplex d) :
    kfpField (M.equilibriumControl u) t (η : EuclideanSpace ℝ (Fin d)) =
      ∑ y : Fin d, ∑ z : Fin d, ((η : EuclideanSpace ℝ (Fin d)).ofLp y *
          (M.rateSelector y (discreteGrad (u t) y)).ofLp z) •
        ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - (basisSimplex y : EuclideanSpace ℝ (Fin d)))
      := by
  ext w; simp only [kfpField_ofLp, FiniteStateMFG.equilibriumControl_apply, ofLp_finset_sum,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisSimplex_ofLp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; set r := M.rateSelector y (discreteGrad (u t) y)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y * r.ofLp z *
      (if w = z then (1 : ℝ) else 0) = (η : EuclideanSpace ℝ (Fin d)).ofLp y * r.ofLp w := by
    simp [mul_ite]
  rw [h1, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ y (discreteGrad (u t) y)).1]; simp

private theorem masterTimeDeriv_eq_hjb_sub_linKFP {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (x : Fin d)
    (η : ProbSimplex d) :
    masterTimeDeriv M t₀ x η =
      (hjbFieldOfMeasure M (M.measureSolOn t₀ η) t₀ (M.valueSolOn t₀ η t₀)).ofLp x -
        (M.linValueSolOn t₀ η (kfpField (M.equilibriumControl (M.valueSolOn t₀ η)) t₀
          (M.measureSolOn t₀ η t₀)) t₀).ofLp x := by
  have hμ0 : M.measureSolOn t₀ η t₀ = (η : EuclideanSpace ℝ (Fin d)) :=
    (M.isMFGSystemSolutionOn_sol hreg ht₀ η).2.2.2.2.1
  have hlin : (M.linValueSolOn t₀ η (kfpField (M.equilibriumControl (M.valueSolOn t₀ η)) t₀
        (M.measureSolOn t₀ η t₀)) t₀).ofLp x = ∑ y : Fin d, ∑ z : Fin d,
      (η : EuclideanSpace ℝ (Fin d)).ofLp y * (M.rateSelector y (discreteGrad (M.valueSolOn t₀ η t₀)
        y)).ofLp z * ((M.linValueSolOn t₀ η ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        (basisSimplex y : EuclideanSpace ℝ (Fin d))) t₀).ofLp x) := by
    rw [hμ0, kfpField_eq_sum_basis_sub hreg.2.2.2.2.2.1 _ t₀ η,
      linValueSolOn_finset_sum hreg ht₀ η Finset.univ _ ⟨le_rfl, ht₀.2⟩, ofLp_finset_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [linValueSolOn_finset_sum hreg ht₀ η Finset.univ _ ⟨le_rfl, ht₀.2⟩, ofLp_finset_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [(M.linSolOn_smul hreg ht₀ η _ _ ⟨le_rfl, ht₀.2⟩).1, PiLp.smul_apply, smul_eq_mul]
  rw [masterTimeDeriv_def, hlin]
  change _ = -M.extHamiltonian x (M.measureSolOn t₀ η t₀)
    (discreteGrad (M.valueSolOn t₀ η t₀) x) - _
  rw [hμ0]

private theorem norm_hjb_solOn_sub_le {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ K > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d,
      ∀ s₁ ∈ Icc t₀ M.horizon, ∀ s₂ ∈ Icc t₀ M.horizon,
        ‖hjbFieldOfMeasure M (M.measureSolOn t₀ η) s₁ (M.valueSolOn t₀ η s₁) -
            hjbFieldOfMeasure M (M.measureSolOn t₀ η) s₂ (M.valueSolOn t₀ η s₂)‖ ≤
          K * |s₁ - s₂| := by
  have hreg_c := hreg
  obtain ⟨_, hA_ne, hA_comp, _, hf_cont, _, hF_diff, _, ⟨L_F, hF_lip⟩, _, _, _, _⟩ := hreg_c
  obtain ⟨L_H, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  obtain ⟨C_F, hCF⟩ := exists_lipschitzOnWith_of_fderiv_compact_convex hF_diff ⟨L_F, hF_lip⟩
  obtain ⟨C_time, _, htime⟩ := M.exists_lipschitzOnWith_solOn_time hreg
  let K : ℝ := (2 * (d : ℝ) * (L_H : ℝ) + Real.sqrt (d : ℝ) * (C_F : ℝ)) * (C_time : ℝ) + 1
  refine ⟨K, by positivity, fun t₀ ht₀ η s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  have h1 := (htime t₀ ht₀ η).1.norm_sub_le hs₁ hs₂; rw [Real.norm_eq_abs] at h1
  have h2 := (htime t₀ ht₀ η).2.norm_sub_le hs₁ hs₂; rw [Real.norm_eq_abs] at h2
  have hf := norm_hjbFieldOfMeasure_sub_le hLH hCF (hsol.2.2.2.1 s₁ hs₁) (hsol.2.2.2.1 s₂ hs₂)
    (M.valueSolOn t₀ η s₁) (M.valueSolOn t₀ η s₂)
  dsimp [K]; nlinarith [hf, abs_nonneg (s₁ - s₂),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (d : ℝ) * (L_H : ℝ)),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.sqrt (d : ℝ) * (C_F : ℝ))]

private theorem norm_eqKFP_solOn_sub_le {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ K > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d,
      ∀ s₁ ∈ Icc t₀ M.horizon, ∀ s₂ ∈ Icc t₀ M.horizon,
        ‖kfpField (M.equilibriumControl (M.valueSolOn t₀ η)) s₁ (M.measureSolOn t₀ η s₁) -
            kfpField (M.equilibriumControl (M.valueSolOn t₀ η)) s₂ (M.measureSolOn t₀ η s₂)‖ ≤
          K * |s₁ - s₂| := by
  obtain ⟨_, _, _, R_A, _, _, _, _, _, _, L_γ, _, _, _, hRA_nn, _, _, _, _, hbox, hRA, hLγ,
    _, _, _, _, _, _, _, _, _⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨C_time, _, htime⟩ := M.exists_lipschitzOnWith_solOn_time hreg
  let K : ℝ := ((d : ℝ) * Real.sqrt (d : ℝ) * R_A + 2 * (d : ℝ) * (L_γ : ℝ)) * (C_time : ℝ) + 1
  refine ⟨K, by positivity, fun t₀ ht₀ η s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  have h1 := (htime t₀ ht₀ η).1.norm_sub_le hs₁ hs₂; rw [Real.norm_eq_abs] at h1
  have h2 := (htime t₀ ht₀ η).2.norm_sub_le hs₁ hs₂; rw [Real.norm_eq_abs] at h2
  have hf := norm_eqKFP_sub_le (μ₁ := M.measureSolOn t₀ η s₁) hRA_nn hRA hreg.2.2.2.2.2.1 hLγ
    (hsol.2.2.2.1 s₂ hs₂) (hbox t₀ ht₀ η s₁ hs₁) (hbox t₀ ht₀ η s₂ hs₂)
  dsimp [K]; nlinarith [hf, abs_nonneg (s₁ - s₂),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (d : ℝ) * Real.sqrt (d : ℝ) * R_A),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (d : ℝ) * (L_γ : ℝ))]

private theorem masterTimeDeriv_lipschitz {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ x : Fin d,
        |masterTimeDeriv M t₁ x η₁ - masterTimeDeriv M t₂ x η₂| ≤
          C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) := by
  have hreg_c := hreg
  obtain ⟨_, hA_ne, hA_comp, _, hf_cont, hγ, hF_diff, _, ⟨L_F, hF_lip⟩, _, _, _, _⟩ := hreg_c
  obtain ⟨L_H, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  obtain ⟨C_F, hCF⟩ := exists_lipschitzOnWith_of_fderiv_compact_convex hF_diff ⟨L_F, hF_lip⟩
  obtain ⟨_, _, _, R_A, _, _, _, _, _, _, L_γ, _, _, _, hRA_nn, _, _, _, _, hbox, hRA, hLγ,
    _, _, _, _, _, _, _, _, _⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨C_diag, _, hdiag⟩ := valueSolOn_diag_lipschitz hreg
  obtain ⟨C_ldiag, _, hldiag⟩ := linValueSolOn_diag_lipschitz hreg
  obtain ⟨C_lin, hClin_pos, hClin⟩ := M.norm_linSolOn_le hreg
  let K_H : ℝ := 2 * (d : ℝ) * (L_H : ℝ) * C_diag + Real.sqrt (d : ℝ) * (C_F : ℝ)
  let B_lin : ℝ := 2 * C_lin
  let K_term : ℝ :=
    R_A * B_lin + 2 * Real.sqrt (d : ℝ) * (L_γ : ℝ) * C_diag * B_lin + 2 * R_A * C_ldiag
  let C : ℝ := K_H + (d : ℝ) * (d : ℝ) * K_term + 1
  refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η₁ η₂ x ↦ ?_⟩
  let Δ : ℝ := |t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖
  have hΔ_nn : 0 ≤ Δ := by positivity
  let u₁ := M.valueSolOn t₁ η₁ t₁; let u₂ := M.valueSolOn t₂ η₂ t₂
  have hH_diff : |(-M.extHamiltonian x η₁ (discreteGrad u₁ x)) -
      (-M.extHamiltonian x η₂ (discreteGrad u₂ x))| ≤ K_H * Δ := by
    have hf := norm_hjbFieldOfMeasure_sub_le (μ₁ := fun _ ↦ (η₁ : EuclideanSpace ℝ (Fin d)))
      (μ₂ := fun _ ↦ (η₂ : EuclideanSpace ℝ (Fin d))) (s₁ := t₁) (s₂ := t₂) hLH hCF η₁.2 η₂.2 u₁ u₂
    have hηd : ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ ≤ Δ := by
      dsimp [Δ]; linarith [abs_nonneg (t₁ - t₂)]
    exact ((abs_ofLp_le_norm _ x).trans (hf.trans (add_le_add (mul_le_mul_of_nonneg_left
      (hdiag t₁ ht₁ t₂ ht₂ η₁ η₂) (by positivity)) (mul_le_mul_of_nonneg_left hηd
      (by positivity))))).trans_eq (by dsimp [K_H, Δ]; ring)
  let T : ℝ → ProbSimplex d → EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ := fun t η u y z ↦
    (η : EuclideanSpace ℝ (Fin d)).ofLp y * (M.rateSelector y (discreteGrad u y)).ofLp z *
      (M.linValueSolOn t η ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y) t).ofLp x
  have hinner : ∀ y z : Fin d, |T t₁ η₁ u₁ y z - T t₂ η₂ u₂ y z| ≤ K_term * Δ := fun y z ↦ by
    let v : EuclideanSpace ℝ (Fin d) := (basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y
    have hv_norm : ‖v‖ ≤ 2 := (norm_sub_le _ _).trans
      (by linarith [(basisSimplex z).norm_le_one, (basisSimplex y).norm_le_one])
    let a₁ := (η₁ : EuclideanSpace ℝ (Fin d)).ofLp y
    let a₂ := (η₂ : EuclideanSpace ℝ (Fin d)).ofLp y
    let b₁ := (M.rateSelector y (discreteGrad u₁ y)).ofLp z
    let b₂ := (M.rateSelector y (discreteGrad u₂ y)).ofLp z
    let c₁ := (M.linValueSolOn t₁ η₁ v t₁).ofLp x; let c₂ := (M.linValueSolOn t₂ η₂ v t₂).ofLp x
    have ha_diff : |a₁ - a₂| ≤ Δ := (abs_ofLp_le_norm ((η₁ : EuclideanSpace ℝ (Fin d)) -
      (η₂ : EuclideanSpace ℝ (Fin d))) y).trans (by dsimp [Δ]; linarith [abs_nonneg (t₁ - t₂)])
    have ha₂_bd : |a₂| ≤ 1 := by rw [abs_of_nonneg (η₂.nonneg y)]; exact η₂.le_one y
    have hb_bd : ∀ u, |(M.rateSelector y (discreteGrad u y)).ofLp z| ≤ R_A :=
      fun u ↦ (abs_ofLp_le_norm _ z).trans (hRA y _ (hγ y _).1)
    have h3 : ‖discreteGrad u₁ y - discreteGrad u₂ y‖ ≤ 2 * Real.sqrt (d : ℝ) * (C_diag * Δ) := by
      rw [← discreteGrad_sub]; exact (norm_discreteGrad_le (norm_nonneg _) (abs_ofLp_le_norm
        (u₁ - u₂)) y).trans (mul_le_mul_of_nonneg_left (hdiag t₁ ht₁ t₂ ht₂ η₁ η₂) (by positivity))
    have hb_diff : |b₁ - b₂| ≤ 2 * Real.sqrt (d : ℝ) * (L_γ : ℝ) * C_diag * Δ :=
      ((abs_ofLp_le_norm (_ - _) z).trans (((hLγ y).norm_sub_le (hbox t₁ ht₁ η₁ t₁ ⟨le_rfl,
        ht₁.2⟩ y) (hbox t₂ ht₂ η₂ t₂ ⟨le_rfl, ht₂.2⟩ y)).trans
        (mul_le_mul_of_nonneg_left h3 L_γ.2))).trans_eq (by ring)
    have hc₁_bd : |c₁| ≤ B_lin := (abs_ofLp_le_norm _ x).trans (((hClin t₁ ht₁ η₁ v t₁
      ⟨le_rfl, ht₁.2⟩).1).trans ((mul_le_mul_of_nonneg_left hv_norm hClin_pos.le).trans_eq
        (by dsimp [B_lin]; ring)))
    have hc_diff : |c₁ - c₂| ≤ 2 * C_ldiag * Δ := ((abs_ofLp_le_norm (_ - _) x).trans
      ((hldiag t₁ ht₁ t₂ ht₂ η₁ η₂ v).trans (mul_le_mul_of_nonneg_left hv_norm
        (by positivity)))).trans_eq (by dsimp [Δ]; ring)
    have hp1 : |(a₁ - a₂) * b₁ * c₁| ≤ R_A * B_lin * Δ := by
      simp_rw [abs_mul]; exact (mul_le_mul (mul_le_mul ha_diff (hb_bd u₁) (abs_nonneg _) hΔ_nn)
        hc₁_bd (abs_nonneg _) (mul_nonneg hΔ_nn hRA_nn)).trans_eq (by ring)
    have hp2 : |a₂ * (b₁ - b₂) * c₁| ≤ 2 * Real.sqrt (d : ℝ) * (L_γ : ℝ) * C_diag * B_lin * Δ := by
      simp_rw [abs_mul]; exact (mul_le_mul (mul_le_mul ha₂_bd hb_diff (abs_nonneg _) zero_le_one)
        hc₁_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp3 : |a₂ * b₂ * (c₁ - c₂)| ≤ 2 * R_A * C_ldiag * Δ := by
      simp_rw [abs_mul]; exact (mul_le_mul (mul_le_mul ha₂_bd (hb_bd u₂) (abs_nonneg _)
        zero_le_one) hc_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    change |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤ K_term * Δ
    rw [show a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      (a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁ + a₂ * b₂ * (c₁ - c₂) by ring]
    linarith only [abs_add_le ((a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁) (a₂ * b₂ * (c₁ - c₂)),
      abs_add_le ((a₁ - a₂) * b₁ * c₁) (a₂ * (b₁ - b₂) * c₁), hp1, hp2, hp3, show K_term * Δ =
        R_A * B_lin * Δ + 2 * Real.sqrt (d : ℝ) * (L_γ : ℝ) * C_diag * B_lin * Δ +
          2 * R_A * C_ldiag * Δ by dsimp [K_term]; ring]
  have hsum_diff : |∑ y : Fin d, ∑ z : Fin d, T t₁ η₁ u₁ y z -
      ∑ y : Fin d, ∑ z : Fin d, T t₂ η₂ u₂ y z| ≤ (d : ℝ) * (d : ℝ) * K_term * Δ := by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (d : ℝ) * (K_term * Δ)) fun _ _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ K_term * Δ)
          fun _ _ ↦ hinner _ _).trans_eq (by simp [nsmul_eq_mul]))).trans_eq
      (by simp [nsmul_eq_mul]; ring))
  rw [show masterTimeDeriv M t₁ x η₁ - masterTimeDeriv M t₂ x η₂ =
      ((-M.extHamiltonian x η₁ (discreteGrad u₁ x)) - (-M.extHamiltonian x η₂ (discreteGrad u₂ x)))
      - (∑ y : Fin d, ∑ z : Fin d, T t₁ η₁ u₁ y z - ∑ y : Fin d, ∑ z : Fin d, T t₂ η₂ u₂ y z) by
    rw [masterTimeDeriv_def, masterTimeDeriv_def]; ring]
  exact ((abs_sub _ _).trans (add_le_add hH_diff hsum_diff)).trans (by dsimp [C]; nlinarith [hΔ_nn])

private theorem masterField_time_quadratic_remainder {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d, ∀ x : Fin d,
      |M.masterField t₂ x η - M.masterField t₁ x η - (t₂ - t₁) * masterTimeDeriv M t₁ x η| ≤
        C * |t₂ - t₁| ^ 2 := by
  obtain ⟨C_time, _, htime⟩ := M.exists_lipschitzOnWith_solOn_time hreg
  obtain ⟨C_quad, _, hquad⟩ := M.valueSolOn_measureSolOn_quadratic_remainder hreg
  obtain ⟨C_ldiag, hCl_pos, hldiag⟩ := linValueSolOn_diag_lipschitz hreg
  obtain ⟨C_lin, hClin_pos, hClin⟩ := M.norm_linSolOn_le hreg
  obtain ⟨K_hjb, hKh_pos, hKhjb⟩ := norm_hjb_solOn_sub_le hreg
  obtain ⟨K_kfp, hKk_pos, hKkfp⟩ := norm_eqKFP_solOn_sub_le hreg
  obtain ⟨C_mtd, _, hmtd⟩ := masterTimeDeriv_lipschitz hreg
  let C_fwd : ℝ := C_quad * (C_time : ℝ) ^ 2 + C_ldiag * (1 + (C_time : ℝ)) * (C_time : ℝ) +
    C_lin * K_kfp + K_hjb
  let C : ℝ := C_fwd + C_mtd + 1
  have hfwd : ∀ a ∈ Icc 0 M.horizon, ∀ b ∈ Icc 0 M.horizon, a ≤ b → ∀ η : ProbSimplex d,
      ∀ x : Fin d, |M.masterField b x η - M.masterField a x η -
        (b - a) * masterTimeDeriv M a x η| ≤ C_fwd * |b - a| ^ 2 := fun a ha b hb hab η x ↦ by
    have ha_in : a ∈ Icc a M.horizon := ⟨le_rfl, ha.2⟩
    have hb_in : b ∈ Icc a M.horizon := ⟨hab, hb.2⟩
    obtain ⟨hμb, _, _, hcons⟩ := M.masterField_consistency hreg ha hb_in η
    let η_b : ProbSimplex d := ⟨M.measureSolOn a η b, hμb⟩
    let u := M.valueSolOn a η; let μ := M.measureSolOn a η
    have hμa : μ a = (η : EuclideanSpace ℝ (Fin d)) :=
      (M.isMFGSystemSolutionOn_sol hreg ha η).2.2.2.2.1
    have hμ_diff : ‖(η : EuclideanSpace ℝ (Fin d)) - μ b‖ ≤ (C_time : ℝ) * |b - a| := by
      have hm := (htime a ha η).2.norm_sub_le ha_in hb_in
      rwa [show M.measureSolOn a η a = (η : EuclideanSpace ℝ (Fin d)) from hμa, Real.norm_eq_abs,
        abs_sub_comm] at hm
    let rem : EuclideanSpace ℝ (Fin d) :=
      (η : EuclideanSpace ℝ (Fin d)) - μ b + (b - a) • kfpField (M.equilibriumControl u) a (μ a)
    let T1 := (M.valueSolOn b η b - M.valueSolOn b η_b b -
      M.linValueSolOn b η_b ((η : EuclideanSpace ℝ (Fin d)) - μ b) b).ofLp x
    let T2 := (M.linValueSolOn b η_b ((η : EuclideanSpace ℝ (Fin d)) - μ b) b -
      M.linValueSolOn a η ((η : EuclideanSpace ℝ (Fin d)) - μ b) a).ofLp x
    let T3 := (M.linValueSolOn a η rem a).ofLp x
    let T4 := (u b - u a - (b - a) • hjbFieldOfMeasure M μ a (u a)).ofLp x
    have hT1 : |T1| ≤ C_quad * (C_time : ℝ) ^ 2 * |b - a| ^ 2 := ((abs_ofLp_le_norm _ x).trans
      (hquad b hb η_b η b ⟨le_rfl, hb.2⟩).1).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (norm_nonneg _) hμ_diff 2) (by positivity)).trans_eq (by ring))
    have hT2 : |T2| ≤ C_ldiag * (1 + (C_time : ℝ)) * (C_time : ℝ) * |b - a| ^ 2 := by
      have h2 := hldiag b hb a ha η_b η ((η : EuclideanSpace ℝ (Fin d)) - μ b)
      rw [abs_sub_comm b a, norm_sub_rev (η_b : EuclideanSpace ℝ (Fin d))] at h2
      have hsum : |a - b| + ‖(η : EuclideanSpace ℝ (Fin d)) - (η_b : EuclideanSpace ℝ (Fin d))‖ ≤
          (1 + (C_time : ℝ)) * |b - a| := by
        rw [abs_sub_comm a b]; nlinarith [hμ_diff, abs_nonneg (b - a)]
      exact ((abs_ofLp_le_norm _ x).trans (h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum
        hCl_pos.le) hμ_diff (norm_nonneg _) (by positivity)))).trans_eq (by ring)
    have hT3 : |T3| ≤ C_lin * K_kfp * |b - a| ^ 2 := by
      have hk := norm_sub_deriv_le_sq_of_lipschitzOnWith hKk_pos.le (fun s hs ↦
        M.measureSolOn_hasDerivWithinAt hreg ha η hs) (fun s₁ hs₁ s₂ hs₂ ↦
          hKkfp a ha η s₁ hs₁ s₂ hs₂) ha_in hb_in
      have h2 : ‖M.linValueSolOn a η rem a‖ ≤ C_lin * ‖μ b - μ a - (b - a) • kfpField
          (M.equilibriumControl u) a (μ a)‖ := by simpa only [show rem = -(μ b - μ a - (b - a) •
          kfpField (M.equilibriumControl u) a (μ a)) from by dsimp [rem]; rw [hμa]; abel,
          norm_neg] using (hClin a ha η rem a ha_in).1
      exact ((abs_ofLp_le_norm _ x).trans (h2.trans
        (mul_le_mul_of_nonneg_left hk hClin_pos.le))).trans_eq (by ring)
    have hT4 : |T4| ≤ K_hjb * |b - a| ^ 2 := (abs_ofLp_le_norm _ x).trans
      (norm_sub_deriv_le_sq_of_lipschitzOnWith hKh_pos.le (fun s hs ↦ M.valueSolOn_hasDerivWithinAt
        hreg ha η hs) (fun s₁ hs₁ s₂ hs₂ ↦ hKhjb a ha η s₁ hs₁ s₂ hs₂) ha_in hb_in)
    have hid : M.masterField b x η - M.masterField a x η - (b - a) * masterTimeDeriv M a x η =
        T1 + T2 + T3 + T4 := by
      have hlin_split : T3 = (M.linValueSolOn a η ((η : EuclideanSpace ℝ (Fin d)) - μ b) a).ofLp x
          + (b - a) * (M.linValueSolOn a η (kfpField (M.equilibriumControl u) a (μ a)) a).ofLp x
          := by dsimp [T3, rem]; rw [(M.linSolOn_add hreg ha η _ _ ha_in).1,
            (M.linSolOn_smul hreg ha η _ _ ha_in).1]; simp [PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]
      have hm_b : (M.valueSolOn b η_b b).ofLp x = (u b).ofLp x := hcons x
      dsimp [T1, T2, T4, u]; simp only [sub_add_sub_cancel]
      rw [hm_b, ← FiniteStateMFG.masterField_def, ← FiniteStateMFG.masterField_def, hlin_split,
        masterTimeDeriv_eq_hjb_sub_linKFP hreg ha x η]; ring
    rw [hid]; linarith only [abs_add_le (T1 + T2 + T3) T4, abs_add_le (T1 + T2) T3,
      abs_add_le T1 T2, hT1, hT2, hT3, hT4, show C_fwd * |b - a| ^ 2 = C_quad * (C_time : ℝ) ^ 2
        * |b - a| ^ 2 + C_ldiag * (1 + (C_time : ℝ)) * (C_time : ℝ) * |b - a| ^ 2 +
        C_lin * K_kfp * |b - a| ^ 2 + K_hjb * |b - a| ^ 2 by dsimp [C_fwd]; ring]
  refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η x ↦ ?_⟩
  rcases le_total t₁ t₂ with hle | hle
  · exact (hfwd t₁ ht₁ t₂ ht₂ hle η x).trans (by dsimp [C]; nlinarith [sq_nonneg |t₂ - t₁|])
  · have hback := hfwd t₂ ht₂ t₁ ht₁ hle η x; rw [abs_sub_comm t₁ t₂] at hback
    have hml := hmtd t₂ ht₂ t₁ ht₁ η η x; rw [sub_self, norm_zero, add_zero] at hml
    rw [show M.masterField t₂ x η - M.masterField t₁ x η - (t₂ - t₁) * masterTimeDeriv M t₁ x η =
        -(M.masterField t₁ x η - M.masterField t₂ x η - (t₁ - t₂) * masterTimeDeriv M t₂ x η) +
          (t₂ - t₁) * (masterTimeDeriv M t₂ x η - masterTimeDeriv M t₁ x η) by ring]
    have h2 : |(t₂ - t₁) * (masterTimeDeriv M t₂ x η - masterTimeDeriv M t₁ x η)| ≤
        C_mtd * |t₂ - t₁| ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hml (abs_nonneg _)).trans_eq
        (by rw [abs_sub_comm t₂ t₁]; ring)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_neg _).le.trans hback) h2)).trans
      (by dsimp [C]; nlinarith [sq_nonneg |t₂ - t₁|])

/-- **Proposition C.1 (`C^{1,1}` regularity of `M.masterField`)**: under `IsRegularMFG M`, the
master field `M.masterField` admits two-sided time derivative `masterTimeDeriv M t₀ x η` on
`Icc 0 M.horizon`, simplex-tangent Fréchet derivative `h ↦ (M.linValueSolOn t₀ η h t₀).ofLp x`,
jointly Lipschitz derivatives in `(t, η)`, and the joint quadratic Taylor remainder. -/
theorem FiniteStateMFG.masterField_c11_regularity {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    (∀ t₀ ∈ Icc 0 M.horizon, ∀ x : Fin d, ∀ η : ProbSimplex d,
      HasDerivWithinAt (fun t ↦ M.masterField t x η) (masterTimeDeriv M t₀ x η)
        (Icc 0 M.horizon) t₀ ∧
      ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        (∀ h, L h = (M.linValueSolOn t₀ η h t₀).ofLp x) ∧
        HasFDerivWithinAt (simplexExtend (M.masterField t₀ x)) L (probSimplexSet d) η) ∧
    ∃ C > 0, ∀ t₁ ∈ Icc 0 M.horizon, ∀ t₂ ∈ Icc 0 M.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ x : Fin d,
        |masterTimeDeriv M t₁ x η₁ - masterTimeDeriv M t₂ x η₂| ≤
          C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) ∧
        (∀ h : EuclideanSpace ℝ (Fin d),
          |(M.linValueSolOn t₁ η₁ h t₁).ofLp x - (M.linValueSolOn t₂ η₂ h t₂).ofLp x| ≤
            C * (|t₁ - t₂| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖) * ‖h‖) ∧
        |M.masterField t₂ x η₂ - M.masterField t₁ x η₁ -
            ((t₂ - t₁) * masterTimeDeriv M t₁ x η₁ +
              (M.linValueSolOn t₁ η₁ ((η₂ : EuclideanSpace ℝ (Fin d)) - η₁) t₁).ofLp x)| ≤
          C * (|t₂ - t₁| + ‖(η₂ : EuclideanSpace ℝ (Fin d)) - η₁‖) ^ 2 := by
  obtain ⟨C_t, hCt_pos, htime_q⟩ := masterField_time_quadratic_remainder hreg
  obtain ⟨C_mtd, hCmtd_pos, hmtd⟩ := masterTimeDeriv_lipschitz hreg
  obtain ⟨C_ldiag, _, hldiag⟩ := linValueSolOn_diag_lipschitz hreg
  obtain ⟨C_quad, _, hquad⟩ := M.valueSolOn_measureSolOn_quadratic_remainder hreg
  refine ⟨fun t₀ ht₀ x η ↦ ⟨?_, masterSpatialCLM M hreg ht₀ x η,
    fun _ ↦ rfl, masterField_hasFDerivWithinAt hreg ht₀ x η⟩, ?_⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have hlim_abs : Tendsto (fun s : ℝ ↦ C_t * |s - t₀|)
        (𝓝[Icc 0 M.horizon \ {t₀}] t₀) (𝓝 0) := by
      simpa [sub_self, abs_zero, mul_zero] using (tendsto_const_nhds (x := C_t)).mul
        (((continuousWithinAt_id (x := t₀) (s := Icc 0 M.horizon \ {t₀})).tendsto.sub
          (tendsto_const_nhds (x := t₀))).abs)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_abs
    filter_upwards [self_mem_nhdsWithin] with s ⟨hs_mem, hs_ne⟩
    have hsub : s - t₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    rw [Real.norm_eq_abs, slope_def_field, show (M.masterField s x η - M.masterField t₀ x η) /
        (s - t₀) - masterTimeDeriv M t₀ x η = (M.masterField s x η - M.masterField t₀ x η -
          (s - t₀) * masterTimeDeriv M t₀ x η) / (s - t₀) by field_simp [hsub], abs_div]
    exact (div_le_div_of_nonneg_right (htime_q t₀ ht₀ s hs_mem η x) (abs_nonneg _)).trans_eq
      (by have ha : |s - t₀| ≠ 0 := abs_ne_zero.mpr hsub; field_simp [ha])
  · let C : ℝ := C_mtd + C_ldiag + C_t + C_quad + 1
    refine ⟨C, by positivity, fun t₁ ht₁ t₂ ht₂ η₁ η₂ x ↦ ⟨(hmtd t₁ ht₁ t₂ ht₂ η₁ η₂ x).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)), fun h ↦
      ((abs_ofLp_le_norm (_ - _) x).trans (hldiag t₁ ht₁ t₂ ht₂ η₁ η₂ h)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
          (by positivity)) (norm_nonneg h)), ?_⟩⟩
    let dt := t₂ - t₁; let dη := (η₂ : EuclideanSpace ℝ (Fin d)) - η₁
    have hp2 : |dt * (masterTimeDeriv M t₁ x η₂ - masterTimeDeriv M t₁ x η₁)| ≤
        C_mtd * |dt| * ‖dη‖ := by
      have hm := hmtd t₁ ht₁ t₁ ht₁ η₂ η₁ x; rw [sub_self, abs_zero, zero_add] at hm
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hm (abs_nonneg dt)).trans_eq (by ring)
    have hp3 : |M.masterField t₁ x η₂ - M.masterField t₁ x η₁ -
        (M.linValueSolOn t₁ η₁ dη t₁).ofLp x| ≤ C_quad * ‖dη‖ ^ 2 := by
      simpa [FiniteStateMFG.masterField_def, PiLp.sub_apply] using
        (abs_ofLp_le_norm _ x).trans (hquad t₁ ht₁ η₁ η₂ t₁ ⟨le_rfl, ht₁.2⟩).1
    have htot := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (htime_q t₁ ht₁ t₂ ht₂ η₂ x) hp2) hp3)
    rw [show M.masterField t₂ x η₂ - M.masterField t₁ x η₁ - (dt * masterTimeDeriv M t₁ x η₁ +
        (M.linValueSolOn t₁ η₁ dη t₁).ofLp x) =
        (M.masterField t₂ x η₂ - M.masterField t₁ x η₂ - dt * masterTimeDeriv M t₁ x η₂) +
        dt * (masterTimeDeriv M t₁ x η₂ - masterTimeDeriv M t₁ x η₁) + (M.masterField t₁ x η₂ -
          M.masterField t₁ x η₁ - (M.linValueSolOn t₁ η₁ dη t₁).ofLp x) by ring]
    refine htot.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : C_t ≤ C) (sq_nonneg |dt|),
      mul_nonneg (abs_nonneg dt) (norm_nonneg dη), (by dsimp [C]; linarith : C_mtd ≤ C),
      hCmtd_pos,
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : C_quad ≤ C) (sq_nonneg ‖dη‖),
      show C * (|dt| + ‖dη‖) ^ 2 = C * |dt| ^ 2 + 2 * C * |dt| * ‖dη‖ + C * ‖dη‖ ^ 2 by ring]

/-- Directional derivative identity for `M.masterField` along the simplex-tangent direction
`e_z - e_y` whenever `y = z` or `0 < η.ofLp y`. -/
theorem FiniteStateMFG.simplexDirDeriv_masterField {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (x : Fin d)
    (η : ProbSimplex d) {y z : Fin d}
    (hy : y = z ∨ 0 < (η : EuclideanSpace ℝ (Fin d)).ofLp y) :
    simplexDirDeriv (M.masterField t₀ x) η y z =
      (M.linValueSolOn t₀ η ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
        (basisSimplex y : EuclideanSpace ℝ (Fin d))) t₀).ofLp x :=
  (simplexDirDeriv_eq_of_hasFDerivWithinAt
    (masterField_hasFDerivWithinAt hreg ht₀ x η) hy).trans (masterSpatialCLM_apply M hreg ht₀ x η _)

/-- Classical solution to the finite-state MFG Master Equation on `[0, M.horizon) × Fin d ×
ProbSimplex d`: `V` is continuous in `(t, η)` on `[0, M.horizon] × ProbSimplex d`, matches
`M.terminalCost` at `M.horizon`, admits a continuous time derivative `V_t` and a simplex-tangent
Fréchet derivative on `[0, M.horizon)`, and satisfies the Master Equation PDE on `[0, M.horizon)`.
-/
@[expose] def IsMasterEquationSolution {d : ℕ} (M : FiniteStateMFG d)
    (V : ℝ → Fin d → ProbSimplex d → ℝ) : Prop :=
  (∀ x : Fin d, ContinuousOn (fun p : ℝ × ProbSimplex d ↦ V p.1 x p.2)
    (Icc 0 M.horizon ×ˢ univ)) ∧
  (∀ x : Fin d, ∀ η : ProbSimplex d, V M.horizon x η = M.terminalCost x η) ∧
  ∃ V_t : ℝ → Fin d → ProbSimplex d → ℝ,
    (∀ x : Fin d, ContinuousOn (fun p : ℝ × ProbSimplex d ↦ V_t p.1 x p.2)
      (Ico 0 M.horizon ×ˢ univ)) ∧
    ∀ t ∈ Ico 0 M.horizon, ∀ x : Fin d, ∀ η : ProbSimplex d,
      HasDerivWithinAt (fun s ↦ V s x η) (V_t t x η) (Ico 0 M.horizon) t ∧
      (∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        HasFDerivWithinAt (simplexExtend (V t x)) L (probSimplexSet d) η) ∧
      V_t t x η + ∑ y : Fin d, ∑ z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y *
          (M.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦ V t w η)) y)).ofLp z *
          simplexDirDeriv (V t x) η y z + M.extHamiltonian x (η : EuclideanSpace ℝ (Fin d))
          (discreteGrad (WithLp.toLp 2 (fun w ↦ V t w η)) x) = 0

/-- Defining equality for `IsMasterEquationSolution`. -/
theorem isMasterEquationSolution_def {d : ℕ} (M : FiniteStateMFG d)
    (V : ℝ → Fin d → ProbSimplex d → ℝ) :
    IsMasterEquationSolution M V =
      ((∀ x : Fin d, ContinuousOn (fun p : ℝ × ProbSimplex d ↦ V p.1 x p.2)
        (Icc 0 M.horizon ×ˢ univ)) ∧
      (∀ x : Fin d, ∀ η : ProbSimplex d, V M.horizon x η = M.terminalCost x η) ∧
      ∃ V_t : ℝ → Fin d → ProbSimplex d → ℝ,
        (∀ x : Fin d, ContinuousOn (fun p : ℝ × ProbSimplex d ↦ V_t p.1 x p.2)
          (Ico 0 M.horizon ×ˢ univ)) ∧
        ∀ t ∈ Ico 0 M.horizon, ∀ x : Fin d, ∀ η : ProbSimplex d,
          HasDerivWithinAt (fun s ↦ V s x η) (V_t t x η) (Ico 0 M.horizon) t ∧
          (∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
            HasFDerivWithinAt (simplexExtend (V t x)) L (probSimplexSet d) η) ∧
          V_t t x η + ∑ y : Fin d, ∑ z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y *
              (M.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦ V t w η)) y)).ofLp z *
              simplexDirDeriv (V t x) η y z + M.extHamiltonian x (η : EuclideanSpace ℝ (Fin d))
              (discreteGrad (WithLp.toLp 2 (fun w ↦ V t w η)) x) = 0) := rfl

/-- **Proposition C.1 (Master Equation PDE satisfaction)**: under `IsRegularMFG M`,
`M.masterField` satisfies the terminal condition `M.masterField M.horizon x η = M.terminalCost x η`,
the Master Equation PDE on `[0, M.horizon] × Fin d × ProbSimplex d` with `simplexDirDeriv`,
and hence `IsMasterEquationSolution M M.masterField`. -/
theorem FiniteStateMFG.masterField_satisfies_masterEquation {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) :
    (∀ x : Fin d, ∀ η : ProbSimplex d, M.masterField M.horizon x η = M.terminalCost x η) ∧
    (∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d, ∀ η : ProbSimplex d,
      masterTimeDeriv M t x η +
        ∑ y : Fin d, ∑ z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y *
          (M.rateSelector y
            (discreteGrad (WithLp.toLp 2 (fun w ↦ M.masterField t w η)) y)).ofLp z *
          simplexDirDeriv (M.masterField t x) η y z +
        M.extHamiltonian x (η : EuclideanSpace ℝ (Fin d))
          (discreteGrad (WithLp.toLp 2 (fun w ↦ M.masterField t w η)) x) = 0) ∧
    IsMasterEquationSolution M M.masterField := by
  have hterm : ∀ x : Fin d, ∀ η : ProbSimplex d,
      M.masterField M.horizon x η = M.terminalCost x η := fun x η ↦ by
    have hsol := M.isMFGSystemSolutionOn_sol hreg ⟨hreg.1.le, le_rfl⟩ η
    rw [FiniteStateMFG.masterField_def, hsol.2.2.2.2.2.1 x, hsol.2.2.2.2.1]
  have hpde : ∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d, ∀ η : ProbSimplex d,
      masterTimeDeriv M t x η + ∑ y : Fin d, ∑ z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y *
          (M.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦
            M.masterField t w η)) y)).ofLp z * simplexDirDeriv (M.masterField t x) η y z +
        M.extHamiltonian x (η : EuclideanSpace ℝ (Fin d))
          (discreteGrad (WithLp.toLp 2 (fun w ↦ M.masterField t w η)) x) = 0 := fun t ht x η ↦ by
    rw [show WithLp.toLp 2 (fun w ↦ M.masterField t w η) = M.valueSolOn t η t from by ext; rfl]
    simp_rw [show ∀ y z : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp y *
        (M.rateSelector y (discreteGrad (M.valueSolOn t η t) y)).ofLp z *
        simplexDirDeriv (M.masterField t x) η y z = (η : EuclideanSpace ℝ (Fin d)).ofLp y *
        (M.rateSelector y (discreteGrad (M.valueSolOn t η t) y)).ofLp z * (M.linValueSolOn t η
          ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y) t).ofLp x from fun y z ↦
      by by_cases hy0 : (η : EuclideanSpace ℝ (Fin d)).ofLp y = 0
         · simp [hy0]
         · rw [M.simplexDirDeriv_masterField hreg ht x η
             (Or.inr (lt_of_le_of_ne (η.nonneg y) (Ne.symm hy0)))]]
    rw [masterTimeDeriv_def]; ring
  obtain ⟨C_d, hCd_pos, hCd⟩ := valueSolOn_diag_lipschitz hreg
  obtain ⟨C_m, hCm_pos, hCm⟩ := masterTimeDeriv_lipschitz hreg
  refine ⟨hterm, hpde, fun x ↦ continuousOn_prod_of_lipschitz hCd_pos fun t₁ ht₁ t₂ ht₂ η₁ η₂ ↦ by
      simpa [FiniteStateMFG.masterField_def, PiLp.sub_apply] using (abs_ofLp_le_norm
        (M.valueSolOn t₁ η₁ t₁ - M.valueSolOn t₂ η₂ t₂) x).trans (hCd t₁ ht₁ t₂ ht₂ η₁ η₂),
    hterm, masterTimeDeriv M, fun x ↦ (continuousOn_prod_of_lipschitz hCm_pos fun t₁ ht₁ t₂ ht₂
      η₁ η₂ ↦ hCm t₁ ht₁ t₂ ht₂ η₁ η₂ x).mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl),
    fun t ht x η ↦ let hc := (M.masterField_c11_regularity hreg).1 t (Ico_subset_Icc_self ht) x η
      ⟨hc.1.mono Ico_subset_Icc_self, ⟨hc.2.choose, hc.2.choose_spec.2⟩,
        hpde t (Ico_subset_Icc_self ht) x η⟩⟩

private theorem masterEquation_chainRule {d : ℕ} {V V_t : ℝ → Fin d → ProbSimplex d → ℝ}
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {x : Fin d}
    (hVt_cont : ContinuousOn (fun p : ℝ × ProbSimplex d ↦ V_t p.1 x p.2) (Ico 0 T ×ˢ univ))
    (hVt_deriv : ∀ t ∈ Ico 0 T, ∀ η : ProbSimplex d,
      HasDerivWithinAt (fun s ↦ V s x η) (V_t t x η) (Ico 0 T) t)
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} (hμ_simp : ∀ r ∈ Icc t₀ T, μ r ∈ probSimplexSet d)
    {s : ℝ} (hs : s ∈ Ico t₀ T) {μ' : EuclideanSpace ℝ (Fin d)}
    (hμ_deriv : HasDerivWithinAt μ μ' (Icc t₀ T) s) {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hVf : HasFDerivWithinAt (simplexExtend (V s x)) L (probSimplexSet d) (μ s)) :
    HasDerivWithinAt (fun r ↦ simplexExtend (V r x) (μ r))
      (V_t s x ⟨μ s, hμ_simp s (Ico_subset_Icc_self hs)⟩ + L μ') (Icc t₀ T) s := by
  let η_s : ProbSimplex d := ⟨μ s, hμ_simp s (Ico_subset_Icc_self hs)⟩
  let F : ℝ → ℝ := fun r ↦ simplexExtend (V r x) (μ r) - simplexExtend (V s x) (μ r)
  have h1 : HasDerivWithinAt F (V_t s x η_s) (Icc t₀ T) s := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousOn_iff.mp hVt_cont (s, η_s)
      ⟨Ico_subset_Ico_left ht₀ hs, mem_univ _⟩ (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hμδ⟩ := Metric.continuousWithinAt_iff.mp hμ_deriv.continuousWithinAt δ hδ
    refine ⟨min (min δ δ₁) (T - s), lt_min (lt_min hδ hδ₁) (sub_pos.mpr hs.2),
      fun r ⟨hr, hne⟩ hdr ↦ ?_⟩
    have hr_lt : r < T := by
      have : |r - s| < T - s := by simpa [Real.dist_eq] using hdr.trans_le (min_le_right _ _)
      linarith [le_abs_self (r - s)]
    let η_r : ProbSimplex d := ⟨μ r, hμ_simp r hr⟩; let J : Set ℝ := Ico 0 T ∩ closedBall s |r - s|
    have hJ : Convex ℝ J := (convex_Ico 0 T).inter (convex_closedBall s |r - s|)
    let g : ℝ → ℝ := fun τ ↦ V τ x η_r - τ * V_t s x η_s
    have hg' : ∀ τ ∈ J, HasDerivWithinAt g (V_t τ x η_r - V_t s x η_s) J τ := fun τ hτ ↦
      ((hVt_deriv τ hτ.1 η_r).mono inter_subset_left).sub
        (by simpa using (hasDerivWithinAt_id τ J).mul_const (V_t s x η_s))
    have hbd' : ∀ τ ∈ J, ‖V_t τ x η_r - V_t s x η_s‖ ≤ ε / 2 := fun τ hτ ↦ by
      simpa [Real.dist_eq, Real.norm_eq_abs] using (hVδ (τ, η_r) ⟨hτ.1, mem_univ _⟩ (max_lt
        ((mem_closedBall.mp hτ.2).trans_lt (by
          simpa [Real.dist_eq] using hdr.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
        (by simpa [η_r, η_s, Subtype.dist_eq] using
          hμδ hr (hdr.trans_le ((min_le_left _ _).trans (min_le_right _ _)))))).le
    have hmv := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hg' hbd'
      ⟨Ico_subset_Ico_left ht₀ hs, mem_closedBall_self (abs_nonneg _)⟩
      ⟨Ico_subset_Ico_left ht₀ ⟨hr.1, hr_lt⟩, by simp [Real.dist_eq]⟩
    have hne_s : r - s ≠ 0 := sub_ne_zero.mpr hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    rw [Real.dist_eq, slope_def_field, show F s = 0 from sub_self _, sub_zero,
      show F r / (r - s) - V_t s x η_s = (F r - (r - s) * V_t s x η_s) / (r - s) by
        field_simp [hne_s], abs_div, show F r - (r - s) * V_t s x η_s = g r - g s by
        dsimp [g, F]; rw [simplexExtend_of_mem _ (hμ_simp r hr),
          simplexExtend_of_mem _ (hμ_simp r hr)]; ring]
    exact ((div_le_iff₀ (abs_pos.mpr hne_s)).mpr hmv).trans_lt (half_lt_self hε)
  exact (h1.add (hVf.comp_hasDerivWithinAt s hμ_deriv hμ_simp)).congr
    (fun r _ ↦ by dsimp [F]; ring) (by dsimp [F]; ring)

/-- **Proposition C.1 (Uniqueness of classical Master Equation solutions)**: under
`IsRegularMFG M`, any `V : ℝ → Fin d → ProbSimplex d → ℝ` satisfying
`IsMasterEquationSolution M V` agrees with `M.masterField` on `[0, M.horizon] × Fin d ×
ProbSimplex d`. -/
theorem FiniteStateMFG.eq_masterField_of_isMasterEquationSolution {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) {V : ℝ → Fin d → ProbSimplex d → ℝ}
    (hV : IsMasterEquationSolution M V) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (x : Fin d)
    (η : ProbSimplex d) :
    V t₀ x η = M.masterField t₀ x η := by
  classical
  obtain ⟨hV_cont, hV_T, V_t, hVt_cont, hV_pde⟩ := hV
  rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt
  · have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
    rw [hV_T x η, FiniteStateMFG.masterField_def, hsol.2.2.2.2.2.1 x, hsol.2.2.2.2.1]
  · have ht₀_le : t₀ ≤ M.horizon := ht₀_lt.le; have hreg_c := hreg
    obtain ⟨_, ⟨r₀, hr₀⟩, hA_comp, hA_nonneg, hf_cont, hγ, hF_diff, _, _, _, _, _, _⟩ := hreg_c
    obtain ⟨R_A, hRA_nn, hRA⟩ :=
      exists_norm_bound_admissibleRateVec (d := d) M.rateSet ⟨r₀, hr₀⟩ hA_comp
    obtain ⟨_, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M ⟨r₀, hr₀⟩ hA_comp hf_cont
    have hγ_cont : ∀ y : Fin d, Continuous (M.rateSelector y) :=
      fun y ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont y) (hγ y)
    let C_KFP : ℝ≥0 := (Real.sqrt (d : ℝ) * R_A).toNNReal
    have := isCompact_iff_compactSpace.mp (isCompact_Icc (a := t₀) (b := M.horizon))
    have := isCompact_iff_compactSpace.mp (isCompact_probSimplexSet d)
    let K_μ : Set C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) :=
      {f | (∀ t : Icc t₀ M.horizon, f t ∈ probSimplexSet d) ∧ LipschitzWith C_KFP f}
    let αOf : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun f t y z ↦ if hf : ∀ s : Icc t₀ M.horizon, f s ∈ probSimplexSet d then
        (M.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦
          V t w ⟨IccExtend ht₀_le f t, hf (projIcc t₀ M.horizon ht₀_le t)⟩)) y)).ofLp z
      else (constRateVec y r₀).ofLp z
    have hα_on : ∀ f (hf : ∀ s : Icc t₀ M.horizon, f s ∈ probSimplexSet d) (t : ℝ) (y z : Fin d),
        αOf f t y z = (M.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦
          V t w ⟨IccExtend ht₀_le f t, hf _⟩)) y)).ofLp z := fun f hf t y z ↦ by
      dsimp only [αOf]; split_ifs; rfl
    have hα_cont : ∀ f (hf : ∀ s : Icc t₀ M.horizon, f s ∈ probSimplexSet d),
        ContinuousOn (αOf f) (Icc t₀ M.horizon) := fun f hf ↦
      continuousOn_pi.2 fun y ↦ continuousOn_pi.2 fun z ↦
        ((EuclideanSpace.proj z).continuous.comp_continuousOn ((hγ_cont y).comp_continuousOn
          ((continuous_discreteGrad y).comp_continuousOn ((EuclideanSpace.equiv
            (Fin d) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.2 fun w ↦
              (hV_cont w).comp (continuous_id.prodMk
                (f.continuous.Icc_extend'.subtype_mk _)).continuousOn fun t ht ↦
                  ⟨Icc_subset_Icc_left ht₀.1 ht, mem_univ _⟩))))).congr
          fun t _ ↦ hα_on f hf t y z
    have hα_const : ∀ f, ¬ (∀ s : Icc t₀ M.horizon, f s ∈ probSimplexSet d) →
        αOf f = fun _ y z ↦ (constRateVec y r₀).ofLp z := fun f hf ↦ by
      ext; dsimp only [αOf]; split_ifs; rfl
    have hα_adm : ∀ f, IsAdmissibleControl M.rateSet t₀ M.horizon (αOf f) := fun f ↦ by
      by_cases hf : ∀ s : Icc t₀ M.horizon, f s ∈ probSimplexSet d
      · refine isAdmissibleControl_of_continuousOn (hα_cont f hf) fun t _ y ↦ ?_
        rw [show WithLp.toLp 2 (αOf f t y) = M.rateSelector y (discreteGrad (WithLp.toLp 2
          (fun w ↦ V t w ⟨IccExtend ht₀_le f t, hf _⟩)) y) from by ext z; exact hα_on f hf t y z]
        exact (hγ y _).1
      · rw [hα_const f hf]; exact isAdmissibleControl_of_continuousOn
          (continuousOn_pi.2 fun _ ↦ continuousOn_pi.2 fun _ ↦ continuousOn_const)
          fun _ _ y ↦ by simpa using constRateVec_mem_admissibleRateVec y hr₀
    let νOf := fun f ↦ stateLawFrom t₀ M.horizon η (αOf f)
    have hνOf_law : ∀ f, IsStateLawFrom t₀ M.horizon η (αOf f) (νOf f) :=
      fun f ↦ isStateLawFrom_stateLawFrom ht₀_le hA_nonneg hA_comp.bddAbove η (hα_adm f)
    have hνOf_deriv : ∀ f, ∀ s ∈ Icc t₀ M.horizon, ∀ z : Fin d,
        HasDerivWithinAt (fun r ↦ (νOf f r).ofLp z) (∑ y : Fin d, (νOf f s).ofLp y * αOf f s y z)
          (Icc t₀ M.horizon) s := fun f s hs z ↦ by
      have hαc : ContinuousOn (αOf f) (Icc t₀ M.horizon) := by
        by_cases hf : ∀ r : Icc t₀ M.horizon, f r ∈ probSimplexSet d
        · exact hα_cont f hf
        · rw [hα_const f hf]
          exact continuousOn_pi.2 fun _ ↦ continuousOn_pi.2 fun _ ↦ continuousOn_const
      exact stateLawFrom_hasDerivWithinAt ht₀_le hA_nonneg η hαc (hα_adm f).2 hs z
    have hνOf_lip : ∀ f, LipschitzOnWith C_KFP (νOf f) (Icc t₀ M.horizon) := fun f ↦
      (convex_Icc t₀ M.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t ↦ kfpField (αOf f) t (νOf f t)) (fun t ht ↦
          hasDerivWithinAt_of_coord_hasDerivWithinAt _ fun z ↦ by
            simpa only [kfpField_ofLp] using hνOf_deriv f t ht z) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        refine norm_le_sqrt_mul_of_abs_ofLp_le hRA_nn fun z ↦ ?_
        rw [kfpField_ofLp]; have hν_sim := (hνOf_law f).2.2.1 t ht
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun y ↦
          (νOf f t).ofLp y * R_A) fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (hν_sim.1 y)]
          exact mul_le_mul_of_nonneg_left ((abs_ofLp_le_norm (WithLp.toLp 2 (αOf f t y)) z).trans
            (hRA y _ ((hα_adm f).2 t ht y))) (hν_sim.1 y)).trans_eq
          (by rw [← Finset.sum_mul, hν_sim.2, one_mul]))
    let Φ_fp : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) →
        C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) := fun f ↦
      ⟨fun t ↦ νOf f t.1, continuousOn_iff_continuous_domRestrict.mp (hνOf_law f).1⟩
    have hΦ_maps : MapsTo Φ_fp K_μ K_μ := fun f _ ↦ ⟨fun t ↦ (hνOf_law f).2.2.1 t.1 t.2,
      LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ (hνOf_lip f).dist_le_mul t₁.1 t₁.2 t₂.1 t₂.2⟩
    have hΦ_cont : ContinuousOn Φ_fp K_μ := by
      have hG_cont : ∀ y z : Fin d, Continuous (fun p : (Icc t₀ M.horizon) × ProbSimplex d ↦
          (M.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦ V p.1.1 w p.2)) y)).ofLp z) :=
        fun y z ↦ (EuclideanSpace.proj z).continuous.comp ((hγ_cont y).comp
          ((continuous_discreteGrad y).comp ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
            (continuous_pi fun w ↦ (hV_cont w).comp_continuous ((continuous_subtype_val.comp
              continuous_fst).prodMk continuous_snd) fun p ↦ ⟨Icc_subset_Icc_left ht₀.1 p.1.2,
                mem_univ _⟩))))
      rw [Metric.continuousOn_iff]; intro f₁ hf₁ ε hε
      let L_kfp : ℝ := (d : ℝ) * R_A + 1
      let M_exp : ℝ := Real.sqrt (d : ℝ) * Real.exp (L_kfp * M.horizon) / L_kfp + 1
      let ε_γ : ℝ := ε / (2 * M_exp)
      choose δ_yx hδyx_pos hδyx using fun p : Fin d × Fin d ↦ Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (hG_cont p.1 p.2)) ε_γ (by positivity)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty δ_yx,
        (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδyx_pos p, fun f₂ hf₂ hdf ↦ ?_⟩
      refine ((ContinuousMap.dist_le (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_).trans_lt
        (half_lt_self hε)
      rw [dist_eq_norm]; change ‖νOf f₂ t - νOf f₁ t‖ ≤ ε / 2
      have hν_d : ∀ f, ∀ s ∈ Ioo t₀ M.horizon, HasDerivAt (νOf f) (kfpField (αOf f) s (νOf f s))
          s := fun f s hs ↦ hasDerivAt_of_coord_hasDerivWithinAt _ hs fun z ↦ by
        simpa only [kfpField_ofLp] using hνOf_deriv f s (Ioo_subset_Icc_self hs) z
      have hkfp_lip : ∀ s ∈ Ioo t₀ M.horizon, ∀ u₁ ∈ univ, ∀ u₂ ∈ univ,
          ‖kfpField (αOf f₂) s u₁ - kfpField (αOf f₂) s u₂‖ ≤ L_kfp * ‖u₁ - u₂‖ :=
        fun s hs u₁ _ u₂ _ ↦ (norm_kfpField_sub_le hRA_nn (fun y z ↦
          (abs_ofLp_le_norm (WithLp.toLp 2 (αOf f₂ s y)) z).trans (hRA y _ ((hα_adm f₂).2 s
            (Ioo_subset_Icc_self hs) y))) u₁ u₂).trans (by
          dsimp [L_kfp]; rw [add_mul, one_mul]; linarith [norm_nonneg (u₁ - u₂)])
      have hkfp_pert : ∀ s ∈ Ioo t₀ M.horizon, ‖kfpField (αOf f₂) s (νOf f₁ s) -
          kfpField (αOf f₁) s (νOf f₁ s)‖ ≤ Real.sqrt (d : ℝ) * ε_γ := fun s hs ↦ by
        have hs_m := Ioo_subset_Icc_self hs
        refine norm_kfpField_rate_sub_le ((hνOf_law f₁).2.2.1 s hs_m) (by positivity) fun y z ↦ ?_
        let p₂ : (Icc t₀ M.horizon) × ProbSimplex d := (⟨s, hs_m⟩, ⟨f₂ ⟨s, hs_m⟩, hf₂.1 _⟩)
        let p₁ : (Icc t₀ M.horizon) × ProbSimplex d := (⟨s, hs_m⟩, ⟨f₁ ⟨s, hs_m⟩, hf₁.1 _⟩)
        have h1 : dist p₂ p₁ ≤ dist f₂ f₁ := by
          change max (dist (⟨s, hs_m⟩ : Icc t₀ M.horizon) ⟨s, hs_m⟩) (dist (f₂ _) (f₁ _)) ≤ _
          rw [dist_self, max_eq_right dist_nonneg]; exact ContinuousMap.dist_apply_le_dist _
        rw [hα_on f₂ hf₂.1, hα_on f₁ hf₁.1, show (⟨IccExtend ht₀_le f₂ s, hf₂.1 _⟩ : ProbSimplex d)
            = p₂.2 from Subtype.ext (IccExtend_of_mem ht₀_le f₂ hs_m), show (⟨IccExtend ht₀_le f₁ s,
            hf₁.1 _⟩ : ProbSimplex d) = p₁.2 from Subtype.ext (IccExtend_of_mem ht₀_le f₁ hs_m),
          ← Real.dist_eq]
        exact (hδyx (y, z) ((h1.trans_lt hdf).trans_le (Finset.inf'_le _ (Finset.mem_univ _)))).le
      have hgr := ODE.norm_sol_sub_le_of_perturbed (hνOf_law f₂).1 (hν_d f₂) (fun _ _ ↦ mem_univ _)
        (hνOf_law f₁).1 (hν_d f₁) (fun _ _ ↦ mem_univ _) hkfp_lip hkfp_pert t ht
      rw [(hνOf_law f₂).2.1, (hνOf_law f₁).2.1, sub_self, norm_zero] at hgr
      have hbd := hgr.trans (gronwallBound_le_mul_exp (T := M.horizon) le_rfl (by positivity)
        (by positivity) (by linarith [ht.2, ht₀.1]))
      have hM : (0 + Real.sqrt (d : ℝ) * ε_γ / L_kfp) * Real.exp (L_kfp * M.horizon) ≤
          ε_γ * M_exp := by
        rw [show (0 + Real.sqrt (d : ℝ) * ε_γ / L_kfp) * Real.exp (L_kfp * M.horizon) =
          ε_γ * (Real.sqrt (d : ℝ) * Real.exp (L_kfp * M.horizon) / L_kfp) by ring]
        exact mul_le_mul_of_nonneg_left (by dsimp [M_exp]; linarith) (by positivity)
      exact (hbd.trans hM).trans_eq (by
        dsimp [ε_γ]; field_simp [(by dsimp [M_exp]; positivity : 0 < M_exp).ne'])
    have hK_comp : IsCompact K_μ := isCompact_simplexLipTraj C_KFP
    obtain ⟨fstar, hfstar_mem, hfstar_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      hK_comp.isClosed (convex_simplexLipTraj C_KFP) ⟨ContinuousMap.const _
        (η : EuclideanSpace ℝ (Fin d)), fun _ ↦ η.2, (LipschitzWith.const _).weaken C_KFP.2⟩
      hΦ_cont hΦ_maps (hK_comp.of_isClosed_subset isClosed_closure
        (closure_minimal (image_subset_iff.mpr hΦ_maps) hK_comp.isClosed))
    let μ := νOf fstar; have hlaw := hνOf_law fstar
    have hμstar_eq : ∀ t ∈ Icc t₀ M.horizon, IccExtend ht₀_le fstar t = μ t := fun t ht ↦
      (IccExtend_of_mem ht₀_le fstar ht).trans (congrArg
        (fun g : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) ↦ g ⟨t, ht⟩) hfstar_fix.eq).symm
    let u : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ WithLp.toLp 2 (fun w ↦ simplexExtend (V t w) (μ t))
    have hu_eq : ∀ t ∈ Icc t₀ M.horizon, ∀ w : Fin d, (u t).ofLp w = V t w
        ⟨IccExtend ht₀_le fstar t, hfstar_mem.1 (projIcc t₀ M.horizon ht₀_le t)⟩ := fun t ht w ↦ by
      change simplexExtend (V t w) (μ t) = _; rw [simplexExtend_of_mem _ (hlaw.2.2.1 t ht)]
      exact congrArg (V t w) (Subtype.ext (hμstar_eq t ht).symm)
    have hu_cont : ContinuousOn u (Icc t₀ M.horizon) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.2 fun w ↦ ((hV_cont w).comp (continuous_id.prodMk
          (fstar.continuous.Icc_extend'.subtype_mk _)).continuousOn
          fun t ht ↦ ⟨Icc_subset_Icc_left ht₀.1 ht, mem_univ _⟩).congr fun t ht ↦ hu_eq t ht w)
    have hα_s : ∀ s ∈ Icc t₀ M.horizon, αOf fstar s = M.equilibriumControl u s := fun s hs ↦ by
      ext y z; rw [hα_on fstar hfstar_mem.1, show WithLp.toLp 2 (fun w ↦ V s w ⟨IccExtend ht₀_le
        fstar s, hfstar_mem.1 _⟩) = u s from by ext w; rw [hu_eq s hs w]]; rfl
    have hderiv_ico : ∀ s ∈ Ico t₀ M.horizon, ∀ w : Fin d, HasDerivWithinAt (fun r ↦ (u r).ofLp w)
        (-M.extHamiltonian w (μ s) (discreteGrad (u s) w)) (Icc t₀ M.horizon) s := fun s hs w ↦ by
      let η_s : ProbSimplex d := ⟨μ s, hlaw.2.2.1 s (Ico_subset_Icc_self hs)⟩
      obtain ⟨_, ⟨L, hL⟩, hpde_s⟩ := hV_pde s (Ico_subset_Ico_left ht₀.1 hs) w η_s
      have hL_kfp : L (kfpField (αOf fstar) s (μ s)) = ∑ y : Fin d, ∑ z : Fin d,
          (η_s : EuclideanSpace ℝ (Fin d)).ofLp y * (M.rateSelector y
            (discreteGrad (u s) y)).ofLp z * simplexDirDeriv (V s w) η_s y z := by
        rw [show kfpField (αOf fstar) s (μ s) = ∑ y : Fin d, ∑ z : Fin d, ((η_s : EuclideanSpace ℝ
            (Fin d)).ofLp y * (M.rateSelector y (discreteGrad (u s) y)).ofLp z) •
            ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - basisSimplex y) from
          (by ext q; simp only [kfpField_ofLp, hα_s s (Ico_subset_Icc_self hs),
            FiniteStateMFG.equilibriumControl_apply]; rfl :
            kfpField (αOf fstar) s (μ s) = kfpField (M.equilibriumControl u) s
              (η_s : _)).trans (kfpField_eq_sum_basis_sub hreg.2.2.2.2.2.1 u s η_s), map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ (map_sum L _ _).trans (Finset.sum_congr rfl
          fun z _ ↦ by
            rw [map_smul, smul_eq_mul]
            by_cases hy0 : (η_s : EuclideanSpace ℝ (Fin d)).ofLp y = 0
            · simp [hy0]
            · rw [simplexDirDeriv_eq_of_hasFDerivWithinAt hL
                (Or.inr (lt_of_le_of_ne (η_s.nonneg y) (Ne.symm hy0)))])
      rw [← show V_t s w η_s + L (kfpField (αOf fstar) s (μ s)) = -M.extHamiltonian w (μ s)
          (discreteGrad (u s) w) by
        rw [hL_kfp, ← show WithLp.toLp 2 (fun z ↦ V s z η_s) = u s from by
          ext z; rw [hu_eq s (Ico_subset_Icc_self hs) z]
          exact congrArg (V s z) (Subtype.ext (hμstar_eq s (Ico_subset_Icc_self hs)).symm)]
        change _ = -M.extHamiltonian w (η_s : _) _; linarith [hpde_s]]
      exact masterEquation_chainRule ht₀.1 (hVt_cont w) (fun t ht η' ↦ (hV_pde t ht w η').1)
        hlaw.2.2.1 hs (hasDerivWithinAt_of_coord_hasDerivWithinAt _ fun z ↦ by
          simpa only [kfpField_ofLp] using hνOf_deriv fstar s (Ico_subset_Icc_self hs) z) hL
    have hsol : IsMFGSystemSolutionOn M t₀ η u μ := by
      refine ⟨ht₀_le, hu_cont, hlaw.1, hlaw.2.2.1, hlaw.2.1, ?_, fun s hs w ↦ ?_, fun s hs w ↦ ?_⟩
      · intro w; change simplexExtend (V M.horizon w) (μ M.horizon) = M.terminalCost w (μ M.horizon)
        rw [simplexExtend_of_mem _ (hlaw.2.2.1 M.horizon ⟨ht₀_le, le_rfl⟩), hV_T w _]
      · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · let uw : ℝ → ℝ := fun r ↦ (u r).ofLp w
          let g : ℝ → ℝ := fun r ↦ -M.extHamiltonian w (μ r) (discreteGrad (u r) w)
          have huw_cont : ContinuousOn uw (Icc t₀ M.horizon) :=
            (EuclideanSpace.proj w).continuous.comp_continuousOn hu_cont
          have hg_cont : ContinuousOn g (Icc t₀ M.horizon) :=
            (((hLH w).continuous.comp_continuousOn ((continuous_discreteGrad w).comp_continuousOn
              hu_cont)).add (ContinuousOn.comp
                (fun η₁ hη₁ ↦ (hF_diff w η₁ hη₁).continuousAt.continuousWithinAt)
                hlaw.1 hlaw.2.2.1)).neg
          rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousWithinAt_iff.mp
            (hg_cont M.horizon ⟨ht₀_le, le_rfl⟩) ε hε
          refine ⟨min δ (M.horizon - t₀), lt_min hδ (sub_pos.mpr ht₀_lt), fun r ⟨hr, hne⟩ hdr ↦ ?_⟩
          have hr_lt : r < M.horizon := lt_of_le_of_ne hr.2 hne
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope uw g hr_lt
            (huw_cont.mono (Icc_subset_Icc_left hr.1)) fun τ hτ ↦
              (hderiv_ico τ ⟨hr.1.trans hτ.1.le, hτ.2⟩ w).hasDerivAt
                (Icc_mem_nhds (hr.1.trans_lt hτ.1) hτ.2)
          have hc_Icc : c ∈ Icc t₀ M.horizon := ⟨hr.1.trans hc_mem.1.le, hc_mem.2.le⟩
          have hc_dist : dist c M.horizon < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)] at hdr
            linarith [hc_mem.1, hdr.trans_le (min_le_left _ _)]
          have hsl_eq : slope uw M.horizon r = g c := by
            rw [slope_def_field, hc_eq, show r - M.horizon = -(M.horizon - r) by ring,
              show uw r - uw M.horizon = -(uw M.horizon - uw r) by ring, neg_div_neg_eq]
          exact hsl_eq ▸ hgδ hc_Icc hc_dist
        · exact hderiv_ico s ⟨hs.1, hs_lt⟩ w
      · simpa only [hα_s s hs, FiniteStateMFG.equilibriumControl_apply] using
          hνOf_deriv fstar s hs w
    have heq := (M.eqOn_sol_of_isMFGSystemSolutionOn hreg ht₀ hsol).1 ⟨le_rfl, ht₀_le⟩
    rw [← show (u t₀).ofLp x = V t₀ x η from by
      change simplexExtend (V t₀ x) (νOf fstar t₀) = _; rw [hlaw.2.1, simplexExtend_coe],
      heq, FiniteStateMFG.masterField_def]

/-! ## 4. Erratum Counterexamples for `eqn:dir-derivative` and Master Equation -/

/-- **Erratum note on Eq. `eqn:dir-derivative`**: at `η = basisSimplex 0` in `ProbSimplex 2`,
the paper's direction `basisSimplex 0 - basisSimplex 1` exits `probSimplexSet 2` for every
`h > 0`. -/
theorem paperDirDeriv_boundary_exits_probSimplexSet :
    ∀ h : ℝ, 0 < h →
      (basisSimplex (0 : Fin 2) : EuclideanSpace ℝ (Fin 2)) +
        h • ((basisSimplex (0 : Fin 2) : EuclideanSpace ℝ (Fin 2)) -
          (basisSimplex (1 : Fin 2) : EuclideanSpace ℝ (Fin 2))) ∉ probSimplexSet 2 := by
  intro h hh hmem; have h1 := hmem.1 1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisSimplex_ofLp] at h1
  norm_num at h1; linarith

/-- Explicit regular 2-state quadratic MFG used for the Master Equation sign counterexample. -/
noncomputable def quadSignMFG : FiniteStateMFG 2 where
  horizon := 1; rateSet := Icc 1 3
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0; terminalCost := fun x η ↦ η.ofLp x
  rateSelector := fun x p ↦ WithLp.toLp 2 (fun y : Fin 2 ↦
    if y = x then -∑ z ∈ Finset.univ.erase x, max 1 (min 3 (2 - (p.ofLp z - p.ofLp x) / 2))
    else max 1 (min 3 (2 - (p.ofLp y - p.ofLp x) / 2)))

private theorem quadSignMFG_isOptimalRateSelector (x : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    IsOptimalRateSelector quadSignMFG.rateSet quadSignMFG.runningActionCost
      quadSignMFG.rateSelector x p := by
  let γ := quadSignMFG.rateSelector x p
  have hγ_off : ∀ {y : Fin 2}, y ≠ x → γ.ofLp y = max 1 (min 3 (2 - (p.ofLp y - p.ofLp x) / 2)) :=
    fun {y} hy ↦ by dsimp [γ, quadSignMFG]; exact ite_eq_right_iff.mpr (absurd · hy)
  have hmem : γ ∈ AdmissibleRateVec (Icc 1 3) x := ⟨fun y hy ↦ by rw [hγ_off hy]; exact
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, by
    change (if x = x then _ else _) = -∑ z ∈ Finset.univ.erase x, _
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact congrArg (-·) (Finset.sum_congr rfl fun z hz ↦ (hγ_off (Finset.ne_of_mem_erase hz)).symm)⟩
  refine ⟨hmem, fun a ha hne ↦ ?_⟩
  have hquad : ∀ u ∈ Icc (1 : ℝ) 3, ∀ q : ℝ, let u₀ := max 1 (min 3 (2 - q / 2));
      (u₀ - 2) ^ 2 + u₀ * q ≤ (u - 2) ^ 2 + u * q ∧
        (u ≠ u₀ → (u₀ - 2) ^ 2 + u₀ * q < (u - 2) ^ 2 + u * q) := fun u hu q ↦ by
    set u₀ : ℝ := max 1 (min 3 (2 - q / 2))
    have hdiff : ((u - 2) ^ 2 + u * q) - ((u₀ - 2) ^ 2 + u₀ * q) =
        (u - u₀) ^ 2 + 2 * (u₀ - (2 - q / 2)) * (u - u₀) := by ring
    have hcross : 0 ≤ (u₀ - (2 - q / 2)) * (u - u₀) := by
      rcases le_total (2 - q / 2) 1 with h1 | h1
      · rw [show u₀ = 1 by dsimp [u₀]; rw [min_eq_right (by linarith), max_eq_left h1]]
        exact mul_nonneg (by linarith) (by linarith [hu.1])
      · rcases le_total 3 (2 - q / 2) with h3 | h3
        · rw [show u₀ = 3 by dsimp [u₀]; rw [min_eq_left h3, max_eq_right (by norm_num)]]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hu.2])
        · rw [show u₀ = 2 - q / 2 by dsimp [u₀]; rw [min_eq_right h3, max_eq_right h1]]; simp
    exact ⟨by linarith [sq_nonneg (u - u₀)],
      fun h ↦ by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]⟩
  have hinner_eq : ∀ b ∈ AdmissibleRateVec (Icc 1 3) x,
      ⟪b, p⟫ = ∑ y ∈ Finset.univ.erase x, b.ofLp y * (p.ofLp y - p.ofLp x) := fun b hb ↦ by
    rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hb.2]
    simp only [RCLike.inner_apply, conj_trivial]; rw [mul_neg, Finset.mul_sum, neg_add_eq_sub,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ y ∈ Finset.univ.erase x, (γ.ofLp y - 2) ^ 2) + ⟪γ, p⟫ <
    (∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2) + ⟪a, p⟫
  rw [hinner_eq γ hmem, hinner_eq a ha, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  obtain ⟨y₀, hy₀, hne_y₀⟩ : ∃ y ∈ Finset.univ.erase x, a.ofLp y ≠ γ.ofLp y := by
    by_contra hall; push Not at hall; apply hne; ext y; by_cases hy : y = x
    · subst hy; rw [ha.2, hmem.2]; exact congrArg (-·) (Finset.sum_congr rfl fun z hz ↦ hall z hz)
    · exact hall y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  refine Finset.sum_lt_sum (fun y hy ↦ by
    rw [hγ_off (Finset.ne_of_mem_erase hy)]
    exact (hquad (a.ofLp y) (ha.1 y (Finset.ne_of_mem_erase hy)) (p.ofLp y - p.ofLp x)).1)
    ⟨y₀, hy₀, by
      have hyx := Finset.ne_of_mem_erase hy₀; rw [hγ_off hyx] at hne_y₀ ⊢
      exact (hquad (a.ofLp y₀) (ha.1 y₀ hyx) (p.ofLp y₀ - p.ofLp x)).2 hne_y₀⟩

private theorem quadSignMFG_hamiltonian_eq_on_box (x : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openGradBox 2 2 x) : quadSignMFG.hamiltonian x p =
      ∑ y ∈ Finset.univ.erase x, (2 * p.ofLp y - (1 / 4 : ℝ) * (p.ofLp y) ^ 2) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun y ↦ if y = x then 0 else p.ofLp y)
  have hp₀_sub : p₀ ∈ gradSubspace x := by simp [p₀]
  rw [quadSignMFG.hamiltonian_congr_offDiag x (p₂ := p₀) (fun y hy ↦ by simp [p₀, hy]),
    quadSignMFG.hamiltonian_eq_of_isOptimalRateSelector hp₀_sub
      (quadSignMFG_isOptimalRateSelector x p₀), (sum_erase_mul_eq_inner _ hp₀_sub).symm]
  change (∑ y ∈ Finset.univ.erase x, ((quadSignMFG.rateSelector x p₀).ofLp y - 2) ^ 2) +
      ∑ y ∈ Finset.univ.erase x, (quadSignMFG.rateSelector x p₀).ofLp y * p₀.ofLp y = _
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyx := Finset.ne_of_mem_erase hy; have hp_lt := abs_lt.mp (hp y hyx)
  have hp₀_y : p₀.ofLp y = p.ofLp y := by simp [p₀, hyx]
  have hγ_y : (quadSignMFG.rateSelector x p₀).ofLp y = 2 - p.ofLp y / 2 := by
    change (if y = x then _ else max 1 (min 3 (2 - (p₀.ofLp y - p₀.ofLp x) / 2))) = _
    rw [ite_eq_right_iff.mpr fun h ↦ (hyx h).elim, hp₀_y, show p₀.ofLp x = 0 by simp [p₀],
      sub_zero, min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hγ_y, hp₀_y]; ring

/-- `quadSignMFG` satisfies `IsRegularMFG`. -/
theorem quadSignMFG_isRegular : IsRegularMFG quadSignMFG := by
  have h2_mem : (2 : ℝ) ∈ quadSignMFG.rateSet := ⟨by norm_num, by norm_num⟩
  have hosc : quadSignMFG.oscBoundAt 2 ≤ 1 := (quadSignMFG.oscBoundAt_le (r₀ := 2) h2_mem
    zero_le_one (gLo := 0) (gHi := 1) (fLo := 0) (fConstHi := 0) (FLo := 0) (FHi := 0)
    (fun x η ↦ η.nonneg x) (fun x η ↦ η.le_one x)
    (fun _ _ _ ↦ by dsimp [quadSignMFG]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun x ↦ show ∑ y ∈ Finset.univ.erase x, ((constRateVec x 2).ofLp y - 2) ^ 2 ≤ 0 from
      (Finset.sum_eq_zero fun y hy ↦ by simp [constRateVec_ofLp, Finset.ne_of_mem_erase hy]).le)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).trans (by dsimp [quadSignMFG]; norm_num)
  let prj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y ↦ EuclideanSpace.proj y
  have hH_quad : ∀ x : Fin 2, ContDiffOn ℝ 2 (quadSignMFG.hamiltonian x) (openGradBox 2 2 x) ∧
      LipschitzOnWith 0 (fderiv ℝ (fderiv ℝ (quadSignMFG.hamiltonian x))) (closedGradBox 2 1 x) ∧
      ∀ p ∈ closedGradBox 2 1 x, ∀ v ∈ gradSubspace x,
        fderiv ℝ (fderiv ℝ (quadSignMFG.hamiltonian x)) p v v ≤ -2 * (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
    intro x; let Q (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
      ∑ y ∈ Finset.univ.erase x, (2 * p.ofLp y - (1 / 4 : ℝ) * (p.ofLp y) ^ 2)
    have hEqOn : EqOn (quadSignMFG.hamiltonian x) Q (openGradBox 2 2 x) :=
      fun _ hp ↦ quadSignMFG_hamiltonian_eq_on_box x hp
    let L1 := ∑ y ∈ Finset.univ.erase x, (2 : ℝ) • prj y
    let B2 := ∑ y ∈ Finset.univ.erase x, (-(1 / 2 : ℝ)) • (prj y).smulRight (prj y)
    have hQ_fderiv : ∀ p, HasFDerivAt Q (L1 + B2 p) p := fun p ↦ by
      refine (HasFDerivAt.fun_sum fun y _ ↦ (((prj y).hasFDerivAt.const_mul 2).sub
        (((prj y).hasFDerivAt.pow 2).const_mul (1 / 4 : ℝ))).congr_fderiv (by
          change _ = (2 : ℝ) • prj y + (-(1 / 2 : ℝ)) • (prj y p • prj y)
          rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, two_nsmul]; module)).congr_fderiv ?_
      dsimp [L1, B2]; rw [Finset.sum_add_distrib]; congr 1
      simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hH_eq_fderiv2 : ∀ p ∈ closedGradBox 2 1 x,
        fderiv ℝ (fderiv ℝ (quadSignMFG.hamiltonian x)) p = B2 := fun p hp ↦ by
      have hfd1_ev : fderiv ℝ (quadSignMFG.hamiltonian x) =ᶠ[𝓝 p] fderiv ℝ Q := by
        filter_upwards [(isOpen_openGradBox 2 2 x).mem_nhds
          (closedGradBox_subset_openGradBox (by norm_num : (1 : ℝ) < 2) x hp)] with q hq
        exact Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem ((isOpen_openGradBox 2 2 x).mem_nhds hq) hEqOn)
      rw [hfd1_ev.fderiv_eq, show fderiv ℝ Q = fun q ↦ L1 + B2 q from funext fun q ↦
        (hQ_fderiv q).fderiv, ((hasFDerivAt_const L1 p).fun_add B2.hasFDerivAt).fderiv]; simp
    refine ⟨(ContDiff.sum fun y _ ↦ (contDiff_const.mul (prj y).contDiff).sub
        (contDiff_const.mul ((prj y).contDiff.pow 2))).contDiffOn.congr hEqOn,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ by
        rw [hH_eq_fderiv2 p hp, hH_eq_fderiv2 q hq, dist_self]; simp, fun p hp v hv ↦ ?_⟩
    have hB2_eval : B2 v v = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      rw [show B2 v v = ∑ y ∈ Finset.univ.erase x, -(1 / 2 : ℝ) * (v.ofLp y * v.ofLp y) by
          simp [B2, prj, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring,
        ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _
          (Finset.mem_univ x), show v.ofLp x = 0 from hv, zero_pow two_ne_zero, zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ (sq (v.ofLp y)).symm)
    rw [hH_eq_fderiv2 p hp, hB2_eval]; linarith
  refine ⟨zero_lt_one, ⟨2, h2_mem⟩, isCompact_Icc, fun _ ha ↦ le_trans zero_le_one ha.1, fun x ↦
    show ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦
      ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2) (AdmissibleRateVec quadSignMFG.rateSet x) from
      (continuous_finsetSum _ fun y _ ↦ ((prj y).continuous.sub
        (continuous_const (y := (2 : ℝ)))).pow 2).continuousOn,
    quadSignMFG_isOptimalRateSelector, fun _ _ _ ↦ differentiableAt_const _,
    fun x _ _ ↦ (prj x).differentiableAt, ⟨0, fun _ ↦ LipschitzOnWith.of_dist_le_mul
      fun _ _ _ _ ↦ by dsimp [quadSignMFG]; simp⟩, ⟨0, fun x ↦ LipschitzOnWith.of_dist_le_mul
      fun _ _ _ _ ↦ by change dist (fderiv ℝ (prj x) _) (fderiv ℝ (prj x) _) ≤ _; simp⟩,
    fun _ _ ↦ by dsimp [quadSignMFG]; simp, fun η₁ η₂ ↦ show 0 ≤ ∑ x : Fin 2,
      ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp x) *
        ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp x) from
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _,
    ⟨1, 2, 1 / 4, 0, by norm_num, by norm_num, ⟨2, h2_mem, hosc⟩, hH_quad⟩⟩

/-- **Erratum counterexample for Eqs. `eqn:dir-derivative` and
`master_equation:finite_horizon`**: on `quadSignMFG`, at `η₀ = (3/4, 1/4) : ProbSimplex 2` and an
interior time `t ∈ Ioo 0 1` near `1`, the PDE residual using `paperDirDeriv` (`e_y - e_z`) is
strictly positive, whereas the true `simplexDirDeriv` (`e_z - e_y`) PDE vanishes. -/
theorem masterEquation_paper_sign_counterexample :
    IsRegularMFG quadSignMFG ∧
    ∃ η : ProbSimplex 2, ∃ t ∈ Ioo 0 quadSignMFG.horizon,
      0 < masterTimeDeriv quadSignMFG t 0 η +
          ∑ y : Fin 2, ∑ z : Fin 2, (η : EuclideanSpace ℝ (Fin 2)).ofLp y *
            paperDirDeriv (quadSignMFG.masterField t 0) η y z *
            (quadSignMFG.rateSelector y
              (discreteGrad (WithLp.toLp 2 (fun w ↦ quadSignMFG.masterField t w η)) y)).ofLp z +
          quadSignMFG.extHamiltonian 0 η
            (discreteGrad (WithLp.toLp 2 (fun w ↦ quadSignMFG.masterField t w η)) 0) ∧
      masterTimeDeriv quadSignMFG t 0 η +
          ∑ y : Fin 2, ∑ z : Fin 2, (η : EuclideanSpace ℝ (Fin 2)).ofLp y *
            (quadSignMFG.rateSelector y
              (discreteGrad (WithLp.toLp 2 (fun w ↦ quadSignMFG.masterField t w η)) y)).ofLp z *
            simplexDirDeriv (quadSignMFG.masterField t 0) η y z +
          quadSignMFG.extHamiltonian 0 η
            (discreteGrad (WithLp.toLp 2 (fun w ↦ quadSignMFG.masterField t w η)) 0) = 0 := by
  have hreg := quadSignMFG_isRegular
  let η₀ : ProbSimplex 2 := ⟨WithLp.toLp 2 ![3 / 4, 1 / 4],
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩⟩
  have hη₀_pos : ∀ y : Fin 2, 0 < (η₀ : EuclideanSpace ℝ (Fin 2)).ofLp y :=
    fun y ↦ by fin_cases y <;> norm_num [η₀]
  let paperRes : ℝ → ℝ := fun t ↦ masterTimeDeriv quadSignMFG t 0 η₀ +
    ∑ y : Fin 2, ∑ z : Fin 2, (η₀ : EuclideanSpace ℝ (Fin 2)).ofLp y *
      paperDirDeriv (quadSignMFG.masterField t 0) η₀ y z *
      (quadSignMFG.rateSelector y (discreteGrad (WithLp.toLp 2 (fun w ↦
        quadSignMFG.masterField t w η₀)) y)).ofLp z + quadSignMFG.extHamiltonian 0 η₀
      (discreteGrad (WithLp.toLp 2 (fun w ↦ quadSignMFG.masterField t w η₀)) 0)
  let S_true : ℝ → ℝ := fun t ↦ ∑ y : Fin 2, ∑ z : Fin 2, (η₀ : EuclideanSpace ℝ (Fin 2)).ofLp y *
    (quadSignMFG.rateSelector y (discreteGrad (quadSignMFG.valueSolOn t η₀ t) y)).ofLp z *
    (quadSignMFG.linValueSolOn t η₀ ((basisSimplex z : EuclideanSpace ℝ (Fin 2)) -
      basisSimplex y) t).ofLp 0
  have hsat := quadSignMFG.masterField_satisfies_masterEquation hreg
  have hres_eq : ∀ t ∈ Icc 0 quadSignMFG.horizon, paperRes t = -2 * S_true t := fun t ht ↦ by
    have hpde := hsat.2.1 t ht 0 η₀
    have hval : WithLp.toLp 2 (fun w ↦ quadSignMFG.masterField t w η₀) =
        quadSignMFG.valueSolOn t η₀ t := by ext; rfl
    have hpap : ∀ y z : Fin 2, paperDirDeriv (quadSignMFG.masterField t 0) η₀ y z =
        -(quadSignMFG.linValueSolOn t η₀ ((basisSimplex z : EuclideanSpace ℝ (Fin 2)) -
          basisSimplex y) t).ofLp 0 := fun y z ↦ by
      rw [paperDirDeriv_def, quadSignMFG.simplexDirDeriv_masterField hreg ht 0 η₀
        (Or.inr (hη₀_pos z))]
      have hsm := (quadSignMFG.linSolOn_smul hreg ht η₀ (-1 : ℝ)
        ((basisSimplex z : EuclideanSpace ℝ (Fin 2)) - basisSimplex y) ⟨le_rfl, ht.2⟩).1
      rw [neg_one_smul, neg_sub] at hsm; rw [hsm, PiLp.smul_apply, smul_eq_mul, neg_one_mul]
    have htru : ∀ y z : Fin 2, simplexDirDeriv (quadSignMFG.masterField t 0) η₀ y z =
        (quadSignMFG.linValueSolOn t η₀ ((basisSimplex z : EuclideanSpace ℝ (Fin 2)) -
          basisSimplex y) t).ofLp 0 :=
      fun y z ↦ quadSignMFG.simplexDirDeriv_masterField hreg ht 0 η₀ (Or.inr (hη₀_pos y))
    dsimp only [paperRes, S_true]; rw [hval] at hpde ⊢; simp_rw [hpap]; simp_rw [htru] at hpde
    simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _]
    linarith
  have hS_at_1 : S_true 1 = -(5 / 4 : ℝ) := by
    classical
    have ht1 : (1 : ℝ) ∈ Icc 0 quadSignMFG.horizon := ⟨zero_le_one, le_rfl⟩
    have hsol1 := quadSignMFG.isMFGSystemSolutionOn_sol hreg ht1 η₀
    have hu1 : quadSignMFG.valueSolOn 1 η₀ 1 = (η₀ : EuclideanSpace ℝ (Fin 2)) := by
      ext w; exact (hsol1.2.2.2.2.2.1 w).trans
        (congrArg (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν.ofLp w) hsol1.2.2.2.2.1)
    have hlin1 : ∀ y z : Fin 2, (quadSignMFG.linValueSolOn 1 η₀ ((basisSimplex z : EuclideanSpace ℝ
        (Fin 2)) - basisSimplex y) 1).ofLp 0 = (basisSimplex z : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
        (basisSimplex y : EuclideanSpace ℝ (Fin 2)).ofLp 0 := fun y z ↦ by
      rw [← quadSignMFG.simplexDirDeriv_masterField hreg ht1 0 η₀ (Or.inr (hη₀_pos y)),
        simplexDirDeriv_def]
      refine (tendsto_const_nhds.congr' ?_).limUnder_eq
      filter_upwards [Ioo_mem_nhdsGT (hη₀_pos y)] with h hh
      have hm := add_smul_basisSimplex_sub_mem_probSimplexSet η₀ y z hh.1.le hh.2.le
      split_ifs; rw [← show quadSignMFG.horizon = 1 from rfl, hsat.1 0, hsat.1 0]
      change _ = (((η₀ : EuclideanSpace ℝ (Fin 2)) + h • ((basisSimplex z : EuclideanSpace ℝ
        (Fin 2)) - basisSimplex y)).ofLp 0 - (η₀ : EuclideanSpace ℝ (Fin 2)).ofLp 0) / h
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hh.1.ne']; ring
    have hγ01 : (quadSignMFG.rateSelector 0 (discreteGrad (η₀ : EuclideanSpace ℝ (Fin 2)) 0)).ofLp 1
        = 9 / 4 := by simp [quadSignMFG, discreteGrad_ofLp, η₀]; norm_num
    have hγ10 : (quadSignMFG.rateSelector 1 (discreteGrad (η₀ : EuclideanSpace ℝ (Fin 2)) 1)).ofLp 0
        = 7 / 4 := by simp [quadSignMFG, discreteGrad_ofLp, η₀]; norm_num
    dsimp only [S_true]; rw [hu1]; simp_rw [hlin1, Fin.sum_univ_two]
    simp only [basisSimplex_ofLp, η₀]; rw [hγ01, hγ10]; norm_num
  have hres1 : paperRes 1 = 5 / 2 := by rw [hres_eq 1 ⟨zero_le_one, le_rfl⟩, hS_at_1]; norm_num
  have hres_cont : ContinuousOn paperRes (Icc 0 quadSignMFG.horizon) := by
    obtain ⟨C_l, _, hCl⟩ := linValueSolOn_diag_lipschitz hreg
    have hγ_c : ∀ y : Fin 2, Continuous (quadSignMFG.rateSelector y) := fun y ↦
      continuous_of_isOptimalRateSelector hreg.2.2.1 (hreg.2.2.2.2.1 y) (hreg.2.2.2.2.2.1 y)
    have hu_c : ContinuousOn (fun t ↦ quadSignMFG.valueSolOn t η₀ t) (Icc 0 quadSignMFG.horizon) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.2 fun w ↦
        (hsat.2.2.1 w).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, mem_univ η₀⟩)).congr fun _ _ ↦ by ext; rfl
    have hlin_c : ∀ y z : Fin 2, ContinuousOn (fun t ↦ (quadSignMFG.linValueSolOn t η₀
        ((basisSimplex z : EuclideanSpace ℝ (Fin 2)) - basisSimplex y) t).ofLp 0)
        (Icc 0 quadSignMFG.horizon) := fun y z ↦
      (LipschitzOnWith.of_dist_le_mul (K := (2 * C_l).toNNReal) fun t₁ ht₁ t₂ ht₂ ↦ by
        have hv : ‖(basisSimplex z : EuclideanSpace ℝ (Fin 2)) - basisSimplex y‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [(basisSimplex z).norm_le_one,
            (basisSimplex y).norm_le_one])
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        have h1 := (abs_ofLp_le_norm _ 0).trans (hCl t₁ ht₁ t₂ ht₂ η₀ η₀
          ((basisSimplex z : EuclideanSpace ℝ (Fin 2)) - basisSimplex y))
        rw [sub_self, norm_zero, add_zero] at h1; rw [← PiLp.sub_apply]
        exact (h1.trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq
          (by ring)).continuousOn
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun y _ ↦ continuousOn_finsetSum _
      fun z _ ↦ (continuousOn_const.mul ((EuclideanSpace.proj z).continuous.comp_continuousOn
        ((hγ_c y).comp_continuousOn ((continuous_discreteGrad y).comp_continuousOn hu_c)))).mul
        (hlin_c y z))).congr fun t ht ↦ hres_eq t ht
  obtain ⟨δ, _, hball⟩ := Metric.continuousOn_iff.mp hres_cont 1 ⟨zero_le_one, le_rfl⟩ (5 / 4)
    (by norm_num)
  have ht_mem : max (1 / 2 : ℝ) (1 - δ / 2) ∈ Ioo 0 quadSignMFG.horizon := ⟨lt_of_lt_of_le
    (by norm_num) (le_max_left _ _), show _ < (1 : ℝ) from max_lt (by norm_num) (by linarith)⟩
  have hpos_t : 0 < paperRes (max (1 / 2 : ℝ) (1 - δ / 2)) := by
    have hb := hball _ (Ioo_subset_Icc_self ht_mem) (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (show _ < (1 : ℝ) from ht_mem.2))]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)])
    rw [Real.dist_eq, hres1] at hb; linarith [(abs_lt.mp hb).1]
  exact ⟨hreg, η₀, _, ht_mem, hpos_t, hsat.2.1 _ (Ioo_subset_Icc_self ht_mem) 0 η₀⟩
end Papers.arxiv_2602_13169
