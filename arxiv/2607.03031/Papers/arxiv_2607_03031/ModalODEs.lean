module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.WellPosednessH1Strong

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2607_03031.LowFrequencyEstimates

/-!
# Modal ODE Decompositions and Frequency Lyapunov Time Derivative

This module establishes the Section 2 modal ODE decompositions and the Section 4 frequency
Lyapunov differential identity along strong solutions `IsControlledStrongSolOn` of the
boundary-shifted Allen–Cahn system under standard Lean axioms:

1. **Modal forcing vector (`modalForcingVec`) and shifted feedback (`shiftedModalFeedbackLaw`)**:
   definition of the truncated cubic forcing vector $R(t) = (0, f_1(t), \dots, f_N(t))^\top$,
   Parseval tail-energy split `norm_modalForcingVec_sq_add_tsum`, and pullback of
   `modalFeedbackLaw` to shifted coordinates `(w, a)` via `toShiftedStateH.symm`.
2. **Coordinate-wise and low-frequency vector modal ODEs**:
   coordinate modal equations `\eqref{mode-eq-heat}` (`(2.7)`) via
   `IsControlledStrongSolOn.modalCoeff_ode`, open-loop low-frequency vector ODE
   `IsControlledStrongSolOn.hasDerivAt_shiftedLowFreqMap`, and closed-loop vector ODE
   `\eqref{mode-eq-new-heat}` (`(2.8)`) via
   `IsControlledStrongSolOn.hasDerivAt_shiftedLowFreqMap_closedLoop`.
3. **Frequency Lyapunov time derivative (`\eqref{V-along-traj-L2}`, `(4.1)`)**:
   differentiability of `V(t)` via the finite-sum Parseval identity
   `norm_sq_eq_lowFreq_sum_add_highFreq_tsum` (without termwise differentiation of infinite
   series), Lyapunov algebraic cancellation via `lyapunov_eq_closedLoopMatrix`, high-frequency
   Parseval split, and exact formula `IsControlledStrongSolOn.hasDerivAt_frequencyLyapunov`.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Section 2 (`\eqref{mode-eq-heat}`, `\eqref{mode-eq-new-heat}`):
  `modalForcingVec`, `IsControlledStrongSolOn.hasDerivAt_modalCoeff`,
  `IsControlledStrongSolOn.modalCoeff_ode`,
  `IsControlledStrongSolOn.hasDerivAt_shiftedLowFreqMap_closedLoop`.
- Section 4 (`\eqref{V-along-traj-L2}`):
  `hasDerivAt_inner_lyapunovMatrix_apply`, `two_mul_inner_lyapunovMatrix_closedLoopMatrix`,
  `IsControlledStrongSolOn.hasDerivAt_norm_sq_fst`,
  `IsControlledStrongSolOn.two_mul_inner_deriv_sub_lowFreq_sum`,
  `IsControlledStrongSolOn.hasDerivAt_frequencyLyapunov`,
  `IsControlledStrongSolOn.deriv_frequencyLyapunov_add_two_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_03031

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### Section 1: Modal Forcing Vector and Shifted Modal Feedback -/

/-- Low-frequency modal forcing vector with zero first entry and negative Dirichlet sine inner
products of the shifted cubic nonlinearity in the remaining entries. -/
def modalForcingVec (N : ℕ) (w : UnitIntervalL2) (a : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cases (0 : ℝ)
    (fun j : Fin N ↦ -⟪cubicNemytskiiL2 (boundaryLiftOp a + w), dirichletSineL2 j.1⟫_ℝ))

/-- Definitional unfolding of `modalForcingVec`. -/
theorem modalForcingVec_def (N : ℕ) (w : UnitIntervalL2) (a : ℝ) :
    modalForcingVec N w a = WithLp.toLp 2 (Fin.cases (0 : ℝ)
      (fun j : Fin N ↦ -⟪cubicNemytskiiL2 (boundaryLiftOp a + w), dirichletSineL2 j.1⟫_ℝ)) :=
  by rfl

/-- The zero coordinate of `modalForcingVec N w a` vanishes. -/
@[simp, grind =]
theorem modalForcingVec_zero (N : ℕ) (w : UnitIntervalL2) (a : ℝ) :
    (modalForcingVec N w a).ofLp 0 = 0 := by rfl

/-- The successor coordinates of `modalForcingVec N w a` equal the negated modal projections of
`cubicNemytskiiL2 (boundaryLiftOp a + w)`. -/
@[simp, grind =]
theorem modalForcingVec_succ (N : ℕ) (w : UnitIntervalL2) (a : ℝ) (j : Fin N) :
    (modalForcingVec N w a).ofLp j.succ =
      -⟪cubicNemytskiiL2 (boundaryLiftOp a + w), dirichletSineL2 j.1⟫_ℝ := by rfl

/-- Parseval decomposition of the cubic nonlinearity norm squared into the low-frequency forcing
vector norm squared plus the high-frequency tail sum. -/
theorem norm_modalForcingVec_sq_add_tsum (N : ℕ) (w : UnitIntervalL2) (a : ℝ) :
    ‖modalForcingVec N w a‖ ^ 2 +
        ∑' k : ℕ, (-⟪cubicNemytskiiL2 (boundaryLiftOp a + w), dirichletSineL2 (N + k)⟫_ℝ) ^ 2 =
      ‖cubicNemytskiiL2 (boundaryLiftOp a + w)‖ ^ 2 := by
  set f := cubicNemytskiiL2 (boundaryLiftOp a + w)
  have hnorm : ‖modalForcingVec N w a‖ ^ 2 = ∑ j : Fin N, ⟪f, dirichletSineL2 j.1⟫_ℝ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, modalForcingVec_zero]
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [modalForcingVec_succ, neg_sq]
  have htail : (∑' k : ℕ, (-⟪f, dirichletSineL2 (N + k)⟫_ℝ) ^ 2) =
      ∑' k : ℕ, ⟪f, dirichletSineL2 (N + k)⟫_ℝ ^ 2 :=
    tsum_congr fun k ↦ neg_sq _
  rw [hnorm, htail, (norm_sq_eq_lowFreq_sum_add_highFreq_tsum N f).2]

/-- Continuous linear modal feedback pulled back to shifted coordinates `(w, a)` via
`toShiftedStateH.symm`. -/
def shiftedModalFeedbackLaw (lam : ℝ) : StateSpaceH →L[ℝ] ℝ :=
  (modalFeedbackLaw lam).comp toShiftedStateH.symm.toContinuousLinearMap

/-- Definitional unfolding of `shiftedModalFeedbackLaw`. -/
theorem shiftedModalFeedbackLaw_def (lam : ℝ) :
    shiftedModalFeedbackLaw lam =
      (modalFeedbackLaw lam).comp toShiftedStateH.symm.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `shiftedModalFeedbackLaw`. -/
@[simp, grind =]
theorem shiftedModalFeedbackLaw_apply (lam : ℝ) (wa : StateSpaceH) :
    shiftedModalFeedbackLaw lam wa = modalFeedbackLaw lam (toShiftedStateH.symm wa) := by rfl

/-- Evaluation of `shiftedModalFeedbackLaw` on a shifted state `toShiftedStateH ya` recovers
`modalFeedbackLaw lam ya`. -/
@[grind =]
theorem shiftedModalFeedbackLaw_toShiftedStateH (lam : ℝ) (ya : StateSpaceH) :
    shiftedModalFeedbackLaw lam (toShiftedStateH ya) = modalFeedbackLaw lam ya := by
  rw [shiftedModalFeedbackLaw_apply, toShiftedStateH.symm_apply_apply]

/-- Dot-product representation of `shiftedModalFeedbackLaw` on shifted coordinates. -/
theorem shiftedModalFeedbackLaw_apply_eq_dotProduct (lam : ℝ) (wa : StateSpaceH) :
    shiftedModalFeedbackLaw lam wa =
      ackermannGainVec lam ⬝ᵥ (shiftedLowFreqMap (modalCutoffN lam) wa).ofLp := by
  have hvec : shiftedLowFreqVec (modalCutoffN lam)
      ((toShiftedStateH.symm wa).fst - boundaryLiftOp (toShiftedStateH.symm wa).snd)
      (toShiftedStateH.symm wa).snd = (shiftedLowFreqMap (modalCutoffN lam) wa).ofLp := by
    have h1 : (toShiftedStateH.symm wa).fst - boundaryLiftOp (toShiftedStateH.symm wa).snd =
        wa.fst := by
      rw [toShiftedStateH_symm_apply]
      change (wa.fst + boundaryLiftOp wa.snd) - boundaryLiftOp wa.snd = wa.fst
      exact add_sub_cancel_right _ _
    have h2 : (toShiftedStateH.symm wa).snd = wa.snd := by
      rw [toShiftedStateH_symm_apply]
      rfl
    ext i
    rw [shiftedLowFreqMap_apply, h1, h2]
  rw [shiftedModalFeedbackLaw_apply, modalFeedbackLaw_apply_eq_dotProduct, hvec]

/-- Operator-norm bound for `shiftedModalFeedbackLaw` in terms of `modalFeedbackLaw`. -/
theorem norm_shiftedModalFeedbackLaw_le (lam : ℝ) :
    ‖shiftedModalFeedbackLaw lam‖ ≤ 2 * ‖modalFeedbackLaw lam‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun wa ↦ ?_
  rw [shiftedModalFeedbackLaw_apply]
  have h1 : ‖modalFeedbackLaw lam (toShiftedStateH.symm wa)‖ ≤
      ‖modalFeedbackLaw lam‖ * ‖toShiftedStateH.symm wa‖ := (modalFeedbackLaw lam).le_opNorm _
  have h2 := norm_toShiftedStateH_symm_le wa
  calc ‖modalFeedbackLaw lam (toShiftedStateH.symm wa)‖
      ≤ ‖modalFeedbackLaw lam‖ * ‖toShiftedStateH.symm wa‖ := h1
    _ ≤ ‖modalFeedbackLaw lam‖ * (2 * ‖wa‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = 2 * ‖modalFeedbackLaw lam‖ * ‖wa‖ := by ring

/-- Maximal strong well-posedness and blow-up alternative for compatible initial data under the
shifted modal feedback law `shiftedModalFeedbackLaw lam`. -/
theorem existsUnique_maximal_controlledStrongSolOn_shiftedModalFeedbackLaw (lam s : ℝ)
    {ya₀ : StateSpaceH} (hcomp : SatisfiesCompatibility ya₀) :
    ∃ (wa₀ : StateSpaceH1), stateSpaceH1ToH wa₀ = toShiftedStateH ya₀ ∧
      ∃ T_H : ℝ≥0∞, 0 < T_H ∧
        ∃ wa₁ : ℝ → StateSpaceH1,
          IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁ ∧
          (∀ (T' : ℝ≥0∞), 0 < T' → ∀ (wa' : ℝ → StateSpaceH1),
            IsControlledStrongSolOn s T' wa₀ (shiftedModalFeedbackLaw lam) wa' →
            T' ≤ T_H ∧ Set.EqOn wa' wa₁ (halfOpenHorizon s T')) ∧
          (T_H ≠ ⊤ → Tendsto (fun t ↦ ‖wa₁ t‖) (𝓝[<] (s + T_H.toReal)) atTop) := by
  obtain ⟨w₀, hw₀⟩ := (satisfiesCompatibility_def ya₀).mp hcomp
  let wa₀ : StateSpaceH1 := WithLp.toLp 1 (w₀, ya₀.snd)
  have hwa₀ : stateSpaceH1ToH wa₀ = toShiftedStateH ya₀ := (WithLp.ofLp_injective 1) (Prod.ext
    (by change (stateSpaceH1ToH wa₀).fst = (toShiftedStateH ya₀).fst
        rw [stateSpaceH1ToH_fst, toShiftedStateH_apply, WithLp.toLp_fst]; exact hw₀)
    (by change (stateSpaceH1ToH wa₀).snd = (toShiftedStateH ya₀).snd
        simp only [wa₀, stateSpaceH1ToH_snd, toShiftedStateH_apply, WithLp.toLp_snd]))
  exact ⟨wa₀, hwa₀,
    existsUnique_maximal_controlledStrongSolOn (shiftedModalFeedbackLaw lam) s wa₀⟩

/-! ### Section 2: Coordinate-Wise and Low-Frequency Vector Modal ODEs -/

private lemma isOpen_openHorizon {s : ℝ} {T_H : ℝ≥0∞} (hT : 0 < T_H) :
    IsOpen (openHorizon s T_H) := by
  rcases eq_top_or_lt_top T_H with rfl | hT_top
  · rw [openHorizon_top]; exact isOpen_Ioi
  · have hp : 0 < T_H.toReal := ENNReal.toReal_pos hT.ne' hT_top.ne
    rw [← ENNReal.ofReal_toReal hT_top.ne, openHorizon_ofReal s hp]; exact isOpen_Ioo

private lemma differentiableAt_stateSpaceH1ToH
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    DifferentiableAt ℝ (fun τ ↦ stateSpaceH1ToH (wa₁ τ)) t := by
  obtain ⟨_, _, hc1, _⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hstrong
  exact (hc1.differentiableOn one_ne_zero).differentiableAt ((isOpen_openHorizon hT).mem_nhds ht)

private lemma toLp_stateSpaceH1ToH_fst_snd (wa : StateSpaceH1) :
    WithLp.toLp 1 ((stateSpaceH1ToH wa).fst, wa.snd) = stateSpaceH1ToH wa :=
  (WithLp.ofLp_injective 1) (Prod.ext rfl (stateSpaceH1ToH_snd wa).symm)

/-- Strong solutions are differentiable at every interior horizon time in their first (`L^2`)
component. -/
theorem IsControlledStrongSolOn.hasDerivAt_fst
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    HasDerivAt (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst)
      (deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t) t := by
  let projFst : StateSpaceH →L[ℝ] UnitIntervalL2 :=
    (ContinuousLinearMap.fst ℝ UnitIntervalL2 ℝ).comp
      (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t :=
    projFst.differentiableAt.comp t (differentiableAt_stateSpaceH1ToH hstrong hT ht)
  exact hd.hasDerivAt

/-- Strong solutions satisfy the boundary-control scalar ODE pointwise on `openHorizon s T_H`. -/
theorem IsControlledStrongSolOn.hasDerivAt_snd
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    HasDerivAt (fun τ ↦ (wa₁ τ).snd)
      ((1 - Real.pi ^ 2 / 4) * (wa₁ t).snd + G (stateSpaceH1ToH (wa₁ t))) t := by
  let projSnd : StateSpaceH →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ UnitIntervalL2 ℝ).comp
      (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).toContinuousLinearMap
  have hd_h : DifferentiableAt ℝ (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).snd) t :=
    projSnd.differentiableAt.comp t (differentiableAt_stateSpaceH1ToH hstrong hT ht)
  have hd : DifferentiableAt ℝ (fun τ ↦ (wa₁ τ).snd) t :=
    hd_h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (stateSpaceH1ToH_snd (wa₁ τ)).symm)
  obtain ⟨_, _, _, _, hpde⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hstrong
  have hode := (hpde t ht).2
  rw [stateSpaceH1ToH_snd] at hode
  exact hode ▸ hd.hasDerivAt

/-- Modal projection `τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 k⟫_ℝ` is differentiable
at every `t ∈ openHorizon s T_H` with derivative equal to the inner product with `deriv w t`. -/
theorem IsControlledStrongSolOn.hasDerivAt_modalCoeff
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) (k : ℕ) :
    HasDerivAt (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 k⟫_ℝ)
      ⟪deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t, dirichletSineL2 k⟫_ℝ t := by
  have h := (hstrong.hasDerivAt_fst hT ht).inner ℝ (hasDerivAt_const t (dirichletSineL2 k))
  simpa only [inner_zero_right, zero_add] using h

/-- Coordinate-wise modal ODE satisfied by every strong solution along each Dirichlet sine
mode. -/
theorem IsControlledStrongSolOn.modalCoeff_ode
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) (k : ℕ) :
    deriv (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 k⟫_ℝ) t +
        dirichletEigenvalue k * ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 k⟫_ℝ =
      ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 k⟫_ℝ +
        modalInputCoeff k * G (stateSpaceH1ToH (wa₁ t)) -
        ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst),
          dirichletSineL2 k⟫_ℝ := by
  obtain ⟨_, _, _, hwdom, hpde⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hstrong
  have hpde_t := (hpde t ht).1
  rw [stateSpaceH1ToH_snd] at hpde_t
  have hdw : deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t =
      TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen
          ⟨(stateSpaceH1ToH (wa₁ t)).fst, hwdom t ht⟩ +
        ((stateSpaceH1ToH (wa₁ t)).fst - boundaryLiftOp (G (stateSpaceH1ToH (wa₁ t))) -
          cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst)) :=
    eq_add_of_sub_eq' hpde_t
  rw [(hstrong.hasDerivAt_modalCoeff hT ht k).deriv, hdw]
  rw [inner_add_left, inner_sub_left, inner_sub_left,
    inner_dirichletLaplacianL2_dirichletSineL2 (hwdom t ht) k, boundaryLiftOp_apply,
    inner_smul_left, starRingEnd_apply, star_trivial, modalInputCoeff_def]
  ring

/-- `HasDerivAt` formulation of the coordinate-wise modal ODE. -/
theorem IsControlledStrongSolOn.hasDerivAt_modalCoeff_eq
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) (k : ℕ) :
    HasDerivAt (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 k⟫_ℝ)
      ((1 - dirichletEigenvalue k) * ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 k⟫_ℝ +
        modalInputCoeff k * G (stateSpaceH1ToH (wa₁ t)) -
        ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst),
          dirichletSineL2 k⟫_ℝ) t := by
  have hderiv := (hstrong.hasDerivAt_modalCoeff hT ht k).deriv
  have hode := hstrong.modalCoeff_ode hT ht k
  exact (hstrong.hasDerivAt_modalCoeff hT ht k).congr_deriv (by linarith)

/-- Open-loop finite-dimensional vector ODE for the first `N + 1` shifted modal coordinates under
an arbitrary feedback functional `G`. -/
theorem IsControlledStrongSolOn.hasDerivAt_shiftedLowFreqMap
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) (N : ℕ) :
    HasDerivAt (fun τ ↦ shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)))
      ((openLoopMatrix N).toEuclideanLin (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))) +
        G (stateSpaceH1ToH (wa₁ t)) • WithLp.toLp 2 (openLoopInputVec N) +
        modalForcingVec N (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd) t := by
  let e : (Fin (N + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
  have hpi : HasDerivAt
      (fun τ i ↦ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))).ofLp i)
      (((openLoopMatrix N).toEuclideanLin (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))) +
        G (stateSpaceH1ToH (wa₁ t)) • WithLp.toLp 2 (openLoopInputVec N) +
        modalForcingVec N (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd).ofLp) t := by
    rw [hasDerivAt_pi]
    intro i
    have hmat_coord : ∀ k : Fin (N + 1),
        ((openLoopMatrix N).toEuclideanLin
            (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t)))).ofLp k =
          openLoopEigenvalue N k * (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))).ofLp k := by
      intro k
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      change (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) (openLoopMatrix N)
        (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t)))).ofLp k = _
      rw [Matrix.ofLp_toEuclideanCLM, openLoopMatrix_def, Matrix.mulVec_diagonal]
    change HasDerivAt (fun τ ↦ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))).ofLp i)
      (((openLoopMatrix N).toEuclideanLin
          (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t)))).ofLp i +
        G (stateSpaceH1ToH (wa₁ t)) * openLoopInputVec N i +
        (modalForcingVec N (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd).ofLp i) t
    rw [hmat_coord i]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have ha : (fun τ ↦ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))).ofLp 0) =
          fun τ ↦ (wa₁ τ).snd := by
        ext τ; rw [shiftedLowFreqMap_apply, shiftedLowFreqVec_zero, stateSpaceH1ToH_snd]
      rw [ha, openLoopEigenvalue_zero, openLoopInputVec_zero, modalForcingVec_zero,
        shiftedLowFreqMap_apply, shiftedLowFreqVec_zero, stateSpaceH1ToH_snd, mul_one, add_zero]
      exact hstrong.hasDerivAt_snd hT ht
    · have hj : (fun τ ↦ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))).ofLp j.succ) =
          fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ := by
        ext τ; rw [shiftedLowFreqMap_apply, shiftedLowFreqVec_succ]
      rw [hj, openLoopEigenvalue_succ, openLoopInputVec_succ, modalForcingVec_succ,
        shiftedLowFreqMap_apply, shiftedLowFreqVec_succ,
        mul_comm (G (stateSpaceH1ToH (wa₁ t))) (modalInputCoeff j.1), ← sub_eq_add_neg]
      exact hstrong.hasDerivAt_modalCoeff_eq hT ht j.1
  have hcomp : HasDerivAt
      (fun τ ↦ e (fun i ↦ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))).ofLp i))
      (e (((openLoopMatrix N).toEuclideanLin
          (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))) +
        G (stateSpaceH1ToH (wa₁ t)) • WithLp.toLp 2 (openLoopInputVec N) +
        modalForcingVec N (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd).ofLp)) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  have he_eq : (fun τ ↦ e (fun i ↦ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))).ofLp i)) =
      fun τ ↦ shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)) :=
    funext fun τ ↦ (WithLp.ofLp_injective 2) rfl
  have hrhs_eq : e (((openLoopMatrix N).toEuclideanLin
        (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))) +
      G (stateSpaceH1ToH (wa₁ t)) • WithLp.toLp 2 (openLoopInputVec N) +
      modalForcingVec N (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd).ofLp) =
      (openLoopMatrix N).toEuclideanLin (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))) +
      G (stateSpaceH1ToH (wa₁ t)) • WithLp.toLp 2 (openLoopInputVec N) +
      modalForcingVec N (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd :=
    (WithLp.ofLp_injective 2) rfl
  rwa [he_eq, hrhs_eq] at hcomp

/-- Closed-loop low-frequency vector ODE under `shiftedModalFeedbackLaw lam`. -/
theorem IsControlledStrongSolOn.hasDerivAt_shiftedLowFreqMap_closedLoop
    {lam s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁)
    (hT : 0 < T_H) {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    HasDerivAt (fun τ ↦ shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ τ)))
      ((closedLoopMatrix lam).toEuclideanLin
          (shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t))) +
        modalForcingVec (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd) t := by
  set N := modalCutoffN lam
  set Y := shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))
  have hopen := hstrong.hasDerivAt_shiftedLowFreqMap hT ht N
  have hF_eq : (closedLoopMatrix lam).toEuclideanLin Y =
      (openLoopMatrix N).toEuclideanLin Y +
        shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) •
          WithLp.toLp 2 (openLoopInputVec N) := by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) (closedLoopMatrix lam) Y).ofLp i =
      (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) (openLoopMatrix N) Y).ofLp i +
        shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) * openLoopInputVec N i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, closedLoopMatrix_def,
      Matrix.add_mulVec, Pi.add_apply, shiftedModalFeedbackLaw_apply_eq_dotProduct]
    congr 1
    change (Matrix.vecMulVec (openLoopInputVec N) (ackermannGainVec lam) *ᵥ Y.ofLp) i = _
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
    ring
  rwa [← hF_eq] at hopen

/-! ### Section 3: Frequency Lyapunov Time Derivative -/

/-- Derivative of the quadratic form `τ ↦ ⟪Y τ, (lyapunovMatrix lam).toEuclideanLin (Y τ)⟫_ℝ`
using symmetry of `lyapunovMatrix lam`. -/
theorem hasDerivAt_inner_lyapunovMatrix_apply {lam : ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin (modalCutoffN lam + 1))}
    {Y' : EuclideanSpace ℝ (Fin (modalCutoffN lam + 1))} {t : ℝ} (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun τ ↦ ⟪Y τ, (lyapunovMatrix lam).toEuclideanLin (Y τ)⟫_ℝ)
      (2 * ⟪Y t, (lyapunovMatrix lam).toEuclideanLin Y'⟫_ℝ) t := by
  let P_clm : EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)) :=
    Matrix.toEuclideanCLM (n := Fin (modalCutoffN lam + 1)) (𝕜 := ℝ) (lyapunovMatrix lam)
  have hP_app : ∀ x, P_clm x = (lyapunovMatrix lam).toEuclideanLin x := fun x ↦ by
    dsimp only [P_clm]
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  have hPY := P_clm.hasFDerivAt.comp_hasDerivAt t hY
  have hquad := hY.inner ℝ hPY
  have hfun : (fun τ ↦ ⟪Y τ, (⇑P_clm ∘ Y) τ⟫_ℝ) =
      fun τ ↦ ⟪Y τ, (lyapunovMatrix lam).toEuclideanLin (Y τ)⟫_ℝ := by
    ext τ
    exact congrArg (⟪Y τ, ·⟫_ℝ) (hP_app (Y τ))
  have hsymm : ((lyapunovMatrix lam).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_lyapunovMatrix lam)
  rw [← hfun]
  refine hquad.congr_deriv ?_
  have hflip : ⟪Y', (lyapunovMatrix lam).toEuclideanLin (Y t)⟫_ℝ =
      ⟪Y t, (lyapunovMatrix lam).toEuclideanLin Y'⟫_ℝ :=
    (real_inner_comm _ _).trans (hsymm (Y t) Y')
  rw [Function.comp_apply, hP_app Y', hP_app (Y t), hflip, two_mul]

/-- Algebraic identity `2 ⟪y, P (F y)⟫ = -‖y‖^2 - 2 λ ⟪y, P y⟫` from the shifted Lyapunov
equation `Fᵀ P + P F + 2 λ P = -I`. -/
theorem two_mul_inner_lyapunovMatrix_closedLoopMatrix {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam)
    (y : EuclideanSpace ℝ (Fin (modalCutoffN lam + 1))) :
    2 * ⟪y, (lyapunovMatrix lam).toEuclideanLin ((closedLoopMatrix lam).toEuclideanLin y)⟫_ℝ =
      -‖y‖ ^ 2 - 2 * lam * ⟪y, (lyapunovMatrix lam).toEuclideanLin y⟫_ℝ := by
  set P := lyapunovMatrix lam
  set F := closedLoopMatrix lam
  have hsymm : (P.toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_lyapunovMatrix lam)
  have h1 : ⟪y, P.toEuclideanLin (F.toEuclideanLin y)⟫_ℝ = y.ofLp ⬝ᵥ (P * F) *ᵥ y.ofLp := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change ⟪y, Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ) P
      (Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ) F y)⟫_ℝ = _
    rw [Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have h2 : ⟪y, P.toEuclideanLin (F.toEuclideanLin y)⟫_ℝ = y.ofLp ⬝ᵥ (Fᵀ * P) *ᵥ y.ofLp := by
    rw [real_inner_comm, hsymm (F.toEuclideanLin y) y,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change ⟪Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ) F y,
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ) P y⟫_ℝ = _
    rw [Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      ← Matrix.vecMul_transpose F y.ofLp, ← Matrix.dotProduct_mulVec y.ofLp Fᵀ (P *ᵥ y.ofLp),
      Matrix.mulVec_mulVec]
  have hP : ⟪y, P.toEuclideanLin y⟫_ℝ = y.ofLp ⬝ᵥ P *ᵥ y.ofLp := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.inner_toEuclideanCLM P y y
  have hnorm : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
  have hlyap := congrArg (fun M ↦ y.ofLp ⬝ᵥ M *ᵥ y.ofLp) (lyapunov_eq_closedLoopMatrix hlam)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at hlyap
  dsimp only [P, F] at h1 h2 hP ⊢
  rw [← h1, ← h2, ← hP, ← hnorm] at hlyap
  linarith

/-- Derivative of the low-frequency quadratic Lyapunov energy along a closed-loop strong
solution. -/
theorem IsControlledStrongSolOn.hasDerivAt_lowFreqLyapunov
    {lam s : ℝ} (hlam : 2 * Real.pi ^ 2 < lam)
    {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁)
    (hT : 0 < T_H) {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    HasDerivAt (fun τ ↦
        ⟪shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ τ)),
          (lyapunovMatrix lam).toEuclideanLin
            (shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ τ)))⟫_ℝ)
      (-‖shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t))‖ ^ 2 -
        2 * lam * ⟪shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)),
          (lyapunovMatrix lam).toEuclideanLin
            (shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)))⟫_ℝ +
        2 * ⟪shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)),
          (lyapunovMatrix lam).toEuclideanLin
            (modalForcingVec (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd)⟫_ℝ)
      t := by
  have hquad := hasDerivAt_inner_lyapunovMatrix_apply
    (hstrong.hasDerivAt_shiftedLowFreqMap_closedLoop hT ht)
  refine hquad.congr_deriv ?_
  rw [map_add, inner_add_right, mul_add,
    two_mul_inner_lyapunovMatrix_closedLoopMatrix hlam]

/-- Derivative of `‖w(τ)‖_{L^2}^2` along a strong solution. -/
theorem IsControlledStrongSolOn.hasDerivAt_norm_sq_fst
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    HasDerivAt (fun τ ↦ ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2)
      (2 * ⟪deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t, (stateSpaceH1ToH (wa₁ t)).fst⟫_ℝ)
      t := by
  have h := (hstrong.hasDerivAt_fst hT ht).norm_sq
  rwa [real_inner_comm] at h

/-- Parseval decomposition of `2 ⟪w_t, w⟫ - ∑_{j < N} 2 w_j (w_j)_t` into the high-frequency
modal series along any strong solution. -/
theorem IsControlledStrongSolOn.two_mul_inner_deriv_sub_lowFreq_sum
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) (N : ℕ) :
    2 * ⟪deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t, (stateSpaceH1ToH (wa₁ t)).fst⟫_ℝ -
        ∑ j : Fin N, 2 * ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 j.1⟫_ℝ *
          deriv (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ) t =
      2 * ∑' k : ℕ, ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (N + k)⟫_ℝ *
        ((1 - dirichletEigenvalue (N + k)) *
            ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * G (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst),
            dirichletSineL2 (N + k)⟫_ℝ) := by
  set w := (stateSpaceH1ToH (wa₁ t)).fst
  set dw := deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t
  have hparseval := dirichletSineBasis.hasSum_inner_mul_inner dw w
  have hsum_term : HasSum (fun k : ℕ ↦ ⟪w, dirichletSineL2 k⟫_ℝ * ⟪dw, dirichletSineL2 k⟫_ℝ)
      ⟪dw, w⟫_ℝ := by
    refine hparseval.congr_fun fun k ↦ ?_
    rw [dirichletSineBasis_apply, mul_comm]
    congr 1
    exact real_inner_comm _ _
  have htail := (hasSum_nat_add_iff' N).mpr hsum_term
  have hcongr1 : ∑ j : Fin N, ⟪w, dirichletSineL2 j.1⟫_ℝ *
        deriv (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ) t =
      ∑ j ∈ Finset.range N, ⟪w, dirichletSineL2 j⟫_ℝ * ⟪dw, dirichletSineL2 j⟫_ℝ := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hstrong.hasDerivAt_modalCoeff hT ht j.1).deriv]
  have htail_eq : ⟪dw, w⟫_ℝ - ∑ j : Fin N, ⟪w, dirichletSineL2 j.1⟫_ℝ *
        deriv (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ) t =
      ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ * ⟪dw, dirichletSineL2 (N + k)⟫_ℝ := by
    rw [hcongr1, ← htail.tsum_eq]
    exact tsum_congr fun k ↦ by rw [add_comm k N]
  have hode_tsum : ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ * ⟪dw, dirichletSineL2 (N + k)⟫_ℝ =
      ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ *
        ((1 - dirichletEigenvalue (N + k)) * ⟪w, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * G (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + w), dirichletSineL2 (N + k)⟫_ℝ) := by
    refine tsum_congr fun k ↦ ?_
    have hdk : ⟪dw, dirichletSineL2 (N + k)⟫_ℝ =
        (1 - dirichletEigenvalue (N + k)) * ⟪w, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * G (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + w), dirichletSineL2 (N + k)⟫_ℝ := by
      have h1 := (hstrong.hasDerivAt_modalCoeff hT ht (N + k)).deriv
      have h2 := hstrong.modalCoeff_ode hT ht (N + k)
      linarith
    rw [hdk]
  rw [← hode_tsum, ← htail_eq, mul_sub, Finset.mul_sum]
  refine congrArg (2 * ⟪dw, w⟫_ℝ - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Derivative of the high-frequency tail energy `∑' k, ⟪w(t), φ_{N+k}⟫^2` obtained by
differentiating `‖w(t)‖_{L^2}^2 - ∑ j : Fin N, ⟪w(t), φ_j⟫^2`. -/
theorem IsControlledStrongSolOn.hasDerivAt_highFreqEnergy
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) (hT : 0 < T_H)
    {t : ℝ} (ht : t ∈ openHorizon s T_H) (N : ℕ) :
    HasDerivAt (fun τ ↦ ∑' k : ℕ, ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 (N + k)⟫_ℝ ^ 2)
      (2 * ∑' k : ℕ, ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (N + k)⟫_ℝ *
        ((1 - dirichletEigenvalue (N + k)) *
            ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * G (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst),
            dirichletSineL2 (N + k)⟫_ℝ)) t := by
  have hfun_eq : (fun τ ↦ ∑' k : ℕ,
        ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 (N + k)⟫_ℝ ^ 2) =
      fun τ ↦ ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2 -
        ∑ j : Fin N, ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ ^ 2 := by
    ext τ
    linarith [(norm_sq_eq_lowFreq_sum_add_highFreq_tsum N (stateSpaceH1ToH (wa₁ τ)).fst).2]
  have hlow_sum : HasDerivAt
      (fun τ ↦ ∑ j : Fin N, ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ ^ 2)
      (∑ j : Fin N, 2 * ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 j.1⟫_ℝ *
        deriv (fun τ ↦ ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ) t) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hd := hstrong.hasDerivAt_modalCoeff hT ht j.1
    refine (hd.pow 2).congr_deriv ?_
    rw [hd.deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [hfun_eq, ← hstrong.two_mul_inner_deriv_sub_lowFreq_sum hT ht N]
  exact (hstrong.hasDerivAt_norm_sq_fst hT ht).sub hlow_sum

/-- **Frequency Lyapunov time-derivative identity** (`\eqref{V-along-traj-L2}`): along any strong
solution under `shiftedModalFeedbackLaw lam` with `2 π^2 < λ`, `V(t)` is differentiable at every
`t ∈ openHorizon s T_H` with exact derivative balancing low-frequency decay, cubic cross terms,
and high-frequency modal dissipation. -/
theorem IsControlledStrongSolOn.hasDerivAt_frequencyLyapunov
    {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) (γ : ℝ)
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁)
    (hT : 0 < T_H) {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    HasDerivAt (fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd)
      (-2 * lam * frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd -
        γ * ‖shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t))‖ ^ 2 +
        2 * γ * ⟪shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)),
          (lyapunovMatrix lam).toEuclideanLin
            (modalForcingVec (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd)⟫_ℝ +
        2 * ∑' k : ℕ, ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ *
          ((1 + lam - dirichletEigenvalue (modalCutoffN lam + k)) *
              ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ +
            modalInputCoeff (modalCutoffN lam + k) *
              shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) -
            ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst),
              dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ)) t := by
  set N := modalCutoffN lam
  set w := (stateSpaceH1ToH (wa₁ t)).fst
  set dw := deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t
  set P := lyapunovMatrix lam
  have hV_eq : (fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd) =
      fun τ ↦ γ * ⟪shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)),
          P.toEuclideanLin (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)))⟫_ℝ +
        ∑' k : ℕ, ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 (N + k)⟫_ℝ ^ 2 := by
    ext τ; rw [frequencyLyapunov_def, toLp_stateSpaceH1ToH_fst_snd]
  have hlow := (hstrong.hasDerivAt_lowFreqLyapunov hlam hT ht).const_mul γ
  have hhigh := hstrong.hasDerivAt_highFreqEnergy hT ht N
  have htail_sq_sum : Summable (fun k : ℕ ↦ ⟪w, dirichletSineL2 (N + k)⟫_ℝ ^ 2) := by
    have h := (summable_nat_add_iff N).mpr (norm_sq_eq_lowFreq_sum_add_highFreq_tsum N w).1
    exact h.congr fun k ↦ by rw [add_comm]
  have htail_lam_sum : Summable (fun k : ℕ ↦ lam * ⟪w, dirichletSineL2 (N + k)⟫_ℝ ^ 2) :=
    htail_sq_sum.mul_left lam
  have htail_dw_sum : Summable (fun k : ℕ ↦ ⟪w, dirichletSineL2 (N + k)⟫_ℝ *
      ⟪dw, dirichletSineL2 (N + k)⟫_ℝ) := by
    have hraw := (summable_nat_add_iff N).mpr (dirichletSineBasis.summable_inner_mul_inner dw w)
    exact hraw.congr fun k ↦ by
      rw [dirichletSineBasis_apply, add_comm k N, mul_comm]
      congr 1
      exact real_inner_comm _ _
  have htail_ode_sum : Summable (fun k : ℕ ↦ ⟪w, dirichletSineL2 (N + k)⟫_ℝ *
      ((1 - dirichletEigenvalue (N + k)) * ⟪w, dirichletSineL2 (N + k)⟫_ℝ +
        modalInputCoeff (N + k) * shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) -
        ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + w), dirichletSineL2 (N + k)⟫_ℝ)) := by
    refine htail_dw_sum.congr fun k ↦ ?_
    have h1 := (hstrong.hasDerivAt_modalCoeff hT ht (N + k)).deriv
    have h2 := hstrong.modalCoeff_ode hT ht (N + k)
    have hdk : ⟪dw, dirichletSineL2 (N + k)⟫_ℝ =
        (1 - dirichletEigenvalue (N + k)) * ⟪w, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + w), dirichletSineL2 (N + k)⟫_ℝ := by
      linarith
    rw [hdk]
  have htsum_split : (∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ *
        ((1 + lam - dirichletEigenvalue (N + k)) * ⟪w, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + w), dirichletSineL2 (N + k)⟫_ℝ)) =
      (∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ *
        ((1 - dirichletEigenvalue (N + k)) * ⟪w, dirichletSineL2 (N + k)⟫_ℝ +
          modalInputCoeff (N + k) * shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) -
          ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + w), dirichletSineL2 (N + k)⟫_ℝ)) +
        lam * ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ ^ 2 := by
    rw [← tsum_mul_left, ← htail_ode_sum.tsum_add htail_lam_sum]
    refine tsum_congr fun k ↦ ?_; ring
  rw [hV_eq]
  refine (hlow.add hhigh).congr_deriv ?_
  rw [htsum_split, frequencyLyapunov_def, toLp_stateSpaceH1ToH_fst_snd]
  ring

/-- Pointwise `deriv` equation `V'(t) + 2 λ V(t) = ...` along a closed-loop strong solution. -/
theorem IsControlledStrongSolOn.deriv_frequencyLyapunov_add_two_mul
    {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) (γ : ℝ)
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁)
    (hT : 0 < T_H) {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    deriv (fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd) t +
        2 * lam * frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd =
      -γ * ‖shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t))‖ ^ 2 +
        2 * γ * ⟪shiftedLowFreqMap (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)),
          (lyapunovMatrix lam).toEuclideanLin
            (modalForcingVec (modalCutoffN lam) (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd)⟫_ℝ +
        2 * ∑' k : ℕ, ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ *
          ((1 + lam - dirichletEigenvalue (modalCutoffN lam + k)) *
              ⟪(stateSpaceH1ToH (wa₁ t)).fst, dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ +
            modalInputCoeff (modalCutoffN lam + k) *
              shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t)) -
            ⟪cubicNemytskiiL2 (boundaryLiftOp (wa₁ t).snd + (stateSpaceH1ToH (wa₁ t)).fst),
              dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ) := by
  have hd := (hstrong.hasDerivAt_frequencyLyapunov hlam γ hT ht).deriv
  linarith

end Papers.arxiv_2607_03031
end
