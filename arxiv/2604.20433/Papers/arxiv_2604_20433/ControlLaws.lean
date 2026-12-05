module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20433.SymmetryAndAdmissible

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Normalizing Control Laws and Finite-Horizon Optimal Control

Formalization of Section 5 (`sec:section_2`, `subsec:section_2A`, `subsec:section_2B`, and the
finite-horizon portion of `subsec:section_2C`) of Baroncini, Gharesifard, and Notarstefano
(`arXiv:2604.20433`):

1. Output-stabilization dynamics `rewardOrbitTrajectory`, the explicit linear left inverse
   `rewardShiftLeftInv` of `rewardShiftOp`, `IsAdmissibleControl`, `IsNormalizingControl`, and
   the characterization `isNormalizingControl_iff_tendsto_sum`
   (`prop:necessary_sufficien_condition_for_normalizing_control`).
2. Three normalizing feedback laws:
   - Ideal output-feedback `idealFeedbackControl` (`def:ideal_output_feedback`),
   - Full-output feedback `fullOutputControl` (`def:MFRBS`) with value-iteration equivalence and
     geometric convergence, and
   - Safe reward-balancing `safeRBFeedback` / `safeRBControl` (`eq:safe_reward_balancing`) with
     nonpositivity preservation, geometric value contraction, and componentwise minimum
     characterization `prop:rbs_components_property`.
3. Finite-horizon optimal control problem `FiniteOCPFeasible` / `finiteOCPCost`, linear
   constraints `(idealConstraintP, idealConstraintQ)`, and unique optimality of the ideal
   control sequence `prop:ideal_feedback_control_optimality`.

## Source correspondence

- `main_on_rb_methods.tex`, Section 5 (`\label{sec:section_2}`, and `\label{subsec:section_2C}`
  up to
  `\label{prop:ideal_feedback_control_optimality}`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set

namespace Papers.arxiv_2604_20433

section SystemDynamicsAndNormalizing

variable {X U : Type*} [Fintype X]

/-- State trajectory `R_t` of the linear system `R_{t+1} = ℓ_{Δ_t}(R_t) = R_t + B Δ_t`
starting from `r₀ : U → ℝ` under control sequence `Δ : ℕ → X → ℝ`. -/
def rewardOrbitTrajectory (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) : ℕ → (U → ℝ)
  | 0 => r₀
  | t + 1 => rewardTransform proj f γ (Δ t) (rewardOrbitTrajectory proj f γ r₀ Δ t)

@[simp]
lemma rewardOrbitTrajectory_zero (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) :
    rewardOrbitTrajectory proj f γ r₀ Δ 0 = r₀ := by rfl

@[simp]
lemma rewardOrbitTrajectory_succ (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    rewardOrbitTrajectory proj f γ r₀ Δ (t + 1) =
      rewardTransform proj f γ (Δ t) (rewardOrbitTrajectory proj f γ r₀ Δ t) := by rfl

lemma rewardOrbitTrajectory_succ_eq_inputMatrix (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    rewardOrbitTrajectory proj f γ r₀ Δ (t + 1) =
      rewardOrbitTrajectory proj f γ r₀ Δ t + inputMatrix proj f γ *ᵥ Δ t := by
  rw [rewardOrbitTrajectory_succ, rewardTransform_def, inputMatrix_mulVec]

/-- Closed form `R_t = ℓ_{∑_{τ < t} Δ_τ}(r₀)` for the orbit trajectory. -/
theorem rewardOrbitTrajectory_eq_rewardTransform_sum (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    rewardOrbitTrajectory proj f γ r₀ Δ t =
      rewardTransform proj f γ (∑ τ ∈ Finset.range t, Δ τ) r₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rewardOrbitTrajectory_succ, ih, Finset.sum_range_succ, add_comm, rewardTransform_add]

theorem optValue_rewardOrbitTrajectory [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    optValue proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ t) =
      optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, Δ τ := by
  rw [rewardOrbitTrajectory_eq_rewardTransform_sum, optValue_rewardTransform]

theorem optValue_rewardOrbitTrajectory_succ [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    optValue proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ (t + 1)) =
      optValue proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ t) - Δ t := by
  rw [rewardOrbitTrajectory_succ, optValue_rewardTransform]

theorem normalProj_rewardOrbitTrajectory [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    normalProj proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ t) =
      normalProj proj f hγ₀ hγ₁ r₀ := by
  rw [rewardOrbitTrajectory_eq_rewardTransform_sum, normalProj_rewardTransform]

/-- Error coordinates `R_t - R̄ = -b(v^*_{r₀} - ∑_{τ < t} Δ_τ)`
(Equation `eq:dynamics_error_coordinates`). -/
theorem rewardOrbitTrajectory_error_eq [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) (t : ℕ) :
    rewardOrbitTrajectory proj f γ r₀ Δ t - normalProj proj f hγ₀ hγ₁ r₀ =
      -rewardShiftOp proj f γ (optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, Δ τ) := by
  rw [rewardOrbitTrajectory_eq_rewardTransform_sum, normalProj_def, rewardTransform_def,
    rewardTransform_def, rewardShiftOp_sub]
  abel

/-- Explicit linear left inverse `-(1 - γ F_π)⁻¹ Π_π` of `rewardShiftLinear proj f γ`
constructed from an arbitrary deterministic stationary policy `π`. -/
def rewardShiftLeftInv [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (γ : ℝ) :
    (U → ℝ) →ₗ[ℝ] (X → ℝ) :=
  let π : Policy proj := Classical.arbitrary (Policy proj)
  Matrix.mulVecLin (-((1 - γ • policyTransMatrix f π)⁻¹ * policyMatrix π))

theorem rewardShiftLeftInv_rewardShiftOp [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (δ : X → ℝ) :
    rewardShiftLeftInv proj f γ (rewardShiftOp proj f γ δ) = δ := by
  let π : Policy proj := Classical.arbitrary (Policy proj)
  change (-((1 - γ • policyTransMatrix f π)⁻¹ * policyMatrix π)) *ᵥ
    rewardShiftOp proj f γ δ = δ
  rw [← inputMatrix_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    policyMatrix_mul_inputMatrix, Matrix.mul_neg, Matrix.neg_mulVec, neg_neg]
  have hdet : IsUnit (1 - γ • policyTransMatrix f π).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_policyTransMatrix f π hγ₀ hγ₁)
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma continuous_rewardShiftLeftInv [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (γ : ℝ) :
    Continuous (rewardShiftLeftInv proj f γ) := by
  let π : Policy proj := Classical.arbitrary (Policy proj)
  let M : Matrix X U ℝ := -((1 - γ • policyTransMatrix f π)⁻¹ * policyMatrix π)
  change Continuous fun w : U → ℝ ↦ M *ᵥ w
  refine continuous_pi fun x ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  classical
  have hcont : ∀ s : Finset U, Continuous fun w : U → ℝ ↦ ∑ u ∈ s, M x u * w u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply a)).add ih
  exact hcont Finset.univ

/-- A control sequence `Δ : ℕ → X → ℝ` is admissible from `r₀` iff `Δ t ∈ 𝒜_{γ f}(R_t)` for
every `t : ℕ`. -/
def IsAdmissibleControl [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) : Prop :=
  ∀ t : ℕ, Δ t ∈ admissibleSet proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ t)

lemma isAdmissibleControl_iff [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) :
    IsAdmissibleControl proj f hγ₀ hγ₁ r₀ Δ ↔
      ∀ t : ℕ, Δ t ∈ admissibleSet proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ t) :=
  Iff.rfl

/-- A control sequence `Δ : ℕ → X → ℝ` is normalizing from `r₀` iff the state trajectory
`R_t` converges to the normal representative `normalProj proj f hγ₀ hγ₁ r₀`. -/
def IsNormalizingControl [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) : Prop :=
  Tendsto (rewardOrbitTrajectory proj f γ r₀ Δ) atTop (nhds (normalProj proj f hγ₀ hγ₁ r₀))

lemma isNormalizingControl_iff [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) :
    IsNormalizingControl proj f hγ₀ hγ₁ r₀ Δ ↔
      Tendsto (rewardOrbitTrajectory proj f γ r₀ Δ) atTop
        (nhds (normalProj proj f hγ₀ hγ₁ r₀)) :=
  Iff.rfl

/-- Proposition `cor:necessary_sufficien_condition_for_normalizing_control`: a control law
`t ↦ Δ_t` is normalizing iff its partial sums `∑_{τ < t} Δ_τ` converge to `v^*_{r₀}`. -/
theorem isNormalizingControl_iff_tendsto_sum [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) :
    IsNormalizingControl proj f hγ₀ hγ₁ r₀ Δ ↔
      Tendsto (fun t ↦ ∑ τ ∈ Finset.range t, Δ τ) atTop
        (nhds (optValue proj f hγ₀ hγ₁ r₀)) := by
  constructor
  · intro hnorm
    have hdiff : Tendsto (fun t ↦ rewardOrbitTrajectory proj f γ r₀ Δ t -
        normalProj proj f hγ₀ hγ₁ r₀) atTop (nhds 0) := by
      simpa [sub_self] using hnorm.sub (tendsto_const_nhds (x := normalProj proj f hγ₀ hγ₁ r₀))
    have hcont : Tendsto (rewardShiftLeftInv proj f γ) (nhds 0) (nhds 0) := by
      simpa only [map_zero] using (continuous_rewardShiftLeftInv proj f γ).tendsto 0
    have hinv := hcont.comp hdiff
    have hneg : Tendsto (fun t ↦ -(optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, Δ τ))
        atTop (nhds 0) := by
      refine hinv.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      rw [rewardOrbitTrajectory_error_eq proj f hγ₀ hγ₁, map_neg,
        rewardShiftLeftInv_rewardShiftOp proj f hγ₀ hγ₁]
    have hsub : Tendsto (fun t ↦ optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, Δ τ)
        atTop (nhds 0) := by
      simpa only [neg_neg, neg_zero] using hneg.neg
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := optValue proj f hγ₀ hγ₁ r₀)).sub hsub
  · intro hsum
    have hshift : Tendsto (fun t ↦ rewardTransform proj f γ (∑ τ ∈ Finset.range t, Δ τ) r₀)
        atTop (nhds (rewardTransform proj f γ (optValue proj f hγ₀ hγ₁ r₀) r₀)) := by
      simp_rw [rewardTransform_def]
      exact tendsto_const_nhds.add ((continuous_rewardShiftOp proj f γ).tendsto _ |>.comp hsum)
    rw [← normalProj_def] at hshift
    exact hshift.congr fun t ↦ (rewardOrbitTrajectory_eq_rewardTransform_sum proj f γ r₀ Δ t).symm

/-- Reverse-triangle estimate `‖v^*_r‖ ≤ ‖hmax proj r‖ / (1 - γ)` for any reward `r`. -/
theorem norm_optValue_le_norm_hmax_div [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) :
    ‖optValue proj f hγ₀ hγ₁ r‖ ≤ ‖hmax proj r‖ / (1 - γ) := by
  have htri : ‖optValue proj f hγ₀ hγ₁ r‖ ≤
      ‖optValue proj f hγ₀ hγ₁ r - hmax proj r‖ + ‖hmax proj r‖ := by
    simpa [sub_add_cancel] using norm_add_le (optValue proj f hγ₀ hγ₁ r - hmax proj r)
      (hmax proj r)
  have hsub := norm_optValue_sub_hmax_le proj f hγ₀ hγ₁ r
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [le_div_iff₀ h1γ]
  linarith

/-- Equivalence between normalization (`R_t → normalProj r₀`) and vanishing of the output
`hmax proj (R_t) → 0`. -/
theorem isNormalizingControl_iff_tendsto_hmax [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (Δ : ℕ → X → ℝ) :
    IsNormalizingControl proj f hγ₀ hγ₁ r₀ Δ ↔
      Tendsto (fun t ↦ hmax proj (rewardOrbitTrajectory proj f γ r₀ Δ t)) atTop (nhds 0) := by
  constructor
  · intro hnorm
    have h0 : hmax proj (normalProj proj f hγ₀ hγ₁ r₀) = 0 :=
      (mem_normalSet_iff proj _).mp (normalProj_mem_normalSet proj f hγ₀ hγ₁ r₀)
    rw [← h0]
    exact (continuous_hmax proj).tendsto _ |>.comp hnorm
  · intro hhmax
    rw [isNormalizingControl_iff_tendsto_sum]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hnorm_hmax : Tendsto (fun t ↦ ‖hmax proj (rewardOrbitTrajectory proj f γ r₀ Δ t)‖ /
        (1 - γ)) atTop (nhds 0) := by
      have h := (hhmax.norm.div_const (1 - γ))
      simpa only [norm_zero, zero_div] using h
    have hnorm_v : Tendsto (fun t ↦ ‖optValue proj f hγ₀ hγ₁
        (rewardOrbitTrajectory proj f γ r₀ Δ t)‖) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_hmax
        (fun t ↦ norm_nonneg _) (fun t ↦ norm_optValue_le_norm_hmax_div proj f hγ₀ hγ₁ _)
    have hv : Tendsto (fun t ↦ optValue proj f hγ₀ hγ₁ (rewardOrbitTrajectory proj f γ r₀ Δ t))
        atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_v
    have hv' : Tendsto (fun t ↦ optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, Δ τ)
        atTop (nhds 0) :=
      hv.congr fun t ↦ optValue_rewardOrbitTrajectory proj f hγ₀ hγ₁ r₀ Δ t
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := optValue proj f hγ₀ hγ₁ r₀)).sub hv'

/-- Closed-loop trajectory generated by a feedback control law `fb : (U → ℝ) → (X → ℝ)`. -/
def feedbackTrajectory (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (fb : (U → ℝ) → (X → ℝ)) (r₀ : U → ℝ) : ℕ → (U → ℝ)
  | 0 => r₀
  | t + 1 =>
    let r := feedbackTrajectory proj f γ fb r₀ t
    rewardTransform proj f γ (fb r) r

@[simp]
lemma feedbackTrajectory_zero (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (fb : (U → ℝ) → (X → ℝ)) (r₀ : U → ℝ) :
    feedbackTrajectory proj f γ fb r₀ 0 = r₀ := by rfl

@[simp]
lemma feedbackTrajectory_succ (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (fb : (U → ℝ) → (X → ℝ)) (r₀ : U → ℝ) (t : ℕ) :
    feedbackTrajectory proj f γ fb r₀ (t + 1) =
      rewardTransform proj f γ (fb (feedbackTrajectory proj f γ fb r₀ t))
        (feedbackTrajectory proj f γ fb r₀ t) := by rfl

/-- Open-loop control sequence induced by a feedback law `fb : (U → ℝ) → (X → ℝ)`. -/
def feedbackControl (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (fb : (U → ℝ) → (X → ℝ)) (r₀ : U → ℝ) (t : ℕ) : X → ℝ :=
  fb (feedbackTrajectory proj f γ fb r₀ t)

@[simp]
lemma feedbackControl_apply (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (fb : (U → ℝ) → (X → ℝ)) (r₀ : U → ℝ) (t : ℕ) :
    feedbackControl proj f γ fb r₀ t = fb (feedbackTrajectory proj f γ fb r₀ t) := by rfl

lemma feedbackTrajectory_eq_rewardOrbitTrajectory (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (fb : (U → ℝ) → (X → ℝ)) (r₀ : U → ℝ) :
    feedbackTrajectory proj f γ fb r₀ =
      rewardOrbitTrajectory proj f γ r₀ (feedbackControl proj f γ fb r₀) := by
  ext t u
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    have ihfun : feedbackTrajectory proj f γ fb r₀ t =
        rewardOrbitTrajectory proj f γ r₀ (feedbackControl proj f γ fb r₀) t := funext ih
    rw [feedbackTrajectory_succ, rewardOrbitTrajectory_succ, feedbackControl_apply, ihfun]

end SystemDynamicsAndNormalizing

section ThreeNormalizingControlLaws

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

/-- Ideal normalizing input sequence `Δ₀ = v^*_{r₀}` and `Δ_t = 0` for `t > 0`
(Definition `def:ideal_output_feedback`, Equation `eq:ideal_input_sequence`). -/
def idealFeedbackControl (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) (t : ℕ) : X → ℝ :=
  if t = 0 then optValue proj f hγ₀ hγ₁ r₀ else 0

lemma idealFeedbackControl_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) :
    idealFeedbackControl proj f hγ₀ hγ₁ r₀ =
      fun t ↦ if t = 0 then optValue proj f hγ₀ hγ₁ r₀ else 0 := by rfl

@[simp]
lemma idealFeedbackControl_zero (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) :
    idealFeedbackControl proj f hγ₀ hγ₁ r₀ 0 = optValue proj f hγ₀ hγ₁ r₀ := by rfl

@[simp]
lemma idealFeedbackControl_succ (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) (t : ℕ) :
    idealFeedbackControl proj f hγ₀ hγ₁ r₀ (t + 1) = 0 := by rfl

theorem feedbackTrajectory_optValue_succ (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) (t : ℕ) :
    feedbackTrajectory proj f γ (optValue proj f hγ₀ hγ₁) r₀ (t + 1) =
      normalProj proj f hγ₀ hγ₁ r₀ := by
  induction t with
  | zero =>
    rw [feedbackTrajectory_succ, feedbackTrajectory_zero, normalProj_def]
  | succ t ih =>
    rw [feedbackTrajectory_succ, ih]
    have h0 : optValue proj f hγ₀ hγ₁ (normalProj proj f hγ₀ hγ₁ r₀) = 0 :=
      (isNormalMDP_iff proj f hγ₀ hγ₁ _).mp ((mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ _).mp
        (normalProj_mem_normalSet proj f hγ₀ hγ₁ r₀))
    rw [h0, rewardTransform_zero]

theorem feedbackControl_optValue_eq_ideal (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) :
    feedbackControl proj f γ (optValue proj f hγ₀ hγ₁) r₀ =
      idealFeedbackControl proj f hγ₀ hγ₁ r₀ := by
  ext t x
  cases t with
  | zero => simp
  | succ t =>
    rw [feedbackControl_apply, feedbackTrajectory_optValue_succ, idealFeedbackControl_succ]
    have h0 : optValue proj f hγ₀ hγ₁ (normalProj proj f hγ₀ hγ₁ r₀) = 0 :=
      (isNormalMDP_iff proj f hγ₀ hγ₁ _).mp ((mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ _).mp
        (normalProj_mem_normalSet proj f hγ₀ hγ₁ r₀))
    rw [h0]

theorem idealFeedbackControl_trajectory_succ (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (t : ℕ) :
    rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀) (t + 1) =
      normalProj proj f hγ₀ hγ₁ r₀ := by
  rw [← feedbackControl_optValue_eq_ideal, ← feedbackTrajectory_eq_rewardOrbitTrajectory,
    feedbackTrajectory_optValue_succ]

theorem idealFeedbackControl_isNormalMDP_succ (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (t : ℕ) :
    IsNormalMDP proj f hγ₀ hγ₁
      (rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀) (t + 1)) := by
  rw [idealFeedbackControl_trajectory_succ]
  exact (mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ _).mp
    (normalProj_mem_normalSet proj f hγ₀ hγ₁ r₀)

/-- The ideal output-feedback control law is admissible, normalizes the MDP in one step, and is
normalizing from any initial reward `r₀`. -/
theorem idealFeedbackControl_admissible_and_normalizing (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) :
    IsAdmissibleControl proj f hγ₀ hγ₁ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀) ∧
      IsNormalizingControl proj f hγ₀ hγ₁ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · cases t with
    | zero =>
      rw [rewardOrbitTrajectory_zero, idealFeedbackControl_zero]
      exact optValue_mem_admissibleSet proj f hγ₀ hγ₁ r₀
    | succ t =>
      rw [idealFeedbackControl_trajectory_succ, idealFeedbackControl_succ]
      have hnp : ∀ u, normalProj proj f hγ₀ hγ₁ r₀ u ≤ 0 := by
        rw [normalProj_def]
        exact (ideal_transformation proj f hγ₀ hγ₁ r₀).1
      exact zero_mem_admissibleSet proj f hγ₀ hγ₁ hnp
  · rw [isNormalizingControl_iff]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact idealFeedbackControl_trajectory_succ proj f hγ₀ hγ₁ r₀ k

/-- State trajectory of the full-output feedback (MFRBS) control law `Δ_t = hmax(R_t)`
(Definition `def:MFRBS`). -/
def fullOutputTraj (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) : ℕ → (U → ℝ) :=
  feedbackTrajectory proj f γ (hmax proj) r₀

lemma fullOutputTraj_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) :
    fullOutputTraj proj f γ r₀ = feedbackTrajectory proj f γ (hmax proj) r₀ := by rfl

@[simp]
lemma fullOutputTraj_zero (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) :
    fullOutputTraj proj f γ r₀ 0 = r₀ := by rfl

@[simp]
lemma fullOutputTraj_succ (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    fullOutputTraj proj f γ r₀ (t + 1) =
      rewardTransform proj f γ (hmax proj (fullOutputTraj proj f γ r₀ t))
        (fullOutputTraj proj f γ r₀ t) := by rfl

/-- Control sequence of the full-output feedback (MFRBS) method (Definition `def:MFRBS`). -/
def fullOutputControl (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) : X → ℝ :=
  feedbackControl proj f γ (hmax proj) r₀ t

lemma fullOutputControl_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) :
    fullOutputControl proj f γ r₀ = feedbackControl proj f γ (hmax proj) r₀ := by rfl

@[simp]
lemma fullOutputControl_apply (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    fullOutputControl proj f γ r₀ t = hmax proj (fullOutputTraj proj f γ r₀ t) := by rfl

lemma fullOutputTraj_eq_rewardOrbitTrajectory (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) :
    fullOutputTraj proj f γ r₀ =
      rewardOrbitTrajectory proj f γ r₀ (fullOutputControl proj f γ r₀) :=
  feedbackTrajectory_eq_rewardOrbitTrajectory proj f γ (hmax proj) r₀

theorem fullOutputTraj_nonpos (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (t : ℕ) :
    ∀ u : U, fullOutputTraj proj f γ r₀ t u ≤ 0 := by
  induction t with
  | zero => exact hr₀
  | succ t ih =>
    intro u
    rw [fullOutputTraj_succ, rewardTransform_apply]
    have h1 : fullOutputTraj proj f γ r₀ t u -
        hmax proj (fullOutputTraj proj f γ r₀ t) (proj u) ≤ 0 :=
      sub_nonpos.mpr (apply_le_hmax proj _ rfl)
    have hmax_np : ∀ y : X, hmax proj (fullOutputTraj proj f γ r₀ t) y ≤ 0 :=
      (hmax_nonpos_iff proj _).mpr ih
    have hsum_np : ∑ y : X, (f u y).toReal * hmax proj (fullOutputTraj proj f γ r₀ t) y ≤ 0 :=
      Finset.sum_nonpos fun y _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hmax_np y)
    nlinarith

theorem fullOutputControl_admissible (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    IsAdmissibleControl proj f hγ₀ hγ₁ r₀ (fullOutputControl proj f γ r₀) := by
  intro t
  have hrt : ∀ u, rewardOrbitTrajectory proj f γ r₀ (fullOutputControl proj f γ r₀) t u ≤ 0 := by
    rw [← fullOutputTraj_eq_rewardOrbitTrajectory]
    exact fullOutputTraj_nonpos proj f hγ₀ hr₀ t
  rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f hγ₀ hγ₁ hrt, Set.mem_ofPred_eq]
  refine ⟨fun x ↦ ?_, fun u ↦ ?_⟩
  · rw [fullOutputControl_apply]
    exact (hmax_nonpos_iff proj _).mpr (fullOutputTraj_nonpos proj f hγ₀ hr₀ t) x
  · rw [← rewardOrbitTrajectory_succ, ← fullOutputTraj_eq_rewardOrbitTrajectory]
    exact fullOutputTraj_nonpos proj f hγ₀ hr₀ (t + 1) u

/-- Value-iteration recurrence `∑_{τ ≤ t} Δ_τ = T(∑_{τ < t} Δ_τ)` for full-output feedback
(Equation `eq:value_iteration`). -/
theorem sum_fullOutputControl_succ (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    ∑ τ ∈ Finset.range (t + 1), fullOutputControl proj f γ r₀ τ =
      optBellmanOp proj f r₀ γ (∑ τ ∈ Finset.range t, fullOutputControl proj f γ r₀ τ) := by
  let V := ∑ τ ∈ Finset.range t, fullOutputControl proj f γ r₀ τ
  have htraj : fullOutputTraj proj f γ r₀ t = rewardTransform proj f γ V r₀ := by
    rw [fullOutputTraj_eq_rewardOrbitTrajectory, rewardOrbitTrajectory_eq_rewardTransform_sum]
  have hrew : fullOutputTraj proj f γ r₀ t =
      fun u ↦ bellmanActionVal f r₀ γ V u + (-V) (proj u) := by
    ext u
    rw [htraj, rewardTransform_apply, bellmanActionVal_def, Pi.neg_apply]
    ring
  have hhmax : fullOutputControl proj f γ r₀ t = optBellmanOp proj f r₀ γ V - V := by
    rw [fullOutputControl_apply, hrew, hmax_add_comp_proj]
    ext x
    simp [optBellmanOp_apply, bellmanActionVal_def, sub_eq_add_neg]
  rw [Finset.sum_range_succ, hhmax]
  ext x
  simp [V]

theorem sum_fullOutputControl_eq_iterate (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    ∑ τ ∈ Finset.range t, fullOutputControl proj f γ r₀ τ = (optBellmanOp proj f r₀ γ)^[t] 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_fullOutputControl_succ, ih, Function.iterate_succ_apply']

theorem sum_fullOutputControl_succ_eq_iterate (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    ∑ τ ∈ Finset.range (t + 1), fullOutputControl proj f γ r₀ τ =
      (optBellmanOp proj f r₀ γ)^[t] (hmax proj r₀) := by
  rw [sum_fullOutputControl_eq_iterate, Function.iterate_succ_apply, optBellmanOp_zero]

/-- Geometric convergence bound for full-output feedback
(Equation `eq:geometric_bound_on_output_feedback`). -/
theorem norm_optValue_sub_sum_fullOutputControl_le (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) (t : ℕ) :
    ‖optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range (t + 1), fullOutputControl proj f γ r₀ τ‖ ≤
      γ ^ t * ‖optValue proj f hγ₀ hγ₁ r₀ - hmax proj r₀‖ := by
  rw [sum_fullOutputControl_succ_eq_iterate]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hfix : optBellmanOp proj f r₀ γ (optValue proj f hγ₀ hγ₁ r₀) =
        optValue proj f hγ₀ hγ₁ r₀ := optBellmanOp_optValue proj f hγ₀ hγ₁ r₀
    calc ‖optValue proj f hγ₀ hγ₁ r₀ -
            optBellmanOp proj f r₀ γ ((optBellmanOp proj f r₀ γ)^[t] (hmax proj r₀))‖
        = ‖optBellmanOp proj f r₀ γ (optValue proj f hγ₀ hγ₁ r₀) -
            optBellmanOp proj f r₀ γ ((optBellmanOp proj f r₀ γ)^[t] (hmax proj r₀))‖ := by
          rw [hfix]
      _ ≤ γ * ‖optValue proj f hγ₀ hγ₁ r₀ - (optBellmanOp proj f r₀ γ)^[t] (hmax proj r₀)‖ :=
          norm_optBellmanOp_sub_le proj f r₀ hγ₀ _ _
      _ ≤ γ * (γ ^ t * ‖optValue proj f hγ₀ hγ₁ r₀ - hmax proj r₀‖) :=
          mul_le_mul_of_nonneg_left ih hγ₀

theorem fullOutputControl_normalizing (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ) :
    IsNormalizingControl proj f hγ₀ hγ₁ r₀ (fullOutputControl proj f γ r₀) := by
  rw [isNormalizingControl_iff_tendsto_sum]
  let C := ‖optValue proj f hγ₀ hγ₁ r₀ - hmax proj r₀‖
  have hlim : Tendsto (fun t : ℕ ↦ C * γ ^ (t - 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun t : ℕ ↦ γ ^ (t - 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).comp (tendsto_sub_atTop_nat 1)
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hnorm : Tendsto (fun t : ℕ ↦ ‖∑ τ ∈ Finset.range t, fullOutputControl proj f γ r₀ τ -
      optValue proj f hγ₀ hγ₁ r₀‖) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [norm_sub_rev, Nat.add_sub_cancel, mul_comm C]
    exact norm_optValue_sub_sum_fullOutputControl_le proj f hγ₀ hγ₁ r₀ k
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

omit [Fintype X] in
/-- Safe reward-balancing (RB-S) feedback law `Δ(r)(x) = max_{u ∈ U_x} r(u) / (1 - γ f(u)(x))`
(Equation `eq:safe_reward_balancing`). -/
def safeRBFeedback (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r : U → ℝ) : X → ℝ :=
  fun x ↦ (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) fun u ↦
    r u / (1 - γ * (f u x).toReal)

omit [Fintype X] in
lemma safeRBFeedback_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r : U → ℝ) :
    safeRBFeedback proj f γ r = fun x ↦ (fiberFinset proj x).sup' (fiberFinset_nonempty proj x)
      fun u ↦ r u / (1 - γ * (f u x).toReal) := by rfl

omit [Fintype X] in
@[simp]
lemma safeRBFeedback_apply (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (x : X) :
    safeRBFeedback proj f γ r x = (fiberFinset proj x).sup' (fiberFinset_nonempty proj x)
      fun u ↦ r u / (1 - γ * (f u x).toReal) := by rfl

/-- State trajectory of the safe reward-balancing (RB-S) control law. -/
def safeRBTraj (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) : ℕ → (U → ℝ) :=
  feedbackTrajectory proj f γ (safeRBFeedback proj f γ) r₀

@[simp]
lemma safeRBTraj_zero (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) :
    safeRBTraj proj f γ r₀ 0 = r₀ := by rfl

@[simp]
lemma safeRBTraj_succ (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    safeRBTraj proj f γ r₀ (t + 1) =
      rewardTransform proj f γ (safeRBFeedback proj f γ (safeRBTraj proj f γ r₀ t))
        (safeRBTraj proj f γ r₀ t) := by rfl

/-- Control sequence of the safe reward-balancing (RB-S) method. -/
def safeRBControl (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) : X → ℝ :=
  feedbackControl proj f γ (safeRBFeedback proj f γ) r₀ t

@[simp]
lemma safeRBControl_apply (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (t : ℕ) :
    safeRBControl proj f γ r₀ t = safeRBFeedback proj f γ (safeRBTraj proj f γ r₀ t) := by rfl

lemma safeRBTraj_eq_rewardOrbitTrajectory (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (γ : ℝ) (r₀ : U → ℝ) :
    safeRBTraj proj f γ r₀ =
      rewardOrbitTrajectory proj f γ r₀ (safeRBControl proj f γ r₀) :=
  feedbackTrajectory_eq_rewardOrbitTrajectory proj f γ (safeRBFeedback proj f γ) r₀

omit [Fintype X] [Fintype U] [DecidableEq X] in
private lemma toReal_le_one_of_pmf (f : U → PMF X) (u : U) (x : X) : (f u x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (f u) x)

omit [Fintype X] [Fintype U] [DecidableEq X] in
private lemma one_sub_mul_toReal_pos (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (u : U) (x : X) :
    0 < 1 - γ * (f u x).toReal := by
  have hle1 : (f u x).toReal ≤ 1 := toReal_le_one_of_pmf f u x
  nlinarith

omit [Fintype X] in
theorem safeRBFeedback_nonpos (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0)
    (x : X) :
    safeRBFeedback proj f γ r x ≤ 0 := by
  rw [safeRBFeedback_apply]
  refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u _ ↦ ?_
  exact div_nonpos_of_nonpos_of_nonneg (hr u) (one_sub_mul_toReal_pos f hγ₀ hγ₁ u x).le

/-- Nonpositivity preservation of one RB-S step (Mustafin et al. 2025, Proposition C.1). -/
theorem rewardTransform_safeRBFeedback_nonpos (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : U → ℝ} (hr : ∀ u, r u ≤ 0) (u : U) :
    rewardTransform proj f γ (safeRBFeedback proj f γ r) r u ≤ 0 := by
  let Δ := safeRBFeedback proj f γ r
  let x := proj u
  rw [rewardTransform_def, Pi.add_apply, rewardShiftOp_eq_erase]
  have hpos : 0 < 1 - γ * (f u x).toReal := one_sub_mul_toReal_pos f hγ₀ hγ₁ u x
  have hle_div : r u / (1 - γ * (f u x).toReal) ≤ Δ x :=
    Finset.le_sup' (fun v ↦ r v / (1 - γ * (f v x).toReal)) (mem_fiberFinset.mpr rfl)
  have hle_mul : r u ≤ Δ x * (1 - γ * (f u x).toReal) := (div_le_iff₀ hpos).mp hle_div
  have hdiag : r u + Δ x * (γ * (f u x).toReal - 1) ≤ 0 := by linarith
  have hoff : ∑ y ∈ Finset.univ.erase x, Δ y * (f u y).toReal ≤ 0 :=
    Finset.sum_nonpos fun y _ ↦
      mul_nonpos_of_nonpos_of_nonneg (safeRBFeedback_nonpos proj f hγ₀ hγ₁ hr y)
        ENNReal.toReal_nonneg
  nlinarith

theorem safeRBTraj_nonpos (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0)
    (t : ℕ) :
    ∀ u : U, safeRBTraj proj f γ r₀ t u ≤ 0 := by
  induction t with
  | zero => exact hr₀
  | succ t ih => exact rewardTransform_safeRBFeedback_nonpos proj f hγ₀ hγ₁ ih

theorem safeRBControl_admissible (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    IsAdmissibleControl proj f hγ₀ hγ₁ r₀ (safeRBControl proj f γ r₀) := by
  intro t
  have hrt : ∀ u, rewardOrbitTrajectory proj f γ r₀ (safeRBControl proj f γ r₀) t u ≤ 0 := by
    rw [← safeRBTraj_eq_rewardOrbitTrajectory]
    exact safeRBTraj_nonpos proj f hγ₀ hγ₁ hr₀ t
  rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f hγ₀ hγ₁ hrt, Set.mem_ofPred_eq]
  refine ⟨fun x ↦ ?_, fun u ↦ ?_⟩
  · rw [safeRBControl_apply]
    exact safeRBFeedback_nonpos proj f hγ₀ hγ₁ (safeRBTraj_nonpos proj f hγ₀ hγ₁ hr₀ t) x
  · rw [← rewardOrbitTrajectory_succ, ← safeRBTraj_eq_rewardOrbitTrajectory]
    exact safeRBTraj_nonpos proj f hγ₀ hγ₁ hr₀ (t + 1) u

/-- One-step `γ`-contraction of `‖v^*_r‖` under the RB-S update (Mustafin et al. 2025,
Theorem 4.4). -/
theorem norm_optValue_rewardTransform_safeRBFeedback_le (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    ‖optValue proj f hγ₀ hγ₁ (rewardTransform proj f γ (safeRBFeedback proj f γ r) r)‖ ≤
      γ * ‖optValue proj f hγ₀ hγ₁ r‖ := by
  let Δ := safeRBFeedback proj f γ r
  let r' := rewardTransform proj f γ Δ r
  have hr' : ∀ u, r' u ≤ 0 := rewardTransform_safeRBFeedback_nonpos proj f hγ₀ hγ₁ hr
  have hv'_np : optValue proj f hγ₀ hγ₁ r' ≤ 0 := optValue_nonpos_of_nonpos proj f hγ₀ hγ₁ hr'
  have hv'_eq : optValue proj f hγ₀ hγ₁ r' = optValue proj f hγ₀ hγ₁ r - Δ :=
    optValue_rewardTransform proj f hγ₀ hγ₁ Δ r
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (hv'_np x), neg_le]
  obtain ⟨u₀, hu₀, hmaxu⟩ := Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x)
    fun u ↦ r u / (1 - γ * (f u x).toReal)
  have hproj : proj u₀ = x := mem_fiberFinset.mp hu₀
  have hpos : 0 < 1 - γ * (f u₀ x).toReal := one_sub_mul_toReal_pos f hγ₀ hγ₁ u₀ x
  have hΔx : Δ x = r u₀ / (1 - γ * (f u₀ x).toReal) := by
    rw [show Δ x = safeRBFeedback proj f γ r x from rfl, safeRBFeedback_apply, hmaxu]
  have hr0 : r u₀ + Δ x * (γ * (f u₀ x).toReal - 1) = 0 := by
    have hmul : r u₀ = Δ x * (1 - γ * (f u₀ x).toReal) := by
      rw [hΔx, div_mul_cancel₀ _ hpos.ne']
    linarith
  have hr'u₀ : r' u₀ = γ * ∑ y ∈ Finset.univ.erase x, (f u₀ y).toReal * Δ y := by
    change rewardTransform proj f γ Δ r u₀ = _
    rw [rewardTransform_def, Pi.add_apply, rewardShiftOp_eq_erase, hproj, ← add_assoc, hr0,
      zero_add]
    refine congrArg (γ * ·) (Finset.sum_congr rfl fun y _ ↦ mul_comm _ _)
  have hbell : bellmanActionVal f r' γ (optValue proj f hγ₀ hγ₁ r') u₀ ≤
      optValue proj f hγ₀ hγ₁ r' x := by
    have h := bellmanActionVal_le_optBellmanOp proj f r' γ (optValue proj f hγ₀ hγ₁ r') hproj
    rwa [optBellmanOp_optValue] at h
  have hsplit : ∑ y : X, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r' y =
      (f u₀ x).toReal * optValue proj f hγ₀ hγ₁ r' x +
        ∑ y ∈ Finset.univ.erase x, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r' y :=
    (Finset.add_sum_erase Finset.univ (fun y ↦ (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r' y)
      (Finset.mem_univ x)).symm
  have hsum_er : ∑ y ∈ Finset.univ.erase x, (f u₀ y).toReal * Δ y +
      ∑ y ∈ Finset.univ.erase x, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r' y =
      ∑ y ∈ Finset.univ.erase x, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy := congr_fun hv'_eq y
    rw [Pi.sub_apply] at hy
    rw [hy]
    ring
  have hbell_rhs : bellmanActionVal f r' γ (optValue proj f hγ₀ hγ₁ r') u₀ =
      γ * ((f u₀ x).toReal * optValue proj f hγ₀ hγ₁ r' x) +
        γ * ∑ y ∈ Finset.univ.erase x,
          (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r y := by
    rw [bellmanActionVal_def, hr'u₀, hsplit, mul_add]
    linarith [congrArg (γ * ·) hsum_er]
  have hdiag : (f u₀ x).toReal * optValue proj f hγ₀ hγ₁ r x ≤
      (f u₀ x).toReal * optValue proj f hγ₀ hγ₁ r' x := by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hx := congr_fun hv'_eq x
    rw [Pi.sub_apply] at hx
    linarith [safeRBFeedback_nonpos proj f hγ₀ hγ₁ hr x]
  have hsum_full : γ * ∑ y : X, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r y ≤
      optValue proj f hγ₀ hγ₁ r' x := by
    have hsplit_r : ∑ y : X, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r y =
        (f u₀ x).toReal * optValue proj f hγ₀ hγ₁ r x +
          ∑ y ∈ Finset.univ.erase x, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r y :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)).symm
    rw [hsplit_r, mul_add]
    have h1 := mul_le_mul_of_nonneg_left hdiag hγ₀
    linarith [hbell, hbell_rhs]
  have hlow : -‖optValue proj f hγ₀ hγ₁ r‖ ≤
      ∑ y : X, (f u₀ y).toReal * optValue proj f hγ₀ hγ₁ r y := by
    have hprob : ∑ y : X, (f u₀ y).toReal = 1 := by
      simpa [transMatrix_apply] using transMatrix_row_sum f u₀
    have hconst : ∑ y : X, (f u₀ y).toReal * (-‖optValue proj f hγ₀ hγ₁ r‖) =
        -‖optValue proj f hγ₀ hγ₁ r‖ := by
      rw [← Finset.sum_mul, hprob, one_mul]
    rw [← hconst]
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hn := norm_le_pi_norm (optValue proj f hγ₀ hγ₁ r) y
    rw [Real.norm_eq_abs] at hn
    exact neg_le_of_abs_le hn
  nlinarith

/-- Geometric error bound for the RB-S control law (Equation `eq:rbs_reconstructs_v_star`). -/
theorem norm_optValue_sub_sum_safeRBControl_le (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (t : ℕ) :
    ‖optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, safeRBControl proj f γ r₀ τ‖ ≤
      ‖hmax proj r₀‖ * (γ ^ t / (1 - γ)) := by
  have hstep : ‖optValue proj f hγ₀ hγ₁ (safeRBTraj proj f γ r₀ t)‖ ≤
      γ ^ t * ‖optValue proj f hγ₀ hγ₁ r₀‖ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [safeRBTraj_succ, pow_succ', mul_assoc]
      exact (norm_optValue_rewardTransform_safeRBFeedback_le proj f hγ₀ hγ₁
        (safeRBTraj_nonpos proj f hγ₀ hγ₁ hr₀ t)).trans (mul_le_mul_of_nonneg_left ih hγ₀)
  have hrew : optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, safeRBControl proj f γ r₀ τ =
      optValue proj f hγ₀ hγ₁ (safeRBTraj proj f γ r₀ t) := by
    rw [safeRBTraj_eq_rewardOrbitTrajectory, optValue_rewardOrbitTrajectory]
  rw [hrew]
  refine hstep.trans ?_
  have hv₀ := norm_optValue_le_norm_hmax_div proj f hγ₀ hγ₁ r₀
  calc γ ^ t * ‖optValue proj f hγ₀ hγ₁ r₀‖
      ≤ γ ^ t * (‖hmax proj r₀‖ / (1 - γ)) :=
        mul_le_mul_of_nonneg_left hv₀ (pow_nonneg hγ₀ t)
    _ = ‖hmax proj r₀‖ * (γ ^ t / (1 - γ)) := by ring

theorem norm_hmax_eq_sup'_neg_of_nonpos [Nonempty X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    ‖hmax proj r‖ = Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ -hmax proj r x := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun x ↦ ?_
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      have hnp := (hmax_nonpos_iff proj r).mpr hr x₀
      exact le_trans (neg_nonneg.mpr hnp) (Finset.le_sup' (fun z ↦ -hmax proj r z)
        (Finset.mem_univ x₀))
    · rw [Real.norm_eq_abs, abs_of_nonpos ((hmax_nonpos_iff proj r).mpr hr x)]
      exact Finset.le_sup' (fun z ↦ -hmax proj r z) (Finset.mem_univ x)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    rw [← abs_of_nonpos ((hmax_nonpos_iff proj r).mpr hr x), ← Real.norm_eq_abs]
    exact norm_le_pi_norm (hmax proj r) x

theorem norm_optValue_sub_sum_safeRBControl_le_sup' [Nonempty X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (t : ℕ) :
    ‖optValue proj f hγ₀ hγ₁ r₀ - ∑ τ ∈ Finset.range t, safeRBControl proj f γ r₀ τ‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ -hmax proj r₀ x) *
        (γ ^ t / (1 - γ)) := by
  rw [← norm_hmax_eq_sup'_neg_of_nonpos proj hr₀]
  exact norm_optValue_sub_sum_safeRBControl_le proj f hγ₀ hγ₁ hr₀ t

theorem safeRBControl_normalizing (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    IsNormalizingControl proj f hγ₀ hγ₁ r₀ (safeRBControl proj f γ r₀) := by
  rw [isNormalizingControl_iff_tendsto_sum]
  let C := ‖hmax proj r₀‖ / (1 - γ)
  have hlim : Tendsto (fun t : ℕ ↦ C * γ ^ t) atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁)
  have hnorm : Tendsto (fun t : ℕ ↦ ‖∑ τ ∈ Finset.range t, safeRBControl proj f γ r₀ τ -
      optValue proj f hγ₀ hγ₁ r₀‖) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    rw [norm_sub_rev]
    exact (norm_optValue_sub_sum_safeRBControl_le proj f hγ₀ hγ₁ hr₀ t).trans_eq (by
      simp only [C]; ring)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Proposition `prop:rbs_components_property` (least-element form): for nonpositive `r`,
the `i`-th RB-S component is the minimum of `{α ∈ ℝ | r + α B e_i ≤ 0}`. -/
theorem isLeast_safeRBFeedback_component (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0)
    (i : X) :
    IsLeast {α : ℝ | ∀ u : U, (r + α • (inputMatrix proj f γ *ᵥ Pi.single i (1 : ℝ))) u ≤ 0}
      (safeRBFeedback proj f γ r i) := by
  let e : X → ℝ := Pi.single i (1 : ℝ)
  have heval : ∀ (α : ℝ) (u : U),
      (r + α • (inputMatrix proj f γ *ᵥ e)) u =
        r u + α * (γ * (f u i).toReal - (if proj u = i then 1 else 0)) := fun α u ↦ by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inputMatrix_mulVec, rewardShiftOp_def]
    have hsum : ∑ y : X, (f u y).toReal * e y = (f u i).toReal := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro y _ hy
        simp [e, hy]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    have hpi : e (proj u) = if proj u = i then 1 else 0 := by
      simp [e, Pi.single_apply, eq_comm]
    rw [hsum, hpi]
  refine ⟨fun u ↦ ?_, fun α hα ↦ ?_⟩
  · change (r + safeRBFeedback proj f γ r i • (inputMatrix proj f γ *ᵥ e)) u ≤ 0
    rw [heval]
    by_cases hu : proj u = i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      have hpos : 0 < 1 - γ * (f u i).toReal := one_sub_mul_toReal_pos f hγ₀ hγ₁ u i
      have hle : r u / (1 - γ * (f u i).toReal) ≤ safeRBFeedback proj f γ r i := by
        rw [safeRBFeedback_apply]
        exact Finset.le_sup' (fun v ↦ r v / (1 - γ * (f v i).toReal)) (mem_fiberFinset.mpr hu)
      have hmul : r u ≤ safeRBFeedback proj f γ r i * (1 - γ * (f u i).toReal) :=
        (div_le_iff₀ hpos).mp hle
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, sub_zero]
      have hnp : safeRBFeedback proj f γ r i ≤ 0 := safeRBFeedback_nonpos proj f hγ₀ hγ₁ hr i
      have hmul : safeRBFeedback proj f γ r i * (γ * (f u i).toReal) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnp (mul_nonneg hγ₀ ENNReal.toReal_nonneg)
      linarith [hr u]
  · rw [safeRBFeedback_apply]
    refine Finset.sup'_le (fiberFinset_nonempty proj i) _ fun u hu ↦ ?_
    have hpos : 0 < 1 - γ * (f u i).toReal := one_sub_mul_toReal_pos f hγ₀ hγ₁ u i
    rw [div_le_iff₀ hpos]
    have hαu : (r + α • (inputMatrix proj f γ *ᵥ e)) u ≤ 0 := hα u
    rw [heval, ite_eq_left_iff.mpr fun h ↦ absurd (mem_fiberFinset.mp hu) h] at hαu
    linarith

/-- Proposition `prop:rbs_components_property` (Equation `eq:constraint_rbs`):
`safeRBFeedback proj f γ r i = sInf {α ∈ ℝ | r + α B e_i ≤ 0}`. -/
theorem safeRBFeedback_eq_sInf_component (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0)
    (i : X) :
    safeRBFeedback proj f γ r i =
      sInf {α : ℝ | ∀ u : U, (r + α • (inputMatrix proj f γ *ᵥ Pi.single i (1 : ℝ))) u ≤ 0} :=
  (isLeast_safeRBFeedback_component proj f hγ₀ hγ₁ hr i).csInf_eq.symm

end ThreeNormalizingControlLaws

section FiniteHorizonOCP

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

/-- Stage cost `c(r) = -∑ x, max_{u ∈ U_x} r(u)` of the optimal control problem
(Equation `eq:stage_cost`). -/
def stageCost (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (r : U → ℝ) : ℝ :=
  -∑ x : X, hmax proj r x

lemma stageCost_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (r : U → ℝ) :
    stageCost proj r = -∑ x : X, hmax proj r x := by rfl

lemma stageCost_nonneg_of_nonpos (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    0 ≤ stageCost proj r := by
  rw [stageCost_def, neg_nonneg]
  exact Finset.sum_nonpos fun x _ ↦ (hmax_nonpos_iff proj r).mpr hr x

lemma stageCost_eq_zero_iff_mem_normalSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    stageCost proj r = 0 ↔ r ∈ normalSet proj := by
  rw [stageCost_def, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonpos
    (fun x _ ↦ (hmax_nonpos_iff proj r).mpr hr x)]
  simp_rw [Finset.mem_univ, true_implies]
  exact (mem_normalSet_iff_forall proj r).symm

omit [DecidableEq X] in
/-- Linear constraint feasible set `ℱ(r) = {δ : X → ℝ | P *ᵥ r + Q *ᵥ δ ≤ 0}`
(Equation `eq:feasibility_of_general_constraint`). -/
def constraintFeasibleSet {ι : Type*} (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r : U → ℝ) :
    Set (X → ℝ) :=
  {δ : X → ℝ | P *ᵥ r + Q *ᵥ δ ≤ 0}

omit [DecidableEq X] in
@[simp]
lemma mem_constraintFeasibleSet_iff {ι : Type*} (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ)
    (r : U → ℝ) (δ : X → ℝ) :
    δ ∈ constraintFeasibleSet P Q r ↔ P *ᵥ r + Q *ᵥ δ ≤ 0 := Iff.rfl

/-- Standing constraint hypothesis `∅ ≠ ℱ(r) ⊆ 𝒜_{γ f}(r)` for every nonpositive reward `r`
(Equation `eq:feasibility_of_general_constraint`). -/
def IsValidOCPConstraint (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ι : Type*}
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) : Prop :=
  ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
    (constraintFeasibleSet P Q r).Nonempty ∧
      constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r

omit [DecidableEq X] in
/-- Feasibility of a state-control pair `(traj, Δ)` for the finite-horizon optimal control
problem (Equation `eq:ideal_optimal_control_problem`) with horizon `T : ℕ`. -/
structure FiniteOCPFeasible {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (T : ℕ) (r₀ : U → ℝ)
    (traj : ℕ → (U → ℝ)) (Δ : ℕ → (X → ℝ)) : Prop where
  /-- Initial condition `R_0 = r₀`. -/
  init : traj 0 = r₀
  /-- State dynamics `R_{t+1} = ℓ_{Δ_t}(R_t)` for `0 ≤ t < T`. -/
  step : ∀ t : ℕ, t < T → traj (t + 1) = rewardTransform proj f γ (Δ t) (traj t)
  /-- Linear inequality constraint `Δ_t ∈ ℱ(R_t)` for `0 ≤ t < T`. -/
  constr : ∀ t : ℕ, t < T → Δ t ∈ constraintFeasibleSet P Q (traj t)

/-- Finite-horizon OCP cost `∑_{t=1}^T c(R_t)` (Equation `eq:ideal_optimal_control_problem`). -/
def finiteOCPCost (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (T : ℕ) (traj : ℕ → (U → ℝ)) : ℝ :=
  ∑ t ∈ Finset.Ico 1 (T + 1), stageCost proj (traj t)

lemma finiteOCPCost_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (T : ℕ) (traj : ℕ → (U → ℝ)) :
    finiteOCPCost proj T traj = ∑ t ∈ Finset.Ico 1 (T + 1), stageCost proj (traj t) := by rfl

omit [DecidableEq X] in
lemma FiniteOCPFeasible.traj_eq_rewardOrbitTrajectory {ι : Type*} {proj : U → X}
    {f : U → PMF X} {γ : ℝ} {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ} {T : ℕ} {r₀ : U → ℝ}
    {traj : ℕ → (U → ℝ)} {Δ : ℕ → (X → ℝ)}
    (hfeas : FiniteOCPFeasible proj f γ P Q T r₀ traj Δ) :
    ∀ t : ℕ, t ≤ T → traj t = rewardOrbitTrajectory proj f γ r₀ Δ t := by
  intro t ht
  induction t with
  | zero => exact hfeas.init
  | succ t ih =>
    rw [hfeas.step t ht, rewardOrbitTrajectory_succ, ih (Nat.le_of_succ_le ht)]

theorem finiteOCPFeasible_traj_nonpos {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ} (hPQ : IsValidOCPConstraint proj f hγ₀ hγ₁ P Q)
    {T : ℕ} {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) {traj : ℕ → (U → ℝ)} {Δ : ℕ → (X → ℝ)}
    (hfeas : FiniteOCPFeasible proj f γ P Q T r₀ traj Δ) :
    ∀ t : ℕ, t ≤ T → ∀ u : U, traj t u ≤ 0 := by
  intro t ht
  induction t with
  | zero =>
    rw [hfeas.init]
    exact hr₀
  | succ t ih =>
    have hprev := ih (Nat.le_of_succ_le ht)
    have hadm := (hPQ (traj t) hprev).2 (hfeas.constr t ht)
    rw [hfeas.step t ht]
    exact ((mem_admissibleSet_iff proj f hγ₀ hγ₁ _ _).mp hadm).1

theorem finiteOCPCost_nonneg {ι : Type*} (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : IsValidOCPConstraint proj f hγ₀ hγ₁ P Q) {T : ℕ} {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0)
    {traj : ℕ → (U → ℝ)} {Δ : ℕ → (X → ℝ)}
    (hfeas : FiniteOCPFeasible proj f γ P Q T r₀ traj Δ) :
    0 ≤ finiteOCPCost proj T traj := by
  rw [finiteOCPCost_def]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
  exact stageCost_nonneg_of_nonpos proj
    (finiteOCPFeasible_traj_nonpos proj f hγ₀ hγ₁ hPQ hr₀ hfeas t htT)

/-- Left constraint matrix `P = [0; I_m]` recovering the admissible set
(Equation `eq:ideal_constraint_choice`). -/
def idealConstraintP (X U : Type*) : Matrix (X ⊕ U) U ℝ :=
  Matrix.of fun i u ↦ by
    classical
    exact match i with
      | Sum.inl _ => 0
      | Sum.inr v => if v = u then 1 else 0

/-- Right constraint matrix `Q = [I_n; B]` recovering the admissible set
(Equation `eq:ideal_constraint_choice`). -/
def idealConstraintQ (proj : U → X) (f : U → PMF X) (γ : ℝ) : Matrix (X ⊕ U) X ℝ :=
  Matrix.of fun i x ↦ match i with
    | Sum.inl y => if y = x then 1 else 0
    | Sum.inr u => inputMatrix proj f γ u x

omit [Fintype X] [DecidableEq X] in
private lemma idealConstraintP_mulVec_inl (r : U → ℝ) (y : X) :
    (idealConstraintP X U *ᵥ r) (Sum.inl y) = 0 := by
  simp [idealConstraintP, Matrix.mulVec, dotProduct]

omit [Fintype X] [DecidableEq X] in
private lemma idealConstraintP_mulVec_inr (r : U → ℝ) (u : U) :
    (idealConstraintP X U *ᵥ r) (Sum.inr u) = r u := by
  classical
  simp [idealConstraintP, Matrix.mulVec, dotProduct]

omit [Fintype U] in
private lemma idealConstraintQ_mulVec_inl (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (δ : X → ℝ) (y : X) :
    (idealConstraintQ proj f γ *ᵥ δ) (Sum.inl y) = δ y := by
  simp [idealConstraintQ, Matrix.mulVec, dotProduct]

omit [Fintype U] in
private lemma idealConstraintQ_mulVec_inr (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (δ : X → ℝ) (u : U) :
    (idealConstraintQ proj f γ *ᵥ δ) (Sum.inr u) = rewardShiftOp proj f γ δ u := by
  rw [← inputMatrix_mulVec]
  simp [idealConstraintQ, Matrix.mulVec, dotProduct]

theorem constraintFeasibleSet_ideal_eq_admissibleSet (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    constraintFeasibleSet (idealConstraintP X U) (idealConstraintQ proj f γ) r =
      admissibleSet proj f hγ₀ hγ₁ r := by
  rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f hγ₀ hγ₁ hr]
  ext δ
  simp only [mem_constraintFeasibleSet_iff, Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply,
    Pi.add_apply]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun u ↦ ?_⟩
    · have hx := h (Sum.inl x)
      rwa [idealConstraintP_mulVec_inl, idealConstraintQ_mulVec_inl, zero_add] at hx
    · have hu := h (Sum.inr u)
      rwa [idealConstraintP_mulVec_inr, idealConstraintQ_mulVec_inr,
        ← Pi.add_apply, ← rewardTransform_def] at hu
  · rintro ⟨hδ, htr⟩ i
    cases i with
    | inl x =>
      rw [idealConstraintP_mulVec_inl, idealConstraintQ_mulVec_inl, zero_add]
      exact hδ x
    | inr u =>
      rw [idealConstraintP_mulVec_inr, idealConstraintQ_mulVec_inr,
        ← Pi.add_apply, ← rewardTransform_def]
      exact htr u

theorem isValidOCPConstraint_ideal (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsValidOCPConstraint proj f hγ₀ hγ₁
      (idealConstraintP X U) (idealConstraintQ proj f γ) := by
  intro r hr
  rw [constraintFeasibleSet_ideal_eq_admissibleSet proj f hγ₀ hγ₁ hr]
  exact ⟨⟨0, zero_mem_admissibleSet proj f hγ₀ hγ₁ hr⟩, Subset.rfl⟩

theorem idealFeedbackControl_finiteOCP_feasible (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (T : ℕ) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    FiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) T r₀
      (rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀))
      (idealFeedbackControl proj f hγ₀ hγ₁ r₀) := by
  refine ⟨rfl, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
  have hnonpos : ∀ u,
      rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀) t u ≤ 0 := by
    cases t with
    | zero => exact hr₀
    | succ t =>
      rw [idealFeedbackControl_trajectory_succ, normalProj_def]
      exact (ideal_transformation proj f hγ₀ hγ₁ r₀).1
  rw [constraintFeasibleSet_ideal_eq_admissibleSet proj f hγ₀ hγ₁ hnonpos]
  exact (idealFeedbackControl_admissible_and_normalizing proj f hγ₀ hγ₁ r₀).1 t

theorem idealFeedbackControl_finiteOCPCost_eq_zero (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (T : ℕ) (r₀ : U → ℝ) :
    finiteOCPCost proj T
        (rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀)) = 0 := by
  rw [finiteOCPCost_def]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  rw [idealFeedbackControl_trajectory_succ]
  have hnp : ∀ u, normalProj proj f hγ₀ hγ₁ r₀ u ≤ 0 := by
    rw [normalProj_def]
    exact (ideal_transformation proj f hγ₀ hγ₁ r₀).1
  exact (stageCost_eq_zero_iff_mem_normalSet proj hnp).mpr
    (normalProj_mem_normalSet proj f hγ₀ hγ₁ r₀)

/-- Proposition `prop:ideal_feedback_control_optimality`: for the choice
`(idealConstraintP, idealConstraintQ)` of Equation `eq:ideal_constraint_choice` and any horizon
`T ≥ 1`, the ideal control sequence is feasible, achieves cost `0`, and is the unique optimal
solution on `{0, ..., T - 1}` (with unique state trajectory on `{0, ..., T}`). -/
theorem idealFeedbackControl_finiteOCP_unique_optimal (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {T : ℕ} (hT : 1 ≤ T) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    let Δ_star := idealFeedbackControl proj f hγ₀ hγ₁ r₀
    let R_star := rewardOrbitTrajectory proj f γ r₀ Δ_star
    FiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) T r₀
        R_star Δ_star ∧
      (∀ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ),
        FiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) T r₀
          traj Δ →
        finiteOCPCost proj T R_star ≤ finiteOCPCost proj T traj) ∧
      (∀ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ),
        FiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) T r₀
          traj Δ →
        finiteOCPCost proj T traj ≤ finiteOCPCost proj T R_star →
        (∀ t < T, Δ t = Δ_star t) ∧ (∀ t ≤ T, traj t = R_star t)) := by
  intro Δ_star R_star
  have hPQ := isValidOCPConstraint_ideal proj f hγ₀ hγ₁
  have hfeas_star := idealFeedbackControl_finiteOCP_feasible proj f hγ₀ hγ₁ T hr₀
  have hcost_star := idealFeedbackControl_finiteOCPCost_eq_zero proj f hγ₀ hγ₁ T r₀
  refine ⟨hfeas_star, ?_, ?_⟩
  · intro traj Δ hfeas
    rw [hcost_star]
    exact finiteOCPCost_nonneg proj f hγ₀ hγ₁ hPQ hr₀ hfeas
  · intro traj Δ hfeas hle
    have hcost0 : finiteOCPCost proj T traj = 0 :=
      le_antisymm (hle.trans_eq hcost_star) (finiteOCPCost_nonneg proj f hγ₀ hγ₁ hPQ hr₀ hfeas)
    have htraj_np := finiteOCPFeasible_traj_nonpos proj f hγ₀ hγ₁ hPQ hr₀ hfeas
    have hstage0 : ∀ t ∈ Finset.Ico 1 (T + 1), stageCost proj (traj t) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t ht ↦ stageCost_nonneg_of_nonpos proj
        (htraj_np t (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2))).mp hcost0
    have hnorm : ∀ t : ℕ, 1 ≤ t → t ≤ T → traj t ∈ normalSet proj := fun t ht1 htT ↦
      (stageCost_eq_zero_iff_mem_normalSet proj (htraj_np t htT)).mp
        (hstage0 t (Finset.mem_Ico.mpr ⟨ht1, Nat.lt_succ_of_le htT⟩))
    have hopt0 : ∀ t : ℕ, 1 ≤ t → t ≤ T → optValue proj f hγ₀ hγ₁ (traj t) = 0 :=
      fun t ht1 htT ↦ (isNormalMDP_iff proj f hγ₀ hγ₁ _).mp
        ((mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ _).mp (hnorm t ht1 htT))
    have hΔ : ∀ t < T, Δ t = Δ_star t := fun t ht ↦ by
      cases t with
      | zero =>
        have h1 : optValue proj f hγ₀ hγ₁ (traj 1) = 0 := hopt0 1 le_rfl hT
        rw [hfeas.step 0 ht, hfeas.init, optValue_rewardTransform] at h1
        exact (sub_eq_zero.mp h1).symm
      | succ t =>
        have ht1 : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
        have hcur : optValue proj f hγ₀ hγ₁ (traj (t + 1)) = 0 := hopt0 (t + 1) ht1 ht.le
        have hnxt : optValue proj f hγ₀ hγ₁ (traj (t + 2)) = 0 :=
          hopt0 (t + 2) (Nat.succ_le_succ (Nat.zero_le _)) ht
        rw [hfeas.step (t + 1) ht, optValue_rewardTransform, hcur, zero_sub, neg_eq_zero] at hnxt
        exact hnxt
    refine ⟨hΔ, fun t ht ↦ ?_⟩
    rw [hfeas.traj_eq_rewardOrbitTrajectory t ht]
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [R_star]
      rw [rewardOrbitTrajectory_succ, rewardOrbitTrajectory_succ, ih (Nat.le_of_succ_le ht),
        hΔ t ht]

end FiniteHorizonOCP

end Papers.arxiv_2604_20433

end
