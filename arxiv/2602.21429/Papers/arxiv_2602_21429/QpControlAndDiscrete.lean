module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Ahmed Allibhoy, Fabio
   Pasqualetti, "Provably Safe Generative Sampling with Constricting Barrier Functions",
   arXiv:2602.21429 (v3), https://arxiv.org/abs/2602.21429v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21429.ConstrictingBarrier

/-!
# Minimum-Norm QP Control Synthesis and Discrete-Time Euler-Maruyama CBF Sampling

Formalizes the discrete-time Euler-Maruyama sampling scheme (`eqn:euler_maruyama`), the
discrete-time guided process (`eqn:guided-discrete`), the exact discrete-time constricting CBF
condition (`eqn:exact-discrete-cbf`) and Theorem 4.2 (`thm:discrete-invariance`), the linearized
discrete-time CBF constraint (`eqn:discrete_cbf_linearized`), the convex QP (`eqn:qp-discrete`)
and closed-form feasibility and optimality (`rem:feasibility`), Algorithm 1
(`algo:guided-sampling-algo`), and the continuous-time constricting CBF QP filter
(`eqn:constricting-cbf-condition`) from Gadginmath, Allibhoy, and Pasqualetti
(`arXiv:2602.21429v3`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2602_21429.IsMinNormQpMinimizer`, `Papers.arxiv_2602_21429.qpControl` —
  minimum-norm halfspace QP objective and closed-form solution via `Dynamics.halfspaceProj`.
* `Papers.arxiv_2602_21429.qpControl_of_nonneg`, `Papers.arxiv_2602_21429.qpControl_of_neg`,
  `Papers.arxiv_2602_21429.qpControl_eq_min_div_norm_sq`,
  `Papers.arxiv_2602_21429.feasible_halfspace_iff`,
  `Papers.arxiv_2602_21429.isMinNormQpMinimizer_qpControl`,
  `Papers.arxiv_2602_21429.eq_qpControl_of_isMinNormQpMinimizer` — Remark 2 (`rem:feasibility`).
* `Papers.arxiv_2602_21429.constrictingQpControl`,
  `Papers.arxiv_2602_21429.constrictingCbfCondition_constrictingQpControl`,
  `Papers.arxiv_2602_21429.isMinNormQpMinimizer_constrictingQpControl` — continuous-time
  minimum-norm constricting CBF controller (`eqn:constricting-cbf-condition`, `eqn:qp-discrete`).
* `Papers.arxiv_2602_21429.guidedSamplingStepSize`,
  `Papers.arxiv_2602_21429.guidedSamplingTime`,
  `Papers.arxiv_2602_21429.guidedSamplingTime_eq_mul`,
  `Papers.arxiv_2602_21429.eulerMaruyamaStep`,
  `Papers.arxiv_2602_21429.unconstrainedEulerMaruyamaStep` — Section 3.1 discrete grid
  `t_k = k Δt` and unconstrained/guided Euler-Maruyama updates (`eqn:euler_maruyama`,
  `eqn:guided-discrete`).
* `Papers.arxiv_2602_21429.ExactDiscreteCbfCondition`,
  `Papers.arxiv_2602_21429.discreteGuidedState`,
  `Papers.arxiv_2602_21429.discreteGuidedTrajectory`,
  `Papers.arxiv_2602_21429.discrete_reverse_invariance` — Section 4.2 exact discrete-time CBF
  condition (`eqn:exact-discrete-cbf`) and Theorem 4.2 (`thm:discrete-invariance`).
* `Papers.arxiv_2602_21429.discreteCbfConstraint`,
  `Papers.arxiv_2602_21429.linearizedNextBarrier`,
  `Papers.arxiv_2602_21429.perStepLinearizationError`,
  `Papers.arxiv_2602_21429.discreteCbfBound`,
  `Papers.arxiv_2602_21429.discreteQpControl`,
  `Papers.arxiv_2602_21429.discreteCbfConstraint_linearized_nonneg` — Section 4.3 linearized
  discrete CBF constraint (`eqn:discrete_cbf_linearized`), per-step linearization error
  (`sec:schedule-ablation`), and convex QP (`eqn:qp-discrete`).
* `Papers.arxiv_2602_21429.guidedSamplingState`,
  `Papers.arxiv_2602_21429.guidedSamplingTrajectory`,
  `Papers.arxiv_2602_21429.guidedSamplingOutput`,
  `Papers.arxiv_2602_21429.guidedSamplingTrajectory_mem_constrictingTube`,
  `Papers.arxiv_2602_21429.guidedSamplingOutput_mem_safeSet`,
  `Papers.arxiv_2602_21429.linearizedNextBarrier_eq_constrictingBarrier_id`,
  `Papers.arxiv_2602_21429.affineGuidedSampling_witness` — Algorithm 1
  (`algo:guided-sampling-algo`), multi-step constricting-tube induction, and concrete affine-barrier
  producer witness (`α = 1 / 2`) witnessing both Algorithm 1 and Theorem 4.2.

## Source correspondence

* `main.tex`: Section 3.1 (`sec:sde_prelims`, `eqn:euler_maruyama`,
  lines 154–158), Section 4.1 (`eqn:constricting-cbf-condition`), Section 4.2
  (`sec:methodology_discrete`, `eqn:guided-discrete`, `eqn:exact-discrete-cbf`,
  `thm:discrete-invariance`, lines 367–390), Section 4.3 (`sec:implementation`,
  `eqn:discrete_cbf_linearized`, `eqn:qp-discrete`, `rem:feasibility`, `algo:guided-sampling-algo`,
  lines 433–493), and Section 5.2.3 (`sec:schedule-ablation`, `tab:schedule-ablation`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21429

open Set

/-! ### Minimum-Norm Halfspace QP and Remark 2 (`rem:feasibility`) -/

section HalfspaceQp

/-- A control vector `uStar : U` is a minimum-norm QP minimizer for the linear halfspace
constraint `inner ℝ a u ≤ b` if `inner ℝ a uStar ≤ b` and
`(1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2` for every `u` satisfying `inner ℝ a u ≤ b`
(`eqn:qp-discrete`, `rem:feasibility`). -/
def IsMinNormQpMinimizer {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) (uStar : U) : Prop :=
  inner ℝ a uStar ≤ b ∧ ∀ u, inner ℝ a u ≤ b → (1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional unfolding of `IsMinNormQpMinimizer`. -/
theorem isMinNormQpMinimizer_def {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) (uStar : U) :
    IsMinNormQpMinimizer a b uStar =
      (inner ℝ a uStar ≤ b ∧
        ∀ u, inner ℝ a u ≤ b → (1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
  rfl

/-- Characterization of `IsMinNormQpMinimizer`. -/
@[simp, grind =]
theorem isMinNormQpMinimizer_iff {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) (uStar : U) :
    IsMinNormQpMinimizer a b uStar ↔
      inner ℝ a uStar ≤ b ∧
        ∀ u, inner ℝ a u ≤ b → (1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
  Iff.rfl

/-- Closed-form minimum-norm QP solution `u*(a, b)` for `min_u (1/2) ‖u‖^2` subject to
`inner ℝ a u ≤ b`, defined via orthogonal projection `Dynamics.halfspaceProj (-a) (-b) 0` of the
origin onto `{u | -b ≤ inner ℝ (-a) u}` (`rem:feasibility`). -/
noncomputable def qpControl {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) : U :=
  Dynamics.halfspaceProj (-a) (-b) 0

/-- Definitional unfolding of `qpControl`. -/
theorem qpControl_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) :
    qpControl a b = Dynamics.halfspaceProj (-a) (-b) 0 := rfl

/-- **Remark 2 (`rem:feasibility`, inactive case)**: when `0 ≤ b`, the zero control already
satisfies `inner ℝ a 0 ≤ b` and `qpControl a b = 0`. -/
@[simp]
theorem qpControl_of_nonneg {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U} {b : ℝ} (hb : 0 ≤ b) :
    qpControl a b = 0 := by
  rw [qpControl_def]
  exact Dynamics.halfspaceProj_of_le (by simp [hb])

/-- **Remark 2 (`rem:feasibility`, active case)**: when `b < 0`, the closed-form QP control is
`qpControl a b = (b / ‖a‖ ^ 2) • a`. -/
theorem qpControl_of_neg {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U} {b : ℝ} (hb : b < 0) :
    qpControl a b = (b / ‖a‖ ^ 2) • a := by
  rw [qpControl_def, Dynamics.halfspaceProj_def]
  split_ifs with h
  · simp only [inner_zero_right, neg_nonpos] at h
    linarith
  · simp [neg_div, neg_smul, neg_neg]

/-- **Remark 2 (`rem:feasibility`, unified formula)**: for all `a : U` and `b : ℝ`,
`qpControl a b = min 0 (b / ‖a‖ ^ 2) • a`. -/
theorem qpControl_eq_min_div_norm_sq {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) :
    qpControl a b = min 0 (b / ‖a‖ ^ 2) • a := by
  rcases le_or_gt 0 b with hb | hb
  · have hdiv : 0 ≤ b / ‖a‖ ^ 2 := div_nonneg hb (sq_nonneg _)
    rw [qpControl_of_nonneg hb, min_eq_left hdiv, zero_smul]
  · have hdiv : b / ‖a‖ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _)
    rw [qpControl_of_neg hb, min_eq_right hdiv]

/-- Feasibility of `qpControl`: whenever `0 ≤ b ∨ a ≠ 0`, `inner ℝ a (qpControl a b) ≤ b`. -/
theorem inner_qpControl_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U} {b : ℝ} (hfeas : 0 ≤ b ∨ a ≠ 0) :
    inner ℝ a (qpControl a b) ≤ b := by
  have hge : -b ≤ inner ℝ (-a) (Dynamics.halfspaceProj (-a) (-b) 0) := by
    refine Dynamics.inner_halfspaceProj_ge (-a) (-b) 0 ?_
    simpa [neg_ne_zero] using hfeas
  simpa [qpControl_def] using hge

/-- **Remark 2 (`rem:feasibility`, feasibility characterization)**: the halfspace constraint
`inner ℝ a u ≤ b` admits a solution `u : U` if and only if `0 ≤ b ∨ a ≠ 0`. -/
theorem feasible_halfspace_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (b : ℝ) :
    (∃ u : U, inner ℝ a u ≤ b) ↔ 0 ≤ b ∨ a ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩
    by_cases ha : a = 0
    · left
      simpa [ha] using hu
    · exact Or.inr ha
  · intro hfeas
    exact ⟨qpControl a b, inner_qpControl_le hfeas⟩

/-- **Remark 2 (`rem:feasibility`, global optimality)**: whenever `0 ≤ b ∨ a ≠ 0`, `qpControl a b`
is a minimum-norm QP minimizer for `inner ℝ a u ≤ b`. -/
theorem isMinNormQpMinimizer_qpControl {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U} {b : ℝ} (hfeas : 0 ≤ b ∨ a ≠ 0) :
    IsMinNormQpMinimizer a b (qpControl a b) := by
  refine ⟨inner_qpControl_le hfeas, fun u hu ↦ ?_⟩
  have hle : -b ≤ inner ℝ (-a) u := by
    simpa using neg_le_neg hu
  have hnorm := Dynamics.norm_halfspaceProj_sub_sq_le (-a) (-b) 0 u hle
  rw [sub_zero, sub_zero, ← qpControl_def] at hnorm
  linarith

/-- Uniqueness of the minimum-norm QP minimizer: any `u : U` satisfying
`IsMinNormQpMinimizer a b u` coincides with `qpControl a b`. -/
theorem eq_qpControl_of_isMinNormQpMinimizer {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {a : U} {b : ℝ} {u : U}
    (hu : IsMinNormQpMinimizer a b u) :
    u = qpControl a b := by
  have hfeas : 0 ≤ b ∨ a ≠ 0 := (feasible_halfspace_iff a b).mp ⟨u, hu.1⟩
  have hle : -b ≤ inner ℝ (-a) u := by
    simpa using neg_le_neg hu.1
  have hopt := hu.2 (qpControl a b) (inner_qpControl_le hfeas)
  have hnorm_le : ‖u - 0‖ ^ 2 ≤ ‖Dynamics.halfspaceProj (-a) (-b) 0 - 0‖ ^ 2 := by
    rw [sub_zero, sub_zero, ← qpControl_def]
    linarith
  rw [qpControl_def]
  exact Dynamics.eq_halfspaceProj_of_sq_le (-a) (-b) 0 u hle hnorm_le

end HalfspaceQp

/-! ### Continuous-Time Constricting QP Filter (`eqn:constricting-cbf-condition`,
`eqn:qp-discrete`) -/

section ContinuousConstrictingQp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Minimum-norm constricting CBF QP controller `u*(x, ξ, t)` (`eqn:constricting-cbf-condition`,
`eqn:qp-discrete`) on a real Hilbert space `E`, projecting `0` onto the halfspace defined by
`ConstrictingCbfCondition` via the Riesz representation of `fderiv ℝ h x`. -/
noncomputable def constrictingQpControl
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ) : E :=
  qpControl ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x))
    (γ (constrictingBarrier h ε xT x t) - fderiv ℝ h x (fθ x t + g t • ξ) - ε' t)

/-- Definitional unfolding of `constrictingQpControl`. -/
theorem constrictingQpControl_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ) :
    constrictingQpControl fθ g h ε ε' γ xT x ξ t =
      qpControl ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x))
        (γ (constrictingBarrier h ε xT x t) - fderiv ℝ h x (fθ x t + g t • ξ) - ε' t) :=
  rfl

private lemma constrictingCbfCondition_iff_inner_le
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    ConstrictingCbfCondition fθ g h ε ε' γ xT x ξ t u ↔
      inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x)) u ≤
        γ (constrictingBarrier h ε xT x t) - fderiv ℝ h x (fθ x t + g t • ξ) - ε' t := by
  have hvec : fθ x t + u + g t • ξ = (fθ x t + g t • ξ) + u := by abel
  rw [constrictingCbfCondition_iff, hvec, map_add, InnerProductSpace.toDual_symm_apply]
  constructor <;> intro hle <;> linarith

private lemma riesz_fderiv_ne_zero {h : E → ℝ} {x : E} (hd : fderiv ℝ h x ≠ 0) :
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x) ≠ 0 := by
  intro ha0
  exact hd (by simpa using congrArg (InnerProductSpace.toDual ℝ E) ha0)

/-- Feasibility of `constrictingQpControl` (`eqn:constricting-cbf-condition`, `eqn:qp-discrete`,
`rem:feasibility`): whenever either the uncontrolled drift already satisfies the constricting CBF
condition or `fderiv ℝ h x ≠ 0`, `constrictingQpControl` satisfies `ConstrictingCbfCondition`. -/
theorem constrictingCbfCondition_constrictingQpControl
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ)
    (hfeas :
      0 ≤ γ (constrictingBarrier h ε xT x t) - fderiv ℝ h x (fθ x t + g t • ξ) - ε' t ∨
        fderiv ℝ h x ≠ 0) :
    ConstrictingCbfCondition fθ g h ε ε' γ xT x ξ t
      (constrictingQpControl fθ g h ε ε' γ xT x ξ t) := by
  rw [constrictingCbfCondition_iff_inner_le, constrictingQpControl_def]
  exact inner_qpControl_le (hfeas.imp_right riesz_fderiv_ne_zero)

/-- Optimality of `constrictingQpControl` (`eqn:constricting-cbf-condition`, `eqn:qp-discrete`):
whenever either the uncontrolled drift satisfies the constricting CBF condition or
`fderiv ℝ h x ≠ 0`, `constrictingQpControl` is a minimum-norm QP minimizer for the constricting
CBF halfspace constraint. -/
theorem isMinNormQpMinimizer_constrictingQpControl
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ)
    (hfeas :
      0 ≤ γ (constrictingBarrier h ε xT x t) - fderiv ℝ h x (fθ x t + g t • ξ) - ε' t ∨
        fderiv ℝ h x ≠ 0) :
    IsMinNormQpMinimizer ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x))
      (γ (constrictingBarrier h ε xT x t) - fderiv ℝ h x (fθ x t + g t • ξ) - ε' t)
      (constrictingQpControl fθ g h ε ε' γ xT x ξ t) := by
  rw [constrictingQpControl_def]
  exact isMinNormQpMinimizer_qpControl (hfeas.imp_right riesz_fderiv_ne_zero)

end ContinuousConstrictingQp

/-! ### Discrete Time Grid and Euler-Maruyama Step (`eqn:euler_maruyama`,
`eqn:guided-discrete`) -/

section DiscreteTimeGrid

/-- Uniform discretization step size `Δt = T / K` for `K` sampling steps on `[0, T]`
(`main.tex:154, 369`, `algo:guided-sampling-algo`, line 1). -/
noncomputable def guidedSamplingStepSize (T : ℝ) (K : ℕ) : ℝ :=
  T / (K : ℝ)

/-- Definitional unfolding of `guidedSamplingStepSize`. -/
theorem guidedSamplingStepSize_def (T : ℝ) (K : ℕ) :
    guidedSamplingStepSize T K = T / (K : ℝ) := rfl

/-- Reverse-time grid point `t_k = T - (K - k) Δt` (`k ≤ K`), which equals `k Δt` for `1 ≤ K`
(`guidedSamplingTime_eq_mul`, `main.tex:154, 369`) and satisfies `t_K = T`, `t_{k-1} = t_k - Δt`,
and `t_0 = 0` (`algo:guided-sampling-algo`, lines 1, 8, 9). -/
noncomputable def guidedSamplingTime (T : ℝ) (K k : ℕ) : ℝ :=
  T - ((K - k : ℕ) : ℝ) * guidedSamplingStepSize T K

/-- Definitional unfolding of `guidedSamplingTime`. -/
theorem guidedSamplingTime_def (T : ℝ) (K k : ℕ) :
    guidedSamplingTime T K k = T - ((K - k : ℕ) : ℝ) * guidedSamplingStepSize T K := rfl

/-- At `k = K`, `guidedSamplingTime T K K = T` (`algo:guided-sampling-algo`, line 1). -/
@[simp]
theorem guidedSamplingTime_top (T : ℝ) (K : ℕ) :
    guidedSamplingTime T K K = T := by
  simp [guidedSamplingTime_def]

/-- For `1 ≤ k ≤ K`, `guidedSamplingTime T K (k - 1) = guidedSamplingTime T K k - Δt`
(`algo:guided-sampling-algo`, line 8). -/
theorem guidedSamplingTime_sub_one (T : ℝ) (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    guidedSamplingTime T K (k - 1) =
      guidedSamplingTime T K k - guidedSamplingStepSize T K := by
  have hcast : ((K - (k - 1) : ℕ) : ℝ) = ((K - k : ℕ) : ℝ) + 1 := by
    have hnat : K - (k - 1) = (K - k) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
  rw [guidedSamplingTime_def, guidedSamplingTime_def, hcast]
  ring

/-- For `1 ≤ K`, at the end of sampling `k = 0`, `guidedSamplingTime T K 0 = 0`
(`algo:guided-sampling-algo`, line 9). -/
theorem guidedSamplingTime_zero (T : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    guidedSamplingTime T K 0 = 0 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [guidedSamplingTime_def, guidedSamplingStepSize_def, mul_div_cancel₀ T hKne]

/-- For `1 ≤ K` and `k ≤ K`, `guidedSamplingTime T K k = k * guidedSamplingStepSize T K`, matching
`t_k = k Δt` (`main.tex:154, 369`). -/
theorem guidedSamplingTime_eq_mul (T : ℝ) (K k : ℕ) (hK : 1 ≤ K) (hk : k ≤ K) :
    guidedSamplingTime T K k = (k : ℝ) * guidedSamplingStepSize T K := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((K - k : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := Nat.cast_sub hk
  rw [guidedSamplingTime_def, hcast, guidedSamplingStepSize_def]
  field_simp [hKne]
  ring

end DiscreteTimeGrid

/-! ### Section 3.1 & 4.2 Exact Discrete-Time Guided Process (`eqn:euler_maruyama`,
`eqn:guided-discrete`, `eqn:exact-discrete-cbf`, `thm:discrete-invariance`) -/

section ExactDiscreteProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One reverse-time Euler-Maruyama guided sampling step (`eqn:guided-discrete`, `main.tex:372`):
`x_{k-1} = x_k - [f_θ(x_k, t_k) + u_k] Δt + g(t_k) √Δt ξ_k`. -/
noncomputable def eulerMaruyamaStep (fθ : E → ℝ → E) (g : ℝ → ℝ) (dt : ℝ)
    (x ξ : E) (t : ℝ) (u : E) : E :=
  x - dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ

/-- Definitional unfolding of `eulerMaruyamaStep`. -/
theorem eulerMaruyamaStep_def (fθ : E → ℝ → E) (g : ℝ → ℝ) (dt : ℝ)
    (x ξ : E) (t : ℝ) (u : E) :
    eulerMaruyamaStep fθ g dt x ξ t u =
      x - dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ := rfl

/-- Evaluation lemma for `eulerMaruyamaStep`. -/
@[simp, grind =]
theorem eulerMaruyamaStep_apply (fθ : E → ℝ → E) (g : ℝ → ℝ) (dt : ℝ)
    (x ξ : E) (t : ℝ) (u : E) :
    eulerMaruyamaStep fθ g dt x ξ t u =
      x - dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ := rfl

/-- One unconstrained reverse-time Euler-Maruyama sampling step (`eqn:euler_maruyama`,
`main.tex:156`): `x_{k-1} = x_k - f_θ(x_k, t_k) Δt + g(t_k) √Δt ξ_k`, equal to
`eulerMaruyamaStep fθ g dt x ξ t 0`. -/
noncomputable def unconstrainedEulerMaruyamaStep (fθ : E → ℝ → E) (g : ℝ → ℝ) (dt : ℝ)
    (x ξ : E) (t : ℝ) : E :=
  eulerMaruyamaStep fθ g dt x ξ t 0

/-- Definitional unfolding of `unconstrainedEulerMaruyamaStep`. -/
theorem unconstrainedEulerMaruyamaStep_def (fθ : E → ℝ → E) (g : ℝ → ℝ) (dt : ℝ)
    (x ξ : E) (t : ℝ) :
    unconstrainedEulerMaruyamaStep fθ g dt x ξ t =
      eulerMaruyamaStep fθ g dt x ξ t 0 := rfl

/-- Evaluation lemma for `unconstrainedEulerMaruyamaStep`. -/
@[simp, grind =]
theorem unconstrainedEulerMaruyamaStep_apply (fθ : E → ℝ → E) (g : ℝ → ℝ) (dt : ℝ)
    (x ξ : E) (t : ℝ) :
    unconstrainedEulerMaruyamaStep fθ g dt x ξ t =
      x - dt • fθ x t + (g t * Real.sqrt dt) • ξ := by
  rw [unconstrainedEulerMaruyamaStep_def, eulerMaruyamaStep_apply, add_zero]

/-- Exact discrete-time constricting CBF condition (`eqn:exact-discrete-cbf`, `main.tex:377`):
`h̃(x_{k-1}, t_k - Δt) ≥ (1 - α Δt) h̃(x_k, t_k)`, where
`x_{k-1} = eulerMaruyamaStep fθ g dt x ξ t u`. -/
noncomputable def ExactDiscreteCbfCondition
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (α dt : ℝ)
    (xT x ξ : E) (t : ℝ) (u : E) : Prop :=
  (1 - α * dt) * constrictingBarrier h ε xT x t ≤
    constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt)

/-- Definitional unfolding of `ExactDiscreteCbfCondition`. -/
theorem exactDiscreteCbfCondition_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (α dt : ℝ)
    (xT x ξ : E) (t : ℝ) (u : E) :
    ExactDiscreteCbfCondition fθ g h ε α dt xT x ξ t u =
      ((1 - α * dt) * constrictingBarrier h ε xT x t ≤
        constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt)) :=
  rfl

/-- Characterization of `ExactDiscreteCbfCondition`. -/
@[simp, grind =]
theorem exactDiscreteCbfCondition_iff
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (α dt : ℝ)
    (xT x ξ : E) (t : ℝ) (u : E) :
    ExactDiscreteCbfCondition fθ g h ε α dt xT x ξ t u ↔
      (1 - α * dt) * constrictingBarrier h ε xT x t ≤
        constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) :=
  Iff.rfl

/-- Forward step-count state `x_{K - m}` after `m` reverse-time Euler-Maruyama guided steps under
a general feedback controller `u : E → E → ℝ → E` starting from `x_K` at `t_K = T`
(`eqn:guided-discrete`, `main.tex:372`). -/
noncomputable def discreteGuidedState
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) : ℕ → E
  | 0 => xK
  | m + 1 =>
    let xCurr := discreteGuidedState fθ g u T K xK ξ m
    let k := K - m
    let tCurr := guidedSamplingTime T K k
    let dt := guidedSamplingStepSize T K
    eulerMaruyamaStep fθ g dt xCurr (ξ k) tCurr (u xCurr (ξ k) tCurr)

/-- Base case `m = 0` of `discreteGuidedState`. -/
@[simp]
theorem discreteGuidedState_zero
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) :
    discreteGuidedState fθ g u T K xK ξ 0 = xK := rfl

/-- Inductive step `m + 1` of `discreteGuidedState`. -/
theorem discreteGuidedState_succ
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) (m : ℕ) :
    discreteGuidedState fθ g u T K xK ξ (m + 1) =
      let xCurr := discreteGuidedState fθ g u T K xK ξ m
      let k := K - m
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      eulerMaruyamaStep fθ g dt xCurr (ξ k) tCurr (u xCurr (ξ k) tCurr) :=
  rfl

/-- Discrete guided trajectory `{x_k}_{k = K, ..., 0}` (`eqn:guided-discrete`, `main.tex:372`),
indexed by reverse step `k`. -/
noncomputable def discreteGuidedTrajectory
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) (k : ℕ) : E :=
  discreteGuidedState fθ g u T K xK ξ (K - k)

/-- Definitional unfolding of `discreteGuidedTrajectory`. -/
theorem discreteGuidedTrajectory_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) (k : ℕ) :
    discreteGuidedTrajectory fθ g u T K xK ξ k =
      discreteGuidedState fθ g u T K xK ξ (K - k) :=
  rfl

/-- Initial state `x_K` of `discreteGuidedTrajectory` (`eqn:guided-discrete`). -/
@[simp]
theorem discreteGuidedTrajectory_top
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) :
    discreteGuidedTrajectory fθ g u T K xK ξ K = xK := by
  simp [discreteGuidedTrajectory_def]

/-- Reverse-time recurrence of `discreteGuidedTrajectory` (`eqn:guided-discrete`, `main.tex:372`):
for `1 ≤ k ≤ K`, `x_{k-1}` is obtained by taking one `eulerMaruyamaStep` with control
`u x_k ξ_k t_k`. -/
theorem discreteGuidedTrajectory_step
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (u : E → E → ℝ → E) (T : ℝ) (K : ℕ)
    (xK : E) (ξ : ℕ → E) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    discreteGuidedTrajectory fθ g u T K xK ξ (k - 1) =
      let xCurr := discreteGuidedTrajectory fθ g u T K xK ξ k
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      eulerMaruyamaStep fθ g dt xCurr (ξ k) tCurr (u xCurr (ξ k) tCurr) := by
  have hsub : K - (k - 1) = (K - k) + 1 := by omega
  have hback : K - (K - k) = k := by omega
  rw [discreteGuidedTrajectory_def, hsub, discreteGuidedState_succ]
  dsimp only
  rw [hback, ← discreteGuidedTrajectory_def]

/-- **Theorem 4.2 (Discrete-time reverse invariance, `thm:discrete-invariance`,
`main.tex:381-390`)**: if `1 ≤ K`, `α * Δt ≤ 1`, `h̃` is a constricting barrier on
`[0, T]` (`IsConstrictingBarrier`), and `u` satisfies `ExactDiscreteCbfCondition` at every step
`1 ≤ k ≤ K` along a realized noise sequence `ξ`, then `x_k ∈ constrictingTube h ε x_K t_k` for
all `k ≤ K` and in particular `x_0 ∈ Dynamics.safeSet h`. -/
theorem discrete_reverse_invariance
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {u : E → E → ℝ → E} {T : ℝ} {K : ℕ} (hK : 1 ≤ K) {α : ℝ}
    (hdt : α * guidedSamplingStepSize T K ≤ 1) {xK : E}
    (hcb : IsConstrictingBarrier T h ε xK ε') {ξ : ℕ → E}
    (hcbf : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      let xCurr := discreteGuidedTrajectory fθ g u T K xK ξ k
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      ExactDiscreteCbfCondition fθ g h ε α dt xK xCurr (ξ k) tCurr (u xCurr (ξ k) tCurr)) :
    (∀ k ≤ K,
      discreteGuidedTrajectory fθ g u T K xK ξ k ∈
        constrictingTube h ε xK (guidedSamplingTime T K k)) ∧
      discreteGuidedTrajectory fθ g u T K xK ξ 0 ∈ Dynamics.safeSet h := by
  have hind : ∀ m : ℕ, m ≤ K →
      discreteGuidedTrajectory fθ g u T K xK ξ (K - m) ∈
        constrictingTube h ε xK (guidedSamplingTime T K (K - m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hcb.mem_constrictingTube_horizon
    | succ m ih =>
      intro hmK
      have hmK' : m ≤ K := Nat.le_of_succ_le hmK
      have hprev := ih hmK'
      set k := K - m
      have hk1 : 1 ≤ k := by omega
      have hkK : k ≤ K := Nat.sub_le K m
      have hsub : K - (m + 1) = k - 1 := by omega
      rw [hsub]
      have hstep := hcbf k hk1 hkK
      have htraj := discreteGuidedTrajectory_step fθ g u T K xK ξ hk1 hkK
      dsimp only at hstep htraj
      rw [exactDiscreteCbfCondition_iff, ← htraj,
        ← guidedSamplingTime_sub_one T K k hk1 hkK] at hstep
      rw [mem_constrictingTube_iff] at hprev ⊢
      exact (mul_nonneg (sub_nonneg.mpr hdt) hprev).trans hstep
  have htube : ∀ k ≤ K,
      discreteGuidedTrajectory fθ g u T K xK ξ k ∈
        constrictingTube h ε xK (guidedSamplingTime T K k) := by
    intro k hk
    have hkm : K - k ≤ K := Nat.sub_le K k
    have hback : K - (K - k) = k := Nat.sub_sub_self hk
    have hres := hind (K - k) hkm
    rwa [hback] at hres
  have h0 := htube 0 (Nat.zero_le K)
  rw [guidedSamplingTime_zero T K hK, hcb.constrictingTube_zero_eq] at h0
  exact ⟨htube, h0⟩

end ExactDiscreteProcess

/-! ### Section 4.3 Linearized Discrete-Time CBF, QP, and Algorithm 1 (`sec:implementation`,
`eqn:discrete_cbf_linearized`, `eqn:qp-discrete`, `algo:guided-sampling-algo`) -/

section DiscreteTimeCbf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete-time linearized constricting CBF constraint (`eqn:discrete_cbf_linearized`,
`main.tex:443`, Algorithm 1 line 6):
`h̃_k + ⟨∇_x h̃_k, -[f_θ(x_k, t_k) + u_k] Δt + g(t_k) √Δt ξ_k⟩ - ε'(t_k) Δt ≥ (1 - α Δt) h̃_k`
where `h̃_k = constrictingBarrier h ε x_T x t`. -/
noncomputable def discreteCbfConstraint
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) : Prop :=
  let hk := constrictingBarrier h ε xT x t
  (1 - α * dt) * hk ≤
    hk + fderiv ℝ h x (-dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ) - ε' t * dt

/-- Definitional unfolding of `discreteCbfConstraint`. -/
theorem discreteCbfConstraint_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u =
      ((1 - α * dt) * constrictingBarrier h ε xT x t ≤
        constrictingBarrier h ε xT x t +
          fderiv ℝ h x (-dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ) - ε' t * dt) :=
  rfl

/-- Characterization of `discreteCbfConstraint`. -/
@[simp, grind =]
theorem discreteCbfConstraint_iff
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u ↔
      (1 - α * dt) * constrictingBarrier h ε xT x t ≤
        constrictingBarrier h ε xT x t +
          fderiv ℝ h x (-dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ) - ε' t * dt :=
  Iff.rfl

/-- First-order Taylor expansion of `constrictingBarrier h ε x_T x_{k-1} (t_k - Δt)` around
`(x_k, t_k)` along `x_{k-1} = eulerMaruyamaStep fθ g dt x_k ξ_k t_k u_k`:
`h̃(x_k, t_k) + ⟨∇_x h̃(x_k, t_k), x_{k-1} - x_k⟩ - ε'(t_k) Δt`. -/
noncomputable def linearizedNextBarrier
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) : ℝ :=
  constrictingBarrier h ε xT x t +
    fderiv ℝ h x (eulerMaruyamaStep fθ g dt x ξ t u - x) - ε' t * dt

/-- Definitional unfolding of `linearizedNextBarrier`. -/
theorem linearizedNextBarrier_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u =
      constrictingBarrier h ε xT x t +
        fderiv ℝ h x (eulerMaruyamaStep fθ g dt x ξ t u - x) - ε' t * dt :=
  rfl

/-- Evaluation lemma for `linearizedNextBarrier`. -/
@[simp, grind =]
theorem linearizedNextBarrier_apply
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u =
      constrictingBarrier h ε xT x t +
        fderiv ℝ h x (eulerMaruyamaStep fθ g dt x ξ t u - x) - ε' t * dt :=
  rfl

/-- Per-step first-order Taylor linearization error (`sec:implementation`, `sec:schedule-ablation`,
`tab:schedule-ablation`): `|h̃(x_{k-1}, t_k - Δt) - h̃_{linear,k}|`, measuring the deviation
between the realized next-step constricting barrier and its first-order linear prediction. -/
noncomputable def perStepLinearizationError
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) : ℝ :=
  |constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) -
    linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u|

/-- Definitional unfolding of `perStepLinearizationError`. -/
theorem perStepLinearizationError_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    perStepLinearizationError fθ g h ε ε' dt xT x ξ t u =
      |constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) -
        linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u| :=
  rfl

/-- Evaluation lemma for `perStepLinearizationError`. -/
@[simp, grind =]
theorem perStepLinearizationError_apply
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    perStepLinearizationError fθ g h ε ε' dt xT x ξ t u =
      |constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) -
        linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u| :=
  rfl

/-- `perStepLinearizationError` is always nonnegative. -/
theorem perStepLinearizationError_nonneg
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    0 ≤ perStepLinearizationError fθ g h ε ε' dt xT x ξ t u :=
  abs_nonneg _

/-- `discreteCbfConstraint` states precisely that `linearizedNextBarrier` is bounded below by
`(1 - α Δt) h̃_k`. -/
theorem discreteCbfConstraint_iff_le_linearizedNextBarrier
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u ↔
      (1 - α * dt) * constrictingBarrier h ε xT x t ≤
        linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u := by
  have hdisp :
      eulerMaruyamaStep fθ g dt x ξ t u - x =
        -dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ := by
    rw [eulerMaruyamaStep_apply, sub_eq_add_neg, neg_smul]
    abel
  rw [discreteCbfConstraint_iff, linearizedNextBarrier_apply, hdisp]

/-- Quantitative bridge from `discreteCbfConstraint` to `ExactDiscreteCbfCondition`: the exact
next-step barrier is bounded below by `(1 - α Δt) h̃_k - perStepLinearizationError`
(`main.tex:492`). -/
theorem sub_perStepLinearizationError_le_of_discreteCbfConstraint
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {α dt : ℝ} {xT x ξ : E} {t : ℝ} {u : E}
    (hcbf : discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u) :
    (1 - α * dt) * constrictingBarrier h ε xT x t -
        perStepLinearizationError fθ g h ε ε' dt xT x ξ t u ≤
      constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) := by
  have hle := (discreteCbfConstraint_iff_le_linearizedNextBarrier
    fθ g h ε ε' α dt xT x ξ t u).mp hcbf
  have herr :
      linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u -
          constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) ≤
        perStepLinearizationError fθ g h ε ε' dt xT x ξ t u := by
    rw [perStepLinearizationError_apply, abs_sub_comm]
    exact le_abs_self _
  linarith

/-- If `u` satisfies `discreteCbfConstraint` and `linearizedNextBarrier` does not overestimate
`constrictingBarrier` at the next step, then `ExactDiscreteCbfCondition` holds. -/
theorem exactDiscreteCbfCondition_of_discreteCbfConstraint_of_le
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {α dt : ℝ} {xT x ξ : E} {t : ℝ} {u : E}
    (hcbf : discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u)
    (hlin : linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u ≤
      constrictingBarrier h ε xT (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt)) :
    ExactDiscreteCbfCondition fθ g h ε α dt xT x ξ t u := by
  rw [exactDiscreteCbfCondition_iff]
  have hle := (discreteCbfConstraint_iff_le_linearizedNextBarrier
    fθ g h ε ε' α dt xT x ξ t u).mp hcbf
  exact hle.trans hlin

/-- **One-step linearized barrier invariant**: if `u` satisfies `discreteCbfConstraint`,
`0 ≤ constrictingBarrier h ε x_T x t`, and the step size satisfies `α Δt ≤ 1`, then the
first-order linearized next-step barrier `linearizedNextBarrier` is nonnegative. -/
theorem discreteCbfConstraint_linearized_nonneg
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {α dt : ℝ} {xT x ξ : E} {t : ℝ} {u : E}
    (hcbf : discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u)
    (hhk : 0 ≤ constrictingBarrier h ε xT x t)
    (hdt : α * dt ≤ 1) :
    0 ≤ linearizedNextBarrier fθ g h ε ε' dt xT x ξ t u := by
  have hle := (discreteCbfConstraint_iff_le_linearizedNextBarrier
    fθ g h ε ε' α dt xT x ξ t u).mp hcbf
  have hnonneg :
      0 ≤ (1 - α * dt) * constrictingBarrier h ε xT x t :=
    mul_nonneg (sub_nonneg.mpr hdt) hhk
  exact hnonneg.trans hle

/-- Scalar bound `b_k` of the discrete-time CBF halfspace constraint `inner ℝ a_k u ≤ b_k`
(`eqn:discrete_cbf_linearized`, `eqn:qp-discrete`, `rem:feasibility`, Algorithm 1 line 6). -/
noncomputable def discreteCbfBound
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) : ℝ :=
  let hk := constrictingBarrier h ε xT x t
  (α * hk - fderiv ℝ h x (fθ x t) - ε' t) * dt + fderiv ℝ h x ((g t * Real.sqrt dt) • ξ)

/-- Definitional unfolding of `discreteCbfBound`. -/
theorem discreteCbfBound_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) :
    discreteCbfBound fθ g h ε ε' α dt xT x ξ t =
      (α * constrictingBarrier h ε xT x t -
        fderiv ℝ h x (fθ x t) - ε' t) * dt +
        fderiv ℝ h x ((g t * Real.sqrt dt) • ξ) :=
  rfl

end DiscreteTimeCbf

section DiscreteQpAndAlgorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normal vector `a_k = Δt • R⁻¹(∇_x h(x_k))` of the discrete-time CBF halfspace constraint
`inner ℝ a_k u ≤ b_k` (`eqn:discrete_cbf_linearized`, `rem:feasibility`, Algorithm 1 line 6). -/
noncomputable def discreteCbfNormal (h : E → ℝ) (dt : ℝ) (x : E) : E :=
  dt • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x)

/-- Definitional unfolding of `discreteCbfNormal`. -/
theorem discreteCbfNormal_def (h : E → ℝ) (dt : ℝ) (x : E) :
    discreteCbfNormal h dt x = dt • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x) := rfl

/-- Equivalence between `discreteCbfConstraint` (`eqn:discrete_cbf_linearized`) and the linear
halfspace inequality `inner ℝ (discreteCbfNormal h dt x) u ≤ discreteCbfBound ...`. -/
theorem discreteCbfConstraint_iff_inner_le
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t u ↔
      inner ℝ (discreteCbfNormal h dt x) u ≤ discreteCbfBound fθ g h ε ε' α dt xT x ξ t := by
  have hvec :
      -dt • (fθ x t + u) + (g t * Real.sqrt dt) • ξ =
        (-dt) • fθ x t + (-dt) • u + (g t * Real.sqrt dt) • ξ := by
    rw [smul_add]
  rw [discreteCbfConstraint_iff, discreteCbfNormal_def, discreteCbfBound_def,
    inner_smul_left, RCLike.conj_to_real, InnerProductSpace.toDual_symm_apply, hvec,
    map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  constructor <;> intro hle <;> linarith

/-- Minimum-norm QP controller `u_k*` solved at line 6 of Algorithm 1
(`eqn:qp-discrete`, `algo:guided-sampling-algo`). -/
noncomputable def discreteQpControl
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) : E :=
  qpControl (discreteCbfNormal h dt x) (discreteCbfBound fθ g h ε ε' α dt xT x ξ t)

/-- Definitional unfolding of `discreteQpControl`. -/
theorem discreteQpControl_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ) :
    discreteQpControl fθ g h ε ε' α dt xT x ξ t =
      qpControl (discreteCbfNormal h dt x) (discreteCbfBound fθ g h ε ε' α dt xT x ξ t) :=
  rfl

private lemma discreteCbfNormal_ne_zero {h : E → ℝ} {dt : ℝ} {x : E}
    (hdt : dt ≠ 0) (hd : fderiv ℝ h x ≠ 0) :
    discreteCbfNormal h dt x ≠ 0 := by
  rw [discreteCbfNormal_def, smul_ne_zero_iff]
  refine ⟨hdt, fun ha0 ↦ hd ?_⟩
  simpa using congrArg (InnerProductSpace.toDual ℝ E) ha0

/-- Feasibility of `discreteQpControl` for `discreteCbfConstraint` (`eqn:discrete_cbf_linearized`,
`rem:feasibility`): whenever either `0 ≤ discreteCbfBound ...` or (`dt ≠ 0` and
`fderiv ℝ h x ≠ 0`), `discreteQpControl` satisfies `discreteCbfConstraint`. -/
theorem discreteCbfConstraint_discreteQpControl
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ)
    (hfeas :
      0 ≤ discreteCbfBound fθ g h ε ε' α dt xT x ξ t ∨ (dt ≠ 0 ∧ fderiv ℝ h x ≠ 0)) :
    discreteCbfConstraint fθ g h ε ε' α dt xT x ξ t
      (discreteQpControl fθ g h ε ε' α dt xT x ξ t) := by
  rw [discreteCbfConstraint_iff_inner_le, discreteQpControl_def]
  exact inner_qpControl_le
    (hfeas.imp_right fun ⟨hdt, hd⟩ ↦ discreteCbfNormal_ne_zero hdt hd)

/-- Optimality of `discreteQpControl` (`eqn:qp-discrete`, `rem:feasibility`,
`algo:guided-sampling-algo` line 6): whenever either `0 ≤ discreteCbfBound ...` or (`dt ≠ 0` and
`fderiv ℝ h x ≠ 0`), `discreteQpControl` is a minimum-norm QP minimizer for the discrete CBF
halfspace constraint. -/
theorem isMinNormQpMinimizer_discreteQpControl
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α dt : ℝ) (xT x ξ : E) (t : ℝ)
    (hfeas :
      0 ≤ discreteCbfBound fθ g h ε ε' α dt xT x ξ t ∨ (dt ≠ 0 ∧ fderiv ℝ h x ≠ 0)) :
    IsMinNormQpMinimizer (discreteCbfNormal h dt x)
      (discreteCbfBound fθ g h ε ε' α dt xT x ξ t)
      (discreteQpControl fθ g h ε ε' α dt xT x ξ t) := by
  rw [discreteQpControl_def]
  exact isMinNormQpMinimizer_qpControl
    (hfeas.imp_right fun ⟨hdt, hd⟩ ↦ discreteCbfNormal_ne_zero hdt hd)

/-- Forward step-count state `x_{K - m}` after `m` reverse-time Euler-Maruyama QP steps
starting from initial noise sample `x_K` at `t_K = T` (`algo:guided-sampling-algo`, lines 1-8). -/
noncomputable def guidedSamplingState
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) : ℕ → E
  | 0 => xK
  | m + 1 =>
    let xCurr := guidedSamplingState fθ g h ε ε' α T K xK ξ m
    let k := K - m
    let tCurr := guidedSamplingTime T K k
    let dt := guidedSamplingStepSize T K
    let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
    eulerMaruyamaStep fθ g dt xCurr (ξ k) tCurr uCurr

/-- Base case `m = 0` of `guidedSamplingState`. -/
@[simp]
theorem guidedSamplingState_zero
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) :
    guidedSamplingState fθ g h ε ε' α T K xK ξ 0 = xK := rfl

/-- Inductive step `m + 1` of `guidedSamplingState`. -/
theorem guidedSamplingState_succ
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) (m : ℕ) :
    guidedSamplingState fθ g h ε ε' α T K xK ξ (m + 1) =
      let xCurr := guidedSamplingState fθ g h ε ε' α T K xK ξ m
      let k := K - m
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
      eulerMaruyamaStep fθ g dt xCurr (ξ k) tCurr uCurr :=
  rfl

/-- `guidedSamplingState` equals `discreteGuidedState` instantiated with the closed-form QP
feedback controller `discreteQpControl`. -/
theorem guidedSamplingState_eq_discreteGuidedState
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) (m : ℕ) :
    guidedSamplingState fθ g h ε ε' α T K xK ξ m =
      discreteGuidedState fθ g
        (fun xCurr xi tCurr ↦
          discreteQpControl fθ g h ε ε' α (guidedSamplingStepSize T K) xK xCurr xi tCurr)
        T K xK ξ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [guidedSamplingState_succ, discreteGuidedState_succ]
    dsimp only
    rw [ih]

/-- Discrete trajectory `{x_k}_{k = K, K-1, ..., 0}` generated by Algorithm 1
(`algo:guided-sampling-algo`), indexed by reverse step `k`. -/
noncomputable def guidedSamplingTrajectory
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) (k : ℕ) : E :=
  guidedSamplingState fθ g h ε ε' α T K xK ξ (K - k)

/-- Definitional unfolding of `guidedSamplingTrajectory`. -/
theorem guidedSamplingTrajectory_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) (k : ℕ) :
    guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k =
      guidedSamplingState fθ g h ε ε' α T K xK ξ (K - k) :=
  rfl

/-- `guidedSamplingTrajectory` equals `discreteGuidedTrajectory` instantiated with the
closed-form QP feedback controller `discreteQpControl`. -/
theorem guidedSamplingTrajectory_eq_discreteGuidedTrajectory
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) (k : ℕ) :
    guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k =
      discreteGuidedTrajectory fθ g
        (fun xCurr xi tCurr ↦
          discreteQpControl fθ g h ε ε' α (guidedSamplingStepSize T K) xK xCurr xi tCurr)
        T K xK ξ k :=
  guidedSamplingState_eq_discreteGuidedState fθ g h ε ε' α T K xK ξ (K - k)

/-- Initial state `x_K` of `guidedSamplingTrajectory` (`algo:guided-sampling-algo`, line 1). -/
@[simp]
theorem guidedSamplingTrajectory_top
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) :
    guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ K = xK := by
  simp [guidedSamplingTrajectory_def]

/-- Reverse-time recurrence of `guidedSamplingTrajectory` (`algo:guided-sampling-algo`, lines 2-8):
for `1 ≤ k ≤ K`, `x_{k-1}` is obtained by solving `discreteQpControl` at `(x_k, ξ_k, t_k)` and
taking one `eulerMaruyamaStep`. -/
theorem guidedSamplingTrajectory_step
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) {k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ (k - 1) =
      let xCurr := guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
      eulerMaruyamaStep fθ g dt xCurr (ξ k) tCurr uCurr := by
  have hsub : K - (k - 1) = (K - k) + 1 := by omega
  have hback : K - (K - k) = k := by omega
  rw [guidedSamplingTrajectory_def, hsub, guidedSamplingState_succ]
  dsimp only
  rw [hback, ← guidedSamplingTrajectory_def]

/-- Final output sample `x_0` returned by Algorithm 1 (`algo:guided-sampling-algo`, line 9). -/
noncomputable def guidedSamplingOutput
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) : E :=
  guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ 0

/-- Definitional unfolding of `guidedSamplingOutput`. -/
theorem guidedSamplingOutput_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α T : ℝ) (K : ℕ) (xK : E) (ξ : ℕ → E) :
    guidedSamplingOutput fθ g h ε ε' α T K xK ξ =
      guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ 0 :=
  rfl

/-- **Algorithm 1 step-wise linearized barrier invariance**: at every step `k` where the current
iterate `x_k` lies in `constrictingTube h ε x_K t_k`, the discrete QP is feasible, and
`α Δt ≤ 1`, the controller `u_k*` of Algorithm 1 satisfies `discreteCbfConstraint` and
yields `0 ≤ linearizedNextBarrier`. -/
theorem guidedSamplingTrajectory_step_linearized_nonneg
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {α T : ℝ} {K : ℕ} {xK : E} {ξ : ℕ → E} {k : ℕ}
    (hmem :
      guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k ∈
        constrictingTube h ε xK (guidedSamplingTime T K k))
    (hfeas :
      let xCurr := guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      0 ≤ discreteCbfBound fθ g h ε ε' α dt xK xCurr (ξ k) tCurr ∨
        (dt ≠ 0 ∧ fderiv ℝ h xCurr ≠ 0))
    (hdt : α * guidedSamplingStepSize T K ≤ 1) :
    let xCurr := guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k
    let tCurr := guidedSamplingTime T K k
    let dt := guidedSamplingStepSize T K
    let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
    discreteCbfConstraint fθ g h ε ε' α dt xK xCurr (ξ k) tCurr uCurr ∧
      0 ≤ linearizedNextBarrier fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr := by
  dsimp only
  have hcbf := discreteCbfConstraint_discreteQpControl fθ g h ε ε' α
    (guidedSamplingStepSize T K) xK
    (guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k) (ξ k)
    (guidedSamplingTime T K k) hfeas
  rw [mem_constrictingTube_iff] at hmem
  exact ⟨hcbf, discreteCbfConstraint_linearized_nonneg hcbf hmem hdt⟩

/-- **Algorithm 1 multi-step constricting-tube induction**: if `h̃` is a valid constricting
barrier on `[0, T]` (`IsConstrictingBarrier`), `α Δt ≤ 1`, and along each step `1 ≤ k ≤ K` from
`constrictingTube h ε x_K t_k` the discrete QP is feasible and the first-order Taylor
linearization error from `(x_k, t_k)` to `(x_{k-1}, t_{k-1})` is nonpositive (or absorbed by a
safety margin), then `guidedSamplingTrajectory ... k ∈ constrictingTube h ε x_K t_k` for all
`k ≤ K`. -/
theorem guidedSamplingTrajectory_mem_constrictingTube
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {α T : ℝ} {K : ℕ} {xK : E} {ξ : ℕ → E}
    (hcb : IsConstrictingBarrier T h ε xK ε')
    (hdt : α * guidedSamplingStepSize T K ≤ 1)
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k ∈
        constrictingTube h ε xK (guidedSamplingTime T K k) →
      let xCurr := guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
      (0 ≤ discreteCbfBound fθ g h ε ε' α dt xK xCurr (ξ k) tCurr ∨
        (dt ≠ 0 ∧ fderiv ℝ h xCurr ≠ 0)) ∧
      linearizedNextBarrier fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr ≤
        constrictingBarrier h ε xK
          (guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ (k - 1))
          (guidedSamplingTime T K (k - 1))) :
    ∀ k : ℕ, k ≤ K →
      guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k ∈
        constrictingTube h ε xK (guidedSamplingTime T K k) := by
  have hind : ∀ m : ℕ, m ≤ K →
      guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ (K - m) ∈
        constrictingTube h ε xK (guidedSamplingTime T K (K - m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hcb.mem_constrictingTube_horizon
    | succ m ih =>
      intro hmK
      have hmK' : m ≤ K := Nat.le_of_succ_le hmK
      have hprev := ih hmK'
      set k := K - m
      have hk1 : 1 ≤ k := by omega
      have hkK : k ≤ K := Nat.sub_le K m
      have hsub : K - (m + 1) = k - 1 := by omega
      rw [hsub]
      obtain ⟨hfeas, hlin⟩ := hstep k hk1 hkK hprev
      have hnonneg := (guidedSamplingTrajectory_step_linearized_nonneg hprev hfeas hdt).2
      rw [mem_constrictingTube_iff]
      exact hnonneg.trans hlin
  intro k hk
  have hkm : K - k ≤ K := Nat.sub_le K k
  have hback : K - (K - k) = k := Nat.sub_sub_self hk
  have hres := hind (K - k) hkm
  rwa [hback] at hres

/-- **Algorithm 1 terminal safety guarantee (`algo:guided-sampling-algo`, line 9)**: under the
hypotheses of `guidedSamplingTrajectory_mem_constrictingTube` with `1 ≤ K`, the returned sample
`x_0 = guidedSamplingOutput ...` lies in the target safe set `Dynamics.safeSet h`. -/
theorem guidedSamplingOutput_mem_safeSet
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {α T : ℝ} {K : ℕ} (hK : 1 ≤ K) {xK : E} {ξ : ℕ → E}
    (hcb : IsConstrictingBarrier T h ε xK ε')
    (hdt : α * guidedSamplingStepSize T K ≤ 1)
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k ∈
        constrictingTube h ε xK (guidedSamplingTime T K k) →
      let xCurr := guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ k
      let tCurr := guidedSamplingTime T K k
      let dt := guidedSamplingStepSize T K
      let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
      (0 ≤ discreteCbfBound fθ g h ε ε' α dt xK xCurr (ξ k) tCurr ∨
        (dt ≠ 0 ∧ fderiv ℝ h xCurr ≠ 0)) ∧
      linearizedNextBarrier fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr ≤
        constrictingBarrier h ε xK
          (guidedSamplingTrajectory fθ g h ε ε' α T K xK ξ (k - 1))
          (guidedSamplingTime T K (k - 1))) :
    guidedSamplingOutput fθ g h ε ε' α T K xK ξ ∈ Dynamics.safeSet h := by
  have h0 := guidedSamplingTrajectory_mem_constrictingTube hcb hdt hstep 0 (Nat.zero_le K)
  rw [guidedSamplingTime_zero T K hK, hcb.constrictingTube_zero_eq] at h0
  rw [guidedSamplingOutput_def]
  exact h0

end DiscreteQpAndAlgorithm1

/-! ### Non-Vacuous Affine-Barrier Producer Witness for Theorem 4.2 and Algorithm 1 -/

section AffineDiscreteWitness

/-- For the affine barrier `h(y) = y` and `linearConstriction T c h`, the first-order Taylor
expansion `linearizedNextBarrier` equals the exact next-step constricting barrier
`constrictingBarrier h (linearConstriction T c h) xK (eulerMaruyamaStep ...) (t - dt)` with zero
linearization residual. -/
theorem linearizedNextBarrier_eq_constrictingBarrier_id
    (fθ : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (T c dt xK x ξ t u : ℝ) :
    linearizedNextBarrier fθ g (fun y : ℝ ↦ y) (linearConstriction T c (fun y : ℝ ↦ y))
        (fun _ ↦ (initialViolation (fun y : ℝ ↦ y) xK + c) / T) dt xK x ξ t u =
      constrictingBarrier (fun y : ℝ ↦ y) (linearConstriction T c (fun y : ℝ ↦ y)) xK
        (eulerMaruyamaStep fθ g dt x ξ t u) (t - dt) := by
  have hfd : fderiv ℝ (fun y : ℝ ↦ y) x = ContinuousLinearMap.id ℝ ℝ :=
    (hasFDerivAt_id x).fderiv
  rw [linearizedNextBarrier_apply, hfd, ContinuousLinearMap.id_apply,
    constrictingBarrier_apply, constrictingBarrier_apply, linearConstriction_apply,
    linearConstriction_apply]
  simp only [div_eq_mul_inv]
  ring

/-- For the affine barrier `h(y) = y` and `linearConstriction T c h`, `perStepLinearizationError`
vanishes identically. -/
theorem perStepLinearizationError_id_eq_zero
    (fθ : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (T c dt xK x ξ t u : ℝ) :
    perStepLinearizationError fθ g (fun y : ℝ ↦ y) (linearConstriction T c (fun y : ℝ ↦ y))
        (fun _ ↦ (initialViolation (fun y : ℝ ↦ y) xK + c) / T) dt xK x ξ t u = 0 := by
  rw [perStepLinearizationError_apply,
    linearizedNextBarrier_eq_constrictingBarrier_id fθ g T c dt xK x ξ t u, sub_self, abs_zero]

/-- **Concrete multi-step producer witness for Theorem 4.2 (`discrete_reverse_invariance`) and
Algorithm 1 (`guidedSamplingOutput_mem_safeSet`)**: on `ℝ` with halfspace barrier `h(y) = y`,
horizon `T = 1`, `K = 2` Euler–Maruyama steps (`Δt = 1 / 2`), scalar gain `α = 1 / 2`
(`0 < α`, `α * (1 / 2) = 1 / 4 ≤ 1`), unsafe initial sample `xK = -2 ∉ Dynamics.safeSet h`,
adverse drift `fθ ≡ 1`, noise schedule `g ≡ 1`, adverse noise `ξ ≡ -1`, and linear constriction
`linearConstriction 1 0 h`, `linearizedNextBarrier` coincides with `constrictingBarrier`,
`ExactDiscreteCbfCondition` holds at every step, the trajectory remains in `constrictingTube`,
and Algorithm 1 returns `guidedSamplingOutput ... ∈ Dynamics.safeSet h`. -/
theorem affineGuidedSampling_witness :
    let h : ℝ → ℝ := fun y ↦ y
    let α : ℝ := 1 / 2
    let xK : ℝ := -2
    let ε : ℝ → ℝ → ℝ := linearConstriction 1 0 h
    let ε' : ℝ → ℝ := fun _ ↦ (initialViolation h xK + 0) / 1
    let fθ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let ξ : ℕ → ℝ := fun _ ↦ -1
    let u : ℝ → ℝ → ℝ → ℝ := fun xCurr xi tCurr ↦
      discreteQpControl fθ g h ε ε' α (guidedSamplingStepSize 1 2) xK xCurr xi tCurr
    xK ∉ Dynamics.safeSet h ∧
      0 < α ∧
      α * (1 / 2) = 1 / 4 ∧
      α * guidedSamplingStepSize 1 2 ≤ 1 ∧
      IsConstrictingBarrier 1 h ε xK ε' ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        let xCurr := guidedSamplingTrajectory fθ g h ε ε' α 1 2 xK ξ k
        let tCurr := guidedSamplingTime 1 2 k
        let dt := guidedSamplingStepSize 1 2
        let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
        linearizedNextBarrier fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr =
          constrictingBarrier h ε xK
            (guidedSamplingTrajectory fθ g h ε ε' α 1 2 xK ξ (k - 1))
            (guidedSamplingTime 1 2 (k - 1)) ∧
        perStepLinearizationError fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        let xCurr := discreteGuidedTrajectory fθ g u 1 2 xK ξ k
        let tCurr := guidedSamplingTime 1 2 k
        let dt := guidedSamplingStepSize 1 2
        ExactDiscreteCbfCondition fθ g h ε α dt xK xCurr (ξ k) tCurr (u xCurr (ξ k) tCurr)) ∧
      (∀ k ≤ 2,
        discreteGuidedTrajectory fθ g u 1 2 xK ξ k ∈
          constrictingTube h ε xK (guidedSamplingTime 1 2 k)) ∧
      guidedSamplingOutput fθ g h ε ε' α 1 2 xK ξ ∈ Dynamics.safeSet h := by
  intro h α xK ε ε' fθ g ξ u
  have hxK_unsafe : xK ∉ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]
    norm_num [h, xK]
  have hα : 0 < α := by norm_num [α]
  have hα_prod : α * (1 / 2) = 1 / 4 := by norm_num [α]
  have hdt : α * guidedSamplingStepSize 1 2 ≤ 1 := by
    rw [guidedSamplingStepSize_def]
    norm_num [α]
  have hcb : IsConstrictingBarrier 1 h ε xK ε' :=
    isConstrictingBarrier_linearConstriction zero_lt_one le_rfl h xK
  have hdt_ne : guidedSamplingStepSize 1 2 ≠ 0 := by
    rw [guidedSamplingStepSize_def]
    norm_num
  have hfd_ne : ∀ y : ℝ, fderiv ℝ h y ≠ 0 := by
    intro y
    have hfd : fderiv ℝ h y = ContinuousLinearMap.id ℝ ℝ := (hasFDerivAt_id _).fderiv
    rw [hfd]
    intro h0
    have h1 := ContinuousLinearMap.ext_iff.mp h0 1
    simp at h1
  have hlin_eq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      let xCurr := guidedSamplingTrajectory fθ g h ε ε' α 1 2 xK ξ k
      let tCurr := guidedSamplingTime 1 2 k
      let dt := guidedSamplingStepSize 1 2
      let uCurr := discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
      linearizedNextBarrier fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr =
        constrictingBarrier h ε xK
          (guidedSamplingTrajectory fθ g h ε ε' α 1 2 xK ξ (k - 1))
          (guidedSamplingTime 1 2 (k - 1)) ∧
      perStepLinearizationError fθ g h ε ε' dt xK xCurr (ξ k) tCurr uCurr = 0 := by
    intro k hk1 hkK
    dsimp only
    have hstep_eq := guidedSamplingTrajectory_step fθ g h ε ε' α 1 2 xK ξ hk1 hkK
    dsimp only at hstep_eq
    refine ⟨?_, perStepLinearizationError_id_eq_zero fθ g 1 0
      (guidedSamplingStepSize 1 2) xK
      (guidedSamplingTrajectory fθ g h ε ε' α 1 2 xK ξ k) (ξ k)
      (guidedSamplingTime 1 2 k) _⟩
    rw [hstep_eq, guidedSamplingTime_sub_one 1 2 k hk1 hkK]
    exact linearizedNextBarrier_eq_constrictingBarrier_id fθ g 1 0
      (guidedSamplingStepSize 1 2) xK
      (guidedSamplingTrajectory fθ g h ε ε' α 1 2 xK ξ k) (ξ k)
      (guidedSamplingTime 1 2 k) _
  have hexact : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      let xCurr := discreteGuidedTrajectory fθ g u 1 2 xK ξ k
      let tCurr := guidedSamplingTime 1 2 k
      let dt := guidedSamplingStepSize 1 2
      ExactDiscreteCbfCondition fθ g h ε α dt xK xCurr (ξ k) tCurr (u xCurr (ξ k) tCurr) := by
    intro k hk1 hkK
    dsimp only
    set xCurr := discreteGuidedTrajectory fθ g u 1 2 xK ξ k
    set tCurr := guidedSamplingTime 1 2 k
    set dt := guidedSamplingStepSize 1 2
    have hqp : discreteCbfConstraint fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
        (u xCurr (ξ k) tCurr) :=
      discreteCbfConstraint_discreteQpControl fθ g h ε ε' α dt xK xCurr (ξ k) tCurr
        (Or.inr ⟨hdt_ne, hfd_ne xCurr⟩)
    have hid := linearizedNextBarrier_eq_constrictingBarrier_id fθ g 1 0 dt xK xCurr (ξ k) tCurr
      (u xCurr (ξ k) tCurr)
    exact exactDiscreteCbfCondition_of_discreteCbfConstraint_of_le hqp hid.le
  have hinv := discrete_reverse_invariance (by decide : 1 ≤ 2) hdt hcb hexact
  have hsafe : guidedSamplingOutput fθ g h ε ε' α 1 2 xK ξ ∈ Dynamics.safeSet h := by
    refine guidedSamplingOutput_mem_safeSet (by decide : 1 ≤ 2) hcb hdt ?_
    intro k hk1 hkK _
    dsimp only
    exact ⟨Or.inr ⟨hdt_ne, hfd_ne _⟩, (hlin_eq k hk1 hkK).1.le⟩
  exact ⟨hxK_unsafe, hα, hα_prod, hdt, hcb, hlin_eq, hexact, hinv.1, hsafe⟩

end AffineDiscreteWitness

end Papers.arxiv_2602_21429

end
