module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import PaperLib.Optimization.FrankWolfe.LineSearch

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Euclidean-Ball Projection Model Problem, Invariant Subspace, and Polar Coordinates

We formalize the Euclidean unit-ball boundary projection problem `(P_B)`,
`min_{x ∈ B₁(0)} ‖x - p‖²` with `‖p‖ = 1`, on real inner product spaces, together with its
closed-form linear-minimization oracle, two-dimensional invariant subspace, polar coordinates, and
two-step arbitrary-stepsize termination:

- **Model problem `(P_B)` and closed-form LMO**: `2`-strong convexity and `2`-smoothness of
  `x ↦ ‖x - p‖²`, boundary optimality of `p` on `Metric.closedBall 0 1` when `‖p‖ = 1`, and the
  unique closed-form linear-minimization oracle
  `v = -‖x - p‖⁻¹ • (x - p) = -‖∇f(x)‖⁻¹ • ∇f(x)` for `x ≠ p`.
- **Two-dimensional invariant subspace (`Submodule.span ℝ {p, x 0}`)**: invariance prior to
  reaching `p`, invariance along general Frank-Wolfe sequences that remain at `p`, and
  unconditional invariance along exact line-search and short-step Frank-Wolfe trajectories.
- **Polar coordinates and two-step arbitrary-stepsize termination**: feasibility equivalence
  `x ∈ Metric.closedBall 0 1 ↔ ballPolarCos p x ≤ -(1 / 2) * ballResidual p x` for `x ≠ p`,
  polar interval bounds `[-1, -r / 2] ⊆ [-1, 0]`, exact one-step polar recurrences for arbitrary
  step sizes `γ ∈ [0, 1]`, and two-step termination `x 2 = p` from every
  `x₀ ∈ Metric.closedBall 0 1` for every valid linear-minimization oracle choice.

## Main declarations

- **Model problem `(P_B)` & LMO**: `Papers.arxiv_2602_04378.ballTargetObj`,
  `Papers.arxiv_2602_04378.ballTargetGrad`,
  `Papers.arxiv_2602_04378.strongConvexOn_ballTargetObj`,
  `Papers.arxiv_2602_04378.hasLipschitzGrad_ballTargetObj`,
  `Papers.arxiv_2602_04378.mem_closedBall_of_norm_eq_one`,
  `Papers.arxiv_2602_04378.isMinOn_ballTargetObj_closedBall`,
  `Papers.arxiv_2602_04378.sInf_image_ballTargetObj_closedBall`,
  `Papers.arxiv_2602_04378.ballLMO`, `Papers.arxiv_2602_04378.ballLMO_eq_neg_grad_div_norm`,
  `Papers.arxiv_2602_04378.norm_ballLMO`, `Papers.arxiv_2602_04378.ballLMO_mem_closedBall`,
  `Papers.arxiv_2602_04378.isLinearMinOracle_ballTargetGrad_iff`,
  `Papers.arxiv_2602_04378.isLinearMinOracle_ballTargetGrad_ballLMO`.
- **Invariant subspace**:
  `Papers.arxiv_2602_04378.mem_span_pair_of_isFrankWolfeSeq_before_target`,
  `Papers.arxiv_2602_04378.mem_span_pair_of_isFrankWolfeSeq_ballTargetGrad`,
  `Papers.arxiv_2602_04378.mem_span_pair_of_isExactLineSearchFW_ballTarget`,
  `Papers.arxiv_2602_04378.mem_span_pair_of_isShortStepFW_ballTarget`.
- **Polar coordinates & two-step termination**: `Papers.arxiv_2602_04378.ballResidual`,
  `Papers.arxiv_2602_04378.ballResidual_sq`, `Papers.arxiv_2602_04378.ballResidual_le_two`,
  `Papers.arxiv_2602_04378.ballPolarCos`, `Papers.arxiv_2602_04378.mul_ballPolarCos`,
  `Papers.arxiv_2602_04378.abs_ballPolarCos_le_one`,
  `Papers.arxiv_2602_04378.mem_closedBall_iff_ballPolarCos_le`,
  `Papers.arxiv_2602_04378.ballPolarCos_mem_Icc_neg_half_residual`,
  `Papers.arxiv_2602_04378.ballPolarCos_mem_Icc_neg_one_zero`,
  `Papers.arxiv_2602_04378.ballResidual_step_sq`,
  `Papers.arxiv_2602_04378.inner_step_sub_target`,
  `Papers.arxiv_2602_04378.ballPolarCos_step`,
  `Papers.arxiv_2602_04378.exists_two_step_isFrankWolfeSeq_ball`.

## Source correspondence

Anchored to `main.tex` (Section 2) and
`appendix.tex` (Appendix A):
- `\label{eq:Pball}`, `\label{eq:ball_lmo}`: `Papers.arxiv_2602_04378.ballTargetObj`,
  `Papers.arxiv_2602_04378.ballTargetGrad`,
  `Papers.arxiv_2602_04378.strongConvexOn_ballTargetObj`,
  `Papers.arxiv_2602_04378.hasLipschitzGrad_ballTargetObj`,
  `Papers.arxiv_2602_04378.isMinOn_ballTargetObj_closedBall`,
  `Papers.arxiv_2602_04378.sInf_image_ballTargetObj_closedBall`,
  `Papers.arxiv_2602_04378.ballLMO`,
  `Papers.arxiv_2602_04378.ballLMO_eq_neg_grad_div_norm`,
  `Papers.arxiv_2602_04378.isLinearMinOracle_ballTargetGrad_iff`,
  `Papers.arxiv_2602_04378.isLinearMinOracle_ballTargetGrad_ballLMO`.
- `\label{lem:invariant_subspace}`:
  `Papers.arxiv_2602_04378.mem_span_pair_of_isFrankWolfeSeq_before_target`,
  `Papers.arxiv_2602_04378.mem_span_pair_of_isFrankWolfeSeq_ballTargetGrad`,
  `Papers.arxiv_2602_04378.mem_span_pair_of_isExactLineSearchFW_ballTarget`,
  `Papers.arxiv_2602_04378.mem_span_pair_of_isShortStepFW_ballTarget`.
- `\label{eq:polar_def}`,
  `\label{eq:polar_thetat}`: `Papers.arxiv_2602_04378.ballResidual`,
  `Papers.arxiv_2602_04378.ballPolarCos`,
  `Papers.arxiv_2602_04378.mem_closedBall_iff_ballPolarCos_le`,
  `Papers.arxiv_2602_04378.ballPolarCos_mem_Icc_neg_half_residual`,
  `Papers.arxiv_2602_04378.ballPolarCos_mem_Icc_neg_one_zero`,
  `Papers.arxiv_2602_04378.ballResidual_step_sq`,
  `Papers.arxiv_2602_04378.inner_step_sub_target`,
  `Papers.arxiv_2602_04378.ballPolarCos_step`.
- `\label{prop:ball_twostep}`:
  `Papers.arxiv_2602_04378.exists_two_step_isFrankWolfeSeq_ball`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04378

open Optimization Metric Set
open scoped InnerProductSpace

/-! ### Model problem `(P_B)` and closed-form linear-minimization oracle -/

section ModelProblemNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared Euclidean distance objective `f(x) = ‖x - p‖²` toward boundary target `p`. -/
def ballTargetObj (p x : E) : ℝ := ‖x - p‖ ^ 2

/-- Definitional unfolding of `ballTargetObj`. -/
theorem ballTargetObj_def (p x : E) : ballTargetObj p x = ‖x - p‖ ^ 2 := by
  unfold ballTargetObj
  rfl

@[simp, grind =]
theorem ballTargetObj_self (p : E) : ballTargetObj p p = 0 := by
  simp [ballTargetObj_def]

/-- `ballTargetObj p x` is nonnegative everywhere. -/
theorem ballTargetObj_nonneg (p x : E) : 0 ≤ ballTargetObj p x :=
  sq_nonneg _

@[simp, grind =]
theorem ballTargetObj_eq_zero_iff {p x : E} : ballTargetObj p x = 0 ↔ x = p := by
  rw [ballTargetObj_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Any unit vector `‖p‖ = 1` belongs to `Metric.closedBall (0 : E) 1`. -/
theorem mem_closedBall_of_norm_eq_one {p : E} (hp : ‖p‖ = 1) :
    p ∈ Metric.closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, hp]

/-- `p` minimizes `ballTargetObj p` over `Metric.closedBall (0 : E) 1`. -/
theorem isMinOn_ballTargetObj_closedBall (p : E) :
    IsMinOn (ballTargetObj p) (Metric.closedBall (0 : E) 1) p := by
  refine isMinOn_iff.2 fun x _ ↦ ?_
  rw [ballTargetObj_self]
  exact ballTargetObj_nonneg p x

/-- For `‖p‖ = 1`, the minimum value of `ballTargetObj p` on `Metric.closedBall (0 : E) 1` is
`0`. -/
theorem sInf_image_ballTargetObj_closedBall {p : E} (hp : ‖p‖ = 1) :
    sInf (ballTargetObj p '' Metric.closedBall (0 : E) 1) = 0 := by
  have h0_mem : (0 : ℝ) ∈ ballTargetObj p '' Metric.closedBall (0 : E) 1 :=
    ⟨p, mem_closedBall_of_norm_eq_one hp, ballTargetObj_self p⟩
  have hbdd : BddBelow (ballTargetObj p '' Metric.closedBall (0 : E) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact ballTargetObj_nonneg p x
  refine le_antisymm (csInf_le hbdd h0_mem) (le_csInf ⟨0, h0_mem⟩ ?_)
  rintro _ ⟨x, -, rfl⟩
  exact ballTargetObj_nonneg p x

end ModelProblemNormed

section ModelProblemModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gradient field `∇f(x) = 2 • (x - p)` of `ballTargetObj p`. -/
def ballTargetGrad (p x : E) : E := (2 : ℝ) • (x - p)

/-- Definitional unfolding of `ballTargetGrad`. -/
theorem ballTargetGrad_def (p x : E) : ballTargetGrad p x = (2 : ℝ) • (x - p) := by
  unfold ballTargetGrad
  rfl

@[simp, grind =]
theorem ballTargetGrad_self (p : E) : ballTargetGrad p p = 0 := by
  simp [ballTargetGrad_def]

@[simp, grind =]
theorem ballTargetGrad_eq_zero_iff {p x : E} : ballTargetGrad p x = 0 ↔ x = p := by
  rw [ballTargetGrad_def, smul_eq_zero, sub_eq_zero]
  simp

/-- Closed-form linear-minimization oracle on `Metric.closedBall (0 : E) 1` for `ballTargetGrad p`:
returns `-‖x - p‖⁻¹ • (x - p)` for `x ≠ p` and `p` at `x = p`. -/
def ballLMO (p x : E) : E :=
  by classical exact if x = p then p else -(‖x - p‖⁻¹ • (x - p))

/-- Definitional unfolding of `ballLMO`. -/
theorem ballLMO_def [DecidableEq E] (p x : E) :
    ballLMO p x = if x = p then p else -(‖x - p‖⁻¹ • (x - p)) := by
  unfold ballLMO
  congr

@[simp, grind =]
theorem ballLMO_self (p : E) : ballLMO p p = p := by
  classical
  simp [ballLMO_def]

/-- Evaluation of `ballLMO p x` away from `p`. -/
theorem ballLMO_of_ne {p x : E} (hne : x ≠ p) :
    ballLMO p x = -(‖x - p‖⁻¹ • (x - p)) := by
  classical
  rw [ballLMO_def]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Normalized negative-gradient representation of `ballLMO p x` for `x ≠ p`. -/
theorem ballLMO_eq_neg_grad_div_norm {p x : E} (hne : x ≠ p) :
    ballLMO p x = -(‖ballTargetGrad p x‖⁻¹ • ballTargetGrad p x) := by
  have hr : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  rw [ballLMO_of_ne hne, ballTargetGrad_def, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_smul]
  have hcoeff : ‖x - p‖⁻¹ = (2 * ‖x - p‖)⁻¹ * 2 := by
    field_simp [hr]
  rw [hcoeff]

/-- For `‖p‖ = 1`, `ballLMO p x` always lies on the unit sphere `‖ballLMO p x‖ = 1`. -/
theorem norm_ballLMO {p : E} (hp : ‖p‖ = 1) (x : E) : ‖ballLMO p x‖ = 1 := by
  by_cases hxp : x = p
  · rw [hxp, ballLMO_self, hp]
  · have hr : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
    rw [ballLMO_of_ne hxp, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_cancel₀ hr.ne']

/-- For `‖p‖ = 1`, `ballLMO p x` belongs to `Metric.closedBall (0 : E) 1` for every `x : E`. -/
theorem ballLMO_mem_closedBall {p : E} (hp : ‖p‖ = 1) (x : E) :
    ballLMO p x ∈ Metric.closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_ballLMO hp x]

end ModelProblemModule

section ModelProblemInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ballTargetObj p` is globally `2`-strongly convex on `E`. -/
theorem strongConvexOn_ballTargetObj (p : E) : StrongConvexOn Set.univ 2 (ballTargetObj p) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [ballTargetObj_def, smul_eq_mul]
  let u := x - p
  let w := y - p
  have hcomb : a • x + b • y - p = a • u + b • w := by
    dsimp only [u, w]
    calc
      a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
      _ = a • (x - p) + b • (y - p) := by module
  have hxy : x - y = u - w := (sub_sub_sub_cancel_right x y p).symm
  change ‖a • x + b • y - p‖ ^ 2 ≤
    a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2 - a * b * (2 / 2 * ‖x - y‖ ^ 2)
  refine le_of_eq ?_
  rw [hcomb, hxy, norm_add_sq_real (a • u) (b • w), norm_sub_sq_real u w, real_inner_smul_left,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs]
  linear_combination (a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2) * hab

/-- `ballTargetObj p` has `2`-Lipschitz gradient `ballTargetGrad p` on `E`. -/
theorem hasLipschitzGrad_ballTargetObj (p : E) :
    TauCeti.HasLipschitzGrad 2 (ballTargetObj p) (ballTargetGrad p) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hshift : HasFDerivAt (fun z : E ↦ z - p) (ContinuousLinearMap.id ℝ E) x := by
      simpa using (hasFDerivAt_id x).sub_const p
    have hcomp : HasFDerivAt ((fun w : E ↦ ‖w‖ ^ 2) ∘ fun z : E ↦ z - p)
        ((2 • innerSL ℝ (x - p)).comp (ContinuousLinearMap.id ℝ E)) x :=
      ((hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt).comp x hshift
    change HasFDerivAt ((fun w : E ↦ ‖w‖ ^ 2) ∘ fun z : E ↦ z - p)
      (innerSL ℝ (ballTargetGrad p x)) x
    refine hcomp.congr_fderiv ?_
    ext z
    simp [ballTargetGrad_def, two_smul]
  · have hdiff : ballTargetGrad p x - ballTargetGrad p y = (2 : ℝ) • (x - y) := by
      rw [ballTargetGrad_def, ballTargetGrad_def]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Unique characterization of linear-minimization oracle outputs on `Metric.closedBall 0 1` for
`ballTargetGrad p x` when `x ≠ p`: the unique minimizer is `-‖x - p‖⁻¹ • (x - p)`. -/
theorem isLinearMinOracle_ballTargetGrad_iff {p x v : E} (hne : x ≠ p) :
    IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x) v ↔
      v = -(‖x - p‖⁻¹ • (x - p)) := by
  set r := ‖x - p‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set u := r⁻¹ • (x - p)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hneg_u_mem : -u ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg, hu_norm]
  have hxp_eq : x - p = r • u := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hinner_neg_u : ⟪ballTargetGrad p x, -u⟫_ℝ = -2 * r := by
    rw [ballTargetGrad_def, hxp_eq, inner_neg_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu_norm]
    ring
  constructor
  · intro hv
    have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv.mem
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hle := hv.inner_le hneg_u_mem
    rw [hinner_neg_u, ballTargetGrad_def, hxp_eq, real_inner_smul_left,
      real_inner_smul_left] at hle
    have huv : ⟪u, v⟫_ℝ ≤ -1 := by nlinarith
    have hvu_sq : ‖v + u‖ ^ 2 ≤ 0 := by
      have hvu : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
      rw [norm_add_sq_real, hu_norm, hvu]
      linarith
    have hvu_zero : v + u = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hvu_sq (sq_nonneg _)))
    exact eq_neg_of_add_eq_zero_left hvu_zero
  · rintro rfl
    rw [isLinearMinOracle_iff]
    refine ⟨hneg_u_mem, fun z hz ↦ ?_⟩
    have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    rw [hinner_neg_u, ballTargetGrad_def, real_inner_smul_left]
    have hcs : -r ≤ ⟪x - p, z⟫_ℝ := by
      have h1 : -(r * ‖z‖) ≤ ⟪x - p, z⟫_ℝ :=
        (neg_le_neg (abs_real_inner_le_norm (x - p) z)).trans (neg_abs_le _)
      have h2 : r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz_norm hr.le
      linarith
    linarith

/-- For `‖p‖ = 1`, `ballLMO p x` is always a valid linear-minimization oracle vertex on
`Metric.closedBall (0 : E) 1` for `ballTargetGrad p x`. -/
theorem isLinearMinOracle_ballTargetGrad_ballLMO {p : E} (hp : ‖p‖ = 1) (x : E) :
    IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x) (ballLMO p x) := by
  by_cases hxp : x = p
  · rw [hxp, ballTargetGrad_self, ballLMO_self, isLinearMinOracle_zero_iff]
    exact mem_closedBall_of_norm_eq_one hp
  · rw [ballLMO_of_ne hxp, isLinearMinOracle_ballTargetGrad_iff hxp]

end ModelProblemInner

/-! ### Two-dimensional invariant subspace `span {p, x 0}` -/

section InvariantSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any Frank-Wolfe sequence on `Metric.closedBall 0 1` for `ballTargetGrad p` that has not
reached `p` before step `t` stays in `Submodule.span ℝ {p, x 0}` up to step `t`. -/
theorem mem_span_pair_of_isFrankWolfeSeq_before_target {p : E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (hseq : IsFrankWolfeSeq (Metric.closedBall (0 : E) 1) (ballTargetGrad p) x v γ)
    {t : ℕ} (hne : ∀ k < t, x k ≠ p) :
    x t ∈ Submodule.span ℝ ({p, x 0} : Set E) := by
  set V := Submodule.span ℝ ({p, x 0} : Set E)
  have hpV : p ∈ V := Submodule.subset_span (by simp)
  have hx0V : x 0 ∈ V := Submodule.subset_span (by simp)
  induction t with
  | zero => exact hx0V
  | succ t ih =>
    have hxt : x t ≠ p := hne t (Nat.lt_succ_self t)
    have iht : x t ∈ V := ih (fun k hk ↦ hne k (Nat.lt_succ_of_lt hk))
    have hvt : v t = -(‖x t - p‖⁻¹ • (x t - p)) :=
      (isLinearMinOracle_ballTargetGrad_iff hxt).1 (hseq.oracle t)
    have hvV : v t ∈ V := by
      rw [hvt]
      exact V.neg_mem (V.smul_mem _ (V.sub_mem iht hpV))
    rw [hseq.step_eq t]
    exact V.add_mem (V.smul_mem _ iht) (V.smul_mem _ hvV)

/-- Any Frank-Wolfe sequence on `Metric.closedBall 0 1` for `ballTargetGrad p` that remains at `p`
once it reaches `p` stays in `Submodule.span ℝ {p, x 0}` for all `t : ℕ`. -/
theorem mem_span_pair_of_isFrankWolfeSeq_ballTargetGrad {p : E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (hseq : IsFrankWolfeSeq (Metric.closedBall (0 : E) 1) (ballTargetGrad p) x v γ)
    (hterm : ∀ t : ℕ, x t = p → x (t + 1) = p) (t : ℕ) :
    x t ∈ Submodule.span ℝ ({p, x 0} : Set E) := by
  set V := Submodule.span ℝ ({p, x 0} : Set E)
  have hpV : p ∈ V := Submodule.subset_span (by simp)
  have hx0V : x 0 ∈ V := Submodule.subset_span (by simp)
  induction t with
  | zero => exact hx0V
  | succ t ih =>
    by_cases hxt : x t = p
    · rw [hterm t hxt]
      exact hpV
    · have hvt : v t = -(‖x t - p‖⁻¹ • (x t - p)) :=
        (isLinearMinOracle_ballTargetGrad_iff hxt).1 (hseq.oracle t)
      have hvV : v t ∈ V := by
        rw [hvt]
        exact V.neg_mem (V.smul_mem _ (V.sub_mem ih hpV))
      rw [hseq.step_eq t]
      exact V.add_mem (V.smul_mem _ ih) (V.smul_mem _ hvV)

/-- Unconditional invariant-subspace property for exact line-search Frank-Wolfe on
`ballTargetObj p`: every iterate lies in `Submodule.span ℝ {p, x 0}`. -/
theorem mem_span_pair_of_isExactLineSearchFW_ballTarget {p : E} {x : ℕ → E}
    (h : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    (t : ℕ) : x t ∈ Submodule.span ℝ ({p, x 0} : Set E) := by
  have hterm : ∀ k : ℕ, x k = p → x (k + 1) = p := fun k hxk ↦ by
    have hle := h.apply_succ_le k
    rw [hxk, ballTargetObj_self] at hle
    exact ballTargetObj_eq_zero_iff.1 (le_antisymm hle (ballTargetObj_nonneg p _))
  obtain ⟨v, γ, hseq, -⟩ := h
  exact mem_span_pair_of_isFrankWolfeSeq_ballTargetGrad hseq hterm t

/-- Unconditional invariant-subspace property for short-step Frank-Wolfe on `ballTargetGrad p` (for
any smoothness parameter `L : ℝ`, in particular `L = 2`): every iterate lies in
`Submodule.span ℝ {p, x 0}`. -/
theorem mem_span_pair_of_isShortStepFW_ballTarget {p : E} {L : ℝ} {x : ℕ → E}
    (h : IsShortStepFW (Metric.closedBall (0 : E) 1) L (ballTargetGrad p) x) (t : ℕ) :
    x t ∈ Submodule.span ℝ ({p, x 0} : Set E) := by
  obtain ⟨v, γ, hseq, hγ⟩ := h
  refine mem_span_pair_of_isFrankWolfeSeq_ballTargetGrad hseq (fun k hxk ↦ ?_) t
  have hγ0 : γ k = 0 := by
    rw [hγ k, hxk, ballTargetGrad_self, frankWolfeShortStep_zero_grad]
  rw [hseq.step_eq k, hxk, hγ0]
  simp

end InvariantSubspace

/-! ### Polar coordinates `(r_t, θ_t)` and two-step termination -/

section PolarResidualNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Residual norm `r = ‖x - p‖` measuring Euclidean distance to the target `p`. -/
def ballResidual (p x : E) : ℝ := ‖x - p‖

/-- Definitional unfolding of `ballResidual`. -/
theorem ballResidual_def (p x : E) : ballResidual p x = ‖x - p‖ := by
  unfold ballResidual
  rfl

@[simp, grind =]
theorem ballResidual_self (p : E) : ballResidual p p = 0 := by
  simp [ballResidual_def]

/-- `ballResidual p x` is always nonnegative. -/
theorem ballResidual_nonneg (p x : E) : 0 ≤ ballResidual p x :=
  norm_nonneg _

@[simp, grind =]
theorem ballResidual_eq_zero_iff {p x : E} : ballResidual p x = 0 ↔ x = p := by
  rw [ballResidual_def, norm_eq_zero, sub_eq_zero]

/-- `ballResidual p x` is strictly positive if and only if `x ≠ p`. -/
theorem ballResidual_pos_iff {p x : E} : 0 < ballResidual p x ↔ x ≠ p := by
  rw [ballResidual_def, norm_pos_iff, sub_ne_zero]

/-- Squaring `ballResidual p x` recovers `ballTargetObj p x`. -/
theorem ballResidual_sq (p x : E) : ballResidual p x ^ 2 = ballTargetObj p x := by
  rw [ballResidual_def, ballTargetObj_def]

/-- On `Metric.closedBall 0 1` with `‖p‖ = 1`, `ballResidual p x` is at most `2`. -/
theorem ballResidual_le_two {p x : E} (hp : ‖p‖ = 1) (hx : x ∈ Metric.closedBall (0 : E) 1) :
    ballResidual p x ≤ 2 := by
  have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  calc
    ballResidual p x = ‖x - p‖ := ballResidual_def p x
    _ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

end PolarResidualNormed

section PolarAndTwoStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polar angle cosine `θ = ⟪x - p, p⟫_ℝ / ‖x - p‖` centered at `p`. -/
def ballPolarCos (p x : E) : ℝ := ⟪x - p, p⟫_ℝ / ‖x - p‖

/-- Definitional unfolding of `ballPolarCos`. -/
theorem ballPolarCos_def (p x : E) : ballPolarCos p x = ⟪x - p, p⟫_ℝ / ‖x - p‖ := by
  unfold ballPolarCos
  rfl

@[simp, grind =]
theorem ballPolarCos_self (p : E) : ballPolarCos p p = 0 := by
  simp [ballPolarCos_def]

/-- For `x ≠ p`, `ballResidual p x * ballPolarCos p x = ⟪x - p, p⟫_ℝ`. -/
theorem mul_ballPolarCos {p x : E} (hne : x ≠ p) :
    ballResidual p x * ballPolarCos p x = ⟪x - p, p⟫_ℝ := by
  rw [ballResidual_def, ballPolarCos_def,
    mul_div_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))]

/-- For `‖p‖ = 1`, `|ballPolarCos p x| ≤ 1` holds for every `x : E`. -/
theorem abs_ballPolarCos_le_one {p : E} (hp : ‖p‖ = 1) (x : E) :
    |ballPolarCos p x| ≤ 1 := by
  by_cases hxp : x = p
  · simp [hxp]
  · have hr : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
    rw [ballPolarCos_def, abs_div, abs_of_pos hr, div_le_one hr]
    simpa [hp] using abs_real_inner_le_norm (x - p) p

/-- Polar feasibility equivalence: for `‖p‖ = 1` and `x ≠ p`,
`x ∈ Metric.closedBall (0 : E) 1 ↔ ballPolarCos p x ≤ -(1 / 2) * ballResidual p x`. -/
theorem mem_closedBall_iff_ballPolarCos_le {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    x ∈ Metric.closedBall (0 : E) 1 ↔ ballPolarCos p x ≤ -(1 / 2) * ballResidual p x := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  have hexp : ‖x‖ ^ 2 =
      1 + 2 * (ballResidual p x * ballPolarCos p x) + ballResidual p x ^ 2 := by
    calc
      ‖x‖ ^ 2 = ‖p + (x - p)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖p‖ ^ 2 + 2 * ⟪p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := norm_add_sq_real p (x - p)
      _ = 1 + 2 * (ballResidual p x * ballPolarCos p x) + ballResidual p x ^ 2 := by
        have hcomm : ⟪p, x - p⟫_ℝ = ⟪x - p, p⟫_ℝ := real_inner_comm (x - p) p
        rw [hp, hcomm, ← mul_ballPolarCos hne, ← ballResidual_def]
        ring
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hx
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hprod : 2 * (ballResidual p x * ballPolarCos p x) ≤ -ballResidual p x ^ 2 := by linarith
    nlinarith
  · intro hθ
    have hprod : 2 * (ballResidual p x * ballPolarCos p x) ≤ -ballResidual p x ^ 2 := by nlinarith
    have hx_sq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hx_sq

/-- Polar feasibility bound: for `‖p‖ = 1`, `x ∈ Metric.closedBall 0 1`, and `x ≠ p`,
`ballPolarCos p x ∈ Set.Icc (-1) (-(1 / 2) * ballResidual p x)`. -/
theorem ballPolarCos_mem_Icc_neg_half_residual {p x : E} (hp : ‖p‖ = 1)
    (hx : x ∈ Metric.closedBall (0 : E) 1) (hne : x ≠ p) :
    ballPolarCos p x ∈ Set.Icc (-1 : ℝ) (-(1 / 2) * ballResidual p x) :=
  ⟨neg_le_of_abs_le (abs_ballPolarCos_le_one hp x),
    (mem_closedBall_iff_ballPolarCos_le hp hne).1 hx⟩

/-- Polar interval bound `ballPolarCos p x ∈ Set.Icc (-1) 0` for `‖p‖ = 1`,
`x ∈ Metric.closedBall 0 1`, and `x ≠ p`. -/
theorem ballPolarCos_mem_Icc_neg_one_zero {p x : E} (hp : ‖p‖ = 1)
    (hx : x ∈ Metric.closedBall (0 : E) 1) (hne : x ≠ p) :
    ballPolarCos p x ∈ Set.Icc (-1 : ℝ) 0 := by
  obtain ⟨hlo, hhi⟩ := ballPolarCos_mem_Icc_neg_half_residual hp hx hne
  have hr : 0 ≤ ballResidual p x := ballResidual_nonneg p x
  exact ⟨hlo, by linarith⟩

/-- Vector decomposition `(1 - γ) • x + γ • v - p = ((1 - γ) * r - γ) • (r⁻¹ • (x - p)) - γ • p`
for an LMO vertex `v` at `x ≠ p`. -/
private lemma step_sub_target_eq {p x v : E} (hne : x ≠ p)
    (hv : IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x) v) (γ : ℝ) :
    (1 - γ) • x + γ • v - p =
      ((1 - γ) * ballResidual p x - γ) • ((ballResidual p x)⁻¹ • (x - p)) - γ • p := by
  have hr : ballResidual p x ≠ 0 := (ballResidual_pos_iff.2 hne).ne'
  have hv_eq : v = -((ballResidual p x)⁻¹ • (x - p)) :=
    (isLinearMinOracle_ballTargetGrad_iff hne).1 hv
  rw [hv_eq, smul_smul, sub_mul, mul_inv_cancel_right₀ hr]
  module

/-- One-step squared residual polar recurrence for any step size `γ : ℝ` and LMO vertex `v` at
`x ≠ p` when `‖p‖ = 1`. -/
theorem ballResidual_step_sq {p x v : E} (hp : ‖p‖ = 1) (hne : x ≠ p)
    (hv : IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x) v) (γ : ℝ) :
    ballResidual p ((1 - γ) • x + γ • v) ^ 2 =
      ((1 - γ) * ballResidual p x - γ) ^ 2 -
        2 * γ * ((1 - γ) * ballResidual p x - γ) * ballPolarCos p x + γ ^ 2 := by
  let r := ballResidual p x
  let u := r⁻¹ • (x - p)
  have hr : 0 < r := ballResidual_pos_iff.2 hne
  have hr_eq : ‖x - p‖ = r := ballResidual_def p x
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, hr_eq, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hup : ⟪u, p⟫_ℝ = ballPolarCos p x := by
    dsimp only [u, r]
    rw [real_inner_smul_left, ballResidual_def, ballPolarCos_def, div_eq_inv_mul]
  have hstep : (1 - γ) • x + γ • v - p = ((1 - γ) * r - γ) • u - γ • p :=
    step_sub_target_eq hne hv γ
  rw [ballResidual_def, hstep, norm_sub_sq_real (((1 - γ) * r - γ) • u) (γ • p),
    norm_smul ((1 - γ) * r - γ) u, norm_smul γ p, hu_norm, hp,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hup]
  dsimp only [r]
  ring

/-- Inner-product form of the polar angle update:
`⟪(1 - γ) • x + γ • v - p, p⟫_ℝ = ((1 - γ) * r - γ) * θ - γ`. -/
theorem inner_step_sub_target {p x v : E} (hp : ‖p‖ = 1) (hne : x ≠ p)
    (hv : IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x) v) (γ : ℝ) :
    ⟪(1 - γ) • x + γ • v - p, p⟫_ℝ =
      ((1 - γ) * ballResidual p x - γ) * ballPolarCos p x - γ := by
  rw [step_sub_target_eq hne hv γ, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hp, ballResidual_def, ballPolarCos_def]
  ring

/-- One-step polar cosine recurrence for any step size `γ : ℝ` and LMO vertex `v` at `x ≠ p` when
`‖p‖ = 1`. -/
theorem ballPolarCos_step {p x v : E} (hp : ‖p‖ = 1) (hne : x ≠ p)
    (hv : IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x) v) (γ : ℝ) :
    ballPolarCos p ((1 - γ) • x + γ • v) =
      (((1 - γ) * ballResidual p x - γ) * ballPolarCos p x - γ) /
        ballResidual p ((1 - γ) • x + γ • v) := by
  rw [ballPolarCos_def, ← ballResidual_def, inner_step_sub_target hp hne hv γ]

/-- **Two-step arbitrary-stepsize termination.** For every unit boundary target `‖p‖ = 1` and every
initial point `x₀ ∈ Metric.closedBall 0 1`, there exist step sizes `γ₀, γ₁ ∈ Set.Icc (0 : ℝ) 1`
such that some valid Frank-Wolfe sequence starting at `x₀` uses `(γ₀, γ₁)` and reaches `x 2 = p`,
and every valid Frank-Wolfe sequence starting at `x₀` with step sizes `(γ₀, γ₁)` reaches
`x 2 = p`. -/
theorem exists_two_step_isFrankWolfeSeq_ball {p x₀ : E} (hp : ‖p‖ = 1)
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) 1) :
    ∃ γ₀ ∈ Set.Icc (0 : ℝ) 1, ∃ γ₁ ∈ Set.Icc (0 : ℝ) 1,
      (∃ (x v : ℕ → E) (γ : ℕ → ℝ),
        x 0 = x₀ ∧ γ 0 = γ₀ ∧ γ 1 = γ₁ ∧
          IsFrankWolfeSeq (Metric.closedBall (0 : E) 1) (ballTargetGrad p) x v γ ∧
          x 2 = p) ∧
      (∀ (x v : ℕ → E) (γ : ℕ → ℝ),
        x 0 = x₀ → γ 0 = γ₀ → γ 1 = γ₁ →
          IsFrankWolfeSeq (Metric.closedBall (0 : E) 1) (ballTargetGrad p) x v γ →
          x 2 = p) := by
  by_cases hxp : x₀ = p
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · refine ⟨fun _ ↦ p, fun _ ↦ p, fun _ ↦ 0, hxp.symm, rfl, rfl,
        ⟨mem_closedBall_of_norm_eq_one hp, fun _ ↦ ?_⟩, rfl⟩
      refine ⟨?_, ⟨le_rfl, zero_le_one⟩, by simp⟩
      rw [ballTargetGrad_self, isLinearMinOracle_zero_iff]
      exact mem_closedBall_of_norm_eq_one hp
    · intro x v γ hx0 hγ0 hγ1 hseq
      have hx1 : x 1 = p := by
        rw [hseq.step_eq 0, hx0, hxp, hγ0]
        simp
      rw [show (2 : ℕ) = 1 + 1 from rfl, hseq.step_eq 1, hx1, hγ1]
      simp
  · set r₀ := ballResidual p x₀
    have hr₀ : 0 < r₀ := ballResidual_pos_iff.2 hxp
    have hr₀1 : 0 < r₀ + 1 := by linarith
    let γ₀ : ℝ := r₀ / (r₀ + 1)
    have hγ₀_mem : γ₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr₀.le hr₀1.le, (div_le_one hr₀1).2 (by linarith)⟩
    have hγ₁_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let x₁ : E := (1 / (r₀ + 1)) • p
    have hx₁_step : (1 - γ₀) • x₀ + γ₀ • ballLMO p x₀ = x₁ := by
      rw [ballLMO_of_ne hxp, ← ballResidual_def]
      have h1 : 1 - r₀ / (r₀ + 1) = 1 / (r₀ + 1) := by field_simp [hr₀1.ne']; ring
      have h2 : (r₀ / (r₀ + 1)) * r₀⁻¹ = 1 / (r₀ + 1) := by field_simp [hr₀.ne', hr₀1.ne']
      dsimp only [γ₀]
      rw [h1, smul_neg, smul_smul, h2]
      dsimp only [x₁]
      module
    have hx₁_sub : x₁ - p = (-(r₀ / (r₀ + 1))) • p := by
      dsimp only [x₁]
      have hc : 1 / (r₀ + 1) - 1 = -(r₀ / (r₀ + 1)) := by field_simp [hr₀1.ne']; ring
      calc
        (1 / (r₀ + 1)) • p - p = (1 / (r₀ + 1) - 1) • p := by rw [sub_smul, one_smul]
        _ = (-(r₀ / (r₀ + 1))) • p := by rw [hc]
    have hx₁_norm : ‖x₁ - p‖ = r₀ / (r₀ + 1) := by
      rw [hx₁_sub, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hr₀ hr₀1)]
    have hx₁_ne : x₁ ≠ p :=
      sub_ne_zero.1 (norm_ne_zero_iff.1 (hx₁_norm ▸ (div_pos hr₀ hr₀1).ne'))
    have hx₁_v_eq : -(‖x₁ - p‖⁻¹ • (x₁ - p)) = p := by
      rw [hx₁_norm, hx₁_sub, smul_smul]
      have hinv : (r₀ / (r₀ + 1))⁻¹ * -(r₀ / (r₀ + 1)) = -1 := by
        field_simp [hr₀.ne', hr₀1.ne']
      rw [hinv, neg_one_smul, neg_neg]
    refine ⟨γ₀, hγ₀_mem, 1, hγ₁_mem, ?_, ?_⟩
    · let x : ℕ → E
        | 0 => x₀
        | 1 => x₁
        | _ + 2 => p
      let v : ℕ → E
        | 0 => ballLMO p x₀
        | _ + 1 => p
      let γ : ℕ → ℝ
        | 0 => γ₀
        | 1 => 1
        | _ + 2 => 0
      refine ⟨x, v, γ, rfl, rfl, rfl, ⟨hx₀, fun t ↦ ?_⟩, rfl⟩
      match t with
      | 0 =>
        exact ⟨isLinearMinOracle_ballTargetGrad_ballLMO hp x₀, hγ₀_mem, hx₁_step.symm⟩
      | 1 =>
        refine ⟨(isLinearMinOracle_ballTargetGrad_iff hx₁_ne).2 hx₁_v_eq.symm,
          hγ₁_mem, by simp [x, v, γ]⟩
      | n + 2 =>
        refine ⟨?_, ⟨le_rfl, zero_le_one⟩, by simp [x, v, γ]⟩
        change IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p p) p
        rw [ballTargetGrad_self, isLinearMinOracle_zero_iff]
        exact mem_closedBall_of_norm_eq_one hp
    · intro x v γ hx0 hγ0 hγ1 hseq
      have hv0 : v 0 = ballLMO p x₀ := by
        rw [ballLMO_of_ne hxp]
        exact (isLinearMinOracle_ballTargetGrad_iff hxp).1 (hx0 ▸ hseq.oracle 0)
      have hx1 : x 1 = x₁ := by
        rw [hseq.step_eq 0, hx0, hγ0, hv0, hx₁_step]
      have hv1 : v 1 = p := by
        have hor1 :
            IsLinearMinOracle (Metric.closedBall (0 : E) 1) (ballTargetGrad p x₁) (v 1) :=
          hx1 ▸ hseq.oracle 1
        rw [(isLinearMinOracle_ballTargetGrad_iff hx₁_ne).1 hor1, hx₁_v_eq]
      rw [show (2 : ℕ) = 1 + 1 from rfl, hseq.step_eq 1, hx1, hγ1, hv1]
      simp

end PolarAndTwoStep

end Papers.arxiv_2602_04378

end

end
