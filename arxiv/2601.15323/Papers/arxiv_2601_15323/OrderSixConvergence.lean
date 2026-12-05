module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.OrderFiveConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic

/-!
# Order-6 Convergence of the Three-Point Method under Associative `A₂`

Formalizes the multivariate / Banach-space setting where the three-point iterative scheme achieves
local order-6 convergence around a simple root `α`: when the quadratic normalized Taylor operator
`A₂ = coeffA2 F α` satisfies `A₂(u, A₂(v, w)) = A₂(A₂(u, v), w)`, the 5th-order error operator
`threePointErrorOp5 F α` vanishes identically on the diagonal, upgrading the local convergence
order of `threePointIter F x₀` from `5` to `6`.

The scalar 1D order-6 asymptotic error constant `a₂⁵ - 2 a₂³ a₃ - (5 / 4) a₂ a₃²` and local
order-6 convergence of `scalarParhiGuptaIter` are formalized in `ScalarOrderSixConvergence.lean`.

## Main declarations

* `IsAssociativeBilinear`, `isAssociativeBilinear_def`, `isAssociativeBilinear_iff`:
  associativity predicate `B ![u, B ![v, w]] = B ![B ![u, v], w]` for bounded bilinear maps.
* `threePointErrorOp5_diagonal_eq_zero_of_isAssociative`,
  `threePointStep_sub_root_norm_le_order6_of_isAssociative`,
  `threePointIter_hasErrorEquation_five_zero_of_isAssociative`,
  `threePointIter_convergesOfOrder_six_of_isAssociative`,
  `threePointIter_convergesOfOrder_six_of_isAssociative_euclidean`:
  vanishing of the 5th-order diagonal error and order-6 convergence when `coeffA2 F α` is
  associative.
* `isAssociativeBilinear_coeffA2_scalar`, `diagQuad2DMap`, `orderSix_associative_nonvacuous`:
  unconditional non-degenerate witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`):
  - Section 3, Theorem 1 (lines 166–350): order-6 convergence when `A₂` is associative.

## Formalization notes

* See `OrderFiveConvergence.lean` and `Papers/arxiv-2601.15323/README.md`: in `arXiv:2601.15323v1`,
  Section 3, Theorem 1 assumes associativity of `A₂` implicitly; in general Banach spaces or
  `ℝⁿ` (`n ≥ 2`) without associativity of `A₂`, the convergence order is `5`, while order `6`
  holds whenever `IsAssociativeBilinear (coeffA2 F α)`.
-/

@[expose] public section

open scoped Topology Ring Nat
open Filter Set Metric Finset

namespace Papers.arxiv_2601_15323

section AssociativeOrderSix

/-- A bounded bilinear operator `B : E × E → E` is associative if
`B(u, B(v, w)) = B(B(u, v), w)` for all `u, v, w ∈ E`. -/
def IsAssociativeBilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) E) : Prop :=
  ∀ u v w : E, B ![u, B ![v, w]] = B ![B ![u, v], w]

/-- Unfolding lemma for `IsAssociativeBilinear`. -/
theorem isAssociativeBilinear_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) E) :
    IsAssociativeBilinear B = ∀ u v w : E, B ![u, B ![v, w]] = B ![B ![u, v], w] :=
  rfl

/-- Characterization of `IsAssociativeBilinear`. -/
@[simp]
theorem isAssociativeBilinear_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) E} :
    IsAssociativeBilinear B ↔ ∀ u v w : E, B ![u, B ![v, w]] = B ![B ![u, v], w] :=
  Iff.rfl

/-- When `coeffA2 F α` is associative, the 5-linear error operator `threePointErrorOp5 F α`
vanishes identically on the diagonal `(e, e, e, e, e)`. -/
theorem threePointErrorOp5_diagonal_eq_zero_of_isAssociative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {α : E} (hass : IsAssociativeBilinear (coeffA2 F α)) (e : E) :
    threePointErrorOp5 F α (fun _ ↦ e) = 0 := by
  rw [threePointErrorOp5_diagonal]
  dsimp only
  rw [hass _ e e, sub_self]

/-- Single-step order-6 norm estimate `‖threePointStep F x - α‖ ≤ C * ‖x - α‖ ^ 6` around a
simple root `α` when `coeffA2 F α` is associative. -/
theorem threePointStep_sub_root_norm_le_order6_of_isAssociative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r)
    (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r))
    (hass : IsAssociativeBilinear (coeffA2 F α)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ,
        ‖threePointStep F x - α‖ ≤ C * ‖x - α‖ ^ 6 := by
  obtain ⟨δ, hδ, hδr, C, hC, hrem⟩ := threePointStep_sub_root_norm_le_order5 hr hα hunit hF
  refine ⟨δ, hδ, hδr, C, hC, fun x hx ↦ ?_⟩
  have h := hrem x hx
  rw [threePointErrorOp5_diagonal_eq_zero_of_isAssociative hass (x - α), sub_zero] at h
  exact h

/-- Order-5 error equation with vanishing 5-linear operator (`L = 0`) when `coeffA2 F α` is
associative. -/
theorem threePointIter_hasErrorEquation_five_zero_of_isAssociative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r)
    (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r))
    (hass : IsAssociativeBilinear (coeffA2 F α)) :
    ∃ δ > 0, δ ≤ r ∧
      ∀ x₀ ∈ Metric.ball α δ,
        HasErrorEquation (threePointIter F x₀) α 5 0 := by
  obtain ⟨δ, hδ, hδr, heq⟩ := threePointIter_hasErrorEquation_five hr hα hunit hF
  refine ⟨δ, hδ, hδr, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hlim, hbigo⟩ := heq x₀ hx₀
  refine ⟨hlim, ?_⟩
  simpa [threePointErrorOp5_diagonal_eq_zero_of_isAssociative hass] using hbigo

/-- Local order-6 convergence of the three-point iteration around a simple root `α` in a real
Banach space when `coeffA2 F α` is associative. -/
theorem threePointIter_convergesOfOrder_six_of_isAssociative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r)
    (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r))
    (hass : IsAssociativeBilinear (coeffA2 F α)) :
    ∃ δ > 0, δ ≤ r ∧
      ∀ x₀ ∈ Metric.ball α δ,
        ConvergesOfOrder (threePointIter F x₀) α 6 := by
  obtain ⟨δ₀, hδ₀, hδ₀r, C, hC, hstep⟩ :=
    threePointStep_sub_root_norm_le_order6_of_isAssociative hr hα hunit hF hass
  obtain ⟨δ, hδ, hδ_le, hbasin⟩ :=
    exists_ball_fixedPointIter_tendsto_of_step_bound hδ₀ hC (by norm_num) hstep
  refine ⟨δ, hδ, hδ_le.trans hδ₀r, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hmem, hlim⟩ := hbasin x₀ hx₀
  refine convergesOfOrder_of_eventually_norm_le (C := C) hlim (Eventually.of_forall fun k ↦ ?_)
  simpa only [threePointIter_succ] using
    hstep (threePointIter F x₀ k) (Metric.ball_subset_ball hδ_le (hmem k))

/-- Euclidean specialization of `threePointIter_convergesOfOrder_six_of_isAssociative` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem threePointIter_convergesOfOrder_six_of_isAssociative_euclidean {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r))
    (hass : IsAssociativeBilinear (coeffA2 F α)) :
    ∃ δ > 0, δ ≤ r ∧
      ∀ x₀ ∈ Metric.ball α δ,
        ConvergesOfOrder (threePointIter F x₀) α 6 :=
  threePointIter_convergesOfOrder_six_of_isAssociative hr hα hunit hF hass

/-- On `ℝ`, every normalized bilinear Taylor operator `coeffA2 f α` is associative. -/
theorem isAssociativeBilinear_coeffA2_scalar (f : ℝ → ℝ) (α : ℝ) :
    IsAssociativeBilinear (coeffA2 f α) := by
  intro u v w
  have hlin : ∀ a b : ℝ, coeffA2 f α ![a, b] = a * b * coeffA2 f α ![1, 1] := by
    intro a b
    have h1 : ![a, b] = Function.update ![1, b] 0 (a • (1 : ℝ)) := by
      ext i; fin_cases i <;> simp
    have h2 : ![1, b] = Function.update ![1, 1] 1 (b • (1 : ℝ)) := by
      ext i; fin_cases i <;> simp
    have hup0 : Function.update ![1, b] 0 (1 : ℝ) = ![1, b] := by
      ext i; fin_cases i <;> simp
    have hup1 : Function.update ![1, 1] 1 (1 : ℝ) = ![1, 1] := by
      ext i; fin_cases i <;> simp
    rw [h1, (coeffA2 f α).map_update_smul, hup0, h2, (coeffA2 f α).map_update_smul, hup1]
    simp [smul_eq_mul]; ring
  have huv := hlin u v
  rw [huv, hlin u (coeffA2 f α ![v, w]), hlin v w, hlin (u * v * coeffA2 f α ![1, 1]) w]
  ring

private noncomputable def diagCoord2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma diagCoord2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    diagCoord2 i x = x i := rfl

private noncomputable def diagToLp2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma diagToLp2_apply (f : Fin 2 → ℝ) : diagToLp2 f = WithLp.toLp 2 f := rfl

private noncomputable def diagMulCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0, b * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma diagMulCLM_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diagMulCLM a b v = WithLp.toLp 2 ![a * v 0, b * v 1] := rfl

private noncomputable def diagBilinCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ diagMulCLM (2 * x 0) (2 * x 1)
      map_add' := fun x y ↦ by
        ext v i; fin_cases i <;> simp [diagMulCLM_apply] <;> ring
      map_smul' := fun c x ↦ by
        ext v i; fin_cases i <;> simp [diagMulCLM_apply] <;> ring }
    4 fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      have h0 : |2 * x 0 * v 0| ≤ 2 * ‖x‖ * ‖v‖ := by
        have hx0 := PiLp.norm_apply_le x 0
        have hv0 := PiLp.norm_apply_le v 0
        rw [Real.norm_eq_abs] at hx0 hv0
        have hm : |x 0| * |v 0| ≤ ‖x‖ * ‖v‖ :=
          mul_le_mul hx0 hv0 (abs_nonneg _) (norm_nonneg _)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h1 : |2 * x 1 * v 1| ≤ 2 * ‖x‖ * ‖v‖ := by
        have hx1 := PiLp.norm_apply_le x 1
        have hv1 := PiLp.norm_apply_le v 1
        rw [Real.norm_eq_abs] at hx1 hv1
        have hm : |x 1| * |v 1| ≤ ‖x‖ * ‖v‖ :=
          mul_le_mul hx1 hv1 (abs_nonneg _) (norm_nonneg _)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have htri : ‖WithLp.toLp 2 ![2 * x 0 * v 0, 2 * x 1 * v 1]‖ ≤
          ‖WithLp.toLp 2 ![2 * x 0 * v 0, (0 : ℝ)]‖ +
            ‖WithLp.toLp 2 ![(0 : ℝ), 2 * x 1 * v 1]‖ := by
        convert norm_add_le (WithLp.toLp 2 ![2 * x 0 * v 0, (0 : ℝ)])
          (WithLp.toLp 2 ![(0 : ℝ), 2 * x 1 * v 1]) using 2
        ext i; fin_cases i <;> simp
      have ha : ‖WithLp.toLp 2 ![2 * x 0 * v 0, (0 : ℝ)]‖ = |2 * x 0 * v 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hb : ‖WithLp.toLp 2 ![(0 : ℝ), 2 * x 1 * v 1]‖ = |2 * x 1 * v 1| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      change ‖WithLp.toLp 2 ![2 * x 0 * v 0, 2 * x 1 * v 1]‖ ≤ 4 * ‖x‖ * ‖v‖
      linarith

private lemma diagBilinCLM_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    diagBilinCLM x v = WithLp.toLp 2 ![2 * x 0 * v 0, 2 * x 1 * v 1] := rfl

/-- Non-degenerate 2D decoupled quadratic polynomial map
`diagQuad2DMap (x₀, x₁) = (x₀ + x₀², x₁ + x₁²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagQuad2DMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 0 ^ 2, x 1 + x 1 ^ 2]

/-- Unfolding lemma for `diagQuad2DMap`. -/
theorem diagQuad2DMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    diagQuad2DMap x = WithLp.toLp 2 ![x 0 + x 0 ^ 2, x 1 + x 1 ^ 2] := rfl

private lemma diagQuad2DMap_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ diagQuad2DMap x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + diagBilinCLM x := by
  have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 0 ^ 2)
      ((diagCoord2 0) + ((2 * x 0) • (diagCoord2 0))) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2)
        ((2 * x 0) • (diagCoord2 0)) x := by
      simpa [diagCoord2_apply, Nat.mul_comm] using (diagCoord2 0).hasFDerivAt.pow 2
    exact (diagCoord2 0).hasFDerivAt.add hsq
  have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 + z 1 ^ 2)
      ((diagCoord2 1) + ((2 * x 1) • (diagCoord2 1))) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2)
        ((2 * x 1) • (diagCoord2 1)) x := by
      simpa [diagCoord2_apply, Nat.mul_comm] using (diagCoord2 1).hasFDerivAt.pow 2
    exact (diagCoord2 1).hasFDerivAt.add hsq
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ![z 0 + z 0 ^ 2, z 1 + z 1 ^ 2])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        Fin.cases ((diagCoord2 0) + ((2 * x 0) • (diagCoord2 0)))
          (fun _ ↦ (diagCoord2 1) + ((2 * x 1) • (diagCoord2 1))) i) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hc0
    · exact hc1
  have hcomp := diagToLp2.hasFDerivAt.comp x hpi
  have hfun : (⇑diagToLp2 ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
      ![z 0 + z 0 ^ 2, z 1 + z 1 ^ 2]) = diagQuad2DMap := rfl
  rw [hfun] at hcomp
  rw [hcomp.fderiv]
  ext v i
  fin_cases i
  · rw [ContinuousLinearMap.comp_apply, diagToLp2_apply]
    change (diagCoord2 0 + (2 * x 0) • diagCoord2 0) v = _
    simp [diagCoord2_apply, diagBilinCLM_apply]
  · rw [ContinuousLinearMap.comp_apply, diagToLp2_apply]
    change (diagCoord2 1 + (2 * x 1) • diagCoord2 1) v = _
    simp [diagCoord2_apply, diagBilinCLM_apply]

/-- Unconditional non-degenerate joint witness showing that `diagQuad2DMap` on
`EuclideanSpace ℝ (Fin 2)` satisfies all hypotheses of
`threePointIter_convergesOfOrder_six_of_isAssociative_euclidean` with nonzero associative
`coeffA2 diagQuad2DMap 0` and local order-6 convergence on a ball around `0`. -/
theorem orderSix_associative_nonvacuous :
    diagQuad2DMap 0 = 0 ∧
      IsUnit (fderiv ℝ diagQuad2DMap 0) ∧
      ContDiffOn ℝ 6 diagQuad2DMap (Metric.ball 0 1) ∧
      IsAssociativeBilinear (coeffA2 diagQuad2DMap 0) ∧
      coeffA2 diagQuad2DMap 0 ≠ 0 ∧
      ∃ δ > 0, δ ≤ 1 ∧
        ∀ x₀ ∈ Metric.ball 0 δ, ConvergesOfOrder (threePointIter diagQuad2DMap x₀) 0 6 := by
  have hroot : diagQuad2DMap 0 = 0 := by ext i; fin_cases i <;> simp [diagQuad2DMap]
  have hf0 : fderiv ℝ diagQuad2DMap 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [diagQuad2DMap_fderiv, map_zero, add_zero]
  have hunit : IsUnit (fderiv ℝ diagQuad2DMap 0) := by rw [hf0]; exact isUnit_one
  have hsmooth : ContDiff ℝ ⊤ diagQuad2DMap := by
    refine diagToLp2.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (diagCoord2 0).contDiff.add ((diagCoord2 0).contDiff.pow 2)
    · exact (diagCoord2 1).contDiff.add ((diagCoord2 1).contDiff.pow 2)
  have hF6 : ContDiffOn ℝ 6 diagQuad2DMap (Metric.ball 0 1) :=
    (hsmooth.of_le (by simp)).contDiffOn
  have hA2 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      coeffA2 diagQuad2DMap 0 ![u, v] = WithLp.toLp 2 ![u 0 * v 0, u 1 * v 1] := by
    intro u v
    have hfd : fderiv ℝ (fderiv ℝ diagQuad2DMap) 0 = diagBilinCLM := by
      have hfn : fderiv ℝ diagQuad2DMap =
          fun x ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + diagBilinCLM x :=
        funext diagQuad2DMap_fderiv
      rw [hfn]
      simp
    have hit2 : iteratedFDeriv ℝ 2 diagQuad2DMap 0 ![u, v] = diagBilinCLM u v := by
      rw [← iteratedFDeriv_fderiv_one_apply]
      have h1 : iteratedFDeriv ℝ 1 (fderiv ℝ diagQuad2DMap) 0 (fun _ ↦ u) =
          fderiv ℝ (fderiv ℝ diagQuad2DMap) 0 u := by
        simp
      rw [h1, hfd]
    rw [coeffA2_apply, hit2, hf0]
    have hinv : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).inverse =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ContinuousLinearMap.inverse_eq rfl rfl
    rw [hinv]
    ext i; fin_cases i <;> simp [diagBilinCLM_apply] <;> ring
  have hass : IsAssociativeBilinear (coeffA2 diagQuad2DMap 0) := by
    intro u v w
    rw [hA2 v w, hA2 u _, hA2 u v, hA2 _ w]
    ext i; fin_cases i <;> simp <;> ring
  have hne : coeffA2 diagQuad2DMap 0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun B ↦ (B ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0]]) 0) h0
    rw [hA2] at hval
    simp at hval
  exact ⟨hroot, hunit, hF6, hass, hne,
    threePointIter_convergesOfOrder_six_of_isAssociative_euclidean zero_lt_one hroot hunit hF6 hass⟩

end AssociativeOrderSix

end Papers.arxiv_2601_15323
