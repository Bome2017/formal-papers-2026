module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leticia Becher, "A Data-Constrained
   Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine
   Complex", arXiv:2603.15580 (v1), https://arxiv.org/abs/2603.15580. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15580.BiogeochemicalModel
public import Papers.arxiv_2603_15580.DynamicalTestbed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Sel'kov Limit-Cycle Calibration, Quadrant Residuals, and PEC Stationary Nitrate Bridge

Formalization of `chapterFramework.tex` §4.1.4 and the cross-module Paranaguá Estuarine Complex
(PEC) stationary nitrate calibration bridge (`chapterCalibratingEstuary.tex` §5.4) from
`arXiv:2603.15580v1` under standard Lean axioms:

* Sel'kov glycolysis equilibrium, Fréchet Jacobian, Hopf feasibility locus `IsSelkovFeasible`,
  capped penalty `selkovPenalty`, and five-component DFO-LS residual `selkovMisfitResidual`.
* Cross-module PEC stationary nitrate residual `pecStationaryNitrateResidual` and unique minimizer
  bridge `isConstrainedGlobalMinimizer_pecStationaryNitrateResidual_iff`.
* Piecewise linear curve densification (`segmentSubdivCount`, `linearInterpSegment`), smooth
  4-quadrant partition (`axisTransitionRight`, `axisTransitionLeft`, `quadrantWeight`),
  nearest-observation residuals (`nearestObsDist`, `quadrantObsResidual`), heuristic and capped
  misfits (`selkovHeuristicMisfit`, `cappedHeuristicMisfit`, `gridMax`, `gridMedian`), and the
  non-degenerate 4-quadrant witness `selkov_four_quadrant_witness`.
-/

public section

namespace Papers.arxiv_2603_15580

/-! ### Sel'kov Glycolysis System, Hopf Feasibility Locus, and Penalty -/

/-- Right-hand side of the nonlinear two-dimensional Sel'kov glycolysis ODE system. -/
noncomputable def selkovRHS (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-p 0 + p 1 * (a + p 0 ^ 2), b - p 1 * (a + p 0 ^ 2)]
/-- Unapplied definitional equality for `selkovRHS`. -/
theorem selkovRHS_def (a b : ℝ) :
    selkovRHS a b = fun p ↦
      WithLp.toLp 2 ![-p 0 + p 1 * (a + p 0 ^ 2), b - p 1 * (a + p 0 ^ 2)] := by rfl
/-- First coordinate of `selkovRHS`. -/
@[simp] theorem selkovRHS_apply_zero (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    selkovRHS a b p 0 = -p 0 + p 1 * (a + p 0 ^ 2) := by rfl
/-- Second coordinate of `selkovRHS`. -/
@[simp] theorem selkovRHS_apply_one (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    selkovRHS a b p 1 = b - p 1 * (a + p 0 ^ 2) := by rfl

/-- Unique equilibrium `(b, b / (a + b ^ 2))` of the Sel'kov system for `a > 0`. -/
noncomputable def selkovEquilibrium (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b, b / (a + b ^ 2)]
/-- Unapplied definitional equality for `selkovEquilibrium`. -/
theorem selkovEquilibrium_def :
    selkovEquilibrium = fun a b ↦ WithLp.toLp 2 ![b, b / (a + b ^ 2)] := by rfl
/-- First coordinate of `selkovEquilibrium`. -/
@[simp] theorem selkovEquilibrium_apply_zero (a b : ℝ) : selkovEquilibrium a b 0 = b := by rfl
/-- Second coordinate of `selkovEquilibrium`. -/
@[simp] theorem selkovEquilibrium_apply_one (a b : ℝ) :
    selkovEquilibrium a b 1 = b / (a + b ^ 2) := by rfl

/-- For `0 < a`, `selkovEquilibrium a b` is the unique fixed point of `selkovRHS a b`. -/
theorem isODEFixedPoint_selkovRHS_iff {a b : ℝ} (ha : 0 < a) (p : EuclideanSpace ℝ (Fin 2)) :
    IsODEFixedPoint (selkovRHS a b) p ↔ p = selkovEquilibrium a b := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  rw [isODEFixedPoint_iff]
  constructor
  · intro h
    have h0 : -p 0 + p 1 * (a + p 0 ^ 2) = 0 := by simpa using congrArg (fun v ↦ v 0) h
    have h1 : b - p 1 * (a + p 0 ^ 2) = 0 := by simpa using congrArg (fun v ↦ v 1) h
    have hp0 : p 0 = b := by linarith
    have hp1 : p 1 = b / (a + b ^ 2) := by
      rw [hp0] at h1; exact (eq_div_iff hab).mpr (by linarith)
    ext i; fin_cases i
    · simpa using hp0
    · simpa using hp1
  · rintro rfl
    ext i; fin_cases i
    · change selkovRHS a b (selkovEquilibrium a b) 0 = 0
      rw [selkovRHS_apply_zero, selkovEquilibrium_apply_zero, selkovEquilibrium_apply_one,
        div_mul_cancel₀ b hab, neg_add_cancel]
    · change selkovRHS a b (selkovEquilibrium a b) 1 = 0
      rw [selkovRHS_apply_one, selkovEquilibrium_apply_zero, selkovEquilibrium_apply_one,
        div_mul_cancel₀ b hab, sub_self]

/-- Jacobian matrix of the Sel'kov vector field evaluated at `selkovEquilibrium a b`. -/
noncomputable def selkovEquilJacobian (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1 + 2 * b ^ 2 / (a + b ^ 2), a + b ^ 2],
    ![-2 * b ^ 2 / (a + b ^ 2), -(a + b ^ 2)]]
/-- Unapplied definitional equality for `selkovEquilJacobian`. -/
theorem selkovEquilJacobian_def :
    selkovEquilJacobian = fun a b ↦
      Matrix.of ![![-1 + 2 * b ^ 2 / (a + b ^ 2), a + b ^ 2],
        ![-2 * b ^ 2 / (a + b ^ 2), -(a + b ^ 2)]] := by rfl
/-- Entrywise evaluation of `selkovEquilJacobian`. -/
@[simp] theorem selkovEquilJacobian_apply (a b : ℝ) (i j : Fin 2) :
    selkovEquilJacobian a b i j =
      (![![-1 + 2 * b ^ 2 / (a + b ^ 2), a + b ^ 2],
        ![-2 * b ^ 2 / (a + b ^ 2), -(a + b ^ 2)]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` represented by `selkovEquilJacobian a b`.
-/
noncomputable def selkovEquilJacobianCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      selkovEquilJacobian a b i 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        selkovEquilJacobian a b i 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
/-- Unapplied definitional equality for `selkovEquilJacobianCLM`. -/
theorem selkovEquilJacobianCLM_def :
    selkovEquilJacobianCLM = fun a b ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          selkovEquilJacobian a b i 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            selkovEquilJacobian a b i 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by rfl
/-- Coordinate action of `selkovEquilJacobianCLM` agrees with matrix-vector multiplication by
`selkovEquilJacobian`. -/
@[simp] theorem selkovEquilJacobianCLM_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    selkovEquilJacobianCLM a b v i =
      selkovEquilJacobian a b i 0 * v 0 + selkovEquilJacobian a b i 1 * v 1 := by
  simp [selkovEquilJacobianCLM_def]

/-- Exact Fréchet derivative of `selkovRHS a b` at `selkovEquilibrium a b`. -/
theorem hasFDerivAt_selkovRHS_equilibrium (a b : ℝ) :
    HasFDerivAt (selkovRHS a b) (selkovEquilJacobianCLM a b) (selkovEquilibrium a b) := by
  set p := selkovEquilibrium a b
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hquad : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 ^ 2)
      ((2 * b) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
    have hadd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 ^ 2)
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (p 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            p 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) p :=
      ((hasFDerivAt_const a p).add (hp0.mul hp0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [pow_two])
    have heq : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (p 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          p 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
        (2 * b) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by ext v; simp [p]; ring
    rwa [heq] at hadd
  have hprod : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 * (a + q 0 ^ 2))
      ((2 * b ^ 2 / (a + b ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (a + b ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
    have hm := (hp1.mul hquad).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by rfl)
    have heq : p 1 • ((2 * b) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (a + p 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
        (2 * b ^ 2 / (a + b ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (a + b ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by ext v; simp [p]; ring
    rwa [heq] at hm
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ selkovRHS a b q 0) _ p :=
      (hp0.neg.add hprod).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by simp)
    have heq : -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((2 * b ^ 2 / (a + b ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (a + b ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp (selkovEquilJacobianCLM a b) := by
      ext v; simp [selkovEquilJacobian_apply]; ring
    rwa [heq] at h0
  · have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ selkovRHS a b q 1) _ p :=
      ((hasFDerivAt_const b p).sub hprod).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp)
    have heq : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
        ((2 * b ^ 2 / (a + b ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (a + b ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp (selkovEquilJacobianCLM a b) := by
      ext v; simp [selkovEquilJacobian_apply]; ring
    rwa [heq] at h1

/-- Exact determinant formula `(selkovEquilJacobian a b).det = a + b ^ 2` for `0 < a`. -/
theorem selkovEquilJacobian_det {a b : ℝ} (ha : 0 < a) :
    (selkovEquilJacobian a b).det = a + b ^ 2 := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [selkovEquilJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hab]; ring

/-- Positivity of the Sel'kov equilibrium Jacobian determinant for all `0 < a`. -/
theorem selkovEquilJacobian_det_pos {a b : ℝ} (ha : 0 < a) :
    0 < (selkovEquilJacobian a b).det := by
  rw [selkovEquilJacobian_det ha]; positivity

/-- Exact trace-completion-of-squares identity for the Sel'kov equilibrium Jacobian. -/
theorem selkovEquilJacobian_trace_mul {a b : ℝ} (ha : 0 < a) :
    (a + b ^ 2) * (selkovEquilJacobian a b).trace =
      (1 - 8 * a) / 4 - (b ^ 2 - (1 - 2 * a) / 2) ^ 2 := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  rw [Matrix.trace_fin_two]
  simp only [selkovEquilJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hab]; ring

/-- Sel'kov limit-cycle feasibility region bounded by the Hopf bifurcation curves. -/
def IsSelkovFeasible (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 8 * a ≤ 1 ∧
    (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 ≤ b ^ 2 ∧
    b ^ 2 ≤ (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2
/-- Unapplied definitional equality for `IsSelkovFeasible`. -/
theorem isSelkovFeasible_def :
    IsSelkovFeasible = fun a b ↦
      0 < a ∧ 0 < b ∧ 8 * a ≤ 1 ∧
        (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 ≤ b ^ 2 ∧
        b ^ 2 ≤ (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 := by rfl
/-- Pointwise characterization of `IsSelkovFeasible`. -/
@[simp] theorem isSelkovFeasible_iff (a b : ℝ) :
    IsSelkovFeasible a b ↔
      0 < a ∧ 0 < b ∧ 8 * a ≤ 1 ∧
        (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 ≤ b ^ 2 ∧
        b ^ 2 ≤ (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 := Iff.rfl

/-- Exact Hopf trace characterization: for `0 < a` and `0 < b`, the equilibrium Jacobian has
non-negative trace iff `(a, b)` lies in `IsSelkovFeasible`. -/
theorem selkovEquilJacobian_trace_nonneg_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (selkovEquilJacobian a b).trace ↔ IsSelkovFeasible a b := by
  have hab : 0 < a + b ^ 2 := by positivity
  have htr : 0 ≤ (selkovEquilJacobian a b).trace ↔
      (b ^ 2 - (1 - 2 * a) / 2) ^ 2 ≤ (1 - 8 * a) / 4 := by
    rw [← mul_nonneg_iff_right_nonneg_of_pos hab, selkovEquilJacobian_trace_mul ha]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [htr, isSelkovFeasible_iff]
  constructor
  · intro hsq
    have h8a : 8 * a ≤ 1 := by nlinarith [sq_nonneg (b ^ 2 - (1 - 2 * a) / 2)]
    have hrad : (b ^ 2 - (1 - 2 * a) / 2) ^ 2 ≤ (Real.sqrt (1 - 8 * a) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]; linarith
    have habs := abs_le.mp (abs_le_of_sq_le_sq hrad (by positivity))
    exact ⟨ha, hb, h8a, by linarith, by linarith⟩
  · rintro ⟨_, _, h8a, hlo, hhi⟩
    have habs : |b ^ 2 - (1 - 2 * a) / 2| ≤ |Real.sqrt (1 - 8 * a) / 2| := by
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg (1 - 8 * a)) zero_le_two)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq := sq_le_sq.mpr habs
    rw [div_pow, Real.sq_sqrt (by linarith)] at hsq; linarith

/-- Strict Hopf instability characterization: for `0 < a` and `0 < b`, the equilibrium Jacobian
has strictly positive trace iff `8 * a < 1` and `b ^ 2` lies strictly between the two Hopf
branches. -/
theorem selkovEquilJacobian_trace_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (selkovEquilJacobian a b).trace ↔
      8 * a < 1 ∧ (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 < b ^ 2 ∧
        b ^ 2 < (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 := by
  have hab : 0 < a + b ^ 2 := by positivity
  have htr : 0 < (selkovEquilJacobian a b).trace ↔
      (b ^ 2 - (1 - 2 * a) / 2) ^ 2 < (1 - 8 * a) / 4 := by
    rw [← mul_pos_iff_of_pos_left hab, selkovEquilJacobian_trace_mul ha]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [htr]
  constructor
  · intro hsq
    have h8a : 8 * a < 1 := by nlinarith [sq_nonneg (b ^ 2 - (1 - 2 * a) / 2)]
    have hrad : (b ^ 2 - (1 - 2 * a) / 2) ^ 2 < (Real.sqrt (1 - 8 * a) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]; linarith
    have habs := abs_lt.mp (abs_lt_of_sq_lt_sq hrad (by positivity))
    exact ⟨h8a, by linarith, by linarith⟩
  · rintro ⟨h8a, hlo, hhi⟩
    have habs : |b ^ 2 - (1 - 2 * a) / 2| < |Real.sqrt (1 - 8 * a) / 2| := by
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg (1 - 8 * a)) zero_le_two)]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq := sq_lt_sq.mpr habs
    rw [div_pow, Real.sq_sqrt (by linarith)] at hsq; linarith

/-- First Sel'kov feasibility violation `v1(a, b) = 8 * a - 1`. -/
def selkovV1 (a _b : ℝ) : ℝ := 8 * a - 1
/-- Unapplied definitional equality for `selkovV1`. -/
theorem selkovV1_def : selkovV1 = fun a _b ↦ 8 * a - 1 := by rfl
/-- Pointwise evaluation of `selkovV1`. -/
@[simp] theorem selkovV1_apply (a b : ℝ) : selkovV1 a b = 8 * a - 1 := by rfl

/-- Upper-branch Sel'kov feasibility violation `v2(a, b)`. -/
noncomputable def selkovV2 (a b : ℝ) : ℝ := b ^ 2 - (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2
/-- Unapplied definitional equality for `selkovV2`. -/
theorem selkovV2_def :
    selkovV2 = fun a b ↦ b ^ 2 - (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 := by rfl
/-- Pointwise evaluation of `selkovV2`. -/
@[simp] theorem selkovV2_apply (a b : ℝ) :
    selkovV2 a b = b ^ 2 - (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 := by rfl

/-- Lower-branch Sel'kov feasibility violation `v3(a, b)`. -/
noncomputable def selkovV3 (a b : ℝ) : ℝ := -b ^ 2 + (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2
/-- Unapplied definitional equality for `selkovV3`. -/
theorem selkovV3_def :
    selkovV3 = fun a b ↦ -b ^ 2 + (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 := by rfl
/-- Pointwise evaluation of `selkovV3`. -/
@[simp] theorem selkovV3_apply (a b : ℝ) :
    selkovV3 a b = -b ^ 2 + (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 := by rfl

/-- Capped external feasibility penalty `r_penalty(a, b)` for the Sel'kov residual vector. -/
noncomputable def selkovPenalty (ρMax pScale a b : ℝ) : ℝ :=
  if 0 < selkovV1 a b then ρMax
  else min ρMax (pScale * max 0 (max (selkovV2 a b) (selkovV3 a b)))
/-- Unapplied definitional equality for `selkovPenalty`. -/
theorem selkovPenalty_def :
    selkovPenalty = fun ρMax pScale a b ↦
      if 0 < selkovV1 a b then ρMax
      else min ρMax (pScale * max 0 (max (selkovV2 a b) (selkovV3 a b))) := by rfl
/-- Pointwise evaluation of `selkovPenalty`. -/
@[simp] theorem selkovPenalty_apply (ρMax pScale a b : ℝ) :
    selkovPenalty ρMax pScale a b =
      if 0 < selkovV1 a b then ρMax
      else min ρMax (pScale * max 0 (max (selkovV2 a b) (selkovV3 a b))) := by rfl

/-- Universal non-negativity and ceiling bound `0 ≤ selkovPenalty ≤ ρMax` for positive ceiling
`ρMax` and positive scaling `pScale`. -/
theorem selkovPenalty_bounds {ρMax pScale : ℝ} (hρ : 0 < ρMax) (hp : 0 < pScale) (a b : ℝ) :
    0 ≤ selkovPenalty ρMax pScale a b ∧ selkovPenalty ρMax pScale a b ≤ ρMax := by
  rw [selkovPenalty_apply]
  split_ifs
  · exact ⟨hρ.le, le_refl _⟩
  · exact ⟨le_min hρ.le (mul_nonneg hp.le (le_max_left 0 _)), min_le_left _ _⟩

/-- Exact zero-penalty characterization: for positive `ρMax`, `pScale`, `a`, and `b`,
`selkovPenalty ρMax pScale a b = 0` iff `(a, b)` is Sel'kov-feasible. -/
theorem selkovPenalty_eq_zero_iff {ρMax pScale a b : ℝ} (hρ : 0 < ρMax) (hp : 0 < pScale)
    (ha : 0 < a) (hb : 0 < b) :
    selkovPenalty ρMax pScale a b = 0 ↔ IsSelkovFeasible a b := by
  rw [selkovPenalty_apply, isSelkovFeasible_iff]
  split_ifs with hv1
  · simp only [selkovV1_apply] at hv1
    exact ⟨fun h ↦ absurd h hρ.ne', fun ⟨_, _, h8a, _, _⟩ ↦ by linarith⟩
  · simp only [selkovV1_apply, not_lt] at hv1
    have h8a : 8 * a ≤ 1 := by linarith
    constructor
    · intro h0
      have hmin : pScale * max 0 (max (selkovV2 a b) (selkovV3 a b)) = 0 := by
        rcases min_cases ρMax (pScale * max 0 (max (selkovV2 a b) (selkovV3 a b))) with
          ⟨hL, _⟩ | ⟨hR, _⟩ <;> linarith
      have hle0 : max (selkovV2 a b) (selkovV3 a b) ≤ 0 :=
        max_eq_left_iff.mp ((mul_eq_zero.mp hmin).resolve_left hp.ne')
      have hv2 : selkovV2 a b ≤ 0 := (le_max_left _ _).trans hle0
      have hv3 : selkovV3 a b ≤ 0 := (le_max_right _ _).trans hle0
      simp only [selkovV2_apply, selkovV3_apply] at hv2 hv3
      exact ⟨ha, hb, h8a, by linarith, by linarith⟩
    · rintro ⟨_, _, _, hlo, hhi⟩
      have hmax : max 0 (max (selkovV2 a b) (selkovV3 a b)) = 0 :=
        max_eq_left (max_le (by rw [selkovV2_apply]; linarith) (by rw [selkovV3_apply]; linarith))
      rw [hmax, mul_zero, min_eq_right hρ.le]

/-- Positive penalty iff `(a, b)` violates Sel'kov feasibility (for positive `ρMax`, `pScale`,
`a`, and `b`). -/
theorem selkovPenalty_pos_iff {ρMax pScale a b : ℝ} (hρ : 0 < ρMax) (hp : 0 < pScale)
    (ha : 0 < a) (hb : 0 < b) :
    0 < selkovPenalty ρMax pScale a b ↔ ¬ IsSelkovFeasible a b := by
  have hnn := (selkovPenalty_bounds hρ hp a b).1
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun ⟨_, hne⟩ hf ↦ hne ((selkovPenalty_eq_zero_iff hρ hp ha hb).mpr hf),
    fun hnf ↦ ⟨hnn, fun h0 ↦ hnf ((selkovPenalty_eq_zero_iff hρ hp ha hb).mp h0)⟩⟩

/-- Intended-domain benchmark verification for the Sel'kov test cases: `(0.04, 0.6)` and
`(0.04, 0.9)` lie strictly inside the unstable limit-cycle region with zero penalty, whereas
`(0.04, 1)` (exceeding the upper Hopf branch) and `(0.15, 0.6)` (exceeding `a = 1 / 8`) violate
feasibility and activate the penalty. -/
theorem selkov_benchmarks :
    (IsSelkovFeasible 0.04 0.6 ∧ 0 < (selkovEquilJacobian 0.04 0.6).trace ∧
      selkovPenalty 1 1 0.04 0.6 = 0) ∧
    (IsSelkovFeasible 0.04 0.9 ∧ 0 < (selkovEquilJacobian 0.04 0.9).trace ∧
      selkovPenalty 1 1 0.04 0.9 = 0) ∧
    (¬ IsSelkovFeasible 0.04 1 ∧ 0 < selkovPenalty 1 1 0.04 1) ∧
    (¬ IsSelkovFeasible 0.15 0.6 ∧ selkovPenalty 1 1 0.15 0.6 = 1) := by
  have htr1 : 0 < (selkovEquilJacobian 0.04 0.6).trace := by
    rw [Matrix.trace_fin_two]; simp [selkovEquilJacobian_apply]; norm_num
  have htr2 : 0 < (selkovEquilJacobian 0.04 0.9).trace := by
    rw [Matrix.trace_fin_two]; simp [selkovEquilJacobian_apply]; norm_num
  have htr3 : (selkovEquilJacobian 0.04 1).trace < 0 := by
    rw [Matrix.trace_fin_two]; simp [selkovEquilJacobian_apply]; norm_num
  have hf1 := (selkovEquilJacobian_trace_nonneg_iff (by norm_num) (by norm_num)).mp htr1.le
  have hf2 := (selkovEquilJacobian_trace_nonneg_iff (by norm_num) (by norm_num)).mp htr2.le
  have hnf3 : ¬ IsSelkovFeasible 0.04 1 := by
    rw [← selkovEquilJacobian_trace_nonneg_iff (by norm_num) (by norm_num)]; linarith
  have hnf4 : ¬ IsSelkovFeasible 0.15 0.6 := fun h ↦ by
    rw [isSelkovFeasible_iff] at h; norm_num at h
  refine ⟨⟨hf1, htr1, (selkovPenalty_eq_zero_iff one_pos one_pos (by norm_num) (by norm_num)).mpr
      hf1⟩,
    ⟨hf2, htr2, (selkovPenalty_eq_zero_iff one_pos one_pos (by norm_num) (by norm_num)).mpr hf2⟩,
    ⟨hnf3, (selkovPenalty_pos_iff one_pos one_pos (by norm_num) (by norm_num)).mpr hnf3⟩,
    ⟨hnf4, ?_⟩⟩
  rw [selkovPenalty_apply, selkovV1_apply]
  split_ifs with h
  · rfl
  · norm_num at h

/-- Five-component Sel'kov DFO-LS misfit residual vector combining four quadrant distance
residuals `quadrantRes k ω` (`k : Fin 4`) and the external feasibility penalty
`selkovPenalty ρMax pScale (ω 0) (ω 1)`. -/
noncomputable def selkovMisfitResidual (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρMax pScale : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i : Fin 5 ↦
    if h : i.val < 4 then quadrantRes ⟨i.val, h⟩ ω else selkovPenalty ρMax pScale (ω 0) (ω 1)
/-- Unapplied definitional equality for `selkovMisfitResidual`. -/
theorem selkovMisfitResidual_def
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ρMax pScale : ℝ) :
    selkovMisfitResidual quadrantRes ρMax pScale =
      fun ω ↦ WithLp.toLp 2 fun i : Fin 5 ↦
        if h : i.val < 4 then quadrantRes ⟨i.val, h⟩ ω
        else selkovPenalty ρMax pScale (ω 0) (ω 1) := by rfl
/-- Evaluation of `selkovMisfitResidual` on the first four quadrant distance coordinates. -/
@[simp] theorem selkovMisfitResidual_apply_quadrant
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ρMax pScale : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    selkovMisfitResidual quadrantRes ρMax pScale ω (Fin.castAdd 1 k) = quadrantRes k ω := by
  change (if h : (Fin.castAdd 1 k).val < 4 then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd k.isLt h
/-- Evaluation of `selkovMisfitResidual` on the fifth feasibility-penalty coordinate. -/
@[simp] theorem selkovMisfitResidual_apply_penalty
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ρMax pScale : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    selkovMisfitResidual quadrantRes ρMax pScale ω (Fin.last 4) =
      selkovPenalty ρMax pScale (ω 0) (ω 1) := by rfl

/-- Decomposition of the five-component Sel'kov least-squares misfit into the sum of squared
quadrant distance residuals plus the squared feasibility penalty. -/
theorem leastSquaresMisfit_selkovMisfitResidual_eq
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ρMax pScale : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    leastSquaresMisfit (selkovMisfitResidual quadrantRes ρMax pScale) ω =
      (∑ k : Fin 4, quadrantRes k ω ^ 2) + selkovPenalty ρMax pScale (ω 0) (ω 1) ^ 2 := by
  rw [leastSquaresMisfit_eq_sum_sq, Fin.sum_univ_castSucc, selkovMisfitResidual_apply_penalty]
  congr 1

/-- The squared feasibility penalty lower-bounds the five-component Sel'kov least-squares misfit.
-/
theorem selkovPenalty_sq_le_leastSquaresMisfit_selkovMisfitResidual
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ρMax pScale : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    selkovPenalty ρMax pScale (ω 0) (ω 1) ^ 2 ≤
      leastSquaresMisfit (selkovMisfitResidual quadrantRes ρMax pScale) ω := by
  rw [leastSquaresMisfit_selkovMisfitResidual_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Exact zero-misfit characterization for the five-component Sel'kov misfit residual: for
positive `ρMax`, `pScale`, `ω 0`, and `ω 1`, the least-squares misfit vanishes iff all four
quadrant distance residuals vanish and `(ω 0, ω 1)` lies in `IsSelkovFeasible`. -/
theorem leastSquaresMisfit_selkovMisfitResidual_eq_zero_iff
    {quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ} {ρMax pScale : ℝ}
    (hρ : 0 < ρMax) (hp : 0 < pScale) {ω : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < ω 0) (hb : 0 < ω 1) :
    leastSquaresMisfit (selkovMisfitResidual quadrantRes ρMax pScale) ω = 0 ↔
      (∀ k : Fin 4, quadrantRes k ω = 0) ∧ IsSelkovFeasible (ω 0) (ω 1) := by
  rw [leastSquaresMisfit_selkovMisfitResidual_eq]
  have hq : 0 ≤ ∑ k : Fin 4, quadrantRes k ω ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hp2 : 0 ≤ selkovPenalty ρMax pScale (ω 0) (ω 1) ^ 2 := sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg hq hp2,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _), sq_eq_zero_iff,
    selkovPenalty_eq_zero_iff hρ hp ha hb]
  refine ⟨fun ⟨hq0, hf⟩ ↦ ⟨fun k ↦ sq_eq_zero_iff.mp (hq0 k (Finset.mem_univ k)), hf⟩,
    fun ⟨hq0, hf⟩ ↦ ⟨fun k _ ↦ by simp [hq0 k], hf⟩⟩

/-! ### Cross-Module PEC Stationary Nitrate Calibration Bridge -/

/-- One-parameter stationary nitrate residual comparing `pecStationaryNitrate (ω 0)` against an
observed stationary upper-box nitrate concentration `cNObs`. -/
noncomputable def pecStationaryNitrateResidual
    (volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy cNObs : ℝ)
    (ω : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![pecStationaryNitrate (ω 0) volBox r lam K vMax T sUp
    cNRiver qRiver cNLow qOcean qEbm cPhy - cNObs]
/-- Unapplied definitional equality for `pecStationaryNitrateResidual`. -/
theorem pecStationaryNitrateResidual_def
    (volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy cNObs : ℝ) :
    pecStationaryNitrateResidual volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy cNObs =
      fun ω ↦ WithLp.toLp 2 ![pecStationaryNitrate (ω 0) volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy - cNObs] := by rfl
/-- Coordinate evaluation of `pecStationaryNitrateResidual`. -/
@[simp] theorem pecStationaryNitrateResidual_apply
    (volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy cNObs : ℝ)
    (ω : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    pecStationaryNitrateResidual volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy cNObs ω i =
      pecStationaryNitrate (ω 0) volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy - cNObs := by fin_cases i; rfl

/-- Identifiability of the PEC riverine nitrate multiplier `wRiver` from an observed stationary
nitrate concentration `cNObs` solving `pecNitrateRHS wObs ... cNObs cPhy = 0`. -/
theorem leastSquaresMisfit_pecStationaryNitrateResidual_eq_zero_iff
    {volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy cNObs wObs : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm) (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy)
    (hT : T ≤ 75 / 2) (hRiverPos : 0 < cNRiver * qRiver)
    (hBgSupply : 0 ≤ (cNLow * qOcean) / volBox + r * lam * cPhy)
    (hwObs : 0 ≤ wObs) (hcNObs : 0 ≤ cNObs)
    (hStat : pecNitrateRHS wObs volBox r lam K vMax T sUp
      cNRiver qRiver cNLow qOcean qEbm cNObs cPhy = 0)
    {ω : EuclideanSpace ℝ (Fin 1)} (hω : 0 ≤ ω 0) :
    leastSquaresMisfit (pecStationaryNitrateResidual volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy cNObs) ω = 0 ↔ ω 0 = wObs := by
  have hRivObs : 0 ≤ (wObs * cNRiver * qRiver) / volBox := by
    rw [mul_assoc]; exact div_nonneg (mul_nonneg hwObs hRiverPos.le) hvol.le
  have hcNObs_eq : cNObs = pecStationaryNitrate wObs volBox r lam K vMax T sUp
      cNRiver qRiver cNLow qOcean qEbm cPhy :=
    (pecNitrateRHS_eq_zero_iff_eq_pecStationaryNitrate hvol hK hqEbm hvMax hcPhy hT
      (by linarith) hcNObs).mp hStat
  have hmono := pecStationaryNitrate_strictMonoOn_wRiver (sUp := sUp) hvol hK hqEbm hvMax hcPhy
    hT hRiverPos hBgSupply
  rw [leastSquaresMisfit_eq_zero_iff]
  constructor
  · intro h0
    have hsub : pecStationaryNitrate (ω 0) volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy - cNObs = 0 := by
      simpa using congrArg (fun v ↦ v 0) h0
    exact hmono.injOn hω hwObs (by linarith)
  · intro h
    ext i
    simp [pecStationaryNitrateResidual_apply, h, hcNObs_eq]

/-- Cross-module PEC calibration bridge: under positive estuarine flushing and positive riverine
forcing, the true riverine nitrate weight `wObs ≥ 0` is the unique constrained global minimizer of
the stationary-nitrate least-squares misfit on `{u | 0 ≤ u 0}`. -/
theorem isConstrainedGlobalMinimizer_pecStationaryNitrateResidual_iff
    {volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy cNObs wObs : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm) (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy)
    (hT : T ≤ 75 / 2) (hRiverPos : 0 < cNRiver * qRiver)
    (hBgSupply : 0 ≤ (cNLow * qOcean) / volBox + r * lam * cPhy)
    (hwObs : 0 ≤ wObs) (hcNObs : 0 ≤ cNObs)
    (hStat : pecNitrateRHS wObs volBox r lam K vMax T sUp
      cNRiver qRiver cNLow qOcean qEbm cNObs cPhy = 0)
    (ω : EuclideanSpace ℝ (Fin 1)) :
    IsConstrainedGlobalMinimizer
        (leastSquaresMisfit (pecStationaryNitrateResidual volBox r lam K vMax T sUp
          cNRiver qRiver cNLow qOcean qEbm cPhy cNObs))
        {u | 0 ≤ u 0} ω ↔ ω = WithLp.toLp 2 ![wObs] := by
  set rRes := pecStationaryNitrateResidual volBox r lam K vMax T sUp
    cNRiver qRiver cNLow qOcean qEbm cPhy cNObs
  set ωStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![wObs]
  have hωStar_zero : leastSquaresMisfit rRes ωStar = 0 :=
    (leastSquaresMisfit_pecStationaryNitrateResidual_eq_zero_iff hvol hK hqEbm hvMax hcPhy hT
      hRiverPos hBgSupply hwObs hcNObs hStat hwObs).mpr rfl
  constructor
  · intro hmin
    obtain ⟨hmem, hle⟩ := isConstrainedGlobalMinimizer_iff.mp hmin
    have h0 : leastSquaresMisfit rRes ω = 0 :=
      le_antisymm ((hle ωStar hwObs).trans hωStar_zero.le) (leastSquaresMisfit_nonneg rRes ω)
    have hcoord :=
      (leastSquaresMisfit_pecStationaryNitrateResidual_eq_zero_iff hvol hK hqEbm hvMax hcPhy hT
        hRiverPos hBgSupply hwObs hcNObs hStat hmem).mp h0
    ext i; fin_cases i; simpa [ωStar] using hcoord
  · rintro rfl
    exact isConstrainedGlobalMinimizer_leastSquaresMisfit_of_eq_zero hwObs
      (leastSquaresMisfit_eq_zero_iff.mp hωStar_zero)

/-! ### Piecewise Linear Curve Densification (`chapterFramework.tex` lines 612, 630–631) -/

/-- Number of subdivisions along `[p0, p1]` ensuring step distance `≤ Δc`, clamped at `1`. -/
noncomputable def segmentSubdivCount (Δc : ℝ) (p0 p1 : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  max 1 (Nat.ceil (‖p1 - p0‖ / Δc))
/-- Unapplied definitional equality for `segmentSubdivCount`. -/
theorem segmentSubdivCount_def :
    segmentSubdivCount = fun Δc p0 p1 ↦ max 1 (Nat.ceil (‖p1 - p0‖ / Δc)) := by rfl
/-- Pointwise evaluation of `segmentSubdivCount`. -/
@[simp] theorem segmentSubdivCount_apply (Δc : ℝ) (p0 p1 : EuclideanSpace ℝ (Fin 2)) :
    segmentSubdivCount Δc p0 p1 = max 1 (Nat.ceil (‖p1 - p0‖ / Δc)) := by rfl
/-- `segmentSubdivCount` is strictly positive (`≥ 1`). -/
theorem segmentSubdivCount_pos (Δc : ℝ) (p0 p1 : EuclideanSpace ℝ (Fin 2)) :
    0 < segmentSubdivCount Δc p0 p1 :=
  (segmentSubdivCount_apply Δc p0 p1) ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
/-- Uniform piecewise linear interpolation sample `j` along `[p0, p1]` with `k` steps. -/
noncomputable def linearInterpSegment (p0 p1 : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - (j : ℝ) / (k : ℝ)) • p0 + ((j : ℝ) / (k : ℝ)) • p1
/-- Unapplied definitional equality for `linearInterpSegment`. -/
theorem linearInterpSegment_def (p0 p1 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    linearInterpSegment p0 p1 k = fun j : Fin (k + 1) ↦
      (1 - (j : ℝ) / (k : ℝ)) • p0 + ((j : ℝ) / (k : ℝ)) • p1 := by rfl
/-- Pointwise evaluation of `linearInterpSegment`. -/
@[simp] theorem linearInterpSegment_apply (p0 p1 : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (j : Fin (k + 1)) :
    linearInterpSegment p0 p1 k j =
      (1 - (j : ℝ) / (k : ℝ)) • p0 + ((j : ℝ) / (k : ℝ)) • p1 := by rfl
/-- Initial sample `j = 0` equals `p0`. -/
theorem linearInterpSegment_zero (p0 p1 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    linearInterpSegment p0 p1 k 0 = p0 := by simp [linearInterpSegment_apply]
/-- For `0 < k`, terminal sample `j = Fin.last k` equals `p1`. -/
theorem linearInterpSegment_last (p0 p1 : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    linearInterpSegment p0 p1 k (Fin.last k) = p1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [linearInterpSegment_apply, div_self hk0]
/-- For `0 < k`, every interpolation sample lies in `segment ℝ p0 p1`. -/
theorem linearInterpSegment_mem_segment (p0 p1 : EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    (hk : 0 < k) (j : Fin (k + 1)) :
    linearInterpSegment p0 p1 k j ∈ segment ℝ p0 p1 := by
  rw [linearInterpSegment_apply, segment_eq_image]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hjle : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨(j : ℝ) / (k : ℝ),
    ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le, (div_le_one hkpos).mpr hjle⟩, rfl⟩
/-- For `0 < k`, consecutive samples satisfy `‖x_{j+1} - x_j‖ = ‖p1 - p0‖ / k`. -/
theorem norm_linearInterpSegment_succ_sub_castSucc (p0 p1 : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ‖linearInterpSegment p0 p1 k j.succ - linearInterpSegment p0 p1 k j.castSucc‖ =
      ‖p1 - p0‖ / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiff : linearInterpSegment p0 p1 k j.succ - linearInterpSegment p0 p1 k j.castSucc =
      (1 / (k : ℝ)) • (p1 - p0) := by
    rw [linearInterpSegment_apply, linearInterpSegment_apply]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hkpos.le),
    one_div, inv_mul_eq_div]
/-- For `0 < Δc` and `k = segmentSubdivCount Δc p0 p1`, consecutive step distance is `≤ Δc`. -/
theorem norm_linearInterpSegment_succ_sub_castSucc_le {Δc : ℝ} (hΔ : 0 < Δc)
    (p0 p1 : EuclideanSpace ℝ (Fin 2)) (j : Fin (segmentSubdivCount Δc p0 p1)) :
    ‖linearInterpSegment p0 p1 (segmentSubdivCount Δc p0 p1) j.succ -
        linearInterpSegment p0 p1 (segmentSubdivCount Δc p0 p1) j.castSucc‖ ≤ Δc := by
  have hk := segmentSubdivCount_pos Δc p0 p1
  rw [norm_linearInterpSegment_succ_sub_castSucc p0 p1 hk j, div_le_iff₀ (Nat.cast_pos.mpr hk)]
  have hceil : ‖p1 - p0‖ / Δc ≤ (segmentSubdivCount Δc p0 p1 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (‖p1 - p0‖ / Δc)))
  calc ‖p1 - p0‖ = (‖p1 - p0‖ / Δc) * Δc := (div_mul_cancel₀ _ hΔ.ne').symm
    _ ≤ (segmentSubdivCount Δc p0 p1 : ℝ) * Δc := mul_le_mul_of_nonneg_right hceil hΔ.le
    _ = Δc * (segmentSubdivCount Δc p0 p1 : ℝ) := mul_comm _ _

/-! ### Smooth 4-Quadrant Transition Partition (`chapterFramework.tex` lines 676–683, 842) -/

/-- Piecewise-linear transition ramp from `0` (for `x ≤ c - Δ`) to `1` (for `c + Δ ≤ x`). -/
noncomputable def axisTransitionRight (c Δ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - (c - Δ)) / (2 * Δ)))
/-- Unapplied definitional equality for `axisTransitionRight`. -/
theorem axisTransitionRight_def :
    axisTransitionRight = fun c Δ x ↦ max 0 (min 1 ((x - (c - Δ)) / (2 * Δ))) := by rfl
/-- Pointwise evaluation of `axisTransitionRight`. -/
@[simp] theorem axisTransitionRight_apply (c Δ x : ℝ) :
    axisTransitionRight c Δ x = max 0 (min 1 ((x - (c - Δ)) / (2 * Δ))) := by rfl
/-- `axisTransitionRight` is non-negative. -/
theorem axisTransitionRight_nonneg (c Δ x : ℝ) : 0 ≤ axisTransitionRight c Δ x :=
  (axisTransitionRight_apply c Δ x) ▸ le_max_left 0 _
/-- `axisTransitionRight` is at most `1`. -/
theorem axisTransitionRight_le_one (c Δ x : ℝ) : axisTransitionRight c Δ x ≤ 1 :=
  (axisTransitionRight_apply c Δ x) ▸ max_le zero_le_one (min_le_left _ _)
/-- Continuity of `axisTransitionRight c Δ`. -/
theorem continuous_axisTransitionRight (c Δ : ℝ) : Continuous (axisTransitionRight c Δ) := by
  rw [axisTransitionRight_def]
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const (2 * Δ)))
/-- For `0 < Δ` and `x ≤ c - Δ`, `axisTransitionRight c Δ x = 0`. -/
theorem axisTransitionRight_eq_zero_of_le {c Δ x : ℝ} (hΔ : 0 < Δ) (hx : x ≤ c - Δ) :
    axisTransitionRight c Δ x = 0 := by
  rw [axisTransitionRight_apply]
  exact max_eq_left (min_le_of_right_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)))
/-- For `0 < Δ` and `c + Δ ≤ x`, `axisTransitionRight c Δ x = 1`. -/
theorem axisTransitionRight_eq_one_of_le {c Δ x : ℝ} (hΔ : 0 < Δ) (hx : c + Δ ≤ x) :
    axisTransitionRight c Δ x = 1 := by
  rw [axisTransitionRight_apply,
    min_eq_left ((one_le_div (by positivity)).mpr (by linarith)), max_eq_right zero_le_one]

/-- Complementary transition ramp `1 - axisTransitionRight c Δ x`. -/
noncomputable def axisTransitionLeft (c Δ x : ℝ) : ℝ := 1 - axisTransitionRight c Δ x
/-- Unapplied definitional equality for `axisTransitionLeft`. -/
theorem axisTransitionLeft_def :
    axisTransitionLeft = fun c Δ x ↦ 1 - axisTransitionRight c Δ x := by rfl
/-- Pointwise evaluation of `axisTransitionLeft`. -/
@[simp] theorem axisTransitionLeft_apply (c Δ x : ℝ) :
    axisTransitionLeft c Δ x = 1 - axisTransitionRight c Δ x := by rfl
/-- `axisTransitionLeft` is non-negative. -/
theorem axisTransitionLeft_nonneg (c Δ x : ℝ) : 0 ≤ axisTransitionLeft c Δ x := by
  rw [axisTransitionLeft_apply]; linarith [axisTransitionRight_le_one c Δ x]
/-- `axisTransitionLeft` is at most `1`. -/
theorem axisTransitionLeft_le_one (c Δ x : ℝ) : axisTransitionLeft c Δ x ≤ 1 := by
  rw [axisTransitionLeft_apply]; linarith [axisTransitionRight_nonneg c Δ x]
/-- `axisTransitionLeft` and `axisTransitionRight` sum to `1`. -/
theorem axisTransitionLeft_add_right (c Δ x : ℝ) :
    axisTransitionLeft c Δ x + axisTransitionRight c Δ x = 1 := by
  rw [axisTransitionLeft_apply]; ring
/-- Continuity of `axisTransitionLeft c Δ`. -/
theorem continuous_axisTransitionLeft (c Δ : ℝ) : Continuous (axisTransitionLeft c Δ) := by
  rw [axisTransitionLeft_def]; exact continuous_const.sub (continuous_axisTransitionRight c Δ)
/-- For `0 < Δ` and `x ≤ c - Δ`, `axisTransitionLeft c Δ x = 1`. -/
theorem axisTransitionLeft_eq_one_of_le {c Δ x : ℝ} (hΔ : 0 < Δ) (hx : x ≤ c - Δ) :
    axisTransitionLeft c Δ x = 1 := by
  rw [axisTransitionLeft_apply, axisTransitionRight_eq_zero_of_le hΔ hx, sub_zero]
/-- For `0 < Δ` and `c + Δ ≤ x`, `axisTransitionLeft c Δ x = 0`. -/
theorem axisTransitionLeft_eq_zero_of_le {c Δ x : ℝ} (hΔ : 0 < Δ) (hx : c + Δ ≤ x) :
    axisTransitionLeft c Δ x = 0 := by
  rw [axisTransitionLeft_apply, axisTransitionRight_eq_one_of_le hΔ hx, sub_self]

/-- Smooth 4-quadrant partition weight (`0`: Q1, `1`: Q2, `2`: Q3, `3`: Q4). -/
noncomputable def quadrantWeight (xc yc Δx Δy : ℝ) (k : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ![axisTransitionRight xc Δx (p 0) * axisTransitionRight yc Δy (p 1),
    axisTransitionLeft xc Δx (p 0) * axisTransitionRight yc Δy (p 1),
    axisTransitionLeft xc Δx (p 0) * axisTransitionLeft yc Δy (p 1),
    axisTransitionRight xc Δx (p 0) * axisTransitionLeft yc Δy (p 1)] k
/-- Unapplied definitional equality for `quadrantWeight`. -/
theorem quadrantWeight_def (xc yc Δx Δy : ℝ) :
    quadrantWeight xc yc Δx Δy = fun k p ↦
      ![axisTransitionRight xc Δx (p 0) * axisTransitionRight yc Δy (p 1),
        axisTransitionLeft xc Δx (p 0) * axisTransitionRight yc Δy (p 1),
        axisTransitionLeft xc Δx (p 0) * axisTransitionLeft yc Δy (p 1),
        axisTransitionRight xc Δx (p 0) * axisTransitionLeft yc Δy (p 1)] k := by rfl
/-- Vectorized evaluation of `quadrantWeight`. -/
theorem quadrantWeight_apply (xc yc Δx Δy : ℝ) (k : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    quadrantWeight xc yc Δx Δy k p =
      ![axisTransitionRight xc Δx (p 0) * axisTransitionRight yc Δy (p 1),
        axisTransitionLeft xc Δx (p 0) * axisTransitionRight yc Δy (p 1),
        axisTransitionLeft xc Δx (p 0) * axisTransitionLeft yc Δy (p 1),
        axisTransitionRight xc Δx (p 0) * axisTransitionLeft yc Δy (p 1)] k := by rfl
/-- Q1 (`x ≥ xc, y ≥ yc`) weight at index `0`. -/
@[simp] theorem quadrantWeight_apply_zero (xc yc Δx Δy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    quadrantWeight xc yc Δx Δy 0 p =
      axisTransitionRight xc Δx (p 0) * axisTransitionRight yc Δy (p 1) := by rfl
/-- Q2 (`x ≤ xc, y ≥ yc`) weight at index `1`. -/
@[simp] theorem quadrantWeight_apply_one (xc yc Δx Δy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    quadrantWeight xc yc Δx Δy 1 p =
      axisTransitionLeft xc Δx (p 0) * axisTransitionRight yc Δy (p 1) := by rfl
/-- Q3 (`x ≤ xc, y ≤ yc`) weight at index `2`. -/
@[simp] theorem quadrantWeight_apply_two (xc yc Δx Δy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    quadrantWeight xc yc Δx Δy 2 p =
      axisTransitionLeft xc Δx (p 0) * axisTransitionLeft yc Δy (p 1) := by rfl
/-- Q4 (`x ≥ xc, y ≤ yc`) weight at index `3`. -/
@[simp] theorem quadrantWeight_apply_three (xc yc Δx Δy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    quadrantWeight xc yc Δx Δy 3 p =
      axisTransitionRight xc Δx (p 0) * axisTransitionLeft yc Δy (p 1) := by rfl

/-- Non-negativity of `quadrantWeight`. -/
theorem quadrantWeight_nonneg (xc yc Δx Δy : ℝ) (k : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quadrantWeight xc yc Δx Δy k p := by
  fin_cases k
  · exact mul_nonneg (axisTransitionRight_nonneg _ _ _) (axisTransitionRight_nonneg _ _ _)
  · exact mul_nonneg (axisTransitionLeft_nonneg _ _ _) (axisTransitionRight_nonneg _ _ _)
  · exact mul_nonneg (axisTransitionLeft_nonneg _ _ _) (axisTransitionLeft_nonneg _ _ _)
  · exact mul_nonneg (axisTransitionRight_nonneg _ _ _) (axisTransitionLeft_nonneg _ _ _)

private theorem mul_le_one_of_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

/-- Upper bound `quadrantWeight xc yc Δx Δy k p ≤ 1`. -/
theorem quadrantWeight_le_one (xc yc Δx Δy : ℝ) (k : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    quadrantWeight xc yc Δx Δy k p ≤ 1 := by
  fin_cases k
  · exact mul_le_one_of_le_one (axisTransitionRight_le_one _ _ _)
      (axisTransitionRight_nonneg _ _ _) (axisTransitionRight_le_one _ _ _)
  · exact mul_le_one_of_le_one (axisTransitionLeft_le_one _ _ _)
      (axisTransitionRight_nonneg _ _ _) (axisTransitionRight_le_one _ _ _)
  · exact mul_le_one_of_le_one (axisTransitionLeft_le_one _ _ _)
      (axisTransitionLeft_nonneg _ _ _) (axisTransitionLeft_le_one _ _ _)
  · exact mul_le_one_of_le_one (axisTransitionRight_le_one _ _ _)
      (axisTransitionLeft_nonneg _ _ _) (axisTransitionLeft_le_one _ _ _)

/-- Partition-of-unity identity: the four quadrant weights sum to `1` everywhere. -/
theorem sum_quadrantWeight_eq_one (xc yc Δx Δy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 4, quadrantWeight xc yc Δx Δy k p = 1 := by
  rw [Fin.sum_univ_four, quadrantWeight_apply_zero, quadrantWeight_apply_one,
    quadrantWeight_apply_two, quadrantWeight_apply_three,
    axisTransitionLeft_apply, axisTransitionLeft_apply]
  ring

/-- Continuity of `quadrantWeight xc yc Δx Δy k`. -/
theorem quadrantWeight_continuous (xc yc Δx Δy : ℝ) (k : Fin 4) :
    Continuous (quadrantWeight xc yc Δx Δy k) := by
  have hp0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  fin_cases k
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      axisTransitionRight xc Δx (p 0) * axisTransitionRight yc Δy (p 1)
    exact ((continuous_axisTransitionRight xc Δx).comp hp0).mul
      ((continuous_axisTransitionRight yc Δy).comp hp1)
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      axisTransitionLeft xc Δx (p 0) * axisTransitionRight yc Δy (p 1)
    exact ((continuous_axisTransitionLeft xc Δx).comp hp0).mul
      ((continuous_axisTransitionRight yc Δy).comp hp1)
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      axisTransitionLeft xc Δx (p 0) * axisTransitionLeft yc Δy (p 1)
    exact ((continuous_axisTransitionLeft xc Δx).comp hp0).mul
      ((continuous_axisTransitionLeft yc Δy).comp hp1)
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      axisTransitionRight xc Δx (p 0) * axisTransitionLeft yc Δy (p 1)
    exact ((continuous_axisTransitionRight xc Δx).comp hp0).mul
      ((continuous_axisTransitionLeft yc Δy).comp hp1)

/-- Q1 exterior indicator (`xc + Δx ≤ p 0`, `yc + Δy ≤ p 1`). -/
theorem quadrantWeight_q1_eq_ite {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : xc + Δx ≤ p 0) (hy : yc + Δy ≤ p 1) (k : Fin 4) :
    quadrantWeight xc yc Δx Δy k p = if k = 0 then 1 else 0 := by
  have h1 := axisTransitionRight_eq_one_of_le hΔx hx
  have h2 := axisTransitionRight_eq_one_of_le hΔy hy
  have h3 := axisTransitionLeft_eq_zero_of_le hΔx hx
  have h4 := axisTransitionLeft_eq_zero_of_le hΔy hy
  fin_cases k <;> simp_all [quadrantWeight_apply]
/-- Q2 exterior indicator (`p 0 ≤ xc - Δx`, `yc + Δy ≤ p 1`). -/
theorem quadrantWeight_q2_eq_ite {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ≤ xc - Δx) (hy : yc + Δy ≤ p 1) (k : Fin 4) :
    quadrantWeight xc yc Δx Δy k p = if k = 1 then 1 else 0 := by
  have h1 := axisTransitionRight_eq_zero_of_le hΔx hx
  have h2 := axisTransitionRight_eq_one_of_le hΔy hy
  have h3 := axisTransitionLeft_eq_one_of_le hΔx hx
  have h4 := axisTransitionLeft_eq_zero_of_le hΔy hy
  fin_cases k <;> simp_all [quadrantWeight_apply]
/-- Q3 exterior indicator (`p 0 ≤ xc - Δx`, `p 1 ≤ yc - Δy`). -/
theorem quadrantWeight_q3_eq_ite {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ≤ xc - Δx) (hy : p 1 ≤ yc - Δy) (k : Fin 4) :
    quadrantWeight xc yc Δx Δy k p = if k = 2 then 1 else 0 := by
  have h1 := axisTransitionRight_eq_zero_of_le hΔx hx
  have h2 := axisTransitionRight_eq_zero_of_le hΔy hy
  have h3 := axisTransitionLeft_eq_one_of_le hΔx hx
  have h4 := axisTransitionLeft_eq_one_of_le hΔy hy
  fin_cases k <;> simp_all [quadrantWeight_apply]
/-- Q4 exterior indicator (`xc + Δx ≤ p 0`, `p 1 ≤ yc - Δy`). -/
theorem quadrantWeight_q4_eq_ite {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : xc + Δx ≤ p 0) (hy : p 1 ≤ yc - Δy) (k : Fin 4) :
    quadrantWeight xc yc Δx Δy k p = if k = 3 then 1 else 0 := by
  have h1 := axisTransitionRight_eq_one_of_le hΔx hx
  have h2 := axisTransitionRight_eq_zero_of_le hΔy hy
  have h3 := axisTransitionLeft_eq_zero_of_le hΔx hx
  have h4 := axisTransitionLeft_eq_one_of_le hΔy hy
  fin_cases k <;> simp_all [quadrantWeight_apply]
/-- Q1 exterior weight `0` equals `1`. -/
theorem quadrantWeight_q1_eq_one {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : xc + Δx ≤ p 0) (hy : yc + Δy ≤ p 1) :
    quadrantWeight xc yc Δx Δy 0 p = 1 := by simpa using quadrantWeight_q1_eq_ite hΔx hΔy hx hy 0
/-- Q2 exterior weight `1` equals `1`. -/
theorem quadrantWeight_q2_eq_one {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ≤ xc - Δx) (hy : yc + Δy ≤ p 1) :
    quadrantWeight xc yc Δx Δy 1 p = 1 := by simpa using quadrantWeight_q2_eq_ite hΔx hΔy hx hy 1
/-- Q3 exterior weight `2` equals `1`. -/
theorem quadrantWeight_q3_eq_one {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ≤ xc - Δx) (hy : p 1 ≤ yc - Δy) :
    quadrantWeight xc yc Δx Δy 2 p = 1 := by simpa using quadrantWeight_q3_eq_ite hΔx hΔy hx hy 2
/-- Q4 exterior weight `3` equals `1`. -/
theorem quadrantWeight_q4_eq_one {xc yc Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : xc + Δx ≤ p 0) (hy : p 1 ≤ yc - Δy) :
    quadrantWeight xc yc Δx Δy 3 p = 1 := by simpa using quadrantWeight_q4_eq_ite hΔx hΔy hx hy 3

/-! ### Nearest-Observation Residual, Heuristic Misfits, and Ceiling Selection -/

/-- Minimum Euclidean distance from `z` to a nonempty `(M + 1)`-point observation dataset `obs`.
-/
noncomputable def nearestObsDist {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ ‖z - obs j‖)
/-- Unapplied definitional equality for `nearestObsDist`. -/
theorem nearestObsDist_def {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)) :
    nearestObsDist obs = fun z ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ ‖z - obs j‖) := by rfl
/-- Pointwise evaluation of `nearestObsDist`. -/
@[simp] theorem nearestObsDist_apply {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) :
    nearestObsDist obs z =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ ‖z - obs j‖) := by rfl
/-- `nearestObsDist` is non-negative. -/
theorem nearestObsDist_nonneg {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ nearestObsDist obs z :=
  (Finset.le_inf'_iff Finset.univ_nonempty (fun j : Fin (M + 1) ↦ ‖z - obs j‖)).mpr
    fun _ _ ↦ norm_nonneg _
/-- `nearestObsDist obs z ≤ ‖z - obs j‖` for every observation index `j`. -/
theorem nearestObsDist_le {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (j : Fin (M + 1)) :
    nearestObsDist obs z ≤ ‖z - obs j‖ :=
  Finset.inf'_le (fun i : Fin (M + 1) ↦ ‖z - obs i‖) (Finset.mem_univ j)
/-- `nearestObsDist obs z = 0` iff `z = obs j` for some `j`. -/
theorem nearestObsDist_eq_zero_iff {M : ℕ} {obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} :
    nearestObsDist obs z = 0 ↔ ∃ j : Fin (M + 1), z = obs j := by
  constructor
  · intro h0
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ ‖z - obs j‖)
    rw [← nearestObsDist_apply, h0] at hj
    exact ⟨j, sub_eq_zero.mp (norm_eq_zero.mp hj.symm)⟩
  · rintro ⟨j, rfl⟩
    exact le_antisymm ((nearestObsDist_le obs (obs j) j).trans (by simp))
      (nearestObsDist_nonneg obs (obs j))
private theorem nearestObsDist_sub_le {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    nearestObsDist obs z₁ - nearestObsDist obs z₂ ≤ ‖z₁ - z₂‖ := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ ‖z₂ - obs j‖)
  have h1 : nearestObsDist obs z₁ ≤ ‖z₁ - obs j‖ := nearestObsDist_le obs z₁ j
  have h2 : ‖z₁ - obs j‖ ≤ ‖z₁ - z₂‖ + ‖z₂ - obs j‖ := by
    calc ‖z₁ - obs j‖ = ‖(z₁ - z₂) + (z₂ - obs j)‖ := by abel_nf
    _ ≤ ‖z₁ - z₂‖ + ‖z₂ - obs j‖ := norm_add_le _ _
  rw [← nearestObsDist_apply] at hj; linarith
/-- `nearestObsDist obs` is `1`-Lipschitz. -/
theorem nearestObsDist_lipschitz {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    |nearestObsDist obs z₁ - nearestObsDist obs z₂| ≤ ‖z₁ - z₂‖ := by
  refine abs_sub_le_iff.mpr ⟨nearestObsDist_sub_le obs z₁ z₂, ?_⟩
  rw [norm_sub_rev]; exact nearestObsDist_sub_le obs z₂ z₁
/-- Continuity of `nearestObsDist obs`. -/
theorem continuous_nearestObsDist {M : ℕ} (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)) :
    Continuous (nearestObsDist obs) :=
  Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun z' hz' ↦
    (nearestObsDist_lipschitz obs z' z).trans_lt (by simpa [dist_eq_norm] using hz')⟩

/-- Quadrant-weighted `ℓ²` nearest-observation distance residual component `k : Fin 4`. -/
noncomputable def quadrantObsResidual {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (∑ i : Fin (N + 1),
    (quadrantWeight xc yc Δx Δy k (modelPts ω i) * nearestObsDist obs (modelPts ω i)) ^ 2)
/-- Unapplied definitional equality for `quadrantObsResidual`. -/
theorem quadrantObsResidual_def {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) :
    quadrantObsResidual xc yc Δx Δy obs modelPts = fun k ω ↦ Real.sqrt (∑ i : Fin (N + 1),
      (quadrantWeight xc yc Δx Δy k (modelPts ω i) *
        nearestObsDist obs (modelPts ω i)) ^ 2) := by rfl
/-- Pointwise evaluation of `quadrantObsResidual`. -/
@[simp] theorem quadrantObsResidual_apply {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) (ω : EuclideanSpace ℝ (Fin 2)) :
    quadrantObsResidual xc yc Δx Δy obs modelPts k ω = Real.sqrt (∑ i : Fin (N + 1),
      (quadrantWeight xc yc Δx Δy k (modelPts ω i) *
        nearestObsDist obs (modelPts ω i)) ^ 2) := by rfl
/-- `quadrantObsResidual` is non-negative. -/
theorem quadrantObsResidual_nonneg {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) (ω : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quadrantObsResidual xc yc Δx Δy obs modelPts k ω :=
  (quadrantObsResidual_apply xc yc Δx Δy obs modelPts k ω) ▸ Real.sqrt_nonneg _
/-- Radical-free square of `quadrantObsResidual`. -/
theorem quadrantObsResidual_sq {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) (ω : EuclideanSpace ℝ (Fin 2)) :
    quadrantObsResidual xc yc Δx Δy obs modelPts k ω ^ 2 = ∑ i : Fin (N + 1),
      (quadrantWeight xc yc Δx Δy k (modelPts ω i) * nearestObsDist obs (modelPts ω i)) ^ 2 := by
  rw [quadrantObsResidual_apply]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Lower bound `(1 / 4) * ∑ i, nearestObsDist ... ^ 2 ≤ ∑ k, quadrantObsResidual ... k ω ^ 2`.
-/
theorem sum_sq_quadrantObsResidual_ge {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4 : ℝ) * ∑ i : Fin (N + 1), nearestObsDist obs (modelPts ω i) ^ 2 ≤
      ∑ k : Fin 4, quadrantObsResidual xc yc Δx Δy obs modelPts k ω ^ 2 := by
  have hsq : ∀ k : Fin 4, quadrantObsResidual xc yc Δx Δy obs modelPts k ω ^ 2 =
      ∑ i : Fin (N + 1), (quadrantWeight xc yc Δx Δy k (modelPts ω i)) ^ 2 *
        nearestObsDist obs (modelPts ω i) ^ 2 := fun k ↦ by
    rw [quadrantObsResidual_sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsq]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  set w : Fin 4 → ℝ := fun k ↦ quadrantWeight xc yc Δx Δy k (modelPts ω i)
  have hsum1 : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa [w, Fin.sum_univ_four] using sum_quadrantWeight_eq_one xc yc Δx Δy (modelPts ω i)
  have h4 : 1 ≤ 4 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 - w 2), sq_nonneg (w 0 - w 3),
      sq_nonneg (w 1 - w 2), sq_nonneg (w 1 - w 3), sq_nonneg (w 2 - w 3)]
  rw [Fin.sum_univ_four]; linarith
/-- All four quadrant residuals vanish at `ω` iff every model point lies in `obs`. -/
theorem quadrantObsResidual_eq_zero_iff {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    (∀ k : Fin 4, quadrantObsResidual xc yc Δx Δy obs modelPts k ω = 0) ↔
      ∀ i : Fin (N + 1), ∃ j : Fin (M + 1), modelPts ω i = obs j := by
  constructor
  · intro hk
    have hsum0 : ∑ k : Fin 4, quadrantObsResidual xc yc Δx Δy obs modelPts k ω ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hk k, zero_pow two_ne_zero]
    have hge := sum_sq_quadrantObsResidual_ge xc yc Δx Δy obs modelPts ω
    have hdist0 : ∑ i : Fin (N + 1), nearestObsDist obs (modelPts ω i) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hdist0
    exact fun i ↦ nearestObsDist_eq_zero_iff.mp (sq_eq_zero_iff.mp (hi0 i (Finset.mem_univ i)))
  · intro hpts k; rw [quadrantObsResidual_apply]
    have hsum : (∑ i : Fin (N + 1), (quadrantWeight xc yc Δx Δy k (modelPts ω i) *
        nearestObsDist obs (modelPts ω i)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [nearestObsDist_eq_zero_iff.mpr (hpts i), mul_zero, zero_pow two_ne_zero]
    rw [hsum, Real.sqrt_zero]
/-- Continuity of `quadrantObsResidual` when each model sample map is continuous. -/
theorem continuous_quadrantObsResidual {N M : ℕ} (xc yc Δx Δy : ℝ)
    (obs : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    {modelPts : EuclideanSpace ℝ (Fin 2) → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)}
    (hpts : ∀ i : Fin (N + 1), Continuous (fun ω ↦ modelPts ω i)) (k : Fin 4) :
    Continuous (quadrantObsResidual xc yc Δx Δy obs modelPts k) := by
  have hsum : ∀ s : Finset (Fin (N + 1)), Continuous fun ω ↦ ∑ i ∈ s,
      (quadrantWeight xc yc Δx Δy k (modelPts ω i) * nearestObsDist obs (modelPts ω i)) ^ 2 := by
    intro s; classical
    refine Finset.induction_on s continuous_const fun a s' has ih ↦ ?_
    simp_rw [Finset.sum_insert has]
    exact Continuous.add (Continuous.pow (Continuous.mul
      ((quadrantWeight_continuous xc yc Δx Δy k).comp (hpts a))
      ((continuous_nearestObsDist obs).comp (hpts a))) 2) ih
  change Continuous fun ω ↦ Real.sqrt (∑ i : Fin (N + 1),
    (quadrantWeight xc yc Δx Δy k (modelPts ω i) * nearestObsDist obs (modelPts ω i)) ^ 2)
  exact (hsum Finset.univ).sqrt

/-- Four-component heuristic misfit `∑ k : Fin 4, quadrantRes k ω ^ 2`. -/
noncomputable def selkovHeuristicMisfit (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑ k : Fin 4, quadrantRes k ω ^ 2
/-- Unapplied definitional equality for `selkovHeuristicMisfit`. -/
theorem selkovHeuristicMisfit_def (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) :
    selkovHeuristicMisfit quadrantRes = fun ω ↦ ∑ k : Fin 4, quadrantRes k ω ^ 2 := by rfl
/-- Pointwise evaluation of `selkovHeuristicMisfit`. -/
@[simp] theorem selkovHeuristicMisfit_apply
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    selkovHeuristicMisfit quadrantRes ω = ∑ k : Fin 4, quadrantRes k ω ^ 2 := by rfl
/-- `selkovHeuristicMisfit` is at most `leastSquaresMisfit (selkovMisfitResidual ...)`. -/
theorem selkovHeuristicMisfit_le_leastSquaresMisfit_selkovMisfitResidual
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ρMax pScale : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    selkovHeuristicMisfit quadrantRes ω ≤
      leastSquaresMisfit (selkovMisfitResidual quadrantRes ρMax pScale) ω := by
  rw [selkovHeuristicMisfit_apply, leastSquaresMisfit_selkovMisfitResidual_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)
/-- Capped heuristic misfit `∑ k : Fin 4, (min ρMax (quadrantRes k ω)) ^ 2`. -/
noncomputable def cappedHeuristicMisfit (ρMax : ℝ)
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin 4, (min ρMax (quadrantRes k ω)) ^ 2
/-- Unapplied definitional equality for `cappedHeuristicMisfit`. -/
theorem cappedHeuristicMisfit_def (ρMax : ℝ)
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) :
    cappedHeuristicMisfit ρMax quadrantRes =
      fun ω ↦ ∑ k : Fin 4, (min ρMax (quadrantRes k ω)) ^ 2 := by rfl
/-- Pointwise evaluation of `cappedHeuristicMisfit`. -/
@[simp] theorem cappedHeuristicMisfit_apply (ρMax : ℝ)
    (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    cappedHeuristicMisfit ρMax quadrantRes ω =
      ∑ k : Fin 4, (min ρMax (quadrantRes k ω)) ^ 2 := by rfl
/-- Uniform ceiling upper bound `cappedHeuristicMisfit ≤ 4 * ρMax ^ 2`. -/
theorem cappedHeuristicMisfit_le {ρMax : ℝ} (hρ : 0 ≤ ρMax)
    {quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ} {ω : EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ k : Fin 4, 0 ≤ quadrantRes k ω) :
    cappedHeuristicMisfit ρMax quadrantRes ω ≤ 4 * ρMax ^ 2 := by
  rw [cappedHeuristicMisfit_apply]
  calc ∑ k : Fin 4, (min ρMax (quadrantRes k ω)) ^ 2 ≤ ∑ _ : Fin 4, ρMax ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (le_min hρ (hq k)) (min_le_left _ _) 2
    _ = 4 * ρMax ^ 2 := by simp
/-- Below the ceiling (`∀ k, quadrantRes k ω ≤ ρMax`), capped and uncapped heuristic misfits
agree. -/
theorem cappedHeuristicMisfit_eq_of_le {ρMax : ℝ}
    {quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ} {ω : EuclideanSpace ℝ (Fin 2)}
    (hle : ∀ k : Fin 4, quadrantRes k ω ≤ ρMax) :
    cappedHeuristicMisfit ρMax quadrantRes ω = selkovHeuristicMisfit quadrantRes ω := by
  rw [cappedHeuristicMisfit_apply, selkovHeuristicMisfit_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [min_eq_right (hle k)]
/-- Maximum value over a nonempty `(m + 1)`-point sample array `vals`. -/
noncomputable def gridMax {m : ℕ} (vals : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty vals
/-- Unapplied definitional equality for `gridMax`. -/
theorem gridMax_def {m : ℕ} :
    (gridMax (m := m)) = fun vals ↦ Finset.univ.sup' Finset.univ_nonempty vals := by rfl
/-- Pointwise evaluation of `gridMax`. -/
@[simp] theorem gridMax_apply {m : ℕ} (vals : Fin (m + 1) → ℝ) :
    gridMax vals = Finset.univ.sup' Finset.univ_nonempty vals := by rfl
/-- Every sample entry is at most `gridMax vals`. -/
theorem le_gridMax {m : ℕ} (vals : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    vals i ≤ gridMax vals := Finset.le_sup' vals (Finset.mem_univ i)
/-- `gridMax vals` equals the last entry of `vals ∘ Tuple.sort vals`. -/
theorem gridMax_eq_sorted_last {m : ℕ} (vals : Fin (m + 1) → ℝ) :
    gridMax vals = vals (Tuple.sort vals (Fin.last m)) := by
  refine le_antisymm ?_ (le_gridMax vals _)
  rw [gridMax_apply, Finset.sup'_le_iff]
  exact fun i _ ↦ by simpa using (Tuple.monotone_sort vals) (Fin.le_last ((Tuple.sort vals)⁻¹ i))
/-- Median sample value on sorted `vals`: middle sorted entry for odd lengths and mean of the two
central sorted entries for even lengths. -/
noncomputable def gridMedian {m : ℕ} (vals : Fin (m + 1) → ℝ) : ℝ :=
  let s := fun j : Fin (m + 1) ↦ vals (Tuple.sort vals j)
  (s ⟨m / 2, by omega⟩ + s ⟨(m + 1) / 2, by omega⟩) / 2
/-- Unapplied definitional equality for `gridMedian`. -/
theorem gridMedian_def {m : ℕ} :
    (gridMedian (m := m)) = fun vals ↦
      let s := fun j : Fin (m + 1) ↦ vals (Tuple.sort vals j)
      (s ⟨m / 2, by omega⟩ + s ⟨(m + 1) / 2, by omega⟩) / 2 := by rfl
/-- Pointwise evaluation of `gridMedian`. -/
@[simp] theorem gridMedian_apply {m : ℕ} (vals : Fin (m + 1) → ℝ) :
    gridMedian vals =
      (vals (Tuple.sort vals ⟨m / 2, by omega⟩) +
        vals (Tuple.sort vals ⟨(m + 1) / 2, by omega⟩)) / 2 := by rfl
/-- Non-negativity of `gridMedian` on non-negative samples. -/
theorem gridMedian_nonneg {m : ℕ} {vals : Fin (m + 1) → ℝ} (hvals : ∀ i, 0 ≤ vals i) :
    0 ≤ gridMedian vals := by
  rw [gridMedian_apply]; exact div_nonneg (add_nonneg (hvals _) (hvals _)) zero_le_two
/-- Ceiling ordering (`chapterFramework.tex` line 839): `gridMedian vals ≤ gridMax vals`. -/
theorem gridMedian_le_gridMax {m : ℕ} (vals : Fin (m + 1) → ℝ) :
    gridMedian vals ≤ gridMax vals := by
  rw [gridMedian_apply]
  linarith [le_gridMax vals (Tuple.sort vals ⟨m / 2, by omega⟩),
    le_gridMax vals (Tuple.sort vals ⟨(m + 1) / 2, by omega⟩)]
/-- Choosing `ρMax = gridMedian vals` yields a capped heuristic misfit at most that for
`ρMax = gridMax vals` on non-negative samples. -/
theorem cappedHeuristicMisfit_gridMedian_le_gridMax {m : ℕ} {vals : Fin (m + 1) → ℝ}
    (hvals : ∀ i, 0 ≤ vals i) (quadrantRes : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ)
    {ω : EuclideanSpace ℝ (Fin 2)} (hq : ∀ k : Fin 4, 0 ≤ quadrantRes k ω) :
    cappedHeuristicMisfit (gridMedian vals) quadrantRes ω ≤
      cappedHeuristicMisfit (gridMax vals) quadrantRes ω := by
  rw [cappedHeuristicMisfit_apply, cappedHeuristicMisfit_apply]
  exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (le_min (gridMedian_nonneg hvals) (hq k))
    (min_le_min (gridMedian_le_gridMax vals) (le_refl _)) 2

/-! ### 4-Quadrant Non-Degenerate Witness -/

/-- Non-degenerate 4-quadrant Sel'kov calibration witness with center `(0.6, 1.0)` and half-widths
`(0.1, 0.1)`, exhibiting an exterior 4-point loop, transition-band sharing at `(0.6, 1.0)`, zero
residual/misfit at `(0.04, 0.6)`, and positive misfits at `(0.04, 0.9)` and `(0.15, 0.6)`. -/
theorem selkov_four_quadrant_witness :
    let xc : ℝ := 0.6; let yc : ℝ := 1.0; let Δx : ℝ := 0.1; let Δy : ℝ := 0.1
    let obs : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1.0, 1.5], WithLp.toLp 2 ![0.2, 1.5],
        WithLp.toLp 2 ![0.2, 0.5], WithLp.toLp 2 ![1.0, 0.5]]
    let pMid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.6, 1.0]
    let modelPts : EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun ω i ↦ WithLp.toLp 2 ![obs i 0 + (ω 0 - 0.04), obs i 1 + (ω 1 - 0.6)]
    let qRes := quadrantObsResidual xc yc Δx Δy obs modelPts
    let rRes := selkovMisfitResidual qRes 1 1
    let ωStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.04, 0.6]
    let ωOffCycle : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.04, 0.9]
    let ωInfeasible : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.15, 0.6]
    (∀ k : Fin 4, quadrantWeight xc yc Δx Δy k (obs k) = 1 ∧
      ∀ j : Fin 4, j ≠ k → quadrantWeight xc yc Δx Δy j (obs k) = 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), ∑ k : Fin 4, quadrantWeight xc yc Δx Δy k p = 1) ∧
    (∀ k : Fin 4, quadrantWeight xc yc Δx Δy k pMid = 1 / 4) ∧
    ∑ k : Fin 4, quadrantWeight xc yc Δx Δy k pMid = 1 ∧
    IsSelkovFeasible (ωStar 0) (ωStar 1) ∧ modelPts ωStar = obs ∧
    rRes ωStar = 0 ∧ leastSquaresMisfit rRes ωStar = 0 ∧
    IsSelkovFeasible (ωOffCycle 0) (ωOffCycle 1) ∧ 0 < leastSquaresMisfit rRes ωOffCycle ∧
    ¬ IsSelkovFeasible (ωInfeasible 0) (ωInfeasible 1) ∧
    0 < leastSquaresMisfit rRes ωInfeasible := by
  intro xc yc Δx Δy obs pMid modelPts qRes rRes ωStar ωOffCycle ωInfeasible
  have hMatch : modelPts ωStar = obs := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [modelPts, obs, ωStar]
  have hq0 : ∀ k : Fin 4, qRes k ωStar = 0 :=
    (quadrantObsResidual_eq_zero_iff xc yc Δx Δy obs modelPts ωStar).mpr fun i ↦
      ⟨i, by simp [hMatch]⟩
  have hFeasStar : IsSelkovFeasible (ωStar 0) (ωStar 1) := by
    simpa [ωStar] using selkov_benchmarks.1.1
  have hMisfitStar : leastSquaresMisfit rRes ωStar = 0 :=
    (leastSquaresMisfit_selkovMisfitResidual_eq_zero_iff one_pos one_pos
      (by simp [ωStar]; norm_num) (by simp [ωStar]; norm_num)).mpr ⟨hq0, hFeasStar⟩
  have hResStar : rRes ωStar = 0 := leastSquaresMisfit_eq_zero_iff.mp hMisfitStar
  have hFeasOff : IsSelkovFeasible (ωOffCycle 0) (ωOffCycle 1) := by
    simpa [ωOffCycle] using selkov_benchmarks.2.1.1
  have hOffPos : 0 < leastSquaresMisfit rRes ωOffCycle := by
    refine lt_of_le_of_ne (leastSquaresMisfit_nonneg rRes ωOffCycle) (fun h0 ↦ ?_)
    have hqOff := ((leastSquaresMisfit_selkovMisfitResidual_eq_zero_iff one_pos one_pos
      (by simp [ωOffCycle]; norm_num) (by simp [ωOffCycle]; norm_num)).mp h0.symm).1
    obtain ⟨j, hj⟩ :=
      (quadrantObsResidual_eq_zero_iff xc yc Δx Δy obs modelPts ωOffCycle).mp hqOff 0
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hj
    fin_cases j <;> simp [modelPts, obs, ωOffCycle] at hy <;> norm_num at hy
  have hNotFeasInf : ¬ IsSelkovFeasible (ωInfeasible 0) (ωInfeasible 1) := by
    simpa [ωInfeasible] using selkov_benchmarks.2.2.2.1
  have hInfPos : 0 < leastSquaresMisfit rRes ωInfeasible := by
    have hpen : selkovPenalty 1 1 (ωInfeasible 0) (ωInfeasible 1) = 1 := by
      simpa [ωInfeasible] using selkov_benchmarks.2.2.2.2
    have hle := selkovPenalty_sq_le_leastSquaresMisfit_selkovMisfitResidual qRes 1 1 ωInfeasible
    rw [hpen] at hle; linarith
  refine ⟨fun k ↦ ?_, fun p ↦ sum_quadrantWeight_eq_one xc yc Δx Δy p, fun k ↦ ?_,
    sum_quadrantWeight_eq_one xc yc Δx Δy pMid, hFeasStar, hMatch, hResStar, hMisfitStar,
    hFeasOff, hOffPos, hNotFeasInf, hInfPos⟩
  · fin_cases k
    · have hx : xc + Δx ≤ (obs 0) 0 := by simp [obs, xc, Δx]; norm_num
      have hy : yc + Δy ≤ (obs 0) 1 := by simp [obs, yc, Δy]; norm_num
      exact ⟨quadrantWeight_q1_eq_one (by norm_num) (by norm_num) hx hy, fun j hj ↦
        (quadrantWeight_q1_eq_ite (by norm_num) (by norm_num) hx hy j).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hj)⟩
    · have hx : (obs 1) 0 ≤ xc - Δx := by simp [obs, xc, Δx]; norm_num
      have hy : yc + Δy ≤ (obs 1) 1 := by simp [obs, yc, Δy]; norm_num
      exact ⟨quadrantWeight_q2_eq_one (by norm_num) (by norm_num) hx hy, fun j hj ↦
        (quadrantWeight_q2_eq_ite (by norm_num) (by norm_num) hx hy j).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hj)⟩
    · have hx : (obs 2) 0 ≤ xc - Δx := by simp [obs, xc, Δx]; norm_num
      have hy : (obs 2) 1 ≤ yc - Δy := by simp [obs, yc, Δy]; norm_num
      exact ⟨quadrantWeight_q3_eq_one (by norm_num) (by norm_num) hx hy, fun j hj ↦
        (quadrantWeight_q3_eq_ite (by norm_num) (by norm_num) hx hy j).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hj)⟩
    · have hx : xc + Δx ≤ (obs 3) 0 := by simp [obs, xc, Δx]; norm_num
      have hy : (obs 3) 1 ≤ yc - Δy := by simp [obs, yc, Δy]; norm_num
      exact ⟨quadrantWeight_q4_eq_one (by norm_num) (by norm_num) hx hy, fun j hj ↦
        (quadrantWeight_q4_eq_ite (by norm_num) (by norm_num) hx hy j).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hj)⟩
  · fin_cases k <;> simp [axisTransitionRight_apply, axisTransitionLeft_apply, pMid] <;> norm_num

end Papers.arxiv_2603_15580
