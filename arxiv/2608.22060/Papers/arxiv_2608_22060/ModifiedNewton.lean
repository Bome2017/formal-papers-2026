module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanwar Ahmad, Joy Watson, Mohammad
   Tabanjeh, "On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations",
   arXiv:2608.22060 (v1), https://arxiv.org/abs/2608.22060, DOI:
   https://doi.org/10.3390/appliedmath6110190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
import Papers.arxiv_2608_22060.Preliminaries

/-!
# Banach-Space Convergence Theorem for the Modified Newton Method

Formalizes the modified Newton (chord) iteration and Theorem 3.1 from Section 3 of Sanwar Ahmad,
Joy Watson, and Mohammad Tabanjeh, *On Convergence of an Accelerated Modified Newton Method for
Nonlinear Equations* (`arXiv:2608.22060v1`):

- The Banach-space modified Newton operator `modifiedNewtonStep J₀ f x = x - J₀.symm (f x)` and
  sequence `modifiedNewtonIter J₀ f x₀ k = (modifiedNewtonStep J₀ f)^[k] x₀`, together with the
  scalar specialization `scalarModifiedNewtonStep` / `scalarModifiedNewtonIter`.
- The Kantorovich-type parameters `M = ‖J₀.symm‖` (`modifiedNewtonInvNorm`),
  `η = ‖J₀.symm (f x₀)‖` (`modifiedNewtonInitStepNorm`), `h = C * M * η` (`modifiedNewtonParam`),
  and invariant ball radius `δ` (`modifiedNewtonRadius`).
- The intermediate Taylor remainder bound, closed-ball invariance `MapsTo`, and contraction
  estimates on `Metric.closedBall x₀ δ`.
- Theorem 3.1 (`modifiedNewton_existsUnique_and_tendsto`): for `h ≤ 1 / 4` and
  `Metric.closedBall x₀ δ ⊆ U`, `f` has a unique zero in `Metric.closedBall x₀ δ` and
  `modifiedNewtonIter J₀ f x₀` converges to it.

## Main declarations

- `Papers.arxiv_2608_22060.modifiedNewtonStep`
- `Papers.arxiv_2608_22060.modifiedNewtonIter`
- `Papers.arxiv_2608_22060.scalarModifiedNewtonStep`
- `Papers.arxiv_2608_22060.scalarModifiedNewtonIter`
- `Papers.arxiv_2608_22060.modifiedNewtonInvNorm`
- `Papers.arxiv_2608_22060.modifiedNewtonInitStepNorm`
- `Papers.arxiv_2608_22060.modifiedNewtonParam`
- `Papers.arxiv_2608_22060.modifiedNewtonRadius`
- `Papers.arxiv_2608_22060.modifiedNewtonStep_mapsTo_closedBall`
- `Papers.arxiv_2608_22060.norm_modifiedNewtonStep_sub_le_on_closedBall`
- `Papers.arxiv_2608_22060.modifiedNewton_existsUnique_and_tendsto`

## Source correspondence

- `TemplateIJMCS.tex`: Section 3 scalar iteration eq. (3.8) (line 117), Subsection 3.1 Theorem 3.1
  (lines 124–135), and its proof via fixed-point operator `T(x) = x - [f'(x₀)]⁻¹ f(x)`, ball
  invariance, and contraction mapping theorem (lines 136–192).

## Formalization Notes

- `modifiedNewtonRadius` extends `δ = η * ((1 - √(1 - 4h)) / (2h))` (`TemplateIJMCS.tex:130`)
  continuously by `δ = η` when `h = 0` (`C = 0` or `f x₀ = 0`), avoiding the `0 / 0` removable
  singularity and matching the rationalized form `η * (2 / (1 + √(1 - 4h)))`
  (`modifiedNewtonRadius_eq_rationalized`) and the root `τ = 1` of `0 * τ^2 - τ + 1 = 0`
  (`TemplateIJMCS.tex:178`). See `README.md#formalization-notes`.
-/

public section

open Filter Set Metric
open scoped Topology

namespace Papers.arxiv_2608_22060

/-! ### Modified Newton step and iteration -/

section Iteration

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Banach-space modified Newton (chord) step `T(x) = x - J₀⁻¹ (f x)` freezing the invertible
derivative `J₀ : X ≃L[ℝ] Y` at the initial point. -/
@[expose] noncomputable def modifiedNewtonStep (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x : X) : X :=
  x - J₀.symm (f x)

/-- Definitional unfolding of `modifiedNewtonStep`. -/
lemma modifiedNewtonStep_def (J₀ : X ≃L[ℝ] Y) (f : X → Y) :
    modifiedNewtonStep J₀ f = fun x ↦ x - J₀.symm (f x) :=
  rfl

/-- Application lemma for `modifiedNewtonStep`. -/
@[simp, grind =]
lemma modifiedNewtonStep_apply (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x : X) :
    modifiedNewtonStep J₀ f x = x - J₀.symm (f x) :=
  rfl

/-- Fixed-point characterization: `modifiedNewtonStep J₀ f x = x ↔ f x = 0`. -/
theorem modifiedNewtonStep_eq_self_iff (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x : X) :
    modifiedNewtonStep J₀ f x = x ↔ f x = 0 := by
  rw [modifiedNewtonStep_apply, sub_eq_self, ContinuousLinearEquiv.map_eq_zero_iff]

/-- Modified Newton iterate sequence `x_k = T^[k] x₀` starting from `x₀`. -/
@[expose] noncomputable def modifiedNewtonIter (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) (k : ℕ) :
    X :=
  (modifiedNewtonStep J₀ f)^[k] x₀

/-- Definitional unfolding of `modifiedNewtonIter`. -/
lemma modifiedNewtonIter_def (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) (k : ℕ) :
    modifiedNewtonIter J₀ f x₀ k = (modifiedNewtonStep J₀ f)^[k] x₀ :=
  rfl

/-- Base case `k = 0` of `modifiedNewtonIter`. -/
@[simp, grind =]
lemma modifiedNewtonIter_zero (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    modifiedNewtonIter J₀ f x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `modifiedNewtonIter`. -/
@[simp, grind =]
lemma modifiedNewtonIter_succ (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) (k : ℕ) :
    modifiedNewtonIter J₀ f x₀ (k + 1) = modifiedNewtonStep J₀ f (modifiedNewtonIter J₀ f x₀ k) :=
  Function.iterate_succ_apply' (modifiedNewtonStep J₀ f) k x₀

end Iteration

/-! ### Scalar specialization -/

section ScalarSpecialization

/-- Scalar modified Newton step `x ↦ x - f x / d₀` with frozen derivative `d₀`. -/
@[expose] noncomputable def scalarModifiedNewtonStep (f : ℝ → ℝ) (d₀ : ℝ) (x : ℝ) : ℝ :=
  x - f x / d₀

/-- Definitional unfolding of `scalarModifiedNewtonStep`. -/
lemma scalarModifiedNewtonStep_def (f : ℝ → ℝ) (d₀ : ℝ) :
    scalarModifiedNewtonStep f d₀ = fun x ↦ x - f x / d₀ :=
  rfl

/-- Application lemma for `scalarModifiedNewtonStep`. -/
@[simp, grind =]
lemma scalarModifiedNewtonStep_apply (f : ℝ → ℝ) (d₀ : ℝ) (x : ℝ) :
    scalarModifiedNewtonStep f d₀ x = x - f x / d₀ :=
  rfl

/-- Scalar modified Newton iterate sequence `x_k` starting from `x₀`. -/
@[expose] noncomputable def scalarModifiedNewtonIter (f : ℝ → ℝ) (d₀ x₀ : ℝ) (k : ℕ) : ℝ :=
  (scalarModifiedNewtonStep f d₀)^[k] x₀

/-- Definitional unfolding of `scalarModifiedNewtonIter`. -/
lemma scalarModifiedNewtonIter_def (f : ℝ → ℝ) (d₀ x₀ : ℝ) (k : ℕ) :
    scalarModifiedNewtonIter f d₀ x₀ k = (scalarModifiedNewtonStep f d₀)^[k] x₀ :=
  rfl

/-- Base case `k = 0` of `scalarModifiedNewtonIter`. -/
@[simp, grind =]
lemma scalarModifiedNewtonIter_zero (f : ℝ → ℝ) (d₀ x₀ : ℝ) :
    scalarModifiedNewtonIter f d₀ x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `scalarModifiedNewtonIter`. -/
@[simp, grind =]
lemma scalarModifiedNewtonIter_succ (f : ℝ → ℝ) (d₀ x₀ : ℝ) (k : ℕ) :
    scalarModifiedNewtonIter f d₀ x₀ (k + 1) =
      scalarModifiedNewtonStep f d₀ (scalarModifiedNewtonIter f d₀ x₀ k) :=
  Function.iterate_succ_apply' (scalarModifiedNewtonStep f d₀) k x₀

/-- Continuous linear equivalence `x ↦ d₀ * x` on `ℝ` for `d₀ ≠ 0`. -/
@[expose] noncomputable def scalarScaleEquiv (d₀ : ℝ) (hd₀ : d₀ ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  { toLinearEquiv :=
      { toFun := fun x ↦ d₀ * x
        invFun := fun y ↦ y / d₀
        left_inv := fun x ↦ mul_div_cancel_left₀ x hd₀
        right_inv := fun y ↦ mul_div_cancel₀ y hd₀
        map_add' := fun x y ↦ mul_add d₀ x y
        map_smul' := fun c x ↦ by simp [mul_left_comm] }
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_id.div_const d₀ }

@[simp, grind =]
lemma scalarScaleEquiv_apply (d₀ : ℝ) (hd₀ : d₀ ≠ 0) (x : ℝ) :
    scalarScaleEquiv d₀ hd₀ x = d₀ * x :=
  rfl

@[simp, grind =]
lemma scalarScaleEquiv_symm_apply (d₀ : ℝ) (hd₀ : d₀ ≠ 0) (y : ℝ) :
    (scalarScaleEquiv d₀ hd₀).symm y = y / d₀ :=
  rfl

/-- Operator norm of `(scalarScaleEquiv d₀ hd₀).symm` equals `|d₀|⁻¹`. -/
theorem norm_scalarScaleEquiv_symm (d₀ : ℝ) (hd₀ : d₀ ≠ 0) :
    ‖((scalarScaleEquiv d₀ hd₀).symm : ℝ →L[ℝ] ℝ)‖ = |d₀|⁻¹ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg d₀)) fun y ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  · have h1 := ContinuousLinearMap.unit_le_opNorm ((scalarScaleEquiv d₀ hd₀).symm : ℝ →L[ℝ] ℝ)
      (1 : ℝ) (by simp)
    simpa [one_div] using h1

/-- Bridge identifying `scalarModifiedNewtonStep` with `modifiedNewtonStep` on `ℝ`. -/
theorem scalarModifiedNewtonStep_eq_modifiedNewtonStep (f : ℝ → ℝ) (d₀ : ℝ) (hd₀ : d₀ ≠ 0) :
    scalarModifiedNewtonStep f d₀ = modifiedNewtonStep (scalarScaleEquiv d₀ hd₀) f := by
  ext x
  rfl

/-- Bridge identifying `scalarModifiedNewtonIter` with `modifiedNewtonIter` on `ℝ`. -/
theorem scalarModifiedNewtonIter_eq_modifiedNewtonIter (f : ℝ → ℝ) (d₀ : ℝ) (hd₀ : d₀ ≠ 0)
    (x₀ : ℝ) (k : ℕ) :
    scalarModifiedNewtonIter f d₀ x₀ k = modifiedNewtonIter (scalarScaleEquiv d₀ hd₀) f x₀ k := by
  rw [scalarModifiedNewtonIter_def, modifiedNewtonIter_def,
    scalarModifiedNewtonStep_eq_modifiedNewtonStep f d₀ hd₀]

end ScalarSpecialization

/-! ### Kantorovich-type parameters and invariant ball radius -/

section Parameters

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Operator norm `M = ‖J₀⁻¹‖` of the inverse derivative at the initial point. -/
@[expose] noncomputable def modifiedNewtonInvNorm (J₀ : X ≃L[ℝ] Y) : ℝ :=
  ‖(J₀.symm : Y →L[ℝ] X)‖

/-- Definitional unfolding of `modifiedNewtonInvNorm`. -/
lemma modifiedNewtonInvNorm_def (J₀ : X ≃L[ℝ] Y) :
    modifiedNewtonInvNorm J₀ = ‖(J₀.symm : Y →L[ℝ] X)‖ :=
  rfl

lemma modifiedNewtonInvNorm_nonneg (J₀ : X ≃L[ℝ] Y) : 0 ≤ modifiedNewtonInvNorm J₀ :=
  norm_nonneg _

/-- Initial modified-Newton step norm `η = ‖J₀⁻¹ (f x₀)‖`. -/
@[expose] noncomputable def modifiedNewtonInitStepNorm (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    ℝ :=
  ‖J₀.symm (f x₀)‖

/-- Definitional unfolding of `modifiedNewtonInitStepNorm`. -/
lemma modifiedNewtonInitStepNorm_def (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    modifiedNewtonInitStepNorm J₀ f x₀ = ‖J₀.symm (f x₀)‖ :=
  rfl

lemma modifiedNewtonInitStepNorm_nonneg (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    0 ≤ modifiedNewtonInitStepNorm J₀ f x₀ :=
  norm_nonneg _

/-- Dimensionless convergence parameter `h = C * M * η`. -/
@[expose] noncomputable def modifiedNewtonParam (C : ℝ) (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    ℝ :=
  C * modifiedNewtonInvNorm J₀ * modifiedNewtonInitStepNorm J₀ f x₀

/-- Definitional unfolding of `modifiedNewtonParam`. -/
lemma modifiedNewtonParam_def (C : ℝ) (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    modifiedNewtonParam C J₀ f x₀ =
      C * modifiedNewtonInvNorm J₀ * modifiedNewtonInitStepNorm J₀ f x₀ :=
  rfl

lemma modifiedNewtonParam_nonneg {C : ℝ} (hC : 0 ≤ C) (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    0 ≤ modifiedNewtonParam C J₀ f x₀ :=
  mul_nonneg (mul_nonneg hC (modifiedNewtonInvNorm_nonneg J₀))
    (modifiedNewtonInitStepNorm_nonneg J₀ f x₀)

/-- Invariant closed-ball radius `δ = η * ((1 - √(1 - 4h)) / (2h))` (extended continuously by
`δ = η` at `h = 0`). -/
@[expose] noncomputable def modifiedNewtonRadius (C : ℝ) (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    ℝ :=
  let h := modifiedNewtonParam C J₀ f x₀
  if h = 0 then modifiedNewtonInitStepNorm J₀ f x₀
  else modifiedNewtonInitStepNorm J₀ f x₀ * ((1 - Real.sqrt (1 - 4 * h)) / (2 * h))

/-- Definitional unfolding of `modifiedNewtonRadius`. -/
lemma modifiedNewtonRadius_def (C : ℝ) (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ : X) :
    modifiedNewtonRadius C J₀ f x₀ =
      let h := modifiedNewtonParam C J₀ f x₀
      if h = 0 then modifiedNewtonInitStepNorm J₀ f x₀
      else modifiedNewtonInitStepNorm J₀ f x₀ * ((1 - Real.sqrt (1 - 4 * h)) / (2 * h)) :=
  rfl

/-- Rationalized form `δ = η * (2 / (1 + √(1 - 4h)))`, valid for all `h ≤ 1 / 4` including
`h = 0`. -/
theorem modifiedNewtonRadius_eq_rationalized {C : ℝ} {J₀ : X ≃L[ℝ] Y} {f : X → Y} {x₀ : X}
    (hh : modifiedNewtonParam C J₀ f x₀ ≤ 1 / 4) :
    modifiedNewtonRadius C J₀ f x₀ =
      modifiedNewtonInitStepNorm J₀ f x₀ *
        (2 / (1 + Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀))) := by
  set h : ℝ := modifiedNewtonParam C J₀ f x₀
  set s : ℝ := Real.sqrt (1 - 4 * h)
  have h14 : 0 ≤ 1 - 4 * h := by linarith
  have hs_sq : s ^ 2 = 1 - 4 * h := Real.sq_sqrt h14
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_pos : 0 < 1 + s := by linarith
  rw [modifiedNewtonRadius_def]
  dsimp only
  split_ifs with hh0
  · have hs1 : s = 1 := by
      simp [s, h, hh0]
    rw [hs1]
    norm_num
  · congr 1
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hh0) hs_pos.ne']
    nlinarith

/-- Nonnegativity of `modifiedNewtonRadius` whenever `h ≤ 1 / 4`. -/
theorem modifiedNewtonRadius_nonneg {C : ℝ} {J₀ : X ≃L[ℝ] Y} {f : X → Y} {x₀ : X}
    (hh : modifiedNewtonParam C J₀ f x₀ ≤ 1 / 4) :
    0 ≤ modifiedNewtonRadius C J₀ f x₀ := by
  rw [modifiedNewtonRadius_eq_rationalized hh]
  have hs_nonneg : 0 ≤ Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀) := Real.sqrt_nonneg _
  exact mul_nonneg (modifiedNewtonInitStepNorm_nonneg J₀ f x₀) (by positivity)

/-- Two-sided enclosure `η ≤ δ ≤ 2 * η` for `0 ≤ h ≤ 1 / 4`. -/
theorem modifiedNewtonInitStepNorm_le_radius_and_le_two_mul {C : ℝ} (hC : 0 ≤ C)
    {J₀ : X ≃L[ℝ] Y} {f : X → Y} {x₀ : X} (hh : modifiedNewtonParam C J₀ f x₀ ≤ 1 / 4) :
    modifiedNewtonInitStepNorm J₀ f x₀ ≤ modifiedNewtonRadius C J₀ f x₀ ∧
      modifiedNewtonRadius C J₀ f x₀ ≤ 2 * modifiedNewtonInitStepNorm J₀ f x₀ := by
  have hh0 : 0 ≤ modifiedNewtonParam C J₀ f x₀ := modifiedNewtonParam_nonneg hC J₀ f x₀
  have hs_nonneg : 0 ≤ Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀) := Real.sqrt_nonneg _
  have hs_le_one : Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀) ≤ 1 := by
    calc
      Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hη : 0 ≤ modifiedNewtonInitStepNorm J₀ f x₀ := modifiedNewtonInitStepNorm_nonneg J₀ f x₀
  rw [modifiedNewtonRadius_eq_rationalized hh]
  have hfrac_ge : 1 ≤ 2 / (1 + Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hfrac_le : 2 / (1 + Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hfrac_ge hη
  · calc
      modifiedNewtonInitStepNorm J₀ f x₀ *
          (2 / (1 + Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀)))
          ≤ modifiedNewtonInitStepNorm J₀ f x₀ * 2 :=
            mul_le_mul_of_nonneg_left hfrac_le hη
      _ = 2 * modifiedNewtonInitStepNorm J₀ f x₀ := mul_comm _ _

/-- Exact contraction product identity `C * M * δ = (1 - √(1 - 4h)) / 2` and bound `≤ 1 / 2`. -/
theorem mul_invNorm_mul_radius_eq_and_le_half {C : ℝ} {J₀ : X ≃L[ℝ] Y} {f : X → Y} {x₀ : X}
    (hh : modifiedNewtonParam C J₀ f x₀ ≤ 1 / 4) :
    C * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius C J₀ f x₀ =
        (1 - Real.sqrt (1 - 4 * modifiedNewtonParam C J₀ f x₀)) / 2 ∧
      C * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius C J₀ f x₀ ≤ 1 / 2 := by
  set h : ℝ := modifiedNewtonParam C J₀ f x₀
  set s : ℝ := Real.sqrt (1 - 4 * h)
  have h14 : 0 ≤ 1 - 4 * h := by linarith
  have hs_sq : s ^ 2 = 1 - 4 * h := Real.sq_sqrt h14
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_pos : 0 < 1 + s := by linarith
  have heq : C * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius C J₀ f x₀ = (1 - s) / 2 := by
    rw [modifiedNewtonRadius_eq_rationalized hh]
    have hassoc :
        C * modifiedNewtonInvNorm J₀ *
            (modifiedNewtonInitStepNorm J₀ f x₀ * (2 / (1 + s))) =
          h * (2 / (1 + s)) := by
      simp only [h, modifiedNewtonParam_def]
      ring
    rw [hassoc, mul_div_assoc', div_eq_div_iff hs_pos.ne' two_ne_zero]
    nlinarith
  exact ⟨heq, by rw [heq]; linarith⟩

/-- Quadratic invariant-ball equality `C * M * δ ^ 2 + η = δ`. -/
theorem mul_invNorm_mul_radius_sq_add_initStepNorm {C : ℝ} {J₀ : X ≃L[ℝ] Y} {f : X → Y} {x₀ : X}
    (hh : modifiedNewtonParam C J₀ f x₀ ≤ 1 / 4) :
    C * modifiedNewtonInvNorm J₀ * (modifiedNewtonRadius C J₀ f x₀) ^ 2 +
        modifiedNewtonInitStepNorm J₀ f x₀ =
      modifiedNewtonRadius C J₀ f x₀ := by
  set h : ℝ := modifiedNewtonParam C J₀ f x₀
  set s : ℝ := Real.sqrt (1 - 4 * h)
  have h14 : 0 ≤ 1 - 4 * h := by linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_pos : 0 < 1 + s := by linarith
  have hcm : C * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius C J₀ f x₀ = (1 - s) / 2 :=
    (mul_invNorm_mul_radius_eq_and_le_half hh).1
  have hquad :
      C * modifiedNewtonInvNorm J₀ * (modifiedNewtonRadius C J₀ f x₀) ^ 2 =
        ((1 - s) / 2) * modifiedNewtonRadius C J₀ f x₀ := by
    calc
      C * modifiedNewtonInvNorm J₀ * (modifiedNewtonRadius C J₀ f x₀) ^ 2
          = (C * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius C J₀ f x₀) *
              modifiedNewtonRadius C J₀ f x₀ := by ring
      _ = ((1 - s) / 2) * modifiedNewtonRadius C J₀ f x₀ := by rw [hcm]
  rw [hquad, modifiedNewtonRadius_eq_rationalized hh]
  change ((1 - s) / 2) * (modifiedNewtonInitStepNorm J₀ f x₀ * (2 / (1 + s))) +
      modifiedNewtonInitStepNorm J₀ f x₀ =
    modifiedNewtonInitStepNorm J₀ f x₀ * (2 / (1 + s))
  field_simp [hs_pos.ne']
  ring

end Parameters

/-! ### Invariant closed ball, contraction, and Theorem 3.1 -/

section ConvergenceTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Algebraic decomposition `modifiedNewtonStep J₀ f x - x₀ =
-J₀.symm ((f x - f x₀ - J₀ (x - x₀)) + f x₀)`. -/
theorem modifiedNewtonStep_sub_init_eq (J₀ : X ≃L[ℝ] Y) (f : X → Y) (x₀ x : X) :
    modifiedNewtonStep J₀ f x - x₀ =
      -J₀.symm ((f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀)) + f x₀) := by
  rw [modifiedNewtonStep_apply, map_add, map_sub, map_sub, ContinuousLinearEquiv.coe_coe,
    J₀.symm_apply_apply]
  abel

/-- One-step distance estimate from `x₀`:
`‖modifiedNewtonStep J₀ f x - x₀‖ ≤ C * M * ‖x - x₀‖ ^ 2 + η` on `closedBall x₀ δ`. -/
theorem norm_modifiedNewtonStep_sub_init_le {U : Set X} {f : X → Y} {f' : X → X →L[ℝ] Y}
    {C : NNReal} {x₀ : X} {J₀ : X ≃L[ℝ] Y}
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hf' : LipschitzOnWith C f' U)
    (hJ₀ : f' x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U)
    {x : X} (hx : x ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) :
    ‖modifiedNewtonStep J₀ f x - x₀‖ ≤
      (C : ℝ) * modifiedNewtonInvNorm J₀ * ‖x - x₀‖ ^ 2 + modifiedNewtonInitStepNorm J₀ f x₀ := by
  set δ : ℝ := modifiedNewtonRadius (C : ℝ) J₀ f x₀
  have hδ : 0 ≤ δ := modifiedNewtonRadius_nonneg hh
  have hx₀ : x₀ ∈ closedBall x₀ δ := mem_closedBall_self hδ
  have htaylor :
      ‖f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀)‖ ≤ ((C : ℝ) / 2) * ‖x - x₀‖ ^ 2 := by
    rw [← hJ₀]
    exact NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
      (convex_closedBall x₀ δ) (fun z hz ↦ hf z (hball hz)) (hf'.mono hball) hx₀ hx
  have hrem_le : ‖f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀)‖ ≤ (C : ℝ) * ‖x - x₀‖ ^ 2 := by
    have hnonneg : 0 ≤ (C : ℝ) * ‖x - x₀‖ ^ 2 := by positivity
    linarith
  calc
    ‖modifiedNewtonStep J₀ f x - x₀‖
        = ‖-J₀.symm ((f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀)) + f x₀)‖ := by
          rw [modifiedNewtonStep_sub_init_eq]
    _ = ‖J₀.symm (f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀)) + J₀.symm (f x₀)‖ := by
          rw [norm_neg, map_add]
    _ ≤ ‖J₀.symm (f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀))‖ + ‖J₀.symm (f x₀)‖ :=
          norm_add_le _ _
    _ ≤ modifiedNewtonInvNorm J₀ * ‖f x - f x₀ - (J₀ : X →L[ℝ] Y) (x - x₀)‖ +
          modifiedNewtonInitStepNorm J₀ f x₀ :=
          add_le_add_left (ContinuousLinearMap.le_opNorm (J₀.symm : Y →L[ℝ] X) _) _
    _ ≤ modifiedNewtonInvNorm J₀ * ((C : ℝ) * ‖x - x₀‖ ^ 2) +
          modifiedNewtonInitStepNorm J₀ f x₀ :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left hrem_le (modifiedNewtonInvNorm_nonneg J₀)) _
    _ = (C : ℝ) * modifiedNewtonInvNorm J₀ * ‖x - x₀‖ ^ 2 +
          modifiedNewtonInitStepNorm J₀ f x₀ := by ring

/-- Self-mapping of `closedBall x₀ δ` under `modifiedNewtonStep J₀ f` when `h ≤ 1 / 4`. -/
theorem modifiedNewtonStep_mapsTo_closedBall {U : Set X} {f : X → Y} {f' : X → X →L[ℝ] Y}
    {C : NNReal} {x₀ : X} {J₀ : X ≃L[ℝ] Y}
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hf' : LipschitzOnWith C f' U)
    (hJ₀ : f' x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U) :
    MapsTo (modifiedNewtonStep J₀ f)
      (closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀))
      (closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) := by
  intro x hx
  have hx_norm : ‖x - x₀‖ ≤ modifiedNewtonRadius (C : ℝ) J₀ f x₀ :=
    mem_closedBall_iff_norm.mp hx
  have hCM : 0 ≤ (C : ℝ) * modifiedNewtonInvNorm J₀ :=
    mul_nonneg C.coe_nonneg (modifiedNewtonInvNorm_nonneg J₀)
  rw [mem_closedBall_iff_norm]
  calc
    ‖modifiedNewtonStep J₀ f x - x₀‖
        ≤ (C : ℝ) * modifiedNewtonInvNorm J₀ * ‖x - x₀‖ ^ 2 +
            modifiedNewtonInitStepNorm J₀ f x₀ :=
          norm_modifiedNewtonStep_sub_init_le hf hf' hJ₀ hh hball hx
    _ ≤ (C : ℝ) * modifiedNewtonInvNorm J₀ * (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ^ 2 +
          modifiedNewtonInitStepNorm J₀ f x₀ := by
          gcongr
    _ = modifiedNewtonRadius (C : ℝ) J₀ f x₀ := mul_invNorm_mul_radius_sq_add_initStepNorm hh

/-- Contraction bound on `closedBall x₀ δ`:
`‖modifiedNewtonStep J₀ f x - modifiedNewtonStep J₀ f y‖ ≤ (1 / 2) * ‖x - y‖`. -/
theorem norm_modifiedNewtonStep_sub_le_on_closedBall {U : Set X} {f : X → Y} {f' : X → X →L[ℝ] Y}
    {C : NNReal} {x₀ : X} {J₀ : X ≃L[ℝ] Y} (hx₀U : x₀ ∈ U)
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hf' : LipschitzOnWith C f' U)
    (hJ₀ : f' x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U)
    {x y : X} (hx : x ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀))
    (hy : y ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) :
    ‖modifiedNewtonStep J₀ f x - modifiedNewtonStep J₀ f y‖ ≤
        (C : ℝ) * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius (C : ℝ) J₀ f x₀ * ‖x - y‖ ∧
      ‖modifiedNewtonStep J₀ f x - modifiedNewtonStep J₀ f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  set δ : ℝ := modifiedNewtonRadius (C : ℝ) J₀ f x₀
  set K : ℝ := (C : ℝ) * modifiedNewtonInvNorm J₀ * δ
  let dT : X → X →L[ℝ] X := fun z ↦
    ContinuousLinearMap.id ℝ X - (J₀.symm : Y →L[ℝ] X).comp (f' z)
  have hdT_deriv : ∀ z ∈ closedBall x₀ δ,
      HasFDerivWithinAt (modifiedNewtonStep J₀ f) (dT z) (closedBall x₀ δ) z := by
    intro z hz
    have hcomp : HasFDerivAt (fun w ↦ J₀.symm (f w))
        ((J₀.symm : Y →L[ℝ] X).comp (f' z)) z :=
      (J₀.symm : Y →L[ℝ] X).hasFDerivAt.comp z (hf z (hball hz))
    exact ((hasFDerivAt_id z).sub hcomp).hasFDerivWithinAt
  have hdT_bound : ∀ z ∈ closedBall x₀ δ, ‖dT z‖ ≤ K := by
    intro z hz
    have hdT_eq : dT z = -(J₀.symm : Y →L[ℝ] X).comp (f' z - f' x₀) := by
      ext v
      simp [dT, hJ₀]
    have hM0 : 0 ≤ modifiedNewtonInvNorm J₀ := modifiedNewtonInvNorm_nonneg J₀
    rw [hdT_eq, norm_neg]
    calc
      ‖(J₀.symm : Y →L[ℝ] X).comp (f' z - f' x₀)‖
          ≤ modifiedNewtonInvNorm J₀ * ‖f' z - f' x₀‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ modifiedNewtonInvNorm J₀ * ((C : ℝ) * ‖z - x₀‖) :=
            mul_le_mul_of_nonneg_left (hf'.norm_sub_le (hball hz) hx₀U) hM0
      _ ≤ modifiedNewtonInvNorm J₀ * ((C : ℝ) * δ) := by
            have hz_norm : ‖z - x₀‖ ≤ δ := mem_closedBall_iff_norm.mp hz
            gcongr
      _ = K := by simp only [K]; ring
  have hlip :
      ‖modifiedNewtonStep J₀ f x - modifiedNewtonStep J₀ f y‖ ≤ K * ‖x - y‖ :=
    (convex_closedBall x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdT_deriv hdT_bound hy hx
  have hK_half : K ≤ 1 / 2 := (mul_invNorm_mul_radius_eq_and_le_half hh).2
  exact ⟨hlip, hlip.trans (mul_le_mul_of_nonneg_right hK_half (norm_nonneg _))⟩

/-- **Theorem 3.1 (`arXiv:2608.22060v1`, Subsection 3.1)**: Let `f : X → Y` be Fréchet
differentiable on an open subset `U` of a Banach space `X` into a normed space `Y` with
`C`-Lipschitz derivative `fderiv ℝ f` on `U`, and let `x₀ ∈ U` satisfy
`fderiv ℝ f x₀ = (J₀ : X →L[ℝ] Y)` (`J₀ : X ≃L[ℝ] Y`).
If `h = C * ‖J₀⁻¹‖ * ‖J₀⁻¹ (f x₀)‖ ≤ 1 / 4` and `closedBall x₀ δ ⊆ U`, then `f` has a unique
zero `α` in `closedBall x₀ δ`, and the modified Newton sequence `modifiedNewtonIter J₀ f x₀`
converges to `α`. -/
theorem modifiedNewton_existsUnique_and_tendsto [CompleteSpace X]
    {U : Set X} {f : X → Y} {C : NNReal} {x₀ : X} {J₀ : X ≃L[ℝ] Y}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hf : DifferentiableOn ℝ f U) (hf' : LipschitzOnWith C (fderiv ℝ f) U)
    (hJ₀ : fderiv ℝ f x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U) :
    (∃! α : X, α ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ∧ f α = 0) ∧
      ∀ α : X, α ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) → f α = 0 →
        Tendsto (modifiedNewtonIter J₀ f x₀) atTop (𝓝 α) := by
  have hf_fderiv : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x :=
    fun x hx ↦ hf.hasFDerivAt (hU.mem_nhds hx)
  set δ : ℝ := modifiedNewtonRadius (C : ℝ) J₀ f x₀
  have hδ : 0 ≤ δ := modifiedNewtonRadius_nonneg hh
  let s : Set X := closedBall x₀ δ
  have hmaps : MapsTo (modifiedNewtonStep J₀ f) s s :=
    modifiedNewtonStep_mapsTo_closedBall hf_fderiv hf' hJ₀ hh hball
  let q : NNReal := ⟨1 / 2, by norm_num⟩
  have hlip : LipschitzOnWith q (modifiedNewtonStep J₀ f) s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖modifiedNewtonStep J₀ f x - modifiedNewtonStep J₀ f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
      exact (norm_modifiedNewtonStep_sub_le_on_closedBall hx₀U hf_fderiv hf' hJ₀ hh hball hx hy).2
  have hcontract : ContractingWith q (hmaps.restrict (modifiedNewtonStep J₀ f) s s) :=
    ⟨by change (1 / 2 : ℝ) < 1; norm_num, fun x y ↦ hlip x.2 y.2⟩
  have : Nonempty s := ⟨⟨x₀, mem_closedBall_self hδ⟩⟩
  have : CompleteSpace s := isClosed_closedBall.completeSpace_coe
  let p : s := hcontract.fixedPoint (hmaps.restrict (modifiedNewtonStep J₀ f) s s)
  have hp_fix : modifiedNewtonStep J₀ f p.1 = p.1 :=
    congrArg Subtype.val hcontract.fixedPoint_isFixedPt
  have hp_root : f p.1 = 0 := (modifiedNewtonStep_eq_self_iff J₀ f p.1).mp hp_fix
  have hp_unique : ∀ α : X, α ∈ s → f α = 0 → α = p.1 := by
    intro α hαs hαroot
    have hαfix : hmaps.restrict (modifiedNewtonStep J₀ f) s s ⟨α, hαs⟩ = ⟨α, hαs⟩ :=
      Subtype.ext ((modifiedNewtonStep_eq_self_iff J₀ f α).mpr hαroot)
    exact congrArg Subtype.val (hcontract.fixedPoint_unique hαfix)
  refine ⟨⟨p.1, ⟨p.2, hp_root⟩, fun α ⟨hαs, hαroot⟩ ↦ hp_unique α hαs hαroot⟩, ?_⟩
  intro α hαs hαroot
  have hαeq : α = p.1 := hp_unique α hαs hαroot
  subst hαeq
  have htend_sub :
      Tendsto (fun k : ℕ ↦ (hmaps.restrict (modifiedNewtonStep J₀ f) s s)^[k]
          ⟨x₀, mem_closedBall_self hδ⟩) atTop (𝓝 p) :=
    hcontract.tendsto_iterate_fixedPoint ⟨x₀, mem_closedBall_self hδ⟩
  have htend_val :
      Tendsto (fun k : ℕ ↦ ((hmaps.restrict (modifiedNewtonStep J₀ f) s s)^[k]
          ⟨x₀, mem_closedBall_self hδ⟩).1) atTop (𝓝 p.1) :=
    (continuous_subtype_val.tendsto p).comp htend_sub
  have hiter_eq : ∀ k : ℕ,
      ((hmaps.restrict (modifiedNewtonStep J₀ f) s s)^[k]
          ⟨x₀, mem_closedBall_self hδ⟩).1 =
        modifiedNewtonIter J₀ f x₀ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', modifiedNewtonIter_succ, ← ih]
      rfl
  simpa only [hiter_eq] using htend_val

end ConvergenceTheorem

end Papers.arxiv_2608_22060
