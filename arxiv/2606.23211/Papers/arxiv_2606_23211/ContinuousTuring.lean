module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Continuous Turing Instability and the Gierer–Meinhardt Benchmark

Continuous modal reaction–diffusion Turing instability, spectral and algebraic stability criteria,
opposite-sign diagonal necessity, and the Gierer–Meinhardt activator–inhibitor benchmark system
(`arXiv:2606.23211`, Sections `\ref{sec:motivating_examples}` and `\ref{subsubsec:IE_region_maps}`).

## Main declarations

* `reactionJacobian0`, `IsKineticStable`, `isKineticStable_iff_forall_re_neg`,
  `diffusionMatrix`, `turingPoly`, `contModalMatrix`, `charpoly_contModalMatrix`,
  `HasContinuousTuring`, `exists_pos_turingPoly_lt_zero_iff`, `hasContinuousTuring_iff_algebraic`,
  `turingPoly_lt_zero_iff_exists_pos_real_eigenvalue`,
  `turingPoly_lt_zero_iff_exists_pos_eigenvector`, `turingPoly_lt_zero_iff_not_forall_re_neg`,
  `neg_mul_of_kinetic_of_turingCoeff_pos`, `HasContinuousTuring.reaction_diag_mul_neg`,
  `turingCoeff_neg_of_kinetic_of_mul_pos`, `not_hasContinuousTuring_of_equal_diffusion`,
  `rectNeumannMode`, `rectNeumannEigenval`, `hasDerivAt_rectNeumannMode_laplacian`,
  `linearized_rd_mode_ode_iff`.
* `GiererMeinhardt`, `gmReactionF`, `gmReactionG`, `gmEquilibrium`, `gmEquilibrium_isEquilibrium`,
  `gmReaction_partialDerivs_at_equilibrium`, `gmReactionJacobian`, `gmReactionJacobian_det`,
  `gmHopfThreshold`, `gmHopfThreshold_iff_trace_neg`, `gmIsKineticStable_iff`,
  `gmTuringCoeff`, `gmTuringBoundaryResidual`.
* `exampleOneGM`, `exampleTwoGM`, `exampleOne_continuous_turing_stable_witness`,
  `exampleTwo_continuous_turing_unstable_witness`,
  `exists_kineticStable_neg_mul_not_hasContinuousTuring`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{sec:motivating_examples}` (`\eqref{eq:general_hu}`–`\eqref{eq:cond_fugv_neg}`,
  `\eqref{eq:gm_model_motivating}`–`\eqref{eq:gm_jacobian_motivating}`,
  `\eqref{eq:imex_spurious_parameters}`, `\eqref{eq:iease_spurious_parameters}`) and
  `\label{subsubsec:IE_region_maps}` (`a_H`, `a_D`, `a_T`).

## Formalization Notes

None for the continuous theory and Gierer–Meinhardt benchmark parameters.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix Polynomial

/-! ### 1. Linearized Continuous Modal System and Turing Polynomial -/

/-- Linearized reaction Jacobian `J* = [[fᵤ, fᵥ], [gᵤ, gᵥ]]` at a homogeneous equilibrium. -/
def reactionJacobian0 (fᵤ fᵥ gᵤ gᵥ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then fᵤ else fᵥ) else (if j = 0 then gᵤ else gᵥ)

/-- Definitional unfolding of `reactionJacobian0`. -/
theorem reactionJacobian0_def (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian0 fᵤ fᵥ gᵤ gᵥ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then fᵤ else fᵥ) else (if j = 0 then gᵤ else gᵥ) := rfl

@[simp, grind =] theorem reactionJacobian0_zero_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian0 fᵤ fᵥ gᵤ gᵥ 0 0 = fᵤ := rfl
@[simp, grind =] theorem reactionJacobian0_zero_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian0 fᵤ fᵥ gᵤ gᵥ 0 1 = fᵥ := rfl
@[simp, grind =] theorem reactionJacobian0_one_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian0 fᵤ fᵥ gᵤ gᵥ 1 0 = gᵤ := rfl
@[simp, grind =] theorem reactionJacobian0_one_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian0 fᵤ fᵥ gᵤ gᵥ 1 1 = gᵥ := rfl
@[simp, grind =] theorem reactionJacobian0_transpose (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ)ᵀ = reactionJacobian0 fᵤ gᵤ fᵥ gᵥ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Trace `τ* = fᵤ + gᵥ` of `reactionJacobian0`. -/
@[simp, grind =] theorem trace_reactionJacobian0 (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).trace = fᵤ + gᵥ := by
  rw [Matrix.trace_fin_two, reactionJacobian0_zero_zero, reactionJacobian0_one_one]

/-- Determinant `δ* = fᵤ * gᵥ - fᵥ * gᵤ` of `reactionJacobian0`. -/
@[simp, grind =] theorem det_reactionJacobian0 (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).det = fᵤ * gᵥ - fᵥ * gᵤ := by
  rw [Matrix.det_fin_two, reactionJacobian0_zero_zero, reactionJacobian0_zero_one,
    reactionJacobian0_one_zero, reactionJacobian0_one_one]

/-- Kinetic stability of the homogeneous equilibrium: `fᵤ + gᵥ < 0` and `0 < fᵤ * gᵥ - fᵥ * gᵤ`.
-/
def IsKineticStable (fᵤ fᵥ gᵤ gᵥ : ℝ) : Prop := fᵤ + gᵥ < 0 ∧ 0 < fᵤ * gᵥ - fᵥ * gᵤ

/-- Definitional unfolding of `IsKineticStable`. -/
theorem isKineticStable_def (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    IsKineticStable fᵤ fᵥ gᵤ gᵥ = (fᵤ + gᵥ < 0 ∧ 0 < fᵤ * gᵥ - fᵥ * gᵤ) := rfl

@[simp, grind =] theorem isKineticStable_iff {fᵤ fᵥ gᵤ gᵥ : ℝ} :
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ↔ fᵤ + gᵥ < 0 ∧ 0 < fᵤ * gᵥ - fᵥ * gᵤ := Iff.rfl

/-- Kinetic stability implies strictly negative trace of `reactionJacobian0`. -/
theorem IsKineticStable.trace_neg {fᵤ fᵥ gᵤ gᵥ : ℝ} (h : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).trace < 0 := by
  rw [trace_reactionJacobian0]; exact h.1

/-- Kinetic stability implies strictly positive determinant of `reactionJacobian0`. -/
theorem IsKineticStable.det_pos {fᵤ fᵥ gᵤ gᵥ : ℝ} (h : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    0 < (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).det := by
  rw [det_reactionJacobian0]; exact h.2

/-- Kinetic stability in terms of the trace and determinant of `reactionJacobian0`. -/
theorem isKineticStable_iff_trace_det (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ↔
      (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).trace < 0 ∧ 0 < (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).det := by
  rw [isKineticStable_iff, trace_reactionJacobian0, det_reactionJacobian0]

/-- Spectral Routh–Hurwitz characterization of kinetic stability via `reactionJacobian0`. -/
theorem isKineticStable_iff_forall_re_neg (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ↔
      ∀ z : ℂ, ((reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).map Complex.ofReal).charpoly.eval z = 0 →
        z.re < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, isKineticStable_iff_trace_det]

/-- Planar characteristic-root characterization of kinetic stability via `ODE.IsPlanarCharRoot`.
-/
theorem isKineticStable_iff_forall_isPlanarCharRoot (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ↔ ∀ z : ℂ, ODE.IsPlanarCharRoot fᵤ fᵥ gᵤ gᵥ z → z.re < 0 :=
  (ODE.forall_re_neg_of_isPlanarCharRoot_iff fᵤ fᵥ gᵤ gᵥ).symm

/-- Diagonal diffusion matrix `D = diag(Dᵤ, Dᵥ)`. -/
def diffusionMatrix (Dᵤ Dᵥ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Dᵤ, Dᵥ]

/-- Definitional unfolding of `diffusionMatrix`. -/
theorem diffusionMatrix_def (Dᵤ Dᵥ : ℝ) :
    diffusionMatrix Dᵤ Dᵥ = Matrix.diagonal ![Dᵤ, Dᵥ] := rfl

@[simp, grind =] theorem diffusionMatrix_zero_zero (Dᵤ Dᵥ : ℝ) :
    diffusionMatrix Dᵤ Dᵥ 0 0 = Dᵤ := by simp [diffusionMatrix_def]
@[simp, grind =] theorem diffusionMatrix_zero_one (Dᵤ Dᵥ : ℝ) :
    diffusionMatrix Dᵤ Dᵥ 0 1 = 0 := by simp [diffusionMatrix_def]
@[simp, grind =] theorem diffusionMatrix_one_zero (Dᵤ Dᵥ : ℝ) :
    diffusionMatrix Dᵤ Dᵥ 1 0 = 0 := by simp [diffusionMatrix_def]
@[simp, grind =] theorem diffusionMatrix_one_one (Dᵤ Dᵥ : ℝ) :
    diffusionMatrix Dᵤ Dᵥ 1 1 = Dᵥ := by simp [diffusionMatrix_def]
@[simp, grind =] theorem diffusionMatrix_transpose (Dᵤ Dᵥ : ℝ) :
    (diffusionMatrix Dᵤ Dᵥ)ᵀ = diffusionMatrix Dᵤ Dᵥ := by
  rw [diffusionMatrix_def, Matrix.diagonal_transpose]

/-- Trace `Dᵤ + Dᵥ` of `diffusionMatrix`. -/
@[simp, grind =] theorem trace_diffusionMatrix (Dᵤ Dᵥ : ℝ) :
    (diffusionMatrix Dᵤ Dᵥ).trace = Dᵤ + Dᵥ := by
  rw [Matrix.trace_fin_two, diffusionMatrix_zero_zero, diffusionMatrix_one_one]

/-- Determinant `Dᵤ * Dᵥ` of `diffusionMatrix`. -/
@[simp, grind =] theorem det_diffusionMatrix (Dᵤ Dᵥ : ℝ) :
    (diffusionMatrix Dᵤ Dᵥ).det = Dᵤ * Dᵥ := by
  rw [Matrix.det_fin_two, diffusionMatrix_zero_zero, diffusionMatrix_zero_one,
    diffusionMatrix_one_zero, diffusionMatrix_one_one, mul_zero, sub_zero]

/-- Continuous Turing polynomial
`h(μ) = Dᵤ * Dᵥ * μ ^ 2 - (Dᵤ * gᵥ + Dᵥ * fᵤ) * μ + (fᵤ * gᵥ - fᵥ * gᵤ)`. -/
def turingPoly (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : ℝ :=
  Dᵤ * Dᵥ * μ ^ 2 - (Dᵤ * gᵥ + Dᵥ * fᵤ) * μ + (fᵤ * gᵥ - fᵥ * gᵤ)

/-- Definitional unfolding of `turingPoly`. -/
theorem turingPoly_def (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      Dᵤ * Dᵥ * μ ^ 2 - (Dᵤ * gᵥ + Dᵥ * fᵤ) * μ + (fᵤ * gᵥ - fᵥ * gᵤ) := rfl

@[simp, grind =] theorem turingPoly_zero (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0 = fᵤ * gᵥ - fᵥ * gᵤ := by rw [turingPoly_def]; ring

@[simp, grind =] theorem turingPoly_zero_diffusion (fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    turingPoly 0 0 fᵤ fᵥ gᵤ gᵥ μ = fᵤ * gᵥ - fᵥ * gᵤ := by rw [turingPoly_def]; ring

/-- Continuous modal matrix `J_μ = J* - μ D` for Laplacian eigenvalue `μ`. -/
def contModalMatrix (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  reactionJacobian0 fᵤ fᵥ gᵤ gᵥ - μ • diffusionMatrix Dᵤ Dᵥ

/-- Definitional unfolding of `contModalMatrix`. -/
theorem contModalMatrix_def (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      reactionJacobian0 fᵤ fᵥ gᵤ gᵥ - μ • diffusionMatrix Dᵤ Dᵥ := rfl

@[simp, grind =] theorem contModalMatrix_zero_zero (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 0 0 = fᵤ - μ * Dᵤ := by rw [contModalMatrix_def]; simp
@[simp, grind =] theorem contModalMatrix_zero_one (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 0 1 = fᵥ := by rw [contModalMatrix_def]; simp
@[simp, grind =] theorem contModalMatrix_one_zero (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 1 0 = gᵤ := by rw [contModalMatrix_def]; simp
@[simp, grind =] theorem contModalMatrix_one_one (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 1 1 = gᵥ - μ * Dᵥ := by rw [contModalMatrix_def]; simp
@[simp, grind =] theorem contModalMatrix_zero (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0 = reactionJacobian0 fᵤ fᵥ gᵤ gᵥ := by
  rw [contModalMatrix_def, zero_smul, sub_zero]

/-- Trace `(fᵤ + gᵥ) - (Dᵤ + Dᵥ) * μ` of `contModalMatrix`. -/
@[simp, grind =] theorem trace_contModalMatrix (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace = (fᵤ + gᵥ) - (Dᵤ + Dᵥ) * μ := by
  rw [Matrix.trace_fin_two, contModalMatrix_zero_zero, contModalMatrix_one_one]; ring

/-- Determinant identity `det(J_μ) = h(μ)` connecting `contModalMatrix` and `turingPoly`. -/
@[simp, grind =] theorem det_contModalMatrix (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).det = turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
  rw [Matrix.det_fin_two, contModalMatrix_zero_zero, contModalMatrix_zero_one,
    contModalMatrix_one_zero, contModalMatrix_one_one, turingPoly_def]; ring

/-- Characteristic polynomial `λ^2 + ((Dᵤ + Dᵥ) * μ - (fᵤ + gᵥ)) * λ + h(μ)` of `J_μ`. -/
theorem charpoly_contModalMatrix (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).charpoly =
      X ^ 2 + C ((Dᵤ + Dᵥ) * μ - (fᵤ + gᵥ)) * X + C (turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  rw [Matrix.charpoly_fin_two, trace_contModalMatrix, det_contModalMatrix]
  have hneg : -C ((fᵤ + gᵥ) - (Dᵤ + Dᵥ) * μ) = C ((Dᵤ + Dᵥ) * μ - (fᵤ + gᵥ)) := by
    rw [← map_neg]; congr 1; ring
  rw [sub_eq_add_neg, ← neg_mul, hneg]

/-- Evaluation of the complexified characteristic polynomial of `contModalMatrix` at `z : ℂ`. -/
theorem eval_map_charpoly_contModalMatrix (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) (z : ℂ) :
    ((contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map Complex.ofReal).charpoly.eval z =
      z ^ 2 + (((Dᵤ + Dᵥ) * μ - (fᵤ + gᵥ) : ℝ) : ℂ) * z +
        ((turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : ℂ) := by
  have hmap : (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map Complex.ofReal =
      (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, charpoly_contModalMatrix]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]; rfl

/-- For `Dᵤ, Dᵥ, μ ≥ 0`, negative reaction trace forces strictly negative modal trace. -/
theorem trace_contModalMatrix_neg {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ) (htr : fᵤ + gᵥ < 0) :
    (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace < 0 := by
  rw [trace_contModalMatrix]; linarith [mul_nonneg (add_nonneg hDu hDv) hμ]

/-! ### 2. Continuous Turing Instability and Algebraic / Spectral Equivalences -/

/-- Continuous Turing (diffusion-driven) instability: kinetic stability holds and `turingPoly`
takes a strictly negative value at some positive mode `μ > 0`. -/
def HasContinuousTuring (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : Prop :=
  IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧ ∃ μ > 0, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0

/-- Definitional unfolding of `HasContinuousTuring`. -/
theorem hasContinuousTuring_def (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      (IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧ ∃ μ > 0, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) := rfl

@[simp, grind =] theorem hasContinuousTuring_iff {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} :
    HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧ ∃ μ > 0, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 := Iff.rfl

/-- Direct parabola characterization of `∃ μ > 0, turingPoly ... μ < 0` for `Dᵤ, Dᵥ > 0` and
`0 < fᵤ * gᵥ - fᵥ * gᵤ`. -/
theorem exists_pos_turingPoly_lt_zero_iff {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (hdet : 0 < fᵤ * gᵥ - fᵥ * gᵤ) :
    (∃ μ > 0, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) ↔
      0 < Dᵤ * gᵥ + Dᵥ * fᵤ ∧ 4 * Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ) < (Dᵤ * gᵥ + Dᵥ * fᵤ) ^ 2 := by
  set a : ℝ := Dᵤ * Dᵥ; set m : ℝ := Dᵤ * gᵥ + Dᵥ * fᵤ; set δ : ℝ := fᵤ * gᵥ - fᵥ * gᵤ
  have ha : 0 < a := mul_pos hDu hDv
  constructor
  · rintro ⟨μ, hμ, hneg⟩
    rw [turingPoly_def] at hneg
    have hm : 0 < m := pos_of_mul_pos_left
      (by have : 0 < a * μ ^ 2 := mul_pos ha (sq_pos_of_pos hμ); linarith) hμ.le
    have h4a : 4 * a * (a * μ ^ 2 - m * μ + δ) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    have hsq : 4 * a * (a * μ ^ 2 - m * μ + δ) = (2 * a * μ - m) ^ 2 + (4 * a * δ - m ^ 2) := by
      ring
    rw [hsq] at h4a
    exact ⟨hm, by simpa [a, m, δ, mul_assoc] using (by nlinarith [sq_nonneg (2 * a * μ - m)] :
      4 * a * δ < m ^ 2)⟩
  · rintro ⟨hm, hdisc⟩
    refine ⟨m / (2 * a), div_pos hm (by linarith), ?_⟩
    rw [turingPoly_def]
    have hval : a * (m / (2 * a)) ^ 2 - m * (m / (2 * a)) + δ = (4 * a * δ - m ^ 2) / (4 * a) := by
      field_simp [ha.ne']; ring
    change a * (m / (2 * a)) ^ 2 - m * (m / (2 * a)) + δ < 0
    rw [hval]
    have hdisc' : 4 * a * δ < m ^ 2 := by simpa [a, m, δ, mul_assoc] using hdisc
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Algebraic characterization of continuous Turing instability for `Dᵤ, Dᵥ > 0`:
`IsKineticStable`, `m = Dᵤ * gᵥ + Dᵥ * fᵤ > 0`, and `m ^ 2 > 4 * Dᵤ * Dᵥ * δ*`. -/
theorem hasContinuousTuring_iff_algebraic {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) :
    HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧ 0 < Dᵤ * gᵥ + Dᵥ * fᵤ ∧
        4 * Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ) < (Dᵤ * gᵥ + Dᵥ * fᵤ) ^ 2 := by
  rw [hasContinuousTuring_iff]
  exact ⟨fun ⟨hk, hp⟩ ↦ ⟨hk, (exists_pos_turingPoly_lt_zero_iff hDu hDv hk.2).mp hp⟩,
    fun ⟨hk, hc⟩ ↦ ⟨hk, (exists_pos_turingPoly_lt_zero_iff hDu hDv hk.2).mpr hc⟩⟩

/-- When `Dᵤ, Dᵥ ≥ 0` and `Dᵤ * gᵥ + Dᵥ * fᵤ ≤ 0`, `turingPoly` is bounded below by
`δ* = fᵤ * gᵥ - fᵥ * gᵤ` on all modes `μ ≥ 0`. -/
theorem turingPoly_ge_det_of_coeff_nonpos {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hm : Dᵤ * gᵥ + Dᵥ * fᵤ ≤ 0) (hμ : 0 ≤ μ) :
    fᵤ * gᵥ - fᵥ * gᵤ ≤ turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
  rw [turingPoly_def]
  have h1 : 0 ≤ Dᵤ * Dᵥ * μ ^ 2 := mul_nonneg (mul_nonneg hDu hDv) (sq_nonneg μ)
  have h2 : 0 ≤ -((Dᵤ * gᵥ + Dᵥ * fᵤ) * μ) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hm hμ)
  linarith

/-- Nonpositive `Dᵤ * gᵥ + Dᵥ * fᵤ ≤ 0` rules out continuous Turing instability for
`Dᵤ, Dᵥ ≥ 0`. -/
theorem not_hasContinuousTuring_of_coeff_nonpos {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hm : Dᵤ * gᵥ + Dᵥ * fᵤ ≤ 0) :
    ¬ HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  rintro ⟨hkin, μ, hμ, hneg⟩
  have hge := turingPoly_ge_det_of_coeff_nonpos (fᵥ := fᵥ) (gᵤ := gᵤ) hDu hDv hm hμ.le
  linarith [hkin.2]

/-- Under kinetic stability and `Dᵤ, Dᵥ, μ ≥ 0`, every complex eigenvalue of `J_μ` has negative
real part iff `0 < turingPoly ... μ`. -/
theorem forall_re_neg_contModalMatrix_iff {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ) (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    (∀ z : ℂ, ((contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map Complex.ofReal).charpoly.eval z = 0 →
        z.re < 0) ↔ 0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, det_contModalMatrix]
  exact and_iff_right (trace_contModalMatrix_neg hDu hDv hμ hkin.1)

/-- Under kinetic stability and `Dᵤ, Dᵥ, μ ≥ 0`, `turingPoly ... μ < 0` iff `J_μ` has a strictly
positive real eigenvalue. -/
theorem turingPoly_lt_zero_iff_exists_pos_real_eigenvalue {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ) (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 ↔
      ∃ lam : ℝ, 0 < lam ∧
        ((contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map Complex.ofReal).charpoly.eval (lam : ℂ) = 0 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  have htr : J.trace < 0 := trace_contModalMatrix_neg hDu hDv hμ hkin.1
  constructor
  · intro hneg
    have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 < 0 := by
      rw [← Matrix.det_fin_two J, det_contModalMatrix]; exact hneg
    obtain ⟨lam, hlam, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet
    exact ⟨lam, hlam, (ODE.isPlanarCharRoot_iff_charpoly J (lam : ℂ)).mpr hroot⟩
  · rintro ⟨lam, hlam, hroot⟩
    have hpr := (ODE.isPlanarCharRoot_iff_charpoly J (lam : ℂ)).mp hroot
    rw [ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two J, ← Matrix.det_fin_two J] at hpr
    have hreal : lam ^ 2 - J.trace * lam + J.det = 0 := by
      simpa [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im] using congrArg Complex.re hpr
    rw [← det_contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ]
    change J.det < 0
    have hl2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have htl : 0 < -(J.trace * lam) := neg_pos.mpr (mul_neg_of_neg_of_pos htr hlam)
    linarith

/-- Under kinetic stability and `Dᵤ, Dᵥ, μ ≥ 0`, `turingPoly ... μ < 0` iff `J_μ` has a nonzero
real eigenvector with strictly positive eigenvalue. -/
theorem turingPoly_lt_zero_iff_exists_pos_eigenvector {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ) (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 ↔
      ∃ (lam : ℝ) (v : Fin 2 → ℝ), 0 < lam ∧ v ≠ 0 ∧
        contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ *ᵥ v = lam • v := by
  rw [turingPoly_lt_zero_iff_exists_pos_real_eigenvalue hDu hDv hμ hkin]
  refine exists_congr fun lam ↦ ?_
  set J : Matrix (Fin 2) (Fin 2) ℝ := contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  have hchar : (J.map Complex.ofReal).charpoly.eval (lam : ℂ) = 0 ↔
      (Matrix.scalar (Fin 2) lam - J).det = 0 := by
    have hmap : J.map Complex.ofReal = J.map (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ lam) J.charpoly = 0 ↔ _
    rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id,
      map_eq_zero_iff _ (algebraMap ℝ ℂ).injective, Matrix.eval_charpoly]
  rw [hchar, ← Matrix.exists_mulVec_eq_zero_iff]
  have hmul : ∀ v : Fin 2 → ℝ, (Matrix.scalar (Fin 2) lam - J) *ᵥ v = 0 ↔ J *ᵥ v = lam • v := by
    intro v
    have hs : Matrix.scalar (Fin 2) lam *ᵥ v = lam • v := by ext i; simp [Matrix.scalar_apply]
    rw [Matrix.sub_mulVec, hs, sub_eq_zero, eq_comm]
  simp_rw [hmul]
  exact ⟨fun ⟨hp, v, hv, hm⟩ ↦ ⟨v, hp, hv, hm⟩, fun ⟨v, hp, hv, hm⟩ ↦ ⟨hp, v, hv, hm⟩⟩

/-- When `turingPoly ... μ ≠ 0` (with kinetic stability and `Dᵤ, Dᵥ, μ ≥ 0`), `turingPoly ... μ < 0`
is equivalent to instability of `J_μ` (`¬ ∀ z, ... → z.re < 0`). -/
theorem turingPoly_lt_zero_iff_not_forall_re_neg {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ) (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hne : turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ ≠ 0) :
    turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 ↔
      ¬ ∀ z : ℂ, ((contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map Complex.ofReal).charpoly.eval z = 0 →
        z.re < 0 := by
  rw [forall_re_neg_contModalMatrix_iff hDu hDv hμ hkin, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h hne⟩

/-- Spectral characterization of `HasContinuousTuring` for `Dᵤ, Dᵥ ≥ 0`. -/
theorem hasContinuousTuring_iff_exists_pos_mode_eigenvalue {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) :
    HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧ ∃ μ > 0, ∃ lam : ℝ, 0 < lam ∧
        ((contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).map Complex.ofReal).charpoly.eval (lam : ℂ) = 0 := by
  rw [hasContinuousTuring_iff]
  refine ⟨fun ⟨hk, μ, hμ, hn⟩ ↦ ⟨hk, μ, hμ, ?_⟩, fun ⟨hk, μ, hμ, hx⟩ ↦ ⟨hk, μ, hμ, ?_⟩⟩
  · exact (turingPoly_lt_zero_iff_exists_pos_real_eigenvalue hDu hDv hμ.le hk).mp hn
  · exact (turingPoly_lt_zero_iff_exists_pos_real_eigenvalue hDu hDv hμ.le hk).mpr hx

/-- Opposite-sign necessity: if `Dᵤ, Dᵥ > 0`, `fᵤ + gᵥ < 0`, and `Dᵤ * gᵥ + Dᵥ * fᵤ > 0`, then
`fᵤ * gᵥ < 0`. -/
theorem neg_mul_of_kinetic_of_turingCoeff_pos {Dᵤ Dᵥ fᵤ gᵥ : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (htr : fᵤ + gᵥ < 0) (hm : 0 < Dᵤ * gᵥ + Dᵥ * fᵤ) :
    fᵤ * gᵥ < 0 := by
  by_contra hge; push Not at hge
  rcases mul_nonneg_iff.mp hge with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos hDu.le hg, mul_nonpos_of_nonneg_of_nonpos hDv.le hf]

/-- Continuous Turing instability with `Dᵤ, Dᵥ > 0` forces `fᵤ * gᵥ < 0`. -/
theorem HasContinuousTuring.reaction_diag_mul_neg {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (htur : HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) :
    fᵤ * gᵥ < 0 := by
  obtain ⟨hkin, hm, _⟩ := (hasContinuousTuring_iff_algebraic hDu hDv).mp htur
  exact neg_mul_of_kinetic_of_turingCoeff_pos hDu hDv hkin.1 hm

/-- Same-sign obstruction: if `Dᵤ, Dᵥ > 0`, `fᵤ + gᵥ < 0`, and `0 < fᵤ * gᵥ`, then `fᵤ < 0` and
`gᵥ < 0`, forcing `Dᵤ * gᵥ + Dᵥ * fᵤ < 0`. -/
theorem turingCoeff_neg_of_kinetic_of_mul_pos {Dᵤ Dᵥ fᵤ gᵥ : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (htr : fᵤ + gᵥ < 0) (hmul : 0 < fᵤ * gᵥ) :
    Dᵤ * gᵥ + Dᵥ * fᵤ < 0 := by
  rcases mul_pos_iff.mp hmul with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · linarith
  · exact add_neg (mul_neg_of_pos_of_neg hDu hg) (mul_neg_of_pos_of_neg hDv hf)

/-- Equal diffusion coefficients `Dᵤ = Dᵥ = D > 0` never produce continuous Turing instability. -/
theorem not_hasContinuousTuring_of_equal_diffusion {D fᵤ fᵥ gᵤ gᵥ : ℝ} (hD : 0 < D) :
    ¬ HasContinuousTuring D D fᵤ fᵥ gᵤ gᵥ := by
  intro htur
  obtain ⟨hkin, hm, _⟩ := (hasContinuousTuring_iff_algebraic hD hD).mp htur
  have hm_eq : D * gᵥ + D * fᵤ = D * (fᵤ + gᵥ) := by ring
  rw [hm_eq] at hm; linarith [mul_neg_of_pos_of_neg hD hkin.1]

/-! ### 2.5. Continuous Rectangular Neumann Eigenmodes and PDE Modal Linearization -/

/-- Separable Neumann Laplacian eigenfunction `φ(x, y) = cos(kₓ π x / ℓₓ) cos(kᵧ π y / ℓᵧ)` on
the rectangle `[0, ℓₓ] × [0, ℓᵧ]`. -/
def rectNeumannMode (ℓₓ ℓᵧ : ℝ) (kₓ kᵧ : ℕ) (x y : ℝ) : ℝ :=
  Real.cos (kₓ * Real.pi * x / ℓₓ) * Real.cos (kᵧ * Real.pi * y / ℓᵧ)

/-- Continuous Neumann Laplacian eigenvalue `μ = (kₓ π / ℓₓ)^2 + (kᵧ π / ℓᵧ)^2 ≥ 0`. -/
def rectNeumannEigenval (ℓₓ ℓᵧ : ℝ) (kₓ kᵧ : ℕ) : ℝ :=
  (kₓ * Real.pi / ℓₓ) ^ 2 + (kᵧ * Real.pi / ℓᵧ) ^ 2

theorem rectNeumannEigenval_nonneg (ℓₓ ℓᵧ : ℝ) (kₓ kᵧ : ℕ) :
    0 ≤ rectNeumannEigenval ℓₓ ℓᵧ kₓ kᵧ := by
  rw [rectNeumannEigenval]; positivity

/-- Eigenvalue relation `-Δ φ = μ φ` for `rectNeumannMode` via explicit second derivatives. -/
theorem hasDerivAt_rectNeumannMode_laplacian (ℓₓ ℓᵧ : ℝ) (kₓ kᵧ : ℕ) (x y : ℝ) :
    let φ := rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ
    let cₓ := (kₓ : ℝ) * Real.pi / ℓₓ
    let cᵧ := (kᵧ : ℝ) * Real.pi / ℓᵧ
    HasDerivAt (fun s ↦ deriv (fun t ↦ φ t y) s) (-(cₓ ^ 2 * φ x y)) x ∧
      HasDerivAt (fun s ↦ deriv (fun t ↦ φ x t) s) (-(cᵧ ^ 2 * φ x y)) y := by
  dsimp only
  set cₓ : ℝ := (kₓ : ℝ) * Real.pi / ℓₓ
  set cᵧ : ℝ := (kᵧ : ℝ) * Real.pi / ℓᵧ
  have hcx : ∀ t : ℝ, (kₓ : ℝ) * Real.pi * t / ℓₓ = cₓ * t := fun t ↦ by dsimp [cₓ]; ring
  have hcy : ∀ t : ℝ, (kᵧ : ℝ) * Real.pi * t / ℓᵧ = cᵧ * t := fun t ↦ by dsimp [cᵧ]; ring
  have hdx1 : ∀ s : ℝ, deriv (fun t ↦ rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ t y) s =
      -(cₓ * Real.sin (cₓ * s) * Real.cos (cᵧ * y)) := by
    intro s
    have hl : HasDerivAt (fun t ↦ cₓ * t) cₓ s := by
      simpa using (hasDerivAt_id s).const_mul cₓ
    have hc : HasDerivAt (fun t ↦ Real.cos (cₓ * t)) (-Real.sin (cₓ * s) * cₓ) s :=
      (Real.hasDerivAt_cos (cₓ * s)).comp s hl
    have hm : HasDerivAt (fun t ↦ Real.cos (cₓ * t) * Real.cos (cᵧ * y))
        ((-Real.sin (cₓ * s) * cₓ) * Real.cos (cᵧ * y)) s := hc.mul_const _
    have hfun : (fun t ↦ rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ t y) =
        fun t ↦ Real.cos (cₓ * t) * Real.cos (cᵧ * y) := by
      ext t; simp [rectNeumannMode, hcx, hcy]
    rw [hfun, hm.deriv]; ring
  have hdy1 : ∀ s : ℝ, deriv (fun t ↦ rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ x t) s =
      -(cᵧ * Real.cos (cₓ * x) * Real.sin (cᵧ * s)) := by
    intro s
    have hl : HasDerivAt (fun t ↦ cᵧ * t) cᵧ s := by
      simpa using (hasDerivAt_id s).const_mul cᵧ
    have hc : HasDerivAt (fun t ↦ Real.cos (cᵧ * t)) (-Real.sin (cᵧ * s) * cᵧ) s :=
      (Real.hasDerivAt_cos (cᵧ * s)).comp s hl
    have hm : HasDerivAt (fun t ↦ Real.cos (cₓ * x) * Real.cos (cᵧ * t))
        (Real.cos (cₓ * x) * (-Real.sin (cᵧ * s) * cᵧ)) s := hc.const_mul _
    have hfun : (fun t ↦ rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ x t) =
        fun t ↦ Real.cos (cₓ * x) * Real.cos (cᵧ * t) := by
      ext t; simp [rectNeumannMode, hcx, hcy]
    rw [hfun, hm.deriv]; ring
  constructor
  · have hl : HasDerivAt (fun s ↦ cₓ * s) cₓ x := by
      simpa using (hasDerivAt_id x).const_mul cₓ
    have hs : HasDerivAt (fun s ↦ Real.sin (cₓ * s)) (Real.cos (cₓ * x) * cₓ) x :=
      (Real.hasDerivAt_sin (cₓ * x)).comp x hl
    have hfull : HasDerivAt (fun s ↦ -(cₓ * Real.sin (cₓ * s) * Real.cos (cᵧ * y)))
        (-(cₓ * (Real.cos (cₓ * x) * cₓ) * Real.cos (cᵧ * y))) x :=
      ((hs.const_mul cₓ).mul_const (Real.cos (cᵧ * y))).neg
    have hfun : (fun s ↦ deriv (fun t ↦ rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ t y) s) =
        fun s ↦ -(cₓ * Real.sin (cₓ * s) * Real.cos (cᵧ * y)) := funext hdx1
    rw [hfun]
    refine hfull.congr_deriv ?_
    simp [rectNeumannMode, hcx, hcy]; ring
  · have hl : HasDerivAt (fun s ↦ cᵧ * s) cᵧ y := by
      simpa using (hasDerivAt_id y).const_mul cᵧ
    have hs : HasDerivAt (fun s ↦ Real.sin (cᵧ * s)) (Real.cos (cᵧ * y) * cᵧ) y :=
      (Real.hasDerivAt_sin (cᵧ * y)).comp y hl
    have hfull : HasDerivAt (fun s ↦ -(cᵧ * Real.cos (cₓ * x) * Real.sin (cᵧ * s)))
        (-(cᵧ * Real.cos (cₓ * x) * (Real.cos (cᵧ * y) * cᵧ))) y :=
      (hs.const_mul (cᵧ * Real.cos (cₓ * x))).neg
    have hfun : (fun s ↦ deriv (fun t ↦ rectNeumannMode ℓₓ ℓᵧ kₓ kᵧ x t) s) =
        fun s ↦ -(cᵧ * Real.cos (cₓ * x) * Real.sin (cᵧ * s)) := funext hdy1
    rw [hfun]
    refine hfull.congr_deriv ?_
    simp [rectNeumannMode, hcx, hcy]; ring

/-- Reduction of the linearized reaction–diffusion system `\eqref{eq:general_hu}` on a Laplacian
eigenmode `φ` (`-Δ φ = μ φ`, `φ ≠ 0`) to the `2 × 2` modal ODE `\mathbf w_t = J_μ \mathbf w`
(`\eqref{eq:continuous_modal}`). -/
theorem linearized_rd_mode_ode_iff {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ φ w₁ w₂ w₁' w₂' : ℝ}
    (hφ : φ ≠ 0) :
    (w₁' * φ = Dᵤ * (-μ * φ * w₁) + fᵤ * (w₁ * φ) + fᵥ * (w₂ * φ) ∧
      w₂' * φ = Dᵥ * (-μ * φ * w₂) + gᵤ * (w₁ * φ) + gᵥ * (w₂ * φ)) ↔
      ![w₁', w₂'] = contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ *ᵥ ![w₁, w₂] := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, contModalMatrix_zero_zero, contModalMatrix_zero_one,
    contModalMatrix_one_zero, contModalMatrix_one_one]
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨mul_right_cancel₀ hφ (by linear_combination hu),
      mul_right_cancel₀ hφ (by linear_combination hv)⟩
  · rintro ⟨hu, hv⟩
    exact ⟨by rw [hu]; ring, by rw [hv]; ring⟩

/-! ### 3. Gierer–Meinhardt Benchmark System and Continuous Witnesses -/

/-- Parameter specification for the Gierer–Meinhardt activator–inhibitor reaction–diffusion model
(`Dᵤ, Dᵥ, γ, a, b, c`). -/
@[ext] structure GiererMeinhardt where
  /-- Activator diffusion coefficient `Dᵤ`. -/
  Du : ℝ
  /-- Inhibitor diffusion coefficient `Dᵥ`. -/
  Dv : ℝ
  /-- Reaction rate scale `γ`. -/
  gamma : ℝ
  /-- Activator basal production rate `a`. -/
  a : ℝ
  /-- Inhibitor decay rate `b`. -/
  b : ℝ
  /-- Activator decay rate `c`. -/
  c : ℝ

/-- Gierer–Meinhardt activator kinetics `f(u, v) = γ * (a + u ^ 2 / v - c * u)`. -/
def gmReactionF (p : GiererMeinhardt) (u v : ℝ) : ℝ := p.gamma * (p.a + u ^ 2 / v - p.c * u)

/-- Gierer–Meinhardt inhibitor kinetics `g(u, v) = γ * (u ^ 2 - b * v)`. -/
def gmReactionG (p : GiererMeinhardt) (u v : ℝ) : ℝ := p.gamma * (u ^ 2 - p.b * v)

/-- Definitional unfolding of `gmReactionF`. -/
theorem gmReactionF_def (p : GiererMeinhardt) (u v : ℝ) :
    gmReactionF p u v = p.gamma * (p.a + u ^ 2 / v - p.c * u) := rfl

/-- Definitional unfolding of `gmReactionG`. -/
theorem gmReactionG_def (p : GiererMeinhardt) (u v : ℝ) :
    gmReactionG p u v = p.gamma * (u ^ 2 - p.b * v) := rfl

/-- Spatially homogeneous positive equilibrium `(uₑ, vₑ) = ((a + b)/c, (a + b)^2/(c^2 b))`. -/
def gmEquilibrium (p : GiererMeinhardt) : ℝ × ℝ :=
  ((p.a + p.b) / p.c, (p.a + p.b) ^ 2 / (p.c ^ 2 * p.b))

/-- Definitional unfolding of `gmEquilibrium`. -/
theorem gmEquilibrium_def (p : GiererMeinhardt) :
    gmEquilibrium p = ((p.a + p.b) / p.c, (p.a + p.b) ^ 2 / (p.c ^ 2 * p.b)) := rfl

/-- When `a + b ≠ 0`, `b ≠ 0`, and `c ≠ 0`, `gmEquilibrium p` annihilates both `gmReactionF` and
`gmReactionG`. -/
theorem gmEquilibrium_isEquilibrium (p : GiererMeinhardt)
    (hab : p.a + p.b ≠ 0) (hb : p.b ≠ 0) (hc : p.c ≠ 0) :
    gmReactionF p (gmEquilibrium p).1 (gmEquilibrium p).2 = 0 ∧
      gmReactionG p (gmEquilibrium p).1 (gmEquilibrium p).2 = 0 := by
  rw [gmEquilibrium_def, gmReactionF_def, gmReactionG_def]
  constructor <;> · field_simp; ring

/-- Exact symbolic Jacobian `J*` of the Gierer–Meinhardt kinetics at `(uₑ, vₑ)`. -/
def gmReactionJacobian (p : GiererMeinhardt) : Matrix (Fin 2) (Fin 2) ℝ :=
  reactionJacobian0
    (p.gamma * p.c * (p.b - p.a) / (p.a + p.b))
    (-p.gamma * p.c ^ 2 * p.b ^ 2 / (p.a + p.b) ^ 2)
    (2 * p.gamma * (p.a + p.b) / p.c)
    (-p.gamma * p.b)

/-- Definitional unfolding of `gmReactionJacobian`. -/
theorem gmReactionJacobian_def (p : GiererMeinhardt) :
    gmReactionJacobian p = reactionJacobian0
      (p.gamma * p.c * (p.b - p.a) / (p.a + p.b))
      (-p.gamma * p.c ^ 2 * p.b ^ 2 / (p.a + p.b) ^ 2)
      (2 * p.gamma * (p.a + p.b) / p.c)
      (-p.gamma * p.b) := rfl

@[simp, grind =] theorem gmReactionJacobian_zero_zero (p : GiererMeinhardt) :
    gmReactionJacobian p 0 0 = p.gamma * p.c * (p.b - p.a) / (p.a + p.b) := rfl
@[simp, grind =] theorem gmReactionJacobian_zero_one (p : GiererMeinhardt) :
    gmReactionJacobian p 0 1 = -p.gamma * p.c ^ 2 * p.b ^ 2 / (p.a + p.b) ^ 2 := rfl
@[simp, grind =] theorem gmReactionJacobian_one_zero (p : GiererMeinhardt) :
    gmReactionJacobian p 1 0 = 2 * p.gamma * (p.a + p.b) / p.c := rfl
@[simp, grind =] theorem gmReactionJacobian_one_one (p : GiererMeinhardt) :
    gmReactionJacobian p 1 1 = -p.gamma * p.b := rfl

/-- Rigorous partial-derivative verification that `gmReactionJacobian p` equals the partial
derivatives of `(gmReactionF p, gmReactionG p)` evaluated at `gmEquilibrium p`. -/
theorem gmReaction_partialDerivs_at_equilibrium (p : GiererMeinhardt)
    (hab : p.a + p.b ≠ 0) (hb : p.b ≠ 0) (hc : p.c ≠ 0) :
    let uₑ := (gmEquilibrium p).1; let vₑ := (gmEquilibrium p).2
    HasDerivAt (fun u ↦ gmReactionF p u vₑ) (gmReactionJacobian p 0 0) uₑ ∧
      HasDerivAt (fun v ↦ gmReactionF p uₑ v) (gmReactionJacobian p 0 1) vₑ ∧
      HasDerivAt (fun u ↦ gmReactionG p u vₑ) (gmReactionJacobian p 1 0) uₑ ∧
      HasDerivAt (fun v ↦ gmReactionG p uₑ v) (gmReactionJacobian p 1 1) vₑ := by
  dsimp only
  set uₑ : ℝ := (p.a + p.b) / p.c
  set vₑ : ℝ := (p.a + p.b) ^ 2 / (p.c ^ 2 * p.b)
  have huₑ : uₑ = (gmEquilibrium p).1 := rfl
  have hvₑ : vₑ = (gmEquilibrium p).2 := rfl
  have hvne : vₑ ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hab) (mul_ne_zero (pow_ne_zero 2 hc) hb)
  have hfu : HasDerivAt (fun u ↦ gmReactionF p u vₑ)
      (p.gamma * (2 * uₑ / vₑ - p.c)) uₑ := by
    have hp := (hasDerivAt_pow 2 uₑ).div_const vₑ
    have hl := ((hp.const_add p.a).sub ((hasDerivAt_id uₑ).const_mul p.c)).const_mul p.gamma
    simpa [gmReactionF_def, mul_one] using hl
  have hfv : HasDerivAt (fun v ↦ gmReactionF p uₑ v)
      (p.gamma * (-(uₑ ^ 2 / vₑ ^ 2))) vₑ := by
    have hinv := (hasDerivAt_inv hvne).const_mul (uₑ ^ 2)
    have hinv' : HasDerivAt (fun v ↦ uₑ ^ 2 / v) (uₑ ^ 2 * (-(vₑ ^ 2)⁻¹)) vₑ := by
      simpa only [div_eq_mul_inv] using hinv
    have hl := ((hinv'.const_add p.a).sub_const (p.c * uₑ)).const_mul p.gamma
    simpa only [gmReactionF_def, zero_add, sub_zero, mul_neg, div_eq_mul_inv] using hl
  have hgu : HasDerivAt (fun u ↦ gmReactionG p u vₑ) (p.gamma * (2 * uₑ)) uₑ := by
    have hl := ((hasDerivAt_pow 2 uₑ).sub_const (p.b * vₑ)).const_mul p.gamma
    simpa [gmReactionG_def] using hl
  have hgv : HasDerivAt (fun v ↦ gmReactionG p uₑ v) (-p.gamma * p.b) vₑ := by
    have hl := (((hasDerivAt_id vₑ).const_mul p.b).const_sub (uₑ ^ 2)).const_mul p.gamma
    have hd : p.gamma * -(p.b * 1) = -p.gamma * p.b := by ring
    rw [← hd]; exact hl
  have e00 : p.gamma * (2 * uₑ / vₑ - p.c) = gmReactionJacobian p 0 0 := by
    rw [gmReactionJacobian_zero_zero]; dsimp [uₑ, vₑ]; field_simp; ring
  have e01 : p.gamma * (-(uₑ ^ 2 / vₑ ^ 2)) = gmReactionJacobian p 0 1 := by
    rw [gmReactionJacobian_zero_one]; dsimp [uₑ, vₑ]; field_simp
  have e10 : p.gamma * (2 * uₑ) = gmReactionJacobian p 1 0 := by
    rw [gmReactionJacobian_one_zero]; dsimp [uₑ]; field_simp
  have e11 : -p.gamma * p.b = gmReactionJacobian p 1 1 := by
    rw [gmReactionJacobian_one_one]
  rw [← huₑ, ← hvₑ, ← e00, ← e01, ← e10, ← e11]
  exact ⟨hfu, hfv, hgu, hgv⟩

/-- Exact determinant formula `det(J*) = γ^2 * b * c` for the Gierer–Meinhardt model. -/
theorem gmReactionJacobian_det (p : GiererMeinhardt) (hab : p.a + p.b ≠ 0) (hc : p.c ≠ 0) :
    (gmReactionJacobian p).det = p.gamma ^ 2 * p.b * p.c := by
  rw [gmReactionJacobian_def, det_reactionJacobian0]
  field_simp; ring

/-- Under `γ ≠ 0`, `a + b ≠ 0`, `b > 0`, and `c > 0`, `det(J*) > 0` (the determinant locus `a_D`
is never crossed in the positive parameter quadrant). -/
theorem gmReactionJacobian_det_pos (p : GiererMeinhardt)
    (hγ : p.gamma ≠ 0) (hab : p.a + p.b ≠ 0) (hb : 0 < p.b) (hc : 0 < p.c) :
    0 < (gmReactionJacobian p).det := by
  rw [gmReactionJacobian_det p hab hc.ne']
  positivity

/-- Hopf trace threshold `a_H = b * (c - b) / (b + c)` for Gierer–Meinhardt. -/
def gmHopfThreshold (b c : ℝ) : ℝ := b * (c - b) / (b + c)

/-- Definitional unfolding of `gmHopfThreshold`. -/
theorem gmHopfThreshold_def (b c : ℝ) : gmHopfThreshold b c = b * (c - b) / (b + c) := rfl

/-- Under `γ > 0`, `a + b > 0`, and `b + c > 0`, `tr(J*) < 0` iff `gmHopfThreshold b c < a`. -/
theorem gmHopfThreshold_iff_trace_neg (p : GiererMeinhardt)
    (hγ : 0 < p.gamma) (hab : 0 < p.a + p.b) (hbc : 0 < p.b + p.c) :
    (gmReactionJacobian p).trace < 0 ↔ gmHopfThreshold p.b p.c < p.a := by
  rw [gmReactionJacobian_def, trace_reactionJacobian0, gmHopfThreshold_def]
  have hid : p.gamma * p.c * (p.b - p.a) / (p.a + p.b) + -p.gamma * p.b =
      p.gamma * (p.b * (p.c - p.b) - p.a * (p.b + p.c)) / (p.a + p.b) := by
    field_simp [hab.ne']; ring
  rw [hid, div_neg_iff]
  constructor
  · rintro (⟨hpos, hneg⟩ | ⟨hneg, hpos⟩)
    · linarith
    · have hnum : p.b * (p.c - p.b) - p.a * (p.b + p.c) < 0 :=
        neg_of_mul_neg_right hneg hγ.le
      exact (div_lt_iff₀ hbc).mpr (by linarith)
  · intro ha
    right
    have hmul : p.b * (p.c - p.b) < p.a * (p.b + p.c) := (div_lt_iff₀ hbc).mp ha
    exact ⟨mul_neg_of_pos_of_neg hγ (by linarith), hab⟩

private lemma gmReactionJacobian_eq_reactionJacobian0 (p : GiererMeinhardt) :
    reactionJacobian0 (gmReactionJacobian p 0 0) (gmReactionJacobian p 0 1)
      (gmReactionJacobian p 1 0) (gmReactionJacobian p 1 1) = gmReactionJacobian p := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Characterization of `IsKineticStable` for positive Gierer–Meinhardt parameters via `a_H`. -/
theorem gmIsKineticStable_iff (p : GiererMeinhardt)
    (hγ : 0 < p.gamma) (hab : 0 < p.a + p.b) (hb : 0 < p.b) (hc : 0 < p.c) :
    let J := gmReactionJacobian p
    IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ↔ gmHopfThreshold p.b p.c < p.a := by
  dsimp only
  rw [isKineticStable_iff_trace_det, gmReactionJacobian_eq_reactionJacobian0,
    gmHopfThreshold_iff_trace_neg p hγ hab (by linarith)]
  exact and_iff_left (gmReactionJacobian_det_pos p hγ.ne' hab.ne' hb hc)

/-- Continuous Turing coefficient `m = Dᵤ gᵥ + Dᵥ fᵤ` evaluated on a Gierer–Meinhardt model. -/
def gmTuringCoeff (p : GiererMeinhardt) : ℝ :=
  let J := gmReactionJacobian p
  p.Du * J 1 1 + p.Dv * J 0 0

/-- Continuous Turing boundary residual `m - 2 √(Dᵤ Dᵥ δ*)` (vanishes on the boundary `a_T`). -/
def gmTuringBoundaryResidual (p : GiererMeinhardt) : ℝ :=
  let J := gmReactionJacobian p
  gmTuringCoeff p - 2 * Real.sqrt (p.Du * p.Dv * J.det)

theorem gmTuringCoeff_def (p : GiererMeinhardt) :
    gmTuringCoeff p = p.Du * gmReactionJacobian p 1 1 + p.Dv * gmReactionJacobian p 0 0 := rfl

theorem gmTuringBoundaryResidual_def (p : GiererMeinhardt) :
    gmTuringBoundaryResidual p =
      gmTuringCoeff p - 2 * Real.sqrt (p.Du * p.Dv * (gmReactionJacobian p).det) := rfl

/-- Characterization of `HasContinuousTuring` on a Gierer–Meinhardt model via `a_H` and `a_T`. -/
theorem gmHasContinuousTuring_iff (p : GiererMeinhardt)
    (hDu : 0 < p.Du) (hDv : 0 < p.Dv)
    (hγ : 0 < p.gamma) (hab : 0 < p.a + p.b) (hb : 0 < p.b) (hc : 0 < p.c) :
    let J := gmReactionJacobian p
    HasContinuousTuring p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) ↔
      gmHopfThreshold p.b p.c < p.a ∧ 0 < gmTuringBoundaryResidual p := by
  dsimp only
  set J := gmReactionJacobian p
  have hkin_eq : IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ↔
      gmHopfThreshold p.b p.c < p.a := gmIsKineticStable_iff p hγ hab hb hc
  rw [hasContinuousTuring_iff_algebraic hDu hDv,
    hkin_eq, gmTuringBoundaryResidual_def, gmTuringCoeff_def]
  have hdet : 0 < J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
    rw [← det_reactionJacobian0, gmReactionJacobian_eq_reactionJacobian0]
    exact gmReactionJacobian_det_pos p hγ.ne' hab.ne' hb hc
  have hdet' : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
    rw [Matrix.det_fin_two]
  have hrhs : (0 < p.Du * J 1 1 + p.Dv * J 0 0 ∧
      4 * p.Du * p.Dv * (J 0 0 * J 1 1 - J 0 1 * J 1 0) < (p.Du * J 1 1 + p.Dv * J 0 0) ^ 2) ↔
      0 < p.Du * J 1 1 + p.Dv * J 0 0 - 2 * Real.sqrt (p.Du * p.Dv * J.det) := by
    set m := p.Du * J 1 1 + p.Dv * J 0 0
    set s := Real.sqrt (p.Du * p.Dv * J.det)
    have hprod : 0 < p.Du * p.Dv * J.det := by rw [hdet']; positivity
    have hs : 0 < s := Real.sqrt_pos.mpr hprod
    have hssq : (2 * s) ^ 2 = 4 * p.Du * p.Dv * (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by
      rw [mul_pow, Real.sq_sqrt hprod.le, hdet']; ring
    constructor
    · rintro ⟨hm, hlt⟩
      have hsq : (2 * s) ^ 2 < m ^ 2 := by linarith
      have hm_lt : 2 * s < m := (sq_lt_sq₀ (by positivity) hm.le).mp hsq
      linarith
    · intro hpos
      have hm : 0 < m := by linarith
      have hsq : (2 * s) ^ 2 < m ^ 2 := (sq_lt_sq₀ (by positivity) hm.le).mpr (by linarith)
      exact ⟨hm, by linarith⟩
  rw [and_congr_right fun _ ↦ hrhs]

/-- Parameter vector for Example 1 (`Dᵤ = 1`, `Dᵥ = 12`, `γ = 10`, `a = 2`, `b = 0.15`, `c = 0.4`).
-/
def exampleOneGM : GiererMeinhardt := ⟨1, 12, 10, 2, 3 / 20, 2 / 5⟩

theorem exampleOneGM_def : exampleOneGM = ⟨1, 12, 10, 2, 3 / 20, 2 / 5⟩ := rfl

@[simp, grind =] theorem exampleOneGM_Du : exampleOneGM.Du = 1 := rfl
@[simp, grind =] theorem exampleOneGM_Dv : exampleOneGM.Dv = 12 := rfl
@[simp, grind =] theorem exampleOneGM_gamma : exampleOneGM.gamma = 10 := rfl
@[simp, grind =] theorem exampleOneGM_a : exampleOneGM.a = 2 := rfl
@[simp, grind =] theorem exampleOneGM_b : exampleOneGM.b = 3 / 20 := rfl
@[simp, grind =] theorem exampleOneGM_c : exampleOneGM.c = 2 / 5 := rfl

/-- Parameter vector for Example 2 (`Dᵤ = 1`, `Dᵥ = 160`, `γ = 5`, `a = 0.6933`, `b = 2`, `c = 1`).
-/
def exampleTwoGM : GiererMeinhardt := ⟨1, 160, 5, 6933 / 10000, 2, 1⟩

theorem exampleTwoGM_def : exampleTwoGM = ⟨1, 160, 5, 6933 / 10000, 2, 1⟩ := rfl

@[simp, grind =] theorem exampleTwoGM_Du : exampleTwoGM.Du = 1 := rfl
@[simp, grind =] theorem exampleTwoGM_Dv : exampleTwoGM.Dv = 160 := rfl
@[simp, grind =] theorem exampleTwoGM_gamma : exampleTwoGM.gamma = 5 := rfl
@[simp, grind =] theorem exampleTwoGM_a : exampleTwoGM.a = 6933 / 10000 := rfl
@[simp, grind =] theorem exampleTwoGM_b : exampleTwoGM.b = 2 := rfl
@[simp, grind =] theorem exampleTwoGM_c : exampleTwoGM.c = 1 := rfl

/-- Exact Jacobian entries for Example 1 (`[[-148/43, -72/9245], [215/2, -3/2]]`). -/
theorem exampleOneGM_jacobian_entries :
    let J := gmReactionJacobian exampleOneGM
    J 0 0 = -148 / 43 ∧ J 0 1 = -72 / 9245 ∧ J 1 0 = 215 / 2 ∧ J 1 1 = -3 / 2 := by
  dsimp only
  simp only [gmReactionJacobian_zero_zero, gmReactionJacobian_zero_one,
    gmReactionJacobian_one_zero, gmReactionJacobian_one_one, exampleOneGM_gamma,
    exampleOneGM_a, exampleOneGM_b, exampleOneGM_c]
  norm_num

/-- Exact Jacobian entries for Example 2. -/
theorem exampleTwoGM_jacobian_entries :
    let J := gmReactionJacobian exampleTwoGM
    J 0 0 = 65335 / 26933 ∧ J 0 1 = -2000000000 / 725386489 ∧
      J 1 0 = 26933 / 1000 ∧ J 1 1 = -10 := by
  dsimp only
  simp only [gmReactionJacobian_zero_zero, gmReactionJacobian_zero_one,
    gmReactionJacobian_one_zero, gmReactionJacobian_one_one, exampleTwoGM_gamma,
    exampleTwoGM_a, exampleTwoGM_b, exampleTwoGM_c]
  norm_num

/-- Continuous Turing-stable Gierer–Meinhardt witness (Example 1): kinetic stability holds with
`δ* = 6`, `m < 0`, `6 ≤ turingPoly ... μ` for all `μ ≥ 0`, every modal matrix `J_μ` is Hurwitz
stable, and `¬ HasContinuousTuring`. -/
theorem exampleOne_continuous_turing_stable_witness :
    let J := gmReactionJacobian exampleOneGM
    IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      J.det = 6 ∧
      (1 : ℝ) * J 1 1 + 12 * J 0 0 < 0 ∧
      (∀ μ ≥ 0, (6 : ℝ) ≤ turingPoly 1 12 (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) ∧
      ¬ HasContinuousTuring 1 12 (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      (∀ μ ≥ 0, ∀ z : ℂ,
        ((contModalMatrix 1 12 (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ).map
          Complex.ofReal).charpoly.eval z = 0 → z.re < 0) := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  rw [h00, h01, h10, h11]
  have hkin : IsKineticStable (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) := by
    rw [isKineticStable_iff]; norm_num
  have hdet : (gmReactionJacobian exampleOneGM).det = 6 := by
    rw [gmReactionJacobian_det _ (by simp; norm_num) (by simp)]
    simp; norm_num
  have hm : (1 : ℝ) * (-3 / 2) + 12 * (-148 / 43) < 0 := by norm_num
  have hge : ∀ μ ≥ 0, (6 : ℝ) ≤ turingPoly 1 12 (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) μ := by
    intro μ hμ
    have h1 := turingPoly_ge_det_of_coeff_nonpos (Dᵤ := 1) (Dᵥ := 12) (fᵤ := -148 / 43)
      (fᵥ := -72 / 9245) (gᵤ := 215 / 2) (gᵥ := -3 / 2) (by norm_num) (by norm_num) hm.le hμ
    linarith
  refine ⟨hkin, hdet, hm, hge,
    not_hasContinuousTuring_of_coeff_nonpos (by norm_num) (by norm_num) hm.le, fun μ hμ ↦ ?_⟩
  exact (forall_re_neg_contModalMatrix_iff (by norm_num) (by norm_num) hμ hkin).mpr
    (by linarith [hge μ hμ])

/-- Continuous Turing-unstable Gierer–Meinhardt witness (Example 2): kinetic stability holds,
`turingPoly ... 1 < 0`, `HasContinuousTuring` holds, and `J₁` admits a strictly positive real
eigenvalue. -/
theorem exampleTwo_continuous_turing_unstable_witness :
    let J := gmReactionJacobian exampleTwoGM
    IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      turingPoly 1 160 (J 0 0) (J 0 1) (J 1 0) (J 1 1) 1 < 0 ∧
      HasContinuousTuring 1 160 (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      ∃ lam : ℝ, 0 < lam ∧
        ((contModalMatrix 1 160 (J 0 0) (J 0 1) (J 1 0) (J 1 1) 1).map
          Complex.ofReal).charpoly.eval (lam : ℂ) = 0 := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleTwoGM_jacobian_entries
  rw [h00, h01, h10, h11]
  have hkin : IsKineticStable (65335 / 26933) (-2000000000 / 725386489) (26933 / 1000) (-10) := by
    rw [isKineticStable_iff]; norm_num
  have h1 :
      turingPoly 1 160 (65335 / 26933) (-2000000000 / 725386489) (26933 / 1000) (-10) 1 <
      0 := by
    rw [turingPoly_def]; norm_num
  exact ⟨hkin, h1, ⟨hkin, 1, zero_lt_one, h1⟩,
    (turingPoly_lt_zero_iff_exists_pos_real_eigenvalue (by norm_num) (by norm_num) zero_le_one
      hkin).mp h1⟩

/-- Non-converse witness: `IsKineticStable` and `fᵤ * gᵥ < 0` do not imply `HasContinuousTuring`.
-/
theorem exists_kineticStable_neg_mul_not_hasContinuousTuring :
    ∃ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ, 0 < Dᵤ ∧ 0 < Dᵥ ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      fᵤ * gᵥ < 0 ∧ ¬ HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  refine ⟨1, 1, 1, -3, 1, -2, zero_lt_one, zero_lt_one, ?_, by norm_num, ?_⟩
  · rw [isKineticStable_iff]; norm_num
  · exact not_hasContinuousTuring_of_equal_diffusion zero_lt_one

end Papers.arxiv_2606_23211
