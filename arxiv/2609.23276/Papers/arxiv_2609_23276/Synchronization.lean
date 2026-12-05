module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mimoun Hamdi, Mohamed Karim Hamdani, Kamel
   Abboudi, "A Novel Hyperchaotic System Derived from Asymmetric Bidirectional Coupling of Two
   Lorenz Oscillators: Synchronization Analysis and Cryptographic Applications",
   arXiv:2609.23276, https://arxiv.org/abs/2609.23276. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23276/README.md.
-/

public import Papers.arxiv_2609_23276.System
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Elasticity.Orthotropic
import PaperLib.Analysis.ODE.LyapunovComparison
import Papers.arxiv_2609_23276.Metrics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Complete Synchronization Analysis for the Coupled 6D Lorenz System

Formalization under standard Lean axioms of the synchronization error dynamical system,
diagonal quadratic Lyapunov analysis, Sylvester's criterion, and global exponential synchronization
theorems from Section 3 of Hamdi, Hamdani, and Abboudi (`arXiv:2609.23276`).

## Main declarations

- **Error dynamical system**: `syncError`, `errorMatrix`, `syncError_eq_secondOsc_sub_firstOsc`,
  `syncError_eq_zero_iff_mem_syncManifold`, `hasDerivWithinAt_syncError`.
- **Diagonal Lyapunov candidate and Sylvester's criterion**: `diagMatrix3`, `diagLyapunov`,
  `diagMatrix3_posDef_iff`, `diagLyapunov_eq_half_dotProduct`, `hasDerivWithinAt_diagLyapunov`,
  `isSymm_transpose_mul_diagMatrix3_add`, `dotProduct_diagMatrix3_mul_errorMatrix`,
  `sylvesterDelta1`, `sylvesterDelta2`, `sylvesterDelta3`,
  `isPosDef_neg_symmErrorMatrix_iff_sylvester`, `coupledLorenz_sync_of_diag_uniform_coercive`,
  `coupledLorenz_sync_of_sylvester_margin`.
- **Identity weight `P = I` analysis and Erratum 3**: `sylvesterDelta1_one`,
  `sylvesterDelta2_one`, `sylvesterDelta3_one`, `sylvesterDelta2_classical_pos_of_gt`,
  `sylvesterDelta3_classical_worstCase_eq`, `sylvesterDelta3_classical_at_16`,
  `not_posDef_neg_identity_errorMatrix_at_16`, `sylvester_identity_classical_of_ge`,
  `coupledLorenz_sync_identity_of_ge`, `coupledLorenz_sync_identity_witness`.
- **Weighted complete synchronization (`α₁ + α₂ > 15.1`)**: `weightedLyapunov_quad_coercive`,
  `coupledLorenz_complete_sync`, `section5WitnessTrajectory`, `coupledLorenz_sync_witness_section5`.

## Source correspondence

- Source manuscript: `Revised_manuscript_Unmarked_R2.tex`:
  - Section 3.1 (Error dynamical system, lines 488–534): `syncError`, `errorMatrix`,
    `hasDerivWithinAt_syncError`.
  - Section 3.2 (Lyapunov-based synchronization conditions, lines 535–684): `diagMatrix3`,
    `diagLyapunov`, `sylvesterDelta1`, `sylvesterDelta2`, `sylvesterDelta3`,
    `isPosDef_neg_symmErrorMatrix_iff_sylvester`, `sylvesterDelta2_classical_pos_of_gt`,
    `sylvesterDelta3_classical_worstCase_eq`, `not_posDef_neg_identity_errorMatrix_at_16`,
    `coupledLorenz_sync_identity_of_ge`, `coupledLorenz_complete_sync`.
  - Section 5 (Coupling benchmark `(α₁, α₂) = (12, 6)`, line 833):
    `section5WitnessTrajectory`, `coupledLorenz_sync_witness_section5`.

## Formalization Notes

- **Section 3.2 (formula transcription typos for `P = I`)**: For `P = I`, the second leading
  principal minor is `Δ₂ = 4(σ + γ)(1 + γ) - (σ + ρ - z₂)²` (printed with division by `1 + γ`
  at line 593), and the constant term in the worst-case cubic polynomial
  `4(10 + γ)(1 + γ)(8/3 + γ) - 1444(8/3 + γ) - 784(1 + γ)` is `-4528` rather than `-2114.67`
  (`sylvesterDelta3_classical_worstCase_eq`).
- **Section 3.2 (failure of `P = I` at `γ > 15.1` and repaired criteria)**: Under the attractor
  box bounds `z₂ ∈ [0, 48]` and `y₂ ∈ [-28, 28]` at classical Lorenz parameters, the threshold
  `γ = α₁ + α₂ > 15.1` does not guarantee negative definiteness of `Qᵀ + Q` for the identity
  weight `P = I`. At `γ = 16 > 15.1`, `x₁ = 0`, `y₂ = 28`, and `z₂ = 0`, we have `Δ₃ = 14560 > 0`
  and `-(Qᵀ + Q)` fails to be positive definite (`not_posDef_neg_identity_errorMatrix_at_16`).
  Two complementary repairs hold: keeping `P = I` under the strengthened threshold `18.2 ≤ α₁ + α₂`
  (`coupledLorenz_sync_identity_of_ge`), or retaining `15.1 < α₁ + α₂` with the diagonal weight
  `P = diag(1, 1/4, 1/4)`, which cancels the `x₁` coupling and is uniformly exponentially coercive
  (`weightedLyapunov_quad_coercive`, `coupledLorenz_complete_sync`).
-/

@[expose] public section

namespace Papers.arxiv_2609_23276

open Filter Matrix Metric Set Topology

/-! ### 1. Error Dynamical System -/

section ErrorSystem

/-- Synchronization error vector `e = (x₂ - x₁, y₂ - y₁, z₂ - z₁)` extracted from the
six-dimensional coupled Lorenz state `X = (x₁, y₁, z₁, x₂, y₂, z₂)`. -/
def syncError (X : Fin 6 → ℝ) : Fin 3 → ℝ := ![X 3 - X 0, X 4 - X 1, X 5 - X 2]

/-- Definitional unfolding of `syncError`. -/
theorem syncError_def (X : Fin 6 → ℝ) :
    syncError X = ![X 3 - X 0, X 4 - X 1, X 5 - X 2] := rfl

@[simp, grind =] theorem syncError_zero (X : Fin 6 → ℝ) : syncError X 0 = X 3 - X 0 := rfl
@[simp, grind =] theorem syncError_one (X : Fin 6 → ℝ) : syncError X 1 = X 4 - X 1 := rfl
@[simp, grind =] theorem syncError_two (X : Fin 6 → ℝ) : syncError X 2 = X 5 - X 2 := rfl

/-- The synchronization error equals the difference between the second and first oscillator
projections. -/
theorem syncError_eq_secondOsc_sub_firstOsc (X : Fin 6 → ℝ) :
    syncError X = secondOsc X - firstOsc X := by
  ext i
  fin_cases i <;> simp

/-- Vanishing of the synchronization error characterizes membership in the synchronization
manifold. -/
theorem syncError_eq_zero_iff_mem_syncManifold {X : Fin 6 → ℝ} :
    syncError X = 0 ↔ X ∈ syncManifold := by
  rw [mem_syncManifold_iff, funext_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [syncError_zero, syncError_one, syncError_two, Pi.zero_apply, sub_eq_zero]
      at h0 h1 h2
    exact ⟨h0.symm, h1.symm, h2.symm⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> simp [h0, h1, h2]

/-- State-dependent error dynamics matrix `Q(σ, ρ, β, γ, x₁, y₂, z₂)` where `γ = α₁ + α₂`. -/
def errorMatrix (σ ρ β γ x₁ y₂ z₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(σ + γ)
    | 0, 1 => σ
    | 0, 2 => 0
    | 1, 0 => ρ - z₂
    | 1, 1 => -(1 + γ)
    | 1, 2 => -x₁
    | 2, 0 => y₂
    | 2, 1 => x₁
    | 2, 2 => -(β + γ)
    | _, _ => 0

/-- Definitional unfolding of `errorMatrix`. -/
theorem errorMatrix_def (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => -(σ + γ)
        | 0, 1 => σ
        | 0, 2 => 0
        | 1, 0 => ρ - z₂
        | 1, 1 => -(1 + γ)
        | 1, 2 => -x₁
        | 2, 0 => y₂
        | 2, 1 => x₁
        | 2, 2 => -(β + γ)
        | _, _ => 0 := rfl

@[simp, grind =] theorem errorMatrix_zero_zero (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 0 0 = -(σ + γ) := rfl

@[simp, grind =] theorem errorMatrix_zero_one (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 0 1 = σ := rfl

@[simp, grind =] theorem errorMatrix_zero_two (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 0 2 = 0 := rfl

@[simp, grind =] theorem errorMatrix_one_zero (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 1 0 = ρ - z₂ := rfl

@[simp, grind =] theorem errorMatrix_one_one (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 1 1 = -(1 + γ) := rfl

@[simp, grind =] theorem errorMatrix_one_two (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 1 2 = -x₁ := rfl

@[simp, grind =] theorem errorMatrix_two_zero (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 2 0 = y₂ := rfl

@[simp, grind =] theorem errorMatrix_two_one (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 2 1 = x₁ := rfl

@[simp, grind =] theorem errorMatrix_two_two (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ 2 2 = -(β + γ) := rfl

/-- Entrywise evaluation of `errorMatrix`. -/
theorem errorMatrix_apply (σ ρ β γ x₁ y₂ z₂ : ℝ) (i j : Fin 3) :
    errorMatrix σ ρ β γ x₁ y₂ z₂ i j =
      match i.1, j.1 with
      | 0, 0 => -(σ + γ)
      | 0, 1 => σ
      | 0, 2 => 0
      | 1, 0 => ρ - z₂
      | 1, 1 => -(1 + γ)
      | 1, 2 => -x₁
      | 2, 0 => y₂
      | 2, 1 => x₁
      | 2, 2 => -(β + γ)
      | _, _ => 0 := rfl

/-- Shifting the coupling parameter `γ` in `errorMatrix` adds a scalar multiple of the
identity matrix. -/
theorem errorMatrix_sub_const (σ ρ β γ c x₁ y₂ z₂ : ℝ) :
    errorMatrix σ ρ β (γ - c) x₁ y₂ z₂ =
      errorMatrix σ ρ β γ x₁ y₂ z₂ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact derivative identity for the synchronization error along any solution of the coupled
six-dimensional Lorenz ODE: `ė = Q(σ, ρ, β, α₁ + α₂, x₁, y₂, z₂) e`. -/
theorem hasDerivWithinAt_syncError {σ ρ β α₁ α₂ : ℝ} {X : ℝ → Fin 6 → ℝ} {S : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (coupledLorenzField σ ρ β α₁ α₂ (X t)) S t) :
    HasDerivWithinAt (fun u ↦ syncError (X u))
      (errorMatrix σ ρ β (α₁ + α₂) (X t 0) (X t 4) (X t 5) *ᵥ syncError (X t)) S t := by
  have hc : ∀ k : Fin 6,
      HasDerivWithinAt (fun u ↦ X u k) (coupledLorenzField σ ρ β α₁ α₂ (X t) k) S t :=
    fun k ↦ (hasFDerivAt_apply (𝕜 := ℝ) k (X t)).comp_hasDerivWithinAt t hX
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · refine ((hc 3).sub (hc 0)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((hc 4).sub (hc 1)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((hc 5).sub (hc 2)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

end ErrorSystem

/-! ### 2. Diagonal Lyapunov Candidate and Sylvester's Criterion -/

section DiagonalLyapunov

/-- Positive diagonal weight matrix `diag(p₁, p₂, p₃)`. -/
def diagMatrix3 (p₁ p₂ p₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p₁, p₂, p₃]

/-- Definitional unfolding of `diagMatrix3`. -/
theorem diagMatrix3_def (p₁ p₂ p₃ : ℝ) :
    diagMatrix3 p₁ p₂ p₃ = Matrix.diagonal ![p₁, p₂, p₃] := rfl

@[simp, grind =] theorem diagMatrix3_one :
    diagMatrix3 1 1 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagMatrix3_def]

/-- `diagMatrix3 p₁ p₂ p₃` is symmetric. -/
theorem diagMatrix3_isSymm (p₁ p₂ p₃ : ℝ) : (diagMatrix3 p₁ p₂ p₃).IsSymm :=
  Matrix.isSymm_diagonal ![p₁, p₂, p₃]

/-- `diagMatrix3 p₁ p₂ p₃` is Hermitian. -/
theorem diagMatrix3_isHermitian (p₁ p₂ p₃ : ℝ) : (diagMatrix3 p₁ p₂ p₃).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (diagMatrix3_isSymm p₁ p₂ p₃)

/-- `diagMatrix3 p₁ p₂ p₃` is positive definite if and only if all three weights are strictly
positive. -/
theorem diagMatrix3_posDef_iff (p₁ p₂ p₃ : ℝ) :
    (diagMatrix3 p₁ p₂ p₃).PosDef ↔ 0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ := by
  rw [diagMatrix3_def, Matrix.posDef_diagonal_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption

/-- Diagonal quadratic Lyapunov candidate `V(e) = (1 / 2) * (p₁ e₁² + p₂ e₂² + p₃ e₃²)`. -/
noncomputable def diagLyapunov (p₁ p₂ p₃ : ℝ) (e : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (p₁ * e 0 ^ 2 + p₂ * e 1 ^ 2 + p₃ * e 2 ^ 2)

/-- Definitional unfolding of `diagLyapunov`. -/
theorem diagLyapunov_def (p₁ p₂ p₃ : ℝ) (e : Fin 3 → ℝ) :
    diagLyapunov p₁ p₂ p₃ e = (1 / 2) * (p₁ * e 0 ^ 2 + p₂ * e 1 ^ 2 + p₃ * e 2 ^ 2) := rfl

/-- Quadratic-form expression `diagLyapunov p₁ p₂ p₃ e = (1 / 2) * (e ⬝ᵥ P *ᵥ e)`. -/
theorem diagLyapunov_eq_half_dotProduct (p₁ p₂ p₃ : ℝ) (e : Fin 3 → ℝ) :
    diagLyapunov p₁ p₂ p₃ e = (1 / 2) * (e ⬝ᵥ diagMatrix3 p₁ p₂ p₃ *ᵥ e) := by
  simp [diagLyapunov_def, diagMatrix3_def, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  ring

/-- Nonnegativity of `diagLyapunov` for nonnegative weights. -/
theorem diagLyapunov_nonneg {p₁ p₂ p₃ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (e : Fin 3 → ℝ) : 0 ≤ diagLyapunov p₁ p₂ p₃ e := by
  rw [diagLyapunov_def]
  positivity

private lemma norm_sq_le_diagLyapunov {p₁ p₂ p₃ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (e : Fin 3 → ℝ) :
    (1 / 2) * min p₁ (min p₂ p₃) * ‖e‖ ^ 2 ≤ diagLyapunov p₁ p₂ p₃ e := by
  have hpmin : 0 < min p₁ (min p₂ p₃) := lt_min hp₁ (lt_min hp₂ hp₃)
  have hcoord : ∀ i : Fin 3, |e i| ≤ Real.sqrt (2 * diagLyapunov p₁ p₂ p₃ e / min p₁ (min p₂ p₃)) :=
    fun i ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ hpmin, diagLyapunov_def]
      fin_cases i <;> dsimp
      · have h0 : min p₁ (min p₂ p₃) * e 0 ^ 2 ≤ p₁ * e 0 ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have h12 : 0 ≤ p₂ * e 1 ^ 2 + p₃ * e 2 ^ 2 := by positivity
        linarith
      · have h1 : min p₁ (min p₂ p₃) * e 1 ^ 2 ≤ p₂ * e 1 ^ 2 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
        have h02 : 0 ≤ p₁ * e 0 ^ 2 + p₃ * e 2 ^ 2 := by positivity
        linarith
      · have h2 : min p₁ (min p₂ p₃) * e 2 ^ 2 ≤ p₃ * e 2 ^ 2 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
        have h01 : 0 ≤ p₁ * e 0 ^ 2 + p₂ * e 1 ^ 2 := by positivity
        linarith
  have hnorm : ‖e‖ ≤ Real.sqrt (2 * diagLyapunov p₁ p₂ p₃ e / min p₁ (min p₂ p₃)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    simpa [Real.norm_eq_abs] using hcoord i
  have hsq : ‖e‖ ^ 2 ≤ 2 * diagLyapunov p₁ p₂ p₃ e / min p₁ (min p₂ p₃) := by
    calc ‖e‖ ^ 2 ≤ (Real.sqrt (2 * diagLyapunov p₁ p₂ p₃ e / min p₁ (min p₂ p₃))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 2 * diagLyapunov p₁ p₂ p₃ e / min p₁ (min p₂ p₃) :=
          Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num)
            (diagLyapunov_nonneg hp₁.le hp₂.le hp₃.le e)) hpmin.le)
  have hmul := (le_div_iff₀ hpmin).mp hsq
  linarith

private lemma diagLyapunov_le_norm_sq {p₁ p₂ p₃ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (e : Fin 3 → ℝ) :
    diagLyapunov p₁ p₂ p₃ e ≤ (1 / 2) * (p₁ + p₂ + p₃) * ‖e‖ ^ 2 := by
  have hle : ∀ i : Fin 3, e i ^ 2 ≤ ‖e‖ ^ 2 := fun i ↦ by
    have hi : |e i| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm e i
    calc e i ^ 2 = |e i| ^ 2 := (sq_abs _).symm
      _ ≤ ‖e‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [diagLyapunov_def]
  have h0 := mul_le_mul_of_nonneg_left (hle 0) hp₁.le
  have h1 := mul_le_mul_of_nonneg_left (hle 1) hp₂.le
  have h2 := mul_le_mul_of_nonneg_left (hle 2) hp₃.le
  linarith

/-- Derivative of `diagLyapunov p₁ p₂ p₃` along any differentiable curve `e : ℝ → Fin 3 → ℝ`. -/
theorem hasDerivWithinAt_diagLyapunov {p₁ p₂ p₃ : ℝ} {e : ℝ → Fin 3 → ℝ} {e' : Fin 3 → ℝ}
    {S : Set ℝ} {t : ℝ} (he : HasDerivWithinAt e e' S t) :
    HasDerivWithinAt (fun u ↦ diagLyapunov p₁ p₂ p₃ (e u))
      (e t ⬝ᵥ diagMatrix3 p₁ p₂ p₃ *ᵥ e') S t := by
  have hd := (hasDerivWithinAt_dotProduct_mulVec (diagMatrix3_isHermitian p₁ p₂ p₃) he).const_mul
    (1 / 2 : ℝ)
  have hfun : (fun u ↦ diagLyapunov p₁ p₂ p₃ (e u)) =
      fun u ↦ (1 / 2 : ℝ) * (e u ⬝ᵥ diagMatrix3 p₁ p₂ p₃ *ᵥ e u) := by
    ext u
    exact diagLyapunov_eq_half_dotProduct p₁ p₂ p₃ (e u)
  rw [hfun]
  refine hd.congr_deriv ?_
  ring

/-- The symmetrized matrix `Qᵀ * P + P * Q` for `P = diagMatrix3 p₁ p₂ p₃` and
`Q = errorMatrix σ ρ β γ x₁ y₂ z₂` is symmetric. -/
theorem isSymm_transpose_mul_diagMatrix3_add (p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ : ℝ) :
    ((errorMatrix σ ρ β γ x₁ y₂ z₂)ᵀ * diagMatrix3 p₁ p₂ p₃ +
      diagMatrix3 p₁ p₂ p₃ * errorMatrix σ ρ β γ x₁ y₂ z₂).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp
    (isHermitian_transpose_mul_add_mul (diagMatrix3_isHermitian p₁ p₂ p₃)
      (errorMatrix σ ρ β γ x₁ y₂ z₂))

/-- Symmetrization identity `2 * (e ⬝ᵥ (P * Q) *ᵥ e) = e ⬝ᵥ (Qᵀ * P + P * Q) *ᵥ e` for
`P = diagMatrix3 p₁ p₂ p₃` and `Q = errorMatrix σ ρ β γ x₁ y₂ z₂`. -/
theorem dotProduct_diagMatrix3_mul_errorMatrix (p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ : ℝ)
    (e : Fin 3 → ℝ) :
    2 * (e ⬝ᵥ (diagMatrix3 p₁ p₂ p₃ * errorMatrix σ ρ β γ x₁ y₂ z₂) *ᵥ e) =
      e ⬝ᵥ ((errorMatrix σ ρ β γ x₁ y₂ z₂)ᵀ * diagMatrix3 p₁ p₂ p₃ +
        diagMatrix3 p₁ p₂ p₃ * errorMatrix σ ρ β γ x₁ y₂ z₂) *ᵥ e := by
  simpa only [← Matrix.mulVec_mulVec] using
    two_mul_dotProduct_mulVec_mulVec (diagMatrix3_isHermitian p₁ p₂ p₃)
      (errorMatrix σ ρ β γ x₁ y₂ z₂) e

/-- First leading principal minor `Δ₁` of the symmetrized matrix `Qᵀ P + P Q`. -/
def sylvesterDelta1 (p₁ σ γ : ℝ) : ℝ := -2 * p₁ * (σ + γ)

/-- Definitional unfolding of `sylvesterDelta1`. -/
theorem sylvesterDelta1_def (p₁ σ γ : ℝ) : sylvesterDelta1 p₁ σ γ = -2 * p₁ * (σ + γ) := rfl

/-- Second leading principal minor `Δ₂` of the symmetrized matrix `Qᵀ P + P Q`. -/
def sylvesterDelta2 (p₁ p₂ σ ρ γ z₂ : ℝ) : ℝ :=
  4 * p₁ * p₂ * (σ + γ) * (1 + γ) - (p₁ * σ + p₂ * (ρ - z₂)) ^ 2

/-- Definitional unfolding of `sylvesterDelta2`. -/
theorem sylvesterDelta2_def (p₁ p₂ σ ρ γ z₂ : ℝ) :
    sylvesterDelta2 p₁ p₂ σ ρ γ z₂ =
      4 * p₁ * p₂ * (σ + γ) * (1 + γ) - (p₁ * σ + p₂ * (ρ - z₂)) ^ 2 := rfl

/-- Third leading principal minor `Δ₃ = det(Qᵀ P + P Q)` of the symmetrized matrix
`Qᵀ P + P Q`. -/
def sylvesterDelta3 (p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ : ℝ) : ℝ :=
  -8 * p₁ * p₂ * p₃ * (σ + γ) * (1 + γ) * (β + γ) +
    2 * p₁ * (σ + γ) * (p₃ - p₂) ^ 2 * x₁ ^ 2 +
    2 * p₃ * (β + γ) * (p₁ * σ + p₂ * (ρ - z₂)) ^ 2 +
    2 * (p₃ - p₂) * p₃ * x₁ * y₂ * (p₁ * σ + p₂ * (ρ - z₂)) +
    2 * p₂ * (1 + γ) * p₃ ^ 2 * y₂ ^ 2

/-- Definitional unfolding of `sylvesterDelta3`. -/
theorem sylvesterDelta3_def (p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ : ℝ) :
    sylvesterDelta3 p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ =
      -8 * p₁ * p₂ * p₃ * (σ + γ) * (1 + γ) * (β + γ) +
        2 * p₁ * (σ + γ) * (p₃ - p₂) ^ 2 * x₁ ^ 2 +
        2 * p₃ * (β + γ) * (p₁ * σ + p₂ * (ρ - z₂)) ^ 2 +
        2 * (p₃ - p₂) * p₃ * x₁ * y₂ * (p₁ * σ + p₂ * (ρ - z₂)) +
        2 * p₂ * (1 + γ) * p₃ ^ 2 * y₂ ^ 2 := rfl

/-- Sylvester's alternating-sign characterization of positive definiteness for
`-(Qᵀ P + P Q)`. -/
theorem isPosDef_neg_symmErrorMatrix_iff_sylvester (p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ : ℝ) :
    let P := diagMatrix3 p₁ p₂ p₃
    let Q := errorMatrix σ ρ β γ x₁ y₂ z₂
    (-(Qᵀ * P + P * Q)).PosDef ↔
      sylvesterDelta1 p₁ σ γ < 0 ∧
        0 < sylvesterDelta2 p₁ p₂ σ ρ γ z₂ ∧
        sylvesterDelta3 p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ < 0 := by
  intro P Q
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  have hsym : (-(Qᵀ * P + P * Q)).IsSymm :=
    (isSymm_transpose_mul_diagMatrix3_add p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂).neg
  have h00 : (-(Qᵀ * P + P * Q)) 0 0 = -sylvesterDelta1 p₁ σ γ := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three, sylvesterDelta1_def]
    ring
  have h11 : (-(Qᵀ * P + P * Q)) 1 1 = 2 * p₂ * (1 + γ) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h01 : (-(Qᵀ * P + P * Q)) 0 1 = -(p₁ * σ + p₂ * (ρ - z₂)) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h10 : (-(Qᵀ * P + P * Q)) 1 0 = -(p₁ * σ + p₂ * (ρ - z₂)) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h20 : (-(Qᵀ * P + P * Q)) 2 0 = -(p₃ * y₂) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
  have h02 : (-(Qᵀ * P + P * Q)) 0 2 = -(p₃ * y₂) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h12 : (-(Qᵀ * P + P * Q)) 1 2 = -((p₃ - p₂) * x₁) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h21 : (-(Qᵀ * P + P * Q)) 2 1 = -((p₃ - p₂) * x₁) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h22 : (-(Qᵀ * P + P * Q)) 2 2 = 2 * p₃ * (β + γ) := by
    simp [P, Q, diagMatrix3_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hminor2 : (-(Qᵀ * P + P * Q)) 0 0 * (-(Qᵀ * P + P * Q)) 1 1 -
      (-(Qᵀ * P + P * Q)) 0 1 * (-(Qᵀ * P + P * Q)) 1 0 =
      sylvesterDelta2 p₁ p₂ σ ρ γ z₂ := by
    rw [h00, h11, h01, h10, sylvesterDelta1_def, sylvesterDelta2_def]
    ring
  have hdet : (-(Qᵀ * P + P * Q)).det = -sylvesterDelta3 p₁ p₂ p₃ σ ρ β γ x₁ y₂ z₂ := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22,
      sylvesterDelta1_def, sylvesterDelta3_def]
    ring
  rw [hminor2, h00, hdet]
  simp only [hsym, true_and, neg_pos]

/-- **General diagonal Lyapunov synchronization theorem**: if `p₁, p₂, p₃ > 0`, `κ > 0`, and
along a forward solution `X` on `[0, ∞)` the diagonal Lyapunov derivative is uniformly coercive
with rate `κ`, then `diagLyapunov p₁ p₂ p₃ (syncError (X t))` decays at rate `exp(-κ t)`, the
error norm decays at rate `exp(-(κ / 2) t)`, and all three error coordinates converge to `0`. -/
theorem coupledLorenz_sync_of_diag_uniform_coercive {σ ρ β α₁ α₂ p₁ p₂ p₃ κ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (hκ : 0 < κ)
    {X : ℝ → Fin 6 → ℝ}
    (hX : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (coupledLorenzField σ ρ β α₁ α₂ (X t)) (Set.Ici 0) t)
    (hcoerc : ∀ t ∈ Set.Ici (0 : ℝ),
      syncError (X t) ⬝ᵥ
        (diagMatrix3 p₁ p₂ p₃ * errorMatrix σ ρ β (α₁ + α₂) (X t 0) (X t 4) (X t 5)) *ᵥ
        syncError (X t) ≤ -κ * diagLyapunov p₁ p₂ p₃ (syncError (X t))) :
    (∀ t ≥ 0, diagLyapunov p₁ p₂ p₃ (syncError (X t)) ≤
        diagLyapunov p₁ p₂ p₃ (syncError (X 0)) * Real.exp (-κ * t)) ∧
      (∀ t ≥ 0, ‖syncError (X t)‖ ≤
        Real.sqrt ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) *
          ‖syncError (X 0)‖ * Real.exp (-(κ / 2) * t)) ∧
      Tendsto (fun t ↦ syncError (X t)) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 0 - X t 3|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 1 - X t 4|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 2 - X t 5|) atTop (nhds 0) := by
  let e : ℝ → Fin 3 → ℝ := fun t ↦ syncError (X t)
  let V : ℝ → ℝ := fun t ↦ diagLyapunov p₁ p₂ p₃ (e t)
  let V' : ℝ → ℝ := fun t ↦
    e t ⬝ᵥ diagMatrix3 p₁ p₂ p₃ *ᵥ
      (errorMatrix σ ρ β (α₁ + α₂) (X t 0) (X t 4) (X t 5) *ᵥ e t)
  have he_cont : ContinuousOn e (Set.Ici 0) := fun t ht ↦
    (hasDerivWithinAt_syncError (hX t ht)).continuousWithinAt
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    have hq : Continuous (fun v : Fin 3 → ℝ ↦ diagLyapunov p₁ p₂ p₃ v) := by
      simp only [diagLyapunov_def]
      fun_prop
    exact hq.comp_continuousOn he_cont
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_diagLyapunov
      ((hasDerivWithinAt_syncError (hX s hs)).mono (Set.Ici_subset_Ici.mpr hs))
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -κ * V s := fun s hs ↦ by
    simpa only [V', V, Matrix.mulVec_mulVec] using hcoerc s hs
  have hV_decay : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-κ * t) := fun t ht ↦ by
    simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hle ht
  have hpmin : 0 < min p₁ (min p₂ p₃) := lt_min hp₁ (lt_min hp₂ hp₃)
  have hnorm_decay : ∀ t ≥ 0, ‖e t‖ ≤
      Real.sqrt ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) * ‖e 0‖ * Real.exp (-(κ / 2) * t) :=
    fun t ht ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hlow := norm_sq_le_diagLyapunov hp₁ hp₂ hp₃ (e t)
      have hup := diagLyapunov_le_norm_sq hp₁ hp₂ hp₃ (e 0)
      have hexp_nn : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
      have hVt := hV_decay t ht
      have h1 : (1 / 2) * min p₁ (min p₂ p₃) * ‖e t‖ ^ 2 ≤
          (1 / 2) * (p₁ + p₂ + p₃) * ‖e 0‖ ^ 2 * Real.exp (-κ * t) :=
        hlow.trans (hVt.trans (mul_le_mul_of_nonneg_right hup hexp_nn))
      have h2 : ‖e t‖ ^ 2 ≤
          ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) * ‖e 0‖ ^ 2 * Real.exp (-κ * t) := by
        have hmul : min p₁ (min p₂ p₃) * ‖e t‖ ^ 2 ≤
            (p₁ + p₂ + p₃) * ‖e 0‖ ^ 2 * Real.exp (-κ * t) := by linarith
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpmin]
        linarith
      have hsq_exp : (Real.exp (-(κ / 2) * t)) ^ 2 = Real.exp (-κ * t) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc ‖e t‖ ^ 2 ≤ ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) * ‖e 0‖ ^ 2 * Real.exp (-κ * t) := h2
        _ = (Real.sqrt ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) *
              ‖e 0‖ * Real.exp (-(κ / 2) * t)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (by linarith) hpmin).le, hsq_exp]
  have htend_e : Tendsto e atTop (nhds 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦
        Real.sqrt ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) * ‖e 0‖ * Real.exp (-(κ / 2) * t))
        atTop (nhds 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(κ / 2) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hκ)) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul
        (Real.sqrt ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) * ‖e 0‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hnorm_decay t ht
  have htend_coord : ∀ i : Fin 3, Tendsto (fun t ↦ |e t i|) atTop (nhds 0) := fun i ↦ by
    have hcomp : Tendsto (fun t ↦ e t i) atTop (nhds 0) := (continuous_apply i).tendsto 0 |>.comp
      htend_e
    simpa using hcomp.abs
  have ht0 : Tendsto (fun t ↦ |X t 0 - X t 3|) atTop (nhds 0) := by
    simpa only [e, syncError_zero, abs_sub_comm] using htend_coord 0
  have ht1 : Tendsto (fun t ↦ |X t 1 - X t 4|) atTop (nhds 0) := by
    simpa only [e, syncError_one, abs_sub_comm] using htend_coord 1
  have ht2 : Tendsto (fun t ↦ |X t 2 - X t 5|) atTop (nhds 0) := by
    simpa only [e, syncError_two, abs_sub_comm] using htend_coord 2
  exact ⟨hV_decay, hnorm_decay, htend_e, ht0, ht1, ht2⟩

/-- **Sylvester-margin synchronization theorem**: if `p₁, p₂, p₃ > 0`, `κ > 0`, and along a
forward solution `X` on `[0, ∞)` the shifted error matrix at `γ - κ / 2` satisfies Sylvester's
criterion (`Δ₁ < 0`, `Δ₂ > 0`, `Δ₃ < 0`), then `syncError (X t)` decays exponentially to `0`
with Lyapunov decay rate `κ`. -/
theorem coupledLorenz_sync_of_sylvester_margin {σ ρ β α₁ α₂ p₁ p₂ p₃ κ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (hκ : 0 < κ)
    {X : ℝ → Fin 6 → ℝ}
    (hX : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (coupledLorenzField σ ρ β α₁ α₂ (X t)) (Set.Ici 0) t)
    (hΔ₁ : sylvesterDelta1 p₁ σ (α₁ + α₂ - κ / 2) < 0)
    (hΔ₂ : ∀ t ∈ Set.Ici (0 : ℝ),
      0 < sylvesterDelta2 p₁ p₂ σ ρ (α₁ + α₂ - κ / 2) (X t 5))
    (hΔ₃ : ∀ t ∈ Set.Ici (0 : ℝ),
      sylvesterDelta3 p₁ p₂ p₃ σ ρ β (α₁ + α₂ - κ / 2) (X t 0) (X t 4) (X t 5) < 0) :
    (∀ t ≥ 0, diagLyapunov p₁ p₂ p₃ (syncError (X t)) ≤
        diagLyapunov p₁ p₂ p₃ (syncError (X 0)) * Real.exp (-κ * t)) ∧
      (∀ t ≥ 0, ‖syncError (X t)‖ ≤
        Real.sqrt ((p₁ + p₂ + p₃) / min p₁ (min p₂ p₃)) *
          ‖syncError (X 0)‖ * Real.exp (-(κ / 2) * t)) ∧
      Tendsto (fun t ↦ syncError (X t)) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 0 - X t 3|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 1 - X t 4|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 2 - X t 5|) atTop (nhds 0) := by
  refine coupledLorenz_sync_of_diag_uniform_coercive hp₁ hp₂ hp₃ hκ hX fun t ht ↦ ?_
  let P := diagMatrix3 p₁ p₂ p₃
  let Q₀ := errorMatrix σ ρ β (α₁ + α₂) (X t 0) (X t 4) (X t 5)
  let Qκ := errorMatrix σ ρ β (α₁ + α₂ - κ / 2) (X t 0) (X t 4) (X t 5)
  have hpos : (-(Qκᵀ * P + P * Qκ)).PosDef :=
    (isPosDef_neg_symmErrorMatrix_iff_sylvester p₁ p₂ p₃ σ ρ β (α₁ + α₂ - κ / 2)
      (X t 0) (X t 4) (X t 5)).mpr ⟨hΔ₁, hΔ₂ t ht, hΔ₃ t ht⟩
  let e := syncError (X t)
  have hnn : 0 ≤ e ⬝ᵥ (-(Qκᵀ * P + P * Qκ)) *ᵥ e := by
    by_cases he : e = 0
    · simp [he]
    · exact (hpos.dotProduct_mulVec_pos he).le
  have hshift : Qκ = Q₀ + (κ / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    errorMatrix_sub_const σ ρ β (α₁ + α₂) (κ / 2) (X t 0) (X t 4) (X t 5)
  have hmat : -(Qκᵀ * P + P * Qκ) = -(Q₀ᵀ * P + P * Q₀) - κ • P := by
    rw [hshift, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hquad : e ⬝ᵥ (-(Qκᵀ * P + P * Qκ)) *ᵥ e =
      -2 * (e ⬝ᵥ (P * Q₀) *ᵥ e) - 2 * κ * diagLyapunov p₁ p₂ p₃ e := by
    rw [hmat, Matrix.sub_mulVec, dotProduct_sub, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← dotProduct_diagMatrix3_mul_errorMatrix p₁ p₂ p₃ σ ρ β (α₁ + α₂)
        (X t 0) (X t 4) (X t 5) e,
      diagLyapunov_eq_half_dotProduct p₁ p₂ p₃ e]
    ring
  linarith

end DiagonalLyapunov

/-! ### 3. Identity Weight `P = I` Analysis and Erratum 3 -/

section IdentityWeight

/-- Simplification of `sylvesterDelta1` for `P = I`. -/
theorem sylvesterDelta1_one (σ γ : ℝ) : sylvesterDelta1 1 σ γ = -2 * (σ + γ) := by
  rw [sylvesterDelta1_def]
  ring

/-- Simplification of `sylvesterDelta2` for `P = I`. -/
theorem sylvesterDelta2_one (σ ρ γ z₂ : ℝ) :
    sylvesterDelta2 1 1 σ ρ γ z₂ = 4 * (σ + γ) * (1 + γ) - (σ + ρ - z₂) ^ 2 := by
  rw [sylvesterDelta2_def]
  ring

/-- Simplification of `sylvesterDelta3` for `P = I` (independent of `x₁`). -/
theorem sylvesterDelta3_one (σ ρ β γ x₁ y₂ z₂ : ℝ) :
    sylvesterDelta3 1 1 1 σ ρ β γ x₁ y₂ z₂ =
      2 * (-4 * (σ + γ) * (1 + γ) * (β + γ) + (β + γ) * (σ + ρ - z₂) ^ 2 + (1 + γ) * y₂ ^ 2) := by
  rw [sylvesterDelta3_def]
  ring

/-- For classical Lorenz parameters `(σ, ρ) = (10, 28)` and `z₂ ∈ [0, 48]`, `γ > 14.03`
guarantees `sylvesterDelta2 1 1 classicalSigma classicalRho γ z₂ > 0`. -/
theorem sylvesterDelta2_classical_pos_of_gt {γ z₂ : ℝ} (hγ : 14.03 < γ)
    (hz₂ : z₂ ∈ Set.Icc 0 48) :
    0 < sylvesterDelta2 1 1 classicalSigma classicalRho γ z₂ := by
  rw [sylvesterDelta2_one, classicalSigma_def, classicalRho_def]
  have hz_sq : (10 + 28 - z₂) ^ 2 ≤ 1444 := by
    have h1 : -38 ≤ 10 + 28 - z₂ := by linarith [hz₂.1, hz₂.2]
    have h2 : 10 + 28 - z₂ ≤ 38 := by linarith [hz₂.1, hz₂.2]
    nlinarith
  have hpoly : 4 * (10 + γ) * (1 + γ) - 1444 =
      4 * (γ - 14.03) ^ 2 + 156.24 * (γ - 14.03) + 0.6836 := by
    ring
  have hpos : 0 < 4 * (10 + γ) * (1 + γ) - 1444 := by
    rw [hpoly]
    have : 0 ≤ (γ - 14.03) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- Exact rational cubic identity for the worst-case `P = I` determinant bound over `z₂ ∈ [0, 48]`
and `y₂ ∈ [-28, 28]` at classical Lorenz parameters. -/
theorem sylvesterDelta3_classical_worstCase_eq (γ : ℝ) :
    4 * (classicalSigma + γ) * (1 + γ) * (classicalBeta + γ) -
        1444 * (classicalBeta + γ) - 784 * (1 + γ) =
      4 * γ ^ 3 + (164 / 3) * γ ^ 2 - (6212 / 3) * γ - 4528 := by
  rw [classicalSigma_def, classicalBeta_def]
  ring

/-- Exact evaluation of `sylvesterDelta3` for `P = I` at `γ = 16`, `x₁ = 0`, `y₂ = 28`, `z₂ = 0`,
showing `Δ₃ = 14560 > 0`. -/
theorem sylvesterDelta3_classical_at_16 :
    sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta 16 0 28 0 = 14560 := by
  rw [sylvesterDelta3_one, classicalSigma_def, classicalRho_def, classicalBeta_def]
  norm_num

/-- **Identity-weight counterexample (`P = I` fails at `γ = 16 > 15.1`)**: under the attractor box
bounds `z₂ ∈ [0, 48]` and `y₂ ∈ [-28, 28]`, at `γ = 16 > 15.1`, `x₁ = 0`, `y₂ = 28`, `z₂ = 0`,
`sylvesterDelta3` is strictly positive (`14560 > 0`), explicit vectors satisfy
`v ⬝ᵥ (Qᵀ + Q) *ᵥ v > 0`, and `-(Qᵀ + Q)` is not positive definite. -/
theorem not_posDef_neg_identity_errorMatrix_at_16 :
    let Q := errorMatrix classicalSigma classicalRho classicalBeta 16 0 28 0
    (15.1 : ℝ) < 16 ∧
      (0 : ℝ) ∈ Set.Icc 0 48 ∧ |(28 : ℝ)| ≤ 28 ∧
      0 < sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta 16 0 28 0 ∧
      ![68, 76, 51] ⬝ᵥ (Qᵀ + Q) *ᵥ ![68, 76, 51] = 53040 ∧
      ![1, 1, 1] ⬝ᵥ (Qᵀ + Q) *ᵥ ![1, 1, 1] = 26 / 3 ∧
      ¬ (-(Qᵀ + Q)).PosDef := by
  intro Q
  have hΔ₃ : sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta 16 0 28 0 = 14560 :=
    sylvesterDelta3_classical_at_16
  have hw1 : ![68, 76, 51] ⬝ᵥ (Qᵀ + Q) *ᵥ ![68, 76, 51] = 53040 := by
    simp only [Q, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, errorMatrix_def, Matrix.of_apply, classicalSigma_def, classicalRho_def,
      classicalBeta_def]
    norm_num
  have hw2 : ![1, 1, 1] ⬝ᵥ (Qᵀ + Q) *ᵥ ![1, 1, 1] = 26 / 3 := by
    simp only [Q, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, errorMatrix_def, Matrix.of_apply, classicalSigma_def, classicalRho_def,
      classicalBeta_def]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, hw1, hw2, fun hpos ↦ ?_⟩
  have h1pos : 0 < ![1, 1, 1] ⬝ᵥ (-(Qᵀ + Q)) *ᵥ ![1, 1, 1] :=
    hpos.dotProduct_mulVec_pos (fun h ↦ one_ne_zero (congrFun h 0))
  rw [Matrix.neg_mulVec, dotProduct_neg, hw2] at h1pos
  linarith

/-- For `18.2 ≤ γ`, `z₂ ∈ [0, 48]`, and `|y₂| ≤ 28` at classical Lorenz parameters, Sylvester's
criterion holds for `P = I` with exponential margin `κ = 1 / 1000`. -/
theorem sylvester_identity_classical_of_ge {γ x₁ y₂ z₂ : ℝ} (hγ : 18.2 ≤ γ)
    (hz₂ : z₂ ∈ Set.Icc 0 48) (hy₂ : |y₂| ≤ 28) :
    sylvesterDelta1 1 classicalSigma (γ - 1 / 2000) < 0 ∧
      0 < sylvesterDelta2 1 1 classicalSigma classicalRho (γ - 1 / 2000) z₂ ∧
      sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta
        (γ - 1 / 2000) x₁ y₂ z₂ < 0 := by
  let γ₀ : ℝ := γ - 1 / 2000
  have hγ₀ : 18.1995 ≤ γ₀ := by dsimp [γ₀]; linarith
  have hΔ₁ : sylvesterDelta1 1 classicalSigma γ₀ < 0 := by
    rw [sylvesterDelta1_one, classicalSigma_def]
    linarith
  have hΔ₂ : 0 < sylvesterDelta2 1 1 classicalSigma classicalRho γ₀ z₂ :=
    sylvesterDelta2_classical_pos_of_gt (by linarith) hz₂
  have hΔ₃ : sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta γ₀ x₁ y₂ z₂ < 0 := by
    let u : ℝ := γ₀ - 18.1995
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hcubic :
        4 * γ₀ ^ 3 + (164 / 3) * γ₀ ^ 2 - (6212 / 3) * γ₀ - 4528 =
          4 * u ^ 3 + (409591 / 1500) * u ^ 2 + (11681420809 / 3000000) * u +
            (11956723199 / 2000000000) := by
      dsimp [u]
      ring
    have hcubic_pos : 0 < 4 * γ₀ ^ 3 + (164 / 3) * γ₀ ^ 2 - (6212 / 3) * γ₀ - 4528 := by
      rw [hcubic]
      positivity
    have hz_sq : (classicalSigma + classicalRho - z₂) ^ 2 ≤ 1444 := by
      rw [classicalSigma_def, classicalRho_def]
      have h1 : -38 ≤ 10 + 28 - z₂ := by linarith [hz₂.1, hz₂.2]
      have h2 : 10 + 28 - z₂ ≤ 38 := by linarith [hz₂.1, hz₂.2]
      nlinarith
    have hy_sq : y₂ ^ 2 ≤ 784 := by
      have h1 := abs_le.mp hy₂
      nlinarith
    have hβ_pos : 0 ≤ classicalBeta + γ₀ := by rw [classicalBeta_def]; linarith
    have h1_pos : 0 ≤ 1 + γ₀ := by linarith
    have hbd1 : (classicalBeta + γ₀) * (classicalSigma + classicalRho - z₂) ^ 2 ≤
        1444 * (classicalBeta + γ₀) := by
      nlinarith
    have hbd2 : (1 + γ₀) * y₂ ^ 2 ≤ 784 * (1 + γ₀) := by
      nlinarith
    rw [sylvesterDelta3_one]
    have hworst := sylvesterDelta3_classical_worstCase_eq γ₀
    linarith
  exact ⟨hΔ₁, hΔ₂, hΔ₃⟩

/-- **Repaired `P = I` synchronization theorem**: for classical Lorenz parameters, whenever
`18.2 ≤ α₁ + α₂` and a forward solution `X` satisfies the box bounds `X t 5 ∈ [0, 48]` and
`|X t 4| ≤ 28` for all `t ≥ 0`, the identity Lyapunov function decays at rate `exp(-(1/1000) t)`
and all synchronization errors converge exponentially to `0`. -/
theorem coupledLorenz_sync_identity_of_ge {α₁ α₂ : ℝ} (hγ : 18.2 ≤ α₁ + α₂)
    {X : ℝ → Fin 6 → ℝ}
    (hX : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (coupledLorenzField classicalSigma classicalRho classicalBeta α₁ α₂ (X t))
        (Set.Ici 0) t)
    (hbox : ∀ t ≥ 0, X t 5 ∈ Set.Icc 0 48 ∧ |X t 4| ≤ 28) :
    (∀ t ≥ 0, diagLyapunov 1 1 1 (syncError (X t)) ≤
        diagLyapunov 1 1 1 (syncError (X 0)) * Real.exp (-(1 / 1000 : ℝ) * t)) ∧
      (∀ t ≥ 0, ‖syncError (X t)‖ ≤
        Real.sqrt 3 * ‖syncError (X 0)‖ * Real.exp (-(1 / 2000 : ℝ) * t)) ∧
      Tendsto (fun t ↦ syncError (X t)) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 0 - X t 3|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 1 - X t 4|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 2 - X t 5|) atTop (nhds 0) := by
  have hhalf : (1 / 1000 : ℝ) / 2 = 1 / 2000 := by norm_num
  have hsyl : ∀ t ≥ 0,
      sylvesterDelta1 1 classicalSigma (α₁ + α₂ - (1 / 1000 : ℝ) / 2) < 0 ∧
        0 < sylvesterDelta2 1 1 classicalSigma classicalRho (α₁ + α₂ - (1 / 1000 : ℝ) / 2)
          (X t 5) ∧
        sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta
          (α₁ + α₂ - (1 / 1000 : ℝ) / 2) (X t 0) (X t 4) (X t 5) < 0 := fun t ht ↦ by
    rw [hhalf]
    exact sylvester_identity_classical_of_ge hγ (hbox t ht).1 (hbox t ht).2
  have hmargin := coupledLorenz_sync_of_sylvester_margin (σ := classicalSigma) (ρ := classicalRho)
    (β := classicalBeta) (α₁ := α₁) (α₂ := α₂) (p₁ := 1) (p₂ := 1) (p₃ := 1) (κ := 1 / 1000)
    one_pos one_pos one_pos (by norm_num) hX (hsyl 0 le_rfl).1
    (fun t ht ↦ (hsyl t ht).2.1) (fun t ht ↦ (hsyl t ht).2.2)
  have hr : ((1 : ℝ) + 1 + 1) / min (1 : ℝ) (min 1 1) = 3 := by norm_num
  simpa only [hr, hhalf] using hmargin

/-- Non-vacuity trajectory witness for `coupledLorenz_sync_identity_of_ge` at `(α₁, α₂) = (13, 6)`
(`γ = 19 ≥ 18.2`), starting from `(0, 0, 119/6, 0, 0, 31/3)` outside the synchronization
manifold. -/
theorem coupledLorenz_sync_identity_witness :
    let X : ℝ → Fin 6 → ℝ := fun t ↦
      ![0, 0,
        (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) + (13 / 2 : ℝ) * Real.exp (-(65 / 3 : ℝ) * t),
        0, 0,
        (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) - 3 * Real.exp (-(65 / 3 : ℝ) * t)]
    X 0 2 ≠ X 0 5 ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt X (coupledLorenzField classicalSigma classicalRho classicalBeta 13 6 (X t))
          (Set.Ici 0) t) ∧
      (∀ t ≥ 0, X t 5 ∈ Set.Icc 0 48 ∧ |X t 4| ≤ 28) ∧
      (∀ t ≥ 0, diagLyapunov 1 1 1 (syncError (X t)) ≤
        diagLyapunov 1 1 1 (syncError (X 0)) * Real.exp (-(1 / 1000 : ℝ) * t)) ∧
      Tendsto (fun t ↦ syncError (X t)) atTop (nhds 0) := by
  intro X
  have hX0 : X 0 2 ≠ X 0 5 := by
    simp [X]
    norm_num
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (coupledLorenzField classicalSigma classicalRho classicalBeta 13 6 (X t))
        (Set.Ici 0) t := fun t _ ↦ by
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(8 / 3 : ℝ) * s))
        (-(8 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(8 / 3 : ℝ) * s) (-(8 / 3 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(8 / 3 : ℝ))
      simpa [mul_comm] using hlin.exp
    have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(65 / 3 : ℝ) * s))
        (-(65 / 3 : ℝ) * Real.exp (-(65 / 3 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(65 / 3 : ℝ) * s) (-(65 / 3 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(65 / 3 : ℝ))
      simpa [mul_comm] using hlin.exp
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · simpa [X] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · simpa [X] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · refine ((he1.const_mul (40 / 3 : ℝ)).add
        (he2.const_mul (13 / 2 : ℝ))).hasDerivWithinAt.congr_deriv ?_
      simp [X, classicalBeta_def]
      ring
    · simpa [X] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · simpa [X] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · refine ((he1.const_mul (40 / 3 : ℝ)).sub
        (he2.const_mul (3 : ℝ))).hasDerivWithinAt.congr_deriv ?_
      simp [X, classicalBeta_def]
      ring
  have hbox : ∀ t ≥ 0, X t 5 ∈ Set.Icc 0 48 ∧ |X t 4| ≤ 28 := fun t ht ↦ by
    have hE1_le : Real.exp (-(8 / 3 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hE2_pos : 0 < Real.exp (-(65 / 3 : ℝ) * t) := Real.exp_pos _
    have hE2_le_E1 : Real.exp (-(65 / 3 : ℝ) * t) ≤ Real.exp (-(8 / 3 : ℝ) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [X]
      change 0 ≤ (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) -
        3 * Real.exp (-(65 / 3 : ℝ) * t)
      nlinarith
    · simp only [X]
      change (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) -
        3 * Real.exp (-(65 / 3 : ℝ) * t) ≤ 48
      nlinarith
    · simp only [X, Matrix.cons_val_four]
      norm_num
  have hsync := coupledLorenz_sync_identity_of_ge (α₁ := 13) (α₂ := 6) (by norm_num) hderiv hbox
  exact ⟨hX0, hderiv, hbox, hsync.1, hsync.2.2.1⟩

end IdentityWeight

/-! ### 4. Weighted Complete Synchronization (`α₁ + α₂ > 15.1`) -/

section WeightedCompleteSync

/-- **Weighted quadratic Lyapunov coercivity**: for classical Lorenz parameters `(10, 28, 8 / 3)`,
diagonal weights `(p₁, p₂, p₃) = (1, 1/4, 1/4)`, coupling `15.1 ≤ γ`, and box bounds
`z₂ ∈ [0, 48]`, `|y₂| ≤ 28`, the symmetrized error quadratic form satisfies
`e ⬝ᵥ (P * Q) *ᵥ e ≤ -2 * diagLyapunov 1 (1 / 4) (1 / 4) e` uniformly in `x₁`. -/
theorem weightedLyapunov_quad_coercive {γ x₁ y₂ z₂ : ℝ} (hγ : 15.1 ≤ γ)
    (hz₂ : z₂ ∈ Set.Icc 0 48) (hy₂ : |y₂| ≤ 28) (e : Fin 3 → ℝ) :
    e ⬝ᵥ
      (diagMatrix3 1 (1 / 4) (1 / 4) *
        errorMatrix classicalSigma classicalRho classicalBeta γ x₁ y₂ z₂) *ᵥ e ≤
      -2 * diagLyapunov 1 (1 / 4) (1 / 4) e := by
  have hz_sq : (17 - z₂ / 4) ^ 2 ≤ 289 := by
    have h1 : 5 ≤ 17 - z₂ / 4 := by linarith [hz₂.1, hz₂.2]
    have h2 : 17 - z₂ / 4 ≤ 17 := by linarith [hz₂.1, hz₂.2]
    nlinarith
  have hy_sq : (y₂ / 4) ^ 2 ≤ 49 := by
    have h1 := abs_le.mp hy₂
    nlinarith
  have hquad :
      -(e ⬝ᵥ
        (diagMatrix3 1 (1 / 4) (1 / 4) *
          errorMatrix classicalSigma classicalRho classicalBeta γ x₁ y₂ z₂) *ᵥ e) -
        2 * diagLyapunov 1 (1 / 4) (1 / 4) e =
      (1 / (383 / 5 : ℝ)) * (38.3 * e 0 - (17 - z₂ / 4) * e 1) ^ 2 +
        (1 / (59 / 5 : ℝ)) * (5.9 * e 0 - (y₂ / 4) * e 2) ^ 2 +
        (γ - 13.1) * e 0 ^ 2 +
        (γ / 4 - (17 - z₂ / 4) ^ 2 / (383 / 5 : ℝ)) * e 1 ^ 2 +
        ((5 / 3 + γ) / 4 - (y₂ / 4) ^ 2 / (59 / 5 : ℝ)) * e 2 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three,
      diagMatrix3_def, diagLyapunov_def, classicalSigma_def, classicalRho_def, classicalBeta_def]
    ring
  have ht1 : 0 ≤ (1 / (383 / 5 : ℝ)) * (38.3 * e 0 - (17 - z₂ / 4) * e 1) ^ 2 := by positivity
  have ht2 : 0 ≤ (1 / (59 / 5 : ℝ)) * (5.9 * e 0 - (y₂ / 4) * e 2) ^ 2 := by positivity
  have ht3 : 0 ≤ (γ - 13.1) * e 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hc4 : 0 ≤ γ / 4 - (17 - z₂ / 4) ^ 2 / (383 / 5 : ℝ) := by linarith
  have ht4 : 0 ≤ (γ / 4 - (17 - z₂ / 4) ^ 2 / (383 / 5 : ℝ)) * e 1 ^ 2 :=
    mul_nonneg hc4 (sq_nonneg _)
  have hc5 : 0 ≤ (5 / 3 + γ) / 4 - (y₂ / 4) ^ 2 / (59 / 5 : ℝ) := by linarith
  have ht5 : 0 ≤ ((5 / 3 + γ) / 4 - (y₂ / 4) ^ 2 / (59 / 5 : ℝ)) * e 2 ^ 2 :=
    mul_nonneg hc5 (sq_nonneg _)
  linarith

/-- **Headline complete-synchronization theorem (`α₁ + α₂ > 15.1`)**: at classical Lorenz
parameters `(10, 28, 8 / 3)`, whenever `15.1 < α₁ + α₂` and a forward solution `X` on `[0, ∞)`
satisfies the attractor box bounds `X t 5 ∈ [0, 48]` and `|X t 4| ≤ 28`, the weighted Lyapunov
function `diagLyapunov 1 (1 / 4) (1 / 4) (syncError (X t))` decays at rate `exp(-2 t)`, the
error norm decays as `‖syncError (X t)‖ ≤ √6 * ‖syncError (X 0)‖ * exp(-t)`, and all three
coordinate differences converge to `0`. -/
theorem coupledLorenz_complete_sync {α₁ α₂ : ℝ} (hγ : 15.1 < α₁ + α₂)
    {X : ℝ → Fin 6 → ℝ}
    (hX : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (coupledLorenzField classicalSigma classicalRho classicalBeta α₁ α₂ (X t))
        (Set.Ici 0) t)
    (hbox : ∀ t ≥ 0, X t 5 ∈ Set.Icc 0 48 ∧ |X t 4| ≤ 28) :
    (∀ t ≥ 0, diagLyapunov 1 (1 / 4) (1 / 4) (syncError (X t)) ≤
        diagLyapunov 1 (1 / 4) (1 / 4) (syncError (X 0)) * Real.exp (-2 * t)) ∧
      (∀ t ≥ 0, ‖syncError (X t)‖ ≤ Real.sqrt 6 * ‖syncError (X 0)‖ * Real.exp (-t)) ∧
      Tendsto (fun t ↦ syncError (X t)) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 0 - X t 3|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 1 - X t 4|) atTop (nhds 0) ∧
      Tendsto (fun t ↦ |X t 2 - X t 5|) atTop (nhds 0) := by
  have hmain := coupledLorenz_sync_of_diag_uniform_coercive (σ := classicalSigma)
    (ρ := classicalRho) (β := classicalBeta) (α₁ := α₁) (α₂ := α₂)
    (p₁ := 1) (p₂ := 1 / 4) (p₃ := 1 / 4) (κ := 2)
    one_pos (by norm_num) (by norm_num) (by norm_num) hX fun t ht ↦
      weightedLyapunov_quad_coercive hγ.le (hbox t ht).1 (hbox t ht).2 (syncError (X t))
  have hr : ((1 : ℝ) + 1 / 4 + 1 / 4) / min (1 : ℝ) (min (1 / 4) (1 / 4)) = 6 := by norm_num
  have hhalf : (2 : ℝ) / 2 = 1 := by norm_num
  simpa only [hr, hhalf, neg_mul, one_mul] using hmain

/-! ### 5. Non-Vacuity Trajectory Witness for `α₁ = 12`, `α₂ = 6` -/

/-- Exact analytical solution trajectory on the `z₁`–`z₂` invariant subspace at classical Lorenz
parameters with coupling `(α₁, α₂) = (12, 6)`, starting from `(0, 0, 20, 0, 0, 10)`. -/
noncomputable def section5WitnessTrajectory (t : ℝ) : Fin 6 → ℝ :=
  ![0, 0,
    (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) + (20 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t),
    0, 0,
    (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) - (10 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t)]

/-- Definitional unfolding of `section5WitnessTrajectory`. -/
theorem section5WitnessTrajectory_def (t : ℝ) :
    section5WitnessTrajectory t =
      ![0, 0,
        (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) + (20 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t),
        0, 0,
        (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) -
          (10 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t)] :=
  rfl

/-- **Non-vacuity trajectory witness (`α₁ = 12, α₂ = 6`)**: `section5WitnessTrajectory` starts
outside the synchronization manifold at `(0, 0, 20, 0, 0, 10)`, solves the classical coupled 6D
Lorenz ODE for `(α₁, α₂) = (12, 6)` (`α₁ + α₂ = 18 > 15.1`), stays in the attractor box
`z₂ ∈ [0, 48]`, `|y₂| ≤ 28`, and therefore satisfies all conclusions of
`coupledLorenz_complete_sync`. -/
theorem coupledLorenz_sync_witness_section5 :
    section5WitnessTrajectory 0 = ![0, 0, 20, 0, 0, 10] ∧
      section5WitnessTrajectory 0 2 ≠ section5WitnessTrajectory 0 5 ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt section5WitnessTrajectory
          (coupledLorenzField classicalSigma classicalRho classicalBeta 12 6
            (section5WitnessTrajectory t))
          (Set.Ici 0) t) ∧
      (∀ t ≥ 0, section5WitnessTrajectory t 5 ∈ Set.Icc 0 48 ∧
        |section5WitnessTrajectory t 4| ≤ 28) ∧
      ((∀ t ≥ 0, diagLyapunov 1 (1 / 4) (1 / 4) (syncError (section5WitnessTrajectory t)) ≤
          diagLyapunov 1 (1 / 4) (1 / 4) (syncError (section5WitnessTrajectory 0)) *
            Real.exp (-2 * t)) ∧
        (∀ t ≥ 0, ‖syncError (section5WitnessTrajectory t)‖ ≤
          Real.sqrt 6 * ‖syncError (section5WitnessTrajectory 0)‖ * Real.exp (-t)) ∧
        Tendsto (fun t ↦ syncError (section5WitnessTrajectory t)) atTop (nhds 0) ∧
        Tendsto (fun t ↦ |section5WitnessTrajectory t 0 - section5WitnessTrajectory t 3|)
          atTop (nhds 0) ∧
        Tendsto (fun t ↦ |section5WitnessTrajectory t 1 - section5WitnessTrajectory t 4|)
          atTop (nhds 0) ∧
        Tendsto (fun t ↦ |section5WitnessTrajectory t 2 - section5WitnessTrajectory t 5|)
          atTop (nhds 0)) := by
  have h0 : section5WitnessTrajectory 0 = ![0, 0, 20, 0, 0, 10] := by
    ext i
    fin_cases i <;> simp [section5WitnessTrajectory_def] <;> norm_num
  have h0ne : section5WitnessTrajectory 0 2 ≠ section5WitnessTrajectory 0 5 := by
    rw [h0]
    norm_num
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt section5WitnessTrajectory
        (coupledLorenzField classicalSigma classicalRho classicalBeta 12 6
          (section5WitnessTrajectory t))
        (Set.Ici 0) t := fun t _ ↦ by
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(8 / 3 : ℝ) * s))
        (-(8 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(8 / 3 : ℝ) * s) (-(8 / 3 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(8 / 3 : ℝ))
      simpa [mul_comm] using hlin.exp
    have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(62 / 3 : ℝ) * s))
        (-(62 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(62 / 3 : ℝ) * s) (-(62 / 3 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(62 / 3 : ℝ))
      simpa [mul_comm] using hlin.exp
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · simpa [section5WitnessTrajectory_def] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · simpa [section5WitnessTrajectory_def] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · refine ((he1.const_mul (40 / 3 : ℝ)).add
        (he2.const_mul (20 / 3 : ℝ))).hasDerivWithinAt.congr_deriv ?_
      simp [section5WitnessTrajectory_def, classicalBeta_def]
      ring
    · simpa [section5WitnessTrajectory_def] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · simpa [section5WitnessTrajectory_def] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
    · refine ((he1.const_mul (40 / 3 : ℝ)).sub
        (he2.const_mul (10 / 3 : ℝ))).hasDerivWithinAt.congr_deriv ?_
      simp [section5WitnessTrajectory_def, classicalBeta_def]
      ring
  have hbox : ∀ t ≥ 0, section5WitnessTrajectory t 5 ∈ Set.Icc 0 48 ∧
      |section5WitnessTrajectory t 4| ≤ 28 := fun t ht ↦ by
    have hE1_le : Real.exp (-(8 / 3 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hE2_pos : 0 < Real.exp (-(62 / 3 : ℝ) * t) := Real.exp_pos _
    have hE2_le_E1 : Real.exp (-(62 / 3 : ℝ) * t) ≤ Real.exp (-(8 / 3 : ℝ) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [section5WitnessTrajectory_def]
      change 0 ≤ (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) -
        (10 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t)
      nlinarith
    · simp only [section5WitnessTrajectory_def]
      change (40 / 3 : ℝ) * Real.exp (-(8 / 3 : ℝ) * t) -
        (10 / 3 : ℝ) * Real.exp (-(62 / 3 : ℝ) * t) ≤ 48
      nlinarith
    · simp only [section5WitnessTrajectory_def, Matrix.cons_val_four]
      norm_num
  exact ⟨h0, h0ne, hderiv, hbox,
    coupledLorenz_complete_sync (α₁ := 12) (α₂ := 6) (by norm_num) hderiv hbox⟩

end WeightedCompleteSync

end Papers.arxiv_2609_23276
