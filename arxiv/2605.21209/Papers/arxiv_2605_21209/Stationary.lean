module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21209.StationaryDefs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Sensitivity Analysis of Stochastic Fluid Models: Stationary Quantities (Section 3)

Complete formalization of Section 3 (`\label{sec:StaQua}`, `L664-1858`) of `arXiv:2605.21209`
(`sens_sfms_2024_v32.tex`):

* **Theorem 3** (`L766-1445`, proof `L1446-1730`):
  - Parametric derivative of the density right factor `W_π(θ) = [C_+(θ)⁻¹ | Ψ(θ) |C_-(θ)|⁻¹]`.
  - Parametric derivatives of the normalizing denominator `D(θ)` and normalizing constant
    `α(θ) = D(θ)⁻¹` (`\label{alpha}`, repaired with the true outer factor `-α(θ)^2`).
  - Parametric derivative of the boundary probability vector `[p_-(θ) | p_0(θ)]`.
  - Differentiated characterizing equations and uniqueness for `∂_θ ξ(θ)` (`\label{ksi1}`–
    `\label{ksi2}`).
  - Differentiation–Laplace interchange `∫₀^∞ e^{-vx} ∂_θ π(x; θ) dx = ∂_θ L_π(v; θ)` and
    explicit expanded formulas for `L_{∂π}(v; θ)_{±}` (repaired with `(v I - K(θ))⁻¹`) and
    `L_{∂π}(v; θ)_0`.
* **Corollary 1** (`L1733-1858`):
  - Direct parametric derivatives `∂_θ [π_+(x; θ) | π_-(x; θ)]` and `∂_θ π_0(x; θ)` for `x > 0`.
  - Repaired Laplace transform of `∂_θ exp(x K(θ))` equal to
    `(K(θ) - v I)⁻¹ ∂_θ K(θ) (I ⊗ (K(θ) - v I)⁻¹)`.
* **Concrete two-phase witness** (`twoPhaseGen a b`, `0 < b < a`): verifies non-vacuity of all
  Theorem 3 and Corollary 1 hypotheses and computes explicit closed forms.

## Main declarations

* `isParamDiffAt_stationaryDensityFactor`, `stationaryDensityFactor_paramDeriv`.
* `isParamDiffAt_stationaryAlphaDenom`, `stationaryAlphaDenom_paramDeriv`,
  `isParamDiffAt_stationaryAlphaMat`, `stationaryAlphaMat_paramDeriv`,
  `stationaryAlpha_hasDerivAt`.
* `isParamDiffAt_stationaryBoundaryProb`, `stationaryBoundaryProb_paramDeriv`.
* `stationaryXi_paramDeriv_eq`, `stationaryXi_paramDeriv_mul_ones`,
  `stationaryXi_paramDeriv_unique`.
* `stationaryLaplaceActive_paramDeriv_eq_integral`,
  `stationaryLaplaceZero_paramDeriv_eq_integral`,
  `stationaryLaplaceActive_paramDeriv`, `stationaryLaplaceZero_paramDeriv`.
* `stationaryDensityActive_paramDeriv`, `stationaryDensityZero_paramDeriv`,
  `stationaryExpK_laplace_deriv`.
* `twoPhase_stationaryAlpha`, `twoPhase_stationaryBoundaryProb`, `twoPhase_stationaryDensityPos`,
  `twoPhase_boundaryProb_paramDeriv`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 3 (`L664-1858`): Theorem 3 and Corollary 1.

## Formalization Notes

1. In `L803-899`, `L948-955`, `L1526-1528`, and Corollary 1 `L1855`, the source omits `v I` and
   writes `(-K(θ))⁻¹` (or `K(θ)⁻¹`) instead of `(v I - K(θ))⁻¹ = -(K(θ) - v I)⁻¹`. We prove the
   mathematically true formulas with `v • 1 - K(θ)` (and `(K(θ) - v • 1)⁻¹`).
2. In `L1123-1335`, the source writes `∂_θ α(θ)` as a sum of three terms each raised to `^{-1}`
   instead of `-α(θ)^2 • ∂_θ D(θ)`. We prove both `-α(θ)^2 • ∂_θ D(θ)` and the exact 3-part
   product-rule expansion of `∂_θ D(θ)`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Parametric Derivative of `W_π(θ) = [C_+(θ)⁻¹ | Ψ(θ) |C_-(θ)|⁻¹]` -/

section DensityFactorDeriv

variable {ι Spos Sneg : Type*} [DecidableEq ι] [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg]

/-- Parametric differentiability of `W_π(θ) = [C_+(θ)⁻¹ | Ψ(θ) |C_-(θ)|⁻¹]`. -/
theorem isParamDiffAt_stationaryDensityFactor
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {θ : ι → ℝ}
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hΨ : IsParamDiffAt Ψ θ) :
    IsParamDiffAt (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ := by
  have heq : (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) =
      fun θ' ↦ Matrix.fromCols (fluidCPos (cPos θ'))⁻¹ (Ψ θ' * (fluidAbsCNeg (cNeg θ'))⁻¹) := by
    funext θ'; exact stationaryDensityFactor_def (cPos θ') (cNeg θ') (Ψ θ')
  rw [heq]
  exact ((hcPos.inv (isUnit_fluidCPos hpos)).hasParamDerivAt.fromCols
    (hΨ.mul (hcNeg.inv (isUnit_fluidAbsCNeg hneg))).hasParamDerivAt).isParamDiffAt

/-- Parametric derivative of `W_π(θ) = [C_+(θ)⁻¹ | Ψ(θ) |C_-(θ)|⁻¹]` (`L880-895`). -/
theorem stationaryDensityFactor_paramDeriv [Fintype ι]
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {θ : ι → ℝ}
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hΨ : IsParamDiffAt Ψ θ) :
    paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ =
      Matrix.reindex (Equiv.refl Spos) (colBlockShuffle ι Spos Sneg)
        (Matrix.fromCols
          (paramDeriv (fun θ' ↦ (fluidCPos (cPos θ'))⁻¹) θ)
          (paramDeriv Ψ θ * ((1 : Matrix ι ι ℝ) ⊗ₖ (fluidAbsCNeg (cNeg θ))⁻¹) +
            Ψ θ * paramDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg θ'))⁻¹) θ)) := by
  have heq : (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) =
      fun θ' ↦ Matrix.fromCols (fluidCPos (cPos θ'))⁻¹ (Ψ θ' * (fluidAbsCNeg (cNeg θ'))⁻¹) := by
    funext θ'; exact stationaryDensityFactor_def (cPos θ') (cNeg θ') (Ψ θ')
  have hinvPos := hcPos.inv (isUnit_fluidCPos hpos)
  have hinvNeg := hcNeg.inv (isUnit_fluidAbsCNeg hneg)
  rw [heq, paramDeriv_fromCols hinvPos (hΨ.mul hinvNeg), paramDeriv_mul hΨ hinvNeg]

end DensityFactorDeriv

/-! ### 2. Parametric Derivatives of `D(θ)` and Normalizing Constant `α(θ)` -/

section AlphaDeriv

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Derivative of `(-A(θ))⁻¹` (`L948-955`, `L976-985`, `L1337-1361`):
`∂_θ ((-A(θ))⁻¹) = (-A(θ))⁻¹ (∂_θ A(θ)) (I ⊗ (-A(θ))⁻¹)`. -/
theorem paramDeriv_neg_inv [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n ℝ} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) (hu : IsUnit (-A θ)) :
    paramDeriv (fun θ' ↦ (-A θ')⁻¹) θ =
      (-A θ)⁻¹ * paramDeriv A θ * ((1 : Matrix ι ι ℝ) ⊗ₖ (-A θ)⁻¹) := by
  have h := paramDeriv_inv_smul_one_sub (0 : ℝ) hA (by simpa only [zero_smul, zero_sub] using hu)
  simpa only [zero_smul, zero_sub] using h

omit [Fintype Spos] [DecidableEq Spos] in
/-- Parametric differentiability of `[ξ(θ) | 0] (-T_{⊖⊖}(θ))⁻¹`. -/
theorem isParamDiffAt_stationaryNonposMassVec
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hξ : IsParamDiffAt ξ θ) :
    IsParamDiffAt (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) θ := by
  have heq : (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) =
      fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ') * (-sfmBlockThetaTheta (T θ'))⁻¹ := by
    funext θ'; exact stationaryNonposMassVec_def (T θ') (ξ θ')
  rw [heq]
  exact (isParamDiffAt_sfmZeroPad hξ).mul ((isParamDiffAt_sfmBlockThetaTheta hT).neg.inv hTT)

omit [Fintype Spos] [DecidableEq Spos] in
/-- Parametric derivative of `[ξ(θ) | 0] (-T_{⊖⊖}(θ))⁻¹` (`L1133-1165`). -/
theorem stationaryNonposMassVec_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hξ : IsParamDiffAt ξ θ) :
    paramDeriv (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) θ *
          ((1 : Matrix ι ι ℝ) ⊗ₖ (-sfmBlockThetaTheta (T θ))⁻¹) +
        sfmZeroPad (Szero := Szero) (ξ θ) *
          paramDeriv (fun θ' ↦ (-sfmBlockThetaTheta (T θ'))⁻¹) θ := by
  have heq : (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) =
      fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ') * (-sfmBlockThetaTheta (T θ'))⁻¹ := by
    funext θ'; exact stationaryNonposMassVec_def (T θ') (ξ θ')
  rw [heq, paramDeriv_mul (isParamDiffAt_sfmZeroPad hξ)
    ((isParamDiffAt_sfmBlockThetaTheta hT).neg.inv hTT)]

omit [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg] in
/-- Parametric differentiability of `1 + T_{±0}(θ) (-T_{00}(θ))⁻¹ 1`. -/
theorem isParamDiffAt_stationaryZeroReturnVec
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (h00 : IsUnit (-sfmBlock00 (T θ))) :
    IsParamDiffAt (fun θ' ↦ stationaryZeroReturnVec (T θ')) θ := by
  have heq : (fun θ' ↦ stationaryZeroReturnVec (T θ')) =
      fun θ' ↦ sfmOnesCol (Spos ⊕ Sneg) ℝ +
        sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹ * sfmOnesCol Szero ℝ := by
    funext θ'; exact stationaryZeroReturnVec_def (T θ')
  rw [heq]
  exact (isParamDiffAt_sfmOnesCol θ).add
    (((isParamDiffAt_sfmBlockPosNegZero hT).mul
      ((isParamDiffAt_sfmBlock00 hT).neg.inv h00)).mul (isParamDiffAt_sfmOnesCol θ))

omit [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg] in
/-- Parametric derivative of `1 + T_{±0}(θ) (-T_{00}(θ))⁻¹ 1` (`L1312-1330`). -/
theorem stationaryZeroReturnVec_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (h00 : IsUnit (-sfmBlock00 (T θ))) :
    paramDeriv (fun θ' ↦ stationaryZeroReturnVec (T θ')) θ =
      paramDeriv (fun θ' ↦ sfmBlockPosNegZero (T θ')) θ *
          ((1 : Matrix ι ι ℝ) ⊗ₖ ((-sfmBlock00 (T θ))⁻¹ * sfmOnesCol Szero ℝ)) +
        sfmBlockPosNegZero (T θ) * paramDeriv (fun θ' ↦ (-sfmBlock00 (T θ'))⁻¹) θ *
          ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Szero ℝ) := by
  have heq : (fun θ' ↦ stationaryZeroReturnVec (T θ')) =
      fun θ' ↦ sfmOnesCol (Spos ⊕ Sneg) ℝ +
        sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹ * sfmOnesCol Szero ℝ := by
    funext θ'; exact stationaryZeroReturnVec_def (T θ')
  have h00inv := (isParamDiffAt_sfmBlock00 hT).neg.inv h00
  rw [heq, paramDeriv_add (isParamDiffAt_sfmOnesCol θ)
      (((isParamDiffAt_sfmBlockPosNegZero hT).mul h00inv).mul (isParamDiffAt_sfmOnesCol θ)),
    paramDeriv_sfmOnesCol, zero_add,
    matrixTripleProductDeriv (isParamDiffAt_sfmBlockPosNegZero hT) h00inv
      (isParamDiffAt_sfmOnesCol θ),
    paramDeriv_sfmOnesCol, Matrix.mul_zero, add_zero]

/-- Parametric differentiability of
`1 + T_{⊖+}(θ) (-K(θ))⁻¹ W_π(θ) (1 + T_{±0}(θ) (-T_{00}(θ))⁻¹ 1)`. -/
theorem isParamDiffAt_stationaryNonposReturnVec
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) :
    IsParamDiffAt (fun θ' ↦
      stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ')) θ := by
  have heq : (fun θ' ↦
      stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ')) =
      fun θ' ↦ sfmOnesCol (Sneg ⊕ Szero) ℝ +
        (sfmBlockThetaPos (T θ') * (-K θ')⁻¹) *
          (stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') *
            stationaryZeroReturnVec (T θ')) := by
    funext θ'
    rw [stationaryNonposReturnVec_def]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact (isParamDiffAt_sfmOnesCol θ).add
    (((isParamDiffAt_sfmBlockThetaPos hT).mul (hK.neg.inv hKinv)).mul
      ((isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ).mul
        (isParamDiffAt_stationaryZeroReturnVec hT h00)))

/-- Parametric derivative of `1 + T_{⊖+}(θ) (-K(θ))⁻¹ W_π(θ) (1 + T_{±0}(θ) (-T_{00}(θ))⁻¹ 1)`
(`L1209-1242`, `L1265-1331`). -/
theorem stationaryNonposReturnVec_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) :
    paramDeriv (fun θ' ↦
        stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ')) θ =
      (paramDeriv (fun θ' ↦ sfmBlockThetaPos (T θ')) θ * ((1 : Matrix ι ι ℝ) ⊗ₖ (-K θ)⁻¹) +
          sfmBlockThetaPos (T θ) * paramDeriv (fun θ' ↦ (-K θ')⁻¹) θ) *
        ((1 : Matrix ι ι ℝ) ⊗ₖ
          (stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ) * stationaryZeroReturnVec (T θ))) +
      (sfmBlockThetaPos (T θ) * (-K θ)⁻¹) *
        (paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ stationaryZeroReturnVec (T θ)) +
          stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ) *
            paramDeriv (fun θ' ↦ stationaryZeroReturnVec (T θ')) θ) := by
  have heq : (fun θ' ↦
      stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ')) =
      fun θ' ↦ sfmOnesCol (Sneg ⊕ Szero) ℝ +
        (sfmBlockThetaPos (T θ') * (-K θ')⁻¹) *
          (stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') *
            stationaryZeroReturnVec (T θ')) := by
    funext θ'
    rw [stationaryNonposReturnVec_def]
    simp only [Matrix.mul_assoc]
  have h1 := (isParamDiffAt_sfmBlockThetaPos hT).mul (hK.neg.inv hKinv)
  have hW := isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ
  have hZ := isParamDiffAt_stationaryZeroReturnVec hT h00
  rw [heq, paramDeriv_add (isParamDiffAt_sfmOnesCol θ) (h1.mul (hW.mul hZ)),
    paramDeriv_sfmOnesCol, zero_add, paramDeriv_mul h1 (hW.mul hZ),
    paramDeriv_mul (isParamDiffAt_sfmBlockThetaPos hT) (hK.neg.inv hKinv),
    paramDeriv_mul hW hZ]

/-- Parametric differentiability of the `1 × 1` normalizing denominator `D(θ)`. -/
theorem isParamDiffAt_stationaryAlphaDenom
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ) :
    IsParamDiffAt (fun θ' ↦
      stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
  have heq : (fun θ' ↦
      stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ') *
        stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') := by
    funext θ'; exact stationaryAlphaDenom_def (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  rw [heq]
  exact (isParamDiffAt_stationaryNonposMassVec hT hTT hξ).mul
    (isParamDiffAt_stationaryNonposReturnVec hT hcPos hpos hcNeg hneg h00 hΨ hK hKinv)

/-- Parametric derivative of the normalizing denominator `D(θ)` (`L1130-1332`), whose expansion via
`stationaryNonposMassVec_paramDeriv`, `stationaryNonposReturnVec_paramDeriv`,
`stationaryDensityFactor_paramDeriv`, and `stationaryZeroReturnVec_paramDeriv` yields the three-part
product-rule sum. -/
theorem stationaryAlphaDenom_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ) :
    paramDeriv (fun θ' ↦
        stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ')) θ *
          ((1 : Matrix ι ι ℝ) ⊗ₖ
            stationaryNonposReturnVec (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ)) +
        stationaryNonposMassVec (T θ) (ξ θ) *
          paramDeriv (fun θ' ↦
            stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ')) θ := by
  have heq : (fun θ' ↦
      stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryNonposMassVec (T θ') (ξ θ') *
        stationaryNonposReturnVec (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') := by
    funext θ'; exact stationaryAlphaDenom_def (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  rw [heq, paramDeriv_mul (isParamDiffAt_stationaryNonposMassVec hT hTT hξ)
    (isParamDiffAt_stationaryNonposReturnVec hT hcPos hpos hcNeg hneg h00 hΨ hK hKinv)]

/-- Parametric differentiability of `stationaryAlphaMat` (`α(θ) = D(θ)⁻¹`). -/
theorem isParamDiffAt_stationaryAlphaMat
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) :
    IsParamDiffAt (fun θ' ↦
      stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
  have heq : (fun θ' ↦
      stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ (stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ'))⁻¹ := by
    funext θ'; exact stationaryAlphaMat_def (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  rw [heq]
  exact (isParamDiffAt_stationaryAlphaDenom hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ).inv
    ((stationaryAlphaDenom_isUnit (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ)).mpr hD)

/-- Repaired Theorem 3 derivative of `α(θ) = D(θ)⁻¹` (`\label{alpha}`, `L1119-1335`):
`∂_θ α(θ) = -α(θ)^2 • ∂_θ D(θ)`. -/
theorem stationaryAlphaMat_paramDeriv [Finite ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) :
    paramDeriv (fun θ' ↦
        stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      -(stationaryAlpha (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) ^ 2) •
        paramDeriv (fun θ' ↦
          stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
  let : Fintype ι := Fintype.ofFinite ι
  have heq : (fun θ' ↦
      stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ (stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ'))⁻¹ := by
    funext θ'; exact stationaryAlphaMat_def (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  have hDiff := isParamDiffAt_stationaryAlphaDenom hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ
  have hu := (stationaryAlphaDenom_isUnit (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ)).mpr hD
  rw [heq, paramDeriv_inv hDiff hu]
  ext ⟨⟩ ⟨k, ⟨⟩⟩
  rw [mul_one_kronecker_right_apply, stationaryAlpha_eq_inv]
  simp [Matrix.mul_apply, sq]
  ring

/-- Scalar coordinate derivative `∂_{θ_k} α(θ) = -α(θ)^2 * ∂_{θ_k} D(θ)`. -/
theorem stationaryAlpha_hasDerivAt [Finite ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) (k : ι) :
    HasDerivAt (fun t : ℝ ↦
        stationaryAlpha (T (Function.update θ k t)) (cPos (Function.update θ k t))
          (cNeg (Function.update θ k t)) (Ψ (Function.update θ k t))
          (K (Function.update θ k t)) (ξ (Function.update θ k t)))
      (-(stationaryAlpha (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) ^ 2) *
        paramDeriv (fun θ' ↦
          stationaryAlphaDenom (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ () (k, ()))
      (θ k) := by
  let : Fintype ι := Fintype.ofFinite ι
  have h : HasDerivAt (fun t : ℝ ↦
      stationaryAlphaMat (T (Function.update θ k t)) (cPos (Function.update θ k t))
        (cNeg (Function.update θ k t)) (Ψ (Function.update θ k t))
        (K (Function.update θ k t)) (ξ (Function.update θ k t)) () ())
      (paramDeriv (fun θ' ↦
        stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ () (k, ()))
      (θ k) := by
    rw [paramDeriv_apply]
    exact (isParamDiffAt_stationaryAlphaMat hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD
      k () ()).hasDerivAt
  rw [stationaryAlphaMat_paramDeriv hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD] at h
  simpa only [stationaryAlpha_def, Matrix.smul_apply, smul_eq_mul] using h

end AlphaDeriv

/-! ### 3. Parametric Derivative of Boundary Probability `[p_-(θ) | p_0(θ)]` -/

section BoundaryProbDeriv

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Parametric differentiability of `p(θ) = [p_-(θ) | p_0(θ)]`. -/
theorem isParamDiffAt_stationaryBoundaryProb
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) :
    IsParamDiffAt (fun θ' ↦
      stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
  have heq : (fun θ' ↦
      stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
        stationaryNonposMassVec (T θ') (ξ θ') := by
    funext θ'; exact stationaryBoundaryProb_eq_mul (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  rw [heq]
  exact (isParamDiffAt_stationaryAlphaMat hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD).mul
    (isParamDiffAt_stationaryNonposMassVec hT hTT hξ)

/-- Theorem 3 derivative of `[p_-(θ) | p_0(θ)]` (`\label{mass}`, `L992-1055`). -/
theorem stationaryBoundaryProb_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) :
    paramDeriv (fun θ' ↦
        stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦
          stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ stationaryNonposMassVec (T θ) (ξ θ)) +
      stationaryAlpha (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) •
        (paramDeriv (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ (-sfmBlockThetaTheta (T θ))⁻¹) +
          sfmZeroPad (Szero := Szero) (ξ θ) *
            paramDeriv (fun θ' ↦ (-sfmBlockThetaTheta (T θ'))⁻¹) θ) := by
  have heq : (fun θ' ↦
      stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryAlphaMat (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
        stationaryNonposMassVec (T θ') (ξ θ') := by
    funext θ'; exact stationaryBoundaryProb_eq_mul (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  have hA := isParamDiffAt_stationaryAlphaMat hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD
  have hM := isParamDiffAt_stationaryNonposMassVec hT hTT hξ
  rw [heq, paramDeriv_mul hA hM, stationaryNonposMassVec_paramDeriv hT hTT hξ]
  congr 1
  ext ⟨⟩ ⟨k, a⟩
  simp [Matrix.mul_apply]

end BoundaryProbDeriv

/-! ### 4. Differentiated Equations and Uniqueness for `∂_θ ξ(θ)` (`\label{ksi1}`–`\label{ksi2}`) -/

section XiDeriv

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Parametric derivative of the gain matrix `M_ξ(θ) = [I_- | 0] (-T_{⊖⊖}(θ))⁻¹ T_{⊖+}(θ) Ψ(θ)`. -/
theorem stationaryGainMatrix_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hΨ : IsParamDiffAt Ψ θ) :
    paramDeriv (fun θ' ↦ stationaryGainMatrix (T θ') (Ψ θ')) θ =
      sfmZeroRowSelector Sneg Szero ℝ *
        (paramDeriv (fun θ' ↦ (-sfmBlockThetaTheta (T θ'))⁻¹) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ (sfmBlockThetaPos (T θ) * Ψ θ)) +
          (-sfmBlockThetaTheta (T θ))⁻¹ * paramDeriv (fun θ' ↦ sfmBlockThetaPos (T θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ Ψ θ) +
          (-sfmBlockThetaTheta (T θ))⁻¹ * sfmBlockThetaPos (T θ) * paramDeriv Ψ θ) := by
  have heq : (fun θ' ↦ stationaryGainMatrix (T θ') (Ψ θ')) =
      fun θ' ↦ sfmZeroRowSelector Sneg Szero ℝ *
        ((-sfmBlockThetaTheta (T θ'))⁻¹ * sfmBlockThetaPos (T θ') * Ψ θ') := by
    funext θ'; rw [stationaryGainMatrix_def]; simp only [Matrix.mul_assoc]
  have hTTinv := (isParamDiffAt_sfmBlockThetaTheta hT).neg.inv hTT
  have hTP := isParamDiffAt_sfmBlockThetaPos hT
  rw [heq, paramDeriv_mul (isParamDiffAt_const _ θ) ((hTTinv.mul hTP).mul hΨ), paramDeriv_const,
    Matrix.zero_mul, zero_add, matrixTripleProductDeriv hTTinv hTP hΨ]

/-- Theorem 3 differentiated fixed-point equation for `∂_θ ξ(θ)` (`L1365-1439`). -/
theorem stationaryXi_paramDeriv_eq [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hΨ : IsParamDiffAt Ψ θ) (hξ : IsParamDiffAt ξ θ)
    (hfix : ∀ᶠ θ' in 𝓝 θ,
      sfmZeroPad (Szero := Szero) (ξ θ') * (-sfmBlockThetaTheta (T θ'))⁻¹ *
        sfmBlockThetaPos (T θ') * Ψ θ' = ξ θ') :
    paramDeriv ξ θ =
      paramDeriv ξ θ * ((1 : Matrix ι ι ℝ) ⊗ₖ stationaryGainMatrix (T θ) (Ψ θ)) +
        ξ θ * paramDeriv (fun θ' ↦ stationaryGainMatrix (T θ') (Ψ θ')) θ := by
  have hfix' : ∀ᶠ θ' in 𝓝 θ, ξ θ' * stationaryGainMatrix (T θ') (Ψ θ') = ξ θ' := by
    filter_upwards [hfix] with θ' hθ'
    rwa [← sfmZeroPad_mul_neg_inv_mul_thetaPos_mul]
  have hM : IsParamDiffAt (fun θ' ↦ stationaryGainMatrix (T θ') (Ψ θ')) θ := by
    have heq : (fun θ' ↦ stationaryGainMatrix (T θ') (Ψ θ')) =
        fun θ' ↦ sfmZeroRowSelector Sneg Szero ℝ *
          (-sfmBlockThetaTheta (T θ'))⁻¹ * sfmBlockThetaPos (T θ') * Ψ θ' := by
      funext θ'; exact stationaryGainMatrix_def (T θ') (Ψ θ')
    rw [heq]
    exact (((isParamDiffAt_const _ θ).mul ((isParamDiffAt_sfmBlockThetaTheta hT).neg.inv hTT)).mul
      (isParamDiffAt_sfmBlockThetaPos hT)).mul hΨ
  calc paramDeriv ξ θ
      = paramDeriv (fun θ' ↦ ξ θ' * stationaryGainMatrix (T θ') (Ψ θ')) θ :=
        (paramDeriv_congr_of_eventuallyEq hfix').symm
    _ = paramDeriv ξ θ * ((1 : Matrix ι ι ℝ) ⊗ₖ stationaryGainMatrix (T θ) (Ψ θ)) +
          ξ θ * paramDeriv (fun θ' ↦ stationaryGainMatrix (T θ') (Ψ θ')) θ :=
        paramDeriv_mul hξ hM

omit [DecidableEq Sneg] in
/-- Theorem 3 differentiated normalization `(∂_θ ξ(θ)) 1 = 0` (`L1441-1444`). -/
theorem stationaryXi_paramDeriv_mul_ones [Fintype ι]
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ} (hξ : IsParamDiffAt ξ θ)
    (hsum : ∀ᶠ θ' in 𝓝 θ, ξ θ' * sfmOnesCol Sneg ℝ = 1) :
    paramDeriv ξ θ * ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Sneg ℝ) = 0 := by
  have h0 := paramDeriv_congr_of_eventuallyEq hsum
  rw [paramDeriv_mul hξ (isParamDiffAt_sfmOnesCol θ), paramDeriv_sfmOnesCol, Matrix.mul_zero,
    add_zero, paramDeriv_const] at h0
  exact h0

/-- Uniqueness of the linear system (`L1364-1444`) determining `∂_θ ξ(θ)` whenever
`1 - M_ξ(θ) + 1 c` is invertible for some row vector `c` (e.g. `c = ξ(θ)` for irreducible `M_ξ`). -/
theorem stationaryXi_paramDeriv_unique [Fintype ι]
    (M : Matrix Sneg Sneg ℝ) (R : Matrix Unit (ι × Sneg) ℝ) (c : Matrix Unit Sneg ℝ)
    (hu : IsUnit ((1 : Matrix Sneg Sneg ℝ) - M + sfmOnesCol Sneg ℝ * c))
    {X₁ X₂ : Matrix Unit (ι × Sneg) ℝ}
    (h1a : X₁ = X₁ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) + R)
    (h1b : X₁ * ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Sneg ℝ) = 0)
    (h2a : X₂ = X₂ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) + R)
    (h2b : X₂ * ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Sneg ℝ) = 0) :
    X₁ = X₂ := by
  let Δ : Matrix Unit (ι × Sneg) ℝ := X₁ - X₂
  have hΔM : Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) = Δ := by
    calc Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ M)
        = X₁ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) - X₂ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) := Matrix.sub_mul _ _ _
      _ = (X₁ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) + R) - (X₂ * ((1 : Matrix ι ι ℝ) ⊗ₖ M) + R) :=
          (add_sub_add_right_eq_sub _ _ R).symm
      _ = Δ := by rw [← h1a, ← h2a]
  have hΔc : Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ (sfmOnesCol Sneg ℝ * c)) = 0 := by
    calc Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ (sfmOnesCol Sneg ℝ * c))
        = (Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Sneg ℝ)) * ((1 : Matrix ι ι ℝ) ⊗ₖ c) := by
          rw [mul_one_kronecker_assoc_right]
      _ = ((X₁ * ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Sneg ℝ) -
            X₂ * ((1 : Matrix ι ι ℝ) ⊗ₖ sfmOnesCol Sneg ℝ))) * ((1 : Matrix ι ι ℝ) ⊗ₖ c) := by
          rw [Matrix.sub_mul]
      _ = 0 := by rw [h1b, h2b, sub_self, Matrix.zero_mul]
  have hΔ_all : Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ ((1 : Matrix Sneg Sneg ℝ) - M + sfmOnesCol Sneg ℝ * c)) =
      0 := by
    ext ⟨⟩ ⟨k, j⟩
    have e1 := congrArg (fun N : Matrix Unit (ι × Sneg) ℝ ↦ N () (k, j)) hΔM
    have e2 := congrArg (fun N : Matrix Unit (ι × Sneg) ℝ ↦ N () (k, j)) hΔc
    simp only [mul_one_kronecker_right_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.zero_apply] at e1 e2 ⊢
    have hsum : ∑ b : Sneg, Δ () (k, b) * ((if b = j then (1 : ℝ) else 0) - M b j +
          (sfmOnesCol Sneg ℝ * c) b j) =
        Δ () (k, j) - (∑ b : Sneg, Δ () (k, b) * M b j) +
          ∑ b : Sneg, Δ () (k, b) * (sfmOnesCol Sneg ℝ * c) b j := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, e1, e2, sub_self, zero_add]
  obtain ⟨u, hu_eq⟩ := hu
  have hΔ_zero : Δ = 0 := by
    calc Δ = Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ (1 : Matrix Sneg Sneg ℝ)) := by
          ext ⟨⟩ ⟨k, j⟩
          simp only [mul_one_kronecker_right_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ ((u : Matrix Sneg Sneg ℝ) * (↑u⁻¹ : Matrix Sneg Sneg ℝ))) := by
          rw [Units.mul_inv]
      _ = (Δ * ((1 : Matrix ι ι ℝ) ⊗ₖ (u : Matrix Sneg Sneg ℝ))) *
            ((1 : Matrix ι ι ℝ) ⊗ₖ (↑u⁻¹ : Matrix Sneg Sneg ℝ)) := by
          rw [← mul_one_kronecker_assoc_right]
      _ = 0 := by rw [hu_eq, hΔ_all, Matrix.zero_mul]
  exact sub_eq_zero.mp hΔ_zero

end XiDeriv

/-! ### 5. Theorem 3: `L_{∂π}(v; θ)` Integral Interchange and Expanded Formulas -/

section StationaryLaplaceDeriv

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Differentiation–Laplace interchange for the active-phase stationary density (`L700-713`). -/
theorem stationaryLaplaceActive_paramDeriv_eq_integral [Finite ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0)
    {C M v : ℝ} (hg : HasExpGrowthBound (K θ) C M) (hv : M < v)
    (u : Unit) (a : ι × (Spos ⊕ Sneg)) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦
          stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u a)
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
          paramDeriv (fun θ' ↦
            stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u a =
        paramDeriv (fun θ' ↦
          stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u a := by
  have h := laplace_paramDeriv_mul_exp_smul_mul_eq
    ((isParamDiffAt_stationaryBoundaryProb hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD).mul
      (isParamDiffAt_sfmBlockThetaPos hT))
    hK (isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ) hg hv u a.1 a.2
  have heq_dens : ∀ x : ℝ, (fun θ' ↦
      stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦
        (stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
          sfmBlockThetaPos (T θ')) * NormedSpace.exp (x • K θ') *
          stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') := fun x ↦ by
    funext θ'; exact stationaryDensityActive_def x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  have heq_lap : (fun θ' ↦
      stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦
        (stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
          sfmBlockThetaPos (T θ')) * (v • (1 : Matrix Spos Spos ℝ) - K θ')⁻¹ *
          stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') := by
    funext θ'; exact stationaryLaplaceActive_def v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
  have heq_fn : (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦
          stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u a) =
      fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦
          (stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
            sfmBlockThetaPos (T θ')) * NormedSpace.exp (x • K θ') *
            stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ u a := by
    funext x; rw [heq_dens x]
  rw [heq_fn, heq_lap]
  exact h

/-- Differentiation–Laplace interchange for the zero-rate stationary density (`L700-713`). -/
theorem stationaryLaplaceZero_paramDeriv_eq_integral [Finite ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0)
    {C M v : ℝ} (hg : HasExpGrowthBound (K θ) C M) (hv : M < v) (u : Unit) (k : ι × Szero) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦
          stationaryDensityZero x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u k)
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
          paramDeriv (fun θ' ↦
            stationaryDensityZero x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u k =
        paramDeriv (fun θ' ↦
          stationaryLaplaceZero v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u k := by
  have h := laplace_paramDeriv_mul_exp_smul_mul_eq
    ((isParamDiffAt_stationaryBoundaryProb hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD).mul
      (isParamDiffAt_sfmBlockThetaPos hT))
    hK
    (((isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ).mul
      (isParamDiffAt_sfmBlockPosNegZero hT)).mul ((isParamDiffAt_sfmBlock00 hT).neg.inv h00))
    hg hv u k.1 k.2
  have heq_dens : ∀ x : ℝ, (fun θ' ↦
      stationaryDensityZero x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦
        (stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
          sfmBlockThetaPos (T θ')) * NormedSpace.exp (x • K θ') *
          (stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') *
            sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹) := fun x ↦ by
    funext θ'
    simp only [stationaryDensityZero_def, stationaryDensityActive_def, Matrix.mul_assoc]
  have heq_lap : (fun θ' ↦
      stationaryLaplaceZero v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦
        (stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
          sfmBlockThetaPos (T θ')) * (v • (1 : Matrix Spos Spos ℝ) - K θ')⁻¹ *
          (stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') *
            sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹) := by
    funext θ'
    simp only [stationaryLaplaceZero_def, stationaryLaplaceActive_def, Matrix.mul_assoc]
  have heq_fn : (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦
          stationaryDensityZero x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ u k) =
      fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦
          (stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
            sfmBlockThetaPos (T θ')) * NormedSpace.exp (x • K θ') *
            (stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') *
              sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹)) θ u k := by
    funext x
    rw [heq_dens x]
  rw [heq_fn, heq_lap]
  exact h

/-- Repaired Theorem 3 resolvent derivative `∂_θ ((v I - K(θ))⁻¹)` (`L948-955`). -/
theorem paramDeriv_resolvent_sub_K [Fintype ι]
    {K : (ι → ℝ) → Matrix Spos Spos ℝ} {θ : ι → ℝ} (hK : IsParamDiffAt K θ)
    {v : ℝ} (hv : IsUnit (v • (1 : Matrix Spos Spos ℝ) - K θ)) :
    paramDeriv (fun θ' ↦ (v • (1 : Matrix Spos Spos ℝ) - K θ')⁻¹) θ =
      (v • (1 : Matrix Spos Spos ℝ) - K θ)⁻¹ * paramDeriv K θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (v • (1 : Matrix Spos Spos ℝ) - K θ)⁻¹) :=
  paramDeriv_inv_smul_one_sub v hK hv

/-- Repaired Theorem 3 active-phase Laplace derivative `L_{∂π}(v; θ)_{±}` (`L780-899`). -/
theorem stationaryLaplaceActive_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0)
    {v : ℝ} (hv : IsUnit (v • (1 : Matrix Spos Spos ℝ) - K θ)) :
    paramDeriv (fun θ' ↦
        stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦
          stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ
          (sfmBlockThetaPos (T θ) * (v • (1 : Matrix Spos Spos ℝ) - K θ)⁻¹ *
            stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ))) +
      stationaryBoundaryProb (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) *
        (paramDeriv (fun θ' ↦ sfmBlockThetaPos (T θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ
              ((v • (1 : Matrix Spos Spos ℝ) - K θ)⁻¹ *
                stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ))) +
          sfmBlockThetaPos (T θ) *
            paramDeriv (fun θ' ↦ (v • (1 : Matrix Spos Spos ℝ) - K θ')⁻¹) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ)) +
          sfmBlockThetaPos (T θ) * (v • (1 : Matrix Spos Spos ℝ) - K θ)⁻¹ *
            paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ) := by
  have heq : (fun θ' ↦
      stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
        (sfmBlockThetaPos (T θ') * (v • (1 : Matrix Spos Spos ℝ) - K θ')⁻¹ *
          stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) := by
    funext θ'
    rw [stationaryLaplaceActive_def]
    simp only [Matrix.mul_assoc]
  have hp := isParamDiffAt_stationaryBoundaryProb hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD
  have hTP := isParamDiffAt_sfmBlockThetaPos hT
  have hRes := hK.inv_smul_one_sub v hv
  have hW := isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ
  rw [heq, paramDeriv_mul hp ((hTP.mul hRes).mul hW), matrixTripleProductDeriv hTP hRes hW]

/-- Theorem 3 zero-rate Laplace derivative `L_{∂π}(v; θ)_0` (`L903-945`). -/
theorem stationaryLaplaceZero_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0)
    {v : ℝ} (hv : IsUnit (v • (1 : Matrix Spos Spos ℝ) - K θ)) :
    paramDeriv (fun θ' ↦
        stationaryLaplaceZero v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦
          stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (sfmBlockPosNegZero (T θ) * (-sfmBlock00 (T θ))⁻¹)) +
      stationaryLaplaceActive v (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) *
        (paramDeriv (fun θ' ↦ sfmBlockPosNegZero (T θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ (-sfmBlock00 (T θ))⁻¹) +
          sfmBlockPosNegZero (T θ) * paramDeriv (fun θ' ↦ (-sfmBlock00 (T θ'))⁻¹) θ) := by
  have heq : (fun θ' ↦
      stationaryLaplaceZero v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
        (sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹) := by
    funext θ'
    rw [stationaryLaplaceZero_def]
    simp only [Matrix.mul_assoc]
  have hLA : IsParamDiffAt (fun θ' ↦
      stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
    have heqA : (fun θ' ↦
        stationaryLaplaceActive v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
        fun θ' ↦ stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
          sfmBlockThetaPos (T θ') * (v • (1 : Matrix Spos Spos ℝ) - K θ')⁻¹ *
          stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') := by
      funext θ'
      exact stationaryLaplaceActive_def v (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
    rw [heqA]
    have hp := isParamDiffAt_stationaryBoundaryProb hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv
      hξ hD
    exact ((hp.mul (isParamDiffAt_sfmBlockThetaPos hT)).mul (hK.inv_smul_one_sub v hv)).mul
      (isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ)
  have hP0 := isParamDiffAt_sfmBlockPosNegZero hT
  have h00inv := (isParamDiffAt_sfmBlock00 hT).neg.inv h00
  rw [heq, paramDeriv_mul hLA (hP0.mul h00inv), paramDeriv_mul hP0 h00inv]

end StationaryLaplaceDeriv

/-! ### 6. Corollary 1: Direct `∂_θ π(x; θ)` and Laplace Transform of `∂_θ exp(x K(θ))` -/

section Corollary1

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Corollary 1 (`L1733-1838`): parametric derivative of the active-phase stationary density
`[π_+(x; θ) | π_-(x; θ)]` for `x > 0`. -/
theorem stationaryDensityActive_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) (x : ℝ) :
    paramDeriv (fun θ' ↦
        stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦
          stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ
          (sfmBlockThetaPos (T θ) * NormedSpace.exp (x • K θ) *
            stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ))) +
      stationaryBoundaryProb (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) *
        (paramDeriv (fun θ' ↦ sfmBlockThetaPos (T θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ
              (NormedSpace.exp (x • K θ) * stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ))) +
          sfmBlockThetaPos (T θ) * paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ stationaryDensityFactor (cPos θ) (cNeg θ) (Ψ θ)) +
          sfmBlockThetaPos (T θ) * NormedSpace.exp (x • K θ) *
            paramDeriv (fun θ' ↦ stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) θ) := by
  have heq : (fun θ' ↦
      stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
        (sfmBlockThetaPos (T θ') * NormedSpace.exp (x • K θ') *
          stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ')) := by
    funext θ'
    rw [stationaryDensityActive_def]
    simp only [Matrix.mul_assoc]
  have hp := isParamDiffAt_stationaryBoundaryProb hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv hξ hD
  have hTP := isParamDiffAt_sfmBlockThetaPos hT
  have hExp := hK.exp_smul x
  have hW := isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ
  rw [heq, paramDeriv_mul hp ((hTP.mul hExp).mul hW), matrixTripleProductDeriv hTP hExp hW]

/-- Corollary 1 zero-rate density derivative `∂_θ π_0(x; θ)`. -/
theorem stationaryDensityZero_paramDeriv [Fintype ι]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {K : (ι → ℝ) → Matrix Spos Spos ℝ}
    {ξ : (ι → ℝ) → Matrix Unit Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ) (hTT : IsUnit (-sfmBlockThetaTheta (T θ)))
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ)
    (hK : IsParamDiffAt K θ) (hKinv : IsUnit (-K θ)) (hξ : IsParamDiffAt ξ θ)
    (hD : stationaryAlphaDenom (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) () () ≠ 0) (x : ℝ) :
    paramDeriv (fun θ' ↦
        stationaryDensityZero x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ =
      paramDeriv (fun θ' ↦
          stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (sfmBlockPosNegZero (T θ) * (-sfmBlock00 (T θ))⁻¹)) +
      stationaryDensityActive x (T θ) (cPos θ) (cNeg θ) (Ψ θ) (K θ) (ξ θ) *
        (paramDeriv (fun θ' ↦ sfmBlockPosNegZero (T θ')) θ *
            ((1 : Matrix ι ι ℝ) ⊗ₖ (-sfmBlock00 (T θ))⁻¹) +
          sfmBlockPosNegZero (T θ) * paramDeriv (fun θ' ↦ (-sfmBlock00 (T θ'))⁻¹) θ) := by
  have heq : (fun θ' ↦
      stationaryDensityZero x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
      fun θ' ↦ stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
        (sfmBlockPosNegZero (T θ') * (-sfmBlock00 (T θ'))⁻¹) := by
    funext θ'
    rw [stationaryDensityZero_def]
    simp only [Matrix.mul_assoc]
  have hDA : IsParamDiffAt (fun θ' ↦
      stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) θ := by
    have heqA : (fun θ' ↦
        stationaryDensityActive x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')) =
        fun θ' ↦ stationaryBoundaryProb (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ') *
          sfmBlockThetaPos (T θ') * NormedSpace.exp (x • K θ') *
          stationaryDensityFactor (cPos θ') (cNeg θ') (Ψ θ') := by
      funext θ'
      exact stationaryDensityActive_def x (T θ') (cPos θ') (cNeg θ') (Ψ θ') (K θ') (ξ θ')
    rw [heqA]
    have hp := isParamDiffAt_stationaryBoundaryProb hT hTT hcPos hpos hcNeg hneg h00 hΨ hK hKinv
      hξ hD
    exact ((hp.mul (isParamDiffAt_sfmBlockThetaPos hT)).mul (hK.exp_smul x)).mul
      (isParamDiffAt_stationaryDensityFactor hcPos hpos hcNeg hneg hΨ)
  have hP0 := isParamDiffAt_sfmBlockPosNegZero hT
  have h00inv := (isParamDiffAt_sfmBlock00 hT).neg.inv h00
  rw [heq, paramDeriv_mul hDA (hP0.mul h00inv), paramDeriv_mul hP0 h00inv]

/-- Repaired Corollary 1 (`L1841-1857`): Laplace transform of `∂_θ exp(x K(θ))` at rate `v > M`:
`∫₀^∞ e^{-vx} ∂_θ exp(x K(θ)) dx = (K(θ) - v I)⁻¹ ∂_θ K(θ) (I ⊗ (K(θ) - v I)⁻¹)`. -/
theorem stationaryExpK_laplace_deriv [Fintype ι]
    {K : (ι → ℝ) → Matrix Spos Spos ℝ} {θ : ι → ℝ} (hK : IsParamDiffAt K θ)
    {C M v : ℝ} (hg : HasExpGrowthBound (K θ) C M) (hv : M < v)
    (i j : Spos) (k : ι) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ i (k, j) =
      ((K θ - v • (1 : Matrix Spos Spos ℝ))⁻¹ * paramDeriv K θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (K θ - v • (1 : Matrix Spos Spos ℝ))⁻¹)) i (k, j) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using laplace_expDeriv_eq hK hg hv i j k

end Corollary1

/-! ### 7. Non-Vacuous Two-Phase Witness (`twoPhaseGen a b`, `0 < b < a`) -/

section TwoPhaseWitness

open scoped Matrix.Norms.L2Operator in
private lemma exp_unit_matrix_apply (r : ℝ) :
    NormedSpace.exp (Matrix.of fun _ _ : Unit ↦ r) () () = Real.exp r := by
  let : NormedAlgebra ℝ (Matrix Unit Unit ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix Unit Unit ℝ) := TauCeti.normedAlgebraRatOfReal
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ r
  have hpow : ∀ n : ℕ, A ^ n = Matrix.of fun _ _ ↦ r ^ n := by
    intro n
    induction n with
    | zero => ext ⟨⟩ ⟨⟩; simp [A]
    | succ n ih =>
      rw [_root_.pow_succ, ih]
      ext ⟨⟩ ⟨⟩
      simp [A, Matrix.mul_apply, pow_succ]
  let evalCLM : Matrix Unit Unit ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ () ()).mkContinuous 1 fun M ↦ by
      simpa only [one_mul, Matrix.entryLinearMap_apply] using Matrix.norm_apply_le_l2_opNorm M () ()
  have hsum := evalCLM.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hterm : (fun n : ℕ ↦ evalCLM (((n.factorial : ℝ)⁻¹) • A ^ n)) =
      fun n : ℕ ↦ r ^ n / n.factorial := by
    funext n
    rw [hpow]
    simp [evalCLM, div_eq_mul_inv, mul_comm]
  rw [hterm] at hsum
  change evalCLM (NormedSpace.exp A) = Real.exp r
  rw [← hsum.tsum_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)]
  refine tsum_congr fun n ↦ ?_
  simp [div_eq_mul_inv, mul_comm]

private lemma inv_unit_matrix_of {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun _ _ : Unit ↦ c)⁻¹ = Matrix.of fun _ _ : Unit ↦ c⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, hc]

private lemma twoPhase_neg_sfmBlockThetaTheta_inv {a b : ℝ} (hb : b ≠ 0) :
    (-sfmBlockThetaTheta (twoPhaseGen a b))⁻¹ = Matrix.of fun _ _ : Unit ⊕ Empty ↦ b⁻¹ := by
  have hTT : -sfmBlockThetaTheta (twoPhaseGen a b) = Matrix.of fun _ _ : Unit ⊕ Empty ↦ b := by
    ext (⟨⟩ | ⟨⟨⟩⟩) (⟨⟩ | ⟨⟨⟩⟩)
    simp [sfmBlockThetaTheta_apply_inl_inl]
  refine Matrix.inv_eq_right_inv ?_
  rw [hTT]
  ext (⟨⟩ | ⟨⟨⟩⟩) (⟨⟩ | ⟨⟨⟩⟩)
  simp [Matrix.mul_apply, hb]

private lemma twoPhase_inv_fluidCPos :
    (fluidCPos (fun _ : Unit ↦ (1 : ℝ)))⁻¹ = (1 : Matrix Unit Unit ℝ) := by
  have h1 : fluidCPos (fun _ : Unit ↦ (1 : ℝ)) = 1 := by ext ⟨⟩ ⟨⟩; simp
  rw [h1, inv_one]

private lemma twoPhase_inv_fluidAbsCNeg :
    (fluidAbsCNeg (fun _ : Unit ↦ (-1 : ℝ)))⁻¹ = (1 : Matrix Unit Unit ℝ) := by
  have h1 : fluidAbsCNeg (fun _ : Unit ↦ (-1 : ℝ)) = 1 := by ext ⟨⟩ ⟨⟩; simp
  rw [h1, inv_one]

/-- Closed-form stationary gain matrix `M_ξ = (1)` for `twoPhaseGen a b` (`b ≠ 0`). -/
theorem twoPhase_stationaryGainMatrix {a b : ℝ} (hb : b ≠ 0) :
    stationaryGainMatrix (twoPhaseGen a b) (1 : Matrix Unit Unit ℝ) = 1 := by
  rw [stationaryGainMatrix_def, twoPhase_neg_sfmBlockThetaTheta_inv hb]
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, hb]

/-- Closed-form fluid matrix `K = (-(a - b))` for `twoPhaseGen a b`. -/
theorem twoPhase_stationaryFluidK (a b : ℝ) :
    stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
      (1 : Matrix Unit Unit ℝ) = Matrix.of fun _ _ : Unit ↦ -(a - b) := by
  rw [stationaryFluidK_of_isEmpty]
  ext ⟨⟩ ⟨⟩
  simp [fluidCPos_def, fluidAbsCNeg_def]
  ring

/-- Exponential growth bound `HasExpGrowthBound K 1 (-(a - b))` for `twoPhaseGen a b`. -/
theorem twoPhase_hasExpGrowthBound (a b : ℝ) :
    HasExpGrowthBound
      (stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
        (1 : Matrix Unit Unit ℝ)) 1 (-(a - b)) := by
  refine ⟨zero_le_one, fun x _ ⟨⟩ ⟨⟩ ↦ ?_⟩
  rw [twoPhase_stationaryFluidK, one_mul]
  have hsmul : x • (Matrix.of fun _ _ : Unit ↦ -(a - b)) =
      Matrix.of fun _ _ : Unit ↦ -(a - b) * x := by
    ext ⟨⟩ ⟨⟩; simp [mul_comm]
  rw [hsmul, exp_unit_matrix_apply, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Explicit normalizing constant `α = b (a - b) / (a + b)` for `twoPhaseGen a b` (`0 < b < a`). -/
theorem twoPhase_stationaryAlpha {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    stationaryAlpha (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) = b * (a - b) / (a + b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
  have hKinv : -(stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)) =
      Matrix.of fun _ _ : Unit ↦ a - b := by
    rw [twoPhase_stationaryFluidK]; ext ⟨⟩ ⟨⟩; simp
  have hKinv' : (-(stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)))⁻¹ =
      Matrix.of fun _ _ : Unit ↦ (a - b)⁻¹ := by
    rw [hKinv]; exact inv_unit_matrix_of hab0
  rw [stationaryAlpha_eq_inv, stationaryAlphaDenom_eq, stationaryDensityFactor_def,
    twoPhase_neg_sfmBlockThetaTheta_inv hb0, hKinv', twoPhase_inv_fluidCPos,
    twoPhase_inv_fluidAbsCNeg]
  have hD : (sfmZeroPad (Szero := Empty) (1 : Matrix Unit Unit ℝ) *
      (Matrix.of fun _ _ : Unit ⊕ Empty ↦ b⁻¹) *
      (sfmOnesCol (Unit ⊕ Empty) ℝ +
        sfmBlockThetaPos (twoPhaseGen a b) * (Matrix.of fun _ _ : Unit ↦ (a - b)⁻¹) *
          Matrix.fromCols (1 : Matrix Unit Unit ℝ)
            ((1 : Matrix Unit Unit ℝ) * (1 : Matrix Unit Unit ℝ)) *
          (sfmOnesCol (Unit ⊕ Unit) ℝ +
            sfmBlockPosNegZero (twoPhaseGen a b) * (-sfmBlock00 (twoPhaseGen a b))⁻¹ *
              sfmOnesCol Empty ℝ))) () () = (a + b) / (b * (a - b)) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
    field_simp [hb0, hab0]
    ring
  rw [hD, inv_div]

/-- Explicit boundary probability `p_-(a, b) = (a - b) / (a + b)` for `twoPhaseGen a b`
(`0 < b < a`). -/
theorem twoPhase_stationaryBoundaryProb {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    stationaryBoundaryProb (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () (.inl ()) = (a - b) / (a + b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hapb0 : a + b ≠ 0 := by linarith
  rw [stationaryBoundaryProb_def, Matrix.smul_apply, smul_eq_mul,
    twoPhase_stationaryAlpha hb hba, stationaryNonposMassVec_def,
    twoPhase_neg_sfmBlockThetaTheta_inv hb0]
  simp [Matrix.mul_apply]
  field_simp [hb0, hapb0]

/-- Explicit positive-phase stationary density `π_+(x; a, b) = b (a - b) / (a + b) e^{-(a - b) x}`
for `twoPhaseGen a b` (`0 < b < a`). -/
theorem twoPhase_stationaryDensityPos {a b : ℝ} (hb : 0 < b) (hba : b < a) (x : ℝ) :
    stationaryDensityPos x (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ))
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () () = b * (a - b) / (a + b) * Real.exp (-(a - b) * x) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hapb0 : a + b ≠ 0 := by linarith
  have hK : stationaryFluidK (twoPhaseGen a b) (fun _ : Unit ↦ (1 : ℝ))
      (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ) =
      Matrix.of fun _ _ : Unit ↦ -(a - b) := twoPhase_stationaryFluidK a b
  have hsmul : x • (Matrix.of fun _ _ : Unit ↦ -(a - b)) =
      Matrix.of fun _ _ : Unit ↦ -(a - b) * x := by
    ext ⟨⟩ ⟨⟩; simp [mul_comm]
  rw [stationaryDensityPos_apply, stationaryDensityActive_def, stationaryDensityFactor_def,
    twoPhase_inv_fluidCPos, twoPhase_inv_fluidAbsCNeg]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_empty, add_zero,
    Finset.univ_unique, Finset.sum_singleton, sfmBlockThetaPos_apply_inl, sfmBlockMP_apply,
    Matrix.fromCols_apply_inl, Matrix.one_apply_eq, mul_one,
    twoPhase_stationaryBoundaryProb hb hba, twoPhaseGen_neg_pos]
  rw [hK, hsmul, exp_unit_matrix_apply]
  field_simp [hb0, hapb0]

/-- Explicit parametric sensitivity `∂_a p_-(a, b) = 2 b / (a + b)^2` on `twoPhaseGen`
(`0 < b < a`), verifying Theorem 3 (`stationaryBoundaryProb_paramDeriv`) on a non-degenerate
parameterized SFM. -/
theorem twoPhase_boundaryProb_paramDeriv {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    paramDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryBoundaryProb (twoPhaseGen (θ' 0) (θ' 1))
          (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] () (0, .inl ()) = 2 * b / (a + b) ^ 2 := by
  have hapb0 : a + b ≠ 0 := by linarith
  have hev : (fun t : ℝ ↦
      stationaryBoundaryProb (twoPhaseGen (Function.update ![a, b] 0 t 0)
        (Function.update ![a, b] 0 t 1))
        (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (Function.update ![a, b] 0 t 0)
          (Function.update ![a, b] 0 t 1))
          (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () (.inl ())) =ᶠ[𝓝 a]
      fun t : ℝ ↦ (t - b) / (t + b) := by
    filter_upwards [eventually_gt_nhds hba] with t ht
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact twoPhase_stationaryBoundaryProb hb ht
  have hd : HasDerivAt (fun t : ℝ ↦ (t - b) / (t + b)) (2 * b / (a + b) ^ 2) a := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t - b) 1 a := (hasDerivAt_id a).sub_const b
    have hden : HasDerivAt (fun t : ℝ ↦ t + b) 1 a := (hasDerivAt_id a).add_const b
    refine (hnum.div hden hapb0).congr_deriv ?_
    ring
  rw [paramDeriv_apply]
  dsimp only
  exact (hd.congr_of_eventuallyEq hev).deriv

end TwoPhaseWitness

end Papers.arxiv_2605_21209
