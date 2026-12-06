module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Garate, Felipe Osorio, Federico
   Crudu, "An invariant modification of the bilinear form test", arXiv:2602.05592v1,
   https://arxiv.org/abs/2602.05592. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05592.Defs
public import PaperLib.LinearAlgebra.Matrix.ReverseOrderPinv
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Invariance of the Bilinear Form Test Statistic

This module formalizes Section 3 (`sec:invariance`) of Gárate, Osorio, and Crudu,
*An invariant modification of the bilinear form test* (`arXiv:2602.05592v1`):

- Equivalence of null hypotheses under Equation (3.1) (`nullHypothesis_iff_of_reparam`) and
  invertibility of the reparameterization Jacobian `K` for a local diffeomorphism
  (`isUnit_jacobian_of_local_diffeo`).
- Invariance of the auxiliary matrices `S` (`bfMatrixS_invariant`) and `Ω`
  (`bfMatrixOmega_invariant`).
- **Theorem 3.1** (`thm:1`): algebraic-level invariance (`bfStat_invariant_thm1`), function-level
  invariance under the sharp evaluation-point matching condition
  `jacobian φInv (φ θTilde) = jacobian φInv (φ θ)` (`bfStatFun_invariant_of_jacobian_eq`), and
  feasible-statistic invariance at `θ = θTilde` (`feasibleBfStat_invariant_thm1`).
- **Definition 3.2 / Equation (3.3)** (`correctedBfStat_invariant`,
  `correctedBfStat_feasible_invariant`): invariance of the corrected statistic `BF_n^c`.
- **Greville's Condition / Equation (3.2)** (`greville_cond_iff_B2`,
  `greville_cond_fullRowRank_iff_B2`, `isSymm_transpose_mul_self_mul_mul_pinv`,
  `bfStat_invariant_of_greville`).
- **Quasi-score simplification (`B = -A`)** (`posDef_bfMatrixS_of_neg_posDef`,
  `bfStat_eq_quasiScore_of_eq_neg`, `bfStatQuasiScore_invariant`, `bfStat_invariant_quasiScore`),
  showing that Assumptions B4 and B5 are unnecessary when `B = -A`.
-/

public section

namespace Papers.arxiv_2602_05592

open Matrix
open scoped Topology

/-! ### Null-hypothesis equivalence and diffeomorphism Jacobian invertibility -/

section Reparameterization

/-- Equivalence of null hypotheses under Equation (3.1) (`BF_invariance.tex:226-232`):
if `φInv (φ θ) = θ` and `gstar (φ θ) = g (φInv (φ θ))`, then `gstar (φ θ) = 0 ↔ g θ = 0`. -/
theorem nullHypothesis_iff_of_reparam {p q : ℕ}
    {g gstar : (Fin p → ℝ) → (Fin q → ℝ)}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)} {θ : Fin p → ℝ}
    (hLeftInv : φInv (φ θ) = θ) (hB6 : gstar (φ θ) = g (φInv (φ θ))) :
    gstar (φ θ) = 0 ↔ g θ = 0 := by
  rw [hB6, hLeftInv]

/-- The Jacobian of the identity map on `Fin p → ℝ` is the identity matrix `1`. -/
theorem jacobian_id {p : ℕ} (θ : Fin p → ℝ) :
    jacobian (id : (Fin p → ℝ) → (Fin p → ℝ)) θ = 1 := by
  ext i j
  rw [jacobian_apply, fderiv_id, ContinuousLinearMap.id_apply, Matrix.one_apply, Pi.single_apply,
    eq_comm]

/-- Chain rule for a local left-inverse reparameterization: if `φInv ∘ φ =ᶠ[𝓝 θ] id` with `φ`
differentiable at `θ` and `φInv` differentiable at `φ θ`, then
`jacobian φInv (φ θ) * jacobian φ θ = 1`. -/
theorem jacobian_phiInv_mul_phi_eq_one {p : ℕ}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)} {θ : Fin p → ℝ}
    (hLeftInv : ∀ᶠ x in 𝓝 θ, φInv (φ x) = x)
    (hφ : DifferentiableAt ℝ φ θ) (hφInv : DifferentiableAt ℝ φInv (φ θ)) :
    jacobian φInv (φ θ) * jacobian φ θ = 1 := by
  have hcomp : jacobian (φInv ∘ φ) θ = jacobian φInv (φ θ) * jacobian φ θ :=
    jacobian_comp hφInv hφ
  rw [← hcomp]
  have hid : HasFDerivAt (id : (Fin p → ℝ) → (Fin p → ℝ))
      (ContinuousLinearMap.id ℝ (Fin p → ℝ)) θ := hasFDerivAt_id θ
  have hfeq : fderiv ℝ (φInv ∘ φ) θ = ContinuousLinearMap.id ℝ (Fin p → ℝ) :=
    (HasFDerivAt.congr_of_eventuallyEq hid hLeftInv).fderiv
  ext i j
  rw [jacobian_apply, hfeq, ContinuousLinearMap.id_apply, Matrix.one_apply, Pi.single_apply,
    eq_comm]

/-- For a differentiable reparameterization with differentiable local inverse (`φInv ∘ φ =ᶠ[𝓝 θ]
id`), the Jacobian `K(φ θ) = ∂φ⁻¹(φ θ)/∂θ_*ᵀ` is invertible (`BF_invariance.tex:222-225, 307-308`).
-/
theorem isUnit_jacobian_of_local_diffeo {p : ℕ}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)} {θ : Fin p → ℝ}
    (hLeftInv : ∀ᶠ x in 𝓝 θ, φInv (φ x) = x)
    (hφ : DifferentiableAt ℝ φ θ) (hφInv : DifferentiableAt ℝ φInv (φ θ)) :
    IsUnit (jacobian φInv (φ θ)) := by
  have hmul := jacobian_phiInv_mul_phi_eq_one hLeftInv hφ hφInv
  have hdet : (jacobian φInv (φ θ)).det * (jacobian φ θ).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))

end Reparameterization

/-! ### Congruence inverse identities and invariance of `S` and `Ω` -/

section AuxiliaryMatrices

private lemma isUnit_transpose_det {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : IsUnit K) :
    IsUnit Kᵀ.det := by
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det K).mp hK

private lemma inv_transpose_mul_mul {p : ℕ} {A K : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A) (hK : IsUnit K) :
    (Kᵀ * A * K)⁻¹ = K⁻¹ * A⁻¹ * (Kᵀ)⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKTdet : IsUnit Kᵀ.det := isUnit_transpose_det hK
  refine Matrix.inv_eq_right_inv ?_
  calc (Kᵀ * A * K) * (K⁻¹ * A⁻¹ * (Kᵀ)⁻¹)
      = Kᵀ * A * (K * K⁻¹) * A⁻¹ * (Kᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Kᵀ * (A * A⁻¹) * (Kᵀ)⁻¹ := by
        rw [K.mul_nonsing_inv hKdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Kᵀ * (Kᵀ)⁻¹ := by rw [A.mul_nonsing_inv hAdet, Matrix.mul_one]
    _ = 1 := Kᵀ.mul_nonsing_inv hKTdet

private lemma inv_neg_transpose_mul_mul {p : ℕ} {A K : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A) (hK : IsUnit K) :
    (-(Kᵀ * A * K))⁻¹ = K⁻¹ * (-A)⁻¹ * (Kᵀ)⁻¹ := by
  have hnegA : IsUnit (-A) := hA.neg
  have hEq : -(Kᵀ * A * K) = Kᵀ * (-A) * K := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [hEq]
  exact inv_transpose_mul_mul hnegA hK

private lemma dotProduct_transpose_mulVec {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (u : Fin q → ℝ) (v : Fin p → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Invariance of the auxiliary matrix `S` (`BF_invariance.tex:261-267`):
under Assumptions B1 (`Gstar = G * K`) and B4 (`Astar = Kᵀ * A * K`) with `A` and `K` invertible,
`S_* = S`. -/
theorem bfMatrixS_invariant {p q : ℕ}
    {G Gstar : Matrix (Fin q) (Fin p) ℝ} {A Astar K : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A) (hK : IsUnit K)
    (hB1 : Gstar = G * K) (hB4 : Astar = Kᵀ * A * K) :
    bfMatrixS Gstar Astar = bfMatrixS G A := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKTdet : IsUnit Kᵀ.det := isUnit_transpose_det hK
  rw [bfMatrixS_def, bfMatrixS_def, hB1, hB4, inv_neg_transpose_mul_mul hA hK,
    Matrix.transpose_mul]
  calc G * K * (K⁻¹ * (-A)⁻¹ * (Kᵀ)⁻¹) * (Kᵀ * Gᵀ)
      = G * (K * K⁻¹) * (-A)⁻¹ * ((Kᵀ)⁻¹ * Kᵀ) * Gᵀ := by simp only [Matrix.mul_assoc]
    _ = G * (-A)⁻¹ * Gᵀ := by
        rw [K.mul_nonsing_inv hKdet, Matrix.mul_one, Kᵀ.nonsing_inv_mul hKTdet, Matrix.mul_one]

/-- Invariance of the auxiliary matrix `Ω` (`BF_invariance.tex:268-276`):
under Assumptions B1 (`Gstar = G * K`), B4 (`Astar = Kᵀ * A * K`), and B5 (`Bstar = Kᵀ * B * K`)
with `A` and `K` invertible, `Ω_* = Ω`. -/
theorem bfMatrixOmega_invariant {p q : ℕ}
    {G Gstar : Matrix (Fin q) (Fin p) ℝ} {A Astar B Bstar K : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A) (hK : IsUnit K)
    (hB1 : Gstar = G * K) (hB4 : Astar = Kᵀ * A * K) (hB5 : Bstar = Kᵀ * B * K) :
    bfMatrixOmega Gstar Astar Bstar = bfMatrixOmega G A B := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKTdet : IsUnit Kᵀ.det := isUnit_transpose_det hK
  rw [bfMatrixOmega_def, bfMatrixOmega_def, hB1, hB4, hB5, inv_transpose_mul_mul hA hK,
    Matrix.transpose_mul]
  calc G * K * (K⁻¹ * A⁻¹ * (Kᵀ)⁻¹) * (Kᵀ * B * K) * (K⁻¹ * A⁻¹ * (Kᵀ)⁻¹) * (Kᵀ * Gᵀ)
      = G * (K * K⁻¹) * A⁻¹ * ((Kᵀ)⁻¹ * Kᵀ) * B * (K * K⁻¹) * A⁻¹ * ((Kᵀ)⁻¹ * Kᵀ) * Gᵀ := by
          simp only [Matrix.mul_assoc]
    _ = G * A⁻¹ * B * A⁻¹ * Gᵀ := by
        rw [K.mul_nonsing_inv hKdet, Kᵀ.nonsing_inv_mul hKTdet, Matrix.mul_one, Matrix.mul_one,
          Matrix.mul_one, Matrix.mul_one]

end AuxiliaryMatrices

/-! ### Theorem 3.1 and Definition 3.2: Invariance of the BF test statistic -/

section MainTheorem

/-- **Theorem 3.1 (matrix-level form, `BF_invariance.tex:237-289`)**:
under standing nonsingularity of `A` (Assumption A1) and full rank of `K` (diffeomorphism
reparameterization), together with Assumptions B1–B6 using a common Jacobian `K`, the bilinear
form test statistic is invariant: `BF_n(g_*) = BF_n(g)`. -/
theorem bfStat_invariant_thm1 {p q : ℕ} (n : ℕ)
    {gradQ gradQstar : Fin p → ℝ}
    {G Gstar : Matrix (Fin q) (Fin p) ℝ}
    {A Astar B Bstar K : Matrix (Fin p) (Fin p) ℝ}
    {gVal gstarVal : Fin q → ℝ}
    (hA : IsUnit A) (hK : IsUnit K)
    (hB1 : Gstar = G * K)
    (hB2 : (G * K).pinv = K.pinv * G.pinv)
    (hB3 : gradQstar = Kᵀ *ᵥ gradQ)
    (hB4 : Astar = Kᵀ * A * K)
    (hB5 : Bstar = Kᵀ * B * K)
    (hB6 : gstarVal = gVal) :
    bfStat n gradQstar Gstar Astar Bstar gstarVal = bfStat n gradQ G A B gVal := by
  have hS : bfMatrixS Gstar Astar = bfMatrixS G A := bfMatrixS_invariant hA hK hB1 hB4
  have hOm : bfMatrixOmega Gstar Astar Bstar = bfMatrixOmega G A B :=
    bfMatrixOmega_invariant hA hK hB1 hB4 hB5
  have hKKpinv : K * K.pinv = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hK]
    exact K.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  rw [bfStat_def, bfStat_def, hS, hOm, hB1, hB2, hB3, hB6, dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec]
  congr 2
  have hmat : K * (K.pinv * G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹) =
      G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹ := by
    calc K * (K.pinv * G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹)
        = (K * K.pinv) * (G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹ := by
            rw [hKKpinv, Matrix.one_mul]
  rw [hmat]

/-- **Theorem 3.1 (function-level form with sharp evaluation-point matching,
`BF_invariance.tex:237-289`)**:
for a reparameterization `(φ, φInv)` with `Q_* = Q ∘ φInv`, `g_* = g ∘ φInv` (B6), when the
reparameterization Jacobian satisfies `jacobian φInv (φ θTilde) = jacobian φInv (φ θ)` (for
example whenever `θ = θTilde`, or when `φInv` is affine, or on `H_0` in the Goh–King example),
Assumptions B1 and B3 follow from the Fréchet chain rule and `bfStatFun` is invariant. -/
theorem bfStatFun_invariant_of_jacobian_eq {p q : ℕ} (n : ℕ)
    {Q : (Fin p → ℝ) → ℝ} {g : (Fin p → ℝ) → (Fin q → ℝ)}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)}
    {θ θTilde θHat : Fin p → ℝ}
    {A Astar B Bstar : Matrix (Fin p) (Fin p) ℝ}
    (hLeftInv : φInv (φ θ) = θ)
    (hLeftInvTilde : φInv (φ θTilde) = θTilde)
    (hLeftInvHat : φInv (φ θHat) = θHat)
    (hg : DifferentiableAt ℝ g θ)
    (hQ : DifferentiableAt ℝ Q θTilde)
    (hφInv : DifferentiableAt ℝ φInv (φ θ))
    (hφInvTilde : DifferentiableAt ℝ φInv (φ θTilde))
    (hKeq : jacobian φInv (φ θTilde) = jacobian φInv (φ θ))
    (hA : IsUnit A)
    (hK : IsUnit (jacobian φInv (φ θ)))
    (hB2 : (jacobian g θ * jacobian φInv (φ θ)).pinv =
      (jacobian φInv (φ θ)).pinv * (jacobian g θ).pinv)
    (hB4 : Astar = (jacobian φInv (φ θ))ᵀ * A * jacobian φInv (φ θ))
    (hB5 : Bstar = (jacobian φInv (φ θ))ᵀ * B * jacobian φInv (φ θ)) :
    bfStatFun n (Q ∘ φInv) (g ∘ φInv) (φ θ) (φ θTilde) (φ θHat) Astar Bstar =
      bfStatFun n Q g θ θTilde θHat A B := by
  have hB1 : jacobian (g ∘ φInv) (φ θ) = jacobian g θ * jacobian φInv (φ θ) := by
    have hg' : DifferentiableAt ℝ g (φInv (φ θ)) := by rwa [hLeftInv]
    simpa only [hLeftInv] using jacobian_comp hg' hφInv
  have hB3 : grad (Q ∘ φInv) (φ θTilde) = (jacobian φInv (φ θ))ᵀ *ᵥ grad Q θTilde := by
    have hQ' : DifferentiableAt ℝ Q (φInv (φ θTilde)) := by rwa [hLeftInvTilde]
    have hgc := grad_comp hQ' hφInvTilde
    simpa only [hLeftInvTilde, hKeq] using hgc
  have hB6 : (g ∘ φInv) (φ θHat) = g θHat := by
    simp only [Function.comp_apply, hLeftInvHat]
  rw [bfStatFun_def, bfStatFun_def]
  exact bfStat_invariant_thm1 n hA hK hB1 hB2 hB3 hB4 hB5 hB6

/-- **Theorem 3.1 for the feasible BF statistic (`BF_invariance.tex:211-216, 237-289`)**:
when `G`, `S`, and `Ω` are evaluated at the constrained estimator `θTilde` (so `θ = θTilde`),
the Jacobian evaluation points coincide automatically and `feasibleBfStat` is invariant. -/
theorem feasibleBfStat_invariant_thm1 {p q : ℕ} (n : ℕ)
    {Q : (Fin p → ℝ) → ℝ} {g : (Fin p → ℝ) → (Fin q → ℝ)}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)}
    {θTilde θHat : Fin p → ℝ}
    {A Astar B Bstar : Matrix (Fin p) (Fin p) ℝ}
    (hLeftInvTilde : φInv (φ θTilde) = θTilde)
    (hLeftInvHat : φInv (φ θHat) = θHat)
    (hg : DifferentiableAt ℝ g θTilde)
    (hQ : DifferentiableAt ℝ Q θTilde)
    (hφInvTilde : DifferentiableAt ℝ φInv (φ θTilde))
    (hA : IsUnit A)
    (hK : IsUnit (jacobian φInv (φ θTilde)))
    (hB2 : (jacobian g θTilde * jacobian φInv (φ θTilde)).pinv =
      (jacobian φInv (φ θTilde)).pinv * (jacobian g θTilde).pinv)
    (hB4 : Astar = (jacobian φInv (φ θTilde))ᵀ * A * jacobian φInv (φ θTilde))
    (hB5 : Bstar = (jacobian φInv (φ θTilde))ᵀ * B * jacobian φInv (φ θTilde)) :
    feasibleBfStat n (Q ∘ φInv) (g ∘ φInv) (φ θTilde) (φ θHat) Astar Bstar =
      feasibleBfStat n Q g θTilde θHat A B := by
  rw [feasibleBfStat_def, feasibleBfStat_def]
  exact bfStatFun_invariant_of_jacobian_eq n hLeftInvTilde hLeftInvTilde hLeftInvHat
    hg hQ hφInvTilde hφInvTilde rfl hA hK hB2 hB4 hB5

/-- **Definition 3.2 / Equation (3.3) (`BF_invariance.tex:318-327`)**:
the corrected bilinear form test statistic `BF_n^c` coincides with `BF_n(g)` under the
reparameterization conditions of Theorem 3.1. -/
theorem correctedBfStat_invariant {p q : ℕ} (n : ℕ)
    {Q : (Fin p → ℝ) → ℝ} {g : (Fin p → ℝ) → (Fin q → ℝ)}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)}
    {θ θTilde θHat : Fin p → ℝ}
    {A Astar B Bstar : Matrix (Fin p) (Fin p) ℝ}
    (hLeftInv : φInv (φ θ) = θ)
    (hLeftInvTilde : φInv (φ θTilde) = θTilde)
    (hLeftInvHat : φInv (φ θHat) = θHat)
    (hg : DifferentiableAt ℝ g θ)
    (hQ : DifferentiableAt ℝ Q θTilde)
    (hφInv : DifferentiableAt ℝ φInv (φ θ))
    (hφInvTilde : DifferentiableAt ℝ φInv (φ θTilde))
    (hKeq : jacobian φInv (φ θTilde) = jacobian φInv (φ θ))
    (hA : IsUnit A)
    (hK : IsUnit (jacobian φInv (φ θ)))
    (hB2 : (jacobian g θ * jacobian φInv (φ θ)).pinv =
      (jacobian φInv (φ θ)).pinv * (jacobian g θ).pinv)
    (hB4 : Astar = (jacobian φInv (φ θ))ᵀ * A * jacobian φInv (φ θ))
    (hB5 : Bstar = (jacobian φInv (φ θ))ᵀ * B * jacobian φInv (φ θ)) :
    correctedBfStat n (Q ∘ φInv) (g ∘ φInv) (φ θ) (φ θTilde) (φ θHat) Astar Bstar =
      bfStatFun n Q g θ θTilde θHat A B := by
  rw [correctedBfStat_def]
  exact bfStatFun_invariant_of_jacobian_eq n hLeftInv hLeftInvTilde hLeftInvHat
    hg hQ hφInv hφInvTilde hKeq hA hK hB2 hB4 hB5

/-- Feasible specialization of Definition 3.2 (`θ = θTilde`): the corrected statistic evaluated
at `φ θTilde` coincides with `feasibleBfStat n Q g θTilde θHat A B`. -/
theorem correctedBfStat_feasible_invariant {p q : ℕ} (n : ℕ)
    {Q : (Fin p → ℝ) → ℝ} {g : (Fin p → ℝ) → (Fin q → ℝ)}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)}
    {θTilde θHat : Fin p → ℝ}
    {A Astar B Bstar : Matrix (Fin p) (Fin p) ℝ}
    (hLeftInvTilde : φInv (φ θTilde) = θTilde)
    (hLeftInvHat : φInv (φ θHat) = θHat)
    (hg : DifferentiableAt ℝ g θTilde)
    (hQ : DifferentiableAt ℝ Q θTilde)
    (hφInvTilde : DifferentiableAt ℝ φInv (φ θTilde))
    (hA : IsUnit A)
    (hK : IsUnit (jacobian φInv (φ θTilde)))
    (hB2 : (jacobian g θTilde * jacobian φInv (φ θTilde)).pinv =
      (jacobian φInv (φ θTilde)).pinv * (jacobian g θTilde).pinv)
    (hB4 : Astar = (jacobian φInv (φ θTilde))ᵀ * A * jacobian φInv (φ θTilde))
    (hB5 : Bstar = (jacobian φInv (φ θTilde))ᵀ * B * jacobian φInv (φ θTilde)) :
    correctedBfStat n (Q ∘ φInv) (g ∘ φInv) (φ θTilde) (φ θTilde) (φ θHat) Astar Bstar =
      feasibleBfStat n Q g θTilde θHat A B := by
  rw [correctedBfStat_def, ← feasibleBfStat_def]
  exact feasibleBfStat_invariant_thm1 n hLeftInvTilde hLeftInvHat hg hQ hφInvTilde hA hK hB2 hB4
    hB5

end MainTheorem

/-! ### Greville's condition (Equation (3.2)) -/

section GrevilleCondition

/-- **Greville's Condition / Equation (3.2) (`BF_invariance.tex:299-304`)**:
for an invertible matrix `K`, Assumption B2 (`(G * K).pinv = K.pinv * G.pinv`) holds if and only
if `G.pinv * G * (K * Kᵀ) = K * Kᵀ * (G.pinv * G)`. -/
theorem greville_cond_iff_B2 {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ)
    {K : Matrix (Fin p) (Fin p) ℝ} (hK : IsUnit K) :
    (G * K).pinv = K.pinv * G.pinv ↔
      G.pinv * G * (K * Kᵀ) = K * Kᵀ * (G.pinv * G) :=
  Matrix.pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_transpose G hK

/-- Full-row-rank form of Equation (3.2) (`BF_invariance.tex:305-307`), expanding
`G.pinv = Gᵀ * (G * Gᵀ)⁻¹`. -/
theorem greville_cond_fullRowRank_iff_B2 {p q : ℕ} {G : Matrix (Fin q) (Fin p) ℝ}
    (hG : Function.Injective G.vecMul) {K : Matrix (Fin p) (Fin p) ℝ} (hK : IsUnit K) :
    (G * K).pinv = K.pinv * G.pinv ↔
      Gᵀ * (G * Gᵀ)⁻¹ * G * (K * Kᵀ) = K * Kᵀ * (Gᵀ * (G * Gᵀ)⁻¹ * G) := by
  rw [greville_cond_iff_B2 G hK, pinv_eq_transpose_mul_inv hG]

/-- Symmetry remark (`BF_invariance.tex:307-309`): when `K` is full rank (`IsUnit K`),
`K * K.pinv = 1` and consequently `Gᵀ * G * (K * K.pinv)` is symmetric. -/
theorem isSymm_transpose_mul_self_mul_mul_pinv {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ)
    {K : Matrix (Fin p) (Fin p) ℝ} (hK : IsUnit K) :
    K * K.pinv = 1 ∧ (Gᵀ * G * (K * K.pinv)).IsSymm := by
  have hKK : K * K.pinv = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hK]
    exact K.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  refine ⟨hKK, ?_⟩
  rw [hKK, Matrix.mul_one, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Theorem 3.1 directly from Greville's Equation (3.2) (`BF_invariance.tex:299-304`):
replacing Assumption B2 by the commutation identity
`G.pinv * G * (K * Kᵀ) = K * Kᵀ * (G.pinv * G)`. -/
theorem bfStat_invariant_of_greville {p q : ℕ} (n : ℕ)
    {gradQ gradQstar : Fin p → ℝ}
    {G Gstar : Matrix (Fin q) (Fin p) ℝ}
    {A Astar B Bstar K : Matrix (Fin p) (Fin p) ℝ}
    {gVal gstarVal : Fin q → ℝ}
    (hA : IsUnit A) (hK : IsUnit K)
    (hB1 : Gstar = G * K)
    (hGreville : G.pinv * G * (K * Kᵀ) = K * Kᵀ * (G.pinv * G))
    (hB3 : gradQstar = Kᵀ *ᵥ gradQ)
    (hB4 : Astar = Kᵀ * A * K)
    (hB5 : Bstar = Kᵀ * B * K)
    (hB6 : gstarVal = gVal) :
    bfStat n gradQstar Gstar Astar Bstar gstarVal = bfStat n gradQ G A B gVal :=
  bfStat_invariant_thm1 n hA hK hB1 ((greville_cond_iff_B2 G hK).mpr hGreville)
    hB3 hB4 hB5 hB6

end GrevilleCondition

/-! ### Quasi-score simplification (`B = -A`) -/

section QuasiScore

/-- If `-A` is positive definite and `G` has full row rank, then `S = G (-A)⁻¹ Gᵀ` is positive
definite. -/
theorem posDef_bfMatrixS_of_neg_posDef {p q : ℕ} {G : Matrix (Fin q) (Fin p) ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hnegA : (-A).PosDef)
    (hG : Function.Injective G.vecMul) :
    (bfMatrixS G A).PosDef := by
  have hinv : (-A)⁻¹.PosDef := hnegA.inv
  have hGTinj : Function.Injective Gᵀ.mulVec := by
    intro u v huv
    apply hG
    simpa only [Matrix.mulVec_transpose] using huv
  have hPD : (Gᵀᴴ * (-A)⁻¹ * Gᵀ).PosDef := hinv.conjTranspose_mul_mul_same hGTinj
  simpa only [bfMatrixS_def, conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hPD

/-- If `-A` is positive definite and `G` has full row rank, then `S = G (-A)⁻¹ Gᵀ` is invertible. -/
theorem isUnit_bfMatrixS_of_neg_posDef {p q : ℕ} {G : Matrix (Fin q) (Fin p) ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hnegA : (-A).PosDef)
    (hG : Function.Injective G.vecMul) :
    IsUnit (bfMatrixS G A) :=
  (posDef_bfMatrixS_of_neg_posDef hnegA hG).isUnit

/-- When `B = -A` with `A` and `S = G (-A)⁻¹ Gᵀ` invertible (`BF_invariance.tex:291-297, 406-409`),
the bilinear form test statistic simplifies to `bfStatQuasiScore n gradQ G gVal`. -/
theorem bfStat_eq_quasiScore_of_eq_neg {p q : ℕ} (n : ℕ) (gradQ : Fin p → ℝ)
    (G : Matrix (Fin q) (Fin p) ℝ) {A B : Matrix (Fin p) (Fin p) ℝ} (gVal : Fin q → ℝ)
    (hA : IsUnit A) (hS : IsUnit (bfMatrixS G A)) (hBA : B = -A) :
    bfStat n gradQ G A B gVal = bfStatQuasiScore n gradQ G gVal := by
  subst hBA
  rw [bfStat_def, bfStatQuasiScore_def, bfMatrixOmega_eq_bfMatrixS_of_eq_neg G hA,
    Matrix.mul_assoc,
    (bfMatrixS G A).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.mul_one]

/-- Invariance of the simplified quasi-score BF statistic (`BF_invariance.tex:291-297`) using only
Assumptions B1, B2, B3, and B6 (without B4 or B5). -/
theorem bfStatQuasiScore_invariant {p q : ℕ} (n : ℕ)
    {gradQ gradQstar : Fin p → ℝ}
    {G Gstar : Matrix (Fin q) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin p) ℝ}
    {gVal gstarVal : Fin q → ℝ}
    (hK : IsUnit K)
    (hB1 : Gstar = G * K)
    (hB2 : (G * K).pinv = K.pinv * G.pinv)
    (hB3 : gradQstar = Kᵀ *ᵥ gradQ)
    (hB6 : gstarVal = gVal) :
    bfStatQuasiScore n gradQstar Gstar gstarVal = bfStatQuasiScore n gradQ G gVal := by
  have hKKpinv : K * K.pinv = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hK]
    exact K.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  rw [bfStatQuasiScore_def, bfStatQuasiScore_def, hB1, hB2, hB3, hB6, dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hKKpinv, Matrix.one_mul]

/-- Invariance of the full `bfStat` in the quasi-score regime `B = -A` and `B_* = -A_*`
(`BF_invariance.tex:291-297`): Assumptions B4 and B5 are not required provided `A`, `A_*`, `S`,
and `S_*` are invertible. -/
theorem bfStat_invariant_quasiScore {p q : ℕ} (n : ℕ)
    {gradQ gradQstar : Fin p → ℝ}
    {G Gstar : Matrix (Fin q) (Fin p) ℝ}
    {A Astar B Bstar K : Matrix (Fin p) (Fin p) ℝ}
    {gVal gstarVal : Fin q → ℝ}
    (hA : IsUnit A) (hAstar : IsUnit Astar)
    (hS : IsUnit (bfMatrixS G A)) (hSstar : IsUnit (bfMatrixS Gstar Astar))
    (hBA : B = -A) (hBAstar : Bstar = -Astar)
    (hK : IsUnit K)
    (hB1 : Gstar = G * K)
    (hB2 : (G * K).pinv = K.pinv * G.pinv)
    (hB3 : gradQstar = Kᵀ *ᵥ gradQ)
    (hB6 : gstarVal = gVal) :
    bfStat n gradQstar Gstar Astar Bstar gstarVal = bfStat n gradQ G A B gVal := by
  rw [bfStat_eq_quasiScore_of_eq_neg n gradQstar Gstar gstarVal hAstar hSstar hBAstar,
    bfStat_eq_quasiScore_of_eq_neg n gradQ G gVal hA hS hBA]
  exact bfStatQuasiScore_invariant n hK hB1 hB2 hB3 hB6

/-- Lagrange-multiplier remark: if `gradQ = Gᵀ *ᵥ lam` (first-order KKT condition at a constrained
extremum with full-row-rank `G`), then `(Kᵀ *ᵥ gradQ) ⬝ᵥ ((G * K).pinv *ᵥ v) =
gradQ ⬝ᵥ (G.pinv *ᵥ v)` holds for every invertible `K` even without Assumption B2. -/
theorem dotProduct_pinv_invariant_of_lagrangeMultiplier {p q : ℕ}
    {G : Matrix (Fin q) (Fin p) ℝ} {K : Matrix (Fin p) (Fin p) ℝ}
    {gradQ : Fin p → ℝ} {lam v : Fin q → ℝ}
    (hG : Function.Injective G.vecMul) (hK : IsUnit K) (hKKT : gradQ = Gᵀ *ᵥ lam) :
    (Kᵀ *ᵥ gradQ) ⬝ᵥ ((G * K).pinv *ᵥ v) = gradQ ⬝ᵥ (G.pinv *ᵥ v) := by
  have hGK : Function.Injective (G * K).vecMul := by
    intro u w huw
    apply hG
    have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
    have h1 : (G.vecMul u) ᵥ* K = (G.vecMul w) ᵥ* K := by
      simpa only [Matrix.vecMul_vecMul] using huw
    have h2 := congrArg (· ᵥ* K⁻¹) h1
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc, K.mul_nonsing_inv hKdet, Matrix.mul_one]
      using h2
  rw [hKKT, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_pinv_eq_one_of_fullRowRank hGK, mul_pinv_eq_one_of_fullRowRank hG]

end QuasiScore

end Papers.arxiv_2602_05592
