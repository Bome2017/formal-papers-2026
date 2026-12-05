module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.Defs
public import PaperLib.Optimization.Conic.SecondOrderCone
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

/-!
# Cholesky–Spectral Simultaneous Diagonalisation and SOCP Relaxation

This module formalizes `\label{sec:hidden}` and `\label{app:proofs}` of `arXiv:2610.36350v2`
(`research_v2.tex`):

1. **Cholesky–spectral simultaneous diagonalisation without commutativity
   (`\label{thm:joint-diag}`)**: given `H ∈ 𝕊₊₊ᵈ` and `SigmaMat ∈ 𝕊₊ᵈ` (in particular under
   `\label{ass:reg}`, `IsRegular`), taking the unique lower-triangular positive-diagonal Cholesky
   factor `L` (`H = L Lᵀ`, via `TauCeti.cholesky` and `choleskySpectralDiag_chol_unique`) and the
   spectral decomposition `S = L⁻¹ SigmaMat L⁻ᵀ = U Λ Uᵀ` yields the invertible matrix
   `T = L⁻ᵀ U` (`T⁻¹ = Uᵀ Lᵀ`) and nonnegative generalized eigenvalues `λ_j ≥ 0` satisfying
   `xᵀ H x = ‖T⁻¹ x‖₂²` and `xᵀ SigmaMat x = ∑ j, λ_j (T⁻¹ x)_j²` for all `x ∈ ℝᵈ`.
2. **Rotated second-order cone lifting (`\label{eq:socp-relax}`)**: the lifted variable
   `z_j ≥ y_j²` is explicitly characterized via `ProperCone.rotatedSecondOrderCone ℝ`
   (specifically `(z_j, 1/2, y_j) ∈ rotatedSecondOrderCone ℝ ↔ y_j² ≤ z_j`), and the
   Dinkelbach objective transforms in `y = T⁻¹ x` into
   `∑ j, (λ_j - ρ) y_j² + inner ℝ (Tᵀ r(ρ)) y + s(ρ)`.
3. **Exactness, unboundedness errata, and closed-form duality gap (`\label{thm:socp-exact}`,
   `\label{cor:exact-regime}`)**:
   - Part (a) exactness: when `λ_j ≥ ρ` for all `j`, the relaxation is exact on the natural
     lifted domain `{ (y, z) | T y ∈ X ∧ ∀ j, y_j² ≤ z_j }`, achieving `z⋆_j = (y⋆_j)²`
     whenever `λ_j > ρ` while the tight lift `(y⋆, j ↦ (y⋆_j)²)` is always optimal
     (`socp_relaxation_exact_of_ge`), whereas strict slack `z⋆_j > (y⋆_j)²` can occur when
     `λ_j = ρ` (`exists_regular_socp_slack_at_zero_coeff`).
   - Counterexample for literal `\label{eq:socp-relax}` / `\label{thm:socp-exact}(b)`: without an
     upper bound `z_j ≤ R_T²` on lifted variables in `\label{eq:socp-relax}`, whenever
     `∃ j, λ_j < ρ`, taking `z_j → +∞` drives the literal objective to `-∞`, witnessed on the
     non-commuting 2D model `noncommutingAgentParams`
     (`exists_regular_literal_socp_unbounded_below`).
   - Repaired Part (b) closed-form gap bound on the box-bounded relaxation `y_j² ≤ z_j ≤ R_T²`
     (`socp_bounded_duality_gap_bound`, `socp_duality_gap_bound_of_isCompact` with
     `R_T = maxTransformedInfNorm p D`):
     `0 ≤ ψ(ρ) - ψ_relax(ρ) ≤ R_T² ∑_{j ∈ J₋(ρ)} |λ_j - ρ|`, together with an explicit witness
     `socpBoundedValue p D 1 2 < dinkelbachValue p 2` refuting the reversed sign in
     `\label{eq:err-bound}` (`exists_regular_socpBoundedValue_lt_dinkelbachValue`).
   - Sufficient exactness regime (`\label{cor:exact-regime}`): along a monotone decreasing
     Dinkelbach sequence `ρ_k ≥ ρ⋆`, exactness at `ρ_k` holds whenever `∀ j, λ_j ≥ ρ_0`, whereas
     `λ_j ≥ ρ⋆` alone does not guarantee `λ_j ≥ ρ_0` at early iterates `ρ_0 > ρ⋆`
     (`exists_dinkelbach_init_violating_exactness_above_opt`).

## Main declarations

- `Papers.«arxiv-2610.36350».CholeskySpectralDiag`,
  `Papers.«arxiv-2610.36350».choleskySpectralDiag`,
  `Papers.«arxiv-2610.36350».choleskySpectralDiag_chol_unique`.
- `Papers.«arxiv-2610.36350».simultaneous_diagonalization_of_posDef_posSemidef`,
  `Papers.«arxiv-2610.36350».AgentParams.simultaneous_diagonalization`.
- `Papers.«arxiv-2610.36350».mem_rotatedSecondOrderCone_sq_iff`,
  `Papers.«arxiv-2610.36350».socpRelaxObjective`, `Papers.«arxiv-2610.36350».socpFeasibleSet`,
  `Papers.«arxiv-2610.36350».socpBoundedFeasibleSet`, `Papers.«arxiv-2610.36350».negEigenIndexSet`,
  `Papers.«arxiv-2610.36350».dinkelbachValue`, `Papers.«arxiv-2610.36350».socpBoundedValue`,
  `Papers.«arxiv-2610.36350».maxTransformedInfNorm`.
- `Papers.«arxiv-2610.36350».socp_relaxation_exact_of_ge`,
  `Papers.«arxiv-2610.36350».exists_regular_socp_slack_at_zero_coeff`,
  `Papers.«arxiv-2610.36350».literal_socp_unbounded_below_of_neg_index`,
  `Papers.«arxiv-2610.36350».exists_regular_literal_socp_unbounded_below`,
  `Papers.«arxiv-2610.36350».socp_bounded_duality_gap_bound`,
  `Papers.«arxiv-2610.36350».socp_duality_gap_bound_of_isCompact`,
  `Papers.«arxiv-2610.36350».exists_regular_socpBoundedValue_lt_dinkelbachValue`,
  `Papers.«arxiv-2610.36350».socp_exact_along_dinkelbach_of_init_le`,
  `Papers.«arxiv-2610.36350».exists_dinkelbach_init_violating_exactness_above_opt`.

## Source correspondence

- `\label{thm:joint-diag}`: `choleskySpectralDiag`, `choleskySpectralDiag_chol_unique`,
  `simultaneous_diagonalization_of_posDef_posSemidef`, `AgentParams.simultaneous_diagonalization`.
- `\label{eq:dink-y}`, `\label{eq:socp-relax}`: `dinkelbachTransformedObjective`,
  `socpRelaxObjective`, `mem_rotatedSecondOrderCone_sq_iff`, `socpFeasibleSet`,
  `socpBoundedFeasibleSet`.
- `\label{thm:socp-exact}`, `\label{eq:err-bound}`: `socp_relaxation_exact_of_ge`,
  `exists_regular_socp_slack_at_zero_coeff`, `literal_socp_unbounded_below_of_neg_index`,
  `exists_regular_literal_socp_unbounded_below`, `socp_bounded_duality_gap_bound`,
  `maxTransformedInfNorm`, `socp_duality_gap_bound_of_isCompact`,
  `exists_regular_socpBoundedValue_lt_dinkelbachValue`.
- `\label{cor:exact-regime}`: `socp_exact_along_dinkelbach_of_init_le`,
  `exists_dinkelbach_init_violating_exactness_above_opt`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2610_36350

noncomputable section

/-! ### Cholesky–Spectral Simultaneous Diagonalisation (`\label{thm:joint-diag}`) -/

section SimultaneousDiagonalization

/-- Bundled Cholesky–spectral simultaneous diagonalisation of `(SigmaMat, H)` with `H ∈ 𝕊₊₊ᵈ` and
`SigmaMat ∈ 𝕊₊ᵈ`: Cholesky factor `L` (`H = L Lᵀ`), congruent symmetric PSD matrix
`S = L⁻¹ SigmaMat L⁻ᵀ`, orthogonal eigenvector matrix `U`, nonnegative eigenvalues `λ_j ≥ 0`,
and invertible transform `T = L⁻ᵀ U` with `T⁻¹ = Uᵀ Lᵀ`. -/
structure CholeskySpectralDiag (d : ℕ) (SigmaMat H : Matrix (Fin d) (Fin d) ℝ) where
  /-- Lower-triangular positive-diagonal Cholesky factor `L` with `L * Lᵀ = H`. -/
  chol : Matrix (Fin d) (Fin d) ℝ
  /-- `L` is lower triangular. -/
  chol_isLowerTriangular : chol.IsLowerTriangular
  /-- `L` has strictly positive diagonal entries. -/
  chol_diag_pos : ∀ j : Fin d, 0 < chol j j
  /-- Cholesky reconstruction `L * Lᵀ = H`. -/
  chol_mul_transpose : chol * cholᵀ = H
  /-- Orthogonal matrix `U` diagonalizing `S = L⁻¹ SigmaMat L⁻ᵀ`. -/
  orth : Matrix (Fin d) (Fin d) ℝ
  /-- Orthogonality `Uᵀ * U = 1`. -/
  orth_transpose_mul_self : orthᵀ * orth = 1
  /-- Orthogonality `U * Uᵀ = 1`. -/
  orth_mul_transpose_self : orth * orthᵀ = 1
  /-- Generalized eigenvalues `λ_j` of `S = L⁻¹ SigmaMat L⁻ᵀ`. -/
  eigenvalues : Fin d → ℝ
  /-- Nonnegativity `λ_j ≥ 0` since `SigmaMat ∈ 𝕊₊ᵈ`. -/
  eigenvalues_nonneg : ∀ j : Fin d, 0 ≤ eigenvalues j
  /-- Spectral factorization `L⁻¹ * SigmaMat * (L⁻¹)ᵀ = U * diag(λ) * Uᵀ`. -/
  spectral_eq : chol⁻¹ * SigmaMat * (chol⁻¹)ᵀ = orth * Matrix.diagonal eigenvalues * orthᵀ
  /-- Simultaneous diagonalizing transform `T = (L⁻¹)ᵀ * U`. -/
  transform : Matrix (Fin d) (Fin d) ℝ
  /-- Explicit formula `T = (L⁻¹)ᵀ * U`. -/
  transform_eq : transform = (chol⁻¹)ᵀ * orth
  /-- Inverse transform `T⁻¹ = Uᵀ * Lᵀ`. -/
  transformInv : Matrix (Fin d) (Fin d) ℝ
  /-- Explicit formula `T⁻¹ = Uᵀ * Lᵀ`. -/
  transformInv_eq : transformInv = orthᵀ * cholᵀ
  /-- Left inverse `T⁻¹ * T = 1`. -/
  transformInv_mul_transform : transformInv * transform = 1
  /-- Right inverse `T * T⁻¹ = 1`. -/
  transform_mul_transformInv : transform * transformInv = 1
  /-- Congruence of `H`: `Tᵀ * H * T = 1`. -/
  congruence_cost : transformᵀ * H * transform = 1
  /-- Congruence of `SigmaMat`: `Tᵀ * SigmaMat * T = diag(λ)`. -/
  congruence_sigma : transformᵀ * SigmaMat * transform = Matrix.diagonal eigenvalues

/-- Construct the canonical Cholesky–spectral simultaneous diagonalisation of any pair
`(SigmaMat, H)` with `H.PosDef` and `SigmaMat.PosSemidef` (`\label{thm:joint-diag}`). -/
def choleskySpectralDiag {d : ℕ} {SigmaMat H : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaMat.PosSemidef) (hH : H.PosDef) : CholeskySpectralDiag d SigmaMat H := by
  let Hpos : TauCeti.PosDefMatrix d :=
    ⟨⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH.isHermitian⟩, hH⟩
  let Lsub := TauCeti.cholesky Hpos
  let L : Matrix (Fin d) (Fin d) ℝ := Lsub.1
  have hLtri : L.IsLowerTriangular := Lsub.2.1
  have hLpos : ∀ j, 0 < L j j := Lsub.2.2
  have hLmul : L * Lᵀ = H := TauCeti.cholesky_mul_transpose Hpos
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hLtri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hLpos j).ne'
  have hLinv_mul : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hLdet
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hLt_mul_inv : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLinv_mul, Matrix.transpose_one]
  have hLinvt_mul : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL_mul_inv, Matrix.transpose_one]
  let S : Matrix (Fin d) (Fin d) ℝ := L⁻¹ * SigmaMat * (L⁻¹)ᵀ
  have hSpsd : S.PosSemidef := by
    have h1 := hSigma.mul_mul_conjTranspose_same L⁻¹
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hSherm : S.IsHermitian := hSpsd.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hSherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hSherm.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    have hu := Unitary.coe_star_mul_self hSherm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hUUt : U * Uᵀ = 1 := by
    have hu := Unitary.coe_mul_star_self hSherm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have hsp := hSherm.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using hsp
  have hlam : ∀ j, 0 ≤ lam j := fun j ↦ hSpsd.eigenvalues_nonneg j
  let T : Matrix (Fin d) (Fin d) ℝ := (L⁻¹)ᵀ * U
  let Tinv : Matrix (Fin d) (Fin d) ℝ := Uᵀ * Lᵀ
  have hTinvT : Tinv * T = 1 := by
    calc Tinv * T = Uᵀ * (Lᵀ * (L⁻¹)ᵀ) * U := by simp only [Tinv, T, Matrix.mul_assoc]
      _ = Uᵀ * 1 * U := by rw [hLt_mul_inv]
      _ = 1 := by rw [Matrix.mul_one, hUtU]
  have hTTinv : T * Tinv = 1 := by
    calc T * Tinv = (L⁻¹)ᵀ * (U * Uᵀ) * Lᵀ := by simp only [Tinv, T, Matrix.mul_assoc]
      _ = (L⁻¹)ᵀ * 1 * Lᵀ := by rw [hUUt]
      _ = 1 := by rw [Matrix.mul_one, hLinvt_mul]
  have hcongH : Tᵀ * H * T = 1 := by
    calc Tᵀ * H * T
        = (Uᵀ * L⁻¹) * (L * Lᵀ) * ((L⁻¹)ᵀ * U) := by
          simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, hLmul]
      _ = Uᵀ * ((L⁻¹ * L) * (Lᵀ * (L⁻¹)ᵀ)) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (1 * 1) * U := by rw [hLinv_mul, hLt_mul_inv]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_one, hUtU]
  have hcongSigma : Tᵀ * SigmaMat * T = Matrix.diagonal lam := by
    calc Tᵀ * SigmaMat * T
        = Uᵀ * (L⁻¹ * SigmaMat * (L⁻¹)ᵀ) * U := by
          simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U := by
          rw [show L⁻¹ * SigmaMat * (L⁻¹)ᵀ = S from rfl, hspec]
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  exact
    { chol := L
      chol_isLowerTriangular := hLtri
      chol_diag_pos := hLpos
      chol_mul_transpose := hLmul
      orth := U
      orth_transpose_mul_self := hUtU
      orth_mul_transpose_self := hUUt
      eigenvalues := lam
      eigenvalues_nonneg := hlam
      spectral_eq := hspec
      transform := T
      transform_eq := rfl
      transformInv := Tinv
      transformInv_eq := rfl
      transformInv_mul_transform := hTinvT
      transform_mul_transformInv := hTTinv
      congruence_cost := hcongH
      congruence_sigma := hcongSigma }

/-- Uniqueness of the Cholesky factor `L` in `\label{thm:joint-diag}` (`\label{app:proofs}`): any
lower-triangular matrix `L'` with strictly positive diagonal entries satisfying `L' * L'ᵀ = H`
equals `(choleskySpectralDiag hSigma hH).chol`. -/
theorem choleskySpectralDiag_chol_unique {d : ℕ} {SigmaMat H : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaMat.PosSemidef) (hH : H.PosDef) {L' : Matrix (Fin d) (Fin d) ℝ}
    (hL'_tri : L'.IsLowerTriangular) (hL'_pos : ∀ j : Fin d, 0 < L' j j)
    (hL'_mul : L' * L'ᵀ = H) :
    L' = (choleskySpectralDiag hSigma hH).chol := by
  let Hpos : TauCeti.PosDefMatrix d :=
    ⟨⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH.isHermitian⟩, hH⟩
  let D := choleskySpectralDiag hSigma hH
  have h1 := TauCeti.eq_cholesky_of_mul_transpose_self_eq Hpos ⟨L', hL'_tri, hL'_pos⟩ hL'_mul
  have h2 := TauCeti.eq_cholesky_of_mul_transpose_self_eq Hpos
    ⟨D.chol, D.chol_isLowerTriangular, D.chol_diag_pos⟩ D.chol_mul_transpose
  exact congrArg Subtype.val (h1.trans h2.symm)

namespace CholeskySpectralDiag

variable {d : ℕ} {SigmaMat H : Matrix (Fin d) (Fin d) ℝ} (D : CholeskySpectralDiag d SigmaMat H)

/-- Forward change of coordinates `x = T y`. -/
def toOrig (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  D.transform.toEuclideanLin y

@[simp]
lemma toOrig_zero : D.toOrig 0 = 0 := map_zero _

/-- Inverse change of coordinates `y = T⁻¹ x`. -/
def toDiag (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  D.transformInv.toEuclideanLin x

@[simp]
lemma toOrig_toDiag (x : EuclideanSpace ℝ (Fin d)) : D.toOrig (D.toDiag x) = x := by
  have h1 : D.toOrig (D.toDiag x) = (D.transform * D.transformInv).toEuclideanLin x := by
    rw [toOrig, toDiag, Matrix.mul_toEuclideanLin_apply]
  rw [h1, D.transform_mul_transformInv]
  ext j
  simp [Matrix.toEuclideanLin]

@[simp]
lemma toDiag_toOrig (y : EuclideanSpace ℝ (Fin d)) : D.toDiag (D.toOrig y) = y := by
  have h1 : D.toDiag (D.toOrig y) = (D.transformInv * D.transform).toEuclideanLin y := by
    rw [toOrig, toDiag, Matrix.mul_toEuclideanLin_apply]
  rw [h1, D.transformInv_mul_transform]
  ext j
  simp [Matrix.toEuclideanLin]

/-- Continuous linear equivalence between `y`-coordinates and `x`-coordinates induced by `T`. -/
def coordEquiv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := D.transform.toEuclideanLin
  invFun := D.transformInv.toEuclideanLin
  left_inv := D.toDiag_toOrig
  right_inv := D.toOrig_toDiag
  continuous_toFun := D.transform.toEuclideanLin.continuous_of_finiteDimensional
  continuous_invFun := D.transformInv.toEuclideanLin.continuous_of_finiteDimensional

/-- Cost quadratic identity `(T y)ᵀ H (T y) = ‖y‖₂²` (`\label{eq:simul-diag}`). -/
theorem quadForm_cost_toOrig (y : EuclideanSpace ℝ (Fin d)) :
    quadForm H (D.toOrig y) = ‖y‖ ^ 2 := by
  calc quadForm H (D.toOrig y)
      = inner ℝ (D.transform.toEuclideanLin y) (H.toEuclideanLin (D.transform.toEuclideanLin y)) :=
        rfl
    _ = inner ℝ y (D.transformᵀ.toEuclideanLin
          (H.toEuclideanLin (D.transform.toEuclideanLin y))) := by
        rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose D.transform,
          real_inner_comm]
    _ = inner ℝ y ((D.transformᵀ * H * D.transform).toEuclideanLin y) := by
        simp only [Matrix.mul_toEuclideanLin_apply]
    _ = ‖y‖ ^ 2 := by rw [D.congruence_cost, ← quadForm_apply, quadForm_one]

/-- Cost quadratic identity in `x`: `xᵀ H x = ‖T⁻¹ x‖₂²` (`\label{eq:simul-diag}`). -/
theorem quadForm_cost_eq_norm_toDiag_sq (x : EuclideanSpace ℝ (Fin d)) :
    quadForm H x = ‖D.toDiag x‖ ^ 2 := by
  conv_lhs => rw [← D.toOrig_toDiag x]
  exact D.quadForm_cost_toOrig (D.toDiag x)

/-- Risk quadratic identity `(T y)ᵀ SigmaMat (T y) = ∑ j, λ_j y_j²` (`\label{eq:simul-diag}`). -/
theorem quadForm_sigma_toOrig (y : EuclideanSpace ℝ (Fin d)) :
    quadForm SigmaMat (D.toOrig y) = ∑ j : Fin d, D.eigenvalues j * (y.ofLp j) ^ 2 := by
  calc quadForm SigmaMat (D.toOrig y)
      = inner ℝ (D.transform.toEuclideanLin y)
          (SigmaMat.toEuclideanLin (D.transform.toEuclideanLin y)) := rfl
    _ = inner ℝ y (D.transformᵀ.toEuclideanLin
          (SigmaMat.toEuclideanLin (D.transform.toEuclideanLin y))) := by
        rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose D.transform,
          real_inner_comm]
    _ = inner ℝ y ((D.transformᵀ * SigmaMat * D.transform).toEuclideanLin y) := by
        simp only [Matrix.mul_toEuclideanLin_apply]
    _ = quadForm (Matrix.diagonal D.eigenvalues) y := by rw [D.congruence_sigma]; rfl
    _ = ∑ j : Fin d, D.eigenvalues j * (y.ofLp j) ^ 2 := quadForm_diagonal D.eigenvalues y

/-- Risk quadratic identity in `x`: `xᵀ SigmaMat x = ∑ j, λ_j (T⁻¹ x)_j²`
(`\label{eq:simul-diag}`). -/
theorem quadForm_sigma_eq_sum_toDiag (x : EuclideanSpace ℝ (Fin d)) :
    quadForm SigmaMat x = ∑ j : Fin d, D.eigenvalues j * ((D.toDiag x).ofLp j) ^ 2 := by
  conv_lhs => rw [← D.toOrig_toDiag x]
  exact D.quadForm_sigma_toOrig (D.toDiag x)

/-- The matrix `T = L⁻ᵀ U` is invertible (`IsUnit T.det`). -/
theorem isUnit_transform_det : IsUnit D.transform.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h1 : (D.transformInv * D.transform).det = 1 := by
    rw [D.transformInv_mul_transform, Matrix.det_one]
  rw [Matrix.det_mul, h0, mul_zero] at h1
  exact zero_ne_one h1

end CholeskySpectralDiag

/-- **Simultaneous diagonalisation without commutativity (`\label{thm:joint-diag}`)**:
for any `H ∈ 𝕊₊₊ᵈ` and `SigmaMat ∈ 𝕊₊ᵈ`, there exist an invertible matrix `T ∈ ℝ^{d×d}`
(`T = L⁻ᵀ U`) and nonnegative scalars `λ_1, …, λ_d ≥ 0` such that `y = T⁻¹ x` satisfies
`xᵀ H x = ‖y‖₂²` and `xᵀ SigmaMat x = ∑ j, λ_j y_j²` for every `x ∈ ℝᵈ`. -/
theorem simultaneous_diagonalization_of_posDef_posSemidef {d : ℕ}
    {SigmaMat H : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaMat.PosSemidef) (hH : H.PosDef) :
    ∃ (T Tinv : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Tinv * T = 1 ∧ T * Tinv = 1 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        quadForm H x = ‖Tinv.toEuclideanLin x‖ ^ 2 ∧
        quadForm SigmaMat x = ∑ j : Fin d, lam j * ((Tinv.toEuclideanLin x).ofLp j) ^ 2) := by
  let D := choleskySpectralDiag hSigma hH
  refine ⟨D.transform, D.transformInv, D.eigenvalues, D.transformInv_mul_transform,
    D.transform_mul_transformInv, D.eigenvalues_nonneg, fun x ↦
      ⟨D.quadForm_cost_eq_norm_toDiag_sq x, D.quadForm_sigma_eq_sum_toDiag x⟩⟩

/-- Specialization of `\label{thm:joint-diag}` to any `AgentParams` satisfying `\label{ass:reg}`
(`IsRegular`). -/
theorem AgentParams.simultaneous_diagonalization {d : ℕ} {p : AgentParams d}
    (hreg : p.IsRegular) :
    ∃ (T Tinv : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Tinv * T = 1 ∧ T * Tinv = 1 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        quadForm p.costMat x = ‖Tinv.toEuclideanLin x‖ ^ 2 ∧
        quadForm p.sigma x = ∑ j : Fin d, lam j * ((Tinv.toEuclideanLin x).ofLp j) ^ 2) :=
  simultaneous_diagonalization_of_posDef_posSemidef hreg.sigma_posSemidef hreg.costMat_posDef

end SimultaneousDiagonalization

/-! ### Rotated Second-Order Cone Lifting and Exactness / Gap Bounds (`\label{thm:socp-exact}`) -/

section SOCPRelaxation

/-- Rotated second-order cone representation of the convex quadratic lifting constraint `y² ≤ z`:
`(z, 1/2, y) ∈ ProperCone.rotatedSecondOrderCone ℝ` iff `y² ≤ z` (`\label{eq:socp-relax}`). -/
theorem mem_rotatedSecondOrderCone_sq_iff (y z : ℝ) :
    WithLp.toLp 2 (WithLp.toLp 2 (z, (1 / 2 : ℝ)), y) ∈ ProperCone.rotatedSecondOrderCone ℝ ↔
      y ^ 2 ≤ z := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  change 0 ≤ z ∧ 0 ≤ (1 / 2 : ℝ) ∧ ‖y‖ ^ 2 ≤ 2 * z * (1 / 2) ↔ y ^ 2 ≤ z
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨_, _, hle⟩
    linarith
  · intro hle
    exact ⟨(sq_nonneg y).trans hle, by norm_num, by linarith⟩

/-- Transformed Dinkelbach linear vector `r̃(ρ) = Tᵀ (a - ρ c)` (`\label{eq:dink-y}`). -/
def transformedLin {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  D.transformᵀ.toEuclideanLin (p.dinkelbachLin ρ)

/-- Transformed Dinkelbach objective in `y`-coordinates (`\label{eq:dink-y}`):
`∑ j, (λ_j - ρ) y_j² + inner ℝ (r̃(ρ)) y + s(ρ)`. -/
def dinkelbachTransformedObjective {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin d, (D.eigenvalues j - ρ) * (y.ofLp j) ^ 2) +
    inner ℝ (transformedLin p D ρ) y + p.dinkelbachConst ρ

/-- Exact identity `dinkelbachObjective ρ (T y) = dinkelbachTransformedObjective p D ρ y`
(`\label{eq:dink-y}`). -/
theorem dinkelbachObjective_toOrig_eq_transformed {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    p.dinkelbachObjective ρ (D.toOrig y) = dinkelbachTransformedObjective p D ρ y := by
  rw [p.dinkelbachObjective_eq_quad, AgentParams.dinkelbachMatrix_def, quadForm_sub,
    quadForm_smul, D.quadForm_sigma_toOrig, D.quadForm_cost_toOrig,
    EuclideanSpace.norm_sq_eq]
  have hlin : inner ℝ (p.dinkelbachLin ρ) (D.toOrig y) = inner ℝ (transformedLin p D ρ) y := by
    rw [CholeskySpectralDiag.toOrig,
      Matrix.inner_toEuclideanLin_eq_inner_transpose D.transform, transformedLin]
  have hsum : (∑ j : Fin d, D.eigenvalues j * (y.ofLp j) ^ 2) -
      ρ * (∑ j : Fin d, ‖y.ofLp j‖ ^ 2) =
      ∑ j : Fin d, (D.eigenvalues j - ρ) * (y.ofLp j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [dinkelbachTransformedObjective, hlin]
  linarith

/-- Lifted SOCP relaxation objective (`\label{eq:socp-relax}`):
`∑ j, (λ_j - ρ) z_j + inner ℝ (r̃(ρ)) y + s(ρ)`. -/
def socpRelaxObjective {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ)
    (yz : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) : ℝ :=
  (∑ j : Fin d, (D.eigenvalues j - ρ) * yz.2 j) +
    inner ℝ (transformedLin p D ρ) yz.1 + p.dinkelbachConst ρ

/-- Definitional unfolding of `socpRelaxObjective`. -/
lemma socpRelaxObjective_def {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ) :
    socpRelaxObjective p D ρ =
      fun yz ↦ (∑ j : Fin d, (D.eigenvalues j - ρ) * yz.2 j) +
        inner ℝ (transformedLin p D ρ) yz.1 + p.dinkelbachConst ρ := rfl

@[simp, grind =]
lemma socpRelaxObjective_apply {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ)
    (yz : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) :
    socpRelaxObjective p D ρ yz =
      (∑ j : Fin d, (D.eigenvalues j - ρ) * yz.2 j) +
        inner ℝ (transformedLin p D ρ) yz.1 + p.dinkelbachConst ρ := rfl

/-- Evaluating the lifted objective on the lifted graph `(y, j ↦ y_j²)` recovers
`dinkelbachObjective ρ (T y)`. -/
theorem socpRelaxObjective_sq_eq_dinkelbach {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    socpRelaxObjective p D ρ (y, fun j ↦ (y.ofLp j) ^ 2) =
      p.dinkelbachObjective ρ (D.toOrig y) := by
  rw [dinkelbachObjective_toOrig_eq_transformed, dinkelbachTransformedObjective,
    socpRelaxObjective_apply]

/-- Literal SOCP feasible set from `\label{eq:socp-relax}`:
`{(y, z) | T y ∈ X ∧ ∀ j, (z_j, 1/2, y_j) ∈ rotatedSecondOrderCone ℝ}`. -/
def socpFeasibleSet {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) :=
  {yz | D.toOrig yz.1 ∈ p.feasible ∧
    ∀ j : Fin d, WithLp.toLp 2 (WithLp.toLp 2 (yz.2 j, (1 / 2 : ℝ)), yz.1.ofLp j) ∈
      ProperCone.rotatedSecondOrderCone ℝ}

/-- Membership characterization of `socpFeasibleSet`. -/
@[simp, grind =]
theorem mem_socpFeasibleSet_iff {d : ℕ} {p : AgentParams d}
    {D : CholeskySpectralDiag d p.sigma p.costMat}
    {yz : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)} :
    yz ∈ socpFeasibleSet p D ↔ D.toOrig yz.1 ∈ p.feasible ∧ ∀ j, (yz.1.ofLp j) ^ 2 ≤ yz.2 j := by
  simp only [socpFeasibleSet, Set.mem_ofPred_eq, mem_rotatedSecondOrderCone_sq_iff]

/-- Box-bounded SOCP feasible set with upper bound `z_j ≤ R_T²` (as used in the proof of
`\label{thm:socp-exact}(b)` in `\label{app:proofs}`). -/
def socpBoundedFeasibleSet {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (RT : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) :=
  {yz | yz ∈ socpFeasibleSet p D ∧ ∀ j : Fin d, yz.2 j ≤ RT ^ 2}

/-- Membership characterization of `socpBoundedFeasibleSet`. -/
@[simp, grind =]
theorem mem_socpBoundedFeasibleSet_iff {d : ℕ} {p : AgentParams d}
    {D : CholeskySpectralDiag d p.sigma p.costMat} {RT : ℝ}
    {yz : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)} :
    yz ∈ socpBoundedFeasibleSet p D RT ↔
      D.toOrig yz.1 ∈ p.feasible ∧ ∀ j, (yz.1.ofLp j) ^ 2 ≤ yz.2 j ∧ yz.2 j ≤ RT ^ 2 := by
  simp only [socpBoundedFeasibleSet, Set.mem_ofPred_eq, mem_socpFeasibleSet_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun j ↦ ⟨h2 j, h3 j⟩⟩,
    fun ⟨h1, h23⟩ ↦ ⟨⟨h1, fun j ↦ (h23 j).1⟩, fun j ↦ (h23 j).2⟩⟩

/-- Convexity of `socpFeasibleSet p D` whenever `p.feasible` is convex. -/
theorem convex_socpFeasibleSet {d : ℕ} {p : AgentParams d}
    (D : CholeskySpectralDiag d p.sigma p.costMat) (hX : Convex ℝ p.feasible) :
    Convex ℝ (socpFeasibleSet p D) := by
  intro u hu v hv a b ha hb hab
  rw [mem_socpFeasibleSet_iff] at hu hv ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · change D.toOrig (a • u.1 + b • v.1) ∈ p.feasible
    have hlin : D.toOrig (a • u.1 + b • v.1) = a • D.toOrig u.1 + b • D.toOrig v.1 := by
      simp [CholeskySpectralDiag.toOrig, map_add, map_smul]
    rw [hlin]
    exact hX hu.1 hv.1 ha hb hab
  · change (a * u.1.ofLp j + b * v.1.ofLp j) ^ 2 ≤ a * u.2 j + b * v.2 j
    have hconv_sq : (a * u.1.ofLp j + b * v.1.ofLp j) ^ 2 ≤
        a * (u.1.ofLp j) ^ 2 + b * (v.1.ofLp j) ^ 2 := by
      have hdiff : a * (u.1.ofLp j) ^ 2 + b * (v.1.ofLp j) ^ 2 -
          (a * u.1.ofLp j + b * v.1.ofLp j) ^ 2 =
          a * b * (u.1.ofLp j - v.1.ofLp j) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']
        ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u.1.ofLp j - v.1.ofLp j))]
    exact hconv_sq.trans (add_le_add (mul_le_mul_of_nonneg_left (hu.2 j) ha)
      (mul_le_mul_of_nonneg_left (hv.2 j) hb))

/-- Convexity of `socpBoundedFeasibleSet p D RT` whenever `p.feasible` is convex. -/
theorem convex_socpBoundedFeasibleSet {d : ℕ} {p : AgentParams d}
    (D : CholeskySpectralDiag d p.sigma p.costMat) (RT : ℝ) (hX : Convex ℝ p.feasible) :
    Convex ℝ (socpBoundedFeasibleSet p D RT) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_socpFeasibleSet D hX hu.1 hv.1 ha hb hab, fun j ↦ ?_⟩
  change a * u.2 j + b * v.2 j ≤ RT ^ 2
  have hle := add_le_add (mul_le_mul_of_nonneg_left (hu.2 j) ha)
    (mul_le_mul_of_nonneg_left (hv.2 j) hb)
  simpa [← add_mul, hab] using hle

/-- Index set `J₋(ρ) = {j : λ_j - ρ < 0}` of negative quadratic coefficients
(`\label{thm:socp-exact}`). -/
def negEigenIndexSet {d : ℕ} (lam : Fin d → ℝ) (ρ : ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ lam j - ρ < 0

@[simp, grind =]
theorem mem_negEigenIndexSet_iff {d : ℕ} {lam : Fin d → ℝ} {ρ : ℝ} {j : Fin d} :
    j ∈ negEigenIndexSet lam ρ ↔ lam j < ρ := by
  simp [negEigenIndexSet]

/-- Exact Dinkelbach value `ψ(ρ) = sInf ((p.dinkelbachObjective ρ) '' p.feasible)`. -/
def dinkelbachValue {d : ℕ} (p : AgentParams d) (ρ : ℝ) : ℝ :=
  sInf (p.dinkelbachObjective ρ '' p.feasible)

/-- Relaxed SOCP value on the box-bounded feasible set
`ψ_relax(ρ) = sInf (socpRelaxObjective p D ρ '' socpBoundedFeasibleSet p D RT)`. -/
def socpBoundedValue {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (RT ρ : ℝ) : ℝ :=
  sInf (socpRelaxObjective p D ρ '' socpBoundedFeasibleSet p D RT)

/-- Coordinate infinity norm `sSup (Set.range fun j ↦ |y_j|)` in `y`-coordinates. -/
def transformedInfNorm {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range fun j : Fin d ↦ |y.ofLp j|)

/-- For every coordinate `j`, `|y_j| ≤ transformedInfNorm y`. -/
theorem abs_le_transformedInfNorm {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |y.ofLp j| ≤ transformedInfNorm y :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)

/-- For every coordinate `j`, `(y_j)² ≤ (transformedInfNorm y)²`. -/
theorem sq_le_transformedInfNorm_sq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (y.ofLp j) ^ 2 ≤ (transformedInfNorm y) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_transformedInfNorm y j) 2

/-- Supremum `R_T = sup_{x ∈ X} ‖T⁻¹ x‖_∞` of the transformed infinity norm across `p.feasible`
(`\label{thm:socp-exact}(b)`). -/
def maxTransformedInfNorm {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) : ℝ :=
  sSup ((fun x ↦ transformedInfNorm (D.toDiag x)) '' p.feasible)

/-- Definitional unfolding of `maxTransformedInfNorm`. -/
lemma maxTransformedInfNorm_def {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) :
    maxTransformedInfNorm p D =
      sSup ((fun x ↦ transformedInfNorm (D.toDiag x)) '' p.feasible) := rfl

/-- **Exactness of SOCP relaxation (`\label{thm:socp-exact}(a)`)**:
when `λ_j ≥ ρ` for all `j`, the lifted relaxation on `socpFeasibleSet p D` is exact:
1. every minimizer `(y⋆, z⋆)` of `socpRelaxObjective p D ρ` over `socpFeasibleSet p D` yields a
   global minimizer `x⋆ = T y⋆` of `p.dinkelbachObjective ρ` over `p.feasible` with equal optimal
   value `socpRelaxObjective p D ρ (y⋆, z⋆) = p.dinkelbachObjective ρ (T y⋆)`;
2. for every index `j` with `λ_j > ρ`, the optimal lifted variable binds tightly:
   `z⋆_j = (y⋆_j)²`;
3. the tight lifted point `(y⋆, j ↦ (y⋆_j)²)` is itself feasible and globally optimal on
   `socpFeasibleSet p D`. -/
theorem socp_relaxation_exact_of_ge {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) {ρ : ℝ}
    (hge : ∀ j : Fin d, ρ ≤ D.eigenvalues j)
    {yzStar : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)}
    (hfeas : yzStar ∈ socpFeasibleSet p D)
    (hmin : IsMinOn (socpRelaxObjective p D ρ) (socpFeasibleSet p D) yzStar) :
    D.toOrig yzStar.1 ∈ p.feasible ∧
      IsMinOn (p.dinkelbachObjective ρ) p.feasible (D.toOrig yzStar.1) ∧
      socpRelaxObjective p D ρ yzStar = p.dinkelbachObjective ρ (D.toOrig yzStar.1) ∧
      (∀ j : Fin d, ρ < D.eigenvalues j → yzStar.2 j = (yzStar.1.ofLp j) ^ 2) ∧
      (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2) ∈ socpFeasibleSet p D ∧
      IsMinOn (socpRelaxObjective p D ρ) (socpFeasibleSet p D)
        (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2) := by
  rw [mem_socpFeasibleSet_iff] at hfeas
  have htight_feas : (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2) ∈ socpFeasibleSet p D :=
    mem_socpFeasibleSet_iff.mpr ⟨hfeas.1, fun _ ↦ le_rfl⟩
  have hle_tight : socpRelaxObjective p D ρ yzStar ≤
      socpRelaxObjective p D ρ (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2) := hmin htight_feas
  have hge_tight : socpRelaxObjective p D ρ (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2) ≤
      socpRelaxObjective p D ρ yzStar := by
    simp only [socpRelaxObjective_apply]
    have hsum : ∑ j : Fin d, (D.eigenvalues j - ρ) * (yzStar.1.ofLp j) ^ 2 ≤
        ∑ j : Fin d, (D.eigenvalues j - ρ) * yzStar.2 j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hfeas.2 j) (sub_nonneg.mpr (hge j))
    linarith
  have heq_val :
      socpRelaxObjective p D ρ yzStar = p.dinkelbachObjective ρ (D.toOrig yzStar.1) := by
    rw [← socpRelaxObjective_sq_eq_dinkelbach p D ρ yzStar.1]
    exact le_antisymm hle_tight hge_tight
  refine ⟨hfeas.1, fun x hx ↦ ?_, heq_val, fun j hj ↦ ?_, htight_feas,
    fun yz hyz ↦ hge_tight.trans (hmin hyz)⟩
  · have hx_feas : (D.toDiag x, fun j ↦ ((D.toDiag x).ofLp j) ^ 2) ∈ socpFeasibleSet p D :=
      mem_socpFeasibleSet_iff.mpr ⟨by simpa using hx, fun _ ↦ le_rfl⟩
    calc p.dinkelbachObjective ρ (D.toOrig yzStar.1)
        = socpRelaxObjective p D ρ yzStar := heq_val.symm
      _ ≤ socpRelaxObjective p D ρ (D.toDiag x, fun j ↦ ((D.toDiag x).ofLp j) ^ 2) := hmin hx_feas
      _ = p.dinkelbachObjective ρ x := by
          rw [socpRelaxObjective_sq_eq_dinkelbach, D.toOrig_toDiag]
  · have hsum_eq : ∑ k : Fin d, (D.eigenvalues k - ρ) * (yzStar.2 k - (yzStar.1.ofLp k) ^ 2) =
        0 := by
      have heq' : socpRelaxObjective p D ρ yzStar -
          socpRelaxObjective p D ρ (yzStar.1, fun k ↦ (yzStar.1.ofLp k) ^ 2) = 0 := by
        rw [socpRelaxObjective_sq_eq_dinkelbach, heq_val, sub_self]
      simp only [socpRelaxObjective_apply] at heq'
      have hsub : (∑ k : Fin d, (D.eigenvalues k - ρ) * yzStar.2 k) -
          (∑ k : Fin d, (D.eigenvalues k - ρ) * (yzStar.1.ofLp k) ^ 2) =
          ∑ k : Fin d, (D.eigenvalues k - ρ) * (yzStar.2 k - (yzStar.1.ofLp k) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ (D.eigenvalues k - ρ) * (yzStar.2 k - (yzStar.1.ofLp k) ^ 2) := fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hge k)) (sub_nonneg.mpr (hfeas.2 k))
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq j (Finset.mem_univ j)
    have hpos : D.eigenvalues j - ρ ≠ 0 := (sub_pos.mpr hj).ne'
    have hdiff0 : yzStar.2 j - (yzStar.1.ofLp j) ^ 2 = 0 :=
      (mul_eq_zero.mp hj0).resolve_left hpos
    linarith

private lemma oneFactor_half_eq_one :
    oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  simp only [oneFactorRiskMatrix_apply, Matrix.cons_val_zero,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  linarith

private lemma eigenvalues_zero_eq_one_of_one {p : AgentParams 1}
    (hSig : p.sigma = 1) (hH : p.costMat = 1)
    (D : CholeskySpectralDiag 1 p.sigma p.costMat) :
    D.eigenvalues 0 = 1 := by
  have hcong : D.transformᵀ * p.sigma * D.transform = 1 := by
    calc D.transformᵀ * p.sigma * D.transform
        = D.transformᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * D.transform :=
          congrArg (fun M ↦ D.transformᵀ * M * D.transform) hSig
      _ = D.transformᵀ * p.costMat * D.transform :=
          congrArg (fun M ↦ D.transformᵀ * M * D.transform) hH.symm
      _ = 1 := D.congruence_cost
  have hdiag : Matrix.diagonal D.eigenvalues = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← D.congruence_sigma, hcong]
  simpa using congrFun (congrFun hdiag 0) 0

private lemma oneFactor_unit_agent_props {p : AgentParams 1}
    (hSig : p.sigma = oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2])
    (hH : p.costMat = Matrix.diagonal ![1]) :
    p.sigma.PosDef ∧ p.IsRegular ∧ p.sigma = 1 ∧ p.costMat = 1 := by
  have hSig_pd : p.sigma.PosDef := by
    rw [hSig]
    exact oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j; norm_num
  have hH_pd : p.costMat.PosDef := by
    rw [hH, Matrix.posDef_diagonal_iff]
    intro j; fin_cases j; norm_num
  have hreg : p.IsRegular :=
    ⟨hH_pd, ![Real.sqrt (1 / 2)], ![1 / 2], fun j ↦ by fin_cases j; norm_num, hSig⟩
  have hH1 : p.costMat = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [hH]
  exact ⟨hSig_pd, hreg, hSig.trans oneFactor_half_eq_one, hH1⟩

/-- **Boundary slack witness at `λ_j = ρ` (`\label{thm:socp-exact}(a)`)**:
on a regular 1D agent (`Σ = b bᵀ + diag(1/2) = I₁` with `b = ![√(1/2)] ≠ 0`, `H = I₁`, `a = 2`,
`α = 1`, `c = 0`, `γ = 1`, `X = polyhedralBox ![1]`), at `ρ = 1 = λ_0`, the lifted point
`(0, fun _ ↦ 1)` minimizes `socpRelaxObjective p D 1` on both `socpFeasibleSet p D` and
`socpBoundedFeasibleSet p D 1`, yet `z⋆_0 = 1 ≠ 0 = (y⋆_0)²`. -/
theorem exists_regular_socp_slack_at_zero_coeff :
    ∃ (p : AgentParams 1) (hreg : p.IsRegular) (ρ : ℝ)
      (yzStar : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ)),
      let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
      p.sigma.PosDef ∧ p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      (∀ j : Fin 1, ρ ≤ D.eigenvalues j) ∧
      yzStar ∈ socpFeasibleSet p D ∧
      yzStar ∈ socpBoundedFeasibleSet p D 1 ∧
      IsMinOn (socpRelaxObjective p D ρ) (socpFeasibleSet p D) yzStar ∧
      IsMinOn (socpRelaxObjective p D ρ) (socpBoundedFeasibleSet p D 1) yzStar ∧
      yzStar.2 0 ≠ (yzStar.1.ofLp 0) ^ 2 := by
  let p : AgentParams 1 :=
    { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
      costMat := Matrix.diagonal ![1]
      numLin := WithLp.toLp 2 ![2]
      numConst := 1
      denLin := 0
      denConst := 1
      feasible := polyhedralBox ![1] }
  obtain ⟨hSig_pd, hreg, hSig1, hH1⟩ := oneFactor_unit_agent_props (p := p) rfl rfl
  let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
  have hlam0 : D.eigenvalues 0 = 1 := eigenvalues_zero_eq_one_of_one hSig1 hH1 D
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x hx ↦ by
    have hx0 := (mem_polyhedralBox_iff.mp hx).1
    exact lt_of_lt_of_le zero_lt_one
      (p.denConst_le_costDenominator_of_nonneg hreg.costMat_posDef.posSemidef (fun _ ↦ le_rfl) hx0)
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin 1), p.dinkelbachObjective 1 x = 2 * x.ofLp 0 :=
    fun x ↦ by
      rw [AgentParams.dinkelbachObjective_apply, AgentParams.riskNumerator_apply,
        AgentParams.costDenominator_apply, hSig1, hH1, quadForm_one, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
        Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, PiLp.zero_apply]
      ring
  have hsocp_eq : ∀ ab : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ),
      socpRelaxObjective p D 1 ab = 2 * (D.toOrig ab.1).ofLp 0 := fun ab ↦ by
    rw [← hobj_eq (D.toOrig ab.1), ← socpRelaxObjective_sq_eq_dinkelbach p D 1 ab.1]
    simp only [socpRelaxObjective_apply, Fin.sum_univ_one, hlam0, sub_self, zero_mul]
  let yzStar : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) := (0, fun _ ↦ 1)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ p.feasible :=
    mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl, fun j ↦ by fin_cases j; norm_num⟩
  have hyz_bdd : yzStar ∈ socpBoundedFeasibleSet p D 1 := by
    rw [mem_socpBoundedFeasibleSet_iff]
    exact ⟨by simpa [yzStar] using h0_mem, fun _ ↦ by simp [yzStar]⟩
  have hyz_feas : yzStar ∈ socpFeasibleSet p D := hyz_bdd.1
  have hyz_min : IsMinOn (socpRelaxObjective p D 1) (socpFeasibleSet p D) yzStar := by
    intro ab hab
    rw [mem_socpFeasibleSet_iff] at hab
    change socpRelaxObjective p D 1 yzStar ≤ socpRelaxObjective p D 1 ab
    rw [hsocp_eq, hsocp_eq]
    simp only [yzStar, CholeskySpectralDiag.toOrig_zero, PiLp.zero_apply, mul_zero]
    have hx0 := (mem_polyhedralBox_iff.mp hab.1).1 0
    linarith
  refine ⟨p, hreg, 1, yzStar, hSig_pd,
    nonempty_polyhedralBox (fun j ↦ by fin_cases j; norm_num),
    isCompact_polyhedralBox _, convex_polyhedralBox _,
    fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos,
    fun j ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change 1 ≤ D.eigenvalues 0
      rw [hlam0],
    hyz_feas, hyz_bdd, hyz_min, fun ab hab ↦ hyz_min hab.1, by simp [yzStar]⟩

/-- **Unboundedness of literal `\label{eq:socp-relax}` when `J₋(ρ) ≠ ∅`**:
without an upper bound `z_j ≤ R_T²` on lifted variables, whenever `p.feasible` is nonempty and
some `j₀` has `λ_{j₀} < ρ`, the literal SOCP relaxation `\label{eq:socp-relax}` attains
arbitrarily negative values (hence has no minimizer). -/
theorem literal_socp_unbounded_below_of_neg_index {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) {ρ : ℝ}
    (hne : p.feasible.Nonempty) {j₀ : Fin d} (hj₀ : D.eigenvalues j₀ < ρ) (M : ℝ) :
    ∃ yz ∈ socpFeasibleSet p D, socpRelaxObjective p D ρ yz < M := by
  obtain ⟨x₀, hx₀⟩ := hne
  let y₀ := D.toDiag x₀
  let base := p.dinkelbachObjective ρ x₀
  have hneg : 0 < ρ - D.eigenvalues j₀ := sub_pos.mpr hj₀
  let t : ℝ := max 0 ((base - M + 1) / (ρ - D.eigenvalues j₀))
  have ht : 0 ≤ t := le_max_left _ _
  let z : Fin d → ℝ := fun j ↦ (y₀.ofLp j) ^ 2 + if j = j₀ then t else 0
  refine ⟨(y₀, z), mem_socpFeasibleSet_iff.mpr ⟨by simpa [y₀] using hx₀, fun j ↦ ?_⟩, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith
  · have hdiff : socpRelaxObjective p D ρ (y₀, z) -
        socpRelaxObjective p D ρ (y₀, fun j ↦ (y₀.ofLp j) ^ 2) =
        (D.eigenvalues j₀ - ρ) * t := by
      simp only [socpRelaxObjective_apply]
      have hsub : (∑ j : Fin d, (D.eigenvalues j - ρ) * z j) -
          (∑ j : Fin d, (D.eigenvalues j - ρ) * (y₀.ofLp j) ^ 2) =
          ∑ j : Fin d, (D.eigenvalues j - ρ) * (if j = j₀ then t else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [z]; ring
      have hsingle : (∑ j : Fin d, (D.eigenvalues j - ρ) * (if j = j₀ then t else 0)) =
          (D.eigenvalues j₀ - ρ) * t := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne'; simp [hne']
        · intro h; exact absurd (Finset.mem_univ j₀) h
      linarith
    have hbase : socpRelaxObjective p D ρ (y₀, fun j ↦ (y₀.ofLp j) ^ 2) = base := by
      rw [socpRelaxObjective_sq_eq_dinkelbach, D.toOrig_toDiag]
    have ht_ge : (base - M + 1) / (ρ - D.eigenvalues j₀) ≤ t := le_max_right _ _
    have hmul : base - M + 1 ≤ (ρ - D.eigenvalues j₀) * t := by
      have := mul_le_mul_of_nonneg_left ht_ge hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne'] at this
    linarith

/-- **Closed-form duality gap bound (`\label{thm:socp-exact}(b)` repaired)**:
let `RT ≥ 0` bound `|(T⁻¹ x)_j| ≤ RT` for every `x ∈ X` (e.g. `R_T = max_{x ∈ X} ‖T⁻¹ x‖_∞` on
compact `X`). Then for the box-bounded relaxation `socpBoundedFeasibleSet p D RT`
(`y_j² ≤ z_j ≤ RT²`), the exact Dinkelbach value `ψ(ρ)` and relaxed value `ψ_relax(ρ)` satisfy
`0 ≤ ψ(ρ) - ψ_relax(ρ) ≤ RT² * ∑_{j ∈ J₋(ρ)} |λ_j - ρ|`. -/
theorem socp_bounded_duality_gap_bound {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) {RT ρ : ℝ}
    (hne : p.feasible.Nonempty)
    (hRT : ∀ x ∈ p.feasible, ∀ j : Fin d, |(D.toDiag x).ofLp j| ≤ RT)
    (hbdd : BddBelow (p.dinkelbachObjective ρ '' p.feasible)) :
    0 ≤ dinkelbachValue p ρ - socpBoundedValue p D RT ρ ∧
      dinkelbachValue p ρ - socpBoundedValue p D RT ρ ≤
        RT ^ 2 * ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, |D.eigenvalues j - ρ| := by
  set G : ℝ := RT ^ 2 * ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, |D.eigenvalues j - ρ|
  have hpointwise : ∀ yz ∈ socpBoundedFeasibleSet p D RT,
      p.dinkelbachObjective ρ (D.toOrig yz.1) - G ≤ socpRelaxObjective p D ρ yz := by
    intro yz hyz
    rw [mem_socpBoundedFeasibleSet_iff] at hyz
    rw [← socpRelaxObjective_sq_eq_dinkelbach p D ρ yz.1]
    simp only [socpRelaxObjective_apply]
    have hdiff : (∑ j : Fin d, (D.eigenvalues j - ρ) * (yz.1.ofLp j) ^ 2) -
        (∑ j : Fin d, (D.eigenvalues j - ρ) * yz.2 j) =
        ∑ j : Fin d, (D.eigenvalues j - ρ) * ((yz.1.ofLp j) ^ 2 - yz.2 j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ j : Fin d,
        (D.eigenvalues j - ρ) * ((yz.1.ofLp j) ^ 2 - yz.2 j) ≤
          if j ∈ negEigenIndexSet D.eigenvalues ρ then
            RT ^ 2 * |D.eigenvalues j - ρ| else 0 := by
      intro j
      have hlo : (yz.1.ofLp j) ^ 2 ≤ yz.2 j := (hyz.2 j).1
      have hhi : yz.2 j ≤ RT ^ 2 := (hyz.2 j).2
      by_cases hj : j ∈ negEigenIndexSet D.eigenvalues ρ
      · simp only [hj, ↓reduceIte]
        have hlt : D.eigenvalues j - ρ < 0 := sub_lt_zero.mpr (mem_negEigenIndexSet_iff.mp hj)
        rw [abs_of_neg hlt]
        have hgap : yz.2 j - (yz.1.ofLp j) ^ 2 ≤ RT ^ 2 := by nlinarith [sq_nonneg (yz.1.ofLp j)]
        have hpos : 0 < -(D.eigenvalues j - ρ) := neg_pos.mpr hlt
        nlinarith
      · simp only [hj, ↓reduceIte]
        have hge : 0 ≤ D.eigenvalues j - ρ :=
          sub_nonneg.mpr (not_lt.mp (by simpa [mem_negEigenIndexSet_iff] using hj))
        exact mul_nonpos_of_nonneg_of_nonpos hge (sub_nonpos.mpr hlo)
    have hsum_le : ∑ j : Fin d, (D.eigenvalues j - ρ) * ((yz.1.ofLp j) ^ 2 - yz.2 j) ≤ G := by
      calc ∑ j : Fin d, (D.eigenvalues j - ρ) * ((yz.1.ofLp j) ^ 2 - yz.2 j)
          ≤ ∑ j : Fin d, if j ∈ negEigenIndexSet D.eigenvalues ρ then
              RT ^ 2 * |D.eigenvalues j - ρ| else 0 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, RT ^ 2 * |D.eigenvalues j - ρ| := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = G := by rw [← Finset.mul_sum]
    linarith
  have hsub_img : p.dinkelbachObjective ρ '' p.feasible ⊆
      socpRelaxObjective p D ρ '' socpBoundedFeasibleSet p D RT := by
    rintro v ⟨x, hx, rfl⟩
    refine ⟨(D.toDiag x, fun j ↦ ((D.toDiag x).ofLp j) ^ 2), ?_, ?_⟩
    · rw [mem_socpBoundedFeasibleSet_iff]
      refine ⟨by simpa using hx, fun j ↦ ⟨le_rfl, ?_⟩⟩
      change ((D.toDiag x).ofLp j) ^ 2 ≤ RT ^ 2
      rw [← sq_abs ((D.toDiag x).ofLp j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRT x hx j) 2
    · rw [socpRelaxObjective_sq_eq_dinkelbach, D.toOrig_toDiag]
  have hne_exact : (p.dinkelbachObjective ρ '' p.feasible).Nonempty := hne.image _
  have hne_relax : (socpRelaxObjective p D ρ '' socpBoundedFeasibleSet p D RT).Nonempty :=
    hne_exact.mono hsub_img
  have hbdd_relax : BddBelow (socpRelaxObjective p D ρ '' socpBoundedFeasibleSet p D RT) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m - G, ?_⟩
    rintro v ⟨yz, hyz, rfl⟩
    have hmem_x : D.toOrig yz.1 ∈ p.feasible := (mem_socpBoundedFeasibleSet_iff.mp hyz).1
    have hmx : m ≤ p.dinkelbachObjective ρ (D.toOrig yz.1) := hm ⟨_, hmem_x, rfl⟩
    linarith [hpointwise yz hyz]
  have hlower : socpBoundedValue p D RT ρ ≤ dinkelbachValue p ρ :=
    csInf_le_csInf hbdd_relax hne_exact hsub_img
  have hupper : dinkelbachValue p ρ - G ≤ socpBoundedValue p D RT ρ := by
    refine le_csInf hne_relax ?_
    rintro v ⟨yz, hyz, rfl⟩
    have hmem_x : D.toOrig yz.1 ∈ p.feasible := (mem_socpBoundedFeasibleSet_iff.mp hyz).1
    have hψ_le : dinkelbachValue p ρ ≤ p.dinkelbachObjective ρ (D.toOrig yz.1) :=
      csInf_le hbdd ⟨_, hmem_x, rfl⟩
    linarith [hpointwise yz hyz]
  exact ⟨by linarith, by linarith⟩

/-- **Compactness-derived duality gap bound (`\label{thm:socp-exact}(b)`)**:
on any nonempty compact `p.feasible` in positive dimension `d`, setting
`RT := maxTransformedInfNorm p D = sup_{x ∈ X} ‖T⁻¹ x‖_∞` yields
`0 ≤ ψ(ρ) - ψ_relax(ρ) ≤ RT² * ∑_{j ∈ J₋(ρ)} |λ_j - ρ|` directly from compactness without
auxiliary scalar or boundedness hypotheses. -/
theorem socp_duality_gap_bound_of_isCompact {d : ℕ} [NeZero d] (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat)
    (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty) (ρ : ℝ) :
    let RT := maxTransformedInfNorm p D
    0 ≤ dinkelbachValue p ρ - socpBoundedValue p D RT ρ ∧
      dinkelbachValue p ρ - socpBoundedValue p D RT ρ ≤
        RT ^ 2 * ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, |D.eigenvalues j - ρ| := by
  have hinf_le_norm : ∀ y : EuclideanSpace ℝ (Fin d), transformedInfNorm y ≤ ‖y‖ := fun y ↦ by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have hnorm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖D.toDiag x‖) :=
    continuous_norm.comp D.coordEquiv.symm.continuous
  obtain ⟨B, hB⟩ := (hcomp.image hnorm_cont).bddAbove
  have hbdd_sup : BddAbove ((fun x ↦ transformedInfNorm (D.toDiag x)) '' p.feasible) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hinf_le_norm (D.toDiag x)).trans (hB ⟨x, hx, rfl⟩)
  have hRT : ∀ x ∈ p.feasible, ∀ j : Fin d,
      |(D.toDiag x).ofLp j| ≤ maxTransformedInfNorm p D := fun x hx j ↦
    (abs_le_transformedInfNorm (D.toDiag x) j).trans (le_csSup hbdd_sup ⟨x, hx, rfl⟩)
  have hbdd_obj : BddBelow (p.dinkelbachObjective ρ '' p.feasible) :=
    (hcomp.image (p.continuous_dinkelbachObjective ρ)).bddBelow
  exact socp_bounded_duality_gap_bound p D hne hRT hbdd_obj

/-- **Sign-reversal counterexample for literal `\label{eq:err-bound}`**:
on a regular 1D agent (`Σ = b bᵀ + diag(1/2) = I₁` with `b = ![√(1/2)] ≠ 0`, `H = I₁`, `a = 3`,
`α = 4`, `c = 0`, `γ = 1`, `X = polyhedralBox ![1]`, `R_T = 1`, `ρ = 2`), the box-bounded SOCP
relaxation satisfies `socpBoundedValue p D 1 2 = 1 < 2 = dinkelbachValue p 2`, refuting the
reversed inequality `0 ≤ ψ_relax(ρ) - ψ(ρ)` in `\label{eq:err-bound}`. -/
theorem exists_regular_socpBoundedValue_lt_dinkelbachValue :
    ∃ (p : AgentParams 1) (hreg : p.IsRegular),
      let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
      p.sigma.PosDef ∧ p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      maxTransformedInfNorm p D = 1 ∧
      socpBoundedValue p D 1 2 < dinkelbachValue p 2 := by
  let p : AgentParams 1 :=
    { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
      costMat := Matrix.diagonal ![1]
      numLin := WithLp.toLp 2 ![3]
      numConst := 4
      denLin := 0
      denConst := 1
      feasible := polyhedralBox ![1] }
  obtain ⟨hSig_pd, hreg, hSig1, hH1⟩ := oneFactor_unit_agent_props (p := p) rfl rfl
  let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
  have hlam0 : D.eigenvalues 0 = 1 := eigenvalues_zero_eq_one_of_one hSig1 hH1 D
  have hT_sq : ∀ x : EuclideanSpace ℝ (Fin 1), (D.toDiag x).ofLp 0 ^ 2 = x.ofLp 0 ^ 2 := by
    intro x
    have h1 := D.quadForm_cost_eq_norm_toDiag_sq x
    have h2 : quadForm p.costMat x = x.ofLp 0 ^ 2 := by
      rw [hH1, quadForm_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
  have hinf_eq : ∀ x : EuclideanSpace ℝ (Fin 1), transformedInfNorm (D.toDiag x) = |x.ofLp 0| :=
    fun x ↦ by
      have hsq : |(D.toDiag x).ofLp 0| = |x.ofLp 0| := by
        have h := hT_sq x
        rw [← sq_abs ((D.toDiag x).ofLp 0), ← sq_abs (x.ofLp 0)] at h
        nlinarith [abs_nonneg ((D.toDiag x).ofLp 0), abs_nonneg (x.ofLp 0)]
      have hrange : (Set.range fun j : Fin 1 ↦ |(D.toDiag x).ofLp j|) = {|x.ofLp 0|} := by
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact hj.symm.trans hsq,
          fun hr ↦ ⟨0, hr ▸ hsq⟩⟩
      rw [transformedInfNorm, hrange, csSup_singleton]
  have hRT_eq : maxTransformedInfNorm p D = 1 := by
    rw [maxTransformedInfNorm_def]
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hx₁ : x₁ ∈ p.feasible :=
      mem_polyhedralBox_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num [x₁],
        fun j ↦ by fin_cases j; norm_num [x₁]⟩
    apply le_antisymm
    · refine csSup_le ⟨_, x₁, hx₁, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hinf_eq]
      have hx_box := mem_polyhedralBox_iff.mp hx
      simpa [abs_of_nonneg (hx_box.1 0)] using hx_box.2 0
    · refine le_csSup ⟨1, ?_⟩ ⟨x₁, hx₁, by dsimp only; rw [hinf_eq]; simp [x₁]⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hinf_eq]
      have hx_box := mem_polyhedralBox_iff.mp hx
      simpa [abs_of_nonneg (hx_box.1 0)] using hx_box.2 0
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x hx ↦ by
    have hx0 := (mem_polyhedralBox_iff.mp hx).1
    exact lt_of_lt_of_le zero_lt_one
      (p.denConst_le_costDenominator_of_nonneg hreg.costMat_posDef.posSemidef (fun _ ↦ le_rfl) hx0)
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      p.dinkelbachObjective 2 x = -(x.ofLp 0) ^ 2 + 3 * x.ofLp 0 + 2 := fun x ↦ by
    rw [AgentParams.dinkelbachObjective_apply, AgentParams.riskNumerator_apply,
      AgentParams.costDenominator_apply, hSig1, hH1, quadForm_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, PiLp.zero_apply]
    ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ p.feasible :=
    mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl, fun j ↦ by fin_cases j; norm_num⟩
  have hψ_ge : 2 ≤ dinkelbachValue p 2 := by
    refine le_csInf ⟨_, 0, h0_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hobj_eq]
    have hx_box := mem_polyhedralBox_iff.mp hx
    have hx0 : 0 ≤ x.ofLp 0 := hx_box.1 0
    have hx1 : x.ofLp 0 ≤ 1 := hx_box.2 0
    nlinarith
  let yz : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) := (0, fun _ ↦ 1)
  have hyz_feas : yz ∈ socpBoundedFeasibleSet p D 1 :=
    mem_socpBoundedFeasibleSet_iff.mpr ⟨by simpa [yz] using h0_mem, fun _ ↦ by simp [yz]⟩
  have hyz_val : socpRelaxObjective p D 2 yz = 1 := by
    have hdecomp : socpRelaxObjective p D 2 yz =
        p.dinkelbachObjective 2 (D.toOrig yz.1) +
          (D.eigenvalues 0 - 2) * (yz.2 0 - (yz.1.ofLp 0) ^ 2) := by
      rw [← socpRelaxObjective_sq_eq_dinkelbach p D 2 yz.1]
      simp only [socpRelaxObjective_apply, Fin.sum_univ_one]
      ring
    rw [hdecomp, hobj_eq, hlam0]
    simp [yz]
  have hbdd_relax : BddBelow (socpRelaxObjective p D 2 '' socpBoundedFeasibleSet p D 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ab, hab, rfl⟩
    rw [mem_socpBoundedFeasibleSet_iff] at hab
    have hdecomp : socpRelaxObjective p D 2 ab =
        p.dinkelbachObjective 2 (D.toOrig ab.1) +
          (D.eigenvalues 0 - 2) * (ab.2 0 - (ab.1.ofLp 0) ^ 2) := by
      rw [← socpRelaxObjective_sq_eq_dinkelbach p D 2 ab.1]
      simp only [socpRelaxObjective_apply, Fin.sum_univ_one]
      ring
    rw [hdecomp, hobj_eq, hlam0]
    have hx_box := mem_polyhedralBox_iff.mp hab.1
    have hx0 : 0 ≤ (D.toOrig ab.1).ofLp 0 := hx_box.1 0
    have hx1 : (D.toOrig ab.1).ofLp 0 ≤ 1 := hx_box.2 0
    have hz1 : ab.2 0 ≤ 1 := by simpa using (hab.2 0).2
    nlinarith [sq_nonneg (ab.1.ofLp 0)]
  have hψR_le : socpBoundedValue p D 1 2 ≤ 1 :=
    csInf_le hbdd_relax ⟨yz, hyz_feas, hyz_val⟩
  refine ⟨p, hreg, hSig_pd, nonempty_polyhedralBox (fun j ↦ by fin_cases j; norm_num),
    isCompact_polyhedralBox _, convex_polyhedralBox _,
    fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos, hRT_eq, by linarith⟩

/-- Concrete non-commuting 2D witness (`noncommutingAgentParams`, `Σ H ≠ H Σ`) for the
unboundedness of the literal unboxed SOCP relaxation `\label{eq:socp-relax}`
(`\label{thm:socp-exact}(b)`): on `X = [0, 1]²` (nonempty, compact, convex) with `Σ, H ∈ 𝕊₊₊²`
and `0 < D(x)` on `X`, at `ρ = 7 > λ_0` no minimizer exists on `socpFeasibleSet p D` and the
objective is unbounded below. -/
theorem exists_regular_literal_socp_unbounded_below :
    ∃ (p : AgentParams 2) (hreg : p.IsRegular) (ρ : ℝ),
      p.sigma.PosDef ∧ p.costMat.PosDef ∧ p.sigma * p.costMat ≠ p.costMat * p.sigma ∧
      p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      (negEigenIndexSet
        (choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef).eigenvalues ρ).Nonempty ∧
      ∀ M : ℝ, ∃ yz ∈ socpFeasibleSet p
          (choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef),
        socpRelaxObjective p
          (choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef) ρ yz < M := by
  let p := noncommutingAgentParams
  have hreg : p.IsRegular := isRegular_noncommutingAgentParams
  have hSig_pd : p.sigma.PosDef :=
    oneFactorRiskMatrix_posDef witnessLoading fun j ↦ by
      fin_cases j <;> exact zero_lt_one
  obtain ⟨hcomp, hconv, hne⟩ := witnessFeasibleBox_compact_convex_nonempty
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x hx ↦ by
    have hx0 := (mem_polyhedralBox_iff.mp hx).1
    have hc : ∀ j : Fin 2, 0 ≤ p.denLin.ofLp j := fun j ↦ by
      fin_cases j <;> exact zero_le_one
    exact lt_of_lt_of_le zero_lt_one
      (p.denConst_le_costDenominator_of_nonneg hreg.costMat_posDef.posSemidef hc hx0)
  let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
  have hcost_e0 : (D.toOrig e0).ofLp 0 ^ 2 + 3 * (D.toOrig e0).ofLp 1 ^ 2 = 1 := by
    have h1 := D.quadForm_cost_toOrig e0
    rw [he0_norm] at h1
    have h2 : quadForm p.costMat (D.toOrig e0) =
        (D.toOrig e0).ofLp 0 ^ 2 + 3 * (D.toOrig e0).ofLp 1 ^ 2 := by
      change quadForm (Matrix.diagonal ![1, 3]) (D.toOrig e0) = _
      rw [quadForm_diagonal, Fin.sum_univ_two]
      simp
    linarith
  have hsig_e0 : D.eigenvalues 0 =
      2 * (D.toOrig e0).ofLp 0 ^ 2 + 4 * (D.toOrig e0).ofLp 0 * (D.toOrig e0).ofLp 1 +
        5 * (D.toOrig e0).ofLp 1 ^ 2 := by
    have h1 := D.quadForm_sigma_toOrig e0
    rw [Fin.sum_univ_two] at h1
    have he0_0 : e0.ofLp 0 = 1 := by simp [e0]
    have he0_1 : e0.ofLp 1 = 0 := by simp [e0]
    rw [he0_0, he0_1] at h1
    have h2 : quadForm p.sigma (D.toOrig e0) =
        2 * (D.toOrig e0).ofLp 0 ^ 2 + 4 * (D.toOrig e0).ofLp 0 * (D.toOrig e0).ofLp 1 +
          5 * (D.toOrig e0).ofLp 1 ^ 2 := by
      change quadForm (oneFactorRiskMatrix ![1, 2] ![1, 1]) (D.toOrig e0) = _
      rw [oneFactorRiskMatrix_def, quadForm_add, quadForm_vecMulVec_self, quadForm_diagonal,
        Fin.sum_univ_two]
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    linarith
  have hlt7 : D.eigenvalues 0 < 7 := by
    nlinarith [sq_nonneg (2 * (D.toOrig e0).ofLp 0 - (D.toOrig e0).ofLp 1),
      sq_nonneg ((D.toOrig e0).ofLp 1)]
  exact ⟨p, hreg, 7, hSig_pd, hreg.costMat_posDef, noncommutingAgentParams_not_commute,
    hne, hcomp, hconv, fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos,
    ⟨0, mem_negEigenIndexSet_iff.mpr hlt7⟩,
    fun M ↦ literal_socp_unbounded_below_of_neg_index p D hne hlt7 M⟩

/-- **Sufficient exactness along the Dinkelbach loop (`\label{cor:exact-regime}` repaired)**:
if `ρ_k` is any non-increasing sequence (as produced by the Dinkelbach loop) and `ρ_0 ≤ λ_j` for
every `j`, then `ρ_k ≤ λ_j` holds at every iteration `k`, so the SOCP relaxation is exact at every
step of the Dinkelbach loop. -/
theorem socp_exact_along_dinkelbach_of_init_le {d : ℕ} (p : AgentParams d)
    (D : CholeskySpectralDiag d p.sigma p.costMat) {ρ : ℕ → ℝ}
    (hanti : Antitone ρ) (hinit : ∀ j : Fin d, ρ 0 ≤ D.eigenvalues j) (k : ℕ) :
    ∀ j : Fin d, ρ k ≤ D.eigenvalues j := fun j ↦
  (hanti (Nat.zero_le k)).trans (hinit j)

/-- **Counterexample (`\label{cor:exact-regime}` insufficiency of `λ_j ≥ ρ⋆` alone)**:
for `d = 1` with `Σ = b bᵀ + diag(1/2) = I₁` (`b = ![√(1/2)] ≠ 0`), `H = I₁` (`λ_0 = 1`),
`a = 2, α = 0, c = 0, γ = 1`, and `X = polyhedralBox ![2]` (nonempty, compact, convex, nonnegative,
`0 < D(x)`), at `x⋆ = 0` we have `ρ⋆ = 0 < 1 = λ_0`, whereas at `x_0 = 1` (the uniform midpoint
initialization of HSDI) we have `ρ_0 = 3/2 > 1 = λ_0`, so `J₋(ρ_0) ≠ ∅`. -/
theorem exists_dinkelbach_init_violating_exactness_above_opt :
    ∃ (p : AgentParams 1) (hreg : p.IsRegular) (xStar x0 : EuclideanSpace ℝ (Fin 1)),
      p.sigma.PosDef ∧ p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      xStar ∈ p.feasible ∧ x0 ∈ p.feasible ∧
      IsMinOn p.efficiency p.feasible xStar ∧
      (∀ j : Fin 1, p.efficiency xStar ≤
        (choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef).eigenvalues j) ∧
      ∃ j : Fin 1,
        (choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef).eigenvalues j <
          p.efficiency x0 := by
  let p : AgentParams 1 :=
    { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
      costMat := Matrix.diagonal ![1]
      numLin := WithLp.toLp 2 ![2]
      numConst := 0
      denLin := WithLp.toLp 2 ![0]
      denConst := 1
      feasible := polyhedralBox ![2] }
  obtain ⟨hSig_pd, hreg, hSig1, hH1⟩ := oneFactor_unit_agent_props (p := p) rfl rfl
  let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
  have hlam0 : D.eigenvalues 0 = 1 := eigenvalues_zero_eq_one_of_one hSig1 hH1 D
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hxStar_val : xStar.ofLp 0 = 0 := rfl
  have hx0_val : x0.ofLp 0 = 1 := rfl
  have hN_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      p.riskNumerator x = (x.ofLp 0) ^ 2 + 2 * x.ofLp 0 := fun x ↦ by
    rw [AgentParams.riskNumerator_apply, hSig1, quadForm_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hD_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      p.costDenominator x = (x.ofLp 0) ^ 2 + 1 := fun x ↦ by
    rw [AgentParams.costDenominator_apply, hH1, quadForm_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x _ ↦ by
    rw [hD_eq]; positivity
  have hφStar : p.efficiency xStar = 0 := by
    rw [AgentParams.efficiency_apply, hN_eq, hD_eq, hxStar_val]
    norm_num
  have hφ0 : p.efficiency x0 = 3 / 2 := by
    rw [AgentParams.efficiency_apply, hN_eq, hD_eq, hx0_val]
    norm_num
  refine ⟨p, hreg, xStar, x0, hSig_pd,
    nonempty_polyhedralBox (fun j ↦ by fin_cases j; norm_num),
    isCompact_polyhedralBox _, convex_polyhedralBox _,
    fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos,
    mem_polyhedralBox_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num [xStar],
      fun j ↦ by fin_cases j; norm_num [xStar]⟩,
    mem_polyhedralBox_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num [x0],
      fun j ↦ by fin_cases j; norm_num [x0]⟩,
    ?_, ?_, ⟨0, by change D.eigenvalues 0 < p.efficiency x0; rw [hlam0, hφ0]; norm_num⟩⟩
  · intro x hx
    change p.efficiency xStar ≤ p.efficiency x
    rw [hφStar, AgentParams.efficiency_apply, hN_eq, hD_eq]
    have hx0' : 0 ≤ x.ofLp 0 := (mem_polyhedralBox_iff.mp hx).1 0
    exact div_nonneg (by nlinarith) (by positivity)
  · intro j
    fin_cases j
    change p.efficiency xStar ≤ D.eigenvalues 0
    rw [hlam0, hφStar]
    norm_num

end SOCPRelaxation

end

end Papers.arxiv_2610_36350
