module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James M. Hyman, "Sylvester's Theorem and
   Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models",
   arXiv:2608.00367 (v1), https://arxiv.org/abs/2608.00367v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2608_00367.Sylvester

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Factor Products, Intertwining Identities, Biorthogonal Projections, and Worked Example

This module formalizes Sections 4 and 5 (plus the eigenvector-residual identity from Section 12
and Exercises 14.4–14.5) of `arXiv:2608.00367v1` for a three-factor matrix product
`A = T * S * W` and its two reduced `n × n` operators `B = (W * T) * S` and `C = S * (W * T)`:

* Three-factor spectral reduction (`thm:three-factor`): characteristic polynomial, scalar
  determinant, nonzero algebraic multiplicities, and total zero multiplicity.
* Equality of the characteristic polynomials of `B` and `C` (`cor:B-C-spectrum`), similarity when
  either `S` or `M = W * T` is invertible (`prop:B-C-similar`), and a `2 × 2` counterexample when
  both are singular (`ex:similarity`).
* Intertwining identities `A * T = T * C` and `W * A = B * W` (`eq:intertwining`), invariance of
  `range T` under `A` (`cor:invariant-range`), eigenvector lifting from `C` and `B`
  (`prop:reduced-eigenvectors`), and exact zero full-space eigen-residual (`eq:eigen-residual`).
* The biorthogonal case `W * T = 1` (idempotent projector `P = T * W`, range/null-space
  identifications, active/inactive vector decomposition) and the orthonormal case `Tᴴ * T = 1`,
  `W = Tᴴ` (orthogonal projection onto `range T`).
* Complete verification of the `3 × 3` worked example (`ex:three-by-three`, `ex:verify-worked`):
  `M, B, C, A`, `B ≠ C`, characteristic polynomials, lifted and zero eigenvectors, eigenspace
  bases, and subspace memberships.

## Main declarations

* `threeFactor_charpoly`, `threeFactor_det_sub_eq`, `threeFactor_rootMultiplicity_of_ne_zero`,
  `threeFactor_rootMultiplicity_zero`.
* `reduced_charpoly_eq`, `reduced_det_sub_eq`, `reduced_similar_of_isUnit_or`,
  `singular_reduced_not_similar`.
* `intertwining_lift`, `intertwining_extract`, `invariant_range_lift`,
  `reduced_eigenvector_from_C`, `reduced_eigenvector_from_B`, `lifted_eigen_residual_zero`.
* `biorthogonal_reduced_eq`, `biorthogonal_proj_idempotent`, `biorthogonal_proj_range`,
  `biorthogonal_proj_ker`, `biorthogonal_decomp`, `orthonormal_proj_eq_starProjection`.
* `workedT`, `workedS`, `workedW`, `workedM`, `workedB`, `workedC`, `workedA`,
  `workedT_def`, `workedS_def`, `workedW_def`, `workedM_def`, `workedB_def`, `workedC_def`,
  `workedA_def`, `worked_charpoly_A`, `worked_charpoly_B`, `worked_charpoly_C`,
  `worked_eigenvectors`, `worked_eigenspaces`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - `\label{thm:three-factor}`, `\label{eq:three-factor-characteristic}`:
    `threeFactor_charpoly`, `threeFactor_det_sub_eq`, `threeFactor_rootMultiplicity_of_ne_zero`,
    `threeFactor_rootMultiplicity_zero`.
  - `\label{cor:B-C-spectrum}`, `\label{eq:B-C-characteristic}`:
    `reduced_charpoly_eq`, `reduced_det_sub_eq`.
  - `\label{prop:B-C-similar}`, `\label{ex:similarity}`:
    `reduced_similar_of_isUnit_S`, `reduced_similar_of_isUnit_gram`,
    `reduced_similar_of_isUnit_or`, `singular_reduced_not_similar`.
  - `\label{eq:intertwining}`,
    `\label{eq:eigen-residual}`:
    `intertwining_lift`, `intertwining_extract`, `intertwining_lift_mul_S`,
    `invariant_range_lift`, `reduced_eigenvector_from_C`, `reduced_eigenvector_from_B`,
    `lifted_eigen_residual_zero`.
  - `\label{eq:biorthogonal}`–`\label{eq:orthogonal-W}`:
    `biorthogonal_reduced_eq`, `biorthogonal_proj_idempotent`, `biorthogonal_proj_range`,
    `biorthogonal_proj_ker`, `biorthogonal_decomp`, `orthonormal_proj_isHermitian`,
    `orthonormal_proj_eq_starProjection`.
  - `\label{ex:three-by-three}`, `\label{eq:example1-factors}`–`\label{eq:example1-zero-vector}`,
    `\label{ex:verify-worked}`:
    `workedT`, `workedS`, `workedW`, `workedM`, `workedB`, `workedC`, `workedA`,
    `worked_products`, `worked_B_ne_C`, `worked_charpoly_A`, `worked_charpoly_B`,
    `worked_charpoly_C`, `worked_eigenvectors`, `worked_eigenspaces`,
    `worked_subspace_memberships`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped InnerProductSpace

namespace Papers.arxiv_2608_00367

/-! ### Three-Factor Spectral Reduction -/

section ThreeFactorSpectrum

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Three-factor spectral reduction**: for `T : Matrix m n R`, `S : Matrix n n R`,
`W : Matrix n m R` with `Fintype.card n ≤ Fintype.card m`, the characteristic polynomial of
`A = T * S * W` equals `X ^ (card m - card n)` times the characteristic polynomial of either
`B = (W * T) * S` or `C = S * (W * T)`. -/
theorem threeFactor_charpoly [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R)
    (hle : Fintype.card n ≤ Fintype.card m) :
    (T * S * W).charpoly =
      Polynomial.X ^ (Fintype.card m - Fintype.card n) * ((W * T) * S).charpoly ∧
    (T * S * W).charpoly =
      Polynomial.X ^ (Fintype.card m - Fintype.card n) * (S * (W * T)).charpoly := by
  refine ⟨?_, ?_⟩
  · have hB := rectangular_charpoly (T * S) W hle
    simpa [Matrix.mul_assoc] using hB
  · have hC := rectangular_charpoly T (S * W) hle
    simpa [Matrix.mul_assoc] using hC

/-- Scalar determinant form of the three-factor spectral reduction theorem. -/
theorem threeFactor_det_sub_eq [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R)
    (hle : Fintype.card n ≤ Fintype.card m) (lam : R) :
    (lam • (1 : Matrix m m R) - T * S * W).det =
      lam ^ (Fintype.card m - Fintype.card n) *
        (lam • (1 : Matrix n n R) - (W * T) * S).det ∧
    (lam • (1 : Matrix m m R) - T * S * W).det =
      lam ^ (Fintype.card m - Fintype.card n) *
        (lam • (1 : Matrix n n R) - S * (W * T)).det := by
  obtain ⟨hB, hC⟩ := threeFactor_charpoly T S W hle
  constructor
  · have hev := congrArg (Polynomial.eval lam) hB
    simpa [Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal] using hev
  · have hev := congrArg (Polynomial.eval lam) hC
    simpa [Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal] using hev

/-- Over an integral domain `R`, `A = T * S * W`, `B = (W * T) * S`, and `C = S * (W * T)` share
the exact same algebraic multiplicity at every nonzero scalar `lam`. -/
theorem threeFactor_rootMultiplicity_of_ne_zero [CommRing R] [IsDomain R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) {lam : R} (hlam : lam ≠ 0) :
    (T * S * W).charpoly.rootMultiplicity lam =
      ((W * T) * S).charpoly.rootMultiplicity lam ∧
    ((W * T) * S).charpoly.rootMultiplicity lam =
      (S * (W * T)).charpoly.rootMultiplicity lam := by
  refine ⟨?_, ?_⟩
  · have h := rootMultiplicity_mul_comm_of_ne_zero (T * S) W hlam
    simpa [Matrix.mul_assoc] using h
  · rw [Matrix.charpoly_mul_comm (W * T) S]

/-- For `Fintype.card n ≤ Fintype.card m`, the total algebraic multiplicity of `0` in
`A = T * S * W` equals `(Fintype.card m - Fintype.card n)` plus its algebraic multiplicity in
`B = (W * T) * S`. -/
theorem threeFactor_rootMultiplicity_zero [CommRing R] [IsDomain R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R)
    (hle : Fintype.card n ≤ Fintype.card m) :
    (T * S * W).charpoly.rootMultiplicity 0 =
      (Fintype.card m - Fintype.card n) + ((W * T) * S).charpoly.rootMultiplicity 0 := by
  have h := rootMultiplicity_mul_comm_zero (T * S) W hle
  simpa [Matrix.mul_assoc] using h

end ThreeFactorSpectrum

section ReducedSpectrum

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The two `n × n` reduced matrices `B = (W * T) * S` and `C = S * (W * T)` always have the
same characteristic polynomial. -/
theorem reduced_charpoly_eq [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    ((W * T) * S).charpoly = (S * (W * T)).charpoly :=
  Matrix.charpoly_mul_comm (W * T) S

/-- Scalar determinant form of the equality of characteristic polynomials for `B` and `C`. -/
theorem reduced_det_sub_eq [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (lam : R) :
    (lam • (1 : Matrix n n R) - (W * T) * S).det =
      (lam • (1 : Matrix n n R) - S * (W * T)).det := by
  have hev := congrArg (Polynomial.eval lam) (reduced_charpoly_eq T S W)
  simpa [Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal] using hev

/-- If `S` is invertible, then `B = (W * T) * S` and `C = S * (W * T)` are similar
(`Matrix.IsSimilar`) via `S`: `S * B * S⁻¹ = C`. -/
theorem reduced_similar_of_isUnit_S [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (hS : IsUnit S) :
    Matrix.IsSimilar ((W * T) * S) (S * (W * T)) := by
  rw [Matrix.isSimilar_iff]
  rcases hS with ⟨u, rfl⟩
  refine ⟨u, ?_⟩
  simp [Matrix.mul_assoc]

/-- If `M = W * T` is invertible, then `B = M * S` and `C = S * M` are similar (`Matrix.IsSimilar`)
via `M⁻¹`: `M⁻¹ * B * M = C`. -/
theorem reduced_similar_of_isUnit_gram [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (hM : IsUnit (W * T)) :
    Matrix.IsSimilar ((W * T) * S) (S * (W * T)) := by
  rw [Matrix.isSimilar_iff]
  rcases hM with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  rw [← hu]
  simp

/-- If either `S` or `W * T` is invertible, then `B = (W * T) * S` and `C = S * (W * T)` are
similar (`Matrix.IsSimilar`). -/
theorem reduced_similar_of_isUnit_or [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R)
    (h : IsUnit S ∨ IsUnit (W * T)) :
    Matrix.IsSimilar ((W * T) * S) (S * (W * T)) :=
  h.elim (reduced_similar_of_isUnit_S T S W) (reduced_similar_of_isUnit_gram T S W)

/-- Counterexample showing that invertibility cannot be dropped in `reduced_similar_of_isUnit_or`:
there exist `2 × 2` matrices `T, S, W` with both `S` and `W * T` singular such that
`B = (W * T) * S` and `C = S * (W * T)` have the same characteristic polynomial `X ^ 2` yet are
not similar (`¬ Matrix.IsSimilar B C`). -/
theorem singular_reduced_not_similar (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (T S W : Matrix (Fin 2) (Fin 2) R),
      ¬ IsUnit S ∧ ¬ IsUnit (W * T) ∧
      ((W * T) * S).charpoly = (S * (W * T)).charpoly ∧
      ¬ Matrix.IsSimilar ((W * T) * S) (S * (W * T)) := by
  refine ⟨nilpotentExX R, nilpotentExY R, (1 : Matrix (Fin 2) (Fin 2) R), ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hX : nilpotentExX R = 0 := by
      have h := congrArg (fun M ↦ (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) * M)
        (nilpotentEx_rev_eq_zero R)
      rw [← hu, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] at h
      exact h
    exact (nilpotentEx_nonzero_nilpotent R).1 (by rw [hX, Matrix.zero_mul])
  · rw [Matrix.one_mul]
    rintro ⟨u, hu⟩
    have hY : nilpotentExY R = 0 := by
      have h := congrArg (fun M ↦ M * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R))
        (nilpotentEx_rev_eq_zero R)
      rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.zero_mul] at h
      exact h
    exact (nilpotentEx_nonzero_nilpotent R).1 (by rw [hY, Matrix.mul_zero])
  · exact reduced_charpoly_eq _ _ _
  · rw [Matrix.one_mul]
    exact nilpotentEx_not_similar R

end ReducedSpectrum

/-! ### Intertwining Identities, Invariant Subspace, and Reduced Eigenvectors -/

section IntertwiningAndEigenvectors

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- Lifting intertwining identity: `(T * S * W) * T = T * (S * (W * T))`. -/
theorem intertwining_lift [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    (T * S * W) * T = T * (S * (W * T)) := by
  simp [Matrix.mul_assoc]

/-- Extraction intertwining identity: `W * (T * S * W) = ((W * T) * S) * W`. -/
theorem intertwining_extract [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    W * (T * S * W) = ((W * T) * S) * W := by
  simp [Matrix.mul_assoc]

/-- Combined lifting intertwining identity for `B`:
`(T * S * W) * (T * S) = (T * S) * ((W * T) * S)`. -/
theorem intertwining_lift_mul_S [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    (T * S * W) * (T * S) = (T * S) * ((W * T) * S) := by
  simp [Matrix.mul_assoc]

/-- The lifted column space `range T.mulVecLin` is invariant under `A = T * S * W`. -/
theorem invariant_range_lift [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    Submodule.map (T * S * W).mulVecLin (LinearMap.range T.mulVecLin) ≤
      LinearMap.range T.mulVecLin := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  refine ⟨(S * (W * T)) *ᵥ y, ?_⟩
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Reduced eigenvectors (part (a))**: if `lam ≠ 0` and `C *ᵥ v = lam • v` with `v ≠ 0`, then
`T *ᵥ v ≠ 0` and `(T * S * W) *ᵥ (T *ᵥ v) = lam • (T *ᵥ v)`. -/
theorem reduced_eigenvector_from_C {𝕜 : Type*} [Field 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) {v : n → 𝕜} (hv : v ≠ 0)
    (heig : (S * (W * T)) *ᵥ v = lam • v) :
    T *ᵥ v ≠ 0 ∧ (T * S * W) *ᵥ (T *ᵥ v) = lam • (T *ᵥ v) := by
  have h := eigenvector_transfer_right T (S * W) hlam hv (by simpa [Matrix.mul_assoc] using heig)
  simpa [Matrix.mul_assoc] using h

/-- **Reduced eigenvectors (part (b))**: if `lam ≠ 0` and `B *ᵥ u = lam • u` with `u ≠ 0`, then
`(T * S) *ᵥ u ≠ 0` and `(T * S * W) *ᵥ ((T * S) *ᵥ u) = lam • ((T * S) *ᵥ u)`. -/
theorem reduced_eigenvector_from_B {𝕜 : Type*} [Field 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) {u : n → 𝕜} (hu : u ≠ 0)
    (heig : ((W * T) * S) *ᵥ u = lam • u) :
    (T * S) *ᵥ u ≠ 0 ∧ (T * S * W) *ᵥ ((T * S) *ᵥ u) = lam • ((T * S) *ᵥ u) := by
  have h := eigenvector_transfer_right (T * S) W hlam hu (by simpa [Matrix.mul_assoc] using heig)
  simpa [Matrix.mul_assoc] using h

/-- Exact full-space eigenvector residual evaluated without forming `A = T * S * W`:
for `C *ᵥ v = lam • v` with `lam ≠ 0` and `v ≠ 0`, the lifted vector `x = T *ᵥ v` satisfies
`T *ᵥ (S *ᵥ (W *ᵥ x)) - lam • x = 0`, and its relative Euclidean residual vanishes. -/
theorem lifted_eigen_residual_zero {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) {v : n → 𝕜} (hv : v ≠ 0)
    (heig : (S * (W * T)) *ᵥ v = lam • v) :
    let x := T *ᵥ v
    x ≠ 0 ∧
    T *ᵥ (S *ᵥ (W *ᵥ x)) - lam • x = 0 ∧
    ‖WithLp.toLp 2 (T *ᵥ (S *ᵥ (W *ᵥ x)) - lam • x)‖ / ‖WithLp.toLp 2 x‖ = 0 := by
  obtain ⟨hx_ne, hAx⟩ := reduced_eigenvector_from_C T S W hlam hv heig
  have hres : T *ᵥ (S *ᵥ (W *ᵥ (T *ᵥ v))) - lam • (T *ᵥ v) = 0 := by
    have hmul : T *ᵥ (S *ᵥ (W *ᵥ (T *ᵥ v))) = (T * S * W) *ᵥ (T *ᵥ v) := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, hAx, sub_self]
  refine ⟨hx_ne, hres, ?_⟩
  rw [hres]
  simp

end IntertwiningAndEigenvectors

/-! ### The Biorthogonal and Orthonormal Cases -/

section BiorthogonalCase

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- Under biorthogonality `W * T = 1`, both reduced matrices coincide with `S`. -/
theorem biorthogonal_reduced_eq [DecidableEq n] [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (hWT : W * T = 1) :
    (W * T) * S = S ∧ S * (W * T) = S := by
  simp [hWT]

/-- Under biorthogonality `W * T = 1`, the composite map `P = T * W` is idempotent. -/
theorem biorthogonal_proj_idempotent [DecidableEq n] [CommRing R]
    (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1) :
    (T * W) * (T * W) = T * W := by
  calc
    (T * W) * (T * W) = T * (W * T) * W := by simp [Matrix.mul_assoc]
    _ = T * W := by rw [hWT, Matrix.mul_one]

/-- Under biorthogonality `W * T = 1`, the range of `P = T * W` equals `range T`. -/
theorem biorthogonal_proj_range [DecidableEq n] [CommRing R]
    (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1) :
    LinearMap.range (T * W).mulVecLin = LinearMap.range T.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨W *ᵥ x, by simp [Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨T *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec, hWT]

/-- Under biorthogonality `W * T = 1`, the null space of `P = T * W` equals `ker W`. -/
theorem biorthogonal_proj_ker [DecidableEq n] [CommRing R]
    (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1) :
    LinearMap.ker (T * W).mulVecLin = LinearMap.ker W.mulVecLin := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    calc
      W *ᵥ x = (1 : Matrix n n R) *ᵥ (W *ᵥ x) := by simp
      _ = (W * T) *ᵥ (W *ᵥ x) := by rw [hWT]
      _ = W *ᵥ ((T * W) *ᵥ x) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hx, Matrix.mulVec_zero]
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Under biorthogonality `W * T = 1`, every state `x` splits into an active component
`P *ᵥ x ∈ range T` and an inactive component `(1 - P) *ᵥ x ∈ ker W`. -/
theorem biorthogonal_decomp [DecidableEq m] [DecidableEq n] [CommRing R]
    (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1) (x : m → R) :
    x = (T * W) *ᵥ x + (1 - T * W) *ᵥ x ∧
    (T * W) *ᵥ x ∈ LinearMap.range T.mulVecLin ∧
    (1 - T * W) *ᵥ x ∈ LinearMap.ker W.mulVecLin := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  · rw [← biorthogonal_proj_range T W hWT]
    exact ⟨x, rfl⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hWT, Matrix.one_mul, sub_self]

/-- When `T` has orthonormal columns (`Tᴴ * T = 1`), the projector `P = T * Tᴴ` is Hermitian
and idempotent. -/
theorem orthonormal_proj_isHermitian {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (T : Matrix m n 𝕜) (hT : Tᴴ * T = 1) :
    (T * Tᴴ).IsHermitian ∧ (T * Tᴴ) * (T * Tᴴ) = T * Tᴴ := by
  refine ⟨?_, biorthogonal_proj_idempotent T Tᴴ hT⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- When `T` has orthonormal columns (`Tᴴ * T = 1`), `P = T * Tᴴ` acts on `EuclideanSpace 𝕜 m`
as the orthogonal projector (`starProjection`) onto `range T.toEuclideanLin`. -/
theorem orthonormal_proj_eq_starProjection {𝕜 : Type*} [RCLike 𝕜] [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (hT : Tᴴ * T = 1) :
    (T * Tᴴ).toEuclideanLin = (LinearMap.range T.toEuclideanLin).starProjection.toLinearMap := by
  let K := LinearMap.range T.toEuclideanLin
  ext x i
  have hx_mem : (T * Tᴴ).toEuclideanLin x ∈ K := by
    refine ⟨Tᴴ.toEuclideanLin x, ?_⟩
    ext k
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hx_orth : ∀ u ∈ K, ⟪u, x - (T * Tᴴ).toEuclideanLin x⟫_𝕜 = 0 := by
    rintro _ ⟨y, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      map_sub]
    have hmul : Tᴴ.toEuclideanLin ((T * Tᴴ).toEuclideanLin x) = Tᴴ.toEuclideanLin x := by
      ext j
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hT]
    rw [hmul, sub_self, inner_zero_right]
  have hzero : K.starProjection (x - (T * Tᴴ).toEuclideanLin x) = 0 := by
    let v := x - (T * Tᴴ).toEuclideanLin x
    have hself : ⟪K.starProjection v, K.starProjection v⟫_𝕜 = 0 := by
      calc
        ⟪K.starProjection v, K.starProjection v⟫_𝕜
            = ⟪K.starProjection (K.starProjection v), v⟫_𝕜 :=
              (Submodule.inner_starProjection_left_eq_right K (K.starProjection v) v).symm
        _ = ⟪K.starProjection v, v⟫_𝕜 := by
              rw [K.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K v)]
        _ = 0 := hx_orth _ (Submodule.starProjection_apply_mem K v)
    exact inner_self_eq_zero.mp hself
  have h1 : K.starProjection ((T * Tᴴ).toEuclideanLin x) = (T * Tᴴ).toEuclideanLin x :=
    K.starProjection_eq_self_iff.mpr hx_mem
  have hproj : K.starProjection x = (T * Tᴴ).toEuclideanLin x := by
    rw [map_sub, h1, sub_eq_zero] at hzero
    exact hzero
  exact congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp i) hproj.symm

end BiorthogonalCase

/-! ### Worked Linear Algebra Example (3×3 Operator Reduced to Dimension 2) -/

section WorkedExample

/-- Lifting matrix `T ∈ R^{3×2}` of the worked three-dimensional example. -/
def workedT (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

/-- Reduced interaction matrix `S ∈ R^{2×2}` of the worked example. -/
def workedS (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-2, 0], ![0, -3]]

/-- Extraction matrix `W ∈ R^{2×3}` of the worked example. -/
def workedW (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![0, 1, 1]]

/-- Intermediate Gram-like matrix `M = W * T` of the worked example. -/
def workedM (R : Type*) [Zero R] [One R] [OfNat R 2] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![1, 2]]

/-- Observable-space reduced matrix `B = M * S` of the worked example. -/
def workedB (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-2, 0], ![-2, -6]]

/-- Lifted-coordinate reduced matrix `C = S * M` of the worked example. -/
def workedC (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-2, 0], ![-3, -6]]

/-- Full `3 × 3` operator `A = T * S * W` of the worked example. -/
def workedA (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![-2, 0, 0], ![0, -3, -3], ![-2, -3, -3]]

/-- Definitional matrix entries of `workedT`. -/
theorem workedT_def (R : Type*) [Zero R] [One R] :
    workedT R = Matrix.of ![![1, 0], ![0, 1], ![1, 1]] := by rfl

/-- Definitional matrix entries of `workedS`. -/
theorem workedS_def (R : Type*) [Ring R] :
    workedS R = Matrix.of ![![-2, 0], ![0, -3]] := by rfl

/-- Definitional matrix entries of `workedW`. -/
theorem workedW_def (R : Type*) [Zero R] [One R] :
    workedW R = Matrix.of ![![1, 0, 0], ![0, 1, 1]] := by rfl

/-- Definitional matrix entries of `workedM`. -/
theorem workedM_def (R : Type*) [Zero R] [One R] [OfNat R 2] :
    workedM R = Matrix.of ![![1, 0], ![1, 2]] := by rfl

/-- Definitional matrix entries of `workedB`. -/
theorem workedB_def (R : Type*) [Ring R] :
    workedB R = Matrix.of ![![-2, 0], ![-2, -6]] := by rfl

/-- Definitional matrix entries of `workedC`. -/
theorem workedC_def (R : Type*) [Ring R] :
    workedC R = Matrix.of ![![-2, 0], ![-3, -6]] := by rfl

/-- Definitional matrix entries of `workedA`. -/
theorem workedA_def (R : Type*) [Ring R] :
    workedA R = Matrix.of ![![-2, 0, 0], ![0, -3, -3], ![-2, -3, -3]] := by rfl

/-- Exact matrix products for the worked `3 × 3` example: `M = W * T`, `B = M * S`, `C = S * M`,
and `A = T * S * W`. -/
theorem worked_products (R : Type*) [CommRing R] :
    workedW R * workedT R = workedM R ∧
    workedM R * workedS R = workedB R ∧
    workedS R * workedM R = workedC R ∧
    workedT R * workedS R * workedW R = workedA R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [workedW, workedT, workedM, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [workedM, workedS, workedB, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [workedM, workedS, workedC, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [workedT, workedS, workedW, workedA, Matrix.mul_apply, Fin.sum_univ_two]

/-- In the worked example, `B` and `C` differ entry by entry (at entry `(1, 0)`). -/
theorem worked_B_ne_C (R : Type*) [CommRing R] [Nontrivial R] :
    workedB R ≠ workedC R := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp only [workedB, workedC, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h10
  have h01 : (1 : R) = 0 := by
    calc
      (1 : R) = -2 - (-3 : R) := by ring
      _ = -3 - (-3 : R) := by rw [h10]
      _ = 0 := sub_self _
  exact one_ne_zero h01

/-- Characteristic polynomial of `B` in the worked example: `(X + 2)(X + 6)`. -/
theorem worked_charpoly_B (R : Type*) [CommRing R] :
    (workedB R).charpoly = (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 6) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [Matrix.charpoly_fin_two]
    simp [workedB, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring

/-- Characteristic polynomial of `C` in the worked example: `(X + 2)(X + 6)`. -/
theorem worked_charpoly_C (R : Type*) [CommRing R] :
    (workedC R).charpoly = (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 6) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [Matrix.charpoly_fin_two]
    simp [workedC, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring

/-- Characteristic polynomial of `A` in the worked example: `X (X + 2)(X + 6)`. -/
theorem worked_charpoly_A (R : Type*) [CommRing R] :
    (workedA R).charpoly =
      Polynomial.X * ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 6)) := by
  obtain ⟨hM, hB, _, hA⟩ := worked_products R
  have h3 := (threeFactor_charpoly (workedT R) (workedS R) (workedW R) (by decide)).1
  rw [hA, hM, hB, worked_charpoly_B] at h3
  simpa using h3

/-- Direct verification of the lifted eigenvectors `x_{-6} = (0, 1, 1)` and `x_{-2} = (4, -3, 1)`
and the zero eigenvector `x_0 = (0, -1, 1)` of `A`, together with their reduced counterparts. -/
theorem worked_eigenvectors (R : Type*) [CommRing R] :
    workedC R *ᵥ ![0, 1] = (-6 : R) • ![0, 1] ∧
    workedT R *ᵥ ![0, 1] = ![0, 1, 1] ∧
    workedA R *ᵥ ![0, 1, 1] = (-6 : R) • ![0, 1, 1] ∧
    workedC R *ᵥ ![4, -3] = (-2 : R) • ![4, -3] ∧
    workedT R *ᵥ ![4, -3] = ![4, -3, 1] ∧
    workedA R *ᵥ ![4, -3, 1] = (-2 : R) • ![4, -3, 1] ∧
    workedA R *ᵥ ![0, -1, 1] = 0 ∧
    workedW R *ᵥ ![0, -1, 1] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [workedC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [workedT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      simp [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;>
      simp [workedC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext i; fin_cases i <;>
      simp [workedT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext i; fin_cases i <;>
      simp [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;>
      simp [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp [workedW, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact one-dimensional eigenspace bases for `A` in the worked example over any characteristic-0
field `𝕜`. -/
theorem worked_eigenspaces (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Module.End.eigenspace (workedA 𝕜).mulVecLin (-6) = Submodule.span 𝕜 {![0, 1, 1]} ∧
    Module.End.eigenspace (workedA 𝕜).mulVecLin (-2) = Submodule.span 𝕜 {![4, -3, 1]} ∧
    Module.End.eigenspace (workedA 𝕜).mulVecLin 0 = Submodule.span 𝕜 {![0, -1, 1]} := by
  obtain ⟨_, _, hA6, _, _, hA2, hA0, _⟩ := worked_eigenvectors 𝕜
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hx
      have h0 : -2 * x 0 = -6 * x 0 := by
        simpa [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
      have h1 : -3 * x 1 + -3 * x 2 = -6 * x 1 := by
        simpa [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 1
      have hx0 : x 0 = 0 := by
        have h4 : (4 : 𝕜) * x 0 = 0 := by linear_combination h0
        exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have hx2 : x 2 = x 1 := by
        have h3 : (3 : 𝕜) * (x 2 - x 1) = 0 := by linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))
      rw [Submodule.mem_span_singleton]
      refine ⟨x 1, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx2]
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff,
        Matrix.mulVecLin_apply]
      exact hA6
  · apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hx
      have h1 : -3 * x 1 + -3 * x 2 = -2 * x 1 := by
        simpa [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 1
      have h2 : -2 * x 0 + -3 * x 1 + -3 * x 2 = -2 * x 2 := by
        simpa [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 2
      have hx1 : x 1 = -3 * x 2 := by linear_combination -h1
      have hx0 : x 0 = 4 * x 2 := by
        have h2' : (2 : 𝕜) * (x 0 - 4 * x 2) = 0 := by linear_combination -h2 - 3 * hx1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left (by norm_num))
      rw [Submodule.mem_span_singleton]
      refine ⟨x 2, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1] <;> ring
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff,
        Matrix.mulVecLin_apply]
      exact hA2
  · apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, zero_smul] at hx
      have h0 : -2 * x 0 = 0 := by
        simpa [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
      have h1 : -3 * x 1 + -3 * x 2 = 0 := by
        simpa [workedA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 1
      have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have hx1 : x 1 = -x 2 := by
        have h3 : (3 : 𝕜) * (x 1 + x 2) = 0 := by linear_combination -h1
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left (by norm_num))
      rw [Submodule.mem_span_singleton]
      refine ⟨x 2, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff,
        Matrix.mulVecLin_apply, zero_smul]
      exact hA0

/-- Subspace memberships of the worked-example eigenvectors: `x_{-6}` and `x_{-2}` lie in
`range T`, while the zero eigenvector `x_0 = (0, -1, 1)` lies in `ker W` and outside `range T`. -/
theorem worked_subspace_memberships (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (![0, 1, 1] : Fin 3 → 𝕜) ∈ LinearMap.range (workedT 𝕜).mulVecLin ∧
    (![4, -3, 1] : Fin 3 → 𝕜) ∈ LinearMap.range (workedT 𝕜).mulVecLin ∧
    (![0, -1, 1] : Fin 3 → 𝕜) ∈ LinearMap.ker (workedW 𝕜).mulVecLin ∧
    (![0, -1, 1] : Fin 3 → 𝕜) ∉ LinearMap.range (workedT 𝕜).mulVecLin := by
  obtain ⟨_, hT6, _, _, hT2, _, _, hW0⟩ := worked_eigenvectors 𝕜
  refine ⟨⟨![0, 1], hT6⟩, ⟨![4, -3], hT2⟩, hW0, ?_⟩
  rintro ⟨y, hy⟩
  have h0 : y 0 = 0 := by
    simpa [workedT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 0
  have h1 : y 1 = -1 := by
    simpa [workedT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 1
  have h2 : y 0 + y 1 = 1 := by
    simpa [workedT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 2
  have hcontra : (-1 : 𝕜) = 1 := by linear_combination h2 - h0 - h1
  have h20 : (2 : 𝕜) = 0 := by linear_combination -hcontra
  exact (by norm_num : (2 : 𝕜) ≠ 0) h20

end WorkedExample

end Papers.arxiv_2608_00367
