module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.CoupledSylvester
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Tangent Space of Isospectral Matrices

This module formalizes Section 2 (`sec:descrtang`) of Francesco Hrobat and Yuji Nakatsukasa,
"Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices" (`arXiv:2602.22084`),
developing the commutator description and left/right eigenvector characterization of the tangent
space to the isospectral manifold, block-diagonal off-diagonal reductions via Sylvester operators,
and similarity reductions with `ℓ₂` condition-number bounds:

1. **Isospectral tangent space and polynomial commutators**: `IsIsospectralTangent` and
   `isospectralTangent`, the algebraic first-order similarity expansion
   `conj_one_add_mul_sub_eq`, and polynomial commutator annihilation
   `aeval_mul_sub_mul_aeval` (`p(A) A - A p(A) = 0`).
2. **Eigenvector characterization (`thm:chartang`)**: for any diagonalizable matrix
   `A = X * diagonal d * Xinv` with distinct eigenvalues, `E` lies in the isospectral tangent space
   of `A` if and only if `⟪y i, E x i⟫_𝕜 = 0` (equivalently `star (y i) ⬝ᵥ (E *ᵥ x i) = 0`) for
   all left and right eigenvector pairs `(y i, x i)`
   (`isIsospectralTangent_iff_forall_inner_eq_zero`,
   `isIsospectralTangent_iff_forall_dotProduct_eq_zero`, and the biorthogonal form
   `isIsospectralTangent_iff_forall_inner_eq_zero_of_biorthogonal`).
3. **Block-diagonal reduction**: for block-diagonal `A = fromBlocks A₁ 0 0 A₂` and block
   off-diagonal `E = fromBlocks 0 E₁ E₂ 0`, commutator reduction to Sylvester equations
   `A₁ * B₁ - B₁ * A₂ = E₁` and `A₂ * B₂ - B₂ * A₁ = E₂`
   (`fromBlocks_offDiag_eq_commutator_of_sylvester`), annihilation on padded block eigenvectors
   (`star_elim_inl_dotProduct_fromBlocks_offDiag_mulVec`), and unique solvability over `ℂ` under
   disjoint spectra (`existsUnique_blockOffDiag_commutator_complex`).
4. **Similarity reduction and condition-number bounds**: reduction of `A + E` and
   `E = A * B - B * A` to the diagonal case (`add_eq_mul_add_conj`, `conj_commutator`) and `ℓ₂`
   operator-norm bounds `‖X⁻¹ * E * X‖ ≤ X.l2CondNumber * ‖E‖` and
   `‖X⁻¹ * B * X‖ ≤ X.l2CondNumber * ‖B‖`
   (`l2_opNorm_inv_mul_mul_le`, `l2_opNorm_similarity_bounds`).
5. **Non-diagonal `2 × 2` intended-domain witnesses**: explicit sheared `2 × 2` complex matrix
   `witnessMat` with distinct eigenvalues `1, 3`, verifying both tangent-space membership
   (`witnessPerturb`) and non-membership (`witnessNonTangentPerturb`) alongside the `ℓ₂` bounds
   (`tangentSpace_nonVacuity_witness`).

## Main declarations

- `IsIsospectralTangent`, `isIsospectralTangent_def`, `isIsospectralTangent_iff`,
  `isIsospectralTangent_zero`, `isIsospectralTangent_commutator`.
- `isospectralTangent`, `isospectralTangent_def`, `mem_isospectralTangent_iff`.
- `conj_one_add_mul_sub_eq`, `aeval_mul_sub_mul_aeval`, `mul_aeval_sub_aeval_mul`,
  `commutator_add_aeval`.
- `isIsospectralTangent_iff_diag_conj_diag_eq_zero`,
  `isIsospectralTangent_iff_forall_row_dotProduct_mulVec_col`,
  `rightEigenvector_mulVec`, `conjTranspose_mulVec_leftEigenvector`,
  `inner_leftEigenvector_rightEigenvector`,
  `isIsospectralTangent_iff_forall_inner_eq_zero`,
  `isIsospectralTangent_iff_forall_dotProduct_eq_zero`,
  `isIsospectralTangent_iff_forall_inner_eq_zero_of_biorthogonal`.
- `fromBlocks_diag_mul_offDiag_sub`, `fromBlocks_offDiag_eq_commutator_of_sylvester`,
  `isIsospectralTangent_fromBlocks_offDiag_of_sylvester`,
  `fromBlocks_diag_mulVec_elim_inl`, `fromBlocks_diag_conjTranspose_mulVec_elim_inl`,
  `star_elim_inl_dotProduct_fromBlocks_offDiag_mulVec`,
  `star_elim_inr_dotProduct_fromBlocks_offDiag_mulVec`,
  `inner_elim_inl_fromBlocks_offDiag_mulVec`,
  `existsUnique_blockOffDiag_commutator_complex`,
  `isIsospectralTangent_fromBlocks_offDiag_complex`.
- `add_eq_mul_add_conj`, `conj_commutator`, `add_commutator_eq_mul_add_commutator_conj`,
  `l2_opNorm_inv_mul_mul_le`, `l2_opNorm_conj_le_of_mul_eq_one`, `l2_opNorm_similarity_bounds`.
- `witnessShear`, `witnessEigs`, `witnessMat`, `witnessPerturb`, `witnessGen`,
  `witnessNonTangentPerturb`, `tangentSpace_nonVacuity_witness`.

## Source correspondence

- `main.tex`, Section `\label{sec:descrtang}` (lines 198–291):
  - Commutator tangent space and first-order expansion (lines 199–233):
    `IsIsospectralTangent`, `isospectralTangent`, `conj_one_add_mul_sub_eq`.
  - `\label{thm:chartang}` (lines 234–244): `isIsospectralTangent_iff_forall_inner_eq_zero`,
    `isIsospectralTangent_iff_forall_dotProduct_eq_zero`,
    `isIsospectralTangent_iff_forall_inner_eq_zero_of_biorthogonal`.
  - Polynomial commutator annihilation (lines 245–246): `aeval_mul_sub_mul_aeval`,
    `mul_aeval_sub_aeval_mul`, `commutator_add_aeval`.
  - Block-diagonal tangent space reduction (lines 250–280):
    `fromBlocks_diag_mul_offDiag_sub`, `fromBlocks_offDiag_eq_commutator_of_sylvester`,
    `star_elim_inl_dotProduct_fromBlocks_offDiag_mulVec`,
    `existsUnique_blockOffDiag_commutator_complex`,
    `isIsospectralTangent_fromBlocks_offDiag_complex`.
  - Similarity reduction and condition-number bounds (lines 282–290):
    `add_eq_mul_add_conj`, `conj_commutator`, `add_commutator_eq_mul_add_commutator_conj`,
    `l2_opNorm_inv_mul_mul_le`, `l2_opNorm_similarity_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_22084

open Matrix

/-! ### 1. Isospectral tangent space, first-order expansion, and polynomial commutators -/

section TangentSpaceDefs

section RingBasic

variable {n 𝕜 : Type*} [Fintype n] [Ring 𝕜]

/-- A matrix `E` belongs to the tangent space of the isospectral manifold at `A` when `E` has the
commutator form `E = A * B - B * A` for some matrix `B`. -/
def IsIsospectralTangent (A E : Matrix n n 𝕜) : Prop :=
  ∃ B : Matrix n n 𝕜, E = A * B - B * A

/-- Definitional characterization of `IsIsospectralTangent`. -/
theorem isIsospectralTangent_def (A E : Matrix n n 𝕜) :
    IsIsospectralTangent A E ↔ ∃ B : Matrix n n 𝕜, E = A * B - B * A :=
  Iff.rfl

/-- Characterization of `IsIsospectralTangent A E` as `∃ B, E = A * B - B * A`. -/
@[simp, grind =]
theorem isIsospectralTangent_iff (A E : Matrix n n 𝕜) :
    IsIsospectralTangent A E ↔ ∃ B : Matrix n n 𝕜, E = A * B - B * A :=
  Iff.rfl

/-- The zero perturbation belongs to the isospectral tangent space of every matrix `A`. -/
theorem isIsospectralTangent_zero (A : Matrix n n 𝕜) : IsIsospectralTangent A 0 :=
  ⟨0, by simp⟩

/-- Every commutator `A * B - B * A` belongs to the isospectral tangent space of `A`. -/
theorem isIsospectralTangent_commutator (A B : Matrix n n 𝕜) :
    IsIsospectralTangent A (A * B - B * A) :=
  ⟨B, rfl⟩

end RingBasic

section RingFintype

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜]

/-- Algebraic first-order expansion of `(W + P) * D * (W + P)⁻¹` around `A = W * D * Winv`:
replacing `(1 + Winv * P)⁻¹` by `1 - Winv * P` yields `A + (A * B - B * A) - B * A * B` for
`B = -(P * Winv)`. -/
theorem conj_one_add_mul_sub_eq {A W Winv D P : Matrix n n 𝕜}
    (hWWinv : W * Winv = 1) (hWinvW : Winv * W = 1) (hA : A = W * D * Winv) :
    let B : Matrix n n 𝕜 := -(P * Winv)
    W * (1 + Winv * P) * D * (1 - Winv * P) * Winv = A + (A * B - B * A) - B * A * B := by
  dsimp only
  have h1 : W * (1 + Winv * P) = W + P := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hWWinv, Matrix.one_mul]
  have h2 : (1 - Winv * P) * Winv = Winv - Winv * P * Winv := by
    rw [Matrix.sub_mul, Matrix.one_mul]
  have hPW : P * D * Winv = (P * Winv) * A := by
    rw [hA]
    calc
      P * D * Winv = P * (Winv * W) * D * Winv := by rw [hWinvW, Matrix.mul_one]
      _ = (P * Winv) * (W * D * Winv) := by simp only [Matrix.mul_assoc]
  have hAP : A * (P * Winv) = W * D * (Winv * P * Winv) := by
    rw [hA]
    simp only [Matrix.mul_assoc]
  have hPAP : P * D * (Winv * P * Winv) = (P * Winv) * A * (P * Winv) := by
    calc
      P * D * (Winv * P * Winv) = (P * D * Winv) * (P * Winv) := by
          simp only [Matrix.mul_assoc]
      _ = (P * Winv) * A * (P * Winv) := by rw [hPW]
  calc
    W * (1 + Winv * P) * D * (1 - Winv * P) * Winv
      = (W + P) * D * (Winv - Winv * P * Winv) := by
          rw [← h1, ← h2]
          simp only [Matrix.mul_assoc]
    _ = W * D * Winv + P * D * Winv - W * D * (Winv * P * Winv) -
          P * D * (Winv * P * Winv) := by
          simp only [Matrix.add_mul, Matrix.mul_sub]
          abel
    _ = A + (P * Winv) * A - A * (P * Winv) - (P * Winv) * A * (P * Winv) := by
          rw [← hA, hPW, ← hAP, hPAP]
    _ = A + (A * (-(P * Winv)) - (-(P * Winv)) * A) - (-(P * Winv)) * A * (-(P * Winv)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
          abel

end RingFintype

section CommRingSubmodule

variable {n 𝕜 : Type*} [Fintype n] [CommRing 𝕜]

/-- The tangent space of the isospectral manifold at `A : Matrix n n 𝕜` as a `𝕜`-submodule of
`Matrix n n 𝕜`, realized as the range of the Sylvester operator `B ↦ A * B - B * A`. -/
def isospectralTangent (A : Matrix n n 𝕜) : Submodule 𝕜 (Matrix n n 𝕜) :=
  LinearMap.range (Matrix.sylvesterMap A A)

/-- Definitional expansion of `isospectralTangent`. -/
theorem isospectralTangent_def (A : Matrix n n 𝕜) :
    isospectralTangent A = LinearMap.range (Matrix.sylvesterMap A A) :=
  rfl

/-- Membership in `isospectralTangent A` is equivalent to `IsIsospectralTangent A E`. -/
@[simp, grind =]
theorem mem_isospectralTangent_iff {A E : Matrix n n 𝕜} :
    E ∈ isospectralTangent A ↔ IsIsospectralTangent A E := by
  simp [isospectralTangent_def, IsIsospectralTangent, eq_comm]

end CommRingSubmodule

section CommRingPoly

open Polynomial

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

private lemma commute_aeval_self (A : Matrix n n 𝕜) (p : 𝕜[X]) :
    Commute (Polynomial.aeval A p) A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact ((Commute.refl A).pow_left k).smul_left c

/-- Polynomial commutator annihilation: for any polynomial `p : 𝕜[X]`, `p(A)` commutes with `A`,
so `Polynomial.aeval A p * A - A * Polynomial.aeval A p = 0`. -/
theorem aeval_mul_sub_mul_aeval (A : Matrix n n 𝕜) (p : 𝕜[X]) :
    Polynomial.aeval A p * A - A * Polynomial.aeval A p = 0 :=
  sub_eq_zero.mpr (commute_aeval_self A p).eq

/-- Symmetric polynomial commutator annihilation:
`A * Polynomial.aeval A p - Polynomial.aeval A p * A = 0`. -/
theorem mul_aeval_sub_aeval_mul (A : Matrix n n 𝕜) (p : 𝕜[X]) :
    A * Polynomial.aeval A p - Polynomial.aeval A p * A = 0 :=
  sub_eq_zero.mpr (commute_aeval_self A p).symm.eq

/-- Adding any polynomial `Polynomial.aeval A p` to `B` leaves the commutator `A * B - B * A`
unchanged. -/
theorem commutator_add_aeval (A B : Matrix n n 𝕜) (p : 𝕜[X]) :
    A * (B + Polynomial.aeval A p) - (B + Polynomial.aeval A p) * A = A * B - B * A := by
  rw [Matrix.mul_add, Matrix.add_mul, (commute_aeval_self A p).eq]
  abel

end CommRingPoly

end TangentSpaceDefs

/-! ### 2. Left and right eigenvector characterization (`thm:chartang`) -/

section EigenvectorCharacterization

section FieldFintype

variable {n 𝕜 : Type*} [Fintype n] [Field 𝕜]

/-- The pairing `(fun r ↦ Xinv i r) ⬝ᵥ (E *ᵥ (fun r ↦ X r i))` equals `(Xinv * E * X) i i`. -/
theorem row_dotProduct_mulVec_col (Xinv E X : Matrix n n 𝕜) (i : n) :
    (fun r ↦ Xinv i r) ⬝ᵥ (E *ᵥ (fun r ↦ X r i)) = (Xinv * E * X) i i := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc]

end FieldFintype

section FieldDecidable

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]

/-- Column `i` of `X` is a right eigenvector of `A = X * diagonal d * Xinv` with eigenvalue
`d i`. -/
theorem mulVec_col_of_diag {A X Xinv : Matrix n n 𝕜} {d : n → 𝕜}
    (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv) (i : n) :
    A *ᵥ (fun r ↦ X r i) = d i • (fun r ↦ X r i) := by
  rw [hA, ← mulVec_mulVec, ← mulVec_mulVec]
  have h1 : Xinv *ᵥ (fun r ↦ X r i) = fun k ↦ (1 : Matrix n n 𝕜) k i := by
    ext k
    have hk := congrArg (fun M : Matrix n n 𝕜 ↦ M k i) hXinvX
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hk
  have h2 : diagonal d *ᵥ (fun k ↦ (1 : Matrix n n 𝕜) k i) =
      fun k ↦ if k = i then d i else 0 := by
    ext k
    by_cases hk : k = i <;> simp [mulVec_diagonal, Matrix.one_apply, hk]
  rw [h1, h2]
  ext r
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Row `i` of `Xinv` is a left eigenvector of `A = X * diagonal d * Xinv` with eigenvalue `d i`. -/
theorem row_vecMul_of_diag {A X Xinv : Matrix n n 𝕜} {d : n → 𝕜}
    (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv) (i : n) :
    (fun r ↦ Xinv i r) ᵥ* A = d i • (fun r ↦ Xinv i r) := by
  rw [hA, ← vecMul_vecMul, ← vecMul_vecMul]
  have h1 : (fun r ↦ Xinv i r) ᵥ* X = fun k ↦ (1 : Matrix n n 𝕜) i k := by
    ext k
    have hk := congrArg (fun M : Matrix n n 𝕜 ↦ M i k) hXinvX
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using hk
  have h2 : (fun k ↦ (1 : Matrix n n 𝕜) i k) ᵥ* diagonal d =
      fun k ↦ if i = k then d i else 0 := by
    ext k
    by_cases hk : i = k <;> simp [vecMul_diagonal, Matrix.one_apply, hk]
  rw [h1, h2]
  ext c
  simp [Matrix.vecMul, dotProduct]

/-- For a diagonalizable matrix `A = X * diagonal d * Xinv` with distinct eigenvalues, `E` is a
commutator `A * B - B * A` if and only if the diagonal of `Xinv * E * X` vanishes identically. -/
theorem isIsospectralTangent_iff_diag_conj_diag_eq_zero
    {A X Xinv E : Matrix n n 𝕜} {d : n → 𝕜}
    (hXXinv : X * Xinv = 1) (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv)
    (hd : Pairwise (fun i j ↦ d i ≠ d j)) :
    IsIsospectralTangent A E ↔ ∀ i : n, (Xinv * E * X) i i = 0 := by
  constructor
  · rintro ⟨B, rfl⟩ i
    have hconj : Xinv * (A * B - B * A) * X =
        diagonal d * (Xinv * B * X) - (Xinv * B * X) * diagonal d := by
      rw [hA]
      calc
        Xinv * (X * diagonal d * Xinv * B - B * (X * diagonal d * Xinv)) * X
          = (Xinv * X) * diagonal d * (Xinv * B * X) -
              (Xinv * B * X) * diagonal d * (Xinv * X) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = diagonal d * (Xinv * B * X) - (Xinv * B * X) * diagonal d := by
              rw [hXinvX, Matrix.one_mul, Matrix.mul_one]
    rw [hconj]
    simp [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · intro hdiag
    let E' : Matrix n n 𝕜 := Xinv * E * X
    let B' : Matrix n n 𝕜 := Matrix.of fun i j ↦ if i = j then 0 else E' i j / (d i - d j)
    refine ⟨X * B' * Xinv, ?_⟩
    have hcomm' : diagonal d * B' - B' * diagonal d = E' := by
      ext i j
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp [B', E', hdiag i]
      · have hne : d i - d j ≠ 0 := sub_ne_zero.mpr (hd hij)
        simp only [B', Matrix.of_apply, hij, ↓reduceIte]
        field_simp
    calc
      E = (X * Xinv) * E * (X * Xinv) := by rw [hXXinv, Matrix.one_mul, Matrix.mul_one]
      _ = X * E' * Xinv := by simp only [E', Matrix.mul_assoc]
      _ = X * (diagonal d * B' - B' * diagonal d) * Xinv := by rw [hcomm']
      _ = X * diagonal d * B' * Xinv - X * B' * diagonal d * Xinv := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = X * diagonal d * (Xinv * X) * B' * Xinv -
            X * B' * (Xinv * X) * diagonal d * Xinv := by
          rw [hXinvX, Matrix.mul_one, Matrix.mul_one]
      _ = (X * diagonal d * Xinv) * (X * B' * Xinv) -
            (X * B' * Xinv) * (X * diagonal d * Xinv) := by
          simp only [Matrix.mul_assoc]
      _ = A * (X * B' * Xinv) - (X * B' * Xinv) * A := by rw [← hA]

/-- Algebraic row/column eigenvector characterization of `IsIsospectralTangent A E` over a field. -/
theorem isIsospectralTangent_iff_forall_row_dotProduct_mulVec_col
    {A X Xinv E : Matrix n n 𝕜} {d : n → 𝕜}
    (hXXinv : X * Xinv = 1) (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv)
    (hd : Pairwise (fun i j ↦ d i ≠ d j)) :
    IsIsospectralTangent A E ↔
      ∀ i : n, (fun r ↦ Xinv i r) ⬝ᵥ (E *ᵥ (fun r ↦ X r i)) = 0 := by
  rw [isIsospectralTangent_iff_diag_conj_diag_eq_zero hXXinv hXinvX hA hd]
  refine forall_congr' fun i ↦ ?_
  rw [row_dotProduct_mulVec_col]

end FieldDecidable

section RCLikeCase

open scoped InnerProductSpace

section RCLikeFintype

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Inner product `⟪y i, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜` equals `(Xinv * E * X) i i`. -/
theorem inner_leftEigenvector_mulVec_rightEigenvector (Xinv E X : Matrix n n 𝕜) (i : n) :
    ⟪(WithLp.toLp 2 (fun r ↦ star (Xinv i r)) : EuclideanSpace 𝕜 n),
      WithLp.toLp 2
        (E *ᵥ (WithLp.toLp 2 (fun r ↦ X r i) : EuclideanSpace 𝕜 n).ofLp)⟫_𝕜 =
      (Xinv * E * X) i i := by
  rw [← row_dotProduct_mulVec_col Xinv E X i]
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, star_star, dotProduct,
    mul_comm]

/-- Dot product `star y.ofLp ⬝ᵥ (E *ᵥ x.ofLp)` equals `(Xinv * E * X) i i`. -/
theorem star_leftEigenvector_dotProduct_mulVec_rightEigenvector
    (Xinv E X : Matrix n n 𝕜) (i : n) :
    star (WithLp.toLp 2 (fun r ↦ star (Xinv i r)) : EuclideanSpace 𝕜 n).ofLp ⬝ᵥ
        (E *ᵥ (WithLp.toLp 2 (fun r ↦ X r i) : EuclideanSpace 𝕜 n).ofLp) =
      (Xinv * E * X) i i := by
  rw [← row_dotProduct_mulVec_col Xinv E X i]
  simp [dotProduct]

end RCLikeFintype

section RCLikeDecidable

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Over an `RCLike` scalar field, `x i = WithLp.toLp 2 (fun r ↦ X r i)` satisfies
`A *ᵥ x.ofLp = d i • x.ofLp`. -/
theorem rightEigenvector_mulVec {A X Xinv : Matrix n n 𝕜} {d : n → 𝕜}
    (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv) (i : n) :
    let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun r ↦ X r i)
    A *ᵥ x.ofLp = d i • x.ofLp :=
  mulVec_col_of_diag hXinvX hA i

/-- Over an `RCLike` scalar field, `y i = WithLp.toLp 2 (fun r ↦ star (Xinv i r))` is a right
eigenvector of `Aᴴ` with eigenvalue `star (d i)`: `Aᴴ *ᵥ y.ofLp = star (d i) • y.ofLp`. -/
theorem conjTranspose_mulVec_leftEigenvector {A X Xinv : Matrix n n 𝕜} {d : n → 𝕜}
    (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv) (i : n) :
    let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun r ↦ star (Xinv i r))
    Aᴴ *ᵥ y.ofLp = star (d i) • y.ofLp := by
  dsimp only
  have hrow := row_vecMul_of_diag hXinvX hA i
  ext r
  have hcongr := congrArg star (congrFun hrow r)
  simpa only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Pi.smul_apply, smul_eq_mul, star_sum, star_mul', mul_comm] using hcongr

/-- Biorthogonality of the left and right eigenvector families:
`⟪y i, x j⟫_𝕜 = if i = j then 1 else 0`. -/
theorem inner_leftEigenvector_rightEigenvector (X Xinv : Matrix n n 𝕜)
    (hXinvX : Xinv * X = 1) (i j : n) :
    ⟪(WithLp.toLp 2 (fun r ↦ star (Xinv i r)) : EuclideanSpace 𝕜 n),
      WithLp.toLp 2 (fun r ↦ X r j)⟫_𝕜 = if i = j then 1 else 0 := by
  have hij : (Xinv * X) i j = (1 : Matrix n n 𝕜) i j := by rw [hXinvX]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, star_star,
    Matrix.mul_apply, Matrix.one_apply, mul_comm] using hij

/-- **Characterization of the isospectral tangent space**: for any diagonalizable matrix
`A = X * diagonal d * Xinv` with distinct eigenvalues, `E` has the commutator form
`E = A * B - B * A` if and only if `⟪y i, E x i⟫_𝕜 = 0` for all `i : n`. -/
theorem isIsospectralTangent_iff_forall_inner_eq_zero
    {A X Xinv E : Matrix n n 𝕜} {d : n → 𝕜}
    (hXXinv : X * Xinv = 1) (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv)
    (hd : Pairwise (fun i j ↦ d i ≠ d j)) :
    (∃ B : Matrix n n 𝕜, E = A * B - B * A) ↔
      ∀ i : n,
        ⟪(WithLp.toLp 2 (fun r ↦ star (Xinv i r)) : EuclideanSpace 𝕜 n),
          WithLp.toLp 2
            (E *ᵥ (WithLp.toLp 2 (fun r ↦ X r i) : EuclideanSpace 𝕜 n).ofLp)⟫_𝕜 = 0 := by
  rw [← isIsospectralTangent_iff,
    isIsospectralTangent_iff_diag_conj_diag_eq_zero hXXinv hXinvX hA hd]
  refine forall_congr' fun i ↦ ?_
  rw [inner_leftEigenvector_mulVec_rightEigenvector]

/-- Dot-product form of the tangent space characterization: `E = A * B - B * A` for some `B` if and
only if `star (y i).ofLp ⬝ᵥ (E *ᵥ (x i).ofLp) = 0` for all `i : n`. -/
theorem isIsospectralTangent_iff_forall_dotProduct_eq_zero
    {A X Xinv E : Matrix n n 𝕜} {d : n → 𝕜}
    (hXXinv : X * Xinv = 1) (hXinvX : Xinv * X = 1) (hA : A = X * diagonal d * Xinv)
    (hd : Pairwise (fun i j ↦ d i ≠ d j)) :
    (∃ B : Matrix n n 𝕜, E = A * B - B * A) ↔
      ∀ i : n,
        star (WithLp.toLp 2 (fun r ↦ star (Xinv i r)) : EuclideanSpace 𝕜 n).ofLp ⬝ᵥ
          (E *ᵥ (WithLp.toLp 2 (fun r ↦ X r i) : EuclideanSpace 𝕜 n).ofLp) = 0 := by
  rw [← isIsospectralTangent_iff,
    isIsospectralTangent_iff_diag_conj_diag_eq_zero hXXinv hXinvX hA hd]
  refine forall_congr' fun i ↦ ?_
  rw [star_leftEigenvector_dotProduct_mulVec_rightEigenvector]

/-- Biorthogonal eigenvector form of the tangent space characterization: given any biorthogonal
families `x, y : n → EuclideanSpace 𝕜 n` with `A *ᵥ (x i).ofLp = d i • (x i).ofLp`,
`⟪y i, x j⟫_𝕜 = if i = j then 1 else 0`, and distinct `d i`, `IsIsospectralTangent A E` holds if
and only if `⟪y i, WithLp.toLp 2 (E *ᵥ (x i).ofLp)⟫_𝕜 = 0` for all `i`. -/
theorem isIsospectralTangent_iff_forall_inner_eq_zero_of_biorthogonal
    {A E : Matrix n n 𝕜} {d : n → 𝕜} {x y : n → EuclideanSpace 𝕜 n}
    (hx : ∀ i : n, A *ᵥ (x i).ofLp = d i • (x i).ofLp)
    (hxy : ∀ i j : n, ⟪y i, x j⟫_𝕜 = if i = j then 1 else 0)
    (hd : Pairwise (fun i j ↦ d i ≠ d j)) :
    IsIsospectralTangent A E ↔
      ∀ i : n, ⟪y i, WithLp.toLp 2 (E *ᵥ (x i).ofLp)⟫_𝕜 = 0 := by
  let X : Matrix n n 𝕜 := Matrix.of fun r i ↦ (x i).ofLp r
  let Xinv : Matrix n n 𝕜 := Matrix.of fun i r ↦ star ((y i).ofLp r)
  have hXinvX : Xinv * X = 1 := by
    ext i j
    have hij := hxy i j
    simpa only [X, Xinv, Matrix.mul_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, ← RCLike.star_def, Matrix.one_apply, mul_comm] using hij
  have hdet : IsUnit X.det := by
    refine isUnit_iff_exists_inv.mpr ⟨Xinv.det, ?_⟩
    rw [mul_comm, ← Matrix.det_mul, hXinvX, Matrix.det_one]
  have hXXinv : X * Xinv = 1 := by
    rw [← Matrix.inv_eq_left_inv hXinvX, Matrix.mul_nonsing_inv X hdet]
  have hAX : A * X = X * diagonal d := by
    ext r j
    rw [Matrix.mul_diagonal]
    have hr := congrFun (hx j) r
    simpa only [X, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hr
  have hA : A = X * diagonal d * Xinv := by
    calc
      A = A * (X * Xinv) := by rw [hXXinv, Matrix.mul_one]
      _ = (A * X) * Xinv := (Matrix.mul_assoc A X Xinv).symm
      _ = X * diagonal d * Xinv := by rw [hAX]
  have hx_eq : ∀ i : n, (WithLp.toLp 2 (fun r ↦ X r i) : EuclideanSpace 𝕜 n) = x i :=
    fun i ↦ WithLp.ofLp_injective 2 rfl
  have hy_eq : ∀ i : n,
      (WithLp.toLp 2 (fun r ↦ star (Xinv i r)) : EuclideanSpace 𝕜 n) = y i := by
    intro i
    apply WithLp.ofLp_injective 2
    ext r
    simp [Xinv]
  rw [isIsospectralTangent_iff,
    isIsospectralTangent_iff_forall_inner_eq_zero hXXinv hXinvX hA hd]
  refine forall_congr' fun i ↦ ?_
  rw [hx_eq i, hy_eq i]

end RCLikeDecidable

end RCLikeCase

end EigenvectorCharacterization

/-! ### 3. Block-diagonal tangent space reduction -/

section BlockDiagonalReduction

section BlockRing

variable {m p 𝕜 : Type*} [Fintype m] [Fintype p] [Ring 𝕜]

/-- Block commutator identity for a block-diagonal matrix `fromBlocks A₁ 0 0 A₂` and a block
off-diagonal matrix `fromBlocks 0 B₁ B₂ 0`. -/
theorem fromBlocks_diag_mul_offDiag_sub (A₁ : Matrix m m 𝕜) (A₂ : Matrix p p 𝕜)
    (B₁ : Matrix m p 𝕜) (B₂ : Matrix p m 𝕜) :
    fromBlocks A₁ 0 0 A₂ * fromBlocks 0 B₁ B₂ 0 -
        fromBlocks 0 B₁ B₂ 0 * fromBlocks A₁ 0 0 A₂ =
      fromBlocks 0 (A₁ * B₁ - B₁ * A₂) (A₂ * B₂ - B₂ * A₁) 0 := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- If `E₁ = A₁ * B₁ - B₁ * A₂` and `E₂ = A₂ * B₂ - B₂ * A₁`, then `E = fromBlocks 0 E₁ E₂ 0`
equals `A * B - B * A` for `A = fromBlocks A₁ 0 0 A₂` and `B = fromBlocks 0 B₁ B₂ 0`. -/
theorem fromBlocks_offDiag_eq_commutator_of_sylvester
    {A₁ : Matrix m m 𝕜} {A₂ : Matrix p p 𝕜} {E₁ B₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (h₁ : E₁ = A₁ * B₁ - B₁ * A₂) (h₂ : E₂ = A₂ * B₂ - B₂ * A₁) :
    fromBlocks 0 E₁ E₂ 0 =
      fromBlocks A₁ 0 0 A₂ * fromBlocks 0 B₁ B₂ 0 -
        fromBlocks 0 B₁ B₂ 0 * fromBlocks A₁ 0 0 A₂ := by
  rw [fromBlocks_diag_mul_offDiag_sub, h₁, h₂]

/-- Block off-diagonal perturbations solving the two Sylvester equations belong to the isospectral
tangent space of `fromBlocks A₁ 0 0 A₂`. -/
theorem isIsospectralTangent_fromBlocks_offDiag_of_sylvester
    {A₁ : Matrix m m 𝕜} {A₂ : Matrix p p 𝕜} {E₁ B₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (h₁ : E₁ = A₁ * B₁ - B₁ * A₂) (h₂ : E₂ = A₂ * B₂ - B₂ * A₁) :
    IsIsospectralTangent (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 E₁ E₂ 0) :=
  ⟨fromBlocks 0 B₁ B₂ 0, fromBlocks_offDiag_eq_commutator_of_sylvester h₁ h₂⟩

/-- Padding a right eigenvector `x₁` of `A₁` by zeros yields a right eigenvector of
`fromBlocks A₁ 0 0 A₂`. -/
theorem fromBlocks_diag_mulVec_elim_inl (A₁ : Matrix m m 𝕜) (A₂ : Matrix p p 𝕜)
    {x₁ : m → 𝕜} {μ : 𝕜} (hx₁ : A₁ *ᵥ x₁ = μ • x₁) :
    fromBlocks A₁ 0 0 A₂ *ᵥ Sum.elim x₁ (0 : p → 𝕜) = μ • Sum.elim x₁ (0 : p → 𝕜) := by
  rw [fromBlocks_mulVec]
  ext idx
  rcases idx with i | j <;> simp [hx₁]

/-- Padding a left eigenvector `y₁` of `A₁` by zeros yields a left eigenvector of
`fromBlocks A₁ 0 0 A₂`. -/
theorem fromBlocks_diag_conjTranspose_mulVec_elim_inl [StarRing 𝕜]
    (A₁ : Matrix m m 𝕜) (A₂ : Matrix p p 𝕜) {y₁ : m → 𝕜} {μ : 𝕜}
    (hy₁ : A₁ᴴ *ᵥ y₁ = star μ • y₁) :
    (fromBlocks A₁ 0 0 A₂)ᴴ *ᵥ Sum.elim y₁ (0 : p → 𝕜) =
      star μ • Sum.elim y₁ (0 : p → 𝕜) := by
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  exact fromBlocks_diag_mulVec_elim_inl A₁ᴴ A₂ᴴ hy₁

/-- Every block off-diagonal perturbation `E = fromBlocks 0 E₁ E₂ 0` vanishes on padded left and
right vectors `Sum.elim y₁ 0` and `Sum.elim x₁ 0` from the first block. -/
theorem star_elim_inl_dotProduct_fromBlocks_offDiag_mulVec [StarRing 𝕜]
    (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) (x₁ y₁ : m → 𝕜) :
    star (Sum.elim y₁ (0 : p → 𝕜)) ⬝ᵥ
        (fromBlocks 0 E₁ E₂ 0 *ᵥ Sum.elim x₁ (0 : p → 𝕜)) = 0 := by
  rw [fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

/-- Every block off-diagonal perturbation `E = fromBlocks 0 E₁ E₂ 0` vanishes on padded left and
right vectors `Sum.elim 0 y₂` and `Sum.elim 0 x₂` from the second block. -/
theorem star_elim_inr_dotProduct_fromBlocks_offDiag_mulVec [StarRing 𝕜]
    (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) (x₂ y₂ : p → 𝕜) :
    star (Sum.elim (0 : m → 𝕜) y₂) ⬝ᵥ
        (fromBlocks 0 E₁ E₂ 0 *ᵥ Sum.elim (0 : m → 𝕜) x₂) = 0 := by
  rw [fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

end BlockRing

section BlockRCLike

open scoped InnerProductSpace

/-- Euclidean inner-product vanishing of `fromBlocks 0 E₁ E₂ 0` on zero-padded vectors from the
first block. -/
theorem inner_elim_inl_fromBlocks_offDiag_mulVec {m p 𝕜 : Type*} [Fintype m] [Fintype p]
    [RCLike 𝕜] (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) (x₁ y₁ : m → 𝕜) :
    ⟪(WithLp.toLp 2 (Sum.elim y₁ (0 : p → 𝕜)) : EuclideanSpace 𝕜 (m ⊕ p)),
      WithLp.toLp 2 (fromBlocks 0 E₁ E₂ 0 *ᵥ Sum.elim x₁ (0 : p → 𝕜))⟫_𝕜 = 0 := by
  have hdot := star_elim_inl_dotProduct_fromBlocks_offDiag_mulVec E₁ E₂ x₁ y₁
  simpa only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Pi.star_apply,
    dotProduct, mul_comm] using hdot

end BlockRCLike

section BlockComplex

variable {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- **Complex block-diagonal tangent space solvability**: when `A₁ : Matrix m m ℂ` and
`A₂ : Matrix p p ℂ` have disjoint complex spectra, every block off-diagonal perturbation
`E = fromBlocks 0 E₁ E₂ 0` admits unique matrices `B₁ : Matrix m p ℂ` and `B₂ : Matrix p m ℂ`
solving `E₁ = A₁ * B₁ - B₁ * A₂` and `E₂ = A₂ * B₂ - B₂ * A₁`, and hence
`E = fromBlocks A₁ 0 0 A₂ * fromBlocks 0 B₁ B₂ 0 - fromBlocks 0 B₁ B₂ 0 * fromBlocks A₁ 0 0 A₂`. -/
theorem existsUnique_blockOffDiag_commutator_complex
    {A₁ : Matrix m m ℂ} {A₂ : Matrix p p ℂ}
    (hdisj : Disjoint (spectrum ℂ A₁) (spectrum ℂ A₂))
    (E₁ : Matrix m p ℂ) (E₂ : Matrix p m ℂ) :
    ∃! B₁₂ : Matrix m p ℂ × Matrix p m ℂ,
      E₁ = A₁ * B₁₂.1 - B₁₂.1 * A₂ ∧
      E₂ = A₂ * B₁₂.2 - B₁₂.2 * A₁ ∧
      fromBlocks 0 E₁ E₂ 0 =
        fromBlocks A₁ 0 0 A₂ * fromBlocks 0 B₁₂.1 B₁₂.2 0 -
          fromBlocks 0 B₁₂.1 B₁₂.2 0 * fromBlocks A₁ 0 0 A₂ := by
  have hbij₁ : Function.Bijective (Matrix.sylvesterMap A₁ A₂) :=
    Matrix.bijective_sylvesterMap_complex_iff_disjoint_spectrum.mpr hdisj
  have hbij₂ : Function.Bijective (Matrix.sylvesterMap A₂ A₁) :=
    Matrix.bijective_sylvesterMap_complex_iff_disjoint_spectrum.mpr hdisj.symm
  obtain ⟨B₁, hB₁⟩ := hbij₁.surjective E₁
  obtain ⟨B₂, hB₂⟩ := hbij₂.surjective E₂
  rw [Matrix.sylvesterMap_apply] at hB₁ hB₂
  refine ⟨(B₁, B₂), ⟨hB₁.symm, hB₂.symm,
    fromBlocks_offDiag_eq_commutator_of_sylvester hB₁.symm hB₂.symm⟩, ?_⟩
  rintro ⟨B₁', B₂'⟩ ⟨h₁', h₂', -⟩
  have h1_eq : B₁' = B₁ := hbij₁.injective (by
    rw [Matrix.sylvesterMap_apply, Matrix.sylvesterMap_apply, ← h₁', hB₁])
  have h2_eq : B₂' = B₂ := hbij₂.injective (by
    rw [Matrix.sylvesterMap_apply, Matrix.sylvesterMap_apply, ← h₂', hB₂])
  exact Prod.ext h1_eq h2_eq

/-- When `A₁ : Matrix m m ℂ` and `A₂ : Matrix p p ℂ` have disjoint spectra, every block off-diagonal
perturbation `fromBlocks 0 E₁ E₂ 0` belongs to `IsIsospectralTangent (fromBlocks A₁ 0 0 A₂)`. -/
theorem isIsospectralTangent_fromBlocks_offDiag_complex
    {A₁ : Matrix m m ℂ} {A₂ : Matrix p p ℂ}
    (hdisj : Disjoint (spectrum ℂ A₁) (spectrum ℂ A₂))
    (E₁ : Matrix m p ℂ) (E₂ : Matrix p m ℂ) :
    IsIsospectralTangent (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 E₁ E₂ 0) := by
  obtain ⟨B₁₂, ⟨-, -, hcomm⟩, -⟩ :=
    existsUnique_blockOffDiag_commutator_complex hdisj E₁ E₂
  exact ⟨fromBlocks 0 B₁₂.1 B₁₂.2 0, hcomm⟩

end BlockComplex

end BlockDiagonalReduction

/-! ### 4. Similarity reduction and `ℓ₂` condition-number bounds -/

section SimilarityReduction

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

section RingSimilarity

variable [Ring 𝕜]

/-- Similarity reduction of `A + E` under `A = X * D * Xinv`:
`A + E = X * (D + Xinv * E * X) * Xinv`. -/
theorem add_eq_mul_add_conj {A D E X Xinv : Matrix n n 𝕜}
    (hXXinv : X * Xinv = 1) (hA : A = X * D * Xinv) :
    A + E = X * (D + Xinv * E * X) * Xinv := by
  calc
    A + E = X * D * Xinv + (X * Xinv) * E * (X * Xinv) := by
        rw [hA, hXXinv, Matrix.one_mul, Matrix.mul_one]
    _ = X * D * Xinv + X * (Xinv * E * X) * Xinv := by
        simp only [Matrix.mul_assoc]
    _ = X * (D + Xinv * E * X) * Xinv := by
        rw [Matrix.mul_add, Matrix.add_mul]

/-- Similarity reduction of a commutator `E = A * B - B * A` under `A = X * D * Xinv`:
`Xinv * E * X = D * (Xinv * B * X) - (Xinv * B * X) * D`. -/
theorem conj_commutator {A D E B X Xinv : Matrix n n 𝕜}
    (hXinvX : Xinv * X = 1) (hA : A = X * D * Xinv) (hE : E = A * B - B * A) :
    Xinv * E * X = D * (Xinv * B * X) - (Xinv * B * X) * D := by
  rw [hE, hA]
  calc
    Xinv * (X * D * Xinv * B - B * (X * D * Xinv)) * X
      = (Xinv * X) * D * (Xinv * B * X) - (Xinv * B * X) * D * (Xinv * X) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = D * (Xinv * B * X) - (Xinv * B * X) * D := by
          rw [hXinvX, Matrix.one_mul, Matrix.mul_one]

/-- Combined diagonal commutator reduction:
`A + E = X * (D + (D * (Xinv * B * X) - (Xinv * B * X) * D)) * Xinv`. -/
theorem add_commutator_eq_mul_add_commutator_conj {A D E B X Xinv : Matrix n n 𝕜}
    (hXXinv : X * Xinv = 1) (hXinvX : Xinv * X = 1)
    (hA : A = X * D * Xinv) (hE : E = A * B - B * A) :
    A + E = X * (D + (D * (Xinv * B * X) - (Xinv * B * X) * D)) * Xinv := by
  rw [add_eq_mul_add_conj hXXinv hA, conj_commutator hXinvX hA hE]

end RingSimilarity

section ConditionNumberEstimates

open scoped Matrix.Norms.L2Operator

variable [RCLike 𝕜]

/-- General `ℓ₂` operator-norm bound under similarity conjugation:
`‖X⁻¹ * M * X‖ ≤ X.l2CondNumber * ‖M‖`. -/
theorem l2_opNorm_inv_mul_mul_le (X M : Matrix n n 𝕜) :
    ‖X⁻¹ * M * X‖ ≤ X.l2CondNumber * ‖M‖ := by
  calc
    ‖X⁻¹ * M * X‖ ≤ ‖X⁻¹ * M‖ * ‖X‖ := norm_mul_le (X⁻¹ * M) X
    _ ≤ (‖X⁻¹‖ * ‖M‖) * ‖X‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le X⁻¹ M) (norm_nonneg X)
    _ = (‖X‖ * ‖X⁻¹‖) * ‖M‖ := by ring
    _ = X.l2CondNumber * ‖M‖ := by rw [Matrix.l2CondNumber_def]

/-- Similarity conjugation bound in terms of any right inverse `Xinv` with `X * Xinv = 1`:
`‖Xinv * M * X‖ ≤ X.l2CondNumber * ‖M‖`. -/
theorem l2_opNorm_conj_le_of_mul_eq_one {X Xinv : Matrix n n 𝕜}
    (hXXinv : X * Xinv = 1) (M : Matrix n n 𝕜) :
    ‖Xinv * M * X‖ ≤ X.l2CondNumber * ‖M‖ := by
  rw [← Matrix.inv_eq_right_inv hXXinv]
  exact l2_opNorm_inv_mul_mul_le X M

/-- Condition-number amplification bounds for `E` and `B` under similarity by a nonsingular
eigenvector matrix `X`: `‖X⁻¹ * E * X‖ ≤ X.l2CondNumber * ‖E‖` and
`‖X⁻¹ * B * X‖ ≤ X.l2CondNumber * ‖B‖`. -/
theorem l2_opNorm_similarity_bounds {X : Matrix n n 𝕜} (hX : IsUnit X)
    (E B : Matrix n n 𝕜) :
    ‖X⁻¹ * E * X‖ ≤ X.l2CondNumber * ‖E‖ ∧
      ‖X⁻¹ * B * X‖ ≤ X.l2CondNumber * ‖B‖ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hXXinv : X * X⁻¹ = 1 := mul_nonsing_inv X hdet
  exact ⟨l2_opNorm_conj_le_of_mul_eq_one hXXinv E,
    l2_opNorm_conj_le_of_mul_eq_one hXXinv B⟩

end ConditionNumberEstimates

end SimilarityReduction

/-! ### 5. Non-diagonal `2 × 2` intended-domain non-vacuity and separation witnesses -/

section NonVacuityWitness

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- Non-unitary upper-triangular shear eigenvector matrix `[[1, 1], [0, 1]]` on `Fin 2`. -/
def witnessShear : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then 0 else 1

/-- Explicit inverse `[[1, -1], [0, 1]]` of `witnessShear`. -/
def witnessShearInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -1) else if j = 0 then 0 else 1

/-- Simple eigenvalue vector `![1, 3]` for the `2 × 2` witness. -/
def witnessEigs : Fin 2 → ℂ := ![1, 3]

/-- Non-diagonal diagonalizable `2 × 2` matrix `witnessShear * diagonal ![1, 3] * witnessShear⁻¹`
(equal to `[[1, 2], [0, 3]]`). -/
noncomputable def witnessMat : Matrix (Fin 2) (Fin 2) ℂ :=
  witnessShear * diagonal witnessEigs * witnessShear⁻¹

/-- Off-diagonal tangent-space perturbation `[[0, 1], [0, 0]]` for `witnessMat`. -/
def witnessPerturb : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Commutator generator `[[0, -1/2], [0, 0]]` satisfying
`witnessPerturb = witnessMat * witnessGen - witnessGen * witnessMat`. -/
noncomputable def witnessGen : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -(1 / 2 : ℂ) else 0

/-- Off-diagonal perturbation `[[0, 0], [1, 0]]` that does not belong to the isospectral tangent
space of the non-diagonal matrix `witnessMat`. -/
def witnessNonTangentPerturb : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0

private lemma witnessShear_mul_inv : witnessShear * witnessShearInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessShear, witnessShearInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessShearInv_mul : witnessShearInv * witnessShear = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessShear, witnessShearInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessShear_inv_eq : witnessShear⁻¹ = witnessShearInv :=
  Matrix.inv_eq_right_inv witnessShear_mul_inv

/-- **Intended-domain non-vacuity and separation witness**: `witnessMat = [[1, 2], [0, 3]]` is a
non-diagonal `2 × 2` complex matrix with distinct eigenvalues `1, 3` and nonsingular eigenvector
matrix `witnessShear = [[1, 1], [0, 1]]`, such that:
1. `witnessPerturb = [[0, 1], [0, 0]]` satisfies all eigenvector orthogonality constraints of
   `isIsospectralTangent_iff_forall_inner_eq_zero` and `witnessPerturb = [witnessMat, witnessGen]`;
2. `witnessPerturb` and `witnessGen` satisfy the `ℓ₂` condition-number bounds under `witnessShear`;
3. `witnessNonTangentPerturb = [[0, 0], [1, 0]]` is off-diagonal yet not in the tangent space. -/
theorem tangentSpace_nonVacuity_witness :
    IsUnit witnessShear ∧
      witnessShear * witnessShear⁻¹ = 1 ∧
      witnessShear⁻¹ * witnessShear = 1 ∧
      witnessMat 0 1 = 2 ∧
      witnessMat 0 1 ≠ 0 ∧
      Pairwise (fun i j : Fin 2 ↦ witnessEigs i ≠ witnessEigs j) ∧
      (∀ i : Fin 2,
        ⟪(WithLp.toLp 2 (fun r ↦ star (witnessShear⁻¹ i r)) : EuclideanSpace ℂ (Fin 2)),
          WithLp.toLp 2
            (witnessPerturb *ᵥ
              (WithLp.toLp 2 (fun r ↦ witnessShear r i) : EuclideanSpace ℂ (Fin 2)).ofLp)⟫_ℂ =
          0) ∧
      witnessPerturb = witnessMat * witnessGen - witnessGen * witnessMat ∧
      IsIsospectralTangent witnessMat witnessPerturb ∧
      ‖witnessShear⁻¹ * witnessPerturb * witnessShear‖ ≤
        witnessShear.l2CondNumber * ‖witnessPerturb‖ ∧
      ‖witnessShear⁻¹ * witnessGen * witnessShear‖ ≤
        witnessShear.l2CondNumber * ‖witnessGen‖ ∧
      ¬ IsIsospectralTangent witnessMat witnessNonTangentPerturb := by
  have hunit : IsUnit witnessShear :=
    ⟨⟨witnessShear, witnessShearInv, witnessShear_mul_inv, witnessShearInv_mul⟩, rfl⟩
  have hXXinv : witnessShear * witnessShear⁻¹ = 1 := by
    rw [witnessShear_inv_eq, witnessShear_mul_inv]
  have hXinvX : witnessShear⁻¹ * witnessShear = 1 := by
    rw [witnessShear_inv_eq, witnessShearInv_mul]
  have hMat_eq : witnessMat = witnessShear * diagonal witnessEigs * witnessShear⁻¹ := rfl
  have hMat : witnessMat = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : ℂ) else 2) else if j = 0 then 0 else 3 := by
    rw [witnessMat, witnessShear_inv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessShear, witnessShearInv, witnessEigs, Matrix.mul_apply, Fin.sum_univ_two];
      norm_num
  have hMat01 : witnessMat 0 1 = 2 := by
    rw [hMat]
    simp
  have hMat01_ne : witnessMat 0 1 ≠ 0 := by
    rw [hMat01]
    norm_num
  have hpw : Pairwise (fun i j : Fin 2 ↦ witnessEigs i ≠ witnessEigs j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [witnessEigs]
    · simp [witnessEigs]
    · exact absurd rfl hij
  have hcomm : witnessPerturb = witnessMat * witnessGen - witnessGen * witnessMat := by
    rw [hMat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessPerturb, witnessGen, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htan : IsIsospectralTangent witnessMat witnessPerturb :=
    ⟨witnessGen, hcomm⟩
  have hinner : ∀ i : Fin 2,
      ⟪(WithLp.toLp 2 (fun r ↦ star (witnessShear⁻¹ i r)) : EuclideanSpace ℂ (Fin 2)),
        WithLp.toLp 2
          (witnessPerturb *ᵥ
            (WithLp.toLp 2 (fun r ↦ witnessShear r i) : EuclideanSpace ℂ (Fin 2)).ofLp)⟫_ℂ =
        0 :=
    (isIsospectralTangent_iff_forall_inner_eq_zero hXXinv hXinvX hMat_eq hpw).mp htan
  obtain ⟨hboundE, hboundB⟩ := l2_opNorm_similarity_bounds hunit witnessPerturb witnessGen
  have hnontan : ¬ IsIsospectralTangent witnessMat witnessNonTangentPerturb := by
    rw [isIsospectralTangent_iff_diag_conj_diag_eq_zero hXXinv hXinvX hMat_eq hpw]
    push Not
    refine ⟨0, ?_⟩
    rw [witnessShear_inv_eq]
    simp [witnessShear, witnessShearInv, witnessNonTangentPerturb,
      Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hunit, hXXinv, hXinvX, hMat01, hMat01_ne, hpw, hinner, hcomm, htan,
    hboundE, hboundB, hnontan⟩

end NonVacuityWitness

end Papers.arxiv_2602_22084
