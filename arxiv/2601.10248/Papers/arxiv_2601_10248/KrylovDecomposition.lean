module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grigori, Daniel Kressner, Nian Shao,
   Igor Simunec, "Restoring Similarity in Randomized Krylov Methods with Applications to
   Eigenvalue Problems and Matrix Functions", arXiv:2601.10248,
   https://arxiv.org/abs/2601.10248, DOI: https://doi.org/10.1137/26m1841641. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Papers.arxiv_2601_10248.ArnoldiBasics

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

/-!
# Krylov Decompositions and Similarity-Restoring Randomized Arnoldi (`arXiv:2601.10248`)

This module formalizes Subsections 2.2–2.3 (`algorithm.tex`, lines 64–193) of *Restoring Similarity
in Randomized Krylov Methods with Applications to Eigenvalue Problems and Matrix Functions*
(`arXiv:2601.10248`):

1. **Orthogonal-residual and orthonormal Krylov decompositions (Equations (2.4)–(2.5),
   Theorem 2.2)**: `IsOrthKrylovDecomp` and `IsOrthonormalKrylovDecomp`, pseudoinverse
   projection `U.pinv * A * U = H_hat`, similarity and associated orthonormal Krylov decomposition
   for every orthonormal basis `Q_hat` of `range U`, existence of `Q_hat` via thin polar
   factorization, and the converse similarity theorem.
2. **Properties and FOM recovery (`algorithm.tex:103-133`)**: residual orthogonality,
numerical-range
   compression inclusion `numericalRange_conjTranspose_mul_mul_subset_self`, spectral inclusion in
   `A.numericalRange` (and reality of eigenvalues when `A` is Hermitian), a `Fin 2` witness showing
   `H_hat.numericalRange ⊆ A.numericalRange` can fail, and exact recovery of the FOM linear-system
   approximation.
3. **Similarity-restoring randomized Arnoldi (Equations (2.6)–(2.8), Algorithm 1)**:
   `similarityCorrectionVec`, `correctedNextVec`, `correctedKrylovMatrix`, least-squares
   optimality and uniqueness, normal and Cholesky solver formulas, unconditional orthogonality
   `Uᴴ *ᵥ correctedNextVec = 0`, and upper-Hessenberg `IsOrthKrylovDecomp` construction from
   `IsRandArnoldiDecomp`.

## Main declarations

- `Papers.arxiv_2601_10248.IsOrthKrylovDecomp`,
  `Papers.arxiv_2601_10248.IsOrthonormalKrylovDecomp`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.pinv_mul_mul`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.similarity_and_associated_orthonormal_decomp`,
  `Papers.arxiv_2601_10248.exists_orthonormalBasis_of_mulVec_injective`,
  `Papers.arxiv_2601_10248.IsOrthonormalKrylovDecomp.eq_conj_of_isOrthKrylovDecomp_of_range_eq`.
- `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.inner_residual_eq_zero`,
  `Papers.arxiv_2601_10248.numericalRange_conjTranspose_mul_mul_subset_self`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.eigenvalue_mem_numericalRange`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.eigenvalue_im_eq_zero_of_isHermitian`,
  `Papers.arxiv_2601_10248.exists_isOrthKrylovDecomp_not_numericalRange_subset_fin_two`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.galerkin_fom_iff`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.fom_sol_eq_arnoldi_fom_sol`.
- `Papers.arxiv_2601_10248.similarityCorrectionVec`,
  `Papers.arxiv_2601_10248.correctedNextVec`,
  `Papers.arxiv_2601_10248.correctedKrylovMatrix`,
  `Papers.arxiv_2601_10248.similarityCorrectionVec_eq_normal`,
  `Papers.arxiv_2601_10248.similarityCorrectionVec_eq_cholesky`,
  `Papers.arxiv_2601_10248.conjTranspose_mulVec_correctedNextVec`,
  `Papers.arxiv_2601_10248.isOrthKrylovDecomp_correctedKrylovMatrix`,
  `Papers.arxiv_2601_10248.IsRandArnoldiDecomp.isOrthKrylovDecomp_corrected`.

## Source correspondence

- `algorithm.tex`, Section 2:
  - Subsection 2.2 (Equations (2.4)–(2.5), Theorem 2.2):
    `IsOrthKrylovDecomp`, `IsOrthonormalKrylovDecomp`,
    `IsOrthKrylovDecomp.similarity_and_associated_orthonormal_decomp`,
    `IsOrthonormalKrylovDecomp.eq_conj_of_isOrthKrylovDecomp_of_range_eq`,
    `IsOrthKrylovDecomp.inner_residual_eq_zero`,
    `numericalRange_conjTranspose_mul_mul_subset_self`,
    `IsOrthKrylovDecomp.eigenvalue_mem_numericalRange`,
    `exists_isOrthKrylovDecomp_not_numericalRange_subset_fin_two`,
    `IsOrthKrylovDecomp.galerkin_fom_iff`, `IsOrthKrylovDecomp.fom_sol_eq_arnoldi_fom_sol`.
  - Subsection 2.3 (Equations (2.6)–(2.8), Algorithm 1):
    `similarityCorrectionVec`, `correctedNextVec`, `correctedKrylovMatrix`,
    `similarityCorrectionVec_eq_normal`, `similarityCorrectionVec_eq_cholesky`,
    `isOrthKrylovDecomp_correctedKrylovMatrix`,
    `IsRandArnoldiDecomp.isOrthKrylovDecomp_corrected`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

/-! ### Private Algebraic Helpers -/

private lemma mul_vecMulVec {m n p R : Type*} [Fintype n] [Semiring R]
    (M : Matrix m n R) (u : n → R) (v : p → R) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc]

private lemma vecMulVec_mul {m n p R : Type*} [Fintype n] [CommSemiring R]
    (u : m → R) (v : n → R) (M : Matrix n p R) :
    Matrix.vecMulVec u v * M = Matrix.vecMulVec u (v ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma vecMul_eq_star_conjTranspose_mulVec {n p R : Type*} [Fintype n]
    [CommSemiring R] [StarRing R] (v : n → R) (M : Matrix n p R) :
    star v ᵥ* M = star (Mᴴ *ᵥ v) := by
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

private lemma vecMulVec_star_mulVec {m n p R : Type*} [Fintype n] [CommSemiring R] [StarRing R]
    (u : m → R) (c : n → R) (M : Matrix n p R) :
    Matrix.vecMulVec u (star c) * M = Matrix.vecMulVec u (star (Mᴴ *ᵥ c)) := by
  rw [vecMulVec_mul]
  congr 1
  exact vecMul_eq_star_conjTranspose_mulVec c M

private lemma isUnit_conjTranspose {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] [StarRing R] {M : Matrix k k R} (hM : IsUnit M) : IsUnit Mᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rw [Matrix.det_conjTranspose]
  exact hM.map (starRingEnd R)

private lemma mul_nonsing_inv_self_cancel {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] {M : Matrix k k R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma nonsing_inv_mul_self_cancel {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] {M : Matrix k k R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

/-! ### 1. Orthogonal-Residual & Orthonormal Krylov Decompositions and Similarity Theorem -/

section KrylovDecomp

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]

/-- An **orthogonal-residual Krylov decomposition** of `A : Matrix n n 𝕜`:
`U` has full column rank (`Function.Injective U.mulVec`),
`A * U = U * H_hat + u_hat * cᴴ`, and `Uᴴ * u_hat = 0`. -/
def IsOrthKrylovDecomp (A : Matrix n n 𝕜) (U : Matrix n k 𝕜) (H_hat : Matrix k k 𝕜)
    (u_hat : EuclideanSpace 𝕜 n) (c : k → 𝕜) : Prop :=
  Function.Injective U.mulVec ∧
    A * U = U * H_hat + Matrix.vecMulVec u_hat.ofLp (star c) ∧
    Uᴴ *ᵥ u_hat.ofLp = 0

/-- Definitional expansion of `IsOrthKrylovDecomp`. -/
theorem isOrthKrylovDecomp_def (A : Matrix n n 𝕜) (U : Matrix n k 𝕜) (H_hat : Matrix k k 𝕜)
    (u_hat : EuclideanSpace 𝕜 n) (c : k → 𝕜) :
    IsOrthKrylovDecomp A U H_hat u_hat c ↔
      Function.Injective U.mulVec ∧
        A * U = U * H_hat + Matrix.vecMulVec u_hat.ofLp (star c) ∧
        Uᴴ *ᵥ u_hat.ofLp = 0 := Iff.rfl

/-- Simplification characterization of `IsOrthKrylovDecomp`. -/
@[simp, grind =]
theorem isOrthKrylovDecomp_iff {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜} :
    IsOrthKrylovDecomp A U H_hat u_hat c ↔
      Function.Injective U.mulVec ∧
        A * U = U * H_hat + Matrix.vecMulVec u_hat.ofLp (star c) ∧
        Uᴴ *ᵥ u_hat.ofLp = 0 := Iff.rfl

/-- An **orthonormal Krylov decomposition** of `A : Matrix n n 𝕜`:
`Qᴴ * Q = 1`, `A * Q = Q * G + u_hat * c_hatᴴ`, and `Qᴴ * u_hat = 0`. -/
def IsOrthonormalKrylovDecomp [DecidableEq k] (A : Matrix n n 𝕜) (Q : Matrix n k 𝕜)
    (G : Matrix k k 𝕜) (u_hat : EuclideanSpace 𝕜 n) (c_hat : k → 𝕜) : Prop :=
  Qᴴ * Q = 1 ∧
    A * Q = Q * G + Matrix.vecMulVec u_hat.ofLp (star c_hat) ∧
    Qᴴ *ᵥ u_hat.ofLp = 0

/-- Definitional expansion of `IsOrthonormalKrylovDecomp`. -/
theorem isOrthonormalKrylovDecomp_def [DecidableEq k] (A : Matrix n n 𝕜) (Q : Matrix n k 𝕜)
    (G : Matrix k k 𝕜) (u_hat : EuclideanSpace 𝕜 n) (c_hat : k → 𝕜) :
    IsOrthonormalKrylovDecomp A Q G u_hat c_hat ↔
      Qᴴ * Q = 1 ∧
        A * Q = Q * G + Matrix.vecMulVec u_hat.ofLp (star c_hat) ∧
        Qᴴ *ᵥ u_hat.ofLp = 0 := Iff.rfl

/-- Simplification characterization of `IsOrthonormalKrylovDecomp`. -/
@[simp, grind =]
theorem isOrthonormalKrylovDecomp_iff [DecidableEq k] {A : Matrix n n 𝕜} {Q : Matrix n k 𝕜}
    {G : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c_hat : k → 𝕜} :
    IsOrthonormalKrylovDecomp A Q G u_hat c_hat ↔
      Qᴴ * Q = 1 ∧
        A * Q = Q * G + Matrix.vecMulVec u_hat.ofLp (star c_hat) ∧
        Qᴴ *ᵥ u_hat.ofLp = 0 := Iff.rfl

/-- Every orthonormal Krylov decomposition is an orthogonal-residual Krylov decomposition. -/
theorem IsOrthonormalKrylovDecomp.isOrthKrylovDecomp [DecidableEq k] {A : Matrix n n 𝕜}
    {Q : Matrix n k 𝕜} {G : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c_hat : k → 𝕜}
    (h : IsOrthonormalKrylovDecomp A Q G u_hat c_hat) :
    IsOrthKrylovDecomp A Q G u_hat c_hat := by
  rcases isOrthonormalKrylovDecomp_iff.mp h with ⟨hQ, hAQ, hQu⟩
  refine (isOrthKrylovDecomp_iff).mpr ⟨fun x y hxy ↦ ?_, hAQ, hQu⟩
  have hmul : (Qᴴ * Q) *ᵥ x = (Qᴴ * Q) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa only [hQ, Matrix.one_mulVec] using hmul

/-- Galerkin identity for an orthonormal Krylov decomposition: `Qᴴ * A * Q = G`. -/
theorem IsOrthonormalKrylovDecomp.conjTranspose_mul_mul [DecidableEq k] {A : Matrix n n 𝕜}
    {Q : Matrix n k 𝕜} {G : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c_hat : k → 𝕜}
    (h : IsOrthonormalKrylovDecomp A Q G u_hat c_hat) : Qᴴ * A * Q = G := by
  rcases isOrthonormalKrylovDecomp_iff.mp h with ⟨hQ, hAQ, hQu⟩
  calc Qᴴ * A * Q
      = Qᴴ * (A * Q) := Matrix.mul_assoc Qᴴ A Q
    _ = Qᴴ * (Q * G + Matrix.vecMulVec u_hat.ofLp (star c_hat)) := by rw [hAQ]
    _ = (Qᴴ * Q) * G + Matrix.vecMulVec (Qᴴ *ᵥ u_hat.ofLp) (star c_hat) := by
          rw [Matrix.mul_add, Matrix.mul_assoc, mul_vecMulVec]
    _ = 1 * G + Matrix.vecMulVec 0 (star c_hat) := by rw [hQ, hQu]
    _ = G := by
          rw [Matrix.one_mul, show Matrix.vecMulVec (0 : k → 𝕜) (star c_hat) = 0 by
            ext; simp [Matrix.vecMulVec_apply], add_zero]

/-- Every standard Arnoldi decomposition `A.IsArnoldiDecomp Q G g_next q_next` is an orthonormal
Krylov decomposition with `c_hat j = if (j : ℕ) + 1 = m then star g_next else 0`. -/
theorem IsArnoldiDecomp.isOrthonormalKrylovDecomp [DecidableEq n] {m : ℕ}
    {A : Matrix n n 𝕜} {Q : Matrix n (Fin m) 𝕜} {G : Matrix (Fin m) (Fin m) 𝕜}
    {g_next : 𝕜} {q_next : EuclideanSpace 𝕜 n} (h : A.IsArnoldiDecomp Q G g_next q_next) :
    IsOrthonormalKrylovDecomp A Q G q_next
      (fun j : Fin m ↦ if (j : ℕ) + 1 = m then star g_next else 0) := by
  rcases (Matrix.isArnoldiDecomp_iff).mp h with ⟨hQ, hq, -, -, hAQ⟩
  refine (isOrthonormalKrylovDecomp_iff).mpr ⟨hQ, ?_, ?_⟩
  · rw [hAQ]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
    by_cases hj : (j : ℕ) + 1 = m
    · simp [hj, mul_comm]
    · simp [hj]
  · simpa [Matrix.toLpLin_apply] using congr_arg (WithLp.ofLp (p := 2)) hq

/-- Under `IsOrthKrylovDecomp`, `U.pinv *ᵥ u_hat.ofLp = 0`. -/
theorem IsOrthKrylovDecomp.pinv_mulVec_u_hat {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) : U.pinv *ᵥ u_hat.ofLp = 0 := by
  classical
  rcases isOrthKrylovDecomp_iff.mp h with ⟨hU_inj, -, hUu⟩
  rw [Matrix.pinv_eq_of_mulVec_injective hU_inj, ← Matrix.mulVec_mulVec, hUu, Matrix.mulVec_zero]

/-- **Pseudoinverse projection identity**: under `IsOrthKrylovDecomp`,
`U.pinv * A * U = H_hat`. -/
theorem IsOrthKrylovDecomp.pinv_mul_mul {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) : U.pinv * A * U = H_hat := by
  classical
  rcases isOrthKrylovDecomp_iff.mp h with ⟨hU_inj, hAU, _⟩
  have hG_unit : IsUnit (Uᴴ * U) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mpr hU_inj
  have hpinvU : U.pinv * U = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hU_inj, Matrix.mul_assoc,
      nonsing_inv_mul_self_cancel hG_unit]
  calc U.pinv * A * U
      = U.pinv * (A * U) := Matrix.mul_assoc U.pinv A U
    _ = U.pinv * (U * H_hat + Matrix.vecMulVec u_hat.ofLp (star c)) := by rw [hAU]
    _ = (U.pinv * U) * H_hat + Matrix.vecMulVec (U.pinv *ᵥ u_hat.ofLp) (star c) := by
          rw [Matrix.mul_add, Matrix.mul_assoc, mul_vecMulVec]
    _ = 1 * H_hat + Matrix.vecMulVec 0 (star c) := by rw [hpinvU, h.pinv_mulVec_u_hat]
    _ = H_hat := by
          rw [Matrix.one_mul, show Matrix.vecMulVec (0 : k → 𝕜) (star c) = 0 by
            ext; simp [Matrix.vecMulVec_apply], add_zero]

section SimilarityRestoration

variable [DecidableEq k]

/-- For an orthonormal basis matrix `Q_hat` of `LinearMap.range U.toEuclideanLin`,
`U = Q_hat * (Q_hatᴴ * U)`. -/
theorem eq_mul_conjTranspose_mul_of_range_eq {U Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    U = Q_hat * (Q_hatᴴ * U) := by
  classical
  have hcol (x : EuclideanSpace 𝕜 k) :
      U.toEuclideanLin x = Q_hat.toEuclideanLin ((Q_hatᴴ * U).toEuclideanLin x) := by
    have hx_mem : U.toEuclideanLin x ∈ LinearMap.range Q_hat.toEuclideanLin :=
      hQ_range ▸ ⟨x, rfl⟩
    rcases hx_mem with ⟨y, hy⟩
    have hy_eq : y = (Q_hatᴴ * U).toEuclideanLin x := by
      calc y = (Q_hatᴴ * Q_hat).toEuclideanLin y := by
            rw [hQ_orth]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
        _ = Q_hatᴴ.toEuclideanLin (Q_hat.toEuclideanLin y) := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = Q_hatᴴ.toEuclideanLin (U.toEuclideanLin x) := by rw [hy]
        _ = (Q_hatᴴ * U).toEuclideanLin x := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hy, hy_eq]
  ext i j
  have heq := congr_arg (fun v : EuclideanSpace 𝕜 n ↦ v.ofLp i)
    (hcol (EuclideanSpace.single j 1))
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_single_one, ← Matrix.col_mul_eq_mulVec_col,
    Matrix.col_apply, EuclideanSpace.single] using heq

/-- If `U.mulVec` is injective and `Q_hat` is an orthonormal basis of `range U`, then
`Q_hatᴴ * U` is nonsingular (`IsUnit`). -/
theorem isUnit_conjTranspose_mul_of_range_eq {U Q_hat : Matrix n k 𝕜}
    (hU_inj : Function.Injective U.mulVec) (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    IsUnit (Q_hatᴴ * U) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hU_eq : U = Q_hat * (Q_hatᴴ * U) :=
    eq_mul_conjTranspose_mul_of_range_eq hQ_orth hQ_range
  apply hU_inj
  rw [hU_eq]
  conv_lhs => rw [← Matrix.mulVec_mulVec]
  conv_rhs => rw [← Matrix.mulVec_mulVec]
  rw [hxy]

/-- Under `IsOrthKrylovDecomp A U H_hat u_hat c`, if `Q_hat` satisfies `Q_hatᴴ * Q_hat = 1` and
`range Q_hat = range U`, then `Q_hatᴴ * U` is a unit. -/
theorem IsOrthKrylovDecomp.isUnit_conjTranspose_mul {A : Matrix n n 𝕜} {U : Matrix n k 𝕜}
    {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    IsUnit (Q_hatᴴ * U) :=
  isUnit_conjTranspose_mul_of_range_eq (isOrthKrylovDecomp_iff.mp h).1 hQ_orth hQ_range

private lemma similarity_core {A : Matrix n n 𝕜} {U : Matrix n k 𝕜}
    {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    let R := Q_hatᴴ * U
    Q_hatᴴ *ᵥ u_hat.ofLp = 0 ∧
      A * Q_hat = Q_hat * (R * H_hat * R⁻¹) + Matrix.vecMulVec u_hat.ofLp (star ((R⁻¹)ᴴ *ᵥ c)) ∧
      Q_hatᴴ * A * Q_hat = R * H_hat * R⁻¹ := by
  intro R
  have hR_unit : IsUnit R := h.isUnit_conjTranspose_mul hQ_orth hQ_range
  have hU_eq : U = Q_hat * R := eq_mul_conjTranspose_mul_of_range_eq hQ_orth hQ_range
  have hQ_eq : Q_hat = U * R⁻¹ := by
    rw [hU_eq, Matrix.mul_assoc, mul_nonsing_inv_self_cancel hR_unit, Matrix.mul_one]
  rcases isOrthKrylovDecomp_iff.mp h with ⟨-, hAU, hUu⟩
  have hQu : Q_hatᴴ *ᵥ u_hat.ofLp = 0 := by
    rw [hQ_eq, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hUu, Matrix.mulVec_zero]
  have hAQ_sim : A * Q_hat = Q_hat * (R * H_hat * R⁻¹) +
      Matrix.vecMulVec u_hat.ofLp (star ((R⁻¹)ᴴ *ᵥ c)) := by
    calc A * Q_hat = (A * U) * R⁻¹ := by rw [hQ_eq, Matrix.mul_assoc]
      _ = (U * H_hat + Matrix.vecMulVec u_hat.ofLp (star c)) * R⁻¹ := by rw [hAU]
      _ = Q_hat * (R * H_hat * R⁻¹) + Matrix.vecMulVec u_hat.ofLp (star ((R⁻¹)ᴴ *ᵥ c)) := by
            rw [Matrix.add_mul, hU_eq, vecMulVec_star_mulVec]
            simp only [Matrix.mul_assoc]
  have hG_eq : Q_hatᴴ * A * Q_hat = R * H_hat * R⁻¹ := by
    calc Q_hatᴴ * A * Q_hat = Q_hatᴴ * (A * Q_hat) := Matrix.mul_assoc Q_hatᴴ A Q_hat
      _ = (Q_hatᴴ * Q_hat) * (R * H_hat * R⁻¹) +
            Matrix.vecMulVec (Q_hatᴴ *ᵥ u_hat.ofLp) (star ((R⁻¹)ᴴ *ᵥ c)) := by
            rw [hAQ_sim, Matrix.mul_add, mul_vecMulVec]
            simp only [Matrix.mul_assoc]
      _ = R * H_hat * R⁻¹ := by
            rw [hQ_orth, hQu, Matrix.one_mul,
              show Matrix.vecMulVec (0 : k → 𝕜) (star ((R⁻¹)ᴴ *ᵥ c)) = 0 by
                ext; simp [Matrix.vecMulVec_apply], add_zero]
  exact ⟨hQu, hAQ_sim, hG_eq⟩

/-- Under `IsOrthKrylovDecomp A U H_hat u_hat c`, for any orthonormal basis `Q_hat` of `range U`,
the associated orthonormal Krylov decomposition
`IsOrthonormalKrylovDecomp A Q_hat (Q_hatᴴ * A * Q_hat) u_hat (((Q_hatᴴ * U)⁻¹)ᴴ *ᵥ c)` holds. -/
theorem IsOrthKrylovDecomp.isOrthonormalKrylovDecomp_of_orthonormal_basis {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    IsOrthonormalKrylovDecomp A Q_hat (Q_hatᴴ * A * Q_hat) u_hat
      (((Q_hatᴴ * U)⁻¹)ᴴ *ᵥ c) := by
  obtain ⟨hQu, hAQ_sim, hG_eq⟩ := similarity_core h hQ_orth hQ_range
  rw [hG_eq]
  exact (isOrthonormalKrylovDecomp_iff).mpr ⟨hQ_orth, hAQ_sim, hQu⟩

/-- Similarity relation `Q_hatᴴ * A * Q_hat = (Q_hatᴴ * U) * H_hat * (Q_hatᴴ * U)⁻¹` for any
orthonormal basis `Q_hat` of `range U`. -/
theorem IsOrthKrylovDecomp.conjTranspose_mul_mul_eq_conj {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    Q_hatᴴ * A * Q_hat = (Q_hatᴴ * U) * H_hat * (Q_hatᴴ * U)⁻¹ :=
  (similarity_core h hQ_orth hQ_range).2.2

/-- Inverse similarity relation
`H_hat = (Q_hatᴴ * U)⁻¹ * (Q_hatᴴ * A * Q_hat) * (Q_hatᴴ * U)`. -/
theorem IsOrthKrylovDecomp.eq_conj_of_orthonormal_basis {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    H_hat = (Q_hatᴴ * U)⁻¹ * (Q_hatᴴ * A * Q_hat) * (Q_hatᴴ * U) := by
  let R := Q_hatᴴ * U
  have hR_unit : IsUnit R := h.isUnit_conjTranspose_mul hQ_orth hQ_range
  rw [h.conjTranspose_mul_mul_eq_conj hQ_orth hQ_range]
  calc H_hat = 1 * H_hat * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (R⁻¹ * R) * H_hat * (R⁻¹ * R) := by
          rw [nonsing_inv_mul_self_cancel hR_unit]
    _ = R⁻¹ * (R * H_hat * R⁻¹) * R := by simp only [Matrix.mul_assoc]

/-- **Similarity restoration and associated orthonormal Krylov decomposition**: given
`IsOrthKrylovDecomp` and any orthonormal basis `Q_hat` of `range U`, `Q_hatᴴ * U` is a unit,
`U = Q_hat * (Q_hatᴴ * U)`, `H_hat` and `Q_hatᴴ * A * Q_hat` are similar via `Q_hatᴴ * U`, and the
associated orthonormal Krylov decomposition holds. -/
theorem IsOrthKrylovDecomp.similarity_and_associated_orthonormal_decomp {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {Q_hat : Matrix n k 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    IsUnit (Q_hatᴴ * U) ∧
      U = Q_hat * (Q_hatᴴ * U) ∧
      Q_hatᴴ * A * Q_hat = (Q_hatᴴ * U) * H_hat * (Q_hatᴴ * U)⁻¹ ∧
      H_hat = (Q_hatᴴ * U)⁻¹ * (Q_hatᴴ * A * Q_hat) * (Q_hatᴴ * U) ∧
      IsOrthonormalKrylovDecomp A Q_hat (Q_hatᴴ * A * Q_hat) u_hat (((Q_hatᴴ * U)⁻¹)ᴴ *ᵥ c) :=
  ⟨h.isUnit_conjTranspose_mul hQ_orth hQ_range,
    eq_mul_conjTranspose_mul_of_range_eq hQ_orth hQ_range,
    h.conjTranspose_mul_mul_eq_conj hQ_orth hQ_range,
    h.eq_conj_of_orthonormal_basis hQ_orth hQ_range,
    h.isOrthonormalKrylovDecomp_of_orthonormal_basis hQ_orth hQ_range⟩

/-- Every full-column-rank matrix `U : Matrix n k 𝕜` admits an orthonormal basis `Q_hat` of
`LinearMap.range U.toEuclideanLin` (via thin polar factorization). -/
theorem exists_orthonormalBasis_of_mulVec_injective {U : Matrix n k 𝕜}
    (hU : Function.Injective U.mulVec) :
    ∃ Q_hat : Matrix n k 𝕜,
      Q_hatᴴ * Q_hat = 1 ∧
      LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
  obtain ⟨Q_hat, R_p, hQ_cols, -, hR_unit, hfac⟩ :=
    Matrix.exists_thin_polar_of_mulVec_injective hU
  refine ⟨Q_hat, (Matrix.isUnitaryCols_iff).mp hQ_cols, ?_⟩
  have hcomp : U.toEuclideanLin = Q_hat.toEuclideanLin ∘ₗ R_p.toEuclideanLin := by
    rw [hfac]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hR_surj : Function.Surjective R_p.toEuclideanLin := fun y ↦ by
    refine ⟨R_p⁻¹.toEuclideanLin y, ?_⟩
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      mul_nonsing_inv_self_cancel hR_unit, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hR_surj, Submodule.map_top]

/-- Every `IsOrthKrylovDecomp` admits an orthonormal basis `Q_hat` of `range U` and an associated
orthonormal Krylov decomposition. -/
theorem IsOrthKrylovDecomp.exists_associated_orthonormalKrylovDecomp {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) :
    ∃ Q_hat : Matrix n k 𝕜,
      Q_hatᴴ * Q_hat = 1 ∧
      LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin ∧
      Q_hatᴴ * A * Q_hat = (Q_hatᴴ * U) * H_hat * (Q_hatᴴ * U)⁻¹ ∧
      IsOrthonormalKrylovDecomp A Q_hat (Q_hatᴴ * A * Q_hat) u_hat (((Q_hatᴴ * U)⁻¹)ᴴ *ᵥ c) := by
  obtain ⟨Q_hat, hQ_orth, hQ_range⟩ :=
    exists_orthonormalBasis_of_mulVec_injective (isOrthKrylovDecomp_iff.mp h).1
  exact ⟨Q_hat, hQ_orth, hQ_range, h.conjTranspose_mul_mul_eq_conj hQ_orth hQ_range,
    h.isOrthonormalKrylovDecomp_of_orthonormal_basis hQ_orth hQ_range⟩

/-- **Converse similarity**: if an orthonormal Krylov decomposition
`IsOrthonormalKrylovDecomp A Q G q_next c_q` and an orthogonal-residual Krylov decomposition
`IsOrthKrylovDecomp A U H_hat u_hat c` share the same column space
`LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin`, then `Qᴴ * U` is a unit and
`G = (Qᴴ * U) * H_hat * (Qᴴ * U)⁻¹`. -/
theorem IsOrthonormalKrylovDecomp.eq_conj_of_isOrthKrylovDecomp_of_range_eq {A : Matrix n n 𝕜}
    {Q U : Matrix n k 𝕜} {G H_hat : Matrix k k 𝕜} {q_next u_hat : EuclideanSpace 𝕜 n}
    {c_q c : k → 𝕜}
    (hQ : IsOrthonormalKrylovDecomp A Q G q_next c_q)
    (hU : IsOrthKrylovDecomp A U H_hat u_hat c)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    IsUnit (Qᴴ * U) ∧ G = (Qᴴ * U) * H_hat * (Qᴴ * U)⁻¹ := by
  have hQ_orth : Qᴴ * Q = 1 := (isOrthonormalKrylovDecomp_iff.mp hQ).1
  refine ⟨hU.isUnit_conjTranspose_mul hQ_orth h_range, ?_⟩
  rw [← hQ.conjTranspose_mul_mul, hU.conjTranspose_mul_mul_eq_conj hQ_orth h_range]

end SimilarityRestoration

end KrylovDecomp

/-! ### 2. Residual Orthogonality, Numerical-Range Properties, and Linear-System FOM Recovery -/

section PropertiesAndFOM

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]

/-- **Residual orthogonality** (matrix form): under `IsOrthKrylovDecomp`,
`Uᴴ * (A * U - U * H_hat) = 0`. -/
theorem IsOrthKrylovDecomp.conjTranspose_mul_residual_eq_zero {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) : Uᴴ * (A * U - U * H_hat) = 0 := by
  rcases isOrthKrylovDecomp_iff.mp h with ⟨-, hAU, hUu⟩
  have hsub : A * U - U * H_hat = Matrix.vecMulVec u_hat.ofLp (star c) := sub_eq_iff_eq_add'.mpr hAU
  rw [hsub, mul_vecMulVec, hUu]
  ext; simp [Matrix.vecMulVec_apply]

/-- **Residual orthogonality** (inner-product form): under `IsOrthKrylovDecomp`,
`A * U - U * H_hat` is orthogonal to `range U`: `⟪U x, (A * U - U * H_hat) z⟫_𝕜 = 0` for all
`x, z`. -/
theorem IsOrthKrylovDecomp.inner_residual_eq_zero [DecidableEq k] {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) (x z : EuclideanSpace 𝕜 k) :
    ⟪U.toEuclideanLin x, (A * U - U * H_hat).toEuclideanLin z⟫_𝕜 = 0 := by
  classical
  have hzero : (Uᴴ * (A * U - U * H_hat)).toEuclideanLin z = 0 := by
    rw [h.conjTranspose_mul_residual_eq_zero, map_zero, LinearMap.zero_apply]
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simpa only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same] using
    (congrArg (fun v ↦ ⟪x, v⟫_𝕜) hzero).trans (inner_zero_right x)

/-- **Numerical-range compression inclusion**: when `Q_hatᴴ * Q_hat = 1`,
`(Q_hatᴴ * A * Q_hat).numericalRange ⊆ A.numericalRange`. -/
theorem numericalRange_conjTranspose_mul_mul_subset_self [DecidableEq n] [DecidableEq k]
    {A : Matrix n n 𝕜} {Q_hat : Matrix n k 𝕜} (hQ : Q_hatᴴ * Q_hat = 1) :
    (Q_hatᴴ * A * Q_hat).numericalRange ⊆ A.numericalRange :=
  Matrix.numericalRange_conjTranspose_mul_mul_subset hQ A

/-- **Spectral inclusion**: under `IsOrthKrylovDecomp`, every eigenvalue `μ` of `H_hat`
(`H_hat *ᵥ v = μ • v`, `v ≠ 0`) lies in `A.numericalRange`. -/
theorem IsOrthKrylovDecomp.eigenvalue_mem_numericalRange [DecidableEq n] {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {v : k → 𝕜} {μ : 𝕜}
    (hv_eig : H_hat *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ ∈ A.numericalRange := by
  classical
  obtain ⟨Q_hat, hQ_orth, hQ_range, hsim, -⟩ := h.exists_associated_orthonormalKrylovDecomp
  let R := Q_hatᴴ * U
  have hR_unit : IsUnit R := h.isUnit_conjTranspose_mul hQ_orth hQ_range
  let G_hat := Q_hatᴴ * A * Q_hat
  have hRv_ne : R *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have hmul := congrArg (R⁻¹ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, nonsing_inv_mul_self_cancel hR_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  have hRv_eig : G_hat *ᵥ (R *ᵥ v) = μ • (R *ᵥ v) := by
    calc G_hat *ᵥ (R *ᵥ v) = (R * H_hat * R⁻¹) *ᵥ (R *ᵥ v) := by dsimp [G_hat, R]; rw [hsim]
      _ = (R * H_hat) *ᵥ ((R⁻¹ * R) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (R * H_hat), Matrix.mulVec_mulVec]
      _ = R *ᵥ (H_hat *ᵥ v) := by
            rw [nonsing_inv_mul_self_cancel hR_unit, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = R *ᵥ (μ • v) := by rw [hv_eig]
      _ = μ • (R *ᵥ v) := Matrix.mulVec_smul R μ v
  exact Matrix.numericalRange_conjTranspose_mul_mul_subset hQ_orth A
    (Matrix.mem_numericalRange_of_mulVec_eq_smul hRv_eig hRv_ne)

/-- **Hermitian spectral reality**: under `IsOrthKrylovDecomp`, when `A` is Hermitian, every
eigenvalue `μ` of `H_hat` is real (`RCLike.im μ = 0`). -/
theorem IsOrthKrylovDecomp.eigenvalue_im_eq_zero_of_isHermitian {A : Matrix n n 𝕜}
    {U : Matrix n k 𝕜} {H_hat : Matrix k k 𝕜} {u_hat : EuclideanSpace 𝕜 n} {c : k → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) (hA : A.IsHermitian) {v : k → 𝕜} {μ : 𝕜}
    (hv_eig : H_hat *ᵥ v = μ • v) (hv : v ≠ 0) :
    RCLike.im μ = 0 := by
  classical
  rcases (Matrix.mem_numericalRange_iff).mp (h.eigenvalue_mem_numericalRange hv_eig hv) with
    ⟨x, -, rfl⟩
  have hconj : star ⟪x, A.toEuclideanLin x⟫_𝕜 = ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    calc star ⟪x, A.toEuclideanLin x⟫_𝕜
        = ⟪A.toEuclideanLin x, x⟫_𝕜 := by rw [RCLike.star_def, inner_conj_symm]
      _ = ⟪x, Aᴴ.toEuclideanLin x⟫_𝕜 := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪x, A.toEuclideanLin x⟫_𝕜 := by rw [hA.eq]
  exact RCLike.conj_eq_iff_im.mp hconj

/-- **Numerical-range non-inclusion witness**: over any `[RCLike 𝕜]`, there exists an
orthogonal-residual Krylov decomposition `IsOrthKrylovDecomp A U H_hat u_hat c` on `Fin 2`
(with `A.IsHermitian`) such that `¬ H_hat.numericalRange ⊆ A.numericalRange`. -/
theorem exists_isOrthKrylovDecomp_not_numericalRange_subset_fin_two :
    ∃ (A U H_hat : Matrix (Fin 2) (Fin 2) 𝕜) (u_hat : EuclideanSpace 𝕜 (Fin 2)) (c : Fin 2 → 𝕜),
      A.IsHermitian ∧ IsOrthKrylovDecomp A U H_hat u_hat c ∧
        ¬ H_hat.numericalRange ⊆ A.numericalRange := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 0], ![0, 1]]
  let U : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![0, 1]]
  let U_inv : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, -1], ![0, 1]]
  let H_hat : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, -1], ![0, 1]]
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  have hU_inv : U_inv * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, U_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_inj : Function.Injective U.mulVec := fun x y hxy ↦ by
    have hmul : (U_inv * U) *ᵥ x = (U_inv * U) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    simpa only [hU_inv, Matrix.one_mulVec] using hmul
  have hAU : A * U = U * H_hat + Matrix.vecMulVec (0 : EuclideanSpace 𝕜 (Fin 2)).ofLp (star 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, H_hat, Matrix.mul_apply, Fin.sum_univ_two]
  have hOKD : IsOrthKrylovDecomp A U H_hat 0 0 :=
    (isOrthKrylovDecomp_iff).mpr ⟨hU_inj, hAU, by simp⟩
  let s5 : ℝ := Real.sqrt 5
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  let x : EuclideanSpace 𝕜 (Fin 2) :=
    WithLp.toLp 2 ![((2 / s5 : ℝ) : 𝕜), ((1 / s5 : ℝ) : 𝕜)]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖((2 / s5 : ℝ) : 𝕜)‖ ^ 2 + ‖((1 / s5 : ℝ) : 𝕜)‖ ^ 2 = 1
      simp only [RCLike.norm_ofReal, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        s5]
      norm_num
    nlinarith [norm_nonneg x]
  have hquad_H : ⟪x, H_hat.toEuclideanLin x⟫_𝕜 = ((-1 / 5 : ℝ) : 𝕜) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, x, H_hat,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.conj_ofReal, zero_mul, one_mul,
      zero_add, neg_mul]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_neg, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    have hcalc : -(1 / s5 * (2 / s5)) + 1 / s5 * (1 / s5) = (-1 / 5 : ℝ) := by
      have hs5_sq : s5 * s5 = 5 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs5_pos.ne']
      linarith [hs5_sq]
    exact congrArg (RCLike.ofReal (K := 𝕜)) hcalc
  have hmem_H : ((-1 / 5 : ℝ) : 𝕜) ∈ H_hat.numericalRange :=
    (Matrix.mem_numericalRange_iff).mpr ⟨x, hx_norm, hquad_H⟩
  have hnot_A : ((-1 / 5 : ℝ) : 𝕜) ∉ A.numericalRange := by
    rw [Matrix.mem_numericalRange_iff]
    rintro ⟨y, -, hy⟩
    have hre_A : RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 = ‖y 1‖ ^ 2 := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply', Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, mul_zero, add_zero, one_mul, zero_add, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
    have hre_eq := congrArg RCLike.re hy
    rw [hre_A, RCLike.ofReal_re] at hre_eq
    linarith [sq_nonneg ‖y 1‖]
  exact ⟨A, U, H_hat, 0, 0, hA, hOKD, fun hsub ↦ hnot_A (hsub hmem_H)⟩

/-- **FOM recovery** (Galerkin equivalence): for an orthogonal-residual Krylov decomposition
`IsOrthKrylovDecomp A U H_hat u_hat c` on `Fin m` (`m ≠ 0`) with `IsUnit H_hat` and
`b.ofLp = β • (U *ᵥ e₀)`, the Galerkin condition `Uᴴ *ᵥ (A *ᵥ (U *ᵥ y) - b.ofLp) = 0` holds if
and only if `y = β • (H_hat⁻¹ *ᵥ e₀)`. -/
theorem IsOrthKrylovDecomp.galerkin_fom_iff {m : ℕ} [NeZero m] {A : Matrix n n 𝕜}
    {U : Matrix n (Fin m) 𝕜} {H_hat : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) (hH : IsUnit H_hat)
    {b : EuclideanSpace 𝕜 n} {β : 𝕜}
    (hb : b.ofLp = β • (U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1)) (y : Fin m → 𝕜) :
    Uᴴ *ᵥ (A *ᵥ (U *ᵥ y) - b.ofLp) = 0 ↔
      y = β • (H_hat⁻¹ *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1) := by
  let e₀ : Fin m → 𝕜 := Pi.single ⟨0, NeZero.pos m⟩ 1
  rcases isOrthKrylovDecomp_iff.mp h with ⟨hU_inj, hAU, hUu⟩
  have hG_unit : IsUnit (Uᴴ * U) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mpr hU_inj
  have hG_inj : Function.Injective (Uᴴ * U).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hG_unit
  have hres : Uᴴ *ᵥ (A *ᵥ (U *ᵥ y) - b.ofLp) = (Uᴴ * U) *ᵥ (H_hat *ᵥ y - β • e₀) := by
    calc Uᴴ *ᵥ (A *ᵥ (U *ᵥ y) - b.ofLp)
        = Uᴴ *ᵥ ((A * U) *ᵥ y - U *ᵥ (β • e₀)) := by
            rw [Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul]
      _ = Uᴴ *ᵥ ((U * H_hat) *ᵥ y + Matrix.vecMulVec u_hat.ofLp (star c) *ᵥ y -
            U *ᵥ (β • e₀)) := by rw [hAU, Matrix.add_mulVec]
      _ = (Uᴴ * U) *ᵥ (H_hat *ᵥ y - β • e₀) +
            (Uᴴ * Matrix.vecMulVec u_hat.ofLp (star c)) *ᵥ y := by
            simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            abel
      _ = (Uᴴ * U) *ᵥ (H_hat *ᵥ y - β • e₀) := by
            rw [mul_vecMulVec, hUu,
              show Matrix.vecMulVec (0 : Fin m → 𝕜) (star c) = 0 by
                ext; simp [Matrix.vecMulVec_apply],
              Matrix.zero_mulVec, add_zero]
  rw [hres, ← (Uᴴ * U).mulVec_zero, hG_inj.eq_iff, sub_eq_zero]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · calc y = (H_hat⁻¹ * H_hat) *ᵥ y := by rw [nonsing_inv_mul_self_cancel hH, Matrix.one_mulVec]
      _ = H_hat⁻¹ *ᵥ (β • e₀) := by rw [← Matrix.mulVec_mulVec, hy]
      _ = β • (H_hat⁻¹ *ᵥ e₀) := Matrix.mulVec_smul H_hat⁻¹ β e₀
  · rw [hy, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_nonsing_inv_self_cancel hH,
      Matrix.one_mulVec]

/-- **FOM recovery equivalence**: if an orthogonal-residual Krylov decomposition
`IsOrthKrylovDecomp A U H_hat u_hat c` and a standard Arnoldi decomposition
`A.IsArnoldiDecomp Q G g_next q_next` satisfy `b = β • (U *ᵥ e₀)`,
`Q *ᵥ e₀ = (‖b‖ : 𝕜)⁻¹ • b` (`b ≠ 0`), and `range Q = range U`, then the recovered FOM solution
`U *ᵥ (β • (H_hat⁻¹ *ᵥ e₀))` coincides with the standard Arnoldi FOM solution
`Q *ᵥ ((‖b‖ : 𝕜) • (G⁻¹ *ᵥ e₀))`. -/
theorem IsOrthKrylovDecomp.fom_sol_eq_arnoldi_fom_sol [DecidableEq n] {m : ℕ} [NeZero m]
    {A : Matrix n n 𝕜} {U Q : Matrix n (Fin m) 𝕜} {H_hat G : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat q_next : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜} {g_next : 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c)
    (hH : IsUnit H_hat)
    (hQ : A.IsArnoldiDecomp Q G g_next q_next)
    {b : EuclideanSpace 𝕜 n} (hb_ne : b ≠ 0) {β : 𝕜}
    (hbU : b.ofLp = β • (U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1))
    (hbQ : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : 𝕜)⁻¹ • b.ofLp)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    U *ᵥ (β • (H_hat⁻¹ *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1)) =
      Q *ᵥ (((‖b‖ : ℝ) : 𝕜) • (G⁻¹ *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1)) := by
  let e₀ : Fin m → 𝕜 := Pi.single ⟨0, NeZero.pos m⟩ 1
  have hQ_orth : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hQ).1
  have hG_eq : G = (Qᴴ * U) * H_hat * (Qᴴ * U)⁻¹ := by
    rw [← hQ.conjTranspose_mul_mul, h.conjTranspose_mul_mul_eq_conj hQ_orth h_range]
  let R := Qᴴ * U
  have hR_unit : IsUnit R := h.isUnit_conjTranspose_mul hQ_orth h_range
  have hU_eq : U = Q * R := eq_mul_conjTranspose_mul_of_range_eq hQ_orth h_range
  have hG_inv : G⁻¹ = R * H_hat⁻¹ * R⁻¹ := by
    rw [hG_eq]
    refine Matrix.inv_eq_right_inv ?_
    calc (R * H_hat * R⁻¹) * (R * H_hat⁻¹ * R⁻¹)
        = R * H_hat * (R⁻¹ * R) * H_hat⁻¹ * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R * (H_hat * H_hat⁻¹) * R⁻¹ := by
            rw [nonsing_inv_mul_self_cancel hR_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_nonsing_inv_self_cancel hH, Matrix.mul_one, mul_nonsing_inv_self_cancel hR_unit]
  have hb_norm_ne : ((‖b‖ : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb_ne)
  have hbQ' : ((‖b‖ : ℝ) : 𝕜) • (Q *ᵥ e₀) = b.ofLp := by
    rw [hbQ, smul_smul, mul_inv_cancel₀ hb_norm_ne, one_smul]
  have hR_e0 : R *ᵥ (β • e₀) = ((‖b‖ : ℝ) : 𝕜) • e₀ := by
    calc R *ᵥ (β • e₀) = Qᴴ *ᵥ (U *ᵥ (β • e₀)) := by rw [← Matrix.mulVec_mulVec]
      _ = Qᴴ *ᵥ (β • (U *ᵥ e₀)) := by rw [Matrix.mulVec_smul]
      _ = Qᴴ *ᵥ b.ofLp := by rw [hbU]
      _ = Qᴴ *ᵥ (((‖b‖ : ℝ) : 𝕜) • (Q *ᵥ e₀)) := by rw [hbQ']
      _ = ((‖b‖ : ℝ) : 𝕜) • ((Qᴴ * Q) *ᵥ e₀) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = ((‖b‖ : ℝ) : 𝕜) • e₀ := by rw [hQ_orth, Matrix.one_mulVec]
  calc U *ᵥ (β • (H_hat⁻¹ *ᵥ e₀))
      = (Q * R * H_hat⁻¹) *ᵥ (β • e₀) := by
          rw [hU_eq, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = ((Q * R * H_hat⁻¹ * R⁻¹) * R) *ᵥ (β • e₀) := by
          rw [Matrix.mul_assoc (Q * R * H_hat⁻¹) R⁻¹ R,
            nonsing_inv_mul_self_cancel hR_unit, Matrix.mul_one]
    _ = Q *ᵥ (G⁻¹ *ᵥ (((‖b‖ : ℝ) : 𝕜) • e₀)) := by
          rw [← Matrix.mulVec_mulVec (β • e₀) (Q * R * H_hat⁻¹ * R⁻¹) R, hR_e0, hG_inv]
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = Q *ᵥ (((‖b‖ : ℝ) : 𝕜) • (G⁻¹ *ᵥ e₀)) := by rw [Matrix.mulVec_smul]

end PropertiesAndFOM

/-! ### 3. Similarity-Restoring Randomized Arnoldi (Algorithm 1) -/

section SimilarityRestoringAlgorithm

variable {𝕜 d n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]

/-- The least-squares similarity-restoring correction vector `h_hat = U.pinv * u_next`. -/
noncomputable def similarityCorrectionVec [DecidableEq n] (U : Matrix n k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 k :=
  U.pinv.toEuclideanLin u_next

/-- Definitional expansion of `similarityCorrectionVec`. -/
theorem similarityCorrectionVec_def [DecidableEq n] (U : Matrix n k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) :
    similarityCorrectionVec U u_next = U.pinv.toEuclideanLin u_next := rfl

/-- The orthogonalized next vector `u_hat = u_next - U * h_hat`. -/
noncomputable def correctedNextVec [DecidableEq n] [DecidableEq k] (U : Matrix n k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  u_next - U.toEuclideanLin (similarityCorrectionVec U u_next)

/-- Definitional expansion of `correctedNextVec`. -/
theorem correctedNextVec_def [DecidableEq n] [DecidableEq k] (U : Matrix n k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) :
    correctedNextVec U u_next = u_next - U.toEuclideanLin (similarityCorrectionVec U u_next) := rfl

/-- The corrected Krylov matrix `H_hat = H + h_hat * cᴴ`. -/
noncomputable def correctedKrylovMatrix [DecidableEq n] (U : Matrix n k 𝕜) (H : Matrix k k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) (c : k → 𝕜) : Matrix k k 𝕜 :=
  H + Matrix.vecMulVec (similarityCorrectionVec U u_next).ofLp (star c)

/-- Definitional expansion of `correctedKrylovMatrix`. -/
theorem correctedKrylovMatrix_def [DecidableEq n] (U : Matrix n k 𝕜) (H : Matrix k k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) (c : k → 𝕜) :
    correctedKrylovMatrix U H u_next c =
      H + Matrix.vecMulVec (similarityCorrectionVec U u_next).ofLp (star c) := rfl

/-- Least-squares optimality of `similarityCorrectionVec U u_next`. -/
theorem isLeastSquaresSol_similarityCorrectionVec [DecidableEq n] [DecidableEq k]
    (U : Matrix n k 𝕜) (u_next : EuclideanSpace 𝕜 n) :
    U.IsLeastSquaresSol u_next (similarityCorrectionVec U u_next) :=
  Matrix.isLeastSquaresSol_pinv U u_next

/-- Uniqueness of the least-squares correction vector when `U.mulVec` is injective. -/
theorem isLeastSquaresSol_iff_eq_similarityCorrectionVec [DecidableEq n] [DecidableEq k]
    {U : Matrix n k 𝕜} (hU : Function.Injective U.mulVec) (u_next : EuclideanSpace 𝕜 n)
    (h : EuclideanSpace 𝕜 k) :
    U.IsLeastSquaresSol u_next h ↔ h = similarityCorrectionVec U u_next := by
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq, similarityCorrectionVec_def]
  have hcomp :
      (U * U.pinv).toEuclideanLin u_next = U.toEuclideanLin (U.pinv.toEuclideanLin u_next) := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hcomp]
  have hU_lin_inj : Function.Injective U.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hU (congrArg WithLp.ofLp hxy))
  exact hU_lin_inj.eq_iff

/-- Normal-equation closed form for `similarityCorrectionVec` when `U.mulVec` is injective:
`h_hat = (Uᴴ * U)⁻¹ * Uᴴ * u_next`. -/
theorem similarityCorrectionVec_eq_normal [DecidableEq n] [DecidableEq k] {U : Matrix n k 𝕜}
    (hU : Function.Injective U.mulVec) (u_next : EuclideanSpace 𝕜 n) :
    (similarityCorrectionVec U u_next).ofLp = ((Uᴴ * U)⁻¹ * Uᴴ) *ᵥ u_next.ofLp := by
  rw [similarityCorrectionVec_def, Matrix.toLpLin_apply, Matrix.pinv_eq_of_mulVec_injective hU]

/-- Cholesky-factor formula for `similarityCorrectionVec`: if `U.mulVec` is injective and
`Uᴴ * U = L * Lᴴ`, then `h_hat = (Lᴴ)⁻¹ * (L⁻¹ * (Uᴴ * u_next))`. -/
theorem similarityCorrectionVec_eq_cholesky [DecidableEq n] [DecidableEq k] {U : Matrix n k 𝕜}
    (hU : Function.Injective U.mulVec) {L : Matrix k k 𝕜}
    (hGram : Uᴴ * U = L * Lᴴ) (u_next : EuclideanSpace 𝕜 n) :
    (similarityCorrectionVec U u_next).ofLp = (Lᴴ)⁻¹ *ᵥ (L⁻¹ *ᵥ (Uᴴ *ᵥ u_next.ofLp)) := by
  have hLLH_unit : IsUnit (L * Lᴴ) :=
    hGram ▸ (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mpr hU
  have hL : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det] at hLLH_unit ⊢
    rw [Matrix.det_mul] at hLLH_unit
    exact isUnit_of_mul_isUnit_left hLLH_unit
  have hLH_unit : IsUnit Lᴴ := isUnit_conjTranspose hL
  have hinv : (L * Lᴴ)⁻¹ = (Lᴴ)⁻¹ * L⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (L * Lᴴ) * ((Lᴴ)⁻¹ * L⁻¹)
        = L * (Lᴴ * (Lᴴ)⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_nonsing_inv_self_cancel hLH_unit, Matrix.mul_one,
              mul_nonsing_inv_self_cancel hL]
  rw [similarityCorrectionVec_eq_normal hU, hGram, hinv, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Unconditional orthogonality of `correctedNextVec`:
`Uᴴ *ᵥ (correctedNextVec U u_next).ofLp = 0`. -/
theorem conjTranspose_mulVec_correctedNextVec [DecidableEq n] [DecidableEq k] (U : Matrix n k 𝕜)
    (u_next : EuclideanSpace 𝕜 n) :
    Uᴴ *ᵥ (correctedNextVec U u_next).ofLp = 0 := by
  rw [correctedNextVec_def, similarityCorrectionVec_def, WithLp.ofLp_sub, Matrix.mulVec_sub,
    Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.conjTranspose_mul_self_mul_pinv, sub_self]

/-- **General similarity-restoring reformulation**: given full-column-rank `U` and any
decomposition `A * U = U * H + u_next * cᴴ`, the corrected triple
`(correctedKrylovMatrix U H u_next c, correctedNextVec U u_next, c)` forms an orthogonal-residual
Krylov decomposition `IsOrthKrylovDecomp`. -/
theorem isOrthKrylovDecomp_correctedKrylovMatrix [DecidableEq n] [DecidableEq k]
    {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H : Matrix k k 𝕜} {u_next : EuclideanSpace 𝕜 n}
    {c : k → 𝕜} (hU : Function.Injective U.mulVec)
    (hAU : A * U = U * H + Matrix.vecMulVec u_next.ofLp (star c)) :
    IsOrthKrylovDecomp A U (correctedKrylovMatrix U H u_next c)
      (correctedNextVec U u_next) c := by
  refine (isOrthKrylovDecomp_iff).mpr ⟨hU, ?_, conjTranspose_mulVec_correctedNextVec U u_next⟩
  rw [correctedKrylovMatrix_def, correctedNextVec_def, similarityCorrectionVec_def]
  have hsub : Matrix.vecMulVec
      (u_next - U.toEuclideanLin (U.pinv.toEuclideanLin u_next)).ofLp (star c) =
      Matrix.vecMulVec u_next.ofLp (star c) -
        U * Matrix.vecMulVec (U.pinv.toEuclideanLin u_next).ofLp (star c) := by
    rw [mul_vecMulVec]
    ext i j
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply]
    ring
  rw [Matrix.mul_add, hsub, add_assoc, add_sub_cancel, hAU]

/-- **Similarity-restoring randomized Arnoldi**: for any `m`-step randomized Arnoldi decomposition
(`m ≠ 0`), setting `c := star h_next • Pi.single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩ 1`, the
corrected matrix `correctedKrylovMatrix U H u_next c` and vector `correctedNextVec U u_next` yield
an orthogonal-residual Krylov decomposition `IsOrthKrylovDecomp` and preserve upper-Hessenberg
structure `(correctedKrylovMatrix U H u_next c).IsUpperHessenberg`. -/
theorem IsRandArnoldiDecomp.isOrthKrylovDecomp_corrected [Fintype d] [DecidableEq d]
    [DecidableEq n] {m : ℕ} [NeZero m] {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜}
    {U : Matrix n (Fin m) 𝕜} {H : Matrix (Fin m) (Fin m) 𝕜} {h_next : 𝕜}
    {u_next : EuclideanSpace 𝕜 n} (h : IsRandArnoldiDecomp Ω A U H h_next u_next) :
    let c : Fin m → 𝕜 := star h_next • Pi.single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩ 1
    IsOrthKrylovDecomp A U (correctedKrylovMatrix U H u_next c)
        (correctedNextVec U u_next) c ∧
      (correctedKrylovMatrix U H u_next c).IsUpperHessenberg := by
  intro c
  let j_last : Fin m := ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel (NeZero.pos m)
  have hAU : A * U = U * H + Matrix.vecMulVec u_next.ofLp (star c) := by
    rw [(isRandArnoldiDecomp_iff.mp h).2.2.2.2]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
    by_cases hj : (j : ℕ) + 1 = m
    · have hj_last : j = j_last := Fin.ext (by dsimp [j_last]; omega)
      simp [c, j_last, hj_last, hm, mul_comm]
    · have hj_ne : j ≠ j_last := fun heq ↦
        hj (by have hval := congrArg Fin.val heq; dsimp [j_last] at hval; omega)
      simp [c, j_last, hj, hj_ne]
  refine ⟨isOrthKrylovDecomp_correctedKrylovMatrix h.mulVec_injective hAU, ?_⟩
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  have hj_ne : j ≠ j_last := fun heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp [j_last] at hval
    omega
  have hH_entry : H i j = 0 :=
    (Matrix.isUpperHessenberg_fin_iff.mp (isRandArnoldiDecomp_iff.mp h).2.2.2.1) i j hij
  simp [correctedKrylovMatrix_def, Matrix.vecMulVec_apply, c, j_last, hj_ne, hH_entry]

end SimilarityRestoringAlgorithm

end Papers.arxiv_2601_10248
