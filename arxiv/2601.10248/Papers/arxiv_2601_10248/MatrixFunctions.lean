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

public import Papers.arxiv_2601_10248.HolomorphicMatFun
public import Papers.arxiv_2601_10248.KrylovDecomposition

/-!
# Similarity-Restoring Randomized Arnoldi for Matrix Functions (`arXiv:2601.10248`)

This module formalizes Section 4 (`\label{sec:matrix-functions}`, `matrix-functions.tex`,
lines 9–90) of *Restoring Similarity in Randomized Krylov Methods with Applications to Eigenvalue
Problems and Matrix Functions* (`arXiv:2601.10248`):

1. **Standard Arnoldi and basis-independent matrix function approximations
   (`\eqref{eqn:fAq-arnoldi-orth}`, `\eqref{eqn:fAq-arnoldi-general}`)**: `arnoldiMatFunApprox`,
   `basisMatFunApprox`, full basis-invariance across arbitrary full-column-rank bases of the same
   subspace (and Krylov subspace `Module.End.krylovSubspace`), equality with `arnoldiMatFunApprox`,
   and the collinear-first-column simplification `W_m† b = α⁻¹ e₁`.
2. **Sketched FOM matrix function approximation (`\eqref{eqn:fAq-arnoldi-rand}`)**:
   `sketchedMatFunApprox`, `basisSketchedMatFunApprox`, equivalence under `IsSketchedOrthonormal`,
   and concrete `Fin 2` witnesses showing that for `Ω`-orthonormal bases the projected matrix
   `H_m = (Ω * U_m)ᴴ * Ω * A * U_m` can have numerical range (and even eigenvalues/spectrum)
   escaping both `A.numericalRange` and an open neighborhood `D ⊇ A.numericalRange`.
3. **Similarity-restoring randomized Arnoldi for matrix functions (`\label{algo:matfun}`,
   `\eqref{eqn:fAq-arnoldi-corrected}`)**: `correctedRandMatFunApprox`, automatic spectral
   inclusion `spectrum ℂ (Matrix.toEuclideanCLM H_hat) ⊆ D` from `A.numericalRange ⊆ D`, exact
   equivalence with both `basisMatFunApprox` and standard `arnoldiMatFunApprox`, the end-to-end
   algorithm corollary from `IsRandArnoldiDecomp`, degree-`< m` polynomial exactness, and a
   concrete non-degenerate `Fin 3` (`m = 2`) witness for `Complex.exp` on `Set.univ`.

## Main declarations

- `Papers.arxiv_2601_10248.arnoldiMatFunApprox`,
  `Papers.arxiv_2601_10248.basisMatFunApprox`,
  `Papers.arxiv_2601_10248.basisMatFunApprox_eq_of_orthonormal`,
  `Papers.arxiv_2601_10248.basisMatFunApprox_eq_of_range_eq`,
  `Papers.arxiv_2601_10248.basisMatFunApprox_eq_arnoldiMatFunApprox`,
  `Papers.arxiv_2601_10248.basisMatFunApprox_eq_of_first_col_eq`.
- `Papers.arxiv_2601_10248.sketchedMatFunApprox`,
  `Papers.arxiv_2601_10248.basisSketchedMatFunApprox`,
  `Papers.arxiv_2601_10248.basisSketchedMatFunApprox_eq_sketchedMatFunApprox`,
  `Papers.arxiv_2601_10248.exists_isSketchedOrthonormal_not_numericalRange_subset_fin_two`,
  `Papers.arxiv_2601_10248.exists_isSketchedOrthonormal_square_not_numericalRange_subset`.
- `Papers.arxiv_2601_10248.correctedRandMatFunApprox`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.spectrum_toEuclideanCLM_subset`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.correctedRandMatFunApprox_eq_basisMatFunApprox`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.correctedRandMatFunApprox_eq_arnoldiMatFunApprox`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.correctedRandMatFunApprox_equiv`,
  `Papers.arxiv_2601_10248.IsRandArnoldiDecomp.isArnoldiRelation_corrected`,
  `Papers.arxiv_2601_10248.IsRandArnoldiDecomp.correctedRandMatFunApprox_eq_arnoldiMatFunApprox`,
  `Papers.arxiv_2601_10248.IsRandArnoldiDecomp.correctedRandMatFunApprox_polynomial`,
  `Papers.arxiv_2601_10248.exists_correctedRandMatFunApprox_exp_fin_three`.

## Source correspondence

- `matrix-functions.tex`, Section `\label{sec:matrix-functions}`:
  - Lines 11–25 (`\eqref{eqn:fAq-arnoldi-orth}`, `\eqref{eqn:fAq-arnoldi-general}`):
    `arnoldiMatFunApprox`, `basisMatFunApprox`, `basisMatFunApprox_eq_of_range_eq`,
    `basisMatFunApprox_eq_arnoldiMatFunApprox`, `basisMatFunApprox_eq_of_first_col_eq`.
  - Lines 26–39 (`\eqref{eqn:fAq-arnoldi-rand}`, numerical-range failure):
    `sketchedMatFunApprox`, `basisSketchedMatFunApprox`,
    `basisSketchedMatFunApprox_eq_sketchedMatFunApprox`,
    `exists_isSketchedOrthonormal_not_numericalRange_subset_fin_two`,
    `exists_isSketchedOrthonormal_square_not_numericalRange_subset`.
  - Lines 41–86 (`\eqref{eqn:fAq-arnoldi-corrected}`):
    `correctedRandMatFunApprox`, `IsOrthKrylovDecomp.correctedRandMatFunApprox_equiv`,
    `IsRandArnoldiDecomp.correctedRandMatFunApprox_eq_arnoldiMatFunApprox`,
    `IsRandArnoldiDecomp.correctedRandMatFunApprox_polynomial`,
    `exists_correctedRandMatFunApprox_exp_fin_three`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

/-! ### Private Algebraic Helpers -/

private lemma isUnit_conjTranspose_matFun {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] [StarRing R] {M : Matrix k k R} (hM : IsUnit M) : IsUnit Mᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rw [Matrix.det_conjTranspose]
  exact hM.map (starRingEnd R)

private lemma mul_nonsing_inv_cancel_matFun {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] {M : Matrix k k R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma nonsing_inv_mul_cancel_matFun {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] {M : Matrix k k R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma pinv_mul_self_eq_one_of_mulVec_injective {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {W : Matrix n k ℂ} (hW : Function.Injective W.mulVec) :
    W.pinv * W = 1 := by
  have hG : IsUnit (Wᴴ * W) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr hW
  rw [Matrix.pinv_eq_of_mulVec_injective hW, Matrix.mul_assoc, nonsing_inv_mul_cancel_matFun hG]

private lemma pinv_mul_eq_inv_mul_conjTranspose {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {Q W : Matrix n k ℂ} (hQ : Qᴴ * Q = 1)
    (hW : Function.Injective W.mulVec) {R : Matrix k k ℂ} (hR : IsUnit R) (hWR : W = Q * R) :
    W.pinv = R⁻¹ * Qᴴ := by
  have hRH : IsUnit Rᴴ := isUnit_conjTranspose_matFun hR
  have hWW : Wᴴ * W = Rᴴ * R := by
    rw [hWR, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q R, hQ,
      Matrix.one_mul]
  have hinv : (Rᴴ * R)⁻¹ = R⁻¹ * (Rᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Rᴴ * R) * (R⁻¹ * (Rᴴ)⁻¹)
        = Rᴴ * (R * R⁻¹) * (Rᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [mul_nonsing_inv_cancel_matFun hR, Matrix.mul_one, mul_nonsing_inv_cancel_matFun hRH]
  rw [Matrix.pinv_eq_of_mulVec_injective hW, hWW, hinv, hWR, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Rᴴ)⁻¹ Rᴴ Qᴴ, nonsing_inv_mul_cancel_matFun hRH,
    Matrix.one_mul]

/-! ### 1. Standard Arnoldi & Basis-Independent Matrix Function Approximations -/

section StandardAndBasisMatFun

/-- Standard Arnoldi matrix function approximation `Q_m * f(Q_mᴴ * A * Q_m) * (‖b‖ • e₀)`. -/
noncomputable def arnoldiMatFunApprox {n : Type*} [Fintype n]
    (D : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ) {m : ℕ} [NeZero m]
    (Q : Matrix n (Fin m) ℂ) (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  Q.toEuclideanLin ((matFun D f (Qᴴ * A * Q)).toEuclideanLin
    (((‖b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1))

/-- Definitional expansion of `arnoldiMatFunApprox`. -/
theorem arnoldiMatFunApprox_def {n : Type*} [Fintype n]
    (D : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ) {m : ℕ} [NeZero m]
    (Q : Matrix n (Fin m) ℂ) (b : EuclideanSpace ℂ n) :
    arnoldiMatFunApprox D f A Q b = Q.toEuclideanLin ((matFun D f (Qᴴ * A * Q)).toEuclideanLin
      (((‖b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1)) := rfl

/-- Basis-independent matrix function approximation `W_m * f(W_m† * A * W_m) * (W_m† * b)`. -/
noncomputable def basisMatFunApprox {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (D : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ)
    (W : Matrix n k ℂ) (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  W.toEuclideanLin ((matFun D f (W.pinv * A * W)).toEuclideanLin (W.pinv.toEuclideanLin b))

/-- Definitional expansion of `basisMatFunApprox`. -/
theorem basisMatFunApprox_def {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (D : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ)
    (W : Matrix n k ℂ) (b : EuclideanSpace ℂ n) :
    basisMatFunApprox D f A W b =
      W.toEuclideanLin ((matFun D f (W.pinv * A * W)).toEuclideanLin (W.pinv.toEuclideanLin b)) :=
  rfl

/-- Reduction of `basisMatFunApprox` to any orthonormal basis `Q` of `range W`. -/
theorem basisMatFunApprox_eq_of_orthonormal {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {D : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {Q W : Matrix n k ℂ} (hQ : Qᴴ * Q = 1) (hW : Function.Injective W.mulVec)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range W.toEuclideanLin)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hspec : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (Qᴴ * A * Q)) ⊆ D)
    (b : EuclideanSpace ℂ n) :
    basisMatFunApprox D f A W b =
      Q.toEuclideanLin ((matFun D f (Qᴴ * A * Q)).toEuclideanLin (Qᴴ.toEuclideanLin b)) := by
  let R := Qᴴ * W
  have hR : IsUnit R := isUnit_conjTranspose_mul_of_range_eq hW hQ h_range
  have hW_eq : W = Q * R := eq_mul_conjTranspose_mul_of_range_eq hQ h_range
  have hW_pinv : W.pinv = R⁻¹ * Qᴴ := pinv_mul_eq_inv_mul_conjTranspose hQ hW hR hW_eq
  have hproj : W.pinv * A * W = R⁻¹ * (Qᴴ * A * Q) * R := by
    rw [hW_pinv, hW_eq]
    simp only [Matrix.mul_assoc]
  rw [basisMatFunApprox_def, hproj, matFun_conj_inv (Qᴴ * A * Q) hR hD hspec hf, hW_pinv, hW_eq]
  have hmat : (Q * R) * (R⁻¹ * matFun D f (Qᴴ * A * Q) * R) * (R⁻¹ * Qᴴ) =
      Q * matFun D f (Qᴴ * A * Q) * Qᴴ := by
    calc (Q * R) * (R⁻¹ * matFun D f (Qᴴ * A * Q) * R) * (R⁻¹ * Qᴴ)
        = Q * (R * R⁻¹) * matFun D f (Qᴴ * A * Q) * (R * R⁻¹) * Qᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Q * matFun D f (Qᴴ * A * Q) * Qᴴ := by
            rw [mul_nonsing_inv_cancel_matFun hR, Matrix.mul_one, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc _ (R⁻¹ * matFun D f (Qᴴ * A * Q) * R), hmat, Matrix.mul_assoc]

/-- **Basis-invariance**: any two full-column-rank matrices `W₁, W₂ : Matrix n k ℂ` spanning the
same column space produce identical `basisMatFunApprox`. -/
theorem basisMatFunApprox_eq_of_range_eq {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {D : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {W₁ W₂ : Matrix n k ℂ} (hW₁ : Function.Injective W₁.mulVec)
    (hW₂ : Function.Injective W₂.mulVec)
    (h_range : LinearMap.range W₁.toEuclideanLin = LinearMap.range W₂.toEuclideanLin)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hspec : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (W₁.pinv * A * W₁)) ⊆ D)
    (b : EuclideanSpace ℂ n) :
    basisMatFunApprox D f A W₁ b = basisMatFunApprox D f A W₂ b := by
  obtain ⟨Q, hQ_orth, hQ_range⟩ := exists_orthonormalBasis_of_mulVec_injective hW₁
  let R := Qᴴ * W₁
  have hR : IsUnit R := isUnit_conjTranspose_mul_of_range_eq hW₁ hQ_orth hQ_range
  have hW₁_eq : W₁ = Q * R := eq_mul_conjTranspose_mul_of_range_eq hQ_orth hQ_range
  have hW₁_pinv : W₁.pinv = R⁻¹ * Qᴴ := pinv_mul_eq_inv_mul_conjTranspose hQ_orth hW₁ hR hW₁_eq
  have hsim : Qᴴ * A * Q = R * (W₁.pinv * A * W₁) * R⁻¹ := by
    rw [hW₁_pinv, hW₁_eq]
    calc Qᴴ * A * Q
        = (R * R⁻¹) * (Qᴴ * A * Q) * (R * R⁻¹) := by
          rw [mul_nonsing_inv_cancel_matFun hR, Matrix.one_mul, Matrix.mul_one]
      _ = R * ((R⁻¹ * Qᴴ) * A * (Q * R)) * R⁻¹ := by simp only [Matrix.mul_assoc]
  have hspecQ : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (Qᴴ * A * Q)) ⊆ D := by
    rw [hsim, spectrum_toEuclideanCLM_conj (W₁.pinv * A * W₁) hR]
    exact hspec
  rw [basisMatFunApprox_eq_of_orthonormal hQ_orth hW₁ hQ_range hD hf hspecQ b,
    basisMatFunApprox_eq_of_orthonormal hQ_orth hW₂ (hQ_range.trans h_range) hD hf hspecQ b]

/-- Equivalence of `basisMatFunApprox D f A W b` with the standard Arnoldi approximation
`arnoldiMatFunApprox D f A Q b` when `Q` is an orthonormal basis of `range W` whose first
column is `‖b‖⁻¹ • b`. -/
theorem basisMatFunApprox_eq_arnoldiMatFunApprox {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} [NeZero m] {D : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {Q W : Matrix n (Fin m) ℂ} (hQ : Qᴴ * Q = 1) (hW : Function.Injective W.mulVec)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range W.toEuclideanLin)
    {b : EuclideanSpace ℂ n} (hb : b ≠ 0)
    (hQ0 : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hspec : spectrum ℂ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Qᴴ * A * Q)) ⊆ D) :
    basisMatFunApprox D f A W b = arnoldiMatFunApprox D f A Q b := by
  rw [basisMatFunApprox_eq_of_orthonormal hQ hW h_range hD hf hspec b, arnoldiMatFunApprox_def]
  have hb_ne : ((‖b‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
  have hQb : Qᴴ.toEuclideanLin b = ((‖b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1 := by
    apply WithLp.ofLp_injective 2
    have hb_eq : b.ofLp = ((‖b‖ : ℝ) : ℂ) • (Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1) := by
      rw [hQ0, smul_smul, mul_inv_cancel₀ hb_ne, one_smul]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_smul, EuclideanSpace.single, PiLp.ofLp_single]
    rw [hb_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [hQb]

/-- Numerical-range variant of `basisMatFunApprox_eq_arnoldiMatFunApprox`. -/
theorem basisMatFunApprox_eq_arnoldiMatFunApprox_of_numericalRange {n : Type*} [Fintype n]
    [DecidableEq n] {m : ℕ} [NeZero m] {D : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {Q W : Matrix n (Fin m) ℂ} (hQ : Qᴴ * Q = 1) (hW : Function.Injective W.mulVec)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range W.toEuclideanLin)
    {b : EuclideanSpace ℂ n} (hb : b ≠ 0)
    (hQ0 : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hD : IsOpen D) (hAD : A.numericalRange ⊆ D) (hf : DifferentiableOn ℂ f D) :
    basisMatFunApprox D f A W b = arnoldiMatFunApprox D f A Q b :=
  basisMatFunApprox_eq_arnoldiMatFunApprox hQ hW h_range hb hQ0 hD hf
    (spectrum_toEuclideanCLM_conjTranspose_mul_mul_subset hQ hAD)

/-- Krylov-subspace specialization of `basisMatFunApprox_eq_arnoldiMatFunApprox`: any basis `W` of
`Module.End.krylovSubspace A.toEuclideanLin b m` recovers the standard Arnoldi approximation. -/
theorem basisMatFunApprox_eq_of_krylovSubspace {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} [NeZero m] {D : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {Q W : Matrix n (Fin m) ℂ} (hQ : Qᴴ * Q = 1) (hW : Function.Injective W.mulVec)
    {b : EuclideanSpace ℂ n} (hb : b ≠ 0)
    (hQ_kryl : LinearMap.range Q.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin b m)
    (hW_kryl : LinearMap.range W.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin b m)
    (hQ0 : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hD : IsOpen D) (hAD : A.numericalRange ⊆ D) (hf : DifferentiableOn ℂ f D) :
    basisMatFunApprox D f A W b = arnoldiMatFunApprox D f A Q b :=
  basisMatFunApprox_eq_arnoldiMatFunApprox_of_numericalRange hQ hW (hQ_kryl.trans hW_kryl.symm)
    hb hQ0 hD hAD hf

/-- **Collinear-first-column pseudoinverse reduction**: if `Function.Injective W.mulVec` and
`W *ᵥ e₀ = α • b` with `α ≠ 0`, then `W.pinv * b = α⁻¹ • e₀`. -/
theorem pinv_toEuclideanLin_eq_inv_smul_single {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} [NeZero m] {W : Matrix n (Fin m) ℂ} (hW : Function.Injective W.mulVec)
    {b : EuclideanSpace ℂ n} {α : ℂ} (hα : α ≠ 0)
    (hcol : W *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = α • b.ofLp) :
    W.pinv.toEuclideanLin b = α⁻¹ • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1 := by
  apply WithLp.ofLp_injective 2
  have hb_eq : b.ofLp = W *ᵥ (α⁻¹ • Pi.single ⟨0, NeZero.pos m⟩ 1) := by
    rw [Matrix.mulVec_smul, hcol, smul_smul, inv_mul_cancel₀ hα, one_smul]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_smul, EuclideanSpace.single, PiLp.ofLp_single]
  rw [hb_eq, Matrix.mulVec_mulVec, pinv_mul_self_eq_one_of_mulVec_injective hW, Matrix.one_mulVec]

/-- **Collinear-first-column simplification**: if `Function.Injective W.mulVec` and
`W *ᵥ e₀ = α • b` (`α ≠ 0`), then
`basisMatFunApprox D f A W b = W * f(W† * A * W) * (α⁻¹ • e₀)`. -/
theorem basisMatFunApprox_eq_of_first_col_eq {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} [NeZero m] (D : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ)
    {W : Matrix n (Fin m) ℂ} (hW : Function.Injective W.mulVec)
    {b : EuclideanSpace ℂ n} {α : ℂ} (hα : α ≠ 0)
    (hcol : W *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = α • b.ofLp) :
    basisMatFunApprox D f A W b = W.toEuclideanLin ((matFun D f (W.pinv * A * W)).toEuclideanLin
      (α⁻¹ • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1)) := by
  rw [basisMatFunApprox_def, pinv_toEuclideanLin_eq_inv_smul_single hW hα hcol]

end StandardAndBasisMatFun

/-! ### 2. Sketched FOM Matrix Function Approximation and Numerical-Range Witnesses -/

section SketchedMatFun

/-- Sketched FOM matrix function approximation
`U_m * f((Ω * U_m)ᴴ * Ω * A * U_m) * (‖Ω b‖ • e₀)`. -/
noncomputable def sketchedMatFunApprox {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (D : Set ℂ) (f : ℂ → ℂ) (Ω : Matrix d n ℂ) (A : Matrix n n ℂ) {m : ℕ} [NeZero m]
    (U : Matrix n (Fin m) ℂ) (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  U.toEuclideanLin ((matFun D f ((Ω * U)ᴴ * Ω * A * U)).toEuclideanLin
    (((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1))

/-- Definitional expansion of `sketchedMatFunApprox`. -/
theorem sketchedMatFunApprox_def {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (D : Set ℂ) (f : ℂ → ℂ) (Ω : Matrix d n ℂ) (A : Matrix n n ℂ) {m : ℕ} [NeZero m]
    (U : Matrix n (Fin m) ℂ) (b : EuclideanSpace ℂ n) :
    sketchedMatFunApprox D f Ω A U b =
      U.toEuclideanLin ((matFun D f ((Ω * U)ᴴ * Ω * A * U)).toEuclideanLin
        (((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1)) := rfl

/-- Basis-independent sketched FOM matrix function approximation
`W_m * f((Ω * W_m)† * Ω * A * W_m) * ((Ω * W_m)† * (Ω * b))`. -/
noncomputable def basisSketchedMatFunApprox {d n k : Type*} [Fintype d] [DecidableEq d]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (D : Set ℂ) (f : ℂ → ℂ) (Ω : Matrix d n ℂ) (A : Matrix n n ℂ)
    (W : Matrix n k ℂ) (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  W.toEuclideanLin ((matFun D f ((Ω * W).pinv * Ω * A * W)).toEuclideanLin
    ((Ω * W).pinv.toEuclideanLin (Ω.toEuclideanLin b)))

/-- Definitional expansion of `basisSketchedMatFunApprox`. -/
theorem basisSketchedMatFunApprox_def {d n k : Type*} [Fintype d] [DecidableEq d]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (D : Set ℂ) (f : ℂ → ℂ) (Ω : Matrix d n ℂ) (A : Matrix n n ℂ)
    (W : Matrix n k ℂ) (b : EuclideanSpace ℂ n) :
    basisSketchedMatFunApprox D f Ω A W b =
      W.toEuclideanLin ((matFun D f ((Ω * W).pinv * Ω * A * W)).toEuclideanLin
        ((Ω * W).pinv.toEuclideanLin (Ω.toEuclideanLin b))) := rfl

private lemma eq_mul_sketchedConjTranspose_mul_of_range_eq {d n k : Type*} [Fintype d] [Fintype n]
    [Fintype k] [DecidableEq k] {Ω : Matrix d n ℂ} {U W : Matrix n k ℂ}
    (hU : IsSketchedOrthonormal Ω U)
    (h_range : LinearMap.range W.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    W = U * ((Ω * U)ᴴ * (Ω * W)) := by
  classical
  have hUU : (Ω * U)ᴴ * (Ω * U) = 1 := (isSketchedOrthonormal_iff).mp hU
  have hcol (x : EuclideanSpace ℂ k) :
      W.toEuclideanLin x = U.toEuclideanLin (((Ω * U)ᴴ * (Ω * W)).toEuclideanLin x) := by
    have hx_mem : W.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := h_range ▸ ⟨x, rfl⟩
    rcases hx_mem with ⟨y, hy⟩
    have hy_eq : y = ((Ω * U)ᴴ * (Ω * W)).toEuclideanLin x := by
      calc y = ((Ω * U)ᴴ * (Ω * U)).toEuclideanLin y := by
            rw [hUU]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
        _ = (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin (U.toEuclideanLin y)) := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin (W.toEuclideanLin x)) := by rw [hy]
        _ = ((Ω * U)ᴴ * (Ω * W)).toEuclideanLin x := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hy, hy_eq]
  ext i j
  have heq := congr_arg (fun v : EuclideanSpace ℂ n ↦ v.ofLp i)
    (hcol (EuclideanSpace.single j 1))
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.ofLp_single, Matrix.mulVec_single_one,
    ← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply] at heq
  exact heq

/-- If `U` is `Ω`-orthonormal and `W` is a full-column-rank basis with `range W = range U`, then
`(Ω * W).mulVec` is injective. -/
theorem IsSketchedOrthonormal.mulVec_injective_mul_of_range_eq {d n k : Type*} [Fintype d]
    [Fintype n] [Fintype k] [DecidableEq k] {Ω : Matrix d n ℂ} {U W : Matrix n k ℂ}
    (hU : IsSketchedOrthonormal Ω U) (hW : Function.Injective W.mulVec)
    (h_range : LinearMap.range W.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    Function.Injective (Ω * W).mulVec := by
  have hW_eq : W = U * ((Ω * U)ᴴ * (Ω * W)) :=
    eq_mul_sketchedConjTranspose_mul_of_range_eq hU h_range
  have hR_inj : Function.Injective ((Ω * U)ᴴ * (Ω * W)).mulVec := fun x y hxy ↦ by
    apply hW
    rw [hW_eq]
    conv_lhs => rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [← Matrix.mulVec_mulVec]
    rw [hxy]
  have hOW : Ω * W = (Ω * U) * ((Ω * U)ᴴ * (Ω * W)) := by
    conv_lhs => rw [hW_eq, ← Matrix.mul_assoc]
  intro x y hxy
  apply hR_inj
  apply hU.mulVec_injective_sketched
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hOW]
  exact hxy

/-- **Equivalence of sketched FOM representations**: for an `Ω`-orthonormal basis `U` with
`U *ᵥ e₀ = ‖Ω b‖⁻¹ • b` (`Ω b ≠ 0`) and any basis `W` with `Function.Injective W.mulVec` and
`range W = range U`,
`basisSketchedMatFunApprox D f Ω A W b = sketchedMatFunApprox D f Ω A U b`. -/
theorem basisSketchedMatFunApprox_eq_sketchedMatFunApprox {d n : Type*} [Fintype d] [DecidableEq d]
    [Fintype n] [DecidableEq n] {m : ℕ} [NeZero m] {D : Set ℂ} {f : ℂ → ℂ}
    {Ω : Matrix d n ℂ} {A : Matrix n n ℂ} {U W : Matrix n (Fin m) ℂ}
    (hU : IsSketchedOrthonormal Ω U) {b : EuclideanSpace ℂ n} (hbΩ : Ω.toEuclideanLin b ≠ 0)
    (hU0 : U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hW : Function.Injective W.mulVec)
    (h_range : LinearMap.range W.toEuclideanLin = LinearMap.range U.toEuclideanLin)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hspec : spectrum ℂ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
      ((Ω * U)ᴴ * Ω * A * U)) ⊆ D) :
    basisSketchedMatFunApprox D f Ω A W b = sketchedMatFunApprox D f Ω A U b := by
  let R : Matrix (Fin m) (Fin m) ℂ := (Ω * U)ᴴ * (Ω * W)
  have hW_eq : W = U * R := eq_mul_sketchedConjTranspose_mul_of_range_eq hU h_range
  have hR_inj : Function.Injective R.mulVec := fun x y hxy ↦ by
    apply hW
    rw [hW_eq]
    conv_lhs => rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [← Matrix.mulVec_mulVec]
    rw [hxy]
  have hR : IsUnit R := Matrix.mulVec_injective_iff_isUnit.mp hR_inj
  have hOW_inj : Function.Injective (Ω * W).mulVec :=
    hU.mulVec_injective_mul_of_range_eq hW h_range
  have hOW_eq : Ω * W = (Ω * U) * R := by
    conv_lhs => rw [hW_eq, ← Matrix.mul_assoc]
  have hOW_pinv : (Ω * W).pinv = R⁻¹ * (Ω * U)ᴴ :=
    pinv_mul_eq_inv_mul_conjTranspose (isSketchedOrthonormal_iff.mp hU) hOW_inj hR hOW_eq
  have hproj : (Ω * W).pinv * Ω * A * W = R⁻¹ * ((Ω * U)ᴴ * Ω * A * U) * R := by
    rw [hOW_pinv, hW_eq]
    simp only [Matrix.mul_assoc]
  have hbΩ_ne : ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hbΩ)
  have hUb : (Ω * U)ᴴ *ᵥ (Ω *ᵥ b.ofLp) =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) • Pi.single ⟨0, NeZero.pos m⟩ 1 := by
    have hb_eq : b.ofLp = ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) •
        (U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1) := by
      rw [hU0, smul_smul, mul_inv_cancel₀ hbΩ_ne, one_smul]
    rw [hb_eq, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (Ω * U)ᴴ Ω U, isSketchedOrthonormal_iff.mp hU, Matrix.one_mulVec]
  rw [basisSketchedMatFunApprox_def, sketchedMatFunApprox_def, hproj,
    matFun_conj_inv ((Ω * U)ᴴ * Ω * A * U) hR hD hspec hf, hOW_pinv, hW_eq]
  have hmat : (U * R) * (R⁻¹ * matFun D f ((Ω * U)ᴴ * Ω * A * U) * R) * (R⁻¹ * (Ω * U)ᴴ) =
      U * matFun D f ((Ω * U)ᴴ * Ω * A * U) * (Ω * U)ᴴ := by
    calc (U * R) * (R⁻¹ * matFun D f ((Ω * U)ᴴ * Ω * A * U) * R) * (R⁻¹ * (Ω * U)ᴴ)
        = U * (R * R⁻¹) * matFun D f ((Ω * U)ᴴ * Ω * A * U) * (R * R⁻¹) * (Ω * U)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * matFun D f ((Ω * U)ᴴ * Ω * A * U) * (Ω * U)ᴴ := by
            rw [mul_nonsing_inv_cancel_matFun hR, Matrix.mul_one, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  conv_lhs =>
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, hUb]
  conv_rhs =>
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, PiLp.ofLp_single, Matrix.mulVec_mulVec]

/-- **Sketched numerical-range & spectrum failure witness on `Fin 2`**: there exist a Hermitian
`A : Matrix (Fin 2) (Fin 2) ℂ`, an open neighborhood `D ⊇ A.numericalRange`, an invertible
sketching matrix `Ω`, and an `Ω`-orthonormal `U : Matrix (Fin 2) (Fin 1) ℂ` such that
`(Ω * U)ᴴ * Ω * A * U` has a point outside both `D` and `A.numericalRange` in both its numerical
range and its spectrum. -/
theorem exists_isSketchedOrthonormal_not_numericalRange_subset_fin_two :
    ∃ (D : Set ℂ) (Ω A : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 2) (Fin 1) ℂ),
      IsOpen D ∧ A.IsHermitian ∧ A.numericalRange ⊆ D ∧ IsUnit Ω ∧
        IsSketchedOrthonormal Ω U ∧
        ¬ ((Ω * U)ᴴ * Ω * A * U).numericalRange ⊆ D ∧
        ¬ ((Ω * U)ᴴ * Ω * A * U).numericalRange ⊆ A.numericalRange ∧
        ¬ spectrum ℂ (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) ((Ω * U)ᴴ * Ω * A * U)) ⊆ D := by
  let D : Set ℂ := {z : ℂ | (-1 / 2 : ℝ) < z.re}
  let Ω : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -1], ![-1, 1]]
  let Ω_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 2]]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 1]]
  let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  have hAD : A.numericalRange ⊆ D := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := (Matrix.mem_numericalRange_iff).mp hz
    have hre : (⟪y, A.toEuclideanLin y⟫_ℂ).re = ‖y 1‖ ^ 2 := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, one_mul, zero_add, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    change (-1 / 2 : ℝ) < (⟪y, A.toEuclideanLin y⟫_ℂ).re
    rw [hre]
    linarith [sq_nonneg ‖y 1‖]
  have hΩ_unit : IsUnit Ω := IsUnit.of_mul_eq_one Ω_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, Ω_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hOU : Ω * U = Matrix.of ![![1], ![0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hU_orth : IsSketchedOrthonormal Ω U := by
    rw [isSketchedOrthonormal_iff, hOU]
    ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hH_eq : (Ω * U)ᴴ * Ω * A * U = Matrix.of ![![(-1 : ℂ)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Ω, A, U, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hmem_num : (-1 : ℂ) ∈ ((Ω * U)ᴴ * Ω * A * U).numericalRange := by
    rw [hH_eq]
    simpa using Matrix.diag_mem_numericalRange (Matrix.of ![![(-1 : ℂ)]]) 0
  have hmem_spec : (-1 : ℂ) ∈
      spectrum ℂ (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) ((Ω * U)ᴴ * Ω * A * U)) := by
    rw [hH_eq, spectrum.mem_iff]
    intro hunit
    have heq : algebraMap ℂ (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) (-1) -
        Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (Matrix.of ![![(-1 : ℂ)]]) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, ← map_one (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)),
        ← map_smul, ← map_sub]
      convert map_zero (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ))
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [heq] at hunit
    exact not_isUnit_zero hunit
  have hnot_D : (-1 : ℂ) ∉ D := by
    change ¬ (-1 / 2 : ℝ) < (-1 : ℂ).re
    norm_num
  have hnot_A : (-1 : ℂ) ∉ A.numericalRange := fun hmem ↦ hnot_D (hAD hmem)
  exact ⟨D, Ω, A, U, hD, hA, hAD, hΩ_unit, hU_orth,
    fun hsub ↦ hnot_D (hsub hmem_num),
    fun hsub ↦ hnot_A (hsub hmem_num),
    fun hsub ↦ hnot_D (hsub hmem_spec)⟩

/-- **Square-basis sketched numerical-range witness on `Fin 2`**: even for an invertible `2 × 2`
sketch `Ω` and full-rank `2 × 2` `Ω`-orthonormal basis `U`, `((Ω * U)ᴴ * Ω * A * U).numericalRange`
can escape both an open neighborhood `D ⊇ A.numericalRange` and `A.numericalRange`. -/
theorem exists_isSketchedOrthonormal_square_not_numericalRange_subset :
    ∃ (D : Set ℂ) (Ω A U : Matrix (Fin 2) (Fin 2) ℂ),
      IsOpen D ∧ A.IsHermitian ∧ A.numericalRange ⊆ D ∧ IsUnit Ω ∧
        IsSketchedOrthonormal Ω U ∧
        ¬ ((Ω * U)ᴴ * Ω * A * U).numericalRange ⊆ D ∧
        ¬ ((Ω * U)ᴴ * Ω * A * U).numericalRange ⊆ A.numericalRange := by
  let D : Set ℂ := {z : ℂ | (-1 / 2 : ℝ) < z.re}
  let Ω : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -3], ![0, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 3], ![0, 1]]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 1]]
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  have hAD : A.numericalRange ⊆ D := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := (Matrix.mem_numericalRange_iff).mp hz
    have hre : (⟪y, A.toEuclideanLin y⟫_ℂ).re = ‖y 1‖ ^ 2 := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, one_mul, zero_add, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    change (-1 / 2 : ℝ) < (⟪y, A.toEuclideanLin y⟫_ℂ).re
    rw [hre]
    linarith [sq_nonneg ‖y 1‖]
  have hΩ_unit : IsUnit Ω := IsUnit.of_mul_eq_one U <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hOU : Ω * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_orth : IsSketchedOrthonormal Ω U := by
    rw [isSketchedOrthonormal_iff, hOU, Matrix.conjTranspose_one, Matrix.one_mul]
  have hH_eq : (Ω * U)ᴴ * Ω * A * U = Matrix.of ![![0, -3], ![0, 1]] := by
    rw [hOU, Matrix.conjTranspose_one, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, A, U, Matrix.mul_apply, Fin.sum_univ_two]
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  let x : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((1 / s2 : ℝ) : ℂ), ((1 / s2 : ℝ) : ℂ)]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖((1 / s2 : ℝ) : ℂ)‖ ^ 2 + ‖((1 / s2 : ℝ) : ℂ)‖ ^ 2 = 1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), s2]
      norm_num
    nlinarith [norm_nonneg x]
  have hquad : ⟪x, ((Ω * U)ᴴ * Ω * A * U).toEuclideanLin x⟫_ℂ = (-1 : ℂ) := by
    rw [hH_eq]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, x, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add, Complex.conj_ofReal]
    have hcalc : -3 * (1 / s2) * (1 / s2) + (1 / s2) * (1 / s2) = (-1 : ℝ) := by
      have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs2_pos.ne']
      linarith [hs2_sq]
    exact_mod_cast hcalc
  have hmem_num : (-1 : ℂ) ∈ ((Ω * U)ᴴ * Ω * A * U).numericalRange :=
    (Matrix.mem_numericalRange_iff).mpr ⟨x, hx_norm, hquad⟩
  have hnot_D : (-1 : ℂ) ∉ D := by
    change ¬ (-1 / 2 : ℝ) < (-1 : ℂ).re
    norm_num
  have hnot_A : (-1 : ℂ) ∉ A.numericalRange := fun hmem ↦ hnot_D (hAD hmem)
  exact ⟨D, Ω, A, U, hD, hA, hAD, hΩ_unit, hU_orth,
    fun hsub ↦ hnot_D (hsub hmem_num),
    fun hsub ↦ hnot_A (hsub hmem_num)⟩

end SketchedMatFun

/-! ### 3. Similarity-Restoring Randomized Arnoldi for Matrix Functions -/

section SimilarityRestoringMatFun

/-- Corrected randomized Arnoldi matrix function approximation `U_m * f(H_hat) * (‖Ω b‖ • e₀)`. -/
noncomputable def correctedRandMatFunApprox {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (D : Set ℂ) (f : ℂ → ℂ) (Ω : Matrix d n ℂ) {m : ℕ} [NeZero m]
    (U : Matrix n (Fin m) ℂ) (H_hat : Matrix (Fin m) (Fin m) ℂ)
    (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  U.toEuclideanLin ((matFun D f H_hat).toEuclideanLin
    (((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1))

/-- Definitional expansion of `correctedRandMatFunApprox`. -/
theorem correctedRandMatFunApprox_def {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (D : Set ℂ) (f : ℂ → ℂ) (Ω : Matrix d n ℂ) {m : ℕ} [NeZero m]
    (U : Matrix n (Fin m) ℂ) (H_hat : Matrix (Fin m) (Fin m) ℂ)
    (b : EuclideanSpace ℂ n) :
    correctedRandMatFunApprox D f Ω U H_hat b =
      U.toEuclideanLin ((matFun D f H_hat).toEuclideanLin
        (((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1)) := rfl

/-- **Automatic spectral well-definedness**: under `IsOrthKrylovDecomp A U H_hat u_hat c`, if
`A.numericalRange ⊆ D`, then `spectrum ℂ (Matrix.toEuclideanCLM H_hat) ⊆ D`. -/
theorem IsOrthKrylovDecomp.spectrum_toEuclideanCLM_subset {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℂ} {U : Matrix n k ℂ} {H_hat : Matrix k k ℂ}
    {u_hat : EuclideanSpace ℂ n} {c : k → ℂ} {D : Set ℂ}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) (hAD : A.numericalRange ⊆ D) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) H_hat) ⊆ D := by
  obtain ⟨Q_hat, hQ_orth, hQ_range⟩ :=
    exists_orthonormalBasis_of_mulVec_injective (isOrthKrylovDecomp_iff.mp h).1
  let R := Q_hatᴴ * U
  have hR : IsUnit R := h.isUnit_conjTranspose_mul hQ_orth hQ_range
  have hsim : H_hat = R⁻¹ * (Q_hatᴴ * A * Q_hat) * R :=
    h.eq_conj_of_orthonormal_basis hQ_orth hQ_range
  rw [hsim, spectrum_toEuclideanCLM_conj_inv (Q_hatᴴ * A * Q_hat) hR]
  exact spectrum_toEuclideanCLM_conjTranspose_mul_mul_subset hQ_orth hAD

/-- **Basis-form equivalence**: under `IsOrthKrylovDecomp`, if `Ω.toEuclideanLin b ≠ 0` and
`U *ᵥ e₀ = ‖Ω b‖⁻¹ • b`, then
`correctedRandMatFunApprox D f Ω U H_hat b = basisMatFunApprox D f A U b`. -/
theorem IsOrthKrylovDecomp.correctedRandMatFunApprox_eq_basisMatFunApprox {d n : Type*}
    [Fintype d] [Fintype n] [DecidableEq n] {m : ℕ} [NeZero m] (D : Set ℂ) (f : ℂ → ℂ)
    (Ω : Matrix d n ℂ) {A : Matrix n n ℂ} {U : Matrix n (Fin m) ℂ}
    {H_hat : Matrix (Fin m) (Fin m) ℂ} {u_hat : EuclideanSpace ℂ n} {c : Fin m → ℂ}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {b : EuclideanSpace ℂ n}
    (hbΩ : Ω.toEuclideanLin b ≠ 0)
    (hU0 : U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp) :
    correctedRandMatFunApprox D f Ω U H_hat b = basisMatFunApprox D f A U b := by
  have hbΩ_ne : ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hbΩ)
  have hU_inj : Function.Injective U.mulVec := (isOrthKrylovDecomp_iff.mp h).1
  have hpinv_b : U.pinv.toEuclideanLin b =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1 := by
    apply WithLp.ofLp_injective 2
    have hb_eq : b.ofLp = U *ᵥ (((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) •
        Pi.single ⟨0, NeZero.pos m⟩ 1) := by
      rw [Matrix.mulVec_smul, hU0, smul_smul, mul_inv_cancel₀ hbΩ_ne, one_smul]
    conv_lhs =>
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hb_eq, Matrix.mulVec_mulVec,
        pinv_mul_self_eq_one_of_mulVec_injective hU_inj, Matrix.one_mulVec]
    rw [WithLp.ofLp_smul, PiLp.ofLp_single]
  rw [correctedRandMatFunApprox_def, basisMatFunApprox_def, h.pinv_mul_mul, hpinv_b]

/-- **Equivalence with standard Arnoldi matrix function approximation**: under
`IsOrthKrylovDecomp A U H_hat u_hat c`, if `A.numericalRange ⊆ D`, `IsOpen D`,
`DifferentiableOn ℂ f D`, `U *ᵥ e₀ = ‖Ω b‖⁻¹ • b` (`Ω b ≠ 0`), and `Q` is an orthonormal basis of
`range U` with `Q *ᵥ e₀ = ‖b‖⁻¹ • b`, then
`correctedRandMatFunApprox D f Ω U H_hat b = arnoldiMatFunApprox D f A Q b`. -/
theorem IsOrthKrylovDecomp.correctedRandMatFunApprox_eq_arnoldiMatFunApprox {d n : Type*}
    [Fintype d] [Fintype n] [DecidableEq n] {m : ℕ} [NeZero m] {D : Set ℂ} {f : ℂ → ℂ}
    {Ω : Matrix d n ℂ} {A : Matrix n n ℂ} {U Q : Matrix n (Fin m) ℂ}
    {H_hat : Matrix (Fin m) (Fin m) ℂ} {u_hat : EuclideanSpace ℂ n} {c : Fin m → ℂ}
    (hD : IsOpen D) (hAD : A.numericalRange ⊆ D) (hf : DifferentiableOn ℂ f D)
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {b : EuclideanSpace ℂ n}
    (hbΩ : Ω.toEuclideanLin b ≠ 0)
    (hU0 : U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hQ_orth : Qᴴ * Q = 1)
    (hQ0 : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    correctedRandMatFunApprox D f Ω U H_hat b = arnoldiMatFunApprox D f A Q b := by
  have hb_ne : b ≠ 0 := fun hb0 ↦ hbΩ (by rw [hb0, map_zero])
  rw [h.correctedRandMatFunApprox_eq_basisMatFunApprox D f Ω hbΩ hU0]
  exact basisMatFunApprox_eq_arnoldiMatFunApprox_of_numericalRange hQ_orth
    (isOrthKrylovDecomp_iff.mp h).1 h_range hb_ne hQ0 hD hAD hf

/-- **Bundled equivalence theorem**: collects the pseudoinverse identity `U.pinv * A * U = H_hat`,
automatic spectral inclusion `spectrum ℂ (Matrix.toEuclideanCLM H_hat) ⊆ D`, basis-form equality,
and exact equality with standard Arnoldi `arnoldiMatFunApprox`. -/
theorem IsOrthKrylovDecomp.correctedRandMatFunApprox_equiv {d n : Type*} [Fintype d] [Fintype n]
    [DecidableEq n] {m : ℕ} [NeZero m] {D : Set ℂ} {f : ℂ → ℂ} {Ω : Matrix d n ℂ}
    {A : Matrix n n ℂ} {U Q : Matrix n (Fin m) ℂ} {H_hat : Matrix (Fin m) (Fin m) ℂ}
    {u_hat : EuclideanSpace ℂ n} {c : Fin m → ℂ}
    (hD : IsOpen D) (hAD : A.numericalRange ⊆ D) (hf : DifferentiableOn ℂ f D)
    (h : IsOrthKrylovDecomp A U H_hat u_hat c) {b : EuclideanSpace ℂ n}
    (hbΩ : Ω.toEuclideanLin b ≠ 0)
    (hU0 : U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hQ_orth : Qᴴ * Q = 1)
    (hQ0 : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    U.pinv * A * U = H_hat ∧
      spectrum ℂ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) H_hat) ⊆ D ∧
      correctedRandMatFunApprox D f Ω U H_hat b = basisMatFunApprox D f A U b ∧
      correctedRandMatFunApprox D f Ω U H_hat b = arnoldiMatFunApprox D f A Q b :=
  ⟨h.pinv_mul_mul,
    h.spectrum_toEuclideanCLM_subset hAD,
    h.correctedRandMatFunApprox_eq_basisMatFunApprox D f Ω hbΩ hU0,
    h.correctedRandMatFunApprox_eq_arnoldiMatFunApprox hD hAD hf hbΩ hU0 hQ_orth hQ0 h_range⟩

/-- Applying the similarity-restoring correction to `IsRandArnoldiDecomp` yields a relaxed Arnoldi
relation `Matrix.IsArnoldiRelation A U H_hat h_next (correctedNextVec U u_next).ofLp`. -/
theorem IsRandArnoldiDecomp.isArnoldiRelation_corrected {d n : Type*} [Fintype d] [DecidableEq d]
    [Fintype n] [DecidableEq n] {m : ℕ} [NeZero m] {Ω : Matrix d n ℂ} {A : Matrix n n ℂ}
    {U : Matrix n (Fin m) ℂ} {H : Matrix (Fin m) (Fin m) ℂ} {h_next : ℂ}
    {u_next : EuclideanSpace ℂ n} (h : IsRandArnoldiDecomp Ω A U H h_next u_next) :
    let c : Fin m → ℂ := star h_next • Pi.single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩ 1
    A.IsArnoldiRelation U (correctedKrylovMatrix U H u_next c) h_next
      (correctedNextVec U u_next).ofLp := by
  intro c
  obtain ⟨hOKD, hHess⟩ := h.isOrthKrylovDecomp_corrected
  refine (Matrix.isArnoldiRelation_iff).mpr ⟨hHess, ?_⟩
  rw [(isOrthKrylovDecomp_iff.mp hOKD).2.1]
  congr 1
  ext i j
  let j_last : Fin m := ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel (NeZero.pos m)
  simp only [Matrix.vecMulVec_apply, Matrix.of_apply]
  by_cases hj : (j : ℕ) + 1 = m
  · have hj_last : j = j_last := Fin.ext (by dsimp [j_last]; omega)
    simp [j_last, hj_last, hm, mul_comm]
  · have hj_ne : j ≠ j_last := fun heq ↦
      hj (by have hval := congrArg Fin.val heq; dsimp [j_last] at hval; omega)
    simp [j_last, hj, hj_ne]

/-- **End-to-end matrix-function equivalence**: given any `m`-step randomized Arnoldi decomposition
`IsRandArnoldiDecomp Ω A U H h_next u_next`, applying the similarity-restoring correction yields a
matrix function approximation equal to standard Arnoldi `arnoldiMatFunApprox`. -/
theorem IsRandArnoldiDecomp.correctedRandMatFunApprox_eq_arnoldiMatFunApprox {d n : Type*}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {m : ℕ} [NeZero m] {D : Set ℂ}
    {f : ℂ → ℂ} {Ω : Matrix d n ℂ} {A : Matrix n n ℂ} {U Q : Matrix n (Fin m) ℂ}
    {H : Matrix (Fin m) (Fin m) ℂ} {h_next : ℂ} {u_next : EuclideanSpace ℂ n}
    (hD : IsOpen D) (hAD : A.numericalRange ⊆ D) (hf : DifferentiableOn ℂ f D)
    (h : IsRandArnoldiDecomp Ω A U H h_next u_next) {b : EuclideanSpace ℂ n}
    (hbΩ : Ω.toEuclideanLin b ≠ 0)
    (hU0 : U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (hQ_orth : Qᴴ * Q = 1)
    (hQ0 : Q *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    (h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    let c : Fin m → ℂ := star h_next • Pi.single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩ 1
    correctedRandMatFunApprox D f Ω U (correctedKrylovMatrix U H u_next c) b =
      arnoldiMatFunApprox D f A Q b := by
  intro c
  exact (h.isOrthKrylovDecomp_corrected).1.correctedRandMatFunApprox_eq_arnoldiMatFunApprox
    hD hAD hf hbΩ hU0 hQ_orth hQ0 h_range

/-- **Polynomial exactness**: for every polynomial `p` of degree `< m`
(`p ∈ Polynomial.degreeLT ℂ m`), the corrected randomized Arnoldi approximation recovers the exact
action `(Polynomial.aeval A p).toEuclideanLin b` and
`(matFun D (fun z ↦ p.eval z) A).toEuclideanLin b`. -/
theorem IsRandArnoldiDecomp.correctedRandMatFunApprox_polynomial {d n : Type*} [Fintype d]
    [DecidableEq d] [Fintype n] [DecidableEq n] {m : ℕ} [NeZero m] {D : Set ℂ}
    {Ω : Matrix d n ℂ} {A : Matrix n n ℂ} {U : Matrix n (Fin m) ℂ}
    {H : Matrix (Fin m) (Fin m) ℂ} {h_next : ℂ} {u_next : EuclideanSpace ℂ n}
    (hD : IsOpen D) (hAD : A.numericalRange ⊆ D)
    (h : IsRandArnoldiDecomp Ω A U H h_next u_next) {b : EuclideanSpace ℂ n}
    (hbΩ : Ω.toEuclideanLin b ≠ 0)
    (hU0 : U *ᵥ Pi.single ⟨0, NeZero.pos m⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp)
    {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLT ℂ m) :
    let c : Fin m → ℂ := star h_next • Pi.single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩ 1
    let H_hat := correctedKrylovMatrix U H u_next c
    correctedRandMatFunApprox D (fun z ↦ p.eval z) Ω U H_hat b =
        (Polynomial.aeval A p).toEuclideanLin b ∧
      correctedRandMatFunApprox D (fun z ↦ p.eval z) Ω U H_hat b =
        (matFun D (fun z ↦ p.eval z) A).toEuclideanLin b := by
  intro c H_hat
  have hOKD : IsOrthKrylovDecomp A U H_hat (correctedNextVec U u_next) c :=
    (h.isOrthKrylovDecomp_corrected).1
  have hspec_H : spectrum ℂ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) H_hat) ⊆ D :=
    hOKD.spectrum_toEuclideanCLM_subset hAD
  have hspec_A : spectrum ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) ⊆ D :=
    spectrum_toEuclideanCLM_subset_of_numericalRange_subset hAD
  have hrel : A.IsArnoldiRelation U H_hat h_next (correctedNextVec U u_next).ofLp :=
    h.isArnoldiRelation_corrected
  have hbΩ_ne : ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hbΩ)
  have he₀ : (0 : Fin m) = ⟨0, NeZero.pos m⟩ := Fin.ext rfl
  have hexact : correctedRandMatFunApprox D (fun z ↦ p.eval z) Ω U H_hat b =
      (Polynomial.aeval A p).toEuclideanLin b := by
    rw [correctedRandMatFunApprox_def, matFun_polynomial H_hat hD hspec_H p]
    apply WithLp.ofLp_injective 2
    conv_lhs =>
      rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, PiLp.ofLp_single, Matrix.mulVec_smul, Matrix.mulVec_smul, ← he₀,
        ← hrel.aeval_mulVec_single_zero hp, ← Matrix.mulVec_smul, he₀, hU0, smul_smul,
        mul_inv_cancel₀ hbΩ_ne, one_smul]
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  refine ⟨hexact, ?_⟩
  rw [hexact, matFun_polynomial A hD hspec_A p]

/-- **Concrete `Fin 3` (`m = 2`) joint non-vacuity witness for `Complex.exp`**: exhibits an
invertible sketching matrix `Ω`, a Hermitian `3 × 3` matrix `A`, a non-orthonormal
`Ω`-orthonormal basis `U` (`Uᴴ * U ≠ 1`), a `2`-step randomized Arnoldi decomposition with
`h_next ≠ 0`, `‖Ω.toEuclideanLin u_next‖ = 1`, and nontrivial similarity correction (`H_hat ≠ H`),
a nonzero vector `b` with `Ω.toEuclideanLin b ≠ 0` and aligned initial columns `U *ᵥ e₀ =
‖Ω b‖⁻¹ • b` and `Q *ᵥ e₀ = ‖b‖⁻¹ • b`, and an orthonormal basis `Q` of `range U` such that
`correctedRandMatFunApprox Set.univ Complex.exp Ω U H_hat b` is nonzero and agrees with
`arnoldiMatFunApprox Set.univ Complex.exp A Q b`. -/
theorem exists_correctedRandMatFunApprox_exp_fin_three :
    ∃ (Ω A : Matrix (Fin 3) (Fin 3) ℂ) (U Q : Matrix (Fin 3) (Fin 2) ℂ)
      (H : Matrix (Fin 2) (Fin 2) ℂ) (h_next : ℂ)
      (u_next b : EuclideanSpace ℂ (Fin 3)),
      IsUnit Ω ∧
      A.IsHermitian ∧
      Uᴴ * U ≠ 1 ∧
      h_next ≠ 0 ∧
      ‖Ω.toEuclideanLin u_next‖ = 1 ∧
      IsRandArnoldiDecomp Ω A U H h_next u_next ∧
      b ≠ 0 ∧
      Ω.toEuclideanLin b ≠ 0 ∧
      U *ᵥ Pi.single ⟨0, by decide⟩ 1 = ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp ∧
      let c : Fin 2 → ℂ := star h_next • Pi.single ⟨1, by decide⟩ 1
      let H_hat := correctedKrylovMatrix U H u_next c
      H_hat ≠ H ∧
      Qᴴ * Q = 1 ∧
      Q *ᵥ Pi.single ⟨0, by decide⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp ∧
      LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin ∧
      correctedRandMatFunApprox Set.univ Complex.exp Ω U H_hat b ≠ 0 ∧
      correctedRandMatFunApprox Set.univ Complex.exp Ω U H_hat b =
        arnoldiMatFunApprox Set.univ Complex.exp A Q b := by
  let Ω : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, -1, -1], ![0, 1, 0], ![0, 0, 1]]
  let Ω_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]]
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 1, 0], ![1, -1, 1], ![0, 1, 0]]
  let U : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of ![![1, 1], ![0, 1], ![0, 0]]
  let Q : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-1, 0], ![1, 0]]
  let u_next : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  let b : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hΩ_unit : IsUnit Ω := IsUnit.of_mul_eq_one Ω_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, Ω_inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  have hU_not_orth : Uᴴ * U ≠ 1 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [U, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hOU : Ω * U = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, U, Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ_orth : Qᴴ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hU_orth : IsSketchedOrthonormal Ω U := by
    rw [isSketchedOrthonormal_iff, hOU, hQ_orth]
  have hΩ_next : Ω.toEuclideanLin u_next = WithLp.toLp 2 ![0, 0, 1] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Ω, u_next, Matrix.toLpLin_apply]
  have hu_orth : (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 := by
    rw [hOU, hΩ_next]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Q, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hu_norm : ‖Ω.toEuclideanLin u_next‖ = 1 := by
    rw [hΩ_next]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℂ (Fin 3))]
  have hH_hess : H.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hAU : A * U = U * H + Matrix.of fun i (j : Fin 2) ↦
      if (j : ℕ) + 1 = 2 then (1 : ℂ) * u_next.ofLp i else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, H, u_next, Matrix.mul_apply, Fin.sum_univ_three]
  have hRA : IsRandArnoldiDecomp Ω A U H 1 u_next :=
    (isRandArnoldiDecomp_iff).mpr ⟨hU_orth, hu_orth, Or.inr hu_norm, hH_hess, hAU⟩
  have hΩb : Ω.toEuclideanLin b = b := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Ω, b, Matrix.toLpLin_apply]
  have hb_norm : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [b]
    nlinarith [norm_nonneg b]
  have hb_ne : b ≠ 0 := by
    intro h0
    have hnorm0 : ‖b‖ = 0 := by rw [h0, norm_zero]
    linarith [hb_norm]
  have hbΩ_ne : Ω.toEuclideanLin b ≠ 0 := by
    rw [hΩb]
    exact hb_ne
  have hU0 : U *ᵥ Pi.single ⟨0, by decide⟩ 1 =
      ((‖Ω.toEuclideanLin b‖ : ℝ) : ℂ)⁻¹ • b.ofLp := by
    rw [hΩb, hb_norm]
    ext i
    fin_cases i <;> simp [U, b]
  have hQ0 : Q *ᵥ Pi.single ⟨0, by decide⟩ 1 = ((‖b‖ : ℝ) : ℂ)⁻¹ • b.ofLp := by
    rw [hb_norm]
    ext i
    fin_cases i <;> simp [Q, b]
  have h_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let R_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![0, 1]]
    have hUR : U = Q * R := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Q, R, Matrix.mul_apply, Fin.sum_univ_two]
    have hQR : Q = U * R_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Q, R_inv, Matrix.mul_apply, Fin.sum_univ_two]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨R_inv.toEuclideanLin x, ?_⟩
      rw [hQR, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    · rintro _ ⟨x, rfl⟩
      refine ⟨R.toEuclideanLin x, ?_⟩
      rw [hUR, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  let c : Fin 2 → ℂ := star (1 : ℂ) • Pi.single ⟨1, by decide⟩ 1
  let H_hat := correctedKrylovMatrix U H u_next c
  have hH_ne : H_hat ≠ H := by
    have hU_inj : Function.Injective U.mulVec := hRA.mulVec_injective
    have hUu : Uᴴ *ᵥ u_next.ofLp = ![1, 1] := by
      ext i
      fin_cases i <;> simp [U, u_next, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hUGram : Uᴴ * U = Matrix.of ![![1, 1], ![1, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    have hUGram_inv : (Uᴴ * U)⁻¹ = Matrix.of ![![2, -1], ![-1, 1]] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hUGram]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hcorr : (similarityCorrectionVec U u_next).ofLp = ![1, 0] := by
      rw [similarityCorrectionVec_eq_normal hU_inj, ← Matrix.mulVec_mulVec, hUu, hUGram_inv]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
    dsimp only [H_hat] at h01
    rw [correctedKrylovMatrix_def, Matrix.add_apply, Matrix.vecMulVec_apply, hcorr] at h01
    simp [H, c] at h01
  have h_eq : correctedRandMatFunApprox Set.univ Complex.exp Ω U H_hat b =
      arnoldiMatFunApprox Set.univ Complex.exp A Q b :=
    hRA.correctedRandMatFunApprox_eq_arnoldiMatFunApprox isOpen_univ (Set.subset_univ _)
      Complex.differentiable_exp.differentiableOn hbΩ_ne hU0 hQ_orth hQ0 h_range
  have h_ne_zero : correctedRandMatFunApprox Set.univ Complex.exp Ω U H_hat b ≠ 0 := by
    rw [h_eq, arnoldiMatFunApprox_def, hb_norm]
    intro h0
    have hQ_inj : Function.Injective Q.toEuclideanLin := fun x y hxy ↦ by
      have h1 := congrArg Qᴴ.toEuclideanLin hxy
      simpa only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        hQ_orth, Matrix.toLpLin_one, LinearMap.id_apply] using h1
    have hvec0 : (matFun Set.univ Complex.exp (Qᴴ * A * Q)).toEuclideanLin
        (((1 : ℝ) : ℂ) • EuclideanSpace.single ⟨0, by decide⟩ 1) = 0 :=
      hQ_inj (h0.trans (map_zero Q.toEuclideanLin).symm)
    let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Qᴴ * A * Q)
    have hdiff_neg : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-z)) Set.univ := fun z _ ↦
      (Complex.differentiableAt_exp.comp z differentiableAt_id.neg).differentiableWithinAt
    have hmul_one : ContinuousLinearMap.holoCalc Set.univ (fun z : ℂ ↦ Complex.exp (-z)) T *
        ContinuousLinearMap.holoCalc Set.univ Complex.exp T = 1 := by
      rw [← ContinuousLinearMap.holoCalc_mul isOpen_univ (Set.subset_univ _)
        hdiff_neg Complex.differentiable_exp.differentiableOn,
        ContinuousLinearMap.holoCalc_congr isOpen_univ (Set.subset_univ _)
          (fun z _ ↦ by simp [← Complex.exp_add] :
            Set.EqOn (fun z : ℂ ↦ Complex.exp (-z) * Complex.exp z) (fun _ ↦ (1 : ℂ)) Set.univ),
        ContinuousLinearMap.holoCalc_one isOpen_univ (Set.subset_univ _)]
    have hclm0 : ContinuousLinearMap.holoCalc Set.univ Complex.exp T
        (EuclideanSpace.single ⟨0, by decide⟩ 1) = 0 := by
      dsimp only [T]
      simpa only [toEuclideanLin_matFun, Complex.ofReal_one, one_smul,
        ContinuousLinearMap.coe_coe] using hvec0
    have he0 : (EuclideanSpace.single ⟨0, by decide⟩ (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) = 0 := by
      calc (EuclideanSpace.single ⟨0, by decide⟩ (1 : ℂ) : EuclideanSpace ℂ (Fin 2))
          = (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
              (EuclideanSpace.single ⟨0, by decide⟩ 1) := rfl
        _ = (ContinuousLinearMap.holoCalc Set.univ (fun z : ℂ ↦ Complex.exp (-z)) T *
              ContinuousLinearMap.holoCalc Set.univ Complex.exp T)
              (EuclideanSpace.single ⟨0, by decide⟩ 1) := by rw [hmul_one]
        _ = ContinuousLinearMap.holoCalc Set.univ (fun z : ℂ ↦ Complex.exp (-z)) T
              (ContinuousLinearMap.holoCalc Set.univ Complex.exp T
                (EuclideanSpace.single ⟨0, by decide⟩ 1)) := rfl
        _ = 0 := by rw [hclm0, map_zero]
    have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp ⟨0, by decide⟩) he0
    simp [EuclideanSpace.single] at h00
  exact ⟨Ω, A, U, Q, H, 1, u_next, b, hΩ_unit, hA, hU_not_orth, one_ne_zero, hu_norm, hRA,
    hb_ne, hbΩ_ne, hU0, hH_ne, hQ_orth, hQ0, h_range, h_ne_zero, h_eq⟩

end SimilarityRestoringMatFun

end Papers.arxiv_2601_10248
