module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2601_00729.KernelMatrices

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multidimensional Kernel PCA (`arXiv:2601.00729`, Section 6.1)

Formalization of Multidimensional Kernel Principal Component Analysis (MKPCA) in Section 6.1
(`\label{sec:MKBM}`, `\eqref{eq:mkpca_obj}`, `\eqref{eq:mkpca_slice_trace}`,
`\eqref{eq:mkpca_eigs}`, Steps 1–4) of Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar
Reichel, and Hessah Alqahtani, *A Unified Trace-Optimization Framework for Multidimensionality
Reduction* (`arXiv:2601.00729v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **MKPCA covariance and sample Gram slices**: `mkpcaCovarianceTensor`, `sliceGramMatrix`,
   `sliceGramMatrix_posSemidef`, `tFftReal_centeredTensor`, `sliceGramMatrix_centeredTensor`,
   `isTPSD_mkpcaCovarianceTensor`, `isTSymmetric_mkpcaCovarianceTensor`.
2. **Arbitrary-Hilbert-space sample coordinate reduction**: `sampleSubspace`, `mem_sampleSubspace`,
   `finrank_sampleSubspace_le`, `sampleFeatureCoordTensor`, `tFftReal_sampleFeatureCoordTensor`,
   `sliceGramMatrix_sampleFeatureCoordTensor`,
   `sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor`.
3. **Singular-value and sample-Gram spectral identities** (`\eqref{eq:mkpca_eigs}`):
   `mkpca_eigenvalues₀_eq_sq_singularValues`, `sliceGramMatrix_eigenvalues₀_eq_sq_singularValues`,
   `mkpca_sliceGramMatrix_filter_map_eigenvalues`, `mkpca_optimal_trace_eq_sum_sq_singularValues`,
   `mkpca_optimal_trace_eq_sum_sliceGramMatrix_eigenvalues₀`, and
   `mkpca_optimal_trace_sampleFeatureCoordTensor_eq_centeredGramMatrix`.
4. **Eigenvector transfer, eigenspace isomorphisms, optimization, and embedding**:
   `mkpca_eigenvector_transfer`, `mkpca_eigenvector_transfer_ne_zero`,
   `mkpca_eigenvector_transfer_converse`, `mkpca_eigenspace_equiv`,
   `mkpca_eigenspace_equiv_centeredGramMatrix`, `mkpca_optimal_trace_le`,
   `exists_mkpca_optimal_trace`, `mkpcaSliceFromEigvecs`, `mkpcaEmbedding`,
   `tFftReal_mkpcaEmbedding`, and `tMul_tTranspose_mkpca_projection_slice`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. MKPCA Covariance Tensor and Sample Gram Slices (`\label{sec:MKBM}`) -/

/-- The feature-space covariance tensor `𝒜 = Ψ̄ * Ψ̄ᵀ` (`Fin p → Matrix (Fin M) (Fin M) ℝ`) for
Multidimensional Kernel PCA (`\label{sec:MKBM}`). -/
def mkpcaCovarianceTensor {M n p : ℕ} (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) :
    Fin p → Matrix (Fin M) (Fin M) ℝ :=
  tMul PsiBar (tTranspose PsiBar)

theorem mkpcaCovarianceTensor_def {M n p : ℕ} (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) :
    mkpcaCovarianceTensor PsiBar = tMul PsiBar (tTranspose PsiBar) := by
  rfl

@[simp, grind =]
theorem mkpcaCovarianceTensor_apply {M n p : ℕ} (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ)
    (k : Fin p) (r c : Fin M) :
    mkpcaCovarianceTensor PsiBar k r c = tMul PsiBar (tTranspose PsiBar) k r c := by
  rfl

/-- The `ξ`-th Fourier-domain sample Gram matrix `Ḡ_ξ = Ψ̄̂_ξᴴ Ψ̄̂_ξ ∈ ℂ^{n × n}` in MKPCA and
MKONPP (`\label{sec:MKBM}`). -/
noncomputable def sliceGramMatrix {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) : Matrix (Fin n) (Fin n) ℂ :=
  (tFftReal PsiBar ξ)ᴴ * tFftReal PsiBar ξ

theorem sliceGramMatrix_def {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) :
    sliceGramMatrix PsiBar ξ = (tFftReal PsiBar ξ)ᴴ * tFftReal PsiBar ξ := by
  rfl

@[simp, grind =]
theorem sliceGramMatrix_apply {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) (l q : Fin n) :
    sliceGramMatrix PsiBar ξ l q = ((tFftReal PsiBar ξ)ᴴ * tFftReal PsiBar ξ) l q := by
  rfl

/-- Each Fourier sample Gram matrix `sliceGramMatrix PsiBar ξ` is positive semidefinite. -/
theorem sliceGramMatrix_posSemidef {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) :
    (sliceGramMatrix PsiBar ξ).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Mode-3 centering (`centeredTensor Psi`) acts on each Fourier frontal slice by right
multiplication with `(centeringMatrix n).map Complex.ofReal`. -/
theorem tFftReal_centeredTensor {M n p : ℕ} [NeZero p]
    (Psi : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) :
    tFftReal (centeredTensor Psi) ξ =
      tFftReal Psi ξ * (centeringMatrix n).map Complex.ofReal := by
  ext r l
  simp only [tFftReal_def, tFft_entry, tComplexOfReal_apply, centeredTensor_apply,
    meanLateralSlice_apply, Matrix.mul_apply, Matrix.map_apply, centeringMatrix_apply]
  have hcol (k : Fin p) :
      ((Psi k r l - (n : ℝ)⁻¹ * ∑ s : Fin n, Psi k r s : ℝ) : ℂ) =
        ∑ s : Fin n, (Psi k r s : ℂ) *
          (((if s = l then (1 : ℝ) else 0) - (n : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hreal :
        Psi k r l - (n : ℝ)⁻¹ * ∑ s : Fin n, Psi k r s =
          ∑ s : Fin n, Psi k r s * ((if s = l then (1 : ℝ) else 0) - (n : ℝ)⁻¹) := by
      simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, mul_comm]
    rw [hreal, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
  simp_rw [hcol]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The Fourier-domain Gram slice of `centeredTensor Psi` equals the double-centered slice Gram
matrix `H * sliceGramMatrix Psi ξ * H` (`\label{sec:MKBM}`). -/
theorem sliceGramMatrix_centeredTensor {M n p : ℕ} [NeZero p]
    (Psi : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) :
    sliceGramMatrix (centeredTensor Psi) ξ =
      (centeringMatrix n).map Complex.ofReal * sliceGramMatrix Psi ξ *
        (centeringMatrix n).map Complex.ofReal := by
  have hH_herm : ((centeringMatrix n).map Complex.ofReal)ᴴ =
      (centeringMatrix n).map Complex.ofReal := by
    ext r c
    have hsym := congrFun (congrFun (centeringMatrix_isSymm n) r) c
    simp only [conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal hsym
  rw [sliceGramMatrix_def, tFftReal_centeredTensor, conjTranspose_mul, hH_herm,
    sliceGramMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The MKPCA feature-space covariance tensor `Ψ̄ * Ψ̄ᵀ` is T-PSD (`[NeZero p]`). -/
theorem isTPSD_mkpcaCovarianceTensor {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) :
    IsTPSD (mkpcaCovarianceTensor PsiBar) := by
  simpa only [mkpcaCovarianceTensor_def, tTranspose_tTranspose] using
    isTPSD_tTranspose_tMul_self (tTranspose PsiBar)

/-- The MKPCA feature-space covariance tensor `Ψ̄ * Ψ̄ᵀ` is t-symmetric (`[NeZero p]`). -/
theorem isTSymmetric_mkpcaCovarianceTensor {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) :
    IsTSymmetric (mkpcaCovarianceTensor PsiBar) :=
  (isTPSD_mkpcaCovarianceTensor PsiBar).isTSymmetric

/-! ### 2. Arbitrary-Hilbert-Space Sample Span Coordinates (`\label{sec:MKBM}`) -/

/-- The finite-dimensional subspace spanned by the sample feature vectors
`Φ (tLateralSlice X l)` (`l : Fin n`) in an arbitrary real inner product space `H`. -/
noncomputable def sampleSubspace {m n p : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun l : Fin n ↦ Φ (tLateralSlice X l))

/-- Every sample feature vector `Φ (tLateralSlice X l)` belongs to `sampleSubspace Φ X`. -/
theorem mem_sampleSubspace {m n p : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (l : Fin n) :
    Φ (tLateralSlice X l) ∈ sampleSubspace Φ X :=
  Submodule.subset_span (Set.mem_range_self l)

/-- `sampleSubspace Φ X` is finite-dimensional. -/
theorem finiteDimensional_sampleSubspace {m n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    FiniteDimensional ℝ (sampleSubspace Φ X) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The dimension of `sampleSubspace Φ X` is at most the sample count `n`. -/
theorem finrank_sampleSubspace_le {m n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (sampleSubspace Φ X) ≤ n := by
  classical
  let S : Finset H := Finset.univ.image fun l : Fin n ↦ Φ (tLateralSlice X l)
  have hS : sampleSubspace Φ X = Submodule.span ℝ (S : Set H) := by
    simp [sampleSubspace, S]
  rw [hS]
  have hle : S.card ≤ n := by
    simpa [S] using Finset.card_image_le (f := fun l : Fin n ↦ Φ (tLateralSlice X l))
      (s := Finset.univ)
  exact (finrank_span_finset_le_card S).trans hle

/-- Embed the feature vectors `Φ (tLateralSlice X l)` (`l : Fin n`) from an arbitrary (possibly
infinite-dimensional) Hilbert space `H` into coordinates with respect to an orthonormal basis of
`sampleSubspace Φ X`, placed on frontal slice `0`. -/
noncomputable def sampleFeatureCoordTensor {m n p : ℕ} [NeZero p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    Fin p → Matrix (Fin (Module.finrank ℝ (sampleSubspace Φ X))) (Fin n) ℝ :=
  have : FiniteDimensional ℝ (sampleSubspace Φ X) := finiteDimensional_sampleSubspace Φ X
  let b := stdOrthonormalBasis ℝ (sampleSubspace Φ X)
  fun k ↦ if k = 0 then
    Matrix.of fun r l ↦ inner ℝ (b r) ⟨Φ (tLateralSlice X l), mem_sampleSubspace Φ X l⟩
  else 0

/-- Every Fourier frontal slice of `sampleFeatureCoordTensor Φ X` (`p ≠ 0`) equals the complexified
feature-coordinate matrix in `stdOrthonormalBasis ℝ (sampleSubspace Φ X)`. -/
theorem tFftReal_sampleFeatureCoordTensor {m n p : ℕ} [NeZero p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ξ : Fin p) :
    have : FiniteDimensional ℝ (sampleSubspace Φ X) := finiteDimensional_sampleSubspace Φ X
    let b := stdOrthonormalBasis ℝ (sampleSubspace Φ X)
    tFftReal (sampleFeatureCoordTensor Φ X) ξ =
      Matrix.of fun r l ↦
        (inner ℝ (b r)
          (⟨Φ (tLateralSlice X l), mem_sampleSubspace Φ X l⟩ : sampleSubspace Φ X) : ℂ) := by
  have : FiniteDimensional ℝ (sampleSubspace Φ X) := finiteDimensional_sampleSubspace Φ X
  let b := stdOrthonormalBasis ℝ (sampleSubspace Φ X)
  ext r l
  simp only [tFftReal_def, tFft_entry, tComplexOfReal_apply, sampleFeatureCoordTensor,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin p)]
  · simp [ZMod.finEquiv]
  · intro k _ hk0
    simp [hk0]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin p)) hmem

/-- Every Fourier slice Gram matrix of `sampleFeatureCoordTensor Φ X` coincides with the kernel Gram
matrix `gramMatrix Φ X` via Parseval's identity on `sampleSubspace Φ X` (`\label{sec:MKBM}`). -/
theorem sliceGramMatrix_sampleFeatureCoordTensor {m n p : ℕ} [NeZero p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ξ : Fin p) :
    sliceGramMatrix (sampleFeatureCoordTensor Φ X) ξ = (gramMatrix Φ X).map Complex.ofReal := by
  have : FiniteDimensional ℝ (sampleSubspace Φ X) := finiteDimensional_sampleSubspace Φ X
  let b := stdOrthonormalBasis ℝ (sampleSubspace Φ X)
  rw [sliceGramMatrix_def, tFftReal_sampleFeatureCoordTensor]
  ext l q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
    Complex.conj_ofReal, Matrix.map_apply, gramMatrix_apply, featureKernel_apply]
  let xl : sampleSubspace Φ X := ⟨Φ (tLateralSlice X l), mem_sampleSubspace Φ X l⟩
  let xq : sampleSubspace Φ X := ⟨Φ (tLateralSlice X q), mem_sampleSubspace Φ X q⟩
  have hsum :
      (∑ r : Fin (Module.finrank ℝ (sampleSubspace Φ X)),
          (inner ℝ (b r) xl : ℂ) * (inner ℝ (b r) xq : ℂ)) =
        ((∑ r : Fin (Module.finrank ℝ (sampleSubspace Φ X)),
            inner ℝ xl (b r) * inner ℝ (b r) xq : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_comm (b r) xl, Complex.ofReal_mul]
  rw [hsum, b.sum_inner_mul_inner]
  rfl

/-- Centered sample-subspace feature coordinates induce `centeredGramMatrix (gramMatrix Φ X)` on
every Fourier slice for any real inner product space `H` (`\label{sec:MKBM}`). -/
theorem sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor {m n p : ℕ} [NeZero p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ξ : Fin p) :
    sliceGramMatrix (centeredTensor (sampleFeatureCoordTensor Φ X)) ξ =
      (centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal := by
  rw [sliceGramMatrix_centeredTensor, sliceGramMatrix_sampleFeatureCoordTensor,
    centeredGramMatrix_def]
  ext l q
  simp [Matrix.mul_apply]

/-! ### 3. Singular Values and Sample-Gram Spectral Identities (`\eqref{eq:mkpca_eigs}`) -/

/-- The `j`-th largest eigenvalue of the `ξ`-th MKPCA covariance slice `Â_ξ = Ψ̄̂_ξ Ψ̄̂_ξᴴ` equals
the square of the `j`-th singular value of `Ψ̄̂_ξ` (`\eqref{eq:mkpca_eigs}`). -/
theorem mkpca_eigenvalues₀_eq_sq_singularValues {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) (j : Fin (Fintype.card (Fin M))) :
    (isTSymmetric_iff_tFftReal_isHermitian.mp
        (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀ j =
      (tFftReal PsiBar ξ).toEuclideanLin.singularValues j.1 ^ 2 := by
  set P := tFftReal PsiBar ξ
  set T := P.toEuclideanLin
  have hA : tFftReal (mkpcaCovarianceTensor PsiBar) ξ = P * Pᴴ := by
    rw [mkpcaCovarianceTensor_def, tFftReal_tMul, tFftReal_tTranspose]
  have hT_eq : (P * Pᴴ).toEuclideanLin = T ∘ₗ LinearMap.adjoint T := by
    change Matrix.toLpLin 2 2 (P * Pᴴ) = T ∘ₗ LinearMap.adjoint T
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hAh := isTSymmetric_iff_tFftReal_isHermitian.mp
    (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ
  have hAh' : (P * Pᴴ).IsHermitian := by rw [← hA]; exact hAh
  rw [eigenvalues₀_congr hAh hAh' hA]
  dsimp only [Matrix.IsHermitian.eigenvalues₀]
  rw [LinearMap.IsSymmetric.eigenvalues_congr hT_eq
    (isSymmetric_toEuclideanLin_iff.mpr hAh') T.isSymmetric_self_comp_adjoint
    finrank_euclideanSpace]
  rw [LinearMap.IsSymmetric.eigenvalues_cast T.isSymmetric_self_comp_adjoint
    (finrank_euclideanSpace : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = Fintype.card (Fin M))
    finrank_euclideanSpace_fin (Fintype.card_fin M) j]
  exact (T.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    finrank_euclideanSpace_fin (Fin.cast (Fintype.card_fin M) j).isLt).symm

/-- The `j`-th largest eigenvalue of the `ξ`-th MKPCA sample Gram slice `Ḡ_ξ = Ψ̄̂_ξᴴ Ψ̄̂_ξ` equals
the square of the `j`-th singular value of `Ψ̄̂_ξ` (`\eqref{eq:mkpca_eigs}`). -/
theorem sliceGramMatrix_eigenvalues₀_eq_sq_singularValues {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) (j : Fin (Fintype.card (Fin n))) :
    (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian.eigenvalues₀ j =
      (tFftReal PsiBar ξ).toEuclideanLin.singularValues j.1 ^ 2 := by
  set P := tFftReal PsiBar ξ
  set T := P.toEuclideanLin
  have hT_eq : (Pᴴ * P).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    change Matrix.toLpLin 2 2 (Pᴴ * P) = LinearMap.adjoint T ∘ₗ T
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hGh := (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian
  have hGh' : (Pᴴ * P).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self P
  rw [eigenvalues₀_congr hGh hGh' (sliceGramMatrix_def PsiBar ξ)]
  dsimp only [Matrix.IsHermitian.eigenvalues₀]
  rw [LinearMap.IsSymmetric.eigenvalues_congr hT_eq
    (isSymmetric_toEuclideanLin_iff.mpr hGh') T.isSymmetric_adjoint_comp_self
    finrank_euclideanSpace]
  rw [LinearMap.IsSymmetric.eigenvalues_cast T.isSymmetric_adjoint_comp_self
    (finrank_euclideanSpace : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n))
    finrank_euclideanSpace_fin (Fintype.card_fin n) j]
  exact (T.sq_singularValues_of_lt finrank_euclideanSpace_fin
    (Fin.cast (Fintype.card_fin n) j).isLt).symm

/-- The nonzero eigenvalues of `sliceGramMatrix PsiBar ξ` and `mkpcaCovarianceTensor PsiBar` at
slice `ξ` coincide as multisets (`\eqref{eq:mkpca_eigs}`). -/
theorem mkpca_sliceGramMatrix_filter_map_eigenvalues {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) :
    (Finset.univ.val.map (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian.eigenvalues).filter
        (· ≠ 0) =
      (Finset.univ.val.map
        (Matrix.isHermitian_mul_conjTranspose_self (tFftReal PsiBar ξ)).eigenvalues).filter
        (· ≠ 0) := by
  have aux : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ} (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian),
      M₁ = M₂ → h1.eigenvalues = h2.eigenvalues := by
    rintro M₁ _ h1 h2 rfl
    rfl
  rw [aux (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian
    (Matrix.isHermitian_conjTranspose_mul_self _) (sliceGramMatrix_def PsiBar ξ)]
  exact Matrix.filter_map_eigenvalues_conjTranspose_mul_self _

/-- Singular-value form of the MKPCA optimal trace (`\eqref{eq:mkpca_eigs}`): when `d ≤ M`,
`(p : ℝ)⁻¹ * ∑ ξ, ∑_{j < d} λ_j(Â_ξ) = (p : ℝ)⁻¹ * ∑ ξ, ∑_{j < d} σ_j(Ψ̄̂_ξ)^2`. -/
theorem mkpca_optimal_trace_eq_sum_sq_singularValues {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (hd : d ≤ M) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin M).symm j) =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.range d, (tFftReal PsiBar ξ).toEuclideanLin.singularValues j ^ 2 := by
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have h1 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin M).symm j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
          (tFftReal PsiBar ξ).toEuclideanLin.singularValues j.1 ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ mkpca_eigenvalues₀_eq_sq_singularValues PsiBar ξ _
  rw [h1]
  refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro r hr
    have hrm : r < M := lt_of_lt_of_le (Finset.mem_range.mp hr) hd
    exact ⟨⟨r, hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
  · intro j _
    rfl

/-- Sample-Gram form of the MKPCA optimal trace (`\eqref{eq:mkpca_eigs}`): when `d ≤ M` and
`d ≤ n`, the MKPCA optimal trace equals `(p : ℝ)⁻¹ * ∑ ξ, ∑_{j < d} λ_j(Ḡ_ξ)`. -/
theorem mkpca_optimal_trace_eq_sum_sliceGramMatrix_eigenvalues₀ {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (hdM : d ≤ M) (hdn : d ≤ n) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin M).symm j) =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < d),
          (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm j) := by
  rw [mkpca_optimal_trace_eq_sum_sq_singularValues PsiBar hdM]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  symm
  have h1 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < d),
          (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < d),
          (tFftReal PsiBar ξ).toEuclideanLin.singularValues j.1 ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ sliceGramMatrix_eigenvalues₀_eq_sq_singularValues PsiBar ξ _
  rw [h1]
  refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro r hr
    have hrn : r < n := lt_of_lt_of_le (Finset.mem_range.mp hr) hdn
    exact ⟨⟨r, hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
  · intro j _
    rfl

/-- Arbitrary-Hilbert-space MKPCA optimal-trace identity (`\label{sec:MKBM}`): for any real inner
product space `H`, `p ≠ 0`, and `d ≤ Module.finrank ℝ (sampleSubspace Φ X)`, the optimal MKPCA
trace of `centeredTensor (sampleFeatureCoordTensor Φ X)` equals the sum of the `d` largest
eigenvalues of `centeredGramMatrix (gramMatrix Φ X)`. -/
theorem mkpca_optimal_trace_sampleFeatureCoordTensor_eq_centeredGramMatrix {m n d p : ℕ}
    [NeZero p] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (hd : d ≤ Module.finrank ℝ (sampleSubspace Φ X)) :
    let M := Module.finrank ℝ (sampleSubspace Φ X)
    let PsiBar := centeredTensor (sampleFeatureCoordTensor Φ X)
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin M).symm j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < d),
        (PosSemidef.centeredGramMatrix (gramMatrix_posSemidef Φ X)).isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm j) := by
  dsimp only
  set PsiBar := centeredTensor (sampleFeatureCoordTensor Φ X)
  have hdn : d ≤ n := hd.trans (finrank_sampleSubspace_le Φ X)
  rw [mkpca_optimal_trace_eq_sum_sliceGramMatrix_eigenvalues₀ PsiBar hd hdn]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hslice (ξ : Fin p) :
      (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian.eigenvalues₀ =
        (PosSemidef.centeredGramMatrix (gramMatrix_posSemidef Φ X)).isHermitian.eigenvalues₀ := by
    have hHermC : ((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal).IsHermitian := by
      rw [← sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor Φ X ξ]
      exact (sliceGramMatrix_posSemidef _ ξ).isHermitian
    have hcongr := eigenvalues₀_congr
      (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian hHermC
      (sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor Φ X ξ)
    have hreal := eigenvalues₀_map_ofReal
      (PosSemidef.centeredGramMatrix (gramMatrix_posSemidef Φ X)).isHermitian hHermC
    exact hcongr.trans hreal
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

/-! ### 4. Eigenvector Transfer, Optimization, and MKPCA Embedding -/

/-- Feature-to-sample eigenvector transfer in MKPCA (`\label{sec:MKBM}`): if
`Â_ξ u = λ u` where `Â_ξ = Ψ̄̂_ξ Ψ̄̂_ξᴴ`, then `v = Ψ̄̂_ξᴴ u` satisfies `Ḡ_ξ v = λ v`. -/
theorem mkpca_eigenvector_transfer {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) (lam : ℂ) (u : Fin M → ℂ)
    (hu : tFftReal (mkpcaCovarianceTensor PsiBar) ξ *ᵥ u = lam • u) :
    sliceGramMatrix PsiBar ξ *ᵥ ((tFftReal PsiBar ξ)ᴴ *ᵥ u) =
      lam • ((tFftReal PsiBar ξ)ᴴ *ᵥ u) := by
  rw [mkpcaCovarianceTensor_def, tFftReal_tMul, tFftReal_tTranspose] at hu
  rw [sliceGramMatrix_def, ← mulVec_mulVec,
    mulVec_mulVec (M := tFftReal PsiBar ξ), hu, mulVec_smul]

/-- For nonzero `λ ≠ 0`, `mkpca_eigenvector_transfer` maps nonzero eigenvectors `u ≠ 0` of `Â_ξ`
to nonzero eigenvectors `Ψ̄̂_ξᴴ *ᵥ u ≠ 0` of `Ḡ_ξ`. -/
theorem mkpca_eigenvector_transfer_ne_zero {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0)
    {u : Fin M → ℂ} (hu : tFftReal (mkpcaCovarianceTensor PsiBar) ξ *ᵥ u = lam • u)
    (hu_ne : u ≠ 0) :
    (tFftReal PsiBar ξ)ᴴ *ᵥ u ≠ 0 := by
  intro hv0
  have h1 : tFftReal PsiBar ξ *ᵥ ((tFftReal PsiBar ξ)ᴴ *ᵥ u) = lam • u := by
    rw [mulVec_mulVec, ← tFftReal_tTranspose, ← tFftReal_tMul, ← mkpcaCovarianceTensor_def]
    exact hu
  rw [hv0, mulVec_zero] at h1
  exact hu_ne ((smul_eq_zero.mp h1.symm).resolve_left hlam)

/-- Sample-to-feature eigenvector transfer in MKPCA for nonzero eigenvalues (`\label{sec:MKBM}`):
if `λ ≠ 0` and `Ḡ_ξ v = λ v`, then `u = λ⁻¹ • (Ψ̄̂_ξ *ᵥ v)` satisfies `Â_ξ u = λ u`,
`Ψ̄̂_ξᴴ u = v`, and `v ≠ 0 → u ≠ 0`. -/
theorem mkpca_eigenvector_transfer_converse {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0)
    (v : Fin n → ℂ) (hv : sliceGramMatrix PsiBar ξ *ᵥ v = lam • v) :
    let u := lam⁻¹ • (tFftReal PsiBar ξ *ᵥ v)
    tFftReal (mkpcaCovarianceTensor PsiBar) ξ *ᵥ u = lam • u ∧
      (tFftReal PsiBar ξ)ᴴ *ᵥ u = v ∧ (v ≠ 0 → u ≠ 0) := by
  dsimp only
  set P := tFftReal PsiBar ξ
  have hA : tFftReal (mkpcaCovarianceTensor PsiBar) ξ = P * Pᴴ := by
    rw [mkpcaCovarianceTensor_def, tFftReal_tMul, tFftReal_tTranspose]
  have hback : Pᴴ *ᵥ (lam⁻¹ • (P *ᵥ v)) = v := by
    rw [mulVec_smul, mulVec_mulVec, ← sliceGramMatrix_def, hv, smul_smul, inv_mul_cancel₀ hlam,
      one_smul]
  refine ⟨?_, hback, fun hv_ne hu0 ↦ hv_ne (by rw [← hback, hu0, mulVec_zero])⟩
  rw [hA, ← mulVec_mulVec, hback, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- For every nonzero eigenvalue `λ ≠ 0`, `u ↦ Ψ̄̂_ξᴴ *ᵥ u` is a linear isomorphism between the
`λ`-eigenspaces of `Â_ξ` and `Ḡ_ξ` (`\label{sec:MKBM}`). -/
noncomputable def mkpca_eigenspace_equiv {M n p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0) :
    Module.End.eigenspace
        (tFftReal (mkpcaCovarianceTensor PsiBar) ξ).mulVecLin lam ≃ₗ[ℂ]
      Module.End.eigenspace (sliceGramMatrix PsiBar ξ).mulVecLin lam where
  toFun u :=
    ⟨(tFftReal PsiBar ξ)ᴴ *ᵥ u.1,
      Module.End.mem_eigenspace_iff.mpr (mkpca_eigenvector_transfer PsiBar ξ lam u.1
        (Module.End.mem_eigenspace_iff.mp u.2))⟩
  invFun v :=
    ⟨lam⁻¹ • (tFftReal PsiBar ξ *ᵥ v.1),
      Module.End.mem_eigenspace_iff.mpr (mkpca_eigenvector_transfer_converse PsiBar ξ hlam v.1
        (Module.End.mem_eigenspace_iff.mp v.2)).1⟩
  left_inv u := by
    ext r
    dsimp only
    have hu_orig : tFftReal (mkpcaCovarianceTensor PsiBar) ξ *ᵥ u.1 = lam • u.1 :=
      Module.End.mem_eigenspace_iff.mp u.2
    have h1 : tFftReal PsiBar ξ *ᵥ ((tFftReal PsiBar ξ)ᴴ *ᵥ u.1) = lam • u.1 := by
      rw [mulVec_mulVec, ← tFftReal_tTranspose, ← tFftReal_tMul, ← mkpcaCovarianceTensor_def]
      exact hu_orig
    rw [h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hlam, one_mul]
  right_inv v := by
    ext l
    have h2 := (mkpca_eigenvector_transfer_converse PsiBar ξ hlam v.1
      (Module.End.mem_eigenspace_iff.mp v.2)).2.1
    exact congrFun h2 l
  map_add' u₁ u₂ := by
    ext l
    simp [mulVec_add]
  map_smul' c u := by
    ext l
    simp [mulVec_smul]

/-- For every nonzero eigenvalue `λ ≠ 0` and any real inner product space `H`,
`mkpca_eigenspace_equiv` gives a linear isomorphism between the `λ`-eigenspace of the
sample-subspace MKPCA covariance slice and the `λ`-eigenspace of the double-centered kernel Gram
matrix `centeredGramMatrix (gramMatrix Φ X)` (`\label{sec:MKBM}`). -/
noncomputable def mkpca_eigenspace_equiv_centeredGramMatrix {m n p : ℕ} [NeZero p]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (ξ : Fin p) {lam : ℂ} (hlam : lam ≠ 0) :
    Module.End.eigenspace
        (tFftReal (mkpcaCovarianceTensor (centeredTensor (sampleFeatureCoordTensor Φ X)))
          ξ).mulVecLin lam ≃ₗ[ℂ]
      Module.End.eigenspace ((centeredGramMatrix (gramMatrix Φ X)).map Complex.ofReal).mulVecLin
        lam :=
  (mkpca_eigenspace_equiv (centeredTensor (sampleFeatureCoordTensor Φ X)) ξ hlam).trans
    (LinearEquiv.ofEq _ _ (by rw [sliceGramMatrix_centeredTensor_sampleFeatureCoordTensor]))

/-- **Upper bound in Multidimensional Kernel PCA** (`\label{sec:MKBM}`, `\eqref{eq:mkpca_obj}`):
for any `V : Fin p → Matrix (Fin M) (Fin d) ℝ` with `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`,
the MKPCA objective `tFTrace (tMul (tMul (tTranspose V) (mkpcaCovarianceTensor PsiBar)) V)` is
bounded above by the slicewise average of the sum of the `d` largest eigenvalues of the Fourier
slices of `mkpcaCovarianceTensor PsiBar`. -/
theorem mkpca_optimal_trace_le {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) {V : Fin p → Matrix (Fin M) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    tFTrace (tMul (tMul (tTranspose V) (mkpcaCovarianceTensor PsiBar)) V) ≤
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp
            (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin M).symm j) :=
  max_tFTrace_stiefel_le_of_isTSymmetric (isTSymmetric_mkpcaCovarianceTensor PsiBar) hV

/-- **Attainment in Multidimensional Kernel PCA** (`\label{sec:MKBM}`, `\eqref{eq:mkpca_obj}`):
when `d ≤ M` and `p ≠ 0`, there exists `V : Fin p → Matrix (Fin M) (Fin d) ℝ` with
`tMul (tTranspose V) V = tIdentity (Fin d) p ℝ` attaining the MKPCA upper bound. -/
theorem exists_mkpca_optimal_trace {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (hd : d ≤ M) :
    ∃ V : Fin p → Matrix (Fin M) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) (mkpcaCovarianceTensor PsiBar)) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp
              (isTSymmetric_mkpcaCovarianceTensor PsiBar) ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin M).symm j) :=
  exists_max_tFTrace_stiefel_of_isTSymmetric (isTSymmetric_mkpcaCovarianceTensor PsiBar) hd

/-- Form the `ξ`-th Fourier frontal slice `Ŷ_ξ` of the MKPCA mapped data tensor from `d` row
vectors `v ξ j : Fin n → ℂ` (Section 6.1, Steps 3–4). -/
def mkpcaSliceFromEigvecs {d n p : ℕ} (v : Fin p → Fin d → Fin n → ℂ)
    (ξ : Fin p) : Matrix (Fin d) (Fin n) ℂ :=
  Matrix.of fun j l ↦ v ξ j l

/-- Recover the real spatial MKPCA embedding tensor `𝒴 = ifft(Ŷ, [], 3)` from the Fourier-domain
coordinate slices `mkpcaSliceFromEigvecs v` (Section 6.1, Step 4). -/
noncomputable def mkpcaEmbedding {d n p : ℕ} [NeZero p] (v : Fin p → Fin d → Fin n → ℂ) :
    Fin p → Matrix (Fin d) (Fin n) ℝ :=
  tIfftReal (mkpcaSliceFromEigvecs v)

/-- When the slice eigenvectors satisfy conjugate symmetry `star (v ξ j l) = v (-ξ) j l`, the
`ξ`-th Fourier slice of `mkpcaEmbedding v` recovers `mkpcaSliceFromEigvecs v ξ`. -/
theorem tFftReal_mkpcaEmbedding {d n p : ℕ} [NeZero p]
    {v : Fin p → Fin d → Fin n → ℂ} (hconj : ∀ ξ j l, star (v ξ j l) = v (-ξ) j l)
    (ξ : Fin p) :
    tFftReal (mkpcaEmbedding v) ξ = mkpcaSliceFromEigvecs v ξ := by
  have hcs : IsConjSymmFreq (mkpcaSliceFromEigvecs v) := fun r ↦ by
    ext j l
    exact (hconj r j l).symm
  exact congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ

/-- Projection correspondence in MKPCA (`\label{sec:MKBM}`): if each column `j` of `V̂_ξ` is a
scaled feature eigenvector `s ξ j • (Ψ̄̂_ξ *ᵥ v ξ j)` associated with sample eigenvector
`Ḡ_ξ *ᵥ v ξ j = (lam ξ j : ℂ) • v ξ j`, then the `(j, l)` entry of the projected slice
`(V^T * Ψ̄)̂_ξ` equals `star (s ξ j) * (lam ξ j : ℂ) * star (v ξ j l)`. -/
theorem tMul_tTranspose_mkpca_projection_slice {M n d p : ℕ} [NeZero p]
    (PsiBar : Fin p → Matrix (Fin M) (Fin n) ℝ) (V : Fin p → Matrix (Fin M) (Fin d) ℝ)
    (v : Fin p → Fin d → Fin n → ℂ) (s : Fin p → Fin d → ℂ) (lam : Fin p → Fin d → ℝ)
    (ξ : Fin p) (j : Fin d) (l : Fin n)
    (hVcol : (tFftReal V ξ).col j = s ξ j • (tFftReal PsiBar ξ *ᵥ v ξ j))
    (hv : sliceGramMatrix PsiBar ξ *ᵥ v ξ j = ((lam ξ j : ℝ) : ℂ) • v ξ j) :
    tFftReal (tMul (tTranspose V) PsiBar) ξ j l =
      star (s ξ j) * ((lam ξ j : ℝ) : ℂ) * star (v ξ j l) := by
  rw [tFftReal_tMul, tFftReal_tTranspose]
  set P := tFftReal PsiBar ξ
  have hcol : ∀ r : Fin M, tFftReal V ξ r j = s ξ j * (P *ᵥ v ξ j) r :=
    fun r ↦ congrFun hVcol r
  simp only [Matrix.mul_apply, conjTranspose_apply, hcol, star_mul']
  have hterm (r : Fin M) :
      star (s ξ j) * star ((P *ᵥ v ξ j) r) * P r l =
        star (s ξ j) * ∑ q : Fin n, star (v ξ j q) * (star (P r q) * P r l) := by
    have hdot : (P *ᵥ v ξ j) r = ∑ q : Fin n, P r q * v ξ j q := by
      simp only [mulVec, dotProduct]
    rw [hdot, star_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul']
    ring
  have hcalc :
      (∑ r : Fin M, star (s ξ j) * star ((P *ᵥ v ξ j) r) * P r l) =
        star (s ξ j) * ∑ q : Fin n, star (v ξ j q) * sliceGramMatrix PsiBar ξ q l := by
    calc
      (∑ r : Fin M, star (s ξ j) * star ((P *ᵥ v ξ j) r) * P r l)
        = ∑ r : Fin M,
            star (s ξ j) * ∑ q : Fin n, star (v ξ j q) * (star (P r q) * P r l) :=
            Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = star (s ξ j) *
            ∑ r : Fin M, ∑ q : Fin n, star (v ξ j q) * (star (P r q) * P r l) := by
            rw [← Finset.mul_sum]
      _ = star (s ξ j) *
            ∑ q : Fin n, ∑ r : Fin M, star (v ξ j q) * (star (P r q) * P r l) := by
            rw [Finset.sum_comm]
      _ = star (s ξ j) * ∑ q : Fin n, star (v ξ j q) * sliceGramMatrix PsiBar ξ q l := by
            congr 1
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← Finset.mul_sum, sliceGramMatrix_apply, Matrix.mul_apply]
            simp only [P, conjTranspose_apply]
  rw [hcalc]
  have hHerm : (sliceGramMatrix PsiBar ξ).IsHermitian :=
    (sliceGramMatrix_posSemidef PsiBar ξ).isHermitian
  have hstar :
      (∑ q : Fin n, star (v ξ j q) * sliceGramMatrix PsiBar ξ q l) =
        star ((sliceGramMatrix PsiBar ξ *ᵥ v ξ j) l) := by
    simp only [mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hql : sliceGramMatrix PsiBar ξ q l = star (sliceGramMatrix PsiBar ξ l q) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun hHerm.eq q) l).symm
    rw [hql, mul_comm]
  rw [hstar, hv]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  ring

end Papers.arxiv_2601_00729
