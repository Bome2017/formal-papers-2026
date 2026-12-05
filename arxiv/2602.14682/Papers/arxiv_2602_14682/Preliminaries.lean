module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Farnia, Mohammad Jalali, Azim
   Ospanov, "Exposing Diversity Bias in Deep Generative Models: Statistical Origins and
   Correction of Diversity Error", arXiv:2602.14682 (v1), https://arxiv.org/abs/2602.14682v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.IsNormalizedPDKernel.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Preliminaries on Normalized Kernels, Vendi Scores, and RKE Scores

Formalizes Section 4 of Farnia, Jalali, and Ospanov (`arXiv:2602.14682v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): normalized PSD kernels and Gram matrices,
feature maps and empirical/population kernel covariances, Vendi scores, order-2 RKE scores, and
the Gaussian RBF infinite-dimensional RKHS witness.
-/

namespace Papers.arxiv_2602_14682

open scoped Matrix Matrix.IsNormalizedPDKernel Matrix.Norms.Elementwise RealInnerProductSpace

public section

/-! ### Normalized Positive Semidefinite Kernels and Gram Matrices -/

/-- A symmetric kernel `k : X → X → ℝ` with unit diagonal and PSD finite sample Gram matrices. -/
abbrev IsNormalizedPDKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  Matrix.IsNormalizedPDKernel k

/-- The `n × n` sample Gram matrix `K_{ij} = k(x_i, x_j)`. -/
abbrev sampleGramMatrix {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.sampleGramMatrix k x

/-- Defining formula for `sampleGramMatrix`. -/
theorem sampleGramMatrix_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    sampleGramMatrix k x = Matrix.of fun i j => k (x i) (x j) := rfl

/-- Entrywise evaluation of `sampleGramMatrix`. -/
theorem sampleGramMatrix_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X)
    (i j : Fin n) : sampleGramMatrix k x i j = k (x i) (x j) := rfl

/-- The normalized kernel matrix `n⁻¹ • K`. -/
noncomputable abbrev normalizedKernelMatrix {X : Type*} (k : X → X → ℝ) {n : ℕ}
    (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ := Matrix.normalizedKernelMatrix k x

/-- Defining formula for `normalizedKernelMatrix`. -/
theorem normalizedKernelMatrix_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    normalizedKernelMatrix k x = ((n : ℝ)⁻¹) • sampleGramMatrix k x := by
  simpa [Fintype.card_fin] using Matrix.normalizedKernelMatrix_def k x

/-- Entrywise evaluation of `normalizedKernelMatrix`. -/
theorem normalizedKernelMatrix_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X)
    (i j : Fin n) : normalizedKernelMatrix k x i j = (n : ℝ)⁻¹ * k (x i) (x j) := by
  simp only [Matrix.normalizedKernelMatrix_apply, Fintype.card_fin]

/-- The sample Gram matrix of a normalized PSD kernel is positive semidefinite. -/
theorem sampleGramMatrix_posSemidef {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (x : Fin n → X) : (sampleGramMatrix k x).PosSemidef :=
  Matrix.sampleGramMatrix_posSemidef hk x

/-- The sample Gram matrix of a normalized PSD kernel is Hermitian. -/
theorem sampleGramMatrix_isHermitian {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (x : Fin n → X) : (sampleGramMatrix k x).IsHermitian :=
  Matrix.sampleGramMatrix_isHermitian hk x

/-- For a normalized kernel, `(sampleGramMatrix k x).trace = n`. -/
theorem trace_sampleGramMatrix {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (x : Fin n → X) : (sampleGramMatrix k x).trace = n := by
  simpa [Fintype.card_fin] using Matrix.trace_sampleGramMatrix hk x

/-- The normalized kernel matrix `n⁻¹ • K` is positive semidefinite. -/
theorem normalizedKernelMatrix_posSemidef {X : Type*} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {n : ℕ} (x : Fin n → X) :
    (normalizedKernelMatrix k x).PosSemidef :=
  Matrix.normalizedKernelMatrix_posSemidef hk x

/-- The normalized kernel matrix `n⁻¹ • K` is Hermitian. -/
theorem normalizedKernelMatrix_isHermitian {X : Type*} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {n : ℕ} (x : Fin n → X) :
    (normalizedKernelMatrix k x).IsHermitian :=
  Matrix.normalizedKernelMatrix_isHermitian hk x

/-- For `1 ≤ n`, `(normalizedKernelMatrix k x).trace = 1`. -/
theorem trace_normalizedKernelMatrix {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : (normalizedKernelMatrix k x).trace = 1 :=
  Matrix.trace_normalizedKernelMatrix hk (by simpa [Fintype.card_fin] using hn) x

/-- The trace of the normalized kernel matrix is always at most `1`. -/
theorem trace_normalizedKernelMatrix_le_one {X : Type*} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {n : ℕ} (x : Fin n → X) :
    (normalizedKernelMatrix k x).trace ≤ 1 :=
  Matrix.trace_normalizedKernelMatrix_le_one hk x

/-- All eigenvalues of the normalized kernel matrix are nonnegative. -/
theorem normalizedKernelMatrix_eigenvalues_nonneg {X : Type*} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {n : ℕ} (x : Fin n → X) (i : Fin n) :
    0 ≤ (normalizedKernelMatrix_posSemidef hk x).1.eigenvalues i :=
  Matrix.normalizedKernelMatrix_eigenvalues_nonneg hk x i

/-- For `1 ≤ n`, the eigenvalues of the normalized kernel matrix sum to `1`. -/
theorem sum_normalizedKernelMatrix_eigenvalues {X : Type*} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    ∑ i, (normalizedKernelMatrix_posSemidef hk x).1.eigenvalues i = 1 :=
  Matrix.sum_normalizedKernelMatrix_eigenvalues hk (by simpa [Fintype.card_fin] using hn) x

/-- Every entry of a normalized PSD kernel satisfies `k(a, b)^2 ≤ 1`. -/
theorem sq_kernel_le_one {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (a b : X) :
    k a b ^ 2 ≤ 1 :=
  Matrix.sq_kernel_le_one hk a b

/-- Every entry of a normalized PSD kernel satisfies `|k(a, b)| ≤ 1`. -/
theorem abs_kernel_le_one {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (a b : X) :
    |k a b| ≤ 1 :=
  Matrix.abs_kernel_le_one hk a b

/-! ### Feature-Map Representation and Empirical Kernel Covariance -/

/-- Pullback of a normalized PSD kernel along any map `f : Y → X`. -/
theorem IsNormalizedPDKernel.comp {X Y : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    (f : Y → X) : IsNormalizedPDKernel (fun a b => k (f a) (f b)) :=
  Matrix.IsNormalizedPDKernel.comp hk f

/-- A map `φ : X → H` into a (possibly infinite-dimensional) real inner product space `H` is a
feature map for `k` when `k x y = ⟪φ x, φ y⟫` (`4_prelim.tex` Eq. `eq:kernel_feature_map`). -/
abbrev HasFeatureMap {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : X → X → ℝ) (φ : X → H) : Prop := Matrix.HasFeatureMap k φ

/-- Defining equation for `HasFeatureMap`. -/
theorem hasFeatureMap_def {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : X → X → ℝ) (φ : X → H) : HasFeatureMap k φ = (∀ x y, k x y = ⟪φ x, φ y⟫) := rfl

/-- Characterization of `HasFeatureMap`. -/
theorem hasFeatureMap_iff {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : X → X → ℝ} {φ : X → H} : HasFeatureMap k φ ↔ (∀ x y, k x y = ⟪φ x, φ y⟫) := Iff.rfl

/-- Any kernel admitting a unit-norm feature map into a real inner product space `H` is a
normalized positive semidefinite kernel. -/
theorem isNormalizedPDKernel_of_hasFeatureMap {X H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : X → X → ℝ} {φ : X → H} (hφ : HasFeatureMap k φ)
    (hnorm : ∀ x, ‖φ x‖ = 1) : IsNormalizedPDKernel k :=
  Matrix.isNormalizedPDKernel_of_hasFeatureMap hφ hnorm

/-- Local Euclidean feature map on `Fin n` extracted from the rows of the Hermitian square root
`cfc Real.sqrt K` of a positive semidefinite matrix `K`. -/
noncomputable abbrev gramSqrtFeature {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.gramSqrtFeature K i

/-- Defining formula for `gramSqrtFeature`. -/
theorem gramSqrtFeature_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    gramSqrtFeature K i = WithLp.toLp 2 (fun r => cfc Real.sqrt K i r) := rfl

/-- For any positive semidefinite matrix `K`, the row vectors `gramSqrtFeature K` satisfy
`⟪gramSqrtFeature K i, gramSqrtFeature K j⟫ = K i j`. -/
theorem inner_gramSqrtFeature {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (i j : Fin n) : ⟪gramSqrtFeature K i, gramSqrtFeature K j⟫ = K i j :=
  Matrix.inner_gramSqrtFeature hK i j

/-- Every positive semidefinite matrix `K` on `Fin n` admits `gramSqrtFeature K` as an exact
Euclidean feature map for `(i, j) ↦ K i j`. -/
theorem hasFeatureMap_gramSqrtFeature {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    HasFeatureMap (fun i j : Fin n => K i j) (gramSqrtFeature K) :=
  Matrix.hasFeatureMap_gramSqrtFeature hK

/-- The `n × d` feature matrix `Φ` with rows `φ(x_i)ᵀ`. -/
abbrev featureMatrix {X : Type*} {d n : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) : Matrix (Fin n) (Fin d) ℝ := Matrix.featureMatrix φ x

/-- Defining formula for `featureMatrix`. -/
theorem featureMatrix_def {X : Type*} {d n : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) : featureMatrix φ x = Matrix.of fun i j => φ (x i) j := rfl

/-- Entrywise evaluation of `featureMatrix`. -/
theorem featureMatrix_apply {X : Type*} {d n : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (i : Fin n) (j : Fin d) : featureMatrix φ x i j = φ (x i) j := rfl

/-- The `d × d` empirical kernel covariance matrix `Ĉ_X = n⁻¹ • (Φᵀ * Φ)`. -/
noncomputable abbrev empiricalKernelCovariance {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.empiricalKernelCovariance φ x

/-- Defining formula for `empiricalKernelCovariance`. -/
theorem empiricalKernelCovariance_def {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) :
    empiricalKernelCovariance φ x = ((n : ℝ)⁻¹) • ((featureMatrix φ x)ᵀ * featureMatrix φ x) := by
  simpa [Fintype.card_fin] using Matrix.empiricalKernelCovariance_def φ x

/-- Entrywise evaluation of `empiricalKernelCovariance`. -/
theorem empiricalKernelCovariance_apply {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) (r c : Fin d) :
    empiricalKernelCovariance φ x r c = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (x i) r * φ (x i) c := by
  simp only [Matrix.empiricalKernelCovariance_apply, Fintype.card_fin]

/-- Every feature vector of a normalized kernel has squared norm `1`. -/
theorem norm_feature_sq_eq_one {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → H} (hφ : HasFeatureMap k φ)
    (x : X) : ‖φ x‖ ^ 2 = 1 :=
  Matrix.norm_feature_sq_eq_one hk hφ x

/-- Every feature vector of a normalized kernel has norm `1`. -/
theorem norm_feature_eq_one {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → H} (hφ : HasFeatureMap k φ)
    (x : X) : ‖φ x‖ = 1 :=
  Matrix.norm_feature_eq_one hk hφ x

/-- The sample Gram matrix factors as `K = Φ * Φᵀ`. -/
theorem sampleGramMatrix_eq_mul_transpose {X : Type*} {d n : ℕ} {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ) (x : Fin n → X) :
    sampleGramMatrix k x = featureMatrix φ x * (featureMatrix φ x)ᵀ :=
  Matrix.sampleGramMatrix_eq_mul_transpose hφ x

/-- The normalized kernel matrix factors as `n⁻¹ • (Φ * Φᵀ)`. -/
theorem normalizedKernelMatrix_eq_mul_transpose {X : Type*} {d n : ℕ} {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ) (x : Fin n → X) :
    normalizedKernelMatrix k x = ((n : ℝ)⁻¹) • (featureMatrix φ x * (featureMatrix φ x)ᵀ) := by
  simpa [Fintype.card_fin] using Matrix.normalizedKernelMatrix_eq_mul_transpose hφ x

/-- The empirical kernel covariance equals `n⁻¹ • ∑ i, vecMulVec (φ (x i)) (φ (x i))`. -/
theorem empiricalKernelCovariance_eq_avg_vecMulVec {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) :
    empiricalKernelCovariance φ x =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, Matrix.vecMulVec (φ (x i)) (φ (x i)) := by
  simpa [Fintype.card_fin] using Matrix.empiricalKernelCovariance_eq_avg_vecMulVec φ x

/-- The empirical kernel covariance matrix is positive semidefinite. -/
theorem empiricalKernelCovariance_posSemidef {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) :
    (empiricalKernelCovariance φ x).PosSemidef :=
  Matrix.empiricalKernelCovariance_posSemidef φ x

/-- The empirical kernel covariance matrix is Hermitian. -/
theorem empiricalKernelCovariance_isHermitian {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) :
    (empiricalKernelCovariance φ x).IsHermitian :=
  Matrix.empiricalKernelCovariance_isHermitian φ x

/-- For a normalized kernel and `1 ≤ n`, `(empiricalKernelCovariance φ x).trace = 1`. -/
theorem trace_empiricalKernelCovariance {X : Type*} {d n : ℕ} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ)
    (hn : 1 ≤ n) (x : Fin n → X) : (empiricalKernelCovariance φ x).trace = 1 :=
  Matrix.trace_empiricalKernelCovariance hk hφ (by simpa [Fintype.card_fin] using hn) x

/-- For any rectangular matrix `A`, `Aᴴ * A` and `A * Aᴴ` have identical von Neumann entropy. -/
theorem vonNeumannEntropy_conjTranspose_mul_self_eq {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    (Aᴴ * A).vonNeumannEntropy = (A * Aᴴ).vonNeumannEntropy :=
  Matrix.vonNeumannEntropy_conjTranspose_mul_self_eq A

/-- Spectral equivalence `vonNeumannEntropy (normalizedKernelMatrix k x) =
vonNeumannEntropy Ĉ_X`. -/
theorem vonNeumannEntropy_normalizedKernelMatrix_eq_empiricalKernelCovariance {X : Type*}
    {d n : ℕ} {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ)
    (x : Fin n → X) :
    (normalizedKernelMatrix k x).vonNeumannEntropy =
      (empiricalKernelCovariance φ x).vonNeumannEntropy :=
  Matrix.vonNeumannEntropy_normalizedKernelMatrix_eq_empiricalKernelCovariance hφ x

/-! ### Population Kernel Covariance Operator -/

/-- The `d × d` population kernel covariance matrix `C̃_X = 𝔼_{X ∼ P}[φ(X) φ(X)ᵀ]`. -/
noncomputable abbrev populationKernelCovariance {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.populationKernelCovariance P Xrv φ

/-- Defining formula for `populationKernelCovariance`. -/
theorem populationKernelCovariance_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) :
    populationKernelCovariance P Xrv φ =
      ∫ ω, Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω)) ∂P := rfl

/-- Bochner integrability of the rank-one feature outer product under a finite measure. -/
theorem integrable_vecMulVec_feature {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P] {Xrv : Ω → X} {d : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    MeasureTheory.Integrable (fun ω => Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) P :=
  Matrix.integrable_vecMulVec_feature hk hφ hmeas

/-- Entrywise Bochner integral representation of `populationKernelCovariance`. -/
theorem populationKernelCovariance_apply {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Xrv : Ω → X} {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)}
    (hint : MeasureTheory.Integrable (fun ω => Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) P)
    (i j : Fin d) :
    populationKernelCovariance P Xrv φ i j = ∫ ω, φ (Xrv ω) i * φ (Xrv ω) j ∂P :=
  Matrix.populationKernelCovariance_apply hint i j

/-- The population kernel covariance is PSD whenever the outer product field is integrable. -/
theorem populationKernelCovariance_posSemidef_of_integrable {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Xrv : Ω → X} {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)}
    (hint : MeasureTheory.Integrable (fun ω => Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) P) :
    (populationKernelCovariance P Xrv φ).PosSemidef :=
  Matrix.populationKernelCovariance_posSemidef_of_integrable hint

/-- Under a normalized kernel and probability measure `P`, `populationKernelCovariance` is PSD. -/
theorem populationKernelCovariance_posSemidef {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X} {d : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    (populationKernelCovariance P Xrv φ).PosSemidef :=
  Matrix.populationKernelCovariance_posSemidef hk hφ hmeas

/-- Under a normalized kernel and probability measure `P`, `populationKernelCovariance` has
unit trace. -/
theorem trace_populationKernelCovariance {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X} {d : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    (populationKernelCovariance P Xrv φ).trace = 1 :=
  Matrix.trace_populationKernelCovariance hk hφ hmeas

/-! ### Vendi Diversity Scores -/

/-- The logarithmic Vendi score `H(n⁻¹ K)` of a sample tuple `x`. -/
noncomputable abbrev sampleLogVendi {X : Type*} (k : X → X → ℝ) {n : ℕ}
    (x : Fin n → X) : ℝ := Matrix.sampleLogVendi k x

/-- Defining formula for `sampleLogVendi`. -/
theorem sampleLogVendi_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    sampleLogVendi k x = (normalizedKernelMatrix k x).vonNeumannEntropy := rfl

/-- The Vendi score `exp(H(n⁻¹ K))` of a sample tuple `x`. -/
noncomputable abbrev sampleVendi {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  Matrix.sampleVendi k x

/-- Defining formula for `sampleVendi`. -/
theorem sampleVendi_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    sampleVendi k x = Real.exp (sampleLogVendi k x) := rfl

/-- `sampleLogVendi k x = (empiricalKernelCovariance φ x).vonNeumannEntropy`. -/
theorem sampleLogVendi_eq_empiricalKernelCovariance {X : Type*} {d n : ℕ} {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ) (x : Fin n → X) :
    sampleLogVendi k x = (empiricalKernelCovariance φ x).vonNeumannEntropy :=
  Matrix.sampleLogVendi_eq_empiricalKernelCovariance hφ x

/-- `sampleVendi k x = Real.exp (empiricalKernelCovariance φ x).vonNeumannEntropy`. -/
theorem sampleVendi_eq_exp_empiricalKernelCovariance {X : Type*} {d n : ℕ} {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ) (x : Fin n → X) :
    sampleVendi k x = Real.exp (empiricalKernelCovariance φ x).vonNeumannEntropy :=
  Matrix.sampleVendi_eq_exp_empiricalKernelCovariance hφ x

/-- For a normalized PSD kernel, `0 ≤ sampleLogVendi k x`. -/
theorem sampleLogVendi_nonneg {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (x : Fin n → X) : 0 ≤ sampleLogVendi k x :=
  Matrix.sampleLogVendi_nonneg hk x

/-- For a normalized PSD kernel, `1 ≤ sampleVendi k x`. -/
theorem one_le_sampleVendi {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (x : Fin n → X) : 1 ≤ sampleVendi k x :=
  Matrix.one_le_sampleVendi hk x

/-- For `1 ≤ n`, `sampleLogVendi k x ≤ Real.log n`. -/
theorem sampleLogVendi_le_log {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : sampleLogVendi k x ≤ Real.log n := by
  simpa [Fintype.card_fin] using
    Matrix.sampleLogVendi_le_log hk (by simpa [Fintype.card_fin] using hn) x

/-- For `1 ≤ n`, `sampleVendi k x ≤ n`. -/
theorem sampleVendi_le_card {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : sampleVendi k x ≤ n := by
  simpa [Fintype.card_fin] using
    Matrix.sampleVendi_le_card hk (by simpa [Fintype.card_fin] using hn) x

/-- The population logarithmic Vendi score `H(C̃_X)`. -/
noncomputable abbrev populationLogVendi {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.populationLogVendi P Xrv φ

/-- Defining formula for `populationLogVendi`. -/
theorem populationLogVendi_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) :
    populationLogVendi P Xrv φ = (populationKernelCovariance P Xrv φ).vonNeumannEntropy := rfl

/-- The population Vendi score `exp(H(C̃_X))`. -/
noncomputable abbrev populationVendi {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.populationVendi P Xrv φ

/-- Defining formula for `populationVendi`. -/
theorem populationVendi_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) :
    populationVendi P Xrv φ = Real.exp (populationLogVendi P Xrv φ) := rfl

/-- For a normalized kernel on a probability space, `0 ≤ populationLogVendi P Xrv φ`. -/
theorem populationLogVendi_nonneg {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X} {d : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    0 ≤ populationLogVendi P Xrv φ :=
  Matrix.populationLogVendi_nonneg hk hφ hmeas

/-- For a normalized kernel on a probability space, `1 ≤ populationVendi P Xrv φ`. -/
theorem one_le_populationVendi {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X} {d : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    1 ≤ populationVendi P Xrv φ :=
  Matrix.one_le_populationVendi hk hφ hmeas

/-- For `1 ≤ d`, `populationVendi P Xrv φ ≤ d`. -/
theorem populationVendi_le_dim {Ω X : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X} {d : ℕ}
    (hd : 1 ≤ d) {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    populationVendi P Xrv φ ≤ d := by
  simpa [Fintype.card_fin] using
    Matrix.populationVendi_le_card (by simpa [Fintype.card_fin] using hd) hk hφ hmeas

/-! ### RKE Diversity Scores -/

/-- The squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} A_{ij}^2` of a real matrix `A`. -/
@[expose] def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

/-- Defining formula for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := rfl

/-- The inverse empirical RKE score `‖n⁻¹ K‖_F^2` of a sample tuple `x`. -/
noncomputable abbrev sampleInverseRKE {X : Type*} (k : X → X → ℝ) {n : ℕ}
    (x : Fin n → X) : ℝ := Matrix.sampleInverseRKE k x

/-- Defining formula for `sampleInverseRKE`. -/
theorem sampleInverseRKE_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    sampleInverseRKE k x = frobeniusNormSq (normalizedKernelMatrix k x) := rfl

/-- The empirical RKE score `‖n⁻¹ K‖_F^{-2}` of a sample tuple `x`. -/
noncomputable abbrev sampleRKE {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  Matrix.sampleRKE k x

/-- Defining formula for `sampleRKE`. -/
theorem sampleRKE_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    sampleRKE k x = (sampleInverseRKE k x)⁻¹ := rfl

/-- The population inverse RKE score `𝔼_{(X, X') ∼ P ⊗ P}[k(X, X')^2]`. -/
noncomputable abbrev populationInverseRKE {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) : ℝ :=
  Matrix.populationInverseRKE P Xrv k

/-- Defining formula for `populationInverseRKE`. -/
theorem populationInverseRKE_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) :
    populationInverseRKE P Xrv k = ∫ p, (k (Xrv p.1) (Xrv p.2)) ^ 2 ∂(P.prod P) := rfl

/-- The population RKE score `(𝔼_{(X, X') ∼ P ⊗ P}[k(X, X')^2])^{-1}`. -/
noncomputable abbrev populationRKE {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) : ℝ :=
  Matrix.populationRKE P Xrv k

/-- Defining formula for `populationRKE`. -/
theorem populationRKE_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) :
    populationRKE P Xrv k = (populationInverseRKE P Xrv k)⁻¹ := rfl

/-- `sampleInverseRKE k x = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (x i) (x j) ^ 2`. -/
theorem sampleInverseRKE_eq_avg_sq {X : Type*} (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    sampleInverseRKE k x = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (x i) (x j) ^ 2 := by
  simpa [Fintype.card_fin] using Matrix.sampleInverseRKE_eq_avg_sq k x

/-- For a normalized kernel and `1 ≤ n`, `0 < sampleInverseRKE k x`. -/
theorem sampleInverseRKE_pos {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : 0 < sampleInverseRKE k x :=
  Matrix.sampleInverseRKE_pos hk (by simpa [Fintype.card_fin] using hn) x

/-- For a normalized PSD kernel, `sampleInverseRKE k x ≤ 1`. -/
theorem sampleInverseRKE_le_one {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (x : Fin n → X) : sampleInverseRKE k x ≤ 1 :=
  Matrix.sampleInverseRKE_le_one hk x

/-- For a normalized PSD kernel and `1 ≤ n`, `1 ≤ sampleRKE k x`. -/
theorem one_le_sampleRKE {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : 1 ≤ sampleRKE k x :=
  Matrix.one_le_sampleRKE hk (by simpa [Fintype.card_fin] using hn) x

/-- For a normalized PSD kernel and `1 ≤ n`, `sampleRKE k x ≤ n`. -/
theorem sampleRKE_le_card {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : sampleRKE k x ≤ n := by
  simpa [Fintype.card_fin] using
    Matrix.sampleRKE_le_card hk (by simpa [Fintype.card_fin] using hn) x

/-- The uniform empirical measure on `Fin n`, assigning mass `n⁻¹` to each index. -/
@[expose] noncomputable def uniformFinMeasure (n : ℕ) : MeasureTheory.Measure (Fin n) :=
  (ENNReal.ofReal (n : ℝ)⁻¹) • MeasureTheory.Measure.count

/-- Defining formula for `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (n : ℕ) :
    uniformFinMeasure n = (ENNReal.ofReal (n : ℝ)⁻¹) • MeasureTheory.Measure.count := rfl

/-- For `1 ≤ n`, `uniformFinMeasure n` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.IsProbabilityMeasure (uniformFinMeasure n) where
  measure_univ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    simp only [uniformFinMeasure_def, smul_apply, MeasureTheory.Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, smul_eq_mul, ENat.toENNReal_coe]
    rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)]

/-- `sampleInverseRKE k x` equals `populationInverseRKE (uniformFinMeasure n) x k`. -/
theorem sampleInverseRKE_eq_populationInverseRKE_uniform {X : Type*} (k : X → X → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    sampleInverseRKE k x = populationInverseRKE (uniformFinMeasure n) x k := by
  simpa [uniformFinMeasure_def, Fintype.card_fin] using
    Matrix.sampleInverseRKE_eq_populationInverseRKE_uniform k
      (by simpa [Fintype.card_fin] using hn) x

/-- `sampleRKE k x` equals `populationRKE (uniformFinMeasure n) x k`. -/
theorem sampleRKE_eq_populationRKE_uniform {X : Type*} (k : X → X → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) : sampleRKE k x = populationRKE (uniformFinMeasure n) x k := by
  simpa [uniformFinMeasure_def, Fintype.card_fin] using
    Matrix.sampleRKE_eq_populationRKE_uniform k (by simpa [Fintype.card_fin] using hn) x

/-! ### Non-Vacuity Witness -/

/-- The Kronecker delta kernel on `Bool`. -/
@[expose] def boolDeltaKernel (a b : Bool) : ℝ := if a = b then 1 else 0

/-- Defining formula for `boolDeltaKernel`. -/
theorem boolDeltaKernel_def (a b : Bool) : boolDeltaKernel a b = if a = b then 1 else 0 := rfl

/-- Pointwise evaluation of `boolDeltaKernel`. -/
@[simp] theorem boolDeltaKernel_apply (a b : Bool) :
    boolDeltaKernel a b = if a = b then 1 else 0 := rfl

/-- The Kronecker delta kernel on `Bool` is a normalized positive semidefinite kernel. -/
theorem isNormalizedPDKernel_boolDeltaKernel : IsNormalizedPDKernel boolDeltaKernel :=
  Matrix.isNormalizedPDKernel_boolDelta

/-- A balanced two-element sample `(false, true)` in `Bool`. -/
@[expose] def boolTwoSample (i : Fin 2) : Bool := decide (i = 1)

/-- Defining formula for `boolTwoSample`. -/
theorem boolTwoSample_def (i : Fin 2) : boolTwoSample i = decide (i = 1) := rfl

/-- Pointwise evaluation of `boolTwoSample`. -/
@[simp] theorem boolTwoSample_apply (i : Fin 2) : boolTwoSample i = decide (i = 1) := rfl

/-- On `boolTwoSample` under `boolDeltaKernel`, `sampleLogVendi = Real.log 2`. -/
theorem sampleLogVendi_boolTwoSample :
    sampleLogVendi boolDeltaKernel boolTwoSample = Real.log 2 :=
  Matrix.sampleLogVendi_boolDelta_two

/-- On `boolTwoSample` under `boolDeltaKernel`, `sampleVendi = 2`. -/
theorem sampleVendi_boolTwoSample : sampleVendi boolDeltaKernel boolTwoSample = 2 :=
  Matrix.sampleVendi_boolDelta_two

/-- On `boolTwoSample` under `boolDeltaKernel`, `sampleRKE = 2`. -/
theorem sampleRKE_boolTwoSample : sampleRKE boolDeltaKernel boolTwoSample = 2 :=
  Matrix.sampleRKE_boolDelta_two

/-! ### Gaussian (RBF) Kernel and Infinite-Dimensional RKHS Witness -/

/-- The Gaussian (radial basis function) kernel `k_σ(x, y) = exp(-‖x - y‖² / (2σ²))` with
bandwidth `σ` (`4_prelim.tex` line 14, `5_method.tex` line 113). -/
@[expose] noncomputable def gaussianRBFKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ)
    (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Defining formula for `gaussianRBFKernel`. -/
theorem gaussianRBFKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    gaussianRBFKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Pointwise evaluation of `gaussianRBFKernel`. -/
@[simp] theorem gaussianRBFKernel_apply {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    gaussianRBFKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Unit diagonal property `gaussianRBFKernel σ x x = 1`. -/
theorem gaussianRBFKernel_self {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x : E) :
    gaussianRBFKernel σ x x = 1 := by
  simp

private theorem posSemidef_entrywise_pow {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) (m : ℕ) : (Matrix.of fun i j => G i j ^ m).PosSemidef := by
  induction m with
  | zero =>
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp, fun v => ?_⟩
    have hsq : star v ⬝ᵥ (Matrix.of fun _ _ : Fin n => (1 : ℝ)).mulVec v = (∑ i, v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, sq,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [pow_zero]
    rw [hsq]
    exact sq_nonneg _
  | succ m ih =>
    have heq : (Matrix.of fun i j => G i j ^ (m + 1)) =
        (Matrix.of fun i j => G i j ^ m) ⊙ G := by
      ext i j; simp [Matrix.hadamard_apply, pow_succ]
    rw [heq]
    exact ih.hadamard hG

private theorem posSemidef_entrywise_exp {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) : (Matrix.of fun i j => Real.exp (G i j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    have hij : G j i = G i j := by simpa using congrArg (fun M => M i j) hG.1
    simp [Matrix.conjTranspose_apply, hij]
  · have hhasSum : ∀ i j : Fin n,
        HasSum (fun m : ℕ => v i * ((m.factorial : ℝ)⁻¹ * G i j ^ m) * v j)
          (v i * Real.exp (G i j) * v j) := fun i j => by
      have hexp : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * G i j ^ m) (Real.exp (G i j)) := by
        rw [Real.exp_eq_exp_ℝ]
        refine (NormedSpace.expSeries_div_hasSum_exp (G i j)).congr_fun fun m => ?_
        rw [div_eq_inv_mul]
      simpa [mul_assoc] using (hexp.mul_left (v i)).mul_right (v j)
    have hsum : HasSum
        (fun m : ℕ =>
          ∑ i : Fin n, ∑ j : Fin n, v i * ((m.factorial : ℝ)⁻¹ * G i j ^ m) * v j)
        (∑ i : Fin n, ∑ j : Fin n, v i * Real.exp (G i j) * v j) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => hhasSum i j
    have hnonneg : ∀ m : ℕ,
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * ((m.factorial : ℝ)⁻¹ * G i j ^ m) * v j := fun m => by
      have hm := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (posSemidef_entrywise_pow hG m)).2 v
      have hrew : (∑ i : Fin n, ∑ j : Fin n, v i * ((m.factorial : ℝ)⁻¹ * G i j ^ m) * v j) =
          ((m.factorial : ℝ)⁻¹) *
            (star v ⬝ᵥ (Matrix.of fun i j => G i j ^ m).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hm
    have hquad : star v ⬝ᵥ (Matrix.of fun i j => Real.exp (G i j)).mulVec v =
        ∑ i : Fin n, ∑ j : Fin n, v i * Real.exp (G i j) * v j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    exact ge_of_tendsto hsum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun m _ => hnonneg m)

/-- On any real inner product space `E`, the Gaussian RBF kernel `gaussianRBFKernel σ` (`0 < σ`)
is a normalized positive semidefinite kernel. -/
theorem isNormalizedPDKernel_gaussianRBFKernel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) :
    IsNormalizedPDKernel (gaussianRBFKernel (E := E) σ) where
  symmetric x y := by simp [norm_sub_rev]
  diag_one x := gaussianRBFKernel_self σ x
  posSemidef n x := by
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪x i, x j⟫ / σ ^ 2
    have hG : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j; simp [G, Matrix.conjTranspose_apply, real_inner_comm]
      · have hquad : star v ⬝ᵥ G.mulVec v =
            (σ ^ 2)⁻¹ * ‖∑ i : Fin n, v i • x i‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [G, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
            dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
            div_eq_mul_inv]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_comm (x j) (x i)]
          ring
        rw [hquad]
        exact mul_nonneg (inv_nonneg.2 (sq_nonneg σ)) (sq_nonneg _)
    have hexpG := posSemidef_entrywise_exp hG
    let w : Fin n → ℝ := fun i => Real.exp (-‖x i‖ ^ 2 / (2 * σ ^ 2))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; simp [norm_sub_rev]
    · have hfac : ∀ i j : Fin n,
          gaussianRBFKernel σ (x i) (x j) = w i * Real.exp (G i j) * w j := fun i j => by
        simp only [gaussianRBFKernel_def, w, G, Matrix.of_apply, ← Real.exp_add]
        congr 1
        rw [norm_sub_sq_real]
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        field_simp [hσ2]
        ring
      have hquad : star v ⬝ᵥ (Matrix.of fun i j => gaussianRBFKernel σ (x i) (x j)).mulVec v =
          star (fun i => v i * w i) ⬝ᵥ
            (Matrix.of fun i j => Real.exp (G i j)).mulVec (fun i => v i * w i) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, hfac, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.1 hexpG).2 (fun i => v i * w i)

/-- Joint measurability of `gaussianRBFKernel σ` on any second-countable normed space with Borel
opens measurable sets. -/
theorem measurable_uncurry_gaussianRBFKernel {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] (σ : ℝ) :
    Measurable (Function.uncurry (gaussianRBFKernel (E := E) σ)) := by
  have hcont : Continuous (fun p : E × E => Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2))) :=
    Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const (2 * σ ^ 2))
  exact hcont.measurable

/-- On `ℝ`, for every positive bandwidth `0 < σ` and distinct sample points `x : Fin n → ℝ`, the
Gaussian RBF Gram matrix is strictly positive definite (`PosDef`). -/
theorem posDef_sampleGramMatrix_gaussianRBFKernel_real {σ : ℝ} (hσ : 0 < σ) {n : ℕ}
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    (sampleGramMatrix (gaussianRBFKernel σ) x).PosDef := by
  have hk := isNormalizedPDKernel_gaussianRBFKernel (E := ℝ) hσ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨sampleGramMatrix_isHermitian hk x, fun v hv => ?_⟩
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (sampleGramMatrix_posSemidef hk x)).2 v
  refine lt_of_le_of_ne hnn fun hzero => hv ?_
  let w : Fin n → ℝ := fun i => v i * Real.exp (-‖x i‖ ^ 2 / (2 * σ ^ 2))
  have hhasSum : ∀ i j : Fin n,
      HasSum (fun m : ℕ => w i * ((m.factorial : ℝ)⁻¹ * (x i * x j / σ ^ 2) ^ m) * w j)
        (v i * gaussianRBFKernel σ (x i) (x j) * v j) := fun i j => by
    have hexp : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (x i * x j / σ ^ 2) ^ m)
        (Real.exp (x i * x j / σ ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      refine (NormedSpace.expSeries_div_hasSum_exp (x i * x j / σ ^ 2)).congr_fun fun m => ?_
      ring
    have hfac : v i * gaussianRBFKernel σ (x i) (x j) * v j =
        w i * Real.exp (x i * x j / σ ^ 2) * w j := by
      simp only [w, gaussianRBFKernel_def, Real.norm_eq_abs, sq_abs]
      have hexp_eq : Real.exp (-(x i - x j) ^ 2 / (2 * σ ^ 2)) =
          Real.exp (-x i ^ 2 / (2 * σ ^ 2)) * Real.exp (x i * x j / σ ^ 2) *
            Real.exp (-x j ^ 2 / (2 * σ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        field_simp [hσ2]
        ring
      rw [hexp_eq]
      ring
    rw [hfac]
    simpa [mul_assoc] using (hexp.mul_left (w i)).mul_right (w j)
  have hsum : HasSum
      (fun m : ℕ => (m.factorial : ℝ)⁻¹ * ((σ ^ 2) ^ m)⁻¹ * (∑ i : Fin n, w i * x i ^ m) ^ 2)
      0 := by
    have h1 : HasSum
        (fun m : ℕ => ∑ i : Fin n, ∑ j : Fin n,
          w i * ((m.factorial : ℝ)⁻¹ * (x i * x j / σ ^ 2) ^ m) * w j)
        (∑ i : Fin n, ∑ j : Fin n, v i * gaussianRBFKernel σ (x i) (x j) * v j) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => hhasSum i j
    have hquad0 : ∑ i : Fin n, ∑ j : Fin n, v i * gaussianRBFKernel σ (x i) (x j) * v j = 0 := by
      have hq : star v ⬝ᵥ (sampleGramMatrix (gaussianRBFKernel σ) x).mulVec v =
          ∑ i : Fin n, ∑ j : Fin n, v i * gaussianRBFKernel σ (x i) (x j) * v j := by
        simp only [dotProduct, Matrix.mulVec, sampleGramMatrix_apply, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hquad0] at h1
    refine h1.congr_fun fun m => ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv, mul_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm0 : ∀ m : ℕ,
      (m.factorial : ℝ)⁻¹ * ((σ ^ 2) ^ m)⁻¹ * (∑ i : Fin n, w i * x i ^ m) ^ 2 = 0 := fun m => by
    have hnn_term : ∀ k : ℕ,
        0 ≤ (k.factorial : ℝ)⁻¹ * ((σ ^ 2) ^ k)⁻¹ * (∑ i : Fin n, w i * x i ^ k) ^ 2 := fun k =>
      mul_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (inv_nonneg.2 (pow_nonneg (sq_nonneg σ) k))) (sq_nonneg _)
    have hle : (m.factorial : ℝ)⁻¹ * ((σ ^ 2) ^ m)⁻¹ * (∑ i : Fin n, w i * x i ^ m) ^ 2 ≤ 0 := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum m fun k _ => hnn_term k
    linarith [hnn_term m]
  have hvan : (Matrix.vandermonde x)ᵀ.mulVec w = 0 := by
    ext m
    have hm := hterm0 m.1
    have hpos : 0 < (m.1.factorial : ℝ)⁻¹ * ((σ ^ 2) ^ m.1)⁻¹ :=
      mul_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos m.1)))
        (inv_pos.2 (pow_pos (sq_pos_of_pos hσ) m.1))
    have hsq0 : (∑ i : Fin n, w i * x i ^ m.1) ^ 2 = 0 :=
      (mul_eq_zero.1 hm).resolve_left hpos.ne'
    have hlin0 : ∑ i : Fin n, w i * x i ^ m.1 = 0 := sq_eq_zero_iff.1 hsq0
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
      using hlin0
  have hdet : (Matrix.vandermonde x)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hx
  have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hvan
  ext i
  have hwi : w i = 0 := congrFun hw0 i
  exact (mul_eq_zero.1 hwi).resolve_right (Real.exp_ne_zero _)

/-- The Gaussian RBF kernel on `ℝ` (`0 < σ`) is genuinely infinite-dimensional: it admits no
finite-dimensional feature map `φ : ℝ → EuclideanSpace ℝ (Fin d)` for any `d : ℕ`. -/
theorem not_exists_finite_hasFeatureMap_gaussianRBFKernel {σ : ℝ} (hσ : 0 < σ) :
    ¬ ∃ (d : ℕ) (φ : ℝ → EuclideanSpace ℝ (Fin d)),
        HasFeatureMap (gaussianRBFKernel σ) φ := by
  rintro ⟨d, φ, hφ⟩
  let x : Fin (d + 1) → ℝ := fun i => (i : ℝ)
  have hx : Function.Injective x := fun i j hij =>
    Fin.ext (Nat.cast_injective (R := ℝ) hij)
  have hpd := posDef_sampleGramMatrix_gaussianRBFKernel_real hσ hx
  let A : Matrix (Fin d) (Fin (d + 1)) ℝ := (featureMatrix φ x)ᵀ
  have hnot_inj : ¬ Function.Injective A.mulVecLin := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨v, hv_ker, hv_ne⟩
  have hAv : A.mulVec v = 0 := hv_ker
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 hv_ne
  rw [sampleGramMatrix_eq_mul_transpose hφ x] at hpos
  have hzero : star v ⬝ᵥ (featureMatrix φ x * (featureMatrix φ x)ᵀ).mulVec v = 0 := by
    have h1 : (featureMatrix φ x * A).mulVec v = featureMatrix φ x *ᵥ (A.mulVec v) :=
      (Matrix.mulVec_mulVec v (featureMatrix φ x) A).symm
    change star v ⬝ᵥ (featureMatrix φ x * A).mulVec v = 0
    rw [h1, hAv, Matrix.mulVec_zero, dotProduct_zero]
  linarith

end

end Papers.arxiv_2602_14682
