module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Moments.SubGaussian

/-!
# Core Definitions for Khatri-Rao Oblivious Subspace Embeddings

This module defines the objects used throughout our formalization of
Lorenzo Beretta and Cameron Musco, *A Tight Analysis of Khatri-Rao Oblivious Subspace Embeddings*
(`arXiv:2608.28094`):

* Column-wise and iterated Khatri-Rao products (`khatriRao`, `piKhatriRao`, reusing
  `PaperLib.LinearAlgebra.Matrix.CrossApproximation`) and the scaled Khatri-Rao sketch
  `khatriRaoSketch` (`Ψ = (1 / √m) • (A₁ ⊙ ⋯ ⊙ A_d)`), corresponding to Definition 1.1
  (`main.tex:669`).
* Oblivious subspace embeddings (`IsObliviousSubspaceEmbedding`), corresponding to
  Definition 1.2 (`main.tex:700`).
* Isotropic random vectors (`IsIsotropicVec`), entrywise matrix expectation (`expectedMatrix`),
  and Orlicz `ψ₂`-norm sub-Gaussian random variables and vectors (`HasSubgaussianPsi2`,
  `HasSubgaussianPsi2Vec`), together with bridges from `ProbabilityTheory.HasSubgaussianMGF` and
  `ProbabilityTheory.IsSubgaussianVec`.
* Orthonormal-column basis matrices (`HasOrthonormalCols`) and the reduction of the OSE event
  on a `k`-dimensional subspace `V` to the Loewner-order condition
  `(1 - ε) • 1 ≤ Uᵀ * Ψ * Ψᵀ * U ≤ (1 + ε) • 1`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2608_28094

/-! ### 1. Khatri-Rao Products and Scaled Sketches -/

/-- Pairwise column-wise Khatri-Rao product `A ⊙ B` (`main.tex:669`), reusing
`Matrix.khatriRao` from `PaperLib.LinearAlgebra.Matrix.CrossApproximation`. -/
abbrev khatriRao {m n k R : Type*} [Mul R]
    (A : Matrix m k R) (B : Matrix n k R) : Matrix (m × n) k R :=
  Matrix.khatriRao A B

/-- Iterated `d`-fold column-wise Khatri-Rao product `A₁ ⊙ ⋯ ⊙ A_d` (`main.tex:685`), reusing
`Matrix.piKhatriRao` from `PaperLib.LinearAlgebra.Matrix.CrossApproximation`. -/
abbrev piKhatriRao {ι : Type*} [Fintype ι] {α : ι → Type*} {k R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix (α j) k R) : Matrix ((j : ι) → α j) k R :=
  Matrix.piKhatriRao F

/-- The `d`-fold Kronecker product of vectors `g : (j : ι) → α j → R`, evaluated at a multi-index
`idx` as `∏ j, g j (idx j)`. -/
def piKroneckerVec {ι : Type*} [Fintype ι] {α : ι → Type*} {R : Type*} [CommMonoid R]
    (g : (j : ι) → α j → R) : ((j : ι) → α j) → R :=
  fun idx ↦ ∏ j, g j (idx j)

/-- Entrywise evaluation of `piKroneckerVec`. -/
theorem piKroneckerVec_apply {ι : Type*} [Fintype ι] {α : ι → Type*} {R : Type*} [CommMonoid R]
    (g : (j : ι) → α j → R) (idx : (j : ι) → α j) :
    piKroneckerVec g idx = ∏ j, g j (idx j) := by
  rfl

/-- Column `c` of the iterated Khatri-Rao product `piKhatriRao F` is the Kronecker product of the
`c`-th columns of the factor matrices. -/
theorem piKhatriRao_col {ι : Type*} [Fintype ι] {α : ι → Type*} {k R : Type*} [CommMonoid R]
    (F : (j : ι) → Matrix (α j) k R) (c : k) :
    (fun idx ↦ piKhatriRao F idx c) = piKroneckerVec (fun j r ↦ F j r c) := by
  rfl

/-- The normalized Khatri-Rao sketching matrix `Ψ = (1 / √m) • (A₁ ⊙ ⋯ ⊙ A_d)` (`main.tex:685`,
`main.tex:733`). -/
noncomputable def khatriRaoSketch {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → Type*}
    (A : (j : ι) → Matrix (α j) κ ℝ) : Matrix ((j : ι) → α j) κ ℝ :=
  (Real.sqrt (Fintype.card κ))⁻¹ • piKhatriRao A

/-- Entrywise evaluation of `khatriRaoSketch`. -/
theorem khatriRaoSketch_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → Type*}
    (A : (j : ι) → Matrix (α j) κ ℝ) (idx : (j : ι) → α j) (c : κ) :
    khatriRaoSketch A idx c = (Real.sqrt (Fintype.card κ))⁻¹ * ∏ j, A j (idx j) c := by
  rfl

/-- Outer-product expansion of `Uᵀ * Ψ * Ψᵀ * U` as the average of rank-one outer products
`(1 / m) ∑ c, (Uᵀ *ᵥ φ_c) (Uᵀ *ᵥ φ_c)ᵀ` (`main.tex:977`). -/
theorem transpose_mul_khatriRaoSketch_mul_transpose_mul {ι κ γ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {α : ι → Type*} [∀ j, Fintype (α j)]
    (A : (j : ι) → Matrix (α j) κ ℝ) (U : Matrix ((j : ι) → α j) γ ℝ) :
    Uᵀ * khatriRaoSketch A * (khatriRaoSketch A)ᵀ * U =
      ((Fintype.card κ : ℝ)⁻¹) •
        ∑ c : κ,
          Matrix.vecMulVec (Uᵀ *ᵥ piKroneckerVec (fun j r ↦ A j r c))
            (Uᵀ *ᵥ piKroneckerVec (fun j r ↦ A j r c)) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, smul_eq_mul, khatriRaoSketch_apply,
    piKroneckerVec_apply]
  have hsq : (Real.sqrt (Fintype.card κ))⁻¹ * (Real.sqrt (Fintype.card κ))⁻¹ =
      (Fintype.card κ : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ x, (∑ y, (∑ z, U z a * ((Real.sqrt (Fintype.card κ))⁻¹ * ∏ j, A j (z j) y)) *
        ((Real.sqrt (Fintype.card κ))⁻¹ * ∏ j, A j (x j) y)) * U x b
        = ∑ x, ∑ y, ∑ z,
            ((Real.sqrt (Fintype.card κ))⁻¹ * (Real.sqrt (Fintype.card κ))⁻¹) *
              ((U z a * ∏ j, A j (z j) y) * (U x b * ∏ j, A j (x j) y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          ring
    _ = (Fintype.card κ : ℝ)⁻¹ *
          ∑ y, (∑ z, U z a * ∏ j, A j (z j) y) * (∑ x, U x b * ∏ j, A j (x j) y) := by
          rw [hsq, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]

/-! ### 2. Oblivious Subspace Embeddings (Definition 1.2) -/

/-- **Oblivious Subspace Embedding** (`main.tex:700`, Definition 1.2): a random matrix
`Ψ : Ω → Matrix ι κ ℝ` is an `(ε, δ, k)`-OSE under `μ` if for every `k`-dimensional subspace
`V ⊆ ℝ^ι`, with probability at least `1 - δ`, `(1 - ε) ‖x‖₂ ≤ ‖Ψᵀ x‖₂ ≤ (1 + ε) ‖x‖₂` holds
simultaneously for all `x ∈ V`. -/
structure IsObliviousSubspaceEmbedding {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (μ : Measure Ω) (Ψ : Ω → Matrix ι κ ℝ) (ε δ : ℝ)
    (k : ℕ) : Prop where
  /-- Every `k`-dimensional subspace is distorted by at most `ε` with probability at least
  `1 - δ`. -/
  prob_ge : ∀ V : Submodule ℝ (EuclideanSpace ℝ ι), Module.finrank ℝ V = k →
    1 - δ ≤ μ.real {ω | ∀ x ∈ V,
      (1 - ε) * ‖x‖ ≤ ‖Matrix.toEuclideanLin (Ψ ω)ᵀ x‖ ∧
        ‖Matrix.toEuclideanLin (Ψ ω)ᵀ x‖ ≤ (1 + ε) * ‖x‖}

/-- Reindexing the rows of a random sketching matrix along an equivalence `e : ι ≃ ι'` preserves
the `(ε, δ, k)`-OSE property. -/
theorem IsObliviousSubspaceEmbedding.reindexRows {Ω ι ι' κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Ψ : Ω → Matrix ι κ ℝ}
    {ε δ : ℝ} {k : ℕ} (h : IsObliviousSubspaceEmbedding μ Ψ ε δ k) (e : ι ≃ ι') :
    IsObliviousSubspaceEmbedding μ (fun ω ↦ Matrix.reindex e (Equiv.refl κ) (Ψ ω)) ε δ k := by
  refine ⟨fun V hV ↦ ?_⟩
  let eL : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let V₀ : Submodule ℝ (EuclideanSpace ℝ ι) := V.comap eL.toLinearMap
  have hV₀ : Module.finrank ℝ V₀ = k := by
    have hmap : V₀.map eL.toLinearMap = V := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap, V₀]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨eL.symm y, by simpa using hy, by simp⟩⟩
    rw [← hV, ← hmap]
    exact (LinearEquiv.finrank_map_eq eL.toLinearEquiv V₀).symm
  have hsub :
      {ω | ∀ x ∈ V₀, (1 - ε) * ‖x‖ ≤ ‖Matrix.toEuclideanLin (Ψ ω)ᵀ x‖ ∧
          ‖Matrix.toEuclideanLin (Ψ ω)ᵀ x‖ ≤ (1 + ε) * ‖x‖} ⊆
      {ω | ∀ y ∈ V,
        (1 - ε) * ‖y‖ ≤ ‖Matrix.toEuclideanLin (Matrix.reindex e (Equiv.refl κ) (Ψ ω))ᵀ y‖ ∧
        ‖Matrix.toEuclideanLin (Matrix.reindex e (Equiv.refl κ) (Ψ ω))ᵀ y‖ ≤ (1 + ε) * ‖y‖} := by
    intro ω hω y hy
    have hx : eL.symm y ∈ V₀ := by
      change eL (eL.symm y) ∈ V
      simpa using hy
    have hxy := hω (eL.symm y) hx
    have hnorm : ‖eL.symm y‖ = ‖y‖ := eL.symm.norm_map y
    have hact :
        Matrix.toEuclideanLin (Matrix.reindex e (Equiv.refl κ) (Ψ ω))ᵀ y =
          Matrix.toEuclideanLin (Ψ ω)ᵀ (eL.symm y) := by
      apply PiLp.ext
      intro c
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq]
      refine (Equiv.sum_comp e fun i' ↦ Ψ ω (e.symm i') c * y.ofLp i').symm.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [eL, LinearIsometryEquiv.piLpCongrLeft_symm]
    rw [hact, ← hnorm]
    exact hxy
  exact (h.prob_ge V₀ hV₀).trans (measureReal_mono hsub)

/-! ### 3. Entrywise Matrix Expectation and Isotropic Random Vectors -/

/-- Entrywise expectation of a real random matrix `Y : Ω → Matrix m n ℝ`. -/
noncomputable def expectedMatrix {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Y ω i j ∂μ

/-- Entrywise evaluation of `expectedMatrix`. -/
theorem expectedMatrix_apply {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → Matrix m n ℝ) (i : m) (j : n) :
    expectedMatrix μ Y i j = ∫ ω, Y ω i j ∂μ := by
  rfl

/-- `expectedMatrix` of a constant matrix on a probability space is that matrix. -/
theorem expectedMatrix_const {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix m n ℝ) :
    expectedMatrix μ (fun _ ↦ A) = A := by
  ext i j
  simp [expectedMatrix_apply]

/-- Additivity of `expectedMatrix` on entrywise-integrable random matrices. -/
theorem expectedMatrix_add {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Matrix m n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ)
    (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) μ) :
    expectedMatrix μ (fun ω ↦ X ω + Y ω) = expectedMatrix μ X + expectedMatrix μ Y := by
  ext i j
  exact integral_add (hX i j) (hY i j)

/-- Subtraction of `expectedMatrix` on entrywise-integrable random matrices. -/
theorem expectedMatrix_sub {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Matrix m n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ)
    (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) μ) :
    expectedMatrix μ (fun ω ↦ X ω - Y ω) = expectedMatrix μ X - expectedMatrix μ Y := by
  ext i j
  exact integral_sub (hX i j) (hY i j)

/-- Scalar homogeneity of `expectedMatrix`. -/
theorem expectedMatrix_smul {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) (Y : Ω → Matrix m n ℝ) :
    expectedMatrix μ (fun ω ↦ c • Y ω) = c • expectedMatrix μ Y := by
  ext i j
  exact integral_const_mul c (fun ω ↦ Y ω i j)

/-- Finite sum linearity of `expectedMatrix`. -/
theorem expectedMatrix_sum {Ω ι m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (Y : ι → Ω → Matrix m n ℝ)
    (hY : ∀ a ∈ s, ∀ i j, Integrable (fun ω ↦ Y a ω i j) μ) :
    expectedMatrix μ (fun ω ↦ ∑ a ∈ s, Y a ω) = ∑ a ∈ s, expectedMatrix μ (Y a) := by
  ext i j
  simp only [expectedMatrix_apply, Matrix.sum_apply]
  exact integral_finsetSum s fun a ha ↦ hY a ha i j

/-- Symmetry is preserved by `expectedMatrix`. -/
theorem expectedMatrix_isHermitian {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Matrix n n ℝ} (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian) :
    (expectedMatrix μ Y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, expectedMatrix_apply]
  refine integral_congr_ae ?_
  filter_upwards [hY] with ω hω
  exact congrFun (congrFun hω i) j

/-- Quadratic form of `expectedMatrix μ Y` equals the expectation of the quadratic form. -/
theorem dotProduct_expectedMatrix_mulVec {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} {Y : Ω → Matrix n n ℝ}
    (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) μ) (v : n → ℝ) :
    v ⬝ᵥ expectedMatrix μ Y *ᵥ v = ∫ ω, (v ⬝ᵥ Y ω *ᵥ v) ∂μ := by
  have h1 : v ⬝ᵥ expectedMatrix μ Y *ᵥ v = ∑ i, ∑ j, v i * v j * ∫ ω, Y ω i j ∂μ := by
    simp only [dotProduct, Matrix.mulVec, expectedMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (fun ω ↦ v ⬝ᵥ Y ω *ᵥ v) = fun ω ↦ ∑ i, ∑ j, v i * v j * Y ω i j := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
    · intro j _
      exact (hY i j).const_mul (v i * v j)
  · intro i _
    exact integrable_finsetSum _ fun j _ ↦ (hY i j).const_mul (v i * v j)

/-- Positive semidefiniteness is preserved by `expectedMatrix`. -/
theorem expectedMatrix_posSemidef {Ω n : Type*} [MeasurableSpace Ω] [Finite n]
    {μ : Measure Ω} {Y : Ω → Matrix n n ℝ}
    (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) μ)
    (hpsd : ∀ᵐ ω ∂μ, (Y ω).PosSemidef) :
    (expectedMatrix μ Y).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨expectedMatrix_isHermitian (hpsd.mono fun _ h ↦ h.isHermitian), fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_expectedMatrix_mulVec hY v]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hpsd] with ω hω
  simpa only [Pi.zero_apply, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 v

/-- Loewner-order monotonicity of `expectedMatrix`. -/
theorem expectedMatrix_mono {Ω n : Type*} [MeasurableSpace Ω] [Finite n]
    {μ : Measure Ω} {X Y : Ω → Matrix n n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ)
    (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) μ)
    (hle : ∀ᵐ ω ∂μ, X ω ≤ Y ω) :
    expectedMatrix μ X ≤ expectedMatrix μ Y := by
  rw [Matrix.le_iff, ← expectedMatrix_sub hY hX]
  exact expectedMatrix_posSemidef (fun i j ↦ (hY i j).sub (hX i j))
    (hle.mono fun _ h ↦ Matrix.le_iff.mp h)

/-- Trace commutes with `expectedMatrix`. -/
theorem trace_expectedMatrix {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} {Y : Ω → Matrix n n ℝ}
    (hY : ∀ i, Integrable (fun ω ↦ Y ω i i) μ) :
    (expectedMatrix μ Y).trace = ∫ ω, (Y ω).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, expectedMatrix_apply]
  exact (integral_finsetSum _ fun i _ ↦ hY i).symm

/-- Congruence of `expectedMatrix` under matrix multiplication on left and right. -/
theorem expectedMatrix_mul_left_right {Ω l m n p : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] {μ : Measure Ω} (A : Matrix l m ℝ) (Y : Ω → Matrix m n ℝ)
    (B : Matrix n p ℝ) (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) μ) :
    expectedMatrix μ (fun ω ↦ A * Y ω * B) = A * expectedMatrix μ Y * B := by
  ext r c
  simp only [expectedMatrix_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomm : (fun ω ↦ A r i * Y ω i j * B j c) = fun ω ↦ (A r i * B j c) * Y ω i j :=
        funext fun _ ↦ by ring
      rw [hcomm, integral_const_mul]
      ring
    · intro i _
      have hcomm : (fun ω ↦ A r i * Y ω i j * B j c) = fun ω ↦ (A r i * B j c) * Y ω i j :=
        funext fun _ ↦ by ring
      rw [hcomm]
      exact (hY i j).const_mul _
  · intro j _
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hcomm : (fun ω ↦ A r i * Y ω i j * B j c) = fun ω ↦ (A r i * B j c) * Y ω i j :=
      funext fun _ ↦ by ring
    rw [hcomm]
    exact (hY i j).const_mul _

/-- **Isotropic random vector** (`main.tex:801`): a random vector `g : Ω → α → ℝ` is isotropic
under `μ` if every coordinate lies in `L²(μ)` and `𝔼[g gᵀ] = I`, i.e., `𝔼[g_i g_j] = δ_{ij}`. -/
structure IsIsotropicVec {Ω α : Type*} [MeasurableSpace Ω] (g : Ω → α → ℝ)
    (μ : Measure Ω) : Prop where
  /-- Every coordinate lies in `L²(μ)`. -/
  memLp : ∀ i, MemLp (fun ω ↦ g ω i) 2 μ
  /-- Diagonal second moments equal `1`. -/
  integral_diag : ∀ i, ∫ ω, g ω i * g ω i ∂μ = 1
  /-- Off-diagonal second moments vanish. -/
  integral_offDiag : ∀ i j, i ≠ j → ∫ ω, g ω i * g ω j ∂μ = 0

/-- Entrywise covariance formula for an isotropic random vector. -/
theorem IsIsotropicVec.integral_mul_eq_ite {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {g : Ω → α → ℝ} {μ : Measure Ω} (hg : IsIsotropicVec g μ) (i j : α) :
    ∫ ω, g ω i * g ω j ∂μ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hg.integral_diag i]
  · simp [h, hg.integral_offDiag i j h]

/-- Characterization of `IsIsotropicVec` in terms of `expectedMatrix μ (vecMulVec g g) = 1`. -/
theorem isIsotropicVec_iff_expectedMatrix_eq_one {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {g : Ω → α → ℝ} {μ : Measure Ω} :
    IsIsotropicVec g μ ↔
      (∀ i, MemLp (fun ω ↦ g ω i) 2 μ) ∧
        expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (g ω) (g ω)) = 1 := by
  constructor
  · intro hg
    refine ⟨hg.memLp, ?_⟩
    ext i j
    simp only [expectedMatrix_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
    exact hg.integral_mul_eq_ite i j
  · rintro ⟨hmem, heq⟩
    refine ⟨hmem, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have h := congrFun (congrFun heq i) i
      simpa only [expectedMatrix_apply, Matrix.vecMulVec_apply, Matrix.one_apply_eq] using h
    · have h := congrFun (congrFun heq i) j
      simpa only [expectedMatrix_apply, Matrix.vecMulVec_apply, Matrix.one_apply_ne hij] using h

/-- For an isotropic vector `g`, each entry `g_i * g_j` of the outer product `g gᵀ` is
integrable. -/
theorem IsIsotropicVec.integrable_mul {Ω α : Type*} [MeasurableSpace Ω] {g : Ω → α → ℝ}
    {μ : Measure Ω} (hg : IsIsotropicVec g μ) (i j : α) :
    Integrable (fun ω ↦ g ω i * g ω j) μ :=
  (hg.memLp i).integrable_mul (hg.memLp j)

/-- For an isotropic vector `g`, the squared coordinate `g_i ^ 2` has expectation `1`. -/
theorem IsIsotropicVec.integral_sq {Ω α : Type*} [MeasurableSpace Ω] {g : Ω → α → ℝ}
    {μ : Measure Ω} (hg : IsIsotropicVec g μ) (i : α) :
    ∫ ω, (g ω i) ^ 2 ∂μ = 1 := by
  simpa only [sq] using hg.integral_diag i

/-! ### 4. Sub-Gaussian Random Variables and Vectors (`ψ₂`-Norm and MGF Bridge) -/

/-- A scalar random variable `X : Ω → ℝ` has Orlicz `ψ₂`-norm at most `K` (`main.tex:860`,
Vershynin 2018 Def. 2.5.6) if `K > 0`, `X` is a.e.-measurable, and `𝔼[exp(X² / K²)] ≤ 2`. -/
structure HasSubgaussianPsi2 {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (K : ℝ)
    (μ : Measure Ω) : Prop where
  /-- The `ψ₂` parameter is strictly positive. -/
  pos : 0 < K
  /-- The random variable is a.e.-measurable. -/
  aemeasurable : AEMeasurable X μ
  /-- `exp(X² / K²)` is integrable. -/
  integrable_exp : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ
  /-- `𝔼[exp(X² / K²)] ≤ 2`. -/
  integral_exp_le : ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2

/-- Monotonicity of `HasSubgaussianPsi2` in the parameter `K`. -/
theorem HasSubgaussianPsi2.mono {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K₁ K₂ : ℝ}
    {μ : Measure Ω} (h : HasSubgaussianPsi2 X K₁ μ) (hle : K₁ ≤ K₂) :
    HasSubgaussianPsi2 X K₂ μ := by
  rcases h with ⟨hK₁, hmeas, hint, hle2⟩
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hle
  have hpt : ∀ ω, Real.exp (X ω ^ 2 / K₂ ^ 2) ≤ Real.exp (X ω ^ 2 / K₁ ^ 2) := fun ω ↦ by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hK₁ 2)
      (pow_le_pow_left₀ hK₁.le hle 2)
  have hint₂ : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K₂ ^ 2)) μ := by
    refine hint.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (Real.measurable_exp.comp_aemeasurable
        ((hmeas.pow_const 2).div_const (K₂ ^ 2))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpt ω
  exact ⟨hK₂, hmeas, hint₂, (integral_mono hint₂ hint hpt).trans hle2⟩

/-- Bridge from Mathlib's `HasSubgaussianMGF` to `HasSubgaussianPsi2`: any random variable with
variance proxy `c > 0` satisfies `HasSubgaussianPsi2 X (2 * √c) μ`. -/
theorem hasSubgaussianPsi2_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    HasSubgaussianPsi2 X (2 * Real.sqrt c) μ := by
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  have hK : 0 < 2 * Real.sqrt c := by positivity
  have hsq : (2 * Real.sqrt c) ^ 2 = 4 * (c : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hc_pos.le]
    ring
  have hs_lt : 2 * (c : ℝ) * (4 * (c : ℝ))⁻¹ < 1 := by
    have : 2 * (c : ℝ) * (4 * (c : ℝ))⁻¹ = 1 / 2 := by field_simp; ring
    linarith
  have hfn : (fun ω ↦ Real.exp (X ω ^ 2 / (2 * Real.sqrt c) ^ 2)) =
      fun ω ↦ Real.exp ((4 * (c : ℝ))⁻¹ * X ω ^ 2) := by
    funext ω
    rw [hsq, div_eq_inv_mul]
  refine ⟨hK, h.aemeasurable, ?_, ?_⟩
  · rw [hfn]
    exact h.integrable_exp_mul_sq hs_lt
  · rw [hfn]
    have hbd := h.integral_exp_mul_sq_le (inv_nonneg.mpr (by positivity)) hs_lt
    have hhalf : 1 - 2 * (c : ℝ) * (4 * (c : ℝ))⁻¹ = 1 / 2 := by field_simp; ring
    rw [hhalf] at hbd
    have hrpow : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 := by
      have h1 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [h1, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      norm_num only [inv_div, div_one]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    exact hbd.trans hrpow

/-- A random vector `g : Ω → α → ℝ` has sub-Gaussian norm at most `K` (`main.tex:733`,
Vershynin 2018 Def. 3.4.1) if `K > 0`, `g` is a.e.-measurable, and every nonzero linear projection
`ω ↦ a ⬝ᵥ g ω` satisfies `HasSubgaussianPsi2` with parameter `K * ‖WithLp.toLp 2 a‖`. -/
structure HasSubgaussianPsi2Vec {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (g : Ω → α → ℝ) (K : ℝ) (μ : Measure Ω) : Prop where
  /-- The `ψ₂` parameter is strictly positive. -/
  pos : 0 < K
  /-- The random vector is a.e.-measurable. -/
  aemeasurable : AEMeasurable g μ
  /-- Every nonzero 1D projection has `ψ₂`-norm at most `K * ‖a‖₂`. -/
  proj : ∀ a : α → ℝ, a ≠ 0 →
    HasSubgaussianPsi2 (fun ω ↦ a ⬝ᵥ g ω) (K * ‖WithLp.toLp 2 a‖) μ

/-- Monotonicity of `HasSubgaussianPsi2Vec` in the parameter `K`. -/
theorem HasSubgaussianPsi2Vec.mono {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {g : Ω → α → ℝ} {K₁ K₂ : ℝ} {μ : Measure Ω}
    (h : HasSubgaussianPsi2Vec g K₁ μ) (hle : K₁ ≤ K₂) :
    HasSubgaussianPsi2Vec g K₂ μ := by
  refine ⟨lt_of_lt_of_le h.pos hle, h.aemeasurable, fun a ha ↦ ?_⟩
  exact (h.proj a ha).mono (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Any isotropic random vector in a nonempty finite-dimensional space with `HasSubgaussianPsi2Vec`
automatically has sub-Gaussian norm `K ≥ 1`. -/
theorem HasSubgaussianPsi2Vec.one_le_of_isIsotropicVec {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → α → ℝ} {K : ℝ} (hsg : HasSubgaussianPsi2Vec g K μ) (hiso : IsIsotropicVec g μ) :
    1 ≤ K := by
  classical
  let i₀ : α := Classical.arbitrary α
  let e : α → ℝ := Pi.single i₀ 1
  have he_ne : e ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp [e] at this
  have he_norm : ‖WithLp.toLp 2 e‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, e]
      rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 e)]
  have hproj := hsg.proj e he_ne
  rw [he_norm, mul_one] at hproj
  have hdot : (fun ω ↦ e ⬝ᵥ g ω) = fun ω ↦ g ω i₀ := by
    funext ω
    simp only [e, dotProduct]
    rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hdot] at hproj
  have hK : 0 < K := hsg.pos
  have hsq_int : Integrable (fun ω ↦ g ω i₀ ^ 2 / K ^ 2) μ :=
    ((hiso.memLp i₀).integrable_sq).div_const (K ^ 2)
  have hle : ∫ ω, (1 + g ω i₀ ^ 2 / K ^ 2) ∂μ ≤ ∫ ω, Real.exp (g ω i₀ ^ 2 / K ^ 2) ∂μ :=
    integral_mono ((integrable_const 1).add hsq_int) hproj.integrable_exp
      fun ω ↦ by linarith [Real.add_one_le_exp (g ω i₀ ^ 2 / K ^ 2)]
  rw [integral_add (integrable_const 1) hsq_int, integral_const, probReal_univ, one_smul,
    integral_div, hiso.integral_sq i₀] at hle
  have hinv : 1 / K ^ 2 ≤ 1 := by linarith [hproj.integral_exp_le]
  have hKsq : 1 ≤ K ^ 2 := by
    rwa [div_le_one (pow_pos hK 2)] at hinv
  nlinarith

/-- Bridge from `PaperLib.Statistics.HighDimensional.SubgaussianProcess`'s `IsSubgaussianVec`
(Mathlib MGF convention) to `HasSubgaussianPsi2Vec` (Vershynin `ψ₂`-norm convention). -/
theorem hasSubgaussianPsi2Vec_of_isSubgaussianVec {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} {g : Ω → α → ℝ} {c : ℝ≥0}
    (hg_meas : AEMeasurable g μ)
    (hsg : IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (g ω)) c μ) (hc : 0 < c) :
    HasSubgaussianPsi2Vec g (2 * Real.sqrt c) μ := by
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  refine ⟨by positivity, hg_meas, fun a ha ↦ ?_⟩
  let u : EuclideanSpace ℝ α := WithLp.toLp 2 a
  have hu_pos : 0 < ‖u‖₊ := nnNorm_pos.mpr fun h0 ↦ ha (by
    funext i
    have := congrArg (fun v : EuclideanSpace ℝ α ↦ v.ofLp i) h0
    simpa [u] using this)
  have hmgf := hsg u
  have hinner : (fun ω ↦ inner ℝ u (WithLp.toLp 2 (g ω))) = fun ω ↦ a ⬝ᵥ g ω := by
    funext ω
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, u, dotProduct_comm]
  rw [hinner] at hmgf
  have hc' : 0 < ‖u‖₊ ^ 2 * c := mul_pos (pow_pos hu_pos 2) hc
  have hpsi := hasSubgaussianPsi2_of_hasSubgaussianMGF hmgf hc'
  have hKeq : 2 * Real.sqrt (↑(‖u‖₊ ^ 2 * c) : ℝ) = 2 * Real.sqrt c * ‖u‖ := by
    push_cast
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg u)]
    ring
  rwa [hKeq] at hpsi

/-! ### 5. Orthonormal Columns and Loewner-Order Reduction of OSE -/

/-- A matrix `U : Matrix ι γ ℝ` has orthonormal columns if `Uᵀ * U = 1`. -/
structure HasOrthonormalCols {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (U : Matrix ι γ ℝ) : Prop where
  /-- Orthonormality identity `Uᵀ * U = 1`. -/
  transpose_mul_self : Uᵀ * U = 1

/-- Every column of an orthonormal-column matrix has Euclidean norm `1`. -/
theorem HasOrthonormalCols.col_norm_sq {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    {U : Matrix ι γ ℝ} (hU : HasOrthonormalCols U) (j : γ) :
    ∑ i : ι, (U i j) ^ 2 = 1 := by
  have h := congrFun (congrFun hU.transpose_mul_self j) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h

/-- An orthonormal-column matrix preserves Euclidean norms: `‖toEuclideanLin U v‖ = ‖v‖`. -/
theorem HasOrthonormalCols.norm_toEuclideanLin {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] {U : Matrix ι γ ℝ} (hU : HasOrthonormalCols U) (v : EuclideanSpace ℝ γ) :
    ‖Matrix.toEuclideanLin U v‖ = ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]
    have hdot : ∑ i : ι, (U *ᵥ v.ofLp) i ^ 2 = v.ofLp ⬝ᵥ (Uᵀ * U) *ᵥ v.ofLp := by
      have h1 : (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Uᵀ * U) *ᵥ v.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm]
      simpa only [dotProduct, sq] using h1
    rw [hdot, hU.transpose_mul_self, Matrix.one_mulVec]
    simp only [dotProduct, sq]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U v), norm_nonneg v]

/-- Squared Euclidean norm of `Ψᵀ (U v)` as a quadratic form of `Uᵀ * Ψ * Ψᵀ * U`. -/
theorem norm_sq_toEuclideanLin_transpose_mul {ι κ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype γ] [DecidableEq γ]
    (Ψ : Matrix ι κ ℝ) (U : Matrix ι γ ℝ) (v : EuclideanSpace ℝ γ) :
    ‖Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)‖ ^ 2 =
      v.ofLp ⬝ᵥ (Uᵀ * Ψ * Ψᵀ * U) *ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]
  have h1 : (Ψᵀ *ᵥ (U *ᵥ v.ofLp)) ⬝ᵥ (Ψᵀ *ᵥ (U *ᵥ v.ofLp)) =
      v.ofLp ⬝ᵥ (Uᵀ * Ψ * Ψᵀ * U) *ᵥ v.ofLp := by
    calc (Ψᵀ *ᵥ (U *ᵥ v.ofLp)) ⬝ᵥ (Ψᵀ *ᵥ (U *ᵥ v.ofLp))
        = (U *ᵥ v.ofLp) ⬝ᵥ (Ψ * Ψᵀ) *ᵥ (U *ᵥ v.ofLp) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec, dotProduct_comm]
      _ = v.ofLp ⬝ᵥ (Uᵀ * (Ψ * Ψᵀ) * U) *ᵥ v.ofLp := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
      _ = v.ofLp ⬝ᵥ (Uᵀ * Ψ * Ψᵀ * U) *ᵥ v.ofLp := by
          simp only [Matrix.mul_assoc]
  simpa only [dotProduct, sq] using h1

/-- Every `k`-dimensional subspace `V ⊆ ℝ^ι` admits an orthonormal basis matrix
`U : Matrix ι (Fin k) ℝ` with `HasOrthonormalCols U` and `LinearMap.range (toEuclideanLin U) = V`.
-/
theorem exists_orthonormalCols_range_eq {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) {k : ℕ} (hV : Module.finrank ℝ V = k) :
    ∃ U : Matrix ι (Fin k) ℝ, HasOrthonormalCols U ∧
      LinearMap.range (Matrix.toEuclideanLin U) = V := by
  let b : OrthonormalBasis (Fin k) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let U : Matrix ι (Fin k) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ ι).ofLp i
  have hlin (v : EuclideanSpace ℝ (Fin k)) :
      Matrix.toEuclideanLin U v = ∑ j : Fin k, v.ofLp j • (b j : EuclideanSpace ℝ ι) := by
    apply PiLp.ext
    intro i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, U, Matrix.of_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨U, ⟨?_⟩, ?_⟩
  · ext a c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply]
    have hinner : ∑ i : ι, (b a : EuclideanSpace ℝ ι).ofLp i * (b c : EuclideanSpace ℝ ι).ofLp i =
        inner ℝ (b a : EuclideanSpace ℝ ι) (b c : EuclideanSpace ℝ ι) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, mul_comm]
    rw [hinner]
    simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal a c
  · ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hlin v]
      exact Submodule.sum_mem V fun j _ ↦ V.smul_mem _ (b j).2
    · intro hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      rw [hlin]
      have hsum := b.sum_repr ⟨x, hx⟩
      have hcoe := congrArg V.subtype hsum
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using hcoe

/-- The Loewner-order spectral bound `(1 - ε) • 1 ≤ Uᵀ * Ψ * Ψᵀ * U ≤ (1 + ε) • 1` (for
`ε ∈ (0, 1)`) implies the subspace-embedding norm bound `(1 - ε) ‖x‖ ≤ ‖Ψᵀ x‖ ≤ (1 + ε) ‖x‖`
simultaneously for all `x ∈ range (toEuclideanLin U)` (`main.tex:766`, `main.tex:971`). -/
theorem norm_bounds_of_loewner_bounds {ι κ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype γ] [DecidableEq γ]
    {Ψ : Matrix ι κ ℝ} {U : Matrix ι γ ℝ} (hU : HasOrthonormalCols U)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlo : (1 - ε) • (1 : Matrix γ γ ℝ) ≤ Uᵀ * Ψ * Ψᵀ * U)
    (hhi : Uᵀ * Ψ * Ψᵀ * U ≤ (1 + ε) • (1 : Matrix γ γ ℝ))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ LinearMap.range (Matrix.toEuclideanLin U)) :
    (1 - ε) * ‖x‖ ≤ ‖Matrix.toEuclideanLin Ψᵀ x‖ ∧
      ‖Matrix.toEuclideanLin Ψᵀ x‖ ≤ (1 + ε) * ‖x‖ := by
  rcases hx with ⟨v, rfl⟩
  have hnorm_v : ‖Matrix.toEuclideanLin U v‖ = ‖v‖ := hU.norm_toEuclideanLin v
  have hquad := norm_sq_toEuclideanLin_transpose_mul Ψ U v
  have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  have h1 : (1 - ε) * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)‖ ^ 2 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hlo)).2 v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv, ← hquad] at hq
    linarith
  have h2 : ‖Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hhi)).2 v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv, ← hquad] at hq
    linarith
  rw [hnorm_v]
  have hlo_sq :
      ((1 - ε) * ‖v‖) ^ 2 ≤ ‖Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)‖ ^ 2 := by
    have h1e : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
    calc ((1 - ε) * ‖v‖) ^ 2 = (1 - ε) ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ (1 - ε) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h1e (sq_nonneg _)
      _ ≤ _ := h1
  have hhi_sq :
      ‖Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)‖ ^ 2 ≤ ((1 + ε) * ‖v‖) ^ 2 := by
    have h1e : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
    calc ‖Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)‖ ^ 2
        ≤ (1 + ε) * ‖v‖ ^ 2 := h2
      _ ≤ (1 + ε) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h1e (sq_nonneg _)
      _ = ((1 + ε) * ‖v‖) ^ 2 := by ring
  constructor
  · nlinarith [norm_nonneg (Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)),
      mul_nonneg (sub_nonneg.mpr hε1) (norm_nonneg v)]
  · nlinarith [norm_nonneg (Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin U v)),
      mul_nonneg (by linarith : 0 ≤ 1 + ε) (norm_nonneg v)]

/-- Eigenbasis expansion of the quadratic form `x ⬝ᵥ M *ᵥ x` for a real Hermitian matrix `M`. -/
private lemma dotProduct_mulVec_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ M *ᵥ x =
      ∑ i : n, hM.eigenvalues i * ((hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i) ^ 2 := by
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hq : x ⬝ᵥ M *ᵥ x = inner ℝ (Matrix.toEuclideanLin M u) u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, Matrix.toLpLin_apply]
  rw [hq, ← hM.eigenvectorBasis.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : (hM.eigenvectorBasis.repr (Matrix.toEuclideanLin M u)).ofLp i =
      hM.eigenvalues i * (hM.eigenvectorBasis.repr u).ofLp i := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    have hsymm : (Matrix.toEuclideanLin M).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    rw [← hsymm (hM.eigenvectorBasis i) u]
    have hev : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
        hM.eigenvalues i • hM.eigenvectorBasis i := by
      apply PiLp.ext
      intro j
      simpa [Matrix.toLpLin_apply] using congrFun (hM.mulVec_eigenvectorBasis i) j
    rw [hev, real_inner_smul_left]
  rw [hrepr]
  ring

/-- Equivalence between two-sided Loewner bounds and all eigenvalues lying in `[a, b]` for a
Hermitian matrix. -/
theorem loewner_bounds_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {a b : ℝ} :
    (a • (1 : Matrix n n ℝ) ≤ M ∧ M ≤ b • (1 : Matrix n n ℝ)) ↔
      ∀ i : n, a ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ b := by
  constructor
  · rintro ⟨hlo, hhi⟩ i
    let v : n → ℝ := (hM.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      exact h1
    have hMv : M *ᵥ v = hM.eigenvalues i • v := by
      simpa [v] using hM.mulVec_eigenvectorBasis i
    have hq_lo := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hlo)).2 v
    have hq_hi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hhi)).2 v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hMv, hv_norm, mul_one] at hq_lo hq_hi
    exact ⟨by linarith, by linarith⟩
  · intro heig
    have hx_form (x : n → ℝ) :
        x ⬝ᵥ x = ∑ i : n, ((hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i) ^ 2 := by
      have h1 : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        simp only [dotProduct, sq]
      rw [h1, ← hM.eigenvectorBasis.repr.norm_map (WithLp.toLp 2 x), EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hlo : (M - a • (1 : Matrix n n ℝ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)), fun x ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_mulVec_eq_sum_eigenvalues hM x, hx_form x, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hi := (heig i).1
      nlinarith [sq_nonneg ((hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i)]
    have hhi : (b • (1 : Matrix n n ℝ) - M).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all b)).sub hM, fun x ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_mulVec_eq_sum_eigenvalues hM x, hx_form x, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hi := (heig i).2
      nlinarith [sq_nonneg ((hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i)]
    exact ⟨Matrix.le_iff.mpr hlo, Matrix.le_iff.mpr hhi⟩

end Papers.arxiv_2608_28094
