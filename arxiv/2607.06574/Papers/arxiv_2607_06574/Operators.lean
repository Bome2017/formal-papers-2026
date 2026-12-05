module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Spectral Graph
   Uncertainty Principles via the Graph Fractional Fourier Transform", arXiv:2607.06574 (v1),
   https://arxiv.org/abs/2607.06574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Vertex and Fractional Spectral Localization Operators in the GFRFT Domain

Formalizes the graph fractional Fourier transform (GFRFT) setup, normalized vertex and
fractional spectral filters, localization operators $\mathbf{D}_f$ and $\mathbf{B}^\alpha_g$,
their square roots, quadratic localization measures $\zeta_f(\mathbf{x})$ and
$\eta^\alpha_g(\mathbf{x})$, and the admissible localization region
$\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g) \subseteq [0, 1]^2$ from
*Spectral Graph Uncertainty Principles via the Graph Fractional Fourier Transform*
(`arXiv:2607.06574v1`).

## Main declarations

- `IsWeightedGraph`, `graphDegree`, `graphLaplacian`, `normalizedGraphLaplacian`:
  weighted undirected graph Laplacians.
- `gfrftMatrix`, `gfrft`, `invGfrft`, `graphFractionalLaplacian`, `gfrftConv`:
  the $\alpha$-th graph fractional Fourier transform $\mathbf{F}^\alpha = \mathbf{Q}
  \mathbf{\Lambda}^\alpha \mathbf{Q}^{\mathrm{H}}$, inverse transform, fractional Laplacian,
  and GFRFT convolution.
- `IsNormalizedFilter`, `vertexLocOp`, `specLocOp`, `vertexLocSqrt`, `specLocSqrt`:
  normalized filters and Hermitian positive semidefinite localization operators.
- `vertexLocOp_isHermitian`, `vertexLocOp_posSemidef`, `vertexLocOp_l2_opNorm`,
  `specLocOp_isHermitian`, `specLocOp_posSemidef`, `specLocOp_l2_opNorm`:
  Hermitian positive semidefiniteness and unit spectral norm of $\mathbf{D}_f$ and
  $\mathbf{B}^\alpha_g$.
- `vertexLocMeasure`, `specLocMeasure`, `admissibleRegion`,
  `admissibleRegion_subset_unitSquare`: quadratic localization forms and admissible pairs.

## Source correspondence

- `one-column.tex:134-162`: `IsWeightedGraph`, `graphDegree`, `graphLaplacian`,
  `normalizedGraphLaplacian`.
- `one-column.tex:164-216`: `gfrftMatrix`, `gfrft`, `invGfrft`, `gfrftMatrix_mem_unitaryGroup`,
  `gfrftMatrix_neg_eq_conjTranspose`, `gfrftMatrix_zero`, `gfrftMatrix_one`,
  `gfrftMatrix_add`, `graphFractionalLaplacian`, `gfrftConv`.
- `one-column.tex:260-315` (Theorem 1, Remark 1):
  `IsNormalizedFilter`, `vertexLocOp`, `specLocOp`, `vertexLocSqrt`, `specLocSqrt`,
  `vertexLocOp_isHermitian`, `vertexLocOp_posSemidef`, `vertexLocOp_l2_opNorm`,
  `specLocOp_isHermitian`, `specLocOp_posSemidef`, `specLocOp_l2_opNorm`,
  `vertexLocMeasure`, `specLocMeasure`, `specLocMeasure_zero`, `specLocMeasure_one`,
  `admissibleRegion`, `admissibleRegion_subset_unitSquare`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2607_06574

section GraphBasics

variable {n : Type*}

/-- A symmetric nonnegative adjacency weight matrix on a vertex set `n`. -/
structure IsWeightedGraph (W : Matrix n n ℝ) : Prop where
  /-- Symmetry of edge weights: `w_{ij} = w_{ji}`. -/
  symm : W.IsSymm
  /-- Nonnegativity of edge weights: `0 ≤ w_{ij}`. -/
  nonneg : ∀ i j, 0 ≤ W i j

/-- The degree `k_i = ∑ j, W i j` of vertex `i` in a weighted graph `W`. -/
def graphDegree [Fintype n] (W : Matrix n n ℝ) (i : n) : ℝ :=
  ∑ j : n, W i j

/-- Definitional expansion of `graphDegree`. -/
theorem graphDegree_def [Fintype n] (W : Matrix n n ℝ) (i : n) :
    graphDegree W i = ∑ j : n, W i j := by rfl

/-- In a weighted graph with nonnegative weights, every vertex degree is nonnegative. -/
theorem IsWeightedGraph.degree_nonneg [Fintype n] {W : Matrix n n ℝ}
    (hW : IsWeightedGraph W) (i : n) :
    0 ≤ graphDegree W i :=
  Finset.sum_nonneg fun j _ ↦ hW.nonneg i j

end GraphBasics

section GraphLaplacian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The combinatorial graph Laplacian `L = diagonal (graphDegree W) - W`. -/
def graphLaplacian (W : Matrix n n ℝ) : Matrix n n ℝ :=
  diagonal (graphDegree W) - W

/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def (W : Matrix n n ℝ) :
    graphLaplacian W = diagonal (graphDegree W) - W := by rfl

/-- The combinatorial graph Laplacian of a symmetric weight matrix is symmetric. -/
theorem IsWeightedGraph.isSymm_graphLaplacian {W : Matrix n n ℝ} (hW : IsWeightedGraph W) :
    (graphLaplacian W).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [graphLaplacian, hij, Ne.symm hij, hW.symm.apply i j]

/-- The combinatorial graph Laplacian is positive semidefinite. -/
theorem IsWeightedGraph.posSemidef_graphLaplacian {W : Matrix n n ℝ} (hW : IsWeightedGraph W) :
    (graphLaplacian W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (graphLaplacian W).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hW.isSymm_graphLaplacian
  refine ⟨hHerm, fun x ↦ ?_⟩
  have hquad :
      (2 : ℝ) * (star x ⬝ᵥ graphLaplacian W *ᵥ x) =
        ∑ i : n, ∑ j : n, W i j * (x i - x j) ^ 2 := by
    have hdiag :
        star x ⬝ᵥ graphLaplacian W *ᵥ x =
          ∑ i : n, x i * (∑ j : n, W i j * x i - ∑ j : n, W i j * x j) := by
      rw [star_trivial, graphLaplacian_def, sub_mulVec]
      simp only [dotProduct, Pi.sub_apply, mulVec, diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, graphDegree, Finset.sum_mul]
    rw [hdiag]
    have h1 :
        ∑ i : n, x i * (∑ j : n, W i j * x i - ∑ j : n, W i j * x j) =
          ∑ i : n, ∑ j : n, W i j * x i ^ 2 - ∑ i : n, ∑ j : n, W i j * (x i * x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· - ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        ∑ i : n, ∑ j : n, W i j * x j ^ 2 = ∑ i : n, ∑ j : n, W i j * x i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hW.symm.apply i j]
    have h3 :
        ∑ i : n, ∑ j : n, W i j * (x i - x j) ^ 2 =
          ∑ i : n, ∑ j : n, W i j * x i ^ 2 + ∑ i : n, ∑ j : n, W i j * x j ^ 2 -
            2 * ∑ i : n, ∑ j : n, W i j * (x i * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hsum_nonneg : 0 ≤ ∑ i : n, ∑ j : n, W i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (sq_nonneg _)
  linarith

/-- The normalized graph Laplacian `K⁻¹/² L K⁻¹/²`, where `K = diagonal (graphDegree W)`. -/
def normalizedGraphLaplacian (W : Matrix n n ℝ) : Matrix n n ℝ :=
  let KinvSqrt := diagonal (fun i ↦ (Real.sqrt (graphDegree W i))⁻¹)
  KinvSqrt * graphLaplacian W * KinvSqrt

/-- Definitional expansion of `normalizedGraphLaplacian`. -/
theorem normalizedGraphLaplacian_def (W : Matrix n n ℝ) :
    normalizedGraphLaplacian W =
      diagonal (fun i ↦ (Real.sqrt (graphDegree W i))⁻¹) * graphLaplacian W *
        diagonal (fun i ↦ (Real.sqrt (graphDegree W i))⁻¹) := by rfl

/-- The normalized graph Laplacian of a weighted undirected graph is positive semidefinite. -/
theorem IsWeightedGraph.posSemidef_normalizedGraphLaplacian {W : Matrix n n ℝ}
    (hW : IsWeightedGraph W) : (normalizedGraphLaplacian W).PosSemidef := by
  let D := diagonal (fun i ↦ (Real.sqrt (graphDegree W i))⁻¹)
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have heq : normalizedGraphLaplacian W = Dᴴ * graphLaplacian W * D := by
    rw [hD, normalizedGraphLaplacian_def]
  rw [heq]
  exact hW.posSemidef_graphLaplacian.conjTranspose_mul_mul_same D

/-- The $\alpha$-th graph fractional Fourier transform (GFRFT) matrix
$\mathbf{F}^\alpha = \mathbf{Q} \mathbf{\Lambda}^\alpha \mathbf{Q}^{\mathrm{H}}$
associated with unitary spectral eigenvectors `Q` and eigenphases `θ : n → ℝ` of
$\mathbf{U}^{\mathrm{H}}$ ($\lambda_j = e^{\mathrm{i} \theta_j}$,
$\lambda_j^\alpha = e^{\mathrm{i} \alpha \theta_j}$). -/
def gfrftMatrix (Q : Matrix n n ℂ) (θ : n → ℝ) (α : ℝ) : Matrix n n ℂ :=
  Q * diagonal (fun i ↦ Complex.exp (Complex.I * (α : ℂ) * (θ i : ℂ))) * Qᴴ

/-- Definitional expansion of `gfrftMatrix`. -/
theorem gfrftMatrix_def (Q : Matrix n n ℂ) (θ : n → ℝ) (α : ℝ) :
    gfrftMatrix Q θ α =
      Q * diagonal (fun i ↦ Complex.exp (Complex.I * (α : ℂ) * (θ i : ℂ))) * Qᴴ := by rfl

/-- For unitary `Q`, the GFRFT matrix $\mathbf{F}^\alpha$ is unitary for every
$\alpha \in \mathbb{R}$. -/
theorem gfrftMatrix_mem_unitaryGroup {Q : Matrix n n ℂ} (hQ : Q ∈ unitaryGroup n ℂ)
    (θ : n → ℝ) (α : ℝ) : gfrftMatrix Q θ α ∈ unitaryGroup n ℂ := by
  have hQ1 : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQ2 : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  let d : n → ℂ := fun i ↦ Complex.exp (Complex.I * (α : ℂ) * (θ i : ℂ))
  let D : Matrix n n ℂ := diagonal d
  have hD : D * Dᴴ = 1 := by
    rw [← diagonal_one]
    have hD_conj : Dᴴ = diagonal (star d) := diagonal_conjTranspose d
    rw [hD_conj, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    dsimp [d]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have harg :
        Complex.I * (α : ℂ) * (θ i : ℂ) +
          starRingEnd ℂ (Complex.I * (α : ℂ) * (θ i : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [harg, Complex.exp_zero]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  change gfrftMatrix Q θ α * (gfrftMatrix Q θ α)ᴴ = 1
  calc
    (Q * D * Qᴴ) * (Q * D * Qᴴ)ᴴ
        = Q * D * (Qᴴ * Q) * Dᴴ * Qᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Q * (D * Dᴴ) * Qᴴ := by
          rw [hQ2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hQ1]

/-- The inverse GFRFT matrix $\mathbf{F}^{-\alpha}$ equals $(\mathbf{F}^\alpha)^{\mathrm{H}}$. -/
theorem gfrftMatrix_neg_eq_conjTranspose (Q : Matrix n n ℂ) (θ : n → ℝ) (α : ℝ) :
    gfrftMatrix Q θ (-α) = (gfrftMatrix Q θ α)ᴴ := by
  have hdiag :
      (diagonal (fun i ↦ Complex.exp (Complex.I * (α : ℂ) * (θ i : ℂ))))ᴴ =
        diagonal (fun i ↦ Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (θ i : ℂ))) := by
    ext i j
    simp only [conjTranspose_apply, diagonal_apply, star_def]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg]
      congr 1
      ring
    · simp [hij, Ne.symm hij]
  calc
    gfrftMatrix Q θ (-α)
        = Q * (diagonal (fun i ↦ Complex.exp (Complex.I * (α : ℂ) * (θ i : ℂ))))ᴴ * Qᴴ := by
          rw [gfrftMatrix_def, hdiag]
    _ = (gfrftMatrix Q θ α)ᴴ := by
          simp only [gfrftMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_assoc]

/-- At $\alpha = 0$, the GFRFT matrix reduces to the identity matrix $\mathbf{I}$. -/
@[simp]
theorem gfrftMatrix_zero {Q : Matrix n n ℂ} (hQ : Q ∈ unitaryGroup n ℂ) (θ : n → ℝ) :
    gfrftMatrix Q θ 0 = 1 := by
  have hQ1 : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  simp [gfrftMatrix_def, diagonal_one, hQ1]

/-- At $\alpha = 1$, the GFRFT matrix recovers the GFT matrix $\mathbf{U}^{\mathrm{H}} =
\mathbf{Q} \mathbf{\Lambda} \mathbf{Q}^{\mathrm{H}}$. -/
theorem gfrftMatrix_one (Q : Matrix n n ℂ) (θ : n → ℝ) :
    gfrftMatrix Q θ 1 = Q * diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) * Qᴴ := by
  simp [gfrftMatrix_def]

/-- Additive group law for the GFRFT matrix: $\mathbf{F}^{\alpha + \beta} =
\mathbf{F}^\alpha \mathbf{F}^\beta$. -/
theorem gfrftMatrix_add {Q : Matrix n n ℂ} (hQ : Q ∈ unitaryGroup n ℂ) (θ : n → ℝ) (α β : ℝ) :
    gfrftMatrix Q θ (α + β) = gfrftMatrix Q θ α * gfrftMatrix Q θ β := by
  have hQ2 : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  let Dα := diagonal (fun i ↦ Complex.exp (Complex.I * (α : ℂ) * (θ i : ℂ)))
  let Dβ := diagonal (fun i ↦ Complex.exp (Complex.I * (β : ℂ) * (θ i : ℂ)))
  have hD :
      diagonal (fun i ↦ Complex.exp (Complex.I * ((α + β : ℝ) : ℂ) * (θ i : ℂ))) = Dα * Dβ := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    gfrftMatrix Q θ (α + β) = Q * (Dα * Dβ) * Qᴴ := by rw [gfrftMatrix_def, hD]
    _ = Q * Dα * (Qᴴ * Q) * Dβ * Qᴴ := by
          rw [hQ2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (Q * Dα * Qᴴ) * (Q * Dβ * Qᴴ) := by simp only [Matrix.mul_assoc]

/-- The $\alpha$-th GFRFT of a graph signal `x : EuclideanSpace ℂ n`. -/
def gfrft (F : Matrix n n ℂ) (x : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  F.toEuclideanLin x

/-- Definitional expansion of `gfrft`. -/
theorem gfrft_def (F : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    gfrft F x = F.toEuclideanLin x := by rfl

/-- The inverse GFRFT $\mathbf{F}^{-\alpha} \hat{\bm{x}} =
(\mathbf{F}^\alpha)^{\mathrm{H}} \hat{\bm{x}}$. -/
def invGfrft (F : Matrix n n ℂ) (xHat : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  Fᴴ.toEuclideanLin xHat

/-- Definitional expansion of `invGfrft`. -/
theorem invGfrft_def (F : Matrix n n ℂ) (xHat : EuclideanSpace ℂ n) :
    invGfrft F xHat = Fᴴ.toEuclideanLin xHat := by rfl

/-- For unitary `F`, `invGfrft F (gfrft F x) = x`. -/
@[simp]
theorem invGfrft_gfrft {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    invGfrft F (gfrft F x) = x := by
  have hF2 : Fᴴ * F = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hF
  apply WithLp.ofLp_injective 2
  simp [invGfrft, gfrft, toLpLin_apply, mulVec_mulVec, hF2]

/-- For unitary `F`, `gfrft F` preserves Euclidean norm: `‖gfrft F x‖ = ‖x‖`. -/
@[simp]
theorem norm_gfrft {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    ‖gfrft F x‖ = ‖x‖ := by
  have hF2 : Fᴴ * F = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hF
  have hsq : ‖gfrft F x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner : ⟪gfrft F x, gfrft F x⟫_ℂ = ⟪x, x⟫_ℂ := by
      simpa [gfrft, hF2] using F.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  nlinarith [norm_nonneg (gfrft F x), norm_nonneg x]

/-- The graph fractional Laplacian matrix $\bm{\mathcal{L}}^\alpha =
\mathbf{F}^{-\alpha} \mathbf{\Xi}^\alpha \mathbf{F}^\alpha$ where $\mathbf{\Xi}^\alpha =
\mathrm{diag}(\xi_1^\alpha, \dots, \xi_N^\alpha)$ (`0 ^ α = 0` for `α > 0` via `Real.rpow`). -/
def graphFractionalLaplacian (F : Matrix n n ℂ) (ξ : n → ℝ) (α : ℝ) : Matrix n n ℂ :=
  Fᴴ * diagonal (fun i ↦ ((Real.rpow (ξ i) α : ℝ) : ℂ)) * F

/-- Definitional expansion of `graphFractionalLaplacian`. -/
theorem graphFractionalLaplacian_def (F : Matrix n n ℂ) (ξ : n → ℝ) (α : ℝ) :
    graphFractionalLaplacian F ξ α =
      Fᴴ * diagonal (fun i ↦ ((Real.rpow (ξ i) α : ℝ) : ℂ)) * F := by rfl

/-- The GFRFT-based convolution $\bm{x} \ast_\alpha \bm{y} :=
\mathbf{F}^{-\alpha}(\hat{\bm{x}} \circ \hat{\bm{y}})$. -/
def gfrftConv (F : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  invGfrft F (WithLp.toLp 2 (fun i ↦ (gfrft F x).ofLp i * (gfrft F y).ofLp i))

/-- Definitional expansion of `gfrftConv`. -/
theorem gfrftConv_def (F : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    gfrftConv F x y =
      invGfrft F (WithLp.toLp 2 (fun i ↦ (gfrft F x).ofLp i * (gfrft F y).ofLp i)) := by rfl

end GraphLaplacian

/-! ### Normalized Filters, Localization Operators, and Theorem 1 -/

section FilterBasics

variable {n : Type*}

/-- A real filter `f : n → ℝ` is normalized if `0 ≤ f i ≤ 1` for all `i` and `max_i f i = 1`
(attained at some coordinate, equivalently `‖f‖ = 1` on finite vertex sets). -/
structure IsNormalizedFilter (f : n → ℝ) : Prop where
  /-- Pointwise nonnegativity: `0 ≤ f i`. -/
  nonneg : ∀ i, 0 ≤ f i
  /-- Pointwise upper bound: `f i ≤ 1`. -/
  le_one : ∀ i, f i ≤ 1
  /-- Maximum coordinate attainment: `∃ i, f i = 1`. -/
  exists_eq_one : ∃ i, f i = 1

/-- Any normalized filter satisfies `f i ∈ [0, 1]`. -/
theorem IsNormalizedFilter.mem_Icc {f : n → ℝ} (hf : IsNormalizedFilter f) (i : n) :
    f i ∈ Set.Icc 0 1 :=
  ⟨hf.nonneg i, hf.le_one i⟩

/-- On a finite vertex set, any normalized filter has sup-norm `‖f‖ = 1`. -/
theorem IsNormalizedFilter.norm_eq_one [Fintype n] {f : n → ℝ} (hf : IsNormalizedFilter f) :
    ‖f‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hf.nonneg i)]
    exact hf.le_one i
  · obtain ⟨i, hi⟩ := hf.exists_eq_one
    calc
      (1 : ℝ) = ‖f i‖ := by simp [hi]
      _ ≤ ‖f‖ := norm_le_pi_norm f i

/-- The vertex-domain localization operator $\mathbf{D}_f = \mathrm{diag}(\mathbf{f}) \in
\mathbb{C}^{N \times N}$. -/
def vertexLocOp [DecidableEq n] (f : n → ℝ) : Matrix n n ℂ :=
  diagonal (fun i ↦ (f i : ℂ))

/-- Definitional expansion of `vertexLocOp`. -/
theorem vertexLocOp_def [DecidableEq n] (f : n → ℝ) :
    vertexLocOp f = diagonal (fun i ↦ (f i : ℂ)) := by rfl

/-- Entrywise evaluation of `vertexLocOp`. -/
@[simp]
theorem vertexLocOp_apply [DecidableEq n] (f : n → ℝ) (i j : n) :
    vertexLocOp f i j = if i = j then (f i : ℂ) else 0 := by
  simp [vertexLocOp, diagonal_apply]

/-- Action of `vertexLocOp f` on a signal `x` via the Hadamard product `(f • x)`. -/
theorem vertexLocOp_mulVec [Fintype n] [DecidableEq n] (f : n → ℝ) (x : n → ℂ) :
    vertexLocOp f *ᵥ x = fun i ↦ (f i : ℂ) * x i := by
  ext i
  simp [vertexLocOp, mulVec_diagonal]

/-- The square root $\mathbf{D}_f^{1/2} = \mathrm{diag}(\sqrt{f_1}, \dots, \sqrt{f_N})$ of the
vertex localization operator for `0 ≤ f i`. -/
def vertexLocSqrt [DecidableEq n] (f : n → ℝ) : Matrix n n ℂ :=
  diagonal (fun i ↦ (Real.sqrt (f i) : ℂ))

/-- Definitional expansion of `vertexLocSqrt`. -/
theorem vertexLocSqrt_def [DecidableEq n] (f : n → ℝ) :
    vertexLocSqrt f = diagonal (fun i ↦ (Real.sqrt (f i) : ℂ)) := by rfl

/-- `vertexLocSqrt f` is Hermitian for any real filter `f`. -/
theorem vertexLocSqrt_isHermitian [DecidableEq n] (f : n → ℝ) :
    (vertexLocSqrt f).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [vertexLocSqrt]
  · simp [vertexLocSqrt, hij, Ne.symm hij]

/-- For `0 ≤ f i`, `(vertexLocSqrt f) * (vertexLocSqrt f) = vertexLocOp f`. -/
theorem vertexLocSqrt_mul_self [Fintype n] [DecidableEq n] {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    vertexLocSqrt f * vertexLocSqrt f = vertexLocOp f := by
  rw [vertexLocSqrt_def, diagonal_mul_diagonal, vertexLocOp_def]
  refine congrArg diagonal (funext fun i ↦ ?_)
  exact_mod_cast Real.mul_self_sqrt (hf i)

/-- **Theorem 1 (part 1a)**: The vertex localization operator $\mathbf{D}_f$ is Hermitian. -/
theorem vertexLocOp_isHermitian [DecidableEq n] (f : n → ℝ) :
    (vertexLocOp f).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [vertexLocOp]
  · simp [vertexLocOp, hij, Ne.symm hij]

/-- **Theorem 1 (part 1b)**: For `0 ≤ f i`, the vertex localization operator $\mathbf{D}_f$ is
positive semidefinite. -/
theorem vertexLocOp_posSemidef [DecidableEq n] {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (vertexLocOp f).PosSemidef := by
  rw [vertexLocOp_def, Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hf i

/-- **Theorem 1 (part 1c)**: For a normalized filter `f`, the Euclidean spectral norm of
$\mathbf{D}_f$ equals `1`. -/
theorem vertexLocOp_l2_opNorm [Fintype n] [DecidableEq n] {f : n → ℝ}
    (hf : IsNormalizedFilter f) : ‖vertexLocOp f‖ = 1 := by
  rw [vertexLocOp_def, l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hf.nonneg i)]
    exact hf.le_one i
  · obtain ⟨i, hi⟩ := hf.exists_eq_one
    calc
      (1 : ℝ) = ‖(f i : ℂ)‖ := by simp [hi]
      _ ≤ ‖fun j ↦ (f j : ℂ)‖ := norm_le_pi_norm (fun j ↦ (f j : ℂ)) i

end FilterBasics

section SpectralLocalizationOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The graph fractional spectral localization operator
$\mathbf{B}^\alpha_g = \mathbf{F}^{-\alpha} \mathbf{D}_{\hat{g}} \mathbf{F}^\alpha =
(\mathbf{F}^\alpha)^{\mathrm{H}} \mathbf{D}_{\hat{g}} \mathbf{F}^\alpha$. -/
def specLocOp (F : Matrix n n ℂ) (gHat : n → ℝ) : Matrix n n ℂ :=
  Fᴴ * vertexLocOp gHat * F

/-- Definitional expansion of `specLocOp`. -/
theorem specLocOp_def (F : Matrix n n ℂ) (gHat : n → ℝ) :
    specLocOp F gHat = Fᴴ * vertexLocOp gHat * F := by rfl

/-- The GFRFT convolution formula $\mathbf{B}^\alpha_g \bm{x} = \bm{g} \ast_\alpha \bm{x}$
when $\hat{\bm{g}} = \mathbf{F}^\alpha \bm{g}$ is real-valued. -/
theorem specLocOp_toEuclideanLin_eq_gfrftConv (F : Matrix n n ℂ) (gHat : n → ℝ)
    (g x : EuclideanSpace ℂ n) (hg : ∀ i, (gfrft F g).ofLp i = (gHat i : ℂ)) :
    (specLocOp F gHat).toEuclideanLin x = gfrftConv F g x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [specLocOp, gfrftConv, invGfrft, gfrft, toLpLin_apply, Matrix.mul_assoc,
    ← mulVec_mulVec, vertexLocOp_mulVec]
  congr 1
  ext j
  exact congrArg₂ (· * ·) (hg j).symm rfl

/-- The Hermitian positive semidefinite square root
$(\mathbf{B}^\alpha_g)^{1/2} = (\mathbf{F}^\alpha)^{\mathrm{H}} \mathbf{D}_{\hat{g}}^{1/2}
\mathbf{F}^\alpha$ of $\mathbf{B}^\alpha_g$. -/
def specLocSqrt (F : Matrix n n ℂ) (gHat : n → ℝ) : Matrix n n ℂ :=
  Fᴴ * vertexLocSqrt gHat * F

/-- Definitional expansion of `specLocSqrt`. -/
theorem specLocSqrt_def (F : Matrix n n ℂ) (gHat : n → ℝ) :
    specLocSqrt F gHat = Fᴴ * vertexLocSqrt gHat * F := by rfl

/-- `specLocSqrt F gHat` is Hermitian for any `F` and real `gHat`. -/
theorem specLocSqrt_isHermitian (F : Matrix n n ℂ) (gHat : n → ℝ) :
    (specLocSqrt F gHat).IsHermitian := by
  rw [Matrix.IsHermitian, specLocSqrt_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (vertexLocSqrt_isHermitian gHat).eq, Matrix.mul_assoc]

/-- For unitary `F` and `0 ≤ gHat i`, `(specLocSqrt F gHat) * (specLocSqrt F gHat) =
specLocOp F gHat`. -/
theorem specLocSqrt_mul_self {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i) :
    specLocSqrt F gHat * specLocSqrt F gHat = specLocOp F gHat := by
  have hF1 : F * Fᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hF
  calc
    specLocSqrt F gHat * specLocSqrt F gHat
        = Fᴴ * (vertexLocSqrt gHat * ((F * Fᴴ) * (vertexLocSqrt gHat * F))) := by
          simp only [specLocSqrt_def, Matrix.mul_assoc]
    _ = Fᴴ * ((vertexLocSqrt gHat * vertexLocSqrt gHat) * F) := by
          rw [hF1, Matrix.one_mul, Matrix.mul_assoc]
    _ = specLocOp F gHat := by
          rw [vertexLocSqrt_mul_self hg]
          simp only [specLocOp_def, Matrix.mul_assoc]

/-- **Theorem 1 (part 2a)**: The fractional spectral localization operator $\mathbf{B}^\alpha_g$
is Hermitian. -/
theorem specLocOp_isHermitian (F : Matrix n n ℂ) (gHat : n → ℝ) :
    (specLocOp F gHat).IsHermitian := by
  rw [Matrix.IsHermitian, specLocOp_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (vertexLocOp_isHermitian gHat).eq, Matrix.mul_assoc]

/-- **Theorem 1 (part 2b)**: For `0 ≤ gHat i`, the fractional spectral localization operator
$\mathbf{B}^\alpha_g$ is positive semidefinite. -/
theorem specLocOp_posSemidef (F : Matrix n n ℂ) {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i) :
    (specLocOp F gHat).PosSemidef := by
  rw [specLocOp_def]
  exact (vertexLocOp_posSemidef hg).conjTranspose_mul_mul_same F

/-- **Theorem 1 (part 2c)**: For unitary `F` and a normalized spectral filter `gHat`, the
Euclidean spectral norm of $\mathbf{B}^\alpha_g$ equals `1`. -/
theorem specLocOp_l2_opNorm {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : IsNormalizedFilter gHat) :
    ‖specLocOp F gHat‖ = 1 := by
  let u : unitary (Matrix n n ℂ) := ⟨F, hF⟩
  have hspec : specLocOp F gHat = (star u : Matrix n n ℂ) * vertexLocOp gHat * (u : Matrix n n ℂ) :=
    rfl
  rw [hspec, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul,
    vertexLocOp_l2_opNorm hg]

/-- The vertex localization quadratic form
$\zeta_f(\mathbf{x}) :=
\frac{\mathbf{x}^{\mathrm{H}} \mathbf{D}_f \mathbf{x}}{\|\mathbf{x}\|_2^2}$. -/
def vertexLocMeasure (f : n → ℝ) (x : EuclideanSpace ℂ n) : ℝ :=
  (⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2

/-- Definitional expansion of `vertexLocMeasure`. -/
theorem vertexLocMeasure_def (f : n → ℝ) (x : EuclideanSpace ℂ n) :
    vertexLocMeasure f x = (⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2 := by rfl

/-- Explicit coordinate sum formula for `vertexLocMeasure`. -/
theorem vertexLocMeasure_eq_sum (f : n → ℝ) (x : EuclideanSpace ℂ n) :
    vertexLocMeasure f x = (∑ i : n, f i * ‖x.ofLp i‖ ^ 2) / ‖x‖ ^ 2 := by
  rw [vertexLocMeasure_def]
  congr 1
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, vertexLocOp_mulVec,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ((f i : ℂ) * x.ofLp i) * starRingEnd ℂ (x.ofLp i) =
      (f i : ℂ) * (x.ofLp i * starRingEnd ℂ (x.ofLp i)) := by ring
  rw [hmul, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- For a unit signal `‖x‖ = 1`, `vertexLocMeasure f x` simplifies to the quadratic form. -/
theorem vertexLocMeasure_of_norm_eq_one (f : n → ℝ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    vertexLocMeasure f x = (⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ).re := by
  simp [vertexLocMeasure_def, hx]

/-- For `0 ≤ f i ≤ 1`, `vertexLocMeasure f x` lies in `[0, 1]` for every `x`. -/
theorem vertexLocMeasure_mem_Icc {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (x : EuclideanSpace ℂ n) : vertexLocMeasure f x ∈ Set.Icc 0 1 := by
  rw [vertexLocMeasure_eq_sum]
  have hnum_nonneg : 0 ≤ ∑ i : n, f i * ‖x.ofLp i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf0 i) (sq_nonneg _)
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : n, ‖x.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hnum_le : ∑ i : n, f i * ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hnorm_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [hf1 i, sq_nonneg ‖x.ofLp i‖]
  refine ⟨div_nonneg hnum_nonneg (sq_nonneg _), ?_⟩
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · exact (div_le_one (sq_pos_of_ne_zero hx)).mpr hnum_le

/-- The fractional spectral localization quadratic form
$\eta^\alpha_g(\mathbf{x}) :=
\frac{\mathbf{x}^{\mathrm{H}} \mathbf{B}^\alpha_g \mathbf{x}}{\|\mathbf{x}\|_2^2}$. -/
def specLocMeasure (F : Matrix n n ℂ) (gHat : n → ℝ) (x : EuclideanSpace ℂ n) : ℝ :=
  (⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2

/-- Definitional expansion of `specLocMeasure`. -/
theorem specLocMeasure_def (F : Matrix n n ℂ) (gHat : n → ℝ) (x : EuclideanSpace ℂ n) :
    specLocMeasure F gHat x = (⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2 := by rfl

/-- Reduction of `specLocMeasure` to the vertex measure of the transformed signal `gfrft F x`
when `F` is unitary. -/
theorem specLocMeasure_eq_vertexLocMeasure_gfrft {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    (gHat : n → ℝ) (x : EuclideanSpace ℂ n) :
    specLocMeasure F gHat x = vertexLocMeasure gHat (gfrft F x) := by
  rw [specLocMeasure_def, vertexLocMeasure_def, norm_gfrft hF x]
  congr 2
  exact (F.inner_toEuclideanLin_toEuclideanLin (vertexLocOp gHat) x).symm

/-- For a unit signal `‖x‖ = 1`, `specLocMeasure F gHat x` simplifies to the quadratic form. -/
theorem specLocMeasure_of_norm_eq_one (F : Matrix n n ℂ) (gHat : n → ℝ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    specLocMeasure F gHat x = (⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ).re := by
  simp [specLocMeasure_def, hx]

/-- For unitary `F` and `0 ≤ gHat i ≤ 1`, `specLocMeasure F gHat x` lies in `[0, 1]`. -/
theorem specLocMeasure_mem_Icc {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1)
    (x : EuclideanSpace ℂ n) : specLocMeasure F gHat x ∈ Set.Icc 0 1 := by
  rw [specLocMeasure_eq_vertexLocMeasure_gfrft hF]
  exact vertexLocMeasure_mem_Icc hg0 hg1 _

/-- **Remark 1 (part 1)**: At $\alpha = 0$, $\mathbf{B}^0_g = \mathbf{D}_{\hat{g}}$ and
$\eta^0_g(\mathbf{x}) = \zeta_{\hat{g}}(\mathbf{x})$ is a purely vertex-domain measure. -/
theorem specLocOp_zero {Q : Matrix n n ℂ} (hQ : Q ∈ unitaryGroup n ℂ) (θ : n → ℝ) (gHat : n → ℝ) :
    specLocOp (gfrftMatrix Q θ 0) gHat = vertexLocOp gHat := by
  simp [specLocOp_def, gfrftMatrix_zero hQ]

/-- **Remark 1 (part 2)**: At $\alpha = 1$, $\mathbf{B}^1_g$ coincides with the classical
GFT spectral localization operator $\mathbf{U} \mathbf{D}_{\hat{g}} \mathbf{U}^{\mathrm{H}}$
where $\mathbf{U}^{\mathrm{H}} = \mathbf{Q} \mathbf{\Lambda} \mathbf{Q}^{\mathrm{H}}$. -/
theorem specLocOp_one (Q : Matrix n n ℂ) (θ : n → ℝ) (gHat : n → ℝ) :
    specLocOp (gfrftMatrix Q θ 1) gHat =
      (gfrftMatrix Q θ 1)ᴴ * vertexLocOp gHat * gfrftMatrix Q θ 1 := by rfl

/-- The set of achievable vertex-fractional spectral localization pairs
$\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g) :=
\{ (\zeta_f(\mathbf{x}), \eta^\alpha_g(\mathbf{x})) \mid \|\mathbf{x}\|_2 = 1 \}$. -/
def admissibleRegion (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ (vertexLocMeasure f x, specLocMeasure F gHat x) = p}

/-- Definitional expansion of `admissibleRegion`. -/
theorem admissibleRegion_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    admissibleRegion f F gHat =
      {p | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
        (vertexLocMeasure f x, specLocMeasure F gHat x) = p} := by rfl

/-- Membership characterization for `admissibleRegion`. -/
@[simp, grind =]
theorem mem_admissibleRegion_iff {f : n → ℝ} {F : Matrix n n ℂ} {gHat : n → ℝ} {p : ℝ × ℝ} :
    p ∈ admissibleRegion f F gHat ↔
      ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ (vertexLocMeasure f x, specLocMeasure F gHat x) = p := by
  rfl

/-- Every achievable localization pair in $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$ lies in
the unit square `[0, 1] ×ˢ [0, 1]`. -/
theorem admissibleRegion_subset_unitSquare {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) :
    admissibleRegion f F gHat ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro p ⟨x, _, rfl⟩
  exact ⟨vertexLocMeasure_mem_Icc hf0 hf1 x, specLocMeasure_mem_Icc hF hg0 hg1 x⟩

end SpectralLocalizationOperators

end Papers.arxiv_2607_06574
