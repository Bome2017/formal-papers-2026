module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bethan Evans, Benjamin Etheridge, Stephen Roberts, and Jared Tanner, "Model Merging by
Output-Space Projection", arXiv:2605.29101 (v1), https://arxiv.org/abs/2605.29101. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_29101.Network

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Compactness.Compact

/-!
# Diagonal Mask Model Merging as a Convex Quadratic Programme

Formalizes Section 3 (`qp.tex`, lines 1–60) of Evans,
Etheridge, Roberts, and Tanner (*Model Merging by Output-Space Projection*, `arXiv:2605.29101v1`):

1. **Diagonal mask parameterization (`diagMaskResidual`, `diagMergedEval`)**:
   applying row-wise diagonal masks $D_k = \diag(d^{(k)}) \in \mathbb{R}^{r \times r}$ to $K$
   fine-tuned weight residuals $\delta_N^{(k)}$ at layer $N$ yields
   $\delta_{\mathrm{merge}}(\mathbf{d}) = \sum_{k=0}^{K-1} D_k \delta_N^{(k)}$ and merged output
   $h_{\mathrm{merge}}(x; \mathbf{d}) = L (W_N + \delta_{\mathrm{merge}}(\mathbf{d})) Z x$.
2. **Design matrix and quadratic objective (`diagSampleMatrix`, `diagLoss`, `diagHessian`,
   `diagGrad`)**:
   forming hidden residuals $r_{k, j} = \delta_N^{(k)} Z x_j$, model blocks
   $A_{k, j} = L \diag(r_{k, j})$, and stacked matrices
   $A_j = [A_{0, j} \;\cdots\; A_{K-1, j}]$, proving the output-linearity identity
   $h_{\mathrm{merge}}(x_j; \mathbf{d}) - y_j = A_j \mathbf{d} + b_j$, the exact quadratic
   expansion $\mathcal{J}(\mathbf{d}) = \frac{1}{2} \mathbf{d}^\top H \mathbf{d} + g^\top
   \mathbf{d} + \sum_j \|b_j\|^2$ with $H = 2 \sum_j A_j^\top A_j \succeq 0$ and
   $g = 2 \sum_j A_j^\top b_j$, convexity over any convex set $\mathcal{C}$, variational KKT
   optimality, strict convexity / uniqueness for $H \succ 0$, and attainment on box constraints
   $[0, 1]^{K \times r}$.
3. **Subsumed merging heuristics**:
   exact recovery and loss bounds for Task Arithmetic ($D_k = \lambda_k I$), Model Soups
   ($D_k = \frac{1}{K} I$), row-uniform DARE ($D_k = \diag(m^{(k)} / p)$), and TIES sign-based
   pruning, together with strict expressivity separation between element-wise Hadamard masks and
   row-wise diagonal masks.

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.diagMaskResidual`,
  `Papers.arxiv_2605_29101.ModelMerging.diagMergedEval`,
  `Papers.arxiv_2605_29101.ModelMerging.hiddenResidual`,
  `Papers.arxiv_2605_29101.ModelMerging.diagModelBlock`,
  `Papers.arxiv_2605_29101.ModelMerging.diagSampleMatrix`,
  `Papers.arxiv_2605_29101.ModelMerging.diagLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.diagHessian`,
  `Papers.arxiv_2605_29101.ModelMerging.diagGrad`,
  `Papers.arxiv_2605_29101.ModelMerging.boxConstraintSet`.
- `Papers.arxiv_2605_29101.ModelMerging.diagSampleMatrix_toEuclideanLin_eq`,
  `Papers.arxiv_2605_29101.ModelMerging.diagMergedEval_sub_eq`,
  `Papers.arxiv_2605_29101.ModelMerging.diagLoss_eq_quadratic`,
  `Papers.arxiv_2605_29101.ModelMerging.posSemidef_diagHessian`,
  `Papers.arxiv_2605_29101.ModelMerging.convexOn_diagLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.strictConvexOn_diagLoss_of_posDef`,
  `Papers.arxiv_2605_29101.ModelMerging.isMinOn_diagLoss_iff_variational`,
  `Papers.arxiv_2605_29101.ModelMerging.exists_isMinOn_diagLoss_box`.
- `Papers.arxiv_2605_29101.ModelMerging.taskArithmeticMask`,
  `Papers.arxiv_2605_29101.ModelMerging.modelSoupMask`,
  `Papers.arxiv_2605_29101.ModelMerging.rowUniformDareMask`,
  `Papers.arxiv_2605_29101.ModelMerging.tiesMask`,
  `Papers.arxiv_2605_29101.ModelMerging.exists_elementwiseMask_ne_diagMaskResidual`.

## Source correspondence

- `qp.tex`, Section 3 (lines 1–60): Equations (4)–(8)
  and the subsumption of Task Arithmetic, Model Soups, row-uniform DARE, and TIES.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2605_29101.ModelMerging

section DiagonalMaskDefs

variable {K r rIn c : ℕ}

/-- Merged layer-`N` residual `δ_merge(d) = ∑ k, diag(d^(k)) * δ^(k)` produced by applying
row-wise diagonal masks `d : EuclideanSpace ℝ (Fin K × Fin r)` to `K` task residuals `δ`. -/
def diagMaskResidual (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin r)) : Matrix (Fin r) (Fin rIn) ℝ :=
  ∑ k : Fin K, Matrix.diagonal (fun i ↦ d.ofLp (k, i)) * δ k

theorem diagMaskResidual_def (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin r)) :
    diagMaskResidual δ d = ∑ k : Fin K, Matrix.diagonal (fun i ↦ d.ofLp (k, i)) * δ k := rfl

@[simp, grind =]
theorem diagMaskResidual_zero (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) :
    diagMaskResidual δ 0 = 0 := by
  simp [diagMaskResidual_def]

@[simp, grind =]
theorem diagMaskResidual_add (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin K × Fin r)) :
    diagMaskResidual δ (d₁ + d₂) = diagMaskResidual δ d₁ + diagMaskResidual δ d₂ := by
  simp only [diagMaskResidual_def, WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.add_mul]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

@[simp, grind =]
theorem diagMaskResidual_smul (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (a : ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin r)) :
    diagMaskResidual δ (a • d) = a • diagMaskResidual δ d := by
  simp only [diagMaskResidual_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.smul_mul]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Merged model evaluation `h_merge(x; d) = L (W_N + δ_merge(d)) Z x` at layer `N`. -/
noncomputable def diagMergedEval {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin (dims (N.val + 1))))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims M)) :=
  perturbedEval W N (diagMaskResidual δ d) x

theorem diagMergedEval_def {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin (dims (N.val + 1))))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    diagMergedEval W N δ d x = perturbedEval W N (diagMaskResidual δ d) x := rfl

/-- Hidden-layer residual activation `r_{k, x} = δ_N^{(k)} Z x ∈ ℝ^r`. -/
noncomputable def hiddenResidual {d₀ : ℕ} (Z : Matrix (Fin rIn) (Fin d₀) ℝ)
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin r) :=
  (δ k).toEuclideanLin (Z.toEuclideanLin x)

theorem hiddenResidual_def {d₀ : ℕ} (Z : Matrix (Fin rIn) (Fin d₀) ℝ)
    (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    hiddenResidual Z δ k x = (δ k).toEuclideanLin (Z.toEuclideanLin x) := rfl

/-- Per-model diagonalised output block `A_{k, x} = L * diag(r_{k, x}) ∈ ℝ^{c × r}`. -/
noncomputable def diagModelBlock {d₀ : ℕ} (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d₀)) : Matrix (Fin c) (Fin r) ℝ :=
  L * Matrix.diagonal (hiddenResidual Z δ k x).ofLp

theorem diagModelBlock_def {d₀ : ℕ} (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d₀)) :
    diagModelBlock L Z δ k x = L * Matrix.diagonal (hiddenResidual Z δ k x).ofLp := rfl

/-- Concatenated per-sample design matrix `A_x = [A_{0, x} ⋯ A_{K-1, x}] ∈ ℝ^{c × (K × r)}`. -/
noncomputable def diagSampleMatrix {d₀ : ℕ} (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) : Matrix (Fin c) (Fin K × Fin r) ℝ :=
  Matrix.of fun row kp ↦ diagModelBlock L Z δ kp.1 x row kp.2

@[simp, grind =]
theorem diagSampleMatrix_apply {d₀ : ℕ} (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) (row : Fin c) (kp : Fin K × Fin r) :
    diagSampleMatrix L Z δ x row kp = diagModelBlock L Z δ kp.1 x row kp.2 := rfl

/-- Fundamental linearity identity: `A_x d = L δ_merge(d) Z x`. -/
theorem diagSampleMatrix_toEuclideanLin_eq {d₀ : ℕ} (L : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) (d : EuclideanSpace ℝ (Fin K × Fin r)) :
    (diagSampleMatrix L Z δ x).toEuclideanLin d =
      L.toEuclideanLin ((diagMaskResidual δ d).toEuclideanLin (Z.toEuclideanLin x)) := by
  have hL : ∀ (M : Matrix (Fin c) (Fin r) ℝ) (v : Fin r → ℝ) (row : Fin c) (i : Fin r),
      (M * Matrix.diagonal v) row i = M row i * v i := fun M v row i ↦ by
    rw [Matrix.mul_diagonal]
  have hD : ∀ (u : Fin r → ℝ) (M : Matrix (Fin r) (Fin rIn) ℝ) (i : Fin r) (j : Fin rIn),
      (Matrix.diagonal u * M) i j = u i * M i j := fun u M i j ↦ by
    rw [Matrix.diagonal_mul]
  apply WithLp.ofLp_injective 2
  ext row
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, diagSampleMatrix_apply, diagModelBlock_def, hiddenResidual_def,
    diagMaskResidual_def, Matrix.sum_apply, hL, hD, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin r)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin rIn)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d₀)))
    (t := (Finset.univ : Finset (Fin K)))]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Residual identity on sample `x`: `h_merge(x; d) - y = A_x d + (h(x; θ) - y)`. -/
theorem diagMergedEval_sub_eq {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin (dims (N.val + 1))))
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin (dims M))) :
    diagMergedEval W N δ d x - y =
      (diagSampleMatrix (upperComp W N) (lowerComp W N) δ x).toEuclideanLin d +
        (baseEval W x - y) := by
  rw [diagMergedEval_def, perturbedEval_eq_baseEval_add,
    diagSampleMatrix_toEuclideanLin_eq]
  abel

end DiagonalMaskDefs

section HessianDefs

variable {ι : Type*} {n m : ℕ}

/-- Quadratic Hessian `H = 2 ∑ j, A_jᵀ A_j` of the squared-output objective. -/
def diagHessian (A : Fin n → Matrix (Fin m) ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • ∑ j : Fin n, (A j)ᵀ * A j

theorem diagHessian_def (A : Fin n → Matrix (Fin m) ι ℝ) :
    diagHessian A = (2 : ℝ) • ∑ j : Fin n, (A j)ᵀ * A j := rfl

/-- Linear gradient term `g = 2 ∑ j, A_jᵀ b_j` of the squared-output objective. -/
noncomputable def diagGrad (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ ι :=
  (2 : ℝ) • ∑ j : Fin n, (A j)ᵀ.toEuclideanLin (b j)

theorem diagGrad_def (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    diagGrad A b = (2 : ℝ) • ∑ j : Fin n, (A j)ᵀ.toEuclideanLin (b j) := rfl

/-- Symmetry of `diagHessian A`: `Hᵀ = H`. -/
theorem isSymm_diagHessian (A : Fin n → Matrix (Fin m) ι ℝ) :
    (diagHessian A).IsSymm := by
  rw [diagHessian_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `diagHessian A`: `H succeq 0`. -/
theorem posSemidef_diagHessian (A : Fin n → Matrix (Fin m) ι ℝ) :
    (diagHessian A).PosSemidef := by
  refine ⟨isSymm_diagHessian A, fun x ↦ ?_⟩
  have hexpr : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (diagHessian A i j) * xj) =
      2 * ∑ k : Fin n, ∑ l : Fin m, (x.sum fun i xi ↦ xi * A k l i) ^ 2 := by
    simp only [diagHessian_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, star_trivial, Finsupp.sum, Finset.mul_sum,
      Finset.sum_mul, sq]
    simp_rw [Finset.sum_comm (s := x.support) (t := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_comm (s := x.support) (t := (Finset.univ : Finset (Fin m)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpr]
  exact mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end HessianDefs

section QuadraticObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

/-- Squared-output calibration loss `J(d) = ∑ j, ‖A_j d + b_j‖²`. -/
noncomputable def diagLoss (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : Fin n, ‖(A j).toEuclideanLin d + b j‖ ^ 2

theorem diagLoss_def (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ ι) :
    diagLoss A b d = ∑ j : Fin n, ‖(A j).toEuclideanLin d + b j‖ ^ 2 := rfl

/-- Network calibration loss `∑ j, ‖h_merge(x_j; d) - y_j‖²` equals `diagLoss A b d` with
`A_j = diagSampleMatrix L Z δ x_j` and `b_j = h(x_j; θ) - y_j`. -/
theorem sum_norm_sq_diagMergedEval_sub_eq {K M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (d : EuclideanSpace ℝ (Fin K × Fin (dims (N.val + 1)))) :
    ∑ j : Fin n, ‖diagMergedEval W N δ d (x j) - y j‖ ^ 2 =
      diagLoss (fun j ↦ diagSampleMatrix (upperComp W N) (lowerComp W N) δ (x j))
        (fun j ↦ baseEval W (x j) - y j) d := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagMergedEval_sub_eq]

private lemma inner_toEuclideanLin_diagHessian (A : Fin n → Matrix (Fin m) ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, (diagHessian A).toEuclideanLin v⟫_ℝ =
      2 * ∑ j : Fin n, ⟪(A j).toEuclideanLin u, (A j).toEuclideanLin v⟫_ℝ := by
  rw [diagHessian_def, Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply,
    real_inner_smul_right]
  congr 1
  have hsum : (Matrix.toLpLin 2 2 (∑ j : Fin n, (A j)ᵀ * A j)) v =
      ∑ j : Fin n, (A j)ᵀ.toEuclideanLin ((A j).toEuclideanLin v) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.sum_mulVec, Matrix.mulVec_mulVec, WithLp.ofLp_sum,
      Finset.sum_apply]
  rw [hsum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_diagGrad (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ ι) :
    ⟪diagGrad A b, d⟫_ℝ = 2 * ∑ j : Fin n, ⟪b j, (A j).toEuclideanLin d⟫_ℝ := by
  rw [diagGrad_def, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Exact quadratic expansion of `diagLoss`:
`J(d) = (1 / 2) ⟪d, H d⟫ + ⟪g, d⟫ + ∑ j, ‖b_j‖²`. -/
theorem diagLoss_eq_quadratic (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ ι) :
    diagLoss A b d =
      (1 / 2 : ℝ) * ⟪d, (diagHessian A).toEuclideanLin d⟫_ℝ +
        ⟪diagGrad A b, d⟫_ℝ + ∑ j : Fin n, ‖b j‖ ^ 2 := by
  rw [diagLoss_def, inner_toEuclideanLin_diagHessian, inner_diagGrad]
  have hterm : ∀ j : Fin n, ‖(A j).toEuclideanLin d + b j‖ ^ 2 =
      ‖(A j).toEuclideanLin d‖ ^ 2 + 2 * ⟪b j, (A j).toEuclideanLin d⟫_ℝ + ‖b j‖ ^ 2 := by
    intro j
    rw [norm_add_sq_real, real_inner_comm ((A j).toEuclideanLin d) (b j)]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, real_inner_self_eq_norm_sq]
  ring

/-- Difference identity for `diagLoss`:
`J(d) - J(d₀) = ⟪H d₀ + g, d - d₀⟫ + (1 / 2) ⟪d - d₀, H (d - d₀)⟫`. -/
theorem diagLoss_sub_eq (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (d d₀ : EuclideanSpace ℝ ι) :
    diagLoss A b d - diagLoss A b d₀ =
      ⟪(diagHessian A).toEuclideanLin d₀ + diagGrad A b, d - d₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d - d₀, (diagHessian A).toEuclideanLin (d - d₀)⟫_ℝ := by
  rw [diagLoss_eq_quadratic A b d, diagLoss_eq_quadratic A b d₀]
  have hsym1 : ⟪d, (diagHessian A).toEuclideanLin d₀⟫_ℝ =
      ⟪d₀, (diagHessian A).toEuclideanLin d⟫_ℝ := by
    rw [inner_toEuclideanLin_diagHessian, inner_toEuclideanLin_diagHessian]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _)
  have hsym2 : ⟪(diagHessian A).toEuclideanLin d₀, d⟫_ℝ =
      ⟪d₀, (diagHessian A).toEuclideanLin d⟫_ℝ :=
    (real_inner_comm _ _).trans hsym1
  have hself : ⟪(diagHessian A).toEuclideanLin d₀, d₀⟫_ℝ =
      ⟪d₀, (diagHessian A).toEuclideanLin d₀⟫_ℝ :=
    real_inner_comm _ _
  have hhd : (diagHessian A).toEuclideanLin (d - d₀) =
      (diagHessian A).toEuclideanLin d - (diagHessian A).toEuclideanLin d₀ := map_sub _ d d₀
  rw [hhd, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right,
    inner_sub_right, hsym1, hsym2, hself]
  ring

private lemma convexCombination_diagLoss (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (u v : EuclideanSpace ℝ ι) (t : ℝ) :
    (1 - t) * diagLoss A b u + t * diagLoss A b v -
        diagLoss A b ((1 - t) • u + t • v) =
      (1 / 2 : ℝ) * t * (1 - t) * ⟪u - v, (diagHessian A).toEuclideanLin (u - v)⟫_ℝ := by
  have hu := diagLoss_sub_eq A b u ((1 - t) • u + t • v)
  have hv := diagLoss_sub_eq A b v ((1 - t) • u + t • v)
  have hdu : u - ((1 - t) • u + t • v) = t • (u - v) := by module
  have hdv : v - ((1 - t) • u + t • v) = -(1 - t) • (u - v) := by module
  rw [hdu, map_smul, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at hu
  rw [hdv, map_smul, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at hv
  linear_combination (1 - t) * hu + t * hv

/-- Convexity of `diagLoss A b` on any convex constraint set `C`. -/
theorem convexOn_diagLoss (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) :
    ConvexOn ℝ C (diagLoss A b) := by
  refine ⟨hC, fun u _ v _ a c ha hc hac ↦ ?_⟩
  have ha1 : 1 - c = a := by linarith
  have hcomb := convexCombination_diagLoss A b u v c
  rw [ha1] at hcomb
  have hpsd : 0 ≤ ⟪u - v, (diagHessian A).toEuclideanLin (u - v)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.toLpLin_apply]
    exact (posSemidef_diagHessian A).dotProduct_mulVec_nonneg (u - v).ofLp
  have hquad : 0 ≤ (1 / 2 : ℝ) * c * a * ⟪u - v, (diagHessian A).toEuclideanLin (u - v)⟫_ℝ := by
    positivity
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `diagLoss A b` on any convex constraint set `C` when `diagHessian A ≻ 0`.
-/
theorem strictConvexOn_diagLoss_of_posDef (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (hpos : (diagHessian A).PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C) :
    StrictConvexOn ℝ C (diagLoss A b) := by
  refine ⟨hC, fun u _ v _ huv a c ha hc hac ↦ ?_⟩
  have ha1 : 1 - c = a := by linarith
  have hcomb := convexCombination_diagLoss A b u v c
  rw [ha1] at hcomb
  have huv' : (u - v).ofLp ≠ 0 := fun h ↦ huv (sub_eq_zero.mp (WithLp.ofLp_injective 2 h))
  have hpd : 0 < ⟪u - v, (diagHessian A).toEuclideanLin (u - v)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.toLpLin_apply]
    exact hpos.dotProduct_mulVec_pos huv'
  have hquad : 0 < (1 / 2 : ℝ) * c * a * ⟪u - v, (diagHessian A).toEuclideanLin (u - v)⟫_ℝ := by
    positivity
  simp only [smul_eq_mul]
  linarith

/-- First-order variational inequality characterization of global optimality over a convex set `C`:
`d* ∈ C` minimizes `diagLoss A b` on `C` iff `⟪H d* + g, d - d*⟫ ≥ 0` for all `d ∈ C`. -/
theorem isMinOn_diagLoss_iff_variational (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) {dStar : EuclideanSpace ℝ ι} (hdStar : dStar ∈ C) :
    IsMinOn (diagLoss A b) C dStar ↔
      ∀ d ∈ C, 0 ≤ ⟪(diagHessian A).toEuclideanLin dStar + diagGrad A b, d - dStar⟫_ℝ := by
  refine ⟨fun hmin d hd ↦ ?_, fun hvar d hd ↦ ?_⟩
  · by_contra! hneg
    let grad := (diagHessian A).toEuclideanLin dStar + diagGrad A b
    let q := ⟪d - dStar, (diagHessian A).toEuclideanLin (d - dStar)⟫_ℝ
    have hq_nn : 0 ≤ q := by
      dsimp only [q]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.toLpLin_apply]
      exact (posSemidef_diagHessian A).dotProduct_mulVec_nonneg (d - dStar).ofLp
    let t : ℝ := min (1 / 2 : ℝ) (-⟪grad, d - dStar⟫_ℝ / (q + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) (by positivity))
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let dt := dStar + t • (d - dStar)
    have hdt_mem : dt ∈ C := by
      have hconv : (1 - t) • dStar + t • d ∈ C := hC hdStar hd (sub_nonneg.mpr ht_le_one) ht_pos.le
        (sub_add_cancel 1 t)
      have heq : (1 - t) • dStar + t • d = dt := by dsimp only [dt]; module
      exact heq ▸ hconv
    have hdiff := diagLoss_sub_eq A b dt dStar
    have hsub : dt - dStar = t • (d - dStar) := by simp [dt]
    rw [hsub, map_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right] at hdiff
    have ht_bound : t * q ≤ -⟪grad, d - dStar⟫_ℝ := by
      have h1 : t ≤ -⟪grad, d - dStar⟫_ℝ / (q + 1) := min_le_right _ _
      have h2 : t * (q + 1) ≤ -⟪grad, d - dStar⟫_ℝ := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    have hlt : diagLoss A b dt < diagLoss A b dStar := by
      have hquad_lt : t * ⟪grad, d - dStar⟫_ℝ + (1 / 2 : ℝ) * (t * (t * q)) < 0 := by
        nlinarith
      change diagLoss A b dt - diagLoss A b dStar = t * ⟪grad, d - dStar⟫_ℝ +
        (1 / 2 : ℝ) * (t * (t * q)) at hdiff
      linarith
    exact absurd (hmin hdt_mem) (not_le_of_gt hlt)
  · have hdiff := diagLoss_sub_eq A b d dStar
    have h1 : 0 ≤ ⟪(diagHessian A).toEuclideanLin dStar + diagGrad A b, d - dStar⟫_ℝ := hvar d hd
    have hpsd : 0 ≤ ⟪d - dStar, (diagHessian A).toEuclideanLin (d - dStar)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.toLpLin_apply]
      exact (posSemidef_diagHessian A).dotProduct_mulVec_nonneg (d - dStar).ofLp
    exact sub_nonneg.mp (hdiff ▸ add_nonneg h1 (mul_nonneg (by norm_num) hpsd))

/-- Uniqueness of the global minimizer over any convex set `C` when `diagHessian A ≻ 0`. -/
theorem unique_isMinOn_diagLoss_of_posDef (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (hpos : (diagHessian A).PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C)
    {d₁ d₂ : EuclideanSpace ℝ ι} (h₁ : d₁ ∈ C) (h₂ : d₂ ∈ C)
    (hm₁ : IsMinOn (diagLoss A b) C d₁) (hm₂ : IsMinOn (diagLoss A b) C d₂) :
    d₁ = d₂ := by
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ ∈ C :=
    hC h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_diagLoss_of_posDef A b hpos hC).2 h₁ h₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin_le : diagLoss A b d₁ ≤ diagLoss A b ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) :=
    hm₁ hmid_mem
  have hm_eq : diagLoss A b d₁ = diagLoss A b d₂ := le_antisymm (hm₁ h₂) (hm₂ h₁)
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Box constraint set `C_box = {d | ∀ i, 0 ≤ d_i ≤ 1}` in `EuclideanSpace ℝ ι`. -/
def boxConstraintSet (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {d | ∀ i, d.ofLp i ∈ Set.Icc (0 : ℝ) 1}

theorem boxConstraintSet_def (ι : Type*) :
    boxConstraintSet ι = {d | ∀ i, d.ofLp i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_boxConstraintSet_iff {ι : Type*} (d : EuclideanSpace ℝ ι) :
    d ∈ boxConstraintSet ι ↔ ∀ i, 0 ≤ d.ofLp i ∧ d.ofLp i ≤ 1 := Iff.rfl

/-- The zero mask vector `0` lies in the unit box constraint set `[0, 1]^ι`. -/
theorem zero_mem_boxConstraintSet (ι : Type*) :
    (0 : EuclideanSpace ℝ ι) ∈ boxConstraintSet ι := by
  simp

/-- The unit box constraint set `[0, 1]^ι` is convex. -/
theorem convex_boxConstraintSet (ι : Type*) :
    Convex ℝ (boxConstraintSet ι) := by
  intro u hu v hv a c ha hc hac i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact convex_Icc (0 : ℝ) 1 (hu i) (hv i) ha hc hac

/-- The unit box constraint set `[0, 1]^ι` is compact. -/
theorem isCompact_boxConstraintSet (ι : Type*) :
    IsCompact (boxConstraintSet ι) := by
  have hpi : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : boxConstraintSet ι =
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    ext d
    simp [boxConstraintSet_def, Pi.le_def, forall_and]
    rfl
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).isCompact_preimage.mpr hpi

/-- The squared-output diagonal-mask loss `diagLoss A b` is continuous on `ℝ^ι`. -/
theorem continuous_diagLoss (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    Continuous (diagLoss A b) := by
  unfold diagLoss
  continuity

/-- Existence of a global minimizer of `diagLoss A b` over box constraints `[0, 1]^ι`. -/
theorem exists_isMinOn_diagLoss_box (A : Fin n → Matrix (Fin m) ι ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∃ dStar ∈ boxConstraintSet ι, IsMinOn (diagLoss A b) (boxConstraintSet ι) dStar :=
  (isCompact_boxConstraintSet ι).exists_isMinOn
    ⟨0, zero_mem_boxConstraintSet ι⟩ (continuous_diagLoss A b).continuousOn

end QuadraticObjective

section SpecialCases

variable {K r rIn : ℕ}

/-- Task-arithmetic diagonal mask vector `d_{k, i} = λ_k`. -/
def taskArithmeticMask (lam : Fin K → ℝ) : EuclideanSpace ℝ (Fin K × Fin r) :=
  WithLp.toLp 2 fun kp ↦ lam kp.1

@[simp, grind =]
theorem taskArithmeticMask_apply (lam : Fin K → ℝ) (k : Fin K) (i : Fin r) :
    (taskArithmeticMask (r := r) lam).ofLp (k, i) = lam k := rfl

/-- Task arithmetic is recovered by `diagMaskResidual δ (taskArithmeticMask lam) = ∑ k, λ_k • δ_k`.
-/
theorem diagMaskResidual_taskArithmetic (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ)
    (lam : Fin K → ℝ) :
    diagMaskResidual δ (taskArithmeticMask (r := r) lam) = ∑ k : Fin K, lam k • δ k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j
  simp [Matrix.diagonal_mul]

/-- When task-arithmetic weights lie in `[0, 1]`, `taskArithmeticMask lam` is box-feasible, so the
box-constrained QP minimizer achieves loss no greater than Task Arithmetic. -/
theorem taskArithmeticMask_mem_boxConstraintSet {lam : Fin K → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    taskArithmeticMask (r := r) lam ∈ boxConstraintSet (Fin K × Fin r) :=
  fun kp ↦ hlam kp.1

/-- Model-soup uniform averaging mask `d_{k, i} = 1 / K`. -/
noncomputable def modelSoupMask (K r : ℕ) : EuclideanSpace ℝ (Fin K × Fin r) :=
  taskArithmeticMask (r := r) (fun _ ↦ (1 : ℝ) / K)

@[simp, grind =]
theorem modelSoupMask_apply (K r : ℕ) (k : Fin K) (i : Fin r) :
    (modelSoupMask K r).ofLp (k, i) = (1 : ℝ) / K := rfl

/-- Uniform model averaging is recovered by
`diagMaskResidual δ (modelSoupMask K r) = ∑ k, (1 / K) • δ_k`. -/
theorem diagMaskResidual_modelSoup (δ : Fin K → Matrix (Fin r) (Fin rIn) ℝ) :
    diagMaskResidual δ (modelSoupMask K r) = ∑ k : Fin K, ((1 : ℝ) / K) • δ k :=
  diagMaskResidual_taskArithmetic δ (fun _ ↦ (1 : ℝ) / K)

/-- For any `K : ℕ`, `modelSoupMask K r` lies in `[0, 1]^{K × r}`, so the box-constrained QP
minimizer achieves loss no greater than Model Soup. -/
theorem modelSoupMask_mem_boxConstraintSet (K r : ℕ) :
    modelSoupMask K r ∈ boxConstraintSet (Fin K × Fin r) := by
  refine taskArithmeticMask_mem_boxConstraintSet fun _ ↦ ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    exact div_le_one_of_le₀ hK1 (Nat.cast_nonneg K)

/-- Row-uniform DARE mask `d_{k, i} = (if m k i then 1 else 0) / p`. -/
noncomputable def rowUniformDareMask (m : Fin K → Fin r → Bool) (p : ℝ) :
    EuclideanSpace ℝ (Fin K × Fin r) :=
  WithLp.toLp 2 fun kp ↦ (if m kp.1 kp.2 then (1 : ℝ) else 0) / p

@[simp, grind =]
theorem rowUniformDareMask_apply (m : Fin K → Fin r → Bool) (p : ℝ) (k : Fin K) (i : Fin r) :
    (rowUniformDareMask m p).ofLp (k, i) = (if m k i then (1 : ℝ) else 0) / p := rfl

/-- TIES sign-pruning mask `d_{k, i} = if keep k i then λ else 0`. -/
def tiesMask (keep : Fin K → Fin r → Bool) (lam : ℝ) :
    EuclideanSpace ℝ (Fin K × Fin r) :=
  WithLp.toLp 2 fun kp ↦ if keep kp.1 kp.2 then lam else 0

@[simp, grind =]
theorem tiesMask_apply (keep : Fin K → Fin r → Bool) (lam : ℝ) (k : Fin K) (i : Fin r) :
    (tiesMask keep lam).ofLp (k, i) = if keep k i then lam else 0 := rfl

/-- When the TIES scaling factor `lam` lies in `[0, 1]`, `tiesMask keep lam` belongs to
`boxConstraintSet (Fin K × Fin r)`. -/
theorem tiesMask_mem_boxConstraintSet (keep : Fin K → Fin r → Bool) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    tiesMask keep lam ∈ boxConstraintSet (Fin K × Fin r) := by
  rintro ⟨k, i⟩
  simp only [tiesMask_apply]
  split_ifs
  · exact hlam
  · exact ⟨le_rfl, zero_le_one⟩

/-- Strict expressivity separation between element-wise DARE masks and row-uniform diagonal masks:
for `K = 1` and `rIn = 2` (with `r = 1`), the element-wise Hadamard mask `![![1, 0]] * ![![1, 1]]`
cannot be represented as `diagMaskResidual ![1] d` for any `d : EuclideanSpace ℝ (Fin 1 × Fin 1)`.
-/
theorem exists_elementwiseMask_ne_diagMaskResidual :
    ∃ (δ : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ) (Mmask : Matrix (Fin 1) (Fin 2) ℝ),
      (∀ i j, Mmask i j = 0 ∨ Mmask i j = 1) ∧
        ∀ d : EuclideanSpace ℝ (Fin 1 × Fin 1),
          Matrix.of (fun i j ↦ Mmask i j * δ 0 i j) ≠ diagMaskResidual δ d := by
  let δ : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1]]
  let Mmask : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  refine ⟨δ, Mmask, fun i j ↦ ?_, fun d heq ↦ ?_⟩
  · fin_cases i
    fin_cases j <;> simp [Mmask]
  · have h0 := congrArg (fun A : Matrix (Fin 1) (Fin 2) ℝ ↦ A 0 0) heq
    have h1 := congrArg (fun A : Matrix (Fin 1) (Fin 2) ℝ ↦ A 0 1) heq
    simp only [Mmask, δ, diagMaskResidual_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_apply, Matrix.diagonal_apply_eq, mul_one] at h0 h1
    linarith

end SpecialCases

end Papers.arxiv_2605_29101.ModelMerging
