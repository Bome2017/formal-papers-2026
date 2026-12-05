module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Junshan Yin, Shaofu Yang, and
Xuyang Wu, "An Accelerated Proximal Bundle Method with Momentum", arXiv:2604.00569 (v1),
https://arxiv.org/abs/2604.00569v1. Original paper copyright (c) 2026 Zhuoqing Zheng, Junshan Yin,
Shaofu Yang, and Xuyang Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Subproblem Duality for Piecewise-Linear Proximal Bundle Models

Primal, epigraph quadratic-program, and simplex dual formulations for proximal bundle subproblems
with piecewise-linear surrogate models on finite-dimensional real Euclidean spaces
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin M)`.

Given a matrix `A : Matrix (Fin M) (Fin n) ℝ` encoding row slopes `a_1, ..., a_M`, an offset vector
`b : EuclideanSpace ℝ (Fin M)`, a proximal center `yk : EuclideanSpace ℝ (Fin n)`, and a positive
proximal parameter `L > 0`, minimizing the piecewise-linear proximal objective
`max_i (⟪a_i, x⟫ + b_i) + (L / 2) * ‖x - yk‖ ^ 2` is equivalent to solving an epigraph quadratic
program in `(x, θ)` under `A x + b ≤ θ • 1` and admits strong duality with the concave simplex
quadratic program maximizing `q(λ) = -(1 / (2 * L)) * ‖Aᵀ λ‖ ^ 2 + ⟪λ, A yk + b⟫` over the
probability simplex `Δ_M = {λ ≥ 0 | ⟪1, λ⟫ = 1}`, with exact primal recovery
`x_opt = yk - (1 / L) • Aᵀ λ_opt` and dual gradient `∇ q(λ) = A x_λ + b`.

## Main declarations

- `Papers.arxiv_2604_00569.euclideanOnes`, `Papers.arxiv_2604_00569.matrixRowVec`,
  `Papers.arxiv_2604_00569.matrixOfRows`,
  `Papers.arxiv_2604_00569.toEuclideanLin_apply_eq_inner_row`,
  `Papers.arxiv_2604_00569.inner_toEuclideanLin_transpose`,
  `Papers.arxiv_2604_00569.toEuclideanLin_transpose_eq_sum`: Euclidean all-one vector, matrix row
  encoding,
  and transpose-adjoint identities for rectangular matrices on `EuclideanSpace`.
- `Papers.arxiv_2604_00569.piecewiseLinearModel`, `Papers.arxiv_2604_00569.cuttingPlaneMatrix`,
  `Papers.arxiv_2604_00569.cuttingPlaneOffset`,
  `Papers.arxiv_2604_00569.piecewiseLinearModel_cuttingPlane`,
  `Papers.arxiv_2604_00569.subproblemPrimalObj`: piecewise-linear surrogate model, cutting-plane
  matrix-vector
  encoding, and proximal bundle primal objective.
- `Papers.arxiv_2604_00569.IsEpigraphQPFeasible`, `Papers.arxiv_2604_00569.epigraphQPObj`,
  `Papers.arxiv_2604_00569.epigraphQP_optimal_iff_subproblemPrimal`: epigraph quadratic-program
  reformulation
  and exact optimality equivalence with the piecewise-linear primal subproblem.
- `Papers.arxiv_2604_00569.euclideanSimplex`, `Papers.arxiv_2604_00569.convex_euclideanSimplex`,
  `Papers.arxiv_2604_00569.isCompact_euclideanSimplex`: probability simplex in `EuclideanSpace ℝ
  (Fin M)` with
  convexity, compactness, and standard basis vertices.
- `Papers.arxiv_2604_00569.subproblemDualObj`, `Papers.arxiv_2604_00569.primalFromDual`,
  `Papers.arxiv_2604_00569.hasGradientAt_subproblemDualObj`,
  `Papers.arxiv_2604_00569.gradient_subproblemDualObj`,
  `Papers.arxiv_2604_00569.concaveOn_subproblemDualObj`,
  `Papers.arxiv_2604_00569.norm_gradient_subproblemDualObj_sub_le`:
  dual quadratic objective, primal-from-dual map, exact Fréchet gradient, concavity, and spectral
  Lipschitz gradient bound `‖A‖ ^ 2 / L`.
- `Papers.arxiv_2604_00569.subproblemDualObj_add_norm_primalFromDual_sq`,
  `Papers.arxiv_2604_00569.subproblemDualObj_le_epigraphQPObj`,
  `Papers.arxiv_2604_00569.subproblemDualObj_le_subproblemPrimalObj`,
  `Papers.arxiv_2604_00569.exists_isMaxOn_subproblemDualObj`,
  `Papers.arxiv_2604_00569.primalFromDual_isMinOn_and_strong_duality`,
  `Papers.arxiv_2604_00569.exists_interior_dual_max_and_primal_recovery_fin2`: Lagrangian
  completion of
  squares, weak duality, dual attainment, strong duality with unique primal recovery, and a
  concrete two-cut interior-optimum benchmark on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `root.tex` (`arXiv:2604.00569v1`):
- Section I notation (lines 127–128): Euclidean inner product `⟪·, ·⟫`, Euclidean vector norm and
  matrix spectral norm `‖·‖` (`Matrix.Norms.L2Operator`), gradient `∇ f(x)`, and all-one vector
  `1` (`Papers.arxiv_2604_00569.euclideanOnes`). Note that Mathlib's `Matrix.toEuclideanCLM` is
  restricted to
  square matrices, so rectangular `M × n` action is represented by `Matrix.toEuclideanLin`.
- Section II-C (`Solving the subproblem \eqref{eq:APBM-x}`, lines 258–299):
  - `\eqref{eq:subproblem_primal}` and cutting-plane parameters (lines 262–270):
    `Papers.arxiv_2604_00569.piecewiseLinearModel`,
    `Papers.arxiv_2604_00569.cuttingPlaneMatrix`,
    `Papers.arxiv_2604_00569.cuttingPlaneOffset`,
    `Papers.arxiv_2604_00569.piecewiseLinearModel_cuttingPlane`,
    `Papers.arxiv_2604_00569.subproblemPrimalObj`.
  - `\eqref{eq:tilde_A}` and `\eqref{eq:QP}` (lines 271–280):
    `Papers.arxiv_2604_00569.matrixRowVec`, `Papers.arxiv_2604_00569.matrixOfRows`,
    `Papers.arxiv_2604_00569.IsEpigraphQPFeasible`,
    `Papers.arxiv_2604_00569.epigraphQPObj`,
    `Papers.arxiv_2604_00569.epigraphQP_optimal_iff_subproblemPrimal`.
  - `\eqref{eq:subproblem_dual}`, dual gradient `∇ q(λ) = A x_λ + b`, and primal recovery
    `x^opt = y^k - (1 / L) Aᵀ λ^opt` (lines 283–297):
    `Papers.arxiv_2604_00569.euclideanSimplex`, `Papers.arxiv_2604_00569.subproblemDualObj`,
    `Papers.arxiv_2604_00569.primalFromDual`,
    `Papers.arxiv_2604_00569.hasGradientAt_subproblemDualObj`,
    `Papers.arxiv_2604_00569.gradient_subproblemDualObj`,
    `Papers.arxiv_2604_00569.exists_isMaxOn_subproblemDualObj`,
    `Papers.arxiv_2604_00569.primalFromDual_isMinOn_and_strong_duality` (making the nonemptiness
    condition
    $M \ge 1$ explicit via `[NeZero M]` where finite maxima or simplex optima are taken).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2604_00569

/-! ### Euclidean all-one vector, row encoding, and matrix-vector identities -/

section MatrixVector

/-- The all-one vector `(1, ..., 1)` in `EuclideanSpace ℝ (Fin M)`. -/
def euclideanOnes (M : ℕ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))

theorem euclideanOnes_def (M : ℕ) :
    euclideanOnes M = WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem euclideanOnes_apply (M : ℕ) (i : Fin M) : euclideanOnes M i = 1 := by rfl

/-- Inner product with `euclideanOnes M` on the left equals the coordinate sum. -/
theorem inner_euclideanOnes_left {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    ⟪euclideanOnes M, v⟫ = ∑ i : Fin M, v i := by
  rw [PiLp.inner_apply]
  simp

/-- Inner product with `euclideanOnes M` on the right equals the coordinate sum. -/
theorem inner_euclideanOnes_right {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    ⟪v, euclideanOnes M⟫ = ∑ i : Fin M, v i := by
  rw [real_inner_comm, inner_euclideanOnes_left]

/-- Squared Euclidean norm of `euclideanOnes M`. -/
theorem norm_euclideanOnes_sq (M : ℕ) : ‖euclideanOnes M‖ ^ 2 = (M : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- The `i`-th row of `A : Matrix (Fin M) (Fin n) ℝ` viewed as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def matrixRowVec {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ) (i : Fin M) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ A i j)

theorem matrixRowVec_def {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ) (i : Fin M) :
    matrixRowVec A i = WithLp.toLp 2 (fun j : Fin n ↦ A i j) := by rfl

@[simp, grind =]
theorem matrixRowVec_apply {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ) (i : Fin M) (j : Fin n) :
    matrixRowVec A i j = A i j := by rfl

/-- The `M × n` real matrix whose `i`-th row is `a i : EuclideanSpace ℝ (Fin n)`. -/
def matrixOfRows {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n)) : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a i j

theorem matrixOfRows_def {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n)) :
    matrixOfRows a = Matrix.of fun i j ↦ a i j := by rfl

@[simp, grind =]
theorem matrixOfRows_apply {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (i : Fin M) (j : Fin n) : matrixOfRows a i j = a i j := by rfl

@[simp]
theorem matrixRowVec_matrixOfRows {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    matrixRowVec (matrixOfRows a) i = a i := by
  ext j
  simp

@[simp]
theorem matrixOfRows_matrixRowVec {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ) :
    matrixOfRows (matrixRowVec A) = A := by
  ext i j
  simp

/-- Each coordinate of `Matrix.toEuclideanLin A x` is the Euclidean inner product with the
corresponding row vector `matrixRowVec A i`. -/
theorem toEuclideanLin_apply_eq_inner_row {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    Matrix.toEuclideanLin A x i = ⟪matrixRowVec A i, x⟫ := by
  rw [PiLp.inner_apply]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Euclidean adjointness of `Matrix.toEuclideanLin Aᵀ` and `Matrix.toEuclideanLin A`. -/
theorem inner_toEuclideanLin_transpose {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ lam, x⟫ = ⟪lam, Matrix.toEuclideanLin A x⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Expansion of `Matrix.toEuclideanLin Aᵀ lam` as a linear combination of the rows of `A`. -/
theorem toEuclideanLin_transpose_eq_sum {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) :
    Matrix.toEuclideanLin Aᵀ lam = ∑ i : Fin M, lam i • matrixRowVec A i := by
  ext j
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma norm_toEuclideanLin_le {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

private lemma l2_opNorm_transpose {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

end MatrixVector

/-! ### Piecewise-linear surrogate model, cutting-plane encoding, and epigraph QP -/

section PrimalAndEpigraph

/-- Piecewise-linear surrogate model `x ↦ max_{i : Fin M} (⟪matrixRowVec A i, x⟫ + b i)` for a
nonempty family of `M` affine cuts. -/
def piecewiseLinearModel {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ ⟪matrixRowVec A i, x⟫ + b i)

theorem piecewiseLinearModel_def {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    piecewiseLinearModel A b x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ ⟪matrixRowVec A i, x⟫ + b i) := by
  rfl

/-- Identification of `piecewiseLinearModel` with `TauCeti.finsetSupFun` over `Finset.univ`. -/
theorem piecewiseLinearModel_eq_finsetSupFun {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    piecewiseLinearModel A b x =
      TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty
        (fun i y ↦ ⟪matrixRowVec A i, y⟫ + b i) x := by
  rw [piecewiseLinearModel_def, TauCeti.finsetSupFun_def]

@[simp, grind =]
theorem piecewiseLinearModel_le_iff {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {x : EuclideanSpace ℝ (Fin n)} {θ : ℝ} :
    piecewiseLinearModel A b x ≤ θ ↔ ∀ i : Fin M, ⟪matrixRowVec A i, x⟫ + b i ≤ θ := by
  rw [piecewiseLinearModel_def, Finset.sup'_le_iff]
  simp

/-- Every individual affine cut minorizes `piecewiseLinearModel A b`. -/
theorem le_piecewiseLinearModel {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    ⟪matrixRowVec A i, x⟫ + b i ≤ piecewiseLinearModel A b x := by
  rw [piecewiseLinearModel_def]
  exact Finset.le_sup' (fun j : Fin M ↦ ⟪matrixRowVec A j, x⟫ + b j) (Finset.mem_univ i)

/-- Attainment of `piecewiseLinearModel A b x` by at least one cut index `i : Fin M`. -/
theorem exists_eq_piecewiseLinearModel {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i : Fin M, ⟪matrixRowVec A i, x⟫ + b i = piecewiseLinearModel A b x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin M ↦ ⟪matrixRowVec A j, x⟫ + b j)
  exact ⟨i, hi.symm⟩

/-- Global convexity of `piecewiseLinearModel A b` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_piecewiseLinearModel {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) :
    ConvexOn ℝ Set.univ (piecewiseLinearModel A b) := by
  have heq : piecewiseLinearModel A b =
      TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty
        (fun i y ↦ ⟪matrixRowVec A i, y⟫ + b i) :=
    funext (piecewiseLinearModel_eq_finsetSupFun A b)
  rw [heq]
  refine TauCeti.convexOn_finsetSupFun Finset.univ_nonempty fun i _ ↦
    ⟨convex_univ, fun x _ y _ α β _ _ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [show b i = α * b i + β * b i by rw [← add_mul, hαβ, one_mul]]

/-- Global continuity of `piecewiseLinearModel A b` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_piecewiseLinearModel {M n : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) :
    Continuous (piecewiseLinearModel A b) := by
  have heq : piecewiseLinearModel A b =
      TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty
        (fun i y ↦ ⟪matrixRowVec A i, y⟫ + b i) :=
    funext (piecewiseLinearModel_eq_finsetSupFun A b)
  rw [heq]
  exact TauCeti.continuous_finsetSupFun Finset.univ_nonempty fun _ _ ↦
    (continuous_const.inner continuous_id).add continuous_const

/-- Slope matrix `A` whose `i`-th row is `gradient f (u i)` for support points `u : Fin M → ℝ^n`. -/
def cuttingPlaneMatrix {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) : Matrix (Fin M) (Fin n) ℝ :=
  matrixOfRows (fun i ↦ gradient f (u i))

theorem cuttingPlaneMatrix_def {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) :
    cuttingPlaneMatrix f u = matrixOfRows (fun i ↦ gradient f (u i)) := by rfl

@[simp, grind =]
theorem cuttingPlaneMatrix_apply {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) (j : Fin n) :
    cuttingPlaneMatrix f u i j = gradient f (u i) j := by rfl

@[simp]
theorem matrixRowVec_cuttingPlaneMatrix {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    matrixRowVec (cuttingPlaneMatrix f u) i = gradient f (u i) := by
  rw [cuttingPlaneMatrix_def, matrixRowVec_matrixOfRows]

/-- Offset vector `b` with coordinates `f (u i) - ⟪gradient f (u i), u i⟫` for cutting planes at
`u : Fin M → EuclideanSpace ℝ (Fin n)`. -/
def cuttingPlaneOffset {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i : Fin M ↦ f (u i) - ⟪gradient f (u i), u i⟫)

theorem cuttingPlaneOffset_def {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) :
    cuttingPlaneOffset f u =
      WithLp.toLp 2 (fun i : Fin M ↦ f (u i) - ⟪gradient f (u i), u i⟫) := by rfl

@[simp, grind =]
theorem cuttingPlaneOffset_apply {M n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    cuttingPlaneOffset f u i = f (u i) - ⟪gradient f (u i), u i⟫ := by rfl

/-- The matrix-vector encoding `(cuttingPlaneMatrix f u, cuttingPlaneOffset f u)` reproduces the
cutting-plane model `max_i (f (u i) + ⟪gradient f (u i), x - u i⟫)`. -/
theorem piecewiseLinearModel_cuttingPlane {M n : ℕ} [NeZero M] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    piecewiseLinearModel (cuttingPlaneMatrix f u) (cuttingPlaneOffset f u) x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ f (u i) + ⟪gradient f (u i), x - u i⟫) := by
  rw [piecewiseLinearModel_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [matrixRowVec_cuttingPlaneMatrix, cuttingPlaneOffset_apply, inner_sub_right]
  ring

/-- Identification of the cutting-plane `piecewiseLinearModel` with `TauCeti.maxAffineFun`. -/
theorem piecewiseLinearModel_cuttingPlane_eq_maxAffineFun {M n : ℕ} [NeZero M]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : Fin M → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    piecewiseLinearModel (cuttingPlaneMatrix f u) (cuttingPlaneOffset f u) x =
      TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty
        (fun i ↦ f (u i)) (fun i ↦ gradient f (u i)) u x := by
  rw [TauCeti.maxAffineFun_def, TauCeti.finsetSupFun_def]
  exact piecewiseLinearModel_cuttingPlane f u x

/-- Piecewise-linear proximal bundle primal objective
`piecewiseLinearModel A b x + (L / 2) * ‖x - yk‖ ^ 2`. -/
def subproblemPrimalObj {M n : ℕ} [NeZero M] (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  piecewiseLinearModel A b x + L / 2 * ‖x - yk‖ ^ 2

theorem subproblemPrimalObj_def {M n : ℕ} [NeZero M] (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk : EuclideanSpace ℝ (Fin n)) :
    subproblemPrimalObj L A b yk =
      fun x ↦ piecewiseLinearModel A b x + L / 2 * ‖x - yk‖ ^ 2 := by rfl

@[simp, grind =]
theorem subproblemPrimalObj_apply {M n : ℕ} [NeZero M] (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk x : EuclideanSpace ℝ (Fin n)) :
    subproblemPrimalObj L A b yk x = piecewiseLinearModel A b x + L / 2 * ‖x - yk‖ ^ 2 := by rfl

/-- Feasibility predicate `(A x)_i + b_i ≤ θ` for all `i : Fin M` of the epigraph quadratic
program. -/
def IsEpigraphQPFeasible {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : Prop :=
  ∀ i : Fin M, Matrix.toEuclideanLin A x i + b i ≤ θ

theorem isEpigraphQPFeasible_def {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    IsEpigraphQPFeasible A b x θ = (∀ i : Fin M, Matrix.toEuclideanLin A x i + b i ≤ θ) := by rfl

@[simp, grind =]
theorem isEpigraphQPFeasible_iff {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    IsEpigraphQPFeasible A b x θ ↔ ∀ i : Fin M, Matrix.toEuclideanLin A x i + b i ≤ θ := by rfl

/-- Coordinatewise vector-inequality form `A x + b ≤ θ • 1` of `IsEpigraphQPFeasible`. -/
theorem isEpigraphQPFeasible_iff_le_smul_ones {M n : ℕ} (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    IsEpigraphQPFeasible A b x θ ↔
      ∀ i : Fin M, (Matrix.toEuclideanLin A x + b) i ≤ (θ • euclideanOnes M) i := by
  simp [IsEpigraphQPFeasible]

/-- Equivalence of `IsEpigraphQPFeasible A b x θ` with `piecewiseLinearModel A b x ≤ θ` when
`M ≠ 0`. -/
theorem isEpigraphQPFeasible_iff_piecewiseLinearModel_le {M n : ℕ} [NeZero M]
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    IsEpigraphQPFeasible A b x θ ↔ piecewiseLinearModel A b x ≤ θ := by
  rw [isEpigraphQPFeasible_iff, piecewiseLinearModel_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [toEuclideanLin_apply_eq_inner_row]

/-- Objective function `(x, θ) ↦ θ + (L / 2) * ‖x - yk‖ ^ 2` of the epigraph quadratic program. -/
def epigraphQPObj {n : ℕ} (L : ℝ) (yk : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  p.2 + L / 2 * ‖p.1 - yk‖ ^ 2

theorem epigraphQPObj_def {n : ℕ} (L : ℝ) (yk : EuclideanSpace ℝ (Fin n)) :
    epigraphQPObj L yk = fun p ↦ p.2 + L / 2 * ‖p.1 - yk‖ ^ 2 := by rfl

@[simp, grind =]
theorem epigraphQPObj_apply {n : ℕ} (L : ℝ) (yk : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    epigraphQPObj L yk p = p.2 + L / 2 * ‖p.1 - yk‖ ^ 2 := by rfl

/-- Exact equivalence between global minimizers of the unconstrained piecewise-linear proximal
subproblem and feasible minimizers of the epigraph quadratic program. -/
theorem epigraphQP_optimal_iff_subproblemPrimal {M n : ℕ} [NeZero M] (L : ℝ)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk xOpt : EuclideanSpace ℝ (Fin n)) (θOpt : ℝ) :
    (IsEpigraphQPFeasible A b xOpt θOpt ∧
        IsMinOn (epigraphQPObj L yk) {p | IsEpigraphQPFeasible A b p.1 p.2} (xOpt, θOpt)) ↔
      (IsMinOn (subproblemPrimalObj L A b yk) Set.univ xOpt ∧
        θOpt = piecewiseLinearModel A b xOpt) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    rw [isMinOn_iff] at hmin
    have hlow : piecewiseLinearModel A b xOpt ≤ θOpt :=
      (isEpigraphQPFeasible_iff_piecewiseLinearModel_le A b xOpt θOpt).mp hfeas
    have hself_feas : IsEpigraphQPFeasible A b xOpt (piecewiseLinearModel A b xOpt) :=
      (isEpigraphQPFeasible_iff_piecewiseLinearModel_le A b xOpt _).mpr le_rfl
    have hup_obj : epigraphQPObj L yk (xOpt, θOpt) ≤
        epigraphQPObj L yk (xOpt, piecewiseLinearModel A b xOpt) :=
      hmin (xOpt, piecewiseLinearModel A b xOpt) hself_feas
    have hθ : θOpt = piecewiseLinearModel A b xOpt := by
      simp only [epigraphQPObj_apply] at hup_obj
      linarith
    refine ⟨isMinOn_iff.mpr fun x _ ↦ ?_, hθ⟩
    have hx_feas : IsEpigraphQPFeasible A b x (piecewiseLinearModel A b x) :=
      (isEpigraphQPFeasible_iff_piecewiseLinearModel_le A b x _).mpr le_rfl
    have hle := hmin (x, piecewiseLinearModel A b x) hx_feas
    simpa only [epigraphQPObj_apply, subproblemPrimalObj_apply, hθ] using hle
  · rintro ⟨hmin, hθ⟩
    rw [isMinOn_iff] at hmin
    refine ⟨(isEpigraphQPFeasible_iff_piecewiseLinearModel_le A b xOpt θOpt).mpr hθ.symm.le,
      isMinOn_iff.mpr ?_⟩
    rintro ⟨x, θ⟩ hfeas
    have hθx : piecewiseLinearModel A b x ≤ θ :=
      (isEpigraphQPFeasible_iff_piecewiseLinearModel_le A b x θ).mp hfeas
    have hx : subproblemPrimalObj L A b yk xOpt ≤ subproblemPrimalObj L A b yk x :=
      hmin x (mem_univ x)
    simp only [epigraphQPObj_apply, subproblemPrimalObj_apply] at hx ⊢
    linarith

/-- Any optimal pair `(xOpt, θOpt)` of the epigraph quadratic program has objective value equal to
`subproblemPrimalObj L A b yk xOpt`. -/
theorem epigraphQPObj_eq_subproblemPrimalObj_of_optimal {M n : ℕ} [NeZero M] (L : ℝ)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk xOpt : EuclideanSpace ℝ (Fin n)) (θOpt : ℝ)
    (hfeas : IsEpigraphQPFeasible A b xOpt θOpt)
    (hmin : IsMinOn (epigraphQPObj L yk) {p | IsEpigraphQPFeasible A b p.1 p.2} (xOpt, θOpt)) :
    epigraphQPObj L yk (xOpt, θOpt) = subproblemPrimalObj L A b yk xOpt := by
  have hθ := ((epigraphQP_optimal_iff_subproblemPrimal L A b yk xOpt θOpt).mp ⟨hfeas, hmin⟩).2
  simp [hθ]

end PrimalAndEpigraph

/-! ### Euclidean probability simplex, dual QP, dual gradient, and strong duality -/

section SimplexDual

/-- The probability simplex `{lam | (∀ i, 0 ≤ lam i) ∧ ⟪euclideanOnes M, lam⟫ = 1}` in
`EuclideanSpace ℝ (Fin M)`. -/
def euclideanSimplex (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {lam | (∀ i : Fin M, 0 ≤ lam i) ∧ ⟪euclideanOnes M, lam⟫ = 1}

theorem euclideanSimplex_def (M : ℕ) :
    euclideanSimplex M = {lam | (∀ i : Fin M, 0 ≤ lam i) ∧ ⟪euclideanOnes M, lam⟫ = 1} := by rfl

@[simp, grind =]
theorem mem_euclideanSimplex_iff {M : ℕ} {lam : EuclideanSpace ℝ (Fin M)} :
    lam ∈ euclideanSimplex M ↔ (∀ i : Fin M, 0 ≤ lam i) ∧ ⟪euclideanOnes M, lam⟫ = 1 := by rfl

/-- Coordinate-sum characterization of membership in `euclideanSimplex M`. -/
theorem mem_euclideanSimplex_iff_sum {M : ℕ} {lam : EuclideanSpace ℝ (Fin M)} :
    lam ∈ euclideanSimplex M ↔ (∀ i : Fin M, 0 ≤ lam i) ∧ ∑ i : Fin M, lam i = 1 := by
  rw [mem_euclideanSimplex_iff, inner_euclideanOnes_left]

/-- Every standard basis vector `EuclideanSpace.single i 1` belongs to `euclideanSimplex M`. -/
theorem single_mem_euclideanSimplex {M : ℕ} (i : Fin M) :
    EuclideanSpace.single i (1 : ℝ) ∈ euclideanSimplex M := by
  rw [mem_euclideanSimplex_iff_sum]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  · simp [EuclideanSpace.single]

/-- Nonemptiness of `euclideanSimplex M` when `M ≠ 0`. -/
theorem euclideanSimplex_nonempty (M : ℕ) [NeZero M] : (euclideanSimplex M).Nonempty :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), single_mem_euclideanSimplex 0⟩

/-- Every coordinate of a vector in `euclideanSimplex M` is at most `1`. -/
theorem coord_le_one_of_mem_euclideanSimplex {M : ℕ} {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ euclideanSimplex M) (i : Fin M) : lam i ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := mem_euclideanSimplex_iff_sum.mp hlam
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

/-- Every vector in `euclideanSimplex M` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_euclideanSimplex {M : ℕ} {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ euclideanSimplex M) : ‖lam‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := mem_euclideanSimplex_iff_sum.mp hlam
  have hsq : ‖lam‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi1 : lam i ≤ 1 := coord_le_one_of_mem_euclideanSimplex hlam i
    nlinarith [hnn i]
  exact (sq_le_sq₀ (norm_nonneg lam) zero_le_one).mp hsq

/-- Convexity of `euclideanSimplex M` in `EuclideanSpace ℝ (Fin M)`. -/
theorem convex_euclideanSimplex (M : ℕ) : Convex ℝ (euclideanSimplex M) := by
  intro u hu v hv α β hα hβ hαβ
  rw [mem_euclideanSimplex_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hu.1 i)) (mul_nonneg hβ (hv.1 i))
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu.2, hv.2, mul_one,
      mul_one, hαβ]

/-- Closedness of `euclideanSimplex M` in `EuclideanSpace ℝ (Fin M)`. -/
theorem isClosed_euclideanSimplex (M : ℕ) : IsClosed (euclideanSimplex M) := by
  have heq : euclideanSimplex M =
      (⋂ i : Fin M, {lam : EuclideanSpace ℝ (Fin M) | 0 ≤ lam i}) ∩
        {lam : EuclideanSpace ℝ (Fin M) | ⟪euclideanOnes M, lam⟫ = 1} := by
    ext lam
    simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

/-- Compactness of `euclideanSimplex M` in `EuclideanSpace ℝ (Fin M)`. -/
theorem isCompact_euclideanSimplex (M : ℕ) : IsCompact (euclideanSimplex M) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin M)) 1).of_isClosed_subset
    (isClosed_euclideanSimplex M) fun _ hlam ↦
      mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_euclideanSimplex hlam)

/-- Concave quadratic dual objective
`lam ↦ -(1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ lam‖ ^ 2 + ⟪lam, Matrix.toEuclideanLin A yk + b⟫`
for the proximal bundle subproblem. -/
def subproblemDualObj {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  -(1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ lam‖ ^ 2 +
    ⟪lam, Matrix.toEuclideanLin A yk + b⟫

theorem subproblemDualObj_def {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk : EuclideanSpace ℝ (Fin n)) :
    subproblemDualObj L A b yk =
      fun lam ↦ -(1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ lam‖ ^ 2 +
        ⟪lam, Matrix.toEuclideanLin A yk + b⟫ := by rfl

@[simp, grind =]
theorem subproblemDualObj_apply {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin M)) :
    subproblemDualObj L A b yk lam =
      -(1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ lam‖ ^ 2 +
        ⟪lam, Matrix.toEuclideanLin A yk + b⟫ := by rfl

/-- Primal iterate recovery map `lam ↦ yk - (1 / L) • Matrix.toEuclideanLin Aᵀ lam`. -/
def primalFromDual {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin n) :=
  yk - (1 / L) • Matrix.toEuclideanLin Aᵀ lam

theorem primalFromDual_def {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) :
    primalFromDual L A yk = fun lam ↦ yk - (1 / L) • Matrix.toEuclideanLin Aᵀ lam := by rfl

@[simp, grind =]
theorem primalFromDual_apply {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin M)) :
    primalFromDual L A yk lam = yk - (1 / L) • Matrix.toEuclideanLin Aᵀ lam := by rfl

private lemma subproblemDualObj_add_sub {M n : ℕ} {L : ℝ} (hL : L ≠ 0)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) (lam h : EuclideanSpace ℝ (Fin M)) :
    subproblemDualObj L A b yk (lam + h) - subproblemDualObj L A b yk lam -
        ⟪Matrix.toEuclideanLin A (primalFromDual L A yk lam) + b, h⟫ =
      -(1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ h‖ ^ 2 := by
  simp only [subproblemDualObj_apply, primalFromDual_apply, map_add, map_sub, map_smul,
    norm_add_sq_real, inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left]
  have hadj : ⟪Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᵀ lam), h⟫ =
      ⟪Matrix.toEuclideanLin Aᵀ lam, Matrix.toEuclideanLin Aᵀ h⟫ := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hadj, real_inner_comm h (Matrix.toEuclideanLin A yk), real_inner_comm h b]
  have htwo : -(1 / (2 * L)) * (2 * ⟪Matrix.toEuclideanLin Aᵀ lam, Matrix.toEuclideanLin Aᵀ h⟫) =
      -(1 / L) * ⟪Matrix.toEuclideanLin Aᵀ lam, Matrix.toEuclideanLin Aᵀ h⟫ := by
    field_simp [hL]
  linarith

/-- For `L ≠ 0`, `subproblemDualObj L A b yk` has exact Euclidean gradient
`Matrix.toEuclideanLin A (primalFromDual L A yk lam) + b` at `lam`. -/
theorem hasGradientAt_subproblemDualObj {M n : ℕ} {L : ℝ} (hL : L ≠ 0)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (subproblemDualObj L A b yk)
      (Matrix.toEuclideanLin A (primalFromDual L A yk lam) + b) lam := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  simp_rw [subproblemDualObj_add_sub hL A b yk lam]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := |1 / (2 * L)| * ‖Aᵀ‖ ^ 2
  have hK : 0 ≤ K := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (K + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hTh : ‖Matrix.toEuclideanLin Aᵀ h‖ ^ 2 ≤ ‖Aᵀ‖ ^ 2 * ‖h‖ ^ 2 := by
    have h1 := norm_toEuclideanLin_le Aᵀ h
    have hsq := mul_self_le_mul_self (norm_nonneg _) h1
    nlinarith
  have hnorm : ‖-(1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ h‖ ^ 2‖ ≤ (K * ‖h‖) * ‖h‖ := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    calc |1 / (2 * L)| * ‖Matrix.toEuclideanLin Aᵀ h‖ ^ 2
        ≤ |1 / (2 * L)| * (‖Aᵀ‖ ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hTh (abs_nonneg _)
      _ = (K * ‖h‖) * ‖h‖ := by ring
  have hKh : K * ‖h‖ ≤ c := by
    have hlt : ‖h‖ * (K + 1) < c := (lt_div_iff₀ (by positivity)).mp hh
    nlinarith [norm_nonneg h]
  exact hnorm.trans (mul_le_mul_of_nonneg_right hKh (norm_nonneg h))

/-- Exact formula `∇ q(lam) = A (primalFromDual L A yk lam) + b` for the gradient of
`subproblemDualObj` when `L ≠ 0`. -/
theorem gradient_subproblemDualObj {M n : ℕ} {L : ℝ} (hL : L ≠ 0)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin M)) :
    gradient (subproblemDualObj L A b yk) lam =
      Matrix.toEuclideanLin A (primalFromDual L A yk lam) + b :=
  (hasGradientAt_subproblemDualObj hL A b yk lam).gradient

/-- Global differentiability of `subproblemDualObj L A b yk` over `ℝ` when `L ≠ 0`. -/
theorem differentiable_subproblemDualObj {M n : ℕ} {L : ℝ} (hL : L ≠ 0)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (subproblemDualObj L A b yk) :=
  fun lam ↦ (hasGradientAt_subproblemDualObj hL A b yk lam).differentiableAt

/-- Global continuity of `subproblemDualObj L A b yk` on `EuclideanSpace ℝ (Fin M)`. -/
theorem continuous_subproblemDualObj {M n : ℕ} (L : ℝ) (A : Matrix (Fin M) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (yk : EuclideanSpace ℝ (Fin n)) :
    Continuous (subproblemDualObj L A b yk) := by
  rw [subproblemDualObj_def]
  have hlin : Continuous (Matrix.toEuclideanLin Aᵀ) :=
    (Matrix.toEuclideanLin Aᵀ).continuous_of_finiteDimensional
  exact (continuous_const.mul (hlin.norm.pow 2)).add (continuous_id.inner continuous_const)

/-- Global concavity of `subproblemDualObj L A b yk` on `EuclideanSpace ℝ (Fin M)` for `0 < L`. -/
theorem concaveOn_subproblemDualObj {M n : ℕ} {L : ℝ} (hL : 0 < L)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (subproblemDualObj L A b yk) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [subproblemDualObj_apply, smul_eq_mul, map_add, map_smul, inner_add_left,
    real_inner_smul_left]
  set p := Matrix.toEuclideanLin Aᵀ u
  set q := Matrix.toEuclideanLin Aᵀ v
  have hconv_sq : ‖α • p + β • q‖ ^ 2 ≤ α * ‖p‖ ^ 2 + β * ‖q‖ ^ 2 := by
    have hdiff : α * ‖p‖ ^ 2 + β * ‖q‖ ^ 2 - ‖α • p + β • q‖ ^ 2 = α * β * ‖p - q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      have hα1 : α = 1 - β := by linarith
      rw [hα1]
      ring
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg ‖p - q‖)]
  have hcoef : -(1 / (2 * L)) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr (by linarith))
  have hmul := mul_le_mul_of_nonpos_left hconv_sq hcoef
  linarith

/-- Spectral-norm Lipschitz bound `(‖A‖ ^ 2 / L)` on `gradient (subproblemDualObj L A b yk)` for
`0 < L`. -/
theorem norm_gradient_subproblemDualObj_sub_le {M n : ℕ} {L : ℝ} (hL : 0 < L)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) (lam₁ lam₂ : EuclideanSpace ℝ (Fin M)) :
    ‖gradient (subproblemDualObj L A b yk) lam₁ -
        gradient (subproblemDualObj L A b yk) lam₂‖ ≤
      (‖A‖ ^ 2 / L) * ‖lam₁ - lam₂‖ := by
  rw [gradient_subproblemDualObj hL.ne', gradient_subproblemDualObj hL.ne']
  have hdiff :
      (Matrix.toEuclideanLin A (primalFromDual L A yk lam₁) + b) -
        (Matrix.toEuclideanLin A (primalFromDual L A yk lam₂) + b) =
      -((1 / L) • Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᵀ (lam₁ - lam₂))) := by
    simp only [primalFromDual_apply, map_sub, map_smul]
    module
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le)]
  have h1 := norm_toEuclideanLin_le A (Matrix.toEuclideanLin Aᵀ (lam₁ - lam₂))
  have h2 := norm_toEuclideanLin_le Aᵀ (lam₁ - lam₂)
  rw [l2_opNorm_transpose] at h2
  calc (1 / L) * ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᵀ (lam₁ - lam₂))‖
      ≤ (1 / L) * (‖A‖ * ‖Matrix.toEuclideanLin Aᵀ (lam₁ - lam₂)‖) :=
        mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hL.le)
    _ ≤ (1 / L) * (‖A‖ * (‖A‖ * ‖lam₁ - lam₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg A))
          (one_div_nonneg.mpr hL.le)
    _ = (‖A‖ ^ 2 / L) * ‖lam₁ - lam₂‖ := by ring

/-- Lagrangian completion-of-squares identity linking `subproblemDualObj` and `primalFromDual` for
`L ≠ 0`. -/
theorem subproblemDualObj_add_norm_primalFromDual_sq {M n : ℕ} {L : ℝ} (hL : L ≠ 0)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin M)) :
    subproblemDualObj L A b yk lam + L / 2 * ‖x - primalFromDual L A yk lam‖ ^ 2 =
      ⟪lam, Matrix.toEuclideanLin A x + b⟫ + L / 2 * ‖x - yk‖ ^ 2 := by
  set u := x - yk
  set g := Matrix.toEuclideanLin Aᵀ lam
  have hxp : x - primalFromDual L A yk lam = u + (1 / L) • g := by
    simp only [primalFromDual_apply, u, g]
    abel
  have hsq : ‖u + (1 / L) • g‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * (1 / L) * ⟪u, g⟫ + (1 / L) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hadj : ⟪u, g⟫ + ⟪lam, Matrix.toEuclideanLin A yk + b⟫ =
      ⟪lam, Matrix.toEuclideanLin A x + b⟫ := by
    rw [real_inner_comm g u, inner_toEuclideanLin_transpose A lam u, ← inner_add_right]
    congr 1
    simp only [u, map_sub]
    abel
  rw [subproblemDualObj_apply, hxp, hsq]
  have hcancel : -(1 / (2 * L)) * ‖g‖ ^ 2 +
      L / 2 * (‖u‖ ^ 2 + 2 * (1 / L) * ⟪u, g⟫ + (1 / L) ^ 2 * ‖g‖ ^ 2) =
      L / 2 * ‖u‖ ^ 2 + ⟪u, g⟫ := by
    field_simp [hL]
    ring
  linarith [hadj]

/-- Convex-combination upper bound `⟪lam, v⟫ ≤ θ` for `lam ∈ euclideanSimplex M` and coordinate
bounds `∀ i, v i ≤ θ`. -/
theorem inner_le_of_mem_euclideanSimplex {M : ℕ} {lam v : EuclideanSpace ℝ (Fin M)} {θ : ℝ}
    (hlam : lam ∈ euclideanSimplex M) (hv : ∀ i : Fin M, v i ≤ θ) :
    ⟪lam, v⟫ ≤ θ := by
  obtain ⟨hnn, hsum⟩ := mem_euclideanSimplex_iff_sum.mp hlam
  rw [PiLp.inner_apply]
  calc ∑ i : Fin M, v i * lam i
      ≤ ∑ i : Fin M, θ * lam i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i) (hnn i)
    _ = θ * ∑ i : Fin M, lam i := (Finset.mul_sum Finset.univ lam θ).symm
    _ = θ := by rw [hsum, mul_one]

/-- Weak duality between the simplex dual QP and the epigraph QP for `0 < L`. -/
theorem subproblemDualObj_le_epigraphQPObj {M n : ℕ} {L : ℝ} (hL : 0 < L)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk x : EuclideanSpace ℝ (Fin n)) {θ : ℝ} {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ euclideanSimplex M) (hfeas : IsEpigraphQPFeasible A b x θ) :
    subproblemDualObj L A b yk lam ≤ epigraphQPObj L yk (x, θ) := by
  have hid := subproblemDualObj_add_norm_primalFromDual_sq hL.ne' A b yk x lam
  have hinner : ⟪lam, Matrix.toEuclideanLin A x + b⟫ ≤ θ :=
    inner_le_of_mem_euclideanSimplex hlam fun i ↦ by simpa only [PiLp.add_apply] using hfeas i
  have hnn : 0 ≤ L / 2 * ‖x - primalFromDual L A yk lam‖ ^ 2 :=
    mul_nonneg (half_pos hL).le (sq_nonneg _)
  rw [epigraphQPObj_apply]
  linarith

/-- Quantitative quadratic weak-duality bound
`subproblemDualObj L A b yk lam + (L / 2) * ‖x - primalFromDual L A yk lam‖ ^ 2 ≤
subproblemPrimalObj L A b yk x` for `0 < L` and `lam ∈ euclideanSimplex M`. -/
theorem subproblemDualObj_add_norm_sq_le_subproblemPrimalObj {M n : ℕ} [NeZero M] {L : ℝ}
    (hL : 0 < L) (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk x : EuclideanSpace ℝ (Fin n)) {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ euclideanSimplex M) :
    subproblemDualObj L A b yk lam + L / 2 * ‖x - primalFromDual L A yk lam‖ ^ 2 ≤
      subproblemPrimalObj L A b yk x := by
  rw [subproblemDualObj_add_norm_primalFromDual_sq hL.ne' A b yk x lam, subproblemPrimalObj_apply]
  have hfeas : IsEpigraphQPFeasible A b x (piecewiseLinearModel A b x) :=
    (isEpigraphQPFeasible_iff_piecewiseLinearModel_le A b x _).mpr le_rfl
  have hinner : ⟪lam, Matrix.toEuclideanLin A x + b⟫ ≤ piecewiseLinearModel A b x :=
    inner_le_of_mem_euclideanSimplex hlam fun i ↦ by simpa only [PiLp.add_apply] using hfeas i
  linarith

/-- Weak duality `subproblemDualObj L A b yk lam ≤ subproblemPrimalObj L A b yk x` between the
simplex dual QP and the unconstrained piecewise-linear primal subproblem for `0 < L`. -/
theorem subproblemDualObj_le_subproblemPrimalObj {M n : ℕ} [NeZero M] {L : ℝ} (hL : 0 < L)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk x : EuclideanSpace ℝ (Fin n)) {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ euclideanSimplex M) :
    subproblemDualObj L A b yk lam ≤ subproblemPrimalObj L A b yk x := by
  have h := subproblemDualObj_add_norm_sq_le_subproblemPrimalObj hL A b yk x hlam
  have hnn : 0 ≤ L / 2 * ‖x - primalFromDual L A yk lam‖ ^ 2 :=
    mul_nonneg (half_pos hL).le (sq_nonneg _)
  linarith

/-- Existence of an optimal solution `lamOpt ∈ euclideanSimplex M` maximizing `subproblemDualObj`
over `euclideanSimplex M` when `M ≠ 0`. -/
theorem exists_isMaxOn_subproblemDualObj {M n : ℕ} [NeZero M] (L : ℝ)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) :
    ∃ lamOpt ∈ euclideanSimplex M,
      IsMaxOn (subproblemDualObj L A b yk) (euclideanSimplex M) lamOpt :=
  (isCompact_euclideanSimplex M).exists_isMaxOn (euclideanSimplex_nonempty M)
    (continuous_subproblemDualObj L A b yk).continuousOn

/-- First-order variational inequality `⟪∇ q(lamOpt), μ - lamOpt⟫ ≤ 0` for any maximizer
`lamOpt ∈ euclideanSimplex M` of `subproblemDualObj` and any `μ ∈ euclideanSimplex M` (`0 < L`). -/
theorem inner_gradient_subproblemDualObj_sub_nonpos_of_isMaxOn {M n : ℕ} {L : ℝ} (hL : 0 < L)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) {lamOpt μ : EuclideanSpace ℝ (Fin M)}
    (hlamOpt : lamOpt ∈ euclideanSimplex M)
    (hmax : IsMaxOn (subproblemDualObj L A b yk) (euclideanSimplex M) lamOpt)
    (hμ : μ ∈ euclideanSimplex M) :
    ⟪gradient (subproblemDualObj L A b yk) lamOpt, μ - lamOpt⟫ ≤ 0 := by
  rw [gradient_subproblemDualObj hL.ne']
  set gOpt := Matrix.toEuclideanLin A (primalFromDual L A yk lamOpt) + b
  set d := μ - lamOpt
  set C : ℝ := (1 / (2 * L)) * ‖Matrix.toEuclideanLin Aᵀ d‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg (one_div_nonneg.mpr (by linarith)) (sq_nonneg _)
  by_contra! hpos
  set t : ℝ := min 1 (⟪gOpt, d⟫ / (2 * (C + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have hmem : lamOpt + t • d ∈ euclideanSimplex M := by
    have hcomb : lamOpt + t • d = (1 - t) • lamOpt + t • μ := by
      simp only [d]
      module
    rw [hcomb]
    exact convex_euclideanSimplex M hlamOpt hμ (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
  have hle : subproblemDualObj L A b yk (lamOpt + t • d) ≤ subproblemDualObj L A b yk lamOpt :=
    isMaxOn_iff.mp hmax (lamOpt + t • d) hmem
  have hexp := subproblemDualObj_add_sub hL.ne' A b yk lamOpt (t • d)
  rw [real_inner_smul_right, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hexp
  have hineq : t * ⟪gOpt, d⟫ ≤ t ^ 2 * C := by
    have hrew : -(1 / (2 * L)) * (t ^ 2 * ‖Matrix.toEuclideanLin Aᵀ d‖ ^ 2) = -(t ^ 2 * C) := by
      simp only [C]
      ring
    linarith
  have hdiv : ⟪gOpt, d⟫ ≤ t * C :=
    le_of_mul_le_mul_left (by linarith : t * ⟪gOpt, d⟫ ≤ t * (t * C)) ht_pos
  have htb : t * (2 * (C + 1)) ≤ ⟪gOpt, d⟫ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith

/-- At any simplex maximizer `lamOpt` of `subproblemDualObj` (`0 < L`), the piecewise-linear model
at `xOpt = primalFromDual L A yk lamOpt` equals `⟪lamOpt, A xOpt + b⟫`. -/
theorem piecewiseLinearModel_primalFromDual_eq_inner_of_isMaxOn {M n : ℕ} [NeZero M] {L : ℝ}
    (hL : 0 < L) (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) {lamOpt : EuclideanSpace ℝ (Fin M)}
    (hlamOpt : lamOpt ∈ euclideanSimplex M)
    (hmax : IsMaxOn (subproblemDualObj L A b yk) (euclideanSimplex M) lamOpt) :
    piecewiseLinearModel A b (primalFromDual L A yk lamOpt) =
      ⟪lamOpt, Matrix.toEuclideanLin A (primalFromDual L A yk lamOpt) + b⟫ := by
  set xOpt := primalFromDual L A yk lamOpt
  set gOpt := Matrix.toEuclideanLin A xOpt + b
  refine le_antisymm ?_ ?_
  · rw [piecewiseLinearModel_le_iff]
    intro i
    have hvi := inner_gradient_subproblemDualObj_sub_nonpos_of_isMaxOn hL A b yk hlamOpt hmax
      (single_mem_euclideanSimplex i)
    rw [gradient_subproblemDualObj hL.ne', inner_sub_right] at hvi
    change ⟪gOpt, EuclideanSpace.single i (1 : ℝ)⟫ - ⟪gOpt, lamOpt⟫ ≤ 0 at hvi
    have hsingle : ⟪gOpt, EuclideanSpace.single i (1 : ℝ)⟫ = gOpt i := by
      rw [PiLp.inner_apply]
      simp [EuclideanSpace.single]
    have hrow : ⟪matrixRowVec A i, xOpt⟫ + b i = gOpt i := by
      simp [gOpt, toEuclideanLin_apply_eq_inner_row]
    rw [hrow, real_inner_comm gOpt lamOpt]
    linarith
  · refine inner_le_of_mem_euclideanSimplex hlamOpt fun i ↦ ?_
    simpa [gOpt, toEuclideanLin_apply_eq_inner_row] using le_piecewiseLinearModel A b xOpt i

/-- **Strong duality and exact primal recovery for the proximal bundle subproblem.**
Given `0 < L` and a simplex dual maximizer `lamOpt ∈ euclideanSimplex M` (`[NeZero M]`), the
recovered primal point `xOpt = primalFromDual L A yk lamOpt` and epigraph value
`θOpt = piecewiseLinearModel A b xOpt` satisfy:
1. `xOpt` globally minimizes `subproblemPrimalObj L A b yk` on `Set.univ`;
2. `xOpt` is the unique global minimizer of `subproblemPrimalObj L A b yk` on `Set.univ`;
3. `(xOpt, θOpt)` is feasible and globally minimal for `epigraphQPObj L yk`;
4. zero duality gap `subproblemDualObj L A b yk lamOpt = subproblemPrimalObj L A b yk xOpt`. -/
theorem primalFromDual_isMinOn_and_strong_duality {M n : ℕ} [NeZero M] {L : ℝ} (hL : 0 < L)
    (A : Matrix (Fin M) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (yk : EuclideanSpace ℝ (Fin n)) {lamOpt : EuclideanSpace ℝ (Fin M)}
    (hlamOpt : lamOpt ∈ euclideanSimplex M)
    (hmax : IsMaxOn (subproblemDualObj L A b yk) (euclideanSimplex M) lamOpt) :
    let xOpt := primalFromDual L A yk lamOpt
    let θOpt := piecewiseLinearModel A b xOpt
    IsMinOn (subproblemPrimalObj L A b yk) Set.univ xOpt ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        IsMinOn (subproblemPrimalObj L A b yk) Set.univ x ↔ x = xOpt) ∧
      (IsEpigraphQPFeasible A b xOpt θOpt ∧
        IsMinOn (epigraphQPObj L yk) {p | IsEpigraphQPFeasible A b p.1 p.2} (xOpt, θOpt)) ∧
      subproblemDualObj L A b yk lamOpt = subproblemPrimalObj L A b yk xOpt := by
  intro xOpt θOpt
  have hstrong : subproblemDualObj L A b yk lamOpt = subproblemPrimalObj L A b yk xOpt := by
    have hid := subproblemDualObj_add_norm_primalFromDual_sq hL.ne' A b yk xOpt lamOpt
    have hθ : piecewiseLinearModel A b xOpt = ⟪lamOpt, Matrix.toEuclideanLin A xOpt + b⟫ :=
      piecewiseLinearModel_primalFromDual_eq_inner_of_isMaxOn hL A b yk hlamOpt hmax
    have hzero : ‖xOpt - primalFromDual L A yk lamOpt‖ ^ 2 = 0 := by simp [xOpt]
    rw [hzero, mul_zero, add_zero] at hid
    rw [subproblemPrimalObj_apply]
    linarith
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      subproblemPrimalObj L A b yk xOpt + L / 2 * ‖x - xOpt‖ ^ 2 ≤
        subproblemPrimalObj L A b yk x := fun x ↦ by
    have h := subproblemDualObj_add_norm_sq_le_subproblemPrimalObj hL A b yk x hlamOpt
    rwa [hstrong] at h
  have hmin : IsMinOn (subproblemPrimalObj L A b yk) Set.univ xOpt :=
    isMinOn_iff.mpr fun x _ ↦ by
      have hnn : 0 ≤ L / 2 * ‖x - xOpt‖ ^ 2 := mul_nonneg (half_pos hL).le (sq_nonneg _)
      linarith [hquad x]
  have huniq : ∀ x : EuclideanSpace ℝ (Fin n),
      IsMinOn (subproblemPrimalObj L A b yk) Set.univ x ↔ x = xOpt := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hmin⟩
    have hle : subproblemPrimalObj L A b yk x ≤ subproblemPrimalObj L A b yk xOpt :=
      isMinOn_iff.mp hx xOpt (mem_univ xOpt)
    have hsq_nonpos : L / 2 * ‖x - xOpt‖ ^ 2 ≤ 0 := by linarith [hquad x]
    have hsq_zero : ‖x - xOpt‖ ^ 2 = 0 := by
      have hpos : 0 < L / 2 := half_pos hL
      nlinarith [sq_nonneg ‖x - xOpt‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  have hepi : IsEpigraphQPFeasible A b xOpt θOpt ∧
      IsMinOn (epigraphQPObj L yk) {p | IsEpigraphQPFeasible A b p.1 p.2} (xOpt, θOpt) :=
    (epigraphQP_optimal_iff_subproblemPrimal L A b yk xOpt θOpt).mpr ⟨hmin, rfl⟩
  exact ⟨hmin, huniq, hepi, hstrong⟩

end SimplexDual

/-! ### Concrete two-cut interior-optimum benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section Benchmark

/-- Concrete `M = 2, n = 2` proximal bundle subproblem on `EuclideanSpace ℝ (Fin 2)` with two
non-collinear cuts, exhibiting a strictly interior asymmetric simplex dual maximizer
`lamOpt = (3 / 4, 1 / 4)`, exact unique primal recovery `xOpt = primalFromDual L A yk lamOpt`,
and zero duality gap `subproblemDualObj L A b yk lamOpt = 25 / 32`. -/
theorem exists_interior_dual_max_and_primal_recovery_fin2 :
    ∃ (L : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (b yk lamOpt : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧
      (∀ c : ℝ, matrixRowVec A 0 ≠ c • matrixRowVec A 1) ∧
      lamOpt ∈ euclideanSimplex 2 ∧
      0 < lamOpt 0 ∧ 0 < lamOpt 1 ∧ lamOpt 0 ≠ lamOpt 1 ∧
      IsMaxOn (subproblemDualObj L A b yk) (euclideanSimplex 2) lamOpt ∧
      IsMinOn (subproblemPrimalObj L A b yk) Set.univ (primalFromDual L A yk lamOpt) ∧
      subproblemDualObj L A b yk lamOpt =
        subproblemPrimalObj L A b yk (primalFromDual L A yk lamOpt) ∧
      subproblemDualObj L A b yk lamOpt = 25 / 32 := by
  let L : ℝ := 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0
  let b : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 3 / 4)
  let yk : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  let lamOpt : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4)
  have hL : 0 < L := by norm_num [L]
  have hnoncol : ∀ c : ℝ, matrixRowVec A 0 ≠ c • matrixRowVec A 1 := by
    intro c hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    simp [A] at h0
  have hmem : lamOpt ∈ euclideanSimplex 2 := by
    rw [mem_euclideanSimplex_iff_sum, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, by norm_num [lamOpt]⟩
    fin_cases i <;> norm_num [lamOpt]
  have hAT : ∀ lam : EuclideanSpace ℝ (Fin 2), Matrix.toEuclideanLin Aᵀ lam = lam := by
    intro lam
    ext j
    fin_cases j <;> simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hAyk : Matrix.toEuclideanLin A yk = yk := by
    ext i
    fin_cases i <;> simp [A, yk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hq_eval : ∀ lam : EuclideanSpace ℝ (Fin 2),
      subproblemDualObj L A b yk lam =
        -(1 / 4) * (lam 0 ^ 2 + lam 1 ^ 2) + (lam 0 + 3 / 4 * lam 1) := by
    intro lam
    rw [subproblemDualObj_apply, hAT lam, hAyk, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [L, b, yk, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
    norm_num
  have hq_opt : subproblemDualObj L A b yk lamOpt = 25 / 32 := by
    rw [hq_eval lamOpt]
    norm_num [lamOpt]
  have hmax : IsMaxOn (subproblemDualObj L A b yk) (euclideanSimplex 2) lamOpt :=
    isMaxOn_iff.mpr fun lam hlam ↦ by
      obtain ⟨_, hsum⟩ := mem_euclideanSimplex_iff_sum.mp hlam
      rw [Fin.sum_univ_two] at hsum
      rw [hq_eval lam, hq_opt]
      have h1 : lam 1 = 1 - lam 0 := by linarith
      rw [h1]
      have hsq : 0 ≤ (lam 0 - 3 / 4) ^ 2 := sq_nonneg _
      linarith
  have hstrong := primalFromDual_isMinOn_and_strong_duality hL A b yk hmem hmax
  exact ⟨L, A, b, yk, lamOpt, hL, hnoncol, hmem, by norm_num [lamOpt], by norm_num [lamOpt],
    by norm_num [lamOpt], hmax, hstrong.1, hstrong.2.2.2, hq_opt⟩

end Benchmark

end Papers.arxiv_2604_00569

end

end
