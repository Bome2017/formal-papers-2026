module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leticia Becher, "A Data-Constrained
   Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine
   Complex", arXiv:2603.15580 (v1), https://arxiv.org/abs/2603.15580. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2603_15580.TrustRegionSubproblems
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# DFO-LS Linear Residual Regression and Block-Rank Geometry

This module formalizes the derivative-free optimization for least-squares (DFO-LS) regression
objective, `(p + 1)`-point sample pool, augmented `(p + 1) × (n + 1)` design matrix `W`,
decoupled componentwise least-squares and normal-equation equivalences, and block-matrix rank
geometry on Euclidean parameter spaces `EuclideanSpace ℝ (Fin n)`. The affine residual surrogate
(`linearResidualModel`), Gauss–Newton quadratic model, BFGS curvature properties, and ball/box
trust-region subproblems live in `Papers.«arxiv-2603.15580».TrustRegionSubproblems`. All proofs
rely solely on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.15580».dfolsPool`, `Papers.«arxiv-2603.15580».dfolsRegressionObj`,
  `Papers.«arxiv-2603.15580».dfolsDesignMatrix`, `Papers.«arxiv-2603.15580».dfolsDispMatrix`,
  `Papers.«arxiv-2603.15580».dfolsParamCol`, `Papers.«arxiv-2603.15580».dfolsRhsVec`,
  `Papers.«arxiv-2603.15580».dfolsUnpackIntercept`,
  `Papers.«arxiv-2603.15580».dfolsUnpackJacobian`: `(p + 1)`-point sample pool `y_0 = ω`,
  sum-of-squares regression objective, augmented `(p + 1) × (n + 1)` design matrix `W`, `p × n`
  displacement block `W'`, and componentwise parameter/residual packing and unpacking maps.
* `Papers.«arxiv-2603.15580».dfolsRegressionObj_eq_sum_norm_sq`,
  `Papers.«arxiv-2603.15580».IsDfolsRegressionMinimizer`,
  `Papers.«arxiv-2603.15580».isDfolsRegressionMinimizer_iff_isLeastSquaresSol`,
  `Papers.«arxiv-2603.15580».isDfolsRegressionMinimizer_iff_normal_eq`,
  `Papers.«arxiv-2603.15580».exists_isDfolsRegressionMinimizer`,
  `Papers.«arxiv-2603.15580».isDfolsRegressionMinimizer_iff_exact_of_consistent`,
  `Papers.«arxiv-2603.15580».prop01_exact_system_counterexample`: decoupling into `m` independent
  least-squares problems and normal equations, exact-interpolation equivalence under consistency,
  and an inconsistent-system counterexample.
* `Papers.«arxiv-2603.15580».dfolsDesignMatrix_rank_eq_one_add_dispMatrix_rank`,
  `Papers.«arxiv-2603.15580».prop02_span_iff_full_column_rank`,
  `Papers.«arxiv-2603.15580».cor01_unique_minimizer_of_span`,
  `Papers.«arxiv-2603.15580».cor01_strict_overdetermined_full_rank_iff`,
  `Papers.«arxiv-2603.15580».linearIndependent_displacements_iff_full_row_rank`,
  `Papers.«arxiv-2603.15580».cor02_exact_solution_of_linearIndependent`,
  `Papers.«arxiv-2603.15580».dfolsRegression_2d_witness`: block-matrix rank formula
  `rank(W) = 1 + rank(W')`, full-column-rank and full-row-rank characterizations,
  uniqueness/existence repairs, counterexamples, and a concrete 2D non-degenerate witness.

## Source correspondence

* `chapterOptimization.tex` §3.4.1–3.4.3, Eqs. (3.18)–(3.25) (`prob003`, `prob001`, `prob002`,
  `defW`, `RC01`, `RC02`, `prob002ls`), Propositions 3.2–3.3 (`prop01`, `prop02`), and
  Corollaries 3.4–3.5, lines 238–420, together with `apendice.tex` §A.4 (`algDFOLS`, lines 65–86)
  in `arXiv:2603.15580v1`.

## Formalization notes

* Proposition 3.2 (`prop01`, `chapterOptimization.tex` lines 257–276) claims minimizing
  (`prob001`) is equivalent to the exact system $W \theta_i = b_i$ (`prob002`). For
  $p > n$ with nonlinear residuals, (`prob001`) always has a minimizer via normal equations
  $W^T W \theta_i = W^T b_i$ (`prob002ls`, line 410), whereas (`prob002`) may be
  inconsistent (`prop01_exact_system_counterexample`); equivalence with (`prob002`) holds iff
  every $b_i$ lies in the column space of $W$.
* Corollary 3.4 (`chapterOptimization.tex` lines 393–395) claims (`prob002`) is
  overdetermined iff $\{y_1 - \omega, \dots, y_p - \omega\}$ spans $\mathbb{R}^n$. For $p = n = 1$
  with $y_1 \neq \omega$, the displacement spans $\mathbb{R}^1$ while $W \in \mathbb{R}^{2 \times
  2}$ is square (`cor01_counterexample_span_not_strict_overdetermined`); for $n = 2, p = 3$ with
  collinear distinct points, $p + 1 > n + 1$ holds while displacements fail to span $\mathbb{R}^2$
  (`cor01_counterexample_overdetermined_not_span`). Spanning $\mathbb{R}^n$ is equivalent to
  $\mathrm{rank}(W) = n + 1$, giving $n \le p$ and minimizer uniqueness
  (`cor01_unique_minimizer_of_span`).
* Corollary 3.5 (`chapterOptimization.tex` lines 397–399) asserts that for $p < n$,
  (`prob002`) always admits an exact solution. Collinear distinct points in $\mathbb{R}^3$
  with $p = 2 < 3 = n$ refute this (`cor02_underdetermined_counterexample`); universal exact
  solvability requires linear independence of $\{y_1 - \omega, \dots, y_p - \omega\}$, i.e.,
  $\mathrm{rank}(W) = p + 1$ (`cor02_exact_solution_of_linearIndependent`).
-/

public section

namespace Papers.arxiv_2603_15580

open scoped Matrix

/-! ### Sample pool, linear residual surrogate, and design matrix
(`chapterOptimization.tex` §3.4.1, §3.4.3) -/

/-- Augmented `(p + 1)`-point DFO-LS sample pool placing `ω` at `0` and `y t` at `t.succ`. -/
def dfolsPool {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    Fin (p + 1) → EuclideanSpace ℝ (Fin n) := Fin.cases ω y

/-- Unapplied definitional equality for `dfolsPool`. -/
theorem dfolsPool_def {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) : dfolsPool ω y = Fin.cases ω y := by rfl

/-- The zeroth point of `dfolsPool ω y` is the base iterate `ω`. -/
@[simp] theorem dfolsPool_zero {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) : dfolsPool ω y 0 = ω := by rfl

/-- Successor indices of `dfolsPool ω y` recover the sample points `y t`. -/
@[simp] theorem dfolsPool_succ {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) : dfolsPool ω y t.succ = y t := by rfl

/-- Sum-of-squares linear regression objective fitting `(FBar, JBar)` across `dfolsPool ω y`. -/
noncomputable def dfolsRegressionObj {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ t : Fin (p + 1),
    ‖linearResidualModel FBar JBar (dfolsPool ω y t - ω) - r (dfolsPool ω y t)‖ ^ 2

/-- Unapplied definitional equality for `dfolsRegressionObj`. -/
theorem dfolsRegressionObj_def {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    dfolsRegressionObj r ω y = fun FBar JBar ↦
      ∑ t : Fin (p + 1),
        ‖linearResidualModel FBar JBar (dfolsPool ω y t - ω) - r (dfolsPool ω y t)‖ ^ 2 := by rfl

/-- Evaluation of `dfolsRegressionObj` at `(FBar, JBar)`. -/
@[simp] theorem dfolsRegressionObj_apply {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) :
    dfolsRegressionObj r ω y FBar JBar =
      ∑ t : Fin (p + 1),
        ‖linearResidualModel FBar JBar (dfolsPool ω y t - ω) - r (dfolsPool ω y t)‖ ^ 2 := by rfl

/-- `dfolsRegressionObj` is everywhere non-negative. -/
theorem dfolsRegressionObj_nonneg {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ dfolsRegressionObj r ω y FBar JBar :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Augmented `(p + 1) × (n + 1)` design matrix `W` with leading ones column and row displacements
`(y_t - ω)^T`. -/
def dfolsDesignMatrix {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun t ↦ Fin.cases (1 : ℝ) (fun j ↦ (dfolsPool ω y t - ω).ofLp j)

/-- Unapplied definitional equality for `dfolsDesignMatrix`. -/
theorem dfolsDesignMatrix_def {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    dfolsDesignMatrix ω y =
      Matrix.of fun t ↦ Fin.cases (1 : ℝ) (fun j ↦ (dfolsPool ω y t - ω).ofLp j) := by rfl

/-- Entrywise formula for `dfolsDesignMatrix`. -/
theorem dfolsDesignMatrix_apply {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin (p + 1)) (k : Fin (n + 1)) :
    dfolsDesignMatrix ω y t k =
      Fin.cases (1 : ℝ) (fun j ↦ (dfolsPool ω y t - ω).ofLp j) k := by rfl

/-- Column `0` of `dfolsDesignMatrix` is identically `1`. -/
@[simp] theorem dfolsDesignMatrix_col_zero {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin (p + 1)) :
    dfolsDesignMatrix ω y t 0 = 1 := by rfl

/-- Successor columns of `dfolsDesignMatrix` record the coordinates of `dfolsPool ω y t - ω`. -/
theorem dfolsDesignMatrix_col_succ {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin (p + 1)) (j : Fin n) :
    dfolsDesignMatrix ω y t j.succ = (dfolsPool ω y t - ω).ofLp j := by rfl

/-- Row `0` of `dfolsDesignMatrix` vanishes on all successor columns since `y_0 - ω = 0`. -/
@[simp] theorem dfolsDesignMatrix_row_zero_succ {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    dfolsDesignMatrix ω y 0 j.succ = 0 := by simp [dfolsDesignMatrix_col_succ]

/-- Row `t.succ` and column `j.succ` of `dfolsDesignMatrix` equals `(y t - ω)_j`. -/
@[simp] theorem dfolsDesignMatrix_row_succ_succ {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) (j : Fin n) :
    dfolsDesignMatrix ω y t.succ j.succ = (y t - ω).ofLp j := by rfl

/-- Stacked `(n + 1)`-dimensional regression parameter vector `[FBar_i; JBar(i, :)^T]` for the
`i`-th residual component. -/
def dfolsParamCol {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m)) (JBar : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases (FBar.ofLp i) (fun j ↦ JBar i j))

/-- Unapplied definitional equality for `dfolsParamCol`. -/
theorem dfolsParamCol_def {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) :
    dfolsParamCol FBar JBar =
      fun i ↦ WithLp.toLp 2 (Fin.cases (FBar.ofLp i) (fun j ↦ JBar i j)) := by rfl

/-- Entry `0` of `dfolsParamCol FBar JBar i` is `FBar_i`. -/
@[simp] theorem dfolsParamCol_zero {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (dfolsParamCol FBar JBar i).ofLp 0 = FBar.ofLp i := by rfl

/-- Entry `j.succ` of `dfolsParamCol FBar JBar i` is `JBar i j`. -/
@[simp] theorem dfolsParamCol_succ {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (dfolsParamCol FBar JBar i).ofLp j.succ = JBar i j := by rfl

/-- Right-hand side `(p + 1)`-vector `[r_i(y_0), ..., r_i(y_p)]^T` for residual index `i`. -/
def dfolsRhsVec {m n p : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (fun t ↦ (r (dfolsPool ω y t)).ofLp i)

/-- Unapplied definitional equality for `dfolsRhsVec`. -/
theorem dfolsRhsVec_def {m n p : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    dfolsRhsVec r ω y = fun i ↦ WithLp.toLp 2 (fun t ↦ (r (dfolsPool ω y t)).ofLp i) := by rfl

/-- Coordinate `t` of `dfolsRhsVec r ω y i` is `(r (dfolsPool ω y t))_i`. -/
@[simp] theorem dfolsRhsVec_apply {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin m) (t : Fin (p + 1)) :
    (dfolsRhsVec r ω y i).ofLp t = (r (dfolsPool ω y t)).ofLp i := by rfl

/-- Intercept vector `FBar` unpacked from componentwise regression columns `θ`. -/
def dfolsUnpackIntercept {m n : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ (θ i).ofLp 0)

/-- Unapplied definitional equality for `dfolsUnpackIntercept`. -/
theorem dfolsUnpackIntercept_def {m n : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    dfolsUnpackIntercept θ = WithLp.toLp 2 (fun i ↦ (θ i).ofLp 0) := by rfl

/-- Coordinate evaluation of `dfolsUnpackIntercept`. -/
@[simp] theorem dfolsUnpackIntercept_apply {m n : ℕ}
    (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) :
    (dfolsUnpackIntercept θ).ofLp i = (θ i).ofLp 0 := by rfl

/-- Jacobian surrogate `JBar` unpacked from componentwise regression columns `θ`. -/
def dfolsUnpackJacobian {m n : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (θ i).ofLp j.succ

/-- Unapplied definitional equality for `dfolsUnpackJacobian`. -/
theorem dfolsUnpackJacobian_def {m n : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    dfolsUnpackJacobian θ = Matrix.of fun i j ↦ (θ i).ofLp j.succ := by rfl

/-- Entrywise evaluation of `dfolsUnpackJacobian`. -/
@[simp] theorem dfolsUnpackJacobian_apply {m n : ℕ}
    (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (j : Fin n) :
    dfolsUnpackJacobian θ i j = (θ i).ofLp j.succ := by rfl

/-- Repacking unpacked intercept and Jacobian recovers each column `θ i`. -/
@[simp] theorem dfolsParamCol_unpack {m n : ℕ}
    (θ : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) :
    dfolsParamCol (dfolsUnpackIntercept θ) (dfolsUnpackJacobian θ) i = θ i := by
  ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> rfl

/-- Unpacking the intercept from `dfolsParamCol FBar JBar` recovers `FBar`. -/
@[simp] theorem dfolsUnpackIntercept_paramCol {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) :
    dfolsUnpackIntercept (dfolsParamCol FBar JBar) = FBar := by rfl

/-- Unpacking the Jacobian from `dfolsParamCol FBar JBar` recovers `JBar`. -/
@[simp] theorem dfolsUnpackJacobian_paramCol {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) :
    dfolsUnpackJacobian (dfolsParamCol FBar JBar) = JBar := by ext i j; rfl

/-- Two pairs `(FBar, JBar)` and `(F', J')` yield equal parameter columns iff both match. -/
theorem dfolsParamCol_eq_iff {m n : ℕ} {FBar F' : EuclideanSpace ℝ (Fin m)}
    {JBar J' : Matrix (Fin m) (Fin n) ℝ} :
    dfolsParamCol FBar JBar = dfolsParamCol F' J' ↔ FBar = F' ∧ JBar = J' := by
  refine ⟨fun h ↦ ?_, fun ⟨hF, hJ⟩ ↦ by rw [hF, hJ]⟩
  exact ⟨by rw [← dfolsUnpackIntercept_paramCol FBar JBar, h, dfolsUnpackIntercept_paramCol],
    by rw [← dfolsUnpackJacobian_paramCol FBar JBar, h, dfolsUnpackJacobian_paramCol]⟩

/-! ### Decoupled least-squares decomposition and normal equations (`chapterOptimization.tex`
Proposition 3.2) -/

/-- Multiplying `dfolsDesignMatrix ω y` by `dfolsParamCol FBar JBar i` evaluates component `i` of
`linearResidualModel FBar JBar` across all `p + 1` pool displacements. -/
theorem dfolsDesignMatrix_mulVec_paramCol {m n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (t : Fin (p + 1)) :
    (dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp) t =
      (linearResidualModel FBar JBar (dfolsPool ω y t - ω)).ofLp i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, dfolsDesignMatrix_col_zero,
    dfolsParamCol_zero, one_mul, linearResidualModel_ofLp]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, dfolsDesignMatrix_col_succ,
    dfolsParamCol_succ, mul_comm]

/-- Sum-of-squares matrix decomposition of `dfolsRegressionObj` into `m` decoupled columnwise
Euclidean least-squares objectives. -/
theorem dfolsRegressionObj_eq_sum_norm_sq {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) :
    dfolsRegressionObj r ω y FBar JBar =
      ∑ i : Fin m,
        ‖(dfolsDesignMatrix ω y).toEuclideanLin (dfolsParamCol FBar JBar i) -
          dfolsRhsVec r ω y i‖ ^ 2 := by
  rw [dfolsRegressionObj_apply]
  have hterm : ∀ t : Fin (p + 1),
      ‖linearResidualModel FBar JBar (dfolsPool ω y t - ω) - r (dfolsPool ω y t)‖ ^ 2 =
        ∑ i : Fin m, ((dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp) t -
          (dfolsRhsVec r ω y i).ofLp t) ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, ← dfolsDesignMatrix_mulVec_paramCol,
      dfolsRhsVec_apply]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; simp

/-- Global minimizer predicate for the DFO-LS linear residual regression objective. -/
def IsDfolsRegressionMinimizer {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (F' : EuclideanSpace ℝ (Fin m)) (J' : Matrix (Fin m) (Fin n) ℝ),
    dfolsRegressionObj r ω y FBar JBar ≤ dfolsRegressionObj r ω y F' J'

/-- Unapplied definitional equality for `IsDfolsRegressionMinimizer`. -/
theorem isDfolsRegressionMinimizer_def {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    IsDfolsRegressionMinimizer r ω y = fun FBar JBar ↦
      ∀ (F' : EuclideanSpace ℝ (Fin m)) (J' : Matrix (Fin m) (Fin n) ℝ),
        dfolsRegressionObj r ω y FBar JBar ≤ dfolsRegressionObj r ω y F' J' := by rfl

/-- Pointwise characterization of `IsDfolsRegressionMinimizer`. -/
@[simp] theorem isDfolsRegressionMinimizer_iff {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)} {FBar : EuclideanSpace ℝ (Fin m)}
    {JBar : Matrix (Fin m) (Fin n) ℝ} :
    IsDfolsRegressionMinimizer r ω y FBar JBar ↔
      ∀ (F' : EuclideanSpace ℝ (Fin m)) (J' : Matrix (Fin m) (Fin n) ℝ),
        dfolsRegressionObj r ω y FBar JBar ≤ dfolsRegressionObj r ω y F' J' := by rfl

/-- Minimizing `dfolsRegressionObj` is equivalent to solving `m` independent linear least-squares
problems `(dfolsDesignMatrix ω y).IsLeastSquaresSol (dfolsRhsVec r ω y i)`. -/
theorem isDfolsRegressionMinimizer_iff_isLeastSquaresSol {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)} {FBar : EuclideanSpace ℝ (Fin m)}
    {JBar : Matrix (Fin m) (Fin n) ℝ} :
    IsDfolsRegressionMinimizer r ω y FBar JBar ↔
      ∀ i : Fin m, (dfolsDesignMatrix ω y).IsLeastSquaresSol
        (dfolsRhsVec r ω y i) (dfolsParamCol FBar JBar i) := by
  classical
  let W := dfolsDesignMatrix ω y
  let b := dfolsRhsVec r ω y
  refine ⟨fun hmin i₀ ↦ Matrix.isLeastSquaresSol_iff.mpr fun θ₀ ↦ ?_, fun hls ↦ ?_⟩
  · let θ : Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
      Function.update (dfolsParamCol FBar JBar) i₀ θ₀
    have hineq := hmin (dfolsUnpackIntercept θ) (dfolsUnpackJacobian θ)
    rw [dfolsRegressionObj_eq_sum_norm_sq, dfolsRegressionObj_eq_sum_norm_sq] at hineq
    simp only [dfolsParamCol_unpack] at hineq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hineq
    have hrest :
        (∑ i ∈ Finset.univ.erase i₀, ‖W.toEuclideanLin (dfolsParamCol FBar JBar i) - b i‖ ^ 2) =
          ∑ i ∈ Finset.univ.erase i₀, ‖W.toEuclideanLin (θ i) - b i‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [θ, Finset.ne_of_mem_erase hi]
    have hsq : ‖W.toEuclideanLin (dfolsParamCol FBar JBar i₀) - b i₀‖ ^ 2 ≤
        ‖W.toEuclideanLin θ₀ - b i₀‖ ^ 2 := by
      simp only [θ, Function.update_self] at hineq; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · refine isDfolsRegressionMinimizer_iff.mpr fun F' J' ↦ ?_
    rw [dfolsRegressionObj_eq_sum_norm_sq, dfolsRegressionObj_eq_sum_norm_sq]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.isLeastSquaresSol_iff.mp (hls i) (dfolsParamCol F' J' i)) 2

/-- Equivalence between `IsDfolsRegressionMinimizer` and the `m` decoupled normal equations
`(W^T W) θ_i = W^T b_i`. -/
theorem isDfolsRegressionMinimizer_iff_normal_eq {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)} {FBar : EuclideanSpace ℝ (Fin m)}
    {JBar : Matrix (Fin m) (Fin n) ℝ} :
    IsDfolsRegressionMinimizer r ω y FBar JBar ↔
      ∀ i : Fin m, ((dfolsDesignMatrix ω y)ᵀ * dfolsDesignMatrix ω y) *ᵥ
        (dfolsParamCol FBar JBar i).ofLp =
          (dfolsDesignMatrix ω y)ᵀ *ᵥ (dfolsRhsVec r ω y i).ofLp := by
  rw [isDfolsRegressionMinimizer_iff_isLeastSquaresSol]
  exact forall_congr' fun _ ↦ by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Unconditional existence of a DFO-LS linear regression minimizer via the Moore–Penrose
pseudoinverse across arbitrary dimensions `m, n, p` and sample pools. -/
theorem exists_isDfolsRegressionMinimizer {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    ∃ (FBar : EuclideanSpace ℝ (Fin m)) (JBar : Matrix (Fin m) (Fin n) ℝ),
      IsDfolsRegressionMinimizer r ω y FBar JBar := by
  let θ : Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ (dfolsDesignMatrix ω y).pinv.toEuclideanLin (dfolsRhsVec r ω y i)
  refine ⟨dfolsUnpackIntercept θ, dfolsUnpackJacobian θ, ?_⟩
  rw [isDfolsRegressionMinimizer_iff_isLeastSquaresSol]
  intro i; rw [dfolsParamCol_unpack]
  exact Matrix.isLeastSquaresSol_pinv (dfolsDesignMatrix ω y) (dfolsRhsVec r ω y i)

/-- The regression objective vanishes iff `(FBar, JBar)` satisfies all `m` exact interpolation
systems `W θ_i = b_i`. -/
theorem dfolsRegressionObj_eq_zero_iff_exact {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)} {FBar : EuclideanSpace ℝ (Fin m)}
    {JBar : Matrix (Fin m) (Fin n) ℝ} :
    dfolsRegressionObj r ω y FBar JBar = 0 ↔
      ∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp =
        (dfolsRhsVec r ω y i).ofLp := by
  rw [dfolsRegressionObj_eq_sum_norm_sq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))))
    simpa using congrArg WithLp.ofLp hi
  · have hlp : (dfolsDesignMatrix ω y).toEuclideanLin (dfolsParamCol FBar JBar i) =
        dfolsRhsVec r ω y i := by ext t; simpa using congrFun (h i) t
    simp [hlp]

/-- When every right-hand side `b_i` lies in the column space of `dfolsDesignMatrix ω y`,
regression minimization is equivalent to solving the exact linear systems `W θ_i = b_i`. -/
theorem isDfolsRegressionMinimizer_iff_exact_of_consistent {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)}
    (hcons : ∀ i : Fin m, ∃ θ : Fin (n + 1) → ℝ,
      dfolsDesignMatrix ω y *ᵥ θ = (dfolsRhsVec r ω y i).ofLp)
    {FBar : EuclideanSpace ℝ (Fin m)} {JBar : Matrix (Fin m) (Fin n) ℝ} :
    IsDfolsRegressionMinimizer r ω y FBar JBar ↔
      ∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp =
        (dfolsRhsVec r ω y i).ofLp := by
  rw [isDfolsRegressionMinimizer_iff_isLeastSquaresSol]
  refine forall_congr' fun i ↦ ⟨fun hls ↦ ?_, fun hex ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := hcons i
    have hθE : (dfolsDesignMatrix ω y).toEuclideanLin (WithLp.toLp 2 θ) =
        dfolsRhsVec r ω y i := by ext t; simpa using congrFun hθ t
    have hle := Matrix.isLeastSquaresSol_iff.mp hls (WithLp.toLp 2 θ)
    rw [hθE, sub_self, norm_zero] at hle
    have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    simpa using congrArg WithLp.ofLp heq
  · refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
    ext t; simpa using congrFun hex t

/-- Genuine-carrier counterexample (`n = 1, m = 1, p = 2`, quadratic residual `r(z) = z_0^2`,
distinct spanning pool `{0, 1, 2}`): a regression minimizer exists, whereas the exact linear
system `W θ_0 = b_0` is inconsistent. -/
theorem prop01_exact_system_counterexample :
    let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 (fun _ ↦ (z.ofLp 0) ^ 2)
    let ω : EuclideanSpace ℝ (Fin 1) := 0
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
    Continuous r ∧ Function.Injective (dfolsPool ω y) ∧
      Submodule.span ℝ (Set.range (fun t : Fin 2 ↦ y t - ω)) = ⊤ ∧
      (∃ FBar JBar, IsDfolsRegressionMinimizer r ω y FBar JBar) ∧
      ¬ ∃ (FBar : EuclideanSpace ℝ (Fin 1)) (JBar : Matrix (Fin 1) (Fin 1) ℝ),
        ∀ i : Fin 1, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp =
          (dfolsRhsVec r ω y i).ofLp := by
  intro r ω y
  have hcoord : ∀ t : Fin 3, (dfolsPool ω y t).ofLp 0 = (t : ℝ) := fun t ↦ by
    refine Fin.cases (by simp [ω]) (fun s ↦ ?_) t
    rw [dfolsPool_succ]; fin_cases s <;> norm_num [y]
  refine ⟨?_, fun a b hab ↦ ?_, ?_, exists_isDfolsRegressionMinimizer r ω y, ?_⟩
  · exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ 0).pow 2)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hab
    rw [hcoord, hcoord] at h0; exact Fin.ext (Nat.cast_injective h0)
  · rw [Submodule.eq_top_iff']; intro z
    have hz : z = (z.ofLp 0) • (y 0 - ω) := by ext i; fin_cases i; simp [ω, y]
    rw [hz]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rintro ⟨FBar, JBar, hex⟩
    have h0 := congrFun (hex 0) 0
    have h1 := congrFun (hex 0) ((0 : Fin 2).succ)
    have h2 := congrFun (hex 0) ((1 : Fin 2).succ)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      dfolsDesignMatrix_col_zero, dfolsDesignMatrix_row_zero_succ,
      dfolsDesignMatrix_row_succ_succ, dfolsParamCol_zero, dfolsParamCol_succ,
      dfolsRhsVec_apply, dfolsPool_zero, dfolsPool_succ, add_zero, one_mul] at h0 h1 h2
    simp only [r, ω, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply, sub_zero] at h0 h1 h2
    norm_num at h0 h1 h2; linarith

/-! ### Block-matrix rank geometry and overdetermined/underdetermined regimes
(`chapterOptimization.tex` Proposition 3.3, Corollaries 3.4–3.5) -/

/-- `p × n` sample displacement block `W'` with rows `(y_t - ω)^T` for `t : Fin p`. -/
def dfolsDispMatrix {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun t j ↦ (y t - ω).ofLp j

/-- Unapplied definitional equality for `dfolsDispMatrix`. -/
theorem dfolsDispMatrix_def {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    dfolsDispMatrix ω y = Matrix.of fun t j ↦ (y t - ω).ofLp j := by rfl

/-- Entrywise evaluation of `dfolsDispMatrix`. -/
@[simp] theorem dfolsDispMatrix_apply {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) (j : Fin n) :
    dfolsDispMatrix ω y t j = (y t - ω).ofLp j := by rfl

private lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  cases nonempty_fintype β
  have hHerm : (Aᵀ * A).IsHermitian := by ext i j; simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ v) i)

private lemma posDef_transpose_mul_self_iff_mulVec_injective {α β : Type*} [Fintype α]
    [Fintype β] (A : Matrix α β ℝ) : (Aᵀ * A).PosDef ↔ Function.Injective A.mulVec := by
  have hHerm : (Aᵀ * A).IsHermitian := (posSemidef_transpose_mul_self A).isHermitian
  refine ⟨fun hPD u v huv ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne
    have hpos := hPD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hzero : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj (by rw [h0, Matrix.mulVec_zero]))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hAv
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg ((A *ᵥ v) k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dfolsDesignMatrix_mulVec_eq_zero_iff {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (θ : Fin (n + 1) → ℝ) :
    dfolsDesignMatrix ω y *ᵥ θ = 0 ↔
      θ 0 = 0 ∧ dfolsDispMatrix ω y *ᵥ (fun j ↦ θ j.succ) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, hs⟩ ↦ ?_⟩
  · have hr0 : θ 0 = 0 := by
      have e0 := congrFun h 0
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0; simpa using e0
    refine ⟨hr0, ?_⟩
    ext t; have ert := congrFun h t.succ
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, dfolsDesignMatrix_col_zero,
      one_mul, hr0, zero_add] at ert
    simpa [Matrix.mulVec, dotProduct] using ert
  · ext k; refine Fin.cases ?_ (fun t ↦ ?_) k
    · rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; simp [h0]
    · have ert := congrFun hs t
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, dfolsDesignMatrix_col_zero,
        one_mul, h0, zero_add]
      simpa [Matrix.mulVec, dotProduct] using ert

/-- Sample displacements `{y_1 - ω, ..., y_p - ω}` span `EuclideanSpace ℝ (Fin n)` iff
`dfolsDispMatrix ω y` has injective matrix-vector multiplication. -/
theorem span_displacements_eq_top_iff_dispMatrix_injective {n p : ℕ}
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    Submodule.span ℝ (Set.range (fun t : Fin p ↦ y t - ω)) = ⊤ ↔
      Function.Injective (dfolsDispMatrix ω y).mulVec := by
  have hsurj : Submodule.span ℝ (Set.range (fun t : Fin p ↦ y t - ω)) = ⊤ ↔
      Function.Surjective ((dfolsDispMatrix ω y)ᵀ).mulVec := by
    rw [Submodule.eq_top_iff']
    refine ⟨fun h v ↦ ?_, fun h z ↦ ?_⟩
    · obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h (WithLp.toLp 2 v))
      refine ⟨g, ?_⟩
      ext j
      have hj := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) hg
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
    · obtain ⟨g, hg⟩ := h z.ofLp
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨g, ?_⟩
      ext j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg j
  rw [hsurj, Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_transpose,
    Matrix.rank_eq_card_iff_mulVec_injective]

/-- Full column rank of `dfolsDesignMatrix ω y` is equivalent to injectivity of `(W *ᵥ ·)`. -/
theorem dfolsDesignMatrix_rank_eq_iff_mulVec_injective {n p : ℕ}
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    (dfolsDesignMatrix ω y).rank = n + 1 ↔ Function.Injective (dfolsDesignMatrix ω y).mulVec := by
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective (B := dfolsDesignMatrix ω y))

/-- Exact block-matrix rank formula `rank(W) = 1 + rank(W')` via row reduction subtracting row `0`
from all successor rows `t.succ`. -/
theorem dfolsDesignMatrix_rank_eq_one_add_dispMatrix_rank {n p : ℕ}
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    (dfolsDesignMatrix ω y).rank = 1 + (dfolsDispMatrix ω y).rank := by
  let e : (Fin (p + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin p → ℝ) :=
    { toFun := fun w ↦ (w 0, fun t ↦ w t.succ - w 0)
      invFun := fun cu ↦ Fin.cases cu.1 (fun t ↦ cu.2 t + cu.1)
      map_add' := fun x y ↦ by ext <;> simp [sub_eq_add_neg]; ring
      map_smul' := fun a x ↦ by ext <;> simp [mul_sub]
      left_inv := fun w ↦ by ext k; refine Fin.cases rfl (fun t ↦ by simp) k
      right_inv := fun cu ↦ by ext <;> simp }
  have hmap : Submodule.map e.toLinearMap (LinearMap.range (dfolsDesignMatrix ω y).mulVecLin) =
      (⊤ : Submodule ℝ ℝ).prod (LinearMap.range (dfolsDispMatrix ω y).mulVecLin) := by
    ext ⟨c, u⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      Submodule.mem_prod, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨w, ⟨v, rfl⟩, hew⟩
      refine ⟨fun j ↦ v j.succ, ?_⟩
      have h0 : (dfolsDesignMatrix ω y *ᵥ v) 0 = v 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp [dfolsDesignMatrix_row_zero_succ]
      have hsucc : ∀ t : Fin p,
          (dfolsDesignMatrix ω y *ᵥ v) t.succ - (dfolsDesignMatrix ω y *ᵥ v) 0 =
            (dfolsDispMatrix ω y *ᵥ (fun j ↦ v j.succ)) t := fun t ↦ by
        rw [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, dfolsDesignMatrix_col_zero, one_mul]
        simp only [dfolsDesignMatrix_row_succ_succ, dfolsDispMatrix_apply, Matrix.mulVec,
          dotProduct]
        ring
      have h2 := congrArg Prod.snd hew
      ext t
      have ht := congrFun h2 t
      simp only [e, LinearEquiv.coe_mk, Matrix.mulVecLin_apply] at ht ⊢
      rw [← hsucc t]; exact ht
    · rintro ⟨v', hv'⟩
      refine ⟨dfolsDesignMatrix ω y *ᵥ Fin.cases c v', ⟨Fin.cases c v', rfl⟩, ?_⟩
      have h0 : (dfolsDesignMatrix ω y *ᵥ Fin.cases c v') 0 = c := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp [dfolsDesignMatrix_row_zero_succ]
      ext
      · exact h0
      · rename_i t
        change (dfolsDesignMatrix ω y *ᵥ Fin.cases c v') t.succ -
          (dfolsDesignMatrix ω y *ᵥ Fin.cases c v') 0 = u t
        rw [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, dfolsDesignMatrix_col_zero,
          one_mul, Fin.cases_zero]
        have ht : (∑ j : Fin n, dfolsDesignMatrix ω y t.succ j.succ * Fin.cases c v' j.succ) =
            (dfolsDispMatrix ω y *ᵥ v') t := by
          simp [Matrix.mulVec, dotProduct]
        rw [ht, ← hv', Matrix.mulVecLin_apply]
        ring
  rw [Matrix.rank, Matrix.rank, (e.submoduleMap _).finrank_eq, hmap,
    (Submodule.prodEquiv (⊤ : Submodule ℝ ℝ) _).finrank_eq, Module.finrank_prod,
    finrank_top, Module.finrank_self]

/-- Exact block-matrix rank equivalence: `{y_1 - ω, ..., y_p - ω}` spans `ℝ^n` iff the augmented
design matrix `dfolsDesignMatrix ω y` has full column rank `n + 1`. -/
theorem prop02_span_iff_full_column_rank {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    Submodule.span ℝ (Set.range (fun t : Fin p ↦ y t - ω)) = ⊤ ↔
      (dfolsDesignMatrix ω y).rank = n + 1 := by
  rw [span_displacements_eq_top_iff_dispMatrix_injective,
    dfolsDesignMatrix_rank_eq_iff_mulVec_injective]
  refine ⟨fun hinj u v huv ↦ ?_, fun hinj u v huv ↦ ?_⟩
  · have h0 : dfolsDesignMatrix ω y *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    obtain ⟨hz, hs⟩ := (dfolsDesignMatrix_mulVec_eq_zero_iff ω y (u - v)).mp h0
    have htail : (fun j : Fin n ↦ (u - v) j.succ) = 0 := hinj (by rw [hs, Matrix.mulVec_zero])
    ext k; exact Fin.cases (sub_eq_zero.mp hz) (fun j ↦ sub_eq_zero.mp (congrFun htail j)) k
  · have h0 : dfolsDispMatrix ω y *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let θ : Fin (n + 1) → ℝ := Fin.cases 0 (u - v)
    have hW := (dfolsDesignMatrix_mulVec_eq_zero_iff ω y θ).mpr ⟨rfl, h0⟩
    have hθ : θ = 0 := hinj (by rw [hW, Matrix.mulVec_zero])
    ext j; exact sub_eq_zero.mp (congrFun hθ j.succ)

/-- Spanning displacements are equivalent to positive definiteness of `W^T W`. -/
theorem span_displacements_iff_posDef_normal {n p : ℕ} (ω : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    Submodule.span ℝ (Set.range (fun t : Fin p ↦ y t - ω)) = ⊤ ↔
      ((dfolsDesignMatrix ω y)ᵀ * dfolsDesignMatrix ω y).PosDef := by
  rw [prop02_span_iff_full_column_rank, dfolsDesignMatrix_rank_eq_iff_mulVec_injective,
    posDef_transpose_mul_self_iff_mulVec_injective]

/-- When `{y_1 - ω, ..., y_p - ω}` spans `ℝ^n`, we have `n ≤ p`, a unique regression minimizer
`(FBar, JBar)` exists for every residual map `r`, and any exact solution to `W θ_i = b_i` is
unique. -/
theorem cor01_unique_minimizer_of_span {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)}
    (hspan : Submodule.span ℝ (Set.range (fun t : Fin p ↦ y t - ω)) = ⊤) :
    n ≤ p ∧
      (∃ FBar JBar, IsDfolsRegressionMinimizer r ω y FBar JBar ∧
        ∀ F' J', IsDfolsRegressionMinimizer r ω y F' J' → F' = FBar ∧ J' = JBar) ∧
      (∀ F₁ J₁ F₂ J₂,
        (∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol F₁ J₁ i).ofLp =
          (dfolsRhsVec r ω y i).ofLp) →
        (∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol F₂ J₂ i).ofLp =
          (dfolsRhsVec r ω y i).ofLp) →
        F₁ = F₂ ∧ J₁ = J₂) := by
  have hrank := (prop02_span_iff_full_column_rank ω y).mp hspan
  have hle : n ≤ p := by
    have hrle := Matrix.rank_le_card_height (dfolsDesignMatrix ω y)
    simp only [hrank, Fintype.card_fin] at hrle; omega
  have hinjW := (dfolsDesignMatrix_rank_eq_iff_mulVec_injective ω y).mp hrank
  have hPD := (span_displacements_iff_posDef_normal ω y).mp hspan
  refine ⟨hle, ?_, fun F₁ J₁ F₂ J₂ h₁ h₂ ↦ dfolsParamCol_eq_iff.mp ?_⟩
  · obtain ⟨FBar, JBar, hmin⟩ := exists_isDfolsRegressionMinimizer r ω y
    refine ⟨FBar, JBar, hmin, fun F' J' hmin' ↦ dfolsParamCol_eq_iff.mp ?_⟩
    rw [isDfolsRegressionMinimizer_iff_normal_eq] at hmin hmin'
    funext i; ext k
    have heq : ((dfolsDesignMatrix ω y)ᵀ * dfolsDesignMatrix ω y) *ᵥ
        ((dfolsParamCol F' J' i).ofLp - (dfolsParamCol FBar JBar i).ofLp) = 0 := by
      rw [Matrix.mulVec_sub, hmin' i, hmin i, sub_self]
    have hdiff : (dfolsParamCol F' J' i).ofLp - (dfolsParamCol FBar JBar i).ofLp = 0 := by
      by_contra hne
      have hpos := hPD.dotProduct_mulVec_pos hne
      rw [star_trivial, heq, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    exact congrFun (sub_eq_zero.mp hdiff) k
  · funext i; ext k; exact congrFun (hinjW ((h₁ i).trans (h₂ i).symm)) k

/-- Linear independence of the sample displacements `{y_1 - ω, ..., y_p - ω}` is equivalent to
full row rank `p + 1` of `dfolsDesignMatrix ω y`. -/
theorem linearIndependent_displacements_iff_full_row_rank {n p : ℕ}
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun t : Fin p ↦ y t - ω) ↔ (dfolsDesignMatrix ω y).rank = p + 1 := by
  have hrow : (dfolsDesignMatrix ω y).rank = p + 1 ↔
      Function.Injective (dfolsDesignMatrix ω y).vecMul := by
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective (B := dfolsDesignMatrix ω y))
  rw [Fintype.linearIndependent_iff, hrow]
  refine ⟨fun hli u v huv ↦ ?_, fun hinj g hg t ↦ ?_⟩
  · dsimp only at huv
    have h0 : (u - v) ᵥ* dfolsDesignMatrix ω y = 0 := by rw [Matrix.sub_vecMul, huv, sub_self]
    have hsum : ∑ t : Fin p, (u - v) t.succ • (y t - ω) = 0 := by
      ext j; have hj := congrFun h0 j.succ
      rw [Pi.zero_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
        dfolsDesignMatrix_row_zero_succ, mul_zero, zero_add] at hj
      simpa using hj
    have hsucc := hli (fun t ↦ (u - v) t.succ) hsum
    have hzero : (u - v) 0 = 0 := by
      have hcol0 := congrFun h0 0
      rw [Pi.zero_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at hcol0
      simpa [hsucc] using hcol0
    ext k; exact Fin.cases (sub_eq_zero.mp hzero) (fun t ↦ sub_eq_zero.mp (hsucc t)) k
  · let c : Fin (p + 1) → ℝ := Fin.cases (-∑ s : Fin p, g s) g
    have hc : c ᵥ* dfolsDesignMatrix ω y = 0 := by
      ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
      · rw [Pi.zero_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]; simp [c]
      · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) hg
        rw [Pi.zero_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
          dfolsDesignMatrix_row_zero_succ, mul_zero, zero_add]
        simpa [c] using hj
    have hc0 : c = 0 := hinj (by dsimp only; rw [hc, Matrix.zero_vecMul])
    exact congrFun hc0 t.succ

/-- Linear independence of `{y_1 - ω, ..., y_p - ω}` is equivalent to surjectivity of
`(dfolsDesignMatrix ω y).mulVec`. -/
theorem linearIndependent_displacements_iff_mulVec_surjective {n p : ℕ}
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun t : Fin p ↦ y t - ω) ↔
      Function.Surjective (dfolsDesignMatrix ω y).mulVec := by
  rw [linearIndependent_displacements_iff_full_row_rank,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- Strict overdetermined full-column-rank characterization: `n < p` with `rank(W) = n + 1` holds
iff `{y_1 - ω, ..., y_p - ω}` spans `ℝ^n` and is linearly dependent. -/
theorem cor01_strict_overdetermined_full_rank_iff {n p : ℕ}
    (ω : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    (n < p ∧ (dfolsDesignMatrix ω y).rank = n + 1) ↔
      (Submodule.span ℝ (Set.range (fun t : Fin p ↦ y t - ω)) = ⊤ ∧
        ¬ LinearIndependent ℝ (fun t : Fin p ↦ y t - ω)) := by
  rw [← prop02_span_iff_full_column_rank, linearIndependent_displacements_iff_full_row_rank]
  refine ⟨fun ⟨hlt, hspan⟩ ↦ ⟨hspan, ?_⟩, fun ⟨hspan, hnot⟩ ↦ ⟨?_, hspan⟩⟩
  · have hrank := (prop02_span_iff_full_column_rank ω y).mp hspan; omega
  · have hrank := (prop02_span_iff_full_column_rank ω y).mp hspan
    have hrle := Matrix.rank_le_card_height (dfolsDesignMatrix ω y)
    simp only [Fintype.card_fin] at hrle; omega

/-- Square-system counterexample (`n = 1, p = 1`): pairwise distinct points `{ω, y_1}` have
`{y_1 - ω}` spanning `ℝ^1` and `W` of full column rank `2`, yet `¬ (n < p)` since `W` is
`2 × 2`. -/
theorem cor01_counterexample_span_not_strict_overdetermined :
    let ω : EuclideanSpace ℝ (Fin 1) := 0
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    Function.Injective (dfolsPool ω y) ∧
      Submodule.span ℝ (Set.range (fun t : Fin 1 ↦ y t - ω)) = ⊤ ∧
      (dfolsDesignMatrix ω y).rank = 2 ∧ ¬ ((1 : ℕ) < 1) := by
  intro ω y
  have hcoord : ∀ t : Fin 2, (dfolsPool ω y t).ofLp 0 = (t : ℝ) := fun t ↦ by
    refine Fin.cases (by simp [ω]) (fun s ↦ ?_) t
    rw [dfolsPool_succ]; fin_cases s; norm_num [y]
  have hinj : Function.Injective (dfolsPool ω y) := fun a b hab ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hab
    rw [hcoord, hcoord] at h0; exact Fin.ext (Nat.cast_injective h0)
  have hspan : Submodule.span ℝ (Set.range (fun t : Fin 1 ↦ y t - ω)) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro z
    have hz : z = (z.ofLp 0) • (y 0 - ω) := by ext i; fin_cases i; simp [ω, y]
    rw [hz]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨hinj, hspan, (prop02_span_iff_full_column_rank ω y).mp hspan, Nat.lt_irrefl 1⟩

/-- Rank-deficient overdetermined counterexample (`n = 2, p = 3`): four pairwise distinct
collinear points in `ℝ^2` satisfy `n < p` and `n ≤ p`, yet fail to span `ℝ^2`. -/
theorem cor01_counterexample_overdetermined_not_span :
    let ω : EuclideanSpace ℝ (Fin 2) := 0
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![3, 0]]
    (2 : ℕ) < 3 ∧ (2 : ℕ) ≤ 3 ∧ Function.Injective (dfolsPool ω y) ∧
      Submodule.span ℝ (Set.range (fun t : Fin 3 ↦ y t - ω)) ≠ ⊤ := by
  intro ω y
  have hcoord : ∀ t : Fin 4, (dfolsPool ω y t).ofLp 0 = (t : ℝ) := fun t ↦ by
    refine Fin.cases (by simp [ω]) (fun s ↦ ?_) t
    rw [dfolsPool_succ]; fin_cases s <;> norm_num [y]
  refine ⟨by omega, by omega, fun a b hab ↦ ?_, fun htop ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hab
    rw [hcoord, hcoord] at h0; exact Fin.ext (Nat.cast_injective h0)
  · have hmem : WithLp.toLp 2 ![0, (1 : ℝ)] ∈
        Submodule.span ℝ (Set.range (fun t : Fin 3 ↦ y t - ω)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    simp [Fin.sum_univ_three, ω, y] at h1

/-- When `{y_1 - ω, ..., y_p - ω}` is linearly independent, `p ≤ n` and every residual map `r`
admits an exact interpolation pair `(FBar, JBar)` achieving zero regression error and global
regression optimality. -/
theorem cor02_exact_solution_of_linearIndependent {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)}
    (hli : LinearIndependent ℝ (fun t : Fin p ↦ y t - ω)) :
    p ≤ n ∧ ∃ (FBar : EuclideanSpace ℝ (Fin m)) (JBar : Matrix (Fin m) (Fin n) ℝ),
      (∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp =
        (dfolsRhsVec r ω y i).ofLp) ∧
      dfolsRegressionObj r ω y FBar JBar = 0 ∧ IsDfolsRegressionMinimizer r ω y FBar JBar := by
  have hrank := (linearIndependent_displacements_iff_full_row_rank ω y).mp hli
  have hp : p ≤ n := by
    have hrle := Matrix.rank_le_card_width (dfolsDesignMatrix ω y)
    simp only [hrank, Fintype.card_fin] at hrle; omega
  have hsurj := (linearIndependent_displacements_iff_mulVec_surjective ω y).mp hli
  choose θ_raw hθ_raw using fun i : Fin m ↦ hsurj (dfolsRhsVec r ω y i).ofLp
  let θ : Fin m → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ WithLp.toLp 2 (θ_raw i)
  have hex : ∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ
      (dfolsParamCol (dfolsUnpackIntercept θ) (dfolsUnpackJacobian θ) i).ofLp =
        (dfolsRhsVec r ω y i).ofLp := fun i ↦ by rw [dfolsParamCol_unpack]; exact hθ_raw i
  exact ⟨hp, dfolsUnpackIntercept θ, dfolsUnpackJacobian θ, hex,
    dfolsRegressionObj_eq_zero_iff_exact.mpr hex,
    (isDfolsRegressionMinimizer_iff_exact_of_consistent (fun i ↦ ⟨θ_raw i, hθ_raw i⟩)).mpr hex⟩

/-- In the strictly underdetermined poised regime (`p < n`, `0 < m`, linearly independent
displacements), at least two distinct exact Jacobian surrogates solve `W θ_i = b_i`. -/
theorem cor02_multiple_exact_solutions_of_lt {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {ω : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)}
    (hli : LinearIndependent ℝ (fun t : Fin p ↦ y t - ω)) (hp : p < n) (hm : 0 < m) :
    ∃ (F₁ : EuclideanSpace ℝ (Fin m)) (J₁ J₂ : Matrix (Fin m) (Fin n) ℝ),
      J₁ ≠ J₂ ∧
        (∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol F₁ J₁ i).ofLp =
          (dfolsRhsVec r ω y i).ofLp) ∧
        (∀ i : Fin m, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol F₁ J₂ i).ofLp =
          (dfolsRhsVec r ω y i).ofLp) := by
  classical
  obtain ⟨_, F₁, J₁, hex₁, _, _⟩ := cor02_exact_solution_of_linearIndependent r hli
  have hrank := (linearIndependent_displacements_iff_full_row_rank ω y).mp hli
  have hnotinj : ¬ Function.Injective (dfolsDesignMatrix ω y).mulVec := by
    rw [← dfolsDesignMatrix_rank_eq_iff_mulVec_injective]; omega
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨u, v, huv, hne⟩ := hnotinj
  let δ : Fin (n + 1) → ℝ := u - v
  have hWδ : dfolsDesignMatrix ω y *ᵥ δ = 0 := by dsimp [δ]; rw [Matrix.mulVec_sub, huv, sub_self]
  have hδ0 : δ 0 = 0 := ((dfolsDesignMatrix_mulVec_eq_zero_iff ω y δ).mp hWδ).1
  let i₀ : Fin m := ⟨0, hm⟩
  let θ₂ : Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
    Function.update (dfolsParamCol F₁ J₁) i₀ (dfolsParamCol F₁ J₁ i₀ + WithLp.toLp 2 δ)
  have hF : dfolsUnpackIntercept θ₂ = F₁ := by
    ext i; by_cases hi : i = i₀
    · subst hi; simp [θ₂, hδ0]
    · simp [θ₂, hi]
  refine ⟨F₁, J₁, dfolsUnpackJacobian θ₂, fun hJeq ↦ ?_, hex₁, fun i ↦ ?_⟩
  · have hcol : dfolsParamCol F₁ J₁ = θ₂ := by funext i; rw [← hF, hJeq, dfolsParamCol_unpack]
    have hi₀ := congrFun hcol i₀
    simp only [θ₂, Function.update_self, left_eq_add] at hi₀
    exact (sub_ne_zero.mpr hne) (congrArg WithLp.ofLp hi₀)
  · have hcol : dfolsParamCol F₁ (dfolsUnpackJacobian θ₂) i = θ₂ i := by
      rw [← hF, dfolsParamCol_unpack]
    rw [hcol]
    by_cases hi : i = i₀
    · subst hi; simp only [θ₂, Function.update_self]
      change dfolsDesignMatrix ω y *ᵥ ((dfolsParamCol F₁ J₁ i₀).ofLp + δ) = _
      rw [Matrix.mulVec_add, hex₁ i₀, hWδ, add_zero]
    · simp only [θ₂, Function.update_of_ne hi]; exact hex₁ i

/-- Collinear underdetermined counterexample (`n = 3, m = 1, p = 2 < n`): pairwise distinct
collinear points in `ℝ^3` with continuous `r(z) = z_0^2` admit no exact solution to `W θ_0 = b_0`.
-/
theorem cor02_underdetermined_counterexample :
    let r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 (fun _ ↦ (z.ofLp 0) ^ 2)
    let ω : EuclideanSpace ℝ (Fin 3) := 0
    let y : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![2, 0, 0]]
    (2 : ℕ) < 3 ∧ Continuous r ∧ Function.Injective (dfolsPool ω y) ∧
      ¬ ∃ (FBar : EuclideanSpace ℝ (Fin 1)) (JBar : Matrix (Fin 1) (Fin 3) ℝ),
        ∀ i : Fin 1, dfolsDesignMatrix ω y *ᵥ (dfolsParamCol FBar JBar i).ofLp =
          (dfolsRhsVec r ω y i).ofLp := by
  intro r ω y
  have hcoord : ∀ t : Fin 3, (dfolsPool ω y t).ofLp 0 = (t : ℝ) := fun t ↦ by
    refine Fin.cases (by simp [ω]) (fun s ↦ ?_) t
    rw [dfolsPool_succ]; fin_cases s <;> norm_num [y]
  refine ⟨by omega, ?_, fun a b hab ↦ ?_, ?_⟩
  · exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ 0).pow 2)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hab
    rw [hcoord, hcoord] at h0; exact Fin.ext (Nat.cast_injective h0)
  · rintro ⟨FBar, JBar, hex⟩
    have h0 := congrFun (hex 0) 0
    have h1 := congrFun (hex 0) ((0 : Fin 2).succ)
    have h2 := congrFun (hex 0) ((1 : Fin 2).succ)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      dfolsDesignMatrix_col_zero, dfolsDesignMatrix_row_zero_succ,
      dfolsDesignMatrix_row_succ_succ, dfolsParamCol_zero, dfolsParamCol_succ,
      dfolsRhsVec_apply, dfolsPool_zero, dfolsPool_succ, add_zero, one_mul] at h0 h1 h2
    simp only [r, ω, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply, sub_zero, zero_mul] at h0 h1 h2
    norm_num at h0 h1 h2; linarith

/-- Concrete non-degenerate 2D regression witness (`n = 2, p = 2, m = 2`) with non-collinear
sample pool `{(1, 1), (2, 1), (1, 3)}` and nonlinear residual `r(z) = (z_0^2, z_0 z_1)`:
`rank(W') = 2`, `rank(W) = 3`, displacements span `ℝ^2`, and a unique regression minimizer exists.
-/
theorem dfolsRegression_2d_witness :
    let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![(z.ofLp 0) ^ 2, z.ofLp 0 * z.ofLp 1]
    let ω : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 3]]
    Continuous r ∧ Function.Injective (dfolsPool ω y) ∧
      (dfolsDispMatrix ω y).rank = 2 ∧ (dfolsDesignMatrix ω y).rank = 3 ∧
      Submodule.span ℝ (Set.range (fun t : Fin 2 ↦ y t - ω)) = ⊤ ∧
      (∃ FBar JBar, IsDfolsRegressionMinimizer r ω y FBar JBar ∧
        ∀ F' J', IsDfolsRegressionMinimizer r ω y F' J' → F' = FBar ∧ J' = JBar) := by
  intro r ω y
  have hcont : Continuous r := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · dsimp; exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2
    · dsimp
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hinj : Function.Injective (dfolsPool ω y) := by
    have hpt0 : (dfolsPool ω y 0).ofLp 0 + 2 * (dfolsPool ω y 0).ofLp 1 = 3 := by
      rw [dfolsPool_zero]; simp [ω]; norm_num
    have hpt1 : (dfolsPool ω y 1).ofLp 0 + 2 * (dfolsPool ω y 1).ofLp 1 = 4 := by
      rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, dfolsPool_succ]; simp [y]; norm_num
    have hpt2 : (dfolsPool ω y 2).ofLp 0 + 2 * (dfolsPool ω y 2).ofLp 1 = 7 := by
      rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, dfolsPool_succ]; simp [y]; norm_num
    have hpt : ∀ t : Fin 3, (dfolsPool ω y t).ofLp 0 + 2 * (dfolsPool ω y t).ofLp 1 =
        (if t.val = 0 then 3 else if t.val = 1 then 4 else 7 : ℝ) := by
      rintro ⟨_ | _ | _ | k, hk⟩
      · exact hpt0
      · exact hpt1
      · exact hpt2
      · omega
    intro a b hab
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0 + 2 * v.ofLp 1) hab
    rw [hpt a, hpt b] at hval
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩ <;>
      first | rfl | omega | (exfalso; norm_num at hval)
  have hspan : Submodule.span ℝ (Set.range (fun t : Fin 2 ↦ y t - ω)) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro z
    have hz : z = (z.ofLp 0) • (y 0 - ω) + ((z.ofLp 1) / 2) • (y 1 - ω) := by
      ext i; fin_cases i <;> simp [ω, y] <;> ring
    rw [hz]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hrankW : (dfolsDesignMatrix ω y).rank = 3 :=
    (prop02_span_iff_full_column_rank ω y).mp hspan
  have hrankW' : (dfolsDispMatrix ω y).rank = 2 := by
    have h := dfolsDesignMatrix_rank_eq_one_add_dispMatrix_rank ω y
    omega
  exact ⟨hcont, hinj, hrankW', hrankW, hspan, (cor01_unique_minimizer_of_span r hspan).2.1⟩

end Papers.arxiv_2603_15580
