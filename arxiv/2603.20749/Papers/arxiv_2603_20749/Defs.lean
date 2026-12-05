module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.FloatingPoint.GammaFactor
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Foundations for BoostConv and Anderson-like Acceleration

This module defines the shared finite-dimensional Euclidean operators, history matrices,
Anderson acceleration updates, plain windowed `BoostConv` states, column-normalized triangular
scaling and condition bounds, stabilized `BoostConv` (`alg:stabilizedBoostConv`) state and iterate
predicates, and local regularity hypotheses (`IsBoostConvRegular`) for `arXiv:2603.20749v2`.

## Main declarations

- `residual`, `basicStep`: nonlinear residual `r(x) = -F(x)` and approximate-Newton step
  `x + B r(x)`.
- `ofCols`, `dropFirstCol`, `appendCol`, `deltaX`, `deltaF`, `deltaXIndexed`, `deltaFIndexed`:
  matrix assembly from Euclidean columns and consecutive or indexed difference histories.
- `andersonGamma`, `andersonAccelStep`, `isLeastSquaresSol_andersonGamma`,
  `andersonGamma_eq_normal_of_injective`: Anderson acceleration least-squares step and
  full-column-rank normal-equation representation.
- `BoostConvState`, `boostConvInit`, `boostConvStep`, `boostConvRun`, `boostConvStep_c_min_norm`,
  `boostConvRun_eq_def_W_V`: plain `BoostConv` state recursion with window size `N`, `k = 0`
  plain initialization `ξ₀ = r₀`, minimum-norm characterization of `c_k`, and piecewise
  `eq:def_W_V` verification.
- `Matrix.frobNorm`, `Matrix.frobeniusCondNumber`, `frobeniusCondNumber_eq_frobNorm_mul_inv`,
  `colNormDiag`, `colNormalize`, `barKappa`, `alphaConst`,
  `pinv_mul_of_isUnitaryCols_of_isUnit`, `frobNorm_mul_transpose_of_isUnitaryCols`,
  `opNorm_one_sub_mul_transpose_le_one`, `opNorm_toEuclideanCLM_le_frobNorm`: Frobenius norm,
  Frobenius condition number, column normalization, uniform condition bound `barKappa`, orthogonal
  projection, and Moore-Penrose factorization identities.
- `IsBoostConvRegular`, `jacInvMatrix`, `RobustBoostConvState`, `robustBoostConvInit`,
  `IsStabilizedIterates`: local regularity assumption at a root `xStar ∈ E`, stabilized
  `BoostConv` state machine foundations, and stabilized-iterate predicate.

## Source correspondence

- `main.tex` (`arXiv:2603.20749v2`):
  - `eq:nonlinear_system` (line 214), `eq:basic_iteration` (line 240).
  - `eq:anderson_it` (line 329): `andersonGamma`, `andersonAccelStep`,
    `isLeastSquaresSol_andersonGamma`, `andersonGamma_eq_normal_of_injective`.
  - `eq:iteration2`--`eq:selection_ck` (lines 349--401, `eq:def_W_V` lines 357--385):
    `BoostConvState`, `boostConvInit`, `boostConvStep`, `boostConvRun`,
    `boostConvStep_c_isLeastSquaresSol`, `boostConvStep_c_min_norm`, `boostConvRun_eq_def_W_V`.
  - `alg:stabilizedBoostConv` (lines 553--586): `RobustBoostConvState`, `robustBoostConvInit`.
  - `Assumption` (lines 616--622) and `lemma5.6` / `lemma_kappa` / `lemma5.7` / `Theorem_conv`
    (lines 637, 700--764, 787--801): `Matrix.frobNorm`, `Matrix.frobeniusCondNumber`,
    `colNormDiag`, `colNormalize`, `barKappa`, `alphaConst`, `IsBoostConvRegular`,
    `IsStabilizedIterates`.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (frobNorm frobNorm_def frobNorm_sq_eq_sum_sq
  frobNorm_nonneg frobNorm_eq_frobenius_norm)
end Matrix

namespace Papers.arxiv_2603_20749

open Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Residuals, basic iteration, and column-matrix helpers -/

section MatrixColumns

/-- The nonlinear residual `r(x) = -F(x)` for `F : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)`. -/
def residual {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -F x

/-- Definitional unfolding of `residual`. -/
theorem residual_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : residual F x = -F x := rfl

@[simp, grind =]
theorem residual_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : residual F x i = -F x i := rfl

/-- One step `x + B r(x)` of the basic approximate-Newton iteration. -/
noncomputable def basicStep {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + B.toEuclideanLin (residual F x)

/-- Definitional unfolding of `basicStep`. -/
theorem basicStep_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    basicStep F B x = x - B.toEuclideanLin (F x) := by
  simp [basicStep, residual, sub_eq_add_neg]

/-- Assemble a matrix `Matrix (Fin n) (Fin d) ℝ` whose `j`-th column is `cols j`. -/
def ofCols {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ cols j i

/-- Definitional unfolding of `ofCols`. -/
theorem ofCols_def {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n)) :
    ofCols cols = Matrix.of fun i j ↦ cols j i := rfl

@[simp, grind =]
theorem ofCols_apply {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin d) :
    ofCols cols i j = cols j i := rfl

/-- Left-multiplying `ofCols cols` by `M` acts columnwise via `M.toEuclideanLin`. -/
theorem mul_ofCols {n m d : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (cols : Fin d → EuclideanSpace ℝ (Fin n)) :
    M * ofCols cols = ofCols fun j ↦ M.toEuclideanLin (cols j) := by
  ext i j
  simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]

/-- Applying `(ofCols cols).toEuclideanLin` to a Euclidean vector `c` forms the linear
combination `∑ j, c j • cols j`. -/
theorem ofCols_toEuclideanLin {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin d)) :
    (ofCols cols).toEuclideanLin c = ∑ j : Fin d, c j • cols j := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- Applying `ofCols cols` to the `j`-th standard basis vector `EuclideanSpace.single j 1`
recovers `cols j`. -/
theorem ofCols_toEuclideanLin_single {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n))
    (j : Fin d) :
    (ofCols cols).toEuclideanLin (EuclideanSpace.single j 1) = cols j := by
  rw [ofCols_toEuclideanLin]
  simp

/-- Drop the first column of an `n × d` matrix, yielding an `n × (d - 1)` matrix. -/
def dropFirstCol {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin (d - 1)) ℝ :=
  A.submatrix id fun j : Fin (d - 1) ↦ ⟨j.1 + 1, by omega⟩

/-- Definitional unfolding of `dropFirstCol`. -/
theorem dropFirstCol_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    dropFirstCol A = A.submatrix id fun j : Fin (d - 1) ↦ ⟨j.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem dropFirstCol_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (j : Fin (d - 1)) :
    dropFirstCol A i j = A i ⟨j.1 + 1, by omega⟩ := rfl

/-- Left multiplication distributes over `dropFirstCol`. -/
theorem mul_dropFirstCol {n m d : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    M * dropFirstCol A = dropFirstCol (M * A) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Append a column vector `v` to the right of `A : Matrix (Fin n) (Fin d) ℝ`. -/
def appendCol {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ A i j') j

/-- Definitional unfolding of `appendCol`. -/
theorem appendCol_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    appendCol A v = Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ A i j') j := rfl

@[simp, grind =]
theorem appendCol_apply_castSucc {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin d) :
    appendCol A v i j.castSucc = A i j := by
  simp [appendCol]

@[simp, grind =]
theorem appendCol_apply_last {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    appendCol A v i (Fin.last d) = v i := by
  simp [appendCol]

/-- Left multiplication distributes over `appendCol`. -/
theorem mul_appendCol {n m d : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    M * appendCol A v = appendCol (M * A) (M.toEuclideanLin v) := by
  ext i j
  cases j using Fin.lastCases with
  | last => simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]
  | cast j' => simp [Matrix.mul_apply]

/-- `appendCol (ofCols cols) v` is `ofCols` of the extended column family. -/
theorem appendCol_ofCols {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    appendCol (ofCols cols) v = ofCols (Fin.lastCases v cols) := by
  ext i j
  cases j using Fin.lastCases <;> simp

/-- `dropFirstCol (ofCols cols)` drops column `0`. -/
theorem dropFirstCol_ofCols {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n)) :
    dropFirstCol (ofCols cols) = ofCols fun j : Fin (d - 1) ↦ cols ⟨j.1 + 1, by omega⟩ := by
  ext i j
  simp

/-- Reindex columns of `Matrix (Fin n) (Fin d) ℝ` along an equality `d = d'`. -/
def castCols {n d d' : ℕ} (h : d = d') (A : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d') ℝ :=
  A.submatrix id (Fin.cast h.symm)

@[simp, grind =]
theorem castCols_rfl {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    castCols rfl A = A := by
  ext i j
  simp [castCols]

@[simp, grind =]
theorem castCols_apply {n d d' : ℕ} (h : d = d') (A : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (j : Fin d') :
    castCols h A i j = A i (Fin.cast h.symm j) := rfl

theorem mul_castCols {n m d d' : ℕ} (h : d = d') (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    M * castCols h A = castCols h (M * A) := by
  subst h
  simp

theorem castCols_ofCols {n d d' : ℕ} (h : d = d')
    (cols : Fin d → EuclideanSpace ℝ (Fin n)) :
    castCols h (ofCols cols) = ofCols fun j : Fin d' ↦ cols (Fin.cast h.symm j) := by
  subst h
  simp

/-- Matrix `ΔX` of `d` consecutive iterate differences `[x(start + 1) - x(start), ...,
x(start + d) - x(start + d - 1)]`. -/
def deltaX {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (start d : ℕ) :
    Matrix (Fin n) (Fin d) ℝ :=
  ofCols fun j : Fin d ↦ x (start + j.1 + 1) - x (start + j.1)

/-- Definitional unfolding of `deltaX`. -/
theorem deltaX_def {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (start d : ℕ) :
    deltaX x start d = ofCols fun j : Fin d ↦ x (start + j.1 + 1) - x (start + j.1) := rfl

/-- Matrix `ΔF` of `d` consecutive function-value differences `[F(x(start + 1)) - F(x(start)),
..., F(x(start + d)) - F(x(start + d - 1))]`. -/
def deltaF {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (start d : ℕ) : Matrix (Fin n) (Fin d) ℝ :=
  ofCols fun j : Fin d ↦ F (x (start + j.1 + 1)) - F (x (start + j.1))

/-- Definitional unfolding of `deltaF`. -/
theorem deltaF_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (start d : ℕ) :
    deltaF F x start d =
      ofCols fun j : Fin d ↦ F (x (start + j.1 + 1)) - F (x (start + j.1)) := rfl

/-- Indexed iterate-difference matrix `ΔX^{ℐ}` with columns `x(idx j) - x(idx j - 1)`. -/
def deltaXIndexed {n d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ) :
    Matrix (Fin n) (Fin d) ℝ :=
  ofCols fun j : Fin d ↦ x (idx j) - x (idx j - 1)

/-- Definitional unfolding of `deltaXIndexed`. -/
theorem deltaXIndexed_def {n d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ) :
    deltaXIndexed x idx = ofCols fun j : Fin d ↦ x (idx j) - x (idx j - 1) := rfl

/-- Indexed residual-difference matrix `ΔF^{ℐ}` with columns `F(x(idx j)) - F(x(idx j - 1))`. -/
def deltaFIndexed {n d : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ) : Matrix (Fin n) (Fin d) ℝ :=
  ofCols fun j : Fin d ↦ F (x (idx j)) - F (x (idx j - 1))

/-- Definitional unfolding of `deltaFIndexed`. -/
theorem deltaFIndexed_def {n d : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ) :
    deltaFIndexed F x idx = ofCols fun j : Fin d ↦ F (x (idx j)) - F (x (idx j - 1)) := rfl

theorem deltaX_eq_deltaXIndexed {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (start d : ℕ) :
    deltaX x start d = deltaXIndexed x fun j : Fin d ↦ start + j.1 + 1 := by
  ext i j
  simp [deltaX, deltaXIndexed]

theorem deltaF_eq_deltaFIndexed {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (start d : ℕ) :
    deltaF F x start d = deltaFIndexed F x fun j : Fin d ↦ start + j.1 + 1 := by
  ext i j
  simp [deltaF, deltaFIndexed]

end MatrixColumns

/-! ### Anderson acceleration (`eq:anderson_it`) -/

section AndersonAcceleration

/-- Minimum-norm least-squares coefficient vector `γ_k = ΔF_k† f` in Anderson acceleration. -/
noncomputable def andersonGamma {n m : ℕ} (ΔF : Matrix (Fin n) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ΔF.pinv.toEuclideanLin f

/-- Definitional unfolding of `andersonGamma`. -/
theorem andersonGamma_def {n m : ℕ} (ΔF : Matrix (Fin n) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    andersonGamma ΔF f = ΔF.pinv.toEuclideanLin f := rfl

/-- `andersonGamma ΔF f` solves the Anderson Euclidean least-squares problem
`argmin_γ ‖f - ΔF γ‖₂²`. -/
theorem isLeastSquaresSol_andersonGamma {n m : ℕ} (ΔF : Matrix (Fin n) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    ΔF.IsLeastSquaresSol f (andersonGamma ΔF f) :=
  Matrix.isLeastSquaresSol_pinv ΔF f

/-- When `ΔF` has full column rank, `andersonGamma ΔF f = (ΔFᵀ ΔF)⁻¹ ΔFᵀ f`. -/
theorem andersonGamma_eq_normal_of_injective {n m : ℕ} {ΔF : Matrix (Fin n) (Fin m) ℝ}
    (hΔF : Function.Injective ΔF.mulVec) (f : EuclideanSpace ℝ (Fin n)) :
    andersonGamma ΔF f = ((ΔFᵀ * ΔF)⁻¹ * ΔFᵀ).toEuclideanLin f := by
  rw [andersonGamma_def, Matrix.pinv_eq_of_mulVec_injective hΔF,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- When `ΔF` has full column rank, `andersonGamma ΔF f` is the unique least-squares
minimizer of `‖ΔF γ - f‖₂`. -/
theorem isLeastSquaresSol_iff_eq_andersonGamma_of_injective {n m : ℕ}
    {ΔF : Matrix (Fin n) (Fin m) ℝ} (hΔF : Function.Injective ΔF.mulVec)
    (f : EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin m)) :
    ΔF.IsLeastSquaresSol f γ ↔ γ = andersonGamma ΔF f := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, andersonGamma_def]
  have hunit : IsUnit (ΔFᵀ * ΔF) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective ΔF).mpr hΔF
  have hdet : IsUnit (ΔFᵀ * ΔF).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    have hmul : (ΔFᵀ * ΔF)⁻¹ *ᵥ ((ΔFᵀ * ΔF) *ᵥ γ.ofLp) =
        (ΔFᵀ * ΔF)⁻¹ *ᵥ (ΔFᵀ *ᵥ f.ofLp) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        congrArg ((ΔFᵀ * ΔF)⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at hmul
    rw [Matrix.pinv_eq_of_mulVec_injective hΔF, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hmul
  · intro h
    subst h
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv ΔF f.ofLp

/-- One step of Anderson acceleration `x + β F(x) - (ΔX + β ΔF) γ`. -/
noncomputable def andersonAccelStep {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + β • F x - (ΔX + β • ΔF).toEuclideanLin (andersonGamma ΔF (F x))

/-- Definitional unfolding of `andersonAccelStep`. -/
theorem andersonAccelStep_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    andersonAccelStep F β ΔX ΔF x =
      x + β • F x - (ΔX + β • ΔF).toEuclideanLin (andersonGamma ΔF (F x)) := rfl

end AndersonAcceleration

/-! ### Plain BoostConv state machine (`eq:iteration2`--`eq:selection_ck`) -/

section PlainBoostConv

/-- State of the plain windowed `BoostConv` algorithm at step `step` with `colCount` active
history columns in `W` and `V`. -/
structure BoostConvState (n : ℕ) where
  /-- Current outer iteration index `k`. -/
  step : ℕ
  /-- Number of active history columns currently stored in `W` and `V`. -/
  colCount : ℕ
  /-- Current iterate `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Matrix `W_k ∈ ℝ^{n × colCount}` of recombined residual differences. -/
  W : Matrix (Fin n) (Fin colCount) ℝ
  /-- Matrix `V_k ∈ ℝ^{n × colCount}` of consecutive residual differences. -/
  V : Matrix (Fin n) (Fin colCount) ℝ
  /-- Recombined residual vector `ξ_k ∈ ℝ^n` used in `x_{k+1} = x_k + B ξ_k`. -/
  xi : EuclideanSpace ℝ (Fin n)

/-- Initial plain `BoostConv` state at `k = 0`: `colCount = 0`, `x = x₀`, `ξ₀ = r₀ = -F(x₀)`. -/
def boostConvInit {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : BoostConvState n where
  step := 0
  colCount := 0
  x := x₀
  W := 0
  V := 0
  xi := residual F x₀

/-- One transition step of plain `BoostConv` with window size `N`. For `N = 0`, no history
columns are stored; for `N ≥ 1`, up to `N` columns are maintained (`eq:def_W_V`, `eq:xi_def`,
`eq:selection_ck`). -/
noncomputable def boostConvStep {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (s : BoostConvState n) : BoostConvState n :=
  let xNext := s.x + B.toEuclideanLin s.xi
  let rCur := residual F s.x
  let rNext := residual F xNext
  let wCol := s.xi + rNext - rCur
  let vCol := rCur - rNext
  if N = 0 then
    { step := s.step + 1
      colCount := 0
      x := xNext
      W := 0
      V := 0
      xi := rNext }
  else if s.colCount < N then
    let WNext := appendCol s.W wCol
    let VNext := appendCol s.V vCol
    let cNext := VNext.pinv.toEuclideanLin rNext
    { step := s.step + 1
      colCount := s.colCount + 1
      x := xNext
      W := WNext
      V := VNext
      xi := rNext + WNext.toEuclideanLin cNext }
  else
    let WNext := appendCol (dropFirstCol s.W) wCol
    let VNext := appendCol (dropFirstCol s.V) vCol
    let cNext := VNext.pinv.toEuclideanLin rNext
    { step := s.step + 1
      colCount := (s.colCount - 1) + 1
      x := xNext
      W := WNext
      V := VNext
      xi := rNext + WNext.toEuclideanLin cNext }

/-- Run `k` steps of plain `BoostConv` starting from `x₀`. -/
noncomputable def boostConvRun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → BoostConvState n
  | 0 => boostConvInit F x₀
  | k + 1 => boostConvStep F B N (boostConvRun F B N x₀ k)

theorem boostConvRun_zero {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    boostConvRun F B N x₀ 0 = boostConvInit F x₀ := rfl

theorem boostConvRun_succ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    boostConvRun F B N x₀ (k + 1) = boostConvStep F B N (boostConvRun F B N x₀ k) := rfl

@[simp, grind =]
theorem boostConvStep_step {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (s : BoostConvState n) :
    (boostConvStep F B N s).step = s.step + 1 := by
  dsimp [boostConvStep]
  split_ifs <;> rfl

@[simp, grind =]
theorem boostConvRun_step {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (boostConvRun F B N x₀ k).step = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [boostConvRun_succ, boostConvStep_step, ih]

theorem boostConvRun_colCount {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    (boostConvRun F B N x₀ k).colCount = min N k := by
  induction k with
  | zero => simp [boostConvRun, boostConvInit]
  | succ k ih =>
    rw [boostConvRun_succ]
    dsimp [boostConvStep]
    split_ifs with h0 hlt
    · exact False.elim (hN.ne' h0)
    · simp only [ih] at hlt ⊢
      omega
    · simp only [ih] at hlt ⊢
      omega

theorem boostConvRun_x_succ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (boostConvRun F B N x₀ (k + 1)).x =
      (boostConvRun F B N x₀ k).x + B.toEuclideanLin (boostConvRun F B N x₀ k).xi := by
  rw [boostConvRun_succ]
  dsimp [boostConvStep]
  split_ifs <;> rfl

theorem boostConvStep_c_isLeastSquaresSol {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (s : BoostConvState n) :
    let s' := boostConvStep F B N s
    let rNext := residual F s'.x
    s'.V.IsLeastSquaresSol rNext (s'.V.pinv.toEuclideanLin rNext) := by
  intro s' rNext
  exact Matrix.isLeastSquaresSol_pinv s'.V rNext

/-- Minimum-norm characterization of `c_k = V_k† r_k` (`eq:selection_ck`, `main.tex:399--401`):
among all least-squares minimizers `c` of `‖r_k - V_k c‖₂`, `V_k† r_k` has minimum Euclidean norm,
and equality `‖c‖ = ‖V_k† r_k‖` holds if and only if `c = V_k† r_k`. -/
theorem boostConvStep_c_min_norm {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (s : BoostConvState n)
    {c : EuclideanSpace ℝ (Fin (boostConvStep F B N s).colCount)}
    (hc : (boostConvStep F B N s).V.IsLeastSquaresSol
      (residual F (boostConvStep F B N s).x) c) :
    let s' := boostConvStep F B N s
    let rNext := residual F s'.x
    ‖s'.V.pinv.toEuclideanLin rNext‖ ≤ ‖c‖ ∧
      (‖c‖ = ‖s'.V.pinv.toEuclideanLin rNext‖ ↔ c = s'.V.pinv.toEuclideanLin rNext) := by
  intro s' rNext
  exact ⟨Matrix.norm_pinv_toEuclideanLin_le hc, Matrix.norm_eq_norm_pinv_iff_eq hc⟩

private lemma boostConvStep_eq_of_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : s.colCount < N) :
    let xNext := s.x + B.toEuclideanLin s.xi
    let rCur := residual F s.x
    let rNext := residual F xNext
    let WNext := appendCol s.W (s.xi + rNext - rCur)
    let VNext := appendCol s.V (rCur - rNext)
    boostConvStep F B N s =
      { step := s.step + 1
        colCount := s.colCount + 1
        x := xNext
        W := WNext
        V := VNext
        xi := rNext + WNext.toEuclideanLin (VNext.pinv.toEuclideanLin rNext) } := by
  change (if N = 0 then _ else if s.colCount < N then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hN h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]

private lemma boostConvStep_eq_of_not_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : ¬ s.colCount < N) :
    let xNext := s.x + B.toEuclideanLin s.xi
    let rCur := residual F s.x
    let rNext := residual F xNext
    let WNext := appendCol (dropFirstCol s.W) (s.xi + rNext - rCur)
    let VNext := appendCol (dropFirstCol s.V) (rCur - rNext)
    boostConvStep F B N s =
      { step := s.step + 1
        colCount := (s.colCount - 1) + 1
        x := xNext
        W := WNext
        V := VNext
        xi := rNext + WNext.toEuclideanLin (VNext.pinv.toEuclideanLin rNext) } := by
  change (if N = 0 then _ else if s.colCount < N then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hN h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)]

private lemma boostConvStep_WV_of_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : s.colCount < N) :
    ∃ h : s.colCount + 1 = (boostConvStep F B N s).colCount,
      (boostConvStep F B N s).W = castCols h
        (appendCol s.W (s.xi + residual F (boostConvStep F B N s).x - residual F s.x)) ∧
      (boostConvStep F B N s).V = castCols h
        (appendCol s.V (residual F s.x - residual F (boostConvStep F B N s).x)) := by
  rw [boostConvStep_eq_of_lt F B hN hlt]
  exact ⟨rfl, (castCols_rfl _).symm, (castCols_rfl _).symm⟩

private lemma boostConvStep_WV_of_not_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : ¬ s.colCount < N) :
    ∃ h : (s.colCount - 1) + 1 = (boostConvStep F B N s).colCount,
      (boostConvStep F B N s).W = castCols h
        (appendCol (dropFirstCol s.W)
          (s.xi + residual F (boostConvStep F B N s).x - residual F s.x)) ∧
      (boostConvStep F B N s).V = castCols h
        (appendCol (dropFirstCol s.V)
          (residual F s.x - residual F (boostConvStep F B N s).x)) := by
  rw [boostConvStep_eq_of_not_lt F B hN hlt]
  exact ⟨rfl, (castCols_rfl _).symm, (castCols_rfl _).symm⟩

private lemma castCols_appendCol_zero_pair {n d₁ d₂ : ℕ} (h1 : d₁ = 0) (h2 : d₁ + 1 = d₂)
    (W V : Matrix (Fin n) (Fin d₁) ℝ) (w v : EuclideanSpace ℝ (Fin n)) :
    ∃ h : (1 : ℕ) = d₂,
      castCols h2 (appendCol W w) = castCols h (ofCols fun _ : Fin 1 ↦ w) ∧
      castCols h2 (appendCol V v) = castCols h (ofCols fun _ : Fin 1 ↦ v) := by
  subst h1 h2
  refine ⟨rfl, ?_, ?_⟩
  · ext i j
    have hj0 : j = Fin.last 0 := Fin.ext (by omega)
    rw [castCols_rfl, hj0, appendCol_apply_last, castCols_apply, ofCols_apply]
  · ext i j
    have hj0 : j = Fin.last 0 := Fin.ext (by omega)
    rw [castCols_rfl, hj0, appendCol_apply_last, castCols_apply, ofCols_apply]

/-- Piecewise verification of `eq:def_W_V` (`main.tex:357--385`) for `0 < N` and `1 ≤ k`:
when `N = 1 ∨ k = 1`, `W_k` and `V_k` have a single column `wCol` and `vCol`; when `1 < k ∧ k ≤ N`,
`W_k` and `V_k` append `wCol` and `vCol` to `W_{k-1}` and `V_{k-1}`; when `N < k`, `W_k` and
`V_k` drop the first column of `W_{k-1}` and `V_{k-1}` and append `wCol` and `vCol`. -/
theorem boostConvRun_eq_def_W_V {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    let sPrev := boostConvRun F B N x₀ (k - 1)
    let sCur := boostConvRun F B N x₀ k
    let rPrev := residual F sPrev.x
    let rCur := residual F sCur.x
    let wCol := sPrev.xi + rCur - rPrev
    let vCol := rPrev - rCur
    ((N = 1 ∨ k = 1) →
      sCur.colCount = 1 ∧
        ∃ h : (1 : ℕ) = sCur.colCount,
          sCur.W = castCols h (ofCols fun _ : Fin 1 ↦ wCol) ∧
          sCur.V = castCols h (ofCols fun _ : Fin 1 ↦ vCol)) ∧
    ((1 < k ∧ k ≤ N) →
      sCur.colCount = k ∧
        ∃ h : sPrev.colCount + 1 = sCur.colCount,
          sCur.W = castCols h (appendCol sPrev.W wCol) ∧
          sCur.V = castCols h (appendCol sPrev.V vCol)) ∧
    (N < k →
      sCur.colCount = N ∧
        ∃ h : (sPrev.colCount - 1) + 1 = sCur.colCount,
          sCur.W = castCols h (appendCol (dropFirstCol sPrev.W) wCol) ∧
          sCur.V = castCols h (appendCol (dropFirstCol sPrev.V) vCol)) := by
  rcases k with _ | m
  · omega
  · intro sPrev sCur rPrev rCur wCol vCol
    have hsPrev_col : sPrev.colCount = min N m := boostConvRun_colCount F B hN x₀ m
    have hsCur_col : sCur.colCount = min N (m + 1) := boostConvRun_colCount F B hN x₀ (m + 1)
    refine ⟨?_, ?_, ?_⟩
    · intro h1
      have hcol1 : sCur.colCount = 1 := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hlt : sPrev.colCount < N := by omega
        obtain ⟨h2, hW, hV⟩ := boostConvStep_WV_of_lt F B hN.ne' hlt
        obtain ⟨h, hW', hV'⟩ :=
          castCols_appendCol_zero_pair (by omega : sPrev.colCount = 0) h2 sPrev.W sPrev.V wCol vCol
        exact ⟨hcol1, h, hW.trans hW', hV.trans hV'⟩
      · have hnlt : ¬ sPrev.colCount < N := by omega
        obtain ⟨h2, hW, hV⟩ := boostConvStep_WV_of_not_lt F B hN.ne' hnlt
        obtain ⟨h, hW', hV'⟩ := castCols_appendCol_zero_pair
          (by omega : sPrev.colCount - 1 = 0) h2
          (dropFirstCol sPrev.W) (dropFirstCol sPrev.V) wCol vCol
        exact ⟨hcol1, h, hW.trans hW', hV.trans hV'⟩
    · rintro ⟨hm1, hmN⟩
      have hcolk : sCur.colCount = m + 1 := by omega
      have hlt : sPrev.colCount < N := by omega
      exact ⟨hcolk, boostConvStep_WV_of_lt F B hN.ne' hlt⟩
    · intro hNk
      have hcolN : sCur.colCount = N := by omega
      have hnlt : ¬ sPrev.colCount < N := by omega
      exact ⟨hcolN, boostConvStep_WV_of_not_lt F B hN.ne' hnlt⟩

end PlainBoostConv

/-! ### Frobenius norm, condition number, and Moore-Penrose helpers -/

section FrobeniusAndPinv

theorem frobNorm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    M.frobNorm ^ 2 = (Mᵀ * M).trace := by
  rw [Matrix.frobNorm_sq_eq_sum_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem frobNorm_sq_eq_sum_col_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    M.frobNorm ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
  rw [Matrix.frobNorm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.col_apply, Real.norm_eq_abs, sq_abs]

theorem frobNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).frobNorm ≤ A.frobNorm * B.frobNorm := by
  rw [Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_eq_frobenius_norm,
    Matrix.frobNorm_eq_frobenius_norm]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_mul A B

theorem abs_apply_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) :
    |M i j| ≤ M.frobNorm := by
  rw [Matrix.frobNorm_eq_frobenius_norm]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.norm_apply_le_frobenius_norm M i j

theorem norm_col_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (j : n) :
    ‖WithLp.toLp 2 (M.col j)‖ ≤ M.frobNorm := by
  refine (sq_le_sq₀ (norm_nonneg _) (Matrix.frobNorm_nonneg M)).mp ?_
  rw [frobNorm_sq_eq_sum_col_norm_sq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖WithLp.toLp 2 (M.col k)‖) (Finset.mem_univ j)

/-- The Euclidean spectral norm `‖toEuclideanCLM M‖` is bounded above by the Frobenius norm. -/
theorem opNorm_toEuclideanCLM_le_frobNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ ≤ M.frobNorm := by
  rw [Matrix.frobNorm_eq_frobenius_norm]
  open scoped Matrix.Norms.Frobenius in
  exact (Matrix.frobenius_norm_sandwich_opNorm_toEuclideanCLM M).1

/-- Rewrite `R.frobeniusCondNumber` in terms of `Matrix.frobNorm`. -/
theorem frobeniusCondNumber_eq_frobNorm_mul_inv {m : Type*} [Fintype m] [DecidableEq m]
    (R : Matrix m m ℝ) :
    R.frobeniusCondNumber = R.frobNorm * R⁻¹.frobNorm := by
  rw [Matrix.frobeniusCondNumber_def, Matrix.frobNorm_eq_frobenius_norm,
    Matrix.frobNorm_eq_frobenius_norm]

/-- Diagonal matrix `D = diag(‖A e₁‖, ..., ‖A e_d‖)` of Euclidean column norms (`lemma5.6`,
`main.tex:707`). -/
noncomputable def colNormDiag {m d : Type*} [Fintype m] [DecidableEq d]
    (A : Matrix m d ℝ) : Matrix d d ℝ :=
  Matrix.diagonal fun j ↦ ‖WithLp.toLp 2 (A.col j)‖

/-- Definitional unfolding of `colNormDiag`. -/
theorem colNormDiag_def {m d : Type*} [Fintype m] [DecidableEq d]
    (A : Matrix m d ℝ) :
    colNormDiag A = Matrix.diagonal fun j ↦ ‖WithLp.toLp 2 (A.col j)‖ := rfl

@[simp, grind =]
theorem colNormDiag_apply {m d : Type*} [Fintype m] [DecidableEq d]
    (A : Matrix m d ℝ) (i j : d) :
    colNormDiag A i j = if i = j then ‖WithLp.toLp 2 (A.col j)‖ else 0 := by
  by_cases h : i = j <;> simp [colNormDiag, h]

theorem isUnit_colNormDiag_iff {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) :
    IsUnit (colNormDiag A) ↔ ∀ j : d, ‖WithLp.toLp 2 (A.col j)‖ ≠ 0 := by
  rw [colNormDiag_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

theorem inv_colNormDiag {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) (hA : ∀ j : d, ‖WithLp.toLp 2 (A.col j)‖ ≠ 0) :
    (colNormDiag A)⁻¹ = Matrix.diagonal fun j ↦ (‖WithLp.toLp 2 (A.col j)‖)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [colNormDiag_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hA i)]
  · simp [hij]

/-- Column-normalized matrix `A D⁻¹` (`bar{R}_k = R_k D_k⁻¹` in `lemma5.6`, `main.tex:707`). -/
noncomputable def colNormalize {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) : Matrix m d ℝ :=
  A * (colNormDiag A)⁻¹

/-- Definitional unfolding of `colNormalize`. -/
theorem colNormalize_def {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) :
    colNormalize A = A * (colNormDiag A)⁻¹ := rfl

@[simp, grind =]
theorem colNormalize_apply {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) (hA : ∀ j : d, ‖WithLp.toLp 2 (A.col j)‖ ≠ 0) (i : m) (j : d) :
    colNormalize A i j = A i j / ‖WithLp.toLp 2 (A.col j)‖ := by
  rw [colNormalize_def, inv_colNormDiag A hA, Matrix.mul_diagonal, div_eq_mul_inv]

theorem colNormalize_mul_colNormDiag {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) (hA : ∀ j : d, ‖WithLp.toLp 2 (A.col j)‖ ≠ 0) :
    colNormalize A * colNormDiag A = A := by
  have hdet : IsUnit (colNormDiag A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_colNormDiag_iff A).mpr hA)
  rw [colNormalize_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

theorem norm_col_colNormalize {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) (hA : ∀ j : d, ‖WithLp.toLp 2 (A.col j)‖ ≠ 0) (j : d) :
    ‖WithLp.toLp 2 ((colNormalize A).col j)‖ = 1 := by
  have hcol : WithLp.toLp 2 ((colNormalize A).col j) =
      (‖WithLp.toLp 2 (A.col j)‖)⁻¹ • WithLp.toLp 2 (A.col j) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.col_apply, colNormalize_apply A hA, div_eq_mul_inv, mul_comm]
  rw [hcol, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (hA j)]

theorem frobNorm_colNormalize {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) (hA : ∀ j : d, ‖WithLp.toLp 2 (A.col j)‖ ≠ 0) :
    (colNormalize A).frobNorm = Real.sqrt (Fintype.card d) := by
  refine (sq_eq_sq₀ (Matrix.frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_col_norm_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [norm_col_colNormalize A hA]

theorem abs_apply_colNormalize_le_one {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) (i : m) (j : d) :
    |colNormalize A i j| ≤ 1 := by
  by_cases hA : ∀ k : d, ‖WithLp.toLp 2 (A.col k)‖ ≠ 0
  · rw [colNormalize_apply A hA, abs_div, abs_of_nonneg (norm_nonneg _)]
    have hle : |A i j| ≤ ‖WithLp.toLp 2 (A.col j)‖ := by
      refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
      rw [sq_abs, EuclideanSpace.norm_sq_eq]
      have hmem : i ∈ (Finset.univ : Finset m) := Finset.mem_univ i
      simpa [Matrix.col_apply, Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun x _ ↦ sq_nonneg (A.col j x)) hmem
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  · have hnot : ¬ IsUnit (colNormDiag A) := by rwa [isUnit_colNormDiag_iff]
    have hinv0 : (colNormDiag A)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hnot]
    simp [colNormalize_def, hinv0]

theorem isUpperTriangular_colNormalize {d : Type*} [Fintype d] [DecidableEq d] [LT d]
    {R : Matrix d d ℝ} (hR : R.IsUpperTriangular) :
    (colNormalize R).IsUpperTriangular := by
  by_cases hA : ∀ k : d, ‖WithLp.toLp 2 (R.col k)‖ ≠ 0
  · intro i j hij
    rw [colNormalize_apply R hA, hR hij, zero_div]
  · have hnot : ¬ IsUnit (colNormDiag R) := by rwa [isUnit_colNormDiag_iff]
    have hinv0 : (colNormDiag R)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hnot]
    intro i j _
    simp [colNormalize_def, hinv0]

theorem diag_pos_colNormalize {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℝ} (hdiag : ∀ j : d, 0 < R j j) (j : d) :
    0 < colNormalize R j j := by
  have hne : ∀ k : d, ‖WithLp.toLp 2 (R.col k)‖ ≠ 0 := by
    intro k hk
    have hcol0 : WithLp.toLp 2 (R.col k) = 0 := norm_eq_zero.mp hk
    have hk0 : R k k = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ d ↦ v k) hcol0
      simpa [Matrix.col_apply] using this
    exact (hdiag k).ne' hk0
  rw [colNormalize_apply R hne]
  have hpos : 0 < ‖WithLp.toLp 2 (R.col j)‖ := lt_of_le_of_ne (norm_nonneg _) (hne j).symm
  exact div_pos (hdiag j) hpos

theorem isUnit_colNormalize {d : Type*} [Fintype d] [LinearOrder d]
    {R : Matrix d d ℝ} (hR : R.IsUpperTriangular) (hdiag : ∀ j : d, 0 < R j j) :
    IsUnit (colNormalize R) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine Ne.isUnit ((Matrix.IsUpperTriangular.det_ne_zero_iff
    (isUpperTriangular_colNormalize hR)).mpr fun j ↦ ?_)
  exact (diag_pos_colNormalize hdiag j).ne'

theorem norm_col_ne_zero_of_isUnit {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℝ} (hR : IsUnit R) (j : d) :
    ‖WithLp.toLp 2 (R.col j)‖ ≠ 0 := by
  intro h0
  have hcol : R.col j = 0 := congrArg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp h0)
  have hmul : R *ᵥ Pi.single j 1 = 0 := by
    simp [Matrix.mulVec_single, hcol]
  have hinj : R⁻¹ *ᵥ (R *ᵥ Pi.single j 1) = R⁻¹ *ᵥ 0 := congrArg (R⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinj
  have h1 := congrFun hinj j
  simp at h1

theorem inv_eq_inv_colNormDiag_mul_inv_colNormalize {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℝ} (hR : IsUnit R) :
    R⁻¹ = (colNormDiag R)⁻¹ * (colNormalize R)⁻¹ := by
  have hcol : ∀ j : d, ‖WithLp.toLp 2 (R.col j)‖ ≠ 0 := norm_col_ne_zero_of_isUnit hR
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hdetMul : IsUnit (colNormalize R * colNormDiag R).det := by
    rwa [colNormalize_mul_colNormDiag R hcol]
  rw [Matrix.det_mul] at hdetMul
  have hdetN : IsUnit (colNormalize R).det := (IsUnit.mul_iff.mp hdetMul).1
  have hdetD : IsUnit (colNormDiag R).det := (IsUnit.mul_iff.mp hdetMul).2
  refine Matrix.inv_eq_right_inv ?_
  calc R * ((colNormDiag R)⁻¹ * (colNormalize R)⁻¹)
      = (colNormalize R * colNormDiag R) * ((colNormDiag R)⁻¹ * (colNormalize R)⁻¹) := by
          rw [colNormalize_mul_colNormDiag R hcol]
    _ = colNormalize R * (colNormDiag R * (colNormDiag R)⁻¹) * (colNormalize R)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = colNormalize R * (colNormalize R)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdetD, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hdetN

theorem inv_apply_eq_colNormalize_inv_div {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℝ} (hR : IsUnit R) (p j : d) :
    R⁻¹ p j = (colNormalize R)⁻¹ p j / ‖WithLp.toLp 2 (R.col p)‖ := by
  have hcol : ∀ k : d, ‖WithLp.toLp 2 (R.col k)‖ ≠ 0 := norm_col_ne_zero_of_isUnit hR
  rw [inv_eq_inv_colNormDiag_mul_inv_colNormalize hR, inv_colNormDiag R hcol,
    Matrix.diagonal_mul, div_eq_mul_inv, mul_comm]

/-- Uniform condition bound `barKappa τ N = N ^ (3/2) * τ⁻¹ * (1 + τ⁻¹) ^ (N - 1)`
(`lemma_kappa`, `main.tex:747`). -/
noncomputable def barKappa (τ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ ((3 : ℝ) / 2) * τ⁻¹ * (1 + τ⁻¹) ^ (N - 1)

/-- Definitional unfolding of `barKappa`. -/
theorem barKappa_def (τ : ℝ) (N : ℕ) :
    barKappa τ N = (N : ℝ) ^ ((3 : ℝ) / 2) * τ⁻¹ * (1 + τ⁻¹) ^ (N - 1) := rfl

theorem barKappa_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) : 0 ≤ barKappa τ N := by
  rw [barKappa_def]
  have hpow : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hinv : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ
  have hbase : 0 ≤ 1 + τ⁻¹ := by linarith
  exact mul_nonneg (mul_nonneg hpow hinv) (pow_nonneg hbase _)

theorem barKappa_eq_mul_sqrt (τ : ℝ) (N : ℕ) :
    barKappa τ N = (N : ℝ) * Real.sqrt (N : ℝ) * τ⁻¹ * (1 + τ⁻¹) ^ (N - 1) := by
  rw [barKappa_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpow : (N : ℝ) ^ ((3 : ℝ) / 2) = (N : ℝ) * Real.sqrt (N : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / (2 : ℝ) by norm_num, Real.rpow_add hNpos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hpow]

/-- Dimension constant `α(d) = √(d (d + 1) (2 d + 1) / 6)` (`lemma5.7`, `main.tex:763`). -/
noncomputable def alphaConst (d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6)

/-- Definitional unfolding of `alphaConst`. -/
theorem alphaConst_def (d : ℕ) :
    alphaConst d = Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) := rfl

theorem alphaConst_nonneg (d : ℕ) : 0 ≤ alphaConst d :=
  Real.sqrt_nonneg _

theorem alphaConst_sq (d : ℕ) :
    alphaConst d ^ 2 = (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6 := by
  rw [alphaConst_def, Real.sq_sqrt (by positivity)]

theorem sum_range_sq_cast (d : ℕ) :
    (∑ j ∈ Finset.range d, ((j : ℝ) + 1) ^ 2) =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem alphaConst_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : alphaConst d₁ ≤ alphaConst d₂ := by
  refine Real.sqrt_le_sqrt ?_
  have hd : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr h
  gcongr

/-- Moore-Penrose inverse of a skinny QR factorization: if `Q` has orthonormal columns
(`Qᴴ * Q = 1`) and `R` is invertible, then `(Q * R).pinv = R⁻¹ * Qᵀ`. -/
theorem pinv_mul_of_isUnitaryCols_of_isUnit {m d : ℕ}
    {Q : Matrix (Fin m) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    (Q * R).pinv = R⁻¹ * Qᵀ := by
  have hQT : Qᵀ * Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (Q * R) * (R⁻¹ * Qᵀ) * (Q * R)
        = Q * (R * R⁻¹) * (Qᵀ * Q) * R := by simp only [Matrix.mul_assoc]
      _ = Q * R := by rw [Matrix.mul_nonsing_inv R hdet, hQT, Matrix.mul_one, Matrix.mul_one]
  · calc (R⁻¹ * Qᵀ) * (Q * R) * (R⁻¹ * Qᵀ)
        = R⁻¹ * (Qᵀ * Q) * (R * R⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * Qᵀ := by rw [hQT, Matrix.mul_nonsing_inv R hdet, Matrix.mul_one, Matrix.mul_one]
  · have hmul : (Q * R) * (R⁻¹ * Qᵀ) = Q * Qᵀ := by
      calc (Q * R) * (R⁻¹ * Qᵀ)
          = Q * (R * R⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * Qᵀ := by rw [Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
    rw [hmul]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self Q
  · have hmul : (R⁻¹ * Qᵀ) * (Q * R) = 1 := by
      calc (R⁻¹ * Qᵀ) * (Q * R)
          = R⁻¹ * (Qᵀ * Q) * R := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ * R := by rw [hQT, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul R hdet
    rw [hmul]
    exact Matrix.isHermitian_one

/-- Right multiplication by `Qᵀ` preserves Frobenius norm when `Q` has orthonormal columns. -/
theorem frobNorm_mul_transpose_of_isUnitaryCols {n d : ℕ}
    (M : Matrix (Fin n) (Fin d) ℝ) {Q : Matrix (Fin n) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) :
    (M * Qᵀ).frobNorm = M.frobNorm := by
  have hQT : Qᵀ * Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  refine (sq_eq_sq₀ (Matrix.frobNorm_nonneg _) (Matrix.frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_trace, frobNorm_sq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (Q * Mᵀ * (M * Qᵀ)).trace
      = (Qᵀ * (Q * Mᵀ * M)).trace := by
          rw [← Matrix.mul_assoc (Q * Mᵀ) M Qᵀ, Matrix.trace_mul_comm]
    _ = ((Qᵀ * Q) * (Mᵀ * M)).trace := by simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by rw [hQT, Matrix.one_mul]

/-- The orthogonal complement projector `I - Q Qᵀ` has Euclidean spectral norm at most `1`. -/
theorem opNorm_one_sub_mul_transpose_le_one {n d : ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} (hQ : Q.IsUnitaryCols) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - Q * Qᵀ)‖ ≤ 1 := by
  have hQT : Qᵀ * Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hqq : Q * Qᵀ * (Q * Qᵀ) = Q * Qᵀ := by
    calc Q * Qᵀ * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [hQT, Matrix.mul_one]
  have hidem : (1 - Q * Qᵀ)ᵀ * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hqq]
    abel
  have hnorm_sq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - Q * Qᵀ) v‖ ^ 2 =
      ⟪v, (1 - Q * Qᵀ).toEuclideanLin v⟫_ℝ := by
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin (1 - Q * Qᵀ)
      (1 : Matrix (Fin n) (Fin n) ℝ) v
    have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
        ((1 - Q * Qᵀ).toEuclideanLin v) = (1 - Q * Qᵀ).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin]
    have hidem' : (1 - Q * Qᵀ)ᴴ * 1 * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hidem]
    rw [hid, hidem'] at hinner
    rw [sq, ← real_inner_self_eq_norm_mul_norm, Matrix.toEuclideanCLM_apply, hinner]
  have hv_norm_sq : ‖v‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - Q * Qᵀ) v‖ ^ 2 +
        ‖Qᵀ.toEuclideanLin v‖ ^ 2 := by
    have hinner_qq : ⟪v, (Q * Qᵀ).toEuclideanLin v⟫_ℝ = ‖Qᵀ.toEuclideanLin v‖ ^ 2 := by
      have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin Qᵀ
        (1 : Matrix (Fin d) (Fin d) ℝ) v
      have hid : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (Qᵀ.toEuclideanLin v) =
          Qᵀ.toEuclideanLin v := by
        simp [Matrix.toEuclideanLin]
      have hprod : (Qᵀ)ᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * Qᵀ = Q * Qᵀ := by
        rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_transpose]
      rw [hid, hprod] at hinner
      rw [sq, ← real_inner_self_eq_norm_mul_norm, hinner]
    rw [hnorm_sq, ← hinner_qq]
    have hlin : (1 - Q * Qᵀ).toEuclideanLin v = v - (Q * Qᵀ).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin]
    rw [hlin, inner_sub_right, real_inner_self_eq_norm_mul_norm, ← sq]
    ring
  linarith [sq_nonneg ‖Qᵀ.toEuclideanLin v‖]

end FrobeniusAndPinv

/-! ### Local regularity assumption (`Assumption`) -/

section RegularityAssumption

/-- Local regularity hypothesis (`Assumption`, `main.tex:616--622`):
`E` is open and convex, `xStar ∈ E` is a root `F xStar = 0`, `F` is differentiable at every
point of `E`, its Jacobian `fderiv ℝ F xStar` is invertible, and `fderiv ℝ F` satisfies the
anchored Lipschitz bound `‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ L * ‖x - xStar‖` on `E`
with `0 ≤ L`. -/
def IsBoostConvRegular {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop :=
  IsOpen E ∧ Convex ℝ E ∧ xStar ∈ E ∧ F xStar = 0 ∧
    (∀ x ∈ E, DifferentiableAt ℝ F x) ∧ IsUnit (fderiv ℝ F xStar) ∧ 0 ≤ L ∧
    ∀ x ∈ E, ‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ L * ‖x - xStar‖

/-- Unfolding lemma for `IsBoostConvRegular`. -/
theorem isBoostConvRegular_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsBoostConvRegular F E xStar L ↔
      IsOpen E ∧ Convex ℝ E ∧ xStar ∈ E ∧ F xStar = 0 ∧
        (∀ x ∈ E, DifferentiableAt ℝ F x) ∧ IsUnit (fderiv ℝ F xStar) ∧ 0 ≤ L ∧
        ∀ x ∈ E, ‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ L * ‖x - xStar‖ := Iff.rfl

/-- Inverse Jacobian matrix `J_*⁻¹` associated with an invertible Fréchet derivative at `xStar`. -/
noncomputable def jacInvMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (Ring.inverse (fderiv ℝ F xStar))

theorem toEuclideanCLM_jacInvMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar) =
      Ring.inverse (fderiv ℝ F xStar) := by
  simp [jacInvMatrix]

theorem fderiv_comp_jacInvMatrix {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit (fderiv ℝ F xStar)) :
    (fderiv ℝ F xStar) * Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar) =
      1 := by
  rw [toEuclideanCLM_jacInvMatrix]
  exact Ring.mul_inverse_cancel _ hJ

theorem jacInvMatrix_comp_fderiv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit (fderiv ℝ F xStar)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar) * (fderiv ℝ F xStar) =
      1 := by
  rw [toEuclideanCLM_jacInvMatrix]
  exact Ring.inverse_mul_cancel _ hJ

end RegularityAssumption

/-! ### Stabilized BoostConv state and iterate predicate -/

section RobustAndStabilizedDefs

/-- State of stabilized `BoostConv` (`alg:stabilizedBoostConv`, `main.tex:553--586`) at iteration
`step`. -/
structure RobustBoostConvState (n : ℕ) where
  /-- Current outer iteration index `k`. -/
  step : ℕ
  /-- Current number of active history columns `N̂ ≤ N`. -/
  activeCount : ℕ
  /-- Active iteration indices `ℐ_k : Fin activeCount → ℕ`. -/
  activeIdx : Fin activeCount → ℕ
  /-- Current iterate `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Matrix `W_k ∈ ℝ^{n × activeCount}` of recombined residual differences. -/
  W : Matrix (Fin n) (Fin activeCount) ℝ
  /-- Orthonormal-column factor `Q_k ∈ ℝ^{n × activeCount}` of `ΔF_k^{ℐ_k}`. -/
  Q : Matrix (Fin n) (Fin activeCount) ℝ
  /-- Upper-triangular factor `R_k ∈ ℝ^{activeCount × activeCount}` of `ΔF_k^{ℐ_k}`. -/
  R : Matrix (Fin activeCount) (Fin activeCount) ℝ
  /-- Recombined residual vector `ξ_k ∈ ℝ^n` used in `x_{k+1} = x_k + B ξ_k`. -/
  xi : EuclideanSpace ℝ (Fin n)

/-- Initial state of stabilized `BoostConv` at `k = 0`: `activeCount = 0`, `x = x₀`,
`ξ₀ = r₀ = -F(x₀)`. -/
def robustBoostConvInit {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : RobustBoostConvState n where
  step := 0
  activeCount := 0
  activeIdx := Fin.elim0
  x := x₀
  W := 0
  Q := 0
  R := 0
  xi := residual F x₀

@[simp]
theorem robustBoostConvInit_activeCount {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (robustBoostConvInit F x₀).activeCount = 0 := by
  simp [robustBoostConvInit]

@[simp]
theorem robustBoostConvInit_x {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (robustBoostConvInit F x₀).x = x₀ := by
  simp [robustBoostConvInit]

/-- Predicate capturing a sequence of stabilized `BoostConv` iterates `x`, active dimensions
`d`, active index maps `idx`, and skinny QR factorizations `ΔF^{ℐ_m} = Q_m R_m` with window
cap `N` and orthogonalization threshold `τ` (`Theorem_conv`, `main.tex:787--801`). -/
structure IsStabilizedIterates {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (d : ℕ → ℕ) (idx : ∀ m, Fin (d m) → ℕ)
    (Q : ∀ m, Matrix (Fin n) (Fin (d m)) ℝ)
    (R : ∀ m, Matrix (Fin (d m)) (Fin (d m)) ℝ) : Prop where
  /-- Outer update `x_{m+1} = x_m - B F(x_m) - (ΔX^{ℐ_m} - B ΔF^{ℐ_m}) (ΔF^{ℐ_m})† F(x_m)`. -/
  step_eq : ∀ m : ℕ,
    x (m + 1) = x m - B.toEuclideanLin (F (x m)) -
      (deltaXIndexed x (idx m) - B * deltaFIndexed F x (idx m)).toEuclideanLin
        ((deltaFIndexed F x (idx m)).pinv.toEuclideanLin (F (x m)))
  /-- At `m = 0`, no history columns are active (`d 0 = 0`), giving the plain step. -/
  dim_zero : d 0 = 0
  /-- The active column count at every step is bounded by the window size `N`. -/
  dim_le : ∀ m : ℕ, d m ≤ N
  /-- Every active index at step `m` satisfies `1 ≤ idx m p ≤ m`. -/
  idx_bounds : ∀ (m : ℕ) (p : Fin (d m)), 1 ≤ idx m p ∧ idx m p ≤ m
  /-- Each `Q m` has orthonormal columns. -/
  unitary_Q : ∀ m : ℕ, (Q m).IsUnitaryCols
  /-- Each `R m` is upper triangular. -/
  upperTri_R : ∀ m : ℕ, (R m).IsUpperTriangular
  /-- Each `R m` has strictly positive diagonal entries. -/
  diag_pos_R : ∀ (m : ℕ) (j : Fin (d m)), 0 < R m j j
  /-- Each `R m` is invertible. -/
  unit_R : ∀ m : ℕ, IsUnit (R m)
  /-- Orthogonalization angle bound `τ ‖R_m e_j‖ ≤ (R_m)_{j,j}` maintained at every step. -/
  angle_R : ∀ (m : ℕ) (j : Fin (d m)), τ * ‖WithLp.toLp 2 ((R m).col j)‖ ≤ R m j j
  /-- Skinny QR factorization `ΔF^{ℐ_m} = Q_m R_m` at each step `m`. -/
  qr_eq : ∀ m : ℕ, deltaFIndexed F x (idx m) = Q m * R m

end RobustAndStabilizedDefs

end Papers.arxiv_2603_20749
