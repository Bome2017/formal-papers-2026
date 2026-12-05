module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BuckinghamPi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Dimensional Analysis with Constraints (`arXiv:2603.21527v2`)

Shared definitions and structures for the formalization of Umpei Miyamoto, *A linear-algebraic
formulation of dimensional analysis with constraints* (`arXiv:2603.21527v2`), built on canonical
`Mathlib` and `PaperLib.LinearAlgebra.Matrix.BuckinghamPi` carriers.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Matrix Module Set
open scoped Matrix

/-! ### Logarithmic coordinates and unit scaling actions (`§2`) -/

/-- Predicate that every component of a physical quantity vector `x : Fin n → ℝ` is positive. -/
@[expose] def IsPosVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 0 < x j

@[simp]
theorem isPosVec_apply {n : ℕ} {x : Fin n → ℝ} :
    IsPosVec x ↔ ∀ j : Fin n, 0 < x j :=
  Iff.rfl

/-- Power-product monomial `x^v = ∏ j, (x j) ^ (v j)` for positive quantities `x` and exponent
vector `v` (Eq. 3). -/
@[expose] noncomputable def monomial {n : ℕ} (x v : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, x j ^ v j

theorem monomial_def {n : ℕ} (x v : Fin n → ℝ) :
    monomial x v = ∏ j : Fin n, x j ^ v j :=
  rfl

/-- Componentwise natural logarithm `y = ln x` mapped into `EuclideanSpace ℝ (Fin n)` (Eq. 4). -/
@[expose] noncomputable def logVec {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ Real.log (x j))

@[simp]
theorem logVec_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    logVec x j = Real.log (x j) :=
  rfl

/-- Componentwise exponential `x = exp y` from `EuclideanSpace ℝ (Fin n)` into positive vectors. -/
@[expose] noncomputable def expVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun j ↦ Real.exp (y j)

@[simp]
theorem expVec_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    expVec y j = Real.exp (y j) :=
  rfl

/-- Scaling factors `∏ i, (exp (λ_i)) ^ A_{ij}` induced by unit rescalings `D_i ↦ exp(λ_i) D_i`
(Eq. 6), instantiated via `Matrix.dimScaleFactor`. -/
@[expose] noncomputable def scaleFactors {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) : Fin n → ℝ :=
  Matrix.dimScaleFactor A (fun i ↦ Real.exp (lam i))

theorem scaleFactors_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    scaleFactors A lam = Matrix.dimScaleFactor A (fun i ↦ Real.exp (lam i)) :=
  rfl

@[simp]
theorem scaleFactors_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    scaleFactors A lam j = ∏ i : Fin m, Real.exp (lam i) ^ A i j :=
  Matrix.dimScaleFactor_apply A (fun i ↦ Real.exp (lam i)) j

/-- Action of unit rescalings `D_i ↦ exp(λ_i) D_i` on the physical quantity vector `x` (Eq. 7),
instantiated via `Matrix.dimScaleVec`. -/
@[expose] noncomputable def scaleQuantities {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.dimScaleVec A (fun i ↦ Real.exp (lam i)) x

theorem scaleQuantities_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) :
    scaleQuantities A lam x = Matrix.dimScaleVec A (fun i ↦ Real.exp (lam i)) x :=
  rfl

@[simp]
theorem scaleQuantities_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) (j : Fin n) :
    scaleQuantities A lam x j = scaleFactors A lam j * x j :=
  Matrix.dimScaleVec_apply A (fun i ↦ Real.exp (lam i)) x j

/-- The number of independent dimensionless quantities `d := n - rank A` (Eq. 9). -/
@[expose] noncomputable def dimlessCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  n - A.rank

theorem dimlessCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    dimlessCount A = n - A.rank :=
  rfl

theorem dimlessCount_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    dimlessCount A = n - A.rank :=
  rfl

/-- A matrix `E : Matrix (Fin n) (Fin d) ℝ` is a *kernel basis matrix* for `A` if `d = n - rank A`,
`A * E = 0` (every column of `E` lies in `ker A`), and `rank E = d` (the `d` columns are
linearly independent, Eq. 22). -/
structure IsKernelBasisMatrix {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin d) ℝ) : Prop where
  dim_eq : d = dimlessCount A
  mul_eq_zero : A * E = 0
  rank_eq : E.rank = d

/-- Dimensionless `π`-monomials `π_k(x) = x^{e_k}` associated to the columns `e_k` of `E`
(Eq. 10). -/
@[expose] noncomputable def piVec {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ) :
    Fin d → ℝ :=
  fun k ↦ monomial x (Eᵀ k)

@[simp]
theorem piVec_apply {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ) (k : Fin d) :
    piVec E x k = monomial x (Eᵀ k) :=
  rfl

/-- Auxiliary reconstruction section mapping positive `d`-vectors `π` back into positive
`n`-vectors via `exp(E (Eᵀ E)⁻¹ ln π)`. -/
@[expose] noncomputable def piLift {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (p : Fin d → ℝ) :
    Fin n → ℝ :=
  expVec (Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹) (logVec p))

theorem piLift_def {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (p : Fin d → ℝ) :
    piLift E p = expVec (Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹) (logVec p)) :=
  rfl

/-! ### Constraint manifold, scale invariance, and reduced constraint matrix (`§3`) -/

/-- Constraint locus `ℳ = ψ⁻¹(0) ∩ U` in logarithmic coordinates `EuclideanSpace ℝ (Fin n)`
(Eq. 25). -/
@[expose] def constraintManifold {n l : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ψ ⁻¹' {0} ∩ U

theorem constraintManifold_def {n l : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    constraintManifold ψ U = ψ ⁻¹' {0} ∩ U :=
  rfl

@[simp]
theorem mem_constraintManifold_iff {n l : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ constraintManifold ψ U ↔ ψ y = 0 ∧ y ∈ U :=
  Iff.rfl

/-- Jacobian matrix `J(y) = [∂ψ_i / ∂y_j]` at `y ∈ EuclideanSpace ℝ (Fin n)` (Eq. 26). -/
@[expose] noncomputable def jacobianMatrix {n l : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin l) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ ψ y (WithLp.toLp 2 (Pi.single j 1))) i

@[simp]
theorem jacobianMatrix_apply {n l : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin l) (j : Fin n) :
    jacobianMatrix ψ y i j = (fderiv ℝ ψ y (WithLp.toLp 2 (Pi.single j 1))) i :=
  rfl

/-- A Jacobian matrix `J` defines an infinitesimally scale-invariant constraint with respect to
dimension matrix `A` if the scaling direction `im Aᵀ` lies inside `ker J` (Eq. 30). -/
@[expose] def IsScaleInvariantJacobian {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Matrix (Fin l) (Fin n) ℝ) : Prop :=
  LinearMap.range (Matrix.toEuclideanLin Aᵀ) ≤ LinearMap.ker (Matrix.toEuclideanLin J)

theorem isScaleInvariantJacobian_def {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Matrix (Fin l) (Fin n) ℝ) :
    IsScaleInvariantJacobian A J ↔
      LinearMap.range (Matrix.toEuclideanLin Aᵀ) ≤ LinearMap.ker (Matrix.toEuclideanLin J) :=
  Iff.rfl

/-- Effective number of admissible dimensionless quantities `d_eff := dim ker(J E)` (Eq. 33). -/
@[expose] noncomputable def effectiveDimlessCount {n d l : ℕ}
    (J : Matrix (Fin l) (Fin n) ℝ) (E : Matrix (Fin n) (Fin d) ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (J * E)))

theorem effectiveDimlessCount_def {n d l : ℕ}
    (J : Matrix (Fin l) (Fin n) ℝ) (E : Matrix (Fin n) (Fin d) ℝ) :
    effectiveDimlessCount J E =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (J * E))) :=
  rfl

/-- The reduced constraint matrix `C = J E (Eᵀ E)⁻¹` expressing constraint linearizations in the
`π`-coordinates (Eq. 41). -/
@[expose] noncomputable def reducedConstraintMatrix {n d l : ℕ}
    (J : Matrix (Fin l) (Fin n) ℝ) (E : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin l) (Fin d) ℝ :=
  J * E * (Eᵀ * E)⁻¹

theorem reducedConstraintMatrix_def {n d l : ℕ}
    (J : Matrix (Fin l) (Fin n) ℝ) (E : Matrix (Fin n) (Fin d) ℝ) :
    reducedConstraintMatrix J E = J * E * (Eᵀ * E)⁻¹ :=
  rfl

end Papers.arxiv_2603_21527
