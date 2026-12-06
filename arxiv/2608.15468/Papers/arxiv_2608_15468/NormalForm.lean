module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Relative-Degree-One Normal Form and Zero Dynamics

Formalization of Section 1.1 (Euclidean vector norms and induced matrix operator norms) and
Section 2 (state-space plant, relative-degree-one normal form transformation, zero dynamics,
invariant zeros, and Assumptions (A1)--(A3)) of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `matCLM`, `matCLM_def`, `matCLM_apply`, `matCLM_zero`, `matCLM_one`, `matCLM_add`, `matCLM_sub`,
  `matCLM_neg`, `matCLM_smul`, `matCLM_mul`, `matCLM_mul_apply`, `HasDerivAt.matCLM`:
  continuous linear map on `EuclideanSpace ℝ` induced by a real matrix, with algebraic and
  differential rules.
* `scalarToEuclid`, `euclidScalar`, `norm_scalarToEuclid`, `abs_euclidScalar_eq_norm`,
  `HasDerivAt.scalarToEuclid`, `HasDerivAt.euclidScalar`: isometric identification between `ℝ`
  and `EuclideanSpace ℝ (Fin 1)`.
* `opNorm_matCLM`, `norm_matCLM_le`, `abs_rowMul_le`, `norm_colMulScalar_le`,
  `abs_scalarMatMul_le`: induced `ℓ²` operator norm bounds for matrices, row vectors, column
  vectors, and scalar matrices.
* `splitLastCLE`, `splitLastCLE_def`, `splitLastCLE_apply_fst`, `splitLastCLE_apply_snd`,
  `splitLastCLE_symm_apply_castSucc`, `splitLastCLE_symm_apply_last`,
  `HasDerivAt.splitLastCLE`, `HasDerivAt.splitLastCLE_symm`: splitting
  `EuclideanSpace ℝ (Fin (m + 1))` into internal coordinates `EuclideanSpace ℝ (Fin m)` and
  scalar output `ℝ`.
* `IsPlantTrajectory`, `IsNormalFormTrajectory`, `isNormalFormTrajectory_iff_isPlantTrajectory`,
  `isNormalFormTrajectory_iff_isPlantTrajectory_of_output`,
  `hasRelativeDegree_one_of_normalForm`: state-space plant, normal-form coordinate reduction, and
  relative-degree-one characterization.
* `IsZeroDynamics`, `isZeroDynamics_of_isNormalFormTrajectory_zero_output`,
  `isFiniteInvariantZero_of_eigenvalue_zeroDynamics`, `IsNonminimumPhase`,
  `isNonminimumPhase_of_nonneg_eigenvalue`, `IsUniformlyBoundedFrom`,
  `IsCompactUncertaintySet`, `section5Plant_satisfies_assumptions`: zero dynamics, finite
  invariant zeros, Assumptions (A1)--(A3), and non-vacuity witness on the Section 5 plant.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 1.1 (`Notations and Definitions`): `matCLM`, `scalarToEuclid`, `euclidScalar`,
  `norm_matCLM_le`, `abs_rowMul_le`, `norm_colMulScalar_le`, `abs_scalarMatMul_le`.
- Section 2:
  - Equations `(1)`--`(2)`: `IsPlantTrajectory`.
  - Equation `(3)`: `splitLastCLE`,
    `isNormalFormTrajectory_iff_isPlantTrajectory`.
  - Equations `(4)`--`(5)`:
    `IsNormalFormTrajectory`, `hasRelativeDegree_one_of_normalForm`.
  - Equation `(6)`: `IsZeroDynamics`,
    `isZeroDynamics_of_isNormalFormTrajectory_zero_output`,
    `isFiniteInvariantZero_of_eigenvalue_zeroDynamics`.
  - Assumptions `(A1)` and `(A2)`: `IsNonminimumPhase`, `IsUniformlyBoundedFrom`.
- Section 4.1, Assumption `(A3)`: `IsCompactUncertaintySet`.
- Section 5 (`Simulation Results`): `section5Plant_satisfies_assumptions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15468

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Section 1.1: Euclidean Vector and Induced Matrix Operator Norm Infrastructure -/

section MatrixCLM

/-- Continuous linear map `EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)` induced by
a real `p × q` matrix via `Matrix.toEuclideanLin`. -/
@[nolint defsWithUnderscore]
noncomputable def matCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- Definitional unfolding of `matCLM`. -/
theorem matCLM_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matCLM M = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) := by
  unfold matCLM; rfl

/-- Coordinate evaluation of `matCLM M v`. -/
@[simp, grind =]
theorem matCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    (matCLM M v) i = ∑ j : Fin q, M i j * v j := by
  unfold matCLM; rfl

/-- Zero matrix induces the zero continuous linear map. -/
@[simp, grind =]
theorem matCLM_zero {p q : ℕ} : matCLM (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  ext v i; simp

/-- Identity matrix induces the identity continuous linear map. -/
@[simp, grind =]
theorem matCLM_one {p : ℕ} :
    matCLM (1 : Matrix (Fin p) (Fin p) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
  ext v i; simp [Matrix.one_apply]

/-- Matrix addition commutes with `matCLM`. -/
@[simp, grind =]
theorem matCLM_add {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ) :
    matCLM (M + N) = matCLM M + matCLM N := by
  ext v i; simp [add_mul, Finset.sum_add_distrib]

/-- Matrix subtraction commutes with `matCLM`. -/
@[simp, grind =]
theorem matCLM_sub {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ) :
    matCLM (M - N) = matCLM M - matCLM N := by
  ext v i; simp [sub_mul, Finset.sum_sub_distrib]

/-- Matrix negation commutes with `matCLM`. -/
@[simp, grind =]
theorem matCLM_neg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matCLM (-M) = -matCLM M := by
  ext v i; simp [Finset.sum_neg_distrib]

/-- Scalar multiplication commutes with `matCLM`. -/
@[simp, grind =]
theorem matCLM_smul {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    matCLM (c • M) = c • matCLM M := by
  ext v i; simp [mul_assoc, Finset.mul_sum]

/-- Matrix multiplication corresponds to composition of `matCLM`. -/
@[simp, grind =]
theorem matCLM_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin q) (Fin r) ℝ) :
    matCLM (M * N) = (matCLM M).comp (matCLM N) := by
  ext v i
  simp only [matCLM_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise evaluation of `matCLM (M * N) v`. -/
theorem matCLM_mul_apply {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    matCLM (M * N) v = matCLM M (matCLM N v) := by
  rw [matCLM_mul, ContinuousLinearMap.comp_apply]

/-- Differentiability of `t ↦ matCLM M (x t)` along a differentiable Euclidean curve `x`. -/
theorem HasDerivAt.matCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin q)} {x' : EuclideanSpace ℝ (Fin q)} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ Papers.arxiv_2608_15468.matCLM M (x s))
      (Papers.arxiv_2608_15468.matCLM M x') t :=
  (Papers.arxiv_2608_15468.matCLM M).hasFDerivAt.comp_hasDerivAt t hx

end MatrixCLM

section ScalarEuclidean

/-- Canonical embedding of a scalar `y : ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore]
def scalarToEuclid (y : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ y

/-- Definitional unfolding of `scalarToEuclid`. -/
theorem scalarToEuclid_def (y : ℝ) :
    scalarToEuclid y = WithLp.toLp 2 fun _ : Fin 1 ↦ y := by
  unfold scalarToEuclid; rfl

/-- Coordinate evaluation of `scalarToEuclid y`. -/
@[simp, grind =]
theorem scalarToEuclid_apply (y : ℝ) (i : Fin 1) : scalarToEuclid y i = y := by
  unfold scalarToEuclid; rfl

/-- Canonical extraction of the scalar coordinate of `v : EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore]
def euclidScalar (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v 0

/-- Definitional unfolding of `euclidScalar`. -/
theorem euclidScalar_def (v : EuclideanSpace ℝ (Fin 1)) : euclidScalar v = v 0 := by
  unfold euclidScalar; rfl

/-- Left-inverse round-trip identity `euclidScalar (scalarToEuclid y) = y`. -/
@[simp, grind =]
theorem euclidScalar_scalarToEuclid (y : ℝ) : euclidScalar (scalarToEuclid y) = y := by
  unfold euclidScalar scalarToEuclid; rfl

/-- Right-inverse round-trip identity `scalarToEuclid (euclidScalar v) = v`. -/
@[simp, grind =]
theorem scalarToEuclid_euclidScalar (v : EuclideanSpace ℝ (Fin 1)) :
    scalarToEuclid (euclidScalar v) = v := by
  ext i; fin_cases i; simp [euclidScalar_def, scalarToEuclid_def]

/-- `scalarToEuclid` maps `0` to `0`. -/
@[simp, grind =] theorem scalarToEuclid_zero : scalarToEuclid 0 = 0 := by
  ext i; simp [scalarToEuclid_apply]

/-- `scalarToEuclid` preserves addition. -/
@[simp, grind =]
theorem scalarToEuclid_add (a b : ℝ) :
    scalarToEuclid (a + b) = scalarToEuclid a + scalarToEuclid b := by
  ext i; simp [scalarToEuclid_apply]

/-- `scalarToEuclid` preserves subtraction. -/
@[simp, grind =]
theorem scalarToEuclid_sub (a b : ℝ) :
    scalarToEuclid (a - b) = scalarToEuclid a - scalarToEuclid b := by
  ext i; simp [scalarToEuclid_apply]

/-- `scalarToEuclid` preserves negation. -/
@[simp, grind =]
theorem scalarToEuclid_neg (a : ℝ) : scalarToEuclid (-a) = -scalarToEuclid a := by
  ext i; simp [scalarToEuclid_apply]

/-- `scalarToEuclid` preserves scalar multiplication. -/
@[simp, grind =]
theorem scalarToEuclid_smul (c a : ℝ) : scalarToEuclid (c * a) = c • scalarToEuclid a := by
  ext i; simp [scalarToEuclid_apply]

/-- `euclidScalar` maps `0` to `0`. -/
@[simp, grind =] theorem euclidScalar_zero : euclidScalar 0 = 0 := by
  simp [euclidScalar_def]

/-- `euclidScalar` preserves addition. -/
@[simp, grind =]
theorem euclidScalar_add (u v : EuclideanSpace ℝ (Fin 1)) :
    euclidScalar (u + v) = euclidScalar u + euclidScalar v := by
  simp [euclidScalar_def]

/-- `euclidScalar` preserves subtraction. -/
@[simp, grind =]
theorem euclidScalar_sub (u v : EuclideanSpace ℝ (Fin 1)) :
    euclidScalar (u - v) = euclidScalar u - euclidScalar v := by
  simp [euclidScalar_def]

/-- `euclidScalar` preserves negation. -/
@[simp, grind =]
theorem euclidScalar_neg (u : EuclideanSpace ℝ (Fin 1)) :
    euclidScalar (-u) = -euclidScalar u := by
  simp [euclidScalar_def]

/-- `euclidScalar` preserves scalar multiplication. -/
@[simp, grind =]
theorem euclidScalar_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    euclidScalar (c • u) = c * euclidScalar u := by
  simp [euclidScalar_def]

/-- The Euclidean norm of `scalarToEuclid y` equals `|y|`. -/
@[simp, grind =]
theorem norm_scalarToEuclid (y : ℝ) : ‖scalarToEuclid y‖ = |y| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- The Euclidean norm of `v : EuclideanSpace ℝ (Fin 1)` equals `|euclidScalar v|`. -/
theorem abs_euclidScalar_eq_norm (v : EuclideanSpace ℝ (Fin 1)) : |euclidScalar v| = ‖v‖ := by
  conv_rhs => rw [← scalarToEuclid_euclidScalar v, norm_scalarToEuclid]

/-- Right-inverse round-trip using coordinate extraction `v 0`. -/
theorem scalarToEuclid_apply_zero (v : EuclideanSpace ℝ (Fin 1)) :
    scalarToEuclid (v 0) = v := by
  rw [← euclidScalar_def, scalarToEuclid_euclidScalar]

/-- Continuous linear embedding `ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)` sending `y` to
`scalarToEuclid y`. -/
@[nolint defsWithUnderscore]
noncomputable def scalarToEuclidCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := scalarToEuclid
  map_add' := scalarToEuclid_add
  map_smul' := scalarToEuclid_smul
  cont := continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_id)

/-- Pointwise evaluation of `scalarToEuclidCLM`. -/
@[simp, grind =]
theorem scalarToEuclidCLM_apply (y : ℝ) : scalarToEuclidCLM y = scalarToEuclid y := by
  unfold scalarToEuclidCLM; rfl

/-- Continuity of `scalarToEuclid`. -/
theorem continuous_scalarToEuclid : Continuous scalarToEuclid := scalarToEuclidCLM.continuous

/-- Differentiability of `t ↦ scalarToEuclid (y t)` along a differentiable scalar function `y`. -/
theorem HasDerivAt.scalarToEuclid {y : ℝ → ℝ} {y' t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ Papers.arxiv_2608_15468.scalarToEuclid (y s))
      (Papers.arxiv_2608_15468.scalarToEuclid y') t :=
  scalarToEuclidCLM.hasFDerivAt.comp_hasDerivAt t hy

/-- Differentiability of `t ↦ euclidScalar (v t)` along a differentiable curve `v`. -/
theorem HasDerivAt.euclidScalar {v : ℝ → EuclideanSpace ℝ (Fin 1)}
    {v' : EuclideanSpace ℝ (Fin 1)} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Papers.arxiv_2608_15468.euclidScalar (v s))
      (Papers.arxiv_2608_15468.euclidScalar v') t :=
  (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hv

end ScalarEuclidean

section NormBounds

/-- The operator norm of `matCLM M` equals the induced `ℓ²` operator norm `‖M‖`. -/
theorem opNorm_matCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ‖matCLM M‖ = ‖M‖ := by
  unfold matCLM; rfl

/-- Induced `ℓ²` operator norm bound `‖matCLM M v‖ ≤ ‖M‖ * ‖v‖`. -/
theorem norm_matCLM_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : ‖matCLM M v‖ ≤ ‖M‖ * ‖v‖ :=
  (matCLM M).le_opNorm v

/-- Row-matrix multiplication bound `|(matCLM R v) 0| ≤ ‖R‖ * ‖v‖`. -/
theorem abs_rowMul_le {m : ℕ} (R : Matrix (Fin 1) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : |(matCLM R v) 0| ≤ ‖R‖ * ‖v‖ := by
  calc |(matCLM R v) 0| = ‖matCLM R v‖ := abs_euclidScalar_eq_norm (matCLM R v)
    _ ≤ ‖R‖ * ‖v‖ := norm_matCLM_le R v

/-- Column-matrix times scalar bound `‖matCLM C (scalarToEuclid y)‖ ≤ ‖C‖ * |y|`. -/
theorem norm_colMulScalar_le {m : ℕ} (C : Matrix (Fin m) (Fin 1) ℝ) (y : ℝ) :
    ‖matCLM C (scalarToEuclid y)‖ ≤ ‖C‖ * |y| := by
  calc ‖matCLM C (scalarToEuclid y)‖ ≤ ‖C‖ * ‖scalarToEuclid y‖ :=
      norm_matCLM_le C (scalarToEuclid y)
    _ = ‖C‖ * |y| := by rw [norm_scalarToEuclid]

/-- `1 × 1` matrix multiplication bound `|(matCLM S (scalarToEuclid y)) 0| ≤ ‖S‖ * |y|`. -/
theorem abs_scalarMatMul_le (S : Matrix (Fin 1) (Fin 1) ℝ) (y : ℝ) :
    |(matCLM S (scalarToEuclid y)) 0| ≤ ‖S‖ * |y| := by
  calc |(matCLM S (scalarToEuclid y)) 0| ≤ ‖S‖ * ‖scalarToEuclid y‖ :=
      abs_rowMul_le S (scalarToEuclid y)
    _ = ‖S‖ * |y| := by rw [norm_scalarToEuclid]

end NormBounds

/-! ### Section 2: State-Space Plant and Relative-Degree-One Normal Form -/

section NormalFormTransform

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (m + 1))` into its first `m`
coordinates in `EuclideanSpace ℝ (Fin m)` and its last coordinate in `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def splitLastCLE (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × ℝ where
  toFun x := (WithLp.toLp 2 fun i : Fin m ↦ x i.castSucc, x (Fin.last m))
  invFun p := WithLp.toLp 2 (Fin.snoc p.1 p.2)
  left_inv x := by
    ext i
    induction i using Fin.lastCases with
    | cast j => simp
    | last => simp
  right_inv p := by rcases p with ⟨η, y⟩; ext i <;> simp
  map_add' x y := by ext i <;> simp
  map_smul' c x := by ext i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional unfolding of `splitLastCLE`. -/
theorem splitLastCLE_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitLastCLE m x = (WithLp.toLp 2 fun i : Fin m ↦ x i.castSucc, x (Fin.last m)) := by
  unfold splitLastCLE; rfl

/-- Evaluation of `splitLastCLE m x`. -/
@[grind =]
theorem splitLastCLE_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitLastCLE m x = (WithLp.toLp 2 fun i : Fin m ↦ x i.castSucc, x (Fin.last m)) := by
  unfold splitLastCLE; rfl

/-- Evaluation of `(splitLastCLE m).symm (η, y)`. -/
@[grind =]
theorem splitLastCLE_symm_apply (m : ℕ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    (splitLastCLE m).symm (η, y) = WithLp.toLp 2 (Fin.snoc η.ofLp y) := by
  unfold splitLastCLE; rfl

/-- First component coordinate evaluation of `splitLastCLE`. -/
@[simp, grind =]
theorem splitLastCLE_apply_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (splitLastCLE m x).1 i = x i.castSucc := by
  unfold splitLastCLE; rfl

/-- Second component evaluation of `splitLastCLE`. -/
@[simp, grind =]
theorem splitLastCLE_apply_snd (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitLastCLE m x).2 = x (Fin.last m) := by
  unfold splitLastCLE; rfl

/-- `Fin.castSucc` coordinate evaluation of `(splitLastCLE m).symm (η, y)`. -/
@[simp, grind =]
theorem splitLastCLE_symm_apply_castSucc (m : ℕ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    (i : Fin m) :
    (splitLastCLE m).symm (η, y) i.castSucc = η i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) y η.ofLp i

/-- `Fin.last m` coordinate evaluation of `(splitLastCLE m).symm (η, y)`. -/
@[simp, grind =]
theorem splitLastCLE_symm_apply_last (m : ℕ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    (splitLastCLE m).symm (η, y) (Fin.last m) = y :=
  Fin.snoc_last (α := fun _ ↦ ℝ) y η.ofLp

/-- Differentiability of `t ↦ splitLastCLE m (x t)` along a differentiable curve `x`. -/
theorem HasDerivAt.splitLastCLE (m : ℕ) {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {x' : EuclideanSpace ℝ (Fin (m + 1))} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ Papers.arxiv_2608_15468.splitLastCLE m (x s))
      (Papers.arxiv_2608_15468.splitLastCLE m x') t :=
  (Papers.arxiv_2608_15468.splitLastCLE m).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx

/-- Differentiability of `t ↦ (splitLastCLE m).symm (p t)` along a differentiable curve `p`. -/
theorem HasDerivAt.splitLastCLE_symm (m : ℕ) {p : ℝ → EuclideanSpace ℝ (Fin m) × ℝ}
    {p' : EuclideanSpace ℝ (Fin m) × ℝ} {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun s ↦ (Papers.arxiv_2608_15468.splitLastCLE m).symm (p s))
      ((Papers.arxiv_2608_15468.splitLastCLE m).symm p') t :=
  (Papers.arxiv_2608_15468.splitLastCLE m).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hp

/-- State-space plant trajectory on `[t₀, ∞)` governed by
`x' = A x + B (u + d)` and output `y = C x`. -/
@[nolint defsWithUnderscore]
def IsPlantTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin n)) (C : Matrix (Fin 1) (Fin n) ℝ)
    (u d : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, HasDerivAt x (matCLM A (x t) + (u t + d t) • B) t ∧ y t = (matCLM C (x t)) 0

/-- Definitional unfolding of `IsPlantTrajectory`. -/
theorem isPlantTrajectory_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin n)) (C : Matrix (Fin 1) (Fin n) ℝ)
    (u d : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ → ℝ) :
    IsPlantTrajectory A B C u d t₀ x y =
      (∀ t ≥ t₀,
        HasDerivAt x (matCLM A (x t) + (u t + d t) • B) t ∧ y t = (matCLM C (x t)) 0) := by
  unfold IsPlantTrajectory; rfl

/-- Characterization of `IsPlantTrajectory`. -/
@[simp, grind =]
theorem isPlantTrajectory_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin n)) (C : Matrix (Fin 1) (Fin n) ℝ)
    (u d : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ → ℝ) :
    IsPlantTrajectory A B C u d t₀ x y ↔
      ∀ t ≥ t₀,
        HasDerivAt x (matCLM A (x t) + (u t + d t) • B) t ∧ y t = (matCLM C (x t)) 0 := by
  unfold IsPlantTrajectory; exact Iff.rfl

/-- Relative-degree-one normal-form trajectory on `[t₀, ∞)` governed by
`η' = A₀ η + B₀ y` and `y' = A₁ η + B₁ y + k_p (u + d)`. -/
@[nolint defsWithUnderscore]
def IsNormalFormTrajectory {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (B₁ k_p : ℝ) (u d : ℝ → ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t ∧
    HasDerivAt y ((matCLM A₁ (η t)) 0 + B₁ * y t + k_p * (u t + d t)) t

/-- Definitional unfolding of `IsNormalFormTrajectory`. -/
theorem isNormalFormTrajectory_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (B₁ k_p : ℝ) (u d : ℝ → ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) :
    IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀ η y =
      (∀ t ≥ t₀,
        HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t ∧
        HasDerivAt y ((matCLM A₁ (η t)) 0 + B₁ * y t + k_p * (u t + d t)) t) := by
  unfold IsNormalFormTrajectory; rfl

/-- Characterization of `IsNormalFormTrajectory`. -/
@[simp, grind =]
theorem isNormalFormTrajectory_iff {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (B₁ k_p : ℝ) (u d : ℝ → ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) :
    IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀ η y ↔
      ∀ t ≥ t₀,
        HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t ∧
        HasDerivAt y ((matCLM A₁ (η t)) 0 + B₁ * y t + k_p * (u t + d t)) t := by
  unfold IsNormalFormTrajectory; exact Iff.rfl

private noncomputable def matCLE {p : ℕ} (T T_inv : Matrix (Fin p) (Fin p) ℝ)
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1) :
    EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun := matCLM T
  invFun := matCLM T_inv
  left_inv v := by rw [← matCLM_mul_apply, hTT_inv, matCLM_one, ContinuousLinearMap.id_apply]
  right_inv v := by rw [← matCLM_mul_apply, hT_invT, matCLM_one, ContinuousLinearMap.id_apply]
  map_add' := map_add (matCLM T)
  map_smul' := map_smul (matCLM T)
  continuous_toFun := (matCLM T).continuous
  continuous_invFun := (matCLM T_inv).continuous

private lemma normalForm_output_eq_split_snd {m : ℕ}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ} {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hTT_inv : T_inv * T = 1)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (matCLM C v) 0 = (splitLastCLE m (matCLM T v)).2 := by
  have hv : v = matCLM T_inv (matCLM T v) := by
    rw [← matCLM_mul_apply, hTT_inv, matCLM_one, ContinuousLinearMap.id_apply]
  conv_lhs => rw [hv, ← matCLM_mul_apply]
  rw [matCLM_apply, Fin.sum_univ_castSucc]
  simp [hCT₀, hCT₁]

private lemma normalForm_split_rhs_eq {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {B₁ k_p : ℝ}
    (hTT_inv : T_inv * T = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hB₀ : ∀ i : Fin m, (T * A * T_inv) i.castSucc (Fin.last m) = B₀ i 0)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hB₁ : (T * A * T_inv) (Fin.last m) (Fin.last m) = B₁)
    (hTB₀ : ∀ i : Fin m, (matCLM T B) i.castSucc = 0)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    splitLastCLE m (matCLM T (matCLM A v + r • B)) =
      (matCLM A₀ (splitLastCLE m (matCLM T v)).1 +
        matCLM B₀ (scalarToEuclid (splitLastCLE m (matCLM T v)).2),
       (matCLM A₁ (splitLastCLE m (matCLM T v)).1) 0 +
        B₁ * (splitLastCLE m (matCLM T v)).2 + k_p * r) := by
  have hv : v = matCLM T_inv (matCLM T v) := by
    rw [← matCLM_mul_apply, hTT_inv, matCLM_one, ContinuousLinearMap.id_apply]
  have hTAv : matCLM T (matCLM A v) = matCLM (T * A * T_inv) (matCLM T v) := by
    conv_lhs => rw [hv, ← matCLM_mul_apply, ← matCLM_mul_apply]
  ext i
  · rw [splitLastCLE_apply_fst, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hTAv, matCLM_apply, Fin.sum_univ_castSucc, hTB₀ i, mul_zero, add_zero]
    simp [hA₀, hB₀]
  · rw [splitLastCLE_apply_snd, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hTAv, matCLM_apply, Fin.sum_univ_castSucc, hTB₁]
    simp [hA₁, hB₁, mul_comm]

/-- Coordinate reduction between the state-space plant and the relative-degree-one normal form
under the invertible transformation `T` (`T_inv * T = 1`, `T * T_inv = 1`), given the global
output identity `hy : ∀ t, y t = (matCLM C (x t)) 0`. -/
theorem isNormalFormTrajectory_iff_isPlantTrajectory {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {B₁ k_p : ℝ} {u d : ℝ → ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {y : ℝ → ℝ}
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hB₀ : ∀ i : Fin m, (T * A * T_inv) i.castSucc (Fin.last m) = B₀ i 0)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hB₁ : (T * A * T_inv) (Fin.last m) (Fin.last m) = B₁)
    (hTB₀ : ∀ i : Fin m, (matCLM T B) i.castSucc = 0)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (hy : ∀ t, y t = (matCLM C (x t)) 0) :
    IsPlantTrajectory A B C u d t₀ x y ↔
      IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀
        (fun t ↦ (splitLastCLE m (matCLM T (x t))).1) y ∧
      ∀ t ≥ t₀, y t = (splitLastCLE m (matCLM T (x t))).2 := by
  let E := (matCLE T T_inv hTT_inv hT_invT).trans (splitLastCLE m)
  have hy_split : ∀ t, y t = (splitLastCLE m (matCLM T (x t))).2 := fun t ↦
    (hy t).trans (normalForm_output_eq_split_snd hTT_inv hCT₀ hCT₁ (x t))
  have hEx : ∀ s, E (x s) = ((splitLastCLE m (matCLM T (x s))).1, y s) := fun s ↦ by
    ext i
    · rfl
    · exact (hy_split s).symm
  constructor
  · intro hplant
    refine ⟨fun t ht ↦ ?_, fun t _ ↦ hy_split t⟩
    have hsplit := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hplant t ht).1
    change HasDerivAt (fun s ↦ E (x s))
      (splitLastCLE m (matCLM T (matCLM A (x t) + (u t + d t) • B))) t at hsplit
    simp_rw [hEx] at hsplit
    have hrhs := normalForm_split_rhs_eq hTT_inv hA₀ hB₀ hA₁ hB₁ hTB₀ hTB₁ (x t) (u t + d t)
    rw [← hy_split t] at hrhs
    rw [hrhs] at hsplit
    exact ⟨hsplit.fst, hsplit.snd⟩
  · rintro ⟨hnorm, _⟩ t ht
    refine ⟨?_, hy t⟩
    obtain ⟨hη, hy_deriv⟩ := hnorm t ht
    have hprod := E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hη.prodMk hy_deriv)
    have hinv_x : (fun s ↦ E.symm ((splitLastCLE m (matCLM T (x s))).1, y s)) = x := by
      ext s i
      rw [← hEx s, E.symm_apply_apply]
    have hrhs := normalForm_split_rhs_eq hTT_inv hA₀ hB₀ hA₁ hB₁ hTB₀ hTB₁ (x t) (u t + d t)
    rw [← hy_split t] at hrhs
    have hinv_rhs :
        E.symm (matCLM A₀ (splitLastCLE m (matCLM T (x t))).1 +
          matCLM B₀ (scalarToEuclid (y t)),
          (matCLM A₁ (splitLastCLE m (matCLM T (x t))).1) 0 +
          B₁ * y t + k_p * (u t + d t)) = matCLM A (x t) + (u t + d t) • B := by
      rw [← hrhs]
      exact E.symm_apply_apply _
    exact (hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (congrFun hinv_x s).symm)).congr_deriv hinv_rhs

/-- Output-eliminated form of `isNormalFormTrajectory_iff_isPlantTrajectory` for
`y t = (matCLM C (x t)) 0`. -/
theorem isNormalFormTrajectory_iff_isPlantTrajectory_of_output {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {B₁ k_p : ℝ} {u d : ℝ → ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hB₀ : ∀ i : Fin m, (T * A * T_inv) i.castSucc (Fin.last m) = B₀ i 0)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hB₁ : (T * A * T_inv) (Fin.last m) (Fin.last m) = B₁)
    (hTB₀ : ∀ i : Fin m, (matCLM T B) i.castSucc = 0)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1) :
    IsPlantTrajectory A B C u d t₀ x (fun t ↦ (matCLM C (x t)) 0) ↔
      IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀
        (fun t ↦ (splitLastCLE m (matCLM T (x t))).1)
        (fun t ↦ (splitLastCLE m (matCLM T (x t))).2) := by
  have hy : ∀ t, (matCLM C (x t)) 0 = (splitLastCLE m (matCLM T (x t))).2 := fun t ↦
    normalForm_output_eq_split_snd hTT_inv hCT₀ hCT₁ (x t)
  simp_rw [← hy]
  have hiff := isNormalFormTrajectory_iff_isPlantTrajectory (u := u) (d := d) (t₀ := t₀)
    hTT_inv hT_invT hA₀ hB₀ hA₁ hB₁ hTB₀ hTB₁ hCT₀ hCT₁ (y := fun t ↦ (matCLM C (x t)) 0)
    (fun _ ↦ rfl)
  exact hiff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun t _ ↦ hy t⟩⟩

/-- A plant admitting a relative-degree-one normal form with `k_p ≠ 0` has relative degree `1`. -/
theorem hasRelativeDegree_one_of_normalForm {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {k_p : ℝ}
    (hTT_inv : T_inv * T = 1)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (hk_p : k_p ≠ 0) :
    Matrix.HasRelativeDegree A B.ofLp (C 0) 1 := by
  rw [Matrix.hasRelativeDegree_iff]
  refine ⟨Nat.one_pos, fun k hk ↦ by omega, ?_⟩
  simp only [Nat.sub_self, Matrix.markovParam_zero]
  have hcb : dotProduct (C 0) B.ofLp = (matCLM C B) 0 := rfl
  rw [hcb, normalForm_output_eq_split_snd hTT_inv hCT₀ hCT₁ B, splitLastCLE_apply_snd, hTB₁]
  exact hk_p

end NormalFormTransform

/-! ### Section 2: Zero Dynamics, Invariant Zeros, and Assumptions (A1)--(A3) -/

section ZeroDynamicsAndAssumptions

/-- Zero dynamics `η' = A₀ η` on `[t₀, ∞)` obtained by constraining the output `y ≡ 0` in the
normal-form internal dynamics. -/
@[nolint defsWithUnderscore]
def IsZeroDynamics {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t)) t

/-- Definitional unfolding of `IsZeroDynamics`. -/
theorem isZeroDynamics_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsZeroDynamics A₀ t₀ η = (∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t)) t) := by
  unfold IsZeroDynamics; rfl

/-- Characterization of `IsZeroDynamics`. -/
@[simp, grind =]
theorem isZeroDynamics_iff {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsZeroDynamics A₀ t₀ η ↔ ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t)) t := by
  unfold IsZeroDynamics; exact Iff.rfl

/-- Constraining the output to `y = 0` in `IsNormalFormTrajectory` recovers `IsZeroDynamics`. -/
theorem isZeroDynamics_of_isNormalFormTrajectory_zero_output {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} {B₁ k_p : ℝ} {u d : ℝ → ℝ} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀ η (fun _ ↦ 0)) :
    IsZeroDynamics A₀ t₀ η := fun t ht ↦ by
  simpa using (h t ht).1

/-- Over any field `𝕜`, the eigenvalues `μ` of the zero-dynamics matrix `A₀` coincide with the
finite invariant zeros of `(A, b, C)` when `k_p ≠ 0`. -/
theorem isFiniteInvariantZero_iff_eigenvalue_zeroDynamics_field {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    {b : Fin (m + 1) → 𝕜}
    {C : Matrix (Fin 1) (Fin (m + 1)) 𝕜}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    {A₀ : Matrix (Fin m) (Fin m) 𝕜}
    {A₁ : Matrix (Fin 1) (Fin m) 𝕜}
    {k_p μ : 𝕜}
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hTb₀ : ∀ i : Fin m, (T *ᵥ b) i.castSucc = 0)
    (hTb₁ : (T *ᵥ b) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (hk_p : k_p ≠ 0) :
    (∃ v : Fin m → 𝕜, v ≠ 0 ∧ A₀ *ᵥ v = μ • v) ↔
      Matrix.IsFiniteInvariantZero A b (C 0) μ := by
  constructor
  · rintro ⟨v, hv, hAv⟩
    let w : Fin (m + 1) → 𝕜 := Fin.snoc v 0
    let x : Fin (m + 1) → 𝕜 := T_inv *ᵥ w
    let g : 𝕜 := -(dotProduct (A₁ 0) v) / k_p
    have hTx : T *ᵥ x = w := by rw [Matrix.mulVec_mulVec, hT_invT, Matrix.one_mulVec]
    refine ⟨x, g, ?_, ?_, ?_⟩
    · intro hx0; apply hv; ext i
      have hwi : w i.castSucc = 0 := by
        have h0 : (T *ᵥ x) i.castSucc = 0 := by rw [hx0, Matrix.mulVec_zero, Pi.zero_apply]
        rwa [hTx] at h0
      simpa [w] using hwi
    · have hT_eq : T *ᵥ ((μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) - A) *ᵥ x) =
          T *ᵥ (g • b) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_smul, hTx, Matrix.mulVec_smul]
        have hTAx : T *ᵥ (A *ᵥ x) = (T * A * T_inv) *ᵥ w := by
          conv_rhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hTAx]
        ext i
        induction i using Fin.lastCases with
        | cast j =>
          have hAvj : (A₀ *ᵥ v) j = μ * v j := by
            simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAv j
          rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hTb₀ j,
            mul_zero]
          simp only [w, Fin.snoc_castSucc, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
            Fin.snoc_last, mul_zero, add_zero]
          have hsum : (∑ k : Fin m, (T * A * T_inv) j.castSucc k.castSucc * v k) = (A₀ *ᵥ v) j :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hA₀ j k]
          rw [hsum, hAvj, sub_self]
        | last =>
          rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hTb₁]
          simp only [w, Fin.snoc_last, mul_zero, zero_sub, Matrix.mulVec, dotProduct,
            Fin.sum_univ_castSucc, Fin.snoc_castSucc, add_zero]
          have hsum : (∑ k : Fin m, (T * A * T_inv) (Fin.last m) k.castSucc * v k) =
              dotProduct (A₁ 0) v :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hA₁ k]
          rw [hsum]; dsimp only [g]; rw [div_mul_cancel₀ _ hk_p]
      have h1 :
          (T_inv * T) *ᵥ ((μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) - A) *ᵥ x) =
            (T_inv * T) *ᵥ (g • b) := by
        rw [← Matrix.mulVec_mulVec (M := T_inv) (N := T),
          ← Matrix.mulVec_mulVec (M := T_inv) (N := T), hT_eq]
      rwa [hTT_inv, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    · change (C *ᵥ x) 0 = 0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp [w, hCT₀, hCT₁]
  · rintro ⟨x, g, hx_ne, hx_eq, hcx⟩
    let w : Fin (m + 1) → 𝕜 := T *ᵥ x
    have hx_w : x = T_inv *ᵥ w := by
      rw [Matrix.mulVec_mulVec, hTT_inv, Matrix.one_mulVec]
    have hw_last : w (Fin.last m) = 0 := by
      have h0 : (C *ᵥ x) 0 = 0 := hcx
      rw [hx_w, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h0
      simpa [hCT₀, hCT₁] using h0
    let v : Fin m → 𝕜 := fun i ↦ w i.castSucc
    have hw_snoc : w = Fin.snoc v 0 := by
      ext i
      induction i using Fin.lastCases with
      | cast j => simp [v]
      | last => simp [hw_last]
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      apply hx_ne
      have hw0 : w = 0 := by rw [hw_snoc, hv0]; ext i; induction i using Fin.lastCases <;> simp
      rw [hx_w, hw0, Matrix.mulVec_zero]
    · have hTeq : T *ᵥ ((μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) - A) *ᵥ x) =
          T *ᵥ (g • b) := congrArg (T *ᵥ ·) hx_eq
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Matrix.mulVec_smul] at hTeq
      have hTAx : T *ᵥ (A *ᵥ x) = (T * A * T_inv) *ᵥ w := by
        rw [hx_w, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hTAx] at hTeq
      ext i
      have hi := congrFun hTeq i.castSucc
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hTb₀ i, mul_zero] at hi
      change μ * w i.castSucc - ((T * A * T_inv) *ᵥ w) i.castSucc = 0 at hi
      rw [hw_snoc, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero] at hi
      have hsum : (∑ j : Fin m, (T * A * T_inv) i.castSucc j.castSucc * v j) = (A₀ *ᵥ v) i :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hA₀ i j]
      rw [hsum, sub_eq_zero] at hi
      simpa [v, Pi.smul_apply, smul_eq_mul] using hi.symm

/-- Real eigenvalues `μ` of the zero-dynamics matrix `A₀` coincide with the real finite
invariant zeros of `(A, B, C)` when `k_p ≠ 0`. -/
theorem isFiniteInvariantZero_iff_eigenvalue_zeroDynamics {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {k_p μ : ℝ}
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hTB₀ : ∀ i : Fin m, (matCLM T B) i.castSucc = 0)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (hk_p : k_p ≠ 0) :
    (∃ v : Fin m → ℝ, v ≠ 0 ∧ A₀ *ᵥ v = μ • v) ↔
      Matrix.IsFiniteInvariantZero A B.ofLp (C 0) μ :=
  isFiniteInvariantZero_iff_eigenvalue_zeroDynamics_field
    hTT_inv hT_invT hA₀ hA₁ hTB₀ hTB₁ hCT₀ hCT₁ hk_p

/-- Complex eigenvalues `μ : ℂ` of the zero-dynamics matrix `A₀` coincide with the complex
finite invariant zeros of `(A, B, C)` when `k_p ≠ 0`. -/
theorem isFiniteInvariantZero_complex_iff_eigenvalue_zeroDynamics {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {k_p : ℝ} {μ : ℂ}
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hTB₀ : ∀ i : Fin m, (matCLM T B) i.castSucc = 0)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (hk_p : k_p ≠ 0) :
    (∃ v : Fin m → ℂ, v ≠ 0 ∧ (A₀.map Complex.ofRealHom) *ᵥ v = μ • v) ↔
      Matrix.IsFiniteInvariantZero (A.map Complex.ofRealHom)
        ((↑) ∘ B.ofLp) ((↑) ∘ (C 0)) μ := by
  have hTT_inv' : T_inv.map Complex.ofRealHom * T.map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul, hTT_inv]; ext i j; simp [Matrix.one_apply]
  have hT_invT' : T.map Complex.ofRealHom * T_inv.map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul, hT_invT]; ext i j; simp [Matrix.one_apply]
  have hTAT : T.map Complex.ofRealHom * A.map Complex.ofRealHom * T_inv.map Complex.ofRealHom =
      (T * A * T_inv).map Complex.ofRealHom := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  have hA₀' : ∀ i j : Fin m,
      (T.map Complex.ofRealHom * A.map Complex.ofRealHom * T_inv.map Complex.ofRealHom)
        i.castSucc j.castSucc = (A₀.map Complex.ofRealHom) i j := fun i j ↦ by
    rw [hTAT]; simp [hA₀ i j]
  have hA₁' : ∀ j : Fin m,
      (T.map Complex.ofRealHom * A.map Complex.ofRealHom * T_inv.map Complex.ofRealHom)
        (Fin.last m) j.castSucc = (A₁.map Complex.ofRealHom) 0 j := fun j ↦ by
    rw [hTAT]; simp [hA₁ j]
  have hTb₀' : ∀ i : Fin m,
      ((T.map Complex.ofRealHom) *ᵥ ((↑) ∘ B.ofLp)) i.castSucc = 0 := fun i ↦ by
    have h0 := congrArg (algebraMap ℝ ℂ) (hTB₀ i)
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h0
  have hTb₁' :
      ((T.map Complex.ofRealHom) *ᵥ ((↑) ∘ B.ofLp)) (Fin.last m) = (k_p : ℂ) := by
    have h1 := congrArg (algebraMap ℝ ℂ) hTB₁
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h1
  have hCT₀' : ∀ j : Fin m,
      (C.map Complex.ofRealHom * T_inv.map Complex.ofRealHom) 0 j.castSucc = 0 := fun j ↦ by
    rw [← Matrix.map_mul]; simp [hCT₀ j]
  have hCT₁' :
      (C.map Complex.ofRealHom * T_inv.map Complex.ofRealHom) 0 (Fin.last m) = 1 := by
    rw [← Matrix.map_mul]; simp [hCT₁]
  have hk_p' : (k_p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_p
  exact isFiniteInvariantZero_iff_eigenvalue_zeroDynamics_field
    (C := C.map Complex.ofRealHom)
    hTT_inv' hT_invT' hA₀' hA₁' hTb₀' hTb₁' hCT₀' hCT₁' hk_p'

/-- Every real eigenvalue `μ` of `A₀` is a finite invariant zero of `(A, B, C)` when
`k_p ≠ 0`. -/
theorem isFiniteInvariantZero_of_eigenvalue_zeroDynamics {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    {T T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {k_p μ : ℝ}
    (hTT_inv : T_inv * T = 1) (hT_invT : T * T_inv = 1)
    (hA₀ : ∀ i j : Fin m, (T * A * T_inv) i.castSucc j.castSucc = A₀ i j)
    (hA₁ : ∀ j : Fin m, (T * A * T_inv) (Fin.last m) j.castSucc = A₁ 0 j)
    (hTB₀ : ∀ i : Fin m, (matCLM T B) i.castSucc = 0)
    (hTB₁ : (matCLM T B) (Fin.last m) = k_p)
    (hCT₀ : ∀ j : Fin m, (C * T_inv) 0 j.castSucc = 0)
    (hCT₁ : (C * T_inv) 0 (Fin.last m) = 1)
    (hk_p : k_p ≠ 0)
    (hμ : ∃ v : Fin m → ℝ, v ≠ 0 ∧ A₀ *ᵥ v = μ • v) :
    Matrix.IsFiniteInvariantZero A B.ofLp (C 0) μ :=
  (isFiniteInvariantZero_iff_eigenvalue_zeroDynamics
    hTT_inv hT_invT hA₀ hA₁ hTB₀ hTB₁ hCT₀ hCT₁ hk_p).mp hμ

/-- Nonminimum-phase property: the zero-dynamics matrix `A₀` is not Hurwitz stable. -/
@[nolint defsWithUnderscore]
def IsNonminimumPhase {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ¬ Matrix.IsHurwitzStable A₀

/-- Definitional unfolding of `IsNonminimumPhase`. -/
theorem isNonminimumPhase_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) :
    IsNonminimumPhase A₀ = ¬ Matrix.IsHurwitzStable A₀ := by
  unfold IsNonminimumPhase; rfl

/-- Characterization of `IsNonminimumPhase`. -/
@[simp, grind =]
theorem isNonminimumPhase_iff {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) :
    IsNonminimumPhase A₀ ↔ ¬ Matrix.IsHurwitzStable A₀ := by
  unfold IsNonminimumPhase; exact Iff.rfl

/-- Any real matrix `A₀` possessing a real eigenvalue `μ ≥ 0` is nonminimum-phase. -/
theorem isNonminimumPhase_of_nonneg_eigenvalue {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {μ : ℝ} (hμ : 0 ≤ μ) {v : Fin m → ℝ} (hv : v ≠ 0) (hAv : A₀ *ᵥ v = μ • v) :
    IsNonminimumPhase A₀ := by
  rw [isNonminimumPhase_iff, Matrix.isHurwitzStable_iff_forall_eigenvector]
  push Not
  refine ⟨(μ : ℂ), fun i ↦ (v i : ℂ), ?_, ?_, by simpa using hμ⟩
  · intro hw0; apply hv; ext i
    exact Complex.ofReal_injective (by simpa using congrFun hw0 i)
  · ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun hAv i)
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hi

/-- Uniform boundedness of a scalar disturbance `d` on `[t₀, ∞)`. -/
@[nolint defsWithUnderscore]
def IsUniformlyBoundedFrom (t₀ : ℝ) (d : ℝ → ℝ) : Prop :=
  ∃ M ≥ 0, ∀ t ≥ t₀, |d t| ≤ M

/-- Definitional unfolding of `IsUniformlyBoundedFrom`. -/
theorem isUniformlyBoundedFrom_def (t₀ : ℝ) (d : ℝ → ℝ) :
    IsUniformlyBoundedFrom t₀ d = (∃ M ≥ 0, ∀ t ≥ t₀, |d t| ≤ M) := by
  unfold IsUniformlyBoundedFrom; rfl

/-- Characterization of `IsUniformlyBoundedFrom`. -/
@[simp, grind =]
theorem isUniformlyBoundedFrom_iff (t₀ : ℝ) (d : ℝ → ℝ) :
    IsUniformlyBoundedFrom t₀ d ↔ ∃ M ≥ 0, ∀ t ≥ t₀, |d t| ≤ M := by
  unfold IsUniformlyBoundedFrom; exact Iff.rfl

/-- Compactness condition for a parametric uncertainty set `Ω` of pairs `(ΔA₁, ΔB₁)`. -/
@[nolint defsWithUnderscore]
def IsCompactUncertaintySet {m : ℕ} (Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)) : Prop :=
  IsCompact Ω

/-- Definitional unfolding of `IsCompactUncertaintySet`. -/
theorem isCompactUncertaintySet_def {m : ℕ} (Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)) :
    IsCompactUncertaintySet Ω = IsCompact Ω := by
  unfold IsCompactUncertaintySet; rfl

/-- Characterization of `IsCompactUncertaintySet`. -/
@[simp, grind =]
theorem isCompactUncertaintySet_iff {m : ℕ} (Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)) :
    IsCompactUncertaintySet Ω ↔ IsCompact Ω := by
  unfold IsCompactUncertaintySet; exact Iff.rfl

end ZeroDynamicsAndAssumptions

/-! ### Section 5: Non-Vacuity Witness on the Simulation Benchmark Plant -/

section Section5Witness

/-- Benchmark zero-dynamics matrix `A₀ = [1]`. -/
@[nolint defsWithUnderscore]
def section5A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `section5A₀`. -/
theorem section5A₀_def : section5A₀ = Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ) := by
  unfold section5A₀; rfl

/-- Entrywise evaluation of `section5A₀`. -/
@[simp, grind =] theorem section5A₀_apply (i j : Fin 1) : section5A₀ i j = 1 := by
  unfold section5A₀; rfl

/-- Benchmark coupling vector `B₀ = [-1]`. -/
@[nolint defsWithUnderscore]
def section5B₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1

/-- Definitional unfolding of `section5B₀`. -/
theorem section5B₀_def : section5B₀ = Matrix.of fun (_ _ : Fin 1) ↦ (-1 : ℝ) := by
  unfold section5B₀; rfl

/-- Entrywise evaluation of `section5B₀`. -/
@[simp, grind =] theorem section5B₀_apply (i j : Fin 1) : section5B₀ i j = -1 := by
  unfold section5B₀; rfl

/-- Benchmark perturbed row `A₁ = Ā₁ + ΔA₁ = [1 + 1] = [2]`. -/
@[nolint defsWithUnderscore]
def section5A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2

/-- Definitional unfolding of `section5A₁`. -/
theorem section5A₁_def : section5A₁ = Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
  unfold section5A₁; rfl

/-- Entrywise evaluation of `section5A₁`. -/
@[simp, grind =] theorem section5A₁_apply (i j : Fin 1) : section5A₁ i j = 2 := by
  unfold section5A₁; rfl

/-- Benchmark perturbed scalar `B₁ = B̄₁ + ΔB₁ = 1 + 0.5 = 3 / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def section5B₁ : ℝ := 3 / 2

/-- Definitional unfolding of `section5B₁`. -/
theorem section5B₁_def : section5B₁ = 3 / 2 := by
  unfold section5B₁; rfl

/-- Benchmark high-frequency gain `k_p = 1`. -/
@[nolint defsWithUnderscore]
def section5Kp : ℝ := 1

/-- Definitional unfolding of `section5Kp`. -/
theorem section5Kp_def : section5Kp = 1 := by
  unfold section5Kp; rfl

/-- Benchmark state matrix `A = [[1, -1], [2, 3 / 2]]` in normal-form coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def section5A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 2 else 3 / 2)

/-- Definitional unfolding of `section5A`. -/
theorem section5A_def : section5A = Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 2 else 3 / 2) := by
  unfold section5A; rfl

/-- Entrywise evaluation of `section5A`. -/
@[simp, grind =] theorem section5A_apply (i j : Fin 2) : section5A i j =
    if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 2 else 3 / 2) := by
  unfold section5A; rfl

/-- Benchmark input vector `B = [0, 1]ᵀ`. -/
@[nolint defsWithUnderscore]
def section5B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1

/-- Definitional unfolding of `section5B`. -/
theorem section5B_def :
    section5B = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1 := by
  unfold section5B; rfl

/-- Coordinate evaluation of `section5B`. -/
@[simp, grind =] theorem section5B_apply (i : Fin 2) : section5B i = if i = 0 then 0 else 1 := by
  unfold section5B; rfl

/-- Benchmark output row `C = [0, 1]`. -/
@[nolint defsWithUnderscore]
def section5C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
  if j = 0 then 0 else 1

/-- Definitional unfolding of `section5C`. -/
theorem section5C_def :
    section5C = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 0 else 1 := by
  unfold section5C; rfl

/-- Entrywise evaluation of `section5C`. -/
@[simp, grind =] theorem section5C_apply (i : Fin 1) (j : Fin 2) :
    section5C i j = if j = 0 then 0 else 1 := by
  unfold section5C; rfl

/-- Benchmark sinusoidal disturbance `d(t) = 2 sin(10 t)`. -/
@[nolint defsWithUnderscore]
noncomputable def section5Disturbance (t : ℝ) : ℝ := 2 * Real.sin (10 * t)

/-- Definitional unfolding of `section5Disturbance`. -/
theorem section5Disturbance_def (t : ℝ) : section5Disturbance t = 2 * Real.sin (10 * t) := by
  unfold section5Disturbance; rfl

/-- Benchmark singleton uncertainty set `{(ΔA₁, ΔB₁)} = {([1], 1 / 2)}`. -/
@[nolint defsWithUnderscore]
noncomputable def section5UncertaintySet : Set (Matrix (Fin 1) (Fin 1) ℝ × ℝ) :=
  {(Matrix.of fun _ _ ↦ 1, 1 / 2)}

/-- Definitional unfolding of `section5UncertaintySet`. -/
theorem section5UncertaintySet_def : section5UncertaintySet = {(Matrix.of fun _ _ ↦ 1, 1 / 2)} := by
  unfold section5UncertaintySet; rfl

/-- Non-vacuity witness: the benchmark plant satisfies `IsNonminimumPhase`,
`IsUniformlyBoundedFrom`, `IsCompactUncertaintySet`, relative degree `1`, and has an unstable
invariant zero at `μ = 1`. -/
theorem section5Plant_satisfies_assumptions (t₀ : ℝ) :
    IsNonminimumPhase section5A₀ ∧
      IsUniformlyBoundedFrom t₀ section5Disturbance ∧
      IsCompactUncertaintySet section5UncertaintySet ∧
      Matrix.HasRelativeDegree section5A section5B.ofLp (section5C 0) 1 ∧
      Matrix.IsFiniteInvariantZero section5A section5B.ofLp (section5C 0) 1 := by
  have heig : section5A₀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hv_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hnmp : IsNonminimumPhase section5A₀ :=
    isNonminimumPhase_of_nonneg_eigenvalue zero_le_one hv_ne heig
  have hdist : IsUniformlyBoundedFrom t₀ section5Disturbance := by
    refine ⟨2, by norm_num, fun t _ ↦ ?_⟩
    rw [section5Disturbance_def, abs_mul, abs_of_pos (by norm_num)]
    calc 2 * |Real.sin (10 * t)| ≤ 2 * 1 := by grw [Real.abs_sin_le_one]
      _ = 2 := mul_one 2
  have hrel : Matrix.HasRelativeDegree section5A section5B.ofLp (section5C 0) 1 := by
    refine hasRelativeDegree_one_of_normalForm
      (T := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (T_inv := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (k_p := section5Kp) (Matrix.one_mul 1) (by simp [section5Kp_def])
      (fun j ↦ by fin_cases j; simp) (by simp) one_ne_zero
  have hzero : Matrix.IsFiniteInvariantZero section5A section5B.ofLp (section5C 0) 1 := by
    refine isFiniteInvariantZero_of_eigenvalue_zeroDynamics
      (T := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (T_inv := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (A₀ := section5A₀) (A₁ := section5A₁) (k_p := section5Kp) (μ := 1)
      (Matrix.one_mul 1) (Matrix.one_mul 1)
      (fun i j ↦ by fin_cases i; fin_cases j; simp) (fun j ↦ by fin_cases j; simp)
      (fun i ↦ by fin_cases i; simp) (by simp [section5Kp_def])
      (fun j ↦ by fin_cases j; simp) (by simp) one_ne_zero ⟨fun _ ↦ 1, hv_ne, heig⟩
  exact ⟨hnmp, hdist, isCompact_singleton, hrel, hzero⟩

end Section5Witness

end Papers.arxiv_2608_15468
