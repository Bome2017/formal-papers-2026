module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Roy and Souvik Chakraborty, "Training-Loss Guarantees for Muon with Finite-Step
Newton--Schulz Orthogonalization", arXiv:2610.03306 (v1), https://arxiv.org/abs/2610.03306.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Problem Setup, Neural Tangent Kernel, and Muon Update Definitions

Formal definitions and algebraic identities for full-batch Muon training of an overparameterized
two-layer ReLU network with fixed random output weights and finite-step Newton--Schulz
orthogonalization.

## Main declarations

* `Papers.arxiv_2610_03306.colVec`, `Papers.arxiv_2610_03306.frobInner`,
  `Papers.arxiv_2610_03306.frobNorm`, `Papers.arxiv_2610_03306.opNorm`,
  `Papers.arxiv_2610_03306.nucNorm`, `Papers.arxiv_2610_03306.vecMat`,
  `Papers.arxiv_2610_03306.minEigenvalue`: matrix columns, Frobenius inner product and norm,
  Euclidean spectral norm, nuclear norm, column-wise vectorization, and minimum Hermitian
  eigenvalue.
* `Papers.arxiv_2610_03306.relu`, `Papers.arxiv_2610_03306.reluDeriv`,
  `Papers.arxiv_2610_03306.netEval`, `Papers.arxiv_2610_03306.netOutput`,
  `Papers.arxiv_2610_03306.residual`, `Papers.arxiv_2610_03306.loss`: two-layer ReLU network,
  selected ReLU derivative, prediction vector, residual, and unnormalized empirical squared loss.
* `Papers.arxiv_2610_03306.gradMatrix`, `Papers.arxiv_2610_03306.jacobianMatrix`,
  `Papers.arxiv_2610_03306.ntkMatrix`, `Papers.arxiv_2610_03306.hInfMatrix`: selected gradient,
  network Jacobian, empirical neural tangent kernel, and infinite-width limiting kernel.
* `Papers.arxiv_2610_03306.nsStepPolyEval`, `Papers.arxiv_2610_03306.nsPolyPhi`,
  `Papers.arxiv_2610_03306.nsIterAux`, `Papers.arxiv_2610_03306.nsMap`,
  `Papers.arxiv_2610_03306.tunedPoly`, `Papers.arxiv_2610_03306.classicalPoly`: polynomial
  Newton--Schulz iteration, scalar singular-value map, Muon's tuned quintic polynomial, and
  classical Taylor polynomials.
* `Papers.arxiv_2610_03306.muonTrajW`, `Papers.arxiv_2610_03306.muonTrajW.muonTrajB`,
  `Papers.arxiv_2610_03306.muonAlg`: full-batch Muon trajectory and early-stopping algorithm.
* `Papers.arxiv_2610_03306.initResidualBound`, `Papers.arxiv_2610_03306.widthThreshold`,
  `Papers.arxiv_2610_03306.stepSize`, `Papers.arxiv_2610_03306.iterBudget`,
  `Papers.arxiv_2610_03306.ballRadius`, `Papers.arxiv_2610_03306.stabilityBall`,
  `Papers.arxiv_2610_03306.goodEvent1`, `Papers.arxiv_2610_03306.goodEvent2`,
  `Papers.arxiv_2610_03306.goodEvent3`, `Papers.arxiv_2610_03306.goodEvent`: problem constants,
  stability ball around initialization, and high-probability initialization events.

## Source correspondence

* `\label{sec:model}` (`\eqref{eq:muon_network}`--`\eqref{eq:muon_assumptions}`): network,
  loss, selected gradient, Newton--Schulz iteration, Jacobian, empirical NTK, and limiting kernel.
* `\label{alg:muon}`: `Papers.arxiv_2610_03306.muonAlg` and
  `Papers.arxiv_2610_03306.loss_muonAlg_le_of_exists_le`.
* `\label{ass:ns}` (`\eqref{eq:ns_constants}`): scalar Newton--Schulz schedule bounds.
* `\label{sec:main_result}` (`\eqref{eq:muon_trajectory}`, `\eqref{eq:muon_constants}`,
  `\eqref{eq:muon_width}`, `\eqref{eq:muon_momentum_condition}`, `\eqref{eq:muon_budget}`,
  `\eqref{eq:muon_radius_margin}`): trajectory, hyperparameters, and stability ball.
* `\label{lem:muon_initialization}` (`\eqref{eq:muon_good_events}`): good initialization events.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_03306

section MatrixOps

variable {d m n : ℕ}

/-- The `r`-th column of a `d × m` real matrix as a vector in `EuclideanSpace ℝ (Fin d)`. -/
def colVec (W : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ W k r)

@[simp]
theorem colVec_apply (W : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) (k : Fin d) :
    colVec W r k = W k r :=
  rfl

@[simp]
theorem colVec_zero (r : Fin m) :
    colVec (0 : Matrix (Fin d) (Fin m) ℝ) r = 0 := by
  ext k; simp

@[simp]
theorem colVec_add (A B : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) :
    colVec (A + B) r = colVec A r + colVec B r := by
  ext k; simp

@[simp]
theorem colVec_sub (A B : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) :
    colVec (A - B) r = colVec A r - colVec B r := by
  ext k; simp

@[simp]
theorem colVec_smul (c : ℝ) (A : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) :
    colVec (c • A) r = c • colVec A r := by
  ext k; simp

/-- Two matrices with identical columns are equal. -/
theorem colVec_inj {A B : Matrix (Fin d) (Fin m) ℝ}
    (h : ∀ r : Fin m, colVec A r = colVec B r) : A = B := by
  ext k r
  exact congrFun (congrArg WithLp.ofLp (h r)) k

/-- The Frobenius inner product `⟪A, B⟫ = ∑_{k, r} A_{k,r} B_{k,r}` of two `d × m` matrices. -/
def frobInner (A B : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin d, ∑ r : Fin m, A k r * B k r

theorem frobInner_def (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A B = ∑ k : Fin d, ∑ r : Fin m, A k r * B k r :=
  rfl

/-- The Frobenius inner product equals `tr(Aᵀ B)`. -/
theorem frobInner_eq_trace_transpose_mul (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  rw [frobInner_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_def, mul_comm]

@[simp]
theorem frobInner_zero_left (B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner 0 B = 0 := by
  simp [frobInner_def]

@[simp]
theorem frobInner_zero_right (A : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A 0 = 0 := by
  simp [frobInner_def]

@[simp]
theorem frobInner_add_left (A B C : Matrix (Fin d) (Fin m) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem frobInner_add_right (A B C : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem frobInner_sub_left (A B C : Matrix (Fin d) (Fin m) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner_def, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem frobInner_sub_right (A B C : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner_def, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem frobInner_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_def, mul_assoc, Finset.mul_sum]

@[simp]
theorem frobInner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- The Frobenius inner product is the sum of column-wise Euclidean inner products. -/
theorem frobInner_eq_sum_inner_colVec (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobInner A B = ∑ r : Fin m, ⟪colVec A r, colVec B r⟫_ℝ := by
  rw [frobInner_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [PiLp.inner_apply, mul_comm]

/-- The Frobenius norm `‖A‖_F = √(frobInner A A)` of a `d × m` real matrix. -/
def frobNorm (A : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  √(frobInner A A)

theorem frobNorm_def (A : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm A = √(frobInner A A) :=
  rfl

theorem frobNorm_nonneg (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobInner_self_nonneg (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ frobInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The squared Frobenius norm equals `frobInner A A`. -/
theorem frobNorm_sq (A : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm A ^ 2 = frobInner A A :=
  Real.sq_sqrt (frobInner_self_nonneg A)

/-- The squared Frobenius norm equals the sum of squared Euclidean norms of the columns. -/
theorem frobNorm_sq_eq_sum_norm_colVec_sq (A : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm A ^ 2 = ∑ r : Fin m, ‖colVec A r‖ ^ 2 := by
  rw [frobNorm_sq, frobInner_eq_sum_inner_colVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

@[simp]
theorem frobNorm_zero : frobNorm (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  simp [frobNorm_def]

@[simp]
theorem frobNorm_eq_zero_iff (A : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ frobNorm_zero⟩
  have hsq : frobNorm A ^ 2 = 0 := by rw [h]; ring
  rw [frobNorm_sq_eq_sum_norm_colVec_sq] at hsq
  have hcol : ∀ r : Fin m, ‖colVec A r‖ ^ 2 = 0 := fun r ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hsq r (Finset.mem_univ r)
  exact colVec_inj fun r ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hcol r))

theorem frobNorm_pos_of_ne_zero {A : Matrix (Fin d) (Fin m) ℝ} (hA : A ≠ 0) :
    0 < frobNorm A :=
  lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm (mt (frobNorm_eq_zero_iff A).mp hA))

theorem frobNorm_smul (c : ℝ) (A : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, frobNorm_def]

/-- Cauchy--Schwarz inequality for the Frobenius inner product. -/
theorem abs_frobInner_le (A B : Matrix (Fin d) (Fin m) ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have hinner : frobInner A B = ⟪A, B⟫_ℝ := by
    rw [frobInner_def, Matrix.frobenius_real_inner_eq_sum_mul]
  have hnorm (M : Matrix (Fin d) (Fin m) ℝ) : frobNorm M = ‖M‖ := by
    rw [frobNorm_def, frobInner_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [sq]
  rw [hinner, hnorm A, hnorm B]
  exact abs_real_inner_le_norm A B

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hnorm (M : Matrix (Fin d) (Fin m) ℝ) : frobNorm M = ‖M‖ := by
    rw [frobNorm_def, frobInner_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [sq]
  rw [hnorm, hnorm, hnorm]
  exact norm_add_le A B

/-- Triangle inequality for the Frobenius norm of a difference. -/
theorem frobNorm_sub_le (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]
  exact (frobNorm_add_le A (-B)).trans_eq (by
    rw [← neg_one_smul ℝ B, frobNorm_smul, abs_neg, abs_one, one_mul])

/-- Each column's Euclidean norm is at most the Frobenius norm of the matrix. -/
theorem norm_colVec_le_frobNorm (A : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) :
    ‖colVec A r‖ ≤ frobNorm A := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [frobInner_eq_sum_inner_colVec]
  simpa only [real_inner_self_eq_norm_sq] using
    Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖colVec A s‖) (Finset.mem_univ r)

/-- The Frobenius norm agrees with the unitarily invariant Frobenius seminorm of the induced
Euclidean linear map. -/
theorem frobNorm_eq_tauceti_frobenius (A : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm A = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)) A.toEuclideanLin := by
  have hmat : A.toEuclideanLin.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis = A := by
    ext k r
    simp [LinearMap.toMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have h1 := LinearMap.frobenius_norm_toMatrix A.toEuclideanLin
    (EuclideanSpace.basisFun (Fin m) ℝ) (EuclideanSpace.basisFun (Fin d) ℝ)
  rw [hmat] at h1
  rw [← h1, frobNorm_def, frobInner_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [sq]

/-- The Euclidean spectral (operator) norm `‖A‖_2` of a `d × m` real matrix. -/
def opNorm (A : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖

theorem opNorm_def (A : Matrix (Fin d) (Fin m) ℝ) :
    opNorm A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ :=
  rfl

theorem opNorm_nonneg (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ opNorm A :=
  norm_nonneg _

@[simp]
theorem opNorm_zero : opNorm (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  simp [opNorm_def]

/-- Characterization of upper bounds on the spectral norm via Euclidean action. -/
theorem opNorm_le_of_forall_norm_mulVec {A : Matrix (Fin d) (Fin m) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℝ (Fin m), ‖A.toEuclideanLin v‖ ≤ c * ‖v‖) :
    opNorm A ≤ c := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  simpa only [LinearMap.coe_toContinuousLinearMap'] using h v

/-- The Euclidean norm of `A v` is at most `opNorm A * ‖v‖`. -/
theorem norm_toEuclideanLin_le_opNorm (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖A.toEuclideanLin v‖ ≤ opNorm A * ‖v‖ := by
  simpa only [opNorm_def, LinearMap.coe_toContinuousLinearMap'] using
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm v

/-- The spectral norm is at most the Frobenius norm. -/
theorem opNorm_le_frobNorm (A : Matrix (Fin d) (Fin m) ℝ) :
    opNorm A ≤ frobNorm A := by
  refine opNorm_le_of_forall_norm_mulVec (frobNorm_nonneg A) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg v)),
    mul_pow, frobNorm_sq, frobInner_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ k : Fin d, (∑ r : Fin m, A k r * v.ofLp r) ^ 2
      ≤ ∑ k : Fin d, (∑ r : Fin m, A k r ^ 2) * (∑ r : Fin m, v.ofLp r ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ A k r) (fun r ↦ v.ofLp r)
    _ = (∑ k : Fin d, ∑ r : Fin m, A k r ^ 2) * (∑ r : Fin m, v.ofLp r ^ 2) := by
        rw [← Finset.sum_mul]
    _ = (∑ k : Fin d, ∑ r : Fin m, A k r * A k r) * (∑ r : Fin m, v.ofLp r ^ 2) := by
        simp [sq]

private lemma opNorm_transpose_le (A : Matrix (Fin d) (Fin m) ℝ) :
    opNorm Aᵀ ≤ opNorm A := by
  refine opNorm_le_of_forall_norm_mulVec (opNorm_nonneg A) fun y ↦ ?_
  have hadj : Aᵀ.toEuclideanLin y = LinearMap.adjoint A.toEuclideanLin y := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj]
  set z := LinearMap.adjoint A.toEuclideanLin y
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, norm_zero]
    exact mul_nonneg (opNorm_nonneg A) (norm_nonneg y)
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsq : ‖z‖ ^ 2 ≤ (opNorm A * ‖y‖) * ‖z‖ := by
      calc
        ‖z‖ ^ 2 = ⟪z, LinearMap.adjoint A.toEuclideanLin y⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]
        _ = ⟪A.toEuclideanLin z, y⟫_ℝ := LinearMap.adjoint_inner_right A.toEuclideanLin z y
        _ ≤ ‖A.toEuclideanLin z‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ (opNorm A * ‖z‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_opNorm A z) (norm_nonneg y)
        _ = (opNorm A * ‖y‖) * ‖z‖ := by ring
    nlinarith

/-- Transposing a matrix preserves its spectral norm. -/
theorem opNorm_transpose (A : Matrix (Fin d) (Fin m) ℝ) :
    opNorm Aᵀ = opNorm A :=
  le_antisymm (opNorm_transpose_le A) (by simpa using opNorm_transpose_le Aᵀ)

/-- The vector of column inner products `(⟪colVec A r, z⟫)_r` has Euclidean norm at most
`opNorm A * ‖z‖`. -/
theorem norm_colInner_le_opNorm (A : Matrix (Fin d) (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (fun r : Fin m ↦ ⟪colVec A r, z⟫_ℝ) : EuclideanSpace ℝ (Fin m))‖ ≤
      opNorm A * ‖z‖ := by
  have heq : (WithLp.toLp 2 (fun r : Fin m ↦ ⟪colVec A r, z⟫_ℝ) : EuclideanSpace ℝ (Fin m)) =
      Aᵀ.toEuclideanLin z := by
    ext r
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  rw [heq, ← opNorm_transpose]
  exact norm_toEuclideanLin_le_opNorm Aᵀ z

/-- Entrywise bound on the spectral norm of an `n × n` matrix. -/
theorem opNorm_le_nat_mul_of_abs_le {D : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ i j : Fin n, |D i j| ≤ B) :
    opNorm D ≤ (n : ℝ) * B := by
  refine (opNorm_le_frobNorm D).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [frobInner_def]
  calc
    ∑ i : Fin n, ∑ j : Fin n, D i j * D i j
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hsq : |D i j| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hD i j) 2
        rwa [sq_abs, sq] at hsq
    _ = ((n : ℝ) * B) ^ 2 := by
        simp [sq]
        ring

/-- The nuclear (trace) norm `‖A‖_*` of a `d × m` real matrix. -/
def nucNorm (A : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)) A.toEuclideanLin

theorem nucNorm_def (A : Matrix (Fin d) (Fin m) ℝ) :
    nucNorm A = TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)) A.toEuclideanLin :=
  rfl

/-- Column-wise vectorization `vec(O) ∈ ℝ^{m × d}` of a `d × m` matrix. -/
def vecMat (O : Matrix (Fin d) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 (fun p : Fin m × Fin d ↦ O p.2 p.1)

@[simp]
theorem vecMat_apply (O : Matrix (Fin d) (Fin m) ℝ) (p : Fin m × Fin d) :
    vecMat O p = O p.2 p.1 :=
  rfl

/-- Vectorization preserves inner products: `⟪vecMat A, vecMat B⟫ = frobInner A B`. -/
theorem inner_vecMat (A B : Matrix (Fin d) (Fin m) ℝ) :
    ⟪vecMat A, vecMat B⟫_ℝ = frobInner A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right, frobInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mul_comm]

/-- Vectorization is an isometry: `‖vecMat O‖ = frobNorm O`. -/
theorem norm_vecMat (O : Matrix (Fin d) (Fin m) ℝ) :
    ‖vecMat O‖ = frobNorm O := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg O), ← real_inner_self_eq_norm_sq,
    inner_vecMat, frobNorm_sq]

/-- Minimum eigenvalue `λ_min(A)` of a nonempty real symmetric `n × n` matrix. -/
def minEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) : ℝ :=
  hA.eigenvalues₀ ⟨n - 1, by simp; omega⟩

/-- Every eigenvalue of `A` is at least `minEigenvalue hA hn`. -/
theorem minEigenvalue_le_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) (i : Fin n) :
    minEigenvalue hA hn ≤ hA.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have he : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [he]
  refine hA.eigenvalues₀_antitone ?_
  have h1 := (e.symm i).isLt
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  exact Fin.mk_le_mk.mpr (by omega)

/-- Rayleigh quotient lower bound: `λ_min(A) * ‖q‖² ≤ ⟪q, A q⟫`. -/
theorem minEigenvalue_mul_norm_sq_le_inner {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) (q : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue hA hn * ‖q‖ ^ 2 ≤ ⟪q, A.toEuclideanLin q⟫_ℝ := by
  have heig : ∀ i : Fin n, A.toEuclideanLin (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis i
  have hle := LinearMap.le_re_inner_of_eigenbasis A.toEuclideanLin hA.eigenvectorBasis
    heig (s := Set.univ) (c := minEigenvalue hA hn)
    (fun i _ ↦ minEigenvalue_le_eigenvalues hA hn i) (x := q) (by simp)
  rw [RCLike.re_to_real, real_inner_comm] at hle
  exact hle

/-- Lower bound characterization of `minEigenvalue` via quadratic forms. -/
theorem le_minEigenvalue_of_forall_inner {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) {c : ℝ}
    (hc : ∀ q : EuclideanSpace ℝ (Fin n), c * ‖q‖ ^ 2 ≤ ⟪q, A.toEuclideanLin q⟫_ℝ) :
    c ≤ minEigenvalue hA hn := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idx : Fin n := e ⟨n - 1, by simp; omega⟩
  let q : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis idx
  have hq_norm : ‖q‖ = 1 := hA.eigenvectorBasis.norm_eq_one idx
  have hq_eig : A.toEuclideanLin q = hA.eigenvalues idx • q := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, q] using hA.mulVec_eigenvectorBasis idx
  have hinner := hc q
  rw [hq_eig, inner_smul_right, real_inner_self_eq_norm_sq, hq_norm] at hinner
  have hval : hA.eigenvalues idx = minEigenvalue hA hn := by
    simp [Matrix.IsHermitian.eigenvalues, minEigenvalue, idx, e]
  rw [hval] at hinner
  linarith

/-- Weyl perturbation inequality for the minimum eigenvalue of real symmetric matrices. -/
theorem abs_minEigenvalue_sub_le_opNorm {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hn : 0 < n) :
    |minEigenvalue hA hn - minEigenvalue hB hn| ≤ opNorm (A - B) := by
  open scoped Matrix.Norms.L2Operator in
  have h := hA.abs_eigenvalues₀_sub_le_norm hB ⟨n - 1, by simp; omega⟩
  have hnorm : ‖A - B‖ = opNorm (A - B) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, opNorm_def]
    congr 1
  rwa [hnorm] at h

end MatrixOps

section NetworkAndKernel

variable {d m n : ℕ}

/-- The rectified linear unit `σ(z) = max(0, z)`. -/
def relu (z : ℝ) : ℝ := max 0 z

theorem relu_def (z : ℝ) : relu z = max 0 z := rfl

/-- The selected derivative convention `σ'(z) = 1{z ≥ 0}`. -/
def reluDeriv (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

theorem reluDeriv_def (z : ℝ) : reluDeriv z = if 0 ≤ z then 1 else 0 := rfl

@[simp]
theorem relu_zero : relu 0 = 0 := by simp [relu]

theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_left 0 z

/-- ReLU is `1`-Lipschitz. -/
theorem abs_relu_sub_relu_le (z₁ z₂ : ℝ) : |relu z₁ - relu z₂| ≤ |z₁ - z₂| := by
  dsimp only [relu]
  rcases le_total 0 z₁ with h1 | h1 <;> rcases le_total 0 z₂ with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
    exact abs_nonneg _

theorem reluDeriv_nonneg (z : ℝ) : 0 ≤ reluDeriv z := by
  dsimp only [reluDeriv]; split_ifs <;> norm_num

theorem reluDeriv_le_one (z : ℝ) : reluDeriv z ≤ 1 := by
  dsimp only [reluDeriv]; split_ifs <;> norm_num

theorem reluDeriv_sq (z : ℝ) : reluDeriv z ^ 2 = reluDeriv z := by
  dsimp only [reluDeriv]; split_ifs <;> norm_num

/-- Scalar evaluation `f(x; W) = m^{-1/2} ∑_{r=1}^m a_r σ(w_rᵀ x)` of the two-layer ReLU network. -/
def netEval (m : ℕ) (a : Fin m → ℝ) (W : Matrix (Fin d) (Fin m) ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / √(m : ℝ)) * ∑ r : Fin m, a r * relu ⟪colVec W r, xi⟫_ℝ

theorem netEval_def (m : ℕ) (a : Fin m → ℝ) (W : Matrix (Fin d) (Fin m) ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    netEval m a W xi = (1 / √(m : ℝ)) * ∑ r : Fin m, a r * relu ⟪colVec W r, xi⟫_ℝ :=
  rfl

/-- Vector of network predictions `u(W) = (f(x_1; W), ..., f(x_n; W))ᵀ`. -/
def netOutput (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ netEval m a W (x i))

@[simp]
theorem netOutput_apply (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) (i : Fin n) :
    (netOutput m n a x W).ofLp i = netEval m a W (x i) :=
  rfl

/-- Training residual `e(W) = y - u(W)`. -/
def residual (y u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - u

theorem residual_def (y u : EuclideanSpace ℝ (Fin n)) : residual y u = y - u := rfl

@[simp]
theorem residual_apply (y u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (residual y u).ofLp i = y.ofLp i - u.ofLp i :=
  rfl

/-- Unnormalized empirical squared loss `L(W) = (1/2) ‖u(W) - y‖_2² = (1/2) ‖e(W)‖_2²`. -/
def loss (y u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖residual y u‖ ^ 2

theorem loss_def (y u : EuclideanSpace ℝ (Fin n)) : loss y u = (1 / 2) * ‖residual y u‖ ^ 2 := rfl

theorem loss_nonneg (y u : EuclideanSpace ℝ (Fin n)) : 0 ≤ loss y u := by
  dsimp only [loss]; positivity

/-- Target loss `L(W) ≤ ε` is equivalent to `‖e(W)‖_2 ≤ √(2ε)`. -/
theorem loss_le_iff_norm_residual_le {y u : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) :
    loss y u ≤ ε ↔ ‖residual y u‖ ≤ √(2 * ε) := by
  rw [loss, Real.le_sqrt (norm_nonneg _) (by positivity)]
  constructor <;> intro h <;> linarith

/-- Exceeding target loss `ε < L(W)` is equivalent to `√(2ε) < ‖e(W)‖_2`. -/
theorem lt_loss_iff_sqrt_lt_norm_residual {y u : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) :
    ε < loss y u ↔ √(2 * ε) < ‖residual y u‖ := by
  rw [← not_le, ← not_le, loss_le_iff_norm_residual_le hε]

/-- Selected gradient matrix `G(W) ∈ ℝ^{d × m}`. -/
def gradMatrix (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun k r ↦
    -(a r / √(m : ℝ)) * ∑ i : Fin n,
      (residual y (netOutput m n a x W)).ofLp i * reluDeriv ⟪colVec W r, x i⟫_ℝ * (x i).ofLp k

theorem gradMatrix_apply (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Matrix (Fin d) (Fin m) ℝ) (k : Fin d) (r : Fin m) :
    gradMatrix m n a x y W k r =
      -(a r / √(m : ℝ)) * ∑ i : Fin n,
        (residual y (netOutput m n a x W)).ofLp i * reluDeriv ⟪colVec W r, x i⟫_ℝ * (x i).ofLp k :=
  rfl

/-- Column expression for the selected gradient matrix. -/
theorem colVec_gradMatrix (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) :
    colVec (gradMatrix m n a x y W) r =
      -(a r / √(m : ℝ)) • ∑ i : Fin n,
        ((residual y (netOutput m n a x W)).ofLp i * reluDeriv ⟪colVec W r, x i⟫_ℝ) • x i := by
  ext k
  simp [gradMatrix, Finset.sum_apply, Finset.mul_sum, mul_assoc]

/-- Every column of `G(W)` lies in `span {x_1, ..., x_n}`. -/
theorem colVec_gradMatrix_mem_span (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin d) (Fin m) ℝ) (r : Fin m) :
    colVec (gradMatrix m n a x y W) r ∈ Submodule.span ℝ (Set.range x) := by
  rw [colVec_gradMatrix]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The network Jacobian `J(W) ∈ ℝ^{n × (m × d)}` with blocks `(a_r / √m) 1{w_rᵀ x_i ≥ 0} x_iᵀ`. -/
def jacobianMatrix (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin n) (Fin m × Fin d) ℝ :=
  Matrix.of fun i p ↦
    (a p.1 / √(m : ℝ)) * reluDeriv ⟪colVec W p.1, x i⟫_ℝ * (x i).ofLp p.2

theorem jacobianMatrix_apply (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) (i : Fin n) (p : Fin m × Fin d) :
    jacobianMatrix m n a x W i p =
      (a p.1 / √(m : ℝ)) * reluDeriv ⟪colVec W p.1, x i⟫_ℝ * (x i).ofLp p.2 :=
  rfl

/-- Action of the Jacobian on a vectorized matrix `vec(O)`. -/
theorem jacobianMatrix_toEuclideanLin_vecMat (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (W O : Matrix (Fin d) (Fin m) ℝ) (i : Fin n) :
    ((jacobianMatrix m n a x W).toEuclideanLin (vecMat O)).ofLp i =
      (1 / √(m : ℝ)) * ∑ r : Fin m,
        a r * reluDeriv ⟪colVec W r, x i⟫_ℝ * ⟪colVec O r, x i⟫_ℝ := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdot : ⟪colVec O r, x i⟫_ℝ = ∑ k : Fin d, (x i).ofLp k * (colVec O r).ofLp k :=
    PiLp.inner_apply (colVec O r) (x i)
  rw [hdot, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [jacobianMatrix, Matrix.of_apply, vecMat_apply, colVec_apply]
  ring

/-- Vectorization identity `vec(G(W)) = -J(W)ᵀ e(W)`. -/
theorem vecMat_gradMatrix (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Matrix (Fin d) (Fin m) ℝ) :
    vecMat (gradMatrix m n a x y W) =
      -((jacobianMatrix m n a x W)ᵀ.toEuclideanLin (residual y (netOutput m n a x W))) := by
  refine WithLp.ofLp_injective 2 (funext fun p ↦ ?_)
  rcases p with ⟨r, k⟩
  change (vecMat (gradMatrix m n a x y W)).ofLp (r, k) =
    -(((jacobianMatrix m n a x W)ᵀ.toEuclideanLin (residual y (netOutput m n a x W))).ofLp (r, k))
  simp only [vecMat_apply, gradMatrix, Matrix.of_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacobianMatrix]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Frobenius inner product identity `⟪G(W), O⟫_F = -⟪e(W), J(W) vec(O)⟫`. -/
theorem frobInner_gradMatrix (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W O : Matrix (Fin d) (Fin m) ℝ) :
    frobInner (gradMatrix m n a x y W) O =
      -⟪residual y (netOutput m n a x W),
        (jacobianMatrix m n a x W).toEuclideanLin (vecMat O)⟫_ℝ := by
  rw [← inner_vecMat, vecMat_gradMatrix, inner_neg_left,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- Empirical neural tangent kernel `H(W) = J(W) J(W)ᵀ ∈ ℝ^{n × n}`. -/
def ntkMatrix (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMatrix m n a x W * (jacobianMatrix m n a x W)ᵀ

theorem ntkMatrix_def (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) :
    ntkMatrix m n a x W = jacobianMatrix m n a x W * (jacobianMatrix m n a x W)ᵀ :=
  rfl

/-- Entry formula `H(W)_{ij} = (1/m) ∑_{r=1}^m a_r² 1{w_rᵀ x_i ≥ 0} 1{w_rᵀ x_j ≥ 0} x_iᵀ x_j`. -/
theorem ntkMatrix_apply (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) (i j : Fin n) :
    ntkMatrix m n a x W i j =
      (1 / (m : ℝ)) * ∑ r : Fin m,
        a r ^ 2 * reluDeriv ⟪colVec W r, x i⟫_ℝ * reluDeriv ⟪colVec W r, x j⟫_ℝ *
          ⟪x i, x j⟫_ℝ := by
  rw [ntkMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdot : ⟪x i, x j⟫_ℝ = ∑ k : Fin d, (x j).ofLp k * (x i).ofLp k :=
    PiLp.inner_apply (x i) (x j)
  rw [hdot, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, jacobianMatrix, Matrix.of_apply]
  have hsqrt : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  calc
    (a r / √(m : ℝ) * reluDeriv ⟪colVec W r, x i⟫_ℝ * (x i).ofLp k) *
        (a r / √(m : ℝ) * reluDeriv ⟪colVec W r, x j⟫_ℝ * (x j).ofLp k)
      = (a r ^ 2 * reluDeriv ⟪colVec W r, x i⟫_ℝ * reluDeriv ⟪colVec W r, x j⟫_ℝ *
          ((x j).ofLp k * (x i).ofLp k)) / (√(m : ℝ) * √(m : ℝ)) := by ring
    _ = 1 / (m : ℝ) * (a r ^ 2 * reluDeriv ⟪colVec W r, x i⟫_ℝ *
          reluDeriv ⟪colVec W r, x j⟫_ℝ * ((x j).ofLp k * (x i).ofLp k)) := by
        rw [hsqrt]; ring

/-- The empirical NTK `H(W)` is symmetric. -/
theorem ntkMatrix_isHermitian (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin m) ℝ) :
    (ntkMatrix m n a x W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ntkMatrix,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Gradient norm identity `‖G(W)‖_F² = ⟪e(W), H(W) e(W)⟫`. -/
theorem frobNorm_gradMatrix_sq (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm (gradMatrix m n a x y W) ^ 2 =
      ⟪residual y (netOutput m n a x W),
        (ntkMatrix m n a x W).toEuclideanLin (residual y (netOutput m n a x W))⟫_ℝ := by
  rw [← norm_vecMat, vecMat_gradMatrix, norm_neg, ← real_inner_self_eq_norm_sq,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [ntkMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Normalized infinite-width limiting NTK `H^∞_{ij} = (x_iᵀ x_j) (π - arccos(x_iᵀ x_j)) / (2π)`. -/
def hInfMatrix (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⟪x i, x j⟫_ℝ * ((Real.pi - Real.arccos ⟪x i, x j⟫_ℝ) / (2 * Real.pi))

theorem hInfMatrix_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    hInfMatrix x i j =
      ⟪x i, x j⟫_ℝ * ((Real.pi - Real.arccos ⟪x i, x j⟫_ℝ) / (2 * Real.pi)) :=
  rfl

/-- The limiting kernel `H^∞` is symmetric. -/
theorem hInfMatrix_isHermitian (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (hInfMatrix x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp [hInfMatrix, real_inner_comm]

/-- For unit-norm inputs `‖x_i‖ = 1`, the diagonal entries of `H^∞` equal `1/2`. -/
theorem hInfMatrix_diag {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = 1) (i : Fin n) :
    hInfMatrix x i i = 1 / 2 := by
  have h1 : ⟪x i, x i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [hInfMatrix, Matrix.of_apply, h1, Real.arccos_one, sub_zero, one_mul]
  field_simp

/-- Since `H^∞_{ii} = 1/2`, its minimum eigenvalue satisfies `λ_0 ≤ 1/2`. -/
theorem minEigenvalue_hInfMatrix_le_half {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ = 1) (hn : 0 < n) :
    minEigenvalue (hInfMatrix_isHermitian x) hn ≤ 1 / 2 := by
  let q : EuclideanSpace ℝ (Fin n) := PiLp.single 2 ⟨0, hn⟩ 1
  have hq : ‖q‖ = 1 := by simp [q, PiLp.norm_single]
  have hray := minEigenvalue_mul_norm_sq_le_inner (hInfMatrix_isHermitian x) hn q
  have hinner : ⟪q, (hInfMatrix x).toEuclideanLin q⟫_ℝ = 1 / 2 := by
    simp only [q, PiLp.inner_apply, PiLp.single_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [ite_true, RCLike.inner_apply, conj_trivial, mul_one]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [hInfMatrix_diag hx ⟨0, hn⟩]
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [hq, one_pow, mul_one, hinner] at hray
  exact hray

end NetworkAndKernel

section NewtonSchulzAndMuon

variable {d m n : ℕ}

/-- Scalar step `ϕ(z) = z p(z²)` associated with a polynomial `p`. -/
def nsStepPolyEval (q : Polynomial ℝ) (z : ℝ) : ℝ :=
  z * q.eval (z ^ 2)

theorem nsStepPolyEval_def (q : Polynomial ℝ) (z : ℝ) :
    nsStepPolyEval q z = z * q.eval (z ^ 2) :=
  rfl

@[simp]
theorem nsStepPolyEval_zero (q : Polynomial ℝ) : nsStepPolyEval q 0 = 0 := by
  simp [nsStepPolyEval]

/-- Composed scalar singular-value map `Φ = ϕ_{K-1} ∘ ⋯ ∘ ϕ_0`. -/
def nsPolyPhi : (K : ℕ) → (Fin K → Polynomial ℝ) → ℝ → ℝ
  | 0, _, z => z
  | k + 1, p, z => nsStepPolyEval (p (Fin.last k)) (nsPolyPhi k (fun i ↦ p i.castSucc) z)

@[simp]
theorem nsPolyPhi_zero (p : Fin 0 → Polynomial ℝ) (z : ℝ) :
    nsPolyPhi 0 p z = z :=
  rfl

@[simp]
theorem nsPolyPhi_succ (k : ℕ) (p : Fin (k + 1) → Polynomial ℝ) (z : ℝ) :
    nsPolyPhi (k + 1) p z =
      nsStepPolyEval (p (Fin.last k)) (nsPolyPhi k (fun i ↦ p i.castSucc) z) :=
  rfl

@[simp]
theorem nsPolyPhi_zero_arg (K : ℕ) (p : Fin K → Polynomial ℝ) :
    nsPolyPhi K p 0 = 0 := by
  induction K with
  | zero => rfl
  | succ k ih => simp [nsPolyPhi, ih]

/-- Matrix polynomial recurrence `X_{k+1} = p_k(X_k X_kᵀ) X_k`. -/
def nsIterAux : (K : ℕ) → (Fin K → Polynomial ℝ) →
    Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ
  | 0, _, X => X
  | k + 1, p, X =>
      let Y := nsIterAux k (fun i ↦ p i.castSucc) X
      Polynomial.aeval (Y * Yᵀ) (p (Fin.last k)) * Y

@[simp]
theorem nsIterAux_zero (p : Fin 0 → Polynomial ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    nsIterAux 0 p X = X :=
  rfl

@[simp]
theorem nsIterAux_succ (k : ℕ) (p : Fin (k + 1) → Polynomial ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    nsIterAux (k + 1) p X =
      Polynomial.aeval (nsIterAux k (fun i ↦ p i.castSucc) X *
        (nsIterAux k (fun i ↦ p i.castSucc) X)ᵀ) (p (Fin.last k)) *
        nsIterAux k (fun i ↦ p i.castSucc) X :=
  rfl

/-- Finite-step Newton--Schulz map `NS_K(B)` with `NS_K(0) = 0`. -/
def nsMap (K : ℕ) (p : Fin K → Polynomial ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  if B = 0 then 0 else nsIterAux K p ((frobNorm B)⁻¹ • B)

theorem nsMap_def (K : ℕ) (p : Fin K → Polynomial ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    nsMap K p B = if B = 0 then 0 else nsIterAux K p ((frobNorm B)⁻¹ • B) :=
  rfl

@[simp]
theorem nsMap_zero (K : ℕ) (p : Fin K → Polynomial ℝ) :
    nsMap K p (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  simp [nsMap]

theorem nsMap_of_ne_zero (K : ℕ) (p : Fin K → Polynomial ℝ) {B : Matrix (Fin d) (Fin m) ℝ}
    (hB : B ≠ 0) :
    nsMap K p B = nsIterAux K p ((frobNorm B)⁻¹ • B) :=
  ite_eq_right hB

/-- Muon's tuned quintic polynomial `p(s) = 3.4445 - 4.7750 s + 2.0315 s²`. -/
def tunedPoly : Polynomial ℝ :=
  Polynomial.C (34445 / 10000) + Polynomial.C (-47750 / 10000) * Polynomial.X +
    Polynomial.C (20315 / 10000) * Polynomial.X ^ 2

theorem tunedPoly_def :
    tunedPoly = Polynomial.C (34445 / 10000) + Polynomial.C (-47750 / 10000) * Polynomial.X +
      Polynomial.C (20315 / 10000) * Polynomial.X ^ 2 :=
  rfl

@[simp]
theorem tunedPoly_eval (s : ℝ) :
    tunedPoly.eval s = 34445 / 10000 - (47750 / 10000) * s + (20315 / 10000) * s ^ 2 := by
  simp only [tunedPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

/-- Coefficient `(2s)! / (4^s (s!)²)` of the classical Newton--Schulz polynomial. -/
def classicalCoeff (s : ℕ) : ℝ :=
  (Nat.factorial (2 * s) : ℝ) / ((4 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2)

theorem classicalCoeff_def (s : ℕ) :
    classicalCoeff s = (Nat.factorial (2 * s) : ℝ) / ((4 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2) :=
  rfl

@[simp]
theorem classicalCoeff_zero : classicalCoeff 0 = 1 := by
  simp [classicalCoeff]

theorem classicalCoeff_pos (s : ℕ) : 0 < classicalCoeff s := by
  rw [classicalCoeff]
  have hf1 : (0 : ℝ) < Nat.factorial (2 * s) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < Nat.factorial s := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

theorem classicalCoeff_succ (s : ℕ) :
    classicalCoeff (s + 1) = ((2 * (s : ℝ) + 1) / (2 * ((s : ℝ) + 1))) * classicalCoeff s := by
  rw [classicalCoeff, classicalCoeff]
  have h2s : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  rw [h2s, Nat.factorial_succ (2 * s + 1), Nat.factorial_succ (2 * s), Nat.factorial_succ s]
  push_cast
  have hf : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  ring

/-- Classical degree-`d` Newton--Schulz polynomial `p^{(d)}(λ) = ∑_{s=0}^d a_s (1 - λ)^s`. -/
def classicalPoly (d : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (d + 1), Polynomial.C (classicalCoeff s) * (1 - Polynomial.X) ^ s

theorem classicalPoly_def (d : ℕ) :
    classicalPoly d =
      ∑ s ∈ Finset.range (d + 1), Polynomial.C (classicalCoeff s) * (1 - Polynomial.X) ^ s :=
  rfl

@[simp]
theorem classicalPoly_eval (d : ℕ) (z : ℝ) :
    (classicalPoly d).eval z = ∑ s ∈ Finset.range (d + 1), classicalCoeff s * (1 - z) ^ s := by
  rw [classicalPoly]
  refine Finset.induction_on (Finset.range (d + 1)) (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

/-- Taking `x = 1` in `κ x ≤ Φ(x) ≤ M` on `[0, 1]` implies `κ ≤ M`. -/
theorem kappa_le_M_of_nsBounds {K : ℕ} {p : Fin K → Polynomial ℝ} {κ M : ℝ}
    (hΦ : ∀ x ∈ Set.Icc (0 : ℝ) 1, κ * x ≤ nsPolyPhi K p x ∧ nsPolyPhi K p x ≤ M) :
    κ ≤ M := by
  have h1 := hΦ 1 ⟨zero_le_one, le_rfl⟩
  linarith

/-- Full-batch Muon weight trajectory `W_t` starting from `W_0`. -/
def muonTrajW (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) : ℕ → Matrix (Fin d) (Fin m) ℝ
  | 0 => W₀
  | t + 1 =>
      let Wprev := muonTrajW K p m n a x y η μ W₀ t
      let Bnext := μ • (muonTrajB K p m n a x y η μ W₀ t) + gradMatrix m n a x y Wprev
      Wprev - η • nsMap K p Bnext
where
  /-- Full-batch Muon momentum buffer trajectory `B_t` starting from `B_0 = 0`. -/
  muonTrajB (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
      (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
      (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) : ℕ → Matrix (Fin d) (Fin m) ℝ
    | 0 => 0
    | t + 1 =>
        let Wprev := muonTrajW K p m n a x y η μ W₀ t
        μ • muonTrajB K p m n a x y η μ W₀ t + gradMatrix m n a x y Wprev

@[simp]
theorem muonTrajW_zero (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    muonTrajW K p m n a x y η μ W₀ 0 = W₀ :=
  rfl

@[simp]
theorem muonTrajB_zero (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    muonTrajW.muonTrajB K p m n a x y η μ W₀ 0 = 0 :=
  rfl

theorem muonTrajB_succ (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) (t : ℕ) :
    muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1) =
      μ • muonTrajW.muonTrajB K p m n a x y η μ W₀ t +
        gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ t) :=
  rfl

theorem muonTrajW_succ (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) (t : ℕ) :
    muonTrajW K p m n a x y η μ W₀ (t + 1) =
      muonTrajW K p m n a x y η μ W₀ t -
        η • nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1)) :=
  rfl

/-- Every column of `B_t` along the Muon trajectory lies in `span {x_1, ..., x_n}`. -/
theorem colVec_muonTrajB_mem_span (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) (t : ℕ) (r : Fin m) :
    colVec (muonTrajW.muonTrajB K p m n a x y η μ W₀ t) r ∈ Submodule.span ℝ (Set.range x) := by
  induction t with
  | zero =>
      rw [muonTrajB_zero, colVec_zero]
      exact Submodule.zero_mem _
  | succ t ih =>
      rw [muonTrajB_succ, colVec_add, colVec_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih)
        (colVec_gradMatrix_mem_span m n a x y _ r)

/-- Auxiliary loop state for full-batch Muon with early stopping when `L(W) ≤ ε`. -/
def muonAlgAux (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ ε : ℝ) : ℕ → Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ →
    Matrix (Fin d) (Fin m) ℝ
  | 0, W, _ => W
  | rem + 1, W, B =>
      if loss y (netOutput m n a x W) ≤ ε then W
      else
        let G := gradMatrix m n a x y W
        let B' := μ • B + G
        let O := nsMap K p B'
        muonAlgAux K p m n a x y η μ ε rem (W - η • O) B'

/-- Full-batch Muon algorithm returning the first iterate with `L(W_t) ≤ ε` or `W_T`. -/
def muonAlg (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ) (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ ε : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) (T : ℕ) : Matrix (Fin d) (Fin m) ℝ :=
  muonAlgAux K p m n a x y η μ ε T W₀ 0

private lemma muonAlgAux_eq_of_lt_loss (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ)
    (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ ε : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    ∀ (k rem : ℕ),
      (∀ s < k, ε < loss y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))) →
      muonAlgAux K p m n a x y η μ ε (k + rem) W₀ 0 =
        muonAlgAux K p m n a x y η μ ε rem
          (muonTrajW K p m n a x y η μ W₀ k) (muonTrajW.muonTrajB K p m n a x y η μ W₀ k)
  | 0, rem, _ => by simp
  | k + 1, rem, hlt => by
      have hk_lt : ∀ s < k, ε < loss y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s)) :=
        fun s hs ↦ hlt s (Nat.lt_succ_of_lt hs)
      have heq : k + 1 + rem = k + (rem + 1) := by omega
      rw [heq, muonAlgAux_eq_of_lt_loss K p m n a x y η μ ε W₀ k (rem + 1) hk_lt]
      simp only [muonAlgAux]
      rw [ite_eq_right (not_le.mpr (hlt k (Nat.lt_succ_self k)))]
      rfl

/-- If some iterate `0 ≤ t ≤ T` achieves `L(W_t) ≤ ε`, then `Algorithm 1` returns a weight
matrix with loss at most `ε`. -/
theorem loss_muonAlg_le_of_exists_le (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ)
    (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ ε : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) (T : ℕ)
    (h : ∃ t ≤ T, loss y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ t)) ≤ ε) :
    loss y (netOutput m n a x (muonAlg K p m n a x y η μ ε W₀ T)) ≤ ε := by
  classical
  let P : ℕ → Prop := fun t ↦ loss y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ t)) ≤ ε
  have hex : ∃ t, P t := by obtain ⟨t, _, ht⟩ := h; exact ⟨t, ht⟩
  let t₀ := Nat.find hex
  have ht₀ : P t₀ := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := by
    obtain ⟨t, htT, ht⟩ := h
    exact (Nat.find_min' hex ht).trans htT
  have hprev : ∀ s < t₀, ε < loss y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s)) :=
    fun s hs ↦ lt_of_not_ge (Nat.find_min hex hs)
  have hT_split : T = t₀ + (T - t₀) := (Nat.add_sub_of_le ht₀_le).symm
  rw [muonAlg, hT_split, muonAlgAux_eq_of_lt_loss K p m n a x y η μ ε W₀ t₀ (T - t₀) hprev]
  cases hrem : T - t₀ with
  | zero => simpa [muonAlgAux] using ht₀
  | succ rem =>
      simp only [muonAlgAux]
      rw [ite_eq_left ht₀]
      exact ht₀

/-- Initial residual bound `R_0 = √(3 (‖y‖_2² + n α² / 2) / δ)`. -/
def initResidualBound (n : ℕ) (yNormSq α δ : ℝ) : ℝ :=
  √(3 * (yNormSq + (n : ℝ) * α ^ 2 / 2) / δ)

theorem initResidualBound_def (n : ℕ) (yNormSq α δ : ℝ) :
    initResidualBound n yNormSq α δ = √(3 * (yNormSq + (n : ℝ) * α ^ 2 / 2) / δ) :=
  rfl

theorem initResidualBound_nonneg (n : ℕ) (yNormSq α δ : ℝ) :
    0 ≤ initResidualBound n yNormSq α δ :=
  Real.sqrt_nonneg _

theorem initResidualBound_sq (n : ℕ) {yNormSq α δ : ℝ} (hy : 0 ≤ yNormSq) (hδ : 0 < δ) :
    initResidualBound n yNormSq α δ ^ 2 = 3 * (yNormSq + (n : ℝ) * α ^ 2 / 2) / δ := by
  rw [initResidualBound]
  exact Real.sq_sqrt (by positivity)

theorem initResidualBound_pos {n : ℕ} (hn : 0 < n) {yNormSq α δ : ℝ}
    (hy : 0 ≤ yNormSq) (hα : 0 < α) (hδ : 0 < δ) :
    0 < initResidualBound n yNormSq α δ := by
  rw [initResidualBound]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact Real.sqrt_pos.mpr (by positivity)

/-- Sufficient width threshold `5 · 10^{12} (M/κ)^8 (n^4 / (λ_0^4 δ^3)) (n + ‖y‖_2² / α²)`. -/
def widthThreshold (n : ℕ) (yNormSq α δ lam0 κ M : ℝ) : ℝ :=
  5 * (10 : ℝ) ^ 12 * (M / κ) ^ 8 * ((n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3)) *
    ((n : ℝ) + yNormSq / α ^ 2)

theorem widthThreshold_def (n : ℕ) (yNormSq α δ lam0 κ M : ℝ) :
    widthThreshold n yNormSq α δ lam0 κ M =
      5 * (10 : ℝ) ^ 12 * (M / κ) ^ 8 * ((n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3)) *
        ((n : ℝ) + yNormSq / α ^ 2) :=
  rfl

/-- Prescribed learning rate `η = (1 - μ) κ √(λ_0 ε) / (8 M² n α)`. -/
def stepSize (n : ℕ) (α lam0 κ M ε μ : ℝ) : ℝ :=
  (1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α))

theorem stepSize_def (n : ℕ) (α lam0 κ M ε μ : ℝ) :
    stepSize n α lam0 κ M ε μ =
      (1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α)) :=
  rfl

theorem stepSize_pos {n : ℕ} (hn : 0 < n) {α lam0 κ M ε μ : ℝ}
    (hα : 0 < α) (hlam0 : 0 < lam0) (hκ : 0 < κ) (hM : 0 < M) (hε : 0 < ε) (hμ : μ < 1) :
    0 < stepSize n α lam0 κ M ε μ := by
  rw [stepSize]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ
  positivity

/-- Prescribed iteration budget `T = ⌈128 M² n R_0 / ((1 - μ) κ² λ_0 √ε)⌉₊`. -/
def iterBudget (n : ℕ) (R₀ lam0 κ M ε μ : ℝ) : ℕ :=
  ⌈(128 * M ^ 2 * (n : ℝ) * R₀) / ((1 - μ) * κ ^ 2 * lam0 * √ε)⌉₊

theorem iterBudget_def (n : ℕ) (R₀ lam0 κ M ε μ : ℝ) :
    iterBudget n R₀ lam0 κ M ε μ =
      ⌈(128 * M ^ 2 * (n : ℝ) * R₀) / ((1 - μ) * κ ^ 2 * lam0 * √ε)⌉₊ :=
  rfl

/-- Radius `(18 M √n R_0) / (κ α √λ_0)` of the stability ball `𝔹` around `W_0`. -/
def ballRadius (n : ℕ) (R₀ α lam0 κ M : ℝ) : ℝ :=
  (18 * M * √(n : ℝ) * R₀) / (κ * α * √lam0)

theorem ballRadius_def (n : ℕ) (R₀ α lam0 κ M : ℝ) :
    ballRadius n R₀ α lam0 κ M = (18 * M * √(n : ℝ) * R₀) / (κ * α * √lam0) :=
  rfl

theorem ballRadius_nonneg (n : ℕ) {R₀ α lam0 κ M : ℝ}
    (hR₀ : 0 ≤ R₀) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    0 ≤ ballRadius n R₀ α lam0 κ M := by
  rw [ballRadius]
  positivity

/-- Stability ball `𝔹 := {W : ‖W - W_0‖_F ≤ (18 M √n R_0) / (κ α √λ_0)}`. -/
def stabilityBall (n : ℕ) (R₀ α lam0 κ M : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    Set (Matrix (Fin d) (Fin m) ℝ) :=
  {W | frobNorm (W - W₀) ≤ ballRadius n R₀ α lam0 κ M}

@[simp]
theorem mem_stabilityBall_iff (n : ℕ) (R₀ α lam0 κ M : ℝ)
    (W₀ W : Matrix (Fin d) (Fin m) ℝ) :
    W ∈ stabilityBall n R₀ α lam0 κ M W₀ ↔ frobNorm (W - W₀) ≤ ballRadius n R₀ α lam0 κ M :=
  Iff.rfl

theorem mem_stabilityBall_self (n : ℕ) {R₀ α lam0 κ M : ℝ}
    (hR₀ : 0 ≤ R₀) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    W₀ ∈ stabilityBall n R₀ α lam0 κ M W₀ := by
  simp only [stabilityBall, Set.mem_ofPred_eq, sub_self, frobNorm_zero]
  exact ballRadius_nonneg n hR₀ hα hκ hM

/-- Event `ℰ_1`: initial residual norm satisfies `‖e_0‖_2 ≤ R_0`. -/
def goodEvent1 (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (R₀ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ‖residual y (netOutput m n a x W₀)‖ ≤ R₀

theorem goodEvent1_def (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (R₀ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    goodEvent1 m n a x y R₀ W₀ ↔ ‖residual y (netOutput m n a x W₀)‖ ≤ R₀ :=
  Iff.rfl

/-- Event `ℰ_2`: initial NTK spectral deviation satisfies `‖H(W_0) - α² H^∞‖_2 ≤ α² λ_0 / 4`. -/
def goodEvent2 (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α lam0 : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  opNorm (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x) ≤ α ^ 2 * lam0 / 4

theorem goodEvent2_def (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α lam0 : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    goodEvent2 m n a x α lam0 W₀ ↔
      opNorm (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x) ≤ α ^ 2 * lam0 / 4 :=
  Iff.rfl

/-- Event `ℰ_3`: fraction of neuron-input pairs near activation boundary is at most
`κ² λ_0 / (648 M²)`. -/
def goodEvent3 (m n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (δ lam0 κ M : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  (1 / (m : ℝ)) * ∑ i : Fin n, ∑ r : Fin m,
    (if |⟪colVec W₀ r, x i⟫_ℝ| ≤ δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ)) then (1 : ℝ) else 0) ≤
    κ ^ 2 * lam0 / (648 * M ^ 2)

theorem goodEvent3_def (m n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (δ lam0 κ M : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    goodEvent3 m n x δ lam0 κ M W₀ ↔
      (1 / (m : ℝ)) * ∑ i : Fin n, ∑ r : Fin m,
        (if |⟪colVec W₀ r, x i⟫_ℝ| ≤ δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ))
          then (1 : ℝ) else 0) ≤
        κ ^ 2 * lam0 / (648 * M ^ 2) :=
  Iff.rfl

/-- Combined good initialization event `ℰ := ℰ_1 ∩ ℰ_2 ∩ ℰ_3`. -/
def goodEvent (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (R₀ α δ lam0 κ M : ℝ)
    (W₀ : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  goodEvent1 m n a x y R₀ W₀ ∧ goodEvent2 m n a x α lam0 W₀ ∧ goodEvent3 m n x δ lam0 κ M W₀

theorem goodEvent_def (m n : ℕ) (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (R₀ α δ lam0 κ M : ℝ)
    (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    goodEvent m n a x y R₀ α δ lam0 κ M W₀ ↔
      goodEvent1 m n a x y R₀ W₀ ∧ goodEvent2 m n a x α lam0 W₀ ∧
        goodEvent3 m n x δ lam0 κ M W₀ :=
  Iff.rfl

end NewtonSchulzAndMuon

end Papers.arxiv_2610_03306
