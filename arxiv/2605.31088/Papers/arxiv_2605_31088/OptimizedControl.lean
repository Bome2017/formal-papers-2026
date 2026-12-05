module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_31088.DiffeoBounds
public import Papers.arxiv_2605_31088.OBABOScheme
public import Papers.arxiv_2605_31088.Preliminaries

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Minimum-Energy Control and Explicit Optimized Trajectory for the OBABO Scheme

Formalization of the discrete linear-quadratic minimum-energy control problem and Appendix B
(explicit $n$-step OBABO mean and covariance matrices, monotonicity of $\alpha_k$ and $\beta_k$,
control-energy identities, and closed-form position trajectory) of `arXiv:2605.31088` (*On
couplings for kinetic Langevin diffusions* by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven) under
standard Lean axioms.

## Main declarations

* `linearControlGramian`, `linearControlInput`, `linearControlTrajectory`: general discrete-time
  controllability Gramian, minimum-energy control sequence, terminal coalescence, and quadratic
  optimality over all admissible controls.
* `obaboMeanB`, `obaboMeanC`, `obaboA_pow`, `obaboSigmaXX`, `obaboSigmaXV`, `obaboSigmaVV`,
  `obaboCovMatrix`, `obaboCovMatrix_eq_blockMatrix`: closed-form $n$-step force-free OBABO mean
  and covariance block matrices (Appendix B.1).
* `obaboAlpha`, `obaboBeta`, `monotone_obaboAlpha`, `monotone_obaboBeta`,
  `posDef_obaboCovMatrix`: auxiliary sequences $\alpha_k, \beta_k$, their monotonicity (Lemma B.1),
  and positive definiteness of $\Sigma_{h, n}$.
* `obaboControlE`, `optimizedTrajectory`, `optimizedTrajectory_last`,
  `sum_norm_sq_obaboControlE_le_of_admissible`, `posPart_optimizedTrajectory_eq`,
  `sum_norm_sq_obaboControlE_eq_inner`, `sum_norm_sq_obaboControlE_eq_norm_sq_inv_sqrt`: OBABO
  minimum-energy control $E_k$, optimized difference trajectory $y_k$, terminal coalescence
  $y_n = 0$, minimum-energy optimality, explicit position formula, and control-energy identities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2605_31088

/-! ### 1. General Discrete-Time Minimum-Energy Linear Control -/

section LinearControl

/-- Finite-horizon controllability Gramian
$\Sigma_n = \sum_{k=0}^{n-1} A^k B B^\top (A^\top)^k$ for the discrete linear system
$y_{k+1} = A y_k - B E_{k+1}$. -/
def linearControlGramian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range n, A ^ k * B * B.transpose * (A.transpose) ^ k

theorem linearControlGramian_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ) :
    linearControlGramian A B n =
      ∑ k ∈ Finset.range n, A ^ k * B * B.transpose * (A.transpose) ^ k := by rfl

@[simp] theorem linearControlGramian_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    linearControlGramian A B 0 = 0 := by
  simp [linearControlGramian_def]

theorem linearControlGramian_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ) :
    linearControlGramian A B (n + 1) =
      linearControlGramian A B n + A ^ n * B * B.transpose * (A.transpose) ^ n := by
  simp [linearControlGramian_def, Finset.sum_range_succ]

theorem linearControlGramian_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ) :
    (linearControlGramian A B n).transpose = linearControlGramian A B n := by
  rw [linearControlGramian_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.transpose_pow,
    Matrix.mul_assoc]

theorem posSemidef_linearControlGramian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ) :
    (linearControlGramian A B n).PosSemidef := by
  induction n with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ m ih =>
    rw [linearControlGramian_succ]
    refine ih.add ?_
    let M : Matrix ι κ ℝ := A ^ m * B
    have hM : A ^ m * B * B.transpose * (A.transpose) ^ m = M * M.conjTranspose := by
      simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        ← Matrix.transpose_pow, Matrix.mul_assoc]
    rw [hM]
    exact Matrix.posSemidef_self_mul_conjTranspose M

/-- Minimum-energy control sequence $E_k = B^\top (A^\top)^{n-1-k} \Sigma_n^{-1} A^n \Delta z$
indexed over $k \in \{0, \dots, n - 1\}$ (`Fin n`, corresponding to 1-indexed steps
$1, \dots, n$). -/
def linearControlInput {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (k : Fin n) : EuclideanSpace ℝ κ :=
  (B.transpose * (A.transpose) ^ (n - 1 - k.1) *
    (linearControlGramian A B n)⁻¹ * A ^ n).toEuclideanLin Δz

theorem linearControlInput_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (k : Fin n) :
    linearControlInput A B n Δz k =
      (B.transpose * (A.transpose) ^ (n - 1 - k.1) *
        (linearControlGramian A B n)⁻¹ * A ^ n).toEuclideanLin Δz := by rfl

/-- Controlled difference trajectory $y_0 = \Delta z$, $y_{k+1} = A y_k - B E_k$ for an arbitrary
control sequence $E : \mathrm{Fin}\, n \to \mathbb{R}^\kappa$. -/
def linearControlledTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (E : Fin n → EuclideanSpace ℝ κ) :
    Fin (n + 1) → EuclideanSpace ℝ ι :=
  Fin.induction Δz (fun k yk ↦ A.toEuclideanLin yk - B.toEuclideanLin (E k))

@[simp] theorem linearControlledTrajectory_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (E : Fin n → EuclideanSpace ℝ κ) :
    linearControlledTrajectory A B n Δz E 0 = Δz := by
  exact Fin.induction_zero _ _

@[simp] theorem linearControlledTrajectory_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (E : Fin n → EuclideanSpace ℝ κ) (k : Fin n) :
    linearControlledTrajectory A B n Δz E k.succ =
      A.toEuclideanLin (linearControlledTrajectory A B n Δz E k.castSucc) -
        B.toEuclideanLin (E k) := by
  exact Fin.induction_succ _ _ k

private lemma toEuclideanLin_mul_apply {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M : Matrix ι₁ ι₂ ℝ) (N : Matrix ι₂ ι₃ ℝ) (v : EuclideanSpace ℝ ι₃) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i
  change ((M * N).mulVec v.ofLp) i = (M.mulVec (N.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  ext i; change ((1 : Matrix ι ι ℝ).mulVec v.ofLp) i = v.ofLp i; rw [Matrix.one_mulVec]

private lemma sum_toEuclideanLin_apply {α ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (s : Finset α) (f : α → Matrix ι₁ ι₂ ℝ) (v : EuclideanSpace ℝ ι₂) :
    (∑ a ∈ s, f a).toEuclideanLin v = ∑ a ∈ s, (f a).toEuclideanLin v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    simp [Matrix.toLpLin_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext i
    change (((f a + ∑ x ∈ s, f x).mulVec v.ofLp) i) =
      ((f a).mulVec v.ofLp) i + ((∑ x ∈ s, f x).mulVec v.ofLp) i
    rw [Matrix.add_mulVec, Pi.add_apply]

/-- Variation-of-constants formula for `linearControlledTrajectory` at step `m : Fin (n + 1)`. -/
theorem linearControlledTrajectory_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (E : Fin n → EuclideanSpace ℝ κ) (m : Fin (n + 1)) :
    linearControlledTrajectory A B n Δz E m =
      (A ^ m.1).toEuclideanLin Δz -
        ∑ j : Fin m.1,
          (A ^ (m.1 - 1 - j.1) * B).toEuclideanLin
            (E ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp m.2)⟩) := by
  refine Fin.induction ?_ ?_ m
  · change linearControlledTrajectory A B n Δz E 0 =
      (A ^ 0).toEuclideanLin Δz -
        ∑ j : Fin 0,
          (A ^ (0 - 1 - j.1) * B).toEuclideanLin
            (E ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.zero_le n)⟩)
    rw [linearControlledTrajectory_zero, pow_zero, toEuclideanLin_one_apply]
    simp
  · intro k ih
    rw [linearControlledTrajectory_succ, ih, map_sub, ← toEuclideanLin_mul_apply, ← pow_succ']
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mul]
    have hsum :
        A.toEuclideanLin
          (∑ j : Fin k.1,
            (A ^ (k.1 - 1 - j.1) * B).toEuclideanLin
              (E ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt k.2)⟩)) =
          ∑ j : Fin k.1,
            (A ^ (k.1 - j.1) * B).toEuclideanLin
              (E ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt k.2)⟩) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : k.1 - j.1 = (k.1 - 1 - j.1) + 1 := by omega
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← pow_succ', hexp]
    rw [hsum]
    abel

/-- Minimum-energy controlled trajectory obtained by driving `linearControlledTrajectory` with
`linearControlInput`. -/
def linearControlTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) : Fin (n + 1) → EuclideanSpace ℝ ι :=
  linearControlledTrajectory A B n Δz (linearControlInput A B n Δz)

theorem linearControlTrajectory_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) :
    linearControlTrajectory A B n Δz =
      linearControlledTrajectory A B n Δz (linearControlInput A B n Δz) := by rfl

@[simp] theorem linearControlTrajectory_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) :
    linearControlTrajectory A B n Δz 0 = Δz :=
  linearControlledTrajectory_zero A B n Δz _

@[simp] theorem linearControlTrajectory_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ)
    (Δz : EuclideanSpace ℝ ι) (k : Fin n) :
    linearControlTrajectory A B n Δz k.succ =
      A.toEuclideanLin (linearControlTrajectory A B n Δz k.castSucc) -
        B.toEuclideanLin (linearControlInput A B n Δz k) :=
  linearControlledTrajectory_succ A B n Δz _ k

private lemma sum_fin_rev_gramian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (n : ℕ) :
    (∑ j : Fin n, A ^ (n - 1 - j.1) * B * B.transpose * (A.transpose) ^ (n - 1 - j.1)) =
      linearControlGramian A B n := by
  rw [linearControlGramian_def, ← Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp Fin.revPerm fun k : Fin n ↦ A ^ k.1 * B * B.transpose * (A.transpose) ^ k.1)
  have hrev : n - 1 - j.1 = (Fin.revPerm j).1 := by
    change n - 1 - j.1 = n - (j.1 + 1); omega
  rw [hrev]

/-- Terminal coalescence $y_n = 0$ whenever the controllability Gramian $\Sigma_n$ has invertible
determinant. -/
theorem linearControlTrajectory_last {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {n : ℕ}
    (hdet : IsUnit (linearControlGramian A B n).det) (Δz : EuclideanSpace ℝ ι) :
    linearControlTrajectory A B n Δz (Fin.last n) = 0 := by
  rw [linearControlTrajectory_def, linearControlledTrajectory_eq]
  simp only [Fin.val_last]
  set w : EuclideanSpace ℝ ι := ((linearControlGramian A B n)⁻¹ * A ^ n).toEuclideanLin Δz
  have hsum :
      (∑ j : Fin n,
          (A ^ (n - 1 - j.1) * B).toEuclideanLin
            (linearControlInput A B n Δz ⟨j.1, j.2⟩)) =
        (linearControlGramian A B n).toEuclideanLin w := by
    rw [← sum_fin_rev_gramian A B n, sum_toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.eta, linearControlInput_def, w]
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    simp only [Matrix.mul_assoc]
  rw [hsum, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- Quadratic-form identity $\sum_{k=0}^{n-1} \|E_k\|^2 = \langle A^n \Delta z, \Sigma_n^{-1}
A^n \Delta z \rangle$ when $\Sigma_n$ has invertible determinant (`\eqref{eq: identity for E_k^2}`).
-/
theorem sum_norm_sq_linearControlInput_eq_inner {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {n : ℕ}
    (hdet : IsUnit (linearControlGramian A B n).det) (Δz : EuclideanSpace ℝ ι) :
    ∑ k : Fin n, ‖linearControlInput A B n Δz k‖ ^ 2 =
      ⟪(A ^ n).toEuclideanLin Δz,
        (linearControlGramian A B n)⁻¹.toEuclideanLin ((A ^ n).toEuclideanLin Δz)⟫ := by
  classical
  set gram := linearControlGramian A B n
  set u : EuclideanSpace ℝ ι := gram⁻¹.toEuclideanLin ((A ^ n).toEuclideanLin Δz)
  have hterm : ∀ k : Fin n,
      ‖linearControlInput A B n Δz k‖ ^ 2 =
        ⟪u, (A ^ (n - 1 - k.1) * B * B.transpose *
          (A.transpose) ^ (n - 1 - k.1)).toEuclideanLin u⟫ :=
    fun k ↦ by
      let M : Matrix κ ι ℝ := B.transpose * (A.transpose) ^ (n - 1 - k.1)
      have hk : linearControlInput A B n Δz k = M.toEuclideanLin u := by
        rw [linearControlInput_def]
        change (M * gram⁻¹ * A ^ n).toEuclideanLin Δz = M.toEuclideanLin u
        rw [Matrix.mul_assoc M, toEuclideanLin_mul_apply M, toEuclideanLin_mul_apply gram⁻¹]
      rw [hk, ← real_inner_self_eq_norm_sq]
      have hadj : ⟪M.toEuclideanLin u, M.toEuclideanLin u⟫ =
          ⟪u, (M.conjTranspose * M).toEuclideanLin u⟫ := by
        rw [toEuclideanLin_mul_apply M.conjTranspose,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [hadj]
      congr 2
      simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.transpose_pow, Matrix.mul_assoc]
  simp_rw [hterm, ← inner_sum]
  have hsum :
      ∑ k : Fin n,
          (A ^ (n - 1 - k.1) * B * B.transpose *
            (A.transpose) ^ (n - 1 - k.1)).toEuclideanLin u =
        gram.toEuclideanLin u := by
    rw [← sum_toEuclideanLin_apply, sum_fin_rev_gramian]
  rw [hsum]
  have hgu : gram.toEuclideanLin u = (A ^ n).toEuclideanLin Δz := by
    dsimp only [u]
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hdet, toEuclideanLin_one_apply]
  rw [hgu, real_inner_comm]

/-- Matrix-square-root norm identity
$\sum_{k=0}^{n-1} \|E_k\|^2 = \|\Sigma_n^{-1/2} A^n \Delta z\|^2$ for positive-definite
controllability Gramian $\Sigma_n$ (`\eqref{eq: identity for E_k^2}`). -/
theorem sum_norm_sq_linearControlInput_eq_norm_sq_inv_sqrt {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {n : ℕ}
    (hpos : (linearControlGramian A B n).PosDef) (Δz : EuclideanSpace ℝ ι) :
    ∑ k : Fin n, ‖linearControlInput A B n Δz k‖ ^ 2 =
      ‖((CFC.sqrt (linearControlGramian A B n))⁻¹ * A ^ n).toEuclideanLin Δz‖ ^ 2 := by
  rw [sum_norm_sq_linearControlInput_eq_inner hpos.det_pos.ne'.isUnit Δz]
  set gram := linearControlGramian A B n
  have hR : (CFC.sqrt gram).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg gram)
  have hRR : CFC.sqrt gram * CFC.sqrt gram = gram :=
    CFC.sqrt_mul_sqrt_self gram hpos.posSemidef.nonneg
  have hconj : (CFC.sqrt gram)⁻¹.conjTranspose * (CFC.sqrt gram)⁻¹ = gram⁻¹ := by
    rw [hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  set v := (A ^ n).toEuclideanLin Δz
  rw [toEuclideanLin_mul_apply, ← real_inner_self_eq_norm_sq]
  have hadj : ⟪(CFC.sqrt gram)⁻¹.toEuclideanLin v, (CFC.sqrt gram)⁻¹.toEuclideanLin v⟫ =
      ⟪v, ((CFC.sqrt gram)⁻¹.conjTranspose * (CFC.sqrt gram)⁻¹).toEuclideanLin v⟫ := by
    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right]
  rw [hadj, hconj]

/-- Exact orthogonal-projection energy decomposition and minimum-energy optimality: for every
admissible control sequence $E$ driving $y_0 = \Delta z$ to $y_n = 0$,
$\sum_k \|E_k\|^2 = \sum_k \|E^*_k\|^2 + \sum_k \|E_k - E^*_k\|^2 \ge \sum_k \|E^*_k\|^2$. -/
theorem sum_norm_sq_linearControlInput_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {n : ℕ}
    (hdet : IsUnit (linearControlGramian A B n).det) (Δz : EuclideanSpace ℝ ι)
    {E : Fin n → EuclideanSpace ℝ κ}
    (hEn : linearControlledTrajectory A B n Δz E (Fin.last n) = 0) :
    ∑ k : Fin n, ‖linearControlInput A B n Δz k‖ ^ 2 +
        ∑ k : Fin n, ‖E k - linearControlInput A B n Δz k‖ ^ 2 =
      ∑ k : Fin n, ‖E k‖ ^ 2 ∧
      ∑ k : Fin n, ‖linearControlInput A B n Δz k‖ ^ 2 ≤ ∑ k : Fin n, ‖E k‖ ^ 2 := by
  set E_opt := linearControlInput A B n Δz
  have hopt_n : linearControlledTrajectory A B n Δz E_opt (Fin.last n) = 0 :=
    linearControlTrajectory_last hdet Δz
  rw [linearControlledTrajectory_eq] at hEn hopt_n
  simp only [Fin.val_last, Fin.eta] at hEn hopt_n
  have hsum_eq :
      ∑ k : Fin n, (A ^ (n - 1 - k.1) * B).toEuclideanLin (E k - E_opt k) = 0 := by
    simp_rw [map_sub, Finset.sum_sub_distrib]
    have h1 := sub_eq_zero.mp hEn
    have h2 := sub_eq_zero.mp hopt_n
    rw [← h1, ← h2, sub_self]
  set u : EuclideanSpace ℝ ι := ((linearControlGramian A B n)⁻¹ * A ^ n).toEuclideanLin Δz
  have horth : ∑ k : Fin n, ⟪E_opt k, E k - E_opt k⟫ = 0 := by
    have hterm : ∀ k : Fin n,
        ⟪E_opt k, E k - E_opt k⟫ =
          ⟪u, (A ^ (n - 1 - k.1) * B).toEuclideanLin (E k - E_opt k)⟫ :=
      fun k ↦ by
        set M : Matrix ι κ ℝ := A ^ (n - 1 - k.1) * B
        have hMt : M.conjTranspose = B.transpose * (A.transpose) ^ (n - 1 - k.1) := by
          simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            ← Matrix.transpose_pow]
        have hk : E_opt k = M.conjTranspose.toEuclideanLin u := by
          rw [hMt]
          dsimp only [E_opt, u]
          rw [linearControlInput_def,
            Matrix.mul_assoc (B.transpose * (A.transpose) ^ (n - 1 - k.1)),
            toEuclideanLin_mul_apply (B.transpose * (A.transpose) ^ (n - 1 - k.1))]
        rw [hk, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp_rw [hterm, ← inner_sum, hsum_eq, inner_zero_right]
  have hpyth :
      ∑ k : Fin n, ‖E k‖ ^ 2 =
        ∑ k : Fin n, ‖E_opt k‖ ^ 2 + ∑ k : Fin n, ‖E k - E_opt k‖ ^ 2 := by
    have hpt : ∀ k : Fin n,
        ‖E k‖ ^ 2 = ‖E_opt k‖ ^ 2 + 2 * ⟪E_opt k, E k - E_opt k⟫ + ‖E k - E_opt k‖ ^ 2 :=
      fun k ↦ by
        conv_lhs => rw [show E k = E_opt k + (E k - E_opt k) by abel]
        rw [norm_add_sq_real]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  exact ⟨hpyth.symm, by
    rw [hpyth]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)⟩

end LinearControl

/-! ### 2. Force-Free OBABO Mean and Covariance Matrices (Appendix B.1) -/

section OBABOMeanAndCov

/-- Off-diagonal scalar block entry
$b_n = \frac{h e^{-\gamma h / 2}}{1 - e^{-\gamma h}}(1 - e^{-\gamma h n})$ of $A_h^n$
(`\eqref{eq: OBABO n step mean}`). -/
def obaboMeanB (γ h : ℝ) (n : ℕ) : ℝ :=
  (h * Real.exp (-γ * h / 2) / (1 - Real.exp (-γ * h))) * (1 - Real.exp (-γ * h) ^ n)

/-- Velocity-velocity scalar block entry $c_n = e^{-\gamma h n}$ of $A_h^n$
(`\eqref{eq: OBABO n step mean}`). -/
def obaboMeanC (γ h : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-γ * h) ^ n

theorem obaboMeanB_def (γ h : ℝ) (n : ℕ) :
    obaboMeanB γ h n =
      (h * Real.exp (-γ * h / 2) / (1 - Real.exp (-γ * h))) *
        (1 - Real.exp (-γ * h) ^ n) := by rfl

theorem obaboMeanC_def (γ h : ℝ) (n : ℕ) :
    obaboMeanC γ h n = Real.exp (-γ * h) ^ n := by rfl

@[simp] theorem obaboMeanB_zero (γ h : ℝ) : obaboMeanB γ h 0 = 0 := by
  simp [obaboMeanB_def]

@[simp] theorem obaboMeanC_zero (γ h : ℝ) : obaboMeanC γ h 0 = 1 := by
  simp [obaboMeanC_def]

theorem obaboMeanC_eq_exp (γ h : ℝ) (n : ℕ) :
    obaboMeanC γ h n = Real.exp (-γ * h * (n : ℝ)) := by
  rw [obaboMeanC_def, ← Real.exp_nat_mul]; ring_nf

private lemma one_sub_exp_pos {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    0 < 1 - Real.exp (-γ * h) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

private lemma exp_half_sq (γ h : ℝ) :
    Real.exp (-γ * h / 2) ^ 2 = Real.exp (-γ * h) := by
  rw [sq, ← Real.exp_add]; ring_nf

private lemma smul_one_mul_smul_one {d : ℕ} (a b : ℝ) :
    (a • (1 : Matrix (Fin d) (Fin d) ℝ)) * (b • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (a * b) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [smul_mul_smul, mul_one]

/-- Closed-form $n$-step force-free OBABO mean matrix
$A_h^n = \begin{pmatrix} I_d & b_n I_d \\ 0 & c_n I_d \end{pmatrix}$ for $\gamma, h > 0$
(`\eqref{eq: OBABO n step mean}`). -/
theorem obaboA_pow {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    (obaboA d γ h) ^ n =
      blockMatrix (1 : Matrix (Fin d) (Fin d) ℝ) (obaboMeanB γ h n • 1)
        0 (obaboMeanC γ h n • 1) := by
  have h1m : 1 - Real.exp (-γ * h) ≠ 0 := (one_sub_exp_pos hγ hh).ne'
  induction n with
  | zero =>
    simp [obaboMeanB_zero, obaboMeanC_zero, blockMatrix_one]
  | succ m ih =>
    rw [pow_succ, ih, obaboA_def, blockMatrix_mul]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      smul_one_mul_smul_one, ← add_smul]
    have hb : h * Real.exp (-γ * h / 2) + obaboMeanB γ h m * Real.exp (-γ * h) =
        obaboMeanB γ h (m + 1) := by
      rw [obaboMeanB_def, obaboMeanB_def, pow_succ]
      set η := Real.exp (-γ * h)
      set η_half := Real.exp (-γ * h / 2)
      have h1m' : 1 - η ≠ 0 := h1m
      field_simp [h1m']; ring
    have hc : obaboMeanC γ h m * Real.exp (-γ * h) = obaboMeanC γ h (m + 1) := by
      rw [obaboMeanC_def, obaboMeanC_def, pow_succ]
    rw [hb, hc]

/-- Force-free $n$-step OBABO covariance / controllability Gramian
$\Sigma_{h, n} = \sum_{k=0}^{n-1} A_h^k L_h L_h^\top (A_h^\top)^k$
(`\eqref{eq: OBABO n step covariance}`). -/
def obaboCovMatrix (d : ℕ) (γ h : ℝ) (n : ℕ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  linearControlGramian (obaboA d γ h) (obaboL d γ h) n

theorem obaboCovMatrix_def (d : ℕ) (γ h : ℝ) (n : ℕ) :
    obaboCovMatrix d γ h n =
      ∑ k ∈ Finset.range n,
        (obaboA d γ h) ^ k * obaboL d γ h * (obaboL d γ h).transpose *
          ((obaboA d γ h).transpose) ^ k := by rfl

@[simp] theorem obaboCovMatrix_zero (d : ℕ) (γ h : ℝ) :
    obaboCovMatrix d γ h 0 = 0 :=
  linearControlGramian_zero _ _

/-- Position-position scalar entry $\sigma^{xx}_n$ of $\Sigma_{h, n}$. -/
def obaboSigmaXX (γ h : ℝ) (n : ℕ) : ℝ :=
  let η := Real.exp (-γ * h)
  (h ^ 2 / (1 - η) ^ 2) *
    ((1 - η ^ 2) * (n : ℝ) - 4 * η * (1 - η ^ n) + η * (1 - η ^ (2 * n)))

/-- Position-velocity scalar entry $\sigma^{xv}_n$ of $\Sigma_{h, n}$. -/
def obaboSigmaXV (γ h : ℝ) (n : ℕ) : ℝ :=
  let η := Real.exp (-γ * h)
  (h * Real.exp (-γ * h / 2) / (1 - η)) * (1 - η ^ n) ^ 2

/-- Velocity-velocity scalar entry $\sigma^{vv}_n = 1 - e^{-2\gamma h n}$ of $\Sigma_{h, n}$. -/
def obaboSigmaVV (γ h : ℝ) (n : ℕ) : ℝ :=
  1 - Real.exp (-γ * h) ^ (2 * n)

theorem obaboSigmaXX_def (γ h : ℝ) (n : ℕ) :
    obaboSigmaXX γ h n =
      (h ^ 2 / (1 - Real.exp (-γ * h)) ^ 2) *
        ((1 - Real.exp (-γ * h) ^ 2) * (n : ℝ) -
          4 * Real.exp (-γ * h) * (1 - Real.exp (-γ * h) ^ n) +
          Real.exp (-γ * h) * (1 - Real.exp (-γ * h) ^ (2 * n))) := by rfl

theorem obaboSigmaXV_def (γ h : ℝ) (n : ℕ) :
    obaboSigmaXV γ h n =
      (h * Real.exp (-γ * h / 2) / (1 - Real.exp (-γ * h))) *
        (1 - Real.exp (-γ * h) ^ n) ^ 2 := by rfl

theorem obaboSigmaVV_def (γ h : ℝ) (n : ℕ) :
    obaboSigmaVV γ h n = 1 - Real.exp (-γ * h) ^ (2 * n) := by rfl

@[simp] theorem obaboSigmaXX_zero (γ h : ℝ) : obaboSigmaXX γ h 0 = 0 := by
  simp [obaboSigmaXX_def]

@[simp] theorem obaboSigmaXV_zero (γ h : ℝ) : obaboSigmaXV γ h 0 = 0 := by
  simp [obaboSigmaXV_def]

@[simp] theorem obaboSigmaVV_zero (γ h : ℝ) : obaboSigmaVV γ h 0 = 0 := by
  simp [obaboSigmaVV_def]

/-- Closed-form $2 \times 2$ scalar block-matrix representation of $\Sigma_{h, n}$ for
$\gamma, h > 0$ (`\eqref{eq: OBABO n step covariance}`). -/
theorem obaboCovMatrix_eq_blockMatrix {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    obaboCovMatrix d γ h n =
      blockMatrix (obaboSigmaXX γ h n • (1 : Matrix (Fin d) (Fin d) ℝ))
        (obaboSigmaXV γ h n • 1) (obaboSigmaXV γ h n • 1) (obaboSigmaVV γ h n • 1) := by
  have h1m_pos : 0 < 1 - Real.exp (-γ * h) := one_sub_exp_pos hγ hh
  have hsq_sqrt : √(1 - Real.exp (-γ * h)) * √(1 - Real.exp (-γ * h)) =
      1 - Real.exp (-γ * h) := Real.mul_self_sqrt h1m_pos.le
  have hhalf : Real.exp (-γ * h / 2) * Real.exp (-γ * h / 2) = Real.exp (-γ * h) := by
    rw [← sq, exp_half_sq]
  have hLLt : obaboL d γ h * (obaboL d γ h).transpose =
      blockMatrix (((1 - Real.exp (-γ * h)) * h ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (((1 - Real.exp (-γ * h)) * h * Real.exp (-γ * h / 2)) • 1)
        (((1 - Real.exp (-γ * h)) * h * Real.exp (-γ * h / 2)) • 1)
        (((1 - Real.exp (-γ * h)) * (1 + Real.exp (-γ * h))) • 1) := by
    rw [obaboL_def, blockMatrix_transpose, blockMatrix_mul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_one_mul_smul_one, ← add_smul]
    set η := Real.exp (-γ * h)
    set η_half := Real.exp (-γ * h / 2)
    have he1 : √(1 - η) * h * (√(1 - η) * h) = (1 - η) * h ^ 2 := by
      calc √(1 - η) * h * (√(1 - η) * h) = (√(1 - η) * √(1 - η)) * h ^ 2 := by ring
        _ = (1 - η) * h ^ 2 := by rw [hsq_sqrt]
    have he2 : √(1 - η) * h * (√(1 - η) * η_half) = (1 - η) * h * η_half := by
      calc √(1 - η) * h * (√(1 - η) * η_half) = (√(1 - η) * √(1 - η)) * h * η_half := by ring
        _ = (1 - η) * h * η_half := by rw [hsq_sqrt]
    have he3 : √(1 - η) * η_half * (√(1 - η) * h) = (1 - η) * h * η_half := by
      calc √(1 - η) * η_half * (√(1 - η) * h) = (√(1 - η) * √(1 - η)) * h * η_half := by ring
        _ = (1 - η) * h * η_half := by rw [hsq_sqrt]
    have he4 : √(1 - η) * η_half * (√(1 - η) * η_half) + √(1 - η) * √(1 - η) =
        (1 - η) * (1 + η) := by
      calc √(1 - η) * η_half * (√(1 - η) * η_half) + √(1 - η) * √(1 - η) =
          (√(1 - η) * √(1 - η)) * (η_half * η_half) + √(1 - η) * √(1 - η) := by ring
        _ = (1 - η) * (1 + η) := by rw [hsq_sqrt, hhalf]; ring
    rw [he1, he2, he3, he4]
  induction n with
  | zero =>
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  | succ m ih =>
    have hstep : obaboCovMatrix d γ h (m + 1) =
        obaboCovMatrix d γ h m +
          (obaboA d γ h) ^ m * (obaboL d γ h * (obaboL d γ h).transpose) *
            ((obaboA d γ h) ^ m).transpose := by
      rw [obaboCovMatrix, linearControlGramian_succ, ← obaboCovMatrix, Matrix.transpose_pow]
      simp only [Matrix.mul_assoc]
    rw [hstep, ih, obaboA_pow hγ hh m, hLLt, blockMatrix_transpose, blockMatrix_mul,
      blockMatrix_mul]
    simp only [Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      smul_one_mul_smul_one, ← add_smul]
    have hadd_block : ∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ),
        blockMatrix (a₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) (b₁ • 1) (c₁ • 1) (d₁ • 1) +
          blockMatrix (a₂ • 1) (b₂ • 1) (c₂ • 1) (d₂ • 1) =
        blockMatrix ((a₁ + a₂) • 1) ((b₁ + b₂) • 1) ((c₁ + c₂) • 1) ((d₁ + d₂) • 1) := by
      intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [add_smul]
    rw [hadd_block]
    have hb_xx :
        obaboSigmaXX γ h m +
          ((1 - Real.exp (-γ * h)) * h ^ 2 +
            obaboMeanB γ h m * ((1 - Real.exp (-γ * h)) * h * Real.exp (-γ * h / 2)) +
            ((1 - Real.exp (-γ * h)) * h * Real.exp (-γ * h / 2) +
              obaboMeanB γ h m * ((1 - Real.exp (-γ * h)) * (1 + Real.exp (-γ * h)))) *
              obaboMeanB γ h m) =
        obaboSigmaXX γ h (m + 1) := by
      rw [obaboSigmaXX_def, obaboSigmaXX_def, obaboMeanB_def,
        show 2 * (m + 1) = 2 * m + 2 by omega]
      have hhalf_sq : Real.exp (-γ * h / 2) ^ 2 = Real.exp (-γ * h) := exp_half_sq γ h
      set η := Real.exp (-γ * h)
      set η_half := Real.exp (-γ * h / 2)
      have h1m : 1 - η ≠ 0 := h1m_pos.ne'
      have hpow2 : η ^ (2 * m) = (η ^ m) ^ 2 := by rw [mul_comm, pow_mul]
      have hpow2' : η ^ (2 * m + 2) = (η ^ m) ^ 2 * η ^ 2 := by rw [pow_add, hpow2]
      rw [Nat.cast_add, Nat.cast_one, pow_succ η m, hpow2, hpow2']
      field_simp [h1m]
      rw [hhalf_sq]; ring
    have hb_xv :
        obaboSigmaXV γ h m +
          ((1 - Real.exp (-γ * h)) * h * Real.exp (-γ * h / 2) +
            obaboMeanB γ h m * ((1 - Real.exp (-γ * h)) * (1 + Real.exp (-γ * h)))) *
            obaboMeanC γ h m =
        obaboSigmaXV γ h (m + 1) := by
      rw [obaboSigmaXV_def, obaboSigmaXV_def, obaboMeanB_def, obaboMeanC_def]
      set η := Real.exp (-γ * h)
      set η_half := Real.exp (-γ * h / 2)
      have h1m : 1 - η ≠ 0 := h1m_pos.ne'
      rw [pow_succ η m]
      field_simp [h1m]; ring
    have hb_vx :
        obaboSigmaXV γ h m +
          (obaboMeanC γ h m * ((1 - Real.exp (-γ * h)) * h * Real.exp (-γ * h / 2)) +
            obaboMeanC γ h m * ((1 - Real.exp (-γ * h)) * (1 + Real.exp (-γ * h))) *
              obaboMeanB γ h m) =
        obaboSigmaXV γ h (m + 1) := by
      rw [← hb_xv]; ring
    have hb_vv :
        obaboSigmaVV γ h m +
          obaboMeanC γ h m * ((1 - Real.exp (-γ * h)) * (1 + Real.exp (-γ * h))) *
            obaboMeanC γ h m =
        obaboSigmaVV γ h (m + 1) := by
      rw [obaboSigmaVV_def, obaboSigmaVV_def, obaboMeanC_def,
        show 2 * (m + 1) = 2 * m + 2 by omega]
      set η := Real.exp (-γ * h)
      have hpow2 : η ^ (2 * m) = (η ^ m) ^ 2 := by rw [mul_comm, pow_mul]
      have hpow2' : η ^ (2 * m + 2) = (η ^ m) ^ 2 * η ^ 2 := by rw [pow_add, hpow2]
      rw [hpow2, hpow2']; ring
    rw [hb_xx, hb_xv, hb_vx, hb_vv]

end OBABOMeanAndCov

/-! ### 3. Auxiliary Sequences $\alpha_k, \beta_k$, Positivity, and Explicit Trajectory -/

section OBABOExplicitTrajectory

/-- Auxiliary sequence $\alpha_k = (1 - \eta^2)(1 - \eta^{2n})k -
2\eta(1 + \eta^{n-k})(1 - \eta^k)(1 - \eta^n)$ (`\eqref{eq: alpha_k definition}`). -/
def obaboAlpha (γ h : ℝ) (n k : ℕ) : ℝ :=
  let η := Real.exp (-γ * h)
  (1 - η ^ 2) * (1 - η ^ (2 * n)) * (k : ℝ) -
    2 * η * (1 + η ^ (n - k)) * (1 - η ^ k) * (1 - η ^ n)

/-- Auxiliary sequence $\beta_k = (1 - \eta^2)(\eta^{-k}(1 - \eta^k)^2 n + (1 - \eta^n)^2 k) -
2 \eta^{1-k}(1 - \eta^k)(1 - \eta^n)(2 - \eta^k - \eta^n)$ (`\eqref{eq: beta_k definition}`). -/
def obaboBeta (γ h : ℝ) (n k : ℕ) : ℝ :=
  let η := Real.exp (-γ * h)
  (1 - η ^ 2) * ((1 / η ^ k) * (1 - η ^ k) ^ 2 * (n : ℝ) + (1 - η ^ n) ^ 2 * (k : ℝ)) -
    2 * (η / η ^ k) * (1 - η ^ k) * (1 - η ^ n) * (2 - η ^ k - η ^ n)

theorem obaboAlpha_def (γ h : ℝ) (n k : ℕ) :
    obaboAlpha γ h n k =
      (1 - Real.exp (-γ * h) ^ 2) * (1 - Real.exp (-γ * h) ^ (2 * n)) * (k : ℝ) -
        2 * Real.exp (-γ * h) * (1 + Real.exp (-γ * h) ^ (n - k)) *
          (1 - Real.exp (-γ * h) ^ k) * (1 - Real.exp (-γ * h) ^ n) := by rfl

theorem obaboBeta_def (γ h : ℝ) (n k : ℕ) :
    obaboBeta γ h n k =
      (1 - Real.exp (-γ * h) ^ 2) *
          ((1 / Real.exp (-γ * h) ^ k) * (1 - Real.exp (-γ * h) ^ k) ^ 2 * (n : ℝ) +
            (1 - Real.exp (-γ * h) ^ n) ^ 2 * (k : ℝ)) -
        2 * (Real.exp (-γ * h) / Real.exp (-γ * h) ^ k) *
          (1 - Real.exp (-γ * h) ^ k) * (1 - Real.exp (-γ * h) ^ n) *
          (2 - Real.exp (-γ * h) ^ k - Real.exp (-γ * h) ^ n) := by rfl

@[simp] theorem obaboAlpha_zero (γ h : ℝ) (n : ℕ) : obaboAlpha γ h n 0 = 0 := by
  simp [obaboAlpha_def]

@[simp] theorem obaboBeta_zero (γ h : ℝ) (n : ℕ) : obaboBeta γ h n 0 = 0 := by
  simp [obaboBeta_def]

theorem obaboAlpha_self (γ h : ℝ) (n : ℕ) :
    obaboAlpha γ h n n =
      (1 - Real.exp (-γ * h) ^ 2) * (1 - Real.exp (-γ * h) ^ (2 * n)) * (n : ℝ) -
        4 * Real.exp (-γ * h) * (1 - Real.exp (-γ * h) ^ n) ^ 2 := by
  rw [obaboAlpha_def, Nat.sub_self, pow_zero]; ring

theorem obaboBeta_self (γ h : ℝ) (n : ℕ) :
    Real.exp (-γ * h) ^ n * obaboBeta γ h n n =
      (1 - Real.exp (-γ * h) ^ n) * obaboAlpha γ h n n := by
  rw [obaboBeta_def, obaboAlpha_self]
  set η := Real.exp (-γ * h)
  have hpow : η ^ n ≠ 0 := pow_ne_zero n (Real.exp_pos _).ne'
  have hpow2 : η ^ (2 * n) = (η ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow2]
  field_simp [hpow]; ring

/-- Block-determinant identity
$\sigma^{xx}_n \sigma^{vv}_n - (\sigma^{xv}_n)^2 = \frac{h^2}{(1 - e^{-\gamma h})^2} \alpha_n$. -/
theorem obaboSigma_det_eq_obaboAlpha (γ h : ℝ) (n : ℕ) :
    obaboSigmaXX γ h n * obaboSigmaVV γ h n - (obaboSigmaXV γ h n) ^ 2 =
      (h ^ 2 / (1 - Real.exp (-γ * h)) ^ 2) * obaboAlpha γ h n n := by
  rw [obaboSigmaXX_def, obaboSigmaVV_def, obaboSigmaXV_def, obaboAlpha_self]
  have hhalf_sq : Real.exp (-γ * h / 2) ^ 2 = Real.exp (-γ * h) := exp_half_sq γ h
  set η := Real.exp (-γ * h)
  set η_half := Real.exp (-γ * h / 2)
  have hpow2 : η ^ (2 * n) = (η ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow2, mul_pow, div_pow, mul_pow, hhalf_sq]
  ring

/-- **Lemma B.1 (part 1)** (`\label{lemma: alpha_k and beta_k are increasing}`): for
$\gamma, h > 0$, the sequence $k \mapsto \alpha_k$ is nondecreasing on $\{0, \dots, n\}$. -/
theorem monotone_obaboAlpha {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    Monotone (fun k : Fin (n + 1) ↦ obaboAlpha γ h n k.1) := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ sub_nonneg.mp ?_
  simp only [Fin.val_succ, Fin.val_castSucc]
  have hk_lt : k.1 < n := k.2
  set η := Real.exp (-γ * h)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt : η < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set p := η ^ k.1
  set q := η ^ (n - 1 - k.1)
  have hp_le : p ≤ 1 := pow_le_one₀ hη_pos.le hη_lt.le
  have hq_le : q ≤ 1 := pow_le_one₀ hη_pos.le hη_lt.le
  have hηn : η ^ n = η * p * q := by
    dsimp only [p, q]
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hη2n : η ^ (2 * n) = (η * p * q) ^ 2 := by rw [mul_comm, pow_mul, hηn]
  have hnk : η ^ (n - k.1) = η * q := by
    dsimp only [q]
    rw [← pow_succ']
    congr 1; omega
  have hnk1 : n - (k.1 + 1) = n - 1 - k.1 := by omega
  have hdiff : obaboAlpha γ h n (k.1 + 1) - obaboAlpha γ h n k.1 =
      (1 - η) * (1 - η * p * q) * ((1 - η * p) * (1 - η * q) + η * (1 - p) * (1 - q)) := by
    rw [obaboAlpha_def, obaboAlpha_def, Nat.cast_add, Nat.cast_one, hnk1, pow_succ' η k.1]
    change (1 - η ^ 2) * (1 - η ^ (2 * n)) * ((k.1 : ℝ) + 1) -
          2 * η * (1 + q) * (1 - η * p) * (1 - η ^ n) -
        ((1 - η ^ 2) * (1 - η ^ (2 * n)) * (k.1 : ℝ) -
          2 * η * (1 + η ^ (n - k.1)) * (1 - p) * (1 - η ^ n)) = _
    rw [hηn, hη2n, hnk]
    ring
  rw [hdiff]
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη_lt.le
  have h2 : 0 ≤ 1 - η * p := by nlinarith
  have h3 : 0 ≤ 1 - η * q := by nlinarith
  have h4 : 0 ≤ 1 - η * p * q := by
    have hpq : p * q ≤ 1 :=
      (mul_le_mul hp_le hq_le (pow_nonneg hη_pos.le _) zero_le_one).trans_eq (one_mul 1)
    nlinarith
  have h5 : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have h6 : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  positivity

/-- **Lemma B.1 (part 2)** (`\label{lemma: alpha_k and beta_k are increasing}`): for
$\gamma, h > 0$, the sequence $k \mapsto \beta_k$ is nondecreasing on $\{0, \dots, n\}$. -/
theorem monotone_obaboBeta {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    Monotone (fun k : Fin (n + 1) ↦ obaboBeta γ h n k.1) := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ sub_nonneg.mp ?_
  simp only [Fin.val_succ, Fin.val_castSucc]
  have hk_lt : k.1 < n := k.2
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt
  set s := γ * h
  have hs_pos : 0 < s := mul_pos hγ hh
  set η := Real.exp (-γ * h)
  have hη_eq : η = Real.exp (-s) := by dsimp only [η, s]; ring_nf
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt : η < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set p := η ^ k.1
  set r := η ^ n
  have hp_pos : 0 < p := pow_pos hη_pos _
  have hp_le : p ≤ 1 := pow_le_one₀ hη_pos.le hη_lt.le
  have hr_le : r ≤ 1 := pow_le_one₀ hη_pos.le hη_lt.le
  have hdiff : η * p * (obaboBeta γ h n (k.1 + 1) - obaboBeta γ h n k.1) =
      (1 - η) * ((1 - η * p ^ 2) * ((1 - η ^ 2) * (n : ℝ) - 2 * η * (1 - r) - η * (1 - r) ^ 2) -
        η * (1 - p) * (1 - η * p) * (1 - r) ^ 2) := by
    rw [obaboBeta_def, obaboBeta_def, Nat.cast_add, Nat.cast_one, pow_succ' η k.1]
    change η * p *
      (((1 - η ^ 2) * ((1 / (η * p)) * (1 - η * p) ^ 2 * (n : ℝ) +
          (1 - r) ^ 2 * ((k.1 : ℝ) + 1)) -
        2 * (η / (η * p)) * (1 - η * p) * (1 - r) * (2 - η * p - r)) -
      ((1 - η ^ 2) * ((1 / p) * (1 - p) ^ 2 * (n : ℝ) + (1 - r) ^ 2 * (k.1 : ℝ)) -
        2 * (η / p) * (1 - p) * (1 - r) * (2 - p - r))) = _
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hp_ne : p ≠ 0 := hp_pos.ne'
    field_simp [hη_ne, hp_ne]; ring
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos hη_pos hp_pos)
  rw [hdiff]
  refine mul_nonneg (sub_nonneg.mpr hη_lt.le) ?_
  set a := (1 - η ^ 2) / (2 * s)
  set x := s * (n : ℝ)
  have hx_pos : 0 < x := mul_pos hs_pos (Nat.cast_pos.mpr hn_pos)
  have hη2_exp : η ^ 2 = Real.exp (-2 * s) := by rw [hη_eq, sq, ← Real.exp_add]; ring_nf
  have hr_exp : r = Real.exp (-x) := by
    dsimp only [r, x]; rw [hη_eq, ← Real.exp_nat_mul]; ring_nf
  have hab : η ≤ a := by
    have h3 := (auxiliary_exp_bound_3 hs_pos).1
    dsimp only [a]; rw [hη2_exp, hη_eq]; linarith
  have hterm_n :
      (η * (24 * x ^ 3 + 13 * x ^ 4 + 2 * x ^ 5)) / (6 + 4 * x + x ^ 2) ^ 2 ≤
        (1 - η ^ 2) * (n : ℝ) - 2 * η * (1 - r) - η * (1 - r) ^ 2 := by
    have h6 := auxiliary_exp_bound_6 hη_pos.le hab hx_pos.le
    have h2ax : 2 * a * x = (1 - η ^ 2) * (n : ℝ) := by
      dsimp only [a, x]; have hs_ne : s ≠ 0 := hs_pos.ne'; field_simp [hs_ne]
    rw [h2ax, ← hr_exp] at h6
    have hnum_le : η * (24 * x ^ 3 + 13 * x ^ 4 + 2 * x ^ 5) ≤
        24 * a * x ^ 3 + 13 * a * x ^ 4 + 2 * a * x ^ 5 := by
      have hpoly : 0 ≤ 24 * x ^ 3 + 13 * x ^ 4 + 2 * x ^ 5 := by positivity
      linarith [mul_le_mul_of_nonneg_right hab hpoly]
    exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans h6
  have h1mp2 : (1 - p) * (1 + p) ≤ 1 - η * p ^ 2 := by
    have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
    nlinarith
  have hr_sq_le : (1 - r) ^ 2 ≤ (36 * x ^ 2 + 12 * x ^ 3 + x ^ 4) / (6 + 4 * x + x ^ 2) ^ 2 := by
    have h2 := (auxiliary_exp_bound_2 hx_pos.le).1
    rw [← hr_exp] at h2
    have h1mr : 1 - r ≤ (6 * x + x ^ 2) / (6 + 4 * x + x ^ 2) := by
      have hid : 1 - (6 - 2 * x) / (6 + 4 * x + x ^ 2) =
          (6 * x + x ^ 2) / (6 + 4 * x + x ^ 2) := by field_simp; ring
      linarith
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hr_le) h1mr 2
    rwa [div_pow, show (6 * x + x ^ 2) ^ 2 = 36 * x ^ 2 + 12 * x ^ 3 + x ^ 4 by ring] at hsq
  have hk_frac : 1 - η * p ≤ (2 / 3 : ℝ) * (1 + p) * x := by
    set y := s * (k.1 : ℝ)
    set z := s * ((k.1 : ℝ) + 1)
    have hy_nn : 0 ≤ y := by positivity
    have hz_pos : 0 < z := by positivity
    have hp_exp : p = Real.exp (-y) := by
      dsimp only [p, y]; rw [hη_eq, ← Real.exp_nat_mul]; ring_nf
    have hηp_exp : η * p = Real.exp (-z) := by
      rw [hη_eq, hp_exp, ← Real.exp_add]; dsimp only [y, z]; ring_nf
    have hy_lo : (6 + y) / (6 + 4 * y + y ^ 2) ≤ (1 / 2 : ℝ) * (1 + p) := by
      have h2y := (auxiliary_exp_bound_2 hy_nn).1
      rw [← hp_exp] at h2y
      have hid : (6 + y + y ^ 2 / 2) / (6 + 4 * y + y ^ 2) =
          (1 / 2 : ℝ) * (1 + (6 - 2 * y) / (6 + 4 * y + y ^ 2)) := by
        have hden : 6 + 4 * y + y ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring
      have hle : (6 + y) / (6 + 4 * y + y ^ 2) ≤
          (6 + y + y ^ 2 / 2) / (6 + 4 * y + y ^ 2) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg y]) (by positivity)
      linarith
    have hz_hi : (1 - η * p) / z ≤ (6 + z) / (6 + 4 * z + z ^ 2) := by
      have h2z := (auxiliary_exp_bound_2 hz_pos.le).1
      rw [← hηp_exp] at h2z
      have h1mz : 1 - η * p ≤ (6 + z) / (6 + 4 * z + z ^ 2) * z := by
        have hid : 1 - (6 - 2 * z) / (6 + 4 * z + z ^ 2) =
            (6 + z) / (6 + 4 * z + z ^ 2) * z := by
          have hden : 6 + 4 * z + z ^ 2 ≠ 0 := by positivity
          field_simp [hden]; ring
        linarith
      exact (div_le_iff₀ hz_pos).mpr h1mz
    have hcmp : (6 + z) / (6 + 4 * z + z ^ 2) ≤ (6 + y) / (6 + 4 * y + y ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff_yz : (6 + y) * (6 + 4 * z + z ^ 2) - (6 + z) * (6 + 4 * y + y ^ 2) =
          18 * s + 6 * s ^ 2 * (2 * (k.1 : ℝ) + 1) + s ^ 3 * (k.1 : ℝ) * ((k.1 : ℝ) + 1) := by
        dsimp only [y, z]; ring
      have hpos_yz : 0 ≤ 18 * s + 6 * s ^ 2 * (2 * (k.1 : ℝ) + 1) +
          s ^ 3 * (k.1 : ℝ) * ((k.1 : ℝ) + 1) := by positivity
      linarith
    have hstrong : 1 - η * p ≤ (1 / 2 : ℝ) * (1 + p) * z := by
      have hle : (1 - η * p) / z ≤ (1 / 2 : ℝ) * (1 + p) := hz_hi.trans (hcmp.trans hy_lo)
      exact (div_le_iff₀ hz_pos).mp hle
    have hzx : z ≤ x := by
      dsimp only [z, x]
      have hk1 : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
      exact mul_le_mul_of_nonneg_left hk1 hs_pos.le
    calc
      1 - η * p ≤ (1 / 2 : ℝ) * (1 + p) * z := hstrong
      _ ≤ (2 / 3 : ℝ) * (1 + p) * x := by
        have h1p : 0 ≤ 1 + p := by positivity
        nlinarith
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have hterm1 :
      (1 - p) * (1 + p) * (η * (24 * x ^ 3 + 13 * x ^ 4 + 2 * x ^ 5) / (6 + 4 * x + x ^ 2) ^ 2) ≤
        (1 - η * p ^ 2) * ((1 - η ^ 2) * (n : ℝ) - 2 * η * (1 - r) - η * (1 - r) ^ 2) :=
    mul_le_mul h1mp2 hterm_n (by positivity) (le_trans (by positivity) h1mp2)
  have hterm2 :
      η * (1 - p) * (1 - η * p) * (1 - r) ^ 2 ≤
        (1 - p) * ((2 / 3 : ℝ) * (1 + p) * x) *
          (η * (36 * x ^ 2 + 12 * x ^ 3 + x ^ 4) / (6 + 4 * x + x ^ 2) ^ 2) := by
    calc
      η * (1 - p) * (1 - η * p) * (1 - r) ^ 2 =
          (1 - p) * ((1 - η * p) * (η * (1 - r) ^ 2)) := by ring
      _ ≤ (1 - p) * (((2 / 3 : ℝ) * (1 + p) * x) *
            (η * ((36 * x ^ 2 + 12 * x ^ 3 + x ^ 4) / (6 + 4 * x + x ^ 2) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hk_frac (mul_le_mul_of_nonneg_left hr_sq_le hη_pos.le)
            (by positivity) (by positivity))
          h1mp_nn
      _ = (1 - p) * ((2 / 3 : ℝ) * (1 + p) * x) *
            (η * (36 * x ^ 2 + 12 * x ^ 3 + x ^ 4) / (6 + 4 * x + x ^ 2) ^ 2) := by ring
  have hpoly_cmp :
      (1 - p) * ((2 / 3 : ℝ) * (1 + p) * x) *
          (η * (36 * x ^ 2 + 12 * x ^ 3 + x ^ 4) / (6 + 4 * x + x ^ 2) ^ 2) ≤
        (1 - p) * (1 + p) *
          (η * (24 * x ^ 3 + 13 * x ^ 4 + 2 * x ^ 5) / (6 + 4 * x + x ^ 2) ^ 2) := by
    have hnum_diff :
        (1 - p) * (1 + p) * (η * (24 * x ^ 3 + 13 * x ^ 4 + 2 * x ^ 5)) -
          (1 - p) * ((2 / 3 : ℝ) * (1 + p) * x) * (η * (36 * x ^ 2 + 12 * x ^ 3 + x ^ 4)) =
        (1 - p) * (1 + p) * η * (5 * x ^ 4 + (4 / 3 : ℝ) * x ^ 5) := by ring
    have hnn : 0 ≤ (1 - p) * (1 + p) * η * (5 * x ^ 4 + (4 / 3 : ℝ) * x ^ 5) := by positivity
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg (6 + 4 * x + x ^ 2))
  linarith

private lemma cubic_denom_bound {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * (6 + 4 * x + x ^ 2) ≤ 22 * (1 + x ^ 3) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    nlinarith
  · have hfac : 22 * (1 + x ^ 3) - (1 + x) * (6 + 4 * x + x ^ 2) =
        22 + (x - 1) * (21 * x ^ 2 + 16 * x + 6) := by ring
    have hpos : 0 ≤ (x - 1) * (21 * x ^ 2 + 16 * x + 6) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

/-- Lower bound on $\alpha_n$ from Appendix C: for $\gamma, h > 0$ and $n \in \mathbb{N}$,
$$\alpha_n \ge \frac{1}{11} \frac{1 - e^{-2\gamma h}}{2\gamma h}
\frac{(\gamma h n)^4}{1 + (\gamma h n)^3}.$$ -/
theorem obaboAlpha_self_lower_bound {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    let η := Real.exp (-γ * h)
    let x := γ * h * (n : ℝ)
    (1 / 11 : ℝ) * ((1 - η ^ 2) / (2 * γ * h)) * (x ^ 4 / (1 + x ^ 3)) ≤
      obaboAlpha γ h n n := by
  intro η x
  have hs_pos : 0 < γ * h := mul_pos hγ hh
  have hx_nn : 0 ≤ x := by positivity
  set a := (1 - η ^ 2) / (2 * γ * h)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη2_exp : η ^ 2 = Real.exp (-2 * (γ * h)) := by
    dsimp only [η]; rw [sq, ← Real.exp_add]; ring_nf
  have hab : η ≤ a := by
    have h3 := (auxiliary_exp_bound_3 hs_pos).1
    rw [← hη2_exp, ← neg_mul, ← mul_assoc] at h3
    dsimp only [a, η]; linarith
  have hηn_exp : η ^ n = Real.exp (-x) := by
    dsimp only [η, x]; rw [← Real.exp_nat_mul]; ring_nf
  have hα_fact : obaboAlpha γ h n n =
      (1 - Real.exp (-x)) * (2 * a * x * (1 + Real.exp (-x)) - 4 * η * (1 - Real.exp (-x))) := by
    rw [obaboAlpha_self]
    change (1 - η ^ 2) * (1 - η ^ (2 * n)) * (n : ℝ) - 4 * η * (1 - η ^ n) ^ 2 = _
    have hpow2 : η ^ (2 * n) = (Real.exp (-x)) ^ 2 := by rw [mul_comm, pow_mul, hηn_exp]
    have h2ax : 2 * a * x = (1 - η ^ 2) * (n : ℝ) := by
      dsimp only [a, x]; have hs_ne : γ * h ≠ 0 := hs_pos.ne'; field_simp [hs_ne]
    rw [hpow2, hηn_exp]
    linear_combination -(1 - Real.exp (-x) ^ 2) * h2ax
  rw [hα_fact]
  have hb1 := (auxiliary_exp_bound_1 hx_nn).1
  have hb4 := auxiliary_exp_bound_4 hη_pos.le hab hx_nn
  have ha_pos : 0 < a := lt_of_lt_of_le hη_pos hab
  calc
    (1 / 11 : ℝ) * a * (x ^ 4 / (1 + x ^ 3)) =
        (2 * a * x ^ 4) / (22 * (1 + x ^ 3)) := by
      have h1x3 : 1 + x ^ 3 ≠ 0 := by positivity
      field_simp [h1x3]; ring
    _ ≤ (2 * a * x ^ 4) / ((1 + x) * (6 + 4 * x + x ^ 2)) := by
      rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
      · rw [← hx0]; simp
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (cubic_denom_bound hx_nn)
    _ = (x / (1 + x)) * (2 * a * x ^ 3 / (6 + 4 * x + x ^ 2)) := by field_simp
    _ ≤ (1 - Real.exp (-x)) * (2 * a * x * (1 + Real.exp (-x)) - 4 * η * (1 - Real.exp (-x))) :=
      mul_le_mul hb1 hb4 (by positivity) (le_trans (by positivity) hb1)

/-- Strict positivity $\alpha_n > 0$ for $\gamma, h > 0$ and $n > 0$. -/
theorem obaboAlpha_self_pos {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    0 < obaboAlpha γ h n n := by
  have hlo := obaboAlpha_self_lower_bound hγ hh n
  dsimp only at hlo
  have h1 : 0 < 1 - Real.exp (-γ * h) ^ 2 := by
    have hlt : Real.exp (-γ * h) ^ 2 < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith)) two_ne_zero
    linarith
  have hx : 0 < γ * h * (n : ℝ) := mul_pos (mul_pos hγ hh) (Nat.cast_pos.mpr hn)
  exact lt_of_lt_of_le (by positivity) hlo

/-- Strict positivity of $\sigma^{xx}_n \sigma^{vv}_n - (\sigma^{xv}_n)^2$ for $\gamma, h > 0$ and
$n > 0$. -/
theorem obaboSigma_det_pos {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    0 < obaboSigmaXX γ h n * obaboSigmaVV γ h n - (obaboSigmaXV γ h n) ^ 2 := by
  rw [obaboSigma_det_eq_obaboAlpha]
  have h1m : 0 < 1 - Real.exp (-γ * h) := one_sub_exp_pos hγ hh
  have hα : 0 < obaboAlpha γ h n n := obaboAlpha_self_pos hγ hh hn
  positivity

/-- The $n$-step force-free OBABO covariance matrix $\Sigma_{h, n}$ is positive definite for
$\gamma, h > 0$ and $n > 0$. -/
theorem posDef_obaboCovMatrix {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    (obaboCovMatrix d γ h n).PosDef := by
  rw [obaboCovMatrix_eq_blockMatrix hγ hh n]
  have hdet : (obaboSigmaXV γ h n) ^ 2 < obaboSigmaXX γ h n * obaboSigmaVV γ h n :=
    sub_pos.mp (obaboSigma_det_pos hγ hh hn)
  have hvv : 0 < obaboSigmaVV γ h n := by
    rw [obaboSigmaVV_def]
    have hlt : Real.exp (-γ * h) ^ (2 * n) < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith)) (by omega)
    linarith
  have hxx : 0 < obaboSigmaXX γ h n := by
    have hmul : 0 < obaboSigmaXX γ h n * obaboSigmaVV γ h n :=
      lt_of_le_of_lt (sq_nonneg _) hdet
    exact pos_of_mul_pos_left hmul hvv.le
  exact blockMatrix_posDef_of_scalar hxx hdet

/-- Explicit $2 \times 2$ scalar block-matrix inverse of $\Sigma_{h, n}$ for $\gamma, h > 0$ and
$n > 0$. -/
theorem obaboCovMatrix_inv_eq_blockMatrix {d : ℕ} {γ h : ℝ}
    (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    let D := obaboSigmaXX γ h n * obaboSigmaVV γ h n - (obaboSigmaXV γ h n) ^ 2
    (obaboCovMatrix d γ h n)⁻¹ =
      blockMatrix ((obaboSigmaVV γ h n / D) • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((-obaboSigmaXV γ h n / D) • 1)
        ((-obaboSigmaXV γ h n / D) • 1)
        ((obaboSigmaXX γ h n / D) • 1) := by
  intro D
  have hD : D ≠ 0 := (obaboSigma_det_pos hγ hh hn).ne'
  refine Matrix.inv_eq_left_inv ?_
  rw [obaboCovMatrix_eq_blockMatrix hγ hh n, blockMatrix_mul]
  simp only [smul_one_mul_smul_one, ← add_smul]
  have h11 : obaboSigmaVV γ h n / D * obaboSigmaXX γ h n +
      -obaboSigmaXV γ h n / D * obaboSigmaXV γ h n = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    dsimp only [D]; ring
  have h12 : obaboSigmaVV γ h n / D * obaboSigmaXV γ h n +
      -obaboSigmaXV γ h n / D * obaboSigmaVV γ h n = 0 := by ring
  have h21 : -obaboSigmaXV γ h n / D * obaboSigmaXX γ h n +
      obaboSigmaXX γ h n / D * obaboSigmaXV γ h n = 0 := by ring
  have h22 : -obaboSigmaXV γ h n / D * obaboSigmaXV γ h n +
      obaboSigmaXX γ h n / D * obaboSigmaVV γ h n = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    dsimp only [D]; ring
  rw [h11, h12, h21, h22, one_smul, zero_smul, blockMatrix_one]

/-- Minimum-energy control sequence $E_k = L_h^\top (A_h^\top)^{n-1-k} \Sigma_{h, n}^{-1} A_h^n
\Delta z$ for the OBABO scheme (`\eqref{eq: def Ek}`, indexed over `k : Fin n`). -/
def obaboControlE (d : ℕ) (γ h : ℝ) (n : ℕ) (Δz : PhaseSpace d) (k : Fin n) : PhaseSpace d :=
  linearControlInput (obaboA d γ h) (obaboL d γ h) n Δz k

theorem obaboControlE_def (d : ℕ) (γ h : ℝ) (n : ℕ) (Δz : PhaseSpace d) (k : Fin n) :
    obaboControlE d γ h n Δz k =
      ((obaboL d γ h).transpose * ((obaboA d γ h).transpose) ^ (n - 1 - k.1) *
        (obaboCovMatrix d γ h n)⁻¹ * (obaboA d γ h) ^ n).toEuclideanLin Δz := by rfl

/-- Optimized OBABO difference trajectory $y_0 = \Delta z$, $y_{k+1} = A_h y_k - L_h E_k$
(`\eqref{eq: y_k choices optimized trajectory}`). -/
def optimizedTrajectory (d : ℕ) (γ h : ℝ) (n : ℕ) (Δz : PhaseSpace d) :
    Fin (n + 1) → PhaseSpace d :=
  linearControlTrajectory (obaboA d γ h) (obaboL d γ h) n Δz

theorem optimizedTrajectory_def (d : ℕ) (γ h : ℝ) (n : ℕ) (Δz : PhaseSpace d) :
    optimizedTrajectory d γ h n Δz =
      linearControlTrajectory (obaboA d γ h) (obaboL d γ h) n Δz := by rfl

@[simp] theorem optimizedTrajectory_zero (d : ℕ) (γ h : ℝ) (n : ℕ) (Δz : PhaseSpace d) :
    optimizedTrajectory d γ h n Δz 0 = Δz := by
  rw [optimizedTrajectory_def, linearControlTrajectory_zero]

@[simp] theorem optimizedTrajectory_succ (d : ℕ) (γ h : ℝ) (n : ℕ)
    (Δz : PhaseSpace d) (k : Fin n) :
    optimizedTrajectory d γ h n Δz k.succ =
      (obaboA d γ h).toEuclideanLin (optimizedTrajectory d γ h n Δz k.castSucc) -
        (obaboL d γ h).toEuclideanLin (obaboControlE d γ h n Δz k) := by
  rw [optimizedTrajectory_def, linearControlTrajectory_succ]; rfl

/-- Terminal coalescence $y_n = 0$ for `optimizedTrajectory` when $\gamma, h > 0$ and $n > 0$. -/
theorem optimizedTrajectory_last {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (Δz : PhaseSpace d) :
    optimizedTrajectory d γ h n Δz ⟨n, Nat.lt_succ_self n⟩ = 0 := by
  rw [optimizedTrajectory_def]
  exact linearControlTrajectory_last (posDef_obaboCovMatrix hγ hh hn).det_pos.ne'.isUnit Δz

/-- Minimum-energy optimality of `obaboControlE` over all control sequences $\tilde E$ whose
associated OBABO trajectory $\tilde y_0 = \Delta z$, $\tilde y_{k+1} = A_h \tilde y_k - L_h
\tilde E_k$ reaches $\tilde y_n = 0$. -/
theorem sum_norm_sq_obaboControlE_le_of_admissible {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (Δz : PhaseSpace d) {E : Fin n → PhaseSpace d}
    (hEn : linearControlledTrajectory (obaboA d γ h) (obaboL d γ h) n Δz E (Fin.last n) = 0) :
    ∑ k : Fin n, ‖obaboControlE d γ h n Δz k‖ ^ 2 +
        ∑ k : Fin n, ‖E k - obaboControlE d γ h n Δz k‖ ^ 2 =
      ∑ k : Fin n, ‖E k‖ ^ 2 ∧
      ∑ k : Fin n, ‖obaboControlE d γ h n Δz k‖ ^ 2 ≤ ∑ k : Fin n, ‖E k‖ ^ 2 :=
  sum_norm_sq_linearControlInput_le (posDef_obaboCovMatrix hγ hh hn).det_pos.ne'.isUnit Δz hEn

private def obaboAPowInv (d : ℕ) (γ h : ℝ) (r : ℕ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  blockMatrix (1 : Matrix (Fin d) (Fin d) ℝ)
    ((-obaboMeanB γ h r / obaboMeanC γ h r) • 1) 0 ((1 / obaboMeanC γ h r) • 1)

private lemma obaboAPowInv_mul_pow {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (r : ℕ) :
    obaboAPowInv d γ h r * (obaboA d γ h) ^ r = 1 := by
  rw [obaboAPowInv, obaboA_pow hγ hh r, blockMatrix_mul]
  have hc : obaboMeanC γ h r ≠ 0 := pow_ne_zero r (Real.exp_pos _).ne'
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    smul_one_mul_smul_one, ← add_smul]
  have h12 : obaboMeanB γ h r + (-obaboMeanB γ h r / obaboMeanC γ h r) * obaboMeanC γ h r = 0 := by
    field_simp [hc]; ring
  have h22 : (1 / obaboMeanC γ h r) * obaboMeanC γ h r = 1 := one_div_mul_cancel hc
  rw [h12, h22, zero_smul, one_smul, blockMatrix_one]

/-- Explicit closed-form representation of the position component $u_k = \mathrm{posPart}(y_k)$ of
`optimizedTrajectory` (`\eqref{eq: expression for u_k}`,
`\eqref{eq: explicit optimized trajectory u_k}`). -/
theorem posPart_optimizedTrajectory_eq {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (Δz : PhaseSpace d) (k : Fin (n + 1)) :
    let η := Real.exp (-γ * h)
    posPart (optimizedTrajectory d γ h n Δz k) =
      (obaboAlpha γ h n (n - k.1) / obaboAlpha γ h n n) • posPart Δz -
        ((h * Real.exp (-γ * h / 2) / (1 - η)) *
          ((η ^ n * obaboBeta γ h n (n - k.1) - (1 - η ^ n) * obaboAlpha γ h n (n - k.1)) /
            obaboAlpha γ h n n)) • velPart Δz := by
  intro η
  set r := n - k.1
  have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have hr_le : r ≤ n := Nat.sub_le n k.1
  have hrk : r + k.1 = n := Nat.sub_add_cancel hk_le
  set A := obaboA d γ h
  set L := obaboL d γ h
  set gramN := obaboCovMatrix d γ h n
  have hposG : gramN.PosDef := posDef_obaboCovMatrix hγ hh hn
  have hdetG : IsUnit gramN.det := hposG.det_pos.ne'.isUnit
  set u : PhaseSpace d := (gramN⁻¹ * A ^ n).toEuclideanLin Δz
  have hy_ar :
      (A ^ r).toEuclideanLin (optimizedTrajectory d γ h n Δz k) =
        (obaboCovMatrix d γ h r).toEuclideanLin u := by
    rw [optimizedTrajectory_def, linearControlTrajectory_def, linearControlledTrajectory_eq]
    rw [map_sub, ← toEuclideanLin_mul_apply, ← pow_add, hrk]
    have hAn : (A ^ n).toEuclideanLin Δz = gramN.toEuclideanLin u := by
      dsimp only [u]
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetG,
        Matrix.one_mul]
    have hsum_m :
        (A ^ r).toEuclideanLin
          (∑ j : Fin k.1,
            (A ^ (k.1 - 1 - j.1) * L).toEuclideanLin
              (linearControlInput A L n Δz ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_le⟩)) =
          (A ^ r * obaboCovMatrix d γ h k.1 * (A.transpose) ^ r).toEuclideanLin u := by
      rw [map_sum]
      have hcov_k : A ^ r * obaboCovMatrix d γ h k.1 * (A.transpose) ^ r =
          ∑ j : Fin k.1,
            A ^ (r + (k.1 - 1 - j.1)) * L * L.transpose *
              (A.transpose) ^ (r + (k.1 - 1 - j.1)) := by
        rw [obaboCovMatrix]
        dsimp only [A, L]
        rw [← sum_fin_rev_gramian, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add (obaboA d γ h) r]
        conv_rhs => rw [Nat.add_comm r, pow_add (obaboA d γ h).transpose]
        simp only [Matrix.mul_assoc]
      rw [hcov_k, sum_toEuclideanLin_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : n - 1 - j.1 = r + (k.1 - 1 - j.1) := by omega
      rw [← toEuclideanLin_mul_apply, linearControlInput_def]
      change (A ^ r * (A ^ (k.1 - 1 - j.1) * L)).toEuclideanLin
          ((L.transpose * (A.transpose) ^ (n - 1 - j.1) * gramN⁻¹ * A ^ n).toEuclideanLin Δz) = _
      rw [hexp, ← Matrix.mul_assoc (A ^ r), ← pow_add,
        Matrix.mul_assoc (L.transpose * (A.transpose) ^ (r + (k.1 - 1 - j.1))),
        toEuclideanLin_mul_apply (L.transpose * (A.transpose) ^ (r + (k.1 - 1 - j.1))),
        ← toEuclideanLin_mul_apply]
      congr 1
      simp only [Matrix.mul_assoc]
    have hsplit_cov : gramN = obaboCovMatrix d γ h r +
        A ^ r * obaboCovMatrix d γ h k.1 * (A.transpose) ^ r := by
      dsimp only [gramN]
      conv_lhs => rw [obaboCovMatrix_def, ← hrk, Finset.sum_range_add]
      rw [← obaboCovMatrix_def]
      congr 1
      rw [obaboCovMatrix_def d γ h k.1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [A]
      rw [pow_add (obaboA d γ h) r i]
      conv_lhs => rw [Nat.add_comm r i, pow_add (obaboA d γ h).transpose i r]
      simp only [Matrix.mul_assoc]
    rw [hAn, hsum_m, hsplit_cov]
    ext s
    change (((obaboCovMatrix d γ h r +
        A ^ r * obaboCovMatrix d γ h k.1 * (A.transpose) ^ r).mulVec u.ofLp) s) -
        ((A ^ r * obaboCovMatrix d γ h k.1 * (A.transpose) ^ r).mulVec u.ofLp) s =
      ((obaboCovMatrix d γ h r).mulVec u.ofLp) s
    rw [Matrix.add_mulVec, Pi.add_apply, add_sub_cancel_right]
  have hy_eq :
      optimizedTrajectory d γ h n Δz k =
        (obaboAPowInv d γ h r * obaboCovMatrix d γ h r * gramN⁻¹ * A ^ n).toEuclideanLin Δz := by
    have h1 := congrArg (obaboAPowInv d γ h r).toEuclideanLin hy_ar
    rw [← toEuclideanLin_mul_apply, obaboAPowInv_mul_pow hγ hh r, toEuclideanLin_one_apply] at h1
    rw [h1]
    dsimp only [u]
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    simp only [Matrix.mul_assoc]
  set D := obaboSigmaXX γ h n * obaboSigmaVV γ h n - (obaboSigmaXV γ h n) ^ 2
  have hD_eq : D = (h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n := obaboSigma_det_eq_obaboAlpha γ h n
  have hαn_ne : obaboAlpha γ h n n ≠ 0 := (obaboAlpha_self_pos hγ hh hn).ne'
  have h1m_ne : 1 - η ≠ 0 := (one_sub_exp_pos hγ hh).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  set p_r := obaboSigmaXX γ h r + (-obaboMeanB γ h r / obaboMeanC γ h r) * obaboSigmaXV γ h r
  set q_r := obaboSigmaXV γ h r + (-obaboMeanB γ h r / obaboMeanC γ h r) * obaboSigmaVV γ h r
  have hp11 : p_r * (obaboSigmaVV γ h n / D) + q_r * (-obaboSigmaXV γ h n / D) =
      obaboAlpha γ h n r / obaboAlpha γ h n n := by
    dsimp only [p_r, q_r]
    rw [hD_eq, obaboSigmaXX_def, obaboSigmaXV_def, obaboSigmaVV_def, obaboSigmaXV_def,
      obaboSigmaVV_def, obaboMeanB_def, obaboMeanC_def, obaboAlpha_def]
    have hhalf_sq : Real.exp (-γ * h / 2) ^ 2 = η := exp_half_sq γ h
    set η_half := Real.exp (-γ * h / 2)
    have hηr_ne : η ^ r ≠ 0 := pow_ne_zero r (Real.exp_pos _).ne'
    have hnr : η ^ n = η ^ (n - r) * η ^ r := by rw [← pow_add, Nat.sub_add_cancel hr_le]
    have hpow2r : η ^ (2 * r) = (η ^ r) ^ 2 := by rw [mul_comm, pow_mul]
    have hpow2n : η ^ (2 * n) = (η ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    change (((h ^ 2 / (1 - η) ^ 2) *
              ((1 - η ^ 2) * (r : ℝ) - 4 * η * (1 - η ^ r) + η * (1 - η ^ (2 * r))) +
            (-(h * η_half / (1 - η) * (1 - η ^ r)) / η ^ r) *
              ((h * η_half / (1 - η)) * (1 - η ^ r) ^ 2)) *
          ((1 - η ^ (2 * n)) / ((h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n)) +
        ((h * η_half / (1 - η)) * (1 - η ^ r) ^ 2 +
            (-(h * η_half / (1 - η) * (1 - η ^ r)) / η ^ r) * (1 - η ^ (2 * r))) *
          (-((h * η_half / (1 - η)) * (1 - η ^ n) ^ 2) /
            ((h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n))) =
      ((1 - η ^ 2) * (1 - η ^ (2 * n)) * (r : ℝ) -
          2 * η * (1 + η ^ (n - r)) * (1 - η ^ r) * (1 - η ^ n)) /
        obaboAlpha γ h n n
    rw [hpow2r, hpow2n, hnr]
    field_simp [h1m_ne, hh_ne, hαn_ne, hηr_ne]
    rw [hhalf_sq]; ring
  rw [hy_eq]
  dsimp only [gramN, A]
  rw [obaboAPowInv, obaboCovMatrix_eq_blockMatrix hγ hh r,
    obaboCovMatrix_inv_eq_blockMatrix hγ hh hn, obaboA_pow hγ hh n,
    blockMatrix_mul, blockMatrix_mul, blockMatrix_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    smul_one_mul_smul_one, ← add_smul]
  conv_lhs => rw [← mkPhase_posPart_velPart Δz]
  rw [blockMatrix_toEuclideanLin_mkPhase, posPart_mkPhase]
  have hsmul_lin : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = c • v := fun c v ↦ by
    ext i; change ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v.ofLp) i = c * v i
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hsmul_lin, hsmul_lin]
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1
  · congr 1
    change (p_r * (obaboSigmaVV γ h n / D) + q_r * (-obaboSigmaXV γ h n / D)) * obaboMeanB γ h n +
        (p_r * (-obaboSigmaXV γ h n / D) + q_r * (obaboSigmaXX γ h n / D)) * obaboMeanC γ h n =
      -(h * Real.exp (-γ * h / 2) / (1 - η) *
        ((η ^ n * obaboBeta γ h n r - (1 - η ^ n) * obaboAlpha γ h n r) / obaboAlpha γ h n n))
    have hp12_rest :
        (p_r * (-obaboSigmaXV γ h n / D) + q_r * (obaboSigmaXX γ h n / D)) * obaboMeanC γ h n =
          -(h * Real.exp (-γ * h / 2) / (1 - η)) *
            (η ^ n * obaboBeta γ h n r / obaboAlpha γ h n n) := by
      dsimp only [p_r, q_r]
      rw [hD_eq, obaboSigmaXX_def, obaboSigmaXV_def, obaboSigmaVV_def, obaboSigmaXX_def,
        obaboSigmaXV_def, obaboMeanB_def, obaboMeanC_def, obaboMeanC_def, obaboBeta_def]
      have hhalf_sq : Real.exp (-γ * h / 2) ^ 2 = η := exp_half_sq γ h
      set η_half := Real.exp (-γ * h / 2)
      have hηr_ne : η ^ r ≠ 0 := pow_ne_zero r (Real.exp_pos _).ne'
      have hpow2r : η ^ (2 * r) = (η ^ r) ^ 2 := by rw [mul_comm, pow_mul]
      have hpow2n : η ^ (2 * n) = (η ^ n) ^ 2 := by rw [mul_comm, pow_mul]
      change ((((h ^ 2 / (1 - η) ^ 2) *
                ((1 - η ^ 2) * (r : ℝ) - 4 * η * (1 - η ^ r) + η * (1 - η ^ (2 * r))) +
              (-(h * η_half / (1 - η) * (1 - η ^ r)) / η ^ r) *
                ((h * η_half / (1 - η)) * (1 - η ^ r) ^ 2)) *
            (-((h * η_half / (1 - η)) * (1 - η ^ n) ^ 2) /
              ((h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n)) +
          ((h * η_half / (1 - η)) * (1 - η ^ r) ^ 2 +
              (-(h * η_half / (1 - η) * (1 - η ^ r)) / η ^ r) * (1 - η ^ (2 * r))) *
            (((h ^ 2 / (1 - η) ^ 2) *
                ((1 - η ^ 2) * (n : ℝ) - 4 * η * (1 - η ^ n) + η * (1 - η ^ (2 * n)))) /
              ((h ^ 2 / (1 - η) ^ 2) * obaboAlpha γ h n n))) * η ^ n) =
        -(h * η_half / (1 - η)) *
          (η ^ n *
            ((1 - η ^ 2) * ((1 / η ^ r) * (1 - η ^ r) ^ 2 * (n : ℝ) + (1 - η ^ n) ^ 2 * (r : ℝ)) -
              2 * (η / η ^ r) * (1 - η ^ r) * (1 - η ^ n) * (2 - η ^ r - η ^ n)) /
            obaboAlpha γ h n n)
      rw [hpow2r, hpow2n]
      field_simp [h1m_ne, hh_ne, hαn_ne, hηr_ne]
      rw [hhalf_sq]; ring
    rw [hp11, hp12_rest, obaboMeanB_def]
    change (obaboAlpha γ h n r / obaboAlpha γ h n n) *
          (h * Real.exp (-γ * h / 2) / (1 - η) * (1 - η ^ n)) +
        -(h * Real.exp (-γ * h / 2) / (1 - η)) *
          (η ^ n * obaboBeta γ h n r / obaboAlpha γ h n n) = _
    ring

/-- Quadratic-form control-energy identity
$\sum_{k=0}^{n-1} \|E_k\|^2 = \langle A_h^n \Delta z, \Sigma_{h, n}^{-1} A_h^n \Delta z \rangle$
for $\gamma, h > 0$ and $n > 0$ (`\eqref{eq: identity for E_k^2}`). -/
theorem sum_norm_sq_obaboControlE_eq_inner {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (Δz : PhaseSpace d) :
    ∑ k : Fin n, ‖obaboControlE d γ h n Δz k‖ ^ 2 =
      ⟪((obaboA d γ h) ^ n).toEuclideanLin Δz,
        (obaboCovMatrix d γ h n)⁻¹.toEuclideanLin (((obaboA d γ h) ^ n).toEuclideanLin Δz)⟫ :=
  sum_norm_sq_linearControlInput_eq_inner (posDef_obaboCovMatrix hγ hh hn).det_pos.ne'.isUnit Δz

/-- Matrix-square-root control-energy identity
$\sum_{k=0}^{n-1} \|E_k\|^2 = \|\Sigma_{h, n}^{-1/2} A_h^n \Delta z\|^2$ for $\gamma, h > 0$ and
$n > 0$ (`\eqref{eq: identity for E_k^2}`). -/
theorem sum_norm_sq_obaboControlE_eq_norm_sq_inv_sqrt {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (Δz : PhaseSpace d) :
    ∑ k : Fin n, ‖obaboControlE d γ h n Δz k‖ ^ 2 =
      ‖((CFC.sqrt (obaboCovMatrix d γ h n))⁻¹ * (obaboA d γ h) ^ n).toEuclideanLin Δz‖ ^ 2 :=
  sum_norm_sq_linearControlInput_eq_norm_sq_inv_sqrt (posDef_obaboCovMatrix hγ hh hn) Δz

end OBABOExplicitTrajectory

end Papers.arxiv_2605_31088
