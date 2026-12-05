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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_31088.Preliminaries

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Kinetic Langevin Drift/Diffusion Matrices, Semigroup $e^{tA}$, and Covariance $\Sigma_t$

Matrix coefficients, eigenvalues, transition semigroup $e^{tA}$, explicit closed-form spectral
and free-particle block decompositions, Loewner monotonicity, and Kalman controllability positive
definiteness of the covariance matrix $\Sigma_t$ for `arXiv:2605.31088`.

## Main declarations

* `quadDriftMatrix`, `quadDiffMatrix`, `quadDiffCol`, `lambdaMinus`, `lambdaPlus`,
  `quadDriftMatrix_mulVec_eigenvector`: matrix coefficients, eigenvalues, and $\lambda_-$
  eigenvector identity.
* `kineticTransitionMatrix`, `kineticCovMatrix`, `kineticCovPosVar`,
  `kineticTransitionMatrix_eq_of_alpha_zero`, `kineticTransitionMatrix_eq_spectral`,
  `posPart_kineticTransitionMatrix_toEuclideanLin`, `kineticCovMatrix_eq_of_alpha_zero`,
  `kineticCovMatrix_eq_spectral`, `kineticCovMatrix_inl_inl`, `kineticCovMatrix_posSemidef`,
  `kineticCovMatrix_posDef`, `kineticCovMatrix_mono`, `exists_kineticCovPosVar_div_le_sq`:
  transition semigroup $e^{tA}$, covariance $\Sigma_t$, position-drift decomposition, and
  step-size covariance scaling.

## Source correspondence

* `Paper_BouRabeeCoxSchieven.tex`
  (`\label{sec: non-optimality Markovian couplings}`):
  `\eqref{eq: kinetic Langevin with quadratic potential (as matrix)}`, `\eqref{eq:ev_of_A}`, and
  `\eqref{eq: free kinetic Langevin mean and covariance matrices}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Finset Matrix
open scoped RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2605_31088

private lemma hasDerivAt_exp_const_mul (a r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * r)) r := by
  have h : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (Real.exp (a * r) * (a * 1)) r :=
    ((hasDerivAt_id r).const_mul a).exp
  rwa [mul_one, mul_comm] at h

/-! ### 1. Quadratic Kinetic Langevin SDE Matrices and Eigenvalues -/

section MatricesAndEigenvalues

/-- Drift matrix $A = \begin{pmatrix} 0 & I_d \\ -\alpha I_d & -\gamma I_d \end{pmatrix}$ for
the kinetic Langevin SDE with isotropic quadratic potential $U(x) = \frac{\alpha}{2} |x|^2$ and
friction $\gamma$. -/
@[expose] def quadDriftMatrix (d : ℕ) (α γ : ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  blockMatrix 0 1 (-α • 1) (-γ • 1)

/-- Diffusion matrix $B = \begin{pmatrix} 0 & 0 \\ 0 & \sqrt{2\gamma} I_d \end{pmatrix}$ for
the kinetic Langevin SDE with friction $\gamma$. -/
@[expose] def quadDiffMatrix (d : ℕ) (γ : ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  blockMatrix 0 0 0 (√(2 * γ) • 1)

/-- Column $k$ of the diffusion matrix `quadDiffMatrix d γ` as a vector in `PhaseSpace d`. -/
@[expose] def quadDiffCol (d : ℕ) (γ : ℝ) (k : Fin d ⊕ Fin d) : PhaseSpace d :=
  WithLp.toLp 2 fun i ↦ quadDiffMatrix d γ i k

/-- Smaller real eigenvalue $\lambda_- = -\frac{\gamma}{2} - \frac{1}{2}\sqrt{\gamma^2 - 4\alpha}$
of the quadratic kinetic Langevin drift matrix. -/
@[expose] def lambdaMinus (α γ : ℝ) : ℝ :=
  -γ / 2 - √(γ ^ 2 - 4 * α) / 2

/-- Larger real eigenvalue $\lambda_+ = -\frac{\gamma}{2} + \frac{1}{2}\sqrt{\gamma^2 - 4\alpha}$
of the quadratic kinetic Langevin drift matrix. -/
@[expose] def lambdaPlus (α γ : ℝ) : ℝ :=
  -γ / 2 + √(γ ^ 2 - 4 * α) / 2

theorem quadDriftMatrix_def (d : ℕ) (α γ : ℝ) :
    quadDriftMatrix d α γ = blockMatrix 0 1 (-α • 1) (-γ • 1) := rfl

@[simp] theorem quadDriftMatrix_inl_inl (d : ℕ) (α γ : ℝ) (i j : Fin d) :
    quadDriftMatrix d α γ (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp] theorem quadDriftMatrix_inl_inr (d : ℕ) (α γ : ℝ) (i j : Fin d) :
    quadDriftMatrix d α γ (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

@[simp] theorem quadDriftMatrix_inr_inl (d : ℕ) (α γ : ℝ) (i j : Fin d) :
    quadDriftMatrix d α γ (Sum.inr i) (Sum.inl j) =
      (-α • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := rfl

@[simp] theorem quadDriftMatrix_inr_inr (d : ℕ) (α γ : ℝ) (i j : Fin d) :
    quadDriftMatrix d α γ (Sum.inr i) (Sum.inr j) =
      (-γ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := rfl

@[simp] theorem quadDriftMatrix_mulVec_inl (d : ℕ) (α γ : ℝ) (v : Fin d ⊕ Fin d → ℝ) (i : Fin d) :
    (quadDriftMatrix d α γ *ᵥ v) (Sum.inl i) = v (Sum.inr i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem quadDriftMatrix_mulVec_inr (d : ℕ) (α γ : ℝ) (v : Fin d ⊕ Fin d → ℝ) (i : Fin d) :
    (quadDriftMatrix d α γ *ᵥ v) (Sum.inr i) = -α * v (Sum.inl i) - γ * v (Sum.inr i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quadDriftMatrix_inr_inl,
    quadDriftMatrix_inr_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

theorem quadDiffMatrix_def (d : ℕ) (γ : ℝ) :
    quadDiffMatrix d γ = blockMatrix 0 0 0 (√(2 * γ) • 1) := rfl

@[simp] theorem quadDiffMatrix_inl_inl (d : ℕ) (γ : ℝ) (i j : Fin d) :
    quadDiffMatrix d γ (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp] theorem quadDiffMatrix_inl_inr (d : ℕ) (γ : ℝ) (i j : Fin d) :
    quadDiffMatrix d γ (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp] theorem quadDiffMatrix_inr_inl (d : ℕ) (γ : ℝ) (i j : Fin d) :
    quadDiffMatrix d γ (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp] theorem quadDiffMatrix_inr_inr (d : ℕ) (γ : ℝ) (i j : Fin d) :
    quadDiffMatrix d γ (Sum.inr i) (Sum.inr j) =
      (√(2 * γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := rfl

theorem quadDiffCol_def (d : ℕ) (γ : ℝ) (k : Fin d ⊕ Fin d) :
    quadDiffCol d γ k = WithLp.toLp 2 fun i ↦ quadDiffMatrix d γ i k := rfl

theorem quadDiffCol_apply (d : ℕ) (γ : ℝ) (k i : Fin d ⊕ Fin d) :
    (quadDiffCol d γ k).ofLp i = quadDiffMatrix d γ i k := rfl

@[simp] theorem quadDiffCol_apply_inl (d : ℕ) (γ : ℝ) (k : Fin d ⊕ Fin d) (i : Fin d) :
    (quadDiffCol d γ k).ofLp (Sum.inl i) = 0 := by
  rcases k with j | j <;> rfl

@[simp] theorem quadDiffCol_inl (d : ℕ) (γ : ℝ) (j : Fin d) :
    quadDiffCol d γ (Sum.inl j) = 0 := by
  ext s; rcases s with i | i <;> simp [quadDiffCol]

@[simp] theorem quadDiffCol_inr (d : ℕ) (γ : ℝ) (j : Fin d) :
    quadDiffCol d γ (Sum.inr j) =
      √(2 * γ) • EuclideanSpace.basisFun (Fin d ⊕ Fin d) ℝ (Sum.inr j) := by
  ext s; rcases s with i | i <;> simp [quadDiffCol, Matrix.one_apply, eq_comm]

theorem lambdaMinus_def (α γ : ℝ) :
    lambdaMinus α γ = -γ / 2 - √(γ ^ 2 - 4 * α) / 2 := rfl

theorem lambdaPlus_def (α γ : ℝ) :
    lambdaPlus α γ = -γ / 2 + √(γ ^ 2 - 4 * α) / 2 := rfl

theorem quadDiffMatrix_mul_transpose (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    quadDiffMatrix d γ * (quadDiffMatrix d γ)ᵀ = blockMatrix 0 0 0 ((2 * γ) • 1) := by
  rw [quadDiffMatrix_def, blockMatrix_transpose, blockMatrix_mul]
  simp only [Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_mul_smul_comm, mul_one,
    Real.mul_self_sqrt (by positivity : 0 ≤ 2 * γ)]

theorem sum_quadDiffCol_mul_eq (d : ℕ) (γ : ℝ) (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (i j : Fin d ⊕ Fin d) :
    ∑ k : Fin d ⊕ Fin d, (M.mulVec (quadDiffCol d γ k).ofLp) i *
        (M.mulVec (quadDiffCol d γ k).ofLp) j =
      (M * quadDiffMatrix d γ * (quadDiffMatrix d γ)ᵀ * Mᵀ) i j := by
  simp only [Matrix.mulVec, dotProduct, quadDiffCol_apply]
  have h1 : ∀ k, (∑ a, M i a * quadDiffMatrix d γ a k) * (∑ b, M j b * quadDiffMatrix d γ b k) =
      (M * quadDiffMatrix d γ) i k * ((quadDiffMatrix d γ)ᵀ * Mᵀ) k j := fun k ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  simp_rw [h1, ← Matrix.mul_apply, Matrix.mul_assoc]

theorem lambdaMinus_add_lambdaPlus (α γ : ℝ) :
    lambdaMinus α γ + lambdaPlus α γ = -γ := by
  dsimp only [lambdaMinus, lambdaPlus]; ring

theorem lambdaMinus_mul_lambdaPlus {α γ : ℝ} (hdisc : 4 * α ≤ γ ^ 2) :
    lambdaMinus α γ * lambdaPlus α γ = α := by
  dsimp only [lambdaMinus, lambdaPlus]
  have hsq : √(γ ^ 2 - 4 * α) ^ 2 = γ ^ 2 - 4 * α := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  nlinarith

theorem lambdaPlus_sub_lambdaMinus (α γ : ℝ) :
    lambdaPlus α γ - lambdaMinus α γ = √(γ ^ 2 - 4 * α) := by
  dsimp only [lambdaMinus, lambdaPlus]; ring

theorem lambdaMinus_sq {α γ : ℝ} (hdisc : 4 * α ≤ γ ^ 2) :
    lambdaMinus α γ ^ 2 = -γ * lambdaMinus α γ - α := by
  dsimp only [lambdaMinus]
  have hsq : √(γ ^ 2 - 4 * α) ^ 2 = γ ^ 2 - 4 * α := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  nlinarith

theorem lambdaPlus_sq {α γ : ℝ} (hdisc : 4 * α ≤ γ ^ 2) :
    lambdaPlus α γ ^ 2 = -γ * lambdaPlus α γ - α := by
  dsimp only [lambdaPlus]
  have hsq : √(γ ^ 2 - 4 * α) ^ 2 = γ ^ 2 - 4 * α := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  nlinarith

theorem lambdaMinus_lt_lambdaPlus {α γ : ℝ} (hdisc : 4 * α < γ ^ 2) :
    lambdaMinus α γ < lambdaPlus α γ := by
  have hs : 0 < √(γ ^ 2 - 4 * α) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  dsimp only [lambdaMinus, lambdaPlus]; linarith

theorem lambdaPlus_nonpos {α γ : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    lambdaPlus α γ ≤ 0 := by
  dsimp only [lambdaPlus]
  have hs : √(γ ^ 2 - 4 * α) ≤ γ := by
    calc √(γ ^ 2 - 4 * α) ≤ √(γ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = γ := Real.sqrt_sq hγ
  linarith

theorem lambdaPlus_neg_of_pos {α γ : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    lambdaPlus α γ < 0 := by
  dsimp only [lambdaPlus]
  rcases le_or_gt (γ ^ 2 - 4 * α) 0 with hle | hpos
  · rw [Real.sqrt_eq_zero_of_nonpos hle]; linarith
  · have hs : √(γ ^ 2 - 4 * α) < γ := by
      calc √(γ ^ 2 - 4 * α) < √(γ ^ 2) := Real.sqrt_lt_sqrt hpos.le (by linarith)
        _ = γ := Real.sqrt_sq hγ.le
    linarith

theorem lambdaMinus_neg {α γ : ℝ} (hγ : 0 < γ) : lambdaMinus α γ < 0 := by
  dsimp only [lambdaMinus]
  have hs : 0 ≤ √(γ ^ 2 - 4 * α) := Real.sqrt_nonneg _
  linarith

theorem lambdaMinus_zero_left {γ : ℝ} (hγ : 0 ≤ γ) : lambdaMinus 0 γ = -γ := by
  simp [lambdaMinus, Real.sqrt_sq hγ]; ring

theorem lambdaPlus_zero_left {γ : ℝ} (hγ : 0 ≤ γ) : lambdaPlus 0 γ = 0 := by
  simp [lambdaPlus, Real.sqrt_sq hγ]; ring

/-- Any phase-space vector $\Delta z = (\Delta x, \Delta v)$ satisfying
$\lambda_- \Delta x - \Delta v = 0$ lies in the $\lambda_-$-eigenspace of
`quadDriftMatrix d α γ`. -/
theorem quadDriftMatrix_mulVec_eigenvector {d : ℕ} {α γ : ℝ} (hdisc : 4 * α ≤ γ ^ 2)
    (Δx Δv : EuclideanSpace ℝ (Fin d)) (heig : lambdaMinus α γ • Δx - Δv = 0) :
    (quadDriftMatrix d α γ).toEuclideanLin (mkPhase Δx Δv) =
      lambdaMinus α γ • mkPhase Δx Δv := by
  have hv : Δv = lambdaMinus α γ • Δx := (sub_eq_zero.mp heig).symm
  rw [quadDriftMatrix_def, blockMatrix_toEuclideanLin_mkPhase, mkPhase_smul]
  refine congr_arg₂ mkPhase ?_ ?_
  · ext i; simp [hv]
  · ext i
    have hsq := lambdaMinus_sq hdisc
    simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hv]
    linear_combination -Δx.ofLp i * hsq

end MatricesAndEigenvalues

/-! ### 2. Transition Semigroup $e^{tA}$ and Covariance Matrix $\Sigma_t$ -/

section TransitionAndCovariance

/-- Deterministic transition matrix $e^{tA}$ of the quadratic kinetic Langevin SDE. -/
@[expose] def kineticTransitionMatrix (d : ℕ) (α γ t : ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  NormedSpace.exp (t • quadDriftMatrix d α γ)

/-- Covariance matrix $\Sigma_t = \int_0^t e^{sA} B B^\top e^{sA^\top}\,ds$ of the quadratic
kinetic Langevin SDE at time $t$. -/
@[expose] def kineticCovMatrix (d : ℕ) (α γ t : ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t,
    (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
      (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ) i j

/-- Scalar position-block variance $\sigma_t^{xx}$ of `kineticCovMatrix d α γ t` in the
overdamped regime $4\alpha < \gamma^2$:
$$\sigma_t^{xx} = 2\gamma \int_0^t
\left(\frac{e^{\lambda_+ s} - e^{\lambda_- s}}{\lambda_+ - \lambda_-}\right)^2 ds.$$ -/
def kineticCovPosVar (α γ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    2 * γ * ((Real.exp (lambdaPlus α γ * s) - Real.exp (lambdaMinus α γ * s)) /
      (lambdaPlus α γ - lambdaMinus α γ)) ^ 2

theorem kineticTransitionMatrix_def (d : ℕ) (α γ t : ℝ) :
    kineticTransitionMatrix d α γ t = NormedSpace.exp (t • quadDriftMatrix d α γ) := rfl

theorem kineticTransitionMatrix_apply (d : ℕ) (α γ t : ℝ) (i j : Fin d ⊕ Fin d) :
    kineticTransitionMatrix d α γ t i j = (NormedSpace.exp (t • quadDriftMatrix d α γ)) i j :=
  rfl

theorem kineticCovMatrix_def (d : ℕ) (α γ t : ℝ) :
    kineticCovMatrix d α γ t = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t,
      (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
        (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ) i j := rfl

theorem kineticCovMatrix_apply (d : ℕ) (α γ t : ℝ) (i j : Fin d ⊕ Fin d) :
    kineticCovMatrix d α γ t i j = ∫ s in (0 : ℝ)..t,
      (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
        (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ) i j := rfl

theorem kineticCovPosVar_def (α γ t : ℝ) :
    kineticCovPosVar α γ t = ∫ s in (0 : ℝ)..t,
      2 * γ * ((Real.exp (lambdaPlus α γ * s) - Real.exp (lambdaMinus α γ * s)) /
        (lambdaPlus α γ - lambdaMinus α γ)) ^ 2 := by rfl

private def entryCLM {n : Type*} [Fintype n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  open scoped Matrix.Norms.L2Operator in
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

lemma hasDerivAt_exp_smul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  open scoped Matrix.Norms.L2Operator in
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (_root_.hasDerivAt_exp_smul_const' A t)

lemma hasDerivAt_exp_smul_right_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  open scoped Matrix.Norms.L2Operator in
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (_root_.hasDerivAt_exp_smul_const A t)

private lemma exp_smul_eq_of_ode {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : ℝ → Matrix n n ℝ) (h0 : M 0 = 1)
    (hd : ∀ t i j, HasDerivAt (fun s ↦ M s i j) ((A * M t) i j) t) (t : ℝ) :
    NormedSpace.exp (t • A) = M t := by
  have hg_const : ∀ i j s, (NormedSpace.exp ((-s) • A) * M s) i j = (1 : Matrix n n ℝ) i j := by
    intro i j s
    have hderiv : ∀ r : ℝ, HasDerivAt
        (fun u ↦ (NormedSpace.exp ((-u) • A) * M u) i j) 0 r := by
      intro r
      have hexp_d : ∀ a b, HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A)) a b)
          ((-(NormedSpace.exp ((-r) • A) * A)) a b) r := by
        intro a b
        have heq : (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A)) a b) =
            fun u : ℝ ↦ (NormedSpace.exp (u • (-A))) a b := by
          ext u; rw [neg_smul, smul_neg]
        rw [heq]
        convert hasDerivAt_exp_smul_right_apply (-A) r a b using 1
        simp [neg_smul, smul_neg]
      simp_rw [Matrix.mul_apply]
      have hsum : HasDerivAt
          (fun u : ℝ ↦ ∑ k : n, (NormedSpace.exp ((-u) • A)) i k * M u k j)
          (∑ k : n, ((-(NormedSpace.exp ((-r) • A) * A)) i k * M r k j +
            (NormedSpace.exp ((-r) • A)) i k * (A * M r) k j)) r :=
        HasDerivAt.fun_sum fun k _ ↦ (hexp_d i k).mul (hd r k j)
      convert hsum using 1
      have hmat : -(NormedSpace.exp ((-r) • A) * A) * M r +
          NormedSpace.exp ((-r) • A) * (A * M r) = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
      have hzero : (-(NormedSpace.exp ((-r) • A) * A) * M r +
          NormedSpace.exp ((-r) • A) * (A * M r)) i j = 0 := by
        rw [hmat, Matrix.zero_apply]
      simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hzero.symm
    have h0' : (NormedSpace.exp ((-(0 : ℝ)) • A) * M 0) i j = (1 : Matrix n n ℝ) i j := by
      simp [h0]
    exact (is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) s 0).trans h0'
  have hg_eq : NormedSpace.exp ((-t) • A) * M t = 1 := Matrix.ext fun i j ↦ hg_const i j t
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    have hcomm : Commute (t • A) ((-t) • A) :=
      (Commute.refl A).smul_left t |>.smul_right (-t)
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc NormedSpace.exp (t • A)
      = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * M t) :=
        by rw [hg_eq, Matrix.mul_one]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * M t := by
        simp only [Matrix.mul_assoc]
    _ = M t := by rw [hinv, Matrix.one_mul]

@[simp] theorem kineticTransitionMatrix_zero (d : ℕ) (α γ : ℝ) :
    kineticTransitionMatrix d α γ 0 = 1 := by
  simp [kineticTransitionMatrix]

theorem kineticTransitionMatrix_add (d : ℕ) (α γ s t : ℝ) :
    kineticTransitionMatrix d α γ (s + t) =
      kineticTransitionMatrix d α γ s * kineticTransitionMatrix d α γ t := by
  rw [kineticTransitionMatrix, add_smul, Matrix.exp_add_of_commute _ _
    ((Commute.refl (quadDriftMatrix d α γ)).smul_left s |>.smul_right t)]
  rfl

theorem kineticTransitionMatrix_sub (d : ℕ) (α γ s t : ℝ) :
    kineticTransitionMatrix d α γ (s - t) =
      kineticTransitionMatrix d α γ s * kineticTransitionMatrix d α γ (-t) := by
  rw [sub_eq_add_neg, kineticTransitionMatrix_add]

theorem hasDerivAt_kineticTransitionMatrix_apply (d : ℕ) (α γ t : ℝ) (i j : Fin d ⊕ Fin d) :
    HasDerivAt (fun s ↦ kineticTransitionMatrix d α γ s i j)
      ((quadDriftMatrix d α γ * kineticTransitionMatrix d α γ t) i j) t :=
  hasDerivAt_exp_smul_apply (quadDriftMatrix d α γ) t i j

theorem hasDerivAt_kineticTransitionMatrix_right_apply (d : ℕ) (α γ t : ℝ)
    (i j : Fin d ⊕ Fin d) :
    HasDerivAt (fun s ↦ kineticTransitionMatrix d α γ s i j)
      ((kineticTransitionMatrix d α γ t * quadDriftMatrix d α γ) i j) t :=
  hasDerivAt_exp_smul_right_apply (quadDriftMatrix d α γ) t i j

private lemma continuous_kineticTransitionMatrix_apply_aux (d : ℕ) (α γ : ℝ)
    (i j : Fin d ⊕ Fin d) :
    Continuous (fun s : ℝ ↦ kineticTransitionMatrix d α γ s i j) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_kineticTransitionMatrix_apply d α γ s i j).continuousAt

/-- If $\lambda_- \Delta x - \Delta v = 0$, then
$e^{tA} \begin{pmatrix} \Delta x \\ \Delta v \end{pmatrix} =
e^{\lambda_- t} \begin{pmatrix} \Delta x \\ \Delta v \end{pmatrix}$. -/
theorem kineticTransitionMatrix_lambdaMinus_eigenvector {d : ℕ} {α γ : ℝ}
    (hdisc : 4 * α ≤ γ ^ 2) (t : ℝ) (Δx Δv : EuclideanSpace ℝ (Fin d))
    (heig : lambdaMinus α γ • Δx - Δv = 0) :
    (kineticTransitionMatrix d α γ t).toEuclideanLin (mkPhase Δx Δv) =
      Real.exp (lambdaMinus α γ * t) • mkPhase Δx Δv := by
  set z : PhaseSpace d := mkPhase Δx Δv
  set μ : ℝ := lambdaMinus α γ
  have heig_mv : (quadDriftMatrix d α γ).mulVec z.ofLp = μ • z.ofLp := by
    have hlin := congrArg WithLp.ofLp (quadDriftMatrix_mulVec_eigenvector hdisc Δx Δv heig)
    ext i
    simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, z, μ] using congrFun hlin i
  have hcoord : ∀ i, ((kineticTransitionMatrix d α γ t).mulVec z.ofLp) i =
      Real.exp (μ * t) * z.ofLp i := by
    intro i
    have hderiv : ∀ r : ℝ, HasDerivAt
        (fun s ↦ Real.exp (-μ * s) * ((kineticTransitionMatrix d α γ s).mulVec z.ofLp) i) 0 r := by
      intro r
      have hexp := hasDerivAt_exp_const_mul (-μ) r
      have hmv : HasDerivAt (fun s : ℝ ↦ ((kineticTransitionMatrix d α γ s).mulVec z.ofLp) i)
          ((kineticTransitionMatrix d α γ r * quadDriftMatrix d α γ).mulVec z.ofLp i) r := by
        simp_rw [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_kineticTransitionMatrix_right_apply d α γ r i k).mul_const (z.ofLp k)
      have hprod := hexp.mul hmv
      convert hprod using 1
      rw [← Matrix.mulVec_mulVec, heig_mv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have h0 : Real.exp (-μ * 0) * ((kineticTransitionMatrix d α γ 0).mulVec z.ofLp) i =
        z.ofLp i := by simp
    have hconst := (is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0).trans h0
    calc ((kineticTransitionMatrix d α γ t).mulVec z.ofLp) i
        = Real.exp (μ * t) *
            (Real.exp (-μ * t) * ((kineticTransitionMatrix d α γ t).mulVec z.ofLp) i) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (μ * t) * z.ofLp i := by rw [hconst]
  ext s; exact hcoord s

/-- Explicit block formula for $e^{tA}$ in the free case $\alpha = 0, \gamma > 0$. -/
theorem kineticTransitionMatrix_eq_of_alpha_zero {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    kineticTransitionMatrix d 0 γ t =
      blockMatrix 1 ((γ⁻¹ * (1 - Real.exp (-γ * t))) • 1) 0 (Real.exp (-γ * t) • 1) := by
  let M : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := fun s ↦
    blockMatrix 1 ((γ⁻¹ * (1 - Real.exp (-γ * s))) • 1) 0 (Real.exp (-γ * s) • 1)
  refine exp_smul_eq_of_ode (quadDriftMatrix d 0 γ) M (by simp [M]) (fun r i j ↦ ?_) t
  have hexp := hasDerivAt_exp_const_mul (-γ) r
  have h12 : HasDerivAt (fun s : ℝ ↦ γ⁻¹ * (1 - Real.exp (-γ * s))) (Real.exp (-γ * r)) r :=
    (((hasDerivAt_const r (1 : ℝ)).sub hexp).const_mul γ⁻¹).congr_deriv
      (by field_simp [hγ.ne']; ring)
  have hprod : quadDriftMatrix d 0 γ * M r =
      blockMatrix 0 (Real.exp (-γ * r) • 1) 0 ((-γ * Real.exp (-γ * r)) • 1) := by
    rw [quadDriftMatrix_def, blockMatrix_mul]
    simp only [neg_zero, zero_smul, Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_zero,
      Matrix.mul_one, smul_mul_smul_comm]
  rw [hprod]
  rcases i with i | i <;> rcases j with j | j
  · simp [M, hasDerivAt_const]
  · simp only [M, blockMatrix_apply_inl_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs <;> [exact h12; exact hasDerivAt_const r 0]
  · simp [M, hasDerivAt_const]
  · simp only [M, blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs <;> [exact hexp; exact hasDerivAt_const r 0]

/-- Explicit spectral block decomposition of $e^{tA}$ in the overdamped regime
$4\alpha < \gamma^2$. -/
theorem kineticTransitionMatrix_eq_spectral {d : ℕ} {α γ : ℝ} (hdisc : 4 * α < γ ^ 2) (t : ℝ) :
    kineticTransitionMatrix d α γ t =
      let μ₁ := lambdaMinus α γ
      let μ₂ := lambdaPlus α γ
      let Δ := μ₂ - μ₁
      blockMatrix
        (((μ₂ * Real.exp (μ₁ * t) - μ₁ * Real.exp (μ₂ * t)) / Δ) • 1)
        (((Real.exp (μ₂ * t) - Real.exp (μ₁ * t)) / Δ) • 1)
        (((μ₁ * μ₂ * (Real.exp (μ₁ * t) - Real.exp (μ₂ * t))) / Δ) • 1)
        (((μ₂ * Real.exp (μ₂ * t) - μ₁ * Real.exp (μ₁ * t)) / Δ) • 1) := by
  set μ₁ := lambdaMinus α γ
  set μ₂ := lambdaPlus α γ
  set Δ := μ₂ - μ₁
  have hΔ : Δ ≠ 0 := (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hdisc)).ne'
  have hsum : μ₁ + μ₂ = -γ := lambdaMinus_add_lambdaPlus α γ
  have hmul : μ₁ * μ₂ = α := lambdaMinus_mul_lambdaPlus hdisc.le
  have hsq₁ : μ₁ ^ 2 = -γ * μ₁ - α := lambdaMinus_sq hdisc.le
  have hsq₂ : μ₂ ^ 2 = -γ * μ₂ - α := lambdaPlus_sq hdisc.le
  let M : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := fun s ↦
    blockMatrix
      (((μ₂ * Real.exp (μ₁ * s) - μ₁ * Real.exp (μ₂ * s)) / Δ) • 1)
      (((Real.exp (μ₂ * s) - Real.exp (μ₁ * s)) / Δ) • 1)
      (((μ₁ * μ₂ * (Real.exp (μ₁ * s) - Real.exp (μ₂ * s))) / Δ) • 1)
      (((μ₂ * Real.exp (μ₂ * s) - μ₁ * Real.exp (μ₁ * s)) / Δ) • 1)
  have h0 : M 0 = 1 := by
    have h11 : (μ₂ - μ₁) / Δ = 1 := div_self hΔ
    simp [M, h11, blockMatrix_one]
  refine exp_smul_eq_of_ode (quadDriftMatrix d α γ) M h0 (fun r i j ↦ ?_) t
  have he₁ := hasDerivAt_exp_const_mul μ₁ r
  have he₂ := hasDerivAt_exp_const_mul μ₂ r
  have hd11 : HasDerivAt (fun s : ℝ ↦ (μ₂ * Real.exp (μ₁ * s) - μ₁ * Real.exp (μ₂ * s)) / Δ)
      ((μ₁ * μ₂ * (Real.exp (μ₁ * r) - Real.exp (μ₂ * r))) / Δ) r :=
    (((he₁.const_mul μ₂).sub (he₂.const_mul μ₁)).div_const Δ).congr_deriv (by ring)
  have hd12 : HasDerivAt (fun s : ℝ ↦ (Real.exp (μ₂ * s) - Real.exp (μ₁ * s)) / Δ)
      ((μ₂ * Real.exp (μ₂ * r) - μ₁ * Real.exp (μ₁ * r)) / Δ) r :=
    (he₂.sub he₁).div_const Δ
  have hd21 : HasDerivAt
      (fun s : ℝ ↦ (μ₁ * μ₂ * (Real.exp (μ₁ * s) - Real.exp (μ₂ * s))) / Δ)
      ((-α * ((μ₂ * Real.exp (μ₁ * r) - μ₁ * Real.exp (μ₂ * r)) / Δ) +
        -γ * ((μ₁ * μ₂ * (Real.exp (μ₁ * r) - Real.exp (μ₂ * r))) / Δ))) r := by
    refine (((he₁.sub he₂).const_mul (μ₁ * μ₂)).div_const Δ).congr_deriv ?_
    field_simp [hΔ]
    linear_combination (-μ₂ * Real.exp (μ₁ * r) + μ₁ * Real.exp (μ₂ * r)) * hmul +
      (μ₁ * μ₂ * (Real.exp (μ₁ * r) - Real.exp (μ₂ * r))) * hsum
  have hd22 : HasDerivAt
      (fun s : ℝ ↦ (μ₂ * Real.exp (μ₂ * s) - μ₁ * Real.exp (μ₁ * s)) / Δ)
      ((-α * ((Real.exp (μ₂ * r) - Real.exp (μ₁ * r)) / Δ) +
        -γ * ((μ₂ * Real.exp (μ₂ * r) - μ₁ * Real.exp (μ₁ * r)) / Δ))) r := by
    refine (((he₂.const_mul μ₂).sub (he₁.const_mul μ₁)).div_const Δ).congr_deriv ?_
    field_simp [hΔ]
    simp only [mul_comm r]
    linear_combination Real.exp (μ₂ * r) * hsq₂ - Real.exp (μ₁ * r) * hsq₁
  have hprod : quadDriftMatrix d α γ * M r =
      blockMatrix
        (((μ₁ * μ₂ * (Real.exp (μ₁ * r) - Real.exp (μ₂ * r))) / Δ) • 1)
        (((μ₂ * Real.exp (μ₂ * r) - μ₁ * Real.exp (μ₁ * r)) / Δ) • 1)
        ((-α * ((μ₂ * Real.exp (μ₁ * r) - μ₁ * Real.exp (μ₂ * r)) / Δ) +
          -γ * ((μ₁ * μ₂ * (Real.exp (μ₁ * r) - Real.exp (μ₂ * r))) / Δ)) • 1)
        ((-α * ((Real.exp (μ₂ * r) - Real.exp (μ₁ * r)) / Δ) +
          -γ * ((μ₂ * Real.exp (μ₂ * r) - μ₁ * Real.exp (μ₁ * r)) / Δ)) • 1) := by
    rw [quadDriftMatrix_def, blockMatrix_mul]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, smul_mul_smul_comm, mul_one,
      ← add_smul]
  rw [hprod]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [M, blockMatrix_apply_inl_inl, blockMatrix_apply_inl_inr,
      blockMatrix_apply_inr_inl, blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] <;>
    split_ifs <;> [exact hd11; exact hasDerivAt_const r 0; exact hd12; exact hasDerivAt_const r 0;
      exact hd21; exact hasDerivAt_const r 0; exact hd22; exact hasDerivAt_const r 0]

/-- Position-drift decomposition of $e^{tA} z$ into $e^{\lambda_- t} x$ and the transverse
Ornstein--Uhlenbeck component $x - \lambda_-^{-1} v$ in the overdamped regime
$4\alpha < \gamma^2, \gamma > 0$. -/
theorem posPart_kineticTransitionMatrix_toEuclideanLin (d : ℕ) {α γ : ℝ}
    (hγ : 0 < γ) (hdisc : 4 * α < γ ^ 2) (t : ℝ) (z : PhaseSpace d) :
    posPart ((kineticTransitionMatrix d α γ t).toEuclideanLin z) =
      Real.exp (lambdaMinus α γ * t) • posPart z -
        (lambdaMinus α γ * (Real.exp (lambdaPlus α γ * t) - Real.exp (lambdaMinus α γ * t)) /
          (lambdaPlus α γ - lambdaMinus α γ)) •
          (posPart z - (lambdaMinus α γ)⁻¹ • velPart z) := by
  have hμ₁_ne : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
  have hΔ_ne : lambdaPlus α γ - lambdaMinus α γ ≠ 0 :=
    (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hdisc)).ne'
  conv_lhs => rw [← mkPhase_posPart_velPart z, kineticTransitionMatrix_eq_spectral hdisc t]
  rw [blockMatrix_toEuclideanLin_mkPhase, posPart_mkPhase]
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hμ₁_ne, hΔ_ne]
  ring

@[simp] theorem kineticCovMatrix_zero (d : ℕ) (α γ : ℝ) :
    kineticCovMatrix d α γ 0 = 0 := by
  ext i j; simp [kineticCovMatrix]

theorem kineticCovMatrix_isSymm (d : ℕ) (α γ t : ℝ) :
    (kineticCovMatrix d α γ t).IsSymm := by
  ext i j
  simp only [kineticCovMatrix, Matrix.transpose_apply, Matrix.of_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hsymm : (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
      (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ)ᵀ =
      kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
      (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun hsymm i) j

theorem kineticCovMatrix_isHermitian (d : ℕ) (α γ t : ℝ) :
    (kineticCovMatrix d α γ t).IsHermitian :=
  (Matrix.isHermitian_iff_isSymm).mpr (kineticCovMatrix_isSymm d α γ t)

private lemma continuous_kineticCovIntegrand (d : ℕ) (α γ : ℝ) (i j : Fin d ⊕ Fin d) :
    Continuous (fun s : ℝ ↦ (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
      (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ) i j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine continuous_finsetSum Finset.univ fun a _ ↦ Continuous.mul ?_ ?_
  · refine continuous_finsetSum Finset.univ fun b _ ↦ Continuous.mul ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun c _ ↦
      (continuous_kineticTransitionMatrix_apply_aux d α γ i c).mul continuous_const
  · exact continuous_kineticTransitionMatrix_apply_aux d α γ j a

theorem hasDerivAt_kineticCovMatrix_apply (d : ℕ) (α γ t : ℝ) (i j : Fin d ⊕ Fin d) :
    HasDerivAt (fun s ↦ kineticCovMatrix d α γ s i j)
      ((kineticTransitionMatrix d α γ t * quadDiffMatrix d γ *
        (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ t)ᵀ) i j) t := by
  have hc := continuous_kineticCovIntegrand d α γ i j
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

private lemma quadForm_kineticCovMatrix_eq_integral (d : ℕ) (α γ t : ℝ)
    (z : Fin d ⊕ Fin d → ℝ) :
    star z ⬝ᵥ (kineticCovMatrix d α γ t).mulVec z =
      ∫ s in (0 : ℝ)..t, ∑ k : Fin d ⊕ Fin d,
        ((kineticTransitionMatrix d α γ s * quadDiffMatrix d γ)ᵀ *ᵥ z) k ^ 2 := by
  let f : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ → ℝ := fun i j s ↦
    (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
      (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ) i j
  have hf_cont : ∀ i j, Continuous (f i j) := continuous_kineticCovIntegrand d α γ
  have hint : ∀ i j, IntervalIntegrable (f i j) volume 0 t :=
    fun i j ↦ (hf_cont i j).intervalIntegrable 0 t
  change ∑ i, z i * ∑ j, (∫ s in (0 : ℝ)..t, f i j s) * z j =
    ∫ s in (0 : ℝ)..t, ∑ k : Fin d ⊕ Fin d,
      ((kineticTransitionMatrix d α γ s * quadDiffMatrix d γ)ᵀ *ᵥ z) k ^ 2
  have hinner : ∀ i, z i * (∑ j, (∫ s in (0 : ℝ)..t, f i j s) * z j) =
      ∫ s in (0 : ℝ)..t, ∑ j, z i * (f i j s * z j) := fun i ↦ by
    rw [Finset.mul_sum]
    simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_finsetSum fun j _ ↦
      ((hint i j).mul_const _).const_mul _).symm
  have hsum_eq : (∑ i, z i * ∑ j, (∫ s in (0 : ℝ)..t, f i j s) * z j) =
      ∫ s in (0 : ℝ)..t, ∑ i, ∑ j, z i * (f i j s * z j) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    exact (intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((hf_cont i j).mul continuous_const)).intervalIntegrable 0 t).symm
  rw [hsum_eq]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  let N := kineticTransitionMatrix d α γ s * quadDiffMatrix d γ
  have hM : ∀ i j, f i j s = (N * Nᵀ) i j := fun i j ↦ by
    simp only [f, N, Matrix.transpose_mul, Matrix.mul_assoc]
  simp_rw [hM]
  simp only [N, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ i, ∑ j, z i * ((∑ k, (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ) i k *
        (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ) j k) * z j)
      = ∑ i, ∑ j, ∑ k, (z i * (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ) i k) *
          (z j * (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ) j k) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k, (∑ i, (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ) i k * z i) *
          (∑ j, (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ) j k * z j) := by
        refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem kineticCovMatrix_posSemidef (d : ℕ) (α γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (kineticCovMatrix d α γ t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (kineticCovMatrix_isHermitian d α γ t)
    fun z ↦ ?_
  rw [quadForm_kineticCovMatrix_eq_integral]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

theorem kineticCovMatrix_mono (d : ℕ) (α γ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    kineticCovMatrix d α γ s ≤ kineticCovMatrix d α γ t := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((kineticCovMatrix_isHermitian d α γ t).sub (kineticCovMatrix_isHermitian d α γ s))
    fun z ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, quadForm_kineticCovMatrix_eq_integral,
    quadForm_kineticCovMatrix_eq_integral]
  have hint : ∀ a b, IntervalIntegrable (fun u ↦ ∑ k : Fin d ⊕ Fin d,
      ((kineticTransitionMatrix d α γ u * quadDiffMatrix d γ)ᵀ *ᵥ z) k ^ 2) volume a b := by
    intro a b
    refine Continuous.intervalIntegrable ?_ a b
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul
      (continuous_finsetSum Finset.univ fun c _ ↦
        (continuous_kineticTransitionMatrix_apply_aux d α γ i c).mul continuous_const)
      continuous_const).pow 2
  rw [intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 s)]
  exact intervalIntegral.integral_nonneg hst fun u _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Positive definiteness of $\Sigma_t$ for every $t > 0$ and $\gamma > 0$ (Kalman controllability
rank condition $\mathrm{rank}[B, AB] = 2d$). -/
theorem kineticCovMatrix_posDef (d : ℕ) {α γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    (kineticCovMatrix d α γ t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (kineticCovMatrix_isHermitian d α γ t) fun z hz ↦ ?_
  refine lt_of_le_of_ne ((kineticCovMatrix_posSemidef d α γ ht.le).dotProduct_mulVec_nonneg z)
    fun hzero ↦ hz ?_
  let h : (Fin d ⊕ Fin d) → ℝ → ℝ := fun k s ↦
    ((kineticTransitionMatrix d α γ s * quadDiffMatrix d γ)ᵀ *ᵥ z) k
  let g : ℝ → ℝ := fun s ↦ ∑ k : Fin d ⊕ Fin d, h k s ^ 2
  have hh_deriv : ∀ k s, HasDerivAt (h k)
      (((kineticTransitionMatrix d α γ s * quadDriftMatrix d α γ * quadDiffMatrix d γ)ᵀ *ᵥ z) k)
      s := fun k s ↦ by
    have hrew_h : h k = fun u ↦ ∑ i : Fin d ⊕ Fin d,
        (∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ u i c * quadDiffMatrix d γ c k) *
          z i := by
      ext u; simp [h, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    rw [hrew_h]
    have hinner : ∀ i : Fin d ⊕ Fin d, HasDerivAt
        (fun u ↦ ∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ u i c * quadDiffMatrix d γ c k)
        (∑ c : Fin d ⊕ Fin d,
          (kineticTransitionMatrix d α γ s * quadDriftMatrix d α γ) i c *
            quadDiffMatrix d γ c k) s := fun i ↦
      HasDerivAt.fun_sum fun c _ ↦
        (hasDerivAt_kineticTransitionMatrix_right_apply d α γ s i c).mul_const
          (quadDiffMatrix d γ c k)
    have hsum : HasDerivAt
        (fun u ↦ ∑ i : Fin d ⊕ Fin d,
          (∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ u i c * quadDiffMatrix d γ c k) * z i)
        (∑ i : Fin d ⊕ Fin d,
          (∑ c : Fin d ⊕ Fin d,
            (kineticTransitionMatrix d α γ s * quadDriftMatrix d α γ) i c *
              quadDiffMatrix d γ c k) * z i) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hinner i).mul_const (z i)
    refine hsum.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_iff_continuousAt.mpr fun s ↦ (hh_deriv k s).continuousAt).pow 2
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hint0 : ∫ s in Set.Ioc 0 t, g s = 0 := by
    rw [← intervalIntegral.integral_of_le ht.le]
    exact (quadForm_kineticCovMatrix_eq_integral d α γ t z).symm.trans hzero.symm
  have hae0 : g =ᵐ[volume.restrict (Set.Ioc 0 t)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall hg_nonneg) hg_cont.integrableOn_Ioc).mp hint0
  have hIoo_zero : ∀ s ∈ Set.Ioo 0 t, g s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s) (Ne.symm hne)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_Ioo.inter (hg_cont.isOpen_preimage _ isOpen_Ioi)) s ⟨hs, hpos⟩
    have hmeas_pos : 0 < volume (Metric.ball s r) := Metric.measure_ball_pos volume s hr
    have hsub : Metric.ball s r ⊆ Set.Ioc 0 t :=
      fun y hy ↦ Set.Ioo_subset_Ioc_self (hball hy).1
    have hnull_sub : (volume.restrict (Set.Ioc 0 t)) (Metric.ball s r) = 0 :=
      measure_mono_null (fun y hy ↦ (hball hy).2.ne') hae0
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsub] at hnull_sub
    exact hmeas_pos.ne' hnull_sub
  have hh_Ioo : ∀ k, ∀ s ∈ Set.Ioo 0 t, h k s = 0 := fun k s hs ↦ by
    have hle : h k s ^ 2 ≤ g s :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (h j s)) (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq (hIoo_zero s hs)) (sq_nonneg _))
  have hh0 : ∀ k, h k 0 = 0 := fun k ↦
    tendsto_nhds_unique ((hh_deriv k 0).continuousAt.continuousWithinAt)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht) fun s hs ↦ (hh_Ioo k s hs).symm))
  have hh'0 : ∀ k,
      ((quadDriftMatrix d α γ * quadDiffMatrix d γ)ᵀ *ᵥ z) k = 0 := by
    intro k
    let h' : ℝ → ℝ := fun s ↦
      ((kineticTransitionMatrix d α γ s * quadDriftMatrix d α γ * quadDiffMatrix d γ)ᵀ *ᵥ z) k
    have hh'_cont : Continuous h' := by
      simp only [h', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul
        (continuous_finsetSum Finset.univ fun c _ ↦ Continuous.mul
          (continuous_finsetSum Finset.univ fun b _ ↦
            (continuous_kineticTransitionMatrix_apply_aux d α γ i b).mul continuous_const)
          continuous_const)
        continuous_const
    have hh'_Ioo : ∀ s ∈ Set.Ioo 0 t, h' s = 0 := fun s hs ↦ by
      have hev : h k =ᶠ[𝓝 s] 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) (hh_Ioo k)
      have hd_eq : deriv (h k) s = h' s := (hh_deriv k s).deriv
      rw [← hd_eq, hev.deriv_eq]
      exact deriv_const s (0 : ℝ)
    have h0_val := tendsto_nhds_unique hh'_cont.continuousWithinAt
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht) fun s hs ↦ (hh'_Ioo s hs).symm))
    simpa [h'] using h0_val
  have hsqrt_ne : √(2 * γ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod_mat : quadDriftMatrix d α γ * quadDiffMatrix d γ =
      blockMatrix 0 (√(2 * γ) • 1) 0 ((-γ * √(2 * γ)) • 1) := by
    rw [quadDriftMatrix_def, quadDiffMatrix_def, blockMatrix_mul]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, smul_mul_smul_comm, mul_one]
  ext s; rcases s with i | i
  · have h2 := hh'0 (Sum.inr i)
    have h1 := hh0 (Sum.inr i)
    simp only [h, kineticTransitionMatrix_zero, Matrix.one_mul, quadDiffMatrix_def,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      blockMatrix_apply_inl_inr, blockMatrix_apply_inr_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    have hzi : z (Sum.inr i) = 0 := (mul_eq_zero.mp h1).resolve_left hsqrt_ne
    rw [hprod_mat] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      blockMatrix_apply_inl_inr, blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hzi, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hsqrt_ne
  · have h1 := hh0 (Sum.inr i)
    simp only [h, kineticTransitionMatrix_zero, Matrix.one_mul, quadDiffMatrix_def,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      blockMatrix_apply_inl_inr, blockMatrix_apply_inr_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact (mul_eq_zero.mp h1).resolve_left hsqrt_ne

private lemma kineticCovIntegrand_eq_spectral (d : ℕ) {α γ : ℝ} (hγ : 0 ≤ γ)
    (hdisc : 4 * α < γ ^ 2) (s : ℝ) :
    let μ₁ := lambdaMinus α γ
    let μ₂ := lambdaPlus α γ
    let Δ := μ₂ - μ₁
    let φ₁ := (Real.exp (μ₂ * s) - Real.exp (μ₁ * s)) / Δ
    let φ₂ := (μ₂ * Real.exp (μ₂ * s) - μ₁ * Real.exp (μ₁ * s)) / Δ
    kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
      (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ =
      blockMatrix ((2 * γ * φ₁ ^ 2) • 1) ((2 * γ * φ₁ * φ₂) • 1)
        ((2 * γ * φ₁ * φ₂) • 1) ((2 * γ * φ₂ ^ 2) • 1) := by
  intro μ₁ μ₂ Δ φ₁ φ₂
  rw [kineticTransitionMatrix_eq_spectral hdisc s,
    Matrix.mul_assoc _ (quadDiffMatrix d γ) (quadDiffMatrix d γ)ᵀ,
    quadDiffMatrix_mul_transpose d hγ]
  simp only [blockMatrix_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, blockMatrix_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, smul_mul_smul_comm]
  have h11 : (φ₁ * (2 * γ) * φ₁) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (2 * γ * φ₁ ^ 2) • 1 := by congr 1; ring
  have h12 : (φ₁ * (2 * γ) * φ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (2 * γ * φ₁ * φ₂) • 1 := by congr 1; ring
  have h21 : (φ₂ * (2 * γ) * φ₁) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (2 * γ * φ₁ * φ₂) • 1 := by congr 1; ring
  have h22 : (φ₂ * (2 * γ) * φ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (2 * γ * φ₂ ^ 2) • 1 := by congr 1; ring
  change blockMatrix ((φ₁ * (2 * γ) * φ₁) • 1) ((φ₁ * (2 * γ) * φ₂) • 1)
    ((φ₂ * (2 * γ) * φ₁) • 1) ((φ₂ * (2 * γ) * φ₂) • 1) = _
  rw [h11, h12, h21, h22]

/-- The top-left position block of `kineticCovMatrix d α γ t` in the overdamped regime
$4\alpha < \gamma^2, \gamma \ge 0$ equals `kineticCovPosVar α γ t • 1`. -/
theorem kineticCovMatrix_inl_inl (d : ℕ) {α γ : ℝ} (hγ : 0 ≤ γ) (hdisc : 4 * α < γ ^ 2)
    (t : ℝ) (i j : Fin d) :
    kineticCovMatrix d α γ t (Sum.inl i) (Sum.inl j) =
      (kineticCovPosVar α γ t • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
  rw [kineticCovMatrix_apply]
  have hcongr : ∀ s : ℝ,
      (kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
        (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ) (Sum.inl i) (Sum.inl j) =
      if i = j then
        2 * γ * ((Real.exp (lambdaPlus α γ * s) - Real.exp (lambdaMinus α γ * s)) /
          (lambdaPlus α γ - lambdaMinus α γ)) ^ 2
      else 0 := fun s ↦ by
    rw [kineticCovIntegrand_eq_spectral d hγ hdisc s]
    simp [Matrix.one_apply]
  simp_rw [hcongr]
  by_cases hij : i = j
  · simp [hij, kineticCovPosVar_def]
  · simp [hij]

theorem kineticCovMatrix_inl_inl_diag (d : ℕ) {α γ : ℝ} (hγ : 0 ≤ γ) (hdisc : 4 * α < γ ^ 2)
    (t : ℝ) (i : Fin d) :
    kineticCovMatrix d α γ t (Sum.inl i) (Sum.inl i) = kineticCovPosVar α γ t := by
  simp [kineticCovMatrix_inl_inl d hγ hdisc t i i]

/-- Explicit block formula for $\Sigma_t$ in the free case $\alpha = 0, \gamma > 0$. -/
theorem kineticCovMatrix_eq_of_alpha_zero {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    kineticCovMatrix d 0 γ t =
      blockMatrix
        ((2 * γ⁻¹ * t - 4 * γ⁻¹ ^ 2 * (1 - Real.exp (-γ * t)) +
          γ⁻¹ ^ 2 * (1 - Real.exp (-2 * γ * t))) • 1)
        ((γ⁻¹ * (1 - Real.exp (-γ * t)) ^ 2) • 1)
        ((γ⁻¹ * (1 - Real.exp (-γ * t)) ^ 2) • 1)
        ((1 - Real.exp (-2 * γ * t)) • 1) := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hintegrand : ∀ s : ℝ,
      kineticTransitionMatrix d 0 γ s * quadDiffMatrix d γ *
        (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d 0 γ s)ᵀ =
      blockMatrix
        ((2 * γ⁻¹ * (1 - Real.exp (-γ * s)) ^ 2) • 1)
        ((2 * (1 - Real.exp (-γ * s)) * Real.exp (-γ * s)) • 1)
        ((2 * (1 - Real.exp (-γ * s)) * Real.exp (-γ * s)) • 1)
        ((2 * γ * Real.exp (-2 * γ * s)) • 1) := fun s ↦ by
    rw [kineticTransitionMatrix_eq_of_alpha_zero hγ s,
      Matrix.mul_assoc _ (quadDiffMatrix d γ) (quadDiffMatrix d γ)ᵀ,
      quadDiffMatrix_mul_transpose d hγ.le]
    simp only [blockMatrix_transpose, Matrix.transpose_zero, Matrix.transpose_smul,
      Matrix.transpose_one, blockMatrix_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, smul_mul_smul_comm]
    have hexp2 : Real.exp (-γ * s) * Real.exp (-γ * s) = Real.exp (-2 * γ * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h11 : (γ⁻¹ * (1 - Real.exp (-γ * s)) * (2 * γ) * (γ⁻¹ * (1 - Real.exp (-γ * s)))) •
        (1 : Matrix (Fin d) (Fin d) ℝ) = (2 * γ⁻¹ * (1 - Real.exp (-γ * s)) ^ 2) • 1 := by
      congr 1; field_simp
    have h12 : (γ⁻¹ * (1 - Real.exp (-γ * s)) * (2 * γ) * Real.exp (-γ * s)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) =
        (2 * (1 - Real.exp (-γ * s)) * Real.exp (-γ * s)) • 1 := by
      congr 1; field_simp
    have h21 : (Real.exp (-γ * s) * (2 * γ) * (γ⁻¹ * (1 - Real.exp (-γ * s)))) •
        (1 : Matrix (Fin d) (Fin d) ℝ) =
        (2 * (1 - Real.exp (-γ * s)) * Real.exp (-γ * s)) • 1 := by
      congr 1; field_simp
    have h22 : (Real.exp (-γ * s) * (2 * γ) * Real.exp (-γ * s)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) = (2 * γ * Real.exp (-2 * γ * s)) • 1 := by
      congr 1; rw [← hexp2]; ring
    rw [h11, h12, h21, h22]
  have hc11 : Continuous (fun s : ℝ ↦ 2 * γ⁻¹ * (1 - Real.exp (-γ * s)) ^ 2) := by fun_prop
  have hc12 : Continuous (fun s : ℝ ↦ 2 * (1 - Real.exp (-γ * s)) * Real.exp (-γ * s)) := by
    fun_prop
  have hc22 : Continuous (fun s : ℝ ↦ 2 * γ * Real.exp (-2 * γ * s)) := by fun_prop
  have hd11 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * γ⁻¹ * u - 4 * γ⁻¹ ^ 2 * (1 - Real.exp (-γ * u)) +
      γ⁻¹ ^ 2 * (1 - Real.exp (-2 * γ * u))) (2 * γ⁻¹ * (1 - Real.exp (-γ * s)) ^ 2) s := by
    intro s
    have he1 := hasDerivAt_exp_const_mul (-γ) s
    have he2 := hasDerivAt_exp_const_mul (-2 * γ) s
    have hexp2 : Real.exp (-2 * γ * s) = Real.exp (-γ * s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine (((hasDerivAt_id s |>.const_mul (2 * γ⁻¹)).sub
      (((hasDerivAt_const s (1 : ℝ)).sub he1).const_mul (4 * γ⁻¹ ^ 2))).add
      (((hasDerivAt_const s (1 : ℝ)).sub he2).const_mul (γ⁻¹ ^ 2))).congr_deriv ?_
    rw [hexp2]; field_simp; ring
  have hd12 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ γ⁻¹ * (1 - Real.exp (-γ * u)) ^ 2)
      (2 * (1 - Real.exp (-γ * s)) * Real.exp (-γ * s)) s := by
    intro s
    have he1 := hasDerivAt_exp_const_mul (-γ) s
    refine ((((hasDerivAt_const s (1 : ℝ)).sub he1).pow 2).const_mul γ⁻¹).congr_deriv ?_
    simp only [Pi.sub_apply]; field_simp; ring
  have hd22 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-2 * γ * u))
      (2 * γ * Real.exp (-2 * γ * s)) s := by
    intro s
    have he2 := hasDerivAt_exp_const_mul (-2 * γ) s
    exact ((hasDerivAt_const s (1 : ℝ)).sub he2).congr_deriv (by ring)
  ext i j
  simp only [kineticCovMatrix, Matrix.of_apply, hintegrand]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [blockMatrix_apply_inl_inl, blockMatrix_apply_inl_inr,
      blockMatrix_apply_inr_inl, blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] <;>
    split_ifs
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd11 s) (hc11.intervalIntegrable 0 t)
  · simp
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd12 s) (hc12.intervalIntegrable 0 t)
  · simp
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd12 s) (hc12.intervalIntegrable 0 t)
  · simp
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd22 s) (hc22.intervalIntegrable 0 t)
  · simp

/-- Explicit spectral block formula for $\Sigma_t$ in the overdamped regime $0 < \alpha$,
$4\alpha < \gamma^2$. -/
theorem kineticCovMatrix_eq_spectral {d : ℕ} {α γ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hdisc : 4 * α < γ ^ 2) (t : ℝ) :
    kineticCovMatrix d α γ t =
      let μ₁ := lambdaMinus α γ
      let μ₂ := lambdaPlus α γ
      let Δ := μ₂ - μ₁
      blockMatrix
        ((2 * γ / Δ ^ 2 * ((Real.exp (2 * μ₂ * t) - 1) / (2 * μ₂) +
          2 * (Real.exp (-γ * t) - 1) / γ + (Real.exp (2 * μ₁ * t) - 1) / (2 * μ₁))) • 1)
        ((γ * (Real.exp (μ₂ * t) - Real.exp (μ₁ * t)) ^ 2 / Δ ^ 2) • 1)
        ((γ * (Real.exp (μ₂ * t) - Real.exp (μ₁ * t)) ^ 2 / Δ ^ 2) • 1)
        ((2 * γ / Δ ^ 2 * (μ₂ / 2 * (Real.exp (2 * μ₂ * t) - 1) +
          2 * α / γ * (Real.exp (-γ * t) - 1) + μ₁ / 2 * (Real.exp (2 * μ₁ * t) - 1))) • 1) := by
  set μ₁ := lambdaMinus α γ
  set μ₂ := lambdaPlus α γ
  set Δ := μ₂ - μ₁
  have hΔ : Δ ≠ 0 := (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hdisc)).ne'
  have hμ₁_ne : μ₁ ≠ 0 := (lambdaMinus_neg hγ).ne
  have hμ₂_ne : μ₂ ≠ 0 := (lambdaPlus_neg_of_pos hγ hα).ne
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hsum : μ₁ + μ₂ = -γ := lambdaMinus_add_lambdaPlus α γ
  have hmul : μ₁ * μ₂ = α := lambdaMinus_mul_lambdaPlus hdisc.le
  let φ₁ : ℝ → ℝ := fun s ↦ (Real.exp (μ₂ * s) - Real.exp (μ₁ * s)) / Δ
  let φ₂ : ℝ → ℝ := fun s ↦ (μ₂ * Real.exp (μ₂ * s) - μ₁ * Real.exp (μ₁ * s)) / Δ
  have hintegrand : ∀ s : ℝ,
      kineticTransitionMatrix d α γ s * quadDiffMatrix d γ *
        (quadDiffMatrix d γ)ᵀ * (kineticTransitionMatrix d α γ s)ᵀ =
      blockMatrix ((2 * γ * φ₁ s ^ 2) • 1) ((2 * γ * φ₁ s * φ₂ s) • 1)
        ((2 * γ * φ₁ s * φ₂ s) • 1) ((2 * γ * φ₂ s ^ 2) • 1) :=
    fun s ↦ kineticCovIntegrand_eq_spectral d hγ.le hdisc s
  have hc11 : Continuous (fun s : ℝ ↦ 2 * γ * φ₁ s ^ 2) := by fun_prop
  have hc12 : Continuous (fun s : ℝ ↦ 2 * γ * φ₁ s * φ₂ s) := by fun_prop
  have hc22 : Continuous (fun s : ℝ ↦ 2 * γ * φ₂ s ^ 2) := by fun_prop
  have hd11 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * γ / Δ ^ 2 *
      ((Real.exp (2 * μ₂ * u) - 1) / (2 * μ₂) + 2 * (Real.exp (-γ * u) - 1) / γ +
        (Real.exp (2 * μ₁ * u) - 1) / (2 * μ₁))) (2 * γ * φ₁ s ^ 2) s := by
    intro s
    have h2 := hasDerivAt_exp_const_mul (2 * μ₂) s
    have hg := hasDerivAt_exp_const_mul (-γ) s
    have h1 := hasDerivAt_exp_const_mul (2 * μ₁) s
    have hexp_22 : Real.exp (2 * μ₂ * s) = Real.exp (μ₂ * s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_21 : Real.exp (2 * μ₁ * s) = Real.exp (μ₁ * s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_g : Real.exp (-γ * s) = Real.exp (μ₁ * s) * Real.exp (μ₂ * s) := by
      rw [← Real.exp_add, ← add_mul, hsum]
    refine (((((h2.sub (hasDerivAt_const s 1)).div_const (2 * μ₂)).add
      (((hg.sub (hasDerivAt_const s 1)).const_mul 2).div_const γ)).add
      ((h1.sub (hasDerivAt_const s 1)).div_const (2 * μ₁))).const_mul (2 * γ / Δ ^ 2)).congr_deriv
      ?_
    simp only [φ₁]; rw [hexp_22, hexp_21, hexp_g]
    field_simp [hμ₁_ne, hμ₂_ne, hγ_ne, hΔ]; ring
  have hd12 : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ γ * (Real.exp (μ₂ * u) - Real.exp (μ₁ * u)) ^ 2 / Δ ^ 2)
      (2 * γ * φ₁ s * φ₂ s) s := by
    intro s
    have h2 := hasDerivAt_exp_const_mul μ₂ s
    have h1 := hasDerivAt_exp_const_mul μ₁ s
    refine ((((h2.sub h1).pow 2).const_mul γ).div_const (Δ ^ 2)).congr_deriv ?_
    simp only [Pi.sub_apply, φ₁, φ₂]
    push_cast
    field_simp [hΔ]
  have hd22 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * γ / Δ ^ 2 *
      (μ₂ / 2 * (Real.exp (2 * μ₂ * u) - 1) + 2 * α / γ * (Real.exp (-γ * u) - 1) +
        μ₁ / 2 * (Real.exp (2 * μ₁ * u) - 1))) (2 * γ * φ₂ s ^ 2) s := by
    intro s
    have h2 := hasDerivAt_exp_const_mul (2 * μ₂) s
    have hg := hasDerivAt_exp_const_mul (-γ) s
    have h1 := hasDerivAt_exp_const_mul (2 * μ₁) s
    have hexp_22 : Real.exp (2 * μ₂ * s) = Real.exp (μ₂ * s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_21 : Real.exp (2 * μ₁ * s) = Real.exp (μ₁ * s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_g : Real.exp (-γ * s) = Real.exp (μ₁ * s) * Real.exp (μ₂ * s) := by
      rw [← Real.exp_add, ← add_mul, hsum]
    refine (((((h2.sub (hasDerivAt_const s 1)).const_mul (μ₂ / 2)).add
      ((hg.sub (hasDerivAt_const s 1)).const_mul (2 * α / γ))).add
      ((h1.sub (hasDerivAt_const s 1)).const_mul (μ₁ / 2))).const_mul (2 * γ / Δ ^ 2)).congr_deriv
      ?_
    simp only [φ₂]; rw [hexp_22, hexp_21, hexp_g]
    field_simp [hγ_ne, hΔ]
    simp only [mul_comm s]
    linear_combination 4 * γ * Real.exp (μ₁ * s) * Real.exp (μ₂ * s) * hmul
  ext i j
  simp only [kineticCovMatrix, Matrix.of_apply, hintegrand]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [blockMatrix_apply_inl_inl, blockMatrix_apply_inl_inr,
      blockMatrix_apply_inr_inl, blockMatrix_apply_inr_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] <;>
    split_ifs
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd11 s) (hc11.intervalIntegrable 0 t)
  · simp
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd12 s) (hc12.intervalIntegrable 0 t)
  · simp
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd12 s) (hc12.intervalIntegrable 0 t)
  · simp
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd22 s) (hc22.intervalIntegrable 0 t)
  · simp

theorem kineticCovPosVar_zero_left {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    kineticCovPosVar 0 γ t =
      2 * γ⁻¹ * t - 4 * γ⁻¹ ^ 2 * (1 - Real.exp (-γ * t)) +
        γ⁻¹ ^ 2 * (1 - Real.exp (-2 * γ * t)) := by
  have hdisc0 : 4 * (0 : ℝ) < γ ^ 2 := by linarith [sq_pos_of_pos hγ]
  have h1 := kineticCovMatrix_inl_inl_diag 1 hγ.le hdisc0 t 0
  rw [kineticCovMatrix_eq_of_alpha_zero hγ t] at h1
  simpa using h1.symm

theorem kineticCovPosVar_pos {α γ h : ℝ} (hγ : 0 < γ) (hdisc : 4 * α < γ ^ 2) (hh : 0 < h) :
    0 < kineticCovPosVar α γ h := by
  rw [← kineticCovMatrix_inl_inl_diag 1 hγ.le hdisc h 0]
  let e₀ : Fin 1 ⊕ Fin 1 → ℝ := Pi.single (Sum.inl 0) 1
  have he₀ : e₀ ≠ 0 := fun hc ↦ by
    have h1 := congrFun hc (Sum.inl 0)
    simp [e₀] at h1
  have hpos := (kineticCovMatrix_posDef 1 (α := α) hh hγ).dotProduct_mulVec_pos he₀
  simpa [e₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using hpos

/-- Uniform step-size scaling of the position covariance block in the overdamped regime
$0 < \gamma$, $0 \le \alpha$, $4\alpha < \gamma^2$: there exists $C > 0$ depending only on
$(\alpha, \gamma)$ such that for every step size $h > 0$,
$0 < \sigma_h^{xx}$ and $\sigma_h^{xx} / (1 - e^{2\lambda_- h}) \le C h^2$. -/
theorem exists_kineticCovPosVar_div_le_sq {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (hdisc : 4 * α < γ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      0 < kineticCovPosVar α γ h ∧
        kineticCovPosVar α γ h / (1 - Real.exp (2 * lambdaMinus α γ * h)) ≤ C * h ^ 2 := by
  set μ₁ := lambdaMinus α γ
  set μ₂ := lambdaPlus α γ
  set Δ := μ₂ - μ₁
  have hμ₁_neg : μ₁ < 0 := lambdaMinus_neg hγ
  have hμ₂_nonpos : μ₂ ≤ 0 := lambdaPlus_nonpos hγ.le hα
  have hΔ_pos : 0 < Δ := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hdisc)
  have h1m_exp : 0 < 1 - Real.exp (2 * μ₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  set C₁ : ℝ := γ / (-μ₁ * Real.exp (2 * μ₁))
  set C₂ : ℝ := 2 * γ / (Δ ^ 2 * (1 - Real.exp (2 * μ₁)))
  have hC₁_pos : 0 < C₁ := div_pos hγ (mul_pos (neg_pos.mpr hμ₁_neg) (Real.exp_pos _))
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun h hh ↦
    ⟨kineticCovPosVar_pos hγ hdisc hh, ?_⟩⟩
  let φ : ℝ → ℝ := fun s ↦ (Real.exp (μ₂ * s) - Real.exp (μ₁ * s)) / Δ
  have hφ_cont : Continuous (fun s : ℝ ↦ 2 * γ * φ s ^ 2) := by fun_prop
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ φ s := fun s hs ↦
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (lambdaMinus_lt_lambdaPlus hdisc).le hs))) hΔ_pos.le
  have hφ_le_s : ∀ s : ℝ, 0 ≤ s → φ s ≤ s := fun s hs ↦ by
    have hexp_diff : Real.exp (μ₂ * s) - Real.exp (μ₁ * s) =
        Real.exp (μ₂ * s) * (1 - Real.exp (-Δ * s)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; simp only [Δ]; ring
    have hexp_μ₂ : Real.exp (μ₂ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hμ₂_nonpos hs)
    have h1m_le : 1 - Real.exp (-Δ * s) ≤ Δ * s := by
      linarith [Real.add_one_le_exp (-Δ * s)]
    have h1m_nn : 0 ≤ 1 - Real.exp (-Δ * s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [(div_le_iff₀ hΔ_pos), hexp_diff]
    calc Real.exp (μ₂ * s) * (1 - Real.exp (-Δ * s))
        ≤ 1 * (Δ * s) := mul_le_mul hexp_μ₂ h1m_le h1m_nn zero_le_one
      _ = s * Δ := by ring
  have hφ_le_inv : ∀ s : ℝ, 0 ≤ s → φ s ≤ Δ⁻¹ := fun s hs ↦ by
    have hexp_μ₂ : Real.exp (μ₂ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hμ₂_nonpos hs)
    have hnum_le : Real.exp (μ₂ * s) - Real.exp (μ₁ * s) ≤ 1 :=
      by linarith [Real.exp_pos (μ₁ * s)]
    simpa [one_div] using div_le_div_of_nonneg_right hnum_le hΔ_pos.le
  have hden_pos : 0 < 1 - Real.exp (2 * μ₁ * h) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rcases le_or_gt h 1 with hh1 | hh1
  · have hnum_le : kineticCovPosVar α γ h ≤ 2 * γ * h ^ 3 := by
      rw [kineticCovPosVar_def]
      change ∫ s in (0 : ℝ)..h, 2 * γ * φ s ^ 2 ≤ 2 * γ * h ^ 3
      have hbound : ∀ s ∈ Set.Icc 0 h, 2 * γ * φ s ^ 2 ≤ 2 * γ * h ^ 2 := fun s hs ↦
        mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (hφ_nonneg s hs.1) hh.le).mpr ((hφ_le_s s hs.1).trans hs.2))
          (by positivity)
      have hint := intervalIntegral.integral_mono_on hh.le
        (hφ_cont.intervalIntegrable 0 h) (continuous_const.intervalIntegrable (μ := volume) 0 h)
        hbound
      calc ∫ s in (0 : ℝ)..h, 2 * γ * φ s ^ 2
          ≤ ∫ _ in (0 : ℝ)..h, 2 * γ * h ^ 2 := hint
        _ = 2 * γ * h ^ 3 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hden_ge : (-2 * μ₁ * Real.exp (2 * μ₁)) * h ≤ 1 - Real.exp (2 * μ₁ * h) := by
      have hftc : 1 - Real.exp (2 * μ₁ * h) =
          ∫ s in (0 : ℝ)..h, -2 * μ₁ * Real.exp (2 * μ₁ * s) := by
        have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (2 * μ₁ * u))
            (-2 * μ₁ * Real.exp (2 * μ₁ * s)) s := fun s ↦
          ((hasDerivAt_const s 1).sub (hasDerivAt_exp_const_mul (2 * μ₁) s)).congr_deriv (by ring)
        have hc : Continuous (fun s : ℝ ↦ -2 * μ₁ * Real.exp (2 * μ₁ * s)) := by fun_prop
        symm
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hd s) (hc.intervalIntegrable 0 h)]
        simp
      rw [hftc]
      have hlow : ∀ s ∈ Set.Icc 0 h,
          -2 * μ₁ * Real.exp (2 * μ₁) ≤ -2 * μ₁ * Real.exp (2 * μ₁ * s) := fun s hs ↦ by
        have hs1 : s ≤ 1 := hs.2.trans hh1
        have hexp_ge : Real.exp (2 * μ₁) ≤ Real.exp (2 * μ₁ * s) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left hexp_ge (by linarith)
      have hc_low : Continuous (fun s : ℝ ↦ -2 * μ₁ * Real.exp (2 * μ₁ * s)) := by fun_prop
      have hint := intervalIntegral.integral_mono_on hh.le
        (continuous_const.intervalIntegrable (μ := volume) 0 h) (hc_low.intervalIntegrable 0 h)
        hlow
      calc (-2 * μ₁ * Real.exp (2 * μ₁)) * h
          = ∫ _ in (0 : ℝ)..h, -2 * μ₁ * Real.exp (2 * μ₁) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ s in (0 : ℝ)..h, -2 * μ₁ * Real.exp (2 * μ₁ * s) := hint
    have hlow_pos : 0 < (-2 * μ₁ * Real.exp (2 * μ₁)) * h :=
      mul_pos (mul_pos (by linarith) (Real.exp_pos _)) hh
    calc kineticCovPosVar α γ h / (1 - Real.exp (2 * μ₁ * h))
        ≤ (2 * γ * h ^ 3) / ((-2 * μ₁ * Real.exp (2 * μ₁)) * h) :=
          div_le_div₀ (by positivity) hnum_le hlow_pos hden_ge
      _ = C₁ * h ^ 2 := by
          simp only [C₁]
          field_simp [hh.ne', hμ₁_neg.ne, (Real.exp_pos (2 * μ₁)).ne']
      _ ≤ max C₁ C₂ * h ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h)
  · have hnum_le : kineticCovPosVar α γ h ≤ 2 * γ / Δ ^ 2 * h ^ 2 := by
      rw [kineticCovPosVar_def]
      change ∫ s in (0 : ℝ)..h, 2 * γ * φ s ^ 2 ≤ 2 * γ / Δ ^ 2 * h ^ 2
      have hbound : ∀ s ∈ Set.Icc 0 h, 2 * γ * φ s ^ 2 ≤ 2 * γ / Δ ^ 2 := fun s hs ↦ by
        have hsq : φ s ^ 2 ≤ (Δ⁻¹) ^ 2 :=
          (sq_le_sq₀ (hφ_nonneg s hs.1) (inv_nonneg.mpr hΔ_pos.le)).mpr (hφ_le_inv s hs.1)
        calc 2 * γ * φ s ^ 2 ≤ 2 * γ * (Δ⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 * γ / Δ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      have hint := intervalIntegral.integral_mono_on hh.le
        (hφ_cont.intervalIntegrable 0 h) (continuous_const.intervalIntegrable (μ := volume) 0 h)
        hbound
      have hh_le_sq : h ≤ h ^ 2 := by nlinarith
      calc ∫ s in (0 : ℝ)..h, 2 * γ * φ s ^ 2
          ≤ ∫ _ in (0 : ℝ)..h, 2 * γ / Δ ^ 2 := hint
        _ = 2 * γ / Δ ^ 2 * h := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ 2 * γ / Δ ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left hh_le_sq (by positivity)
    have hden_ge : 1 - Real.exp (2 * μ₁) ≤ 1 - Real.exp (2 * μ₁ * h) := by
      have hexp_le : Real.exp (2 * μ₁ * h) ≤ Real.exp (2 * μ₁) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    calc kineticCovPosVar α γ h / (1 - Real.exp (2 * μ₁ * h))
        ≤ (2 * γ / Δ ^ 2 * h ^ 2) / (1 - Real.exp (2 * μ₁)) :=
          div_le_div₀ (by positivity) hnum_le h1m_exp hden_ge
      _ = C₂ * h ^ 2 := by
          simp only [C₂]
          field_simp [hΔ_pos.ne', h1m_exp.ne']
      _ ≤ max C₁ C₂ * h ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)

end TransitionAndCovariance

end Papers.arxiv_2605_31088
