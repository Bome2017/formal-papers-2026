module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, "Study of Rota-Baxter
   Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures, and Applications to
   Sliding Mode Control", arXiv:2605.08126, https://arxiv.org/abs/2605.08126. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2605_08126.Defs
public import Papers.arxiv_2605_08126.SlidingMode
public import Papers.arxiv_2605_08126.Stability

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Papers.arxiv_2605_08126.Classification
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Numerical Illustrations for Rota–Baxter Sliding Mode Control (Section 7)

Formalizes Section 7 of Marwa Ennaceur, *"Study of Rota-Baxter Operators in Matrix $C^*$-Algebras
Motivated by Toeplitz Structures, and Applications to Sliding Mode Control"* (`arXiv:2605.08126`),
under standard Lean axioms using exact rational/real arithmetic:
- Section 7.1: degenerate $m = n = 2$, $\Pi = 0$, $x(k+1) = 0$.
- Section 7.2: rectangular $m = 1, n = 2, p = 1$ data, $C B_P = [-1/2]$,
  oblique $\Pi$, $(\bar{A}, \bar{A}_d, \bar{D})$, Remark 7.4, reaching ($T^* = 3$), LMI
  feasibility, Theorem 5.4, Phase 2.

## Source correspondence & errata
`main.tex`, Section 7 (lines 1801–2105); no Section 7 errata
(Remark 7.5 decimal roundings preserve all inequalities).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_08126
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Private Exact-Norm, Sum-Block, and Positive-Definiteness Helpers -/

private lemma l2_opNorm_le_sqrt_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖M‖ ≤ Real.sqrt ((M * Mᵀ).trace) :=
  (Matrix.l2_opNorm_le_frobeniusNorm M).trans_eq <|
    (Real.sqrt_sq (@norm_nonneg (Matrix m n ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup M)).symm.trans <|
      congrArg Real.sqrt <|
        (Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self M).trans (Matrix.trace_mul_comm _ _)

private lemma trace_mul_transpose_fin_two {k : Type*} [Fintype k] (M : Matrix (Fin 2) k ℝ) :
    (M * Mᵀ).trace = ∑ j : k, (M 0 j ^ 2 + M 1 j ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, sq, Finset.sum_add_distrib]

private lemma l2_opNorm_one_by_one (a : ℝ) :
    ‖(Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ)‖ = |a| := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![a]]
  refine le_antisymm ((l2_opNorm_le_sqrt_trace_mul_transpose M).trans_eq ?_)
    (by simpa [M, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M 0 0)
  rw [show (M * Mᵀ).trace = a ^ 2 by
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]; ring, Real.sqrt_sq_eq_abs]

private lemma l2_opNorm_row2 (a b : ℝ) :
    ‖(Matrix.of ![![a, b]] : Matrix (Fin 1) (Fin 2) ℝ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![a, b]]
  have hprod : M * Mᴴ = Matrix.of ![![a ^ 2 + b ^ 2]] := by
    ext i j; fin_cases i; fin_cases j; simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring
  exact (Real.sqrt_sq (norm_nonneg M)).symm.trans <| congrArg Real.sqrt <| by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose M, ← Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ,
      Matrix.conjTranspose_conjTranspose, hprod, l2_opNorm_one_by_one,
      abs_of_nonneg (by positivity)]

private lemma l2_opNorm_col2 (a b : ℝ) :
    ‖(Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Matrix.l2_opNorm_conjTranspose, show (Matrix.of ![![a], ![b]] :
      Matrix (Fin 2) (Fin 1) ℝ)ᴴ = Matrix.of ![![a, b]] by
    ext i j; fin_cases i; fin_cases j <;> simp [Matrix.conjTranspose_apply], l2_opNorm_row2]

private lemma quadForm_two_by_two_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hcond : M 0 1 = M 1 0 ∧ 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    M.PosDef ∧ ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) ∧ (v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) := by
  obtain ⟨hsym, h00, hdet⟩ := hcond
  have hHerm : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]
  have hq : ∀ v : Fin 2 → ℝ, M 0 0 * (v ⬝ᵥ (M *ᵥ v)) = (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 +
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (v 1) ^ 2 := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
  have hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := fun v hv ↦ by
    refine pos_of_mul_pos_right ?_ h00.le; rw [hq v]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv1, mul_zero, add_zero]
      linarith [sq_pos_of_ne_zero (mul_ne_zero h00.ne' hv0), mul_nonneg hdet.le (sq_nonneg 0)]
    · linarith [mul_pos hdet (sq_pos_of_ne_zero hv1), sq_nonneg (M 0 0 * v 0 + M 0 1 * v 1)]
  exact ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hHerm (fun v hv ↦ by simpa using hpos v hv),
    fun v ↦ ⟨nonneg_of_mul_nonneg_right
      (by rw [hq v]; exact add_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg _))) h00,
      hpos v⟩⟩

private lemma two_mul_dotProduct_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hF : (M * Mᵀ).trace ≤ c * d)
    (y : Fin m → ℝ) (u : Fin n → ℝ) :
    2 * (y ⬝ᵥ (M *ᵥ u)) ≤ c * (u ⬝ᵥ u) + d * (y ⬝ᵥ y) := by
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs1 : (y ⬝ᵥ (M *ᵥ u)) ^ 2 ≤ (y ⬝ᵥ y) * ∑ i : Fin m, ((M *ᵥ u) i) ^ 2 := by
    simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (M *ᵥ u)
  have hsum : ∑ i : Fin m, ((M *ᵥ u) i) ^ 2 ≤ (c * d) * (u ⬝ᵥ u) :=
    (Finset.sum_le_sum fun i _ ↦ by
      simpa only [Matrix.mulVec, dotProduct, ← sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) u).trans <| by
      rw [← Finset.sum_mul, show (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2) = (M * Mᵀ).trace by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq],
        show (∑ j : Fin n, u j ^ 2) = u ⬝ᵥ u by simp [dotProduct, sq]]
      exact mul_le_mul_of_nonneg_right hF huu
  nlinarith [sq_nonneg (c * (u ⬝ᵥ u) - d * (y ⬝ᵥ y)), mul_nonneg hc huu, mul_nonneg hd hyy,
    mul_le_mul_of_nonneg_left hsum hyy]

private lemma sumElim_dotProduct {α β : Type*} [Fintype α] [Fintype β] (a₁ c₁ : α → ℝ)
    (a₂ c₂ : β → ℝ) : (Sum.elim a₁ a₂) ⬝ᵥ (Sum.elim c₁ c₂) = a₁ ⬝ᵥ c₁ + a₂ ⬝ᵥ c₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sumElim_add {α β : Type*} (a₁ c₁ : α → ℝ) (a₂ c₂ : β → ℝ) :
    Sum.elim a₁ a₂ + Sum.elim c₁ c₂ = Sum.elim (a₁ + c₁) (a₂ + c₂) := by ext x; cases x <;> rfl

private lemma dotProduct_mul_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (M : Matrix m n ℝ) (u : n → ℝ) (y : m → ℝ) :
    u ⬝ᵥ ((Q * Mᵀ) *ᵥ y) = y ⬝ᵥ ((M * Q) *ᵥ u) := by
  rw [show Q * Mᵀ = (M * Q)ᵀ by rw [Matrix.transpose_mul, hQ], Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

private lemma dotProduct_split_diag {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (c : ℝ) (u : n → ℝ) : u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ ((A - c • 1) *ᵥ u) + c * (u ⬝ᵥ u) := by
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]

/-! ### 1. Subsection 7.1: Degenerate Case ($m = n = 2$, Scalar Scaling) -/

/-- Plant matrix $A$ for Section 7.1. -/
def degA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, 1 / 10], ![-1 / 5, 9 / 10]]
theorem degA_def : degA = Matrix.of ![![4 / 5, 1 / 10], ![-1 / 5, 9 / 10]] := by rfl
/-- Delayed state matrix $A_d = 0.05 I_2$ for Section 7.1. -/
def degAd : Matrix (Fin 2) (Fin 2) ℝ := (1 / 20 : ℝ) • 1
theorem degAd_def : degAd = (1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
/-- Input matrix $B = I_2$ for Section 7.1. -/
def degB : Matrix (Fin 2) (Fin 2) ℝ := 1
theorem degB_def : degB = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
/-- Sliding surface matrix $C = I_2$ for Section 7.1. -/
def degC : Matrix (Fin 2) (Fin 2) ℝ := 1
theorem degC_def : degC = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
/-- Disturbance matrix $D = 0.1 I_2$ for Section 7.1. -/
def degD : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
theorem degD_def : degD = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
/-- Rota–Baxter weight $\lambda = 0.5$ for Section 7.1. -/
def degLam : ℝ := 1 / 2
theorem degLam_def : degLam = 1 / 2 := by rfl

/-- Scalar scaling $P(X) = -\frac{1}{2} X$ is Rota–Baxter of weight $1/2$ on $M_2(\mathbb{R})$. -/
theorem deg_isRotaBaxterOperator :
    IsRotaBaxterOperator degLam (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam) :=
  isRotaBaxterOperator_scalarRBOp degLam

/-- Scalar scaling preserves admissibility ($C P(B) = -\frac{1}{2} I_2$ is invertible). -/
theorem deg_isAdmissibleDeformation :
    IsAdmissibleDeformation (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degB) degC := by
  rw [isAdmissibleDeformation_scalarRBOp_iff (by rw [degLam_def]; norm_num),
    isAdmissibleDeformation_iff, degB_def, degC_def, Matrix.mul_one]; exact isUnit_one

/-- Full-actuation square degeneracy (Remark 3.6): $\Pi = 0$ in Section 7.1. -/
theorem deg_slidingProj_eq_zero :
    slidingProj (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degB) degC = 0 :=
  slidingProj_eq_zero_of_isAdmissibleDeformation_square deg_isAdmissibleDeformation

/-- Vanishing of $(\bar{A}, \bar{A}_d, \bar{D}) = (0, 0, 0)$ in Section 7.1. -/
theorem deg_reduced_matrices_eq_zero :
    reducedA (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degB) degC
        (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degA) = 0 ∧
      reducedAd (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degB) degC
        (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degAd) = 0 ∧
      reducedD (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) degLam degB) degC degD = 0 :=
  ⟨by rw [reducedA_def, deg_slidingProj_eq_zero, Matrix.zero_mul],
   by rw [reducedAd_def, deg_slidingProj_eq_zero, Matrix.zero_mul],
   by rw [reducedD_def, deg_slidingProj_eq_zero, Matrix.zero_mul]⟩

/-- Every reduced trajectory of Section 7.1 satisfies $x(k + 1) = 0$ and $x(k) \to 0$. -/
theorem deg_isReducedTrajectory_eq_zero {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    {δ : ℕ → EuclideanSpace ℝ (Fin 2)} (hTraj : IsReducedTrajectory 0 0 0 1 x δ) :
    (∀ k : ℕ, x ((k : ℤ) + 1) = 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ x k) Filter.atTop (nhds 0) := by
  have hs : ∀ k : ℕ, x ((k : ℤ) + 1) = 0 := fun k ↦ by
    rw [isReducedTrajectory_iff.mp hTraj k, reducedStep_def]; ext i; simp [eucMulVec_apply]
  exact ⟨hs, tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa [add_comm] using hs m⟩

/-! ### 2. Subsection 7.2: Non-Degenerate Data, Admissibility, and Oblique Projection -/

/-- Plant state matrix $A$ for Section 7.2. -/
def nondegA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 / 5 : ℝ), 1 / 10], ![-1 / 5, 9 / 10]]
theorem nondegA_def : nondegA = Matrix.of ![![(4 / 5 : ℝ), 1 / 10], ![-1 / 5, 9 / 10]] := by rfl
/-- Delayed state matrix $A_d = 0.05 I_2$ for Section 7.2. -/
def nondegAd : Matrix (Fin 2) (Fin 2) ℝ := (1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem nondegAd_def : nondegAd = (1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
/-- Rectangular input matrix $B = [0.5, 1.0]^\top$ for Section 7.2. -/
def nondegB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![1]]
theorem nondegB_def : nondegB = Matrix.of ![![(1 / 2 : ℝ)], ![1]] := by rfl
/-- Disturbance input matrix $D = [0.1, 0.1]^\top$ for Section 7.2. -/
def nondegD : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 10 : ℝ)], ![1 / 10]]
theorem nondegD_def : nondegD = Matrix.of ![![(1 / 10 : ℝ)], ![1 / 10]] := by rfl
/-- Sliding surface matrix $C = [1, 0.5]$ for Section 7.2. -/
def nondegC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 2]]
theorem nondegC_def : nondegC = Matrix.of ![![(1 : ℝ), 1 / 2]] := by rfl
/-- Rota–Baxter weight $\lambda = 1/2$ for Section 7.2. -/
def nondegLam : ℝ := 1 / 2
theorem nondegLam_def : nondegLam = 1 / 2 := by rfl
/-- Deformed state matrix $A_P = -\frac{1}{2} A$ for Section 7.2. -/
def nondegAP : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • nondegA
theorem nondegAP_def : nondegAP = (-1 / 2 : ℝ) • nondegA := by rfl
/-- Deformed delayed state matrix $A_{d,P} = -\frac{1}{2} A_d$ for Section 7.2. -/
def nondegAdP : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • nondegAd
theorem nondegAdP_def : nondegAdP = (-1 / 2 : ℝ) • nondegAd := by rfl
/-- Deformed input matrix $B_P = -\frac{1}{2} B$ for Section 7.2. -/
def nondegBP : Matrix (Fin 2) (Fin 1) ℝ := (-1 / 2 : ℝ) • nondegB
theorem nondegBP_def : nondegBP = (-1 / 2 : ℝ) • nondegB := by rfl

/-- Scalar scaling $P(X) = -\frac{1}{2} X$ is Rota–Baxter and produces $(A_P, A_{d,P}, B_P)$. -/
theorem nondeg_isRotaBaxterDeformation :
    IsRotaBaxterOperator nondegLam (scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) nondegLam) ∧
      scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) nondegLam nondegA = nondegAP ∧
      scalarRBOp ℝ (Matrix (Fin 2) (Fin 2) ℝ) nondegLam nondegAd = nondegAdP ∧
      (-nondegLam) • nondegB = nondegBP :=
  ⟨isRotaBaxterOperator_scalarRBOp nondegLam,
   by simp only [scalarRBOp_apply, nondegLam_def, nondegAP_def]; norm_num,
   by simp only [scalarRBOp_apply, nondegLam_def, nondegAdP_def]; norm_num,
   by rw [nondegLam_def, nondegBP_def]; norm_num⟩

/-- Exact scalar product $C B_P = [-1/2]$. -/
theorem nondegC_mul_nondegBP_eq : nondegC * nondegBP = Matrix.of ![![(-1 / 2 : ℝ)]] := by
  ext i j; fin_cases i; fin_cases j; simp [nondegC_def, nondegBP_def, nondegB_def]; norm_num

/-- Exact inverse $(C B_P)^{-1} = [-2]$. -/
theorem nondegC_mul_nondegBP_inv_eq : (nondegC * nondegBP)⁻¹ = Matrix.of ![![(-2 : ℝ)]] :=
  Matrix.inv_eq_right_inv <| by
    rw [nondegC_mul_nondegBP_eq]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Assumption 4.1 holds for the rectangular Section 7.2 system. -/
theorem nondeg_isAdmissibleDeformation : IsAdmissibleDeformation nondegBP nondegC := by
  rw [isAdmissibleDeformation_iff, Matrix.isUnit_iff_isUnit_det, nondegC_mul_nondegBP_eq]
  norm_num [Matrix.det_unique]

/-- Exact computation of the oblique sliding projection $\Pi = I_2 - B_P (C B_P)^{-1} C$. -/
theorem nondeg_slidingProj_eq :
    slidingProj nondegBP nondegC = Matrix.of ![![(1 / 2 : ℝ), -1 / 4], ![-1, 1 / 2]] := by
  rw [slidingProj_def, nondegC_mul_nondegBP_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [nondegBP_def, nondegB_def, nondegC_def]
  all_goals norm_num

/-- Non-triviality, obliqueness ($\Pi^\top \neq \Pi$), idempotence ($\Pi^2 = \Pi$), and
sliding-surface invariance ($C \Pi = 0$) of $\Pi$. -/
theorem nondeg_slidingProj_properties :
    slidingProj nondegBP nondegC ≠ 0 ∧
      (slidingProj nondegBP nondegC)ᵀ ≠ slidingProj nondegBP nondegC ∧
      slidingProj nondegBP nondegC * slidingProj nondegBP nondegC =
        slidingProj nondegBP nondegC ∧
      nondegC * slidingProj nondegBP nondegC = 0 :=
  ⟨fun h0 ↦ by have h := congrArg (· 0 0) h0; rw [nondeg_slidingProj_eq] at h; norm_num at h,
   fun hs ↦ by
     have h := congrArg (· 0 1) hs
     rw [Matrix.transpose_apply, nondeg_slidingProj_eq] at h; norm_num at h,
   slidingProj_mul_self nondeg_isAdmissibleDeformation,
   mul_slidingProj_eq_zero nondeg_isAdmissibleDeformation⟩

/-! ### 3. Reduced System Matrices, Spectrum, and Delayed Characteristic Equation -/

/-- Exact reduced state matrix $\bar{A} = \Pi A_P$. -/
theorem nondeg_reducedA_eq :
    reducedA nondegBP nondegC nondegAP =
      Matrix.of ![![(-9 / 40 : ℝ), 7 / 80], ![9 / 20, -7 / 40]] := by
  rw [reducedA_def, nondeg_slidingProj_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [nondegAP_def, nondegA_def, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num

/-- Non-vanishing of $\bar{A}$ ($\bar{A} \neq 0$). -/
theorem nondeg_reducedA_ne_zero : reducedA nondegBP nondegC nondegAP ≠ 0 := fun h0 ↦ by
  have h := congrArg (· 0 0) h0; rw [nondeg_reducedA_eq] at h; norm_num at h

/-- Exact trace, determinant, and characteristic polynomial $z(z + 2/5)$ of $\bar{A}$. -/
theorem nondeg_reducedA_trace_det_charpoly :
    (reducedA nondegBP nondegC nondegAP).trace = -2 / 5 ∧
      (reducedA nondegBP nondegC nondegAP).det = 0 ∧
      (reducedA nondegBP nondegC nondegAP).charpoly =
        Polynomial.X * (Polynomial.X + Polynomial.C (2 / 5)) := by
  have htr : (reducedA nondegBP nondegC nondegAP).trace = -2 / 5 := by
    rw [nondeg_reducedA_eq, Matrix.trace_fin_two]; norm_num
  have hdet : (reducedA nondegBP nondegC nondegAP).det = 0 := by
    rw [nondeg_reducedA_eq, Matrix.det_fin_two]; norm_num
  exact ⟨htr, hdet, by
    rw [Matrix.charpoly_fin_two, htr, hdet, map_zero, add_zero,
      show (-2 / 5 : ℝ) = -(2 / 5) by norm_num, map_neg]; ring⟩

/-- The reduced delay-free matrix $\bar{A}$ is Schur stable ($\bar{A}^k \to 0$). -/
theorem nondeg_reducedA_isSchurStable : (reducedA nondegBP nondegC nondegAP).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]; set Abar := reducedA nondegBP nondegC nondegAP
  have hsq : Abar * Abar = (-2 / 5 : ℝ) • Abar := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Abar, nondeg_reducedA_eq, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num
  have hpow : ∀ k : ℕ, Abar ^ (k + 1) = (-2 / 5 : ℝ) ^ k • Abar := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, hsq, smul_smul, pow_succ]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp <| by
    simpa only [hpow, zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num) :
        Filter.Tendsto (fun k : ℕ ↦ (-2 / 5 : ℝ) ^ k) Filter.atTop (nhds 0)).smul_const Abar

/-- Exact reduced delayed state matrix $\bar{A}_d = \Pi A_{d,P} \neq 0$. -/
theorem nondeg_reducedAd_eq :
    reducedAd nondegBP nondegC nondegAdP =
      Matrix.of ![![(-1 / 80 : ℝ), 1 / 160], ![1 / 40, -1 / 80]] ∧
      reducedAd nondegBP nondegC nondegAdP ≠ 0 := by
  have heq : reducedAd nondegBP nondegC nondegAdP =
      Matrix.of ![![(-1 / 80 : ℝ), 1 / 160], ![1 / 40, -1 / 80]] := by
    rw [reducedAd_def, nondeg_slidingProj_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [nondegAdP_def, nondegAd_def, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num
  exact ⟨heq, fun h0 ↦ by have h := congrArg (· 0 0) h0; rw [heq] at h; norm_num at h⟩

/-- Exact reduced disturbance matrix $\bar{D} = \Pi D \neq 0$. -/
theorem nondeg_reducedD_eq :
    reducedD nondegBP nondegC nondegD = Matrix.of ![![(1 / 40 : ℝ)], ![-1 / 20]] ∧
      reducedD nondegBP nondegC nondegD ≠ 0 := by
  have heq : reducedD nondegBP nondegC nondegD = Matrix.of ![![(1 / 40 : ℝ)], ![-1 / 20]] := by
    rw [reducedD_def, nondeg_slidingProj_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [nondegD_def, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num
  exact ⟨heq, fun h0 ↦ by have h := congrArg (· 0 0) h0; rw [heq] at h; norm_num at h⟩

/-- **Remark 7.4**: At $\tau = 1$ and $z = -2/5$,
$\det(z^2 I_2 - z \bar{A} - \bar{A}_d) = 1/250 \neq 0$. -/
theorem nondeg_charMatrixPoly_neg_two_fifths :
    (charMatrixPoly (reducedA nondegBP nondegC nondegAP)
        (reducedAd nondegBP nondegC nondegAdP) 1 (-2 / 5 : ℂ)).det = (1 / 250 : ℂ) ∧
      (charMatrixPoly (reducedA nondegBP nondegC nondegAP)
        (reducedAd nondegBP nondegC nondegAdP) 1 (-2 / 5 : ℂ)).det ≠ 0 := by
  have hdet : (charMatrixPoly (reducedA nondegBP nondegC nondegAP)
      (reducedAd nondegBP nondegC nondegAdP) 1 (-2 / 5 : ℂ)).det = (1 / 250 : ℂ) := by
    rw [charMatrixPoly_def, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      nondeg_reducedA_eq, nondeg_reducedAd_eq.1]; norm_num
  exact ⟨hdet, by rw [hdet]; norm_num⟩

/-! ### 4. Controller Design, Uniform State Bound, and Reaching Analysis -/

/-- Feedback gain $K = [1, 0.5]$ for Section 7.2. -/
def nondegK : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 2]]
theorem nondegK_def : nondegK = Matrix.of ![![(1 : ℝ), 1 / 2]] := by rfl

/-- Exact closed-loop nominal matrix $A_P - B_P K = -\frac{1}{2}(A - B K)$ (Remark 7.2). -/
theorem nondeg_closedLoopNominal_eq :
    nondegAP - nondegBP * nondegK = Matrix.of ![![(-3 / 20 : ℝ), 3 / 40], ![3 / 5, -1 / 5]] ∧
      nondegAP - nondegBP * nondegK = (-1 / 2 : ℝ) • (nondegA - nondegB * nondegK) :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;>
        simp [nondegAP_def, nondegA_def, nondegBP_def, nondegB_def, nondegK_def]
      all_goals norm_num,
   by rw [nondegAP_def, nondegBP_def, Matrix.smul_mul, smul_sub]⟩

/-- Characteristic polynomial $z^2 + \frac{7}{20} z - \frac{3}{200}$ of $A_P - B_P K$. -/
theorem nondeg_closedLoopNominal_charpoly :
    (nondegAP - nondegBP * nondegK).charpoly = Polynomial.X ^ 2 +
      Polynomial.C (7 / 20 : ℝ) * Polynomial.X - Polynomial.C (3 / 200 : ℝ) := by
  have htr : (nondegAP - nondegBP * nondegK).trace = -(7 / 20) := by
    rw [nondeg_closedLoopNominal_eq.1, Matrix.trace_fin_two]; norm_num
  have hdet : (nondegAP - nondegBP * nondegK).det = -(3 / 200) := by
    rw [nondeg_closedLoopNominal_eq.1, Matrix.det_fin_two]; norm_num
  rw [Matrix.charpoly_fin_two, htr, hdet, map_neg, map_neg]; ring

/-- Verification of `\eqref{eq:K_strong}` and Remark 7.2: $\|A_P - B_P K\|_{\mathrm{op}} \le
\sqrt{137/320} < 7/10 < 1$ and $\|A - B K\|_{\mathrm{op}} < 2$. -/
theorem nondeg_closedLoopNominal_opNorm_lt_one :
    ‖nondegAP - nondegBP * nondegK‖ ≤ Real.sqrt (137 / 320) ∧
      ‖nondegAP - nondegBP * nondegK‖ < 7 / 10 ∧ ‖nondegAP - nondegBP * nondegK‖ < 1 ∧
      ‖nondegA - nondegB * nondegK‖ < 2 := by
  have hle : ‖nondegAP - nondegBP * nondegK‖ ≤ Real.sqrt (137 / 320) :=
    (l2_opNorm_le_sqrt_trace_mul_transpose _).trans_eq <| by
      rw [trace_mul_transpose_fin_two, nondeg_closedLoopNominal_eq.1]; norm_num
  have hlt := hle.trans_lt (by rw [Real.sqrt_lt' (by norm_num)]; norm_num :
    Real.sqrt (137 / 320) < 7 / 10)
  have hsm := congrArg norm nondeg_closedLoopNominal_eq.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num)] at hsm
  exact ⟨hle, hlt, hlt.trans (by norm_num), by linarith⟩

/-- Exact spectral operator norms of the Section 7.2 system matrices. -/
theorem nondeg_system_opNorms :
    ‖nondegAdP‖ = 1 / 40 ∧ ‖nondegBP‖ = Real.sqrt (5 / 16) ∧
      ‖nondegD‖ = Real.sqrt (1 / 50) ∧ ‖nondegC * nondegBP‖ = 1 / 2 ∧
      ‖nondegC * (nondegAP - nondegBP * nondegK)‖ = Real.sqrt (37 / 1600) ∧
      ‖nondegC * nondegAdP‖ = Real.sqrt (1 / 1280) ∧ ‖nondegC * nondegD‖ = 3 / 20 := by
  have hAdP : nondegAdP = (-1 / 40 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [nondegAdP_def, nondegAd_def, smul_smul]; norm_num
  have hBP : nondegBP = Matrix.of ![![(-1 / 4 : ℝ)], ![-1 / 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nondegBP_def, nondegB_def]; norm_num
  have hCAcl : nondegC * (nondegAP - nondegBP * nondegK) =
      Matrix.of ![![(3 / 20 : ℝ), -1 / 40]] := by
    rw [nondeg_closedLoopNominal_eq.1]; ext i j; fin_cases i; fin_cases j <;>
      simp [nondegC_def, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num
  have hCAdP : nondegC * nondegAdP = Matrix.of ![![(-1 / 40 : ℝ), -1 / 80]] := by
    rw [hAdP]; ext i j; fin_cases i; fin_cases j <;> simp [nondegC_def]; norm_num
  have hCD : nondegC * nondegD = Matrix.of ![![(3 / 20 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [nondegC_def, nondegD_def]; norm_num
  exact ⟨by rw [hAdP, Matrix.l2_opNorm_smul_one, Real.norm_eq_abs]; norm_num,
    by rw [hBP, l2_opNorm_col2]; norm_num, by rw [nondegD_def, l2_opNorm_col2]; norm_num,
    by rw [nondegC_mul_nondegBP_eq, l2_opNorm_one_by_one]; norm_num,
    by rw [hCAcl, l2_opNorm_row2]; norm_num, by rw [hCAdP, l2_opNorm_row2]; norm_num,
    by rw [hCD, l2_opNorm_one_by_one]; norm_num⟩

/-- Verification of `\eqref{eq:r0_sufficient}` at $r_0 = r_{d,0} = 2$, $\rho_{\max} = 1/5$,
$\delta_{\max} = 1/10$. -/
theorem nondeg_r0_sufficient :
    (‖nondegAdP‖ * 2 + (1 / 5 : ℝ) * ‖nondegBP‖ + (1 / 10 : ℝ) * ‖nondegD‖) /
        (1 - ‖nondegAP - nondegBP * nondegK‖) ≤ 2 := by
  obtain ⟨hAdP, hBP, hD, _, _, _, _⟩ := nondeg_system_opNorms
  have hAcl := nondeg_closedLoopNominal_opNorm_lt_one.2.1
  have hBP_le : ‖nondegBP‖ ≤ 3 / 5 := hBP ▸ Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hD_le : ‖nondegD‖ ≤ 1 / 5 := hD ▸ Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [div_le_iff₀ (sub_pos.mpr nondeg_closedLoopNominal_opNorm_lt_one.2.2.1), hAdP]; nlinarith

/-- Uniform reaching-phase state bound for Section 7.2 ($r_0 = r_{d,0} = 2$,
$\rho = \rho_{\max} = 1/5$, $\phi = 1/2$, $\delta_{\max} = 1/10$, $\tau = 1$). -/
theorem nondeg_closedLoop_uniform_bound {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    {δ : ℕ → EuclideanSpace ℝ (Fin 1)}
    (htraj : IsClosedLoopTrajectory nondegAP nondegAdP nondegBP nondegC nondegK nondegD
      (1 / 5) (1 / 2) 1 x δ)
    (hx0 : ‖x 0‖ ≤ 2) (hxm1 : ‖x (-1)‖ ≤ 2) (hδ : ∀ k : ℕ, ‖δ k‖ ≤ 1 / 10) :
    (∀ k : ℕ, ‖x k‖ ≤ 2) ∧ (∀ k : ℕ, ‖slidingPerturbationEta nondegAP nondegAdP nondegBP nondegC
      nondegK nondegD 1 x δ k‖ ≤
        alpha0Bound nondegAP nondegAdP nondegBP nondegC nondegK nondegD 2 2 (1 / 10)) :=
  closedLoop_uniform_norm_of_card_one_and_r0_le_rd0 (Fintype.card_fin 1) le_rfl htraj
    (by norm_num) (by norm_num) le_rfl hx0
    (fun j hj1 hjτ ↦ by (obtain rfl : j = 1 := by omega); simpa using hxm1)
    hδ nondeg_closedLoopNominal_opNorm_lt_one.2.2.1 nondeg_r0_sufficient

/-- Exact verification of Section 7.2 reaching-phase constants ($\alpha_0, \beta = 1/5,
s^* < 1/2$, `\eqref{eq:rho_sufficient}`, and $T^* = 3$ for $\|s(0)\|_2 = 3/2$). -/
theorem nondeg_reaching_parameters :
    let α0 := alpha0Bound nondegAP nondegAdP nondegBP nondegC nondegK nondegD 2 2 (1 / 10)
    let β := qsmBeta (nondegC * nondegBP) (1 / 5) (1 / 2)
    let sStar := qsmFixedPoint α0 β
    0 < α0 ∧ α0 < 1 / 2 ∧ (1 / 5 : ℝ) * ‖nondegC * nondegBP‖ ≤ 1 / 2 - α0 ∧
      β = 1 / 5 ∧ sStar < 1 / 2 ∧ reachingTimeBound (3 / 2) (1 / 2) sStar β = 3 := by
  dsimp only
  set α0 := alpha0Bound nondegAP nondegAdP nondegBP nondegC nondegK nondegD 2 2 (1 / 10)
  set β := qsmBeta (nondegC * nondegBP) (1 / 5) (1 / 2); set sStar := qsmFixedPoint α0 β
  obtain ⟨_, _, _, hCBP, hCAcl, hCAdP, hCD⟩ := nondeg_system_opNorms
  have h37 : (304 / 2000 : ℝ) < Real.sqrt (37 / 1600) ∧ Real.sqrt (37 / 1600) < 305 / 2000 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have h5 : (223 / 8000 : ℝ) < Real.sqrt (1 / 1280) ∧ Real.sqrt (1 / 1280) < 224 / 8000 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hα : (37475 / 100000 : ℝ) < α0 ∧ α0 < 376 / 1000 := by
    rw [show α0 = Real.sqrt (37 / 1600) * 2 + Real.sqrt (1 / 1280) * 2 + 3 / 200 by
      dsimp only [α0]; rw [alpha0Bound_def, hCAcl, hCAdP, hCD]; ring]
    exact ⟨by linarith, by linarith⟩
  have hβ : β = 1 / 5 := by dsimp only [β]; rw [qsmBeta_def, hCBP]; norm_num
  have hs : (11 / 24 : ℝ) < sStar ∧ sStar ≤ 61 / 124 := by
    rw [show sStar = α0 / (4 / 5) by dsimp only [sStar]; rw [qsmFixedPoint_def, hβ]; norm_num,
      lt_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]; exact ⟨by linarith, by linarith⟩
  have hT : reachingTimeBound (3 / 2) (1 / 2) sStar β = 3 := by
    have hnum : (0 : ℝ) < 1 / 2 - sStar := by linarith
    have hlog5 : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
    rw [reachingTimeBound_def, hβ, show (1 / (1 / 5 : ℝ)) = 5 by norm_num,
      Nat.ceil_eq_iff (by norm_num), show (((3 : ℕ) - 1 : ℕ) : ℝ) = 2 by norm_num,
      show ((3 : ℕ) : ℝ) = 3 by norm_num, lt_div_iff₀ hlog5, div_le_iff₀ hlog5,
      show (2 : ℝ) * Real.log 5 = Real.log (5 ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
      show (3 : ℝ) * Real.log 5 = Real.log (5 ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact ⟨Real.log_lt_log (by norm_num) ((lt_div_iff₀ hnum).mpr (by linarith)),
      Real.log_le_log (div_pos (by linarith) hnum) ((div_le_iff₀ hnum).mpr (by linarith))⟩
  exact ⟨by linarith, by linarith, by rw [hCBP]; linarith, hβ, by linarith, hT⟩

/-- Direct instantiation of `SlidingMode.lean`'s reaching theorem at step $T^* = 3$ for any
Section 7.2 closed-loop trajectory with $\|s(0)\|_2 = 3/2$. -/
theorem nondeg_reaching_at_step_three {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    {δ : ℕ → EuclideanSpace ℝ (Fin 1)}
    (htraj : IsClosedLoopTrajectory nondegAP nondegAdP nondegBP nondegC nondegK nondegD
      (1 / 5) (1 / 2) 1 x δ)
    (hx0 : ‖x 0‖ ≤ 2) (hxm1 : ‖x (-1)‖ ≤ 2) (hδ : ∀ k : ℕ, ‖δ k‖ ≤ 1 / 10)
    (hs0 : ‖slidingSurface nondegC (x 0)‖ = 3 / 2) :
    ‖slidingSurface nondegC (x 3)‖ ≤ 1 / 2 ∧
      ∃ k : ℕ, k ≤ 3 ∧ ‖slidingSurface nondegC (x k)‖ ≤ 1 / 2 := by
  obtain ⟨_, hη⟩ := nondeg_closedLoop_uniform_bound htraj hx0 hxm1 hδ
  obtain ⟨_, _, _, hβ, hsStar, hT⟩ := nondeg_reaching_parameters
  have h := slidingSurface_reaching_at_reachingTimeBound htraj (by norm_num) (by norm_num) hη
    (by rw [hβ]; norm_num) (by rw [hβ]; norm_num) hsStar (by rw [hs0]; norm_num)
  dsimp only at h; rwa [hs0, hT] at h

/-- Joint non-vacuity witness for `nondeg_reaching_at_step_three` with $x(0) = [1, 1]^\top$,
$x(-1) = 0$, and $\delta \equiv 0$. -/
theorem nondeg_reaching_joint_witness :
    let xInit : ℤ → EuclideanSpace ℝ (Fin 2) := fun z ↦
      if z = 0 then WithLp.toLp 2 ![1, 1] else 0
    let x := closedLoopTrajectory nondegAP nondegAdP nondegBP nondegC nondegK nondegD
      (1 / 5) (1 / 2) 1 xInit 0
    IsClosedLoopTrajectory nondegAP nondegAdP nondegBP nondegC nondegK nondegD
      (1 / 5) (1 / 2) 1 x 0 ∧ ‖x 0‖ ≤ 2 ∧ ‖x (-1)‖ ≤ 2 ∧
      ‖slidingSurface nondegC (x 0)‖ = 3 / 2 ∧ ‖slidingSurface nondegC (x 3)‖ ≤ 1 / 2 := by
  intro xInit x
  have htraj := isClosedLoopTrajectory_closedLoopTrajectory nondegAP nondegAdP nondegBP nondegC
    nondegK nondegD (1 / 5) (1 / 2) 1 xInit 0
  have hx0_eq : x 0 = WithLp.toLp 2 ![1, 1] := by
    simp [x, closedLoopTrajectory_of_nonpos _ _ _ _ _ _ _ _ _ _ _ le_rfl, xInit]
  have hxm1_eq : x (-1) = 0 := by
    simp [x, closedLoopTrajectory_of_nonpos _ _ _ _ _ _ _ _ _ _ _ (z := -1) (by norm_num),
      xInit]
  have hx0_norm : ‖x 0‖ ≤ 2 := by
    rw [hx0_eq]; exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hxm1_norm : ‖x (-1)‖ ≤ 2 := by rw [hxm1_eq, norm_zero]; norm_num
  have hs0 : ‖slidingSurface nondegC (x 0)‖ = 3 / 2 := by
    rw [hx0_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    rw [show slidingSurface nondegC (WithLp.toLp 2 ![1, 1]) 0 = 3 / 2 by
      simp [slidingSurface_def, nondegC_def, eucMulVec_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; norm_num, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by norm_num)]
  exact ⟨htraj, hx0_norm, hxm1_norm, hs0,
    (nondeg_reaching_at_step_three htraj hx0_norm hxm1_norm (fun _ ↦ by simp) hs0).1⟩

/-! ### 5. Exact LMI Feasibility, Theorem 5.4 Instantiation, and Phase-2 Invariance -/

/-- Reported SDP solution $Q$ from Section 7.2. -/
def nondegQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(295 / 100 : ℝ), 42 / 100], ![42 / 100, 318 / 100]]
theorem nondegQ_def :
    nondegQ = Matrix.of ![![(295 / 100 : ℝ), 42 / 100], ![42 / 100, 318 / 100]] := by rfl
/-- Reported SDP solution $\tilde{Y}$ from Section 7.2. -/
def nondegYtilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(32 / 100 : ℝ), 0], ![0, 37 / 100]]
theorem nondegYtilde_def :
    nondegYtilde = Matrix.of ![![(32 / 100 : ℝ), 0], ![0, 37 / 100]] := by rfl
/-- Reported $\mathcal{L}_2$-gain parameter $\gamma^* = 0.24$ from Section 7.2. -/
def nondegGamma : ℝ := 24 / 100
theorem nondegGamma_def : nondegGamma = 24 / 100 := by rfl

/-- Positive definiteness $Q > 0$. -/
theorem nondegQ_posDef : nondegQ.PosDef :=
  (quadForm_two_by_two_pos (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [nondegQ_def])).1

/-- Positive definiteness $\tilde{Y} > 0$. -/
theorem nondegYtilde_posDef : nondegYtilde.PosDef :=
  (quadForm_two_by_two_pos (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [nondegYtilde_def])).1

/-- Strict feasibility of `\eqref{eq:LMI_linear}`:
$(-\mathcal{L}_{\mathrm{LMI}}(\bar{A}, \bar{A}_d, \bar{D}, Q, \tilde{Y}, \gamma^*)) > 0$. -/
theorem nondeg_tractableLMI_posDef :
    (-tractableLMIMatrix (reducedA nondegBP nondegC nondegAP)
      (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD)
      nondegQ nondegYtilde nondegGamma).PosDef := by
  set Abar := reducedA nondegBP nondegC nondegAP
  set Adbar := reducedAd nondegBP nondegC nondegAdP
  set Dbar := reducedD nondegBP nondegC nondegD
  set L := tractableLMIMatrix Abar Adbar Dbar nondegQ nondegYtilde nondegGamma
  have hQsym : nondegQᵀ = nondegQ := by simpa using nondegQ_posDef.isHermitian.eq
  have hYsym : nondegYtildeᵀ = nondegYtilde := by simpa using nondegYtilde_posDef.isHermitian.eq
  have hHerm : (-L).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [L, tractableLMIMatrix_def, Matrix.transpose_neg, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_add,
      hQsym, hYsym, Matrix.transpose_fromCols, Matrix.transpose_fromRows, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hM1 := quadForm_two_by_two_pos (M := nondegQ - nondegYtilde - (11 / 5 : ℝ) • 1)
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [nondegQ_def, nondegYtilde_def])
  have hM2 := quadForm_two_by_two_pos (M := nondegYtilde - (31 / 100 : ℝ) • 1)
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [nondegYtilde_def])
  have hM4 := quadForm_two_by_two_pos (M := nondegQ - (6 / 5 : ℝ) • 1)
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [nondegQ_def])
  have hF1 : ((Abar * nondegQ) * (Abar * nondegQ)ᵀ).trace ≤ (11 / 5 : ℝ) * 1 := by
    rw [trace_mul_transpose_fin_two]; simp [Abar, nondeg_reducedA_eq, nondegQ_def]; norm_num
  have hF2 : ((Adbar * nondegQ) * (Adbar * nondegQ)ᵀ).trace ≤ (31 / 100 : ℝ) * (1 / 10) := by
    rw [trace_mul_transpose_fin_two]; simp [Adbar, nondeg_reducedAd_eq.1, nondegQ_def]; norm_num
  have hF3 : (Dbar * Dbarᵀ).trace ≤ (57 / 1000 : ℝ) * (1 / 10) := by
    rw [trace_mul_transpose_fin_two]; simp [Dbar, nondeg_reducedD_eq.1]; norm_num
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let u1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inl i)))
  let u2 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inr i)))
  let u3 : Fin 1 → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
  let y : Fin 2 → ℝ := fun i ↦ v (Sum.inr i)
  have hv_eq : v = Sum.elim (Sum.elim (Sum.elim u1 u2) u3) y := by
    ext x; rcases x with (((i | j) | k) | l) <;> rfl
  have hquad : star v ⬝ᵥ ((-L) *ᵥ v) = u1 ⬝ᵥ ((nondegQ - nondegYtilde) *ᵥ u1) +
      u2 ⬝ᵥ (nondegYtilde *ᵥ u2) + nondegGamma ^ 2 * (u3 ⬝ᵥ u3) + y ⬝ᵥ (nondegQ *ᵥ y) -
      2 * (y ⬝ᵥ ((Abar * nondegQ) *ᵥ u1)) - 2 * (y ⬝ᵥ ((Adbar * nondegQ) *ᵥ u2)) -
      2 * (y ⬝ᵥ (Dbar *ᵥ u3)) := by
    rw [star_trivial]; conv_lhs => rw [hv_eq]
    simp only [L, tractableLMIMatrix_def, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      sumElim_add, sumElim_dotProduct, dotProduct_add]
    rw [show u1 ⬝ᵥ ((-nondegQ + nondegYtilde) *ᵥ u1) =
        -(u1 ⬝ᵥ ((nondegQ - nondegYtilde) *ᵥ u1)) by
        simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec]; ring,
      show u3 ⬝ᵥ ((-(nondegGamma ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ u3) =
        -(nondegGamma ^ 2 * (u3 ⬝ᵥ u3)) by simp [Matrix.neg_mulVec, Matrix.smul_mulVec],
      dotProduct_mul_transpose_mulVec hQsym Abar, dotProduct_mul_transpose_mulVec hQsym Adbar,
      show u3 ⬝ᵥ (Dbarᵀ *ᵥ y) = y ⬝ᵥ (Dbar *ᵥ u3) by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring
  have hb1 := two_mul_dotProduct_mulVec_le (Abar * nondegQ) (by norm_num) (by norm_num) hF1 y u1
  have hb2 := two_mul_dotProduct_mulVec_le (Adbar * nondegQ) (by norm_num) (by norm_num) hF2 y u2
  have hb3 := two_mul_dotProduct_mulVec_le Dbar (by norm_num) (by norm_num) hF3 y u3
  have hm1 := (hM1.2 u1).1; have hm2 := (hM2.2 u2).1; have hm4 := (hM4.2 y).1
  have hm3 : 0 ≤ (6 / 10000 : ℝ) * (u3 0) ^ 2 := by positivity
  rw [hquad, dotProduct_split_diag _ (11 / 5) u1, dotProduct_split_diag _ (31 / 100) u2,
    dotProduct_split_diag _ (6 / 5) y, show nondegGamma ^ 2 * (u3 ⬝ᵥ u3) =
      (6 / 10000 : ℝ) * (u3 0) ^ 2 + (57 / 1000 : ℝ) * (u3 ⬝ᵥ u3) by
      simp [nondegGamma_def, dotProduct]; ring]
  by_cases hu1 : u1 ≠ 0; · linarith [(hM1.2 u1).2 hu1]
  by_cases hu2 : u2 ≠ 0; · linarith [(hM2.2 u2).2 hu2]
  by_cases hu3 : u3 ≠ 0
  · have hu30 : u3 0 ≠ 0 := fun h0 ↦ hu3 (funext fun i ↦ by fin_cases i; exact h0)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 6 / 10000) (sq_pos_of_ne_zero hu30)]
  by_cases hy : y ≠ 0; · linarith [(hM4.2 y).2 hy]
  push Not at hu1 hu2 hu3 hy
  exfalso; apply hv; rw [hv_eq, hu1, hu2, hu3, hy]
  ext x; rcases x with (((i | j) | k) | l) <;> rfl

/-- Remark 5.9 small-gain condition $\|[\bar{A}\ \ \bar{A}_d\ \ \bar{D}]\|_{\mathrm{op}}^2 \le
\frac{1513}{5120} < \frac{1}{2}$ and analytic feasibility at `(1, (1/2) • 1, 3/5)`. -/
theorem nondeg_smallGain_condition :
    ‖reducedBlockRow (reducedA nondegBP nondegC nondegAP)
        (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD)‖ ^ 2 < 1 / 2 ∧
      (-tractableLMIMatrix (reducedA nondegBP nondegC nondegAP)
        (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD)
        1 ((1 / 2 : ℝ) • 1) (3 / 5)).PosDef := by
  set F := reducedBlockRow (reducedA nondegBP nondegC nondegAP)
    (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD)
  have hsq : ‖F‖ ^ 2 ≤ 1513 / 5120 :=
    (pow_le_pow_left₀ (norm_nonneg F) ((l2_opNorm_le_sqrt_trace_mul_transpose F).trans_eq <|
      congrArg Real.sqrt <| by
        rw [trace_mul_transpose_fin_two]
        simp [F, reducedBlockRow_def, Fintype.sum_sum_type, nondeg_reducedA_eq,
          nondeg_reducedAd_eq.1, nondeg_reducedD_eq.1]; norm_num) 2).trans_eq
      (Real.sq_sqrt (by norm_num))
  have hlt : ‖F‖ ^ 2 < 1 / 2 := hsq.trans_lt (by norm_num)
  exact ⟨hlt, (tractableLMI_half_posDef _ _ _ hlt
    ((sq_lt_sq₀ (norm_nonneg F) (by norm_num)).mp (hsq.trans_lt (by norm_num)))).2.2.2⟩

/-- Direct instantiation of **Theorem 5.4(a)** on the Section 7.2 system with recovered
$X = Q^{-1}, Y = Q^{-1} \tilde{Y} Q^{-1}$ when $\delta \equiv 0$. -/
theorem nondeg_stability_asymptotic {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hTraj : IsReducedTrajectory (reducedA nondegBP nondegC nondegAP)
      (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD) 1 x 0) :
    (∀ k : ℕ, slidingSurface nondegC (x ((k : ℤ) + 1)) = 0) ∧
      (∀ k₀ k : ℕ, k₀ ≤ k → ‖x k‖ ≤ Real.sqrt
        (lyapunovKrasovskii nondegQ⁻¹ (nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹) 1 x k₀ /
          nondegQ_posDef.inv.isHermitian.minEigenvalue)) ∧
      Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
      Filter.Tendsto (fun k : ℕ ↦ x k) Filter.atTop (nhds 0) := by
  obtain ⟨hX, hY, hEquiv, _⟩ := tractableLMI_recovery_posDef_and_equiv
    (reducedA nondegBP nondegC nondegAP) (reducedAd nondegBP nondegC nondegAdP)
    (reducedD nondegBP nondegC nondegD) nondegQ_posDef nondegYtilde_posDef nondegGamma
  have hS := hEquiv.mp nondeg_tractableLMI_posDef
  exact ⟨slidingSurface_succ_eq_zero_of_isReducedTrajectory nondeg_isAdmissibleDeformation hTraj,
    fun _ _ h ↦ norm_le_sqrt_lyapunovKrasovskii_of_le_of_schurBMIMatrix hX hY hS hTraj h,
    (summable_and_tsum_norm_sq_le_of_schurBMIMatrix hX hY hS hTraj).1,
    tendsto_zero_of_schurBMIMatrix hX hY hS hTraj⟩

/-- Direct instantiation of **Theorem 5.4(b)** on the Section 7.2 system with recovered
$X = Q^{-1}, Y = Q^{-1} \tilde{Y} Q^{-1}, \gamma^* = 0.24$. -/
theorem nondeg_stability_l2_gain {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    {δ : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hTraj : IsReducedTrajectory (reducedA nondegBP nondegC nondegAP)
      (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD) 1 x δ) :
    let X := nondegQ⁻¹
    let Y := nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹
    let hRaw : (-rawBMIMatrix (reducedA nondegBP nondegC nondegAP)
        (reducedAd nondegBP nondegC nondegAdP) (reducedD nondegBP nondegC nondegD)
        X Y nondegGamma).PosDef :=
      (tractableLMI_recovery_posDef_and_equiv _ _ _
        nondegQ_posDef nondegYtilde_posDef nondegGamma).2.2.2.mp nondeg_tractableLMI_posDef
    let μ := hRaw.isHermitian.minEigenvalue
    (∀ k : ℕ, slidingSurface nondegC (x ((k : ℤ) + 1)) = 0) ∧
      (∀ N : ℕ, ∑ k ∈ Finset.Icc 0 N, ‖x k‖ ^ 2 ≤
        (1 / μ) * (lyapunovKrasovskii X Y 1 x 0 +
          nondegGamma ^ 2 * ∑ k ∈ Finset.Icc 0 N, ‖δ k‖ ^ 2)) ∧
      (x 0 = 0 → x (-1) = 0 → Summable (fun k : ℕ ↦ ‖δ k‖ ^ 2) →
        Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
          Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2) ≤
            (nondegGamma / Real.sqrt μ) * Real.sqrt (∑' k : ℕ, ‖δ k‖ ^ 2)) := by
  obtain ⟨hX, hY, _, _⟩ := tractableLMI_recovery_posDef_and_equiv _ _ _ nondegQ_posDef
    nondegYtilde_posDef nondegGamma
  intro X Y hRaw μ
  exact ⟨slidingSurface_succ_eq_zero_of_isReducedTrajectory nondeg_isAdmissibleDeformation hTraj,
    fun N ↦ cumulative_l2_gain_bound hX hY hRaw hTraj N,
    fun hx0 hxm1 hδ ↦ summable_and_l2_gain_of_zero_init hX hY hRaw
      (by rw [nondegGamma_def]; norm_num) hx0 (fun i ↦ by fin_cases i; exact hxm1) hTraj hδ⟩

/-- Exact rational entries of $X = Q^{-1}$. -/
theorem nondeg_X_eq :
    nondegQ⁻¹ =
      Matrix.of ![![(5300 / 15341 : ℝ), -700 / 15341], ![-700 / 15341, 14750 / 46023]] :=
  Matrix.inv_eq_right_inv <| by ext i j; fin_cases i <;> fin_cases j <;>
    simp [nondegQ_def, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num

/-- Spectral lower bound $\lambda_{\min}(X) \ge 1/4$ (from $X - \frac{1}{4} I_2 > 0$). -/
theorem nondeg_minEigenvalue_X_ge_quarter :
    (1 / 4 : ℝ) ≤ nondegQ_posDef.inv.isHermitian.minEigenvalue := by
  let X := nondegQ⁻¹; have hHerm : X.IsHermitian := nondegQ_posDef.inv.isHermitian
  have hM := (quadForm_two_by_two_pos (M := X - (1 / 4 : ℝ) • 1)
    (by refine ⟨?_, ?_, ?_⟩ <;> simp [X, nondeg_X_eq]; all_goals norm_num)).2
  let idx : Fin (Fintype.card (Fin 2)) := ⟨Fintype.card (Fin 2) - 1, by simp⟩
  let j : Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) idx
  let u : EuclideanSpace ℝ (Fin 2) := hHerm.eigenvectorBasis j
  have hu_norm : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [show u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq],
      hHerm.eigenvectorBasis.orthonormal.1 j, one_pow]
  have hmul : X *ᵥ u.ofLp = (hHerm.eigenvalues j) • u.ofLp := hHerm.mulVec_eigenvectorBasis j
  have heig : hHerm.eigenvalues j = hHerm.minEigenvalue := by
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHerm idx,
      ← hHerm.minEigenvalue_eq_eigenvalues₀_last]
  have hq := (hM u.ofLp).1
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hmul, hu_norm, mul_one, heig] at hq; linarith

/-- Exact initial Lyapunov value $V_0 = 25/174$ and certified level-set radius bound $r < 4/5$
for $x(0) = [1/2, 1/2]^\top, x(-1) = 0$. -/
theorem nondeg_lyapunovV0_and_radius {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = WithLp.toLp 2 ![1 / 2, 1 / 2]) (hxm1 : x (-1) = 0) :
    let X := nondegQ⁻¹
    let Y := nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹
    let r := Real.sqrt (lyapunovKrasovskii X Y 1 x 0 /
      nondegQ_posDef.inv.isHermitian.minEigenvalue)
    lyapunovKrasovskii X Y 1 x 0 = 25 / 174 ∧ 0 ≤ r ∧ r < 4 / 5 := by
  dsimp only
  have hV0 : lyapunovKrasovskii nondegQ⁻¹ (nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹) 1 x 0 =
      25 / 174 := by
    rw [lyapunovKrasovskii_def, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, zero_sub, hxm1, map_zero, inner_zero_left,
      add_zero, hx0, PiLp.inner_apply, eucMulVec_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, nondeg_X_eq]; norm_num
  have hdiv : lyapunovKrasovskii nondegQ⁻¹ (nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹) 1 x 0 /
      nondegQ_posDef.inv.isHermitian.minEigenvalue ≤ (25 / 174 : ℝ) / (1 / 4) := by
    rw [hV0]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) nondeg_minEigenvalue_X_ge_quarter
  exact ⟨hV0, Real.sqrt_nonneg _,
    lt_of_le_of_lt (Real.sqrt_le_sqrt hdiv) (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)⟩

/-- Phase-2 band invariance (`\eqref{eq:inv_condition}`): $\|\Phi_\rho\|_{\mathrm{op}} r +
\|C A_{d,P}\|_{\mathrm{op}} r + \delta_{\max} \|C D\|_{\mathrm{op}} \le 1/2$. -/
theorem nondeg_phase2_band_invariance_condition {x : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = WithLp.toLp 2 ![1 / 2, 1 / 2]) (hxm1 : x (-1) = 0) :
    let r := Real.sqrt
      (lyapunovKrasovskii nondegQ⁻¹ (nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹) 1 x 0 /
        nondegQ_posDef.inv.isHermitian.minEigenvalue)
    ‖phiRho nondegAP nondegBP nondegK nondegC (1 / 5) (1 / 2)‖ * r +
      ‖nondegC * nondegAdP‖ * r + (1 / 10 : ℝ) * ‖nondegC * nondegD‖ ≤ 1 / 2 := by
  dsimp only; obtain ⟨_, _, _, _, _, hCAdP, hCD⟩ := nondeg_system_opNorms
  obtain ⟨_, hr_nonneg, hr_lt⟩ := nondeg_lyapunovV0_and_radius hx0 hxm1
  have hphi_lt : ‖phiRho nondegAP nondegBP nondegK nondegC (1 / 5) (1 / 2)‖ < 9 / 25 := by
    rw [show phiRho nondegAP nondegBP nondegK nondegC (1 / 5) (1 / 2) =
        Matrix.of ![![(7 / 20 : ℝ), 3 / 40]] by
      rw [phiRho_def, nondeg_closedLoopNominal_eq.1]
      ext i j; fin_cases i; fin_cases j <;> simp [nondegC_def, nondegBP_def, nondegB_def]
      all_goals norm_num, l2_opNorm_row2, Real.sqrt_lt' (by norm_num)]; norm_num
  have hCAdP_lt : ‖nondegC * nondegAdP‖ < 3 / 100 := by
    rw [hCAdP, Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hCD]; nlinarith

/-- Direct instantiation of `SlidingMode.lean`'s `slidingSurface_band_invariant` with the
certified Section 7.2 level-set bound $r$. -/
theorem nondeg_phase2_band_invariant {x₀ x : ℤ → EuclideanSpace ℝ (Fin 2)}
    {δ : ℕ → EuclideanSpace ℝ (Fin 1)} {k0 : ℕ}
    (hx0_init : x₀ 0 = WithLp.toLp 2 ![1 / 2, 1 / 2]) (hx0_m1 : x₀ (-1) = 0)
    (htraj : IsClosedLoopTrajectory nondegAP nondegAdP nondegBP nondegC nondegK nondegD
      (1 / 5) (1 / 2) 1 x δ)
    (hx : ∀ k ≥ k0,
      ‖x k‖ ≤ Real.sqrt (lyapunovKrasovskii nondegQ⁻¹ (nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹)
        1 x₀ 0 / nondegQ_posDef.inv.isHermitian.minEigenvalue))
    (hxd : ∀ k ≥ k0,
      ‖x ((k : ℤ) - 1)‖ ≤ Real.sqrt
        (lyapunovKrasovskii nondegQ⁻¹ (nondegQ⁻¹ * nondegYtilde * nondegQ⁻¹) 1 x₀ 0 /
          nondegQ_posDef.inv.isHermitian.minEigenvalue))
    (hδ : ∀ k ≥ k0, ‖δ k‖ ≤ 1 / 10)
    (hsk0 : ‖slidingSurface nondegC (x k0)‖ ≤ 1 / 2) :
    ∀ k ≥ k0, ‖slidingSurface nondegC (x k)‖ ≤ 1 / 2 :=
  slidingSurface_band_invariant htraj (by norm_num)
    (nondeg_phase2_band_invariance_condition hx0_init hx0_m1) hx hxd hδ hsk0

end Papers.arxiv_2605_08126
