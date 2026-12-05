module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13464.MatrixTools

/-!
# Exact Maximum-Determinant Posterior-Covariance Optimizer

This module formalizes Section 4.1 (`subsec:max-det-solution`) and Proposition 1 (`prop:max-det`)
of `arXiv:2610.13464v1`: over the feasible set
$$\mathcal{F}_{X,Y} = \{\Gamma \in \mathbb{S}_{++}^{d_M} : \Gamma \preceq \Gamma_X,\
  \Gamma \preceq \Gamma_Y\},$$
there is a unique determinant maximizer $\Gamma^\star$, given in closed form via the generalized
eigendecomposition of $(\Gamma_Y, \Gamma_X)$ by
$$\Gamma^\star = T^{-1} D T^{-\top} = \Gamma_X^{1/2} U D U^\top \Gamma_X^{1/2}, \qquad
  D = \mathrm{diag}(\min\{1, \lambda_1\}, \ldots, \min\{1, \lambda_{d_M}\}).$$

## Main declarations

* `feasiblePostCovs`, `feasiblePostCovs_mem_iff`, `feasiblePostCovs_comm`.
* `optDiagEntries`, `optDiagEntries_apply`, `optDiagMatrix`, `optDiagMatrix_def`,
  `posDef_optDiagMatrix`, `optDiagMatrix_le_one`, `optDiagMatrix_le_diagonal_genEigenvalues`,
  `det_optDiagMatrix`.
* `optPostCov`, `optPostCov_def`, `optPostCov_eq_sqrt_mul`, `simDiagTransform_mul_optPostCov`,
  `isHermitian_optPostCov`, `posDef_optPostCov`, `optPostCov_le_left`, `optPostCov_le_right`.
* `optPostCov_mem_feasiblePostCovs`, `det_optPostCov`, `det_optPostCov_eq_det_left_mul`,
  `det_right_div_det_optPostCov`, `det_le_det_optPostCov_of_mem_feasiblePostCovs`,
  `eq_optPostCov_of_mem_feasiblePostCovs_of_det_eq`, `existsUnique_max_det_feasiblePostCovs`,
  `optPostCov_comm`.

## Source correspondence

Formalizes Section 2 (`main contribution` Equations (16)–(20)), Section 4.1
(`subsec:max-det-solution`, `eq:feasible-posterior-covariances`, `eq:max-det-posterior-covariance`,
Proposition 1 `prop:max-det`, Equations (39)–(55)), and the determinant-ratio identity
(`eq:ui-x-det-ratio`, Equation (74)) of Ohad Sheelo, Tal Golan, and Ari Pakman, "Gaussian BROJA
Partial Information Decomposition in Closed Form" (`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open Matrix Real
open scoped MatrixOrder

namespace Papers.arxiv_2610_13464

section MaxDetOptimizer

/-- The feasible family `ℱ_{X,Y} = {Γ ∈ 𝕊_{++} : Γ ≤ Γ_X ∧ Γ ≤ Γ_Y}` of positive-definite
posterior-error covariance matrices dominated by both source conditional covariances
(`eq:feasible-posterior-covariances`). -/
def feasiblePostCovs {ι : Type*} (Γ_X Γ_Y : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  { Γ | Γ.PosDef ∧ Γ ≤ Γ_X ∧ Γ ≤ Γ_Y }

/-- Membership characterization for `feasiblePostCovs`. -/
@[simp, grind =]
theorem feasiblePostCovs_mem_iff {ι : Type*} (Γ_X Γ_Y Γ : Matrix ι ι ℝ) :
    Γ ∈ feasiblePostCovs Γ_X Γ_Y ↔ Γ.PosDef ∧ Γ ≤ Γ_X ∧ Γ ≤ Γ_Y :=
  Iff.rfl

/-- Symmetry of the feasible set `ℱ_{X,Y}` under swapping `Γ_X` and `Γ_Y`. -/
theorem feasiblePostCovs_comm {ι : Type*} (Γ_X Γ_Y : Matrix ι ι ℝ) :
    feasiblePostCovs Γ_X Γ_Y = feasiblePostCovs Γ_Y Γ_X := by
  ext Γ
  simp only [feasiblePostCovs_mem_iff]
  tauto

private lemma diagonal_le_diagonal_iff {ι : Type*} [DecidableEq ι] {d₁ d₂ : ι → ℝ} :
    Matrix.diagonal d₁ ≤ Matrix.diagonal d₂ ↔ ∀ i, d₁ i ≤ d₂ i := by
  have hsub : Matrix.diagonal d₂ - Matrix.diagonal d₁ = Matrix.diagonal (fun i ↦ d₂ i - d₁ i) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  rw [Matrix.le_iff, hsub, diagonal_posSemidef_iff]
  exact ⟨fun h i ↦ sub_nonneg.mp (h i), fun h i ↦ sub_nonneg.mpr (h i)⟩

private lemma diag_le_of_le {ι : Type*} {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (i : ι) :
    A i i ≤ B i i := by
  have hdiag : 0 ≤ (B - A) i i := (posSemidef_sub_of_le hAB).diag_nonneg
  simp only [Matrix.sub_apply] at hdiag
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma nonsing_inv_mul_of_unit {M : Matrix ι ι ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_nonsing_inv_of_unit {M : Matrix ι ι ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma isUnit_inv_of_unit {M : Matrix ι ι ℝ} (hM : IsUnit M) : IsUnit M⁻¹ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    isUnit_iff_ne_zero]
  exact inv_ne_zero ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero

/-- Diagonal entries `dᵢ := min(1, λᵢ)` of the maximum-determinant optimizer (`eq:D-def`). -/
def optDiagEntries (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) (i : ι) : ℝ :=
  min 1 (genEigenvalues Γ_X Γ_Y hY i)

/-- Evaluation of `optDiagEntries`. -/
@[simp, grind =]
theorem optDiagEntries_apply (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) (i : ι) :
    optDiagEntries Γ_X Γ_Y hY i = min 1 (genEigenvalues Γ_X Γ_Y hY i) := by
  rfl

/-- Every diagonal entry `dᵢ = min(1, λᵢ)` is strictly positive when `Γ_X, Γ_Y ≻ 0`. -/
theorem optDiagEntries_pos {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) (i : ι) :
    0 < optDiagEntries Γ_X Γ_Y hY.isHermitian i :=
  lt_min zero_lt_one (genEigenvalues_pos hX hY i)

/-- Diagonal matrix `D := diag(min(1, λ₁), ..., min(1, λ_{d_M}))` (`eq:D-def`). -/
def optDiagMatrix (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) : Matrix ι ι ℝ :=
  Matrix.diagonal (optDiagEntries Γ_X Γ_Y hY)

/-- Definitional unfolding of `optDiagMatrix`. -/
theorem optDiagMatrix_def (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    optDiagMatrix Γ_X Γ_Y hY = Matrix.diagonal (optDiagEntries Γ_X Γ_Y hY) := by
  rfl

/-- `optDiagMatrix` is positive definite when `Γ_X, Γ_Y ≻ 0`. -/
theorem posDef_optDiagMatrix {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    (optDiagMatrix Γ_X Γ_Y hY.isHermitian).PosDef := by
  rw [optDiagMatrix_def, diagonal_posDef_iff]
  exact optDiagEntries_pos hX hY

/-- `optDiagMatrix` is bounded above by the identity matrix (`D ≤ I`). -/
theorem optDiagMatrix_le_one (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    optDiagMatrix Γ_X Γ_Y hY ≤ 1 := by
  rw [optDiagMatrix_def, ← Matrix.diagonal_one, diagonal_le_diagonal_iff]
  intro i
  exact min_le_left 1 _

/-- `optDiagMatrix` is bounded above by `Λ = diag(λ₁, ..., λ_{d_M})` (`D ≤ Λ`). -/
theorem optDiagMatrix_le_diagonal_genEigenvalues
    (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    optDiagMatrix Γ_X Γ_Y hY ≤ Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY) := by
  rw [optDiagMatrix_def, diagonal_le_diagonal_iff]
  intro i
  exact min_le_right 1 _

/-- Determinant of `optDiagMatrix`: `det D = ∏ i, min(1, λᵢ)`. -/
theorem det_optDiagMatrix (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    (optDiagMatrix Γ_X Γ_Y hY).det = ∏ i, min 1 (genEigenvalues Γ_X Γ_Y hY i) := by
  rw [optDiagMatrix_def, Matrix.det_diagonal]
  rfl

/-- Exact maximum-determinant posterior-covariance optimizer `Γ^\star := T⁻¹ D T⁻ᵀ`
(`eq:gamma-star`). -/
def optPostCov (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) : Matrix ι ι ℝ :=
  (simDiagTransform Γ_X Γ_Y hY)⁻¹ * optDiagMatrix Γ_X Γ_Y hY *
    ((simDiagTransform Γ_X Γ_Y hY)⁻¹)ᵀ

/-- Definitional unfolding of `optPostCov`. -/
theorem optPostCov_def (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    optPostCov Γ_X Γ_Y hY =
      (simDiagTransform Γ_X Γ_Y hY)⁻¹ * optDiagMatrix Γ_X Γ_Y hY *
        ((simDiagTransform Γ_X Γ_Y hY)⁻¹)ᵀ := by
  rfl

/-- Congruence by `T = simDiagTransform Γ_X Γ_Y hY` maps `optPostCov` to `optDiagMatrix`
(`T Γ^\star Tᵀ = D`). -/
theorem simDiagTransform_mul_optPostCov {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    simDiagTransform Γ_X Γ_Y hY * optPostCov Γ_X Γ_Y hY * (simDiagTransform Γ_X Γ_Y hY)ᵀ =
      optDiagMatrix Γ_X Γ_Y hY := by
  set T := simDiagTransform Γ_X Γ_Y hY
  have hT : IsUnit T := isUnit_simDiagTransform hX hY
  have hT_mul : T * T⁻¹ = 1 := mul_nonsing_inv_of_unit hT
  have hTT_mul : (T⁻¹)ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, hT_mul, Matrix.transpose_one]
  calc T * optPostCov Γ_X Γ_Y hY * Tᵀ
      = (T * T⁻¹) * optDiagMatrix Γ_X Γ_Y hY * ((T⁻¹)ᵀ * Tᵀ) := by
          rw [optPostCov_def]; change T * (T⁻¹ * optDiagMatrix Γ_X Γ_Y hY * (T⁻¹)ᵀ) * Tᵀ = _
          simp only [Matrix.mul_assoc]
    _ = optDiagMatrix Γ_X Γ_Y hY := by rw [hT_mul, hTT_mul, Matrix.one_mul, Matrix.mul_one]

/-- Equivalent factored form of `optPostCov` (`Main_Paper.tex:322-324`):
`Γ^\star = Γ_X^{1/2} U D Uᵀ Γ_X^{1/2}`. -/
theorem optPostCov_eq_sqrt_mul {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    optPostCov Γ_X Γ_Y hY =
      CFC.sqrt Γ_X * genEigenbasisMatrix Γ_X Γ_Y hY * optDiagMatrix Γ_X Γ_Y hY *
        (genEigenbasisMatrix Γ_X Γ_Y hY)ᵀ * CFC.sqrt Γ_X := by
  set T := simDiagTransform Γ_X Γ_Y hY
  set U := genEigenbasisMatrix Γ_X Γ_Y hY
  have hUT_mul : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [genEigenbasisMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  have hTinv : T⁻¹ = CFC.sqrt Γ_X * U := by
    refine Matrix.inv_eq_right_inv ?_
    calc T * (CFC.sqrt Γ_X * U)
        = Uᵀ * (invSqrt Γ_X * (invSqrt Γ_X)⁻¹) * U := by
            dsimp only [T, U]
            rw [simDiagTransform_def, invSqrt_inv hX]
            simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by
            rw [mul_nonsing_inv_of_unit (isUnit_invSqrt hX), Matrix.mul_one]
      _ = 1 := hUT_mul
  have hsqrtT : (CFC.sqrt Γ_X)ᵀ = CFC.sqrt Γ_X := by
    rw [← invSqrt_inv hX, Matrix.transpose_nonsing_inv, invSqrt_transpose]
  rw [optPostCov_def]
  change T⁻¹ * optDiagMatrix Γ_X Γ_Y hY * (T⁻¹)ᵀ = _
  rw [hTinv, Matrix.transpose_mul, hsqrtT]
  simp only [Matrix.mul_assoc]

/-- `optPostCov` is symmetric (Hermitian). -/
theorem isHermitian_optPostCov (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    (optPostCov Γ_X Γ_Y hY).IsHermitian := by
  rw [optPostCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.isHermitian_mul_mul_conjTranspose _ ?_
  rw [optDiagMatrix_def, Matrix.isHermitian_iff_isSymm]
  exact Matrix.isSymm_diagonal _

/-- `optPostCov` is positive definite when `Γ_X, Γ_Y ≻ 0`. -/
theorem posDef_optPostCov {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    (optPostCov Γ_X Γ_Y hY.isHermitian).PosDef := by
  rw [optPostCov_def]
  exact (congruence_posDef_iff (isUnit_inv_of_unit (isUnit_simDiagTransform hX hY.isHermitian))).mpr
    (posDef_optDiagMatrix hX hY)

/-- `optPostCov` is dominated by `Γ_X` in the Loewner order (`Γ^\star ≤ Γ_X`). -/
theorem optPostCov_le_left {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    optPostCov Γ_X Γ_Y hY ≤ Γ_X := by
  have hT : IsUnit (simDiagTransform Γ_X Γ_Y hY) := isUnit_simDiagTransform hX hY
  rw [← congruence_le_iff hT, simDiagTransform_mul_optPostCov hX hY,
    simDiagTransform_mul_left hX hY]
  exact optDiagMatrix_le_one Γ_X Γ_Y hY

/-- `optPostCov` is dominated by `Γ_Y` in the Loewner order (`Γ^\star ≤ Γ_Y`). -/
theorem optPostCov_le_right {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    optPostCov Γ_X Γ_Y hY ≤ Γ_Y := by
  have hT : IsUnit (simDiagTransform Γ_X Γ_Y hY) := isUnit_simDiagTransform hX hY
  rw [← congruence_le_iff hT, simDiagTransform_mul_optPostCov hX hY,
    simDiagTransform_mul_right Γ_X Γ_Y hY]
  exact optDiagMatrix_le_diagonal_genEigenvalues Γ_X Γ_Y hY

/-- Feasibility part of Proposition 1 (`prop:max-det`): `Γ^\star ∈ ℱ_{X,Y}`. -/
theorem optPostCov_mem_feasiblePostCovs {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    optPostCov Γ_X Γ_Y hY.isHermitian ∈ feasiblePostCovs Γ_X Γ_Y :=
  ⟨posDef_optPostCov hX hY, optPostCov_le_left hX hY.isHermitian,
    optPostCov_le_right hX hY.isHermitian⟩

/-- Closed-form determinant of `optPostCov` (`eq:gamma-star-det`):
`det Γ^\star = det(T⁻¹)² ∏ i, min(1, λᵢ)`. -/
theorem det_optPostCov (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    (optPostCov Γ_X Γ_Y hY).det =
      ((simDiagTransform Γ_X Γ_Y hY)⁻¹).det ^ 2 * ∏ i, min 1 (genEigenvalues Γ_X Γ_Y hY i) := by
  rw [optPostCov_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_optDiagMatrix]
  ring

/-- Equivalent determinant formula `det Γ^\star = det Γ_X ∏ i, min(1, λᵢ)`. -/
theorem det_optPostCov_eq_det_left_mul {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    (optPostCov Γ_X Γ_Y hY).det =
      Γ_X.det * ∏ i, min 1 (genEigenvalues Γ_X Γ_Y hY i) := by
  rw [det_optPostCov, det_inv_simDiagTransform_sq hX hY]

/-- Ratio of determinants `det Γ_Y / det Γ^\star = ∏ i, λᵢ / min(1, λᵢ)` (`eq:ui-x-det-ratio`,
Equation (74)). -/
theorem det_right_div_det_optPostCov {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    Γ_Y.det / (optPostCov Γ_X Γ_Y hY.isHermitian).det =
      ∏ i, (genEigenvalues Γ_X Γ_Y hY.isHermitian i /
        min 1 (genEigenvalues Γ_X Γ_Y hY.isHermitian i)) := by
  set T := simDiagTransform Γ_X Γ_Y hY.isHermitian
  have hT : IsUnit T := isUnit_simDiagTransform hX hY.isHermitian
  have hTdet_ne : T.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det T).mp hT |>.ne_zero
  have hTinv_det : (T⁻¹).det = (T.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hTY : (T.det) ^ 2 * Γ_Y.det = ∏ i, genEigenvalues Γ_X Γ_Y hY.isHermitian i := by
    have hmul := congrArg Matrix.det (simDiagTransform_mul_right Γ_X Γ_Y hY.isHermitian)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hmul
    linarith
  have hY_det : Γ_Y.det = ((T⁻¹).det) ^ 2 * ∏ i, genEigenvalues Γ_X Γ_Y hY.isHermitian i := by
    rw [hTinv_det, ← hTY]
    field_simp [hTdet_ne]
  have hTinv_pos : ((T⁻¹).det) ^ 2 ≠ 0 := by
    rw [det_inv_simDiagTransform_sq hX hY.isHermitian]
    exact hX.det_pos.ne'
  rw [hY_det, det_optPostCov, mul_div_mul_left _ _ hTinv_pos, Finset.prod_div_distrib]

/-- Optimality part of Proposition 1 (`prop:max-det`): every `Γ ∈ ℱ_{X,Y}` satisfies
`det Γ ≤ det Γ^\star`. -/
theorem det_le_det_optPostCov_of_mem_feasiblePostCovs {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) {Γ : Matrix ι ι ℝ}
    (hΓ : Γ ∈ feasiblePostCovs Γ_X Γ_Y) :
    Γ.det ≤ (optPostCov Γ_X Γ_Y hY.isHermitian).det := by
  rcases hΓ with ⟨hΓ_pd, hΓ_X, hΓ_Y⟩
  set T := simDiagTransform Γ_X Γ_Y hY.isHermitian
  have hT : IsUnit T := isUnit_simDiagTransform hX hY.isHermitian
  set C := T * Γ * Tᵀ
  have hC_pd : C.PosDef := (congruence_posDef_iff hT).mpr hΓ_pd
  have hC_one : C ≤ 1 := by
    rw [← simDiagTransform_mul_left hX hY.isHermitian]
    exact (congruence_le_iff hT).mpr hΓ_X
  have hC_lam : C ≤ Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY.isHermitian) := by
    rw [← simDiagTransform_mul_right Γ_X Γ_Y hY.isHermitian]
    exact (congruence_le_iff hT).mpr hΓ_Y
  have hC_diag_le : ∀ i, C i i ≤ optDiagEntries Γ_X Γ_Y hY.isHermitian i := fun i ↦ by
    rw [optDiagEntries_apply, le_min_iff]
    refine ⟨?_, ?_⟩
    · simpa [Matrix.one_apply_eq] using diag_le_of_le hC_one i
    · simpa [Matrix.diagonal_apply_eq] using diag_le_of_le hC_lam i
  have hC_det_le : C.det ≤ ∏ i, optDiagEntries Γ_X Γ_Y hY.isHermitian i := by
    calc C.det ≤ ∏ i, C i i := hC_pd.posSemidef.det_le_prod_diag
      _ ≤ ∏ i, optDiagEntries Γ_X Γ_Y hY.isHermitian i :=
        Finset.prod_le_prod₀ (f := fun i ↦ C i i) (g := optDiagEntries Γ_X Γ_Y hY.isHermitian)
          (fun i _ ↦ hC_pd.posSemidef.diag_nonneg (i := i)) (fun i _ ↦ hC_diag_le i)
  have hΓ_eq : Γ = T⁻¹ * C * (T⁻¹)ᵀ := by
    have hinv_T : T⁻¹ * T = 1 := nonsing_inv_mul_of_unit hT
    have hTT_inv : Tᵀ * (T⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv_T, Matrix.transpose_one]
    calc Γ = (T⁻¹ * T) * Γ * (Tᵀ * (T⁻¹)ᵀ) := by
            rw [hinv_T, hTT_inv, Matrix.one_mul, Matrix.mul_one]
      _ = T⁻¹ * C * (T⁻¹)ᵀ := by dsimp only [C]; simp only [Matrix.mul_assoc]
  have hΓ_det : Γ.det = ((T⁻¹).det) ^ 2 * C.det := by
    conv_lhs => rw [hΓ_eq]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hΓ_det, det_optPostCov]
  exact mul_le_mul_of_nonneg_left hC_det_le (sq_nonneg _)

/-- Uniqueness part of Proposition 1 (`prop:max-det`): if `Γ ∈ ℱ_{X,Y}` attains
`det Γ = det Γ^\star`, then `Γ = Γ^\star`. -/
theorem eq_optPostCov_of_mem_feasiblePostCovs_of_det_eq {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) {Γ : Matrix ι ι ℝ}
    (hΓ : Γ ∈ feasiblePostCovs Γ_X Γ_Y)
    (hdet : Γ.det = (optPostCov Γ_X Γ_Y hY.isHermitian).det) :
    Γ = optPostCov Γ_X Γ_Y hY.isHermitian := by
  rcases hΓ with ⟨hΓ_pd, hΓ_X, hΓ_Y⟩
  set T := simDiagTransform Γ_X Γ_Y hY.isHermitian
  set d := optDiagEntries Γ_X Γ_Y hY.isHermitian
  have hT : IsUnit T := isUnit_simDiagTransform hX hY.isHermitian
  set C := T * Γ * Tᵀ
  have hC_pd : C.PosDef := (congruence_posDef_iff hT).mpr hΓ_pd
  have hC_one : C ≤ 1 := by
    rw [← simDiagTransform_mul_left hX hY.isHermitian]
    exact (congruence_le_iff hT).mpr hΓ_X
  have hC_lam : C ≤ Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY.isHermitian) := by
    rw [← simDiagTransform_mul_right Γ_X Γ_Y hY.isHermitian]
    exact (congruence_le_iff hT).mpr hΓ_Y
  have hC_diag_le : ∀ i, C i i ≤ d i := fun i ↦ by
    dsimp only [d]
    rw [optDiagEntries_apply, le_min_iff]
    exact ⟨by simpa [Matrix.one_apply_eq] using diag_le_of_le hC_one i,
      by simpa [Matrix.diagonal_apply_eq] using diag_le_of_le hC_lam i⟩
  have hΓ_eq : Γ = T⁻¹ * C * (T⁻¹)ᵀ := by
    have hinv_T : T⁻¹ * T = 1 := nonsing_inv_mul_of_unit hT
    have hTT_inv : Tᵀ * (T⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv_T, Matrix.transpose_one]
    calc Γ = (T⁻¹ * T) * Γ * (Tᵀ * (T⁻¹)ᵀ) := by
            rw [hinv_T, hTT_inv, Matrix.one_mul, Matrix.mul_one]
      _ = T⁻¹ * C * (T⁻¹)ᵀ := by dsimp only [C]; simp only [Matrix.mul_assoc]
  have hTinv_sq_pos : 0 < ((T⁻¹).det) ^ 2 := by
    rw [det_inv_simDiagTransform_sq hX hY.isHermitian]
    exact hX.det_pos
  have hC_det_eq_d : C.det = ∏ i, d i := by
    have hΓ_det : Γ.det = ((T⁻¹).det) ^ 2 * C.det := by
      conv_lhs => rw [hΓ_eq]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [hΓ_det, det_optPostCov] at hdet
    exact mul_left_cancel₀ hTinv_sq_pos.ne' hdet
  have hhad : C.det ≤ ∏ i, C i i := hC_pd.posSemidef.det_le_prod_diag
  have hprod_le : ∏ i, C i i ≤ ∏ i, d i :=
    Finset.prod_le_prod₀ (f := fun i ↦ C i i) (g := d)
      (fun i _ ↦ hC_pd.posSemidef.diag_nonneg (i := i)) (fun i _ ↦ hC_diag_le i)
  have hC_det_prod : C.det = ∏ i, C i i :=
    le_antisymm hhad (hC_det_eq_d ▸ hprod_le)
  have hprod_eq : ∏ i, C i i = ∏ i, d i :=
    hC_det_prod.symm.trans hC_det_eq_d
  have hC_isDiag : C.IsDiag := (det_eq_prod_diag_iff hC_pd).mp hC_det_prod
  have hdiag_eq : ∀ j, C j j = d j := by
    intro j
    by_contra hne
    have hlt : C j j < d j := lt_of_le_of_ne (hC_diag_le j) hne
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j, d i :=
      Finset.prod_pos fun i _ ↦ optDiagEntries_pos hX hY i
    have hrest_le : ∏ i ∈ Finset.univ.erase j, C i i ≤ ∏ i ∈ Finset.univ.erase j, d i :=
      Finset.prod_le_prod₀ (f := fun i ↦ C i i) (g := d)
        (fun i _ ↦ hC_pd.posSemidef.diag_nonneg (i := i)) (fun i _ ↦ hC_diag_le i)
    have hstrict : ∏ i, C i i < ∏ i, d i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ C i i) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)]
      calc C j j * ∏ i ∈ Finset.univ.erase j, C i i
          ≤ C j j * ∏ i ∈ Finset.univ.erase j, d i :=
            mul_le_mul_of_nonneg_left hrest_le (hC_pd.posSemidef.diag_nonneg (i := j))
        _ < d j * ∏ i ∈ Finset.univ.erase j, d i :=
            mul_lt_mul_of_pos_right hlt hrest_pos
    exact hstrict.ne hprod_eq
  have hC_eq_D : C = optDiagMatrix Γ_X Γ_Y hY.isHermitian := by
    rw [← hC_isDiag.diagonal_diag, optDiagMatrix_def]
    congr 1
    ext j
    exact hdiag_eq j
  rw [hΓ_eq, hC_eq_D, optPostCov_def]

/-- **Proposition 1 (`prop:max-det`, Exact maximum-determinant optimizer)**:
`optPostCov Γ_X Γ_Y hY.isHermitian` is the unique element of `feasiblePostCovs Γ_X Γ_Y`
maximizing `Matrix.det`, and `∃! Γ^\star, ...` holds. -/
theorem existsUnique_max_det_feasiblePostCovs {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    ∃! Γ_star : Matrix ι ι ℝ,
      Γ_star ∈ feasiblePostCovs Γ_X Γ_Y ∧
        ∀ Γ ∈ feasiblePostCovs Γ_X Γ_Y, Γ.det ≤ Γ_star.det := by
  refine ⟨optPostCov Γ_X Γ_Y hY.isHermitian,
    ⟨optPostCov_mem_feasiblePostCovs hX hY,
      fun Γ hΓ ↦ det_le_det_optPostCov_of_mem_feasiblePostCovs hX hY hΓ⟩, ?_⟩
  rintro Γ ⟨hΓ_mem, hΓ_max⟩
  have hdet_eq : Γ.det = (optPostCov Γ_X Γ_Y hY.isHermitian).det :=
    le_antisymm (det_le_det_optPostCov_of_mem_feasiblePostCovs hX hY hΓ_mem)
      (hΓ_max _ (optPostCov_mem_feasiblePostCovs hX hY))
  exact eq_optPostCov_of_mem_feasiblePostCovs_of_det_eq hX hY hΓ_mem hdet_eq

/-- Symmetry of the maximum-determinant optimizer `Γ^\star` under interchanging `Γ_X` and `Γ_Y`,
immediate from uniqueness over the symmetric constraint set `ℱ_{X,Y} = ℱ_{Y,X}`. -/
theorem optPostCov_comm {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    optPostCov Γ_X Γ_Y hY.isHermitian = optPostCov Γ_Y Γ_X hX.isHermitian := by
  have hmem_YX : optPostCov Γ_Y Γ_X hX.isHermitian ∈ feasiblePostCovs Γ_X Γ_Y := by
    rw [feasiblePostCovs_comm]
    exact optPostCov_mem_feasiblePostCovs hY hX
  have hmem_XY : optPostCov Γ_X Γ_Y hY.isHermitian ∈ feasiblePostCovs Γ_Y Γ_X := by
    rw [feasiblePostCovs_comm]
    exact optPostCov_mem_feasiblePostCovs hX hY
  have hdet_eq :
      (optPostCov Γ_Y Γ_X hX.isHermitian).det = (optPostCov Γ_X Γ_Y hY.isHermitian).det :=
    le_antisymm (det_le_det_optPostCov_of_mem_feasiblePostCovs hX hY hmem_YX)
      (det_le_det_optPostCov_of_mem_feasiblePostCovs hY hX hmem_XY)
  exact (eq_optPostCov_of_mem_feasiblePostCovs_of_det_eq hX hY hmem_YX hdet_eq).symm

end MaxDetOptimizer

end Papers.arxiv_2610_13464
