module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01276.ShortRecurrences
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Convergence Analysis of Low-Rank Short Matrix Recurrences (Section 6)

Symmetric-part spectral lower bound `μ(𝒜) = λ_min((𝒜 + 𝒜ᵀ) / 2)`, Proposition 6.1 subspace
normal operator bound via `ℳ_{Q_k} = Q_kᵀ 𝒜ᵀ 𝒜 Q_k` and global Elman residual contraction bound,
`k`-step geometric convergence without truncation, `SS-GCR(1)` versus `SS-MR` residual
reduction comparison, and an explicit Proposition 6.1 strict-tightening witness for
`arXiv:2605.01276v2` (`main_rev.tex`, lines 822–943), proved under standard Lean axioms.
Generalized multiterm Krylov subspaces and thick restarting are formalized in
`Papers.arxiv_2605_01276.KrylovSubspaces`.

## Main declarations

* `Papers.arxiv_2605_01276.posDef_symmPart_iff_isStrictlyAccretive`,
  `Papers.arxiv_2605_01276.minEigenvalue_symmPart_pos_of_isStrictlyAccretive`,
  `Papers.arxiv_2605_01276.minEigenvalue_symmPart_le_l2OpNorm`: coercivity and
  `μ(𝒜) ≤ ‖𝒜‖` bounds for `Matrix.symmPart` and `(Matrix.isSymm_symmPart _).minEigenvalue`.
* `Papers.arxiv_2605_01276.subspaceNormalMatrix`,
  `Papers.arxiv_2605_01276.posDef_subspaceNormalMatrix`,
  `Papers.arxiv_2605_01276.l2OpNorm_subspaceNormalMatrix_le`,
  `Papers.arxiv_2605_01276.ssmr_residual_bound_subspaceNormalMatrix`: Proposition 6.1
  subspace-dependent contraction bound `‖R_{k+1}‖_F ≤ (1 - μ(𝒜)^2 / ‖ℳ_Q‖)^{1/2} ‖R_k‖_F`.
* `Papers.arxiv_2605_01276.prop_6_1_elman_bound`,
  `Papers.arxiv_2605_01276.prop_6_1_elman_bound_of_factor`,
  `Papers.arxiv_2605_01276.prop_6_1_elman_subspace_and_global_bound`,
  `Papers.arxiv_2605_01276.prop_6_1_elman_exists_subspace_bound`,
  `Papers.arxiv_2605_01276.ssmr_k_step_residual_bound`,
  `Papers.arxiv_2605_01276.exists_prop_6_1_subspace_witness`: Proposition 6.1 unified subspace
  and global Elman bounds (`‖ℳ_Q‖ ≤ ‖𝒜‖^2`, one-step contraction), `k`-step geometric
  convergence of untruncated `SS-MR`, and explicit strict-tightening witness attaining `1 / √5`
  versus `√(24 / 25)`.
* `Papers.arxiv_2605_01276.ssgcr_residual_le_ssmr_of_range_le`,
  `Papers.arxiv_2605_01276.ssgcr_elman_bound_of_range_le`: residual reduction comparison showing
  `SS-GCR(1)` decreases the residual norm by at least as much as `SS-MR` when the `SS-MR` factor
  ranges lie in the `SS-GCR(1)` direction ranges.

## Source correspondence

* `main_rev.tex`, Proposition 6.1 `\label{Prop6point1}`, `\label{eqn:normA}` (lines 822–925):
  `subspaceNormalMatrix`, `ssmr_residual_bound_subspaceNormalMatrix`, `prop_6_1_elman_bound`,
  `prop_6_1_elman_bound_of_factor`, `prop_6_1_elman_subspace_and_global_bound`,
  `prop_6_1_elman_exists_subspace_bound`, `exists_prop_6_1_subspace_witness`.
* `main_rev.tex`, `SS-GCR(1)` vs `SS-MR` residual reduction
  remark (line 928): `ssgcr_residual_le_ssmr_of_range_le`, `ssgcr_elman_bound_of_range_le`.
* `main_rev.tex`, `k`-step geometric convergence (lines 929–943):
  `ssmr_k_step_residual_bound`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix Filter
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Symmetric part `(M + Mᵀ) / 2` and its smallest eigenvalue `μ(M)` -/

section SymmPartMinEig

/-- Quadratic form of `Matrix.symmPart M` equals `v ⬝ᵥ (M *ᵥ v)`. -/
theorem dotProduct_symmPart_mulVec {I : Type*} [Fintype I] (M : Matrix I I ℝ) (v : I → ℝ) :
    v ⬝ᵥ (Matrix.symmPart M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  have hT : v ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [Matrix.symmPart_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, hT,
    smul_eq_mul]
  ring

/-- Inner product with `(Matrix.symmPart M).toEuclideanLin` equals that with
`M.toEuclideanLin`. -/
theorem inner_symmPart_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    ⟪x, (Matrix.symmPart M).toEuclideanLin x⟫_ℝ = ⟪x, M.toEuclideanLin x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [dotProduct_comm _ x.ofLp, dotProduct_comm _ x.ofLp]
  exact dotProduct_symmPart_mulVec M x.ofLp

/-- `(Matrix.symmPart M).PosDef` holds if and only if `M.IsStrictlyAccretive`. -/
theorem posDef_symmPart_iff_isStrictlyAccretive {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) :
    (Matrix.symmPart M).PosDef ↔ M.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Matrix.symmPart_def]
  exact ⟨fun h ↦ by simpa [← smul_add, smul_smul] using h.smul (by norm_num : (0 : ℝ) < 2),
    fun h ↦ h.smul (by norm_num : (0 : ℝ) < 1 / 2)⟩

/-- Under strict accretivity of `M` on nonempty `I`,
`0 < (Matrix.isSymm_symmPart M).minEigenvalue`. -/
theorem minEigenvalue_symmPart_pos_of_isStrictlyAccretive {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsStrictlyAccretive) :
    0 < (Matrix.isSymm_symmPart M).minEigenvalue :=
  ((posDef_symmPart_iff_isStrictlyAccretive M).mpr hM).isSymm_minEigenvalue_pos

/-- Operator norm bound `‖M.toEuclideanLin x‖ ≤ l2OpNorm M * ‖x‖`. -/
theorem norm_toEuclideanLin_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖M.toEuclideanLin x‖ ≤ l2OpNorm M * ‖x‖ := by
  rw [l2OpNorm_def]
  exact (toEuclideanRectCLM M).le_opNorm x

/-- Cauchy-Schwarz + `l2OpNorm` bound: `|v ⬝ᵥ (M *ᵥ v)| ≤ l2OpNorm M * (v ⬝ᵥ v)`. -/
theorem abs_dotProduct_mulVec_le_l2OpNorm {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (v : I → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ l2OpNorm M * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have hnorm : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hdot : v ⬝ᵥ (M *ᵥ v) = ⟪x, M.toEuclideanLin x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hdot, hnorm]
  calc |⟪x, M.toEuclideanLin x⟫_ℝ|
      ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (l2OpNorm M * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_l2OpNorm M x) (norm_nonneg x)
    _ = l2OpNorm M * ‖x‖ ^ 2 := by ring

/-- Rayleigh-quotient lower bound:
`(Matrix.isSymm_symmPart M).minEigenvalue * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)` for every vector `v`. -/
theorem minEigenvalue_symmPart_mul_dotProduct_le {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (v : I → ℝ) :
    (Matrix.isSymm_symmPart M).minEigenvalue * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  rw [← dotProduct_symmPart_mulVec]
  exact (Matrix.isSymm_symmPart M).minEigenvalue_mul_dotProduct_le v

/-- Lower bound `(Matrix.isSymm_symmPart M).minEigenvalue ≤ l2OpNorm M`. -/
theorem minEigenvalue_symmPart_le_l2OpNorm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℝ) :
    (Matrix.isSymm_symmPart M).minEigenvalue ≤ l2OpNorm M := by
  obtain ⟨v, hv_norm, hv_eig⟩ := (Matrix.isSymm_symmPart M).exists_unit_eigenvector_minEigenvalue
  have hv_dot : v ⬝ᵥ (M *ᵥ v) = (Matrix.isSymm_symmPart M).minEigenvalue := by
    rw [← dotProduct_symmPart_mulVec, hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hle := (le_abs_self (v ⬝ᵥ (M *ᵥ v))).trans (abs_dotProduct_mulVec_le_l2OpNorm M v)
  rwa [hv_dot, hv_norm, mul_one] at hle

end SymmPartMinEig

/-! ### 2. Subspace normal matrix `ℳ_Q` and Proposition 6.1 Elman bounds -/

section ElmanConvergence

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- Subspace normal matrix `ℳ_Q = Qᵀ * 𝒜ᵀ * 𝒜 * Q` where `𝒜 = multitermSylvesterKronecker A B`. -/
def subspaceNormalMatrix {d : Type*}
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (Q : Matrix (n × m) d ℝ) : Matrix d d ℝ :=
  Qᵀ * (multitermSylvesterKronecker A B)ᵀ * multitermSylvesterKronecker A B * Q

theorem subspaceNormalMatrix_def {d : Type*}
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (Q : Matrix (n × m) d ℝ) :
    subspaceNormalMatrix A B Q =
      Qᵀ * (multitermSylvesterKronecker A B)ᵀ * multitermSylvesterKronecker A B * Q := by rfl

/-- Quadratic form identity `y ⬝ᵥ (ℳ_Q *ᵥ y) = (𝒜 * Q *ᵥ y) ⬝ᵥ (𝒜 * Q *ᵥ y)`. -/
theorem dotProduct_subspaceNormalMatrix_mulVec {d : Type*} [Fintype d]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (Q : Matrix (n × m) d ℝ) (y : d → ℝ) :
    y ⬝ᵥ (subspaceNormalMatrix A B Q *ᵥ y) =
      ((multitermSylvesterKronecker A B * Q) *ᵥ y) ⬝ᵥ
        ((multitermSylvesterKronecker A B * Q) *ᵥ y) := by
  rw [subspaceNormalMatrix_def]
  have hfact : Qᵀ * (multitermSylvesterKronecker A B)ᵀ * multitermSylvesterKronecker A B * Q =
      (multitermSylvesterKronecker A B * Q)ᵀ * (multitermSylvesterKronecker A B * Q) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [hfact, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Under strict accretivity of `𝒜` and `Qᵀ * Q = 1` (orthonormal columns of `Q`),
`subspaceNormalMatrix A B Q` is symmetric positive definite. -/
theorem posDef_subspaceNormalMatrix {d : Type*} [Finite d] [DecidableEq d]
    [DecidableEq m] [DecidableEq n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ} {Q : Matrix (n × m) d ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive) (hQ : Qᵀ * Q = 1) :
    (subspaceNormalMatrix A B Q).PosDef := by
  let := Fintype.ofFinite d
  have hfact : subspaceNormalMatrix A B Q =
      (multitermSylvesterKronecker A B * Q)ᴴ * (multitermSylvesterKronecker A B * Q) := by
    rw [subspaceNormalMatrix_def, conjTranspose_eq_transpose_of_trivial, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfact]
  refine Matrix.PosDef.conjTranspose_mul_self _ fun u v huv ↦ ?_
  have hQ_inj : Function.Injective Q.mulVec := fun x y hxy ↦ by
    have h1 := congr_arg (Qᵀ *ᵥ ·) hxy
    rwa [mulVec_mulVec, mulVec_mulVec, hQ, one_mulVec, one_mulVec] at h1
  have hA_inj : Function.Injective (multitermSylvesterKronecker A B).mulVec :=
    hAcc.mulVec_injective
  rw [← mulVec_mulVec, ← mulVec_mulVec] at huv
  exact hQ_inj (hA_inj huv)

/-- Bound `l2OpNorm (subspaceNormalMatrix A B Q) ≤ l2OpNorm 𝒜 ^ 2` when `Qᵀ * Q = 1`. -/
theorem l2OpNorm_subspaceNormalMatrix_le {d : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq m] [DecidableEq n]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) {Q : Matrix (n × m) d ℝ} (hQ : Qᵀ * Q = 1) :
    l2OpNorm (subspaceNormalMatrix A B Q) ≤
      l2OpNorm (multitermSylvesterKronecker A B) ^ 2 := by
  set M := multitermSylvesterKronecker A B
  have hQ_norm : l2OpNorm Q ≤ 1 := by
    refine l2OpNorm_le_one_of_conjTranspose_mul_self ?_
    rwa [conjTranspose_eq_transpose_of_trivial]
  have hQt_norm : l2OpNorm Qᵀ ≤ 1 := by rwa [l2OpNorm_transpose]
  calc l2OpNorm (subspaceNormalMatrix A B Q)
      = l2OpNorm (Qᵀ * (Mᵀ * M) * Q) := by
        simp only [subspaceNormalMatrix_def, M, Matrix.mul_assoc]
    _ ≤ l2OpNorm (Qᵀ * (Mᵀ * M)) * l2OpNorm Q := l2OpNorm_mul_le _ Q
    _ ≤ (l2OpNorm Qᵀ * l2OpNorm (Mᵀ * M)) * l2OpNorm Q :=
        mul_le_mul_of_nonneg_right (l2OpNorm_mul_le Qᵀ (Mᵀ * M)) (l2OpNorm_nonneg Q)
    _ ≤ (1 * l2OpNorm (Mᵀ * M)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hQt_norm (l2OpNorm_nonneg _)) hQ_norm
          (l2OpNorm_nonneg Q) (mul_nonneg zero_le_one (l2OpNorm_nonneg _))
    _ = l2OpNorm (Mᵀ * M) := by ring
    _ ≤ l2OpNorm Mᵀ * l2OpNorm M := l2OpNorm_mul_le Mᵀ M
    _ = l2OpNorm M ^ 2 := by rw [l2OpNorm_transpose, sq]

private lemma posDef_cauchy_schwarz {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosDef) (u v : d → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  set a := u ⬝ᵥ (M *ᵥ u)
  set b := u ⬝ᵥ (M *ᵥ v)
  set c := v ⬝ᵥ (M *ᵥ v)
  have hc : 0 ≤ c := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg v
  by_cases hc0 : c = 0
  · have hv0 : v = 0 := by
      by_contra hne
      have hp := hM.dotProduct_mulVec_pos hne
      rw [star_trivial] at hp
      linarith
    simp [b, hv0, hc0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hnonneg : 0 ≤ (c • u - b • v) ⬝ᵥ (M *ᵥ (c • u - b • v)) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (c • u - b • v)
    have hsym : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose,
        (by rw [← conjTranspose_eq_transpose_of_trivial, hM.1.eq] : Mᵀ = M),
        dotProduct_comm]
    have hexp : (c • u - b • v) ⬝ᵥ (M *ᵥ (c • u - b • v)) = c * (a * c - b ^ 2) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
      dsimp only [a, b, c]
      ring
    rw [hexp] at hnonneg
    have hsub : 0 ≤ a * c - b ^ 2 := (mul_nonneg_iff_of_pos_left hcpos).mp hnonneg
    linarith

/-- Inverse Rayleigh lower bound: for `M.PosDef`, `(y ⬝ᵥ y)^2 ≤ (y ⬝ᵥ (M⁻¹ *ᵥ y)) * (y ⬝ᵥ (M *ᵥ y))`
and `(y ⬝ᵥ y) / l2OpNorm M ≤ y ⬝ᵥ (M⁻¹ *ᵥ y)` when `0 < l2OpNorm M`. -/
theorem dotProduct_inv_mulVec_ge_div_l2OpNorm {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosDef) (y : d → ℝ) :
    (y ⬝ᵥ y) ^ 2 ≤ (y ⬝ᵥ (M⁻¹ *ᵥ y)) * (y ⬝ᵥ (M *ᵥ y)) ∧
      (0 < l2OpNorm M → (y ⬝ᵥ y) / l2OpNorm M ≤ y ⬝ᵥ (M⁻¹ *ᵥ y)) := by
  have hunit : IsUnit M := hM.isUnit
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hunit
  have hMu : M *ᵥ (M⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
  have hcs := posDef_cauchy_schwarz hM (M⁻¹ *ᵥ y) y
  have hsym : (M⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose,
      (by rw [← conjTranspose_eq_transpose_of_trivial, hM.1.eq] : Mᵀ = M),
      hMu]
  have hself : (M⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ y)) = y ⬝ᵥ (M⁻¹ *ᵥ y) := by
    rw [hMu, dotProduct_comm]
  rw [hsym, hself] at hcs
  refine ⟨hcs, fun hnorm_pos ↦ ?_⟩
  have hle : y ⬝ᵥ (M *ᵥ y) ≤ l2OpNorm M * (y ⬝ᵥ y) :=
    (le_abs_self _).trans (abs_dotProduct_mulVec_le_l2OpNorm M y)
  have hinv_nonneg : 0 ≤ y ⬝ᵥ (M⁻¹ *ᵥ y) := by
    simpa using hM.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hquad : (y ⬝ᵥ y) ^ 2 ≤ (y ⬝ᵥ (M⁻¹ *ᵥ y)) * (l2OpNorm M * (y ⬝ᵥ y)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hle hinv_nonneg)
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy_pos : 0 < y ⬝ᵥ y := by
      let x : EuclideanSpace ℝ d := WithLp.toLp 2 y
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (congr_arg WithLp.ofLp h0)
      have hsq : y ⬝ᵥ y = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hsq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have h1 : y ⬝ᵥ y ≤ (y ⬝ᵥ (M⁻¹ *ᵥ y)) * l2OpNorm M := by nlinarith
    exact (div_le_iff₀ hnorm_pos).mpr h1

/-- Orthonormal subspace coercivity: if `Qᵀ * Q = 1` and `r = Q *ᵥ s`, then
`(Matrix.isSymm_symmPart M).minEigenvalue ^ 2 * (r ⬝ᵥ r) ≤
  ((Qᵀ * Mᵀ) *ᵥ r) ⬝ᵥ ((Qᵀ * Mᵀ) *ᵥ r)`. -/
theorem sq_minEigenvalue_symmPart_mul_le_norm_sq_proj {d : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {M : Matrix (n × m) (n × m) ℝ} (hAcc : M.IsStrictlyAccretive)
    {Q : Matrix (n × m) d ℝ} (hQ : Qᵀ * Q = 1) {r : n × m → ℝ} {s : d → ℝ} (hr : r = Q *ᵥ s) :
    (Matrix.isSymm_symmPart M).minEigenvalue ^ 2 * (r ⬝ᵥ r) ≤
      ((Qᵀ * Mᵀ) *ᵥ r) ⬝ᵥ ((Qᵀ * Mᵀ) *ᵥ r) := by
  have hQ_iso : r ⬝ᵥ r = s ⬝ᵥ s := by
    rw [hr, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  let rs : EuclideanSpace ℝ d := WithLp.toLp 2 s
  let w : EuclideanSpace ℝ d := WithLp.toLp 2 ((Qᵀ * Mᵀ) *ᵥ r)
  have hrs_sq : s ⬝ᵥ s = ‖rs‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hw_sq : ((Qᵀ * Mᵀ) *ᵥ r) ⬝ᵥ ((Qᵀ * Mᵀ) *ᵥ r) = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hpair : s ⬝ᵥ ((Qᵀ * Mᵀ) *ᵥ r) = r ⬝ᵥ (M *ᵥ r) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hr,
      dotProduct_mulVec, vecMul_transpose, dotProduct_comm (M *ᵥ r) r]
  have hcs : |r ⬝ᵥ (M *ᵥ r)| ≤ ‖rs‖ * ‖w‖ := by
    have hinner : r ⬝ᵥ (M *ᵥ r) = ⟪rs, w⟫_ℝ := by
      rw [← hpair, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner]
    exact abs_real_inner_le_norm rs w
  have hμ_pos : 0 < (Matrix.isSymm_symmPart M).minEigenvalue :=
    minEigenvalue_symmPart_pos_of_isStrictlyAccretive hAcc
  have hlow : (Matrix.isSymm_symmPart M).minEigenvalue * (r ⬝ᵥ r) ≤ |r ⬝ᵥ (M *ᵥ r)| :=
    (minEigenvalue_symmPart_mul_dotProduct_le M r).trans (le_abs_self _)
  have hmul : (Matrix.isSymm_symmPart M).minEigenvalue * ‖rs‖ ^ 2 ≤ ‖rs‖ * ‖w‖ := by
    rw [← hrs_sq, ← hQ_iso]
    exact hlow.trans hcs
  by_cases hrs0 : ‖rs‖ = 0
  · have hr0 : r ⬝ᵥ r = 0 := by rw [hQ_iso, hrs_sq, hrs0]; norm_num
    rw [hr0, mul_zero, hw_sq]
    exact sq_nonneg ‖w‖
  · have hrs_pos : 0 < ‖rs‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hrs0)
    have hlin : (Matrix.isSymm_symmPart M).minEigenvalue * ‖rs‖ ≤ ‖w‖ := by nlinarith
    have hsq := pow_le_pow_left₀ (mul_nonneg hμ_pos.le (norm_nonneg _)) hlin 2
    rw [mul_pow] at hsq
    rwa [hQ_iso, hrs_sq, hw_sq]

/-- Algebraic bridge from `projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r`
to an orthonormal column basis `Q` spanning `range(R_r ⊗ₖ R_l)`:
`‖R_{k+1}‖_F^2 = ‖R_k‖_F^2 - ((Qᵀ 𝒜ᵀ) *ᵥ r) ⬝ᵥ (ℳ_Q⁻¹ *ᵥ ((Qᵀ 𝒜ᵀ) *ᵥ r))`. -/
theorem norm_sq_residual_sub_subspaceNormalMatrix_inv {d : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq m] [DecidableEq n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    (R_k : Matrix m n ℝ) {q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r)
    {Q : Matrix (n × m) d ℝ} (hQ : Qᵀ * Q = 1)
    (hRange : LinearMap.range Q.mulVecLin = LinearMap.range (R_r ⊗ₖ R_l).mulVecLin) :
    ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 =
      ‖R_k‖ ^ 2 -
        ((Qᵀ * (multitermSylvesterKronecker A B)ᵀ) *ᵥ R_k.vec) ⬝ᵥ
          ((subspaceNormalMatrix A B Q)⁻¹ *ᵥ
            ((Qᵀ * (multitermSylvesterKronecker A B)ᵀ) *ᵥ R_k.vec)) := by
  set 𝒜 := multitermSylvesterKronecker A B
  set W := R_r ⊗ₖ R_l
  set U := multitermSylvesterMap A B (R_l * α_k * R_rᵀ)
  have hpyth := (norm_residual_lowRankUpdate_sq A B R_k R_l R_r hα).2
  have hU_vec : U.vec = 𝒜 *ᵥ (W *ᵥ α_k.vec) := by
    rw [vec_multitermSylvesterMap, vec_mul_transpose_eq_kronecker_mulVec]
  have hU_mem : W *ᵥ α_k.vec ∈ LinearMap.range Q.mulVecLin := by
    rw [hRange]; exact ⟨α_k.vec, rfl⟩
  obtain ⟨u, hu⟩ := hU_mem
  have hu' : Q *ᵥ u = W *ᵥ α_k.vec := hu
  have hMQ : (subspaceNormalMatrix A B Q) *ᵥ u = (Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec := by
    apply funext; intro i
    have horth := (projectedAlpha_iff_orthog_frobenius A B R_k R_l R_r α_k).mp hα
    have hQi : Q *ᵥ Pi.single i (1 : ℝ) ∈ LinearMap.range W.mulVecLin := by
      rw [← hRange]; exact ⟨Pi.single i 1, rfl⟩
    obtain ⟨w, hw⟩ := hQi
    let β : Matrix q_l q_r ℝ := (vecLinearEquiv ℝ q_l q_r).symm w
    have hβ : β.vec = w := by
      simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ q_l q_r).apply_symm_apply w
    have h0 := horth β
    have hLβ : (multitermSylvesterMap A B (R_l * β * R_rᵀ)).vec = 𝒜 *ᵥ (Q *ᵥ Pi.single i 1) := by
      rw [vec_multitermSylvesterMap, vec_mul_transpose_eq_kronecker_mulVec, hβ, ← hw]
      rfl
    rw [inner_sub_left, frobenius_inner_eq_dotProduct_vec, frobenius_inner_eq_dotProduct_vec,
      hU_vec, ← hu', hLβ, sub_eq_zero] at h0
    have hLHS : ((𝒜 *ᵥ (Q *ᵥ u)) ⬝ᵥ (𝒜 *ᵥ (Q *ᵥ Pi.single i 1))) =
        (subspaceNormalMatrix A B Q *ᵥ u) i := by
      have hT : (𝒜 * Q)ᵀ * (𝒜 * Q) = subspaceNormalMatrix A B Q := by
        dsimp only [𝒜]
        rw [subspaceNormalMatrix_def, transpose_mul]; simp only [Matrix.mul_assoc]
      calc (𝒜 *ᵥ (Q *ᵥ u)) ⬝ᵥ (𝒜 *ᵥ (Q *ᵥ Pi.single i 1))
          = ((𝒜 * Q) *ᵥ u) ⬝ᵥ ((𝒜 * Q) *ᵥ Pi.single i 1) := by
            rw [mulVec_mulVec, mulVec_mulVec]
        _ = (((𝒜 * Q)ᵀ * (𝒜 * Q)) *ᵥ u) ⬝ᵥ Pi.single i 1 := by
            rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
        _ = (subspaceNormalMatrix A B Q *ᵥ u) i := by
            rw [hT, dotProduct_single, mul_one]
    have hRHS : (R_k.vec ⬝ᵥ (𝒜 *ᵥ (Q *ᵥ Pi.single i 1))) = ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) i := by
      calc R_k.vec ⬝ᵥ (𝒜 *ᵥ (Q *ᵥ Pi.single i 1))
          = R_k.vec ⬝ᵥ ((𝒜 * Q) *ᵥ Pi.single i 1) := by rw [mulVec_mulVec]
        _ = ((𝒜 * Q)ᵀ *ᵥ R_k.vec) ⬝ᵥ Pi.single i 1 := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) i := by
            rw [transpose_mul, dotProduct_single, mul_one]
    rw [← hLHS, ← hRHS, h0]
  have hMQ_pos : (subspaceNormalMatrix A B Q).PosDef := posDef_subspaceNormalMatrix hAcc hQ
  have hMQ_det : IsUnit (subspaceNormalMatrix A B Q).det :=
    (isUnit_iff_isUnit_det _).mp hMQ_pos.isUnit
  have hu_sol : u = (subspaceNormalMatrix A B Q)⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) := by
    rw [← hMQ, mulVec_mulVec, nonsing_inv_mul _ hMQ_det, one_mulVec]
  have hpair : ⟪R_k, U⟫_ℝ =
      ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) ⬝ᵥ ((subspaceNormalMatrix A B Q)⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec)) := by
    rw [frobenius_inner_eq_dotProduct_vec, hU_vec, ← hu', hu_sol]
    calc R_k.vec ⬝ᵥ (𝒜 *ᵥ (Q *ᵥ ((subspaceNormalMatrix A B Q)⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec))))
        = R_k.vec ⬝ᵥ ((𝒜 * Q) *ᵥ ((subspaceNormalMatrix A B Q)⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec))) := by
          rw [mulVec_mulVec]
      _ = ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) ⬝ᵥ
            ((subspaceNormalMatrix A B Q)⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul]
  rw [hpyth, hpair]

/-- **Proposition 6.1, subspace bound (`main_rev.tex`, lines 822–831)**: If `𝒜 =
multitermSylvesterKronecker A B` is
strictly accretive, `R_k ≠ 0`, `R_k.vec ∈ range (R_r ⊗ₖ R_l).mulVecLin`, `α_k` solves the
projected normal equation, and `Q` is any orthonormal column basis for `range (R_r ⊗ₖ R_l)`, then
`‖R_{k+1}‖_F ≤ (1 - μ(𝒜)^2 / ‖ℳ_Q‖)^{1/2} ‖R_k‖_F` where `ℳ_Q = Qᵀ 𝒜ᵀ 𝒜 Q`. -/
theorem ssmr_residual_bound_subspaceNormalMatrix {d : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n] [Nonempty d]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {R_k : Matrix m n ℝ} (hRk_ne : R_k ≠ 0) {q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r)
    {Q : Matrix (n × m) d ℝ} (hQ : Qᵀ * Q = 1)
    (hRange : LinearMap.range Q.mulVecLin = LinearMap.range (R_r ⊗ₖ R_l).mulVecLin)
    (hRk_mem : R_k.vec ∈ LinearMap.range (R_r ⊗ₖ R_l).mulVecLin) :
    let 𝒜 := multitermSylvesterKronecker A B
    let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
    let M_Q := subspaceNormalMatrix A B Q
    0 < l2OpNorm M_Q ∧
      0 ≤ 1 - μ ^ 2 / l2OpNorm M_Q ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
        (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖ ^ 2 ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖ := by
  set 𝒜 := multitermSylvesterKronecker A B
  set μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
  set M_Q := subspaceNormalMatrix A B Q
  have hMQ_pd : M_Q.PosDef := posDef_subspaceNormalMatrix hAcc hQ
  have hMQ_ne : M_Q ≠ 0 := hMQ_pd.isUnit.ne_zero
  have hMQ_norm_pos : 0 < l2OpNorm M_Q :=
    lt_of_le_of_ne (l2OpNorm_nonneg M_Q) (Ne.symm (mt (l2OpNorm_eq_zero_iff M_Q).mp hMQ_ne))
  have hR_mem_Q : R_k.vec ∈ LinearMap.range Q.mulVecLin := hRange.symm ▸ hRk_mem
  obtain ⟨s, hs⟩ := hR_mem_Q
  have hy_lb := sq_minEigenvalue_symmPart_mul_le_norm_sq_proj hAcc hQ hs.symm
  have hinv_lb :=
    (dotProduct_inv_mulVec_ge_div_l2OpNorm hMQ_pd ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec)).2 hMQ_norm_pos
  have hnorm_sq : ‖R_k‖ ^ 2 = R_k.vec ⬝ᵥ R_k.vec := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_dotProduct_vec]
  have hstep_sq : ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
      (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖ ^ 2 := by
    rw [norm_sq_residual_sub_subspaceNormalMatrix_inv hAcc R_k R_l R_r hα hQ hRange]
    have hdiv : μ ^ 2 / l2OpNorm M_Q * (R_k.vec ⬝ᵥ R_k.vec) ≤
        ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) ⬝ᵥ (M_Q⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec)) := by
      calc μ ^ 2 / l2OpNorm M_Q * (R_k.vec ⬝ᵥ R_k.vec)
          = (μ ^ 2 * (R_k.vec ⬝ᵥ R_k.vec)) / l2OpNorm M_Q := by ring
        _ ≤ (((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) ⬝ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec)) / l2OpNorm M_Q :=
            div_le_div_of_nonneg_right hy_lb hMQ_norm_pos.le
        _ ≤ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec) ⬝ᵥ (M_Q⁻¹ *ᵥ ((Qᵀ * 𝒜ᵀ) *ᵥ R_k.vec)) := hinv_lb
    rw [← hnorm_sq] at hdiv
    linarith
  have hRk_pos : 0 < ‖R_k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hRk_ne)
  have hfac_nonneg : 0 ≤ 1 - μ ^ 2 / l2OpNorm M_Q := by
    nlinarith [sq_nonneg ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖]
  refine ⟨hMQ_norm_pos, hfac_nonneg, hstep_sq, ?_⟩
  have hsq_rt : (Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖) ^ 2 =
      (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hfac_nonneg]
  nlinarith [norm_nonneg (R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)),
    mul_nonneg (Real.sqrt_nonneg (1 - μ ^ 2 / l2OpNorm M_Q)) (norm_nonneg R_k)]

private lemma orthonormalCols_eq_range_of_basis {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq K] (W : Matrix N K ℝ) {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (LinearMap.range W.toEuclideanLin)) :
    ∃ (Q : Matrix N (Fin d) ℝ),
      Qᵀ * Q = 1 ∧ LinearMap.range Q.mulVecLin = LinearMap.range W.mulVecLin := by
  let V_sub : Submodule ℝ (EuclideanSpace ℝ N) := LinearMap.range W.toEuclideanLin
  let Q : Matrix N (Fin d) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ N) i
  have hQ_apply : ∀ i j, Q i j = (b j : EuclideanSpace ℝ N).ofLp i := fun _ _ ↦ rfl
  have hQ_ortho : Qᵀ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hjk : ⟪(b j : EuclideanSpace ℝ N), (b k : EuclideanSpace ℝ N)⟫_ℝ =
        if j = k then 1 else 0 := by
      simpa using orthonormal_iff_ite.mp b.orthonormal j k
    have hdot : ∑ x : N, Qᵀ j x * Q x k =
        ⟪(b j : EuclideanSpace ℝ N), (b k : EuclideanSpace ℝ N)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [transpose_apply, hQ_apply, hQ_apply, star_trivial, mul_comm]
    exact hdot.trans hjk
  have hRange : LinearMap.range Q.mulVecLin = LinearMap.range W.mulVecLin := by
    ext y
    have hy_equiv : y ∈ LinearMap.range Q.mulVecLin ↔
        (WithLp.toLp 2 y : EuclideanSpace ℝ N) ∈ V_sub := by
      constructor
      · rintro ⟨c, hc⟩
        have hc' : Q *ᵥ c = y := hc
        have hsum : WithLp.toLp 2 y = ∑ j : Fin d, c j • (b j : EuclideanSpace ℝ N) := by
          apply WithLp.ofLp_injective 2
          ext i
          rw [← hc']
          change ∑ j : Fin d, Q i j * c j =
            (∑ j : Fin d, c j • (b j : EuclideanSpace ℝ N)).ofLp i
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hQ_apply, mul_comm]
        rw [hsum]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2
      · intro hy
        let x : V_sub := ⟨WithLp.toLp 2 y, hy⟩
        refine ⟨fun j ↦ ⟪b j, x⟫_ℝ, ?_⟩
        ext i
        have hrepr := congr_arg (fun z : V_sub ↦ (z : EuclideanSpace ℝ N).ofLp i) (b.sum_repr' x)
        have hcoe : ((∑ j : Fin d, ⟪b j, x⟫_ℝ • b j : V_sub) : EuclideanSpace ℝ N) =
            ∑ j : Fin d, ⟪b j, x⟫_ℝ • (b j : EuclideanSpace ℝ N) := by
          simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [hcoe] at hrepr
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hrepr
        have hrepr' : ∑ j : Fin d, ⟪b j, x⟫_ℝ * (b j : EuclideanSpace ℝ N).ofLp i = y i := hrepr
        change ∑ j : Fin d, Q i j * ⟪b j, x⟫_ℝ = y i
        rw [← hrepr']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQ_apply, mul_comm]
    rw [hy_equiv]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w.ofLp, ?_⟩
      change W *ᵥ w.ofLp = y
      exact congr_arg WithLp.ofLp hw
    · rintro ⟨w, hw⟩
      refine ⟨WithLp.toLp 2 w, ?_⟩
      apply WithLp.ofLp_injective 2
      change W *ᵥ w = y
      exact hw
  exact ⟨Q, hQ_ortho, hRange⟩

private lemma exists_orthonormalCols_eq_range {N K : Type*} [Fintype N] [Fintype K]
    (W : Matrix N K ℝ) {v₀ : N → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀_mem : v₀ ∈ LinearMap.range W.mulVecLin) :
    ∃ (d : ℕ) (_ : NeZero d) (Q : Matrix N (Fin d) ℝ),
      Qᵀ * Q = 1 ∧ LinearMap.range Q.mulVecLin = LinearMap.range W.mulVecLin := by
  classical
  let V_sub : Submodule ℝ (EuclideanSpace ℝ N) := LinearMap.range W.toEuclideanLin
  have hd_pos : 0 < Module.finrank ℝ V_sub := by
    let x₀ : EuclideanSpace ℝ N := WithLp.toLp 2 v₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hv₀_ne (congr_arg WithLp.ofLp h0)
    have hx₀_mem : x₀ ∈ V_sub := by
      obtain ⟨w, hw⟩ := hv₀_mem
      refine ⟨WithLp.toLp 2 w, ?_⟩
      apply WithLp.ofLp_injective 2
      change W *ᵥ w = v₀
      exact hw
    have hnt : Nontrivial V_sub := ⟨⟨⟨x₀, hx₀_mem⟩, ⟨0, Submodule.zero_mem _⟩,
      fun h ↦ hx₀_ne (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hne : NeZero (Module.finrank ℝ V_sub) := ⟨hd_pos.ne'⟩
  obtain ⟨Q, hQ_ortho, hRange⟩ := orthonormalCols_eq_range_of_basis W (stdOrthonormalBasis ℝ V_sub)
  exact ⟨Module.finrank ℝ V_sub, hne, Q, hQ_ortho, hRange⟩

omit [Fintype m] [Fintype n] in
/-- Helper showing `(R_l * ν * R_rᵀ).vec ∈ LinearMap.range (R_r ⊗ₖ R_l).mulVecLin`. -/
theorem vec_twoSidedMul_mem_range_kronecker {q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_l : Matrix m q_l ℝ) (ν : Matrix q_l q_r ℝ) (R_r : Matrix n q_r ℝ) :
    (R_l * ν * R_rᵀ).vec ∈ LinearMap.range (R_r ⊗ₖ R_l).mulVecLin :=
  ⟨ν.vec, (vec_mul_transpose_eq_kronecker_mulVec R_l ν R_r).symm⟩

/-- **Proposition 6.1 (Elman global residual bound, `main_rev.tex`,
lines 822–836)**: If `𝒜 = multitermSylvesterKronecker A B` is strictly accretive,
`R_k = R_l * ν * R_rᵀ ≠ 0` (including `R_k = R_l * R_rᵀ` at `ν = 1`), and `α_k` solves the
projected normal equation (equivalently minimizes `‖R_k - L(R_l * α * R_rᵀ)‖_F^2`), then
`‖R_k - L(R_l * α_k * R_rᵀ)‖_F ≤ (1 - μ(𝒜)^2 / ‖𝒜‖^2)^{1/2} * ‖R_k‖_F`. -/
theorem prop_6_1_elman_bound_of_factor {q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {R_k : Matrix m n ℝ} (hRk_ne : R_k ≠ 0)
    (R_l : Matrix m q_l ℝ) (ν : Matrix q_l q_r ℝ) (R_r : Matrix n q_r ℝ)
    (hFac : R_k = R_l * ν * R_rᵀ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r) :
    let 𝒜 := multitermSylvesterKronecker A B
    let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
    0 < μ ∧
      0 < l2OpNorm 𝒜 ∧
      0 ≤ 1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2 ∧
      1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2 < 1 ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
        (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ ^ 2 ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ := by
  classical
  set 𝒜 := multitermSylvesterKronecker A B
  set μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
  have hRk_vec_ne : R_k.vec ≠ 0 := fun h0 ↦ hRk_ne (vec_inj.mp (h0.trans vec_zero.symm))
  have hRk_mem : R_k.vec ∈ LinearMap.range (R_r ⊗ₖ R_l).mulVecLin :=
    hFac ▸ vec_twoSidedMul_mem_range_kronecker R_l ν R_r
  obtain ⟨d, hne_d, Q, hQ_ortho, hRange⟩ :=
    exists_orthonormalCols_eq_range (R_r ⊗ₖ R_l) hRk_vec_ne hRk_mem
  have hne : NeZero d := hne_d
  have : Nonempty (Fin d) := ⟨0⟩
  obtain ⟨hMQ_pos, _, hrem_sq, _⟩ :=
    ssmr_residual_bound_subspaceNormalMatrix hAcc hRk_ne R_l R_r hα hQ_ortho hRange hRk_mem
  have hμ_pos : 0 < μ := minEigenvalue_symmPart_pos_of_isStrictlyAccretive hAcc
  have h𝒜_pos : 0 < l2OpNorm 𝒜 := hμ_pos.trans_le (minEigenvalue_symmPart_le_l2OpNorm 𝒜)
  have hMQ_le : l2OpNorm (subspaceNormalMatrix A B Q) ≤ l2OpNorm 𝒜 ^ 2 :=
    l2OpNorm_subspaceNormalMatrix_le A B hQ_ortho
  have hdiv_le : μ ^ 2 / l2OpNorm 𝒜 ^ 2 ≤
      μ ^ 2 / l2OpNorm (subspaceNormalMatrix A B Q) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hMQ_pos hMQ_le
  have hfac_lt : 1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2 < 1 := by
    linarith [div_pos (sq_pos_of_pos hμ_pos) (sq_pos_of_pos h𝒜_pos)]
  have hstep_sq : ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
      (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ ^ 2 :=
    hrem_sq.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hRk_pos : 0 < ‖R_k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hRk_ne)
  have hfac_nonneg : 0 ≤ 1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2 := by
    nlinarith [sq_nonneg ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖]
  refine ⟨hμ_pos, h𝒜_pos, hfac_nonneg, hfac_lt, hstep_sq, ?_⟩
  have hsq_rt : (Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖) ^ 2 =
      (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hfac_nonneg]
  nlinarith [norm_nonneg (R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)),
    mul_nonneg (Real.sqrt_nonneg (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2)) (norm_nonneg R_k)]

/-- **Proposition 6.1 (exact `R_k = R_l * R_rᵀ` global formulation, `main_rev.tex`, lines
822–836)**: when `𝒜` is strictly accretive, `R_k = R_l * R_rᵀ ≠ 0`,
and `α_k` solves the `SS-MR` projected equation,
`‖R_{k+1}‖_F ≤ (1 - μ(𝒜)^2 / ‖𝒜‖^2)^{1/2} * ‖R_k‖_F`. -/
theorem prop_6_1_elman_bound {q_k : Type*} [Fintype q_k] [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {R_k : Matrix m n ℝ} (hRk_ne : R_k ≠ 0)
    (R_l : Matrix m q_k ℝ) (R_r : Matrix n q_k ℝ) (hFac : R_k = R_l * R_rᵀ)
    {α_k : Matrix q_k q_k ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r) :
    let 𝒜 := multitermSylvesterKronecker A B
    let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
    0 ≤ 1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2 ∧
      1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2 < 1 ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) ^ ((1 : ℝ) / 2) * ‖R_k‖ := by
  classical
  have h := prop_6_1_elman_bound_of_factor hAcc hRk_ne R_l (1 : Matrix q_k q_k ℝ) R_r
    (by simpa only [Matrix.mul_one] using hFac) hα
  rcases h with ⟨_, _, h0, h1, _, hrt⟩
  refine ⟨h0, h1, hrt, ?_⟩
  simpa only [Real.sqrt_eq_rpow] using hrt

/-- **Proposition 6.1, unified subspace and global Elman bounds (`main_rev.tex`, lines
822–836)**: given an orthonormal column
basis `Q` spanning `range (R_r ⊗ₖ R_l)`, establishes both the subspace contraction bound via
`ℳ_Q = Qᵀ 𝒜ᵀ 𝒜 Q`, `‖ℳ_Q‖ ≤ ‖𝒜‖^2`, monotonicity of the contraction factor, and the global
Elman bound. -/
theorem prop_6_1_elman_subspace_and_global_bound {d q_k : Type*} [Fintype d] [DecidableEq d]
    [Fintype q_k] [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {R_k : Matrix m n ℝ} (hRk_ne : R_k ≠ 0)
    (R_l : Matrix m q_k ℝ) (R_r : Matrix n q_k ℝ) (hFac : R_k = R_l * R_rᵀ)
    {α_k : Matrix q_k q_k ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r)
    {Q : Matrix (n × m) d ℝ} (hQ : Qᵀ * Q = 1)
    (hRange : LinearMap.range Q.mulVecLin = LinearMap.range (R_r ⊗ₖ R_l).mulVecLin) :
    let 𝒜 := multitermSylvesterKronecker A B
    let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
    let M_Q := subspaceNormalMatrix A B Q
    (0 < l2OpNorm M_Q ∧ l2OpNorm M_Q ≤ l2OpNorm 𝒜 ^ 2) ∧
      (0 ≤ 1 - μ ^ 2 / l2OpNorm M_Q ∧ 1 - μ ^ 2 / l2OpNorm M_Q < 1) ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖ ∧
      Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) ∧
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ := by
  classical
  set 𝒜 := multitermSylvesterKronecker A B
  set μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
  set M_Q := subspaceNormalMatrix A B Q
  have hRk_vec_ne : R_k.vec ≠ 0 := fun h0 ↦ hRk_ne (vec_inj.mp (h0.trans vec_zero.symm))
  have hRk_mem : R_k.vec ∈ LinearMap.range (R_r ⊗ₖ R_l).mulVecLin := by
    have hfac1 : R_k = R_l * (1 : Matrix q_k q_k ℝ) * R_rᵀ := by
      simpa only [Matrix.mul_one] using hFac
    exact hfac1 ▸ vec_twoSidedMul_mem_range_kronecker R_l 1 R_r
  obtain ⟨v, hv⟩ := hRange.symm ▸ hRk_mem
  have hv_ne : v ≠ 0 := fun hv0 ↦ hRk_vec_ne (by
    change Q *ᵥ v = R_k.vec at hv
    rw [← hv, hv0, mulVec_zero])
  have : Nonempty d := by
    by_contra hempty
    have : IsEmpty d := not_nonempty_iff.mp hempty
    exact hv_ne (Subsingleton.elim v 0)
  obtain ⟨hMQ_pos, hMQ_fac_nonneg, _, hsub_rt⟩ :=
    ssmr_residual_bound_subspaceNormalMatrix hAcc hRk_ne R_l R_r hα hQ hRange hRk_mem
  have hMQ_le : l2OpNorm M_Q ≤ l2OpNorm 𝒜 ^ 2 :=
    l2OpNorm_subspaceNormalMatrix_le A B hQ
  have hμ_pos : 0 < μ := minEigenvalue_symmPart_pos_of_isStrictlyAccretive hAcc
  have hMQ_fac_lt : 1 - μ ^ 2 / l2OpNorm M_Q < 1 := by
    linarith [div_pos (sq_pos_of_pos hμ_pos) hMQ_pos]
  have hdiv_le : μ ^ 2 / l2OpNorm 𝒜 ^ 2 ≤ μ ^ 2 / l2OpNorm M_Q :=
    div_le_div_of_nonneg_left (sq_nonneg μ) hMQ_pos hMQ_le
  have hrt_le :
      Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) ≤ Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hglob_rt :
      ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
        Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ :=
    hsub_rt.trans (mul_le_mul_of_nonneg_right hrt_le (norm_nonneg R_k))
  exact ⟨⟨hMQ_pos, hMQ_le⟩, ⟨hMQ_fac_nonneg, hMQ_fac_lt⟩, hsub_rt, hrt_le, hglob_rt⟩

/-- **Proposition 6.1, existence of orthonormal basis and unified bounds (`main_rev.tex`, lines
822–836)**: when `𝒜` is strictly
accretive, `R_k = R_l * R_rᵀ ≠ 0`, and `α_k` solves the `SS-MR` projected equation, there exists
an orthonormal column basis `Q` spanning `range (R_r ⊗ₖ R_l)` satisfying both the `ℳ_Q` subspace
bound and the global Elman bound. -/
theorem prop_6_1_elman_exists_subspace_bound {q_k : Type*} [Fintype q_k]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {R_k : Matrix m n ℝ} (hRk_ne : R_k ≠ 0)
    (R_l : Matrix m q_k ℝ) (R_r : Matrix n q_k ℝ) (hFac : R_k = R_l * R_rᵀ)
    {α_k : Matrix q_k q_k ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r) :
    ∃ (d : ℕ) (_ : NeZero d) (Q : Matrix (n × m) (Fin d) ℝ),
      Qᵀ * Q = 1 ∧
      LinearMap.range Q.mulVecLin = LinearMap.range (R_r ⊗ₖ R_l).mulVecLin ∧
      let 𝒜 := multitermSylvesterKronecker A B
      let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
      let M_Q := subspaceNormalMatrix A B Q
      (0 < l2OpNorm M_Q ∧ l2OpNorm M_Q ≤ l2OpNorm 𝒜 ^ 2) ∧
        (0 ≤ 1 - μ ^ 2 / l2OpNorm M_Q ∧ 1 - μ ^ 2 / l2OpNorm M_Q < 1) ∧
        ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
          Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R_k‖ ∧
        Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) ≤
          Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) ∧
        ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ≤
          Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ := by
  classical
  have hRk_vec_ne : R_k.vec ≠ 0 := fun h0 ↦ hRk_ne (vec_inj.mp (h0.trans vec_zero.symm))
  have hRk_mem : R_k.vec ∈ LinearMap.range (R_r ⊗ₖ R_l).mulVecLin := by
    have hfac1 : R_k = R_l * (1 : Matrix q_k q_k ℝ) * R_rᵀ := by
      simpa only [Matrix.mul_one] using hFac
    exact hfac1 ▸ vec_twoSidedMul_mem_range_kronecker R_l 1 R_r
  obtain ⟨d, hne_d, Q, hQ_ortho, hRange⟩ :=
    exists_orthonormalCols_eq_range (R_r ⊗ₖ R_l) hRk_vec_ne hRk_mem
  exact ⟨d, hne_d, Q, hQ_ortho, hRange,
    prop_6_1_elman_subspace_and_global_bound hAcc hRk_ne R_l R_r hFac hα hQ_ortho hRange⟩

/-- **`k`-step geometric convergence of untruncated `SS-MR` (`main_rev.tex`, lines 929–943)**:
for any sequence `(R_k)` satisfying `R_{k+1} = R_k - L(R_l k * α k * (R_r k)ᵀ)` where `R_k`
admits a factorization `R_l k * ν k * (R_r k)ᵀ` and `α k` solves the projected normal equation at
step `k`, `‖R_k‖_F ≤ (1 - μ(𝒜)^2 / ‖𝒜‖^2)^{k/2} * ‖R_0‖_F` for all `k` and `‖R_k‖_F → 0`. -/
theorem ssmr_k_step_residual_bound [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {q_k : ℕ → Type*} [∀ k, Fintype (q_k k)]
    (R : ℕ → Matrix m n ℝ) (R_l : ∀ k, Matrix m (q_k k) ℝ)
    (ν : ∀ k, Matrix (q_k k) (q_k k) ℝ) (R_r : ∀ k, Matrix n (q_k k) ℝ)
    (α : ∀ k, Matrix (q_k k) (q_k k) ℝ)
    (hStep : ∀ k, R (k + 1) = R k - multitermSylvesterMap A B (R_l k * α k * (R_r k)ᵀ))
    (hFac : ∀ k, R k = R_l k * ν k * (R_r k)ᵀ)
    (hα : ∀ k, projectedNormalOp A B (R_l k) (R_r k) (α k) =
      projectedAlphaRHS A B (R k) (R_l k) (R_r k)) :
    let 𝒜 := multitermSylvesterKronecker A B
    let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
    let ρ := Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2)
    0 ≤ ρ ∧ ρ < 1 ∧ (∀ k : ℕ, ‖R k‖ ≤ ρ ^ k * ‖R 0‖) ∧
      (∀ k : ℕ, ‖R k‖ ≤
        (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) ^ ((k : ℝ) / 2) * ‖R 0‖) ∧
      Filter.Tendsto (fun k ↦ ‖R k‖) Filter.atTop (nhds 0) := by
  classical
  set 𝒜 := multitermSylvesterKronecker A B
  set μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
  set θ := 1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2
  set ρ := Real.sqrt θ
  have hμ_pos : 0 < μ := minEigenvalue_symmPart_pos_of_isStrictlyAccretive hAcc
  have h𝒜_pos : 0 < l2OpNorm 𝒜 := hμ_pos.trans_le (minEigenvalue_symmPart_le_l2OpNorm 𝒜)
  have hθ_lt : θ < 1 := by
    dsimp [θ]
    linarith [div_pos (sq_pos_of_pos hμ_pos) (sq_pos_of_pos h𝒜_pos)]
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt : ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hθ_lt)
  have hθ_nonneg : 0 ≤ θ := by
    by_cases h0 : R 0 = 0
    · let m₀ : m := Classical.arbitrary m
      let n₀ : n := Classical.arbitrary n
      let M_std : Matrix m n ℝ := Matrix.single m₀ n₀ 1
      have hM_ne : M_std ≠ 0 := by
        intro hz
        have hpt := congr_fun (congr_fun hz m₀) n₀
        simp [M_std] at hpt
      let h1 : Matrix m (Fin 1) ℝ := Matrix.of fun i _ ↦ M_std i n₀
      let h2 : Matrix n (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = n₀ then 1 else 0
      have hFac_std : M_std = h1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * h2ᵀ := by
        ext i j
        rw [Matrix.mul_one]
        simp only [M_std, h1, h2, Matrix.mul_apply, Matrix.of_apply, transpose_apply,
          Matrix.single_apply, Fin.sum_univ_one, mul_one, mul_ite, mul_zero, ite_and]
        split_ifs <;> simp_all
      have h1_inj : Function.Injective h1.mulVec := fun u w h ↦ by
        ext k; fin_cases k
        have hrow := congr_fun h m₀
        simpa [mulVec, dotProduct, h1, M_std] using hrow
      have h2_inj : Function.Injective h2.mulVec := fun u w h ↦ by
        ext k; fin_cases k
        have hrow := congr_fun h n₀
        simpa [mulVec, dotProduct, h2] using hrow
      obtain ⟨α_std, hα_std, _⟩ := existsUnique_projectedAlpha (A := A) (B := B)
        (bijective_multitermSylvesterMap_of_strictlyAccretive hAcc).1 h1_inj h2_inj M_std
      exact (prop_6_1_elman_bound_of_factor hAcc hM_ne h1 1 h2 hFac_std hα_std).2.2.1
    · exact (prop_6_1_elman_bound_of_factor hAcc h0 (R_l 0) (ν 0) (R_r 0)
        (hFac 0) (hα 0)).2.2.1
  have hone_step : ∀ k, ‖R (k + 1)‖ ≤ ρ * ‖R k‖ := fun k ↦ by
    by_cases hRk : R k = 0
    · have hL_zero : multitermSylvesterMap A B (R_l k * α k * (R_r k)ᵀ) = 0 := by
        have horth := (projectedAlpha_iff_orthog_frobenius A B (R k) (R_l k) (R_r k) (α k)).mp
          (hα k) (α k)
        rw [hRk, zero_sub, inner_neg_left, neg_eq_zero, real_inner_self_eq_norm_sq,
          sq_eq_zero_iff, norm_eq_zero] at horth
        exact horth
      rw [hStep k, hRk, hL_zero, sub_zero, norm_zero]
      exact mul_nonneg hρ_nonneg le_rfl
    · rw [hStep k]
      exact (prop_6_1_elman_bound_of_factor hAcc hRk (R_l k) (ν k) (R_r k)
        (hFac k) (hα k)).2.2.2.2.2
  have hbound : ∀ k : ℕ, ‖R k‖ ≤ ρ ^ k * ‖R 0‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖R (k + 1)‖ ≤ ρ * ‖R k‖ := hone_step k
        _ ≤ ρ * (ρ ^ k * ‖R 0‖) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * ‖R 0‖ := by rw [pow_succ']; ring
  have hrpow : ∀ k : ℕ, ‖R k‖ ≤ θ ^ ((k : ℝ) / 2) * ‖R 0‖ := fun k ↦ by
    have hpow : ρ ^ k = θ ^ ((k : ℝ) / 2) := by
      rw [show ρ = θ ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow θ,
        ← Real.rpow_natCast (θ ^ ((1 : ℝ) / 2)) k, ← Real.rpow_mul hθ_nonneg]
      congr 1; ring
    simpa only [hpow] using hbound k
  have htend : Filter.Tendsto (fun k ↦ ‖R k‖) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * ‖R 0‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const ‖R 0‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ norm_nonneg (R k)) hbound
  exact ⟨hρ_nonneg, hρ_lt, hbound, hrpow, htend⟩

/-! ### 3. `SS-GCR(1)` versus `SS-MR` residual reduction comparison -/

/-- **Residual reduction comparison between `SS-GCR(1)` and `SS-MR` (`main_rev.tex`, line 928)**:
whenever `range R_l ≤ range P_l` and `range R_r ≤ range P_r`, the `SS-GCR(1)` optimal residual
norm on `(P_l, P_r)` is at most the `SS-MR` optimal residual norm on `(R_l, R_r)`. -/
theorem ssgcr_residual_le_ssmr_of_range_le {q_l q_r p_l p_r : Type*}
    [Fintype q_l] [Fintype q_r] [Fintype p_l] [Fintype p_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (R_k : Matrix m n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ)
    (P_l : Matrix m p_l ℝ) (P_r : Matrix n p_r ℝ)
    {α_MR : Matrix q_l q_r ℝ} {α_GCR : Matrix p_l p_r ℝ}
    (hRangeL : LinearMap.range R_l.mulVecLin ≤ LinearMap.range P_l.mulVecLin)
    (hRangeR : LinearMap.range R_r.mulVecLin ≤ LinearMap.range P_r.mulVecLin)
    (hMR : projectedNormalOp A B R_l R_r α_MR = projectedAlphaRHS A B R_k R_l R_r)
    (hGCR : projectedNormalOp A B P_l P_r α_GCR = projectedAlphaRHS A B R_k P_l P_r) :
    ‖R_k - multitermSylvesterMap A B (P_l * α_GCR * P_rᵀ)‖ ≤
      ‖R_k - multitermSylvesterMap A B (R_l * α_MR * R_rᵀ)‖ := by
  classical
  have hcolL : ∀ j : q_l, ∃ c : p_l → ℝ, P_l *ᵥ c = R_l *ᵥ Pi.single j 1 := fun j ↦
    hRangeL ⟨Pi.single j 1, rfl⟩
  have hcolR : ∀ j : q_r, ∃ c : p_r → ℝ, P_r *ᵥ c = R_r *ᵥ Pi.single j 1 := fun j ↦
    hRangeR ⟨Pi.single j 1, rfl⟩
  let M_l : Matrix p_l q_l ℝ := Matrix.of fun i j ↦ Classical.choose (hcolL j) i
  let M_r : Matrix p_r q_r ℝ := Matrix.of fun i j ↦ Classical.choose (hcolR j) i
  have hMl : P_l * M_l = R_l := by
    ext i j
    have hspec := congr_fun (Classical.choose_spec (hcolL j)) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, M_l, Pi.single_apply] using hspec
  have hMr : P_r * M_r = R_r := by
    ext i j
    have hspec := congr_fun (Classical.choose_spec (hcolR j)) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, M_r, Pi.single_apply] using hspec
  let γ : Matrix p_l p_r ℝ := M_l * α_MR * M_rᵀ
  have hfac : P_l * γ * P_rᵀ = R_l * α_MR * R_rᵀ := by
    calc P_l * (M_l * α_MR * M_rᵀ) * P_rᵀ
        = (P_l * M_l) * α_MR * (P_r * M_r)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = R_l * α_MR * R_rᵀ := by rw [hMl, hMr]
  set U_MR := multitermSylvesterMap A B (R_l * α_MR * R_rᵀ)
  set U_GCR := multitermSylvesterMap A B (P_l * α_GCR * P_rᵀ)
  have hpyth_MR := (norm_residual_lowRankUpdate_sq A B R_k R_l R_r hMR).1
  have hpyth_GCR := (norm_residual_lowRankUpdate_sq A B R_k P_l P_r hGCR).1
  have hinner_MR : ⟪R_k, U_MR⟫_ℝ = ‖U_MR‖ ^ 2 := by
    have h2 := (norm_residual_lowRankUpdate_sq A B R_k R_l R_r hMR).2
    linarith
  have horth_GCR : ⟪R_k - U_GCR, U_MR⟫_ℝ = 0 := by
    dsimp only [U_MR]
    rw [← hfac]
    exact (projectedAlpha_iff_orthog_frobenius A B R_k P_l P_r α_GCR).mp hGCR γ
  have hinner_eq : ‖U_MR‖ ^ 2 = ⟪U_GCR, U_MR⟫_ℝ := by
    rw [← hinner_MR]
    rw [inner_sub_left] at horth_GCR
    linarith
  have hcs : ‖U_MR‖ ^ 2 ≤ ‖U_GCR‖ * ‖U_MR‖ :=
    hinner_eq ▸ real_inner_le_norm U_GCR U_MR
  have hU_le : ‖U_MR‖ ^ 2 ≤ ‖U_GCR‖ ^ 2 := by
    by_cases h0 : ‖U_MR‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖U_MR‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlin : ‖U_MR‖ ≤ ‖U_GCR‖ := by nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have hres_sq : ‖R_k - U_GCR‖ ^ 2 ≤ ‖R_k - U_MR‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (R_k - U_GCR), norm_nonneg (R_k - U_MR)]

/-- **Elman one-step contraction bound for `SS-GCR(1)` (`main_rev.tex`, line 928)**:
under strict accretivity of `𝒜`, full column rank of `R_l` and `R_r` in `R_k = R_l * ν * R_rᵀ ≠ 0`,
and `range R_l ≤ range P_l`, `range R_r ≤ range P_r`, the `SS-GCR(1)` step satisfies the Elman
residual reduction bound `‖R_k - L(P_l * α_GCR * P_rᵀ)‖_F ≤ (1 - μ(𝒜)^2 / ‖𝒜‖^2)^{1/2} ‖R_k‖_F`. -/
theorem ssgcr_elman_bound_of_range_le {q_l q_r p_l p_r : Type*}
    [Fintype q_l] [Fintype q_r] [Fintype p_l] [Fintype p_r]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    {R_k : Matrix m n ℝ} (hRk_ne : R_k ≠ 0)
    (R_l : Matrix m q_l ℝ) (ν : Matrix q_l q_r ℝ) (R_r : Matrix n q_r ℝ)
    (hFac : R_k = R_l * ν * R_rᵀ)
    (hRl_inj : Function.Injective R_l.mulVec) (hRr_inj : Function.Injective R_r.mulVec)
    (P_l : Matrix m p_l ℝ) (P_r : Matrix n p_r ℝ)
    (hRangeL : LinearMap.range R_l.mulVecLin ≤ LinearMap.range P_l.mulVecLin)
    (hRangeR : LinearMap.range R_r.mulVecLin ≤ LinearMap.range P_r.mulVecLin)
    {α_GCR : Matrix p_l p_r ℝ}
    (hGCR : projectedNormalOp A B P_l P_r α_GCR = projectedAlphaRHS A B R_k P_l P_r) :
    let 𝒜 := multitermSylvesterKronecker A B
    let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
    ‖R_k - multitermSylvesterMap A B (P_l * α_GCR * P_rᵀ)‖ ≤
      Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R_k‖ := by
  obtain ⟨α_MR, hMR, _⟩ := existsUnique_projectedAlpha (A := A) (B := B)
    (bijective_multitermSylvesterMap_of_strictlyAccretive hAcc).1 hRl_inj hRr_inj R_k
  have hcmp := ssgcr_residual_le_ssmr_of_range_le A B R_k R_l R_r P_l P_r
    hRangeL hRangeR hMR hGCR
  have hmr := (prop_6_1_elman_bound_of_factor hAcc hRk_ne R_l ν R_r hFac hMR).2.2.2.2.2
  exact hcmp.trans hmr

end ElmanConvergence


/-! ### 4. Proposition 6.1 subspace-bound strict-tightening witness -/

section Prop61Witness

private def ewA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![2, 1], ![-1, 2]]
  | 1 => Matrix.of ![![10, 0], ![0, 10]]

private def ewB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | 1 => Matrix.of ![![0, 0], ![0, 1]]

private def ewRl : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
private def ewRr : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
private def ewC : Matrix (Fin 2) (Fin 1) ℝ := ewRl
private def ewD : Matrix (Fin 2) (Fin 1) ℝ := ewRr
private def ewQ : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun ij _ ↦ if ij = (0, 0) then 1 else 0

private lemma ew𝒜_apply (i j : Fin 2 × Fin 2) :
    multitermSylvesterKronecker ewA ewB i j =
      if i = (0, 0) ∧ j = (0, 0) then 2
      else if i = (0, 0) ∧ j = (0, 1) then 1
      else if i = (0, 1) ∧ j = (0, 0) then -1
      else if i = (0, 1) ∧ j = (0, 1) then 2
      else if i = (1, 0) ∧ j = (1, 0) then 10
      else if i = (1, 1) ∧ j = (1, 1) then 10
      else 0 := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [multitermSylvesterKronecker_apply, Fin.sum_univ_two, ewA, ewB]

private lemma ew𝒜_mulVec (v : Fin 2 × Fin 2 → ℝ) (i : Fin 2 × Fin 2) :
    (multitermSylvesterKronecker ewA ewB *ᵥ v) i =
      if i = (0, 0) then 2 * v (0, 0) + v (0, 1)
      else if i = (0, 1) then -v (0, 0) + 2 * v (0, 1)
      else if i = (1, 0) then 10 * v (1, 0)
      else 10 * v (1, 1) := by
  rcases i with ⟨i₁, i₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ew𝒜_apply] <;>
    simp

private lemma ew_quadForm (v : Fin 2 × Fin 2 → ℝ) :
    v ⬝ᵥ (multitermSylvesterKronecker ewA ewB *ᵥ v) =
      2 * (v (0, 0) ^ 2 + v (0, 1) ^ 2) + 10 * (v (1, 0) ^ 2 + v (1, 1) ^ 2) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ew𝒜_mulVec]
  simp only [Fin.isValue, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false,
    false_and, and_self]
  ring

private lemma ew𝒜_strictlyAccretive :
    (multitermSylvesterKronecker ewA ewB).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct]
  intro v hv
  have hne : v (0, 0) ≠ 0 ∨ v (0, 1) ≠ 0 ∨ v (1, 0) ≠ 0 ∨ v (1, 1) ≠ 0 := by
    by_contra h; push Not at h
    apply hv; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h]
  rw [ew_quadForm]
  rcases hne with h0 | h1 | h2 | h3 <;>
    nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1)),
      sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1)), sq_pos_iff.mpr (by assumption)]

private lemma ew_minEigenvalue_symmPart_eq :
    (Matrix.isSymm_symmPart (multitermSylvesterKronecker ewA ewB)).minEigenvalue = 2 := by
  set 𝒜 := multitermSylvesterKronecker ewA ewB
  have hle : (Matrix.isSymm_symmPart 𝒜).minEigenvalue ≤ 2 := by
    let e : Fin 2 × Fin 2 → ℝ := fun ij ↦ if ij = (0, 0) then 1 else 0
    have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct]
    have he2 : e ⬝ᵥ (𝒜 *ᵥ e) = 2 := by
      rw [ew_quadForm]; simp [e]
    have hbd := minEigenvalue_symmPart_mul_dotProduct_le 𝒜 e
    rwa [he1, he2, mul_one] at hbd
  have hge : 2 ≤ (Matrix.isSymm_symmPart 𝒜).minEigenvalue := by
    obtain ⟨v, hv1, hv_eig⟩ := (Matrix.isSymm_symmPart 𝒜).exists_unit_eigenvector_minEigenvalue
    have hdot : v ⬝ᵥ (𝒜 *ᵥ v) = (Matrix.isSymm_symmPart 𝒜).minEigenvalue := by
      rw [← dotProduct_symmPart_mulVec, hv_eig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hv_sum : v ⬝ᵥ v =
        v (0, 0) ^ 2 + v (0, 1) ^ 2 + (v (1, 0) ^ 2 + v (1, 1) ^ 2) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [← hdot, ew_quadForm]
    nlinarith [hv1, hv_sum, sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]
  exact le_antisymm hle hge

private lemma ew_l2OpNorm_eq :
    l2OpNorm (multitermSylvesterKronecker ewA ewB) = 10 := by
  set 𝒜 := multitermSylvesterKronecker ewA ewB
  have hge : 10 ≤ l2OpNorm 𝒜 := by
    let e : Fin 2 × Fin 2 → ℝ := fun ij ↦ if ij = (1, 0) then 1 else 0
    have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct]
    have he2 : e ⬝ᵥ (𝒜 *ᵥ e) = 10 := by
      rw [ew_quadForm]; simp [e]
    have hbd := abs_dotProduct_mulVec_le_l2OpNorm 𝒜 e
    rw [he1, he2, mul_one, abs_of_pos (by norm_num)] at hbd
    exact hbd
  have hle : l2OpNorm 𝒜 ≤ 10 := by
    rw [l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq1 : ‖(toEuclideanRectCLM 𝒜) x‖ ^ 2 =
        5 * (x.ofLp (0, 0) ^ 2 + x.ofLp (0, 1) ^ 2) +
          100 * (x.ofLp (1, 0) ^ 2 + x.ofLp (1, 1) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (𝒜 *ᵥ x.ofLp) ⬝ᵥ (𝒜 *ᵥ x.ofLp) = _
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [𝒜, ew𝒜_mulVec, Fin.isValue, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_false, false_and, and_self]
      ring
    have hsq2 : ‖x‖ ^ 2 =
        x.ofLp (0, 0) ^ 2 + x.ofLp (0, 1) ^ 2 + (x.ofLp (1, 0) ^ 2 + x.ofLp (1, 1) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have hsq_le : ‖(toEuclideanRectCLM 𝒜) x‖ ^ 2 ≤ (10 * ‖x‖) ^ 2 := by
      rw [mul_pow, hsq1, hsq2]
      nlinarith [sq_nonneg (x.ofLp (0, 0)), sq_nonneg (x.ofLp (0, 1))]
    nlinarith [norm_nonneg ((toEuclideanRectCLM 𝒜) x), norm_nonneg x]
  exact le_antisymm hle hge

private lemma ew_subspaceNormalMatrix_eq :
    subspaceNormalMatrix ewA ewB ewQ = Matrix.of ![![(5 : ℝ)]] := by
  ext i j; fin_cases i; fin_cases j
  rw [subspaceNormalMatrix_def]
  simp only [Matrix.mul_apply, transpose_apply, ewQ, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and,
    and_self, zero_mul, mul_zero, add_zero, one_mul, mul_one, ew𝒜_apply, Matrix.of_apply]
  norm_num

private lemma ew_l2OpNorm_subspaceNormalMatrix_eq :
    l2OpNorm (subspaceNormalMatrix ewA ewB ewQ) = 5 := by
  rw [ew_subspaceNormalMatrix_eq]
  set M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]
  have hge : 5 ≤ l2OpNorm M := by
    let e : Fin 1 → ℝ := fun _ ↦ 1
    have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct]
    have he2 : e ⬝ᵥ (M *ᵥ e) = 5 := by simp [e, M, dotProduct, mulVec]
    have hbd := abs_dotProduct_mulVec_le_l2OpNorm M e
    rwa [he1, he2, mul_one, abs_of_pos (by norm_num)] at hbd
  have hle : l2OpNorm M ≤ 5 := by
    rw [l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have h1 : ‖(toEuclideanRectCLM M) x‖ ^ 2 = 25 * x.ofLp 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = _
      simp [M, dotProduct, mulVec]; ring
    have h2 : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct]; ring
    have hsq : ‖(toEuclideanRectCLM M) x‖ ^ 2 ≤ (5 * ‖x‖) ^ 2 := by
      rw [mul_pow, h1, h2]; ring_nf; rfl
    nlinarith [norm_nonneg ((toEuclideanRectCLM M) x), norm_nonneg x]
  exact le_antisymm hle hge

/-- **Proposition 6.1 subspace-bound witness (`main_rev.tex`, lines 822–836)**: an explicit
nonsymmetric strictly accretive 2-term
multiterm equation on `Matrix (Fin 2) (Fin 2) ℝ` with `R₀ = R_l * R_rᵀ ≠ 0`, exact projected
minimizer `α₀`, and orthonormal basis `Q` spanning `range(R_r ⊗ₖ R_l)`, where Proposition 6.1's
subspace-projected bound `‖R₁‖_F = (1 - μ(𝒜)^2 / ‖ℳ_Q‖)^{1/2} ‖R₀‖_F = 1 / √5` is attained and
strictly tighter than the global Elman bound `(1 - μ(𝒜)^2 / ‖𝒜‖^2)^{1/2} ‖R₀‖_F = √(24 / 25)`. -/
theorem exists_prop_6_1_subspace_witness :
    ∃ (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (R₀ : Matrix (Fin 2) (Fin 2) ℝ) (R_l R_r : Matrix (Fin 2) (Fin 1) ℝ)
      (α₀ : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ),
      let 𝒜 := multitermSylvesterKronecker A B
      let μ := (Matrix.isSymm_symmPart 𝒜).minEigenvalue
      let M_Q := subspaceNormalMatrix A B Q
      let R₁ := R₀ - multitermSylvesterMap A B (R_l * α₀ * R_rᵀ)
      𝒜.IsStrictlyAccretive ∧ ¬ 𝒜.IsSymm ∧ R₀ = R_l * R_rᵀ ∧ R₀ ≠ 0 ∧
      Qᵀ * Q = 1 ∧ LinearMap.range Q.mulVecLin = LinearMap.range (R_r ⊗ₖ R_l).mulVecLin ∧
      projectedNormalOp A B R_l R_r α₀ = projectedAlphaRHS A B R₀ R_l R_r ∧
      μ = 2 ∧ l2OpNorm 𝒜 = 10 ∧ l2OpNorm M_Q = 5 ∧
      ‖R₁‖ = Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) * ‖R₀‖ ∧
      Real.sqrt (1 - μ ^ 2 / l2OpNorm M_Q) <
        Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) ∧
      ‖R₁‖ < Real.sqrt (1 - μ ^ 2 / l2OpNorm 𝒜 ^ 2) * ‖R₀‖ := by
  let R₀ := ewRl * ewRrᵀ
  let α₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2 / 5]]
  have hR₀_entry : ∀ i j : Fin 2, R₀ i j = if i = 0 ∧ j = 0 then 1 else 0 := fun i j ↦ by
    dsimp only [R₀]
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> norm_num [ewRl, ewRr]
  have hns : ¬ (multitermSylvesterKronecker ewA ewB).IsSymm := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym.eq (0, 0)) (0, 1)
    rw [transpose_apply, ew𝒜_apply, ew𝒜_apply] at h01
    norm_num at h01
  have hR₀_ne : R₀ ≠ 0 := by
    intro hz
    have h00 := congr_fun (congr_fun hz 0) 0
    rw [hR₀_entry] at h00
    norm_num at h00
  have hQ_ortho : ewQᵀ * ewQ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, ewQ]
  have hRange : LinearMap.range ewQ.mulVecLin =
      LinearMap.range (ewRr ⊗ₖ ewRl).mulVecLin := by
    ext v
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun _ ↦ c 0, ?_⟩
      rw [← hc]
      ext ⟨i₁, i₂⟩
      change ∑ k : Fin 1 × Fin 1, (ewRr ⊗ₖ ewRl) (i₁, i₂) k * c 0 =
        ∑ j : Fin 1, ewQ (i₁, i₂) j * c j
      fin_cases i₁ <;> fin_cases i₂ <;> simp [ewQ, ewRr, ewRl, kroneckerMap_apply]
    · rintro ⟨c, hc⟩
      refine ⟨fun _ ↦ c (0, 0), ?_⟩
      rw [← hc]
      ext ⟨i₁, i₂⟩
      change ∑ j : Fin 1, ewQ (i₁, i₂) j * c (0, 0) =
        ∑ k : Fin 1 × Fin 1, (ewRr ⊗ₖ ewRl) (i₁, i₂) k * c k
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [Fintype.sum_prod_type, ewQ, ewRr, ewRl, kroneckerMap_apply]
  have hM_entry : ∀ a b : Fin 2,
      (ewRl * α₀ * ewRrᵀ) a b = if a = 0 ∧ b = 0 then 2 / 5 else 0 := fun a b ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases a <;> fin_cases b <;> norm_num [ewRl, ewRr, α₀]
  have hSM_entry : ∀ a b : Fin 2,
      multitermSylvesterMap ewA ewB (ewRl * α₀ * ewRrᵀ) a b =
        if a = 0 ∧ b = 0 then 4 / 5 else if a = 1 ∧ b = 0 then -2 / 5 else 0 := fun a b ↦ by
    rw [multitermSylvesterMap_apply, Fin.sum_univ_two, Matrix.add_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hM_entry]
    fin_cases a <;> fin_cases b <;> norm_num [ewA, ewB]
  have hProj_entry : ∀ (X : Matrix (Fin 2) (Fin 2) ℝ),
      (ewRlᵀ * multitermAdjoint ewA ewB X * ewRr) 0 0 = 2 * X 0 0 - X 1 0 := fun X ↦ by
    rw [multitermAdjoint_apply, Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_apply]
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
    simp [ewRl, ewRr, ewA, ewB]; ring
  have hα₀ : projectedNormalOp ewA ewB ewRl ewRr α₀ =
      projectedAlphaRHS ewA ewB R₀ ewRl ewRr := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [projectedNormalOp_apply, projectedAlphaRHS_def, hProj_entry, hProj_entry]
    simp only [hSM_entry, hR₀_entry]
    norm_num
  have hR₀_norm : ‖R₀‖ = 1 := by
    have hsq : ‖R₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_two, hR₀_entry]
    nlinarith [norm_nonneg R₀]
  have hR₁_norm : ‖R₀ - multitermSylvesterMap ewA ewB (ewRl * α₀ * ewRrᵀ)‖ =
      Real.sqrt (1 / 5) := by
    have hsq : ‖R₀ - multitermSylvesterMap ewA ewB (ewRl * α₀ * ewRrᵀ)‖ ^ 2 = 1 / 5 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp only [Fin.sum_univ_two, Matrix.sub_apply, hR₀_entry, hSM_entry]
      norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hlt : Real.sqrt (1 -
        (Matrix.isSymm_symmPart (multitermSylvesterKronecker ewA ewB)).minEigenvalue ^ 2 /
          l2OpNorm (subspaceNormalMatrix ewA ewB ewQ)) <
      Real.sqrt (1 -
        (Matrix.isSymm_symmPart (multitermSylvesterKronecker ewA ewB)).minEigenvalue ^ 2 /
          l2OpNorm (multitermSylvesterKronecker ewA ewB) ^ 2) := by
    rw [ew_minEigenvalue_symmPart_eq, ew_l2OpNorm_eq, ew_l2OpNorm_subspaceNormalMatrix_eq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨ewA, ewB, R₀, ewRl, ewRr, α₀, ewQ, ew𝒜_strictlyAccretive, hns, rfl, hR₀_ne,
    hQ_ortho, hRange, hα₀, ew_minEigenvalue_symmPart_eq, ew_l2OpNorm_eq,
    ew_l2OpNorm_subspaceNormalMatrix_eq, ?_, hlt, ?_⟩
  · rw [hR₁_norm, hR₀_norm, mul_one, ew_minEigenvalue_symmPart_eq,
      ew_l2OpNorm_subspaceNormalMatrix_eq]
    norm_num
  · rw [hR₁_norm, hR₀_norm, mul_one, ew_minEigenvalue_symmPart_eq, ew_l2OpNorm_eq]
    have hsqrt : Real.sqrt (1 / 5 : ℝ) < Real.sqrt (24 / 25 : ℝ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hsqrt.trans_eq (by norm_num)

end Prop61Witness

end Papers.arxiv_2605_01276
