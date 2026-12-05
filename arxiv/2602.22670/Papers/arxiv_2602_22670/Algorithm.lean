module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2602_22670.Basic

/-!
# Operators, Augmented Lagrangian, and the Distributed RPP Algorithm

Preconditioning and proximal metric matrices `matG`, `matB`, and `matJ`, spectral characterizations
for `matG` and `matB`, Moore–Penrose pseudoinverse identities for `CFC.sqrt P`, augmented
Lagrangian, primal-dual framework, perturbed and unperturbed RPP iterations, Assumption 4 privacy
noise conditions, Algorithm 1 initialization, and distributed neighbor-sparse local updates for
*Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy
Protection* (`arXiv:2602.22670v1`), formalized under standard Lean axioms.

## Main declarations

* **Matrix operators & spectral properties**: `matG`, `matB`, `matJ`, `posSemidef_matJ`,
  `one_sub_matJ_eq_consensusProjMatrix`, `norm_sq_kronIdMap_matJ`, `norm_sq_kronIdMap_matJ_le`,
  `matJ_mul_matB`, `matB_mul_matJ`, `norm_sq_kronIdMap_matJ_matB_le`, `posDef_matG`,
  `posDef_inv_matG`, `matG_mul_inv_matG`, `inv_matG_mul_matG`, `matB_spectral`,
  `posDef_matB_half`, `minEigenvalue_matB_half`, `maxEigenvalue_matB_half`,
  `largestEigenvalue_matB_half`.
* **Pseudoinverse & augmented Lagrangian**: `pinv_mul_self_eq_consensusProjMatrix`,
  `self_mul_pinv_eq_consensusProjMatrix`, `pinv_sqrt_mul_sqrt`, `sqrt_mul_pinv_sqrt`,
  `kronIdMap_sqrt_mem_consensusOrth`, `augLag`, `augLag_eq_sqrt`.
* **Primal-dual & RPP algorithms**: `primalSubproblem`, `primalSubproblem_sub_eq`,
  `hasFDerivAt_primalSubproblem`, `primalSubproblem_isMinOn_iff_firstOrder_opt`,
  `primalSubproblem_unique_min`, `primalSubproblem_isMinOn_iff_eq_sub_kronIdMap_G`,
  `PrimalDualIter`, `RppIter`, `RppIter.dvar_add_x_succ`, `RppIter.firstOrder_opt_succ`,
  `PrimalDualIter.of_unperturbed_rpp`, `unperturbed_rpp_of_primalDualIter`,
  `dhat_eq_pinv_add_consensus`, `PrivacyNoiseCond`, `RppAlg1`, `RppAlg1.x_one`,
  `RppAlg1.dhat_one`, `RppAlg1.d_one`, `RppAlg1.firstOrder_opt`,
  `rppPrimalStep_iff_distributed`, `RppIter.distributed_form`.

## Source correspondence

Corresponds to `root.tex`, Section 3 and Section 4 operator bounds:
* Primal-dual framework (4)–(8) and augmented Lagrangian (20): `augLag`, `augLag_eq_sqrt`,
  `primalSubproblem`, `PrimalDualIter`, `primalSubproblem_isMinOn_iff_firstOrder_opt`,
  `primalSubproblem_isMinOn_iff_eq_sub_kronIdMap_G`.
* Variable transformation (9)–(10) and RPP (12)–(14): `pinv_sqrt_mul_sqrt`,
  `PrimalDualIter.of_unperturbed_rpp`, `unperturbed_rpp_of_primalDualIter`,
  `dhat_eq_pinv_add_consensus`, `RppIter`, `rppPrimalStep_iff_distributed`.
* Privacy noise (15)–(18) and Algorithm 1: `PrivacyNoiseCond`, `RppAlg1`.
* Spectral properties of `G`, `B`, `J` used in Section 4: `matG`, `matB`, `matJ`, `posDef_matG`,
  `posDef_matB_half`, `minEigenvalue_matB_half`, `maxEigenvalue_matB_half`,
  `norm_sq_kronIdMap_matJ`, `norm_sq_kronIdMap_matJ_matB_le`.

## Formalization Notes

* Initializing `d⁰, d̂⁰ ∈ S^⊥` does not force `d̂^k` or `d^k` to remain in `S^⊥` for `k ≥ 1`
  unless `x^{k+1} ∈ S^⊥` (`d̂^{k+1} = d̂^k + x^{k+1}`). Thus `(9)` holds modulo `S`
  (`dhat_eq_pinv_add_consensus`), whereas `L^{1/2} d^k = ρ⁻¹ v^k` and `L^{1/2} d̂^k = ρ⁻¹ v̂^k`
  hold identically.
* The exact extremal eigenvalues `λ_N^B = α⁻¹` and `λ_1^B = 2 / α - ρ` (for `β = α / 2`,
  `λ_1^P = 1`) hold when `ρ ≤ (2 * α)⁻¹` (`minEigenvalue_matB_half`, `maxEigenvalue_matB_half`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Matrix Operators `G`, `B`, `J` and Spectral Characterizations -/

section MatrixOperators

/-- Preconditioning matrix `G = α • 1 - β • P`. -/
noncomputable def matG {N : ℕ} (α β : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  α • 1 - β • P

/-- Proximal metric matrix `B = G⁻¹ - ρ • P`. -/
noncomputable def matB {N : ℕ} (α β ρ : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (matG α β P)⁻¹ - ρ • P

/-- Averaging projection matrix `J = N⁻¹ • 1 1ᵀ`. -/
noncomputable def matJ (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (N : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

theorem matG_def {N : ℕ} (α β : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    matG α β P = α • 1 - β • P := rfl

theorem matB_def {N : ℕ} (α β ρ : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    matB α β ρ P = (matG α β P)⁻¹ - ρ • P := rfl

theorem matJ_def (N : ℕ) :
    matJ N = (N : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =] theorem matJ_apply {N : ℕ} (i j : Fin N) :
    matJ N i j = (N : ℝ)⁻¹ := by simp [matJ_def]

theorem isHermitian_matG {N : ℕ} (α β : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) :
    (matG α β P).IsHermitian :=
  (Matrix.isHermitian_one.smul (IsSelfAdjoint.all α)).sub (hP.smul (IsSelfAdjoint.all β))

theorem isHermitian_matB {N : ℕ} (α β ρ : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) :
    (matB α β ρ P).IsHermitian :=
  (isHermitian_matG α β hP).inv.sub (hP.smul (IsSelfAdjoint.all ρ))

@[simp] theorem transpose_matJ (N : ℕ) : (matJ N)ᵀ = matJ N := by ext i j; simp

theorem isHermitian_matJ (N : ℕ) : (matJ N).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (transpose_matJ N)

/-- Identity `1 - J = Π`, linking `matJ` to the centering projection matrix. -/
theorem one_sub_matJ_eq_consensusProjMatrix (N : ℕ) :
    1 - matJ N = Matrix.consensusProjMatrix (Fin N) := by
  ext i j
  simp [Matrix.consensusProjMatrix_apply, Matrix.one_apply]

@[simp] theorem matJ_mul_matJ (N : ℕ) : matJ N * matJ N = matJ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    ext i j
    simp [Matrix.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hN0]

/-- The averaging matrix `matJ N` is symmetric positive semidefinite. -/
theorem posSemidef_matJ (N : ℕ) : (matJ N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_matJ N) fun x ↦ ?_
  have hx : star x ⬝ᵥ matJ N *ᵥ x = (N : ℝ)⁻¹ * (∑ i, x i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, matJ_apply]
    simp_rw [← Finset.mul_sum, mul_left_comm (x _) (N : ℝ)⁻¹ _, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
  rw [hx]
  positivity

theorem kronIdMap_matJ_apply {N d : ℕ} (x : AgentVec N d) (i : Fin N) :
    Matrix.kronIdMap (matJ N) x i = (N : ℝ)⁻¹ • ∑ j, x j := by
  simp [Matrix.kronIdMap_apply, ← Finset.smul_sum]

theorem kronIdMap_matJ_replicateVec {N d : ℕ} [NeZero N] (z : EuclideanSpace ℝ (Fin d)) :
    Matrix.kronIdMap (matJ N) (replicateVec z) = replicateVec z := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  rw [kronIdMap_matJ_apply, replicateVec_apply]
  simp only [replicateVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Exact norm identity `‖(J ⊗ I_d) x‖^2 = N⁻¹ * ‖∑ i, x_i‖^2`. -/
theorem norm_sq_kronIdMap_matJ {N d : ℕ} (x : AgentVec N d) :
    ‖Matrix.kronIdMap (matJ N) x‖ ^ 2 = (N : ℝ)⁻¹ * ‖∑ i, x i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [PiLp.norm_sq_eq_of_L2]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [kronIdMap_matJ_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv, mul_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, sq, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

/-- Contraction bound `‖(J ⊗ I_d) x‖^2 ≤ ‖x‖^2`. -/
theorem norm_sq_kronIdMap_matJ_le {N d : ℕ} (x : AgentVec N d) :
    ‖Matrix.kronIdMap (matJ N) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : wNorm (matJ N) x = ‖Matrix.kronIdMap (matJ N) x‖ ^ 2 := by
    rw [norm_sq_kronIdMap_eq_wNorm_mul (isHermitian_matJ N), matJ_mul_matJ]
  have h2 : (1 - matJ N).PosSemidef := by
    rw [one_sub_matJ_eq_consensusProjMatrix]
    exact Matrix.posSemidef_consensusProjMatrix
  have hle := wNorm_mono (M₁ := matJ N) (M₂ := 1) h2 x
  rwa [h1, wNorm_one] at hle

theorem kronIdMap_matJ_mem_consensusSubspace {N d : ℕ} (x : AgentVec N d) :
    Matrix.kronIdMap (matJ N) x ∈ consensusSubspace N d := fun i j ↦ by
  simp

theorem kronIdMap_matJ_eq_zero_iff {N d : ℕ} [NeZero N] (x : AgentVec N d) :
    Matrix.kronIdMap (matJ N) x = 0 ↔ x ∈ consensusOrth N d := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · intro hx
    have h0 := congrArg (fun z : AgentVec N d ↦ z 0) hx
    rw [PiLp.zero_apply, kronIdMap_matJ_apply, smul_eq_zero] at h0
    exact h0.resolve_left (inv_ne_zero hN0)
  · intro hx
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    rw [kronIdMap_matJ_apply, mem_consensusOrth_iff.mp hx, smul_zero, PiLp.zero_apply]

theorem matJ_mul_eq_zero {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 0) : matJ N * P = 0 := by
  ext i j
  have hcol : ∑ k, P k j = 0 := by
    have hrow : ∑ k, P j k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hP1 j
    simpa [← hP.isSymm.apply] using hrow
  simp [Matrix.mul_apply, ← Finset.mul_sum, hcol]

theorem mul_matJ_eq_zero {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 0) : P * matJ N = 0 := by
  have h := congrArg Matrix.transpose (matJ_mul_eq_zero hP hP1)
  rwa [Matrix.transpose_mul, transpose_matJ, hP.isSymm, Matrix.transpose_zero] at h

theorem commute_matJ_of_mulVec_const {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hP1 : P *ᵥ (fun _ ↦ 1) = 0) : Commute (matJ N) P := by
  rw [Commute, SemiconjBy, matJ_mul_eq_zero hP hP1, mul_matJ_eq_zero hP hP1]

theorem matJ_mul_matG {N : ℕ} (α β : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 0) : matJ N * matG α β P = α • matJ N := by
  rw [matG_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    matJ_mul_eq_zero hP hP1, smul_zero, sub_zero]

theorem matG_mul_matJ {N : ℕ} (α β : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 0) : matG α β P * matJ N = α • matJ N := by
  rw [matG_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    mul_matJ_eq_zero hP hP1, smul_zero, sub_zero]

theorem commute_matJ_matG {N : ℕ} (α β : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 0) : Commute (matJ N) (matG α β P) := by
  rw [Commute, SemiconjBy, matJ_mul_matG α β hP hP1, matG_mul_matJ α β hP hP1]

theorem matJ_mul_inv_matG {N : ℕ} {α β : ℝ} (hα : α ≠ 0) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hP1 : P *ᵥ (fun _ ↦ 1) = 0) (hG : IsUnit (matG α β P)) :
    matJ N * (matG α β P)⁻¹ = α⁻¹ • matJ N := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hG
  calc matJ N * (matG α β P)⁻¹
      = α⁻¹ • (α • (matJ N * (matG α β P)⁻¹)) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    _ = α⁻¹ • ((α • matJ N) * (matG α β P)⁻¹) := by rw [Matrix.smul_mul]
    _ = α⁻¹ • ((matJ N * matG α β P) * (matG α β P)⁻¹) := by rw [matJ_mul_matG α β hP hP1]
    _ = α⁻¹ • (matJ N * (matG α β P * (matG α β P)⁻¹)) := by rw [Matrix.mul_assoc]
    _ = α⁻¹ • matJ N := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

theorem inv_matG_mul_matJ {N : ℕ} {α β : ℝ} (hα : α ≠ 0) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hP1 : P *ᵥ (fun _ ↦ 1) = 0) (hG : IsUnit (matG α β P)) :
    (matG α β P)⁻¹ * matJ N = α⁻¹ • matJ N := by
  have h := congrArg Matrix.transpose (matJ_mul_inv_matG hα hP hP1 hG)
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, transpose_matJ,
    (isHermitian_matG α β hP).inv.isSymm] at h

/-- Averaging projection identity `J B = α⁻¹ J`. -/
theorem matJ_mul_matB {N : ℕ} {α β ρ : ℝ} (hα : α ≠ 0) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hP1 : P *ᵥ (fun _ ↦ 1) = 0) (hG : IsUnit (matG α β P)) :
    matJ N * matB α β ρ P = α⁻¹ • matJ N := by
  rw [matB_def, Matrix.mul_sub, Matrix.mul_smul, matJ_mul_eq_zero hP hP1, smul_zero, sub_zero,
    matJ_mul_inv_matG hα hP hP1 hG]

/-- Averaging projection identity `B J = α⁻¹ J`. -/
theorem matB_mul_matJ {N : ℕ} {α β ρ : ℝ} (hα : α ≠ 0) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hP1 : P *ᵥ (fun _ ↦ 1) = 0) (hG : IsUnit (matG α β P)) :
    matB α β ρ P * matJ N = α⁻¹ • matJ N := by
  rw [matB_def, Matrix.sub_mul, Matrix.smul_mul, mul_matJ_eq_zero hP hP1, smul_zero, sub_zero,
    inv_matG_mul_matJ hα hP hP1 hG]

theorem commute_matJ_matB {N : ℕ} {α β ρ : ℝ} (hα : α ≠ 0) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hP1 : P *ᵥ (fun _ ↦ 1) = 0) (hG : IsUnit (matG α β P)) :
    Commute (matJ N) (matB α β ρ P) := by
  rw [Commute, SemiconjBy, matJ_mul_matB hα hP hP1 hG, matB_mul_matJ hα hP hP1 hG]

/-- Bound `‖(J B ⊗ I_d) x‖^2 ≤ α⁻¹ * ‖x‖_B^2` when `α⁻¹ ≤ λ_min(B)`. -/
theorem norm_sq_kronIdMap_matJ_matB_le {N d : ℕ} [NeZero N] {α β ρ : ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hα : 0 < α) (hP : P.IsHermitian)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 0) (hG : IsUnit (matG α β P))
    (hBmin : α⁻¹ ≤ (isHermitian_matB α β ρ hP).minEigenvalue) (x : AgentVec N d) :
    ‖Matrix.kronIdMap (matJ N) (Matrix.kronIdMap (matB α β ρ P) x)‖ ^ 2 ≤
      α⁻¹ * wNorm (matB α β ρ P) x := by
  rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, matJ_mul_matB hα.ne' hP hP1 hG,
    Matrix.kronIdMap_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hα.le), mul_pow]
  have hJ : ‖Matrix.kronIdMap (matJ N) x‖ ^ 2 ≤ ‖x‖ ^ 2 := norm_sq_kronIdMap_matJ_le x
  have hB : α⁻¹ * ‖x‖ ^ 2 ≤ wNorm (matB α β ρ P) x :=
    (mul_le_mul_of_nonneg_right hBmin (sq_nonneg _)).trans
      (minEigenvalue_mul_norm_sq_le_wNorm (isHermitian_matB α β ρ hP) x)
  calc (α⁻¹) ^ 2 * ‖Matrix.kronIdMap (matJ N) x‖ ^ 2
      ≤ (α⁻¹) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
    _ = α⁻¹ * (α⁻¹ * ‖x‖ ^ 2) := by ring
    _ ≤ α⁻¹ * wNorm (matB α β ρ P) x := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hα.le)

theorem matB_add_smul_eq_inv_matG {N : ℕ} (α β ρ : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    matB α β ρ P + ρ • P = (matG α β P)⁻¹ := by
  rw [matB_def, sub_add_cancel]

private lemma conj_inv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) (d : Fin N → ℝ)
    (hd : ∀ i, d i ≠ 0) :
    ((U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d * star (U : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        star (U : Matrix (Fin N) (Fin N) ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  have hdiag : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hd i))).trans
      Matrix.diagonal_one
  have hsu : star (U : Matrix (Fin N) (Fin N) ℝ) * (U : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hus : (U : Matrix (Fin N) (Fin N) ℝ) * star (U : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  calc ((U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
          star (U : Matrix (Fin N) (Fin N) ℝ)) *
        ((U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d *
          star (U : Matrix (Fin N) (Fin N) ℝ))
      = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
          (star (U : Matrix (Fin N) (Fin N) ℝ) * (U : Matrix (Fin N) (Fin N) ℝ)) *
          Matrix.diagonal d * star (U : Matrix (Fin N) (Fin N) ℝ) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin N) (Fin N) ℝ) * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) *
          star (U : Matrix (Fin N) (Fin N) ℝ) := by
        simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hus]

private lemma smul_one_eq_conj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) (c : ℝ) :
    c • (1 : Matrix (Fin N) (Fin N) ℝ) =
      (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun _ ↦ c) *
        star (U : Matrix (Fin N) (Fin N) ℝ) := by
  have hus : (U : Matrix (Fin N) (Fin N) ℝ) * star (U : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  calc c • (1 : Matrix (Fin N) (Fin N) ℝ)
      = (U : Matrix (Fin N) (Fin N) ℝ) * (c • (1 : Matrix (Fin N) (Fin N) ℝ)) *
          star (U : Matrix (Fin N) (Fin N) ℝ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
    _ = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun _ ↦ c) *
          star (U : Matrix (Fin N) (Fin N) ℝ) := by
        simp [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Pi.smul_def]

theorem matG_spectral {N : ℕ} (α β : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) :
    matG α β P = (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal (fun i ↦ α - β * hP.eigenvalues i) *
      star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
  calc matG α β P
      = α • 1 - β • P := rfl
    _ = ((hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun _ ↦ α) *
            star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) -
          β • ((hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hP.eigenvalues *
            star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) := by
          rw [smul_one_eq_conj hP.eigenvectorUnitary α, ← isHermitian_spectral_form hP]
    _ = (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun i ↦ α - β * hP.eigenvalues i) *
          star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
            ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
          rfl

/-- Positive definiteness of `matG α β P` under `0 ≤ β` and `β * λ_1(P) < α`. -/
theorem posDef_matG {N : ℕ} [NeZero N] {α β : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hβ : 0 ≤ β)
    (hbound : β * Matrix.largestEigenvalue hP < α) : (matG α β P).PosDef := by
  rw [matG_spectral α β hP]
  refine posDef_eigenvectorUnitary_conj hP fun i ↦ ?_
  have hle : hP.eigenvalues i ≤ Matrix.largestEigenvalue hP := by
    rw [largestEigenvalue_eq_maxEigenvalue]
    exact hP.eigenvalues_le_maxEigenvalue i
  linarith [mul_le_mul_of_nonneg_left hle hβ]

/-- Positive definiteness of `(matG α β P)⁻¹` under `0 ≤ β` and `β * λ_1(P) < α`. -/
theorem posDef_inv_matG {N : ℕ} [NeZero N] {α β : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hβ : 0 ≤ β)
    (hbound : β * Matrix.largestEigenvalue hP < α) : (matG α β P)⁻¹.PosDef :=
  (posDef_matG hP hβ hbound).inv

/-- Right inverse identity `G * G⁻¹ = 1` when `matG α β P` is positive definite. -/
theorem matG_mul_inv_matG {N : ℕ} {α β : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hG : (matG α β P).PosDef) : matG α β P * (matG α β P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)

/-- Left inverse identity `G⁻¹ * G = 1` when `matG α β P` is positive definite. -/
theorem inv_matG_mul_matG {N : ℕ} {α β : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hG : (matG α β P).PosDef) : (matG α β P)⁻¹ * matG α β P = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)

theorem inv_inv_matG_of_posDef {N : ℕ} {α β : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hG : (matG α β P).PosDef) : ((matG α β P)⁻¹)⁻¹ = matG α β P :=
  Matrix.inv_eq_left_inv (matG_mul_inv_matG hG)

/-- Spectral diagonalization of `matB α β ρ P` in the eigenbasis of `P`. -/
theorem matB_spectral {N : ℕ} (α β ρ : ℝ) {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hden : ∀ i, α - β * hP.eigenvalues i ≠ 0) :
    matB α β ρ P = (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal (fun i ↦ (α - β * hP.eigenvalues i)⁻¹ - ρ * hP.eigenvalues i) *
      star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
  calc matB α β ρ P
      = (matG α β P)⁻¹ - ρ • P := rfl
    _ = ((hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
            Matrix.diagonal (fun i ↦ (α - β * hP.eigenvalues i)⁻¹) *
            star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) -
          ρ • ((hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hP.eigenvalues *
            star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) := by
          rw [matG_spectral α β hP, conj_inv hP.eigenvectorUnitary _ hden,
            ← isHermitian_spectral_form hP]
    _ = (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun i ↦ (α - β * hP.eigenvalues i)⁻¹ - ρ * hP.eigenvalues i) *
          star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
            ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
          rfl

theorem posDef_matB_of_eigenvalues_pos {N : ℕ} {α β ρ : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hden : ∀ i, α - β * hP.eigenvalues i ≠ 0)
    (hpos : ∀ i, 0 < (α - β * hP.eigenvalues i)⁻¹ - ρ * hP.eigenvalues i) :
    (matB α β ρ P).PosDef := by
  rw [matB_spectral α β ρ hP hden]
  exact posDef_eigenvectorUnitary_conj hP hpos

private lemma matB_half_eigen_sandwich {α ρ t : ℝ} (hα : 0 < α) (hρ : ρ ≤ (2 * α)⁻¹)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    α⁻¹ ≤ (α - (α / 2) * t)⁻¹ - ρ * t ∧ (α - (α / 2) * t)⁻¹ - ρ * t ≤ 2 / α - ρ := by
  have h2t_lo : 1 ≤ 2 - t := by linarith
  have h2t_hi : 2 - t ≤ 2 := by linarith
  have hden_pos : 0 < α * (2 - t) := by positivity
  have hdiff_id : (α - (α / 2) * t)⁻¹ - ρ * t - α⁻¹ = t * ((α * (2 - t))⁻¹ - ρ) := by
    have hαne : α ≠ 0 := hα.ne'
    have h2tne : 2 - t ≠ 0 := (by linarith : (0 : ℝ) < 2 - t).ne'
    have hsubne : α - α / 2 * t ≠ 0 := by nlinarith
    field_simp
    ring
  have hup_id : (2 / α - ρ) - ((α - (α / 2) * t)⁻¹ - ρ * t) =
      (1 - t) * (2 / (α * (2 - t)) - ρ) := by
    have hαne : α ≠ 0 := hα.ne'
    have h2tne : 2 - t ≠ 0 := (by linarith : (0 : ℝ) < 2 - t).ne'
    have hsubne : α - α / 2 * t ≠ 0 := by nlinarith
    field_simp
    ring
  have h1 : (2 * α)⁻¹ ≤ (α * (2 - t))⁻¹ :=
    inv_anti₀ hden_pos (mul_comm 2 α ▸ mul_le_mul_of_nonneg_left h2t_hi hα.le)
  have h2 : (2 * α)⁻¹ ≤ 2 / (α * (2 - t)) := by
    have hα1 : α⁻¹ ≤ 2 / (α * (2 - t)) := by
      rw [le_div_iff₀ hden_pos]
      have hmul : α⁻¹ * (α * (2 - t)) = 2 - t := by field_simp [hα.ne']
      linarith
    have h2α : (2 * α)⁻¹ ≤ α⁻¹ := inv_anti₀ hα (by linarith)
    exact h2α.trans hα1
  constructor <;> [linarith [mul_nonneg ht0 (sub_nonneg.mpr (hρ.trans h1))];
    linarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (hρ.trans h2))]]

private lemma eigenvectorBasis_dotProduct_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (i : Fin N) :
    (⇑(hM.eigenvectorBasis i)) ⬝ᵥ (⇑(hM.eigenvectorBasis i)) = 1 := by
  have h := hM.eigenvectorBasis.orthonormal.1 i
  have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h2
  simpa [dotProduct, sq] using h2

/-- Positive definiteness of `matB α (α / 2) ρ P` when `λ_1(P) = 1`, `0 < α`, and
`ρ ≤ (2 * α)⁻¹`. -/
theorem posDef_matB_half {N : ℕ} [NeZero N] {α ρ : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hα : 0 < α) (hρ : ρ ≤ (2 * α)⁻¹) :
    (matB α (α / 2) ρ P).PosDef := by
  refine posDef_matB_of_eigenvalues_pos hP.isHermitian (fun i ↦ ?_) (fun i ↦ ?_)
  · have hle : hP.isHermitian.eigenvalues i ≤ 1 := by
      rw [← hmax, largestEigenvalue_eq_maxEigenvalue]
      exact hP.isHermitian.eigenvalues_le_maxEigenvalue i
    nlinarith [hP.eigenvalues_nonneg i]
  · have hle : hP.isHermitian.eigenvalues i ≤ 1 := by
      rw [← hmax, largestEigenvalue_eq_maxEigenvalue]
      exact hP.isHermitian.eigenvalues_le_maxEigenvalue i
    exact (inv_pos.mpr hα).trans_le
      (matB_half_eigen_sandwich hα hρ (hP.eigenvalues_nonneg i) hle).1

/-- Exact minimum eigenvalue `λ_min(B) = α⁻¹` for `β = α / 2`, `λ_1(P) = 1`, and
`ρ ≤ (2 * α)⁻¹`. -/
theorem minEigenvalue_matB_half {N : ℕ} [NeZero N] {α ρ : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hP1 : P *ᵥ (fun _ ↦ 1) = 0)
    (hmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hα : 0 < α) (hρ : ρ ≤ (2 * α)⁻¹)
    (hB : (matB α (α / 2) ρ P).PosDef := posDef_matB_half hP hmax hα hρ) :
    hB.isHermitian.minEigenvalue = α⁻¹ := by
  have hPh := hP.isHermitian
  have hden : ∀ i, α - (α / 2) * hPh.eigenvalues i ≠ 0 := fun i ↦ by
    have hle : hPh.eigenvalues i ≤ 1 := by
      rw [← hmax, largestEigenvalue_eq_maxEigenvalue]
      exact hPh.eigenvalues_le_maxEigenvalue i
    nlinarith [hP.eigenvalues_nonneg i]
  have hdiff_psd : (matB α (α / 2) ρ P - α⁻¹ • 1).PosSemidef := by
    rw [matB_spectral α (α / 2) ρ hPh hden, smul_one_eq_conj hPh.eigenvectorUnitary α⁻¹,
      ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    refine posSemidef_eigenvectorUnitary_conj hPh fun i ↦ ?_
    have hle : hPh.eigenvalues i ≤ 1 := by
      rw [← hmax, largestEigenvalue_eq_maxEigenvalue]
      exact hPh.eigenvalues_le_maxEigenvalue i
    exact sub_nonneg.mpr (matB_half_eigen_sandwich hα hρ (hP.eigenvalues_nonneg i) hle).1
  obtain ⟨i₀, hi₀⟩ := hB.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  let v₀ : Fin N → ℝ := ⇑(hB.isHermitian.eigenvectorBasis i₀)
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := eigenvectorBasis_dotProduct_self hB.isHermitian i₀
  have hv₀_eig : v₀ ⬝ᵥ (matB α (α / 2) ρ P *ᵥ v₀) = hB.isHermitian.minEigenvalue := by
    rw [hB.isHermitian.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv₀_norm,
      mul_one, hi₀]
  have hge : α⁻¹ ≤ hB.isHermitian.minEigenvalue := by
    have hdot := hdiff_psd.dotProduct_mulVec_nonneg v₀
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv₀_eig, hv₀_norm, mul_one,
      sub_nonneg] at hdot
    exact hdot
  let r : Fin N → ℝ := Matrix.consensusUnitVec (Fin N)
  have hr_norm : r ⬝ᵥ r = 1 := Matrix.consensusUnitVec_dotProduct_self
  have hPr : P *ᵥ r = 0 := by
    simpa [r, Matrix.consensusUnitVec_def, Matrix.mulVec_smul] using
      congrArg ((Real.sqrt (Fintype.card (Fin N)))⁻¹ • ·) hP1
  have hGr : matG α (α / 2) P *ᵥ r = α • r := by
    rw [matG_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPr,
      smul_zero, sub_zero]
  have hGpd : (matG α (α / 2) P).PosDef := posDef_matG hPh (by positivity)
    (by rw [hmax]; linarith)
  have hGinvr : (matG α (α / 2) P)⁻¹ *ᵥ r = α⁻¹ • r := by
    calc (matG α (α / 2) P)⁻¹ *ᵥ r
        = α⁻¹ • ((matG α (α / 2) P)⁻¹ *ᵥ (α • r)) := by
          rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      _ = α⁻¹ • ((matG α (α / 2) P)⁻¹ *ᵥ (matG α (α / 2) P *ᵥ r)) := by rw [hGr]
      _ = α⁻¹ • r := by rw [Matrix.mulVec_mulVec, inv_matG_mul_matG hGpd, Matrix.one_mulVec]
  have hBr : matB α (α / 2) ρ P *ᵥ r = α⁻¹ • r := by
    rw [matB_def, Matrix.sub_mulVec, hGinvr, Matrix.smul_mulVec, hPr, smul_zero, sub_zero]
  have hle : hB.isHermitian.minEigenvalue ≤ α⁻¹ := by
    have hlow := hB.isHermitian.minEigenvalue_mul_dotProduct_le r
    rw [hBr, dotProduct_smul, smul_eq_mul, hr_norm, mul_one, mul_one] at hlow
    exact hlow
  exact le_antisymm hle hge

/-- Exact maximum eigenvalue `λ_max(B) = 2 / α - ρ` for `β = α / 2`, `λ_1(P) = 1`, and
`ρ ≤ (2 * α)⁻¹`. -/
theorem maxEigenvalue_matB_half {N : ℕ} [NeZero N] {α ρ : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hα : 0 < α) (hρ : ρ ≤ (2 * α)⁻¹)
    (hB : (matB α (α / 2) ρ P).PosDef := posDef_matB_half hP hmax hα hρ) :
    hB.isHermitian.maxEigenvalue = 2 / α - ρ := by
  have hPh := hP.isHermitian
  have hden : ∀ i, α - (α / 2) * hPh.eigenvalues i ≠ 0 := fun i ↦ by
    have hle : hPh.eigenvalues i ≤ 1 := by
      rw [← hmax, largestEigenvalue_eq_maxEigenvalue]
      exact hPh.eigenvalues_le_maxEigenvalue i
    nlinarith [hP.eigenvalues_nonneg i]
  have hdiff_psd : ((2 / α - ρ) • 1 - matB α (α / 2) ρ P).PosSemidef := by
    rw [matB_spectral α (α / 2) ρ hPh hden,
      smul_one_eq_conj hPh.eigenvectorUnitary (2 / α - ρ),
      ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    refine posSemidef_eigenvectorUnitary_conj hPh fun i ↦ ?_
    have hle : hPh.eigenvalues i ≤ 1 := by
      rw [← hmax, largestEigenvalue_eq_maxEigenvalue]
      exact hPh.eigenvalues_le_maxEigenvalue i
    exact sub_nonneg.mpr (matB_half_eigen_sandwich hα hρ (hP.eigenvalues_nonneg i) hle).2
  obtain ⟨i₀, hi₀⟩ := hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v₀ : Fin N → ℝ := ⇑(hB.isHermitian.eigenvectorBasis i₀)
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := eigenvectorBasis_dotProduct_self hB.isHermitian i₀
  have hv₀_eig : v₀ ⬝ᵥ (matB α (α / 2) ρ P *ᵥ v₀) = hB.isHermitian.maxEigenvalue := by
    rw [hB.isHermitian.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv₀_norm,
      mul_one, hi₀]
  have hle : hB.isHermitian.maxEigenvalue ≤ 2 / α - ρ := by
    have hdot := hdiff_psd.dotProduct_mulVec_nonneg v₀
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv₀_eig, hv₀_norm, mul_one,
      sub_nonneg] at hdot
    exact hdot
  obtain ⟨j₀, hj₀⟩ := hPh.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : Fin N → ℝ := ⇑(hPh.eigenvectorBasis j₀)
  have hu_norm : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hPh j₀
  have hu_eig : hPh.eigenvalues j₀ = 1 := by
    rw [hj₀, ← largestEigenvalue_eq_maxEigenvalue, hmax]
  have hPu : P *ᵥ u = u := by
    rw [hPh.mulVec_eigenvectorBasis j₀, hu_eig, one_smul]
  have hGu : matG α (α / 2) P *ᵥ u = (α / 2) • u := by
    rw [matG_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPu,
      ← sub_smul]
    congr 1; ring
  have hGpd : (matG α (α / 2) P).PosDef := posDef_matG hPh (by positivity)
    (by rw [hmax]; linarith)
  have hGinvu : (matG α (α / 2) P)⁻¹ *ᵥ u = (2 / α) • u := by
    have h2 : (α / 2)⁻¹ = 2 / α := by field_simp
    calc (matG α (α / 2) P)⁻¹ *ᵥ u
        = (α / 2)⁻¹ • ((matG α (α / 2) P)⁻¹ *ᵥ ((α / 2) • u)) := by
          rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      _ = (α / 2)⁻¹ • ((matG α (α / 2) P)⁻¹ *ᵥ (matG α (α / 2) P *ᵥ u)) := by rw [hGu]
      _ = (2 / α) • u := by rw [Matrix.mulVec_mulVec, inv_matG_mul_matG hGpd, Matrix.one_mulVec, h2]
  have hBu : matB α (α / 2) ρ P *ᵥ u = (2 / α - ρ) • u := by
    rw [matB_def, Matrix.sub_mulVec, hGinvu, Matrix.smul_mulVec, hPu, ← sub_smul]
  have hge : 2 / α - ρ ≤ hB.isHermitian.maxEigenvalue := by
    have hup := hB.isHermitian.dotProduct_le_maxEigenvalue_mul u
    rw [hBu, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, mul_one] at hup
    exact hup
  exact le_antisymm hle hge

/-- Largest eigenvalue `λ_1(B) = 2 / α - ρ` for `β = α / 2`, `λ_1(P) = 1`, and `ρ ≤ (2 * α)⁻¹`. -/
theorem largestEigenvalue_matB_half {N : ℕ} [NeZero N] {α ρ : ℝ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hα : 0 < α) (hρ : ρ ≤ (2 * α)⁻¹)
    (hB : (matB α (α / 2) ρ P).PosDef := posDef_matB_half hP hmax hα hρ) :
    Matrix.largestEigenvalue hB.isHermitian = 2 / α - ρ := by
  rw [largestEigenvalue_eq_maxEigenvalue]
  exact maxEigenvalue_matB_half hP hmax hα hρ hB

end MatrixOperators

/-! ### 2. Moore–Penrose Pseudoinverse and Augmented Lagrangian -/

section MoorePenroseAndAugLag

/-- For a consensus matrix `P`, `P.pinv * P` equals the centering projector `Π = I - J`. -/
theorem pinv_mul_self_eq_consensusProjMatrix {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) :
    P.pinv * P = Matrix.consensusProjMatrix (Fin N) := by
  let Q : Matrix (Fin N) (Fin N) ℝ := P.pinv * P
  have hMP := Matrix.isMoorePenroseInverse_pinv P
  have hQJ : Q * matJ N = 0 := by
    have hPQ : P * matJ N = 0 := mul_matJ_eq_zero hP.isHermitian hP.mulVec_one
    change (P.pinv * P) * matJ N = 0
    rw [Matrix.mul_assoc, hPQ, Matrix.mul_zero]
  have hJQ : matJ N * Q = 0 := by
    have hQH : Qᴴ = Q := hMP.isHermitian_mul_right.eq
    have hQJT := congrArg Matrix.conjTranspose hQJ
    rw [Matrix.conjTranspose_mul, hQH, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_matJ,
      Matrix.conjTranspose_zero] at hQJT
    exact hQJT
  have h1Q : ∀ y : Fin N → ℝ, (1 - Q) *ᵥ y = matJ N *ᵥ y := fun y ↦ by
    have hP_rem : P *ᵥ ((1 - Q) *ᵥ y) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one]
      change (P - P * (P.pinv * P)) *ᵥ y = 0
      rw [← Matrix.mul_assoc, hMP.isInnerInverse.mul_mul_eq_self, sub_self, Matrix.zero_mulVec]
    have hconst : ∀ i j, ((1 - Q) *ᵥ y) i = ((1 - Q) *ᵥ y) j :=
      (hP.mulVec_eq_zero_iff _).mp hP_rem
    have hJ_fix : matJ N *ᵥ ((1 - Q) *ᵥ y) = (1 - Q) *ᵥ y := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · ext i; exact Fin.elim0 i
      · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
        ext i
        have hLHS : (matJ N *ᵥ ((1 - Q) *ᵥ y)) i =
            ∑ j : Fin N, (N : ℝ)⁻¹ * ((1 - Q) *ᵥ y) j := by
          simp [Matrix.mulVec, dotProduct, matJ_apply]
        rw [hLHS]
        have hsum : ∑ j, (N : ℝ)⁻¹ * ((1 - Q) *ᵥ y) j =
            ∑ _j : Fin N, (N : ℝ)⁻¹ * ((1 - Q) *ᵥ y) i :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hconst j i]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    have hJ_calc : matJ N *ᵥ ((1 - Q) *ᵥ y) = matJ N *ᵥ y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hJQ, sub_zero]
    rw [← hJ_fix, hJ_calc]
  have hsub : 1 - Q = matJ N := by
    ext i j
    have hcol := congrFun (h1Q (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using hcol
  rw [← one_sub_matJ_eq_consensusProjMatrix, ← hsub]
  abel

/-- For a consensus matrix `P`, `P * P.pinv` equals the centering projector `Π = I - J`. -/
theorem self_mul_pinv_eq_consensusProjMatrix {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) :
    P * P.pinv = Matrix.consensusProjMatrix (Fin N) := by
  have h1 := pinv_mul_self_eq_consensusProjMatrix hP
  have hPpinvH : P.pinvᴴ = P.pinv := by
    rw [← Matrix.pinv_conjTranspose, hP.isHermitian.eq]
  have h2 := congrArg Matrix.conjTranspose h1
  rwa [Matrix.conjTranspose_mul, hP.isHermitian.eq, hPpinvH,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_consensusProjMatrix] at h2

/-- Pseudoinverse projection identity `(L^{1/2})† L^{1/2} = Π = I - J` on matrix level. -/
theorem pinv_sqrt_mul_sqrt {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) :
    (CFC.sqrt P).pinv * CFC.sqrt P = Matrix.consensusProjMatrix (Fin N) :=
  pinv_mul_self_eq_consensusProjMatrix hP.sqrt

/-- Pseudoinverse projection identity `L^{1/2} (L^{1/2})† = Π = I - J` on matrix level. -/
theorem sqrt_mul_pinv_sqrt {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) :
    CFC.sqrt P * (CFC.sqrt P).pinv = Matrix.consensusProjMatrix (Fin N) :=
  self_mul_pinv_eq_consensusProjMatrix hP.sqrt

/-- The image of `L^{1/2} = (CFC.sqrt P) ⊗ I_d` lies in the orthogonal complement `S^⊥`. -/
theorem kronIdMap_sqrt_mem_consensusOrth {N d : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (x : AgentVec N d) :
    Matrix.kronIdMap (CFC.sqrt P) x ∈ consensusOrth N d := by
  rw [mem_consensusOrth_iff_forall_inner_replicateVec_eq_zero]
  intro z
  rw [Matrix.inner_kronIdMap_right, hP.sqrt.isSymm]
  have h0 : Matrix.kronIdMap (CFC.sqrt P) (replicateVec z) = 0 :=
    (hP.kronIdMap_sqrt_eq_zero_iff (replicateVec z)).mpr (replicateVec_mem_consensusSubspace z)
  rw [h0, inner_zero_left]

theorem kronIdMap_consensusProjMatrix_eq_self_of_mem_consensusOrth {N d : ℕ}
    {x : AgentVec N d} (hx : x ∈ consensusOrth N d) :
    Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) x = x := by
  rw [← one_sub_matJ_eq_consensusProjMatrix, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
    LinearMap.sub_apply, LinearMap.id_apply]
  have hJx : Matrix.kronIdMap (matJ N) x = 0 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    rw [kronIdMap_matJ_apply, mem_consensusOrth_iff.mp hx, smul_zero, PiLp.zero_apply]
  rw [hJx, sub_zero]

theorem kronIdMap_sqrt_mul_pinv_eq_self_of_mem_consensusOrth {N d : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) {x : AgentVec N d}
    (hx : x ∈ consensusOrth N d) :
    Matrix.kronIdMap (CFC.sqrt P) (Matrix.kronIdMap (CFC.sqrt P).pinv x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, sqrt_mul_pinv_sqrt hP]
  exact kronIdMap_consensusProjMatrix_eq_self_of_mem_consensusOrth hx

theorem kronIdMap_pinv_mul_sqrt_eq_self_of_mem_consensusOrth {N d : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) {x : AgentVec N d}
    (hx : x ∈ consensusOrth N d) :
    Matrix.kronIdMap (CFC.sqrt P).pinv (Matrix.kronIdMap (CFC.sqrt P) x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, pinv_sqrt_mul_sqrt hP]
  exact kronIdMap_consensusProjMatrix_eq_self_of_mem_consensusOrth hx

/-- Augmented Lagrangian `AL(x, d) = f̃(x) + ⟨x, ρ L d⟩ + (ρ / 2) ‖x‖_L^2`. -/
noncomputable def augLag {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ) (x dvar : AgentVec N d) : ℝ :=
  stackedObj f x + ⟪x, ρ • Matrix.kronIdMap P dvar⟫_ℝ + (ρ / 2) * wNorm P x

theorem augLag_def {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ) (x dvar : AgentVec N d) :
    augLag f P ρ x dvar =
      stackedObj f x + ⟪x, ρ • Matrix.kronIdMap P dvar⟫_ℝ + (ρ / 2) * wNorm P x := rfl

/-- Under `v = ρ L^{1/2} d`, `augLag f P ρ x d = f̃(x) + ⟨v, L^{1/2} x⟩ + (ρ / 2) ‖x‖_L^2`. -/
theorem augLag_eq_sqrt {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.PosSemidef) (ρ : ℝ) (x dvar : AgentVec N d) :
    augLag f P ρ x dvar =
      stackedObj f x + ⟪ρ • Matrix.kronIdMap (CFC.sqrt P) dvar,
        Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ + (ρ / 2) * wNorm P x := by
  have hS := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
  have hinner : ⟪ρ • Matrix.kronIdMap (CFC.sqrt P) dvar, Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ =
      ⟪x, ρ • Matrix.kronIdMap P dvar⟫_ℝ := by
    calc ⟪ρ • Matrix.kronIdMap (CFC.sqrt P) dvar, Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ
        = ρ * ⟪Matrix.kronIdMap (CFC.sqrt P) dvar, Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ := by
          rw [inner_smul_left, conj_trivial]
      _ = ρ * ⟪Matrix.kronIdMap (CFC.sqrt P) (Matrix.kronIdMap (CFC.sqrt P) dvar), x⟫_ℝ := by
          rw [Matrix.inner_kronIdMap_right, hS.isSymm]
      _ = ρ * ⟪Matrix.kronIdMap P dvar, x⟫_ℝ := by
          rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
            CFC.sqrt_mul_sqrt_self P hP.nonneg]
      _ = ⟪x, ρ • Matrix.kronIdMap P dvar⟫_ℝ := by
          rw [real_inner_comm, inner_smul_right]
  rw [augLag_def, hinner]

end MoorePenroseAndAugLag

/-! ### 3. Primal-Dual Framework, RPP Iteration, Privacy Noise, and Distributed Form -/

section PrimalDualAndRPP

/-- Quadratic primal subproblem minimized at step `k` in the primal-dual update. -/
noncomputable def primalSubproblem {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Bmat : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (xk vk x : AgentVec N d) : ℝ :=
  stackedObj f xk + ⟪stackedGrad g xk, x - xk⟫_ℝ +
    ⟪vk, Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ + (ρ / 2) * wNorm P x + (1 / 2) * wNorm Bmat (x - xk)

theorem primalSubproblem_def {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Bmat : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (xk vk x : AgentVec N d) :
    primalSubproblem f g P Bmat ρ xk vk x =
      stackedObj f xk + ⟪stackedGrad g xk, x - xk⟫_ℝ +
        ⟪vk, Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ + (ρ / 2) * wNorm P x +
        (1 / 2) * wNorm Bmat (x - xk) := rfl

private theorem wNorm_shift_diff {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (x xStar x₀ : AgentVec N d) :
    (1 / 2 : ℝ) * wNorm M (x - x₀) - (1 / 2 : ℝ) * wNorm M (xStar - x₀) =
      ⟪Matrix.kronIdMap M (xStar - x₀), x - xStar⟫_ℝ + (1 / 2 : ℝ) * wNorm M (x - xStar) := by
  have hsub : x - x₀ = (xStar - x₀) + (x - xStar) := by abel
  rw [hsub, wNorm_add hM, inner_kronIdMap_comm hM]
  ring

/-- Exact quadratic expansion of `primalSubproblem` around any point `xStar`. -/
theorem primalSubproblem_sub_eq {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hB : Bmat.IsHermitian)
    (ρ : ℝ) (xk vk x xStar : AgentVec N d) :
    primalSubproblem f g P Bmat ρ xk vk x - primalSubproblem f g P Bmat ρ xk vk xStar =
      ⟪stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
          ρ • Matrix.kronIdMap P xStar + Matrix.kronIdMap Bmat (xStar - xk), x - xStar⟫_ℝ +
        (1 / 2) * wNorm (Bmat + ρ • P) (x - xStar) := by
  have hS := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
  have hwP := wNorm_shift_diff hP x xStar 0
  simp only [sub_zero] at hwP
  have hP_scaled : (ρ / 2) * wNorm P x - (ρ / 2) * wNorm P xStar =
      ρ * ⟪Matrix.kronIdMap P xStar, x - xStar⟫_ℝ + (1 / 2) * (ρ * wNorm P (x - xStar)) := by
    have hmul := congrArg (ρ * ·) hwP
    linarith
  have hwB := wNorm_shift_diff hB x xStar xk
  have hg : ⟪stackedGrad g xk, x - xk⟫_ℝ - ⟪stackedGrad g xk, xStar - xk⟫_ℝ =
      ⟪stackedGrad g xk, x - xStar⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hv : ⟪vk, Matrix.kronIdMap (CFC.sqrt P) x⟫_ℝ -
      ⟪vk, Matrix.kronIdMap (CFC.sqrt P) xStar⟫_ℝ =
      ⟪Matrix.kronIdMap (CFC.sqrt P) vk, x - xStar⟫_ℝ := by
    rw [← inner_sub_right, ← map_sub, Matrix.inner_kronIdMap_right, hS.isSymm]
  have hlin : ⟪stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
        ρ • Matrix.kronIdMap P xStar + Matrix.kronIdMap Bmat (xStar - xk), x - xStar⟫_ℝ =
      ⟪stackedGrad g xk, x - xStar⟫_ℝ + ⟪Matrix.kronIdMap (CFC.sqrt P) vk, x - xStar⟫_ℝ +
        ρ * ⟪Matrix.kronIdMap P xStar, x - xStar⟫_ℝ +
        ⟪Matrix.kronIdMap Bmat (xStar - xk), x - xStar⟫_ℝ := by
    simp only [inner_add_left, inner_smul_left, conj_trivial]
  simp only [primalSubproblem_def, wNorm_add_matrix, wNorm_smul_matrix]
  linarith

/-- Fréchet derivative of `primalSubproblem` at any point `x`. -/
theorem hasFDerivAt_primalSubproblem {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hB : Bmat.IsHermitian)
    (ρ : ℝ) (xk vk x : AgentVec N d) :
    HasFDerivAt (primalSubproblem f g P Bmat ρ xk vk)
      (innerSL ℝ (stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
        ρ • Matrix.kronIdMap P x + Matrix.kronIdMap Bmat (x - xk))) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set grad := stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
    ρ • Matrix.kronIdMap P x + Matrix.kronIdMap Bmat (x - xk)
  have heq : (fun h : AgentVec N d ↦
      primalSubproblem f g P Bmat ρ xk vk (x + h) -
        primalSubproblem f g P Bmat ρ xk vk x - innerSL ℝ grad h) =
      fun h ↦ (1 / 2 : ℝ) * wNorm (Bmat + ρ • P) h := by
    ext h
    have hexp := primalSubproblem_sub_eq f g hP hB ρ xk vk (x + h) x
    simp only [add_sub_cancel_left] at hexp
    rw [hexp, innerSL_apply_apply]
    ring
  rw [heq]
  set K := Matrix.kronIdCLM (E := EuclideanSpace ℝ (Fin d)) (Bmat + ρ • P)
  let C : ℝ := (1 / 2) * ‖K‖ + 1
  have hCpos : 0 < C := by positivity
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : AgentVec N d) (div_pos hc hCpos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hle : ‖(1 / 2 : ℝ) * wNorm (Bmat + ρ • P) h‖ ≤ C * ‖h‖ ^ 2 := by
    have hcs : |wNorm (Bmat + ρ • P) h| ≤ ‖K‖ * ‖h‖ ^ 2 := by
      rw [wNorm_def, ← Matrix.kronIdCLM_apply, ← Real.norm_eq_abs]
      calc ‖⟪h, K h⟫_ℝ‖
          ≤ ‖h‖ * ‖K h‖ := norm_inner_le_norm h _
        _ ≤ ‖h‖ * (‖K‖ * ‖h‖) := mul_le_mul_of_nonneg_left (K.le_opNorm h) (norm_nonneg _)
        _ = ‖K‖ * ‖h‖ ^ 2 := by ring
    have hsq : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
    calc ‖(1 / 2 : ℝ) * wNorm (Bmat + ρ • P) h‖
        = (1 / 2 : ℝ) * |wNorm (Bmat + ρ • P) h| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (‖K‖ * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ C * ‖h‖ ^ 2 := by dsimp only [C]; nlinarith
  have hcC : C * ‖h‖ ≤ c := ((lt_div_iff₀ hCpos).mp hh).le.trans' (by rw [mul_comm])
  have hid : ‖id h‖ = ‖h‖ := rfl
  calc ‖(1 / 2 : ℝ) * wNorm (Bmat + ρ • P) h‖
      ≤ C * ‖h‖ ^ 2 := hle
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖id h‖ := by rw [hid]; exact mul_le_mul_of_nonneg_right hcC (norm_nonneg h)

/-- Unique minimizer characterization of `primalSubproblem` via its first-order condition. -/
theorem primalSubproblem_isMinOn_iff_firstOrder_opt {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hB : Bmat.IsHermitian)
    {ρ : ℝ} (hBP : (Bmat + ρ • P).PosDef) (xk vk xNext : AgentVec N d) :
    IsMinOn (primalSubproblem f g P Bmat ρ xk vk) Set.univ xNext ↔
      stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
        ρ • Matrix.kronIdMap P xNext + Matrix.kronIdMap Bmat (xNext - xk) = 0 := by
  set grad : AgentVec N d := stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
    ρ • Matrix.kronIdMap P xNext + Matrix.kronIdMap Bmat (xNext - xk)
  constructor
  · intro hmin
    by_contra hnz
    have hgnz : 0 < ‖grad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
    let C : ℝ := wNorm (Bmat + ρ • P) grad
    have hCnn : 0 ≤ C := wNorm_nonneg hBP.posSemidef grad
    have hCp : 0 < C + 1 := by positivity
    let t : ℝ := ‖grad‖ ^ 2 / (C + 1)
    have ht_pos : 0 < t := div_pos hgnz hCp
    have hge : primalSubproblem f g P Bmat ρ xk vk xNext ≤
        primalSubproblem f g P Bmat ρ xk vk (xNext - t • grad) :=
      hmin (Set.mem_univ (xNext - t • grad))
    have hdiff := primalSubproblem_sub_eq f g hP hB ρ xk vk (xNext - t • grad) xNext
    have hsub : xNext - t • grad - xNext = -(t • grad) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, wNorm_neg,
      wNorm_smul] at hdiff
    have hle : 0 ≤ -(t * ‖grad‖ ^ 2) + (1 / 2) * (t ^ 2 * C) := by linarith
    have hlt : -(t * ‖grad‖ ^ 2) + (1 / 2) * (t ^ 2 * C) < 0 := by
      have hid : -(t * ‖grad‖ ^ 2) + (1 / 2) * (t ^ 2 * C) =
          t * ‖grad‖ ^ 2 * (C / (2 * (C + 1)) - 1) := by
        dsimp only [t]
        field_simp
        ring
      have hfrac : C / (2 * (C + 1)) - 1 < 0 := by
        rw [sub_lt_zero, div_lt_one (by positivity)]
        linarith
      rw [hid]
      exact mul_neg_of_pos_of_neg (mul_pos ht_pos hgnz) hfrac
    linarith
  · intro hzero x _
    have hdiff := primalSubproblem_sub_eq f g hP hB ρ xk vk x xNext
    have hgrad0 : stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
        ρ • Matrix.kronIdMap P xNext + Matrix.kronIdMap Bmat (xNext - xk) = 0 := hzero
    rw [hgrad0, inner_zero_left, zero_add] at hdiff
    have hwn : 0 ≤ (1 / 2 : ℝ) * wNorm (Bmat + ρ • P) (x - xNext) :=
      mul_nonneg (by norm_num) (wNorm_nonneg hBP.posSemidef (x - xNext))
    change primalSubproblem f g P Bmat ρ xk vk xNext ≤ primalSubproblem f g P Bmat ρ xk vk x
    linarith

/-- Uniqueness of the global minimizer of `primalSubproblem` when `B + ρ P` is positive
definite. -/
theorem primalSubproblem_unique_min {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hB : Bmat.IsHermitian)
    {ρ : ℝ} (hBP : (Bmat + ρ • P).PosDef) {xk vk x₁ x₂ : AgentVec N d}
    (h₁ : IsMinOn (primalSubproblem f g P Bmat ρ xk vk) Set.univ x₁)
    (h₂ : IsMinOn (primalSubproblem f g P Bmat ρ xk vk) Set.univ x₂) :
    x₁ = x₂ := by
  have hopt₂ := (primalSubproblem_isMinOn_iff_firstOrder_opt hP hB hBP xk vk x₂).mp h₂
  have hdiff := primalSubproblem_sub_eq f g hP hB ρ xk vk x₁ x₂
  rw [hopt₂, inner_zero_left, zero_add] at hdiff
  have hle : primalSubproblem f g P Bmat ρ xk vk x₁ ≤ primalSubproblem f g P Bmat ρ xk vk x₂ :=
    h₁ (Set.mem_univ x₂)
  have hw_le : wNorm (Bmat + ρ • P) (x₁ - x₂) ≤ 0 := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact WithLp.ofLp_injective 2 <| funext fun i ↦ Fin.elim0 i
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hmin := minEigenvalue_mul_norm_sq_le_wNorm hBP.isHermitian (x₁ - x₂)
    have hpos : 0 < hBP.isHermitian.minEigenvalue := hBP.minEigenvalue_pos
    have hnorm : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖]
    have hnorm0 : ‖x₁ - x₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Equivalence between the primal argmin subproblem and the closed-form update using `matG`. -/
theorem primalSubproblem_isMinOn_iff_eq_sub_kronIdMap_G {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) {α β ρ : ℝ}
    (hG : (matG α β P).PosDef) (xk vk xNext : AgentVec N d) :
    IsMinOn (primalSubproblem f g P (matB α β ρ P) ρ xk vk) Set.univ xNext ↔
      xNext = xk - Matrix.kronIdMap (matG α β P)
        (stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk + ρ • Matrix.kronIdMap P xk) := by
  have hB : (matB α β ρ P).IsHermitian := isHermitian_matB α β ρ hP
  have hBP : (matB α β ρ P + ρ • P).PosDef := by
    rw [matB_add_smul_eq_inv_matG]
    exact hG.inv
  rw [primalSubproblem_isMinOn_iff_firstOrder_opt hP hB hBP]
  let rhs : AgentVec N d :=
    stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk + ρ • Matrix.kronIdMap P xk
  have hgrad_id : stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
      ρ • Matrix.kronIdMap P xNext + Matrix.kronIdMap (matB α β ρ P) (xNext - xk) =
      rhs + Matrix.kronIdMap (matG α β P)⁻¹ (xNext - xk) := by
    have hx : ρ • Matrix.kronIdMap P xNext =
        ρ • Matrix.kronIdMap P xk + ρ • Matrix.kronIdMap P (xNext - xk) := by
      rw [← smul_add, ← map_add]
      congr 2; abel
    have hsum : Matrix.kronIdMap (matB α β ρ P) (xNext - xk) +
        ρ • Matrix.kronIdMap P (xNext - xk) =
        Matrix.kronIdMap (matG α β P)⁻¹ (xNext - xk) := by
      rw [← LinearMap.smul_apply, ← Matrix.kronIdMap_smul, ← LinearMap.add_apply,
        ← Matrix.kronIdMap_add, matB_add_smul_eq_inv_matG]
    rw [hx]
    calc stackedGrad g xk + Matrix.kronIdMap (CFC.sqrt P) vk +
          (ρ • Matrix.kronIdMap P xk + ρ • Matrix.kronIdMap P (xNext - xk)) +
          Matrix.kronIdMap (matB α β ρ P) (xNext - xk)
        = rhs + (Matrix.kronIdMap (matB α β ρ P) (xNext - xk) +
            ρ • Matrix.kronIdMap P (xNext - xk)) := by dsimp only [rhs]; abel
      _ = rhs + Matrix.kronIdMap (matG α β P)⁻¹ (xNext - xk) := by rw [hsum]
  rw [hgrad_id]
  constructor
  · intro h
    have hinv : Matrix.kronIdMap (matG α β P)⁻¹ (xNext - xk) = -rhs := eq_neg_of_add_eq_zero_right h
    have hmul := congrArg (Matrix.kronIdMap (matG α β P)) hinv
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, matG_mul_inv_matG hG, Matrix.kronIdMap_id,
      LinearMap.id_apply, map_neg] at hmul
    exact sub_eq_iff_eq_add'.mp hmul |>.trans (by abel)
  · intro hx
    have hsub : xNext - xk = -Matrix.kronIdMap (matG α β P) rhs := by
      rw [hx]; abel
    rw [hsub, map_neg, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG,
      Matrix.kronIdMap_id, LinearMap.id_apply, add_neg_cancel]

/-- Primal-dual algorithm framework on `(x, v, v̂)`. -/
structure PrimalDualIter {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Bmat : Matrix (Fin N) (Fin N) ℝ) (ρ η : ℝ)
    (x v vhat : ℕ → AgentVec N d) : Prop where
  primal : ∀ k, IsMinOn (primalSubproblem f g P Bmat ρ (x k) (v k)) Set.univ (x (k + 1))
  dualHat : ∀ k, vhat (k + 1) = vhat k + ρ • Matrix.kronIdMap (CFC.sqrt P) (x (k + 1))
  dual : ∀ k, v (k + 1) = vhat (k + 1) + η • (vhat (k + 1) - vhat k)

theorem PrimalDualIter.firstOrder_opt {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hB : Bmat.IsHermitian)
    {ρ η : ℝ} (hBP : (Bmat + ρ • P).PosDef) {x v vhat : ℕ → AgentVec N d}
    (hPD : PrimalDualIter f g P Bmat ρ η x v vhat) (k : ℕ) :
    stackedGrad g (x k) + Matrix.kronIdMap (CFC.sqrt P) (v k) +
      ρ • Matrix.kronIdMap P (x (k + 1)) + Matrix.kronIdMap Bmat (x (k + 1) - x k) = 0 :=
  (primalSubproblem_isMinOn_iff_firstOrder_opt hP hB hBP (x k) (v k) (x (k + 1))).mp
    (hPD.primal k)

theorem PrimalDualIter.primal_eq_sub_kronIdMap_G {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) {α β ρ η : ℝ}
    (hG : (matG α β P).PosDef) {x v vhat : ℕ → AgentVec N d}
    (hPD : PrimalDualIter f g P (matB α β ρ P) ρ η x v vhat) (k : ℕ) :
    x (k + 1) = x k - Matrix.kronIdMap (matG α β P)
      (stackedGrad g (x k) + Matrix.kronIdMap (CFC.sqrt P) (v k) +
        ρ • Matrix.kronIdMap P (x k)) :=
  (primalSubproblem_isMinOn_iff_eq_sub_kronIdMap_G hP hG (x k) (v k) (x (k + 1))).mp
    (hPD.primal k)

/-- General RPP iteration (perturbed when `e, r` are nonzero, unperturbed when `e = r = 0`). -/
structure RppIter {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Gmat : Matrix (Fin N) (Fin N) ℝ) (ρ η : ℝ)
    (x dvar dhat e r : ℕ → AgentVec N d) : Prop where
  primal : ∀ k, x (k + 1) = x k - Matrix.kronIdMap Gmat
    (stackedGrad g (x k) + r k + ρ • Matrix.kronIdMap P (x k + dvar k + e k))
  dualHat : ∀ k, dhat (k + 1) = dhat k + x (k + 1)
  dual : ∀ k, dvar (k + 1) = dhat (k + 1) + η • (dhat (k + 1) - dhat k)

namespace RppIter

/-- For `k ≥ 1`, `d^{k} + x^{k+1} = d̂^{k+1} + η x^{k}`. -/
theorem dvar_add_x_succ {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Gmat : Matrix (Fin N) (Fin N) ℝ} {ρ η : ℝ}
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P Gmat ρ η x dvar dhat e r) (k : ℕ) :
    dvar (k + 1) + x (k + 2) = dhat (k + 2) + η • x (k + 1) := by
  have hd1 := hRpp.dual k
  have hdh1 := hRpp.dualHat k
  have hdh2 := hRpp.dualHat (k + 1)
  rw [hd1, hdh1, add_sub_cancel_left]
  have heq : dhat (k + 2) = dhat k + x (k + 1) + x (k + 2) := by
    calc dhat (k + 2) = dhat (k + 1 + 1) := rfl
      _ = dhat (k + 1) + x (k + 2) := hdh2
      _ = dhat k + x (k + 1) + x (k + 2) := by rw [hdh1]
  rw [heq]
  abel

/-- First-order optimality identity for `RppIter` at step `k + 1` (`k ≥ 0`), with
`Gmat = matG α β P` positive definite. -/
theorem firstOrder_opt_succ {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} {α β ρ η : ℝ}
    (hG : (matG α β P).PosDef) {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r) (k : ℕ) :
    stackedGrad g (x (k + 1)) + r (k + 1) +
        ρ • Matrix.kronIdMap P (dhat (k + 2) + η • x (k + 1) + e (k + 1)) +
        Matrix.kronIdMap (matB α β ρ P) (x (k + 2) - x (k + 1)) = 0 := by
  have hpr := hRpp.primal (k + 1)
  set rhs := stackedGrad g (x (k + 1)) + r (k + 1) +
    ρ • Matrix.kronIdMap P (x (k + 1) + dvar (k + 1) + e (k + 1))
  have hsub : x (k + 2) - x (k + 1) = -Matrix.kronIdMap (matG α β P) rhs := by
    rw [hpr]; abel
  have hinv : Matrix.kronIdMap (matG α β P)⁻¹ (x (k + 2) - x (k + 1)) = -rhs := by
    rw [hsub, map_neg, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG,
      Matrix.kronIdMap_id, LinearMap.id_apply]
  have hsplit : Matrix.kronIdMap (matG α β P)⁻¹ (x (k + 2) - x (k + 1)) =
      Matrix.kronIdMap (matB α β ρ P) (x (k + 2) - x (k + 1)) +
        ρ • Matrix.kronIdMap P (x (k + 2) - x (k + 1)) := by
    rw [← LinearMap.smul_apply, ← Matrix.kronIdMap_smul, ← LinearMap.add_apply,
      ← Matrix.kronIdMap_add, matB_add_smul_eq_inv_matG]
  have hcomb : ρ • Matrix.kronIdMap P (x (k + 1) + dvar (k + 1) + e (k + 1)) +
      ρ • Matrix.kronIdMap P (x (k + 2) - x (k + 1)) =
      ρ • Matrix.kronIdMap P (dhat (k + 2) + η • x (k + 1) + e (k + 1)) := by
    rw [← smul_add, ← map_add]
    congr 2
    have hd := hRpp.dvar_add_x_succ k
    calc x (k + 1) + dvar (k + 1) + e (k + 1) + (x (k + 2) - x (k + 1))
        = dvar (k + 1) + x (k + 2) + e (k + 1) := by abel
      _ = dhat (k + 2) + η • x (k + 1) + e (k + 1) := by rw [hd]
  have h0 : rhs + Matrix.kronIdMap (matG α β P)⁻¹ (x (k + 2) - x (k + 1)) = 0 := by
    rw [hinv, add_neg_cancel]
  rw [hsplit] at h0
  dsimp only [rhs] at h0
  calc stackedGrad g (x (k + 1)) + r (k + 1) +
        ρ • Matrix.kronIdMap P (dhat (k + 2) + η • x (k + 1) + e (k + 1)) +
        Matrix.kronIdMap (matB α β ρ P) (x (k + 2) - x (k + 1))
      = stackedGrad g (x (k + 1)) + r (k + 1) +
          (ρ • Matrix.kronIdMap P (x (k + 1) + dvar (k + 1) + e (k + 1)) +
            ρ • Matrix.kronIdMap P (x (k + 2) - x (k + 1))) +
          Matrix.kronIdMap (matB α β ρ P) (x (k + 2) - x (k + 1)) := by rw [hcomb]
    _ = stackedGrad g (x (k + 1)) + r (k + 1) +
          ρ • Matrix.kronIdMap P (x (k + 1) + dvar (k + 1) + e (k + 1)) +
          (Matrix.kronIdMap (matB α β ρ P) (x (k + 2) - x (k + 1)) +
            ρ • Matrix.kronIdMap P (x (k + 2) - x (k + 1))) := by abel
    _ = 0 := h0

end RppIter

/-- Forward variable transformation `v^k = ρ L^{1/2} d^k`, `v̂^k = ρ L^{1/2} d̂^k`:
every unperturbed RPP trajectory yields a `PrimalDualIter`. -/
theorem PrimalDualIter.of_unperturbed_rpp {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.PosSemidef) {α β ρ η : ℝ}
    (hG : (matG α β P).PosDef) {x dvar dhat : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat (fun _ ↦ 0) (fun _ ↦ 0)) :
    let v : ℕ → AgentVec N d := fun k ↦ ρ • Matrix.kronIdMap (CFC.sqrt P) (dvar k)
    let vhat : ℕ → AgentVec N d := fun k ↦ ρ • Matrix.kronIdMap (CFC.sqrt P) (dhat k)
    PrimalDualIter f g P (matB α β ρ P) ρ η x v vhat := by
  intro v vhat
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [primalSubproblem_isMinOn_iff_eq_sub_kronIdMap_G hP.isHermitian hG]
    have hpr := hRpp.primal k
    have hv : Matrix.kronIdMap (CFC.sqrt P) (v k) = ρ • Matrix.kronIdMap P (dvar k) := by
      dsimp only [v]
      rw [map_smul, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
        CFC.sqrt_mul_sqrt_self P hP.nonneg]
    simp only [add_zero] at hpr
    rw [hpr, hv]
    congr 2
    rw [map_add, smul_add]
    abel
  · dsimp only [vhat]
    rw [hRpp.dualHat k, map_add, smul_add]
  · dsimp only [v, vhat]
    rw [hRpp.dual k, map_add, map_smul, map_sub, smul_add, smul_sub]
    module

/-- Backward variable transformation: every `PrimalDualIter` initialized in `S^⊥` lifts to an
unperturbed RPP trajectory matching `(x, v, v̂)` via `v^k = ρ L^{1/2} d^k`. -/
theorem unperturbed_rpp_of_primalDualIter {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) {α β ρ η : ℝ}
    (hG : (matG α β P).PosDef) (hρ : ρ ≠ 0) {x v vhat : ℕ → AgentVec N d}
    (hPD : PrimalDualIter f g P (matB α β ρ P) ρ η x v vhat)
    (hv0 : v 0 ∈ consensusOrth N d) (hvhat0 : vhat 0 ∈ consensusOrth N d) :
    ∃ dvar dhat : ℕ → AgentVec N d,
      dvar 0 ∈ consensusOrth N d ∧ dhat 0 ∈ consensusOrth N d ∧
      RppIter g P (matG α β P) ρ η x dvar dhat (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∀ k, ρ • Matrix.kronIdMap (CFC.sqrt P) (dvar k) = v k) ∧
      (∀ k, ρ • Matrix.kronIdMap (CFC.sqrt P) (dhat k) = vhat k) ∧
      (∀ k, Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) (dvar k) =
        ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (v k)) ∧
      (∀ k, Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) (dhat k) =
        ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (vhat k)) := by
  let dhat : ℕ → AgentVec N d := Nat.rec
    (ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (vhat 0))
    (fun k prev ↦ prev + x (k + 1))
  let dvar : ℕ → AgentVec N d := Nat.rec
    (ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (v 0))
    (fun k _ ↦ dhat (k + 1) + η • (dhat (k + 1) - dhat k))
  have hS_pinv_mem : ∀ w : AgentVec N d,
      Matrix.kronIdMap (CFC.sqrt P).pinv w ∈ consensusOrth N d := by
    intro w
    rw [mem_consensusOrth_iff_forall_inner_replicateVec_eq_zero]
    intro z
    rw [Matrix.inner_kronIdMap_right, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.pinv_conjTranspose, hP.sqrt.isHermitian.eq]
    have hpinv_eq : (CFC.sqrt P).pinv = (CFC.sqrt P).pinv * Matrix.consensusProjMatrix (Fin N) := by
      have h1 : (CFC.sqrt P).pinv * CFC.sqrt P * (CFC.sqrt P).pinv = (CFC.sqrt P).pinv :=
        (Matrix.isMoorePenroseInverse_pinv (CFC.sqrt P)).isOuterInverse
      rw [Matrix.mul_assoc, sqrt_mul_pinv_sqrt hP] at h1
      exact h1.symm
    have hproj0 : Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) (replicateVec z) = 0 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact WithLp.ofLp_injective 2 <| funext fun i ↦ Fin.elim0 i
      · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        rw [← one_sub_matJ_eq_consensusProjMatrix, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
          LinearMap.sub_apply, LinearMap.id_apply, kronIdMap_matJ_replicateVec, sub_self]
    have h0 : Matrix.kronIdMap (CFC.sqrt P).pinv (replicateVec z) = 0 := by
      rw [hpinv_eq, Matrix.kronIdMap_mul, LinearMap.comp_apply, hproj0, map_zero]
    rw [h0, inner_zero_left]
  have hdhat0 : dhat 0 ∈ consensusOrth N d := by
    change ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (vhat 0) ∈ consensusOrth N d
    rw [mem_consensusOrth_iff]
    simp only [PiLp.smul_apply, ← Finset.smul_sum,
      mem_consensusOrth_iff.mp (hS_pinv_mem (vhat 0)), smul_zero]
  have hdvar0 : dvar 0 ∈ consensusOrth N d := by
    change ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (v 0) ∈ consensusOrth N d
    rw [mem_consensusOrth_iff]
    simp only [PiLp.smul_apply, ← Finset.smul_sum,
      mem_consensusOrth_iff.mp (hS_pinv_mem (v 0)), smul_zero]
  have hvhat_eq : ∀ k, ρ • Matrix.kronIdMap (CFC.sqrt P) (dhat k) = vhat k := by
    intro k
    induction k with
    | zero =>
      change ρ • Matrix.kronIdMap (CFC.sqrt P)
        (ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (vhat 0)) = vhat 0
      rw [map_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul]
      exact kronIdMap_sqrt_mul_pinv_eq_self_of_mem_consensusOrth hP hvhat0
    | succ k ih =>
      have hstep : dhat (k + 1) = dhat k + x (k + 1) := rfl
      rw [hstep, map_add, smul_add, ih, hPD.dualHat k]
  have hdvar_eq : ∀ k, ρ • Matrix.kronIdMap (CFC.sqrt P) (dvar k) = v k := by
    intro k
    cases k with
    | zero =>
      change ρ • Matrix.kronIdMap (CFC.sqrt P)
        (ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv (v 0)) = v 0
      rw [map_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul]
      exact kronIdMap_sqrt_mul_pinv_eq_self_of_mem_consensusOrth hP hv0
    | succ k =>
      have hstep : dvar (k + 1) = dhat (k + 1) + η • (dhat (k + 1) - dhat k) := rfl
      rw [hstep, map_add, map_smul, map_sub, smul_add, smul_sub]
      have h1 : ρ • (η • Matrix.kronIdMap (CFC.sqrt P) (dhat (k + 1)) -
          η • Matrix.kronIdMap (CFC.sqrt P) (dhat k)) =
          η • (ρ • Matrix.kronIdMap (CFC.sqrt P) (dhat (k + 1)) -
          ρ • Matrix.kronIdMap (CFC.sqrt P) (dhat k)) := by module
      rw [h1, hvhat_eq (k + 1), hvhat_eq k, hPD.dual k]
  have hRpp : RppIter g P (matG α β P) ρ η x dvar dhat (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨fun k ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hpr := hPD.primal_eq_sub_kronIdMap_G hP.isHermitian hG k
    have hvL : Matrix.kronIdMap (CFC.sqrt P) (v k) = ρ • Matrix.kronIdMap P (dvar k) := by
      rw [← hdvar_eq k, map_smul, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
        CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    simp only [add_zero]
    rw [hpr, hvL]
    congr 2
    rw [map_add, smul_add]
    abel
  refine ⟨dvar, dhat, hdvar0, hdhat0, hRpp, hdvar_eq, hvhat_eq, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← pinv_sqrt_mul_sqrt hP, Matrix.kronIdMap_mul, LinearMap.comp_apply, ← hdvar_eq k,
      map_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  · rw [← pinv_sqrt_mul_sqrt hP, Matrix.kronIdMap_mul, LinearMap.comp_apply, ← hvhat_eq k,
      map_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Exact decomposition `d̂^k = ρ⁻¹ (L^{1/2})† v̂^k + J d̂^k` explaining why `d̂^k` may leave
`S^⊥` when `x^{k+1} ∉ S^⊥`, while agreeing with the transformed dual variable modulo `S`. -/
theorem dhat_eq_pinv_add_consensus {N d : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) {ρ : ℝ} (hρ : ρ ≠ 0) (dhat : ℕ → AgentVec N d) (k : ℕ) :
    let vhat : AgentVec N d := ρ • Matrix.kronIdMap (CFC.sqrt P) (dhat k)
    dhat k =
      ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv vhat + Matrix.kronIdMap (matJ N) (dhat k) := by
  intro vhat
  have h1 : ρ⁻¹ • Matrix.kronIdMap (CFC.sqrt P).pinv vhat =
      Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) (dhat k) := by
    dsimp only [vhat]
    rw [map_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul, ← LinearMap.comp_apply,
      ← Matrix.kronIdMap_mul, pinv_sqrt_mul_sqrt hP]
  rw [h1, ← one_sub_matJ_eq_consensusProjMatrix, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
    LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- Diminishing privacy noise bounds bounded by nodewise iterate differences for `k ≥ 1`. -/
structure PrivacyNoiseCond {N d : ℕ} (σe σr : ℝ) (x e r : ℕ → AgentVec N d) : Prop where
  nonneg_e : 0 ≤ σe
  nonneg_r : 0 ≤ σr
  e_bound : ∀ k, 1 ≤ k → ∀ i : Fin N, ‖e k i‖ ^ 2 ≤ σe ^ 2 * ‖x k i - x (k - 1) i‖ ^ 2
  e_diff_bound : ∀ k, 1 ≤ k → ∀ i : Fin N,
    ‖e k i - e (k - 1) i‖ ^ 2 ≤ σe ^ 2 * ‖x k i - x (k - 1) i‖ ^ 2
  r_bound : ∀ k, 1 ≤ k → ∀ i : Fin N, ‖r k i‖ ^ 2 ≤ σr ^ 2 * ‖x k i - x (k - 1) i‖ ^ 2
  r_diff_bound : ∀ k, 1 ≤ k → ∀ i : Fin N,
    ‖r k i - r (k - 1) i‖ ^ 2 ≤ σr ^ 2 * ‖x k i - x (k - 1) i‖ ^ 2

namespace PrivacyNoiseCond

variable {N d : ℕ} {σe σr : ℝ} {x e r : ℕ → AgentVec N d} (hN : PrivacyNoiseCond σe σr x e r)
include hN

theorem norm_sq_e_le {k : ℕ} (hk : 1 ≤ k) :
    ‖e k‖ ^ 2 ≤ σe ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hN.e_bound k hk i

theorem norm_sq_e_succ (k : ℕ) :
    ‖e (k + 1)‖ ^ 2 ≤ σe ^ 2 * ‖x (k + 1) - x k‖ ^ 2 :=
  hN.norm_sq_e_le (Nat.le_add_left 1 k)

theorem norm_sq_e_sub_le {k : ℕ} (hk : 1 ≤ k) :
    ‖e k - e (k - 1)‖ ^ 2 ≤ σe ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hN.e_diff_bound k hk i

theorem norm_sq_e_sub_succ (k : ℕ) :
    ‖e (k + 1) - e k‖ ^ 2 ≤ σe ^ 2 * ‖x (k + 1) - x k‖ ^ 2 :=
  hN.norm_sq_e_sub_le (Nat.le_add_left 1 k)

theorem norm_sq_r_le {k : ℕ} (hk : 1 ≤ k) :
    ‖r k‖ ^ 2 ≤ σr ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hN.r_bound k hk i

theorem norm_sq_r_succ (k : ℕ) :
    ‖r (k + 1)‖ ^ 2 ≤ σr ^ 2 * ‖x (k + 1) - x k‖ ^ 2 :=
  hN.norm_sq_r_le (Nat.le_add_left 1 k)

theorem norm_sq_r_sub_le {k : ℕ} (hk : 1 ≤ k) :
    ‖r k - r (k - 1)‖ ^ 2 ≤ σr ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hN.r_diff_bound k hk i

theorem norm_sq_r_sub_succ (k : ℕ) :
    ‖r (k + 1) - r k‖ ^ 2 ≤ σr ^ 2 * ‖x (k + 1) - x k‖ ^ 2 :=
  hN.norm_sq_r_sub_le (Nat.le_add_left 1 k)

theorem wNorm_e_succ_le [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hmax : Matrix.largestEigenvalue hP ≤ 1) (k : ℕ) :
    wNorm P (e (k + 1)) ≤ σe ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
  have h1 := wNorm_le_largestEigenvalue_mul_norm_sq hP (e (k + 1))
  have h2 : Matrix.largestEigenvalue hP * ‖e (k + 1)‖ ^ 2 ≤ 1 * ‖e (k + 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
  linarith [hN.norm_sq_e_succ k]

theorem wNorm_e_sub_succ_le [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hmax : Matrix.largestEigenvalue hP ≤ 1) (k : ℕ) :
    wNorm P (e (k + 1) - e k) ≤ σe ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
  have h1 := wNorm_le_largestEigenvalue_mul_norm_sq hP (e (k + 1) - e k)
  have h2 : Matrix.largestEigenvalue hP * ‖e (k + 1) - e k‖ ^ 2 ≤ 1 * ‖e (k + 1) - e k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
  linarith [hN.norm_sq_e_sub_succ k]

end PrivacyNoiseCond

/-- Zero-initialized RPP algorithm (`x⁰ = d⁰ = d̂⁰ = e⁰ = r⁰ = 0`) with privacy noise. -/
structure RppAlg1 {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Gmat : Matrix (Fin N) (Fin N) ℝ) (ρ η σe σr : ℝ)
    (x dvar dhat e r : ℕ → AgentVec N d) : Prop where
  iter : RppIter g P Gmat ρ η x dvar dhat e r
  noise : PrivacyNoiseCond σe σr x e r
  x_zero : x 0 = 0
  d_zero : dvar 0 = 0
  dhat_zero : dhat 0 = 0
  e_zero : e 0 = 0
  r_zero : r 0 = 0

namespace RppAlg1

theorem d_zero_eq {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Gmat : Matrix (Fin N) (Fin N) ℝ} {ρ η σe σr : ℝ}
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P Gmat ρ η σe σr x dvar dhat e r) :
    dvar 0 = dhat 0 + η • x 0 := by
  rw [hAlg.d_zero, hAlg.dhat_zero, hAlg.x_zero, smul_zero, add_zero]

/-- Explicit first step `x¹ = -G ∇f̃(0)` under zero initialization. -/
theorem x_one {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Gmat : Matrix (Fin N) (Fin N) ℝ} {ρ η σe σr : ℝ}
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P Gmat ρ η σe σr x dvar dhat e r) :
    x 1 = -Matrix.kronIdMap Gmat (stackedGrad g 0) := by
  have h0 := hAlg.iter.primal 0
  simp only [hAlg.x_zero, hAlg.d_zero, hAlg.e_zero, hAlg.r_zero, add_zero, map_zero, smul_zero,
    zero_sub] at h0
  exact h0

/-- First dual iterate `d̂¹ = x¹` under zero initialization. -/
theorem dhat_one {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Gmat : Matrix (Fin N) (Fin N) ℝ} {ρ η σe σr : ℝ}
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P Gmat ρ η σe σr x dvar dhat e r) :
    dhat 1 = x 1 := by
  have h0 := hAlg.iter.dualHat 0
  simpa [hAlg.dhat_zero] using h0

/-- First extrapolated dual iterate `d¹ = (1 + η) x¹` under zero initialization. -/
theorem d_one {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Gmat : Matrix (Fin N) (Fin N) ℝ} {ρ η σe σr : ℝ}
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P Gmat ρ η σe σr x dvar dhat e r) :
    dvar 1 = (1 + η) • x 1 := by
  have h0 := hAlg.iter.dual 0
  rw [hAlg.dhat_zero, hAlg.dhat_one, sub_zero] at h0
  rw [h0, add_smul, one_smul]

/-- First-order optimality relation under zero initialization for every `k ≥ 0`. -/
theorem firstOrder_opt {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} {α β ρ η σe σr : ℝ}
    (hG : (matG α β P).PosDef) {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) (k : ℕ) :
    stackedGrad g (x k) + r k + ρ • Matrix.kronIdMap P (dhat (k + 1) + η • x k + e k) +
      Matrix.kronIdMap (matB α β ρ P) (x (k + 1) - x k) = 0 := by
  cases k with
  | zero =>
    simp only [hAlg.x_zero, hAlg.e_zero, hAlg.r_zero, add_zero, sub_zero, smul_zero,
      hAlg.dhat_one]
    have hx1 := hAlg.x_one
    have hinv : Matrix.kronIdMap (matG α β P)⁻¹ (x 1) = -stackedGrad g 0 := by
      rw [hx1, map_neg, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG,
        Matrix.kronIdMap_id, LinearMap.id_apply]
    have hsplit : Matrix.kronIdMap (matG α β P)⁻¹ (x 1) =
        Matrix.kronIdMap (matB α β ρ P) (x 1) + ρ • Matrix.kronIdMap P (x 1) := by
      rw [← LinearMap.smul_apply, ← Matrix.kronIdMap_smul, ← LinearMap.add_apply,
        ← Matrix.kronIdMap_add, matB_add_smul_eq_inv_matG]
    rw [hsplit] at hinv
    have hsum : stackedGrad g 0 +
        (Matrix.kronIdMap (matB α β ρ P) (x 1) + ρ • Matrix.kronIdMap P (x 1)) = 0 := by
      rw [hinv, add_neg_cancel]
    calc stackedGrad g 0 + ρ • Matrix.kronIdMap P (x 1) +
          Matrix.kronIdMap (matB α β ρ P) (x 1)
        = stackedGrad g 0 +
            (Matrix.kronIdMap (matB α β ρ P) (x 1) + ρ • Matrix.kronIdMap P (x 1)) := by abel
      _ = 0 := hsum
  | succ m => exact hAlg.iter.firstOrder_opt_succ hG m

end RppAlg1

/-- Nodewise distributed local form of one RPP primal step over a neighbor-sparse matrix `P`
and graph `G`. -/
theorem rppPrimalStep_iff_distributed {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {P : Matrix (Fin N) (Fin N) ℝ} (hsp : IsNeighborSparse G P)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β ρ : ℝ) (xk dk ek rk xNext : AgentVec N d) :
    xNext = xk - Matrix.kronIdMap (matG α β P)
      (stackedGrad g xk + rk + ρ • Matrix.kronIdMap P (xk + dk + ek)) ↔
      ∃ y z : AgentVec N d,
        (∀ i, y i = xk i + dk i + ek i) ∧
        (∀ i, z i = g i (xk i) + ρ • ∑ j ∈ insert i (G.neighborFinset i), P i j • y j + rk i) ∧
        (∀ i, xNext i = xk i - α • z i +
          β • ∑ j ∈ insert i (G.neighborFinset i), P i j • z j) := by
  constructor
  · intro hx
    set y : AgentVec N d := xk + dk + ek
    set z : AgentVec N d := stackedGrad g xk + rk + ρ • Matrix.kronIdMap P y
    refine ⟨y, z, fun i ↦ by simp [y], fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [z, PiLp.add_apply, stackedGrad_apply, PiLp.smul_apply]
      rw [Matrix.kronIdMap_apply, hsp.sum_eq_insert_neighborFinset i (fun j ↦ y j)]
      abel
    · have hxi := congrArg (fun u : AgentVec N d ↦ u i) hx
      change xNext i = (xk - Matrix.kronIdMap (matG α β P) z) i at hxi
      simp only [PiLp.sub_apply, matG_def, Matrix.kronIdMap_sub, Matrix.kronIdMap_smul,
        Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        PiLp.smul_apply] at hxi
      rw [Matrix.kronIdMap_apply, hsp.sum_eq_insert_neighborFinset i (fun j ↦ z j)] at hxi
      rw [hxi]
      abel
  · rintro ⟨y, z, hy, hz, hx⟩
    have hy_eq : y = xk + dk + ek := WithLp.ofLp_injective 2 <| funext hy
    have hz_eq : z = stackedGrad g xk + rk + ρ • Matrix.kronIdMap P y := by
      refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
      rw [hz i]
      simp only [PiLp.add_apply, stackedGrad_apply, PiLp.smul_apply]
      rw [Matrix.kronIdMap_apply, hsp.sum_eq_insert_neighborFinset i (fun j ↦ y j)]
      abel
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    rw [hx i]
    simp only [PiLp.sub_apply, matG_def, Matrix.kronIdMap_sub, Matrix.kronIdMap_smul,
      Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      PiLp.smul_apply]
    rw [← hy_eq, ← hz_eq, Matrix.kronIdMap_apply, hsp.sum_eq_insert_neighborFinset i (fun j ↦ z j)]
    abel

theorem RppIter.distributed_form {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {P : Matrix (Fin N) (Fin N) ℝ} (hsp : IsNeighborSparse G P)
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α β ρ η : ℝ} {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r) (k : ℕ) :
    ∃ y z : AgentVec N d,
      (∀ i, y i = x k i + dvar k i + e k i) ∧
      (∀ i, z i = g i (x k i) + ρ • ∑ j ∈ insert i (G.neighborFinset i), P i j • y j + r k i) ∧
      (∀ i, x (k + 1) i = x k i - α • z i +
        β • ∑ j ∈ insert i (G.neighborFinset i), P i j • z j) :=
  (rppPrimalStep_iff_distributed G hsp g α β ρ (x k) (dvar k) (e k) (r k) (x (k + 1))).mp
    (hRpp.primal k)

end PrimalDualAndRPP

end Papers.arxiv_2602_22670
