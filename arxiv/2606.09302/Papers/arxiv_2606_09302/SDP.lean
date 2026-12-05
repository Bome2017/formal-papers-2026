module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2606_09302.Defs
public import Papers.arxiv_2606_09302.Kronecker

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Constructive Semidefinite Programming Cost Recovery

Two-dimensional positive-semidefiniteness counterexample (Remark 2) and constructive minimum-norm
semidefinite programming cost-recovery engine (Theorem 6) for `arXiv:2606.09302v2` (`body.tex`).

## Main declarations

* `Papers.arxiv_2606_09302.exists_posDef_conjDrift_eq_not_admissibleCost`: two-dimensional witness
  showing that `R' ∈ 𝕊²_{++}` preserving `𝒜` need not yield `Q' = (Bᵀ)⁻¹ * R' * Q̃ ∈ 𝕊²_+`.
* `Papers.arxiv_2606_09302.sdpSymmOp`, `Papers.arxiv_2606_09302.sdpDriftOp`,
  `Papers.arxiv_2606_09302.sdpCostSymmOp`, `Papers.arxiv_2606_09302.sdpConstraintMatrix`:
  Kronecker linear constraint matrix `𝒦` encoding symmetry of `R'`, conjugate-drift preservation,
  and symmetry of the four recovered cost matrices.
* `Papers.arxiv_2606_09302.sdpConstraintMatrix_mulVec_vec_eq_zero_iff`,
  `Papers.arxiv_2606_09302.vec_R_mem_ker_sdpConstraintMatrix`,
  `Papers.arxiv_2606_09302.one_le_finrank_ker_sdpConstraintMatrix`: kernel characterization and
  nontriviality `dim(ker 𝒦) ≥ 1`.
* `Papers.arxiv_2606_09302.sdpMatrixOf`, `Papers.arxiv_2606_09302.sdpRecoveredCost`,
  `Papers.arxiv_2606_09302.sdpFeasibleSet`, `Papers.arxiv_2606_09302.nonempty_sdpFeasibleSet`,
  `Papers.arxiv_2606_09302.convex_sdpFeasibleSet`,
  `Papers.arxiv_2606_09302.isClosed_sdpFeasibleSet`,
  `Papers.arxiv_2606_09302.existsUnique_sdpMinimizer`, `Papers.arxiv_2606_09302.sdpMinimizer`,
  `Papers.arxiv_2606_09302.sdpRecoveredCost_mem_and_tilde_eq`,
  `Papers.arxiv_2606_09302.sdpRecoveredCost_sdpMinimizer_mem_and_tilde_eq`: existence and
  uniqueness of the minimum-norm SDP solution and admissibility and transformed-parameter
  consistency of the recovered cost tuple.

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 3.2.2, Remark 2:
  `exists_posDef_conjDrift_eq_not_admissibleCost`.
* Section 4.3, Theorem 6 (`\label{theorem:sdp}`): `sdpSymmOp`,
  `sdpDriftOp`, `sdpCostSymmOp`, `sdpConstraintMatrix`,
  `sdpConstraintMatrix_mulVec_vec_eq_zero_iff`, `vec_R_mem_ker_sdpConstraintMatrix`,
  `one_le_finrank_ker_sdpConstraintMatrix`, `sdpMatrixOf`, `sdpRecoveredCost`,
  `sdpFeasibleSet`, `nonempty_sdpFeasibleSet`, `convex_sdpFeasibleSet`,
  `isClosed_sdpFeasibleSet`, `existsUnique_sdpMinimizer`, `sdpMinimizer`,
  `sdpRecoveredCost_mem_and_tilde_eq`, `sdpRecoveredCost_sdpMinimizer_mem_and_tilde_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2606_09302

open Matrix
open scoped Kronecker Topology

/-! ### 1. Two-dimensional non-positivity witness (Section 3.2.2, Remark 2) -/

/-- Concrete two-dimensional counterexample showing that `R' ∈ 𝕊²_{++}` solving
`R'⁻¹ * Bᵀ * Aᵀ * (Bᵀ)⁻¹ * R' = γ.conjDrift` need not make `Q' = (Bᵀ)⁻¹ * R' * γ.tildeQ` positive
semidefinite or even satisfy `Q' ⪰ 0`. -/
theorem exists_posDef_conjDrift_eq_not_admissibleCost :
    ∃ (γ : LQGCoefficients 2) (R' : Matrix (Fin 2) (Fin 2) ℝ),
      γ ∈ admissibleParamSet 2 ∧ R'.PosDef ∧
      R'⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * R' = γ.conjDrift ∧
      ¬ ((γ.dyn.Bᵀ)⁻¹ * R' * γ.tildeQ).PosSemidef ∧
      ¬ LoewnerGE ((γ.dyn.Bᵀ)⁻¹ * R' * γ.tildeQ) 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 10
  let R' : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 2 else if j = 0 then 2 else 3
  let γ : LQGCoefficients 2 := ⟨⟨1, 1, 1⟩, ⟨1, Q, 0, 0, 0⟩⟩
  have hQ : Q.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hγ : γ ∈ admissibleParamSet 2 :=
    ⟨mem_admissibleDynamicsSet_iff.mpr (by simp [γ]), PosDef.one, hQ, .zero, .zero, .zero⟩
  have hR'_symm : R'.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [R']
  have hR' : R'.PosDef := by
    rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
    refine ⟨hR'_symm, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (R' *ᵥ x) = 2 * (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
      simp only [Fin.sum_univ_two, Fin.isValue, dotProduct, mulVec, star_trivial, R', of_apply]
      norm_num; ring
    rw [hquad]; by_contra hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hconj : R'⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * R' = γ.conjDrift := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hR'.isUnit
    simp [γ, LQGCoefficients.conjDrift_def, Matrix.nonsing_inv_mul _ hdet]
  have hnot_ge : ¬ LoewnerGE ((γ.dyn.Bᵀ)⁻¹ * R' * γ.tildeQ) 0 := by
    rw [loewnerGE_iff]; push Not
    refine ⟨fun i ↦ if i = 0 then -4 else 1, ?_⟩
    simp only [γ, LQGCoefficients.tildeQ_def, LQGCoefficients.tildeOp_def, transpose_one, inv_one,
      Matrix.one_mul, Fin.sum_univ_two, Fin.isValue, dotProduct, mulVec, Matrix.mul_apply, Q, R',
      diagonal_apply, of_apply]
    norm_num
  refine ⟨γ, R', hγ, hR', hconj, fun hpsd ↦ hnot_ge fun x ↦ ?_, hnot_ge⟩
  simpa using hpsd.dotProduct_mulVec_nonneg x

/-! ### 2. Semidefinite programming linear kernel constraints -/

/-- Symmetry constraint operator `K = 1 - kroneckerComm` on `Fin n × Fin n → ℝ`. -/
def sdpSymmOp (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  1 - kroneckerComm ℝ (Fin n) (Fin n)

/-- Conjugate-drift constraint operator `K(𝒜) = cAᵀ ⊗ₖ 1 - 1 ⊗ₖ (Bᵀ * Aᵀ * (Bᵀ)⁻¹)`. -/
noncomputable def sdpDriftOp {n : ℕ} (B A cA : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  cAᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (Bᵀ * Aᵀ * (Bᵀ)⁻¹)

/-- Cost-symmetry constraint operator `K(Q̃) = (tQ * B)ᵀ ⊗ₖ 1 - 1 ⊗ₖ (tQ * B)ᵀ`. -/
def sdpCostSymmOp {n : ℕ} (B tQ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (tQ * B)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (tQ * B)ᵀ

/-- Stacked linear SDP constraint matrix `𝒦` collecting `sdpSymmOp`, `sdpDriftOp`, and the four
`sdpCostSymmOp` blocks. -/
noncomputable def sdpConstraintMatrix {n : ℕ}
    (B A cA tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 6 × (Fin n × Fin n)) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ match p.1 with
    | 0 => sdpSymmOp n p.2 q | 1 => sdpDriftOp B A cA p.2 q | 2 => sdpCostSymmOp B tQ p.2 q
    | 3 => sdpCostSymmOp B tQT p.2 q | 4 => sdpCostSymmOp B tQBar p.2 q
    | 5 => sdpCostSymmOp B tQTBar p.2 q

/-- Definitional expansion of `sdpSymmOp`. -/
theorem sdpSymmOp_def (n : ℕ) : sdpSymmOp n = 1 - kroneckerComm ℝ (Fin n) (Fin n) := rfl

/-- Definitional expansion of `sdpDriftOp`. -/
theorem sdpDriftOp_def {n : ℕ} (B A cA : Matrix (Fin n) (Fin n) ℝ) :
    sdpDriftOp B A cA = cAᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) -
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (Bᵀ * Aᵀ * (Bᵀ)⁻¹) := rfl

/-- Definitional expansion of `sdpCostSymmOp`. -/
theorem sdpCostSymmOp_def {n : ℕ} (B tQ : Matrix (Fin n) (Fin n) ℝ) :
    sdpCostSymmOp B tQ = (tQ * B)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) -
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (tQ * B)ᵀ := rfl

/-- Definitional expansion of `sdpConstraintMatrix`. -/
theorem sdpConstraintMatrix_def {n : ℕ} (B A cA tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ) :
    sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar =
      Matrix.of fun p q ↦ match p.1 with
        | 0 => sdpSymmOp n p.2 q | 1 => sdpDriftOp B A cA p.2 q | 2 => sdpCostSymmOp B tQ p.2 q
        | 3 => sdpCostSymmOp B tQT p.2 q | 4 => sdpCostSymmOp B tQBar p.2 q
        | 5 => sdpCostSymmOp B tQTBar p.2 q := rfl

private lemma sdpSymmOp_mulVec_vec_eq_zero_iff {n : ℕ} (R' : Matrix (Fin n) (Fin n) ℝ) :
    sdpSymmOp n *ᵥ R'.vec = 0 ↔ R'.IsSymm := by
  rw [sdpSymmOp_def, sub_mulVec, one_mulVec, kroneckerComm_mulVec_vec, ← vec_sub, vec_eq_zero_iff,
    sub_eq_zero, eq_comm]; rfl

private lemma sdpDriftOp_mulVec_vec_eq_zero_iff {n : ℕ} (B A cA R' : Matrix (Fin n) (Fin n) ℝ) :
    sdpDriftOp B A cA *ᵥ R'.vec = 0 ↔ Bᵀ * Aᵀ * (Bᵀ)⁻¹ * R' = R' * cA := by
  rw [sdpDriftOp_def, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, Matrix.one_mul,
    transpose_transpose, transpose_one, Matrix.mul_one, ← vec_sub, vec_eq_zero_iff, sub_eq_zero,
    eq_comm]

private lemma sdpCostSymmOp_mulVec_vec_eq_zero_iff {n : ℕ} (B tQ R' : Matrix (Fin n) (Fin n) ℝ) :
    sdpCostSymmOp B tQ *ᵥ R'.vec = 0 ↔ R' * tQ * B = Bᵀ * tQᵀ * R' := by
  rw [sdpCostSymmOp_def, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, Matrix.one_mul,
    transpose_transpose, transpose_one, Matrix.mul_one, transpose_mul, ← Matrix.mul_assoc,
    ← vec_sub, vec_eq_zero_iff, sub_eq_zero]

/-- Algebraic characterization of `sdpConstraintMatrix ... *ᵥ R'.vec = 0`. -/
theorem sdpConstraintMatrix_mulVec_vec_eq_zero_iff {n : ℕ}
    (B A cA tQ tQT tQBar tQTBar R' : Matrix (Fin n) (Fin n) ℝ) :
    sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar *ᵥ R'.vec = 0 ↔
      R'.IsSymm ∧ Bᵀ * Aᵀ * (Bᵀ)⁻¹ * R' = R' * cA ∧
        R' * tQ * B = Bᵀ * tQᵀ * R' ∧ R' * tQT * B = Bᵀ * tQTᵀ * R' ∧
        R' * tQBar * B = Bᵀ * tQBarᵀ * R' ∧ R' * tQTBar * B = Bᵀ * tQTBarᵀ * R' := by
  have hblk : sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar *ᵥ R'.vec = 0 ↔
      sdpSymmOp n *ᵥ R'.vec = 0 ∧ sdpDriftOp B A cA *ᵥ R'.vec = 0 ∧
      sdpCostSymmOp B tQ *ᵥ R'.vec = 0 ∧ sdpCostSymmOp B tQT *ᵥ R'.vec = 0 ∧
      sdpCostSymmOp B tQBar *ᵥ R'.vec = 0 ∧ sdpCostSymmOp B tQTBar *ᵥ R'.vec = 0 := by
    simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
      and_true, Pi.zero_apply, mulVec, dotProduct, sdpConstraintMatrix_def, of_apply]; rfl
  rw [hblk, sdpSymmOp_mulVec_vec_eq_zero_iff, sdpDriftOp_mulVec_vec_eq_zero_iff,
    sdpCostSymmOp_mulVec_vec_eq_zero_iff, sdpCostSymmOp_mulVec_vec_eq_zero_iff,
    sdpCostSymmOp_mulVec_vec_eq_zero_iff, sdpCostSymmOp_mulVec_vec_eq_zero_iff]

private lemma groundCost_symm_eq {n : ℕ} {R B C : Matrix (Fin n) (Fin n) ℝ}
    (hR_unit : IsUnit R.det) (hR_symm : R.IsSymm) (hC_symm : C.IsSymm) :
    R * (R⁻¹ * Bᵀ * C) * B = Bᵀ * (R⁻¹ * Bᵀ * C)ᵀ * R := by
  have hR_inv_symm : R⁻¹ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hR_symm.eq]
  have lhs_eq : R * (R⁻¹ * Bᵀ * C) * B = Bᵀ * C * B := by
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hR_unit,
      Matrix.one_mul]
  have rhs_eq : Bᵀ * (R⁻¹ * Bᵀ * C)ᵀ * R = Bᵀ * C * B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hC_symm.eq, hR_inv_symm]
    simp only [Matrix.mul_assoc]; rw [Matrix.nonsing_inv_mul _ hR_unit, Matrix.mul_one]
  rw [lhs_eq, rhs_eq]

/-- For `γ ∈ admissibleParamSet n`, `γ.cost.R.vec` lies in the kernel of `sdpConstraintMatrix`. -/
theorem vec_R_mem_ker_sdpConstraintMatrix {n : ℕ} {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    γ.cost.R.vec ∈ LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B γ.dyn.A γ.conjDrift
      γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar)) := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sdpConstraintMatrix_mulVec_vec_eq_zero_iff]
  have hR_symm : γ.cost.R.IsSymm := isHermitian_iff_isSymm.mp hγ.2.1.isHermitian
  have hR_det : IsUnit γ.cost.R.det := (Matrix.isUnit_iff_isUnit_det _).mp hγ.2.1.isUnit
  refine ⟨hR_symm, ?_,
    groundCost_symm_eq hR_det hR_symm (isHermitian_iff_isSymm.mp hγ.2.2.1.isHermitian),
    groundCost_symm_eq hR_det hR_symm (isHermitian_iff_isSymm.mp hγ.2.2.2.1.isHermitian),
    groundCost_symm_eq hR_det hR_symm (isHermitian_iff_isSymm.mp hγ.2.2.2.2.1.isHermitian),
    groundCost_symm_eq hR_det hR_symm (isHermitian_iff_isSymm.mp hγ.2.2.2.2.2.isHermitian)⟩
  rw [LQGCoefficients.conjDrift_def]; simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.one_mul]

/-- For `0 < n` and `γ ∈ admissibleParamSet n`, the kernel of `sdpConstraintMatrix` has dimension
at least `1`. -/
theorem one_le_finrank_ker_sdpConstraintMatrix {n : ℕ} (hn : 0 < n) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B γ.dyn.A
      γ.conjDrift γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar))) := by
  let KSub := LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B γ.dyn.A γ.conjDrift
    γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar))
  have hR_ne : γ.cost.R ≠ 0 := fun h0 ↦ by
    have hpos : 0 < γ.cost.R ⟨0, hn⟩ ⟨0, hn⟩ := hγ.2.1.diag_pos
    have hz : γ.cost.R ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by simp [h0]
    linarith
  have hv_ne : (⟨γ.cost.R.vec, vec_R_mem_ker_sdpConstraintMatrix hγ⟩ : KSub) ≠ 0 := fun h0 ↦
    hR_ne (vec_eq_zero_iff.mp (congr_arg Subtype.val h0))
  have : Nontrivial KSub := ⟨⟨0, _, hv_ne.symm⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

/-! ### 3. Minimum-norm semidefinite program and cost recovery -/

/-- Matrix `R'(α)` reconstructed by unvectorizing `∑ i : Fin k, α i • (G i).1` along a basis `G`
of the kernel of `sdpConstraintMatrix`. -/
noncomputable def sdpMatrixOf {n k : ℕ} {B A cA tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ}
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (α : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (vecLinearEquiv ℝ (Fin n) (Fin n)).symm (∑ i : Fin k, α i • (G i).1)

/-- Definitional expansion of `sdpMatrixOf`. -/
theorem sdpMatrixOf_def {n k : ℕ} {B A cA tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ}
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (α : Fin k → ℝ) :
    sdpMatrixOf G α = (vecLinearEquiv ℝ (Fin n) (Fin n)).symm (∑ i : Fin k, α i • (G i).1) := rfl

@[simp, grind =]
theorem vec_sdpMatrixOf {n k : ℕ} {B A cA tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ}
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (α : Fin k → ℝ) : (sdpMatrixOf G α).vec = ∑ i : Fin k, α i • (G i).1 := by
  ext ⟨j, i⟩; simp [sdpMatrixOf_def]

/-- Recovered cost parameter tuple `(R', (Bᵀ)⁻¹ * R' * tQ, ..., (Bᵀ)⁻¹ * R' * tQTBar)`. -/
noncomputable def sdpRecoveredCost {n : ℕ}
    (B tQ tQT tQBar tQTBar R' : Matrix (Fin n) (Fin n) ℝ) : LQGCost n :=
  ⟨R', (Bᵀ)⁻¹ * R' * tQ, (Bᵀ)⁻¹ * R' * tQT, (Bᵀ)⁻¹ * R' * tQBar, (Bᵀ)⁻¹ * R' * tQTBar⟩

/-- Definitional expansion of `sdpRecoveredCost`. -/
theorem sdpRecoveredCost_def {n : ℕ} (B tQ tQT tQBar tQTBar R' : Matrix (Fin n) (Fin n) ℝ) :
    sdpRecoveredCost B tQ tQT tQBar tQTBar R' = ⟨R', (Bᵀ)⁻¹ * R' * tQ, (Bᵀ)⁻¹ * R' * tQT,
      (Bᵀ)⁻¹ * R' * tQBar, (Bᵀ)⁻¹ * R' * tQTBar⟩ := rfl

/-- Coordinate feasible set of the cost-recovery semidefinite program in `Fin k → ℝ`. -/
def sdpFeasibleSet {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {A cA : Matrix (Fin n) (Fin n) ℝ}
    (tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ)
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (ε : ℝ) : Set (Fin k → ℝ) :=
  {α | LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQ) 0 ∧
    LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQT) 0 ∧
    LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQBar) 0 ∧
    LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQTBar) 0 ∧
    LoewnerGE (sdpMatrixOf G α) (ε • 1)}

/-- Definitional expansion of `sdpFeasibleSet`. -/
theorem sdpFeasibleSet_def {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {A cA : Matrix (Fin n) (Fin n) ℝ} (tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ)
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (ε : ℝ) : sdpFeasibleSet B tQ tQT tQBar tQTBar G ε =
      {α | LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQ) 0 ∧
        LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQT) 0 ∧
        LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQBar) 0 ∧
        LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQTBar) 0 ∧
        LoewnerGE (sdpMatrixOf G α) (ε • 1)} := rfl

@[simp, grind =]
theorem mem_sdpFeasibleSet_iff {n k : ℕ} {B A cA tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ}
    {G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar)))}
    {ε : ℝ} {α : Fin k → ℝ} :
    α ∈ sdpFeasibleSet B tQ tQT tQBar tQTBar G ε ↔
      LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQ) 0 ∧
      LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQT) 0 ∧
      LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQBar) 0 ∧
      LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * tQTBar) 0 ∧
      LoewnerGE (sdpMatrixOf G α) (ε • 1) := Iff.rfl

private lemma isClosed_loewnerGE_of_continuous_entry {n k : ℕ}
    {L : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, Continuous fun α ↦ L α i j) (M₀ : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed {α : Fin k → ℝ | LoewnerGE (L α) M₀} := by
  have heq : {α : Fin k → ℝ | LoewnerGE (L α) M₀} =
      ⋂ x : Fin n → ℝ, {α : Fin k → ℝ | x ⬝ᵥ (M₀ *ᵥ x) ≤ x ⬝ᵥ (L α *ᵥ x)} := by
    ext α; simp [loewnerGE_iff]
  rw [heq]; refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  have hquad : (fun α : Fin k → ℝ ↦ x ⬝ᵥ (L α *ᵥ x)) =
      fun α ↦ ∑ i : Fin n, x i * ∑ j : Fin n, L α i j * x j := by ext α; simp [dotProduct, mulVec]
  rw [hquad]; fun_prop

/-- Convexity of the SDP feasible set `sdpFeasibleSet`. -/
theorem convex_sdpFeasibleSet {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {A cA : Matrix (Fin n) (Fin n) ℝ} (tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ)
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (ε : ℝ) : Convex ℝ (sdpFeasibleSet B tQ tQT tQBar tQTBar G ε) := by
  intro α hα β hβ a b ha hb hab; rw [mem_sdpFeasibleSet_iff] at hα hβ ⊢
  have hadd : sdpMatrixOf G (a • α + b • β) = a • sdpMatrixOf G α + b • sdpMatrixOf G β := by
    simp only [sdpMatrixOf_def, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
      smul_assoc, ← Finset.smul_sum, map_add, map_smul]
  have h0 (M : Matrix (Fin n) (Fin n) ℝ)
      (h1 : LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G α * M) 0)
      (h2 : LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G β * M) 0) :
      LoewnerGE ((Bᵀ)⁻¹ * sdpMatrixOf G (a • α + b • β) * M) 0 := by
    rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    simpa using (h1.smul_of_nonneg ha).add (h2.smul_of_nonneg hb)
  refine ⟨h0 tQ hα.1 hβ.1, h0 tQT hα.2.1 hβ.2.1, h0 tQBar hα.2.2.1 hβ.2.2.1,
    h0 tQTBar hα.2.2.2.1 hβ.2.2.2.1, ?_⟩
  rw [hadd]
  have hsum : a • (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) +
      b • (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) = ε • 1 := by rw [← add_smul, hab, one_smul]
  rw [← hsum]; exact (hα.2.2.2.2.smul_of_nonneg ha).add (hβ.2.2.2.2.smul_of_nonneg hb)

/-- Topological closedness of the SDP feasible set `sdpFeasibleSet`. -/
theorem isClosed_sdpFeasibleSet {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {A cA : Matrix (Fin n) (Fin n) ℝ} (tQ tQT tQBar tQTBar : Matrix (Fin n) (Fin n) ℝ)
    (G : Module.Basis (Fin k) ℝ
      (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix B A cA tQ tQT tQBar tQTBar))))
    (ε : ℝ) : IsClosed (sdpFeasibleSet B tQ tQT tQBar tQTBar G ε) := by
  have hentry : ∀ i j : Fin n, Continuous fun α : Fin k → ℝ ↦ sdpMatrixOf G α i j := fun i j ↦ by
    have heq : (fun α : Fin k → ℝ ↦ sdpMatrixOf G α i j) =
        fun α ↦ ∑ r : Fin k, α r * (G r).1 (j, i) := by ext α; simp [sdpMatrixOf_def]
    rw [heq]; fun_prop
  have hmul (M : Matrix (Fin n) (Fin n) ℝ) :
      ∀ i j : Fin n, Continuous fun α : Fin k → ℝ ↦ ((Bᵀ)⁻¹ * sdpMatrixOf G α * M) i j := by
    intro i j; simp only [Matrix.mul_apply]; fun_prop
  exact (isClosed_loewnerGE_of_continuous_entry (hmul tQ) 0).inter <|
    (isClosed_loewnerGE_of_continuous_entry (hmul tQT) 0).inter <|
    (isClosed_loewnerGE_of_continuous_entry (hmul tQBar) 0).inter <|
    (isClosed_loewnerGE_of_continuous_entry (hmul tQTBar) 0).inter <|
    isClosed_loewnerGE_of_continuous_entry hentry (ε • 1)

private lemma exists_pos_loewnerGE_smul_one_of_posDef {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ LoewnerGE (c • R) (ε • 1) := by
  let ev := hR.1.eigenvalues
  let S : Finset ℝ := insert 1 (Finset.univ.image ev)
  let μ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hμ_pos : 0 < μ := by
    rw [Finset.lt_min'_iff]; intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact zero_lt_one
    · exact hR.eigenvalues_pos i
  have hμ_le : ∀ i : Fin n, μ ≤ ev i := fun i ↦
    Finset.min'_le S (ev i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ev (Finset.mem_univ i)))
  let U : Matrix (Fin n) (Fin n) ℝ := hR.1.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hR.1.eigenvectorUnitary
  have hspec : R = U * diagonal ev * Uᴴ := by
    simpa [U, ev, star_eq_conjTranspose] using hR.1.spectral_theorem
  have hdiff_psd : (R - μ • 1).PosSemidef := by
    have hdiag_sub : diagonal (fun i ↦ ev i - μ) = diagonal ev - μ • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiff_eq : R - μ • 1 = U * diagonal (fun i ↦ ev i - μ) * Uᴴ := by
      rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUU, ← hspec]
    rw [hdiff_eq]
    exact (PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hμ_le i)).mul_mul_conjTranspose_same U
  have hR_ge : LoewnerGE R (μ • 1) := fun x ↦ by
    have h0 : 0 ≤ x ⬝ᵥ ((R - μ • 1) *ᵥ x) := by simpa using hdiff_psd.dotProduct_mulVec_nonneg x
    rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at h0
  refine ⟨ε / μ, div_pos hε hμ_pos, ?_⟩
  have hsmul := hR_ge.smul_of_nonneg (div_pos hε hμ_pos).le
  rwa [smul_smul, div_mul_cancel₀ ε hμ_pos.ne'] at hsmul

private lemma existsUnique_min_sum_sq_of_closed_convex {k : ℕ} {S : Set (Fin k → ℝ)}
    (hne : S.Nonempty) (hconv : Convex ℝ S) (hclosed : IsClosed S) :
    ∃! α : Fin k → ℝ, α ∈ S ∧ ∀ β ∈ S, ∑ i : Fin k, (α i) ^ 2 ≤ ∑ i : Fin k, (β i) ^ 2 := by
  obtain ⟨α₀, hα₀⟩ := hne
  let KE : Set (EuclideanSpace ℝ (Fin k)) := {v | v.ofLp ∈ S}
  have hKE_closed : IsClosed KE := hclosed.preimage (PiLp.continuous_ofLp 2 _)
  have hKE_conv : Convex ℝ KE := fun _ hx _ hy _ _ ha hb hab ↦ hconv hx hy ha hb hab
  obtain ⟨v, hv_mem, hv_norm⟩ :=
    exists_norm_eq_iInf_of_complete_convex ⟨WithLp.toLp 2 α₀, hα₀⟩ hKE_closed.isComplete hKE_conv 0
  have hbdd : BddBelow
      (Set.range fun w : KE ↦ ‖(0 : EuclideanSpace ℝ (Fin k)) - (w : EuclideanSpace ℝ (Fin k))‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hv_le : ∀ β ∈ S, ∑ i : Fin k, (v.ofLp i) ^ 2 ≤ ∑ i : Fin k, (β i) ^ 2 := fun β hβ ↦ by
    have hle : ‖(0 : EuclideanSpace ℝ (Fin k)) - v‖ ≤ ‖0 - WithLp.toLp 2 β‖ := by
      rw [hv_norm]; exact ciInf_le hbdd ⟨WithLp.toLp 2 β, hβ⟩
    simp only [zero_sub, norm_neg] at hle
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rwa [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  refine ⟨v.ofLp, ⟨hv_mem, hv_le⟩, fun α' ⟨hα'_mem, hα'_le⟩ ↦ ?_⟩
  have hm_mem : (1 / 2 : ℝ) • α' + (1 / 2 : ℝ) • v.ofLp ∈ S :=
    hconv hα'_mem hv_mem (by positivity) (by positivity) (by norm_num)
  have h1 := hα'_le _ hm_mem
  have h2 := hv_le _ hm_mem
  have hpar : 4 * ∑ i : Fin k, (((1 / 2 : ℝ) • α' + (1 / 2 : ℝ) • v.ofLp) i) ^ 2 +
      ∑ i : Fin k, (α' i - v.ofLp i) ^ 2 =
      2 * ∑ i : Fin k, (α' i) ^ 2 + 2 * ∑ i : Fin k, (v.ofLp i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_eq : ∑ i : Fin k, (α' i - v.ofLp i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hdiff_eq
  exact funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hdiff_eq i (Finset.mem_univ i)))

private lemma isSymm_recovered_cost {n : ℕ} {B R' tC : Matrix (Fin n) (Fin n) ℝ}
    (hB_det : IsUnit B.det) (hR'_symm : R'.IsSymm) (heq : R' * tC * B = Bᵀ * tCᵀ * R') :
    ((Bᵀ)⁻¹ * R' * tC).IsSymm := by
  have hBt_det : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  rw [IsSymm, transpose_mul, transpose_mul, hR'_symm.eq, Matrix.transpose_nonsing_inv,
    transpose_transpose]
  calc
    tCᵀ * (R' * B⁻¹)
      = ((Bᵀ)⁻¹ * Bᵀ) * tCᵀ * R' * B⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hBt_det, Matrix.one_mul, Matrix.mul_assoc]
    _ = (Bᵀ)⁻¹ * (Bᵀ * tCᵀ * R') * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Bᵀ)⁻¹ * (R' * tC * B) * B⁻¹ := by rw [heq]
    _ = (Bᵀ)⁻¹ * R' * tC * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (Bᵀ)⁻¹ * R' * tC := by rw [Matrix.mul_nonsing_inv _ hB_det, Matrix.mul_one]

section SDPMinimizer
variable {n k : ℕ} {γ : LQGCoefficients n} (hγ : γ ∈ admissibleParamSet n) {ε : ℝ} (hε : 0 < ε)
  (G : Module.Basis (Fin k) ℝ (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B
    γ.dyn.A γ.conjDrift γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar))))

include hγ hε in
/-- For `γ ∈ admissibleParamSet n` and `0 < ε`, `sdpFeasibleSet` is nonempty. -/
theorem nonempty_sdpFeasibleSet :
    (sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε).Nonempty := by
  obtain ⟨c, hc_pos, hc_ge⟩ := exists_pos_loewnerGE_smul_one_of_posDef hγ.2.1 hε
  let KSub := LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B γ.dyn.A γ.conjDrift
    γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar))
  have hmem : (c • γ.cost.R).vec ∈ KSub := by
    rw [vec_smul]; exact Submodule.smul_mem KSub c (vec_R_mem_ker_sdpConstraintMatrix hγ)
  let v : KSub := ⟨(c • γ.cost.R).vec, hmem⟩
  let α : Fin k → ℝ := G.equivFun v
  have hsum : ∑ i : Fin k, α i • (G i).1 = (c • γ.cost.R).vec := by
    have hval := congr_arg Subtype.val (G.sum_repr v); rwa [Submodule.coe_sum] at hval
  have hB_det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1)
  have hR_det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.cost.isUnit_R hγ.2)
  have hrec (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) :
      LoewnerGE ((γ.dyn.Bᵀ)⁻¹ * (c • γ.cost.R) * (γ.tildeOp * C)) 0 := by
    have heq : (γ.dyn.Bᵀ)⁻¹ * (c • γ.cost.R) * (γ.tildeOp * C) = c • C := by
      rw [LQGCoefficients.tildeOp_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc
        (γ.dyn.Bᵀ)⁻¹ * γ.cost.R * (γ.cost.R⁻¹ * γ.dyn.Bᵀ * C)
          = (γ.dyn.Bᵀ)⁻¹ * (γ.cost.R * γ.cost.R⁻¹) * γ.dyn.Bᵀ * C := by simp only [Matrix.mul_assoc]
        _ = ((γ.dyn.Bᵀ)⁻¹ * γ.dyn.Bᵀ) * C := by rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]
        _ = C := by rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mul]
    rw [heq]
    have hpsd : (c • C).PosSemidef := hC.smul hc_pos.le
    exact (loewnerGE_zero_iff_posSemidef_of_isSymm
      (isHermitian_iff_isSymm.mp hpsd.isHermitian)).mpr hpsd
  refine ⟨α, ?_⟩
  rw [mem_sdpFeasibleSet_iff, sdpMatrixOf_def, hsum, vecLinearEquiv_symm_vec]
  exact ⟨hrec γ.cost.Q hγ.2.2.1, hrec γ.cost.QT hγ.2.2.2.1,
    hrec γ.cost.QBar hγ.2.2.2.2.1, hrec γ.cost.QTBar hγ.2.2.2.2.2, hc_ge⟩

include hγ hε in
/-- **SDP existence and uniqueness**: for `γ ∈ admissibleParamSet n`, `0 < ε`, and basis `G` of
the kernel of `sdpConstraintMatrix`, the minimum-norm SDP admits a unique minimizer `α : Fin k → ℝ`
minimizing `∑ i, (α i) ^ 2` over `sdpFeasibleSet`. -/
theorem existsUnique_sdpMinimizer :
    ∃! α : Fin k → ℝ,
      α ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε ∧
      ∀ β ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε,
        ∑ i : Fin k, (α i) ^ 2 ≤ ∑ i : Fin k, (β i) ^ 2 :=
  existsUnique_min_sum_sq_of_closed_convex (nonempty_sdpFeasibleSet hγ hε G)
    (convex_sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε)
    (isClosed_sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε)

/-- The unique minimum-norm coordinate vector `α* : Fin k → ℝ` solving the cost-recovery SDP. -/
noncomputable def sdpMinimizer : Fin k → ℝ := (existsUnique_sdpMinimizer hγ hε G).choose

/-- Definitional expansion of `sdpMinimizer`. -/
theorem sdpMinimizer_def : sdpMinimizer hγ hε G = (existsUnique_sdpMinimizer hγ hε G).choose := rfl

/-- `sdpMinimizer` belongs to `sdpFeasibleSet`. -/
theorem sdpMinimizer_mem :
    sdpMinimizer hγ hε G ∈
      sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε :=
  (existsUnique_sdpMinimizer hγ hε G).choose_spec.1.1

/-- `sdpMinimizer` minimizes `∑ i, (α i) ^ 2` over `sdpFeasibleSet`. -/
theorem sum_sq_sdpMinimizer_le {β : Fin k → ℝ}
    (hβ : β ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε) :
    ∑ i : Fin k, (sdpMinimizer hγ hε G i) ^ 2 ≤ ∑ i : Fin k, (β i) ^ 2 :=
  (existsUnique_sdpMinimizer hγ hε G).choose_spec.1.2 β hβ

/-- Uniqueness characterization of `sdpMinimizer`. -/
theorem eq_sdpMinimizer_of_mem_of_le {α : Fin k → ℝ}
    (hα : α ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε)
    (hle : ∀ β ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε,
      ∑ i : Fin k, (α i) ^ 2 ≤ ∑ i : Fin k, (β i) ^ 2) :
    α = sdpMinimizer hγ hε G :=
  (existsUnique_sdpMinimizer hγ hε G).choose_spec.2 α ⟨hα, hle⟩

include hγ hε in
/-- **SDP admissibility and transformed-parameter equivalence**: for every feasible vector
`α ∈ sdpFeasibleSet`, the recovered cost tuple `γ₂' = sdpRecoveredCost ... (sdpMatrixOf G α)`
belongs to `admissibleCostSet n` and reproduces `tildeQ`, `tildeQT`, `tildeQBar`, `tildeQTBar`, and
`conjDrift` identically when paired with `γ.dyn`. -/
theorem sdpRecoveredCost_mem_and_tilde_eq {α : Fin k → ℝ}
    (hα : α ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε) :
    let γ₂' := sdpRecoveredCost γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar
      (sdpMatrixOf G α)
    let γ' : LQGCoefficients n := ⟨γ.dyn, γ₂'⟩
    γ₂' ∈ admissibleCostSet n ∧ γ'.tildeQ = γ.tildeQ ∧ γ'.tildeQT = γ.tildeQT ∧
      γ'.tildeQBar = γ.tildeQBar ∧ γ'.tildeQTBar = γ.tildeQTBar ∧ γ'.conjDrift = γ.conjDrift := by
  let KSub := LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B γ.dyn.A γ.conjDrift
    γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar))
  let R' := sdpMatrixOf G α
  have hvec_mem : R'.vec ∈ KSub := by
    rw [vec_sdpMatrixOf]
    exact Submodule.sum_mem KSub fun i _ ↦ Submodule.smul_mem KSub (α i) (G i).2
  rw [LinearMap.mem_ker, mulVecLin_apply, sdpConstraintMatrix_mulVec_vec_eq_zero_iff] at hvec_mem
  rcases hvec_mem with ⟨hR'_symm, hdrift, hsymQ, hsymQT, hsymQBar, hsymQTBar⟩
  rw [mem_sdpFeasibleSet_iff] at hα
  rcases hα with ⟨hgeQ, hgeQT, hgeQBar, hgeQTBar, hgeR'⟩
  have hB_det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B hγ.1)
  have hBt_det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1)
  have hR'_pd : R'.PosDef := posDef_of_isSymm_of_loewnerGE_smul_one hR'_symm hε hgeR'
  have hR'_det := (Matrix.isUnit_iff_isUnit_det _).mp hR'_pd.isUnit
  have hpsd {tC : Matrix (Fin n) (Fin n) ℝ} (hsym : R' * tC * γ.dyn.B = γ.dyn.Bᵀ * tCᵀ * R')
      (hge : LoewnerGE ((γ.dyn.Bᵀ)⁻¹ * R' * tC) 0) :
      ((γ.dyn.Bᵀ)⁻¹ * R' * tC).PosSemidef :=
    (loewnerGE_zero_iff_posSemidef_of_isSymm (isSymm_recovered_cost hB_det hR'_symm hsym)).mp hge
  have htilde (tC : Matrix (Fin n) (Fin n) ℝ) :
      R'⁻¹ * γ.dyn.Bᵀ * ((γ.dyn.Bᵀ)⁻¹ * R' * tC) = tC := by
    calc
      R'⁻¹ * γ.dyn.Bᵀ * ((γ.dyn.Bᵀ)⁻¹ * R' * tC)
        = R'⁻¹ * (γ.dyn.Bᵀ * (γ.dyn.Bᵀ)⁻¹) * R' * tC := by simp only [Matrix.mul_assoc]
      _ = (R'⁻¹ * R') * tC := by rw [Matrix.mul_nonsing_inv _ hBt_det, Matrix.mul_one]
      _ = tC := by rw [Matrix.nonsing_inv_mul _ hR'_det, Matrix.one_mul]
  have hconj : R'⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * R' = γ.conjDrift := by
    calc
      R'⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * R'
        = R'⁻¹ * (γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * R') := by simp only [Matrix.mul_assoc]
      _ = R'⁻¹ * (R' * γ.conjDrift) := by rw [hdrift]
      _ = (R'⁻¹ * R') * γ.conjDrift := by rw [Matrix.mul_assoc]
      _ = γ.conjDrift := by rw [Matrix.nonsing_inv_mul _ hR'_det, Matrix.one_mul]
  exact ⟨⟨hR'_pd, hpsd hsymQ hgeQ, hpsd hsymQT hgeQT, hpsd hsymQBar hgeQBar,
      hpsd hsymQTBar hgeQTBar⟩,
    htilde γ.tildeQ, htilde γ.tildeQT, htilde γ.tildeQBar, htilde γ.tildeQTBar, hconj⟩

/-- Specialization of `sdpRecoveredCost_mem_and_tilde_eq` to `sdpMinimizer hγ hε G`. -/
theorem sdpRecoveredCost_sdpMinimizer_mem_and_tilde_eq :
    let γ₂' := sdpRecoveredCost γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar
      (sdpMatrixOf G (sdpMinimizer hγ hε G))
    let γ' : LQGCoefficients n := ⟨γ.dyn, γ₂'⟩
    γ₂' ∈ admissibleCostSet n ∧ γ'.tildeQ = γ.tildeQ ∧ γ'.tildeQT = γ.tildeQT ∧
      γ'.tildeQBar = γ.tildeQBar ∧ γ'.tildeQTBar = γ.tildeQTBar ∧ γ'.conjDrift = γ.conjDrift :=
  sdpRecoveredCost_mem_and_tilde_eq hγ hε G (sdpMinimizer_mem hγ hε G)

end SDPMinimizer

end Papers.arxiv_2606_09302
