module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tue Do, Daniel Alabi, "Diffusion
   Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs",
   arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.ProperCone
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Matrix.PosDef

/-!
# Covariance Primal SDP, Conic Dual, Gap Formula, and Strong Duality

This module formalizes the primal and dual semidefinite programs, exact gap formula, and
Slater strong duality theorem of Section 5 (`\label{sec:primal-dual}`, `\label{thm:dual}`) of
*Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
(`arXiv:2610.28991v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Primal and dual semidefinite programs (`\label{eq:primal}`, `\label{eq:dual}`)**:
   column shift `shiftCol`, primal Schur block `blockF`, dual multiplier block `dualZ`,
   strict scalar-shift feasibility `blockF_posDef_of_scalar`, objectives `primalObj` and
   `dualObj`, feasibility predicates `PrimalFeasible` and `DualFeasible`, and values
   `primalVal` and `dualVal`.
2. **Block-trace identity, exact gap formula, and weak duality (`\label{eq:gap}`)**:
   `trace_dualZ_mul_blockF`, `primalObj_sub_dualObj_eq`, `primalObj_sub_dualObj_nonneg`, and
   `dualObj_le_primalObj`.
3. **Conic realization and Slater strong duality (`\label{thm:dual}`)**:
   explicit primal and dual Slater witnesses over `ProperCone.psdCone` and a finite product PSD
   cone, `strong_duality_and_attainment`, and `primalVal_eq_dualVal`.

## Main declarations

* `Papers.«arxiv-2610.28991».shiftCol`, `Papers.«arxiv-2610.28991».blockF`,
  `Papers.«arxiv-2610.28991».dualZ`, `Papers.«arxiv-2610.28991».blockF_posDef_of_scalar`.
* `Papers.«arxiv-2610.28991».primalObj`, `Papers.«arxiv-2610.28991».dualObj`,
  `Papers.«arxiv-2610.28991».PrimalFeasible`, `Papers.«arxiv-2610.28991».DualFeasible`,
  `Papers.«arxiv-2610.28991».primalVal`, `Papers.«arxiv-2610.28991».dualVal`.
* `Papers.«arxiv-2610.28991».trace_dualZ_mul_blockF`,
  `Papers.«arxiv-2610.28991».primalObj_sub_dualObj_eq`,
  `Papers.«arxiv-2610.28991».dualObj_le_primalObj`,
  `Papers.«arxiv-2610.28991».strong_duality_and_attainment`,
  `Papers.«arxiv-2610.28991».primalVal_eq_dualVal`.

## Source correspondence

* Section 5 (`\label{sec:primal-dual}`, `\label{eq:primal}`, `\label{thm:dual}`,
  `\label{eq:dual}`, `\label{eq:gap}`).
-/

public section

open Real Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2610_28991

/-! ### 1. Block matrices, primal and dual objectives, and feasibility -/

section ProgramDefs

variable {d : ℕ}

/-- Column matrix representation $s \in \mathbb{R}^{d \times 1}$ of a Euclidean shift vector
`s : EuclideanSpace ℝ (Fin d)`. -/
def shiftCol (s : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) Unit ℝ :=
  Matrix.of fun i _ ↦ s.ofLp i

/-- Definitional unfolding of `shiftCol`. -/
lemma shiftCol_def (s : EuclideanSpace ℝ (Fin d)) :
    shiftCol s = Matrix.of fun i _ ↦ s.ofLp i := by rw [shiftCol]

/-- Entry evaluation formula for `shiftCol`. -/
@[simp, grind =]
lemma shiftCol_apply (s : EuclideanSpace ℝ (Fin d)) (i : Fin d) (u : Unit) :
    shiftCol s i u = s.ofLp i := by simp [shiftCol_def]

@[simp]
lemma shiftCol_zero : shiftCol (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i ⟨⟩; simp

/-- Outer product identity $s s^{\mathsf{T}} = \mathrm{vecMulVec}(s, s)$ for `shiftCol`. -/
lemma shiftCol_mul_transpose_eq_vecMulVec (s : EuclideanSpace ℝ (Fin d)) :
    shiftCol s * (shiftCol s)ᵀ = Matrix.vecMulVec s.ofLp s.ofLp := by
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Inner product identity $b^{\mathsf{T}} s = \langle b, s \rangle$ for `shiftCol`. -/
lemma transpose_mul_shiftCol_eq (b s : EuclideanSpace ℝ (Fin d)) :
    (shiftCol b)ᵀ * shiftCol s = Matrix.of fun _ _ ↦ ⟪b, s⟫ := by
  ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- Trace of the outer product `(shiftCol b) * (shiftCol s)ᵀ` equals `⟪b, s⟫`. -/
lemma trace_shiftCol_mul_transpose (b s : EuclideanSpace ℝ (Fin d)) :
    (shiftCol b * (shiftCol s)ᵀ).trace = ⟪b, s⟫ := by
  simp [Matrix.trace, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- Trace of the inner product `(shiftCol b)ᵀ * shiftCol s` equals `⟪b, s⟫`. -/
lemma trace_transpose_mul_shiftCol (b s : EuclideanSpace ℝ (Fin d)) :
    ((shiftCol b)ᵀ * shiftCol s).trace = ⟪b, s⟫ := by
  rw [transpose_mul_shiftCol_eq]; simp [Matrix.trace]

/-- Primal Schur-complement block matrix
$F(\rho, s, S) = \begin{bmatrix} S & s \\ s^{\mathsf{T}} & \rho \end{bmatrix}$. -/
def blockF (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks S (shiftCol s) (shiftCol s)ᵀ (Matrix.of fun _ _ ↦ ρ)

/-- Definitional unfolding of `blockF`. -/
lemma blockF_def (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    blockF ρ s S = Matrix.fromBlocks S (shiftCol s) (shiftCol s)ᵀ (Matrix.of fun _ _ ↦ ρ) := by
  rw [blockF]

@[simp, grind =]
lemma blockF_apply_inl_inl (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockF ρ s S (.inl i) (.inl j) = S i j := by simp [blockF_def]

@[simp, grind =]
lemma blockF_apply_inl_inr (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (u : Unit) :
    blockF ρ s S (.inl i) (.inr u) = s.ofLp i := by simp [blockF_def]

@[simp, grind =]
lemma blockF_apply_inr_inl (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (u : Unit) (i : Fin d) :
    blockF ρ s S (.inr u) (.inl i) = s.ofLp i := by simp [blockF_def]

@[simp, grind =]
lemma blockF_apply_inr_inr (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (u v : Unit) :
    blockF ρ s S (.inr u) (.inr v) = ρ := by simp [blockF_def]

/-- Symmetry of `blockF ρ s S` whenever `S` is symmetric. -/
lemma isSymm_blockF {ρ : ℝ} {s : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) : (blockF ρ s S).IsSymm := by
  rw [blockF_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hS.eq, Matrix.transpose_transpose]
  congr 1

/-- Hermitian symmetry of `blockF ρ s S` whenever `S` is Hermitian. -/
lemma isHermitian_blockF {ρ : ℝ} {s : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : (blockF ρ s S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockF (Matrix.isHermitian_iff_isSymm.mp hS))

/-- Strict positive definiteness of `blockF ρ s (c • 1)` whenever `0 < c` and $\|s\|^2 < c \rho$. -/
theorem blockF_posDef_of_scalar {ρ c : ℝ} (hc : 0 < c)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ ^ 2 < c * ρ) :
    (blockF ρ s (c • 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_blockF (by simp)) fun v hv ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ v (.inl i)
  let t : ℝ := v (.inr ())
  have hmul_inl : ∀ i : Fin d,
      (blockF ρ s (c • 1)).mulVec v (.inl i) = c * v (.inl i) + s.ofLp i * t := fun i ↦ by
    have hdiag : ∑ x : Fin d, (c • (1 : Matrix (Fin d) (Fin d) ℝ)) i x * v (.inl x) =
        c * v (.inl i) := by simp [Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, blockF_apply_inl_inl, blockF_apply_inl_inr, t]
    rw [hdiag]
  have hmul_inr : (blockF ρ s (c • 1)).mulVec v (.inr ()) = ⟪s, u⟫ + ρ * t := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, blockF_apply_inr_inl, blockF_apply_inr_inr,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u, t]
    exact congrArg (· + ρ * t) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hquad : star v ⬝ᵥ (blockF ρ s (c • 1)).mulVec v =
      c * ‖u‖ ^ 2 + 2 * t * ⟪s, u⟫ + ρ * t ^ 2 := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, hmul_inl, hmul_inr,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u, t]
    have hsum_inl : ∑ i : Fin d, v (.inl i) * (c * v (.inl i) + s.ofLp i * v (.inr ())) =
        c * ∑ i : Fin d, v (.inl i) ^ 2 + v (.inr ()) * ⟪s, u⟫ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, u]; ring
    rw [hsum_inl]; ring
  rw [hquad]
  by_cases ht : t = 0
  · have hu : u ≠ 0 := fun hu0 ↦ hv <| funext fun k ↦ by
      rcases k with i | ⟨⟩
      · exact congrFun (congrArg WithLp.ofLp hu0) i
      · exact ht
    have hun : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [ht]; nlinarith
  · have hcs : |t * ⟪s, u⟫| ≤ |t| * (‖s‖ * ‖u‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm s u) (abs_nonneg t)
    have hlow : -(|t| * (‖s‖ * ‖u‖)) ≤ t * ⟪s, u⟫ := (abs_le.mp hcs).1
    have hsq1 : 0 ≤ c * (‖u‖ - |t| * ‖s‖ / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hmargin : 0 < (ρ - ‖s‖ ^ 2 / c) * t ^ 2 :=
      mul_pos (sub_pos.mpr ((div_lt_iff₀ hc).mpr (hs.trans_eq (mul_comm c ρ))))
        (sq_pos_of_ne_zero ht)
    have hcomp : c * ‖u‖ ^ 2 - 2 * (|t| * (‖s‖ * ‖u‖)) + ρ * t ^ 2 =
        c * (‖u‖ - |t| * ‖s‖ / c) ^ 2 + (ρ - ‖s‖ ^ 2 / c) * t ^ 2 := by
      have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
      field_simp [hc.ne']; nlinarith [htsq]
    nlinarith

/-- Dual block multiplier matrix
$Z = \begin{bmatrix} A & b \\ b^{\mathsf{T}} & \gamma \end{bmatrix}$. -/
def dualZ (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (shiftCol b) (shiftCol b)ᵀ (Matrix.of fun _ _ ↦ γ)

/-- Definitional unfolding of `dualZ`. -/
lemma dualZ_def (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    dualZ A b γ = Matrix.fromBlocks A (shiftCol b) (shiftCol b)ᵀ (Matrix.of fun _ _ ↦ γ) := by
  rw [dualZ]

@[simp, grind =]
lemma dualZ_apply_inl_inl (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (i j : Fin d) : dualZ A b γ (.inl i) (.inl j) = A i j := by simp [dualZ_def]

@[simp, grind =]
lemma dualZ_apply_inl_inr (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (i : Fin d) (u : Unit) : dualZ A b γ (.inl i) (.inr u) = b.ofLp i := by simp [dualZ_def]

@[simp, grind =]
lemma dualZ_apply_inr_inl (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (u : Unit) (i : Fin d) : dualZ A b γ (.inr u) (.inl i) = b.ofLp i := by simp [dualZ_def]

@[simp, grind =]
lemma dualZ_apply_inr_inr (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (u v : Unit) : dualZ A b γ (.inr u) (.inr v) = γ := by simp [dualZ_def]

/-- Symmetry of `dualZ A b γ` whenever `A` is symmetric. -/
lemma isSymm_dualZ {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : (dualZ A b γ).IsSymm := by
  rw [dualZ_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_transpose]
  congr 1

/-- Hermitian symmetry of `dualZ A b γ` whenever `A` is Hermitian. -/
lemma isHermitian_dualZ {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : (dualZ A b γ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dualZ (Matrix.isHermitian_iff_isSymm.mp hA) b γ)

/-- Any symmetric `(Fin d ⊕ Unit) × (Fin d ⊕ Unit)` matrix is of the form `dualZ A b γ`. -/
lemma eq_dualZ_of_isSymm {M : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} (hM : M.IsSymm) :
    M = dualZ M.toBlocks₁₁ (WithLp.toLp 2 fun i ↦ M (.inl i) (.inr ()))
      (M (.inr ()) (.inr ())) := by
  ext a b; rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
  · simp only [dualZ_apply_inl_inl]; rfl
  · simp
  · simp only [dualZ_apply_inr_inl]; exact congrFun (congrFun hM (.inl j)) (.inr ())
  · simp

/-- Primal quadratic loss objective $\langle W, S \rangle = \mathrm{tr}(W S)$. -/
def primalObj (W S : Matrix (Fin d) (Fin d) ℝ) : ℝ := (W * S).trace

/-- Definitional unfolding of `primalObj`. -/
lemma primalObj_def (W S : Matrix (Fin d) (Fin d) ℝ) :
    primalObj W S = (W * S).trace := by rw [primalObj]

/-- For symmetric `W`, `primalObj W S` equals the Frobenius trace pairing `(Wᵀ * S).trace`. -/
lemma primalObj_eq_trace_transpose_mul {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    primalObj W S = (Wᵀ * S).trace := by rw [primalObj_def, hW.eq]

/-- Dual objective $\eta\,\mathrm{tr}(H) - 2\sum_j b_j^{\mathsf{T}} s_j - \rho\sum_j \gamma_j$. -/
noncomputable def dualObj {ι : Type*} [Fintype ι] (η ρ : ℝ)
    (s b : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  η * H.trace - 2 * ∑ j, ⟪b j, s j⟫ - ρ * ∑ j, γ j

/-- Definitional unfolding of `dualObj`. -/
lemma dualObj_def {ι : Type*} [Fintype ι] (η ρ : ℝ) (s b : ι → EuclideanSpace ℝ (Fin d))
    (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    dualObj η ρ s b γ H = η * H.trace - 2 * ∑ j, ⟪b j, s j⟫ - ρ * ∑ j, γ j := by rw [dualObj]

/-- Primal feasibility in the covariance SDP: $S - \eta I \succeq 0$ and
$F(\rho, s_j, S) \succeq 0$ for all $j$. -/
def PrimalFeasible {ι : Type*} (ρ η : ℝ) (s : ι → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (S - η • 1).PosSemidef ∧ ∀ j, (blockF ρ (s j) S).PosSemidef

/-- Definitional unfolding of `PrimalFeasible`. -/
lemma primalFeasible_def {ι : Type*} (ρ η : ℝ) (s : ι → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible ρ η s S =
      ((S - η • 1).PosSemidef ∧ ∀ j, (blockF ρ (s j) S).PosSemidef) := by rw [PrimalFeasible]

/-- Characterization of `PrimalFeasible`. -/
@[simp, grind =]
lemma primalFeasible_iff {ι : Type*} (ρ η : ℝ) (s : ι → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible ρ η s S ↔
      (S - η • 1).PosSemidef ∧ ∀ j, (blockF ρ (s j) S).PosSemidef := by rw [primalFeasible_def]

/-- Any primal feasible matrix with $\eta \ge 0$ is positive semidefinite. -/
lemma PrimalFeasible.posSemidef {ι : Type*} {ρ η : ℝ} (hη : 0 ≤ η)
    {s : ι → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : PrimalFeasible ρ η s S) : S.PosSemidef :=
  (sub_add_cancel S (η • 1)).symm ▸ hS.1.add (Matrix.PosSemidef.one.smul hη)

/-- Any primal feasible matrix with positive floor $\eta > 0$ is positive definite. -/
lemma PrimalFeasible.posDef {ι : Type*} {ρ η : ℝ} (hη : 0 < η)
    {s : ι → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : PrimalFeasible ρ η s S) : S.PosDef :=
  (sub_add_cancel S (η • 1)).symm ▸
    Matrix.PosDef.posSemidef_add hS.1 (Matrix.PosDef.one.smul hη)

/-- Dual feasibility in the conic dual SDP: $Z_j = \begin{bmatrix} A_j & b_j \\ b_j^{\mathsf{T}} &
\gamma_j \end{bmatrix} \succeq 0$, $H \succeq 0$, and $\sum_j A_j + H = W$. -/
def DualFeasible {ι : Type*} [Fintype ι] (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ j, (dualZ (A j) (b j) (γ j)).PosSemidef) ∧ H.PosSemidef ∧ (∑ j, A j + H = W)

/-- Definitional unfolding of `DualFeasible`. -/
lemma dualFeasible_def {ι : Type*} [Fintype ι] (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : DualFeasible W A b γ H =
      ((∀ j, (dualZ (A j) (b j) (γ j)).PosSemidef) ∧ H.PosSemidef ∧ (∑ j, A j + H = W)) := by
  rw [DualFeasible]

/-- Characterization of `DualFeasible`. -/
@[simp, grind =]
lemma dualFeasible_iff {ι : Type*} [Fintype ι] (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : DualFeasible W A b γ H ↔
      (∀ j, (dualZ (A j) (b j) (γ j)).PosSemidef) ∧ H.PosSemidef ∧ (∑ j, A j + H = W) := by
  rw [dualFeasible_def]

/-- Primal optimal value $v_\eta(\rho)$ as the infimum of `primalObj W S` over primal feasible
matrices `S`. -/
noncomputable def primalVal {ι : Type*} (W : Matrix (Fin d) (Fin d) ℝ) (ρ η : ℝ)
    (s : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ S : Matrix (Fin d) (Fin d) ℝ, PrimalFeasible ρ η s S ∧ r = primalObj W S}

/-- Definitional unfolding of `primalVal`. -/
lemma primalVal_def {ι : Type*} (W : Matrix (Fin d) (Fin d) ℝ) (ρ η : ℝ)
    (s : ι → EuclideanSpace ℝ (Fin d)) : primalVal W ρ η s =
      sInf {r : ℝ | ∃ S : Matrix (Fin d) (Fin d) ℝ,
        PrimalFeasible ρ η s S ∧ r = primalObj W S} := by rw [primalVal]

/-- Dual optimal value $d_\eta(\rho)$ as the supremum of `dualObj η ρ s b γ H` over dual
feasible tuples `(A, b, γ, H)`. -/
noncomputable def dualVal {ι : Type*} [Fintype ι] (W : Matrix (Fin d) (Fin d) ℝ) (ρ η : ℝ)
    (s : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
    (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ),
    DualFeasible W A b γ H ∧ r = dualObj η ρ s b γ H}

/-- Definitional unfolding of `dualVal`. -/
lemma dualVal_def {ι : Type*} [Fintype ι] (W : Matrix (Fin d) (Fin d) ℝ) (ρ η : ℝ)
    (s : ι → EuclideanSpace ℝ (Fin d)) : dualVal W ρ η s =
      sSup {r : ℝ | ∃ (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
        (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ),
        DualFeasible W A b γ H ∧ r = dualObj η ρ s b γ H} := by rw [dualVal]

end ProgramDefs

/-! ### 2. Block-trace identity, exact gap formula, and weak duality -/

section GapAndWeakDuality

variable {d : ℕ}

/-- Exact block-trace identity:
$\mathrm{tr}(Z F(\rho, s, S)) = \mathrm{tr}(A S) + 2 \langle b, s \rangle + \gamma \rho$. -/
theorem trace_dualZ_mul_blockF (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (γ ρ : ℝ) (s : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    (dualZ A b γ * blockF ρ s S).trace = (A * S).trace + 2 * ⟪b, s⟫ + γ * ρ := by
  rw [dualZ_def, blockF_def, Matrix.fromBlocks_multiply]
  have htr : ∀ (M₁₁ : Matrix (Fin d) (Fin d) ℝ) (M₁₂ : Matrix (Fin d) Unit ℝ)
      (M₂₁ : Matrix Unit (Fin d) ℝ) (M₂₂ : Matrix Unit Unit ℝ),
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).trace = M₁₁.trace + M₂₂.trace := fun _ _ _ _ ↦ by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr, Matrix.trace_add, Matrix.trace_add, trace_shiftCol_mul_transpose,
    trace_transpose_mul_shiftCol]
  have h22 : ((Matrix.of fun _ _ : Unit ↦ γ) * Matrix.of fun _ _ : Unit ↦ ρ).trace = γ * ρ := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h22]; ring

/-- Exact primal-dual gap identity whenever $\sum_j A_j + H = W$:
`primalObj W S - dualObj η ρ s b γ H = ∑ j, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace
  + (H * (S - η • 1)).trace`. -/
theorem primalObj_sub_dualObj_eq {ι : Type*} [Fintype ι] {W H : Matrix (Fin d) (Fin d) ℝ}
    {A : ι → Matrix (Fin d) (Fin d) ℝ} (hsum : ∑ j, A j + H = W)
    (η ρ : ℝ) (s b : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    primalObj W S - dualObj η ρ s b γ H =
      ∑ j, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace + (H * (S - η • 1)).trace := by
  rw [primalObj_def, dualObj_def, ← hsum, Matrix.add_mul, Matrix.trace_add,
    Finset.sum_mul, Matrix.trace_sum]
  simp_rw [trace_dualZ_mul_blockF, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hH : (H * (S - η • 1)).trace = (H * S).trace - η * H.trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
  rw [hH]; ring

/-- Nonnegativity of the primal-dual gap for every feasible primal-dual pair. -/
theorem primalObj_sub_dualObj_nonneg {ι : Type*} [Fintype ι]
    {W H S : Matrix (Fin d) (Fin d) ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ}
    {b s : ι → EuclideanSpace ℝ (Fin d)} {γ : ι → ℝ} {ρ η : ℝ}
    (hP : PrimalFeasible ρ η s S) (hD : DualFeasible W A b γ H) :
    0 ≤ primalObj W S - dualObj η ρ s b γ H := by
  rw [primalObj_sub_dualObj_eq hD.2.2]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ (hD.1 j).trace_mul_nonneg (hP.2 j))
    (hD.2.1.trace_mul_nonneg hP.1)

/-- Weak duality: `dualObj η ρ s b γ H ≤ primalObj W S` for every feasible primal-dual pair. -/
theorem dualObj_le_primalObj {ι : Type*} [Fintype ι]
    {W H S : Matrix (Fin d) (Fin d) ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ}
    {b s : ι → EuclideanSpace ℝ (Fin d)} {γ : ι → ℝ} {ρ η : ℝ}
    (hP : PrimalFeasible ρ η s S) (hD : DualFeasible W A b γ H) :
    dualObj η ρ s b γ H ≤ primalObj W S :=
  sub_nonneg.mp (primalObj_sub_dualObj_nonneg hP hD)

end GapAndWeakDuality

/-! ### 3. Conic realization, Slater conditions, and strong duality -/

section ConicDuality

private noncomputable def piPsdCone (ι : Type*) (d : ℕ) :
    ProperCone ℝ (PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)) where
  carrier := {X | ∀ j, (X j).toMatrix.PosSemidef}
  add_mem' {X Y} hX hY j := by
    change (X j + Y j).toMatrix.PosSemidef; rw [map_add]; exact (hX j).add (hY j)
  zero_mem' j := by
    change (0 : Matrix.SymmFrobenius (Fin d ⊕ Unit)).toMatrix.PosSemidef
    rw [map_zero]; exact Matrix.PosSemidef.zero
  smul_mem' c {X} hX j := by
    change ((c : ℝ) • X j).toMatrix.PosSemidef; rw [map_smul]; exact (hX j).smul c.2
  isClosed' := by
    have hset : {X : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) |
        ∀ j, (X j).toMatrix.PosSemidef} =
        ⋂ j : ι, {X | X j ∈ ProperCone.psdCone (Fin d ⊕ Unit)} := by ext X; simp
    rw [hset]
    exact isClosed_iInter fun j ↦
      (ProperCone.psdCone (Fin d ⊕ Unit)).isClosed.preimage (PiLp.continuous_apply 2 _ j)

@[simp]
private lemma mem_piPsdCone_iff {ι : Type*} {d : ℕ}
    {X : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)} :
    X ∈ piPsdCone ι d ↔ ∀ j, (X j).toMatrix.PosSemidef := by
  change (X ∈ ({Y | ∀ j, (Y j).toMatrix.PosSemidef} : Set _)) ↔ _; exact Iff.rfl

private theorem innerDual_piPsdCone (ι : Type*) [Fintype ι] (d : ℕ) :
    ProperCone.innerDual
      (piPsdCone ι d : Set (PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit))) =
      piPsdCone ι d := by
  classical
  ext Y; rw [ProperCone.mem_innerDual, mem_piPsdCone_iff]
  refine ⟨fun h j ↦ ?_, fun hY X hX ↦ ?_⟩
  · rw [← ProperCone.mem_psdCone_iff, ← ProperCone.innerDual_psdCone (Fin d ⊕ Unit),
      ProperCone.mem_innerDual]
    intro B hB
    let X : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) := PiLp.single 2 j B
    have hX : X ∈ piPsdCone ι d := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa [X] using hB
      · simp [X, hkj, Matrix.PosSemidef.zero]
    have hpos : 0 ≤ inner ℝ X Y := h hX
    rw [PiLp.inner_apply, Finset.sum_eq_single j] at hpos
    · simpa [X] using hpos
    · intro k _ hkj; simp [X, hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · change 0 ≤ inner ℝ X Y; rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ ProperCone.inner_nonneg_of_mem_psdCone (hX j) (hY j)

private theorem mem_interior_piPsdCone_iff {ι : Type*} [Finite ι] {d : ℕ}
    {X : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)} :
    X ∈ interior
      (piPsdCone ι d : Set (PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit))) ↔
      ∀ j, (X j).toMatrix.PosDef := by
  let _ := Fintype.ofFinite ι
  let e : (PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)) ≃ₜ
      (ι → Matrix.SymmFrobenius (Fin d ⊕ Unit)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)).toHomeomorph
  have hpre : (piPsdCone ι d : Set (PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit))) =
      e ⁻¹' Set.univ.pi (fun _ ↦
        (ProperCone.psdCone (Fin d ⊕ Unit) : Set (Matrix.SymmFrobenius (Fin d ⊕ Unit)))) := by
    ext Y; simp [e]
  rw [hpre, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ, Set.mem_pi]
  exact ⟨fun h j ↦ ProperCone.mem_interior_psdCone_iff.mp (h j (Set.mem_univ j)),
    fun h j _ ↦ ProperCone.mem_interior_psdCone_iff.mpr (h j)⟩

private def embedTopLeftFun {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) :
    Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.fromBlocks X.toMatrix 0 0 0) (by
    ext a b; rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
    · exact X.toMatrix_apply_comm j i
    all_goals rfl)

private lemma toMatrix_embedTopLeftFun {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) :
    (embedTopLeftFun X).toMatrix = Matrix.fromBlocks X.toMatrix 0 0 0 := rfl

private noncomputable def embedTopLeftCLM (d : ℕ) :
    Matrix.SymmFrobenius (Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := embedTopLeftFun
      map_add' X Y := by
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [map_add, toMatrix_embedTopLeftFun, toMatrix_embedTopLeftFun, toMatrix_embedTopLeftFun,
          map_add, Matrix.fromBlocks_add]; simp
      map_smul' r X := by
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [RingHom.id_apply, map_smul, toMatrix_embedTopLeftFun, toMatrix_embedTopLeftFun,
          map_smul, Matrix.fromBlocks_smul]; simp }

@[simp]
private lemma toMatrix_embedTopLeftCLM (d : ℕ) (X : Matrix.SymmFrobenius (Fin d)) :
    (embedTopLeftCLM d X).toMatrix = Matrix.fromBlocks X.toMatrix 0 0 0 := rfl

private noncomputable def topLeftCLM (d : ℕ) :
    Matrix.SymmFrobenius (Fin d ⊕ Unit) →L[ℝ] Matrix.SymmFrobenius (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun Y := Matrix.SymmFrobenius.ofIsSymm Y.toMatrix.toBlocks₁₁ (by
        ext i j; exact Y.toMatrix_apply_comm (.inl j) (.inl i))
      map_add' Y₁ Y₂ := by apply Matrix.SymmFrobenius.toMatrix_injective; ext i j; rfl
      map_smul' r Y := by apply Matrix.SymmFrobenius.toMatrix_injective; ext i j; rfl }

@[simp]
private lemma toMatrix_topLeftCLM (d : ℕ) (Y : Matrix.SymmFrobenius (Fin d ⊕ Unit)) :
    (topLeftCLM d Y).toMatrix = Y.toMatrix.toBlocks₁₁ := rfl

private lemma inner_embedTopLeftCLM (d : ℕ) (X : Matrix.SymmFrobenius (Fin d))
    (Y : Matrix.SymmFrobenius (Fin d ⊕ Unit)) :
    inner ℝ (embedTopLeftCLM d X) Y = inner ℝ X (topLeftCLM d Y) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
    toMatrix_embedTopLeftCLM, toMatrix_topLeftCLM]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y.toMatrix, Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

private noncomputable def conicMap (ι : Type*) [Fintype ι] (d : ℕ) :
    WithLp 2 (Matrix.SymmFrobenius (Fin d) ×
      PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)) →L[ℝ]
      PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun p := WithLp.toLp 2 fun j ↦ p.snd j - embedTopLeftCLM d p.fst
      map_add' p q := by ext j; simp [map_add, sub_add_sub_comm]
      map_smul' r p := by ext j; simp [map_smul, smul_sub] }

@[simp]
private lemma conicMap_apply (ι : Type*) [Fintype ι] (d : ℕ)
    (p : WithLp 2 (Matrix.SymmFrobenius (Fin d) ×
      PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit))) (j : ι) :
    (conicMap ι d p) j = p.snd j - embedTopLeftCLM d p.fst := by
  change (WithLp.toLp 2 fun k ↦ p.snd k - embedTopLeftCLM d p.fst) j = _; rfl

private lemma adjoint_conicMap_apply (ι : Type*) [Fintype ι] (d : ℕ)
    (y : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)) :
    (conicMap ι d).adjoint y = WithLp.toLp 2 (-∑ j : ι, topLeftCLM d (y j), y) := by
  apply ext_inner_left ℝ; intro p
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, WithLp.prod_inner_apply]
  have hsum : ∑ j : ι, inner ℝ (conicMap ι d p j) (y j) =
      inner ℝ p.snd y - ∑ j : ι, inner ℝ p.fst (topLeftCLM d (y j)) := by
    simp only [conicMap_apply, inner_sub_left, Finset.sum_sub_distrib, inner_embedTopLeftCLM]
    rw [PiLp.inner_apply]
  rw [hsum, inner_neg_right, ← inner_sum]
  change inner ℝ p.snd y - inner ℝ p.fst (∑ j : ι, topLeftCLM d (y j)) =
    -(inner ℝ p.fst (∑ j : ι, topLeftCLM d (y j))) + inner ℝ p.snd y; ring

private noncomputable def blockFSymm {d : ℕ} (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) : Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm (blockF ρ s S) (isSymm_blockF hS)

private noncomputable def dualZSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm (dualZ A b γ) (isSymm_dualZ hA b γ)

private lemma hasPrimalSlater_conic {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (s : ι → EuclideanSpace ℝ (Fin d)) :
    let K := (ProperCone.psdCone (Fin d)).prodLp (piPsdCone ι d)
    let b_rhs : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
      WithLp.toLp 2 fun j ↦ blockFSymm ρ (s j) (Matrix.isSymm_one.smul η)
    K.HasPrimalSlater (conicMap ι d) b_rhs := by
  let c₀ : ℝ := 1 + ∑ j : ι, ‖s j‖ ^ 2 / ρ
  have hc₀ : 0 < c₀ := by
    have hsum : 0 ≤ ∑ j : ι, ‖s j‖ ^ 2 / ρ :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) hρ.le
    linarith
  have hc_pos : 0 < η + c₀ := by linarith
  have hlt : ∀ j : ι, ‖s j‖ ^ 2 < (η + c₀) * ρ := fun j ↦ by
    have hle : ‖s j‖ ^ 2 / ρ ≤ ∑ k : ι, ‖s k‖ ^ 2 / ρ :=
      Finset.single_le_sum (f := fun k ↦ ‖s k‖ ^ 2 / ρ)
        (fun k _ ↦ div_nonneg (sq_nonneg _) hρ.le) (Finset.mem_univ j)
    exact (div_lt_iff₀ hρ).mp (by linarith)
  let X₀ := Matrix.SymmFrobenius.ofIsSymm (c₀ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Matrix.isSymm_one.smul c₀)
  let Z : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
    WithLp.toLp 2 fun j ↦ blockFSymm ρ (s j) (Matrix.isSymm_one.smul (η + c₀))
  refine ⟨WithLp.toLp 2 (X₀, Z), ?_, ?_⟩
  · rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
      mem_interior_piPsdCone_iff]
    exact ⟨Matrix.PosDef.one.smul hc₀, fun j ↦ blockF_posDef_of_scalar hc_pos (hlt j)⟩
  · ext j a b; rcases a with i | ⟨⟩ <;> rcases b with k | ⟨⟩ <;> simp [X₀, Z, blockFSymm, add_smul]

private lemma posDef_dualZ_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    (dualZ M 0 1).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_dualZ hM.isHermitian 0 1) fun v hv ↦ ?_
  let u : Fin d → ℝ := fun i ↦ v (.inl i)
  have hquad : star v ⬝ᵥ (dualZ M 0 1).mulVec v = u ⬝ᵥ M.mulVec u + v (.inr ()) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, dualZ_apply_inl_inl, dualZ_apply_inl_inr,
      dualZ_apply_inr_inl, dualZ_apply_inr_inr, WithLp.ofLp_zero, Pi.zero_apply, zero_mul,
      add_zero, one_mul, Finset.sum_const_zero, u]; ring
  rw [hquad]
  by_cases hu : u = 0
  · have ht : v (.inr ()) ≠ 0 := fun ht0 ↦ hv <| funext fun k ↦ by
      rcases k with i | ⟨⟩
      · exact congrFun hu i
      · exact ht0
    rw [hu, Matrix.mulVec_zero, dotProduct_zero, zero_add]; exact sq_pos_of_ne_zero ht
  · have hMu : 0 < u ⬝ᵥ M.mulVec u := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu
    exact add_pos_of_pos_of_nonneg hMu (sq_nonneg _)

private lemma hasDualSlater_conic {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) :
    let K := (ProperCone.psdCone (Fin d)).prodLp (piPsdCone ι d)
    let W_symm := Matrix.SymmFrobenius.ofIsSymm W (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian)
    let c : WithLp 2 (Matrix.SymmFrobenius (Fin d) ×
        PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)) := WithLp.toLp 2 (W_symm, 0)
    K.HasDualSlater (conicMap ι d) c := by
  let W_symm := Matrix.SymmFrobenius.ofIsSymm W (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian)
  let α : ℝ := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
  have hα_pos : 0 < α := by positivity
  let y : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
    WithLp.toLp 2 fun _ ↦ -dualZSymm (W_symm.isSymm_toMatrix.smul α) 0 1
  refine ⟨y, ?_⟩
  rw [ProperCone.innerDual_prodLp, ProperCone.innerDual_psdCone, innerDual_piPsdCone,
    ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
    mem_interior_piPsdCone_iff, adjoint_conicMap_apply]
  refine ⟨?_, fun j ↦ ?_⟩
  · let coeff : ℝ := ((Fintype.card ι : ℝ) + 2) / (2 * ((Fintype.card ι : ℝ) + 1))
    have hcoeff_pos : 0 < coeff := by positivity
    have htop : ∀ j : ι, (topLeftCLM d (y j)).toMatrix = -(α • W) := fun j ↦ by
      ext i k; simp [y, dualZSymm, W_symm, Matrix.toBlocks₁₁]
    have heq : (WithLp.toLp 2 (W_symm,
          (0 : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit))) -
        WithLp.toLp 2 (-∑ j : ι, topLeftCLM d (y j), y)).fst.toMatrix = coeff • W := by
      change (W_symm - (-∑ j : ι, topLeftCLM d (y j))).toMatrix = coeff • W
      rw [sub_neg_eq_add, map_add, map_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      simp_rw [htop]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg,
        smul_smul, ← neg_smul]
      conv_lhs => arg 1; rw [← one_smul ℝ W]
      rw [← add_smul]; congr 1
      have hden : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
      dsimp [α, coeff]; field_simp; ring
    rw [heq]; exact hW.smul hcoeff_pos
  · have heq : ((WithLp.toLp 2 (W_symm,
          (0 : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit))) -
        WithLp.toLp 2 (-∑ j : ι, topLeftCLM d (y j), y)).snd j).toMatrix =
        dualZ (α • W) 0 1 := by
      change (0 - y j).toMatrix = dualZ (α • W) 0 1; simp [y, dualZSymm, W_symm]
    rw [heq]; exact posDef_dualZ_zero (hW.smul hα_pos)

/-- **Strong duality, attainment, and zero complementary slackness**:
for finite index type `ι`, positive-definite weight $W \succ 0$, privacy budget $\rho > 0$,
noise floor $\eta \ge 0$, and arbitrary shifts $s_j \in \mathbb{R}^d$, both the primal and
dual SDPs attain their optima, their values coincide, and optimal feasible solutions satisfy
termwise zero complementary slackness. -/
theorem strong_duality_and_attainment {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (s : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (A : ι → Matrix (Fin d) (Fin d) ℝ)
      (b : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ),
      PrimalFeasible ρ η s S ∧ DualFeasible W A b γ H ∧
      primalObj W S = dualObj η ρ s b γ H ∧
      (H * (S - η • 1)).trace = 0 ∧
      (∀ j, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace = 0) ∧
      IsLeast {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ,
        PrimalFeasible ρ η s S' ∧ r = primalObj W S'} (primalObj W S) ∧
      IsGreatest {r : ℝ | ∃ (A' : ι → Matrix (Fin d) (Fin d) ℝ)
        (b' : ι → EuclideanSpace ℝ (Fin d)) (γ' : ι → ℝ) (H' : Matrix (Fin d) (Fin d) ℝ),
        DualFeasible W A' b' γ' H' ∧ r = dualObj η ρ s b' γ' H'} (dualObj η ρ s b γ H) ∧
      primalVal W ρ η s = dualVal W ρ η s ∧
      primalVal W ρ η s = primalObj W S ∧
      dualVal W ρ η s = dualObj η ρ s b γ H := by
  let K := (ProperCone.psdCone (Fin d)).prodLp (piPsdCone ι d)
  let W_symm := Matrix.SymmFrobenius.ofIsSymm W (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian)
  let b_rhs : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) :=
    WithLp.toLp 2 fun j ↦ blockFSymm ρ (s j) (Matrix.isSymm_one.smul η)
  let c : WithLp 2 (Matrix.SymmFrobenius (Fin d) ×
      PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit)) := WithLp.toLp 2 (W_symm, 0)
  obtain ⟨_, _, _, x, y, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (hasPrimalSlater_conic hρ hη s) (hasDualSlater_conic (ι := ι) hW)
  let S : Matrix (Fin d) (Fin d) ℝ := x.fst.toMatrix + η • 1
  have hS_feas : PrimalFeasible ρ η s S := by
    have hx_mem : x ∈ K := hxOpt.1.1
    have hx_eq : conicMap ι d x = b_rhs := hxOpt.1.2
    rw [ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff] at hx_mem
    refine ⟨by simpa [S] using hx_mem.1, fun j ↦ ?_⟩
    have hxj : (x.snd j).toMatrix.PosSemidef := mem_piPsdCone_iff.mp hx_mem.2 j
    have hcon : (x.snd j).toMatrix = blockF ρ (s j) S := by
      have hj := congrArg (fun z : PiLp 2 fun _ : ι ↦ Matrix.SymmFrobenius (Fin d ⊕ Unit) ↦
        (z j).toMatrix) hx_eq
      rw [conicMap_apply, map_sub, toMatrix_embedTopLeftCLM, sub_eq_iff_eq_add] at hj
      rw [hj]; ext a c'
      rcases a with i | ⟨⟩ <;> rcases c' with k | ⟨⟩ <;> simp [b_rhs, blockFSymm, S, add_comm]
    rwa [← hcon]
  let A : ι → Matrix (Fin d) (Fin d) ℝ := fun j ↦ (-(y j).toMatrix).toBlocks₁₁
  let b : ι → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 fun i ↦ (-(y j).toMatrix) (.inl i) (.inr ())
  let γ : ι → ℝ := fun j ↦ (-(y j).toMatrix) (.inr ()) (.inr ())
  let H : Matrix (Fin d) (Fin d) ℝ := W + ∑ j : ι, (y j).toMatrix.toBlocks₁₁
  have hdualZ_eq : ∀ j, dualZ (A j) (b j) (γ j) = -(y j).toMatrix := fun j ↦
    (eq_dualZ_of_isSymm (y j).isSymm_toMatrix.neg).symm
  have hD_feas : DualFeasible W A b γ H := by
    have hy_mem : c - (conicMap ι d).adjoint y ∈ ProperCone.innerDual (K : Set _) := hyOpt.1
    rw [ProperCone.innerDual_prodLp, ProperCone.innerDual_psdCone, innerDual_piPsdCone,
      ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff, mem_piPsdCone_iff,
      adjoint_conicMap_apply] at hy_mem
    refine ⟨fun j ↦ by rw [hdualZ_eq j]; simpa [c] using hy_mem.2 j, ?_, ?_⟩
    · have hH_eq : (c - WithLp.toLp 2 (-∑ j : ι, topLeftCLM d (y j), y)).fst.toMatrix = H := by
        change (W_symm - (-∑ j : ι, topLeftCLM d (y j))).toMatrix = H
        simp [W_symm, H, sub_neg_eq_add]
      rw [← hH_eq]; exact hy_mem.1
    · ext i k; simp [A, H, Matrix.toBlocks₁₁, Matrix.sum_apply]
  have hgap_zero : primalObj W S - dualObj η ρ s b γ H = 0 := by
    have hc_val : inner ℝ c x = primalObj W S - η * W.trace := by
      rw [WithLp.prod_inner_apply, inner_zero_left, add_zero,
        Matrix.SymmFrobenius.inner_eq_trace_mul]
      have hC_eq : c.ofLp.1.toMatrix = W := by simp [c, W_symm]
      have hX_eq : x.ofLp.1.toMatrix = S - η • 1 := by simp [S]
      rw [hC_eq, hX_eq, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, primalObj_def]
    have hb_val : inner ℝ b_rhs y = dualObj η ρ s b γ H - η * W.trace := by
      rw [PiLp.inner_apply]
      have hterm : ∀ j : ι, inner ℝ (b_rhs j) (y j) =
          -((dualZ (A j) (b j) (γ j) * blockF ρ (s j) (η • 1)).trace) := fun j ↦ by
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, ← neg_neg (y j).toMatrix, ← hdualZ_eq j,
          Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]; rfl
      simp_rw [hterm, Finset.sum_neg_distrib, trace_dualZ_mul_blockF, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      have hA_sum : ∑ j : ι, (A j * (η • 1)).trace = η * (W.trace - H.trace) := by
        have hsumA : ∑ j : ι, A j = W - H := eq_sub_of_add_eq hD_feas.2.2
        simp_rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
          ← Finset.mul_sum, ← Matrix.trace_sum, hsumA, Matrix.trace_sub]
      rw [hA_sum, dualObj_def]; ring
    have hval_eq : inner ℝ c x = inner ℝ b_rhs y :=
      sub_eq_zero.mp ((ProperCone.sub_inner_eq_inner_dualSlack hxOpt.1).trans hcompl)
    linarith
  have heq_obj : primalObj W S = dualObj η ρ s b γ H := sub_eq_zero.mp hgap_zero
  have hslack_sum : ∑ j : ι, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace +
      (H * (S - η • 1)).trace = 0 := by
    rw [← primalObj_sub_dualObj_eq hD_feas.2.2, hgap_zero]
  have hterm_nonneg : ∀ j : ι, 0 ≤ (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace :=
    fun j ↦ (hD_feas.1 j).trace_mul_nonneg (hS_feas.2 j)
  have hH_nonneg : 0 ≤ (H * (S - η • 1)).trace := hD_feas.2.1.trace_mul_nonneg hS_feas.1
  have hsum_nonneg : 0 ≤ ∑ j : ι, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace :=
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
  have hslack_H : (H * (S - η • 1)).trace = 0 := by linarith
  have hslack_sum_zero : ∑ j : ι, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace = 0 := by
    linarith
  have hslack_j : ∀ j : ι, (dualZ (A j) (b j) (γ j) * blockF ρ (s j) S).trace = 0 := fun j ↦
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp hslack_sum_zero)
      j (Finset.mem_univ j)
  have hleast : IsLeast {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ,
      PrimalFeasible ρ η s S' ∧ r = primalObj W S'} (primalObj W S) :=
    ⟨⟨S, hS_feas, rfl⟩, fun _ ⟨_, hS', h⟩ ↦ h ▸ heq_obj ▸ dualObj_le_primalObj hS' hD_feas⟩
  have hgreatest : IsGreatest {r : ℝ | ∃ (A' : ι → Matrix (Fin d) (Fin d) ℝ)
      (b' : ι → EuclideanSpace ℝ (Fin d)) (γ' : ι → ℝ) (H' : Matrix (Fin d) (Fin d) ℝ),
      DualFeasible W A' b' γ' H' ∧ r = dualObj η ρ s b' γ' H'} (dualObj η ρ s b γ H) :=
    ⟨⟨A, b, γ, H, hD_feas, rfl⟩,
      fun _ ⟨_, _, _, _, hD', h⟩ ↦ h ▸ heq_obj ▸ dualObj_le_primalObj hS_feas hD'⟩
  have hpVal : primalVal W ρ η s = primalObj W S := by rw [primalVal_def]; exact hleast.csInf_eq
  have hdVal : dualVal W ρ η s = dualObj η ρ s b γ H := by
    rw [dualVal_def]; exact hgreatest.csSup_eq
  exact ⟨S, A, b, γ, H, hS_feas, hD_feas, heq_obj, hslack_H, hslack_j, hleast, hgreatest,
    hpVal.trans (heq_obj.trans hdVal.symm), hpVal, hdVal⟩

/-- Strong duality equality `primalVal W ρ η s = dualVal W ρ η s` whenever $W \succ 0$,
$\rho > 0$, $\eta \ge 0$, and the shift index type `ι` is finite. -/
theorem primalVal_eq_dualVal {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (s : ι → EuclideanSpace ℝ (Fin d)) :
    primalVal W ρ η s = dualVal W ρ η s :=
  (strong_duality_and_attainment hW hρ hη s).choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1

end ConicDuality

end Papers.arxiv_2610_28991
