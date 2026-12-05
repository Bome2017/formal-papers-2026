module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröeder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Multi-Criteria Inverse Robustness in Radiotherapy Planning Using
   Semidefinite Programming", arXiv:2601.17750 (v1), https://arxiv.org/abs/2601.17750. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Papers.arxiv_2601_17750.Scalarization
public import Papers.arxiv_2601_17750.IntervalMatrix
public import Papers.arxiv_2601_17750.SDPRelaxation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Criteria Radiotherapy SDP Relaxation and Sparse Border Nonnegativity

This module formalizes under standard Lean axioms the radiotherapy multi-criteria semidefinite
programming (SDP) relaxation, its block matrix construction on `Unit ⊕ IRVarIdx n`, the sparse
border-nonnegative SDP relaxation, convexity of both feasible sets, and exact rank-one equivalence
with the inverse-robust QCQP from `arXiv:2601.17750v1`:

- **Radiotherapy SDP block structure**: decision-variable index type
  `IRVarIdx n := (n ⊕ n) ⊕ Unit`, coordinate and bilinear-product extraction maps (`sdpXPos`,
  `sdpXNeg`, `sdpRob`, `sdpUPos`, `sdpUNeg`, `sdpRobDiag`), homogenized rank-one vector and matrix
  lifts (`irLiftVec`, `irRankOneLift`), explicit symmetric constraint and objective matrices
  (`irSDPConMatrix`, `irSDPObjMatrix`, `irSDPRobMatrix`, `irSDPObjMatrixAll`,
  `irSDPWeightedMatrix`), and box-bound matrix encoding (`matInner_irSDPConMatrix_boxBounds`).
- **Inverse-robust family to QCQP objective & Pareto-front equivalence**: set-valued scaling utility
  `scaledUncertaintyUtility`, exact recovery `scaledUncertaintyUtility_scaledUncertaintySet`,
  joint feasibility equivalence (`mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP`),
  and exact equality of `Multiobjective.paretoFront` and `Multiobjective.weakParetoFront`
  (`paretoFront_invRob_scaledUncertaintyFamily_eq_irQCQP`,
  `weakParetoFront_invRob_scaledUncertaintyFamily_eq_irQCQP`).
- **SDP and sparse-SDP weighted-sum scalarization and completeness**: weak, classical, and strict
  Pareto efficiency of minimizers of `matInner (irSDPWeightedMatrix w G)` over both
  `irSDPFeasibleSet` and `irSDPSparseFeasibleSet`, together with full convex weighted-sum
  completeness for weak Pareto efficiency and Geoffrion proper efficiency.
- **Section 2.5 diagonal-bound discrepancy and sharp complementarity repair**: proof that
  `Z (Sum.inr (posVar j)) (Sum.inr (posVar j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)` and
  `Z (Sum.inr (negVar j)) (Sum.inr (negVar j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)` hold on rank-one
  lifts under complementarity `x_+ ⊙ x_- = 0` (`diag_sq_le_max_sq_of_compl`,
  `irRankOneLift_diag_sq_le_of_compl`), explicit Pareto-optimal counterexample showing failure on
  the unreduced split QCQP (`unreduced_split_qcqp_violates_diag_bound`), and non-rank-one SDP
  feasible witnesses on `Fin 1` and `Fin 2`.

## Main declarations

- `Papers.arxiv_2601_17750.scaledUncertaintyUtility`,
  `Papers.arxiv_2601_17750.scaledUncertaintyUtility_scaledUncertaintySet`,
  `Papers.arxiv_2601_17750.mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP`,
  `Papers.arxiv_2601_17750.paretoFront_invRob_scaledUncertaintyFamily_eq_irQCQP`,
  `Papers.arxiv_2601_17750.weakParetoFront_invRob_scaledUncertaintyFamily_eq_irQCQP`.
- `Papers.arxiv_2601_17750.IRVarIdx`, `Papers.arxiv_2601_17750.irLiftVec`,
  `Papers.arxiv_2601_17750.irRankOneLift`, `Papers.arxiv_2601_17750.irSDPConMatrix`,
  `Papers.arxiv_2601_17750.matInner_irSDPConMatrix_boxBounds`,
  `Papers.arxiv_2601_17750.irSDPObjMatrix`, `Papers.arxiv_2601_17750.irSDPRobMatrix`,
  `Papers.arxiv_2601_17750.irSDPObjMatrixAll`, `Papers.arxiv_2601_17750.irSDPWeightedMatrix`.
- `Papers.arxiv_2601_17750.irSDPFeasibleSet`, `Papers.arxiv_2601_17750.irSDPSparseFeasibleSet`,
  `Papers.arxiv_2601_17750.irSDPObj`, `Papers.arxiv_2601_17750.convexOn_irSDPObj`,
  `Papers.arxiv_2601_17750.convex_irSDPFeasibleSet`,
  `Papers.arxiv_2601_17750.convex_irSDPSparseFeasibleSet`,
  `Papers.arxiv_2601_17750.irRankOneLift_mem_irSDPFeasibleSet`,
  `Papers.arxiv_2601_17750.irRankOneLift_mem_irSDPSparseFeasibleSet`,
  `Papers.arxiv_2601_17750.isWeaklyEfficient_of_isMinOn_irSDPWeightedMatrix`,
  `Papers.arxiv_2601_17750.isEfficient_of_isMinOn_irSDPWeightedMatrix_pos`,
  `Papers.arxiv_2601_17750.isStrictlyEfficient_of_unique_isMinOn_irSDPWeightedMatrix`,
  `Papers.arxiv_2601_17750.isWeaklyEfficient_of_isMinOn_irSDPSparseWeightedMatrix`,
  `Papers.arxiv_2601_17750.isEfficient_of_isMinOn_irSDPSparseWeightedMatrix_pos`,
  `Papers.arxiv_2601_17750.isStrictlyEfficient_of_unique_isMinOn_irSDPSparseWeightedMatrix`,
  and the four convex weighted-sum completeness theorems in `Papers.arxiv_2601_17750`
  (`isWeaklyEfficient_irSDPFeasibleSet_iff_exists_nonneg_sum_one_isMinOn`,
  `isWeaklyEfficient_irSDPSparseFeasibleSet_iff_exists_nonneg_sum_one_isMinOn`,
  `isGeoffrionProperlyEfficient_irSDPFeasibleSet_iff_exists_pos_weights_sum_one_isMinOn`,
  `isGeoffrionProperlyEfficient_irSDPSparseFeasibleSet_iff_exists_pos_weights_sum_one_isMinOn`).
- `Papers.arxiv_2601_17750.diag_sq_le_max_sq_of_compl`,
  `Papers.arxiv_2601_17750.irRankOneLift_diag_sq_le_of_compl`,
  `Papers.arxiv_2601_17750.unreduced_split_qcqp_violates_diag_bound`,
  `Papers.arxiv_2601_17750.exists_nontrivial_nonRankOne_mem_irSDPFeasibleSet`,
  `Papers.arxiv_2601_17750.exists_fin2_nonRankOne_mem_irSDPFeasibleSet`.

## Source correspondence

Anchored to `IntervalMatricesInRadiotherapyPlanning.tex`
(`arXiv:2601.17750v1`):

- Section 2.4 (`\eqref{eq:invrobsetupbegin}`–`\eqref{eq:myqcqp}`, lines 340–376):
  `scaledUncertaintyUtility`, `scaledUncertaintyUtility_scaledUncertaintySet`,
  `mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP`,
  `paretoFront_invRob_scaledUncertaintyFamily_eq_irQCQP`,
  `weakParetoFront_invRob_scaledUncertaintyFamily_eq_irQCQP`.
- Section 2.5 (`\eqref{eq:sdpconmat}`, `\eqref{eq:sdpobjmat}`, `\eqref{eq:sdprmat}`,
  lines 447–494) and Section 5 sparse border nonnegativity (lines 685–686): `IRVarIdx`,
  `sdpXPos`, `sdpXNeg`, `sdpRob`, `sdpUPos`, `sdpUNeg`, `sdpRobDiag`, `irLiftVec`,
  `irRankOneLift`, `irSDPConMatrix`, `matInner_irSDPConMatrix_boxBounds`, `irSDPObjMatrix`,
  `irSDPRobMatrix`, `irSDPObjMatrixAll`, `irSDPWeightedMatrix`, `irSDPFeasibleSet`,
  `irSDPSparseFeasibleSet`, `irSDPObj`, `convexOn_irSDPObj`,
  `irRankOneLift_mem_irSDPFeasibleSet`, `matInner_irSDPWeightedMatrix`,
  `isWeaklyEfficient_of_isMinOn_irSDPWeightedMatrix`,
  `isEfficient_of_isMinOn_irSDPWeightedMatrix_pos`,
  `isStrictlyEfficient_of_unique_isMinOn_irSDPWeightedMatrix`,
  `isWeaklyEfficient_of_isMinOn_irSDPSparseWeightedMatrix`,
  `isEfficient_of_isMinOn_irSDPSparseWeightedMatrix_pos`,
  `isStrictlyEfficient_of_unique_isMinOn_irSDPSparseWeightedMatrix`,
  `isWeaklyEfficient_irSDPFeasibleSet_iff_exists_nonneg_sum_one_isMinOn`,
  `isWeaklyEfficient_irSDPSparseFeasibleSet_iff_exists_nonneg_sum_one_isMinOn`,
  `isGeoffrionProperlyEfficient_irSDPFeasibleSet_iff_exists_pos_weights_sum_one_isMinOn`,
  `isGeoffrionProperlyEfficient_irSDPSparseFeasibleSet_iff_exists_pos_weights_sum_one_isMinOn`,
  `diag_sq_le_max_sq_of_compl`, `irRankOneLift_diag_sq_le_of_compl`,
  `unreduced_split_qcqp_violates_diag_bound`,
  `exists_nontrivial_nonRankOne_mem_irSDPFeasibleSet`,
  `exists_fin2_nonRankOne_mem_irSDPFeasibleSet`.

## Formalization Notes

In `arXiv:2601.17750v1`, Section 2.5 (lines 487–489), the paper states that the box constraints
`ℓ ≤ x_+ - x_- ≤ u` imply `(x_+ j) ^ 2 ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)` and
`(x_- j) ^ 2 ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)` for every solution of the unreduced split QCQP
`\eqref{eq:myqcqp}`. Without complementarity `x_+ j = 0 ∨ x_- j = 0` (or nonnegative-fluence
reduction `x_- = 0`), simultaneous positive shifts `x_+ j + c, x_- j + c` preserve `x_+ - x_-`
while growing `(x_+ j) ^ 2` arbitrarily (`unreduced_split_qcqp_violates_diag_bound`); under
complementarity `∀ j, x_+ j = 0 ∨ x_- j = 0`, both diagonal bounds hold sharply
(`diag_sq_le_max_sq_of_compl`, `irRankOneLift_diag_sq_le_of_compl`).
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open Matrix

/-! ### Multi-criteria radiotherapy SDP formulation and sparse border relaxation -/

section RadiotherapySDP

/-- Decision-variable index type `(n ⊕ n) ⊕ Unit` for the homogenized inverse-robust radiotherapy
QCQP and SDP relaxation, grouping positive beamlet parts `n`, negative beamlet parts `n`, and the
scalar robustness level `Unit`. -/
abbrev IRVarIdx (n : Type*) : Type _ := (n ⊕ n) ⊕ Unit

/-- Constructor embedding positive-part coordinate `j : n` into `IRVarIdx n`. -/
abbrev posVar {n : Type*} (j : n) : IRVarIdx n := Sum.inl (Sum.inl j)

/-- Constructor embedding negative-part coordinate `j : n` into `IRVarIdx n`. -/
abbrev negVar {n : Type*} (j : n) : IRVarIdx n := Sum.inl (Sum.inr j)

/-- Constructor for the robustness coordinate in `IRVarIdx n`. -/
abbrev robVar {n : Type*} : IRVarIdx n := Sum.inr ()

/-- Extraction of the linear positive-part vector `x_+` from the top border of an SDP matrix `Z`. -/
def sdpXPos {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : n → ℝ :=
  fun j ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inl j)))

theorem sdpXPos_def {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    sdpXPos Z = fun j ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inl j))) := rfl

@[simp, grind =]
theorem sdpXPos_apply {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ)
    (j : n) :
    sdpXPos Z j = Z (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inl j))) := rfl

/-- Extraction of the linear negative-part vector `x_-` from the top border of an SDP matrix `Z`. -/
def sdpXNeg {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : n → ℝ :=
  fun j ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inr j)))

theorem sdpXNeg_def {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    sdpXNeg Z = fun j ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inr j))) := rfl

@[simp, grind =]
theorem sdpXNeg_apply {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ)
    (j : n) :
    sdpXNeg Z j = Z (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inr j))) := rfl

/-- Extraction of the linear robustness coordinate `r` from the top border of an SDP matrix `Z`. -/
def sdpRob {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : ℝ :=
  Z (Sum.inl ()) (Sum.inr (Sum.inr ()))

theorem sdpRob_def {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    sdpRob Z = Z (Sum.inl ()) (Sum.inr (Sum.inr ())) := rfl

/-- Extraction of the bilinear product column `(r * x_+)` from the robustness column of `Z`. -/
def sdpUPos {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : n → ℝ :=
  fun j ↦ Z (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inr (Sum.inr ()))

theorem sdpUPos_def {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    sdpUPos Z = fun j ↦ Z (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inr (Sum.inr ())) := rfl

@[simp, grind =]
theorem sdpUPos_apply {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ)
    (j : n) :
    sdpUPos Z j = Z (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inr (Sum.inr ())) := rfl

/-- Extraction of the bilinear product column `(r * x_-)` from the robustness column of `Z`. -/
def sdpUNeg {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : n → ℝ :=
  fun j ↦ Z (Sum.inr (Sum.inl (Sum.inr j))) (Sum.inr (Sum.inr ()))

theorem sdpUNeg_def {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    sdpUNeg Z = fun j ↦ Z (Sum.inr (Sum.inl (Sum.inr j))) (Sum.inr (Sum.inr ())) := rfl

@[simp, grind =]
theorem sdpUNeg_apply {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ)
    (j : n) :
    sdpUNeg Z j = Z (Sum.inr (Sum.inl (Sum.inr j))) (Sum.inr (Sum.inr ())) := rfl

/-- Extraction of the diagonal squared-robustness entry `Z (Sum.inr robVar) (Sum.inr robVar)`. -/
def sdpRobDiag {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : ℝ :=
  Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

theorem sdpRobDiag_def {n : Type*} (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    sdpRobDiag Z = Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := rfl

/-- Homogenized coordinate vector `(1, x_+, x_-, r)` on `Unit ⊕ IRVarIdx n`. -/
def irLiftVec {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) : Unit ⊕ IRVarIdx n → ℝ :=
  homogVec 1 (Sum.elim (Sum.elim xPos xNeg) (fun _ ↦ r))

theorem irLiftVec_def {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    irLiftVec xPos xNeg r = homogVec 1 (Sum.elim (Sum.elim xPos xNeg) (fun _ ↦ r)) := rfl

@[simp, grind =]
theorem irLiftVec_inl {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) (u : Unit) :
    irLiftVec xPos xNeg r (Sum.inl u) = 1 := rfl

@[simp, grind =]
theorem irLiftVec_posVar {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) (j : n) :
    irLiftVec xPos xNeg r (Sum.inr (Sum.inl (Sum.inl j))) = xPos j := rfl

@[simp, grind =]
theorem irLiftVec_negVar {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) (j : n) :
    irLiftVec xPos xNeg r (Sum.inr (Sum.inl (Sum.inr j))) = xNeg j := rfl

@[simp, grind =]
theorem irLiftVec_robVar {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) (u : Unit) :
    irLiftVec xPos xNeg r (Sum.inr (Sum.inr u)) = r := rfl

/-- Rank-one outer-product lift `z zᵀ` of `(x_+, x_-, r)` into symmetric matrices on
`Unit ⊕ IRVarIdx n`. -/
def irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ :=
  Matrix.vecMulVec (irLiftVec xPos xNeg r) (irLiftVec xPos xNeg r)

theorem irRankOneLift_def {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    irRankOneLift xPos xNeg r =
      Matrix.vecMulVec (irLiftVec xPos xNeg r) (irLiftVec xPos xNeg r) := rfl

private theorem unit_default : (default : Unit) = () := rfl

@[simp]
theorem sdpXPos_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    sdpXPos (irRankOneLift xPos xNeg r) = xPos := by
  ext j; simp [irRankOneLift_def, Matrix.vecMulVec_apply]

@[simp]
theorem sdpXNeg_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    sdpXNeg (irRankOneLift xPos xNeg r) = xNeg := by
  ext j; simp [irRankOneLift_def, Matrix.vecMulVec_apply]

@[simp]
theorem sdpRob_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    sdpRob (irRankOneLift xPos xNeg r) = r := by
  simp [sdpRob_def, irRankOneLift_def, Matrix.vecMulVec_apply]

@[simp]
theorem sdpUPos_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    sdpUPos (irRankOneLift xPos xNeg r) = r • xPos := by
  ext j; simp [irRankOneLift_def, Matrix.vecMulVec_apply, mul_comm]

@[simp]
theorem sdpUNeg_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    sdpUNeg (irRankOneLift xPos xNeg r) = r • xNeg := by
  ext j; simp [irRankOneLift_def, Matrix.vecMulVec_apply, mul_comm]

@[simp]
theorem sdpRobDiag_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    sdpRobDiag (irRankOneLift xPos xNeg r) = r ^ 2 := by
  simp [sdpRobDiag_def, irRankOneLift_def, Matrix.vecMulVec_apply, sq]

/-- Every rank-one lift `irRankOneLift xPos xNeg r` is symmetric. -/
theorem isSymm_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    (irRankOneLift xPos xNeg r).IsSymm :=
  isSymm_vecMulVec _

/-- Every rank-one lift `irRankOneLift xPos xNeg r` is positive semidefinite. -/
theorem posSemidef_irRankOneLift {n : Type*} (xPos xNeg : n → ℝ) (r : ℝ) :
    (irRankOneLift xPos xNeg r).PosSemidef :=
  posSemidef_vecMulVec _

/-- Symmetric block constraint matrix $M_i$ on `Unit ⊕ IRVarIdx n` encoding the $i$-th bilinear
inverse-robustness constraint with prefactor $2^{-1}$. -/
noncomputable def irSDPConMatrix {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (i : m) : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of fun row col ↦
    match row, col with
    | Sum.inl _, Sum.inl _ => -2 * b_c i
    | Sum.inl _, Sum.inr (Sum.inl (Sum.inl j)) => A_c i j
    | Sum.inl _, Sum.inr (Sum.inl (Sum.inr j)) => -A_c i j
    | Sum.inl _, Sum.inr (Sum.inr _) => b_δ i
    | Sum.inr (Sum.inl (Sum.inl j)), Sum.inl _ => A_c i j
    | Sum.inr (Sum.inl (Sum.inl j)), Sum.inr (Sum.inr _) => A_δ i j
    | Sum.inr (Sum.inl (Sum.inr j)), Sum.inl _ => -A_c i j
    | Sum.inr (Sum.inl (Sum.inr j)), Sum.inr (Sum.inr _) => A_δ i j
    | Sum.inr (Sum.inr _), Sum.inl _ => b_δ i
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl (Sum.inl j)) => A_δ i j
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl (Sum.inr j)) => A_δ i j
    | _, _ => 0

/-- Symmetric block objective matrix $M_0^c$ on `Unit ⊕ IRVarIdx n` encoding the $c$-th clinical
linear objective $(G(x_+ - x_-))_c$ with prefactor $2^{-1}$. -/
noncomputable def irSDPObjMatrix {k n : Type*} (G : Matrix k n ℝ) (c : k) :
    Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of fun row col ↦
    match row, col with
    | Sum.inl _, Sum.inr (Sum.inl (Sum.inl j)) => G c j
    | Sum.inl _, Sum.inr (Sum.inl (Sum.inr j)) => -G c j
    | Sum.inr (Sum.inl (Sum.inl j)), Sum.inl _ => G c j
    | Sum.inr (Sum.inl (Sum.inr j)), Sum.inl _ => -G c j
    | _, _ => 0

/-- Symmetric block objective matrix $M_0^{k+1}$ on `Unit ⊕ IRVarIdx n` encoding the negated
robustness objective $-r$ with prefactor $2^{-1}$. -/
noncomputable def irSDPRobMatrix (n : Type*) :
    Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of fun row col ↦
    match row, col with
    | Sum.inl _, Sum.inr (Sum.inr _) => -1
    | Sum.inr (Sum.inr _), Sum.inl _ => -1
    | _, _ => 0

/-- Combined objective matrix family `k ⊕ Unit → Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ`
pairing clinical objective matrices `irSDPObjMatrix G` with `irSDPRobMatrix n`. -/
noncomputable def irSDPObjMatrixAll {k n : Type*} (G : Matrix k n ℝ) :
    k ⊕ Unit → Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ :=
  Sum.elim (irSDPObjMatrix G) (fun _ ↦ irSDPRobMatrix n)

theorem irSDPObjMatrixAll_def {k n : Type*} (G : Matrix k n ℝ) :
    irSDPObjMatrixAll G = Sum.elim (irSDPObjMatrix G) (fun _ ↦ irSDPRobMatrix n) := rfl

@[simp, grind =]
theorem irSDPObjMatrixAll_inl {k n : Type*} (G : Matrix k n ℝ) (c : k) :
    irSDPObjMatrixAll G (Sum.inl c) = irSDPObjMatrix G c := rfl

@[simp, grind =]
theorem irSDPObjMatrixAll_inr {k n : Type*} (G : Matrix k n ℝ) (u : Unit) :
    irSDPObjMatrixAll G (Sum.inr u) = irSDPRobMatrix n := rfl

/-- Weighted-sum scalarization matrix $\sum_c w_c M_0^c$ over `k ⊕ Unit`. -/
noncomputable def irSDPWeightedMatrix {k n : Type*} [Fintype k] (w : k ⊕ Unit → ℝ)
    (G : Matrix k n ℝ) : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ :=
  ∑ c, w c • irSDPObjMatrixAll G c

theorem irSDPWeightedMatrix_def {k n : Type*} [Fintype k] (w : k ⊕ Unit → ℝ)
    (G : Matrix k n ℝ) :
    irSDPWeightedMatrix w G = ∑ c, w c • irSDPObjMatrixAll G c := rfl

/-- Symmetry of every constraint matrix `irSDPConMatrix A_c A_δ b_c b_δ i`. -/
theorem isSymm_irSDPConMatrix {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (i : m) : (irSDPConMatrix A_c A_δ b_c b_δ i).IsSymm := by
  ext r c
  rcases r with ⟨⟩ | (⟨j₁ | j₁⟩ | ⟨⟩) <;> rcases c with ⟨⟩ | (⟨j₂ | j₂⟩ | ⟨⟩) <;>
    simp [irSDPConMatrix]

/-- Symmetry of every clinical objective matrix `irSDPObjMatrix G c`. -/
theorem isSymm_irSDPObjMatrix {k n : Type*} (G : Matrix k n ℝ) (c : k) :
    (irSDPObjMatrix G c).IsSymm := by
  ext r col
  rcases r with ⟨⟩ | (⟨j₁ | j₁⟩ | ⟨⟩) <;> rcases col with ⟨⟩ | (⟨j₂ | j₂⟩ | ⟨⟩) <;>
    simp [irSDPObjMatrix]

/-- Symmetry of the robustness objective matrix `irSDPRobMatrix n`. -/
theorem isSymm_irSDPRobMatrix (n : Type*) : (irSDPRobMatrix n).IsSymm := by
  ext r col
  rcases r with ⟨⟩ | (⟨j₁ | j₁⟩ | ⟨⟩) <;> rcases col with ⟨⟩ | (⟨j₂ | j₂⟩ | ⟨⟩) <;>
    simp [irSDPRobMatrix]

/-- Symmetry of `irSDPObjMatrixAll G idx` for every `idx : k ⊕ Unit`. -/
theorem isSymm_irSDPObjMatrixAll {k n : Type*} (G : Matrix k n ℝ) (idx : k ⊕ Unit) :
    (irSDPObjMatrixAll G idx).IsSymm := by
  rcases idx with c | ⟨⟩
  · exact isSymm_irSDPObjMatrix G c
  · exact isSymm_irSDPRobMatrix n

/-- Exact trace inner product evaluation of `irSDPConMatrix` on any symmetric matrix `Z` with
normalized top-left entry `Z (Sum.inl ()) (Sum.inl ()) = 1`. -/
theorem matInner_irSDPConMatrix_of_isSymm {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (i : m)
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hSymm : Z.IsSymm) (h00 : Z (Sum.inl ()) (Sum.inl ()) = 1) :
    matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z =
      (A_c *ᵥ sdpXPos Z - A_c *ᵥ sdpXNeg Z + A_δ *ᵥ sdpUPos Z + A_δ *ᵥ sdpUNeg Z +
        sdpRob Z • b_δ - b_c) i := by
  have hXP : ∀ j, Z (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inl ()) = sdpXPos Z j := fun j ↦ by
    simpa [sdpXPos_def] using hSymm.apply (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inl j)))
  have hXN : ∀ j, Z (Sum.inr (Sum.inl (Sum.inr j))) (Sum.inl ()) = sdpXNeg Z j := fun j ↦ by
    simpa [sdpXNeg_def] using hSymm.apply (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inr j)))
  have hR : Z (Sum.inr (Sum.inr ())) (Sum.inl ()) = sdpRob Z := by
    simpa [sdpRob_def] using hSymm.apply (Sum.inl ()) (Sum.inr (Sum.inr ()))
  have hUP : ∀ j, Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl (Sum.inl j))) = sdpUPos Z j :=
    fun j ↦ by
      simpa [sdpUPos_def] using
        hSymm.apply (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inr (Sum.inr ()))
  have hUN : ∀ j, Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl (Sum.inr j))) = sdpUNeg Z j :=
    fun j ↦ by
      simpa [sdpUNeg_def] using
        hSymm.apply (Sum.inr (Sum.inl (Sum.inr j))) (Sum.inr (Sum.inr ()))
  rw [irSDPConMatrix, matInner_smul_left, matInner_eq_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, unit_default, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, h00, hXP, hXN, hR, hUP, hUN,
    sdpXPos_apply, sdpXNeg_apply, sdpRob_def, sdpUPos_apply, sdpUNeg_apply, Matrix.mulVec,
    dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    neg_mul, Finset.sum_neg_distrib]
  ring

/-- Exact trace inner product evaluation of `irSDPObjMatrix` on any symmetric matrix `Z`. -/
theorem matInner_irSDPObjMatrix_of_isSymm {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (c : k)
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} (hSymm : Z.IsSymm) :
    matInner (irSDPObjMatrix G c) Z = (G *ᵥ (sdpXPos Z - sdpXNeg Z)) c := by
  have hXP : ∀ j, Z (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inl ()) = sdpXPos Z j := fun j ↦ by
    simpa [sdpXPos_def] using hSymm.apply (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inl j)))
  have hXN : ∀ j, Z (Sum.inr (Sum.inl (Sum.inr j))) (Sum.inl ()) = sdpXNeg Z j := fun j ↦ by
    simpa [sdpXNeg_def] using hSymm.apply (Sum.inl ()) (Sum.inr (Sum.inl (Sum.inr j)))
  rw [irSDPObjMatrix, matInner_smul_left, matInner_eq_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, unit_default, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, hXP, hXN, sdpXPos_apply, sdpXNeg_apply,
    Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Exact trace inner product evaluation of `irSDPRobMatrix` on any symmetric matrix `Z`. -/
theorem matInner_irSDPRobMatrix_of_isSymm {n : Type*} [Fintype n]
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} (hSymm : Z.IsSymm) :
    matInner (irSDPRobMatrix n) Z = -sdpRob Z := by
  have hR : Z (Sum.inr (Sum.inr ())) (Sum.inl ()) = sdpRob Z := by
    simpa [sdpRob_def] using hSymm.apply (Sum.inl ()) (Sum.inr (Sum.inr ()))
  rw [irSDPRobMatrix, matInner_smul_left, matInner_eq_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, unit_default, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, hR, sdpRob_def]
  ring

/-- Exact rank-one identity equating `matInner (irSDPConMatrix ...) (irRankOneLift xPos xNeg r)`
with the $i$-th bilinear constraint residual of `irQCQPFeasibleSet`. -/
theorem matInner_irSDPConMatrix_irRankOneLift {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (i : m) (xPos xNeg : n → ℝ) (r : ℝ) :
    matInner (irSDPConMatrix A_c A_δ b_c b_δ i) (irRankOneLift xPos xNeg r) =
      (A_c *ᵥ xPos - A_c *ᵥ xNeg + r • (A_δ *ᵥ xPos) + r • (A_δ *ᵥ xNeg) + r • b_δ - b_c) i := by
  have h00 : irRankOneLift xPos xNeg r (Sum.inl ()) (Sum.inl ()) = 1 := by
    simp [irRankOneLift_def, Matrix.vecMulVec_apply]
  rw [matInner_irSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i (isSymm_irRankOneLift xPos xNeg r) h00]
  simp [Matrix.mulVec_smul]

/-- **Box-bound matrix encoding (Section 2.5, line 479)**: for any symmetric matrix `Z` with
`Z (Sum.inl ()) (Sum.inl ()) = 1`, the stacked constraint matrices for
`A_c = Matrix.fromRows 1 (-1)`, `A_δ = 0`, `b_c = Sum.elim u (-ℓ)`, `b_δ = 0` encode the box
constraints `ℓ ≤ sdpXPos Z - sdpXNeg Z ≤ u`. -/
theorem matInner_irSDPConMatrix_boxBounds {n : Type*} [Fintype n] [DecidableEq n]
    (ℓ u : n → ℝ) {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hSymm : Z.IsSymm) (h00 : Z (Sum.inl ()) (Sum.inl ()) = 1) :
    (∀ i : n ⊕ n,
      matInner (irSDPConMatrix (Matrix.fromRows (1 : Matrix n n ℝ) (-1)) 0
        (Sum.elim u (-ℓ)) 0 i) Z ≤ 0) ↔
      ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u := by
  simp only [matInner_irSDPConMatrix_of_isSymm _ _ _ _ _ hSymm h00, Matrix.zero_mulVec,
    smul_zero, add_zero, Sum.forall, Pi.sub_apply, Matrix.fromRows_mulVec, Matrix.one_mulVec,
    Matrix.neg_mulVec, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, sub_nonpos, Pi.le_def]
  exact ⟨fun ⟨hu, hℓ⟩ ↦ ⟨fun j ↦ by linarith [hℓ j], hu⟩,
    fun ⟨hℓ, hu⟩ ↦ ⟨hu, fun j ↦ by linarith [hℓ j]⟩⟩

/-- Multi-criteria objective vector `c ↦ matInner (irSDPObjMatrixAll G c) Z` of the radiotherapy
SDP relaxation over `k ⊕ Unit`. -/
noncomputable def irSDPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) : k ⊕ Unit → ℝ :=
  fun c ↦ matInner (irSDPObjMatrixAll G c) Z

theorem irSDPObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    irSDPObj G Z = fun c ↦ matInner (irSDPObjMatrixAll G c) Z := rfl

@[simp, grind =]
theorem irSDPObj_apply {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) (c : k ⊕ Unit) :
    irSDPObj G Z c = matInner (irSDPObjMatrixAll G c) Z := rfl

private lemma matInner_sum_left {ι m : Type*} [Fintype m] (s : Finset ι)
    (A : ι → Matrix m m ℝ) (B : Matrix m m ℝ) :
    matInner (∑ c ∈ s, A c) B = ∑ c ∈ s, matInner (A c) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matInner_add_left, ih, Finset.sum_insert ha]

/-- Pairing `irSDPWeightedMatrix w G` against `Z` reproduces the multi-objective weighted-sum
scalarization `Multiobjective.weightedObj w (irSDPObj G) Z`. -/
theorem matInner_irSDPWeightedMatrix {k n : Type*} [Fintype k] [Fintype n] (w : k ⊕ Unit → ℝ)
    (G : Matrix k n ℝ) (Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :
    matInner (irSDPWeightedMatrix w G) Z = Multiobjective.weightedObj w (irSDPObj G) Z := by
  rw [irSDPWeightedMatrix_def, matInner_sum_left, Multiobjective.weightedObj_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [matInner_smul_left, irSDPObj_apply]

/-- For any symmetric matrix `Z`, `irSDPObj G Z` evaluates to
`Sum.elim (G *ᵥ (sdpXPos Z - sdpXNeg Z)) (fun _ ↦ -sdpRob Z)`. -/
theorem irSDPObj_eq_of_isSymm {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} (hSymm : Z.IsSymm) :
    irSDPObj G Z = Sum.elim (G *ᵥ (sdpXPos Z - sdpXNeg Z)) (fun _ ↦ -sdpRob Z) := by
  ext idx
  rcases idx with c | ⟨⟩
  · rw [irSDPObj_apply, irSDPObjMatrixAll_inl, matInner_irSDPObjMatrix_of_isSymm G c hSymm]
    rfl
  · rw [irSDPObj_apply, irSDPObjMatrixAll_inr, matInner_irSDPRobMatrix_of_isSymm hSymm]
    rfl

/-- On a rank-one lift `irRankOneLift p.1 p.2.1 p.2.2`, the SDP objective `irSDPObj G` coincides
with the QCQP objective `irQCQPObj G p`. -/
@[simp]
theorem irSDPObj_irRankOneLift {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (p : (n → ℝ) × (n → ℝ) × ℝ) :
    irSDPObj G (irRankOneLift p.1 p.2.1 p.2.2) = irQCQPObj G p := by
  rw [irSDPObj_eq_of_isSymm G (isSymm_irRankOneLift p.1 p.2.1 p.2.2), irQCQPObj_def]
  simp

/-- Feasible set of the full entrywise-nonnegative radiotherapy multi-criteria SDP relaxation,
imposing positive semidefiniteness, homogenization normalization, constraint inequalities, beamlet
box bounds, entrywise nonnegativity `0 ≤ Z`, and the diagonal robustness bound
`sdpRobDiag Z ≤ 1`. -/
def irSDPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (ℓ u : n → ℝ) : Set (Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :=
  {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (IRVarIdx n)) Z = 1 ∧
    (∀ i, matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
    ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u ∧
    0 ≤ Z ∧ sdpRobDiag Z ≤ 1}

theorem irSDPFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u =
      {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (IRVarIdx n)) Z = 1 ∧
        (∀ i, matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u ∧
        0 ≤ Z ∧ sdpRobDiag Z ≤ 1} := rfl

@[simp, grind =]
theorem mem_irSDPFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} :
    Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      Z.PosSemidef ∧ matInner (homogConstMatrix (IRVarIdx n)) Z = 1 ∧
        (∀ i, matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u ∧
        0 ≤ Z ∧ sdpRobDiag Z ≤ 1 := Iff.rfl

/-- Sparse border-nonnegative SDP feasible set replacing full entrywise nonnegativity `0 ≤ Z` by
nonnegativity only on the first row/column and last column/row entries (`sdpXPos`, `sdpXNeg`,
`sdpRob`, `sdpUPos`, `sdpUNeg`) that interact directly with the constraint and objective data. -/
def irSDPSparseFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (ℓ u : n → ℝ) : Set (Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ) :=
  {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (IRVarIdx n)) Z = 1 ∧
    (∀ i, matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
    ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u ∧
    0 ≤ sdpXPos Z ∧ 0 ≤ sdpXNeg Z ∧ 0 ≤ sdpRob Z ∧ 0 ≤ sdpUPos Z ∧ 0 ≤ sdpUNeg Z ∧
    sdpRobDiag Z ≤ 1}

theorem irSDPSparseFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u =
      {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (IRVarIdx n)) Z = 1 ∧
        (∀ i, matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u ∧
        0 ≤ sdpXPos Z ∧ 0 ≤ sdpXNeg Z ∧ 0 ≤ sdpRob Z ∧ 0 ≤ sdpUPos Z ∧ 0 ≤ sdpUNeg Z ∧
        sdpRobDiag Z ≤ 1} := rfl

@[simp, grind =]
theorem mem_irSDPSparseFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} :
    Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      Z.PosSemidef ∧ matInner (homogConstMatrix (IRVarIdx n)) Z = 1 ∧
        (∀ i, matInner (irSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ sdpXPos Z - sdpXNeg Z ∧ sdpXPos Z - sdpXNeg Z ≤ u ∧
        0 ≤ sdpXPos Z ∧ 0 ≤ sdpXNeg Z ∧ 0 ≤ sdpRob Z ∧ 0 ≤ sdpUPos Z ∧ 0 ≤ sdpUNeg Z ∧
        sdpRobDiag Z ≤ 1 := Iff.rfl

/-- Inclusion of the full entrywise-nonnegative SDP feasible set into the sparse
border-nonnegative SDP feasible set. -/
theorem irSDPFeasibleSet_subset_sparse {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ⊆ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  rintro Z ⟨hPSD, h00, hCon, hℓ, hu, hZnn, hDiag⟩
  exact ⟨hPSD, h00, hCon, hℓ, hu, fun j ↦ hZnn _ _, fun j ↦ hZnn _ _, hZnn _ _,
    fun j ↦ hZnn _ _, fun j ↦ hZnn _ _, hDiag⟩

/-- Convexity of the sparse border-nonnegative SDP feasible set `irSDPSparseFeasibleSet`. -/
theorem convex_irSDPSparseFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    Convex ℝ (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) := by
  rintro Z₁ ⟨hPSD₁, h00₁, hCon₁, hℓ₁, hu₁, hXP₁, hXN₁, hR₁, hUP₁, hUN₁, hD₁⟩
    Z₂ ⟨hPSD₂, h00₂, hCon₂, hℓ₂, hu₂, hXP₂, hXN₂, hR₂, hUP₂, hUN₂, hD₂⟩ a b ha hb hab
  refine ⟨(hPSD₁.smul ha).add (hPSD₂.smul hb), ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ add_nonneg (mul_nonneg ha (hXP₁ j)) (mul_nonneg hb (hXP₂ j)),
    fun j ↦ add_nonneg (mul_nonneg ha (hXN₁ j)) (mul_nonneg hb (hXN₂ j)),
    add_nonneg (mul_nonneg ha hR₁) (mul_nonneg hb hR₂),
    fun j ↦ add_nonneg (mul_nonneg ha (hUP₁ j)) (mul_nonneg hb (hUP₂ j)),
    fun j ↦ add_nonneg (mul_nonneg ha (hUN₁ j)) (mul_nonneg hb (hUN₂ j)), ?_⟩
  · rw [matInner_add_right, matInner_smul_right, matInner_smul_right, h00₁, h00₂]; linarith
  · rw [matInner_add_right, matInner_smul_right, matInner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hCon₁ i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hCon₂ i))
  · simp only [sdpXPos_apply, sdpXNeg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.sub_apply]
    have h1 := mul_le_mul_of_nonneg_left (hℓ₁ j) ha
    have h2 := mul_le_mul_of_nonneg_left (hℓ₂ j) hb
    have h3 : a * ℓ j + b * ℓ j = ℓ j := by linear_combination ℓ j * hab
    simp only [Pi.sub_apply, sdpXPos_apply, sdpXNeg_apply] at h1 h2
    linarith
  · simp only [sdpXPos_apply, sdpXNeg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.sub_apply]
    have h1 := mul_le_mul_of_nonneg_left (hu₁ j) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂ j) hb
    have h3 : a * u j + b * u j = u j := by linear_combination u j * hab
    simp only [Pi.sub_apply, sdpXPos_apply, sdpXNeg_apply] at h1 h2
    linarith
  · simp only [sdpRobDiag_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hD₁ hD₂ ⊢
    nlinarith

/-- Convexity of the full radiotherapy SDP feasible set `irSDPFeasibleSet`. -/
theorem convex_irSDPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    Convex ℝ (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  have hSp := convex_irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u
    (irSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ₁)
    (irSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ₂) ha hb hab
  refine ⟨hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.1, fun r c ↦ ?_,
    hSp.2.2.2.2.2.2.2.2.2.2⟩
  simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hZ₁.2.2.2.2.2.1 r c)) (mul_nonneg hb (hZ₂.2.2.2.2.2.1 r c))

/-- Every matrix in `irSDPSparseFeasibleSet` is symmetric and has top-left entry equal to `1`. -/
theorem isSymm_and_one_of_mem_sparse {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    Z.IsSymm ∧ Z (Sum.inl ()) (Sum.inl ()) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.IsSymm] using hZ.1.isHermitian
  · rw [← matInner_homogConstMatrix Z]; exact hZ.2.1

/-- For any matrix `Z ∈ irSDPSparseFeasibleSet`, the linear robustness coordinate `sdpRob Z` lies
in `Set.Icc 0 1`. -/
theorem sdpRob_mem_Icc_of_sparse {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZ : Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    sdpRob Z ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, h00⟩ := isSymm_and_one_of_mem_sparse hZ
  have hsq : (sdpRob Z) ^ 2 ≤ 1 :=
    (sq_le_diag_of_posSemidef_border_one hZ.1 h00 (Sum.inr ())).trans
      hZ.2.2.2.2.2.2.2.2.2.2
  exact ⟨hZ.2.2.2.2.2.2.2.1, by nlinarith⟩

/-- For any matrix `Z ∈ irSDPFeasibleSet`, `sdpRob Z` lies in `Set.Icc 0 1`. -/
theorem sdpRob_mem_Icc {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    sdpRob Z ∈ Set.Icc (0 : ℝ) 1 :=
  sdpRob_mem_Icc_of_sparse (irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ)

/-- **Exact rank-one equivalence between the QCQP and the SDP feasible sets**: a triple
`p = (x_+, x_-, r)` belongs to `irQCQPFeasibleSet` if and only if its rank-one lift
`irRankOneLift p.1 p.2.1 p.2.2` belongs to `irSDPFeasibleSet` (and likewise for
`irSDPSparseFeasibleSet`). -/
theorem irRankOneLift_mem_irSDPFeasibleSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ} :
    p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      irRankOneLift p.1 p.2.1 p.2.2 ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  rw [mem_irQCQPFeasibleSet_iff, mem_irSDPFeasibleSet_iff]
  constructor
  · rintro ⟨hxP, hxN, ⟨hr0, hr1⟩, hCon, hℓ, hu⟩
    have hvec_nn : ∀ idx, 0 ≤ irLiftVec p.1 p.2.1 p.2.2 idx := by
      rintro (⟨⟩ | (⟨j | j⟩ | ⟨⟩))
      · exact zero_le_one
      · exact hxP j
      · exact hxN j
      · exact hr0
    refine ⟨posSemidef_irRankOneLift _ _ _, ?_, fun i ↦ ?_, ?_, ?_, fun r c ↦ ?_, ?_⟩
    · rw [matInner_homogConstMatrix]; simp [irRankOneLift_def, Matrix.vecMulVec_apply]
    · rw [matInner_irSDPConMatrix_irRankOneLift]; exact hCon i
    · simpa using hℓ
    · simpa using hu
    · simp only [Matrix.zero_apply, irRankOneLift_def, Matrix.vecMulVec_apply]
      exact mul_nonneg (hvec_nn r) (hvec_nn c)
    · rw [sdpRobDiag_irRankOneLift]; nlinarith
  · intro hZ
    have hSp := irSDPFeasibleSet_subset_sparse A_c A_δ b_c b_δ ℓ u hZ
    have hrIcc := sdpRob_mem_Icc hZ
    rw [sdpRob_irRankOneLift] at hrIcc
    refine ⟨?_, ?_, hrIcc, fun i ↦ ?_, ?_, ?_⟩
    · simpa using hSp.2.2.2.2.2.1
    · simpa using hSp.2.2.2.2.2.2.1
    · rw [Pi.zero_apply]
      have hi := hZ.2.2.1 i
      rwa [matInner_irSDPConMatrix_irRankOneLift] at hi
    · simpa using hZ.2.2.2.1
    · simpa using hZ.2.2.2.2.1

/-- Equivalence between `p ∈ irQCQPFeasibleSet` and sparse SDP feasibility of `irRankOneLift`. -/
theorem irRankOneLift_mem_irSDPSparseFeasibleSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ} :
    p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      irRankOneLift p.1 p.2.1 p.2.2 ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  refine ⟨fun hp ↦ irSDPFeasibleSet_subset_sparse _ _ _ _ _ _
      (irRankOneLift_mem_irSDPFeasibleSet.mp hp), fun hSp ↦ ?_⟩
  have hrIcc := sdpRob_mem_Icc_of_sparse hSp
  rw [sdpRob_irRankOneLift] at hrIcc
  rw [mem_irQCQPFeasibleSet_iff]
  refine ⟨by simpa using hSp.2.2.2.2.2.1, by simpa using hSp.2.2.2.2.2.2.1, hrIcc,
    fun i ↦ ?_, by simpa using hSp.2.2.2.1, by simpa using hSp.2.2.2.2.1⟩
  rw [Pi.zero_apply]
  have hi := hSp.2.2.1 i
  rwa [matInner_irSDPConMatrix_irRankOneLift] at hi

/-- **Inverse-robust family to bilinear QCQP feasibility equivalence**: for nonnegative radius data
`0 ≤ A_δ` and `0 ≤ b_δ`, a decision-and-uncertainty pair `(x, W)` belongs to
`invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u` if and only if there exists a
feasible triple `(xPos, xNeg, r) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u` with `x = xPos - xNeg`
and `W = scaledUncertaintySet A_c A_δ b_c b_δ r`. -/
theorem mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    {x : n → ℝ} {W : Set (Matrix m n ℝ × (m → ℝ))} :
    (x, W) ∈ invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u ↔
      ∃ xPos xNeg r, (xPos, xNeg, r) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        x = xPos - xNeg ∧ W = scaledUncertaintySet A_c A_δ b_c b_δ r := by
  rw [mem_invRobFeasibleSet_iff, mem_scaledUncertaintyFamily_iff]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hwc, hℓ, hu⟩
    rw [isWorstCaseFeasible_iff, forall_mem_scaledUncertaintySet_mulVec_le_iff hr.1 hA hb] at hwc
    obtain ⟨xPos, xNeg, rfl, hxPos, hxNeg, hcon⟩ := hwc
    refine ⟨xPos, xNeg, r, ?_, rfl, rfl⟩
    rw [mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet, mem_robLPFeasibleSet_iff]
    exact ⟨hr, hxPos, hxNeg, hcon, hℓ, hu⟩
  · rintro ⟨xPos, xNeg, r, hp, rfl, rfl⟩
    rw [mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet, mem_robLPFeasibleSet_iff] at hp
    obtain ⟨hr, hxPos, hxNeg, hcon, hℓ, hu⟩ := hp
    refine ⟨⟨r, hr, rfl⟩, ?_, hℓ, hu⟩
    rw [isWorstCaseFeasible_iff, forall_mem_scaledUncertaintySet_mulVec_le_iff hr.1 hA hb]
    exact ⟨xPos, xNeg, rfl, hxPos, hxNeg, hcon⟩

/-- Any feasible minimizer `ZStar` of the weighted-sum SDP objective
`matInner (irSDPWeightedMatrix w G)` over `irSDPFeasibleSet` under nonnegative weights
`∀ c, 0 ≤ w c` with at least one strictly positive weight `∃ c₀, 0 < w c₀` is weakly Pareto
efficient for `irSDPObj G`. -/
theorem isWeaklyEfficient_of_isMinOn_irSDPWeightedMatrix {k m n : Type*} [Fintype k] [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZStar : ZStar ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c) (hw_pos : ∃ c₀, 0 < w c₀)
    (hmin : IsMinOn (matInner (irSDPWeightedMatrix w G))
      (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsWeaklyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (irSDPObj G) ZStar := by
  have hobj : matInner (irSDPWeightedMatrix w G) = Multiobjective.weightedObj w (irSDPObj G) :=
    funext (matInner_irSDPWeightedMatrix w G)
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hZStar hw hw_pos (hobj ▸ hmin)

/-- Any feasible minimizer `ZStar` of the weighted-sum SDP objective
`matInner (irSDPWeightedMatrix w G)` over `irSDPFeasibleSet` under strictly positive weights
`∀ c, 0 < w c` is Pareto efficient for `irSDPObj G`. -/
theorem isEfficient_of_isMinOn_irSDPWeightedMatrix_pos {k m n : Type*} [Fintype k] [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZStar : ZStar ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 < w c)
    (hmin : IsMinOn (matInner (irSDPWeightedMatrix w G))
      (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (irSDPObj G) ZStar := by
  have hobj : matInner (irSDPWeightedMatrix w G) = Multiobjective.weightedObj w (irSDPObj G) :=
    funext (matInner_irSDPWeightedMatrix w G)
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hZStar hw (hobj ▸ hmin)

/-- Any unique feasible minimizer `ZStar` of the weighted-sum SDP objective
`matInner (irSDPWeightedMatrix w G)` over `irSDPFeasibleSet` under nonnegative weights
`∀ c, 0 ≤ w c` is strictly Pareto efficient for `irSDPObj G`. -/
theorem isStrictlyEfficient_of_unique_isMinOn_irSDPWeightedMatrix {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZStar : ZStar ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c)
    (hmin : IsMinOn (matInner (irSDPWeightedMatrix w G))
      (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar)
    (huniq : ∀ Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u,
      IsMinOn (matInner (irSDPWeightedMatrix w G))
        (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) Z → Z = ZStar) :
    IsStrictlyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (irSDPObj G) ZStar := by
  have hobj : matInner (irSDPWeightedMatrix w G) = Multiobjective.weightedObj w (irSDPObj G) :=
    funext (matInner_irSDPWeightedMatrix w G)
  exact isStrictlyEfficient_of_unique_isMinOn_weightedObj hZStar hw
    (hobj ▸ hmin) fun Z hZ hZmin ↦ huniq Z hZ (hobj.symm ▸ hZmin)

/-! #### Sparse-SDP weighted-sum scalarization counterparts -/

/-- Any feasible minimizer `ZStar` of the weighted-sum SDP objective
`matInner (irSDPWeightedMatrix w G)` over `irSDPSparseFeasibleSet` under nonnegative weights
`∀ c, 0 ≤ w c` with at least one strictly positive weight `∃ c₀, 0 < w c₀` is weakly Pareto
efficient for `irSDPObj G`. -/
theorem isWeaklyEfficient_of_isMinOn_irSDPSparseWeightedMatrix {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZStar : ZStar ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c) (hw_pos : ∃ c₀, 0 < w c₀)
    (hmin : IsMinOn (matInner (irSDPWeightedMatrix w G))
      (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsWeaklyEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (irSDPObj G) ZStar := by
  have hobj : matInner (irSDPWeightedMatrix w G) = Multiobjective.weightedObj w (irSDPObj G) :=
    funext (matInner_irSDPWeightedMatrix w G)
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hZStar hw hw_pos (hobj ▸ hmin)

/-- Any feasible minimizer `ZStar` of the weighted-sum SDP objective
`matInner (irSDPWeightedMatrix w G)` over `irSDPSparseFeasibleSet` under strictly positive weights
`∀ c, 0 < w c` is Pareto efficient for `irSDPObj G`. -/
theorem isEfficient_of_isMinOn_irSDPSparseWeightedMatrix_pos {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZStar : ZStar ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 < w c)
    (hmin : IsMinOn (matInner (irSDPWeightedMatrix w G))
      (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (irSDPObj G) ZStar := by
  have hobj : matInner (irSDPWeightedMatrix w G) = Multiobjective.weightedObj w (irSDPObj G) :=
    funext (matInner_irSDPWeightedMatrix w G)
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hZStar hw (hobj ▸ hmin)

/-- Any unique feasible minimizer `ZStar` of the weighted-sum SDP objective
`matInner (irSDPWeightedMatrix w G)` over `irSDPSparseFeasibleSet` under nonnegative weights
`∀ c, 0 ≤ w c` is strictly Pareto efficient for `irSDPObj G`. -/
theorem isStrictlyEfficient_of_unique_isMinOn_irSDPSparseWeightedMatrix {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ}
    (hZStar : ZStar ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c)
    (hmin : IsMinOn (matInner (irSDPWeightedMatrix w G))
      (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar)
    (huniq : ∀ Z ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u,
      IsMinOn (matInner (irSDPWeightedMatrix w G))
        (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) Z → Z = ZStar) :
    IsStrictlyEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (irSDPObj G) ZStar := by
  have hobj : matInner (irSDPWeightedMatrix w G) = Multiobjective.weightedObj w (irSDPObj G) :=
    funext (matInner_irSDPWeightedMatrix w G)
  exact isStrictlyEfficient_of_unique_isMinOn_weightedObj hZStar hw
    (hobj ▸ hmin) fun Z hZ hZmin ↦ huniq Z hZ (hobj.symm ▸ hZmin)

/-! #### Convex weighted-sum completeness for full and sparse SDPs -/

/-- For any convex set `S`, each coordinate `Z ↦ irSDPObj G Z idx` is convex on `S`. -/
theorem convexOn_irSDPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {S : Set (Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ)} (hS : Convex ℝ S)
    (idx : k ⊕ Unit) :
    ConvexOn ℝ S (fun Z ↦ irSDPObj G Z idx) := by
  refine ⟨hS, fun Z₁ _ Z₂ _ a b _ _ _ ↦ ?_⟩
  simp only [irSDPObj_apply, matInner_add_right, matInner_smul_right, smul_eq_mul, le_refl]

private lemma irSDPWeightedMatrix_obj_eq {k n : Type*} [Fintype k] [Fintype n]
    (w : k ⊕ Unit → ℝ) (G : Matrix k n ℝ) :
    Multiobjective.weightedObj w (irSDPObj G) = matInner (irSDPWeightedMatrix w G) :=
  (funext (matInner_irSDPWeightedMatrix w G)).symm

/-- Weighted-sum completeness for weak Pareto efficiency on `irSDPFeasibleSet`. -/
theorem isWeaklyEfficient_irSDPFeasibleSet_iff_exists_nonneg_sum_one_isMinOn
    {k m n : Type*} [Fintype k] [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} :
    Multiobjective.IsWeaklyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (irSDPObj G) ZStar ↔
      ZStar ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        ∃ w : k ⊕ Unit → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
          IsMinOn (matInner (irSDPWeightedMatrix w G))
            (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar := by
  have hS := convex_irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u
  rw [Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hS
    (fun idx ↦ convexOn_irSDPObj G hS idx)]
  simp only [irSDPWeightedMatrix_obj_eq]

/-- Weighted-sum completeness for weak Pareto efficiency on `irSDPSparseFeasibleSet`. -/
theorem isWeaklyEfficient_irSDPSparseFeasibleSet_iff_exists_nonneg_sum_one_isMinOn
    {k m n : Type*} [Fintype k] [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} :
    Multiobjective.IsWeaklyEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (irSDPObj G) ZStar ↔
      ZStar ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        ∃ w : k ⊕ Unit → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
          IsMinOn (matInner (irSDPWeightedMatrix w G))
            (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar := by
  have hS := convex_irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u
  rw [Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hS
    (fun idx ↦ convexOn_irSDPObj G hS idx)]
  simp only [irSDPWeightedMatrix_obj_eq]

/-- Weighted-sum completeness for Geoffrion proper efficiency on `irSDPFeasibleSet`. -/
theorem isGeoffrionProperlyEfficient_irSDPFeasibleSet_iff_exists_pos_weights_sum_one_isMinOn
    {k m n : Type*} [Fintype k] [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} :
    Multiobjective.IsGeoffrionProperlyEfficient (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (irSDPObj G) ZStar ↔
      ZStar ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        ∃ w : k ⊕ Unit → ℝ, (∀ c, 0 < w c) ∧ ∑ c, w c = 1 ∧
          IsMinOn (matInner (irSDPWeightedMatrix w G))
            (irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar := by
  have hS := convex_irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u
  rw [Multiobjective.isGeoffrionProperlyEfficient_iff_exists_pos_weights_sum_one_isMinOn hS
    (fun idx ↦ convexOn_irSDPObj G hS idx)]
  simp only [irSDPWeightedMatrix_obj_eq]

/-- Weighted-sum completeness for Geoffrion proper efficiency on `irSDPSparseFeasibleSet`. -/
theorem isGeoffrionProperlyEfficient_irSDPSparseFeasibleSet_iff_exists_pos_weights_sum_one_isMinOn
    {k m n : Type*} [Fintype k] [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {ZStar : Matrix (Unit ⊕ IRVarIdx n) (Unit ⊕ IRVarIdx n) ℝ} :
    Multiobjective.IsGeoffrionProperlyEfficient (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (irSDPObj G) ZStar ↔
      ZStar ∈ irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        ∃ w : k ⊕ Unit → ℝ, (∀ c, 0 < w c) ∧ ∑ c, w c = 1 ∧
          IsMinOn (matInner (irSDPWeightedMatrix w G))
            (irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar := by
  have hS := convex_irSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u
  rw [Multiobjective.isGeoffrionProperlyEfficient_iff_exists_pos_weights_sum_one_isMinOn hS
    (fun idx ↦ convexOn_irSDPObj G hS idx)]
  simp only [irSDPWeightedMatrix_obj_eq]

/-! #### Full inverse-robust family to QCQP objective & Pareto-front equivalence -/

/-- Set-valued inverse-robust utility `ϑ(W) := sup {r ∈ [0, 1] | W(r) = W}` recovering the
robustness scaling parameter `r` from the scaled interval uncertainty set `W(r)`. -/
noncomputable def scaledUncertaintyUtility {m n : Type*} (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (W : Set (Matrix m n ℝ × (m → ℝ))) : ℝ :=
  sSup {r ∈ Set.Icc (0 : ℝ) 1 | scaledUncertaintySet A_c A_δ b_c b_δ r = W}

theorem scaledUncertaintyUtility_def {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (W : Set (Matrix m n ℝ × (m → ℝ))) :
    scaledUncertaintyUtility A_c A_δ b_c b_δ W =
      sSup {r ∈ Set.Icc (0 : ℝ) 1 | scaledUncertaintySet A_c A_δ b_c b_δ r = W} := rfl

private lemma upper_mem_scaledUncertaintySet {m n : Type*} {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) {r : ℝ} (hr : 0 ≤ r) :
    (upperMatR A_c A_δ r, upperVecR b_c b_δ r) ∈ scaledUncertaintySet A_c A_δ b_c b_δ r := by
  rw [mem_scaledUncertaintySet_iff, mem_intervalMatrix_iff, mem_intervalVec_iff]
  exact ⟨⟨lowerMatR_le_upperMatR hr hA, le_rfl⟩, ⟨lowerVecR_le_upperVecR hr hb, le_rfl⟩⟩

private lemma scaledUncertaintySet_injective {m n : Type*} {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) (hnondeg : A_δ ≠ 0 ∨ b_δ ≠ 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (heq : scaledUncertaintySet A_c A_δ b_c b_δ r₁ = scaledUncertaintySet A_c A_δ b_c b_δ r₂) :
    r₁ = r₂ := by
  have h12 := upper_mem_scaledUncertaintySet (A_c := A_c) (b_c := b_c) hA hb hr₁
  rw [heq, mem_scaledUncertaintySet_iff, mem_intervalMatrix_iff, mem_intervalVec_iff] at h12
  have h21 := upper_mem_scaledUncertaintySet (A_c := A_c) (b_c := b_c) hA hb hr₂
  rw [← heq, mem_scaledUncertaintySet_iff, mem_intervalMatrix_iff, mem_intervalVec_iff] at h21
  rcases hnondeg with hAne | hbne
  · have hex : ∃ i j, A_δ i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hAne (Matrix.ext h)
    obtain ⟨i, j, hij⟩ := hex
    have hpos : 0 < A_δ i j := lt_of_le_of_ne (hA i j) (Ne.symm hij)
    have hle1 : r₁ * A_δ i j ≤ r₂ * A_δ i j := by
      have := h12.1.2 i j
      simp only [upperMatR_apply] at this
      linarith
    have hle2 : r₂ * A_δ i j ≤ r₁ * A_δ i j := by
      have := h21.1.2 i j
      simp only [upperMatR_apply] at this
      linarith
    exact le_antisymm (le_of_mul_le_mul_right hle1 hpos) (le_of_mul_le_mul_right hle2 hpos)
  · have hex : ∃ i, b_δ i ≠ 0 := by
      by_contra h
      push Not at h
      exact hbne (funext h)
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < b_δ i := lt_of_le_of_ne (hb i) (Ne.symm hi)
    have hle1 : r₁ * b_δ i ≤ r₂ * b_δ i := by
      have := h12.2.2 i
      simp only [upperVecR_apply] at this
      linarith
    have hle2 : r₂ * b_δ i ≤ r₁ * b_δ i := by
      have := h21.2.2 i
      simp only [upperVecR_apply] at this
      linarith
    exact le_antisymm (le_of_mul_le_mul_right hle1 hpos) (le_of_mul_le_mul_right hle2 hpos)

/-- For nonnegative non-trivial radius data (`0 ≤ A_δ`, `0 ≤ b_δ`, `A_δ ≠ 0 ∨ b_δ ≠ 0`) and
`r ∈ [0, 1]`, `scaledUncertaintyUtility` evaluates to `r` on `scaledUncertaintySet ... r`. -/
theorem scaledUncertaintyUtility_scaledUncertaintySet {m n : Type*} {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) (hnondeg : A_δ ≠ 0 ∨ b_δ ≠ 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    scaledUncertaintyUtility A_c A_δ b_c b_δ (scaledUncertaintySet A_c A_δ b_c b_δ r) = r := by
  have hset :
      {r' ∈ Set.Icc (0 : ℝ) 1 |
        scaledUncertaintySet A_c A_δ b_c b_δ r' = scaledUncertaintySet A_c A_δ b_c b_δ r} =
      {r} := by
    ext r'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hr', heq⟩ ↦ scaledUncertaintySet_injective hA hb hnondeg hr'.1 hr.1 heq,
      fun h ↦ by subst h; exact ⟨hr, rfl⟩⟩
  rw [scaledUncertaintyUtility_def, hset, csSup_singleton]

private lemma image_invRobObj_scaledUncertaintyFamily_eq {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} (ℓ u : n → ℝ)
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) (hnondeg : A_δ ≠ 0 ∨ b_δ ≠ 0) :
    invRobObj G (scaledUncertaintyUtility A_c A_δ b_c b_δ) ''
        invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u =
      irQCQPObj G '' irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨⟨x, W⟩, hfeas, rfl⟩
    obtain ⟨xPos, xNeg, r, hp, rfl, rfl⟩ :=
      (mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP hA hb).mp hfeas
    refine ⟨(xPos, xNeg, r), hp, ?_⟩
    ext (c | ⟨⟩)
    · rfl
    · simp [invRobObj_inr, irQCQPObj_inr,
        scaledUncertaintyUtility_scaledUncertaintySet hA hb hnondeg hp.2.2.1]
  · rintro ⟨⟨xPos, xNeg, r⟩, hp, rfl⟩
    refine ⟨(xPos - xNeg, scaledUncertaintySet A_c A_δ b_c b_δ r),
      (mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP hA hb).mpr
        ⟨xPos, xNeg, r, hp, rfl, rfl⟩, ?_⟩
    ext (c | ⟨⟩)
    · rfl
    · simp [invRobObj_inr, irQCQPObj_inr,
        scaledUncertaintyUtility_scaledUncertaintySet hA hb hnondeg hp.2.2.1]

private lemma mem_paretoFront_iff_image {U ι : Type*} (S : Set U) (f : U → ι → ℝ) (y : ι → ℝ) :
    y ∈ Multiobjective.paretoFront S f ↔ y ∈ f '' S ∧ ∀ y' ∈ f '' S, ¬ y' < y := by
  rw [Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨u, heff, rfl⟩
    exact ⟨⟨u, heff.mem, rfl⟩, by rintro _ ⟨u', hu', rfl⟩; exact heff.2 u' hu'⟩
  · rintro ⟨⟨u, hu, rfl⟩, hnd⟩
    exact ⟨u, ⟨hu, fun u' hu' ↦ hnd (f u') ⟨u', hu', rfl⟩⟩, rfl⟩

private lemma mem_weakParetoFront_iff_image {U ι : Type*} (S : Set U) (f : U → ι → ℝ)
    (y : ι → ℝ) :
    y ∈ Multiobjective.weakParetoFront S f ↔
      y ∈ f '' S ∧ ∀ y' ∈ f '' S, ¬ Multiobjective.StronglyDominates y' y := by
  rw [Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨u, heff, rfl⟩
    exact ⟨⟨u, heff.mem, rfl⟩, by rintro _ ⟨u', hu', rfl⟩; exact heff.2 u' hu'⟩
  · rintro ⟨⟨u, hu, rfl⟩, hnd⟩
    exact ⟨u, ⟨hu, fun u' hu' ↦ hnd (f u') ⟨u', hu', rfl⟩⟩, rfl⟩

private lemma paretoFront_eq_of_image_eq {U₁ U₂ ι : Type*} {S₁ : Set U₁} {S₂ : Set U₂}
    {f₁ : U₁ → ι → ℝ} {f₂ : U₂ → ι → ℝ} (him : f₁ '' S₁ = f₂ '' S₂) :
    Multiobjective.paretoFront S₁ f₁ = Multiobjective.paretoFront S₂ f₂ := by
  ext y
  rw [mem_paretoFront_iff_image, mem_paretoFront_iff_image, him]

private lemma weakParetoFront_eq_of_image_eq {U₁ U₂ ι : Type*} {S₁ : Set U₁} {S₂ : Set U₂}
    {f₁ : U₁ → ι → ℝ} {f₂ : U₂ → ι → ℝ} (him : f₁ '' S₁ = f₂ '' S₂) :
    Multiobjective.weakParetoFront S₁ f₁ = Multiobjective.weakParetoFront S₂ f₂ := by
  ext y
  rw [mem_weakParetoFront_iff_image, mem_weakParetoFront_iff_image, him]

/-- **Exact Pareto-front equivalence between the inverse-robust family formulation and the
multi-criteria inverse-robust QCQP** (`\eqref{eq:invrobsetupbegin}`–`\eqref{eq:myqcqp}`): for all
nonnegative radius data `0 ≤ A_δ` and `0 ≤ b_δ`, the Pareto fronts of
`(invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u, invRobObj G ...)` and
`(irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u, irQCQPObj G)` coincide identically. -/
theorem paretoFront_invRob_scaledUncertaintyFamily_eq_irQCQP {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} (ℓ u : n → ℝ)
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) :
    Multiobjective.paretoFront
        (invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u)
        (invRobObj G (scaledUncertaintyUtility A_c A_δ b_c b_δ)) =
      Multiobjective.paretoFront (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) := by
  by_cases hnondeg : A_δ ≠ 0 ∨ b_δ ≠ 0
  · exact paretoFront_eq_of_image_eq
      (image_invRobObj_scaledUncertaintyFamily_eq G ℓ u hA hb hnondeg)
  · push Not at hnondeg
    rcases hnondeg with ⟨rfl, rfl⟩
    have hset0 (r : ℝ) : scaledUncertaintySet A_c 0 b_c 0 r = {(A_c, b_c)} := by
      ext ⟨A, b⟩
      simp only [mem_scaledUncertaintySet_iff, lowerMatR_def, upperMatR_def, lowerVecR_def,
        upperVecR_def, smul_zero, sub_zero, add_zero, mem_intervalMatrix_iff, mem_intervalVec_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ Prod.ext (le_antisymm h2 h1) (le_antisymm h4 h3),
        by rintro ⟨rfl, rfl⟩; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩
    have hutil0 : scaledUncertaintyUtility A_c 0 b_c 0 {(A_c, b_c)} = 1 := by
      have hs : {r ∈ Set.Icc (0 : ℝ) 1 | scaledUncertaintySet A_c 0 b_c 0 r = {(A_c, b_c)}} =
          Set.Icc (0 : ℝ) 1 := by
        ext r
        simp [hset0]
      rw [scaledUncertaintyUtility_def, hs, csSup_Icc zero_le_one]
    ext y
    rw [Multiobjective.mem_paretoFront_iff, Multiobjective.mem_paretoFront_iff]
    constructor
    · rintro ⟨⟨x, W⟩, heff, rfl⟩
      obtain ⟨xPos, xNeg, r, hp, rfl, rfl⟩ :=
        (mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP hA hb).mp heff.mem
      have hp1 : (xPos, xNeg, (1 : ℝ)) ∈ irQCQPFeasibleSet A_c 0 b_c 0 ℓ u := by
        rw [mem_irQCQPFeasibleSet_iff] at hp ⊢
        exact ⟨hp.1, hp.2.1, ⟨zero_le_one, le_rfl⟩, by simpa using hp.2.2.2.1, hp.2.2.2.2⟩
      refine ⟨(xPos, xNeg, 1), ⟨hp1, fun q hq hlt ↦ ?_⟩, ?_⟩
      · refine heff.2 (q.1 - q.2.1, scaledUncertaintySet A_c 0 b_c 0 q.2.2)
          ((mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP hA hb).mpr
            ⟨q.1, q.2.1, q.2.2, hq, rfl, rfl⟩) ?_
        have hobj_q : invRobObj G (scaledUncertaintyUtility A_c 0 b_c 0)
            (q.1 - q.2.1, scaledUncertaintySet A_c 0 b_c 0 q.2.2) =
            irQCQPObj G (q.1, q.2.1, 1) := by
          ext (c | ⟨⟩) <;> simp [hset0, hutil0]
        have hobj_p : invRobObj G (scaledUncertaintyUtility A_c 0 b_c 0)
            (xPos - xNeg, scaledUncertaintySet A_c 0 b_c 0 r) =
            irQCQPObj G (xPos, xNeg, 1) := by
          ext (c | ⟨⟩) <;> simp [hset0, hutil0]
        rw [hobj_q, hobj_p]
        rw [Pi.lt_def] at hlt ⊢
        refine ⟨fun idx ↦ ?_, ?_⟩
        · rcases idx with c | ⟨⟩
          · exact hlt.1 (Sum.inl c)
          · simp
        · obtain ⟨idx₀, hidx₀⟩ := hlt.2
          rcases idx₀ with c₀ | ⟨⟩
          · exact ⟨Sum.inl c₀, hidx₀⟩
          · simp only [irQCQPObj_inr, neg_lt_neg_iff] at hidx₀
            linarith [hq.2.2.1.2]
      · ext (c | ⟨⟩) <;> simp [hset0, hutil0]
    · rintro ⟨⟨xPos, xNeg, r⟩, heff, rfl⟩
      have hr1 : r = 1 := by
        by_contra hne
        have hlt1 : r < 1 := lt_of_le_of_ne heff.mem.2.2.1.2 hne
        have hp1 : (xPos, xNeg, (1 : ℝ)) ∈ irQCQPFeasibleSet A_c 0 b_c 0 ℓ u := by
          have hmem := heff.mem
          rw [mem_irQCQPFeasibleSet_iff] at hmem ⊢
          exact ⟨hmem.1, hmem.2.1, ⟨zero_le_one, le_rfl⟩, by simpa using hmem.2.2.2.1,
            hmem.2.2.2.2⟩
        refine heff.2 (xPos, xNeg, 1) hp1 (Pi.lt_def.mpr ⟨fun idx ↦ ?_, Sum.inr (), ?_⟩)
        · rcases idx with c | ⟨⟩
          · exact le_rfl
          · simp [hlt1.le]
        · simp [hlt1]
      subst hr1
      refine ⟨(xPos - xNeg, scaledUncertaintySet A_c 0 b_c 0 1),
        ⟨?_, fun xW hxW hlt ↦ ?_⟩, ?_⟩
      · exact (mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP hA hb).mpr
          ⟨xPos, xNeg, 1, heff.mem, rfl, rfl⟩
      · rcases xW with ⟨x', W'⟩
        obtain ⟨qPos, qNeg, s, hq, rfl, rfl⟩ :=
          (mem_invRobFeasibleSet_scaledUncertaintyFamily_iff_exists_irQCQP hA hb).mp hxW
        have hq1 : (qPos, qNeg, (1 : ℝ)) ∈ irQCQPFeasibleSet A_c 0 b_c 0 ℓ u := by
          rw [mem_irQCQPFeasibleSet_iff] at hq ⊢
          exact ⟨hq.1, hq.2.1, ⟨zero_le_one, le_rfl⟩, by simpa using hq.2.2.2.1, hq.2.2.2.2⟩
        refine heff.2 (qPos, qNeg, 1) hq1 ?_
        have hobj_q : invRobObj G (scaledUncertaintyUtility A_c 0 b_c 0)
            (qPos - qNeg, scaledUncertaintySet A_c 0 b_c 0 s) =
            irQCQPObj G (qPos, qNeg, 1) := by
          ext (c | ⟨⟩) <;> simp [hset0, hutil0]
        have hobj_p : invRobObj G (scaledUncertaintyUtility A_c 0 b_c 0)
            (xPos - xNeg, scaledUncertaintySet A_c 0 b_c 0 1) =
            irQCQPObj G (xPos, xNeg, 1) := by
          ext (c | ⟨⟩) <;> simp [hset0, hutil0]
        rwa [hobj_q, hobj_p] at hlt
      · ext (c | ⟨⟩) <;> simp [hset0, hutil0]

/-- **Exact weak-Pareto-front equivalence between the inverse-robust family formulation and the
multi-criteria inverse-robust QCQP** (`\eqref{eq:invrobsetupbegin}`–`\eqref{eq:myqcqp}`): for all
nonnegative non-trivial radius data (`0 ≤ A_δ`, `0 ≤ b_δ`, `A_δ ≠ 0 ∨ b_δ ≠ 0`), the weak Pareto
fronts of `(invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u, invRobObj G ...)`
and `(irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u, irQCQPObj G)` coincide identically. -/
theorem weakParetoFront_invRob_scaledUncertaintyFamily_eq_irQCQP {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} (ℓ u : n → ℝ)
    (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) (hnondeg : A_δ ≠ 0 ∨ b_δ ≠ 0) :
    Multiobjective.weakParetoFront
        (invRobFeasibleSet (scaledUncertaintyFamily A_c A_δ b_c b_δ) ℓ u)
        (invRobObj G (scaledUncertaintyUtility A_c A_δ b_c b_δ)) =
      Multiobjective.weakParetoFront (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) :=
  weakParetoFront_eq_of_image_eq
    (image_invRobObj_scaledUncertaintyFamily_eq G ℓ u hA hb hnondeg)

/-! #### Section 2.5 diagonal-bound discrepancy (lines 487–489) and sharp repair -/

/-- Under complementarity `xPos = 0 ∨ xNeg = 0`, nonnegative split variables `0 ≤ xPos`, `0 ≤ xNeg`
satisfying box bounds `ℓ ≤ xPos - xNeg ≤ u` satisfy the squared diagonal bounds
`xPos ^ 2 ≤ max (u ^ 2) (ℓ ^ 2)` and `xNeg ^ 2 ≤ max (u ^ 2) (ℓ ^ 2)`. -/
theorem diag_sq_le_max_sq_of_compl {ℓ u xPos xNeg : ℝ} (hℓ : ℓ ≤ xPos - xNeg)
    (hu : xPos - xNeg ≤ u) (hxPos : 0 ≤ xPos) (hxNeg : 0 ≤ xNeg)
    (hcompl : xPos = 0 ∨ xNeg = 0) :
    xPos ^ 2 ≤ max (u ^ 2) (ℓ ^ 2) ∧ xNeg ^ 2 ≤ max (u ^ 2) (ℓ ^ 2) := by
  rcases hcompl with h0 | h0
  · subst h0
    have hneg_le : xNeg ≤ -ℓ := by linarith
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) ^ 2 = 0 := by ring
        _ ≤ u ^ 2 := sq_nonneg u
        _ ≤ max (u ^ 2) (ℓ ^ 2) := le_max_left _ _
    · have hsq : xNeg ^ 2 ≤ ℓ ^ 2 := by nlinarith
      exact hsq.trans (le_max_right _ _)
  · subst h0
    have hpos_le : xPos ≤ u := by linarith
    refine ⟨?_, ?_⟩
    · have hsq : xPos ^ 2 ≤ u ^ 2 := by nlinarith
      exact hsq.trans (le_max_left _ _)
    · calc (0 : ℝ) ^ 2 = 0 := by ring
        _ ≤ u ^ 2 := sq_nonneg u
        _ ≤ max (u ^ 2) (ℓ ^ 2) := le_max_left _ _

/-- **Sharp repair of the Section 2.5 diagonal bound**: for any feasible triple
`p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u` satisfying coordinatewise complementarity
`∀ j, p.1 j = 0 ∨ p.2.1 j = 0`, both the positive-part and negative-part diagonal entries of
`irRankOneLift p.1 p.2.1 p.2.2` are bounded above by `max ((u j) ^ 2) ((ℓ j) ^ 2)`. -/
theorem irRankOneLift_diag_sq_le_of_compl {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hp : p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hcompl : ∀ j, p.1 j = 0 ∨ p.2.1 j = 0) (j : n) :
    irRankOneLift p.1 p.2.1 p.2.2 (Sum.inr (posVar j)) (Sum.inr (posVar j)) ≤
      max ((u j) ^ 2) ((ℓ j) ^ 2) ∧
    irRankOneLift p.1 p.2.1 p.2.2 (Sum.inr (negVar j)) (Sum.inr (negVar j)) ≤
      max ((u j) ^ 2) ((ℓ j) ^ 2) := by
  have hd := diag_sq_le_max_sq_of_compl (hp.2.2.2.2.1 j) (hp.2.2.2.2.2 j)
    (hp.1 j) (hp.2.1 j) (hcompl j)
  simpa only [irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_posVar, irLiftVec_negVar,
    sq] using hd

/-- **Section 2.5 diagonal-bound counterexample on the unreduced split QCQP**: without enforcing
complementarity `x_+ ⊙ x_- = 0`, the triple `p = (![100], ![99], (1 : ℝ))` on `Fin 1` is both
feasible and Pareto efficient (`Multiobjective.IsEfficient`) in `irQCQPFeasibleSet` with
`p.2.2 = 1` and box bounds `ℓ = ![1]`, `u = ![10]`, yet `(p.1 0) ^ 2 = 10000 > 100 =
max ((u 0) ^ 2) ((ℓ 0) ^ 2)`. -/
theorem unreduced_split_qcqp_violates_diag_bound :
    let ℓ : Fin 1 → ℝ := ![1]
    let u : Fin 1 → ℝ := ![10]
    let A_c : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.fromRows !![1] !![-1]
    let A_δ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.fromRows !![2 / 100] !![2 / 100]
    let b_c : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![100] ![3]
    let b_δ : Fin 1 ⊕ Fin 1 → ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ := (![100], ![99], 1)
    p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) p ∧
      p.2.2 = 1 ∧
      max ((u 0) ^ 2) ((ℓ 0) ^ 2) < (p.1 0) ^ 2 := by
  dsimp only
  let ℓ : Fin 1 → ℝ := ![1]
  let u : Fin 1 → ℝ := ![10]
  let A_c : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.fromRows !![1] !![-1]
  let A_δ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.fromRows !![2 / 100] !![2 / 100]
  let b_c : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![100] ![3]
  let b_δ : Fin 1 ⊕ Fin 1 → ℝ := 0
  let G : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ := (![100], ![99], 1)
  have hfeas : p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ⟨zero_le_one, le_rfl⟩, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j; norm_num [p]
    · fin_cases j; norm_num [p]
    · rcases i with i | i <;> fin_cases i <;>
        · simp only [A_c, A_δ, b_c, b_δ, p, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.of_apply,
            Matrix.cons_val_fin_one, Sum.elim_inl, Sum.elim_inr,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          norm_num
    · fin_cases j; norm_num [ℓ, p]
    · fin_cases j; norm_num [u, p]
  have heff :
      Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) p := by
    rw [Multiobjective.isEfficient_iff]
    refine ⟨hfeas, fun q hq hlt ↦ ?_⟩
    have hle : irQCQPObj G p ≤ irQCQPObj G q := by
      rintro (c | ⟨⟩)
      · fin_cases c
        have hlo := hq.2.2.2.2.1 0
        simp only [irQCQPObj_inl, G, p, ℓ, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.cons_val_fin_one, Pi.sub_apply] at hlo ⊢
        linarith
      · simp only [irQCQPObj_inr, p, neg_le_neg_iff]
        exact hq.2.2.1.2
    exact not_lt_of_ge hle hlt
  refine ⟨hfeas, heff, rfl, ?_⟩
  norm_num [u, ℓ, p]

/-! #### Non-degenerate non-rank-one SDP witness -/

/-- **Non-degenerate non-rank-one SDP witness**: on `Fin 1`, the convex combination
`Z = (1 / 2) • irRankOneLift ![1] ![0] 0 + (1 / 2) • irRankOneLift ![2] ![0] 1` belongs to
`irSDPFeasibleSet` on non-trivial interval data (`0 < A_δ`, `0 < b_δ`, `ℓ < u`), satisfies
`0 < sdpRob Z`, and satisfies `sdpUPos Z ≠ sdpRob Z • sdpXPos Z` (hence is not of rank one). -/
theorem exists_nontrivial_nonRankOne_mem_irSDPFeasibleSet :
    ∃ (A_c A_δ : Matrix (Fin 1) (Fin 1) ℝ) (b_c b_δ : Fin 1 → ℝ) (ℓ u : Fin 1 → ℝ)
      (Z : Matrix (Unit ⊕ IRVarIdx (Fin 1)) (Unit ⊕ IRVarIdx (Fin 1)) ℝ),
      Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      0 < sdpRob Z ∧
      sdpUPos Z ≠ sdpRob Z • sdpXPos Z := by
  let A_c : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let A_δ : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
  let b_c : Fin 1 → ℝ := ![3]
  let b_δ : Fin 1 → ℝ := ![1 / 2]
  let ℓ : Fin 1 → ℝ := ![0]
  let u : Fin 1 → ℝ := ![2]
  let Z₁ := irRankOneLift (![1] : Fin 1 → ℝ) ![0] 0
  let Z₂ := irRankOneLift (![2] : Fin 1 → ℝ) ![0] 1
  let Z : Matrix (Unit ⊕ IRVarIdx (Fin 1)) (Unit ⊕ IRVarIdx (Fin 1)) ℝ :=
    (2⁻¹ : ℝ) • Z₁ + (2⁻¹ : ℝ) • Z₂
  have hPSD : Z.PosSemidef :=
    ((posSemidef_irRankOneLift (![1] : Fin 1 → ℝ) ![0] 0).smul (by norm_num)).add
      ((posSemidef_irRankOneLift (![2] : Fin 1 → ℝ) ![0] 1).smul (by norm_num))
  have hSymm : Z.IsSymm :=
    ((isSymm_irRankOneLift (![1] : Fin 1 → ℝ) ![0] 0).smul (2⁻¹ : ℝ)).add
      ((isSymm_irRankOneLift (![2] : Fin 1 → ℝ) ![0] 1).smul (2⁻¹ : ℝ))
  have h00 : Z (Sum.inl ()) (Sum.inl ()) = 1 := by
    simp only [Z, Z₁, Z₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, irRankOneLift_def,
      Matrix.vecMulVec_apply, irLiftVec_inl]
    norm_num
  have hXP : sdpXPos Z = ![3 / 2] := by
    ext j
    fin_cases j
    simp only [Z, Z₁, Z₂, sdpXPos_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_inl, irLiftVec_posVar]
    norm_num
  have hXN : sdpXNeg Z = ![0] := by
    ext j
    fin_cases j
    simp only [Z, Z₁, Z₂, sdpXNeg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_inl, irLiftVec_negVar]
    norm_num
  have hR : sdpRob Z = 1 / 2 := by
    simp only [Z, Z₁, Z₂, sdpRob_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_inl, irLiftVec_robVar]
    norm_num
  have hUP : sdpUPos Z = ![1] := by
    ext j
    fin_cases j
    simp only [Z, Z₁, Z₂, sdpUPos_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_posVar, irLiftVec_robVar]
    norm_num
  have hUN : sdpUNeg Z = ![0] := by
    ext j
    fin_cases j
    simp only [Z, Z₁, Z₂, sdpUNeg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_negVar, irLiftVec_robVar]
    norm_num
  have hZnn : 0 ≤ Z := by
    intro r c
    have h1 : 0 ≤ Z₁ r c := by
      simp only [Z₁, irRankOneLift_def, Matrix.vecMulVec_apply]
      rcases r with ⟨⟩ | (⟨j | j⟩ | ⟨⟩) <;> rcases c with ⟨⟩ | (⟨j' | j'⟩ | ⟨⟩) <;>
        (try fin_cases j) <;> (try fin_cases j') <;> simp
    have h2 : 0 ≤ Z₂ r c := by
      simp only [Z₂, irRankOneLift_def, Matrix.vecMulVec_apply]
      rcases r with ⟨⟩ | (⟨j | j⟩ | ⟨⟩) <;> rcases c with ⟨⟩ | (⟨j' | j'⟩ | ⟨⟩) <;>
        (try fin_cases j) <;> (try fin_cases j') <;> simp
    simp only [Z, Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  have hDiag : sdpRobDiag Z ≤ 1 := by
    simp only [Z, Z₁, Z₂, sdpRobDiag_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_robVar]
    norm_num
  refine ⟨A_c, A_δ, b_c, b_δ, ℓ, u, Z, ?_, by linarith, fun hne ↦ ?_⟩
  · rw [mem_irSDPFeasibleSet_iff, matInner_homogConstMatrix]
    refine ⟨hPSD, h00, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hZnn, hDiag⟩
    · fin_cases i
      change matInner (irSDPConMatrix A_c A_δ b_c b_δ 0) Z ≤ 0
      rw [matInner_irSDPConMatrix_of_isSymm A_c A_δ b_c b_δ 0 hSymm h00, hXP, hXN, hR, hUP, hUN]
      simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_fin_one, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
    · fin_cases j
      rw [Pi.sub_apply, hXP, hXN]
      norm_num [ℓ]
    · fin_cases j
      rw [Pi.sub_apply, hXP, hXN]
      norm_num [u]
  · have h0 := congr_fun hne 0
    rw [hUP, hR, hXP] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- **Non-degenerate `Fin 2` non-rank-one SDP witness**: on `Fin 2` (`Nontrivial (Fin 2)`), the
convex combination
`Z = (2⁻¹ : ℝ) • irRankOneLift ![1, 0] ![0, 0] 0 + (2⁻¹ : ℝ) • irRankOneLift ![2, 1] ![0, 0] 1`
belongs to `irSDPFeasibleSet` on strictly positive interval data (`0 < A_δ`, `0 < b_δ`, `ℓ < u`),
satisfies `0 < sdpRob Z < 1`, and satisfies `sdpUPos Z ≠ sdpRob Z • sdpXPos Z`. -/
theorem exists_fin2_nonRankOne_mem_irSDPFeasibleSet :
    ∃ (A_c A_δ : Matrix (Fin 2) (Fin 2) ℝ) (b_c b_δ : Fin 2 → ℝ) (ℓ u : Fin 2 → ℝ)
      (Z : Matrix (Unit ⊕ IRVarIdx (Fin 2)) (Unit ⊕ IRVarIdx (Fin 2)) ℝ),
      0 < A_δ ∧ 0 < b_δ ∧ ℓ < u ∧
      Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      0 < sdpRob Z ∧ sdpRob Z < 1 ∧
      sdpUPos Z ≠ sdpRob Z • sdpXPos Z := by
  let A_c : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let A_δ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 1 / 4, 1 / 2]
  let b_c : Fin 2 → ℝ := ![5, 3]
  let b_δ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ℓ : Fin 2 → ℝ := ![0, 0]
  let u : Fin 2 → ℝ := ![2, 2]
  let Z₁ := irRankOneLift (![1, 0] : Fin 2 → ℝ) ![0, 0] 0
  let Z₂ := irRankOneLift (![2, 1] : Fin 2 → ℝ) ![0, 0] 1
  let Z : Matrix (Unit ⊕ IRVarIdx (Fin 2)) (Unit ⊕ IRVarIdx (Fin 2)) ℝ :=
    (2⁻¹ : ℝ) • Z₁ + (2⁻¹ : ℝ) • Z₂
  have hp₁ : ((![1, 0] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈
      irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      ⟨le_rfl, zero_le_one⟩, fun i ↦ by fin_cases i <;>
        (simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ], fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hp₂ : ((![2, 1] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ), (1 : ℝ)) ∈
      irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
    rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      ⟨zero_le_one, le_rfl⟩, fun i ↦ by fin_cases i <;>
        (simp only [A_c, A_δ, b_c, b_δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num),
      fun j ↦ by fin_cases j <;> norm_num [ℓ], fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hZ : Z ∈ irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u :=
    convex_irSDPFeasibleSet A_c A_δ b_c b_δ ℓ u
      (irRankOneLift_mem_irSDPFeasibleSet.mp hp₁)
      (irRankOneLift_mem_irSDPFeasibleSet.mp hp₂) (by norm_num) (by norm_num) (by norm_num)
  have hAδ : 0 < A_δ := Pi.lt_def.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A_δ],
    0, Pi.lt_def.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [A_δ], 0, by norm_num [A_δ]⟩⟩
  have hbδ : 0 < b_δ := Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [b_δ],
    0, by norm_num [b_δ]⟩
  have hlu : ℓ < u := Pi.lt_def.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [ℓ, u],
    0, by norm_num [ℓ, u]⟩
  have hR : sdpRob Z = 1 / 2 := by
    simp only [Z, Z₁, Z₂, sdpRob_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      irRankOneLift_def, Matrix.vecMulVec_apply, irLiftVec_inl, irLiftVec_robVar]
    norm_num
  refine ⟨A_c, A_δ, b_c, b_δ, ℓ, u, Z, hAδ, hbδ, hlu, hZ, by linarith, by linarith, fun hne ↦ ?_⟩
  have h0 := congr_fun hne 0
  simp only [Z, Z₁, Z₂, sdpUPos_apply, sdpXPos_apply, sdpRob_def, Matrix.add_apply,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, irRankOneLift_def, Matrix.vecMulVec_apply,
    irLiftVec_inl, irLiftVec_posVar, irLiftVec_robVar, Matrix.cons_val_zero] at h0
  norm_num at h0

end RadiotherapySDP

end Papers.arxiv_2601_17750
