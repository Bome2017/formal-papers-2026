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

public import Papers.arxiv_2601_17750.Scalarization
public import Papers.arxiv_2601_17750.IntervalMatrix
public import Papers.arxiv_2601_17750.SDPRelaxation

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced `(n + 2) × (n + 2)` Radiotherapy SDP Relaxation After Eliminating `x_- = 0`

Formalizes under standard Lean axioms the reduced `(n + 2) × (n + 2)` SDP relaxation obtained
after eliminating `x_- = 0` (`925 × 925` for `n = 923` in Section 5, lines 681–686, and
Section 2.5, lines 481–490, of `arXiv:2601.17750v1`), including `ReducedVarIdx`, `nonnegLiftVec`,
`nonnegRankOneLift`, coordinate extractors, symmetric constraint/objective matrices, full and
sparse border-nonnegative feasible sets, symmetry propagation, convexity, weighted-sum
scalarization sufficiency and completeness, rank-one feasibility equivalence, worst-case (`r = 1`)
Pareto and weak Pareto-front coincidence, and a non-degenerate `Fin 2` witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open Matrix

section ReducedSDP

/-- Reduced decision-variable index type `n ⊕ Unit` after eliminating `x_- = 0`. -/
abbrev ReducedVarIdx (n : Type*) : Type _ := n ⊕ Unit

/-- Homogenized coordinate vector `(1, x, r)` on `Unit ⊕ ReducedVarIdx n`. -/
def nonnegLiftVec {n : Type*} (x : n → ℝ) (r : ℝ) : Unit ⊕ ReducedVarIdx n → ℝ :=
  homogVec 1 (Sum.elim x (fun _ ↦ r))

theorem nonnegLiftVec_def {n : Type*} (x : n → ℝ) (r : ℝ) :
    nonnegLiftVec x r = homogVec 1 (Sum.elim x (fun _ ↦ r)) := rfl
@[simp, grind =] theorem nonnegLiftVec_inl {n : Type*} (x : n → ℝ) (r : ℝ) (u : Unit) :
    nonnegLiftVec x r (Sum.inl u) = 1 := rfl
@[simp, grind =] theorem nonnegLiftVec_var {n : Type*} (x : n → ℝ) (r : ℝ) (j : n) :
    nonnegLiftVec x r (Sum.inr (Sum.inl j)) = x j := rfl
@[simp, grind =] theorem nonnegLiftVec_rob {n : Type*} (x : n → ℝ) (r : ℝ) (u : Unit) :
    nonnegLiftVec x r (Sum.inr (Sum.inr u)) = r := rfl

/-- Rank-one outer-product lift `z zᵀ` of `(x, r)` on `Unit ⊕ ReducedVarIdx n`. -/
def nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ :=
  Matrix.vecMulVec (nonnegLiftVec x r) (nonnegLiftVec x r)

theorem nonnegRankOneLift_def {n : Type*} (x : n → ℝ) (r : ℝ) :
    nonnegRankOneLift x r = Matrix.vecMulVec (nonnegLiftVec x r) (nonnegLiftVec x r) := rfl

/-- Extraction of the linear beamlet vector `x` from the top border of `Z`. -/
def reducedSdpX {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) : n → ℝ :=
  fun j ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl j))
theorem reducedSdpX_def {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :
    reducedSdpX Z = fun j ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl j)) := rfl
@[simp, grind =] theorem reducedSdpX_apply {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) (j : n) :
    reducedSdpX Z j = Z (Sum.inl ()) (Sum.inr (Sum.inl j)) := rfl

/-- Extraction of the linear robustness coordinate `r` from the top border of `Z`. -/
def reducedSdpRob {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) : ℝ :=
  Z (Sum.inl ()) (Sum.inr (Sum.inr ()))
theorem reducedSdpRob_def {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :
    reducedSdpRob Z = Z (Sum.inl ()) (Sum.inr (Sum.inr ())) := rfl

/-- Extraction of the bilinear product column `(r * x)` from the last column of `Z`. -/
def reducedSdpU {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) : n → ℝ :=
  fun j ↦ Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ()))
theorem reducedSdpU_def {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :
    reducedSdpU Z = fun j ↦ Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ())) := rfl
@[simp, grind =] theorem reducedSdpU_apply {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) (j : n) :
    reducedSdpU Z j = Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ())) := rfl

/-- Extraction of the diagonal squared-robustness entry of `Z`. -/
def reducedSdpRobDiag {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) : ℝ :=
  Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))
theorem reducedSdpRobDiag_def {n : Type*}
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :
    reducedSdpRobDiag Z = Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := rfl

private theorem unit_default : (default : Unit) = () := rfl

@[simp] theorem reducedSdpX_nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    reducedSdpX (nonnegRankOneLift x r) = x := by
  ext j; simp [nonnegRankOneLift, Matrix.vecMulVec_apply]
@[simp] theorem reducedSdpRob_nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    reducedSdpRob (nonnegRankOneLift x r) = r := by
  simp [reducedSdpRob, nonnegRankOneLift, Matrix.vecMulVec_apply]
@[simp] theorem reducedSdpU_nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    reducedSdpU (nonnegRankOneLift x r) = r • x := by
  ext j; simp [nonnegRankOneLift, Matrix.vecMulVec_apply, mul_comm]
@[simp] theorem reducedSdpRobDiag_nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    reducedSdpRobDiag (nonnegRankOneLift x r) = r ^ 2 := by
  simp [reducedSdpRobDiag, nonnegRankOneLift, Matrix.vecMulVec_apply, sq]

theorem isSymm_nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    (nonnegRankOneLift x r).IsSymm := isSymm_vecMulVec _
theorem posSemidef_nonnegRankOneLift {n : Type*} (x : n → ℝ) (r : ℝ) :
    (nonnegRankOneLift x r).PosSemidef := posSemidef_vecMulVec _

/-- Symmetric block constraint matrix encoding the $i$-th bilinear constraint after `x_- = 0`. -/
noncomputable def nonnegIRSDPConMatrix {m n : Type*} (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (i : m) :
    Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of fun row col ↦
    match row, col with
    | Sum.inl _, Sum.inl _ => -2 * b_c i
    | Sum.inl _, Sum.inr (Sum.inl j) => A_c i j
    | Sum.inl _, Sum.inr (Sum.inr _) => b_δ i
    | Sum.inr (Sum.inl j), Sum.inl _ => A_c i j
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr _) => A_δ i j
    | Sum.inr (Sum.inr _), Sum.inl _ => b_δ i
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl j) => A_δ i j
    | _, _ => 0

/-- Symmetric block objective matrix encoding the $c$-th linear objective `(G *ᵥ x) c`. -/
noncomputable def nonnegIRSDPObjMatrix {k n : Type*} (G : Matrix k n ℝ) (c : k) :
    Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of fun row col ↦
    match row, col with
    | Sum.inl _, Sum.inr (Sum.inl j) => G c j
    | Sum.inr (Sum.inl j), Sum.inl _ => G c j
    | _, _ => 0

/-- Symmetric block objective matrix on `Unit ⊕ ReducedVarIdx n` encoding `-r`. -/
noncomputable def nonnegIRSDPRobMatrix (n : Type*) :
    Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of fun row col ↦
    match row, col with
    | Sum.inl _, Sum.inr (Sum.inr _) => -1
    | Sum.inr (Sum.inr _), Sum.inl _ => -1
    | _, _ => 0

/-- Combined objective matrix family over `k ⊕ Unit`. -/
noncomputable def nonnegIRSDPObjMatrixAll {k n : Type*} (G : Matrix k n ℝ) :
    k ⊕ Unit → Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ :=
  Sum.elim (nonnegIRSDPObjMatrix G) (fun _ ↦ nonnegIRSDPRobMatrix n)

theorem nonnegIRSDPObjMatrixAll_def {k n : Type*} (G : Matrix k n ℝ) :
    nonnegIRSDPObjMatrixAll G =
      Sum.elim (nonnegIRSDPObjMatrix G) (fun _ ↦ nonnegIRSDPRobMatrix n) := rfl
@[simp, grind =] theorem nonnegIRSDPObjMatrixAll_inl {k n : Type*} (G : Matrix k n ℝ) (c : k) :
    nonnegIRSDPObjMatrixAll G (Sum.inl c) = nonnegIRSDPObjMatrix G c := rfl
@[simp, grind =] theorem nonnegIRSDPObjMatrixAll_inr {k n : Type*} (G : Matrix k n ℝ) (u : Unit) :
    nonnegIRSDPObjMatrixAll G (Sum.inr u) = nonnegIRSDPRobMatrix n := rfl

/-- Weighted-sum scalarization matrix `∑ c, w c • nonnegIRSDPObjMatrixAll G c` over `k ⊕ Unit`. -/
noncomputable def nonnegIRSDPWeightedMatrix {k n : Type*} [Fintype k] (w : k ⊕ Unit → ℝ)
    (G : Matrix k n ℝ) : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ :=
  ∑ c, w c • nonnegIRSDPObjMatrixAll G c

theorem nonnegIRSDPWeightedMatrix_def {k n : Type*} [Fintype k] (w : k ⊕ Unit → ℝ)
    (G : Matrix k n ℝ) :
    nonnegIRSDPWeightedMatrix w G = ∑ c, w c • nonnegIRSDPObjMatrixAll G c := rfl

/-- Multi-criteria objective vector of the reduced radiotherapy SDP relaxation over `k ⊕ Unit`. -/
noncomputable def nonnegIRSDPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) : k ⊕ Unit → ℝ :=
  fun c ↦ matInner (nonnegIRSDPObjMatrixAll G c) Z

theorem nonnegIRSDPObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :
    nonnegIRSDPObj G Z = fun c ↦ matInner (nonnegIRSDPObjMatrixAll G c) Z := rfl
@[simp, grind =] theorem nonnegIRSDPObj_apply {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) (c : k ⊕ Unit) :
    nonnegIRSDPObj G Z c = matInner (nonnegIRSDPObjMatrixAll G c) Z := rfl

private lemma matInner_sum_left {ι m : Type*} [Fintype m] (s : Finset ι)
    (A : ι → Matrix m m ℝ) (B : Matrix m m ℝ) :
    matInner (∑ c ∈ s, A c) B = ∑ c ∈ s, matInner (A c) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matInner_add_left, ih, Finset.sum_insert ha]

/-- Pairing `nonnegIRSDPWeightedMatrix w G` against `Z` reproduces the multi-objective
weighted-sum scalarization `Multiobjective.weightedObj w (nonnegIRSDPObj G) Z`. -/
theorem matInner_nonnegIRSDPWeightedMatrix {k n : Type*} [Fintype k] [Fintype n]
    (w : k ⊕ Unit → ℝ) (G : Matrix k n ℝ)
    (Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :
    matInner (nonnegIRSDPWeightedMatrix w G) Z =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) Z := by
  rw [nonnegIRSDPWeightedMatrix_def, matInner_sum_left, Multiobjective.weightedObj_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [matInner_smul_left, nonnegIRSDPObj_apply]

/-- Exact trace inner product evaluation of `nonnegIRSDPConMatrix` on any symmetric matrix `Z`
with unit top-left entry `Z (Sum.inl ()) (Sum.inl ()) = 1`. -/
theorem matInner_nonnegIRSDPConMatrix_of_isSymm {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (i : m)
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hSymm : Z.IsSymm) (h00 : Z (Sum.inl ()) (Sum.inl ()) = 1) :
    matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z =
      (A_c *ᵥ reducedSdpX Z + A_δ *ᵥ reducedSdpU Z + reducedSdpRob Z • b_δ - b_c) i := by
  have hX : ∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inl ()) = reducedSdpX Z j :=
    fun j ↦ hSymm.apply _ _
  have hR : Z (Sum.inr (Sum.inr ())) (Sum.inl ()) = reducedSdpRob Z := hSymm.apply _ _
  have hU : ∀ j, Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl j)) = reducedSdpU Z j :=
    fun j ↦ hSymm.apply _ _
  rw [nonnegIRSDPConMatrix, matInner_smul_left, matInner_eq_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, unit_default, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, h00, hX, hR, hU, reducedSdpX_apply,
    reducedSdpRob, reducedSdpU_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  ring

/-- Exact rank-one identity equating `matInner (nonnegIRSDPConMatrix ...) (nonnegRankOneLift x r)`
with the $i$-th bilinear constraint residual of the reduced QCQP. -/
theorem matInner_nonnegIRSDPConMatrix_nonnegRankOneLift {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (i : m) (x : n → ℝ) (r : ℝ) :
    matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) (nonnegRankOneLift x r) =
      (A_c *ᵥ x + r • (A_δ *ᵥ x) + r • b_δ - b_c) i := by
  have h00 : nonnegRankOneLift x r (Sum.inl ()) (Sum.inl ()) = 1 := by
    simp [nonnegRankOneLift, Matrix.vecMulVec_apply]
  rw [matInner_nonnegIRSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i
    (isSymm_nonnegRankOneLift x r) h00]
  simp [Matrix.mulVec_smul]

/-- For any symmetric matrix `Z`, `nonnegIRSDPObj G Z` evaluates to
`Sum.elim (G *ᵥ reducedSdpX Z) (fun _ ↦ -reducedSdpRob Z)`. -/
theorem nonnegIRSDPObj_eq_of_isSymm {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ} (hSymm : Z.IsSymm) :
    nonnegIRSDPObj G Z = Sum.elim (G *ᵥ reducedSdpX Z) (fun _ ↦ -reducedSdpRob Z) := by
  ext idx; rcases idx with c | ⟨⟩
  · have hX : ∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inl ()) = reducedSdpX Z j :=
      fun j ↦ hSymm.apply _ _
    rw [nonnegIRSDPObj, nonnegIRSDPObjMatrixAll, Sum.elim_inl, nonnegIRSDPObjMatrix,
      matInner_smul_left, matInner_eq_sum]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, unit_default, Matrix.of_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, hX, reducedSdpX_apply, Sum.elim_inl,
      Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    ring
  · have hR : Z (Sum.inr (Sum.inr ())) (Sum.inl ()) = reducedSdpRob Z := hSymm.apply _ _
    rw [nonnegIRSDPObj, nonnegIRSDPObjMatrixAll, Sum.elim_inr, nonnegIRSDPRobMatrix,
      matInner_smul_left, matInner_eq_sum]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, unit_default, Matrix.of_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, hR, reducedSdpRob, Sum.elim_inr]
    ring

@[simp]
theorem nonnegIRSDPObj_nonnegRankOneLift {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (xr : (n → ℝ) × ℝ) :
    nonnegIRSDPObj G (nonnegRankOneLift xr.1 xr.2) =
      Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2) := by
  rw [nonnegIRSDPObj_eq_of_isSymm G (isSymm_nonnegRankOneLift xr.1 xr.2)]; simp

/-- Full entrywise-nonnegative reduced `(n + 2) × (n + 2)` SDP feasible set after eliminating
`x_- = 0`, including `Z_{jj} ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)`, `reducedSdpRobDiag Z ≤ 1`,
and `0 ≤ Z`. -/
def nonnegIRSDPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    Set (Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :=
  {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (ReducedVarIdx n)) Z = 1 ∧
    (∀ i, matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
    ℓ ≤ reducedSdpX Z ∧ reducedSdpX Z ≤ u ∧
    (∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)) ∧
    reducedSdpRobDiag Z ≤ 1 ∧ 0 ≤ Z}

theorem nonnegIRSDPFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u =
      {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (ReducedVarIdx n)) Z = 1 ∧
        (∀ i, matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ reducedSdpX Z ∧ reducedSdpX Z ≤ u ∧
        (∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)) ∧
        reducedSdpRobDiag Z ≤ 1 ∧ 0 ≤ Z} := rfl

@[simp, grind =]
theorem mem_nonnegIRSDPFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ} :
    Z ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      Z.PosSemidef ∧ matInner (homogConstMatrix (ReducedVarIdx n)) Z = 1 ∧
        (∀ i, matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ reducedSdpX Z ∧ reducedSdpX Z ≤ u ∧
        (∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)) ∧
        reducedSdpRobDiag Z ≤ 1 ∧ 0 ≤ Z := Iff.rfl

/-- Sparse border-nonnegative reduced `(n + 2) × (n + 2)` SDP feasible set replacing `0 ≤ Z` by
border nonnegativity `0 ≤ reducedSdpX Z ∧ 0 ≤ reducedSdpRob Z ∧ 0 ≤ reducedSdpU Z`
(`Z_{i,1} ≥ 0` and `Z_{925,j} ≥ 0` in Section 5, line 685). -/
def nonnegIRSDPSparseFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    Set (Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ) :=
  {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (ReducedVarIdx n)) Z = 1 ∧
    (∀ i, matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
    ℓ ≤ reducedSdpX Z ∧ reducedSdpX Z ≤ u ∧
    (∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)) ∧
    reducedSdpRobDiag Z ≤ 1 ∧
    0 ≤ reducedSdpX Z ∧ 0 ≤ reducedSdpRob Z ∧ 0 ≤ reducedSdpU Z}

theorem nonnegIRSDPSparseFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u =
      {Z | Z.PosSemidef ∧ matInner (homogConstMatrix (ReducedVarIdx n)) Z = 1 ∧
        (∀ i, matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ reducedSdpX Z ∧ reducedSdpX Z ≤ u ∧
        (∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)) ∧
        reducedSdpRobDiag Z ≤ 1 ∧
        0 ≤ reducedSdpX Z ∧ 0 ≤ reducedSdpRob Z ∧ 0 ≤ reducedSdpU Z} := rfl

@[simp, grind =]
theorem mem_nonnegIRSDPSparseFeasibleSet_iff {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ} :
    Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      Z.PosSemidef ∧ matInner (homogConstMatrix (ReducedVarIdx n)) Z = 1 ∧
        (∀ i, matInner (nonnegIRSDPConMatrix A_c A_δ b_c b_δ i) Z ≤ 0) ∧
        ℓ ≤ reducedSdpX Z ∧ reducedSdpX Z ≤ u ∧
        (∀ j, Z (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) ≤ max ((u j) ^ 2) ((ℓ j) ^ 2)) ∧
        reducedSdpRobDiag Z ≤ 1 ∧
        0 ≤ reducedSdpX Z ∧ 0 ≤ reducedSdpRob Z ∧ 0 ≤ reducedSdpU Z := Iff.rfl

/-- Inclusion of `nonnegIRSDPFeasibleSet` into `nonnegIRSDPSparseFeasibleSet`. -/
theorem nonnegIRSDPFeasibleSet_subset_sparse {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ⊆
      nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  rintro Z ⟨hPSD, h00, hCon, hℓ, hu, hDiagX, hDiagR, hZnn⟩
  exact ⟨hPSD, h00, hCon, hℓ, hu, hDiagX, hDiagR,
    fun j ↦ hZnn _ _, hZnn _ _, fun j ↦ hZnn _ _⟩

/-- Every matrix in `nonnegIRSDPSparseFeasibleSet` is symmetric and has top-left entry `1`. -/
theorem isSymm_and_one_of_mem_nonnegSparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZ : Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    Z.IsSymm ∧ Z (Sum.inl ()) (Sum.inl ()) = 1 :=
  ⟨by simpa [Matrix.IsSymm] using hZ.1.isHermitian,
    by rw [← matInner_homogConstMatrix Z]; exact hZ.2.1⟩

/-- **Sparse border nonnegativity and symmetry propagation (Section 5, lines 685–686)**:
for `Z ∈ nonnegIRSDPSparseFeasibleSet`, `Z_{i,1} ≥ 0` and `Z_{925,j} ≥ 0` imply
`∀ col, 0 ≤ Z (Sum.inl ()) col` and `∀ row, 0 ≤ Z row (Sum.inr (Sum.inr ()))`. -/
theorem nonnegIRSDPSparseFeasibleSet_border_symm {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZ : Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (∀ col, 0 ≤ Z (Sum.inl ()) col) ∧ (∀ row, 0 ≤ Z row (Sum.inr (Sum.inr ()))) := by
  obtain ⟨_, h00⟩ := isSymm_and_one_of_mem_nonnegSparse hZ
  refine ⟨?_, ?_⟩
  · rintro (⟨⟩ | (j | ⟨⟩))
    · rw [h00]; exact zero_le_one
    · exact hZ.2.2.2.2.2.2.2.1 j
    · exact hZ.2.2.2.2.2.2.2.2.1
  · rintro (⟨⟩ | (j | ⟨⟩))
    · exact hZ.2.2.2.2.2.2.2.2.1
    · exact hZ.2.2.2.2.2.2.2.2.2 j
    · exact hZ.1.diag_nonneg

/-- Convexity of `nonnegIRSDPSparseFeasibleSet`. -/
theorem convex_nonnegIRSDPSparseFeasibleSet {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    Convex ℝ (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) := by
  rintro Z₁ ⟨hPSD₁, h00₁, hCon₁, hℓ₁, hu₁, hDX₁, hDR₁, hX₁, hR₁, hU₁⟩
    Z₂ ⟨hPSD₂, h00₂, hCon₂, hℓ₂, hu₂, hDX₂, hDR₂, hX₂, hR₂, hU₂⟩ a b ha hb hab
  have hcomb (c₁ c₂ d : ℝ) (h₁ : c₁ ≤ d) (h₂ : c₂ ≤ d) : a * c₁ + b * c₂ ≤ d := by
    have := mul_le_mul_of_nonneg_left h₁ ha
    have := mul_le_mul_of_nonneg_left h₂ hb
    have : a * d + b * d = d := by linear_combination d * hab
    linarith
  refine ⟨(hPSD₁.smul ha).add (hPSD₂.smul hb), ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ ?_, ?_,
    fun j ↦ add_nonneg (mul_nonneg ha (hX₁ j)) (mul_nonneg hb (hX₂ j)),
    add_nonneg (mul_nonneg ha hR₁) (mul_nonneg hb hR₂),
    fun j ↦ add_nonneg (mul_nonneg ha (hU₁ j)) (mul_nonneg hb (hU₂ j))⟩
  · rw [matInner_add_right, matInner_smul_right, matInner_smul_right, h00₁, h00₂]; linarith
  · rw [matInner_add_right, matInner_smul_right, matInner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hCon₁ i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hCon₂ i))
  · have h := hcomb (-reducedSdpX Z₁ j) (-reducedSdpX Z₂ j) (-ℓ j)
      (neg_le_neg (hℓ₁ j)) (neg_le_neg (hℓ₂ j))
    simp only [reducedSdpX_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    linarith
  · simpa only [reducedSdpX_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      hcomb _ _ (u j) (hu₁ j) (hu₂ j)
  · simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      hcomb _ _ (max ((u j) ^ 2) ((ℓ j) ^ 2)) (hDX₁ j) (hDX₂ j)
  · simp only [reducedSdpRobDiag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hDR₁ hDR₂ ⊢
    nlinarith

/-- Convexity of `nonnegIRSDPFeasibleSet`. -/
theorem convex_nonnegIRSDPFeasibleSet {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    Convex ℝ (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  have hSp := convex_nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u
    (nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ₁)
    (nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ₂) ha hb hab
  refine ⟨hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.1, hSp.2.2.2.2.2.1,
    hSp.2.2.2.2.2.2.1, fun r c ↦ ?_⟩
  simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hZ₁.2.2.2.2.2.2.2 r c))
    (mul_nonneg hb (hZ₂.2.2.2.2.2.2.2 r c))

/-- For any `Z ∈ nonnegIRSDPSparseFeasibleSet`, `reducedSdpRob Z ∈ Set.Icc 0 1`. -/
theorem reducedSdpRob_mem_Icc_of_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZ : Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    reducedSdpRob Z ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, h00⟩ := isSymm_and_one_of_mem_nonnegSparse hZ
  have hsq : (reducedSdpRob Z) ^ 2 ≤ 1 :=
    (sq_le_diag_of_posSemidef_border_one hZ.1 h00 (Sum.inr ())).trans hZ.2.2.2.2.2.2.1
  exact ⟨hZ.2.2.2.2.2.2.2.2.1, by nlinarith⟩

/-- For any `Z ∈ nonnegIRSDPFeasibleSet`, `reducedSdpRob Z ∈ Set.Icc 0 1`. -/
theorem reducedSdpRob_mem_Icc {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZ : Z ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    reducedSdpRob Z ∈ Set.Icc (0 : ℝ) 1 :=
  reducedSdpRob_mem_Icc_of_sparse (nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ)

private theorem mem_reducedQCQP_of_nonnegRankOneLift_sparse {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {x : n → ℝ} {r : ℝ}
    (hSp : nonnegRankOneLift x r ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (x, r) ∈ {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
      ℓ ≤ xr.1 ∧ xr.1 ≤ u} := by
  have hrIcc := reducedSdpRob_mem_Icc_of_sparse hSp
  rw [reducedSdpRob_nonnegRankOneLift] at hrIcc
  rw [Set.mem_ofPred_eq]
  refine ⟨by simpa using hSp.2.2.2.2.2.2.2.1, hrIcc, fun i ↦ ?_,
    by simpa using hSp.2.2.2.1, by simpa using hSp.2.2.2.2.1⟩
  rw [Pi.zero_apply]
  have hi := hSp.2.2.1 i
  rwa [matInner_nonnegIRSDPConMatrix_nonnegRankOneLift] at hi

/-- **Exact rank-one equivalence for the reduced SDP**: `(x, r)` satisfies the reduced nonnegative
QCQP constraints if and only if `nonnegRankOneLift x r ∈ nonnegIRSDPFeasibleSet`. -/
theorem nonnegRankOneLift_mem_nonnegIRSDPFeasibleSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {x : n → ℝ} {r : ℝ} :
    nonnegRankOneLift x r ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      (x, r) ∈ {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ xr.1 ∧ xr.1 ≤ u} := by
  constructor
  · exact fun hZ ↦ mem_reducedQCQP_of_nonnegRankOneLift_sparse
      (nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ)
  · rw [Set.mem_ofPred_eq]
    rintro ⟨hx, ⟨hr0, hr1⟩, hCon, hℓ, hu⟩
    have hvec_nn : ∀ idx, 0 ≤ nonnegLiftVec x r idx := by
      rintro (⟨⟩ | (j | ⟨⟩)); exacts [zero_le_one, hx j, hr0]
    refine ⟨posSemidef_nonnegRankOneLift _ _, ?_, fun i ↦ ?_, ?_, ?_, fun j ↦ ?_, ?_,
      fun row col ↦ ?_⟩
    · rw [matInner_homogConstMatrix]; simp [nonnegRankOneLift, Matrix.vecMulVec_apply]
    · rw [matInner_nonnegIRSDPConMatrix_nonnegRankOneLift]; exact hCon i
    · simpa using hℓ
    · simpa using hu
    · simp only [nonnegRankOneLift, Matrix.vecMulVec_apply, nonnegLiftVec_var]
      cases le_total 0 (x j) with
      | inl h => exact le_max_of_le_left (by nlinarith [hℓ j, hu j])
      | inr h => exact le_max_of_le_right (by nlinarith [hℓ j, hu j])
    · rw [reducedSdpRobDiag_nonnegRankOneLift]; nlinarith
    · simp only [Matrix.zero_apply, nonnegRankOneLift, Matrix.vecMulVec_apply]
      exact mul_nonneg (hvec_nn row) (hvec_nn col)

/-- **Exact rank-one equivalence for the sparse reduced SDP**: `(x, r)` satisfies the reduced
nonnegative QCQP constraints if and only if
`nonnegRankOneLift x r ∈ nonnegIRSDPSparseFeasibleSet`. -/
theorem nonnegRankOneLift_mem_nonnegIRSDPSparseFeasibleSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {x : n → ℝ} {r : ℝ} :
    nonnegRankOneLift x r ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      (x, r) ∈ {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ xr.1 ∧ xr.1 ≤ u} :=
  ⟨mem_reducedQCQP_of_nonnegRankOneLift_sparse,
    fun hx ↦ nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _
      (nonnegRankOneLift_mem_nonnegIRSDPFeasibleSet.mpr hx)⟩

/-- Any feasible minimizer `ZStar` of `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPFeasibleSet` under nonnegative weights `∀ c, 0 ≤ w c` with at least one strictly
positive weight `∃ c₀, 0 < w c₀` is weakly Pareto efficient for `nonnegIRSDPObj G`. -/
theorem isWeaklyEfficient_of_isMinOn_nonnegIRSDPWeightedMatrix {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZStar : ZStar ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c) (hw_pos : ∃ c₀, 0 < w c₀)
    (hmin : IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
      (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsWeaklyEfficient (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (nonnegIRSDPObj G) ZStar := by
  have hobj : matInner (nonnegIRSDPWeightedMatrix w G) =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) :=
    funext (matInner_nonnegIRSDPWeightedMatrix w G)
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hZStar hw hw_pos (hobj ▸ hmin)

/-- Any feasible minimizer `ZStar` of `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPFeasibleSet` under strictly positive weights `∀ c, 0 < w c` is Pareto efficient for
`nonnegIRSDPObj G`. -/
theorem isEfficient_of_isMinOn_nonnegIRSDPWeightedMatrix_pos {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZStar : ZStar ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 < w c)
    (hmin : IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
      (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsEfficient (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (nonnegIRSDPObj G) ZStar := by
  have hobj : matInner (nonnegIRSDPWeightedMatrix w G) =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) :=
    funext (matInner_nonnegIRSDPWeightedMatrix w G)
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hZStar hw (hobj ▸ hmin)

/-- Any unique feasible minimizer `ZStar` of `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPFeasibleSet` under nonnegative weights `∀ c, 0 ≤ w c` is strictly Pareto efficient for
`nonnegIRSDPObj G`. -/
theorem isStrictlyEfficient_of_unique_isMinOn_nonnegIRSDPWeightedMatrix {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZStar : ZStar ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c)
    (hmin : IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
      (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar)
    (huniq : ∀ Z ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u,
      IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
        (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) Z → Z = ZStar) :
    IsStrictlyEfficient (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (nonnegIRSDPObj G) ZStar := by
  have hobj : matInner (nonnegIRSDPWeightedMatrix w G) =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) :=
    funext (matInner_nonnegIRSDPWeightedMatrix w G)
  exact isStrictlyEfficient_of_unique_isMinOn_weightedObj hZStar hw
    (hobj ▸ hmin) fun Z hZ hZmin ↦ huniq Z hZ (hobj.symm ▸ hZmin)

/-- Any feasible minimizer `ZStar` of `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPSparseFeasibleSet` under nonnegative weights `∀ c, 0 ≤ w c` with at least one
strictly positive weight `∃ c₀, 0 < w c₀` is weakly Pareto efficient for `nonnegIRSDPObj G`. -/
theorem isWeaklyEfficient_of_isMinOn_nonnegIRSDPSparseWeightedMatrix {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZStar : ZStar ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c) (hw_pos : ∃ c₀, 0 < w c₀)
    (hmin : IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
      (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsWeaklyEfficient (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (nonnegIRSDPObj G) ZStar := by
  have hobj : matInner (nonnegIRSDPWeightedMatrix w G) =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) :=
    funext (matInner_nonnegIRSDPWeightedMatrix w G)
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hZStar hw hw_pos (hobj ▸ hmin)

/-- Any feasible minimizer `ZStar` of `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPSparseFeasibleSet` under strictly positive weights `∀ c, 0 < w c` is Pareto efficient
for `nonnegIRSDPObj G`. -/
theorem isEfficient_of_isMinOn_nonnegIRSDPSparseWeightedMatrix_pos {k m n : Type*} [Fintype k]
    [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {w : k ⊕ Unit → ℝ} {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZStar : ZStar ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 < w c)
    (hmin : IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
      (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar) :
    Multiobjective.IsEfficient (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (nonnegIRSDPObj G) ZStar := by
  have hobj : matInner (nonnegIRSDPWeightedMatrix w G) =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) :=
    funext (matInner_nonnegIRSDPWeightedMatrix w G)
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hZStar hw (hobj ▸ hmin)

/-- Any unique feasible minimizer `ZStar` of `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPSparseFeasibleSet` under nonnegative weights `∀ c, 0 ≤ w c` is strictly Pareto
efficient for `nonnegIRSDPObj G`. -/
theorem isStrictlyEfficient_of_unique_isMinOn_nonnegIRSDPSparseWeightedMatrix {k m n : Type*}
    [Fintype k] [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {G : Matrix k n ℝ} {w : k ⊕ Unit → ℝ}
    {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZStar : ZStar ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hw : ∀ c, 0 ≤ w c)
    (hmin : IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
      (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar)
    (huniq : ∀ Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u,
      IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
        (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) Z → Z = ZStar) :
    IsStrictlyEfficient (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
      (nonnegIRSDPObj G) ZStar := by
  have hobj : matInner (nonnegIRSDPWeightedMatrix w G) =
      Multiobjective.weightedObj w (nonnegIRSDPObj G) :=
    funext (matInner_nonnegIRSDPWeightedMatrix w G)
  exact isStrictlyEfficient_of_unique_isMinOn_weightedObj hZStar hw
    (hobj ▸ hmin) fun Z hZ hZmin ↦ huniq Z hZ (hobj.symm ▸ hZmin)

private lemma convexOn_nonnegIRSDPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {S : Set (Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ)}
    (hS : Convex ℝ S) (c : k ⊕ Unit) :
    ConvexOn ℝ S (fun Z ↦ nonnegIRSDPObj G Z c) := by
  refine ⟨hS, fun Z₁ _ Z₂ _ a b _ _ _ ↦ ?_⟩
  simp only [nonnegIRSDPObj_apply, matInner_add_right, matInner_smul_right, smul_eq_mul, le_refl]

/-- **Weighted-sum completeness for the full reduced SDP**: a matrix `ZStar` is weakly Pareto
efficient for `nonnegIRSDPObj G` over `nonnegIRSDPFeasibleSet` if and only if `ZStar` is feasible
and minimizes `matInner (nonnegIRSDPWeightedMatrix w G)` over `nonnegIRSDPFeasibleSet` for some
nonnegative weights `w` summing to `1`. -/
theorem isWeaklyEfficient_nonnegIRSDPFeasibleSet_iff_exists_nonneg_sum_one_isMinOn
    {k m n : Type*} [Fintype k] [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ}
    {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ} :
    Multiobjective.IsWeaklyEfficient (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRSDPObj G) ZStar ↔
      ZStar ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        ∃ w : k ⊕ Unit → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
          IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
            (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar := by
  have hS := convex_nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u
  rw [Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hS
    (convexOn_nonnegIRSDPObj G hS)]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [show Multiobjective.weightedObj w (nonnegIRSDPObj G) =
    matInner (nonnegIRSDPWeightedMatrix w G) from
    (funext (matInner_nonnegIRSDPWeightedMatrix w G)).symm]

/-- **Weighted-sum completeness for the sparse reduced SDP**: a matrix `ZStar` is weakly Pareto
efficient for `nonnegIRSDPObj G` over `nonnegIRSDPSparseFeasibleSet` if and only if `ZStar` is
feasible and minimizes `matInner (nonnegIRSDPWeightedMatrix w G)` over
`nonnegIRSDPSparseFeasibleSet` for some nonnegative weights `w` summing to `1`. -/
theorem isWeaklyEfficient_nonnegIRSDPSparseFeasibleSet_iff_exists_nonneg_sum_one_isMinOn
    {k m n : Type*} [Fintype k] [Fintype n] {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ}
    {ℓ u : n → ℝ} {G : Matrix k n ℝ}
    {ZStar : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ} :
    Multiobjective.IsWeaklyEfficient (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRSDPObj G) ZStar ↔
      ZStar ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
        ∃ w : k ⊕ Unit → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
          IsMinOn (matInner (nonnegIRSDPWeightedMatrix w G))
            (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) ZStar := by
  have hS := convex_nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u
  rw [Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hS
    (convexOn_nonnegIRSDPObj G hS)]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [show Multiobjective.weightedObj w (nonnegIRSDPObj G) =
    matInner (nonnegIRSDPWeightedMatrix w G) from
    (funext (matInner_nonnegIRSDPWeightedMatrix w G)).symm]

private theorem mem_reducedQCQP_of_sparse_rob_eq_one {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {Z : Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ}
    (hZ : Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (hr1 : reducedSdpRob Z = 1) :
    (reducedSdpX Z, reducedSdpRob Z) ∈
      {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ xr.1 ∧ xr.1 ≤ u} := by
  obtain ⟨hSymm, h00⟩ := isSymm_and_one_of_mem_nonnegSparse hZ
  have hcol := (col_eq_border_of_posSemidef_border_one_diag_le_one hZ.1 h00 hr1
    hZ.2.2.2.2.2.2.1).2
  have hU : reducedSdpU Z = reducedSdpX Z := by
    ext j; rw [reducedSdpU_apply, hcol (Sum.inr (Sum.inl j)), reducedSdpX_apply]
    exact hSymm.apply _ _
  refine ⟨hZ.2.2.2.2.2.2.2.1, ?_, fun i ↦ ?_, hZ.2.2.2.1, hZ.2.2.2.2.1⟩
  · rw [hr1]; exact ⟨zero_le_one, le_rfl⟩
  · have hCon := hZ.2.2.1 i
    rw [matInner_nonnegIRSDPConMatrix_of_isSymm A_c A_δ b_c b_δ i hSymm h00, hU, hr1] at hCon
    simpa [hr1] using hCon

private theorem paretoFront_reducedSDP_inter_rob_eq_one_aux {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ)
    (S : Set (Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ))
    (hSub : S ⊆ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLift : ∀ x r, (x, r) ∈ {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
      ℓ ≤ xr.1 ∧ xr.1 ≤ u} → nonnegRankOneLift x r ∈ S) :
    {y ∈ Multiobjective.paretoFront S (nonnegIRSDPObj G) | y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.paretoFront {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧
          xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧ A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) +
            xr.2 • b_δ - b_c ≤ 0 ∧ ℓ ≤ xr.1 ∧ xr.1 ≤ u}
        (fun xr ↦ Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)) | y (Sum.inr ()) = -1} := by
  ext y; simp only [Set.mem_ofPred_eq, Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨⟨Z, hEff, rfl⟩, hy⟩
    have hSp := hSub hEff.mem
    have hSymm := (isSymm_and_one_of_mem_nonnegSparse hSp).1
    have hr1 : reducedSdpRob Z = 1 := by
      rw [nonnegIRSDPObj_eq_of_isSymm G hSymm, Sum.elim_inr] at hy; linarith
    have hobj : Sum.elim (G *ᵥ reducedSdpX Z) (fun _ ↦ -reducedSdpRob Z) = nonnegIRSDPObj G Z :=
      (nonnegIRSDPObj_eq_of_isSymm G hSymm).symm
    refine ⟨⟨(reducedSdpX Z, reducedSdpRob Z), Multiobjective.isEfficient_iff.mpr
      ⟨mem_reducedQCQP_of_sparse_rob_eq_one hSp hr1, fun xr hxr hlt ↦ ?_⟩, hobj⟩, hy⟩
    rw [hobj, ← nonnegIRSDPObj_nonnegRankOneLift G xr] at hlt
    exact hEff.not_lt (hLift xr.1 xr.2 hxr) hlt
  · rintro ⟨⟨xr, hPEff, rfl⟩, hy⟩
    have hr1 : xr.2 = 1 := by simp only [Sum.elim_inr] at hy; linarith
    refine ⟨⟨nonnegRankOneLift xr.1 xr.2, Multiobjective.isEfficient_iff.mpr
      ⟨hLift xr.1 xr.2 hPEff.mem, fun Z hZ hlt ↦ ?_⟩,
      nonnegIRSDPObj_nonnegRankOneLift G xr⟩, hy⟩
    rw [nonnegIRSDPObj_nonnegRankOneLift] at hlt
    have hSp := hSub hZ
    obtain ⟨hSymm, _⟩ := isSymm_and_one_of_mem_nonnegSparse hSp
    have hRob_ge : 1 ≤ reducedSdpRob Z := by
      have hinr := hlt.le (Sum.inr ())
      rw [nonnegIRSDPObj_eq_of_isSymm G hSymm, Sum.elim_inr, Sum.elim_inr, hr1] at hinr; linarith
    have hRob_eq : reducedSdpRob Z = 1 :=
      le_antisymm (reducedSdpRob_mem_Icc_of_sparse hSp).2 hRob_ge
    have hq_mem := mem_reducedQCQP_of_sparse_rob_eq_one hSp hRob_eq
    rw [nonnegIRSDPObj_eq_of_isSymm G hSymm] at hlt; exact hPEff.not_lt hq_mem hlt

/-- **Worst-case (`r = 1`) Pareto-front coincidence (sparse reduced SDP)**: the worst-case slice
`y (Sum.inr ()) = -1` of the sparse reduced SDP Pareto front coincides with the worst-case slice of
the reduced nonnegative QCQP Pareto front. -/
theorem paretoFront_nonnegIRSDPSparse_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.paretoFront
        (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (nonnegIRSDPObj G) |
        y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.paretoFront {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧
          xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧ A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) +
            xr.2 • b_δ - b_c ≤ 0 ∧ ℓ ≤ xr.1 ∧ xr.1 ≤ u}
        (fun xr ↦ Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)) | y (Sum.inr ()) = -1} :=
  paretoFront_reducedSDP_inter_rob_eq_one_aux G A_c A_δ b_c b_δ ℓ u _ subset_rfl
    fun _ _ h ↦ nonnegRankOneLift_mem_nonnegIRSDPSparseFeasibleSet.mpr h

/-- **Worst-case (`r = 1`) Pareto-front coincidence (full reduced SDP)**: the worst-case slice
`y (Sum.inr ()) = -1` of the full reduced SDP Pareto front coincides with the worst-case slice of
the reduced nonnegative QCQP Pareto front. -/
theorem paretoFront_nonnegIRSDP_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.paretoFront
        (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (nonnegIRSDPObj G) |
        y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.paretoFront {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧
          xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧ A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) +
            xr.2 • b_δ - b_c ≤ 0 ∧ ℓ ≤ xr.1 ∧ xr.1 ≤ u}
        (fun xr ↦ Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)) | y (Sum.inr ()) = -1} :=
  paretoFront_reducedSDP_inter_rob_eq_one_aux G A_c A_δ b_c b_δ ℓ u _
    (nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _)
    fun _ _ h ↦ nonnegRankOneLift_mem_nonnegIRSDPFeasibleSet.mpr h

private theorem weakParetoFront_reducedSDP_inter_rob_eq_one_aux {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ)
    (S : Set (Matrix (Unit ⊕ ReducedVarIdx n) (Unit ⊕ ReducedVarIdx n) ℝ))
    (hSub : S ⊆ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u)
    (hLift : ∀ x r, (x, r) ∈ {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
      ℓ ≤ xr.1 ∧ xr.1 ≤ u} → nonnegRankOneLift x r ∈ S) :
    {y ∈ Multiobjective.weakParetoFront S (nonnegIRSDPObj G) | y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.weakParetoFront {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧
          xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧ A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) +
            xr.2 • b_δ - b_c ≤ 0 ∧ ℓ ≤ xr.1 ∧ xr.1 ≤ u}
        (fun xr ↦ Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)) | y (Sum.inr ()) = -1} := by
  ext y; simp only [Set.mem_ofPred_eq, Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨⟨Z, hEff, rfl⟩, hy⟩
    have hSp := hSub hEff.mem
    have hSymm := (isSymm_and_one_of_mem_nonnegSparse hSp).1
    have hr1 : reducedSdpRob Z = 1 := by
      rw [nonnegIRSDPObj_eq_of_isSymm G hSymm, Sum.elim_inr] at hy; linarith
    have hobj : Sum.elim (G *ᵥ reducedSdpX Z) (fun _ ↦ -reducedSdpRob Z) = nonnegIRSDPObj G Z :=
      (nonnegIRSDPObj_eq_of_isSymm G hSymm).symm
    refine ⟨⟨(reducedSdpX Z, reducedSdpRob Z), Multiobjective.isWeaklyEfficient_iff.mpr
      ⟨mem_reducedQCQP_of_sparse_rob_eq_one hSp hr1, fun xr hxr hdom ↦ ?_⟩, hobj⟩, hy⟩
    rw [hobj, ← nonnegIRSDPObj_nonnegRankOneLift G xr] at hdom
    exact hEff.not_stronglyDominates (hLift xr.1 xr.2 hxr) hdom
  · rintro ⟨⟨xr, hPEff, rfl⟩, hy⟩
    have hr1 : xr.2 = 1 := by simp only [Sum.elim_inr] at hy; linarith
    refine ⟨⟨nonnegRankOneLift xr.1 xr.2, Multiobjective.isWeaklyEfficient_iff.mpr
      ⟨hLift xr.1 xr.2 hPEff.mem, fun Z hZ hdom ↦ ?_⟩,
      nonnegIRSDPObj_nonnegRankOneLift G xr⟩, hy⟩
    have hinr := Multiobjective.stronglyDominates_iff.mp hdom (Sum.inr ())
    rw [nonnegIRSDPObj_nonnegRankOneLift, Sum.elim_inr, hr1,
      nonnegIRSDPObj_eq_of_isSymm G (isSymm_and_one_of_mem_nonnegSparse (hSub hZ)).1,
      Sum.elim_inr] at hinr
    have hrob := (reducedSdpRob_mem_Icc_of_sparse (hSub hZ)).2
    linarith

/-- **Worst-case (`r = 1`) weak Pareto-front coincidence (sparse reduced SDP)**: the worst-case
slice `y (Sum.inr ()) = -1` of the sparse reduced SDP weak Pareto front coincides with the
worst-case slice of the reduced nonnegative QCQP weak Pareto front. -/
theorem weakParetoFront_nonnegIRSDPSparse_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.weakParetoFront
        (nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u) (nonnegIRSDPObj G) |
        y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.weakParetoFront {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧
          xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧ A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) +
            xr.2 • b_δ - b_c ≤ 0 ∧ ℓ ≤ xr.1 ∧ xr.1 ≤ u}
        (fun xr ↦ Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)) | y (Sum.inr ()) = -1} :=
  weakParetoFront_reducedSDP_inter_rob_eq_one_aux G A_c A_δ b_c b_δ ℓ u _ subset_rfl
    fun _ _ h ↦ nonnegRankOneLift_mem_nonnegIRSDPSparseFeasibleSet.mpr h

/-- **Worst-case (`r = 1`) weak Pareto-front coincidence (full reduced SDP)**: the worst-case
slice `y (Sum.inr ()) = -1` of the full reduced SDP weak Pareto front coincides with the
worst-case slice of the reduced nonnegative QCQP weak Pareto front. -/
theorem weakParetoFront_nonnegIRSDP_inter_rob_eq_one {k m n : Type*} [Fintype n]
    (G : Matrix k n ℝ) (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    {y ∈ Multiobjective.weakParetoFront
        (nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u) (nonnegIRSDPObj G) |
        y (Sum.inr ()) = -1} =
      {y ∈ Multiobjective.weakParetoFront {xr : (n → ℝ) × ℝ | 0 ≤ xr.1 ∧
          xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧ A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) +
            xr.2 • b_δ - b_c ≤ 0 ∧ ℓ ≤ xr.1 ∧ xr.1 ≤ u}
        (fun xr ↦ Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)) | y (Sum.inr ()) = -1} :=
  weakParetoFront_reducedSDP_inter_rob_eq_one_aux G A_c A_δ b_c b_δ ℓ u _
    (nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _)
    fun _ _ h ↦ nonnegRankOneLift_mem_nonnegIRSDPFeasibleSet.mpr h

/-- Non-degenerate `Fin 2` witness inhabiting both `nonnegIRSDPFeasibleSet` and
`nonnegIRSDPSparseFeasibleSet` with `0 < A_δ`, `0 < b_δ`, and interior `r = 1 / 2 ∈ (0, 1)`. -/
theorem exists_nontrivial_nonnegIRSDPFeasibleSet :
    ∃ (A_c A_δ : Matrix (Fin 2) (Fin 2) ℝ) (b_c b_δ : Fin 2 → ℝ) (ℓ u : Fin 2 → ℝ)
      (Z : Matrix (Unit ⊕ ReducedVarIdx (Fin 2)) (Unit ⊕ ReducedVarIdx (Fin 2)) ℝ),
      Z ∈ nonnegIRSDPFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      Z ∈ nonnegIRSDPSparseFeasibleSet A_c A_δ b_c b_δ ℓ u ∧
      Z ≠ 0 ∧ 0 < reducedSdpRob Z ∧ reducedSdpRob Z < 1 ∧ reducedSdpX Z ≠ 0 := by
  let Z := nonnegRankOneLift (![1, 2] : Fin 2 → ℝ) (1 / 2)
  have hZ : Z ∈ nonnegIRSDPFeasibleSet !![1, 1; 0, 1] !![(1 / 10 : ℝ), 0; 0, 1 / 10]
      ![4, 3] ![1 / 5, 1 / 5] ![0, 0] ![3, 3] := by
    rw [nonnegRankOneLift_mem_nonnegIRSDPFeasibleSet, Set.mem_ofPred_eq]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num, fun i ↦ ?_,
      fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one,
          cons_val_fin_one]
        norm_num
  refine ⟨_, _, _, _, _, _, Z, hZ, nonnegIRSDPFeasibleSet_subset_sparse _ _ _ _ _ _ hZ,
    fun h0 ↦ ?_, by simp [Z], by simp [Z]; norm_num, fun h0 ↦ ?_⟩
  · have h00 : Z (Sum.inl ()) (Sum.inl ()) = 0 := by rw [h0]; rfl
    simp [Z, nonnegRankOneLift, Matrix.vecMulVec_apply] at h00
  · have hx00 : reducedSdpX Z 0 = 0 := by rw [h0]; rfl
    simp [Z, nonnegRankOneLift, Matrix.vecMulVec_apply] at hx00

end ReducedSDP

end Papers.arxiv_2601_17750
