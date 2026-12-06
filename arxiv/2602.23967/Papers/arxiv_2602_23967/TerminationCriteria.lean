module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongpei Li, Yicheng Huang, Huikang Liu,
   Dongdong Ge, Yinyu Ye, "PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP",
   arXiv:2602.23967, https://arxiv.org/abs/2602.23967v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23967.KKTConditions

/-!
# Normalized $L_\infty$ Residuals and Termination Criteria for Convex QP

Coordinatewise $L_\infty$ norms on `EuclideanSpace` and extended-real bound vectors,
$L_\infty \leftrightarrow L_2$ comparison bounds, normalized primal, dual, and duality-gap
residuals, zero-tolerance KKT and saddle-point equivalences, and quantitative violation bounds
from Section 4.2 of Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II:
An Enhanced Version of PDHCG for Large-Scale Convex QP* (`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.eucLinfNorm`, `Papers.arxiv_2602_23967.eucLinfNorm_le_norm`,
  `Papers.arxiv_2602_23967.norm_le_sqrt_card_mul_eucLinfNorm`,
  `Papers.arxiv_2602_23967.erealBoundLinfNorm`,
  `Papers.arxiv_2602_23967.qpPrimalResidual`, `Papers.arxiv_2602_23967.qpDualResidual`,
  `Papers.arxiv_2602_23967.qpGapResidual`, `Papers.arxiv_2602_23967.qpMaxResidual`,
  `Papers.arxiv_2602_23967.SatisfiesQPTermination`,
  `Papers.arxiv_2602_23967.satisfiesQPTermination_zero_iff_isTwoSidedQPKKT`,
  `Papers.arxiv_2602_23967.satisfiesQPTermination_zero_iff_isQPSaddlePoint`,
  `Papers.arxiv_2602_23967.exists_fin2_kkt_and_termination_witness`.

## Source correspondence

Anchored to `text/kkt.tex` (`arXiv:2602.23967v1`, Section 4.2):

- Section 4.2 Termination Criteria, Eqs. (12)–(15) (lines 17–41):
  `eucLinfNorm`, `eucLinfNorm_def`, `eucLinfNorm_nonneg`, `eucLinfNorm_zero`, `eucLinfNorm_neg`,
  `eucLinfNorm_smul`, `eucLinfNorm_add_le`, `eucLinfNorm_eq_zero_iff`, `abs_apply_le_eucLinfNorm`,
  `eucLinfNorm_le_iff`, `eucLinfNorm_le_norm`, `norm_le_sqrt_card_mul_eucLinfNorm`,
  `erealBoundLinfNorm`, `erealBoundLinfNorm_def`, `erealBoundLinfNorm_nonneg`,
  `erealBoundLinfNorm_coe`, `erealBoundLinfNorm_bot`, `erealBoundLinfNorm_top`,
  `abs_toReal_le_erealBoundLinfNorm`, `qpPrimalResidual`, `qpPrimalResidual_def`,
  `one_le_qpPrimalResidual_denom`, `qpPrimalResidual_denom_pos`, `qpPrimalResidual_nonneg`,
  `qpPrimalResidual_eq_zero_iff`, `qpDualResidual`, `qpDualResidual_def`,
  `one_le_qpDualResidual_denom`, `qpDualResidual_denom_pos`, `qpDualResidual_nonneg`,
  `qpDualResidual_eq_zero_iff`, `qpGapResidual`, `qpGapResidual_def`, `qpGapResidual_eq_div_obj`,
  `one_le_qpGapResidual_denom`, `qpGapResidual_denom_pos`, `qpGapResidual_nonneg`,
  `qpGapResidual_eq_zero_iff`, `qpMaxResidual`, `qpMaxResidual_def`, `qpMaxResidual_nonneg`,
  `qpMaxResidual_eq_zero_iff`, `SatisfiesQPTermination`, `satisfiesQPTermination_def`,
  `satisfiesQPTermination_iff`, `satisfiesQPTermination_iff_residuals_le`,
  `SatisfiesQPTermination.primalResidual_le`, `SatisfiesQPTermination.dualResidual_le`,
  `SatisfiesQPTermination.gapResidual_le`, `SatisfiesQPTermination.epsTol_nonneg`,
  `SatisfiesQPTermination.mono`, `satisfiesQPTermination_zero_iff_isTwoSidedQPKKT`,
  `satisfiesQPTermination_zero_iff_isQPSaddlePoint`,
  `SatisfiesQPTermination.eucLinfNorm_primal_violation_le`,
  `SatisfiesQPTermination.eucLinfNorm_dual_violation_le`,
  `SatisfiesQPTermination.abs_dualityGap_le`, `SatisfiesQPTermination.norm_primal_violation_le`,
  `SatisfiesQPTermination.norm_dual_violation_le`, `exists_fin2_kkt_and_termination_witness`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

/-! ### 1. Coordinatewise $L_\infty$ Norms on Euclidean and Extended-Real Vectors -/

section LinfNorms
variable {ι : Type*} [Fintype ι]

/-- Coordinatewise $L_\infty$ norm `‖v.ofLp‖` on `EuclideanSpace ℝ ι`. -/
noncomputable def eucLinfNorm (v : EuclideanSpace ℝ ι) : ℝ := ‖v.ofLp‖
/-- Definitional unfolding of `eucLinfNorm`. -/
theorem eucLinfNorm_def (v : EuclideanSpace ℝ ι) : eucLinfNorm v = ‖v.ofLp‖ := by rfl
/-- Nonnegativity of `eucLinfNorm v`. -/
theorem eucLinfNorm_nonneg (v : EuclideanSpace ℝ ι) : 0 ≤ eucLinfNorm v := norm_nonneg v.ofLp
@[simp] theorem eucLinfNorm_zero : eucLinfNorm (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [eucLinfNorm_def]
@[simp] theorem eucLinfNorm_neg (v : EuclideanSpace ℝ ι) : eucLinfNorm (-v) = eucLinfNorm v := by
  simp [eucLinfNorm_def]
/-- Scalar homogeneity of `eucLinfNorm`. -/
theorem eucLinfNorm_smul (α : ℝ) (v : EuclideanSpace ℝ ι) :
    eucLinfNorm (α • v) = |α| * eucLinfNorm v := by
  rw [eucLinfNorm_def, eucLinfNorm_def]
  exact (norm_smul α v.ofLp).trans (by rw [Real.norm_eq_abs])
/-- Subadditivity (triangle inequality) of `eucLinfNorm`. -/
theorem eucLinfNorm_add_le (u v : EuclideanSpace ℝ ι) :
    eucLinfNorm (u + v) ≤ eucLinfNorm u + eucLinfNorm v := norm_add_le u.ofLp v.ofLp
@[simp, grind =] theorem eucLinfNorm_eq_zero_iff {v : EuclideanSpace ℝ ι} :
    eucLinfNorm v = 0 ↔ v = 0 := by rw [eucLinfNorm_def, norm_eq_zero, WithLp.ofLp_eq_zero]
/-- Each coordinate magnitude `|v i|` is bounded above by `eucLinfNorm v`. -/
theorem abs_apply_le_eucLinfNorm (v : EuclideanSpace ℝ ι) (i : ι) : |v i| ≤ eucLinfNorm v := by
  rw [eucLinfNorm_def, ← Real.norm_eq_abs]; exact norm_le_pi_norm v.ofLp i
/-- Upper-bound characterization of `eucLinfNorm v` for `0 ≤ M`. -/
theorem eucLinfNorm_le_iff {v : EuclideanSpace ℝ ι} {M : ℝ} (hM : 0 ≤ M) :
    eucLinfNorm v ≤ M ↔ ∀ i, |v i| ≤ M := by
  rw [eucLinfNorm_def, pi_norm_le_iff_of_nonneg hM]
  exact forall_congr' fun _ ↦ by rw [Real.norm_eq_abs]
/-- $L_\infty$-to-$L_2$ comparison `eucLinfNorm v ≤ ‖v‖` on `EuclideanSpace ℝ ι`. -/
theorem eucLinfNorm_le_norm (v : EuclideanSpace ℝ ι) : eucLinfNorm v ≤ ‖v‖ := by
  rw [eucLinfNorm_le_iff (norm_nonneg v)]; intro i
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

/-- $L_2$-to-$L_\infty$ comparison `‖v‖ ≤ √|ι| * eucLinfNorm v` on `EuclideanSpace ℝ ι`, showing
that controlling `eucLinfNorm v` controls the Euclidean $L_2$ norm (`text/kkt.tex`, line 19). -/
theorem norm_le_sqrt_card_mul_eucLinfNorm (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ Real.sqrt (Fintype.card ι) * eucLinfNorm v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (eucLinfNorm_nonneg v))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
  calc ∑ i : ι, v i ^ 2
      ≤ ∑ _ : ι, eucLinfNorm v ^ 2 := Finset.sum_le_sum fun i _ ↦
        (sq_abs (v i)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg (v i)) (abs_apply_le_eucLinfNorm v i) 2)
    _ = (Fintype.card ι : ℝ) * eucLinfNorm v ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- $L_\infty$ norm `‖fun i ↦ (b i).toReal‖` of the finite entries of an extended-real bound
vector `b : ι → EReal` (sending `⊥` and `⊤` coordinates to `0`). -/
noncomputable def erealBoundLinfNorm (b : ι → EReal) : ℝ := ‖fun i ↦ (b i).toReal‖
/-- Definitional unfolding of `erealBoundLinfNorm`. -/
theorem erealBoundLinfNorm_def (b : ι → EReal) :
    erealBoundLinfNorm b = ‖fun i ↦ (b i).toReal‖ := by rfl
/-- Nonnegativity of `erealBoundLinfNorm b`. -/
theorem erealBoundLinfNorm_nonneg (b : ι → EReal) : 0 ≤ erealBoundLinfNorm b := norm_nonneg _
/-- On finite real bound vectors, `erealBoundLinfNorm` coincides with the standard sup norm. -/
@[simp] theorem erealBoundLinfNorm_coe (w : ι → ℝ) :
    erealBoundLinfNorm (fun i ↦ (w i : EReal)) = ‖w‖ := by simp [erealBoundLinfNorm_def]
@[simp] theorem erealBoundLinfNorm_bot : erealBoundLinfNorm (fun _ : ι ↦ (⊥ : EReal)) = 0 := by
  rw [erealBoundLinfNorm_def, show (fun _ : ι ↦ (⊥ : EReal).toReal) = 0 by ext; simp, norm_zero]
@[simp] theorem erealBoundLinfNorm_top : erealBoundLinfNorm (fun _ : ι ↦ (⊤ : EReal)) = 0 := by
  rw [erealBoundLinfNorm_def, show (fun _ : ι ↦ (⊤ : EReal).toReal) = 0 by ext; simp, norm_zero]
/-- Coordinatewise bound `|(b i).toReal| ≤ erealBoundLinfNorm b`. -/
theorem abs_toReal_le_erealBoundLinfNorm (b : ι → EReal) (i : ι) :
    |(b i).toReal| ≤ erealBoundLinfNorm b := by
  rw [erealBoundLinfNorm_def, ← Real.norm_eq_abs]; exact norm_le_pi_norm (fun j ↦ (b j).toReal) i
end LinfNorms

/-! ### 2. Normalized $L_\infty$ Residuals and Termination Criteria -/

section TerminationCriteria
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Normalized $L_\infty$ primal residual (`arXiv:2602.23967v1`, Section 4.2, Eq. (13)):
`‖A x - proj_𝒮(A x)‖_∞ / (1 + max {‖lc‖_∞, ‖uc‖_∞})`. -/
noncomputable def qpPrimalResidual (A : Matrix m n ℝ) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) : ℝ :=
  eucLinfNorm (eucMulVec A x - BoxProjection.extendedEuclideanBoxProj lc uc (eucMulVec A x)) /
    (1 + max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc))
/-- Definitional unfolding of `qpPrimalResidual`. -/
theorem qpPrimalResidual_def (A : Matrix m n ℝ) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) :
    qpPrimalResidual A lc uc x =
      eucLinfNorm (eucMulVec A x - BoxProjection.extendedEuclideanBoxProj lc uc (eucMulVec A x)) /
        (1 + max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc)) := by rfl

/-- Normalized $L_\infty$ dual residual (`arXiv:2602.23967v1`, Section 4.2, Eq. (14)):
`‖r - proj_ℛ(r)‖_∞ / (1 + max {‖Q x‖_∞, ‖Aᵀ y‖_∞, ‖c‖_∞})` with `r = Q x + c + Aᵀ y`. -/
noncomputable def qpDualResidual (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  let r := qpReducedCost Q c A x y
  eucLinfNorm (r - reducedCostConeProj lv uv r) /
    (1 + max (eucLinfNorm (eucMulVec Q x))
      (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c)))
/-- Definitional unfolding of `qpDualResidual`. -/
theorem qpDualResidual_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpDualResidual Q c A lv uv x y = let r := qpReducedCost Q c A x y
      eucLinfNorm (r - reducedCostConeProj lv uv r) /
        (1 + max (eucLinfNorm (eucMulVec Q x))
          (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c))) := by rfl

/-- Normalized duality-gap residual (`arXiv:2602.23967v1`, Section 4.2, Eq. (15)). -/
noncomputable def qpGapResidual (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  let r := qpReducedCost Q c A x y
  |qpDualityGapExpr Q c A lv uv lc uc x y| /
    (1 + max |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ|
      |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + boxPenalty (-r) lv uv + boxPenalty y lc uc|)
/-- Definitional unfolding of `qpGapResidual`. -/
theorem qpGapResidual_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpGapResidual Q c A lv uv lc uc x y = let r := qpReducedCost Q c A x y
      |qpDualityGapExpr Q c A lv uv lc uc x y| /
        (1 + max |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ|
          |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + boxPenalty (-r) lv uv + boxPenalty y lc uc|) :=
  by rfl

/-- Reformulation of `qpGapResidual` showing that the two denominator terms are the magnitudes of
`twoSidedQPObj` and `wolfeDualObj`. -/
theorem qpGapResidual_eq_div_obj (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpGapResidual Q c A lv uv lc uc x y =
      |qpDualityGapExpr Q c A lv uv lc uc x y| /
        (1 + max |twoSidedQPObj Q c x|
          |wolfeDualObj Q lv uv lc uc x y (qpReducedCost Q c A x y)|) := by
  rw [qpGapResidual_def, twoSidedQPObj_def, wolfeDualObj_def]
  have hneg : -(boxPenalty (-qpReducedCost Q c A x y) lv uv) -
      (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ - boxPenalty y lc uc =
      -((1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ +
        boxPenalty (-qpReducedCost Q c A x y) lv uv + boxPenalty y lc uc) := by ring
  rw [hneg, abs_neg]

/-- Combined maximum residual `max {r_primal, r_dual, r_gap}` (`arXiv:2602.23967v1`, Section 4.2,
Eq. (12)). -/
noncomputable def qpMaxResidual (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  max (qpPrimalResidual A lc uc x)
    (max (qpDualResidual Q c A lv uv x y) (qpGapResidual Q c A lv uv lc uc x y))
/-- Definitional unfolding of `qpMaxResidual`. -/
theorem qpMaxResidual_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpMaxResidual Q c A lv uv lc uc x y = max (qpPrimalResidual A lc uc x)
      (max (qpDualResidual Q c A lv uv x y) (qpGapResidual Q c A lv uv lc uc x y)) := by rfl

/-- Solver termination predicate `max {r_primal, r_dual, r_gap} ≤ epsTol` (`arXiv:2602.23967v1`,
Section 4.2, Eq. (12)). -/
def SatisfiesQPTermination (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (epsTol : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : Prop :=
  qpMaxResidual Q c A lv uv lc uc x y ≤ epsTol
/-- Definitional unfolding of `SatisfiesQPTermination`. -/
theorem satisfiesQPTermination_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (epsTol : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    SatisfiesQPTermination Q c A lv uv lc uc epsTol x y =
      (qpMaxResidual Q c A lv uv lc uc x y ≤ epsTol) := by rfl

/-- The denominator of `qpPrimalResidual` is bounded below by `1`. -/
theorem one_le_qpPrimalResidual_denom (lc uc : m → EReal) :
    1 ≤ 1 + max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc) := by
  have h : 0 ≤ max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc) :=
    le_max_of_le_left (erealBoundLinfNorm_nonneg lc)
  linarith
/-- Strict positivity of the denominator of `qpPrimalResidual`. -/
theorem qpPrimalResidual_denom_pos (lc uc : m → EReal) :
    0 < 1 + max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc) :=
  lt_of_lt_of_le zero_lt_one (one_le_qpPrimalResidual_denom lc uc)
/-- The denominator of `qpDualResidual` is bounded below by `1`. -/
theorem one_le_qpDualResidual_denom (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    1 ≤ 1 + max (eucLinfNorm (eucMulVec Q x))
      (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c)) := by
  have h : 0 ≤ max (eucLinfNorm (eucMulVec Q x))
      (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c)) :=
    le_max_of_le_left (eucLinfNorm_nonneg _)
  linarith
/-- Strict positivity of the denominator of `qpDualResidual`. -/
theorem qpDualResidual_denom_pos (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    0 < 1 + max (eucLinfNorm (eucMulVec Q x))
      (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c)) :=
  lt_of_lt_of_le zero_lt_one (one_le_qpDualResidual_denom Q c A x y)
/-- The denominator of `qpGapResidual` is bounded below by `1`. -/
theorem one_le_qpGapResidual_denom (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    1 ≤ 1 + max |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ|
      |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ +
        boxPenalty (-qpReducedCost Q c A x y) lv uv + boxPenalty y lc uc| := by
  have h : 0 ≤ max |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ|
      |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ +
        boxPenalty (-qpReducedCost Q c A x y) lv uv + boxPenalty y lc uc| :=
    le_max_of_le_left (abs_nonneg _)
  linarith
/-- Strict positivity of the denominator of `qpGapResidual`. -/
theorem qpGapResidual_denom_pos (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    0 < 1 + max |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ|
      |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ +
        boxPenalty (-qpReducedCost Q c A x y) lv uv + boxPenalty y lc uc| :=
  lt_of_lt_of_le zero_lt_one (one_le_qpGapResidual_denom Q c A lv uv lc uc x y)

/-- Nonnegativity of `qpPrimalResidual`. -/
theorem qpPrimalResidual_nonneg (A : Matrix m n ℝ) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) :
    0 ≤ qpPrimalResidual A lc uc x :=
  div_nonneg (eucLinfNorm_nonneg _) (qpPrimalResidual_denom_pos lc uc).le
/-- Nonnegativity of `qpDualResidual`. -/
theorem qpDualResidual_nonneg (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    0 ≤ qpDualResidual Q c A lv uv x y :=
  div_nonneg (eucLinfNorm_nonneg _) (qpDualResidual_denom_pos Q c A x y).le
/-- Nonnegativity of `qpGapResidual`. -/
theorem qpGapResidual_nonneg (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    0 ≤ qpGapResidual Q c A lv uv lc uc x y :=
  div_nonneg (abs_nonneg _) (qpGapResidual_denom_pos Q c A lv uv lc uc x y).le
/-- Nonnegativity of `qpMaxResidual`. -/
theorem qpMaxResidual_nonneg (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    0 ≤ qpMaxResidual Q c A lv uv lc uc x y :=
  le_trans (qpPrimalResidual_nonneg A lc uc x) (le_max_left _ _)

/-- Exact zero characterization of `qpPrimalResidual` under `IsExtendedBox lc uc`. -/
theorem qpPrimalResidual_eq_zero_iff (A : Matrix m n ℝ) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) (x : EuclideanSpace ℝ n) :
    qpPrimalResidual A lc uc x = 0 ↔ eucMulVec A x ∈ BoxProjection.extendedBox lc uc := by
  rw [qpPrimalResidual_def, div_eq_zero_iff,
    or_iff_left (qpPrimalResidual_denom_pos lc uc).ne', eucLinfNorm_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.symm ▸ BoxProjection.extendedEuclideanBoxProj_mem hCon (eucMulVec A x),
    fun h ↦ (BoxProjection.extendedEuclideanBoxProj_eq_self h).symm⟩
@[simp, grind =] theorem qpDualResidual_eq_zero_iff (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpDualResidual Q c A lv uv x y = 0 ↔ qpReducedCost Q c A x y ∈ reducedCostCone lv uv := by
  rw [qpDualResidual_def, div_eq_zero_iff, or_iff_left (qpDualResidual_denom_pos Q c A x y).ne',
    eucLinfNorm_eq_zero_iff, sub_eq_zero, eq_comm, reducedCostConeProj_eq_self_iff]
@[simp, grind =] theorem qpGapResidual_eq_zero_iff (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpGapResidual Q c A lv uv lc uc x y = 0 ↔ qpDualityGapExpr Q c A lv uv lc uc x y = 0 := by
  rw [qpGapResidual_def, div_eq_zero_iff,
    or_iff_left (qpGapResidual_denom_pos Q c A lv uv lc uc x y).ne', abs_eq_zero]

/-- Exact zero characterization of `qpMaxResidual` under `IsExtendedBox lc uc`. -/
theorem qpMaxResidual_eq_zero_iff (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpMaxResidual Q c A lv uv lc uc x y = 0 ↔
      eucMulVec A x ∈ BoxProjection.extendedBox lc uc ∧
        qpReducedCost Q c A x y ∈ reducedCostCone lv uv ∧
        qpDualityGapExpr Q c A lv uv lc uc x y = 0 := by
  have h0 : qpMaxResidual Q c A lv uv lc uc x y = 0 ↔ qpMaxResidual Q c A lv uv lc uc x y ≤ 0 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (qpMaxResidual_nonneg Q c A lv uv lc uc x y)⟩
  have h1 : qpPrimalResidual A lc uc x ≤ 0 ↔ qpPrimalResidual A lc uc x = 0 :=
    ⟨fun h ↦ le_antisymm h (qpPrimalResidual_nonneg A lc uc x), fun h ↦ h.le⟩
  have h2 : qpDualResidual Q c A lv uv x y ≤ 0 ↔ qpDualResidual Q c A lv uv x y = 0 :=
    ⟨fun h ↦ le_antisymm h (qpDualResidual_nonneg Q c A lv uv x y), fun h ↦ h.le⟩
  have h3 : qpGapResidual Q c A lv uv lc uc x y ≤ 0 ↔ qpGapResidual Q c A lv uv lc uc x y = 0 :=
    ⟨fun h ↦ le_antisymm h (qpGapResidual_nonneg Q c A lv uv lc uc x y), fun h ↦ h.le⟩
  rw [h0, qpMaxResidual_def, max_le_iff, max_le_iff, h1, h2, h3,
    qpPrimalResidual_eq_zero_iff A hCon x, qpDualResidual_eq_zero_iff, qpGapResidual_eq_zero_iff]

section TerminationAPI
variable {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
  {lv uv : n → EReal} {lc uc : m → EReal} {epsTol epsTol' : ℝ}
  {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m}

@[simp, grind =] theorem satisfiesQPTermination_iff :
    SatisfiesQPTermination Q c A lv uv lc uc epsTol x y ↔
      qpMaxResidual Q c A lv uv lc uc x y ≤ epsTol := Iff.rfl
/-- Componentwise expansion of `SatisfiesQPTermination` into the three normalized residual bounds.
-/
@[grind =] theorem satisfiesQPTermination_iff_residuals_le :
    SatisfiesQPTermination Q c A lv uv lc uc epsTol x y ↔
      qpPrimalResidual A lc uc x ≤ epsTol ∧ qpDualResidual Q c A lv uv x y ≤ epsTol ∧
        qpGapResidual Q c A lv uv lc uc x y ≤ epsTol := by
  rw [satisfiesQPTermination_iff, qpMaxResidual_def, max_le_iff, max_le_iff]
/-- Primal residual bound extracted from `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.primalResidual_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    qpPrimalResidual A lc uc x ≤ epsTol := (satisfiesQPTermination_iff_residuals_le.mp h).1
/-- Dual residual bound extracted from `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.dualResidual_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    qpDualResidual Q c A lv uv x y ≤ epsTol := (satisfiesQPTermination_iff_residuals_le.mp h).2.1
/-- Duality-gap residual bound extracted from `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.gapResidual_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    qpGapResidual Q c A lv uv lc uc x y ≤ epsTol :=
  (satisfiesQPTermination_iff_residuals_le.mp h).2.2
/-- Any satisfied termination tolerance `epsTol` is necessarily nonnegative. -/
theorem SatisfiesQPTermination.epsTol_nonneg
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) : 0 ≤ epsTol :=
  le_trans (qpMaxResidual_nonneg Q c A lv uv lc uc x y) h
/-- Monotonicity of `SatisfiesQPTermination` with respect to relaxing `epsTol ≤ epsTol'`. -/
theorem SatisfiesQPTermination.mono
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) (hle : epsTol ≤ epsTol') :
    SatisfiesQPTermination Q c A lv uv lc uc epsTol' x y := le_trans h hle

/-- **Zero-Tolerance Termination ↔ KKT**: for `(x, y) ∈ extendedBox lv uv × dualBoundCone lc uc`
and `IsExtendedBox lc uc`, zero-tolerance termination holds iff `IsTwoSidedQPKKT`. -/
theorem satisfiesQPTermination_zero_iff_isTwoSidedQPKKT (hCon : BoxProjection.IsExtendedBox lc uc)
    (hx : x ∈ BoxProjection.extendedBox lv uv) (hy : y ∈ dualBoundCone lc uc) :
    SatisfiesQPTermination Q c A lv uv lc uc 0 x y ↔ IsTwoSidedQPKKT Q c A lv uv lc uc x y := by
  have h0 : qpMaxResidual Q c A lv uv lc uc x y ≤ 0 ↔ qpMaxResidual Q c A lv uv lc uc x y = 0 :=
    ⟨fun h ↦ le_antisymm h (qpMaxResidual_nonneg Q c A lv uv lc uc x y), fun h ↦ h.le⟩
  rw [satisfiesQPTermination_iff, h0, qpMaxResidual_eq_zero_iff Q c A lv uv hCon x y,
    isTwoSidedQPKKT_iff]
  exact ⟨fun ⟨hAx, hr, hGap⟩ ↦ ⟨hx, hy, hAx, hr, hGap⟩, fun ⟨_, _, hAx, hr, hGap⟩ ↦ ⟨hAx, hr, hGap⟩⟩

/-- **Zero-Tolerance Termination ↔ Saddle Point**: for positive semidefinite `Q`, extended boxes
`(lv, uv)` and `(lc, uc)`, and `(x, y) ∈ 𝒳 × 𝒴`, zero-tolerance termination holds iff
`IsQPSaddlePoint`. -/
theorem satisfiesQPTermination_zero_iff_isQPSaddlePoint (hQ : Q.PosSemidef)
    (hVar : BoxProjection.IsExtendedBox lv uv) (hCon : BoxProjection.IsExtendedBox lc uc)
    (hx : x ∈ BoxProjection.extendedBox lv uv) (hy : y ∈ dualBoundCone lc uc) :
    SatisfiesQPTermination Q c A lv uv lc uc 0 x y ↔ IsQPSaddlePoint Q c A lv uv lc uc x y :=
  (satisfiesQPTermination_zero_iff_isTwoSidedQPKKT hCon hx hy).trans
    (isQPSaddlePoint_iff_isTwoSidedQPKKT hQ hVar hCon x y).symm

/-- Quantitative $L_\infty$ primal constraint-violation bound from `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.eucLinfNorm_primal_violation_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    eucLinfNorm (eucMulVec A x - BoxProjection.extendedEuclideanBoxProj lc uc (eucMulVec A x)) ≤
      epsTol * (1 + max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc)) := by
  have hle := h.primalResidual_le
  rwa [qpPrimalResidual_def, div_le_iff₀ (qpPrimalResidual_denom_pos lc uc)] at hle

/-- Quantitative $L_\infty$ dual reduced-cost cone-violation bound from `SatisfiesQPTermination`.
-/
theorem SatisfiesQPTermination.eucLinfNorm_dual_violation_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    let r := qpReducedCost Q c A x y
    eucLinfNorm (r - reducedCostConeProj lv uv r) ≤
      epsTol * (1 + max (eucLinfNorm (eucMulVec Q x))
        (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c))) := by
  have hle := h.dualResidual_le
  rwa [qpDualResidual_def, div_le_iff₀ (qpDualResidual_denom_pos Q c A x y)] at hle

/-- Quantitative absolute duality-gap bound from `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.abs_dualityGap_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    let r := qpReducedCost Q c A x y
    |qpDualityGapExpr Q c A lv uv lc uc x y| ≤
      epsTol * (1 + max |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ|
        |(1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + boxPenalty (-r) lv uv + boxPenalty y lc uc|) := by
  have hle := h.gapResidual_le
  rwa [qpGapResidual_def, div_le_iff₀ (qpGapResidual_denom_pos Q c A lv uv lc uc x y)] at hle

/-- Euclidean $L_2$ primal constraint-violation bound induced by `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.norm_primal_violation_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    ‖eucMulVec A x - BoxProjection.extendedEuclideanBoxProj lc uc (eucMulVec A x)‖ ≤
      Real.sqrt (Fintype.card m) *
        (epsTol * (1 + max (erealBoundLinfNorm lc) (erealBoundLinfNorm uc))) :=
  (norm_le_sqrt_card_mul_eucLinfNorm _).trans
    (mul_le_mul_of_nonneg_left h.eucLinfNorm_primal_violation_le (Real.sqrt_nonneg _))

/-- Euclidean $L_2$ dual cone-violation bound induced by `SatisfiesQPTermination`. -/
theorem SatisfiesQPTermination.norm_dual_violation_le
    (h : SatisfiesQPTermination Q c A lv uv lc uc epsTol x y) :
    let r := qpReducedCost Q c A x y
    ‖r - reducedCostConeProj lv uv r‖ ≤
      Real.sqrt (Fintype.card n) *
        (epsTol * (1 + max (eucLinfNorm (eucMulVec Q x))
          (max (eucLinfNorm (eucMulVec Aᵀ y)) (eucLinfNorm c)))) :=
  (norm_le_sqrt_card_mul_eucLinfNorm _).trans
    (mul_le_mul_of_nonneg_left h.eucLinfNorm_dual_violation_le (Real.sqrt_nonneg _))
end TerminationAPI
end TerminationCriteria

/-! ### 3. Concrete `Fin 2` KKT and Termination Witness -/

section WitnessFin2

private def kktFin2P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
private def kktFin2R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
private def kktFin2A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]

private lemma posSemidef_kktFin2P : kktFin2P.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fun x ↦ ?_
  simp only [Fin.sum_univ_two, dotProduct, mulVec, kktFin2P, of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; nlinarith [sq_nonneg (x 0)]

/-- Non-degenerate `Fin 2` mixed-bound convex QP witness exhibiting both a nonzero KKT /
zero-termination optimal pair `(xStar, yStar)` with zero natural residual and a non-optimal iterate
`(xBad, yBad) ∈ 𝒳 × 𝒴` where all three normalized $L_\infty$ residuals (`qpPrimalResidual`,
`qpDualResidual`, `qpGapResidual`) and `qpMaxResidual` are strictly positive and
`qpNaturalResidual` is nonzero. -/
theorem exists_fin2_kkt_and_termination_witness :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
      (lv uv lc uc : Fin 2 → EReal) (xStar yStar xBad yBad : EuclideanSpace ℝ (Fin 2)),
      Q.PosSemidef ∧
        BoxProjection.IsStrictExtendedBox lv uv ∧ BoxProjection.IsStrictExtendedBox lc uc ∧
        xStar ≠ 0 ∧ yStar ≠ 0 ∧
        IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar ∧
        IsQPSaddlePoint Q c A lv uv lc uc xStar yStar ∧
        qpNaturalResidual Q c A lv uv 1 xStar yStar = 0 ∧
        SatisfiesQPTermination Q c A lv uv lc uc 0 xStar yStar ∧
        xBad ∈ BoxProjection.extendedBox lv uv ∧ yBad ∈ dualBoundCone lc uc ∧
        0 < qpPrimalResidual A lc uc xBad ∧ 0 < qpDualResidual Q c A lv uv xBad yBad ∧
        0 < qpGapResidual Q c A lv uv lc uc xBad yBad ∧
        0 < qpMaxResidual Q c A lv uv lc uc xBad yBad ∧
        qpNaturalResidual Q c A lv uv 1 xBad yBad ≠ 0 ∧
        ¬ IsTwoSidedQPKKT Q c A lv uv lc uc xBad yBad := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := structuredHessian kktFin2P kktFin2R
  let A : Matrix (Fin 2) (Fin 2) ℝ := kktFin2A
  let lv : Fin 2 → EReal := ![((0 : ℝ) : EReal), ((0 : ℝ) : EReal)]
  let uv : Fin 2 → EReal := ![((2 : ℝ) : EReal), ⊤]
  let lc : Fin 2 → EReal := ![((2 : ℝ) : EReal), ((-1 : ℝ) : EReal)]
  let uc : Fin 2 → EReal := ![⊤, ((1 : ℝ) : EReal)]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let xBad : EuclideanSpace ℝ (Fin 2) := 0
  let yBad : EuclideanSpace ℝ (Fin 2) := !₂[-1, 2]
  have hQ : Q.PosSemidef := posSemidef_structuredHessian posSemidef_kktFin2P kktFin2R
  have hStrictVar : BoxProjection.IsStrictExtendedBox lv uv := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · change ((0 : ℝ) : EReal) < ((2 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num
    · exact EReal.coe_lt_top 0
  have hStrictCon : BoxProjection.IsStrictExtendedBox lc uc := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · exact EReal.coe_lt_top 2
    · change ((-1 : ℝ) : EReal) < ((1 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num
  have hVar := hStrictVar.isExtendedBox; have hCon := hStrictCon.isExtendedBox
  have hxStar_mem : xStar ∈ BoxProjection.extendedBox lv uv := by
    rw [BoxProjection.mem_extendedBox_iff]; intro i; fin_cases i <;>
      rw [BoxProjection.mem_extendedScalarInterval_iff]
    · change ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ∧ ((1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num : (0 : ℝ) ≤ 1), le_top⟩
  have hyStar_mem : yStar ∈ dualBoundCone lc uc := by
    rw [mem_dualBoundCone_iff]; intro i; fin_cases i
    · change (-2 : ℝ) ∈ scalarDualBoundCone ((2 : ℝ) : EReal) ⊤
      rw [scalarDualBoundCone_coe_top]; norm_num
    · change (0 : ℝ) ∈ scalarDualBoundCone ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      rw [scalarDualBoundCone_coe_coe]; trivial
  have hAxStar : eucMulVec A xStar = !₂[2, 0] := by
    ext i; fin_cases i
    · simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, kktFin2A, xStar]; norm_num
    · simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, kktFin2A, xStar]
  have hAxStar_mem : eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc := by
    rw [hAxStar, BoxProjection.mem_extendedBox_iff]; intro i; fin_cases i <;>
      rw [BoxProjection.mem_extendedScalarInterval_iff]
    · exact ⟨EReal.coe_le_coe_iff.mpr le_rfl, le_top⟩
    · change ((-1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
  have hQxStar : eucMulVec Q xStar = !₂[4, 2] := by
    rw [eucMulVec_structuredHessian]; ext j; fin_cases j <;>
      (simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, kktFin2P, kktFin2R, xStar]
       norm_num)
  have hrStar_zero : qpReducedCost Q c A xStar yStar = 0 := by
    rw [qpReducedCost_def, hQxStar]; ext j; fin_cases j
    · simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, kktFin2A, c, yStar]; norm_num
    · simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, kktFin2A, c, yStar]
  have hrStar_cone : qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv :=
    hrStar_zero ▸ zero_mem_reducedCostCone lv uv
  have hGapStar : qpDualityGapExpr Q c A lv uv lc uc xStar yStar = 0 := by
    rw [qpDualityGapExpr_def, hQxStar, hrStar_zero, neg_zero, boxPenalty_zero, boxPenalty_def]
    simp [PiLp.inner_apply, Fin.sum_univ_two, xStar, c, yStar, lc, uc]; norm_num
  have hKKT : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar :=
    isTwoSidedQPKKT_iff.mpr ⟨hxStar_mem, hyStar_mem, hAxStar_mem, hrStar_cone, hGapStar⟩
  have hSP := (isQPSaddlePoint_iff_isTwoSidedQPKKT hQ hVar hCon xStar yStar).mpr hKKT
  have hNatZero := ((isTwoSidedQPKKT_iff_qpNaturalResidual_eq_zero Q c A hVar hCon
    zero_lt_one xStar yStar).mp hKKT).1
  have hTermZero := (satisfiesQPTermination_zero_iff_isTwoSidedQPKKT hCon hxStar_mem hyStar_mem).mpr
    hKKT
  have hxBad_mem : xBad ∈ BoxProjection.extendedBox lv uv := by
    rw [BoxProjection.mem_extendedBox_iff]; intro i; fin_cases i <;>
      rw [BoxProjection.mem_extendedScalarInterval_iff]
    · change ((0 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
    · exact ⟨EReal.coe_le_coe_iff.mpr le_rfl, le_top⟩
  have hyBad_mem : yBad ∈ dualBoundCone lc uc := by
    rw [mem_dualBoundCone_iff]; intro i; fin_cases i
    · change (-1 : ℝ) ∈ scalarDualBoundCone ((2 : ℝ) : EReal) ⊤
      rw [scalarDualBoundCone_coe_top]; norm_num
    · change (2 : ℝ) ∈ scalarDualBoundCone ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      rw [scalarDualBoundCone_coe_coe]; trivial
  have hAxBad_not : eucMulVec A xBad ∉ BoxProjection.extendedBox lc uc := by
    simp only [xBad, eucMulVec_zero, BoxProjection.mem_extendedBox_iff, not_forall]
    refine ⟨0, ?_⟩; rw [BoxProjection.mem_extendedScalarInterval_iff]
    change ¬ (((2 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ⊤)
    rw [EReal.coe_le_coe_iff]; norm_num
  have hPriPos : 0 < qpPrimalResidual A lc uc xBad :=
    lt_of_le_of_ne (qpPrimalResidual_nonneg A lc uc xBad)
      (fun h0 ↦ hAxBad_not ((qpPrimalResidual_eq_zero_iff A hCon xBad).mp h0.symm))
  have hrBad_eq : qpReducedCost Q c A xBad yBad = !₂[-1, -3] := by
    ext j; fin_cases j
    · simp [qpReducedCost_apply, Fin.sum_univ_two, mulVec, dotProduct, xBad, c, yBad, A, kktFin2A]
    · simp [qpReducedCost_apply, Fin.sum_univ_two, mulVec, dotProduct, xBad, c, yBad, A, kktFin2A]
      norm_num
  have hrBad_not : qpReducedCost Q c A xBad yBad ∉ reducedCostCone lv uv := by
    rw [hrBad_eq, mem_reducedCostCone_iff, not_forall]; refine ⟨1, ?_⟩
    change (-3 : ℝ) ∉ scalarReducedCostCone ((0 : ℝ) : EReal) ⊤
    rw [scalarReducedCostCone_coe_top]; norm_num
  have hDualPos : 0 < qpDualResidual Q c A lv uv xBad yBad :=
    lt_of_le_of_ne (qpDualResidual_nonneg Q c A lv uv xBad yBad)
      (fun h0 ↦ hrBad_not ((qpDualResidual_eq_zero_iff Q c A lv uv xBad yBad).mp h0.symm))
  have hGapBad_ne : qpDualityGapExpr Q c A lv uv lc uc xBad yBad ≠ 0 := by
    rw [qpDualityGapExpr_def, hrBad_eq, boxPenalty_def, boxPenalty_def]
    simp [xBad, c, yBad, lv, uv, lc, uc, Fin.sum_univ_two]
  have hGapPos : 0 < qpGapResidual Q c A lv uv lc uc xBad yBad :=
    lt_of_le_of_ne (qpGapResidual_nonneg Q c A lv uv lc uc xBad yBad)
      (fun h0 ↦ hGapBad_ne ((qpGapResidual_eq_zero_iff Q c A lv uv lc uc xBad yBad).mp h0.symm))
  have hMaxPos : 0 < qpMaxResidual Q c A lv uv lc uc xBad yBad :=
    lt_of_lt_of_le hPriPos (le_max_left _ _)
  have hNatBad_ne : qpNaturalResidual Q c A lv uv 1 xBad yBad ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [qpNaturalResidual_apply, hrBad_eq] at h00
    change (0 : ℝ) - BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ((2 : ℝ) : EReal)
      (0 - 1 * (-1)) = 0 at h00
    rw [BoxProjection.extendedScalarBoxProj_coe_coe] at h00; norm_num at h00
  have hNotKKT : ¬ IsTwoSidedQPKKT Q c A lv uv lc uc xBad yBad :=
    fun h ↦ hAxBad_not h.mulVec_mem_conBox
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [xStar] at this
  have hyStar_ne : yStar ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [yStar] at this
  exact ⟨Q, A, c, lv, uv, lc, uc, xStar, yStar, xBad, yBad, hQ, hStrictVar, hStrictCon,
    hxStar_ne, hyStar_ne, hKKT, hSP, hNatZero, hTermZero, hxBad_mem, hyBad_mem,
    hPriPos, hDualPos, hGapPos, hMaxPos, hNatBad_ne, hNotKKT⟩

end WitnessFin2

end Papers.arxiv_2602_23967
