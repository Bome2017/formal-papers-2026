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

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Two-Sided Convex Quadratic Program and Sign-Restriction Cones

Euclidean matrix–vector operators, two-sided box- and affine-constrained convex quadratic
programming feasibility, objective convexity, primal optimality and unboundedness, and the dual
and reduced-cost sign-restriction cones with Euclidean projections from Section 2 of Hongpei Li,
Yicheng Huang, Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced Version of PDHCG
for Large-Scale Convex QP* (`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.eucMulVec`, `Papers.arxiv_2602_23967.eucMulVecCLM`,
  `Papers.arxiv_2602_23967.inner_eucMulVec_right`,
  `Papers.arxiv_2602_23967.inner_eucMulVec_left`,
  `Papers.arxiv_2602_23967.inner_eucMulVec_symm`,
  `Papers.arxiv_2602_23967.inner_eucMulVec_self_nonneg`,
  `Papers.arxiv_2602_23967.inner_eucMulVec_self_pos`,
  `Papers.arxiv_2602_23967.eucMulVec_eq_zero_iff_inner_self_eq_zero`.
- `Papers.arxiv_2602_23967.IsTwoSidedQPFeasible`,
  `Papers.arxiv_2602_23967.twoSidedQPFeasibleSet`,
  `Papers.arxiv_2602_23967.twoSidedQPObj`,
  `Papers.arxiv_2602_23967.convexOn_twoSidedQPObj`,
  `Papers.arxiv_2602_23967.strictConvexOn_twoSidedQPObj`,
  `Papers.arxiv_2602_23967.IsTwoSidedQPPrimalOpt`,
  `Papers.arxiv_2602_23967.isTwoSidedQPPrimalOpt_iff_inner_nonneg`,
  `Papers.arxiv_2602_23967.IsTwoSidedQPUnbounded`,
  `Papers.arxiv_2602_23967.isTwoSidedQPUnbounded_iff_nonempty_and_not_bddBelow`.
- `Papers.arxiv_2602_23967.scalarDualBoundCone`,
  `Papers.arxiv_2602_23967.scalarReducedCostCone`,
  `Papers.arxiv_2602_23967.dualBoundCone`, `Papers.arxiv_2602_23967.reducedCostCone`,
  `Papers.arxiv_2602_23967.dualBoundConeProj`, `Papers.arxiv_2602_23967.reducedCostConeProj`,
  `Papers.arxiv_2602_23967.lipschitzWith_one_dualBoundConeProj`,
  `Papers.arxiv_2602_23967.lipschitzWith_one_reducedCostConeProj`.

## Source correspondence

Anchored to `text/algo.tex` (`arXiv:2602.23967v1`, Section 2):

- Section 2, Eq. (1) (`text/algo.tex:4-11`): `eucMulVec`, `eucMulVecCLM`,
  `IsTwoSidedQPFeasible`, `twoSidedQPFeasibleSet`, `twoSidedQPObj`, `IsTwoSidedQPPrimalOpt`,
  `isTwoSidedQPPrimalOpt_iff_inner_nonneg`, `IsTwoSidedQPUnbounded`,
  `isTwoSidedQPUnbounded_iff_nonempty_and_not_bddBelow`.
- Sign-restriction cones $\mathcal{Y}$ and $\mathcal{R}$ (lines 25–42): `scalarDualBoundCone`,
  `scalarReducedCostCone`, `dualBoundCone`, `reducedCostCone`, `dualBoundConeProj`,
  `reducedCostConeProj`, `isVariationalInequalitySol_dualBoundConeProj`,
  `isVariationalInequalitySol_reducedCostConeProj`, `lipschitzWith_one_dualBoundConeProj`,
  `lipschitzWith_one_reducedCostConeProj`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

/-! ### 1. Euclidean Matrix–Vector Action -/

section EucMulVecBasic
variable {m n : Type*} [Fintype n]

/-- Matrix–vector multiplication lifted to `EuclideanSpace ℝ n → EuclideanSpace ℝ m`. -/
noncomputable def eucMulVec (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)
theorem eucMulVec_def (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl
@[simp, grind =] theorem eucMulVec_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    eucMulVec A x i = (A *ᵥ x.ofLp) i := by rfl
@[simp] theorem ofLp_eucMulVec (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (eucMulVec A x).ofLp = A *ᵥ x.ofLp := by rfl
@[simp] theorem eucMulVec_zero (A : Matrix m n ℝ) : eucMulVec A 0 = 0 := by ext i; simp
@[simp] theorem eucMulVec_zero_left (x : EuclideanSpace ℝ n) :
    eucMulVec (0 : Matrix m n ℝ) x = 0 := by ext i; simp
/-- Linearity of `eucMulVec A` with respect to vector addition. -/
theorem eucMulVec_add (A : Matrix m n ℝ) (x y : EuclideanSpace ℝ n) :
    eucMulVec A (x + y) = eucMulVec A x + eucMulVec A y := by ext i; simp [mulVec_add]
/-- Additivity of `eucMulVec` in the matrix argument. -/
theorem eucMulVec_add_left (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec (A + B) x = eucMulVec A x + eucMulVec B x := by ext i; simp [add_mulVec]
/-- Linearity of `eucMulVec A` with respect to vector subtraction. -/
theorem eucMulVec_sub (A : Matrix m n ℝ) (x y : EuclideanSpace ℝ n) :
    eucMulVec A (x - y) = eucMulVec A x - eucMulVec A y := by ext i; simp [mulVec_sub]
/-- Linearity of `eucMulVec A` with respect to negation. -/
theorem eucMulVec_neg (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec A (-x) = -eucMulVec A x := by ext i; simp [mulVec_neg]
/-- Linearity of `eucMulVec A` with respect to real scalar multiplication. -/
theorem eucMulVec_smul (A : Matrix m n ℝ) (c : ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec A (c • x) = c • eucMulVec A x := by ext i; simp [mulVec_smul]
end EucMulVecBasic

/-- Composition of `eucMulVec` actions corresponds to matrix multiplication. -/
theorem eucMulVec_comp {l m n : Type*} [Fintype m] [Fintype n] (A : Matrix l m ℝ)
    (B : Matrix m n ℝ) (z : EuclideanSpace ℝ n) :
    eucMulVec A (eucMulVec B z) = eucMulVec (A * B) z := by ext i; simp [mulVec_mulVec]

section EucMulVecInner
private lemma inner_eq_dotProduct_ofLp {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

section AdjointAndCLM
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Adjointness of `eucMulVec A` and `eucMulVec Aᵀ` in the right inner-product slot. -/
theorem inner_eucMulVec_right (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪y, eucMulVec A x⟫_ℝ = ⟪eucMulVec Aᵀ y, x⟫_ℝ := by
  rw [inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, ofLp_eucMulVec, ofLp_eucMulVec,
    dotProduct_mulVec, ← mulVec_transpose]
/-- Adjointness of `eucMulVec A` and `eucMulVec Aᵀ` in the left inner-product slot. -/
theorem inner_eucMulVec_left (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪eucMulVec A x, y⟫_ℝ = ⟪x, eucMulVec Aᵀ y⟫_ℝ := by
  rw [real_inner_comm, inner_eucMulVec_right, real_inner_comm]
/-- Bundled `ContinuousLinearMap` realizing `eucMulVec A` between finite-dimensional spaces. -/
noncomputable def eucMulVecCLM (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := eucMulVec A, map_add' := eucMulVec_add A, map_smul' := eucMulVec_smul A }
theorem eucMulVecCLM_def (A : Matrix m n ℝ) : eucMulVecCLM A = LinearMap.toContinuousLinearMap
    { toFun := eucMulVec A, map_add' := eucMulVec_add A, map_smul' := eucMulVec_smul A } := by rfl
@[simp] theorem eucMulVecCLM_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVecCLM A x = eucMulVec A x := by rfl
end AdjointAndCLM

/-- Continuity of `eucMulVec A : EuclideanSpace ℝ n → EuclideanSpace ℝ m`. -/
theorem continuous_eucMulVec {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ) :
    Continuous (eucMulVec A) := by have := Fintype.ofFinite m; exact (eucMulVecCLM A).continuous

private lemma isSymm_of_posSemidef {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : Q.IsSymm :=
  by rw [IsSymm]; simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian

section QuadForm
variable {n : Type*} [Fintype n] {Q : Matrix n n ℝ}

/-- Self-adjointness of `eucMulVec Q` for a symmetric matrix `Q`. -/
theorem inner_eucMulVec_symm (hQ : Q.IsSymm) (x z : EuclideanSpace ℝ n) :
    ⟪x, eucMulVec Q z⟫_ℝ = ⟪eucMulVec Q x, z⟫_ℝ := by rw [inner_eucMulVec_right, hQ.eq]
/-- Nonnegativity of `⟪x, eucMulVec Q x⟫_ℝ` for positive semidefinite `Q`. -/
theorem inner_eucMulVec_self_nonneg (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ n) :
    0 ≤ ⟪x, eucMulVec Q x⟫_ℝ := by
  rw [inner_eq_dotProduct_ofLp, ofLp_eucMulVec]; simpa using hQ.dotProduct_mulVec_nonneg x.ofLp
/-- Strict positivity of `⟪x, eucMulVec Q x⟫_ℝ` for positive definite `Q` and `x ≠ 0`. -/
theorem inner_eucMulVec_self_pos (hQ : Q.PosDef) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    0 < ⟪x, eucMulVec Q x⟫_ℝ := by
  rw [inner_eq_dotProduct_ofLp, ofLp_eucMulVec]
  simpa using hQ.dotProduct_mulVec_pos (fun h0 ↦ hx ((WithLp.ofLp_injective 2) h0))
/-- Vanishing-curvature characterization `eucMulVec Q d = 0 ↔ ⟪d, eucMulVec Q d⟫_ℝ = 0`. -/
theorem eucMulVec_eq_zero_iff_inner_self_eq_zero (hQ : Q.PosSemidef) (d : EuclideanSpace ℝ n) :
    eucMulVec Q d = 0 ↔ ⟪d, eucMulVec Q d⟫_ℝ = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h0 ↦ ?_⟩; by_contra hne
  set w := eucMulVec Q d; have hw : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  set M := ⟪w, eucMulVec Q w⟫_ℝ; have hM1 : 0 < M + 1 := by
    linarith [inner_eucMulVec_self_nonneg hQ w]
  set t := ‖w‖ ^ 2 / (M + 1); have ht : 0 < t := div_pos hw hM1
  have htM : t * M ≤ ‖w‖ ^ 2 := (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) ht.le).trans_eq
    (div_mul_cancel₀ _ hM1.ne')
  have hpsd := inner_eucMulVec_self_nonneg hQ (d - t • w)
  rw [eucMulVec_sub, eucMulVec_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, conj_trivial,
    inner_eucMulVec_symm (isSymm_of_posSemidef hQ) d w,
    show ⟪eucMulVec Q d, w⟫_ℝ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w,
    show ⟪d, eucMulVec Q d⟫_ℝ = 0 from h0] at hpsd
  linarith [mul_neg_of_pos_of_neg ht (by linarith : -2 * ‖w‖ ^ 2 + t * M < 0)]
end QuadForm
end EucMulVecInner

/-! ### 2. Primal Two-Sided Convex Quadratic Program -/

section PrimalQPFeasible
variable {m n : Type*} [Fintype n]

/-- Primal feasibility `x ∈ extendedBox lv uv ∧ eucMulVec A x ∈ extendedBox lc uc`. -/
def IsTwoSidedQPFeasible (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) : Prop :=
  x ∈ BoxProjection.extendedBox lv uv ∧ eucMulVec A x ∈ BoxProjection.extendedBox lc uc
theorem isTwoSidedQPFeasible_def (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) : IsTwoSidedQPFeasible A lv uv lc uc x =
      (x ∈ BoxProjection.extendedBox lv uv ∧ eucMulVec A x ∈ BoxProjection.extendedBox lc uc) :=
  by rfl
/-- Feasible region `{x | IsTwoSidedQPFeasible A lv uv lc uc x}` of the two-sided convex QP. -/
def twoSidedQPFeasibleSet (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) :
    Set (EuclideanSpace ℝ n) := {x | IsTwoSidedQPFeasible A lv uv lc uc x}
theorem twoSidedQPFeasibleSet_def (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) :
    twoSidedQPFeasibleSet A lv uv lc uc = {x | IsTwoSidedQPFeasible A lv uv lc uc x} := by rfl

section FeasibleProj
variable {A : Matrix m n ℝ} {lv uv : n → EReal} {lc uc : m → EReal} {x : EuclideanSpace ℝ n}
@[simp, grind =] theorem isTwoSidedQPFeasible_iff : IsTwoSidedQPFeasible A lv uv lc uc x ↔
    x ∈ BoxProjection.extendedBox lv uv ∧ eucMulVec A x ∈ BoxProjection.extendedBox lc uc := Iff.rfl
/-- Variable-box membership extracted from `IsTwoSidedQPFeasible`. -/
theorem IsTwoSidedQPFeasible.mem_varBox (h : IsTwoSidedQPFeasible A lv uv lc uc x) :
    x ∈ BoxProjection.extendedBox lv uv := h.1
/-- Affine constraint-box membership extracted from `IsTwoSidedQPFeasible`. -/
theorem IsTwoSidedQPFeasible.mulVec_mem_conBox (h : IsTwoSidedQPFeasible A lv uv lc uc x) :
    eucMulVec A x ∈ BoxProjection.extendedBox lc uc := h.2
@[simp, grind =] theorem mem_twoSidedQPFeasibleSet_iff :
    x ∈ twoSidedQPFeasibleSet A lv uv lc uc ↔ IsTwoSidedQPFeasible A lv uv lc uc x := Iff.rfl
end FeasibleProj

/-- Convexity of the two-sided QP feasible set. -/
theorem convex_twoSidedQPFeasibleSet (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) :
    Convex ℝ (twoSidedQPFeasibleSet A lv uv lc uc) :=
  (BoxProjection.convex_extendedBox lv uv).inter
    ((BoxProjection.convex_extendedBox lc uc).linear_preimage
      { toFun := eucMulVec A, map_add' := eucMulVec_add A, map_smul' := eucMulVec_smul A })
end PrimalQPFeasible

/-- Closedness of the two-sided QP feasible set in finite dimensions. -/
theorem isClosed_twoSidedQPFeasibleSet {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) : IsClosed (twoSidedQPFeasibleSet A lv uv lc uc) :=
  (BoxProjection.isClosed_extendedBox lv uv).inter
    ((BoxProjection.isClosed_extendedBox lc uc).preimage (continuous_eucMulVec A))

section PrimalQPObj
variable {m n : Type*} [Fintype n]

/-- Primal quadratic objective `(1 / 2) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ`. -/
noncomputable def twoSidedQPObj (Q : Matrix n n ℝ) (c x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ
theorem twoSidedQPObj_def (Q : Matrix n n ℝ) (c x : EuclideanSpace ℝ n) :
    twoSidedQPObj Q c x = (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ := by rfl
@[simp] theorem twoSidedQPObj_zero (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) :
    twoSidedQPObj Q c 0 = 0 := by simp [twoSidedQPObj_def]
/-- Scaling expansion of `twoSidedQPObj Q c (α • x)`. -/
theorem twoSidedQPObj_smul (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (α : ℝ)
    (x : EuclideanSpace ℝ n) : twoSidedQPObj Q c (α • x) =
      (1 / 2 : ℝ) * α ^ 2 * ⟪x, eucMulVec Q x⟫_ℝ + α * ⟪c, x⟫_ℝ := by
  rw [twoSidedQPObj_def, eucMulVec_smul, inner_smul_left, inner_smul_right, inner_smul_right]
  simp only [conj_trivial]; ring
/-- Second-order Taylor identity for `twoSidedQPObj Q c (x + d)` when `Q` is symmetric. -/
theorem twoSidedQPObj_add_of_isSymm {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (c x d : EuclideanSpace ℝ n) : twoSidedQPObj Q c (x + d) =
      twoSidedQPObj Q c x + ⟪eucMulVec Q x + c, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, eucMulVec Q d⟫_ℝ := by
  rw [twoSidedQPObj_def, twoSidedQPObj_def, eucMulVec_add, inner_add_left, inner_add_right,
    inner_add_right, inner_add_right, inner_add_left, inner_eucMulVec_symm hQ x d,
    real_inner_comm d (eucMulVec Q x)]; ring
/-- Objective difference formula `twoSidedQPObj Q c y - twoSidedQPObj Q c x` for symmetric `Q`. -/
theorem twoSidedQPObj_sub_eq_of_isSymm {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (c x y : EuclideanSpace ℝ n) : twoSidedQPObj Q c y - twoSidedQPObj Q c x =
      ⟪eucMulVec Q x + c, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, eucMulVec Q (y - x)⟫_ℝ := by
  have h := twoSidedQPObj_add_of_isSymm hQ c x (y - x); rw [add_sub_cancel] at h; linarith
/-- Continuity of the quadratic objective `twoSidedQPObj Q c`. -/
theorem continuous_twoSidedQPObj (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) :
    Continuous (twoSidedQPObj Q c) :=
  (continuous_const.mul (continuous_id.inner (continuous_eucMulVec Q))).add
    (continuous_const.inner continuous_id)

private lemma twoSidedQPObj_combo_sub_eq {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (c x y : EuclideanSpace ℝ n) {a b : ℝ} (hab : a + b = 1) :
    a * twoSidedQPObj Q c x + b * twoSidedQPObj Q c y - twoSidedQPObj Q c (a • x + b • y) =
      (1 / 2 : ℝ) * a * b * ⟪x - y, eucMulVec Q (x - y)⟫_ℝ := by
  rw [twoSidedQPObj_def, twoSidedQPObj_def, twoSidedQPObj_def, eucMulVec_add, eucMulVec_smul,
    eucMulVec_smul, eucMulVec_sub]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_eucMulVec_symm hQ x y, real_inner_comm y (eucMulVec Q x), eq_sub_of_add_eq hab]; ring

/-- Global convexity of `twoSidedQPObj Q c` when `Q` is positive semidefinite. -/
theorem convexOn_twoSidedQPObj {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n) :
    ConvexOn ℝ univ (twoSidedQPObj Q c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff := twoSidedQPObj_combo_sub_eq (isSymm_of_posSemidef hQ) c x y hab
  have hnonneg := mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) ha) hb)
    (inner_eucMulVec_self_nonneg hQ (x - y))
  simp only [smul_eq_mul]; linarith
/-- Global strict convexity of `twoSidedQPObj Q c` when `Q` is positive definite. -/
theorem strictConvexOn_twoSidedQPObj {Q : Matrix n n ℝ} (hQ : Q.PosDef) (c : EuclideanSpace ℝ n) :
    StrictConvexOn ℝ univ (twoSidedQPObj Q c) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff := twoSidedQPObj_combo_sub_eq (isSymm_of_posSemidef hQ.posSemidef) c x y hab
  have hpos := mul_pos (mul_pos (mul_pos (by positivity : (0 : ℝ) < 1 / 2) ha) hb)
    (inner_eucMulVec_self_pos hQ (sub_ne_zero.mpr hxy))
  simp only [smul_eq_mul]; linarith

/-- Global primal optimality of `x` for the two-sided convex QP. -/
def IsTwoSidedQPPrimalOpt (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) : Prop :=
  IsTwoSidedQPFeasible A lv uv lc uc x ∧
    ∀ x', IsTwoSidedQPFeasible A lv uv lc uc x' → twoSidedQPObj Q c x ≤ twoSidedQPObj Q c x'
theorem isTwoSidedQPPrimalOpt_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) :
    IsTwoSidedQPPrimalOpt Q c A lv uv lc uc x = (IsTwoSidedQPFeasible A lv uv lc uc x ∧
      ∀ x', IsTwoSidedQPFeasible A lv uv lc uc x' → twoSidedQPObj Q c x ≤ twoSidedQPObj Q c x') :=
  by rfl
/-- Sequential primal unboundedness: existence of feasible `xSeq` with `twoSidedQPObj → -∞`. -/
def IsTwoSidedQPUnbounded (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) : Prop :=
  ∃ xSeq : ℕ → EuclideanSpace ℝ n, (∀ k, IsTwoSidedQPFeasible A lv uv lc uc (xSeq k)) ∧
    Tendsto (fun k ↦ twoSidedQPObj Q c (xSeq k)) atTop atBot
theorem isTwoSidedQPUnbounded_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) : IsTwoSidedQPUnbounded Q c A lv uv lc uc =
      ∃ xSeq : ℕ → EuclideanSpace ℝ n, (∀ k, IsTwoSidedQPFeasible A lv uv lc uc (xSeq k)) ∧
        Tendsto (fun k ↦ twoSidedQPObj Q c (xSeq k)) atTop atBot := by rfl

section PrimalOptAPI
variable {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
  {lv uv : n → EReal} {lc uc : m → EReal} {x x' : EuclideanSpace ℝ n}

@[simp, grind =] theorem isTwoSidedQPPrimalOpt_iff : IsTwoSidedQPPrimalOpt Q c A lv uv lc uc x ↔
    IsTwoSidedQPFeasible A lv uv lc uc x ∧
      ∀ x', IsTwoSidedQPFeasible A lv uv lc uc x' → twoSidedQPObj Q c x ≤ twoSidedQPObj Q c x' :=
  Iff.rfl
/-- Primal feasibility of a primal optimal point. -/
theorem IsTwoSidedQPPrimalOpt.feasible (h : IsTwoSidedQPPrimalOpt Q c A lv uv lc uc x) :
    IsTwoSidedQPFeasible A lv uv lc uc x := h.1
/-- Objective minimality over all feasible points. -/
theorem IsTwoSidedQPPrimalOpt.le_of_feasible (h : IsTwoSidedQPPrimalOpt Q c A lv uv lc uc x)
    (hx' : IsTwoSidedQPFeasible A lv uv lc uc x') : twoSidedQPObj Q c x ≤ twoSidedQPObj Q c x' :=
  h.2 x' hx'
@[simp, grind =] theorem isTwoSidedQPUnbounded_iff : IsTwoSidedQPUnbounded Q c A lv uv lc uc ↔
    ∃ xSeq : ℕ → EuclideanSpace ℝ n, (∀ k, IsTwoSidedQPFeasible A lv uv lc uc (xSeq k)) ∧
      Tendsto (fun k ↦ twoSidedQPObj Q c (xSeq k)) atTop atBot := Iff.rfl
end PrimalOptAPI

/-- Variational inequality characterization of primal QP optimality for PSD `Q`. -/
theorem isTwoSidedQPPrimalOpt_iff_inner_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) : IsTwoSidedQPPrimalOpt Q c A lv uv lc uc x ↔
      x ∈ twoSidedQPFeasibleSet A lv uv lc uc ∧
        ∀ x' ∈ twoSidedQPFeasibleSet A lv uv lc uc, 0 ≤ ⟪eucMulVec Q x + c, x' - x⟫_ℝ := by
  have hSymm := isSymm_of_posSemidef hQ
  refine ⟨fun ⟨hx, hopt⟩ ↦ ⟨hx, fun x' hx' ↦ ?_⟩, fun ⟨hx, hvi⟩ ↦ ⟨hx, fun x' hx' ↦ ?_⟩⟩
  · by_contra hlt; push Not at hlt
    set g := -⟪eucMulVec Q x + c, x' - x⟫_ℝ; have hg : 0 < g := neg_pos.mpr hlt
    set M := ⟪x' - x, eucMulVec Q (x' - x)⟫_ℝ
    have hM : 0 ≤ M := inner_eucMulVec_self_nonneg hQ (x' - x)
    have hM1 : 0 < M + 1 := by linarith
    set t := min 1 (g / (M + 1)); have ht0 : 0 < t := lt_min zero_lt_one (div_pos hg hM1)
    have htM : t * M ≤ g := (mul_le_mul (min_le_right _ _) (by linarith) hM (div_pos hg hM1).le)
      |>.trans_eq (div_mul_cancel₀ g hM1.ne')
    have hxt : x + t • (x' - x) ∈ twoSidedQPFeasibleSet A lv uv lc uc := by
      have heq : (1 - t) • x + t • x' = x + t • (x' - x) := by module
      exact heq ▸ convex_twoSidedQPFeasibleSet A lv uv lc uc hx hx'
        (sub_nonneg.mpr (min_le_left _ _)) ht0.le (sub_add_cancel 1 t)
    have hle := hopt (x + t • (x' - x)) hxt
    have hexp := twoSidedQPObj_add_of_isSymm hSymm c x (t • (x' - x))
    rw [eucMulVec_smul, inner_smul_right, inner_smul_left, inner_smul_right] at hexp
    simp only [conj_trivial] at hexp
    linarith [mul_neg_of_pos_of_neg ht0 (by linarith : -g + (1 / 2 : ℝ) * (t * M) < 0)]
  · linarith [twoSidedQPObj_sub_eq_of_isSymm hSymm c x x', hvi x' hx',
      inner_eucMulVec_self_nonneg hQ (x' - x)]

/-- Primal unboundedness holds iff the feasible set is nonempty and not bounded below in objective.
-/
theorem isTwoSidedQPUnbounded_iff_nonempty_and_not_bddBelow (Q : Matrix n n ℝ)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) :
    IsTwoSidedQPUnbounded Q c A lv uv lc uc ↔
      (twoSidedQPFeasibleSet A lv uv lc uc).Nonempty ∧
        ¬ BddBelow (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc) := by
  refine ⟨fun ⟨xSeq, hfeas, htend⟩ ↦ ⟨⟨xSeq 0, hfeas 0⟩, fun ⟨B, hB⟩ ↦ ?_⟩, fun ⟨_, hnot⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (tendsto_atBot.mp htend (B - 1)).exists
    linarith [hB ⟨xSeq k, hfeas k, rfl⟩]
  · have hex : ∀ k : ℕ, ∃ x, IsTwoSidedQPFeasible A lv uv lc uc x ∧
        twoSidedQPObj Q c x < -(k : ℝ) := fun k ↦ by
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := not_bddBelow_iff.mp hnot (-(k : ℝ)); exact ⟨x, hx, hlt⟩
    choose xSeq hxSeq using hex
    exact ⟨xSeq, fun k ↦ (hxSeq k).1, tendsto_atBot_mono (fun k ↦ (hxSeq k).2.le)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)⟩
end PrimalQPObj

/-! ### 3. Sign-Restriction Cones and Euclidean Projections -/

section SignCones

/-- Scalar dual-multiplier sign-restriction cone `𝒴_i` induced by constraint bounds `a, b`. -/
def scalarDualBoundCone (a b : EReal) : Set ℝ := {t : ℝ | (b = ⊤ → t ≤ 0) ∧ (a = ⊥ → 0 ≤ t)}
theorem scalarDualBoundCone_def (a b : EReal) :
    scalarDualBoundCone a b = {t : ℝ | (b = ⊤ → t ≤ 0) ∧ (a = ⊥ → 0 ≤ t)} := by rfl
@[simp, grind =] theorem mem_scalarDualBoundCone_iff {a b : EReal} {t : ℝ} :
    t ∈ scalarDualBoundCone a b ↔ (b = ⊤ → t ≤ 0) ∧ (a = ⊥ → 0 ≤ t) := Iff.rfl
/-- Scalar reduced-cost sign-restriction cone `ℛ_i` induced by variable bounds `a, b`. -/
def scalarReducedCostCone (a b : EReal) : Set ℝ := {t : ℝ | (b = ⊤ → 0 ≤ t) ∧ (a = ⊥ → t ≤ 0)}
theorem scalarReducedCostCone_def (a b : EReal) :
    scalarReducedCostCone a b = {t : ℝ | (b = ⊤ → 0 ≤ t) ∧ (a = ⊥ → t ≤ 0)} := by rfl
@[simp, grind =] theorem mem_scalarReducedCostCone_iff {a b : EReal} {t : ℝ} :
    t ∈ scalarReducedCostCone a b ↔ (b = ⊤ → 0 ≤ t) ∧ (a = ⊥ → t ≤ 0) := Iff.rfl

@[simp, grind =] theorem scalarDualBoundCone_bot_top : scalarDualBoundCone ⊥ ⊤ = {0} := by
  ext t; simp [le_antisymm_iff]
@[simp, grind =] theorem scalarDualBoundCone_bot_coe (s : ℝ) :
    scalarDualBoundCone ⊥ (s : EReal) = Ici 0 := by ext t; simp [EReal.coe_ne_top]
@[simp, grind =] theorem scalarDualBoundCone_coe_top (r : ℝ) :
    scalarDualBoundCone (r : EReal) ⊤ = Iic 0 := by ext t; simp [EReal.coe_ne_bot]
@[simp, grind =] theorem scalarDualBoundCone_coe_coe (r s : ℝ) :
    scalarDualBoundCone (r : EReal) (s : EReal) = univ := by
  ext t; simp [EReal.coe_ne_top, EReal.coe_ne_bot]
@[simp, grind =] theorem scalarReducedCostCone_bot_top : scalarReducedCostCone ⊥ ⊤ = {0} := by
  ext t; simp [le_antisymm_iff, and_comm]
@[simp, grind =] theorem scalarReducedCostCone_bot_coe (s : ℝ) :
    scalarReducedCostCone ⊥ (s : EReal) = Iic 0 := by ext t; simp [EReal.coe_ne_top]
@[simp, grind =] theorem scalarReducedCostCone_coe_top (r : ℝ) :
    scalarReducedCostCone (r : EReal) ⊤ = Ici 0 := by ext t; simp [EReal.coe_ne_bot]
@[simp, grind =] theorem scalarReducedCostCone_coe_coe (r s : ℝ) :
    scalarReducedCostCone (r : EReal) (s : EReal) = univ := by
  ext t; simp [EReal.coe_ne_top, EReal.coe_ne_bot]
/-- Polar sign flip relating `scalarReducedCostCone` and `scalarDualBoundCone`. -/
@[grind =] theorem mem_scalarReducedCostCone_iff_neg_mem {a b : EReal} {t : ℝ} :
    t ∈ scalarReducedCostCone a b ↔ -t ∈ scalarDualBoundCone a b := by simp [and_comm]
/-- Identification of `scalarDualBoundCone a b` with `BoxProjection.extendedScalarInterval`. -/
theorem scalarDualBoundCone_eq_extendedScalarInterval (a b : EReal) :
    scalarDualBoundCone a b = BoxProjection.extendedScalarInterval
      (if a = ⊥ then (0 : EReal) else ⊥) (if b = ⊤ then (0 : EReal) else ⊤) := by
  ext t; rw [mem_scalarDualBoundCone_iff, BoxProjection.mem_extendedScalarInterval_iff]
  cases a <;> cases b <;>
    simp [EReal.coe_ne_bot, EReal.coe_ne_top, EReal.coe_nonneg, EReal.coe_nonpos, and_comm]
/-- Identification of `scalarReducedCostCone a b` with `BoxProjection.extendedScalarInterval`. -/
theorem scalarReducedCostCone_eq_extendedScalarInterval (a b : EReal) :
    scalarReducedCostCone a b = BoxProjection.extendedScalarInterval
      (if b = ⊤ then (0 : EReal) else ⊥) (if a = ⊥ then (0 : EReal) else ⊤) := by
  ext t; rw [mem_scalarReducedCostCone_iff, BoxProjection.mem_extendedScalarInterval_iff]
  cases a <;> cases b <;>
    simp [EReal.coe_ne_bot, EReal.coe_ne_top, EReal.coe_nonneg, EReal.coe_nonpos]

variable {ι : Type*}

/-- Coordinatewise dual multiplier sign-restriction cone `𝒴 ⊆ EuclideanSpace ℝ ι`. -/
def dualBoundCone (l u : ι → EReal) : Set (EuclideanSpace ℝ ι) :=
  {y | ∀ i, y i ∈ scalarDualBoundCone (l i) (u i)}
theorem dualBoundCone_def (l u : ι → EReal) :
    dualBoundCone l u = {y | ∀ i, y i ∈ scalarDualBoundCone (l i) (u i)} := by rfl
@[simp, grind =] theorem mem_dualBoundCone_iff {l u : ι → EReal} {y : EuclideanSpace ℝ ι} :
    y ∈ dualBoundCone l u ↔ ∀ i, y i ∈ scalarDualBoundCone (l i) (u i) := Iff.rfl
/-- Coordinatewise reduced-cost sign-restriction cone `ℛ ⊆ EuclideanSpace ℝ ι`. -/
def reducedCostCone (l u : ι → EReal) : Set (EuclideanSpace ℝ ι) :=
  {r | ∀ i, r i ∈ scalarReducedCostCone (l i) (u i)}
theorem reducedCostCone_def (l u : ι → EReal) :
    reducedCostCone l u = {r | ∀ i, r i ∈ scalarReducedCostCone (l i) (u i)} := by rfl
@[simp, grind =] theorem mem_reducedCostCone_iff {l u : ι → EReal} {r : EuclideanSpace ℝ ι} :
    r ∈ reducedCostCone l u ↔ ∀ i, r i ∈ scalarReducedCostCone (l i) (u i) := Iff.rfl

/-- Identification of `dualBoundCone l u` with `BoxProjection.extendedBox`. -/
theorem dualBoundCone_eq_extendedBox (l u : ι → EReal) : dualBoundCone l u =
    BoxProjection.extendedBox (fun i ↦ if l i = ⊥ then (0 : EReal) else ⊥)
      (fun i ↦ if u i = ⊤ then (0 : EReal) else ⊤) := by
  ext y; simp [← scalarDualBoundCone_eq_extendedScalarInterval]
/-- Identification of `reducedCostCone l u` with `BoxProjection.extendedBox`. -/
theorem reducedCostCone_eq_extendedBox (l u : ι → EReal) : reducedCostCone l u =
    BoxProjection.extendedBox (fun i ↦ if u i = ⊤ then (0 : EReal) else ⊥)
      (fun i ↦ if l i = ⊥ then (0 : EReal) else ⊤) := by
  ext r; simp [← scalarReducedCostCone_eq_extendedScalarInterval]

/-- The zero vector belongs to `dualBoundCone l u`. -/
theorem zero_mem_dualBoundCone (l u : ι → EReal) :
    (0 : EuclideanSpace ℝ ι) ∈ dualBoundCone l u := fun _ ↦ by simp
/-- The zero vector belongs to `reducedCostCone l u`. -/
theorem zero_mem_reducedCostCone (l u : ι → EReal) :
    (0 : EuclideanSpace ℝ ι) ∈ reducedCostCone l u := fun _ ↦ by simp
/-- Closure of `dualBoundCone l u` under vector addition. -/
theorem add_mem_dualBoundCone {l u : ι → EReal} {y₁ y₂ : EuclideanSpace ℝ ι}
    (hy₁ : y₁ ∈ dualBoundCone l u) (hy₂ : y₂ ∈ dualBoundCone l u) : y₁ + y₂ ∈ dualBoundCone l u :=
  fun i ↦ ⟨fun ht ↦ add_nonpos ((hy₁ i).1 ht) ((hy₂ i).1 ht),
    fun hb ↦ add_nonneg ((hy₁ i).2 hb) ((hy₂ i).2 hb)⟩
/-- Closure of `dualBoundCone l u` under nonnegative scalar multiplication. -/
theorem smul_mem_dualBoundCone {l u : ι → EReal} {c : ℝ} (hc : 0 ≤ c)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ dualBoundCone l u) : c • y ∈ dualBoundCone l u :=
  fun i ↦ ⟨fun ht ↦ mul_nonpos_of_nonneg_of_nonpos hc ((hy i).1 ht),
    fun hb ↦ mul_nonneg hc ((hy i).2 hb)⟩
/-- Closure of `reducedCostCone l u` under vector addition. -/
theorem add_mem_reducedCostCone {l u : ι → EReal} {r₁ r₂ : EuclideanSpace ℝ ι}
    (hr₁ : r₁ ∈ reducedCostCone l u) (hr₂ : r₂ ∈ reducedCostCone l u) :
    r₁ + r₂ ∈ reducedCostCone l u :=
  fun i ↦ ⟨fun ht ↦ add_nonneg ((hr₁ i).1 ht) ((hr₂ i).1 ht),
    fun hb ↦ add_nonpos ((hr₁ i).2 hb) ((hr₂ i).2 hb)⟩
/-- Closure of `reducedCostCone l u` under nonnegative scalar multiplication. -/
theorem smul_mem_reducedCostCone {l u : ι → EReal} {c : ℝ} (hc : 0 ≤ c)
    {r : EuclideanSpace ℝ ι} (hr : r ∈ reducedCostCone l u) : c • r ∈ reducedCostCone l u :=
  fun i ↦ ⟨fun ht ↦ mul_nonneg hc ((hr i).1 ht),
    fun hb ↦ mul_nonpos_of_nonneg_of_nonpos hc ((hr i).2 hb)⟩
/-- Sign-flip equivalence `r ∈ reducedCostCone l u ↔ -r ∈ dualBoundCone l u`. -/
@[grind =] theorem mem_reducedCostCone_iff_neg_mem_dualBoundCone {l u : ι → EReal}
    {r : EuclideanSpace ℝ ι} : r ∈ reducedCostCone l u ↔ -r ∈ dualBoundCone l u := by
  simp [mem_reducedCostCone_iff, mem_dualBoundCone_iff]
/-- Convexity of `dualBoundCone l u`. -/
theorem convex_dualBoundCone (l u : ι → EReal) : Convex ℝ (dualBoundCone l u) := by
  rw [dualBoundCone_eq_extendedBox]; exact BoxProjection.convex_extendedBox _ _
/-- Closedness of `dualBoundCone l u` in finite dimensions. -/
theorem isClosed_dualBoundCone [Finite ι] (l u : ι → EReal) : IsClosed (dualBoundCone l u) := by
  rw [dualBoundCone_eq_extendedBox]; exact BoxProjection.isClosed_extendedBox _ _
/-- Convexity of `reducedCostCone l u`. -/
theorem convex_reducedCostCone (l u : ι → EReal) : Convex ℝ (reducedCostCone l u) := by
  rw [reducedCostCone_eq_extendedBox]; exact BoxProjection.convex_extendedBox _ _
/-- Closedness of `reducedCostCone l u` in finite dimensions. -/
theorem isClosed_reducedCostCone [Finite ι] (l u : ι → EReal) : IsClosed (reducedCostCone l u) := by
  rw [reducedCostCone_eq_extendedBox]; exact BoxProjection.isClosed_extendedBox _ _

/-- Euclidean metric projection onto `dualBoundCone l u` via `extendedEuclideanBoxProj`. -/
noncomputable def dualBoundConeProj (l u : ι → EReal) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ if l i = ⊥ then (0 : EReal) else ⊥)
    (fun i ↦ if u i = ⊤ then (0 : EReal) else ⊤) y
theorem dualBoundConeProj_def (l u : ι → EReal) (y : EuclideanSpace ℝ ι) :
    dualBoundConeProj l u y = BoxProjection.extendedEuclideanBoxProj
      (fun i ↦ if l i = ⊥ then (0 : EReal) else ⊥)
      (fun i ↦ if u i = ⊤ then (0 : EReal) else ⊤) y := by rfl
@[simp, grind =] theorem dualBoundConeProj_apply (l u : ι → EReal) (y : EuclideanSpace ℝ ι)
    (i : ι) : dualBoundConeProj l u y i = BoxProjection.extendedScalarBoxProj
      (if l i = ⊥ then (0 : EReal) else ⊥) (if u i = ⊤ then (0 : EReal) else ⊤) (y i) := by rfl
/-- Euclidean metric projection onto `reducedCostCone l u` via `extendedEuclideanBoxProj`. -/
noncomputable def reducedCostConeProj (l u : ι → EReal) (r : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ if u i = ⊤ then (0 : EReal) else ⊥)
    (fun i ↦ if l i = ⊥ then (0 : EReal) else ⊤) r
theorem reducedCostConeProj_def (l u : ι → EReal) (r : EuclideanSpace ℝ ι) :
    reducedCostConeProj l u r = BoxProjection.extendedEuclideanBoxProj
      (fun i ↦ if u i = ⊤ then (0 : EReal) else ⊥)
      (fun i ↦ if l i = ⊥ then (0 : EReal) else ⊤) r := by rfl
@[simp, grind =] theorem reducedCostConeProj_apply (l u : ι → EReal) (r : EuclideanSpace ℝ ι)
    (i : ι) : reducedCostConeProj l u r i = BoxProjection.extendedScalarBoxProj
      (if u i = ⊤ then (0 : EReal) else ⊥) (if l i = ⊥ then (0 : EReal) else ⊤) (r i) := by rfl

private lemma isExtendedBox_if_cone (p q : ι → Prop) [∀ i, Decidable (p i)] [∀ i, Decidable (q i)] :
    BoxProjection.IsExtendedBox (fun i ↦ if p i then (0 : EReal) else ⊥)
      (fun i ↦ if q i then (0 : EReal) else ⊤) := by
  rw [BoxProjection.isExtendedBox_iff]; intro i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq, EReal.zero_ne_top, EReal.zero_ne_bot]

/-- `dualBoundConeProj l u y` always lies in `dualBoundCone l u`. -/
theorem dualBoundConeProj_mem (l u : ι → EReal) (y : EuclideanSpace ℝ ι) :
    dualBoundConeProj l u y ∈ dualBoundCone l u := by
  rw [dualBoundCone_eq_extendedBox, dualBoundConeProj_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem
    (isExtendedBox_if_cone (fun i ↦ l i = ⊥) (fun i ↦ u i = ⊤)) y
/-- `reducedCostConeProj l u r` always lies in `reducedCostCone l u`. -/
theorem reducedCostConeProj_mem (l u : ι → EReal) (r : EuclideanSpace ℝ ι) :
    reducedCostConeProj l u r ∈ reducedCostCone l u := by
  rw [reducedCostCone_eq_extendedBox, reducedCostConeProj_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem
    (isExtendedBox_if_cone (fun i ↦ u i = ⊤) (fun i ↦ l i = ⊥)) r
theorem dualBoundConeProj_eq_self {l u : ι → EReal} {y : EuclideanSpace ℝ ι}
    (hy : y ∈ dualBoundCone l u) : dualBoundConeProj l u y = y := by
  rw [dualBoundCone_eq_extendedBox] at hy; exact BoxProjection.extendedEuclideanBoxProj_eq_self hy
/-- Fixed-point characterization `dualBoundConeProj l u y = y ↔ y ∈ dualBoundCone l u`. -/
@[simp] theorem dualBoundConeProj_eq_self_iff {l u : ι → EReal} {y : EuclideanSpace ℝ ι} :
    dualBoundConeProj l u y = y ↔ y ∈ dualBoundCone l u :=
  ⟨fun h ↦ h ▸ dualBoundConeProj_mem l u y, dualBoundConeProj_eq_self⟩
theorem reducedCostConeProj_eq_self {l u : ι → EReal} {r : EuclideanSpace ℝ ι}
    (hr : r ∈ reducedCostCone l u) : reducedCostConeProj l u r = r := by
  rw [reducedCostCone_eq_extendedBox] at hr; exact BoxProjection.extendedEuclideanBoxProj_eq_self hr
/-- Fixed-point characterization `reducedCostConeProj l u r = r ↔ r ∈ reducedCostCone l u`. -/
@[simp] theorem reducedCostConeProj_eq_self_iff {l u : ι → EReal} {r : EuclideanSpace ℝ ι} :
    reducedCostConeProj l u r = r ↔ r ∈ reducedCostCone l u :=
  ⟨fun h ↦ h ▸ reducedCostConeProj_mem l u r, reducedCostConeProj_eq_self⟩
@[simp] theorem dualBoundConeProj_zero (l u : ι → EReal) : dualBoundConeProj l u 0 = 0 :=
  dualBoundConeProj_eq_self (zero_mem_dualBoundCone l u)
@[simp] theorem reducedCostConeProj_zero (l u : ι → EReal) : reducedCostConeProj l u 0 = 0 :=
  reducedCostConeProj_eq_self (zero_mem_reducedCostCone l u)

private lemma scalarConeProj_smul (p q : Prop) [Decidable p] [Decidable q] {α : ℝ} (hα : 0 ≤ α)
    (t : ℝ) : BoxProjection.extendedScalarBoxProj (if p then (0 : EReal) else ⊥)
      (if q then (0 : EReal) else ⊤) (α * t) =
      α * BoxProjection.extendedScalarBoxProj (if p then (0 : EReal) else ⊥)
        (if q then (0 : EReal) else ⊤) t := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceIte]
  · change max (min (α * t) 0) 0 = α * max (min t 0) 0
    rw [mul_max_of_nonneg _ _ hα, mul_min_of_nonneg _ _ hα, mul_zero]
  · rw [BoxProjection.extendedScalarBoxProj_zero_top, BoxProjection.extendedScalarBoxProj_zero_top,
      mul_max_of_nonneg _ _ hα, mul_zero]
  · change min (α * t) 0 = α * min t 0; rw [mul_min_of_nonneg _ _ hα, mul_zero]
  · rfl

/-- Positive homogeneity of `dualBoundConeProj l u` for `0 ≤ α`. -/
theorem dualBoundConeProj_smul_of_nonneg (l u : ι → EReal) {α : ℝ} (hα : 0 ≤ α)
    (y : EuclideanSpace ℝ ι) : dualBoundConeProj l u (α • y) = α • dualBoundConeProj l u y := by
  ext i; exact scalarConeProj_smul (l i = ⊥) (u i = ⊤) hα (y i)
/-- Positive homogeneity of `reducedCostConeProj l u` for `0 ≤ α`. -/
theorem reducedCostConeProj_smul_of_nonneg (l u : ι → EReal) {α : ℝ} (hα : 0 ≤ α)
    (r : EuclideanSpace ℝ ι) : reducedCostConeProj l u (α • r) = α • reducedCostConeProj l u r := by
  ext i; exact scalarConeProj_smul (u i = ⊤) (l i = ⊥) hα (r i)
/-- Odd symmetry relating `reducedCostConeProj l u (-y)` and `-dualBoundConeProj l u y`. -/
theorem reducedCostConeProj_neg (l u : ι → EReal) (y : EuclideanSpace ℝ ι) :
    reducedCostConeProj l u (-y) = -dualBoundConeProj l u y := by
  ext i; simp only [reducedCostConeProj_apply, dualBoundConeProj_apply, PiLp.neg_apply]
  by_cases hl : l i = ⊥ <;> by_cases hu : u i = ⊤ <;> simp only [hl, hu, ↓reduceIte]
  · change max (min (-y i) 0) 0 = -max (min (y i) 0) 0
    rcases le_total (y i) 0 with h | h <;> simp [h, neg_nonneg.mpr, neg_nonpos.mpr]
  · change min (-y i) 0 = -max (y i) 0; rcases le_total (y i) 0 with h | h
    · rw [max_eq_right h, min_eq_right (neg_nonneg.mpr h), neg_zero]
    · rw [max_eq_left h, min_eq_left (neg_nonpos.mpr h)]
  · change max (-y i) 0 = -min (y i) 0; rcases le_total (y i) 0 with h | h
    · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h), neg_zero]
  · rfl

section FiniteCones
variable [Fintype ι]

/-- Stampacchia variational inequality solved by `dualBoundConeProj l u y`. -/
theorem isVariationalInequalitySol_dualBoundConeProj (l u : ι → EReal) (y : EuclideanSpace ℝ ι) :
    GameTheory.IsVariationalInequalitySol (dualBoundCone l u) (fun z ↦ z - y)
      (dualBoundConeProj l u y) := by
  rw [dualBoundCone_eq_extendedBox, dualBoundConeProj_def]
  exact BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_if_cone (fun i ↦ l i = ⊥) (fun i ↦ u i = ⊤)) y
/-- Obtuse-angle variational inequality for `dualBoundConeProj l u y`. -/
theorem inner_dualBoundConeProj_le_zero (l u : ι → EReal) (y : EuclideanSpace ℝ ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ dualBoundCone l u) :
    ⟪y - dualBoundConeProj l u y, z - dualBoundConeProj l u y⟫_ℝ ≤ 0 := by
  have hvi := (isVariationalInequalitySol_dualBoundConeProj l u y).inner_nonneg hz
  rwa [show y - dualBoundConeProj l u y = -(dualBoundConeProj l u y - y) by abel,
    inner_neg_left, neg_nonpos]
/-- Stampacchia variational inequality solved by `reducedCostConeProj l u r`. -/
theorem isVariationalInequalitySol_reducedCostConeProj (l u : ι → EReal) (r : EuclideanSpace ℝ ι) :
    GameTheory.IsVariationalInequalitySol (reducedCostCone l u) (fun z ↦ z - r)
      (reducedCostConeProj l u r) := by
  rw [reducedCostCone_eq_extendedBox, reducedCostConeProj_def]
  exact BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_if_cone (fun i ↦ u i = ⊤) (fun i ↦ l i = ⊥)) r
/-- Obtuse-angle variational inequality for `reducedCostConeProj l u r`. -/
theorem inner_reducedCostConeProj_le_zero (l u : ι → EReal) (r : EuclideanSpace ℝ ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ reducedCostCone l u) :
    ⟪r - reducedCostConeProj l u r, z - reducedCostConeProj l u r⟫_ℝ ≤ 0 := by
  have hvi := (isVariationalInequalitySol_reducedCostConeProj l u r).inner_nonneg hz
  rwa [show r - reducedCostConeProj l u r = -(reducedCostConeProj l u r - r) by abel,
    inner_neg_left, neg_nonpos]
/-- Global `1`-Lipschitz continuity of `dualBoundConeProj l u`. -/
theorem lipschitzWith_one_dualBoundConeProj (l u : ι → EReal) :
    LipschitzWith 1 (dualBoundConeProj l u) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _
/-- Norm non-expansiveness of `dualBoundConeProj l u`. -/
theorem norm_dualBoundConeProj_sub_le (l u : ι → EReal) (y₁ y₂ : EuclideanSpace ℝ ι) :
    ‖dualBoundConeProj l u y₁ - dualBoundConeProj l u y₂‖ ≤ ‖y₁ - y₂‖ :=
  BoxProjection.norm_extendedEuclideanBoxProj_sub_le _ _ y₁ y₂
/-- Global `1`-Lipschitz continuity of `reducedCostConeProj l u`. -/
theorem lipschitzWith_one_reducedCostConeProj (l u : ι → EReal) :
    LipschitzWith 1 (reducedCostConeProj l u) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _
/-- Norm non-expansiveness of `reducedCostConeProj l u`. -/
theorem norm_reducedCostConeProj_sub_le (l u : ι → EReal) (r₁ r₂ : EuclideanSpace ℝ ι) :
    ‖reducedCostConeProj l u r₁ - reducedCostConeProj l u r₂‖ ≤ ‖r₁ - r₂‖ :=
  BoxProjection.norm_extendedEuclideanBoxProj_sub_le _ _ r₁ r₂
end FiniteCones
end SignCones

end Papers.arxiv_2602_23967
