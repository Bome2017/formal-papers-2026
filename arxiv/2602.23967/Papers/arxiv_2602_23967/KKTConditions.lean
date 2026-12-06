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

public import Papers.arxiv_2602_23967.WolfeDual

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

/-!
# KKT Optimality Conditions, Polyhedral Strong Duality, and Natural Residual

Duality-gap functional, KKT optimality conditions, saddle-point ↔ KKT equivalence, polyhedral KKT
necessity without Slater interiority, Frank–Wolfe attainment and strong duality, and the natural
proximal-gradient stationarity residual from Section 4.1 of Hongpei Li, Yicheng Huang, Huikang
Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP*
(`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.qpDualityGapExpr`,
  `Papers.arxiv_2602_23967.qpDualityGapExpr_eq_sub_wolfeDualObj`,
  `Papers.arxiv_2602_23967.qpDualityGapExpr_eq_add_sub`,
  `Papers.arxiv_2602_23967.qpDualityGapExpr_nonneg`,
  `Papers.arxiv_2602_23967.qpDualityGapExpr_eq_zero_iff`.
- `Papers.arxiv_2602_23967.IsTwoSidedQPKKT`, `Papers.arxiv_2602_23967.isTwoSidedQPKKT_iff`,
  `Papers.arxiv_2602_23967.qpSaddleLagrangian_min_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2602_23967.isVariationalInequalitySol_reducedCost_iff`,
  `Papers.arxiv_2602_23967.isQPSaddlePoint_iff_isTwoSidedQPKKT`.
- `Papers.arxiv_2602_23967.isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_isTwoSidedQPKKT`,
  `Papers.arxiv_2602_23967.exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt`,
  `Papers.arxiv_2602_23967.isTwoSidedQPPrimalOpt_iff_exists_isTwoSidedQPKKT`,
  `Papers.arxiv_2602_23967.exists_isTwoSidedQPPrimalOpt_of_bddBelow`,
  `Papers.arxiv_2602_23967.exists_isTwoSidedQPKKT_of_bddBelow`,
  `Papers.arxiv_2602_23967.sInf_twoSidedQPObj_eq_sSup_wolfeDualObj`.
- `Papers.arxiv_2602_23967.qpNaturalResidual`,
  `Papers.arxiv_2602_23967.qpNaturalResidual_eq_zero_iff`,
  `Papers.arxiv_2602_23967.isTwoSidedQPKKT_iff_qpNaturalResidual_eq_zero`.

## Source correspondence

Anchored to `text/kkt.tex` (`arXiv:2602.23967v1`, Section 4.1):

- Section 4.1 KKT Conditions, Eqs. (11a)–(11c) (lines 5–13): `qpDualityGapExpr`,
  `qpDualityGapExpr_def`, `qpDualityGapExpr_zero`, `qpDualityGapExpr_eq_sub_wolfeDualObj`,
  `qpDualityGapExpr_eq_add_sub`, `qpDualityGapExpr_nonneg`, `qpDualityGapExpr_eq_zero_iff`,
  `IsTwoSidedQPKKT`, `isTwoSidedQPKKT_def`, `isTwoSidedQPKKT_iff`,
  `qpSaddleLagrangian_min_iff_isVariationalInequalitySol`,
  `isVariationalInequalitySol_reducedCost_iff`, `isQPSaddlePoint_iff_isTwoSidedQPKKT`,
  `isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_isTwoSidedQPKKT`,
  `exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt`,
  `isTwoSidedQPPrimalOpt_iff_exists_isTwoSidedQPKKT`, `exists_isTwoSidedQPPrimalOpt_of_bddBelow`,
  `exists_isTwoSidedQPKKT_of_bddBelow`, `sInf_twoSidedQPObj_eq_sSup_wolfeDualObj`.
- Section 4.1 Natural proximal-gradient residual (lines 15–16): `qpNaturalResidual`,
  `qpNaturalResidual_def`, `qpNaturalResidual_apply`, `qpNaturalResidual_zero_step`,
  `qpNaturalResidual_eq_zero_iff_isVariationalInequalitySol`, `qpNaturalResidual_eq_zero_iff`,
  `isTwoSidedQPKKT_iff_qpNaturalResidual_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

private lemma isSymm_of_posSemidef_kkt {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  rw [IsSymm]; simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian

private lemma inner_eq_dotProduct_ofLp_kkt {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

private lemma sum_subtype_eq_sum_dite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : {a : α // P a} → ℝ) :
    (∑ x : {a : α // P a}, f x) = ∑ a : α, if h : P a then f ⟨a, h⟩ else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)]
  have h0 : (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), if h : P a then f ⟨a, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by have hnp := (Finset.mem_filter.mp ha).2; simp [hnp]
  rw [h0, add_zero]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ by simp [x.2])

/-! ### 1. Duality-Gap Functional and KKT Optimality Conditions -/

section DualityGapAndKKT
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Primal–dual duality-gap expression `⟪x, Q x⟫ + ⟪c, x⟫ + p(-r; lv, uv) + p(y; lc, uc)` with
`r = Q x + c + Aᵀ y`. -/
noncomputable def qpDualityGapExpr (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ +
    boxPenalty (-qpReducedCost Q c A x y) lv uv + boxPenalty y lc uc
/-- Definitional unfolding of `qpDualityGapExpr`. -/
theorem qpDualityGapExpr_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpDualityGapExpr Q c A lv uv lc uc x y = ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ +
      boxPenalty (-qpReducedCost Q c A x y) lv uv + boxPenalty y lc uc := by rfl
@[simp] theorem qpDualityGapExpr_zero (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) :
    qpDualityGapExpr Q c A lv uv lc uc 0 0 = boxPenalty (-c) lv uv := by simp [qpDualityGapExpr_def]

/-- `qpDualityGapExpr` equals `twoSidedQPObj Q c x - wolfeDualObj Q lv uv lc uc x y r`. -/
theorem qpDualityGapExpr_eq_sub_wolfeDualObj (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpDualityGapExpr Q c A lv uv lc uc x y =
      twoSidedQPObj Q c x - wolfeDualObj Q lv uv lc uc x y (qpReducedCost Q c A x y) := by
  rw [qpDualityGapExpr_def]
  exact (twoSidedQPObj_sub_wolfeDualObj_diag Q c lv uv lc uc x y (qpReducedCost Q c A x y)).symm

/-- Exact Fenchel–Young decomposition of `qpDualityGapExpr` into variable-box and constraint-box
complementarity gaps. -/
theorem qpDualityGapExpr_eq_add_sub (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpDualityGapExpr Q c A lv uv lc uc x y =
      (boxPenalty (-qpReducedCost Q c A x y) lv uv - ⟪-qpReducedCost Q c A x y, x⟫_ℝ) +
        (boxPenalty y lc uc - ⟪y, eucMulVec A x⟫_ℝ) := by
  rw [qpDualityGapExpr_def]
  have hinner : ⟪-qpReducedCost Q c A x y, x⟫_ℝ =
      -⟪x, eucMulVec Q x⟫_ℝ - ⟪c, x⟫_ℝ - ⟪y, eucMulVec A x⟫_ℝ := by
    rw [qpReducedCost_def, inner_neg_left, inner_add_left, inner_add_left,
      real_inner_comm (eucMulVec Q x) x, inner_eucMulVec_right A y x]; ring
  linarith

/-- Nonnegativity of `qpDualityGapExpr` whenever `(x, y)` satisfies primal box/affine bounds and
dual sign-restriction cones. -/
theorem qpDualityGapExpr_nonneg {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc)
    {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m}
    (hx : x ∈ BoxProjection.extendedBox lv uv) (hy : y ∈ dualBoundCone lc uc)
    (hAx : eucMulVec A x ∈ BoxProjection.extendedBox lc uc)
    (hr : qpReducedCost Q c A x y ∈ reducedCostCone lv uv) :
    0 ≤ qpDualityGapExpr Q c A lv uv lc uc x y := by
  rw [qpDualityGapExpr_eq_add_sub]
  linarith [inner_le_boxPenalty hVar (mem_reducedCostCone_iff_neg_mem_dualBoundCone.mp hr) hx,
    inner_le_boxPenalty hCon hy hAx]

/-- Vanishing of `qpDualityGapExpr` on primal–dual feasible `(x, y)` is equivalent to simultaneous
variable-box and constraint-box support complementarity. -/
theorem qpDualityGapExpr_eq_zero_iff {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc)
    {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m}
    (hx : x ∈ BoxProjection.extendedBox lv uv) (hy : y ∈ dualBoundCone lc uc)
    (hAx : eucMulVec A x ∈ BoxProjection.extendedBox lc uc)
    (hr : qpReducedCost Q c A x y ∈ reducedCostCone lv uv) :
    qpDualityGapExpr Q c A lv uv lc uc x y = 0 ↔
      boxPenalty (-qpReducedCost Q c A x y) lv uv = ⟪-qpReducedCost Q c A x y, x⟫_ℝ ∧
        boxPenalty y lc uc = ⟪y, eucMulVec A x⟫_ℝ := by
  rw [qpDualityGapExpr_eq_add_sub]
  have h1 := inner_le_boxPenalty hVar (mem_reducedCostCone_iff_neg_mem_dualBoundCone.mp hr) hx
  have h2 := inner_le_boxPenalty hCon hy hAx
  exact ⟨fun h0 ↦ ⟨by linarith, by linarith⟩, fun ⟨heq1, heq2⟩ ↦ by linarith⟩

/-- Karush–Kuhn–Tucker optimality conditions for the two-sided convex QP (`arXiv:2602.23967v1`,
Section 4.1, Eqs. (11a)–(11c)): `(xStar, yStar) ∈ 𝒳 × 𝒴`, primal feasibility `A xStar ∈ 𝒮`, dual
feasibility `rStar = Q xStar + c + Aᵀ yStar ∈ ℛ`, and zero duality gap. -/
def IsTwoSidedQPKKT (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal)
    (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m) : Prop :=
  xStar ∈ BoxProjection.extendedBox lv uv ∧ yStar ∈ dualBoundCone lc uc ∧
    eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc ∧
    qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv ∧
    qpDualityGapExpr Q c A lv uv lc uc xStar yStar = 0
/-- Definitional unfolding of `IsTwoSidedQPKKT`. -/
theorem isTwoSidedQPKKT_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal)
    (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m) :
    IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar =
      (xStar ∈ BoxProjection.extendedBox lv uv ∧ yStar ∈ dualBoundCone lc uc ∧
        eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc ∧
        qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv ∧
        qpDualityGapExpr Q c A lv uv lc uc xStar yStar = 0) := by rfl

section KKTProjections
variable {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
  {lv uv : n → EReal} {lc uc : m → EReal}
  {xStar : EuclideanSpace ℝ n} {yStar : EuclideanSpace ℝ m}

@[simp, grind =] theorem isTwoSidedQPKKT_iff :
    IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar ↔
      xStar ∈ BoxProjection.extendedBox lv uv ∧ yStar ∈ dualBoundCone lc uc ∧
        eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc ∧
        qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv ∧
        qpDualityGapExpr Q c A lv uv lc uc xStar yStar = 0 := Iff.rfl
/-- Variable-box membership `xStar ∈ extendedBox lv uv` from `IsTwoSidedQPKKT`. -/
theorem IsTwoSidedQPKKT.mem_varBox (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    xStar ∈ BoxProjection.extendedBox lv uv := h.1
/-- Dual multiplier cone membership `yStar ∈ dualBoundCone lc uc` from `IsTwoSidedQPKKT`. -/
theorem IsTwoSidedQPKKT.dual_mem_cone (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    yStar ∈ dualBoundCone lc uc := h.2.1
/-- Affine constraint feasibility `eucMulVec A xStar ∈ extendedBox lc uc` from `IsTwoSidedQPKKT`. -/
theorem IsTwoSidedQPKKT.mulVec_mem_conBox (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc := h.2.2.1
/-- Reduced-cost cone membership `qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv`. -/
theorem IsTwoSidedQPKKT.reducedCost_mem_cone (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv := h.2.2.2.1
/-- Zero duality gap `qpDualityGapExpr Q c A lv uv lc uc xStar yStar = 0` from `IsTwoSidedQPKKT`. -/
theorem IsTwoSidedQPKKT.dualityGap_eq_zero (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    qpDualityGapExpr Q c A lv uv lc uc xStar yStar = 0 := h.2.2.2.2
/-- Full primal feasibility `IsTwoSidedQPFeasible A lv uv lc uc xStar` from `IsTwoSidedQPKKT`. -/
theorem IsTwoSidedQPKKT.primalFeasible (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    IsTwoSidedQPFeasible A lv uv lc uc xStar :=
  isTwoSidedQPFeasible_iff.mpr ⟨h.mem_varBox, h.mulVec_mem_conBox⟩
/-- Restricted Wolfe dual feasibility of `(xStar, yStar, qpReducedCost Q c A xStar yStar)`. -/
theorem IsTwoSidedQPKKT.wolfeDualFeasible (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    IsWolfeDualFeasible Q c A lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar) :=
  isWolfeDualFeasible_iff.mpr ⟨rfl, h.dual_mem_cone, h.reducedCost_mem_cone⟩
/-- Equality of primal QP and restricted Wolfe dual objective values at a KKT pair. -/
theorem IsTwoSidedQPKKT.twoSidedQPObj_eq_wolfeDualObj
    (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    twoSidedQPObj Q c xStar =
      wolfeDualObj Q lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar) := by
  have h0 := h.dualityGap_eq_zero; rw [qpDualityGapExpr_eq_sub_wolfeDualObj] at h0
  exact sub_eq_zero.mp h0
/-- Variable-box support complementarity at a KKT pair. -/
theorem IsTwoSidedQPKKT.var_complementarity (hVar : BoxProjection.IsExtendedBox lv uv)
    (hCon : BoxProjection.IsExtendedBox lc uc)
    (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    boxPenalty (-qpReducedCost Q c A xStar yStar) lv uv =
      ⟪-qpReducedCost Q c A xStar yStar, xStar⟫_ℝ :=
  ((qpDualityGapExpr_eq_zero_iff hVar hCon h.mem_varBox h.dual_mem_cone
    h.mulVec_mem_conBox h.reducedCost_mem_cone).mp h.dualityGap_eq_zero).1
/-- Constraint-box support complementarity at a KKT pair. -/
theorem IsTwoSidedQPKKT.con_complementarity (hVar : BoxProjection.IsExtendedBox lv uv)
    (hCon : BoxProjection.IsExtendedBox lc uc)
    (h : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    boxPenalty yStar lc uc = ⟪yStar, eucMulVec A xStar⟫_ℝ :=
  ((qpDualityGapExpr_eq_zero_iff hVar hCon h.mem_varBox h.dual_mem_cone
    h.mulVec_mem_conBox h.reducedCost_mem_cone).mp h.dualityGap_eq_zero).2
end KKTProjections
end DualityGapAndKKT

/-! ### 2. Saddle-Point Equivalence, Polyhedral KKT Necessity, and Strong Duality -/

section PolyhedralRepresentation
variable {m n : Type*}

private abbrev FiniteBoundRowIdx (m n : Type*) (lv uv : n → EReal) (lc uc : m → EReal) : Type _ :=
  {j : n // lv j ≠ ⊥} ⊕ {j : n // uv j ≠ ⊤} ⊕ {i : m // lc i ≠ ⊥} ⊕ {i : m // uc i ≠ ⊤}

private def twoSidedPolyMatrix [DecidableEq n] (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) :
    Matrix (FiniteBoundRowIdx m n lv uv lc uc) n ℝ :=
  Matrix.of fun r k ↦ match r with
    | Sum.inl j => if k = j.1 then -1 else 0
    | Sum.inr (Sum.inl j) => if k = j.1 then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)) => -A i.1 k
    | Sum.inr (Sum.inr (Sum.inr i)) => A i.1 k

private noncomputable def twoSidedPolyRHS (lv uv : n → EReal) (lc uc : m → EReal) :
    FiniteBoundRowIdx m n lv uv lc uc → ℝ
  | Sum.inl j => -(lv j.1).toReal
  | Sum.inr (Sum.inl j) => (uv j.1).toReal
  | Sum.inr (Sum.inr (Sum.inl i)) => -(lc i.1).toReal
  | Sum.inr (Sum.inr (Sum.inr i)) => (uc i.1).toReal

private lemma mulVec_twoSidedPolyMatrix_le_iff [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc) (p : n → ℝ) :
    twoSidedPolyMatrix A lv uv lc uc *ᵥ p ≤ twoSidedPolyRHS lv uv lc uc ↔
      WithLp.toLp 2 p ∈ twoSidedQPFeasibleSet A lv uv lc uc := by
  rw [BoxProjection.isExtendedBox_iff] at hVar hCon
  rw [mem_twoSidedQPFeasibleSet_iff, isTwoSidedQPFeasible_iff,
    BoxProjection.mem_extendedBox_iff, BoxProjection.mem_extendedBox_iff]
  have hRowLv (j : {j : n // lv j ≠ ⊥}) :
      (twoSidedPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inl j) = -p j.1 := by
    simp [twoSidedPolyMatrix, mulVec, dotProduct]
  have hRowUv (j : {j : n // uv j ≠ ⊤}) :
      (twoSidedPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inl j)) = p j.1 := by
    simp [twoSidedPolyMatrix, mulVec, dotProduct]
  have hRowLc (i : {i : m // lc i ≠ ⊥}) :
      (twoSidedPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inr (Sum.inl i))) = -(A *ᵥ p) i.1 := by
    simp [twoSidedPolyMatrix, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hRowUc (i : {i : m // uc i ≠ ⊤}) :
      (twoSidedPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inr (Sum.inr i))) = (A *ᵥ p) i.1 := by
    simp [twoSidedPolyMatrix, mulVec, dotProduct]
  constructor
  · intro hle; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [BoxProjection.mem_extendedScalarInterval_iff]; refine ⟨?_, ?_⟩
      · by_cases hbot : lv j = ⊥; · simp [hbot]
        have h1 := hle (Sum.inl ⟨j, hbot⟩); rw [hRowLv, twoSidedPolyRHS, neg_le_neg_iff] at h1
        exact (EReal.coe_toReal (hVar j).2.1 hbot) ▸ EReal.coe_le_coe_iff.mpr h1
      · by_cases htop : uv j = ⊤; · simp [htop]
        have h1 := hle (Sum.inr (Sum.inl ⟨j, htop⟩)); rw [hRowUv, twoSidedPolyRHS] at h1
        exact (EReal.coe_toReal htop (hVar j).2.2) ▸ EReal.coe_le_coe_iff.mpr h1
    · rw [BoxProjection.mem_extendedScalarInterval_iff, eucMulVec_apply]; refine ⟨?_, ?_⟩
      · by_cases hbot : lc i = ⊥; · simp [hbot]
        have h1 := hle (Sum.inr (Sum.inr (Sum.inl ⟨i, hbot⟩)))
        rw [hRowLc, twoSidedPolyRHS, neg_le_neg_iff] at h1
        exact (EReal.coe_toReal (hCon i).2.1 hbot) ▸ EReal.coe_le_coe_iff.mpr h1
      · by_cases htop : uc i = ⊤; · simp [htop]
        have h1 := hle (Sum.inr (Sum.inr (Sum.inr ⟨i, htop⟩))); rw [hRowUc, twoSidedPolyRHS] at h1
        exact (EReal.coe_toReal htop (hCon i).2.2) ▸ EReal.coe_le_coe_iff.mpr h1
  · rintro ⟨hvp, hcp⟩ (j | j | i | i)
    · rw [hRowLv, twoSidedPolyRHS, neg_le_neg_iff]
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (hVar j.1).2.1 j.2) ▸
        (BoxProjection.mem_extendedScalarInterval_iff.mp (hvp j.1)).1)
    · rw [hRowUv, twoSidedPolyRHS]
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal j.2 (hVar j.1).2.2) ▸
        (BoxProjection.mem_extendedScalarInterval_iff.mp (hvp j.1)).2)
    · rw [hRowLc, twoSidedPolyRHS, neg_le_neg_iff]
      have hi := (BoxProjection.mem_extendedScalarInterval_iff.mp (hcp i.1)).1
      rw [eucMulVec_apply] at hi
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (hCon i.1).2.1 i.2) ▸ hi)
    · rw [hRowUc, twoSidedPolyRHS]
      have hi := (BoxProjection.mem_extendedScalarInterval_iff.mp (hcp i.1)).2
      rw [eucMulVec_apply] at hi
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal i.2 (hCon i.1).2.2) ▸ hi)

private lemma scalarPenalty_le_sub_mul {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    {wL wU : ℝ} (hwL : 0 ≤ wL) (hwU : 0 ≤ wU) (ha0 : a = ⊥ → wL = 0) (hb0 : b = ⊤ → wU = 0) :
    b.toReal * max (wU - wL) 0 - a.toReal * max (-(wU - wL)) 0 ≤
      b.toReal * wU - a.toReal * wL := by
  by_cases hbot : a = ⊥
  · rw [ha0 hbot, sub_zero, max_eq_left hwU, max_eq_right (neg_nonpos.mpr hwU), mul_zero]
  · by_cases htop : b = ⊤
    · rw [hb0 htop, zero_sub, neg_neg, max_eq_right (neg_nonpos.mpr hwL), max_eq_left hwL, mul_zero]
    · have habR : a.toReal ≤ b.toReal := EReal.coe_le_coe_iff.mp
        ((EReal.coe_toReal ha hbot).symm ▸ (EReal.coe_toReal htop hb).symm ▸ hab)
      rcases le_total wL wU with hle | hle
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr hle))]
        nlinarith
      · rw [max_eq_right (sub_nonpos.mpr hle),
          show -(wU - wL) = wL - wU by ring, max_eq_left (sub_nonneg.mpr hle)]; nlinarith

/-- **Frank–Wolfe Primal Attainment** for `twoSidedQPObj`: on any nonempty feasible region
`twoSidedQPFeasibleSet A lv uv lc uc` where `twoSidedQPObj Q c` is bounded below, a global primal
minimizer exists (without requiring symmetry or positive semidefiniteness of `Q`). -/
theorem exists_isTwoSidedQPPrimalOpt_of_bddBelow [Finite m] [Fintype n]
    (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal)
    (hFeas : (twoSidedQPFeasibleSet A lv uv lc uc).Nonempty)
    (hBdd : BddBelow (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc)) :
    ∃ xStar : EuclideanSpace ℝ n, IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar := by
  classical
  obtain ⟨x₀, hx₀⟩ := hFeas
  have hx₀' := mem_twoSidedQPFeasibleSet_iff.mp hx₀
  have hVar := BoxProjection.nonempty_extendedBox_iff.mp ⟨x₀, hx₀'.mem_varBox⟩
  have hCon := BoxProjection.nonempty_extendedBox_iff.mp ⟨eucMulVec A x₀, hx₀'.mulVec_mem_conBox⟩
  set M := twoSidedPolyMatrix A lv uv lc uc; set rhs := twoSidedPolyRHS lv uv lc uc
  have hObjEq (p : n → ℝ) :
      Optimization.qpObj Q c.ofLp p = twoSidedQPObj Q c (WithLp.toLp 2 p) := by
    rw [Optimization.qpObj_def, twoSidedQPObj_def, inner_eq_dotProduct_ofLp_kkt,
      inner_eq_dotProduct_ofLp_kkt, ofLp_eucMulVec]; ring
  have hPolyNe : (M.halfspacePolyhedron rhs).Nonempty :=
    ⟨x₀.ofLp, Matrix.mem_halfspacePolyhedron_iff.mpr
      ((mulVec_twoSidedPolyMatrix_le_iff A hVar hCon x₀.ofLp).mpr hx₀)⟩
  obtain ⟨B, hB⟩ := hBdd
  have hPolyBdd : BddBelow (Optimization.qpObj Q c.ofLp '' M.halfspacePolyhedron rhs) := ⟨B, by
    rintro _ ⟨p, hp, rfl⟩; rw [hObjEq]
    exact hB ⟨WithLp.toLp 2 p, (mulVec_twoSidedPolyMatrix_le_iff A hVar hCon p).mp
      (Matrix.mem_halfspacePolyhedron_iff.mp hp), rfl⟩⟩
  obtain ⟨pStar, hpStar, hMin⟩ :=
    Optimization.exists_isMinOn_qpObj_of_bddBelow Q c.ofLp M rhs hPolyNe hPolyBdd
  refine ⟨WithLp.toLp 2 pStar, isTwoSidedQPPrimalOpt_iff.mpr
    ⟨mem_twoSidedQPFeasibleSet_iff.mp
      ((mulVec_twoSidedPolyMatrix_le_iff A hVar hCon pStar).mp
        (Matrix.mem_halfspacePolyhedron_iff.mp hpStar)), fun x' hx' ↦ ?_⟩⟩
  have hle : Optimization.qpObj Q c.ofLp pStar ≤ Optimization.qpObj Q c.ofLp x'.ofLp := hMin
    (Matrix.mem_halfspacePolyhedron_iff.mpr
      ((mulVec_twoSidedPolyMatrix_le_iff A hVar hCon x'.ofLp).mpr
        (mem_twoSidedQPFeasibleSet_iff.mpr hx')))
  rwa [hObjEq pStar, hObjEq x'.ofLp] at hle

end PolyhedralRepresentation

section SaddleEquivAndStrongDuality
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Variational-inequality characterization of primal Lagrangian minimization over
`extendedBox lv uv` at fixed multiplier `yStar` when `Q` is positive semidefinite. -/
theorem qpSaddleLagrangian_min_iff_isVariationalInequalitySol {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m) :
    (xStar ∈ BoxProjection.extendedBox lv uv ∧
      ∀ x ∈ BoxProjection.extendedBox lv uv,
        qpSaddleLagrangian Q c A lc uc xStar yStar ≤ qpSaddleLagrangian Q c A lc uc x yStar) ↔
      GameTheory.IsVariationalInequalitySol (BoxProjection.extendedBox lv uv)
        (fun x ↦ qpReducedCost Q c A x yStar) xStar := by
  have hSymm := isSymm_of_posSemidef_kkt hQ
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun hxStar ↦ ⟨fun hmin x hx ↦ ?_, fun hvi x hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    set g := -⟪qpReducedCost Q c A xStar yStar, x - xStar⟫_ℝ
    have hg : 0 < g := neg_pos.mpr hlt
    set M := ⟪x - xStar, eucMulVec Q (x - xStar)⟫_ℝ
    have hM : 0 ≤ M := inner_eucMulVec_self_nonneg hQ (x - xStar)
    have hM1 : 0 < M + 1 := by linarith
    set t := min 1 (g / (M + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hg hM1)
    have htM : t * M ≤ g := (mul_le_mul (min_le_right _ _) (by linarith) hM (div_pos hg hM1).le)
      |>.trans_eq (div_mul_cancel₀ g hM1.ne')
    have hxt : xStar + t • (x - xStar) ∈ BoxProjection.extendedBox lv uv := by
      have heq : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by module
      exact heq ▸ BoxProjection.convex_extendedBox lv uv hxStar hx
        (sub_nonneg.mpr (min_le_left _ _)) ht0.le (sub_add_cancel 1 t)
    have hle := hmin (xStar + t • (x - xStar)) hxt
    have hexp := qpSaddleLagrangian_sub_left_of_isSymm hSymm c A lc uc xStar
      (xStar + t • (x - xStar)) yStar
    rw [add_sub_cancel_left, eucMulVec_smul, inner_smul_right, inner_smul_left,
      inner_smul_right] at hexp
    simp only [conj_trivial] at hexp
    linarith [mul_neg_of_pos_of_neg ht0 (by linarith : -g + (1 / 2 : ℝ) * (t * M) < 0)]
  · linarith [qpSaddleLagrangian_sub_left_of_isSymm hSymm c A lc uc xStar x yStar,
      hvi x hx, inner_eucMulVec_self_nonneg hQ (x - xStar)]

/-- Equivalence between the reduced-cost variational inequality on `extendedBox lv uv` and
sign-cone membership plus `boxPenalty` support complementarity. -/
theorem isVariationalInequalitySol_reducedCost_iff (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m) :
    GameTheory.IsVariationalInequalitySol (BoxProjection.extendedBox lv uv)
        (fun x ↦ qpReducedCost Q c A x yStar) xStar ↔
      xStar ∈ BoxProjection.extendedBox lv uv ∧
        qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv ∧
        boxPenalty (-qpReducedCost Q c A xStar yStar) lv uv =
          ⟪-qpReducedCost Q c A xStar yStar, xStar⟫_ℝ := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  set rStar := qpReducedCost Q c A xStar yStar
  refine and_congr_right fun hxStar ↦ ⟨fun hvi ↦ ?_, fun ⟨hrCone, hComp⟩ x hx ↦ ?_⟩
  · have hle : ∀ x ∈ BoxProjection.extendedBox lv uv, ⟪-rStar, x⟫_ℝ ≤ ⟪-rStar, xStar⟫_ℝ := by
      intro x hx; have h := hvi x hx
      rw [inner_sub_right] at h; rw [inner_neg_left, inner_neg_left]; linarith
    have hSup : boxPenaltyEReal (-rStar) lv uv ≤ (⟪-rStar, xStar⟫_ℝ : EReal) := by
      rw [← iSup_inner_eq_boxPenaltyEReal hVar (-rStar)]
      exact iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hle x hx)
    have hNeTop : boxPenaltyEReal (-rStar) lv uv ≠ ⊤ :=
      fun htop ↦ EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ hSup))
    have hNegMem : -rStar ∈ dualBoundCone lv uv := (boxPenaltyEReal_ne_top_iff hVar).mp hNeTop
    rw [boxPenaltyEReal_eq_coe_of_mem hVar hNegMem] at hSup
    exact ⟨mem_reducedCostCone_iff_neg_mem_dualBoundCone.mpr hNegMem,
      le_antisymm (EReal.coe_le_coe_iff.mp hSup) (inner_le_boxPenalty hVar hNegMem hxStar)⟩
  · have hNegMem := mem_reducedCostCone_iff_neg_mem_dualBoundCone.mp hrCone
    have hle : ⟪-rStar, x⟫_ℝ ≤ ⟪-rStar, xStar⟫_ℝ := hComp ▸ inner_le_boxPenalty hVar hNegMem hx
    rw [inner_neg_left, inner_neg_left] at hle; rw [inner_sub_right]; linarith

/-- **Saddle-Point ↔ KKT Equivalence** (`arXiv:2602.23967v1`, Section 4.1, Eqs. (11a)–(11c)):
for positive semidefinite `Q` and extended boxes `(lv, uv)` and `(lc, uc)`, `(xStar, yStar)` is a
minimax saddle point if and only if it satisfies `IsTwoSidedQPKKT`. -/
theorem isQPSaddlePoint_iff_isTwoSidedQPKKT {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ} {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc)
    (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m) :
    IsQPSaddlePoint Q c A lv uv lc uc xStar yStar ↔
      IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar := by
  refine ⟨fun hSP ↦ ?_, fun hKKT ↦
    isQPSaddlePoint_of_wolfeDualObj_eq hQ c A hVar hCon
      hKKT.primalFeasible hKKT.wolfeDualFeasible hKKT.twoSidedQPObj_eq_wolfeDualObj⟩
  obtain ⟨hPriOpt, hLagEq⟩ := isTwoSidedQPPrimalOpt_of_isQPSaddlePoint hCon hSP
  have hAx := hPriOpt.feasible.mulVec_mem_conBox
  have hyComp : boxPenalty yStar lc uc = ⟪yStar, eucMulVec A xStar⟫_ℝ := by
    rw [qpSaddleLagrangian_def] at hLagEq; linarith
  have hVI := (qpSaddleLagrangian_min_iff_isVariationalInequalitySol hQ c A lv uv lc uc
    xStar yStar).mp ⟨hSP.primal_mem, fun x hx ↦ hSP.primal_min_le hx⟩
  obtain ⟨_, hrCone, hrComp⟩ :=
    (isVariationalInequalitySol_reducedCost_iff Q c A hVar xStar yStar).mp hVI
  exact ⟨hSP.primal_mem, hSP.dual_mem, hAx, hrCone,
    (qpDualityGapExpr_eq_zero_iff hVar hCon hSP.primal_mem hSP.dual_mem hAx hrCone).mpr
      ⟨hrComp, hyComp⟩⟩

/-- **KKT Sufficiency and Zero Duality Gap**: any KKT pair `(xStar, yStar)` simultaneously solves
the primal two-sided convex QP and the restricted Wolfe dual with equal objective values. -/
theorem isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_isTwoSidedQPKKT {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc)
    {xStar : EuclideanSpace ℝ n} {yStar : EuclideanSpace ℝ m}
    (hKKT : IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar) :
    IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar ∧
      IsWolfeDualOpt Q c A lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar) ∧
      twoSidedQPObj Q c xStar =
        wolfeDualObj Q lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar) := by
  have hEq := hKKT.twoSidedQPObj_eq_wolfeDualObj
  obtain ⟨hPri, hDual⟩ := isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_eq hQ c A hVar hCon
    hKKT.primalFeasible hKKT.wolfeDualFeasible hEq
  exact ⟨hPri, hDual, hEq⟩

/-- **Polyhedral KKT Necessity**: for positive semidefinite `Q` and extended boxes `(lv, uv)` and
`(lc, uc)`, every primal optimal solution `xStar` admits a dual multiplier `yStar` satisfying
`IsTwoSidedQPKKT` (with no Slater interiority requirement). -/
theorem exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ} {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {xStar : EuclideanSpace ℝ n}
    (hOpt : IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar) :
    ∃ yStar : EuclideanSpace ℝ m, IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar := by
  classical
  obtain ⟨hxFeas, hVI⟩ := (isTwoSidedQPPrimalOpt_iff_inner_nonneg hQ c A lv uv lc uc xStar).mp hOpt
  set M := twoSidedPolyMatrix A lv uv lc uc; set rhs := twoSidedPolyRHS lv uv lc uc
  have hpStar := (mulVec_twoSidedPolyMatrix_le_iff A hVar hCon xStar.ofLp).mpr hxFeas
  let g : n → ℝ := (-(eucMulVec Q xStar + c)).ofLp
  have hValid : ∀ p : n → ℝ, M *ᵥ p ≤ rhs → g ⬝ᵥ p ≤ g ⬝ᵥ xStar.ofLp := fun p hp ↦ by
    have h := hVI (WithLp.toLp 2 p) ((mulVec_twoSidedPolyMatrix_le_iff A hVar hCon p).mp hp)
    rw [inner_sub_right, inner_eq_dotProduct_ofLp_kkt, inner_eq_dotProduct_ofLp_kkt] at h
    change (-((eucMulVec Q xStar + c).ofLp)) ⬝ᵥ p ≤ (-((eucMulVec Q xStar + c).ofLp)) ⬝ᵥ xStar.ofLp
    rw [neg_dotProduct, neg_dotProduct]; linarith
  obtain ⟨w, hw, hMw, hwrhs⟩ :=
    (M.farkas_affine ⟨xStar.ofLp, hpStar⟩ g (g ⬝ᵥ xStar.ofLp)).mp hValid
  let wLv : n → ℝ := fun j ↦ if h : lv j ≠ ⊥ then w (Sum.inl ⟨j, h⟩) else 0
  let wUv : n → ℝ := fun j ↦ if h : uv j ≠ ⊤ then w (Sum.inr (Sum.inl ⟨j, h⟩)) else 0
  let wLc : m → ℝ := fun i ↦ if h : lc i ≠ ⊥ then w (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))) else 0
  let wUc : m → ℝ := fun i ↦ if h : uc i ≠ ⊤ then w (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))) else 0
  have hwLv_nn (j : n) : 0 ≤ wLv j := by
    dsimp only [wLv]; split_ifs with h
    · exact hw _
    · exact le_rfl
  have hwUv_nn (j : n) : 0 ≤ wUv j := by
    dsimp only [wUv]; split_ifs with h
    · exact hw _
    · exact le_rfl
  have hwLc_nn (i : m) : 0 ≤ wLc i := by
    dsimp only [wLc]; split_ifs with h
    · exact hw _
    · exact le_rfl
  have hwUc_nn (i : m) : 0 ≤ wUc i := by
    dsimp only [wUc]; split_ifs with h
    · exact hw _
    · exact le_rfl
  let yStar : EuclideanSpace ℝ m := WithLp.toLp 2 (wUc - wLc)
  have hyCone : yStar ∈ dualBoundCone lc uc :=
    mem_dualBoundCone_iff.mpr fun i ↦ mem_scalarDualBoundCone_iff.mpr
      ⟨fun ht ↦ by
        have hu0 : wUc i = 0 := by simp [wUc, ht]
        change wUc i - wLc i ≤ 0; linarith [hwLc_nn i, hu0],
       fun hb ↦ by
        have hl0 : wLc i = 0 := by simp [wLc, hb]
        change 0 ≤ wUc i - wLc i; linarith [hwUc_nn i, hl0]⟩
  have hrEq (j : n) : qpReducedCost Q c A xStar yStar j = wLv j - wUv j := by
    have hj := congrFun hMw j
    simp only [M, twoSidedPolyMatrix, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type,
      of_apply] at hj
    have hgj : g j = -((Q *ᵥ xStar.ofLp) j + c j) := by simp [g]
    have hS1 : (∑ x : {j' : n // lv j' ≠ ⊥}, (if j = x.1 then (-1 : ℝ) else 0) * w (Sum.inl x)) =
        -wLv j := by
      rw [sum_subtype_eq_sum_dite, Finset.sum_eq_single j]
      · dsimp only [wLv]; by_cases h : lv j ≠ ⊥ <;> simp [h]
      · intro j' _ hne; by_cases h : lv j' ≠ ⊥ <;> simp [h, hne.symm]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    have hS2 : (∑ x : {j' : n // uv j' ≠ ⊤},
        (if j = x.1 then (1 : ℝ) else 0) * w (Sum.inr (Sum.inl x))) = wUv j := by
      rw [sum_subtype_eq_sum_dite, Finset.sum_eq_single j]
      · dsimp only [wUv]; by_cases h : uv j ≠ ⊤ <;> simp [h]
      · intro j' _ hne; by_cases h : uv j' ≠ ⊤ <;> simp [h, hne.symm]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    have hS3 : (∑ x : {i : m // lc i ≠ ⊥}, -A x.1 j * w (Sum.inr (Sum.inr (Sum.inl x)))) =
        -(Aᵀ *ᵥ wLc) j := by
      rw [sum_subtype_eq_sum_dite, show (∑ i : m, if h : lc i ≠ ⊥ then
          -A i j * w (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))) else 0) = ∑ i : m, -(A i j * wLc i) from
        Finset.sum_congr rfl fun i _ ↦ by dsimp [wLc]; split_ifs <;> ring, Finset.sum_neg_distrib]
      rfl
    have hS4 : (∑ x : {i : m // uc i ≠ ⊤}, A x.1 j * w (Sum.inr (Sum.inr (Sum.inr x)))) =
        (Aᵀ *ᵥ wUc) j := by
      rw [sum_subtype_eq_sum_dite]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [wUc]; split_ifs <;> ring
    have hAT : (Aᵀ *ᵥ yStar.ofLp) j = (Aᵀ *ᵥ wUc) j - (Aᵀ *ᵥ wLc) j := by
      change (Aᵀ *ᵥ (wUc - wLc)) j = _; rw [mulVec_sub]; rfl
    rw [hgj, hS1, hS2, hS3, hS4] at hj; rw [qpReducedCost_apply, hAT]; linarith
  have hrCone : qpReducedCost Q c A xStar yStar ∈ reducedCostCone lv uv :=
    mem_reducedCostCone_iff.mpr fun j ↦ by
      rw [mem_scalarReducedCostCone_iff, hrEq j]
      refine ⟨fun ht ↦ ?_, fun hb ↦ ?_⟩
      · have hu0 : wUv j = 0 := by simp [wUv, ht]
        linarith [hwLv_nn j, hu0]
      · have hl0 : wLv j = 0 := by simp [wLv, hb]
        linarith [hwUv_nn j, hl0]
  have hRhsEq : w ⬝ᵥ rhs = (∑ j : n, ((uv j).toReal * wUv j - (lv j).toReal * wLv j)) +
      (∑ i : m, ((uc i).toReal * wUc i - (lc i).toReal * wLc i)) := by
    simp only [rhs, twoSidedPolyRHS, dotProduct, Fintype.sum_sum_type, sum_subtype_eq_sum_dite]
    have hR1 : (∑ j : n, if h : lv j ≠ ⊥ then w (Sum.inl ⟨j, h⟩) * -(lv j).toReal else 0) =
        ∑ j : n, -(lv j).toReal * wLv j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [wLv]; split_ifs <;> ring
    have hR2 : (∑ j : n, if h : uv j ≠ ⊤ then w (Sum.inr (Sum.inl ⟨j, h⟩)) * (uv j).toReal else 0) =
        ∑ j : n, (uv j).toReal * wUv j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [wUv]; split_ifs <;> ring
    have hR3 : (∑ i : m, if h : lc i ≠ ⊥ then
        w (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))) * -(lc i).toReal else 0) =
        ∑ i : m, -(lc i).toReal * wLc i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [wLc]; split_ifs <;> ring
    have hR4 : (∑ i : m, if h : uc i ≠ ⊤ then
        w (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))) * (uc i).toReal else 0) =
        ∑ i : m, (uc i).toReal * wUc i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [wUc]; split_ifs <;> ring
    rw [hR1, hR2, hR3, hR4, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hPenR : boxPenalty (-qpReducedCost Q c A xStar yStar) lv uv ≤
      ∑ j : n, ((uv j).toReal * wUv j - (lv j).toReal * wLv j) := by
    rw [boxPenalty_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (-qpReducedCost Q c A xStar yStar) j = wUv j - wLv j by
      rw [PiLp.neg_apply, hrEq j]; ring]
    have hVj := BoxProjection.isExtendedBox_iff.mp hVar j
    exact scalarPenalty_le_sub_mul hVj.1 hVj.2.1 hVj.2.2 (hwLv_nn j) (hwUv_nn j)
      (fun hb ↦ by simp [wLv, hb]) (fun ht ↦ by simp [wUv, ht])
  have hPenY : boxPenalty yStar lc uc ≤
      ∑ i : m, ((uc i).toReal * wUc i - (lc i).toReal * wLc i) := by
    rw [boxPenalty_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hCi := BoxProjection.isExtendedBox_iff.mp hCon i
    exact scalarPenalty_le_sub_mul hCi.1 hCi.2.1 hCi.2.2 (hwLc_nn i) (hwUc_nn i)
      (fun hb ↦ by simp [wLc, hb]) (fun ht ↦ by simp [wUc, ht])
  have hgDot : g ⬝ᵥ xStar.ofLp = -⟪xStar, eucMulVec Q xStar⟫_ℝ - ⟪c, xStar⟫_ℝ := by
    rw [← inner_eq_dotProduct_ofLp_kkt (WithLp.toLp 2 g) xStar,
      show WithLp.toLp 2 g = -(eucMulVec Q xStar + c) from rfl,
      inner_neg_left, inner_add_left, real_inner_comm (eucMulVec Q xStar) xStar]; ring
  have hGapLe : qpDualityGapExpr Q c A lv uv lc uc xStar yStar ≤ 0 := by
    rw [qpDualityGapExpr_def]; linarith [hwrhs, hRhsEq, hgDot, hPenR, hPenY]
  have hxFeas' := mem_twoSidedQPFeasibleSet_iff.mp hxFeas
  exact ⟨yStar, hxFeas'.mem_varBox, hyCone, hxFeas'.mulVec_mem_conBox, hrCone,
    le_antisymm hGapLe (qpDualityGapExpr_nonneg hVar hCon hxFeas'.mem_varBox hyCone
      hxFeas'.mulVec_mem_conBox hrCone)⟩

/-- Exact primal optimality characterization via existence of a KKT multiplier `yStar`. -/
theorem isTwoSidedQPPrimalOpt_iff_exists_isTwoSidedQPKKT {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ} {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) (xStar : EuclideanSpace ℝ n) :
    IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar ↔
      ∃ yStar : EuclideanSpace ℝ m, IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar :=
  ⟨exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt hQ hVar hCon,
    fun ⟨_, hKKT⟩ ↦
      (isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_isTwoSidedQPKKT hQ hVar hCon hKKT).1⟩

/-- **Frank–Wolfe KKT and Saddle-Point Attainment**: if `Q` is positive semidefinite and
`twoSidedQPObj Q c` is bounded below on a nonempty `twoSidedQPFeasibleSet A lv uv lc uc`, then
there exists a KKT / saddle-point pair `(xStar, yStar)` achieving both the primal minimum and
restricted Wolfe dual maximum with zero duality gap. -/
theorem exists_isTwoSidedQPKKT_of_bddBelow {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc)
    (hFeas : (twoSidedQPFeasibleSet A lv uv lc uc).Nonempty)
    (hBdd : BddBelow (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc)) :
    ∃ (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m),
      IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar ∧
        IsQPSaddlePoint Q c A lv uv lc uc xStar yStar ∧
        IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar ∧
        IsWolfeDualOpt Q c A lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar) ∧
        twoSidedQPObj Q c xStar =
          wolfeDualObj Q lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar) := by
  obtain ⟨xStar, hPriOpt⟩ := exists_isTwoSidedQPPrimalOpt_of_bddBelow Q c A lv uv lc uc hFeas hBdd
  obtain ⟨yStar, hKKT⟩ := exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt hQ hVar hCon hPriOpt
  obtain ⟨_, hDualOpt, hEq⟩ :=
    isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_isTwoSidedQPKKT hQ hVar hCon hKKT
  exact ⟨xStar, yStar, hKKT, (isQPSaddlePoint_iff_isTwoSidedQPKKT hQ hVar hCon xStar yStar).mpr
    hKKT, hPriOpt, hDualOpt, hEq⟩

/-- **Strong Duality Optimal-Value Equality**: when `Q` is positive semidefinite and the primal
objective is bounded below on a nonempty feasible set, the primal infimum equals the restricted
Wolfe dual supremum (and both extrema are attained). -/
theorem sInf_twoSidedQPObj_eq_sSup_wolfeDualObj {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc)
    (hFeas : (twoSidedQPFeasibleSet A lv uv lc uc).Nonempty)
    (hBdd : BddBelow (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc)) :
    sInf (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc) =
      sSup {v : ℝ | ∃ x y r, IsWolfeDualFeasible Q c A lv uv lc uc x y r ∧
        wolfeDualObj Q lv uv lc uc x y r = v} := by
  obtain ⟨xStar, yStar, _, _, hPriOpt, hDualOpt, hEq⟩ :=
    exists_isTwoSidedQPKKT_of_bddBelow hQ c A hVar hCon hFeas hBdd
  have hLeast : IsLeast (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc)
      (twoSidedQPObj Q c xStar) :=
    ⟨⟨xStar, mem_twoSidedQPFeasibleSet_iff.mpr hPriOpt.feasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩
         exact hPriOpt.le_of_feasible (mem_twoSidedQPFeasibleSet_iff.mp hx')⟩
  have hGreatest : IsGreatest {v : ℝ | ∃ x y r, IsWolfeDualFeasible Q c A lv uv lc uc x y r ∧
      wolfeDualObj Q lv uv lc uc x y r = v}
      (wolfeDualObj Q lv uv lc uc xStar yStar (qpReducedCost Q c A xStar yStar)) :=
    ⟨⟨xStar, yStar, qpReducedCost Q c A xStar yStar, hDualOpt.feasible, rfl⟩,
      by rintro _ ⟨x', y', r', h', rfl⟩; exact hDualOpt.ge_of_feasible h'⟩
  rw [hLeast.csInf_eq, hGreatest.csSup_eq, hEq]

end SaddleEquivAndStrongDuality

/-! ### 3. Natural Proximal-Gradient Residual -/

section NaturalResidual
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Natural proximal-gradient stationarity residual (`arXiv:2602.23967v1`, Section 4.1, lines
15–16): `x - proj_{𝒳}(x - α • (Q x + c + Aᵀ y))` for step size `α`. -/
noncomputable def qpNaturalResidual (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (α : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  x - BoxProjection.extendedEuclideanBoxProj lv uv (x - α • qpReducedCost Q c A x y)
/-- Definitional unfolding of `qpNaturalResidual`. -/
theorem qpNaturalResidual_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (α : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpNaturalResidual Q c A lv uv α x y =
      x - BoxProjection.extendedEuclideanBoxProj lv uv (x - α • qpReducedCost Q c A x y) := by rfl
@[simp, grind =] theorem qpNaturalResidual_apply (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (α : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (j : n) :
    qpNaturalResidual Q c A lv uv α x y j =
      x j - BoxProjection.extendedScalarBoxProj (lv j) (uv j)
        (x j - α * qpReducedCost Q c A x y j) := by rfl
@[simp] theorem qpNaturalResidual_zero_step (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpNaturalResidual Q c A lv uv 0 x y = x - BoxProjection.extendedEuclideanBoxProj lv uv x := by
  simp [qpNaturalResidual_def]

/-- Vanishing of `qpNaturalResidual` at step size `0 < α` is equivalent to solving the
Stampacchia variational inequality for `z ↦ qpReducedCost Q c A z y` on `extendedBox lv uv`. -/
theorem qpNaturalResidual_eq_zero_iff_isVariationalInequalitySol
    (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpNaturalResidual Q c A lv uv α x y = 0 ↔
      GameTheory.IsVariationalInequalitySol (BoxProjection.extendedBox lv uv)
        (fun z ↦ qpReducedCost Q c A z y) x := by
  rw [qpNaturalResidual_def, sub_eq_zero, GameTheory.isVariationalInequalitySol_iff]
  set r := qpReducedCost Q c A x y
  set p := BoxProjection.extendedEuclideanBoxProj lv uv (x - α • r)
  have hpVI := BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj hVar (x - α • r)
  refine ⟨fun hxp ↦ ⟨hxp.symm ▸ hpVI.mem, fun z hz ↦ ?_⟩, fun ⟨hx, hvi⟩ ↦ ?_⟩
  · have h : 0 ≤ ⟪p - (x - α • r), z - p⟫_ℝ := hpVI.inner_nonneg hz
    rw [← hxp, show x - (x - α • r) = α • r by abel, real_inner_smul_left] at h
    exact (mul_nonneg_iff_of_pos_left hα).mp h
  · have h1 : 0 ≤ ⟪p - (x - α • r), x - p⟫_ℝ := hpVI.inner_nonneg hx
    have h2 : 0 ≤ ⟪α • r, p - x⟫_ℝ := by
      rw [real_inner_smul_left]; exact mul_nonneg hα.le (hvi p hpVI.mem)
    have hsum : ⟪p - (x - α • r), x - p⟫_ℝ + ⟪α • r, p - x⟫_ℝ = -‖p - x‖ ^ 2 := by
      calc ⟪p - (x - α • r), x - p⟫_ℝ + ⟪α • r, p - x⟫_ℝ
          = -⟪p - (x - α • r), p - x⟫_ℝ + ⟪α • r, p - x⟫_ℝ := by
            rw [show x - p = -(p - x) by abel, inner_neg_right]
        _ = ⟪α • r - (p - (x - α • r)), p - x⟫_ℝ := by
            rw [neg_add_eq_sub, ← inner_sub_left]
        _ = ⟪-(p - x), p - x⟫_ℝ := by rw [show α • r - (p - (x - α • r)) = -(p - x) by abel]
        _ = -‖p - x‖ ^ 2 := by rw [inner_neg_left, real_inner_self_eq_norm_sq]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _))))).symm

/-- Vanishing of `qpNaturalResidual` at step size `0 < α` characterizes primal variable-box
membership and first-order stationarity `0 ≤ ⟪qpReducedCost Q c A x y, z - x⟫_ℝ` on `𝒳`. -/
theorem qpNaturalResidual_eq_zero_iff
    (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpNaturalResidual Q c A lv uv α x y = 0 ↔
      x ∈ BoxProjection.extendedBox lv uv ∧
        ∀ z ∈ BoxProjection.extendedBox lv uv, 0 ≤ ⟪qpReducedCost Q c A x y, z - x⟫_ℝ := by
  rw [qpNaturalResidual_eq_zero_iff_isVariationalInequalitySol Q c A hVar hα x y,
    GameTheory.isVariationalInequalitySol_iff]

/-- Full KKT characterization via the natural proximal-gradient residual (`0 < α`). -/
theorem isTwoSidedQPKKT_iff_qpNaturalResidual_eq_zero
    (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc)
    {α : ℝ} (hα : 0 < α) (xStar : EuclideanSpace ℝ n) (yStar : EuclideanSpace ℝ m) :
    IsTwoSidedQPKKT Q c A lv uv lc uc xStar yStar ↔
      qpNaturalResidual Q c A lv uv α xStar yStar = 0 ∧ yStar ∈ dualBoundCone lc uc ∧
        eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc ∧
        boxPenalty yStar lc uc = ⟪yStar, eucMulVec A xStar⟫_ℝ := by
  rw [qpNaturalResidual_eq_zero_iff_isVariationalInequalitySol Q c A hVar hα xStar yStar,
    isVariationalInequalitySol_reducedCost_iff Q c A hVar xStar yStar, isTwoSidedQPKKT_iff]
  refine ⟨fun ⟨hx, hy, hAx, hr, hGap⟩ ↦ ?_, fun ⟨⟨hx, hr, hrComp⟩, hy, hAx, hyComp⟩ ↦ ?_⟩
  · obtain ⟨hrComp, hyComp⟩ := (qpDualityGapExpr_eq_zero_iff hVar hCon hx hy hAx hr).mp hGap
    exact ⟨⟨hx, hr, hrComp⟩, hy, hAx, hyComp⟩
  · exact ⟨hx, hy, hAx, hr,
      (qpDualityGapExpr_eq_zero_iff hVar hCon hx hy hAx hr).mpr ⟨hrComp, hyComp⟩⟩

end NaturalResidual

end Papers.arxiv_2602_23967
