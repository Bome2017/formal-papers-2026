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

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import Papers.arxiv_2602_23967.WolfeDual

/-!
# Primal–Dual Hybrid Gradient (PDHG) Iteration Scheme for Convex QP

Primal proximal quadratic subproblem, closed-form coordinatewise projection for diagonal
Hessians, over-relaxation extrapolation, Moreau proximal dual ascent, Chambolle–Pock metric
preconditioner positivity, and metric firm nonexpansiveness of the single-step PDHG operator
from Sections 2.1–2.2 of Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, and Yinyu Ye,
*PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP* (`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.pdhgPrimalSubObj`,
  `Papers.arxiv_2602_23967.strictConvexOn_pdhgPrimalSubObj`,
  `Papers.arxiv_2602_23967.pdhgPrimalSubObj_coercive_le`,
  `Papers.arxiv_2602_23967.isCompact_pdhgPrimalSubObj_sublevel`,
  `Papers.arxiv_2602_23967.existsUnique_pdhgPrimalStep`,
  `Papers.arxiv_2602_23967.pdhgPrimalStep`,
  `Papers.arxiv_2602_23967.pdhgPrimalStep_mem`,
  `Papers.arxiv_2602_23967.isMinOn_pdhgPrimalStep`,
  `Papers.arxiv_2602_23967.eq_pdhgPrimalStep_of_isMinOn`,
  `Papers.arxiv_2602_23967.eq_pdhgPrimalStep_iff_vi`,
  `Papers.arxiv_2602_23967.pdhgPrimalStep_diagonal`.
- `Papers.arxiv_2602_23967.pdhgExtrapolate`,
  `Papers.arxiv_2602_23967.pdhgExtrapolate_eq_reflectedOp`,
  `Papers.arxiv_2602_23967.pdhgDualStep`,
  `Papers.arxiv_2602_23967.pdhgDualStep_mem_dualBoundCone`,
  `Papers.arxiv_2602_23967.pdhgDualProxObj`,
  `Papers.arxiv_2602_23967.pdhgDualStep_vi`,
  `Papers.arxiv_2602_23967.isMaxOn_pdhgDualProxObj_pdhgDualStep`,
  `Papers.arxiv_2602_23967.eq_pdhgDualStep_of_isMaxOn`,
  `Papers.arxiv_2602_23967.eq_pdhgDualStep_iff_vi`,
  `Papers.arxiv_2602_23967.PDHGSpace`, `Papers.arxiv_2602_23967.pdhgStep`,
  `Papers.arxiv_2602_23967.isFixedPt_pdhgStep_iff_isQPSaddlePoint`,
  `Papers.arxiv_2602_23967.chambollePockCLM`,
  `Papers.arxiv_2602_23967.isPositive_chambollePockCLM`,
  `Papers.arxiv_2602_23967.inner_pdhgStep_chambollePockCLM_le`,
  `Papers.arxiv_2602_23967.isMetricFirmlyNonexpansive_pdhgStep`.

## Source correspondence

Anchored to `text/algo.tex` (`arXiv:2602.23967v1`, Section 2):

- Eqs. (4a)–(4c) and Section 2.2 (lines 51–61, 97–105):
  `pdhgPrimalSubObj`, `strictConvexOn_pdhgPrimalSubObj`, `existsUnique_pdhgPrimalStep`,
  `pdhgPrimalStep`, `eq_pdhgPrimalStep_iff_vi`, `pdhgPrimalStep_diagonal`, `pdhgExtrapolate`,
  `pdhgDualStep`, `pdhgDualStep_mem_dualBoundCone`, `pdhgDualProxObj`,
  `isMaxOn_pdhgDualProxObj_pdhgDualStep`, `eq_pdhgDualStep_of_isMaxOn`, `pdhgDualStep_vi`,
  `PDHGSpace`, `pdhgStep`, `isFixedPt_pdhgStep_iff_isQPSaddlePoint`, `chambollePockCLM`,
  `isPositive_chambollePockCLM`, `isMetricFirmlyNonexpansive_pdhgStep`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

private lemma isSymm_of_posSemidef_pdhg {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  rw [IsSymm]; simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian

private lemma norm_combo_sub_sq_eq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, eq_sub_of_add_eq hab]; ring

private lemma inner_nonneg_of_ray_quad {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hconv : Convex ℝ K) {x₀ x g : E} (hx₀ : x₀ ∈ K)
    (hx : x ∈ K) {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → x₀ + t • (x - x₀) ∈ K →
      0 ≤ t * ⟪g, x - x₀⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * M) : 0 ≤ ⟪g, x - x₀⟫_ℝ := by
  by_contra hlt; push Not at hlt
  set δ := -⟪g, x - x₀⟫_ℝ; have hδ : 0 < δ := neg_pos.mpr hlt; have hM1 : 0 < M + 1 := by linarith
  set t := min 1 (δ / (M + 1)); have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ hM1)
  have htM : t * M ≤ δ := (mul_le_mul (min_le_right _ _) (by linarith) hM (div_pos hδ hM1).le)
    |>.trans_eq (div_mul_cancel₀ δ hM1.ne')
  have hxt : x₀ + t • (x - x₀) ∈ K := by
    have heq : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by module
    exact heq ▸ hconv hx₀ hx (sub_nonneg.mpr (min_le_left _ _)) ht0.le (sub_add_cancel 1 t)
  have hle := hstep t ht0 (min_le_left _ _) hxt
  nlinarith [mul_neg_of_pos_of_neg ht0 (by linarith : -δ + (1 / 2 : ℝ) * (t * M) < 0)]

/-! ### 1. Primal Subproblem and Diagonal Hessian Closed-Form -/

section PrimalSubproblem
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Strictly convex proximal objective `(1/2) ⟪x, Q x⟫ + ⟪c, x⟫ + ⟪x, Aᵀ yk⟫ + (1/(2τ)) ‖x - xk‖²`.
-/
noncomputable def pdhgPrimalSubObj (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (τ : ℝ) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ + ⟪x, eucMulVec Aᵀ yk⟫_ℝ +
    (1 / (2 * τ)) * ‖x - xk‖ ^ 2
theorem pdhgPrimalSubObj_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (τ : ℝ) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    pdhgPrimalSubObj Q c A τ xk yk x = (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ +
      ⟪x, eucMulVec Aᵀ yk⟫_ℝ + (1 / (2 * τ)) * ‖x - xk‖ ^ 2 := by rfl
/-- Decomposition of `pdhgPrimalSubObj` into a shifted `twoSidedQPObj` plus proximal penalty. -/
theorem pdhgPrimalSubObj_eq_twoSidedQPObj_add (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (τ : ℝ) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : pdhgPrimalSubObj Q c A τ xk yk x =
      twoSidedQPObj Q (c + eucMulVec Aᵀ yk) x + (1 / (2 * τ)) * ‖x - xk‖ ^ 2 := by
  rw [pdhgPrimalSubObj_def, twoSidedQPObj_def, inner_add_left, real_inner_comm (eucMulVec Aᵀ yk) x]
  ring
/-- Global continuity of `pdhgPrimalSubObj Q c A τ xk yk`. -/
theorem continuous_pdhgPrimalSubObj (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (τ : ℝ) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    Continuous (pdhgPrimalSubObj Q c A τ xk yk) := by
  rw [funext (pdhgPrimalSubObj_eq_twoSidedQPObj_add Q c A τ xk yk)]
  exact (continuous_twoSidedQPObj Q _).add
    (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))
/-- Second-order Taylor difference formula for `pdhgPrimalSubObj` when `Q` is symmetric (`τ ≠ 0`).
-/
theorem pdhgPrimalSubObj_sub_eq_of_isSymm {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {τ : ℝ} (hτ : τ ≠ 0) (xk : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) (x₀ x : EuclideanSpace ℝ n) :
    pdhgPrimalSubObj Q c A τ xk yk x - pdhgPrimalSubObj Q c A τ xk yk x₀ =
      ⟪eucMulVec Q x₀ + c + eucMulVec Aᵀ yk + τ⁻¹ • (x₀ - xk), x - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - x₀, eucMulVec Q (x - x₀)⟫_ℝ + (1 / (2 * τ)) * ‖x - x₀‖ ^ 2 := by
  rw [pdhgPrimalSubObj_eq_twoSidedQPObj_add, pdhgPrimalSubObj_eq_twoSidedQPObj_add]
  have hqp := twoSidedQPObj_sub_eq_of_isSymm hQ (c + eucMulVec Aᵀ yk) x₀ x
  have hnorm : ‖x - xk‖ ^ 2 - ‖x₀ - xk‖ ^ 2 = 2 * ⟪x₀ - xk, x - x₀⟫_ℝ + ‖x - x₀‖ ^ 2 := by
    rw [show x - xk = (x₀ - xk) + (x - x₀) by abel, norm_add_sq_real]; ring
  have hprox : (1 / (2 * τ)) * ‖x - xk‖ ^ 2 - (1 / (2 * τ)) * ‖x₀ - xk‖ ^ 2 =
      ⟪τ⁻¹ • (x₀ - xk), x - x₀⟫_ℝ + (1 / (2 * τ)) * ‖x - x₀‖ ^ 2 := by
    rw [← mul_sub, hnorm, real_inner_smul_left]; field_simp [hτ]
  rw [show eucMulVec Q x₀ + c + eucMulVec Aᵀ yk + τ⁻¹ • (x₀ - xk) =
      (eucMulVec Q x₀ + (c + eucMulVec Aᵀ yk)) + τ⁻¹ • (x₀ - xk) by abel, inner_add_left]; linarith
/-- Global strict convexity of `pdhgPrimalSubObj Q c A τ xk yk` for PSD `Q` and `0 < τ`. -/
theorem strictConvexOn_pdhgPrimalSubObj {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {τ : ℝ} (hτ : 0 < τ) (xk : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) : StrictConvexOn ℝ univ (pdhgPrimalSubObj Q c A τ xk yk) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hqp := (convexOn_twoSidedQPObj hQ (c + eucMulVec Aᵀ yk)).2 (mem_univ x) (mem_univ y)
    ha.le hb.le hab; simp only [smul_eq_mul] at hqp ⊢
  have hcomb : (a • x + b • y) - xk = a • (x - xk) + b • (y - xk) := by
    rw [smul_sub, smul_sub, show a • x - a • xk + (b • y - b • xk) =
      (a • x + b • y) - (a + b) • xk by rw [add_smul]; abel, hab, one_smul]
  have hnorm_id := norm_combo_sub_sq_eq (x - xk) (y - xk) ha.le hb.le hab
  rw [show (x - xk) - (y - xk) = x - y by abel] at hnorm_id
  have hpos : 0 < (1 / (2 * τ)) * (a * b * ‖x - y‖ ^ 2) :=
    mul_pos (by positivity) (mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)))
  have hprox : (1 / (2 * τ)) * ‖a • (x - xk) + b • (y - xk)‖ ^ 2 <
      a * ((1 / (2 * τ)) * ‖x - xk‖ ^ 2) + b * ((1 / (2 * τ)) * ‖y - xk‖ ^ 2) := by
    linarith [congrArg ((1 / (2 * τ)) * ·) hnorm_id]
  rw [pdhgPrimalSubObj_eq_twoSidedQPObj_add, pdhgPrimalSubObj_eq_twoSidedQPObj_add,
    pdhgPrimalSubObj_eq_twoSidedQPObj_add, hcomb]; linarith
/-- Quadratic coercivity lower bound for `pdhgPrimalSubObj` around `xk` under PSD `Q` and `0 < τ`.
-/
theorem pdhgPrimalSubObj_coercive_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {τ : ℝ} (hτ : 0 < τ) (xk : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    pdhgPrimalSubObj Q c A τ xk yk xk - τ * ‖qpReducedCost Q c A xk yk‖ ^ 2 +
      (1 / (4 * τ)) * ‖x - xk‖ ^ 2 ≤ pdhgPrimalSubObj Q c A τ xk yk x := by
  have hdiff :=
    pdhgPrimalSubObj_sub_eq_of_isSymm (isSymm_of_posSemidef_pdhg hQ) c A hτ.ne' xk yk xk x
  rw [sub_self, smul_zero, add_zero, ← qpReducedCost_def] at hdiff
  have hcs : -‖qpReducedCost Q c A xk yk‖ * ‖x - xk‖ ≤ ⟪qpReducedCost Q c A xk yk, x - xk⟫_ℝ := by
    linarith [neg_le_of_abs_le (abs_real_inner_le_norm (qpReducedCost Q c A xk yk) (x - xk))]
  have hpsd : 0 ≤ (1 / 2 : ℝ) * ⟪x - xk, eucMulVec Q (x - xk)⟫_ℝ :=
    mul_nonneg (by positivity) (inner_eucMulVec_self_nonneg hQ (x - xk))
  set r := ‖x - xk‖; set B := ‖qpReducedCost Q c A xk yk‖
  have hsq : 0 ≤ (r - 2 * τ * B) ^ 2 / (4 * τ) := div_nonneg (sq_nonneg _) (by positivity)
  have halg : (1 / (2 * τ)) * r ^ 2 - B * r - ((1 / (4 * τ)) * r ^ 2 - τ * B ^ 2) =
      (r - 2 * τ * B) ^ 2 / (4 * τ) := by field_simp [hτ.ne']; ring
  linarith
/-- Compactness of sublevel sets of `pdhgPrimalSubObj` on `extendedBox lv uv` for PSD `Q`, `0 < τ`.
-/
theorem isCompact_pdhgPrimalSubObj_sublevel {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lv uv : n → EReal) {τ : ℝ} (hτ : 0 < τ)
    (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (α : ℝ) :
    IsCompact {x ∈ BoxProjection.extendedBox lv uv | pdhgPrimalSubObj Q c A τ xk yk x ≤ α} := by
  set M := max 0 (4 * τ * (α - pdhgPrimalSubObj Q c A τ xk yk xk +
    τ * ‖qpReducedCost Q c A xk yk‖ ^ 2))
  refine (isCompact_closedBall xk (Real.sqrt M)).of_isClosed_subset
    ((BoxProjection.isClosed_extendedBox lv uv).inter
      (isClosed_le (continuous_pdhgPrimalSubObj Q c A τ xk yk) continuous_const)) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - xk))]
  refine Real.sqrt_le_sqrt (le_trans ?_ (le_max_right 0 _))
  have hcoerc := pdhgPrimalSubObj_coercive_le hQ c A hτ xk yk x
  have hle_α : pdhgPrimalSubObj Q c A τ xk yk x ≤ α := hx.2
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (1 / (4 * τ)) * ‖x - xk‖ ^ 2 ≤ α - pdhgPrimalSubObj Q c A τ xk yk xk +
      τ * ‖qpReducedCost Q c A xk yk‖ ^ 2) (by positivity : (0 : ℝ) ≤ 4 * τ)
  have hsimp : 4 * τ * ((1 / (4 * τ)) * ‖x - xk‖ ^ 2) = ‖x - xk‖ ^ 2 := by field_simp [hτ.ne']
  linarith

private lemma isMinOn_pdhgPrimalSubObj_iff_vi {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lv uv : n → EReal) {τ : ℝ} (hτ : 0 < τ)
    (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (xNext : EuclideanSpace ℝ n) :
    (xNext ∈ BoxProjection.extendedBox lv uv ∧
        IsMinOn (pdhgPrimalSubObj Q c A τ xk yk) (BoxProjection.extendedBox lv uv) xNext) ↔
      (xNext ∈ BoxProjection.extendedBox lv uv ∧ ∀ x ∈ BoxProjection.extendedBox lv uv,
        0 ≤ ⟪eucMulVec Q xNext + c + eucMulVec Aᵀ yk + τ⁻¹ • (xNext - xk), x - xNext⟫_ℝ) := by
  have hSymm := isSymm_of_posSemidef_pdhg hQ
  refine ⟨fun ⟨hxNext, hMin⟩ ↦ ⟨hxNext, fun x hx ↦ ?_⟩,
    fun ⟨hxNext, hvi⟩ ↦ ⟨hxNext, fun x hx ↦ ?_⟩⟩
  · refine inner_nonneg_of_ray_quad (BoxProjection.convex_extendedBox lv uv) hxNext hx
      (M := ⟪x - xNext, eucMulVec Q (x - xNext)⟫_ℝ + τ⁻¹ * ‖x - xNext‖ ^ 2)
      (add_nonneg (inner_eucMulVec_self_nonneg hQ (x - xNext)) (by positivity)) fun t ht0 _ hxt ↦ ?_
    have hle : pdhgPrimalSubObj Q c A τ xk yk xNext ≤
        pdhgPrimalSubObj Q c A τ xk yk (xNext + t • (x - xNext)) := hMin hxt
    have hexp := pdhgPrimalSubObj_sub_eq_of_isSymm hSymm c A hτ.ne' xk yk xNext
      (xNext + t • (x - xNext))
    rw [add_sub_cancel_left, eucMulVec_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hexp
    have hscale : (1 / 2 : ℝ) * (t * (t * ⟪x - xNext, eucMulVec Q (x - xNext)⟫_ℝ)) +
        (1 / (2 * τ)) * (t ^ 2 * ‖x - xNext‖ ^ 2) =
        (1 / 2 : ℝ) * t ^ 2 * (⟪x - xNext, eucMulVec Q (x - xNext)⟫_ℝ + τ⁻¹ * ‖x - xNext‖ ^ 2) :=
      by field_simp [hτ.ne']
    linarith
  · have hexp := pdhgPrimalSubObj_sub_eq_of_isSymm hSymm c A hτ.ne' xk yk xNext x
    have h2 : 0 ≤ (1 / 2 : ℝ) * ⟪x - xNext, eucMulVec Q (x - xNext)⟫_ℝ :=
      mul_nonneg (by positivity) (inner_eucMulVec_self_nonneg hQ (x - xNext))
    have h3 : 0 ≤ (1 / (2 * τ)) * ‖x - xNext‖ ^ 2 := by positivity
    change pdhgPrimalSubObj Q c A τ xk yk xNext ≤ pdhgPrimalSubObj Q c A τ xk yk x
    linarith [hvi x hx]

/-- Existence and uniqueness of the global minimizer of `pdhgPrimalSubObj` on `extendedBox lv uv`.
-/
theorem existsUnique_pdhgPrimalStep {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) : ∃! xNext, xNext ∈ BoxProjection.extendedBox lv uv ∧
      IsMinOn (pdhgPrimalSubObj Q c A τ xk yk) (BoxProjection.extendedBox lv uv) xNext := by
  obtain ⟨x₀, hx₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr hVar
  obtain ⟨xNext, hxNextS, hMinS⟩ := (isCompact_pdhgPrimalSubObj_sublevel hQ c A lv uv hτ xk yk
    (pdhgPrimalSubObj Q c A τ xk yk x₀)).exists_isMinOn ⟨x₀, hx₀, le_rfl⟩
    (continuous_pdhgPrimalSubObj Q c A τ xk yk).continuousOn
  have hMin : IsMinOn (pdhgPrimalSubObj Q c A τ xk yk) (BoxProjection.extendedBox lv uv) xNext :=
    fun x hx ↦ if hxS : pdhgPrimalSubObj Q c A τ xk yk x ≤ pdhgPrimalSubObj Q c A τ xk yk x₀ then
      hMinS ⟨hx, hxS⟩ else hxNextS.2.trans (le_of_not_ge hxS)
  refine ⟨xNext, ⟨hxNextS.1, hMin⟩, fun x' ⟨hx', hMin'⟩ ↦ ?_⟩
  have hvi₁ := (isMinOn_pdhgPrimalSubObj_iff_vi hQ c A lv uv hτ xk yk xNext).mp ⟨hxNextS.1, hMin⟩
  have hexp := pdhgPrimalSubObj_sub_eq_of_isSymm (isSymm_of_posSemidef_pdhg hQ) c A hτ.ne' xk yk
    xNext x'
  have hle1 : pdhgPrimalSubObj Q c A τ xk yk x' ≤ pdhgPrimalSubObj Q c A τ xk yk xNext :=
    hMin' hxNextS.1
  have hpsd : 0 ≤ (1 / 2 : ℝ) * ⟪x' - xNext, eucMulVec Q (x' - xNext)⟫_ℝ :=
    mul_nonneg (by positivity) (inner_eucMulVec_self_nonneg hQ (x' - xNext))
  have hsq_nonpos : (1 / (2 * τ)) * ‖x' - xNext‖ ^ 2 ≤ 0 := by linarith [hvi₁.2 x' hx']
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (by positivity)) (sq_nonneg _))))
/-- PDHG primal update `x^{k+1}`, returning the unique minimizer of `pdhgPrimalSubObj` over
`BoxProjection.extendedBox lv uv` under `Q.PosSemidef`, `0 < τ`, and `IsExtendedBox lv uv`, and `0`
otherwise. -/
noncomputable def pdhgPrimalStep (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (τ : ℝ) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n := by
  classical
  exact if h : Q.PosSemidef ∧ 0 < τ ∧ BoxProjection.IsExtendedBox lv uv then
    (existsUnique_pdhgPrimalStep h.1 c A h.2.1 h.2.2 xk yk).choose else 0
theorem pdhgPrimalStep_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (τ : ℝ) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    pdhgPrimalStep Q c A lv uv τ xk yk = (by classical
      exact if h : Q.PosSemidef ∧ 0 < τ ∧ BoxProjection.IsExtendedBox lv uv then
        (existsUnique_pdhgPrimalStep h.1 c A h.2.1 h.2.2 xk yk).choose else 0) := by rfl
private lemma pdhgPrimalStep_spec {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) : pdhgPrimalStep Q c A lv uv τ xk yk ∈ BoxProjection.extendedBox lv uv
      ∧ IsMinOn (pdhgPrimalSubObj Q c A τ xk yk) (BoxProjection.extendedBox lv uv)
        (pdhgPrimalStep Q c A lv uv τ xk yk) := by
  rw [pdhgPrimalStep_def]; split_ifs with h
  · exact (existsUnique_pdhgPrimalStep h.1 c A h.2.1 h.2.2 xk yk).choose_spec.1
  · exact (h ⟨hQ, hτ, hVar⟩).elim
/-- Membership of `pdhgPrimalStep` in `BoxProjection.extendedBox lv uv`. -/
theorem pdhgPrimalStep_mem {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    pdhgPrimalStep Q c A lv uv τ xk yk ∈ BoxProjection.extendedBox lv uv :=
  (pdhgPrimalStep_spec hQ c A hτ hVar xk yk).1
/-- Global optimality of `pdhgPrimalStep` for `pdhgPrimalSubObj` on `extendedBox lv uv`. -/
theorem isMinOn_pdhgPrimalStep {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    IsMinOn (pdhgPrimalSubObj Q c A τ xk yk) (BoxProjection.extendedBox lv uv)
      (pdhgPrimalStep Q c A lv uv τ xk yk) := (pdhgPrimalStep_spec hQ c A hτ hVar xk yk).2
/-- Uniqueness characterization of `pdhgPrimalStep` from `IsMinOn` on `extendedBox lv uv`. -/
theorem eq_pdhgPrimalStep_of_isMinOn {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) {xk : EuclideanSpace ℝ n} {yk : EuclideanSpace ℝ m}
    {xNext : EuclideanSpace ℝ n} (hxNext : xNext ∈ BoxProjection.extendedBox lv uv)
    (hMin : IsMinOn (pdhgPrimalSubObj Q c A τ xk yk) (BoxProjection.extendedBox lv uv) xNext) :
    xNext = pdhgPrimalStep Q c A lv uv τ xk yk :=
  let ⟨_, _, hu⟩ := existsUnique_pdhgPrimalStep hQ c A hτ hVar xk yk
  (hu xNext ⟨hxNext, hMin⟩).trans (hu _ (pdhgPrimalStep_spec hQ c A hτ hVar xk yk)).symm
/-- First-order Stampacchia variational inequality characterization of `pdhgPrimalStep`. -/
theorem eq_pdhgPrimalStep_iff_vi {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m)
    (xNext : EuclideanSpace ℝ n) : xNext = pdhgPrimalStep Q c A lv uv τ xk yk ↔
      xNext ∈ BoxProjection.extendedBox lv uv ∧ ∀ x ∈ BoxProjection.extendedBox lv uv,
        0 ≤ ⟪eucMulVec Q xNext + c + eucMulVec Aᵀ yk + τ⁻¹ • (xNext - xk), x - xNext⟫_ℝ :=
  ⟨fun h ↦ h ▸ (isMinOn_pdhgPrimalSubObj_iff_vi hQ c A lv uv hτ xk yk _).mp
      (pdhgPrimalStep_spec hQ c A hτ hVar xk yk),
    fun hvi ↦ let ⟨hx, hMin⟩ := (isMinOn_pdhgPrimalSubObj_iff_vi hQ c A lv uv hτ xk yk _).mpr hvi
      eq_pdhgPrimalStep_of_isMinOn hQ c A hτ hVar hx hMin⟩
/-- First-order variational inequality satisfied by `pdhgPrimalStep`. -/
theorem pdhgPrimalStep_vi {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m)
    {x : EuclideanSpace ℝ n} (hx : x ∈ BoxProjection.extendedBox lv uv) :
    0 ≤ ⟪eucMulVec Q (pdhgPrimalStep Q c A lv uv τ xk yk) + c + eucMulVec Aᵀ yk +
      τ⁻¹ • (pdhgPrimalStep Q c A lv uv τ xk yk - xk), x - pdhgPrimalStep Q c A lv uv τ xk yk⟫_ℝ :=
  ((eq_pdhgPrimalStep_iff_vi hQ c A hτ hVar xk yk _).mp rfl).2 x hx

private lemma posSemidef_diagonal_pdhg {n : Type*} [DecidableEq n] {q : n → ℝ} (hq : ∀ j, 0 ≤ q j) :
    (Matrix.diagonal q).PosSemidef :=
  ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose], fun x ↦ by
    simp only [Finsupp.sum, diagonal_apply, star_trivial]; refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ (h hi).elim)]
    simp only [↓reduceIte]; nlinarith [hq i, sq_nonneg (x i)]⟩

/-- Closed-form coordinatewise box-projection solution for `pdhgPrimalStep` when `Q` is a
nonnegative diagonal matrix `Matrix.diagonal q`. -/
theorem pdhgPrimalStep_diagonal [DecidableEq n] {q : n → ℝ} (hq : ∀ j, 0 ≤ q j)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {τ : ℝ} (hτ : 0 < τ)
    (hVar : BoxProjection.IsExtendedBox lv uv) (xk : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    pdhgPrimalStep (Matrix.diagonal q) c A lv uv τ xk yk = BoxProjection.extendedEuclideanBoxProj
      lv uv (WithLp.toLp 2 fun j ↦ (xk j - τ * (c j + eucMulVec Aᵀ yk j)) / (1 + τ * q j)) := by
  have hQ : (Matrix.diagonal q).PosSemidef := posSemidef_diagonal_pdhg hq
  set u : EuclideanSpace ℝ n :=
    WithLp.toLp 2 fun j ↦ (xk j - τ * (c j + eucMulVec Aᵀ yk j)) / (1 + τ * q j)
  set p : EuclideanSpace ℝ n := BoxProjection.extendedEuclideanBoxProj lv uv u
  symm; rw [eq_pdhgPrimalStep_iff_vi hQ c A hτ hVar xk yk p]
  have hp_mem : p ∈ BoxProjection.extendedBox lv uv :=
    BoxProjection.extendedEuclideanBoxProj_mem hVar u
  refine ⟨hp_mem, fun x hx ↦ ?_⟩; rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, eucMulVec_apply, mulVec_diagonal]
  have hden_pos : 0 < 1 + τ * q j := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hτ.le (hq j))
  have hu_mul : (1 + τ * q j) * u.ofLp j = xk.ofLp j - τ * (c.ofLp j + (Aᵀ *ᵥ yk.ofLp) j) := by
    dsimp [u]; rw [← eucMulVec_apply]; exact mul_div_cancel₀ _ hden_pos.ne'
  have hgrad_j : q j * p.ofLp j + c.ofLp j + (Aᵀ *ᵥ yk.ofLp) j + τ⁻¹ * (p.ofLp j - xk.ofLp j) =
      ((1 + τ * q j) / τ) * (p.ofLp j - u.ofLp j) := by field_simp [hτ.ne']; linarith
  let x' : EuclideanSpace ℝ n := WithLp.toLp 2 (Function.update p.ofLp j (x j))
  have hx'_mem : x' ∈ BoxProjection.extendedBox lv uv := by
    rw [BoxProjection.mem_extendedBox_iff]; intro i; by_cases hij : i = j
    · subst hij; simpa [x'] using BoxProjection.mem_extendedBox_iff.mp hx i
    · simpa [x', hij] using BoxProjection.mem_extendedBox_iff.mp hp_mem i
  have hvi_j : 0 ≤ ⟪p - u, x' - p⟫_ℝ :=
    (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj hVar u).inner_nonneg hx'_mem
  have hinner_j : ⟪p - u, x' - p⟫_ℝ = (x.ofLp j - p.ofLp j) * (p.ofLp j - u.ofLp j) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [x']
    · intro i _ hij; simp [x', hij]
    · intro habs; exact (habs (Finset.mem_univ j)).elim
  rw [hgrad_j]; nlinarith [hinner_j ▸ hvi_j, div_nonneg hden_pos.le hτ.le]

end PrimalSubproblem

/-! ### 2. Extrapolation, Dual Proximal Update, Saddle Points, and Chambolle–Pock Geometry -/

section Extrapolation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- PDHG over-relaxation / extrapolation step `\bar{x}^{k+1} = 2 x^{k+1} - x^k`. -/
def pdhgExtrapolate (xNext xk : E) : E := (2 : ℝ) • xNext - xk
theorem pdhgExtrapolate_def : pdhgExtrapolate (E := E) = fun xNext xk ↦ (2 : ℝ) • xNext - xk :=
  by rfl
@[simp, grind =] theorem pdhgExtrapolate_apply (xNext xk : E) :
    pdhgExtrapolate xNext xk = (2 : ℝ) • xNext - xk := by rfl
/-- Identification of `pdhgExtrapolate (T x) x` with `MonotoneOperator.reflectedOp T x`. -/
theorem pdhgExtrapolate_eq_reflectedOp (T : E → E) (x : E) :
    pdhgExtrapolate (T x) x = MonotoneOperator.reflectedOp T x := by
  rw [pdhgExtrapolate_apply, MonotoneOperator.reflectedOp_apply]
end Extrapolation

section DualSubproblem

/-- PDHG dual update `y^{k+1} = y^k + σ A \bar{x}^{k+1} - σ proj_S (σ⁻¹ y^k + A \bar{x}^{k+1})`. -/
noncomputable def pdhgDualStep {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (lc uc : m → EReal)
    (σ : ℝ) (xBar : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  yk + σ • eucMulVec A xBar -
    σ • BoxProjection.extendedEuclideanBoxProj lc uc (σ⁻¹ • yk + eucMulVec A xBar)
theorem pdhgDualStep_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (lc uc : m → EReal)
    (σ : ℝ) (xBar : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) : pdhgDualStep A lc uc σ xBar yk =
      yk + σ • eucMulVec A xBar -
        σ • BoxProjection.extendedEuclideanBoxProj lc uc (σ⁻¹ • yk + eucMulVec A xBar) := by rfl
@[simp, grind =] theorem pdhgDualStep_apply {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (lc uc : m → EReal) (σ : ℝ) (xBar : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (i : m) :
    pdhgDualStep A lc uc σ xBar yk i = yk i + σ * (A *ᵥ xBar.ofLp) i -
      σ * BoxProjection.extendedScalarBoxProj (lc i) (uc i) (σ⁻¹ * yk i + (A *ᵥ xBar.ofLp) i) := by
  simp [pdhgDualStep_def]
private lemma pdhgDualStep_eq_smul_sub {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (lc uc : m → EReal) {σ : ℝ} (hσ : σ ≠ 0) (xBar : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) : pdhgDualStep A lc uc σ xBar yk =
      σ • ((σ⁻¹ • yk + eucMulVec A xBar) -
        BoxProjection.extendedEuclideanBoxProj lc uc (σ⁻¹ • yk + eucMulVec A xBar)) := by
  rw [pdhgDualStep_def, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul]
/-- For `0 < σ` and `IsExtendedBox lc uc`, `pdhgDualStep A lc uc σ xBar yk` always lies in the dual
sign-restriction cone `dualBoundCone lc uc` (even for arbitrary `yk`). -/
theorem pdhgDualStep_mem_dualBoundCone {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc) {σ : ℝ} (hσ : 0 < σ)
    (xBar : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) :
    pdhgDualStep A lc uc σ xBar yk ∈ dualBoundCone lc uc := by
  rw [pdhgDualStep_eq_smul_sub A lc uc hσ.ne' xBar yk, mem_dualBoundCone_iff]
  set w := σ⁻¹ • yk + eucMulVec A xBar; intro i
  obtain ⟨_, hli, hui⟩ := BoxProjection.isExtendedBox_iff.mp hCon i
  rw [mem_scalarDualBoundCone_iff, PiLp.smul_apply, PiLp.sub_apply,
    BoxProjection.extendedEuclideanBoxProj_apply, smul_eq_mul]
  refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · rw [htop]; cases hlc : lc i with
    | top => exact (hli hlc).elim | bot => simp
    | coe r => rw [BoxProjection.extendedScalarBoxProj_coe_top]; exact
        mul_nonpos_of_nonneg_of_nonpos hσ.le (sub_nonpos.mpr (le_max_left (w i) r))
  · rw [hbot]; cases huc : uc i with
    | bot => exact (hui huc).elim | top => simp
    | coe r => rw [BoxProjection.extendedScalarBoxProj_bot_coe]; exact
        mul_nonneg hσ.le (sub_nonneg.mpr (min_le_left (w i) r))

section FiniteDualSubproblem
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Concave proximal dual ascent objective `⟪y, A xBar⟫ - boxPenalty y lc uc - (1/(2σ)) ‖y - yk‖²`.
-/
noncomputable def pdhgDualProxObj (A : Matrix m n ℝ) (lc uc : m → EReal) (σ : ℝ)
    (xBar : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ m) : ℝ :=
  ⟪y, eucMulVec A xBar⟫_ℝ - boxPenalty y lc uc - (1 / (2 * σ)) * ‖y - yk‖ ^ 2
theorem pdhgDualProxObj_def (A : Matrix m n ℝ) (lc uc : m → EReal) (σ : ℝ)
    (xBar : EuclideanSpace ℝ n) (yk : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ m) :
    pdhgDualProxObj A lc uc σ xBar yk y =
      ⟪y, eucMulVec A xBar⟫_ℝ - boxPenalty y lc uc - (1 / (2 * σ)) * ‖y - yk‖ ^ 2 := by rfl
/-- Moreau subdifferential variational inequality for `pdhgDualStep` on `dualBoundCone lc uc`. -/
theorem pdhgDualStep_vi (A : Matrix m n ℝ) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {σ : ℝ} (hσ : 0 < σ) (xBar : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) {y : EuclideanSpace ℝ m} (hy : y ∈ dualBoundCone lc uc) :
    ⟪eucMulVec A xBar - σ⁻¹ • (pdhgDualStep A lc uc σ xBar yk - yk),
      y - pdhgDualStep A lc uc σ xBar yk⟫_ℝ ≤
        boxPenalty y lc uc - boxPenalty (pdhgDualStep A lc uc σ xBar yk) lc uc := by
  set w := σ⁻¹ • yk + eucMulVec A xBar; set s := BoxProjection.extendedEuclideanBoxProj lc uc w
  set yNext := pdhgDualStep A lc uc σ xBar yk
  have hs_mem : s ∈ BoxProjection.extendedBox lc uc :=
    BoxProjection.extendedEuclideanBoxProj_mem hCon w
  have hyNext_mem : yNext ∈ dualBoundCone lc uc := pdhgDualStep_mem_dualBoundCone A hCon hσ xBar yk
  have hyNext_eq : yNext = σ • (w - s) := pdhgDualStep_eq_smul_sub A lc uc hσ.ne' xBar yk
  have hs_eq : eucMulVec A xBar - σ⁻¹ • (yNext - yk) = s := by
    have hdiff : yNext - yk = σ • (eucMulVec A xBar - s) := by
      dsimp only [yNext, s, w]; rw [pdhgDualStep_def, smul_sub]; abel
    rw [hdiff, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel
  have hpen_eq : ⟪yNext, s⟫_ℝ = boxPenalty yNext lc uc := by
    refine le_antisymm (inner_le_boxPenalty hCon hyNext_mem hs_mem) ?_
    obtain ⟨s₀, hs₀, heq⟩ := exists_mem_extendedBox_inner_eq_boxPenalty hCon hyNext_mem
    have hvi_s := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj hCon w)
      |>.inner_nonneg hs₀
    have hinner_le : ⟪yNext, s₀ - s⟫_ℝ ≤ 0 := by
      rw [hyNext_eq, show w - s = -(s - w) by abel, smul_neg, inner_neg_left, real_inner_smul_left]
      exact neg_nonpos.mpr (mul_nonneg hσ.le hvi_s)
    rw [inner_sub_right] at hinner_le; linarith
  rw [hs_eq, inner_sub_right, real_inner_comm y s, real_inner_comm yNext s, hpen_eq]
  linarith [inner_le_boxPenalty hCon hy hs_mem]
private lemma pdhgDualProxObj_sub_eq (A : Matrix m n ℝ) (lc uc : m → EReal) {σ : ℝ} (hσ : σ ≠ 0)
    (xBar : EuclideanSpace ℝ n) (yk y₁ y : EuclideanSpace ℝ m) :
    pdhgDualProxObj A lc uc σ xBar yk y₁ - pdhgDualProxObj A lc uc σ xBar yk y =
      (boxPenalty y lc uc - boxPenalty y₁ lc uc) -
        ⟪eucMulVec A xBar - σ⁻¹ • (y₁ - yk), y - y₁⟫_ℝ + (1 / (2 * σ)) * ‖y - y₁‖ ^ 2 := by
  rw [pdhgDualProxObj_def, pdhgDualProxObj_def]
  have hnorm : ‖y - yk‖ ^ 2 - ‖y₁ - yk‖ ^ 2 = 2 * ⟪y₁ - yk, y - y₁⟫_ℝ + ‖y - y₁‖ ^ 2 := by
    rw [show y - yk = (y₁ - yk) + (y - y₁) by abel, norm_add_sq_real]; ring
  have hprox : (1 / (2 * σ)) * ‖y - yk‖ ^ 2 - (1 / (2 * σ)) * ‖y₁ - yk‖ ^ 2 =
      ⟪σ⁻¹ • (y₁ - yk), y - y₁⟫_ℝ + (1 / (2 * σ)) * ‖y - y₁‖ ^ 2 := by
    rw [← mul_sub, hnorm, real_inner_smul_left]; field_simp [hσ]
  rw [inner_sub_left, inner_sub_right, real_inner_comm (eucMulVec A xBar) y,
    real_inner_comm (eucMulVec A xBar) y₁]; linarith
/-- Moreau proximal dual ascent theorem: `pdhgDualStep` maximizes `pdhgDualProxObj` on
`dualBoundCone lc uc`. -/
theorem isMaxOn_pdhgDualProxObj_pdhgDualStep (A : Matrix m n ℝ) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {σ : ℝ} (hσ : 0 < σ) (xBar : EuclideanSpace ℝ n)
    (yk : EuclideanSpace ℝ m) : IsMaxOn (pdhgDualProxObj A lc uc σ xBar yk) (dualBoundCone lc uc)
      (pdhgDualStep A lc uc σ xBar yk) := fun y hy ↦ by
  have hdiff := pdhgDualProxObj_sub_eq A lc uc hσ.ne' xBar yk (pdhgDualStep A lc uc σ xBar yk) y
  have hsq : 0 ≤ (1 / (2 * σ)) * ‖y - pdhgDualStep A lc uc σ xBar yk‖ ^ 2 := by positivity
  change pdhgDualProxObj A lc uc σ xBar yk y ≤
    pdhgDualProxObj A lc uc σ xBar yk (pdhgDualStep A lc uc σ xBar yk)
  linarith [pdhgDualStep_vi A hCon hσ xBar yk hy]
/-- Uniqueness of the proximal dual ascent maximizer on `dualBoundCone lc uc`. -/
theorem eq_pdhgDualStep_of_isMaxOn (A : Matrix m n ℝ) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {σ : ℝ} (hσ : 0 < σ) {xBar : EuclideanSpace ℝ n}
    {yk yNext : EuclideanSpace ℝ m} (hyNext : yNext ∈ dualBoundCone lc uc)
    (hMax : IsMaxOn (pdhgDualProxObj A lc uc σ xBar yk) (dualBoundCone lc uc) yNext) :
    yNext = pdhgDualStep A lc uc σ xBar yk := by
  set yOpt := pdhgDualStep A lc uc σ xBar yk
  have hle : pdhgDualProxObj A lc uc σ xBar yk yOpt ≤ pdhgDualProxObj A lc uc σ xBar yk yNext :=
    hMax (pdhgDualStep_mem_dualBoundCone A hCon hσ xBar yk)
  have hdiff := pdhgDualProxObj_sub_eq A lc uc hσ.ne' xBar yk yOpt yNext
  have hsq_nonpos : (1 / (2 * σ)) * ‖yNext - yOpt‖ ^ 2 ≤ 0 := by
    linarith [pdhgDualStep_vi A hCon hσ xBar yk hyNext]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (by positivity)) (sq_nonneg _))))
/-- Variational inequality characterization of `pdhgDualStep` on `dualBoundCone lc uc`. -/
theorem eq_pdhgDualStep_iff_vi (A : Matrix m n ℝ) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {σ : ℝ} (hσ : 0 < σ)
    (xBar : EuclideanSpace ℝ n) (yk yNext : EuclideanSpace ℝ m) :
    yNext = pdhgDualStep A lc uc σ xBar yk ↔ yNext ∈ dualBoundCone lc uc ∧
      ∀ y ∈ dualBoundCone lc uc, ⟪eucMulVec A xBar - σ⁻¹ • (yNext - yk), y - yNext⟫_ℝ ≤
        boxPenalty y lc uc - boxPenalty yNext lc uc := by
  refine ⟨?_, fun ⟨hyNext, hvi⟩ ↦ eq_pdhgDualStep_of_isMaxOn A hCon hσ hyNext fun y hy ↦ ?_⟩
  · rintro rfl; exact ⟨pdhgDualStep_mem_dualBoundCone A hCon hσ xBar yk,
      fun _ hy ↦ pdhgDualStep_vi A hCon hσ xBar yk hy⟩
  · have hdiff := pdhgDualProxObj_sub_eq A lc uc hσ.ne' xBar yk yNext y
    have hsq : 0 ≤ (1 / (2 * σ)) * ‖y - yNext‖ ^ 2 := by positivity
    change pdhgDualProxObj A lc uc σ xBar yk y ≤ pdhgDualProxObj A lc uc σ xBar yk yNext
    linarith [hvi y hy]

end FiniteDualSubproblem
end DualSubproblem

section PDHGOperator

/-- Hilbert `ℓ²` product space `EuclideanSpace ℝ n × EuclideanSpace ℝ m` of primal–dual iterates. -/
abbrev PDHGSpace (n m : Type*) := WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ m)

variable {m n : Type*} [Fintype m] [Fintype n]

/-- One full PDHG iteration `(x^k, y^k) ↦ (x^{k+1}, y^{k+1})` combining the primal proximal QP
step, over-relaxation `\bar{x}^{k+1} = 2 x^{k+1} - x^k`, and projected dual ascent. -/
noncomputable def pdhgStep (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (τ σ : ℝ) (z : PDHGSpace n m) : PDHGSpace n m :=
  let xNext := pdhgPrimalStep Q c A lv uv τ z.ofLp.1 z.ofLp.2
  WithLp.toLp 2 (xNext, pdhgDualStep A lc uc σ (pdhgExtrapolate xNext z.ofLp.1) z.ofLp.2)
theorem pdhgStep_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (τ σ : ℝ) (z : PDHGSpace n m) :
    pdhgStep Q c A lv uv lc uc τ σ z = WithLp.toLp 2 (pdhgPrimalStep Q c A lv uv τ z.ofLp.1
      z.ofLp.2, pdhgDualStep A lc uc σ (pdhgExtrapolate (pdhgPrimalStep Q c A lv uv τ z.ofLp.1
        z.ofLp.2) z.ofLp.1) z.ofLp.2) := by rfl
theorem pdhgStep_fst (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) (τ σ : ℝ) (z : PDHGSpace n m) :
    (pdhgStep Q c A lv uv lc uc τ σ z).ofLp.1 = pdhgPrimalStep Q c A lv uv τ z.ofLp.1 z.ofLp.2 :=
  by rfl
theorem pdhgStep_snd (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) (τ σ : ℝ) (z : PDHGSpace n m) :
    (pdhgStep Q c A lv uv lc uc τ σ z).ofLp.2 = pdhgDualStep A lc uc σ
      (pdhgExtrapolate (pdhgPrimalStep Q c A lv uv τ z.ofLp.1 z.ofLp.2) z.ofLp.1) z.ofLp.2 := by rfl
/-- Fixed points of `pdhgStep` coincide with minimax saddle points `IsQPSaddlePoint` of the QP. -/
theorem isFixedPt_pdhgStep_iff_isQPSaddlePoint {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {lc uc : m → EReal}
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hVar : BoxProjection.IsExtendedBox lv uv)
    (hCon : BoxProjection.IsExtendedBox lc uc) (z : PDHGSpace n m) :
    Function.IsFixedPt (pdhgStep Q c A lv uv lc uc τ σ) z ↔
      IsQPSaddlePoint Q c A lv uv lc uc z.ofLp.1 z.ofLp.2 := by
  have hSymm := isSymm_of_posSemidef_pdhg hQ; set xStar := z.ofLp.1; set yStar := z.ofLp.2
  have hfp_iff : Function.IsFixedPt (pdhgStep Q c A lv uv lc uc τ σ) z ↔
      xStar = pdhgPrimalStep Q c A lv uv τ xStar yStar ∧
        yStar = pdhgDualStep A lc uc σ xStar yStar := by
    rw [Function.IsFixedPt, ← (WithLp.ofLp_injective 2).eq_iff, Prod.ext_iff,
      pdhgStep_fst, pdhgStep_snd]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.symm, ?_⟩, fun ⟨hx, hy⟩ ↦ ⟨hx.symm, ?_⟩⟩
    · rw [hx, pdhgExtrapolate_apply, two_smul, add_sub_cancel_right] at hy; exact hy.symm
    · rw [← hx, pdhgExtrapolate_apply, two_smul, add_sub_cancel_right]; exact hy.symm
  rw [hfp_iff, eq_pdhgPrimalStep_iff_vi hQ c A hτ hVar xStar yStar xStar,
    eq_pdhgDualStep_iff_vi A hCon hσ xStar yStar yStar, isQPSaddlePoint_iff]
  simp only [sub_self, smul_zero, add_zero, sub_zero, ← qpReducedCost_def]
  refine ⟨fun ⟨⟨hx_mem, hx_vi⟩, ⟨hy_mem, hy_vi⟩⟩ ↦ ⟨hx_mem, hy_mem, fun y hy ↦ ?_, fun x hx ↦ ?_⟩,
    fun ⟨hx_mem, hy_mem, hy_max, hx_min⟩ ↦ ⟨⟨hx_mem, fun x hx ↦ ?_⟩, ⟨hy_mem, fun y hy ↦ ?_⟩⟩⟩
  · have hdiff := qpSaddleLagrangian_sub_right Q c A lc uc xStar yStar y; have h1 := hy_vi y hy
    rw [inner_sub_right, real_inner_comm y (eucMulVec A xStar),
      real_inner_comm yStar (eucMulVec A xStar)] at h1; linarith
  · have hdiff := qpSaddleLagrangian_sub_left_of_isSymm hSymm c A lc uc xStar x yStar
    have hpsd : 0 ≤ (1 / 2 : ℝ) * ⟪x - xStar, eucMulVec Q (x - xStar)⟫_ℝ :=
      mul_nonneg (by positivity) (inner_eucMulVec_self_nonneg hQ (x - xStar))
    linarith [hx_vi x hx]
  · refine inner_nonneg_of_ray_quad (BoxProjection.convex_extendedBox lv uv) hx_mem hx
      (inner_eucMulVec_self_nonneg hQ (x - xStar)) fun t _ _ hxt ↦ ?_
    have hle := hx_min (xStar + t • (x - xStar)) hxt
    have hexp := qpSaddleLagrangian_sub_left_of_isSymm hSymm c A lc uc xStar
      (xStar + t • (x - xStar)) yStar
    rw [add_sub_cancel_left, eucMulVec_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right] at hexp; nlinarith
  · have hdiff := qpSaddleLagrangian_sub_right Q c A lc uc xStar yStar y; have hle := hy_max y hy
    rw [inner_sub_right, real_inner_comm y (eucMulVec A xStar),
      real_inner_comm yStar (eucMulVec A xStar)]; linarith

/-- Self-adjoint Chambolle–Pock preconditioner `M = [[τ⁻¹ I, -Aᵀ], [-A, σ⁻¹ I]]` on `PDHGSpace`. -/
noncomputable def chambollePockCLM (A : Matrix m n ℝ) (τ σ : ℝ) :
    PDHGSpace n m →L[ℝ] PDHGSpace n m :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
  let fst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)).comp
    e.toContinuousLinearMap
  let snd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)).comp
    e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp
    ((τ⁻¹ • fst - (eucMulVecCLM Aᵀ).comp snd).prod (σ⁻¹ • snd - (eucMulVecCLM A).comp fst))
theorem chambollePockCLM_def (A : Matrix m n ℝ) (τ σ : ℝ) : chambollePockCLM A τ σ =
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
    let fst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)).comp
      e.toContinuousLinearMap
    let snd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)).comp
      e.toContinuousLinearMap
    e.symm.toContinuousLinearMap.comp
      ((τ⁻¹ • fst - (eucMulVecCLM Aᵀ).comp snd).prod (σ⁻¹ • snd - (eucMulVecCLM A).comp fst)) :=
  by rfl
theorem chambollePockCLM_fst (A : Matrix m n ℝ) (τ σ : ℝ) (z : PDHGSpace n m) :
    (chambollePockCLM A τ σ z).ofLp.1 = τ⁻¹ • z.ofLp.1 - eucMulVec Aᵀ z.ofLp.2 := by
  simp [chambollePockCLM_def]
theorem chambollePockCLM_snd (A : Matrix m n ℝ) (τ σ : ℝ) (z : PDHGSpace n m) :
    (chambollePockCLM A τ σ z).ofLp.2 = σ⁻¹ • z.ofLp.2 - eucMulVec A z.ofLp.1 := by
  simp [chambollePockCLM_def]
/-- Bilinear inner-product expansion of `chambollePockCLM A τ σ`. -/
theorem inner_chambollePockCLM_right (A : Matrix m n ℝ) (τ σ : ℝ) (z₁ z₂ : PDHGSpace n m) :
    ⟪z₁, chambollePockCLM A τ σ z₂⟫_ℝ =
      τ⁻¹ * ⟪z₁.ofLp.1, z₂.ofLp.1⟫_ℝ - ⟪z₁.ofLp.1, eucMulVec Aᵀ z₂.ofLp.2⟫_ℝ +
        σ⁻¹ * ⟪z₁.ofLp.2, z₂.ofLp.2⟫_ℝ - ⟪z₁.ofLp.2, eucMulVec A z₂.ofLp.1⟫_ℝ := by
  rw [WithLp.prod_inner_apply, chambollePockCLM_fst, chambollePockCLM_snd,
    inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
/-- Quadratic form expansion of `chambollePockCLM A τ σ`. -/
theorem inner_chambollePockCLM_self (A : Matrix m n ℝ) (τ σ : ℝ) (z : PDHGSpace n m) :
    ⟪z, chambollePockCLM A τ σ z⟫_ℝ =
      τ⁻¹ * ‖z.ofLp.1‖ ^ 2 - 2 * ⟪eucMulVec A z.ofLp.1, z.ofLp.2⟫_ℝ + σ⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
  rw [inner_chambollePockCLM_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← inner_eucMulVec_left A z.ofLp.1 z.ofLp.2, real_inner_comm z.ofLp.2 (eucMulVec A z.ofLp.1)]
  ring
/-- Positive semidefiniteness (`ContinuousLinearMap.IsPositive`) of `chambollePockCLM A τ σ` under
the Chambolle–Pock step-size bound `τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1`. -/
theorem isPositive_chambollePockCLM (A : Matrix m n ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hStep : τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1) : (chambollePockCLM A τ σ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]; refine ⟨fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · change ⟪chambollePockCLM A τ σ z₁, z₂⟫_ℝ = ⟪z₁, chambollePockCLM A τ σ z₂⟫_ℝ
    rw [real_inner_comm, inner_chambollePockCLM_right, inner_chambollePockCLM_right,
      real_inner_comm z₁.ofLp.1 z₂.ofLp.1, real_inner_comm z₁.ofLp.2 z₂.ofLp.2,
      ← inner_eucMulVec_left A z₂.ofLp.1 z₁.ofLp.2,
      real_inner_comm z₁.ofLp.2 (eucMulVec A z₂.ofLp.1),
      ← inner_eucMulVec_left A z₁.ofLp.1 z₂.ofLp.2,
      real_inner_comm z₂.ofLp.2 (eucMulVec A z₁.ofLp.1)]; ring
  · change 0 ≤ ⟪chambollePockCLM A τ σ z, z⟫_ℝ
    rw [real_inner_comm, inner_chambollePockCLM_self]; set x := z.ofLp.1; set y := z.ofLp.2
    have hAx : ⟪eucMulVec A x, y⟫_ℝ ≤ ‖eucMulVecCLM A‖ * ‖x‖ * ‖y‖ :=
      (real_inner_le_norm _ _).trans <| by
        rw [← eucMulVecCLM_apply]
        exact mul_le_mul_of_nonneg_right ((eucMulVecCLM A).le_opNorm x) (norm_nonneg y)
    have hmul : 0 ≤ τ * σ ^ 2 * (τ⁻¹ * ‖x‖ ^ 2 - 2 * ⟪eucMulVec A x, y⟫_ℝ + σ⁻¹ * ‖y‖ ^ 2) := by
      have hid : τ * σ ^ 2 * (τ⁻¹ * ‖x‖ ^ 2 - 2 * ⟪eucMulVec A x, y⟫_ℝ + σ⁻¹ * ‖y‖ ^ 2) =
          (σ * ‖x‖ - τ * σ * ‖eucMulVecCLM A‖ * ‖y‖) ^ 2 +
            τ * σ * (1 - τ * σ * ‖eucMulVecCLM A‖ ^ 2) * ‖y‖ ^ 2 +
            2 * τ * σ ^ 2 * (‖eucMulVecCLM A‖ * ‖x‖ * ‖y‖ - ⟪eucMulVec A x, y⟫_ℝ) := by
        field_simp [hτ.ne', hσ.ne']; ring
      rw [hid]
      have h1 : 0 ≤ (σ * ‖x‖ - τ * σ * ‖eucMulVecCLM A‖ * ‖y‖) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ τ * σ * (1 - τ * σ * ‖eucMulVecCLM A‖ ^ 2) * ‖y‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hStep)) (sq_nonneg _)
      have h3 : 0 ≤ 2 * τ * σ ^ 2 * (‖eucMulVecCLM A‖ * ‖x‖ * ‖y‖ - ⟪eucMulVec A x, y⟫_ℝ) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hAx)
      linarith
    exact nonneg_of_mul_nonneg_right hmul (by positivity : 0 < τ * σ ^ 2)

/-- Step-size-free Chambolle–Pock monotonicity inequality for `pdhgStep`: for any `0 < τ` and
`0 < σ`, `⟪T z₁ - T z₂, M (T z₁ - T z₂)⟫_ℝ + ⟪Δx⁺, Q Δx⁺⟫_ℝ ≤ ⟪T z₁ - T z₂, M (z₁ - z₂)⟫_ℝ`. -/
theorem inner_pdhgStep_chambollePockCLM_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {lc uc : m → EReal}
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hVar : BoxProjection.IsExtendedBox lv uv)
    (hCon : BoxProjection.IsExtendedBox lc uc) (z₁ z₂ : PDHGSpace n m) :
    let w := pdhgStep Q c A lv uv lc uc τ σ z₁ - pdhgStep Q c A lv uv lc uc τ σ z₂
    ⟪w, chambollePockCLM A τ σ w⟫_ℝ + ⟪w.ofLp.1, eucMulVec Q w.ofLp.1⟫_ℝ ≤
      ⟪w, chambollePockCLM A τ σ (z₁ - z₂)⟫_ℝ := by
  dsimp only
  set z₁' := pdhgStep Q c A lv uv lc uc τ σ z₁; set z₂' := pdhgStep Q c A lv uv lc uc τ σ z₂
  set x₁ := z₁.ofLp.1; set y₁ := z₁.ofLp.2; set x₂ := z₂.ofLp.1; set y₂ := z₂.ofLp.2
  set x₁' := z₁'.ofLp.1; set y₁' := z₁'.ofLp.2; set x₂' := z₂'.ofLp.1; set y₂' := z₂'.ofLp.2
  have hp₁ := pdhgPrimalStep_vi hQ c A hτ hVar x₁ y₁ (pdhgPrimalStep_mem hQ c A hτ hVar x₂ y₂)
  have hp₂ := pdhgPrimalStep_vi hQ c A hτ hVar x₂ y₂ (pdhgPrimalStep_mem hQ c A hτ hVar x₁ y₁)
  change 0 ≤ ⟪eucMulVec Q x₁' + c + eucMulVec Aᵀ y₁ + τ⁻¹ • (x₁' - x₁), x₂' - x₁'⟫_ℝ at hp₁
  change 0 ≤ ⟪eucMulVec Q x₂' + c + eucMulVec Aᵀ y₂ + τ⁻¹ • (x₂' - x₂), x₁' - x₂'⟫_ℝ at hp₂
  rw [show x₂' - x₁' = -(x₁' - x₂') by abel, inner_neg_right] at hp₁
  have hd₁ := pdhgDualStep_vi A hCon hσ (pdhgExtrapolate x₁' x₁) y₁
    (pdhgDualStep_mem_dualBoundCone A hCon hσ (pdhgExtrapolate x₂' x₂) y₂)
  have hd₂ := pdhgDualStep_vi A hCon hσ (pdhgExtrapolate x₂' x₂) y₂
    (pdhgDualStep_mem_dualBoundCone A hCon hσ (pdhgExtrapolate x₁' x₁) y₁)
  change ⟪eucMulVec A (pdhgExtrapolate x₁' x₁) - σ⁻¹ • (y₁' - y₁), y₂' - y₁'⟫_ℝ ≤
    boxPenalty y₂' lc uc - boxPenalty y₁' lc uc at hd₁
  change ⟪eucMulVec A (pdhgExtrapolate x₂' x₂) - σ⁻¹ • (y₂' - y₂), y₁' - y₂'⟫_ℝ ≤
    boxPenalty y₁' lc uc - boxPenalty y₂' lc uc at hd₂
  rw [show y₂' - y₁' = -(y₁' - y₂') by abel, inner_neg_right] at hd₁
  have hpri_sum : ⟪x₁' - x₂', eucMulVec Q (x₁' - x₂')⟫_ℝ +
      τ⁻¹ * ⟪x₁' - x₂', x₁' - x₂'⟫_ℝ + ⟪x₁' - x₂', eucMulVec Aᵀ (y₁ - y₂)⟫_ℝ ≤
        τ⁻¹ * ⟪x₁' - x₂', x₁ - x₂⟫_ℝ := by
    have hle : ⟪(eucMulVec Q x₁' + c + eucMulVec Aᵀ y₁ + τ⁻¹ • (x₁' - x₁)) -
        (eucMulVec Q x₂' + c + eucMulVec Aᵀ y₂ + τ⁻¹ • (x₂' - x₂)), x₁' - x₂'⟫_ℝ ≤ 0 := by
      rw [inner_sub_left]; linarith
    have hvec : (eucMulVec Q x₁' + c + eucMulVec Aᵀ y₁ + τ⁻¹ • (x₁' - x₁)) -
        (eucMulVec Q x₂' + c + eucMulVec Aᵀ y₂ + τ⁻¹ • (x₂' - x₂)) =
        eucMulVec Q (x₁' - x₂') + eucMulVec Aᵀ (y₁ - y₂) + τ⁻¹ • ((x₁' - x₂') - (x₁ - x₂)) := by
      rw [eucMulVec_sub, eucMulVec_sub]; module
    rw [hvec, inner_add_left, inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_comm (x₁' - x₂') (eucMulVec Q (x₁' - x₂')),
      real_inner_comm (x₁' - x₂') (eucMulVec Aᵀ (y₁ - y₂)),
      real_inner_comm (x₁' - x₂') (x₁ - x₂)] at hle; linarith
  have hdual_sum : σ⁻¹ * ⟪y₁' - y₂', y₁' - y₂'⟫_ℝ -
      ⟪y₁' - y₂', eucMulVec A ((2 : ℝ) • (x₁' - x₂') - (x₁ - x₂))⟫_ℝ ≤
        σ⁻¹ * ⟪y₁' - y₂', y₁ - y₂⟫_ℝ := by
    have hge : 0 ≤ ⟪(eucMulVec A (pdhgExtrapolate x₁' x₁) - σ⁻¹ • (y₁' - y₁)) -
        (eucMulVec A (pdhgExtrapolate x₂' x₂) - σ⁻¹ • (y₂' - y₂)), y₁' - y₂'⟫_ℝ := by
      rw [inner_sub_left]; linarith
    have hvec : (eucMulVec A (pdhgExtrapolate x₁' x₁) - σ⁻¹ • (y₁' - y₁)) -
        (eucMulVec A (pdhgExtrapolate x₂' x₂) - σ⁻¹ • (y₂' - y₂)) =
        eucMulVec A ((2 : ℝ) • (x₁' - x₂') - (x₁ - x₂)) - σ⁻¹ • ((y₁' - y₂') - (y₁ - y₂)) := by
      rw [pdhgExtrapolate_apply, pdhgExtrapolate_apply,
        show (eucMulVec A ((2 : ℝ) • x₁' - x₁) - σ⁻¹ • (y₁' - y₁)) -
            (eucMulVec A ((2 : ℝ) • x₂' - x₂) - σ⁻¹ • (y₂' - y₂)) =
          (eucMulVec A ((2 : ℝ) • x₁' - x₁) - eucMulVec A ((2 : ℝ) • x₂' - x₂)) -
            (σ⁻¹ • (y₁' - y₁) - σ⁻¹ • (y₂' - y₂)) by abel, ← eucMulVec_sub,
        show ((2 : ℝ) • x₁' - x₁) - ((2 : ℝ) • x₂' - x₂) = (2 : ℝ) • (x₁' - x₂') - (x₁ - x₂) by
          module,
        show σ⁻¹ • (y₁' - y₁) - σ⁻¹ • (y₂' - y₂) = σ⁻¹ • ((y₁' - y₂') - (y₁ - y₂)) by module]
    rw [hvec, inner_sub_left, real_inner_smul_left, inner_sub_left,
      real_inner_comm (y₁' - y₂') (eucMulVec A ((2 : ℝ) • (x₁' - x₂') - (x₁ - x₂))),
      real_inner_comm (y₁' - y₂') (y₁ - y₂)] at hge; linarith
  have hA_expand : ⟪y₁' - y₂', eucMulVec A ((2 : ℝ) • (x₁' - x₂') - (x₁ - x₂))⟫_ℝ =
      2 * ⟪x₁' - x₂', eucMulVec Aᵀ (y₁' - y₂')⟫_ℝ - ⟪y₁' - y₂', eucMulVec A (x₁ - x₂)⟫_ℝ := by
    rw [eucMulVec_sub, eucMulVec_smul, inner_sub_right, real_inner_smul_right,
      inner_eucMulVec_right A (y₁' - y₂') (x₁' - x₂'),
      real_inner_comm (x₁' - x₂') (eucMulVec Aᵀ (y₁' - y₂'))]
  rw [inner_chambollePockCLM_right, inner_chambollePockCLM_right]
  change (τ⁻¹ * ⟪x₁' - x₂', x₁' - x₂'⟫_ℝ - ⟪x₁' - x₂', eucMulVec Aᵀ (y₁' - y₂')⟫_ℝ +
      σ⁻¹ * ⟪y₁' - y₂', y₁' - y₂'⟫_ℝ - ⟪y₁' - y₂', eucMulVec A (x₁' - x₂')⟫_ℝ) +
      ⟪x₁' - x₂', eucMulVec Q (x₁' - x₂')⟫_ℝ ≤
    τ⁻¹ * ⟪x₁' - x₂', x₁ - x₂⟫_ℝ - ⟪x₁' - x₂', eucMulVec Aᵀ (y₁ - y₂)⟫_ℝ +
      σ⁻¹ * ⟪y₁' - y₂', y₁ - y₂⟫_ℝ - ⟪y₁' - y₂', eucMulVec A (x₁ - x₂)⟫_ℝ
  have hsym_A : ⟪y₁' - y₂', eucMulVec A (x₁' - x₂')⟫_ℝ =
      ⟪x₁' - x₂', eucMulVec Aᵀ (y₁' - y₂')⟫_ℝ := by rw [inner_eucMulVec_right, real_inner_comm]
  linarith
/-- Metric firm nonexpansiveness of `pdhgStep` with respect to `chambollePockCLM A τ σ` under
`Q.PosSemidef`, `0 < τ`, `0 < σ`, `τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1`, and extended-box bounds. -/
theorem isMetricFirmlyNonexpansive_pdhgStep {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {lc uc : m → EReal}
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hStep : τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1)
    (hVar : BoxProjection.IsExtendedBox lv uv) (hCon : BoxProjection.IsExtendedBox lc uc) :
    MonotoneOperator.IsMetricFirmlyNonexpansive (chambollePockCLM A τ σ)
      (pdhgStep Q c A lv uv lc uc τ σ) := by
  have hPos := isPositive_chambollePockCLM A hτ hσ hStep
  rw [MonotoneOperator.isMetricFirmlyNonexpansive_iff]; intro z₁ z₂
  rw [MonotoneOperator.metricNorm_sq_of_isPositive hPos]
  linarith [inner_pdhgStep_chambollePockCLM_le hQ c A hτ hσ hVar hCon z₁ z₂,
    inner_eucMulVec_self_nonneg hQ
      ((pdhgStep Q c A lv uv lc uc τ σ z₁ - pdhgStep Q c A lv uv lc uc τ σ z₂).ofLp.1)]

end PDHGOperator

end Papers.arxiv_2602_23967
