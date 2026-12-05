module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Convex.Strong

/-!
# Cocoercive, Strongly Monotone, Saddle, and Nonexpansive Operators (`arXiv:2608.12043`)

Foundational operator-theoretic results for root-finding, minimax saddle reformulations, and
fixed-point problems on real inner product spaces from Section 3.1 and Section 4.2 of Yoon and
Loizou (`arXiv:2608.12043`):

- Equivalence between root-finding $\mathbb{F}(x) = 0$ and fixed-point problems
  $\mathbb{T}(x) = x$ for $\mathbb{T} = \mathbb{I} - \alpha \mathbb{F}$
  (`Papers.arxiv_2608_12043.nonexpansiveOp`,
  `Papers.arxiv_2608_12043.isFixedPt_nonexpansiveOp_iff`,
  `Papers.arxiv_2608_12043.fixedPoints_nonexpansiveOp_eq_zeroSet`).
- Strong monotonicity and Lipschitz continuity imply cocoercivity with $L = M^2 / \mu$
  (`Papers.arxiv_2608_12043.isCocoercive_of_isStronglyMonotone_of_lipschitz`).
- Nonexpansiveness of $\mathbb{T} = \mathbb{I} - \alpha \mathbb{F}$ for $1/L$-cocoercive
  $\mathbb{F}$ and $0 \le \alpha \le 2/L$, and converse $(1/2)$-cocoercivity of
  $\mathbb{I} - \mathbb{T}$ for nonexpansive $\mathbb{T}$
  (`Papers.arxiv_2608_12043.lipschitzWith_one_nonexpansiveOp_of_isCocoercive`,
  `Papers.arxiv_2608_12043.isCocoercive_half_sub_of_lipschitzWith_one`).
- Monotonicity, $\mu$-strong monotonicity, $M$-Lipschitzness, and $(\mu / M^2)$-cocoercivity of
  the minimax saddle operator $\mathbb{F}(u, v) = (\nabla_u \Phi(u, v), -\nabla_v \Phi(u, v))$
  (`Papers.arxiv_2608_12043.saddleOp`,
  `Papers.arxiv_2608_12043.isMonotoneOperator_saddleOp`,
  `Papers.arxiv_2608_12043.isStronglyMonotoneOperator_saddleOp`,
  `Papers.arxiv_2608_12043.lipschitz_saddleOp`,
  `Papers.arxiv_2608_12043.isCocoercive_saddleOp`).
- Contraction factor $\gamma = \sqrt{1 - \alpha \mu (2 - \alpha L)} \in [0, 1)$ when $\mathbb{F}$
  is both $1/L$-cocoercive and $\mu$-strongly monotone
  (`Papers.arxiv_2608_12043.contractionFactor`,
  `Papers.arxiv_2608_12043.norm_nonexpansiveOp_sub_le_contractionFactor`).

## Main declarations

- `Papers.arxiv_2608_12043.nonexpansiveOp`, `Papers.arxiv_2608_12043.nonexpansiveOp_def`,
  `Papers.arxiv_2608_12043.nonexpansiveOp_apply`,
  `Papers.arxiv_2608_12043.isFixedPt_nonexpansiveOp_iff`,
  `Papers.arxiv_2608_12043.fixedPoints_nonexpansiveOp_eq_zeroSet`
- `Papers.arxiv_2608_12043.isCocoercive_of_isStronglyMonotone_of_lipschitz`,
  `Papers.arxiv_2608_12043.isCocoercive_of_isStronglyMonotone_of_lipschitzWith`,
  `Papers.arxiv_2608_12043.norm_nonexpansiveOp_sub_sq_le_of_isCocoercive`,
  `Papers.arxiv_2608_12043.norm_nonexpansiveOp_sub_le_of_isCocoercive`,
  `Papers.arxiv_2608_12043.lipschitzWith_one_nonexpansiveOp_of_isCocoercive`,
  `Papers.arxiv_2608_12043.isCocoercive_half_sub_of_lipschitzWith_one`,
  `Papers.arxiv_2608_12043.le_of_isStronglyMonotone_of_isCocoercive`
- `Papers.arxiv_2608_12043.saddleOp`, `Papers.arxiv_2608_12043.saddleOp_def`,
  `Papers.arxiv_2608_12043.saddleOp_apply`,
  `Papers.arxiv_2608_12043.isStronglyMonotoneOperator_saddleOp`,
  `Papers.arxiv_2608_12043.isMonotoneOperator_saddleOp`,
  `Papers.arxiv_2608_12043.lipschitz_saddleOp`,
  `Papers.arxiv_2608_12043.isCocoercive_saddleOp`
- `Papers.arxiv_2608_12043.contractionFactor`, `Papers.arxiv_2608_12043.contractionFactor_def`,
  `Papers.arxiv_2608_12043.contractionFactor_nonneg`,
  `Papers.arxiv_2608_12043.contractionFactor_lt_one`,
  `Papers.arxiv_2608_12043.contractionFactor_sq`,
  `Papers.arxiv_2608_12043.contractionFactor_inv_eq`,
  `Papers.arxiv_2608_12043.norm_nonexpansiveOp_sub_sq_le_of_isCocoercive_of_isStronglyMonotone`,
  `Papers.arxiv_2608_12043.norm_nonexpansiveOp_sub_le_contractionFactor`

## Source correspondence

- Section 3.1 (`arxiv.tex`, lines 243–270): operator classes,
  `isCocoercive_of_isStronglyMonotone_of_lipschitz`, `nonexpansiveOp`,
  `lipschitzWith_one_nonexpansiveOp_of_isCocoercive`, `fixedPoints_nonexpansiveOp_eq_zeroSet`,
  and minimax saddle operator `saddleOp`.
- Section 4.2 (`arxiv.tex`, lines 441–448): `contractionFactor`,
  `norm_nonexpansiveOp_sub_sq_le_of_isCocoercive_of_isStronglyMonotone`,
  `norm_nonexpansiveOp_sub_le_contractionFactor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open scoped InnerProductSpace NNReal

section NonexpansiveOp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The fixed-point reformulation operator $T_{\alpha, F}(x) := x - \alpha F(x)$ associated with
an operator $F : E \to E$ and step-size $\alpha \in \mathbb{R}$. -/
def nonexpansiveOp (α : ℝ) (F : E → E) (x : E) : E :=
  x - α • F x

/-- Definitional expansion of `nonexpansiveOp`. -/
theorem nonexpansiveOp_def (α : ℝ) (F : E → E) :
    nonexpansiveOp α F = fun x ↦ x - α • F x :=
  rfl

/-- Evaluation of `nonexpansiveOp`. -/
@[simp, grind =]
theorem nonexpansiveOp_apply (α : ℝ) (F : E → E) (x : E) :
    nonexpansiveOp α F x = x - α • F x :=
  rfl

/-- For $\alpha \neq 0$, fixed points of $I - \alpha F$ are precisely the zeros of $F$. -/
@[simp]
theorem isFixedPt_nonexpansiveOp_iff {α : ℝ} (hα : α ≠ 0) {F : E → E} {x : E} :
    Function.IsFixedPt (nonexpansiveOp α F) x ↔ F x = 0 := by
  simp only [Function.IsFixedPt, nonexpansiveOp_apply, sub_eq_self, smul_eq_zero, hα, false_or]

/-- For $\alpha \neq 0$, $\mathrm{Fix}(I - \alpha F) = \mathrm{Zer}(F)$. -/
theorem fixedPoints_nonexpansiveOp_eq_zeroSet {α : ℝ} (hα : α ≠ 0) (F : E → E) :
    Function.fixedPoints (nonexpansiveOp α F) = {x : E | F x = 0} := by
  ext x
  exact isFixedPt_nonexpansiveOp_iff hα

end NonexpansiveOp

section OperatorRelations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A $\mu$-strongly monotone and $M$-Lipschitz operator $F : E \to E$ ($\mu, M > 0$) is
$(\mu / M^2)$-cocoercive, i.e., $(1 / L)$-cocoercive with $L = M^2 / \mu$. -/
theorem isCocoercive_of_isStronglyMonotone_of_lipschitz {μ M : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    {F : E → E} (hmono : IsStronglyMonotoneOperator μ F)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ M * ‖x - y‖) :
    IsCocoercive (μ / M ^ 2) F := by
  intro x y
  have hsq : ‖F x - F y‖ ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 := by
    calc ‖F x - F y‖ ^ 2 ≤ (M * ‖x - y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hlip x y) 2
      _ = M ^ 2 * ‖x - y‖ ^ 2 := mul_pow M ‖x - y‖ 2
  have hM2 : (0 : ℝ) < M ^ 2 := sq_pos_of_pos hM
  calc μ / M ^ 2 * ‖F x - F y‖ ^ 2
      ≤ μ / M ^ 2 * (M ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hμ.le hM2.le)
    _ = μ * ‖x - y‖ ^ 2 := by field_simp [hM2.ne']
    _ ≤ ⟪F x - F y, x - y⟫_ℝ := hmono x y

/-- `LipschitzWith` variant of `isCocoercive_of_isStronglyMonotone_of_lipschitz`. -/
theorem isCocoercive_of_isStronglyMonotone_of_lipschitzWith {μ : ℝ} {M : ℝ≥0}
    (hμ : 0 < μ) (hM : 0 < (M : ℝ)) {F : E → E}
    (hmono : IsStronglyMonotoneOperator μ F) (hlip : LipschitzWith M F) :
    IsCocoercive (μ / (M : ℝ) ^ 2) F :=
  isCocoercive_of_isStronglyMonotone_of_lipschitz hμ hM hmono fun x y ↦ by
    simpa only [dist_eq_norm] using hlip.dist_le_mul x y

/-- Squared-norm expansion bound for $T = I - \alpha F$ when $F$ is $(1 / L)$-cocoercive and
$0 \le \alpha \le 2 / L$: $\|T(x) - T(y)\|^2 \le \|x - y\|^2$. -/
theorem norm_nonexpansiveOp_sub_sq_le_of_isCocoercive {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L) {F : E → E} (hF : IsCocoercive (1 / L) F) (x y : E) :
    ‖nonexpansiveOp α F x - nonexpansiveOp α F y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hsub : nonexpansiveOp α F x - nonexpansiveOp α F y = (x - y) - α • (F x - F y) := by
    simp only [nonexpansiveOp_apply, smul_sub]
    abel
  have hexp : ‖(x - y) - α • (F x - F y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * α * ⟪F x - F y, x - y⟫_ℝ + α ^ 2 * ‖F x - F y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) (α • (F x - F y)), real_inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_of_nonneg hα₀, mul_pow]
    ring
  have hcoc : (1 / L) * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := hF x y
  have hαL : α * L ≤ 2 := (le_div_iff₀ hL).mp hα
  have hcoef : α ^ 2 ≤ 2 * α * (1 / L) := by
    have hmul : α * (α * L) ≤ α * 2 := mul_le_mul_of_nonneg_left hαL hα₀
    have hL' : L ≠ 0 := hL.ne'
    calc α ^ 2 = α * (α * L) / L := by field_simp [hL']
      _ ≤ (α * 2) / L := div_le_div_of_nonneg_right hmul hL.le
      _ = 2 * α * (1 / L) := by ring
  rw [hsub, hexp]
  have h1 : 2 * α * ((1 / L) * ‖F x - F y‖ ^ 2) ≤ 2 * α * ⟪F x - F y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoc (by positivity)
  have h2 : α ^ 2 * ‖F x - F y‖ ^ 2 ≤ 2 * α * (1 / L) * ‖F x - F y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  linarith

/-- Norm bound $\|T(x) - T(y)\| \le \|x - y\|$ for $T = I - \alpha F$ with $(1 / L)$-cocoercive
$F$ and $0 \le \alpha \le 2 / L$. -/
theorem norm_nonexpansiveOp_sub_le_of_isCocoercive {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L) {F : E → E} (hF : IsCocoercive (1 / L) F) (x y : E) :
    ‖nonexpansiveOp α F x - nonexpansiveOp α F y‖ ≤ ‖x - y‖ := by
  have h := norm_nonexpansiveOp_sub_sq_le_of_isCocoercive hL hα₀ hα hF x y
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- For $(1 / L)$-cocoercive $F : E \to E$ ($L > 0$) and $0 \le \alpha \le 2 / L$,
the operator $T = I - \alpha F$ is nonexpansive ($1$-Lipschitz). -/
theorem lipschitzWith_one_nonexpansiveOp_of_isCocoercive {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L) {F : E → E} (hF : IsCocoercive (1 / L) F) :
    LipschitzWith 1 (nonexpansiveOp α F) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    norm_nonexpansiveOp_sub_le_of_isCocoercive hL hα₀ hα hF x y

/-- If $T : E \to E$ is nonexpansive ($1$-Lipschitz), then its residual operator $I - T$ is
$(1 / 2)$-cocoercive. -/
theorem isCocoercive_half_sub_of_lipschitzWith_one {T : E → E} (hT : LipschitzWith 1 T) :
    IsCocoercive (1 / 2 : ℝ) (fun x ↦ x - T x) := by
  intro x y
  have hlip : ‖T x - T y‖ ≤ ‖x - y‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x y
  have hsq : ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hdiff : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
  have hexp : ‖(x - y) - (T x - T y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪x - y, T x - T y⟫_ℝ + ‖T x - T y‖ ^ 2 :=
    norm_sub_sq_real (x - y) (T x - T y)
  have hinner : ⟪(x - y) - (T x - T y), x - y⟫_ℝ = ‖x - y‖ ^ 2 - ⟪x - y, T x - T y⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [hdiff, hexp, hinner]
  linarith

/-- On a nontrivial real inner product space, if $F$ is both $\mu$-strongly monotone and
$(1 / L)$-cocoercive with $L > 0$, then $\mu \le L$. -/
theorem le_of_isStronglyMonotone_of_isCocoercive [Nontrivial E] {μ L : ℝ} (hL : 0 < L)
    {F : E → E} (hmono : IsStronglyMonotoneOperator μ F) (hF : IsCocoercive (1 / L) F) :
    μ ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have h1 : μ * ‖x - y‖ ≤ ‖F x - F y‖ := hmono.mul_norm_sub_le x y
  have h2 : ‖F x - F y‖ ≤ L * ‖x - y‖ := by
    have h := hF.norm_sub_le (one_div_pos.mpr hL) x y
    rwa [one_div, inv_inv] at h
  exact le_of_mul_le_mul_right (h1.trans h2) hpos

end OperatorRelations

section MinimaxSaddle

section SaddleDef

variable {E₁ E₂ : Type*} [Neg E₂]

/-- Saddle gradient operator $\mathbb{F}(u, v) = (\nabla_u \Phi(u, v), -\nabla_v \Phi(u, v))$
on the $L^2$ product space `WithLp 2 (E₁ × E₂)` (`arxiv.tex`, line 267). -/
def saddleOp (gradU : E₁ × E₂ → E₁) (gradV : E₁ × E₂ → E₂)
    (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (gradU z.ofLp, -gradV z.ofLp)

/-- Definitional expansion of `saddleOp`. -/
theorem saddleOp_def (gradU : E₁ × E₂ → E₁) (gradV : E₁ × E₂ → E₂)
    (z : WithLp 2 (E₁ × E₂)) :
    saddleOp gradU gradV z = WithLp.toLp 2 (gradU z.ofLp, -gradV z.ofLp) :=
  rfl

/-- Evaluation of `saddleOp`. -/
@[simp, grind =]
theorem saddleOp_apply (gradU : E₁ × E₂ → E₁) (gradV : E₁ × E₂ → E₂)
    (z : WithLp 2 (E₁ × E₂)) :
    saddleOp gradU gradV z = WithLp.toLp 2 (gradU z.ofLp, -gradV z.ofLp) :=
  rfl

end SaddleDef

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- For a $\mu$-strongly-convex–$\mu$-strongly-concave objective
$\Phi : E_1 \times E_2 \to \mathbb{R}$,
its saddle gradient operator $\mathbb{F}(u, v) = (\nabla_u \Phi(u, v), -\nabla_v \Phi(u, v))$
is $\mu$-strongly monotone (`arxiv.tex`, lines 265–269). -/
theorem isStronglyMonotoneOperator_saddleOp [CompleteSpace E₁] [CompleteSpace E₂]
    {μ : ℝ} {Φ : E₁ × E₂ → ℝ} {gradU : E₁ × E₂ → E₁} {gradV : E₁ × E₂ → E₂}
    (hconv : ∀ v : E₂, StrongConvexOn Set.univ μ (fun u : E₁ ↦ Φ (u, v)))
    (hconc : ∀ u : E₁, StrongConcaveOn Set.univ μ (fun v : E₂ ↦ Φ (u, v)))
    (hgradU : ∀ (u : E₁) (v : E₂), HasGradientAt (fun u' ↦ Φ (u', v)) (gradU (u, v)) u)
    (hgradV : ∀ (u : E₁) (v : E₂), HasGradientAt (fun v' ↦ Φ (u, v')) (gradV (u, v)) v) :
    IsStronglyMonotoneOperator μ (saddleOp gradU gradV) := by
  intro z₁ z₂
  set u₁ := z₁.ofLp.1
  set v₁ := z₁.ofLp.2
  set u₂ := z₂.ofLp.1
  set v₂ := z₂.ofLp.2
  have hu12 := (hconv v₁).add_add_le_of_hasFDerivWithinAt (Set.mem_univ u₁) (Set.mem_univ u₂)
    (hgradU u₁ v₁).hasFDerivAt.hasFDerivWithinAt
  have hu21 := (hconv v₂).add_add_le_of_hasFDerivWithinAt (Set.mem_univ u₂) (Set.mem_univ u₁)
    (hgradU u₂ v₂).hasFDerivAt.hasFDerivWithinAt
  have hneg1 : StrongConvexOn Set.univ μ (fun v ↦ -Φ (u₁, v)) :=
    UniformConcaveOn.neg (hconc u₁)
  have hneg2 : StrongConvexOn Set.univ μ (fun v ↦ -Φ (u₂, v)) :=
    UniformConcaveOn.neg (hconc u₂)
  have hv12 := hneg1.add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ v₁) (Set.mem_univ v₂) ((hgradV u₁ v₁).hasFDerivAt.neg).hasFDerivWithinAt
  have hv21 := hneg2.add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ v₂) (Set.mem_univ v₁) ((hgradV u₂ v₂).hasFDerivAt.neg).hasFDerivWithinAt
  simp only [neg_apply, InnerProductSpace.toDual_apply_apply] at hu12 hu21 hv12 hv21
  have hu_norm : ‖u₂ - u₁‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by rw [norm_sub_rev]
  have hv_norm : ‖v₂ - v₁‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by rw [norm_sub_rev]
  have hu_lin : ⟪gradU (u₁, v₁), u₂ - u₁⟫_ℝ + ⟪gradU (u₂, v₂), u₁ - u₂⟫_ℝ =
      -⟪gradU (u₁, v₁) - gradU (u₂, v₂), u₁ - u₂⟫_ℝ := by
    have hneg : u₂ - u₁ = -(u₁ - u₂) := by abel
    rw [hneg, inner_neg_right, inner_sub_left]
    ring
  have hv_lin : -⟪gradV (u₁, v₁), v₂ - v₁⟫_ℝ + -⟪gradV (u₂, v₂), v₁ - v₂⟫_ℝ =
      -⟪-gradV (u₁, v₁) - (-gradV (u₂, v₂)), v₁ - v₂⟫_ℝ := by
    have hneg : v₂ - v₁ = -(v₁ - v₂) := by abel
    rw [hneg, inner_neg_right, inner_sub_left]
    simp only [inner_neg_left]
    ring
  have hinner : ⟪saddleOp gradU gradV z₁ - saddleOp gradU gradV z₂, z₁ - z₂⟫_ℝ =
      ⟪gradU (u₁, v₁) - gradU (u₂, v₂), u₁ - u₂⟫_ℝ +
        ⟪-gradV (u₁, v₁) - (-gradV (u₂, v₂)), v₁ - v₂⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    rfl
  have hnorm_sq : ‖z₁ - z₂‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq,
      u₁, v₁, u₂, v₂]
  rw [hu_norm] at hu12
  rw [hv_norm] at hv12
  have h1 : Φ (u₁, v₁) + Φ (u₂, v₂) +
      (⟪gradU (u₁, v₁), u₂ - u₁⟫_ℝ + ⟪gradU (u₂, v₂), u₁ - u₂⟫_ℝ) +
      μ * ‖u₁ - u₂‖ ^ 2 ≤ Φ (u₂, v₁) + Φ (u₁, v₂) := by
    linarith [add_le_add hu12 hu21]
  have h2 : -(Φ (u₁, v₁) + Φ (u₂, v₂)) +
      (-⟪gradV (u₁, v₁), v₂ - v₁⟫_ℝ + -⟪gradV (u₂, v₂), v₁ - v₂⟫_ℝ) +
      μ * ‖v₁ - v₂‖ ^ 2 ≤ -(Φ (u₁, v₂) + Φ (u₂, v₁)) := by
    linarith [add_le_add hv12 hv21]
  rw [hinner, hnorm_sq, mul_add]
  linarith

/-- For a convex–concave objective $\Phi : E_1 \times E_2 \to \mathbb{R}$, its saddle gradient
operator $\mathbb{F}(u, v) = (\nabla_u \Phi(u, v), -\nabla_v \Phi(u, v))$ is monotone
(`arxiv.tex`, lines 265–269). -/
theorem isMonotoneOperator_saddleOp [CompleteSpace E₁] [CompleteSpace E₂]
    {Φ : E₁ × E₂ → ℝ} {gradU : E₁ × E₂ → E₁} {gradV : E₁ × E₂ → E₂}
    (hconv : ∀ v : E₂, ConvexOn ℝ Set.univ (fun u : E₁ ↦ Φ (u, v)))
    (hconc : ∀ u : E₁, ConcaveOn ℝ Set.univ (fun v : E₂ ↦ Φ (u, v)))
    (hgradU : ∀ (u : E₁) (v : E₂), HasGradientAt (fun u' ↦ Φ (u', v)) (gradU (u, v)) u)
    (hgradV : ∀ (u : E₁) (v : E₂), HasGradientAt (fun v' ↦ Φ (u, v')) (gradV (u, v)) v) :
    IsMonotoneOperator (saddleOp gradU gradV) := by
  have hsc : ∀ v : E₂, StrongConvexOn Set.univ 0 (fun u : E₁ ↦ Φ (u, v)) := fun v ↦
    strongConvexOn_zero.mpr (hconv v)
  have hscv : ∀ u : E₁, StrongConcaveOn Set.univ 0 (fun v : E₂ ↦ Φ (u, v)) := fun u ↦ by
    have hneg : StrongConvexOn Set.univ 0 (fun v : E₂ ↦ -Φ (u, v)) :=
      strongConvexOn_zero.mpr (hconc u).neg
    have h : StrongConcaveOn Set.univ 0 (fun v : E₂ ↦ - -Φ (u, v)) :=
      UniformConvexOn.neg hneg
    simpa only [neg_neg] using h
  have hmono := isStronglyMonotoneOperator_saddleOp hsc hscv hgradU hgradV
  intro z₁ z₂
  simpa only [zero_mul] using hmono z₁ z₂

/-- If the joint gradient $(\nabla_u \Phi, \nabla_v \Phi)$ is $M$-Lipschitz on
`WithLp 2 (E₁ × E₂)`, then the saddle operator `saddleOp gradU gradV` is $M$-Lipschitz. -/
theorem lipschitz_saddleOp {M : ℝ} {gradU : E₁ × E₂ → E₁} {gradV : E₁ × E₂ → E₂}
    (hlip : ∀ z₁ z₂ : WithLp 2 (E₁ × E₂),
      ‖WithLp.toLp 2 (gradU z₁.ofLp, gradV z₁.ofLp) -
        WithLp.toLp 2 (gradU z₂.ofLp, gradV z₂.ofLp)‖ ≤ M * ‖z₁ - z₂‖)
    (z₁ z₂ : WithLp 2 (E₁ × E₂)) :
    ‖saddleOp gradU gradV z₁ - saddleOp gradU gradV z₂‖ ≤ M * ‖z₁ - z₂‖ := by
  have hnorm : ‖saddleOp gradU gradV z₁ - saddleOp gradU gradV z₂‖ =
      ‖WithLp.toLp 2 (gradU z₁.ofLp, gradV z₁.ofLp) -
        WithLp.toLp 2 (gradU z₂.ofLp, gradV z₂.ofLp)‖ := by
    have hsq : ‖saddleOp gradU gradV z₁ - saddleOp gradU gradV z₂‖ ^ 2 =
        ‖WithLp.toLp 2 (gradU z₁.ofLp, gradV z₁.ofLp) -
          WithLp.toLp 2 (gradU z₂.ofLp, gradV z₂.ofLp)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [saddleOp_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
        real_inner_self_eq_norm_sq]
      rw [show -gradV z₁.ofLp - -gradV z₂.ofLp = -(gradV z₁.ofLp - gradV z₂.ofLp) by abel,
        norm_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm]
  exact hlip z₁ z₂

/-- If $\Phi$ is $\mu$-strongly-convex–$\mu$-strongly-concave ($\mu > 0$) with $M$-Lipschitz
gradient ($M > 0$), then `saddleOp gradU gradV` is $(\mu / M^2)$-cocoercive. -/
theorem isCocoercive_saddleOp [CompleteSpace E₁] [CompleteSpace E₂]
    {μ M : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    {Φ : E₁ × E₂ → ℝ} {gradU : E₁ × E₂ → E₁} {gradV : E₁ × E₂ → E₂}
    (hconv : ∀ v : E₂, StrongConvexOn Set.univ μ (fun u : E₁ ↦ Φ (u, v)))
    (hconc : ∀ u : E₁, StrongConcaveOn Set.univ μ (fun v : E₂ ↦ Φ (u, v)))
    (hgradU : ∀ (u : E₁) (v : E₂), HasGradientAt (fun u' ↦ Φ (u', v)) (gradU (u, v)) u)
    (hgradV : ∀ (u : E₁) (v : E₂), HasGradientAt (fun v' ↦ Φ (u, v')) (gradV (u, v)) v)
    (hlip : ∀ z₁ z₂ : WithLp 2 (E₁ × E₂),
      ‖WithLp.toLp 2 (gradU z₁.ofLp, gradV z₁.ofLp) -
        WithLp.toLp 2 (gradU z₂.ofLp, gradV z₂.ofLp)‖ ≤ M * ‖z₁ - z₂‖) :
    IsCocoercive (μ / M ^ 2) (saddleOp gradU gradV) :=
  isCocoercive_of_isStronglyMonotone_of_lipschitz hμ hM
    (isStronglyMonotoneOperator_saddleOp hconv hconc hgradU hgradV)
    (lipschitz_saddleOp hlip)

end MinimaxSaddle

section ContractionFactor

/-- Contraction factor $\gamma(\alpha, \mu, L) = \sqrt{1 - \alpha \mu (2 - \alpha L)}$ for
$T = I - \alpha F$ when $F$ is $(1 / L)$-cocoercive and $\mu$-strongly monotone. -/
noncomputable def contractionFactor (α μ L : ℝ) : ℝ :=
  Real.sqrt (1 - α * μ * (2 - α * L))

/-- Definitional expansion of `contractionFactor`. -/
theorem contractionFactor_def (α μ L : ℝ) :
    contractionFactor α μ L = Real.sqrt (1 - α * μ * (2 - α * L)) :=
  rfl

/-- The contraction factor is always nonnegative. -/
theorem contractionFactor_nonneg (α μ L : ℝ) : 0 ≤ contractionFactor α μ L :=
  Real.sqrt_nonneg _

/-- Whenever $\mu \le L$ and $0 \le \alpha \le 2 / L$ (with $L > 0$),
$0 \le 1 - \alpha \mu (2 - \alpha L)$. -/
theorem one_sub_mul_nonneg_of_le {α μ L : ℝ} (hL : 0 < L) (hμL : μ ≤ L)
    (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L) :
    0 ≤ 1 - α * μ * (2 - α * L) := by
  have h2 : 0 ≤ 2 - α * L := by
    have : α * L ≤ 2 := (le_div_iff₀ hL).mp hα
    linarith
  have hmul : α * μ * (2 - α * L) ≤ α * L * (2 - α * L) := by
    have h1 : α * μ ≤ α * L := mul_le_mul_of_nonneg_left hμL hα₀
    exact mul_le_mul_of_nonneg_right h1 h2
  have hsq : 0 ≤ (1 - α * L) ^ 2 := sq_nonneg (1 - α * L)
  have hid : 1 - α * L * (2 - α * L) = (1 - α * L) ^ 2 := by ring
  linarith

/-- For $0 < \alpha < 2 / L$ and $\mu > 0$, $1 - \alpha \mu (2 - \alpha L) < 1$. -/
theorem one_sub_mul_lt_one {α μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hα : α < 2 / L) :
    1 - α * μ * (2 - α * L) < 1 := by
  have h2 : 0 < 2 - α * L := by
    have : α * L < 2 := (lt_div_iff₀ hL).mp hα
    linarith
  have hpos : 0 < α * μ * (2 - α * L) := by positivity
  linarith

/-- For $0 < \alpha < 2 / L$ and $\mu, L > 0$, `contractionFactor α μ L < 1`. -/
theorem contractionFactor_lt_one {α μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hα : α < 2 / L) :
    contractionFactor α μ L < 1 := by
  rw [contractionFactor_def, Real.sqrt_lt' one_pos, one_pow]
  exact one_sub_mul_lt_one hL hμ hα₀ hα

/-- Square of `contractionFactor` when $1 - \alpha \mu (2 - \alpha L) \ge 0$. -/
theorem contractionFactor_sq {α μ L : ℝ} (h : 0 ≤ 1 - α * μ * (2 - α * L)) :
    contractionFactor α μ L ^ 2 = 1 - α * μ * (2 - α * L) :=
  Real.sq_sqrt h

/-- At $\alpha = 1 / L$, $1 - \alpha \mu (2 - \alpha L) = 1 - \mu / L$. -/
theorem contractionFactor_inv_sq_arg {μ L : ℝ} (hL : L ≠ 0) :
    1 - (1 / L) * μ * (2 - (1 / L) * L) = 1 - μ / L := by
  field_simp [hL]
  ring

/-- At $\alpha = 1 / L$, `contractionFactor (1 / L) μ L = Real.sqrt (1 - μ / L)`. -/
theorem contractionFactor_inv_eq {μ L : ℝ} (hL : L ≠ 0) :
    contractionFactor (1 / L) μ L = Real.sqrt (1 - μ / L) := by
  rw [contractionFactor_def, contractionFactor_inv_sq_arg hL]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared contraction inequality for $T = I - \alpha F$ when $F$ is $(1 / L)$-cocoercive and
$\mu$-strongly monotone with $0 < \alpha < 2 / L$:
$\|T(x) - T(y)\|^2 \le (1 - \alpha \mu (2 - \alpha L)) \|x - y\|^2$. -/
theorem norm_nonexpansiveOp_sub_sq_le_of_isCocoercive_of_isStronglyMonotone
    {L μ α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L)
    {F : E → E} (hF : IsCocoercive (1 / L) F) (hmono : IsStronglyMonotoneOperator μ F)
    (x y : E) :
    ‖nonexpansiveOp α F x - nonexpansiveOp α F y‖ ^ 2 ≤
      (1 - α * μ * (2 - α * L)) * ‖x - y‖ ^ 2 := by
  have hsub : nonexpansiveOp α F x - nonexpansiveOp α F y = (x - y) - α • (F x - F y) := by
    simp only [nonexpansiveOp_apply, smul_sub]
    abel
  have hexp : ‖(x - y) - α • (F x - F y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * α * ⟪F x - F y, x - y⟫_ℝ + α ^ 2 * ‖F x - F y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) (α • (F x - F y)), real_inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_of_nonneg hα₀, mul_pow]
    ring
  have hcoc : ‖F x - F y‖ ^ 2 ≤ L * ⟪F x - F y, x - y⟫_ℝ := by
    have h := hF x y
    have h' := mul_le_mul_of_nonneg_left h hL.le
    have hL' : L ≠ 0 := hL.ne'
    have hcancel : L * (1 / L * ‖F x - F y‖ ^ 2) = ‖F x - F y‖ ^ 2 := by field_simp [hL']
    linarith
  have h2 : 0 ≤ 2 - α * L := by
    have : α * L ≤ 2 := (le_div_iff₀ hL).mp hα
    linarith
  have hstep1 : ‖(x - y) - α • (F x - F y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - α * (2 - α * L) * ⟪F x - F y, x - y⟫_ℝ := by
    rw [hexp]
    have hα2 : α ^ 2 * ‖F x - F y‖ ^ 2 ≤ α ^ 2 * (L * ⟪F x - F y, x - y⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
    linarith
  have hstep2 : α * (2 - α * L) * (μ * ‖x - y‖ ^ 2) ≤
      α * (2 - α * L) * ⟪F x - F y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hmono x y) (mul_nonneg hα₀ h2)
  rw [hsub]
  linarith

/-- Norm contraction bound $\|T(x) - T(y)\| \le \gamma \|x - y\|$ with
$\gamma = \sqrt{1 - \alpha \mu (2 - \alpha L)}$ for $T = I - \alpha F$ when $F$ is
$(1 / L)$-cocoercive and $\mu$-strongly monotone ($0 \le \alpha \le 2 / L$). -/
theorem norm_nonexpansiveOp_sub_le_contractionFactor
    {L μ α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L)
    {F : E → E} (hF : IsCocoercive (1 / L) F) (hmono : IsStronglyMonotoneOperator μ F)
    (x y : E) :
    ‖nonexpansiveOp α F x - nonexpansiveOp α F y‖ ≤ contractionFactor α μ L * ‖x - y‖ := by
  have hsq := norm_nonexpansiveOp_sub_sq_le_of_isCocoercive_of_isStronglyMonotone
    hL hα₀ hα hF hmono x y
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have harg_nonneg : 0 ≤ 1 - α * μ * (2 - α * L) := by
      by_contra hneg
      push Not at hneg
      have : (1 - α * μ * (2 - α * L)) * ‖x - y‖ ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hneg hpos
      linarith [sq_nonneg ‖nonexpansiveOp α F x - nonexpansiveOp α F y‖]
    have hsq' : ‖nonexpansiveOp α F x - nonexpansiveOp α F y‖ ^ 2 ≤
        (contractionFactor α μ L * ‖x - y‖) ^ 2 := by
      rw [mul_pow, contractionFactor_sq harg_nonneg]
      exact hsq
    have habs := sq_le_sq.mp hsq'
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (contractionFactor_nonneg _ _ _) (norm_nonneg _))] at habs

end ContractionFactor

end Papers.arxiv_2608_12043
