module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

/-!
# Monotone Operator Pairs and Warped Resolvents

This module formalizes the operator-pair monotonicity concepts and warped-resolvent theory from
Section 2 of `arXiv:2601.12738v1` on real inner product and Hilbert spaces:

1. **Set-valued fixed-point set**: `fixedPointSet` and its specialization to `Function.fixedPoints`
   on single-valued lifts `ofFun`.
2. **Monotone and strongly monotone pairs of operators**: global predicates `IsMonotonePair` and
   `IsStronglyMonotonePair`, the domain-restricted predicate `IsStronglyMonotonePairOn`, symmetry,
   positive scalar multiplication, specialization to `(F, ofFun id)` recovering `IsSetMonotone` and
   `IsSetStronglyMonotone`, and uniqueness of zeros under strong pair monotonicity.
3. **Warped resolvents and well-definedness**: `IsWellDefinedWarpedResolvent`, the relational
   warped resolvent `setWarpedResolvent`, the single-valued `warpedResolvent`, unique inclusion
   characterizations, fixed-point identification with `zeroSet`, strong pair monotonicity and
   disjoint injectivity of `γ F + v` when `v⁻¹` is Lipschitz continuous, and full Hilbert-space
   well-definedness when `F` is continuous single-valued and `v` is a continuous linear equivalence.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- Fixed-point set: `fixedPointSet`, `fixedPointSet_def`, `mem_fixedPointSet_iff`,
  `fixedPointSet_ofFun`.
- Monotone and strongly monotone pairs: `IsMonotonePair`, `isMonotonePair_def`,
  `isMonotonePair_iff`, `IsMonotonePair.symm`, `isMonotonePair_comm`, `isMonotonePair_ofFun_iff`,
  `isMonotonePair_ofFun_id_iff`, `IsMonotonePair.opSmul_left`, `IsMonotonePair.opSmul_right`,
  `IsStronglyMonotonePair`, `isStronglyMonotonePair_def`, `isStronglyMonotonePair_iff`,
  `IsStronglyMonotonePair.pos`, `IsStronglyMonotonePair.le_inner`,
  `IsStronglyMonotonePair.isMonotonePair`, `IsStronglyMonotonePair.symm`,
  `isStronglyMonotonePair_ofFun_id_iff`, `IsStronglyMonotonePair.opSmul_left`,
  `IsStronglyMonotonePair.opSmul_right`, `IsStronglyMonotonePair.eq_of_mem_zeroSet`,
  `IsStronglyMonotonePair.subsingleton_zeroSet_of_ofFun`, `IsStronglyMonotonePairOn`,
  `isStronglyMonotonePairOn_def`, `isStronglyMonotonePairOn_iff`, `IsStronglyMonotonePairOn.pos`,
  `IsStronglyMonotonePairOn.le_inner`, `IsStronglyMonotonePairOn.mono`,
  `isStronglyMonotonePairOn_univ_iff`, `IsStronglyMonotonePairOn.eq_of_mem_zeroSet`.
- Warped resolvents: `IsWellDefinedWarpedResolvent`, `isWellDefinedWarpedResolvent_def`,
  `isWellDefinedWarpedResolvent_iff`, `setWarpedResolvent`, `setWarpedResolvent_def`,
  `mem_setWarpedResolvent_iff`, `mem_setWarpedResolvent_iff_sub`, `warpedResolvent`,
  `warpedResolvent_def`, `warpedResolvent_eq_zero_of_not_exists`,
  `IsWellDefinedWarpedResolvent.existsUnique_mem_opAdd`,
  `IsWellDefinedWarpedResolvent.existsUnique_mem`,
  `IsWellDefinedWarpedResolvent.warpedResolvent_mem_opAdd`,
  `IsWellDefinedWarpedResolvent.sub_warpedResolvent_mem`,
  `IsWellDefinedWarpedResolvent.eq_warpedResolvent_iff_mem_opAdd`,
  `IsWellDefinedWarpedResolvent.eq_warpedResolvent_iff`,
  `IsWellDefinedWarpedResolvent.setWarpedResolvent_eq_singleton`,
  `IsWellDefinedWarpedResolvent.warpedResolvent_eq_self_iff_mem_zeroSet`,
  `IsWellDefinedWarpedResolvent.fixedPoints_warpedResolvent`,
  `inv_mul_norm_sub_le_of_lipschitzWith_symm`,
  `IsMonotonePair.isStronglyMonotonePair_opAdd_opSmul_of_norm_sub_le`,
  `IsMonotonePair.isDisjointlyInjective_opAdd_opSmul_of_norm_sub_le`,
  `IsMonotonePair.isWellDefinedWarpedResolvent_opSmul_of_continuous`,
  `IsStronglyMonotonePair.isDisjointlyInjective_opAdd_opSmul`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 2):
- Operator notation (lines 259–269): `effectiveDomain`, `operatorRange`, `graph`, `zeroSet`,
  `opInv` (imported from `PaperLib.Optimization.MonotoneOperator.ResolventCalculus`), and
  `fixedPointSet`, `fixedPointSet_ofFun`.
- Monotonicity and $\alpha$-strong monotonicity of pairs (`\label{strong}`, lines 278–307):
  `IsMonotonePair`, `isMonotonePair_ofFun_id_iff`, `IsStronglyMonotonePair`,
  `isStronglyMonotonePair_ofFun_id_iff`, `IsStronglyMonotonePair.eq_of_mem_zeroSet`,
  `IsStronglyMonotonePairOn`.
- Warped resolvent and well-definedness (`\label{wa}`, lines 310–353):
  `IsWellDefinedWarpedResolvent`, `setWarpedResolvent`, `warpedResolvent`,
  `IsWellDefinedWarpedResolvent.existsUnique_mem`,
  `IsWellDefinedWarpedResolvent.sub_warpedResolvent_mem`,
  `IsWellDefinedWarpedResolvent.eq_warpedResolvent_iff`,
  `IsWellDefinedWarpedResolvent.setWarpedResolvent_eq_singleton`,
  `IsWellDefinedWarpedResolvent.fixedPoints_warpedResolvent`,
  `inv_mul_norm_sub_le_of_lipschitzWith_symm`,
  `IsMonotonePair.isStronglyMonotonePair_opAdd_opSmul_of_norm_sub_le`,
  `IsMonotonePair.isDisjointlyInjective_opAdd_opSmul_of_norm_sub_le`,
  `IsMonotonePair.isWellDefinedWarpedResolvent_opSmul_of_continuous`,
  `IsStronglyMonotonePair.isDisjointlyInjective_opAdd_opSmul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### Set-Valued Fixed-Point Set -/

section FixedPointSet

variable {α : Type*}

/-- The fixed-point set $\mathrm{Fix}(F) = \{x \mid x \in F(x)\}$ of a set-valued operator
$F : \alpha \to \mathcal{P}(\alpha)$. -/
def fixedPointSet (F : α → Set α) : Set α := {x | x ∈ F x}

/-- Definitional unfolding of `fixedPointSet`. -/
theorem fixedPointSet_def (F : α → Set α) : fixedPointSet F = {x | x ∈ F x} := rfl

@[simp, grind =]
theorem mem_fixedPointSet_iff {F : α → Set α} {x : α} :
    x ∈ fixedPointSet F ↔ x ∈ F x := Iff.rfl

@[simp]
theorem fixedPointSet_ofFun (f : α → α) :
    fixedPointSet (ofFun f) = Function.fixedPoints f := by
  ext x
  simp [Function.IsFixedPt, eq_comm]

end FixedPointSet

/-! ### Monotone and Strongly Monotone Pairs of Operators -/

section MonotonePairs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two set-valued operators $F_1, F_2 : H \to \mathcal{P}(H)$ on a real inner product space form a
*monotone pair* if $\langle x_1 - y_1, x_2 - y_2 \rangle \ge 0$ for all $x, y \in H$,
$x_1 \in F_1(x)$, $y_1 \in F_1(y)$, $x_2 \in F_2(x)$, and $y_2 \in F_2(y)$. -/
def IsMonotonePair (F₁ F₂ : H → Set H) : Prop :=
  ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
    x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → 0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ

/-- Definitional unfolding of `IsMonotonePair`. -/
theorem isMonotonePair_def (F₁ F₂ : H → Set H) :
    IsMonotonePair F₁ F₂ =
      ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → 0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ :=
  rfl

@[simp, grind =]
theorem isMonotonePair_iff {F₁ F₂ : H → Set H} :
    IsMonotonePair F₁ F₂ ↔
      ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → 0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ :=
  Iff.rfl

/-- Symmetry of pair monotonicity: if $(F_1, F_2)$ is a monotone pair, then $(F_2, F_1)$ is a
monotone pair. -/
theorem IsMonotonePair.symm {F₁ F₂ : H → Set H} (h : IsMonotonePair F₁ F₂) :
    IsMonotonePair F₂ F₁ :=
  fun _ _ _ _ _ _ hx₂ hy₂ hx₁ hy₁ ↦ by
    rw [real_inner_comm]
    exact h hx₁ hy₁ hx₂ hy₂

/-- Pair monotonicity is symmetric in its two operator arguments. -/
theorem isMonotonePair_comm {F₁ F₂ : H → Set H} :
    IsMonotonePair F₁ F₂ ↔ IsMonotonePair F₂ F₁ :=
  ⟨IsMonotonePair.symm, IsMonotonePair.symm⟩

/-- Pair monotonicity of single-valued lifts `(ofFun f₁, ofFun f₂)` reduces to pointwise
nonnegativity of $\langle f_1(x) - f_1(y), f_2(x) - f_2(y) \rangle$. -/
theorem isMonotonePair_ofFun_iff {f₁ f₂ : H → H} :
    IsMonotonePair (ofFun f₁) (ofFun f₂) ↔ ∀ x y : H, 0 ≤ ⟪f₁ x - f₁ y, f₂ x - f₂ y⟫_ℝ := by
  simp only [isMonotonePair_iff, mem_ofFun_iff]
  exact ⟨fun h x y ↦ h rfl rfl rfl rfl,
    fun h _ _ _ _ _ _ hx₁ hy₁ hx₂ hy₂ ↦ by subst hx₁ hy₁ hx₂ hy₂; exact h _ _⟩

/-- A pair $(F, \mathrm{Id})$ is monotone if and only if $F$ is a monotone set-valued operator. -/
theorem isMonotonePair_ofFun_id_iff {F : H → Set H} :
    IsMonotonePair F (ofFun id) ↔ IsSetMonotone F := by
  simp only [isMonotonePair_iff, isSetMonotone_iff, mem_ofFun_iff, id_eq]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ ↦ ?_⟩
  · rw [real_inner_comm]
    exact h hu hv rfl rfl
  · subst hx₂ hy₂
    rw [real_inner_comm]
    exact h hx₁ hy₁

/-- Scaling the first component of a monotone pair by $c \ge 0$ preserves pair monotonicity. -/
theorem IsMonotonePair.opSmul_left {F₁ F₂ : H → Set H} (h : IsMonotonePair F₁ F₂)
    {c : ℝ} (hc : 0 ≤ c) : IsMonotonePair (opSmul c F₁) F₂ := by
  rintro x y _ _ x₂ y₂ ⟨x₁, hx₁, rfl⟩ ⟨y₁, hy₁, rfl⟩ hx₂ hy₂
  rw [← smul_sub, real_inner_smul_left]
  exact mul_nonneg hc (h hx₁ hy₁ hx₂ hy₂)

/-- Scaling the second component of a monotone pair by $c \ge 0$ preserves pair monotonicity. -/
theorem IsMonotonePair.opSmul_right {F₁ F₂ : H → Set H} (h : IsMonotonePair F₁ F₂)
    {c : ℝ} (hc : 0 ≤ c) : IsMonotonePair F₁ (opSmul c F₂) :=
  (h.symm.opSmul_left hc).symm

/-- Given $\alpha \in \mathbb{R}$, two set-valued operators $F_1, F_2 : H \to \mathcal{P}(H)$ form
an *$\alpha$-strongly monotone pair* if $\alpha > 0$ and
$\alpha \|x - y\|^2 \le \langle x_1 - y_1, x_2 - y_2 \rangle$ whenever $x_1 \in F_1(x)$,
$y_1 \in F_1(y)$, $x_2 \in F_2(x)$, and $y_2 \in F_2(y)$. -/
def IsStronglyMonotonePair (α : ℝ) (F₁ F₂ : H → Set H) : Prop :=
  0 < α ∧ ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
    x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ

/-- Definitional unfolding of `IsStronglyMonotonePair`. -/
theorem isStronglyMonotonePair_def (α : ℝ) (F₁ F₂ : H → Set H) :
    IsStronglyMonotonePair α F₁ F₂ =
      (0 < α ∧ ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y →
          α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem isStronglyMonotonePair_iff {α : ℝ} {F₁ F₂ : H → Set H} :
    IsStronglyMonotonePair α F₁ F₂ ↔
      0 < α ∧ ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y →
          α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ :=
  Iff.rfl

/-- Positivity of the modulus $\alpha$ for an $\alpha$-strongly monotone pair. -/
theorem IsStronglyMonotonePair.pos {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) : 0 < α :=
  h.1

/-- Pointwise quadratic lower bound of an $\alpha$-strongly monotone pair. -/
theorem IsStronglyMonotonePair.le_inner {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) {x y x₁ y₁ x₂ y₂ : H}
    (hx₁ : x₁ ∈ F₁ x) (hy₁ : y₁ ∈ F₁ y) (hx₂ : x₂ ∈ F₂ x) (hy₂ : y₂ ∈ F₂ y) :
    α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ :=
  h.2 hx₁ hy₁ hx₂ hy₂

/-- Every $\alpha$-strongly monotone pair of operators is a monotone pair. -/
theorem IsStronglyMonotonePair.isMonotonePair {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) : IsMonotonePair F₁ F₂ :=
  fun _ _ _ _ _ _ hx₁ hy₁ hx₂ hy₂ ↦
    (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.le_inner hx₁ hy₁ hx₂ hy₂)

/-- Symmetry of strong pair monotonicity. -/
theorem IsStronglyMonotonePair.symm {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) : IsStronglyMonotonePair α F₂ F₁ :=
  ⟨h.pos, fun _ _ _ _ _ _ hx₂ hy₂ hx₁ hy₁ ↦ by
    rw [real_inner_comm]
    exact h.le_inner hx₁ hy₁ hx₂ hy₂⟩

/-- A pair $(F, \mathrm{Id})$ is $\alpha$-strongly monotone if and only if $\alpha > 0$ and $F$ is
$\alpha$-strongly monotone as a set-valued operator. -/
theorem isStronglyMonotonePair_ofFun_id_iff {α : ℝ} {F : H → Set H} :
    IsStronglyMonotonePair α F (ofFun id) ↔ 0 < α ∧ IsSetStronglyMonotone α F := by
  simp only [isStronglyMonotonePair_iff, isSetStronglyMonotone_iff, mem_ofFun_iff, id_eq]
  refine and_congr_right' ⟨fun h x y u v hu hv ↦ ?_, fun h x y x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ ↦ ?_⟩
  · rw [real_inner_comm]
    exact h hu hv rfl rfl
  · subst hx₂ hy₂
    rw [real_inner_comm]
    exact h hx₁ hy₁

/-- Scaling the first component of an $\alpha$-strongly monotone pair by $c > 0$ yields a
$(c \alpha)$-strongly monotone pair. -/
theorem IsStronglyMonotonePair.opSmul_left {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) {c : ℝ} (hc : 0 < c) :
    IsStronglyMonotonePair (c * α) (opSmul c F₁) F₂ := by
  refine ⟨mul_pos hc h.pos, ?_⟩
  rintro x y _ _ x₂ y₂ ⟨x₁, hx₁, rfl⟩ ⟨y₁, hy₁, rfl⟩ hx₂ hy₂
  rw [← smul_sub, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.le_inner hx₁ hy₁ hx₂ hy₂) hc.le

/-- Scaling the second component of an $\alpha$-strongly monotone pair by $c > 0$ yields a
$(c \alpha)$-strongly monotone pair. -/
theorem IsStronglyMonotonePair.opSmul_right {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) {c : ℝ} (hc : 0 < c) :
    IsStronglyMonotonePair (c * α) F₁ (opSmul c F₂) :=
  (h.symm.opSmul_left hc).symm

/-- Uniqueness of zeros in $\mathrm{dom}(F_2)$ under strong pair monotonicity: if $(F_1, F_2)$ is
$\alpha$-strongly monotone, $x_1, x_2 \in \mathrm{zer}(F_1)$, and $F_2(x_1), F_2(x_2)$ are nonempty,
then $x_1 = x_2$. -/
theorem IsStronglyMonotonePair.eq_of_mem_zeroSet {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsStronglyMonotonePair α F₁ F₂) {x₁ x₂ : H}
    (hx₁ : x₁ ∈ zeroSet F₁) (hx₂ : x₂ ∈ zeroSet F₁)
    (hne₁ : (F₂ x₁).Nonempty) (hne₂ : (F₂ x₂).Nonempty) :
    x₁ = x₂ := by
  obtain ⟨u₁, hu₁⟩ := hne₁
  obtain ⟨u₂, hu₂⟩ := hne₂
  have hineq := h.le_inner hx₁ hx₂ hu₁ hu₂
  rw [sub_self, inner_zero_left] at hineq
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hineq h.pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

/-- If $(F, v)$ is strongly monotone for a single-valued map $v : H \to H$, then $\mathrm{zer}(F)$
contains at most one point. -/
theorem IsStronglyMonotonePair.subsingleton_zeroSet_of_ofFun {α : ℝ} {F : H → Set H} {v : H → H}
    (h : IsStronglyMonotonePair α F (ofFun v)) : (zeroSet F).Subsingleton :=
  fun _ hx₁ _ hx₂ ↦ h.eq_of_mem_zeroSet hx₁ hx₂ ⟨v _, rfl⟩ ⟨v _, rfl⟩

/-- Domain-restricted $\alpha$-strong pair monotonicity on a subset $U \subseteq H$: $\alpha > 0$
and $\alpha \|x - y\|^2 \le \langle x_1 - y_1, x_2 - y_2 \rangle$ for all $x, y \in U$,
$x_1 \in F_1(x)$, $y_1 \in F_1(y)$, $x_2 \in F_2(x)$, and $y_2 \in F_2(y)$. -/
def IsStronglyMonotonePairOn (α : ℝ) (F₁ F₂ : H → Set H) (U : Set H) : Prop :=
  0 < α ∧ ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → ∀ ⦃x₁ y₁ x₂ y₂ : H⦄,
    x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ

/-- Definitional unfolding of `IsStronglyMonotonePairOn`. -/
theorem isStronglyMonotonePairOn_def (α : ℝ) (F₁ F₂ : H → Set H) (U : Set H) :
    IsStronglyMonotonePairOn α F₁ F₂ U =
      (0 < α ∧ ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → ∀ ⦃x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y →
          α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem isStronglyMonotonePairOn_iff {α : ℝ} {F₁ F₂ : H → Set H} {U : Set H} :
    IsStronglyMonotonePairOn α F₁ F₂ U ↔
      0 < α ∧ ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → ∀ ⦃x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y →
          α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ :=
  Iff.rfl

/-- Positivity of the modulus $\alpha$ for `IsStronglyMonotonePairOn`. -/
theorem IsStronglyMonotonePairOn.pos {α : ℝ} {F₁ F₂ : H → Set H} {U : Set H}
    (h : IsStronglyMonotonePairOn α F₁ F₂ U) : 0 < α :=
  h.1

/-- Pointwise quadratic lower bound on $U$ for `IsStronglyMonotonePairOn`. -/
theorem IsStronglyMonotonePairOn.le_inner {α : ℝ} {F₁ F₂ : H → Set H} {U : Set H}
    (h : IsStronglyMonotonePairOn α F₁ F₂ U) {x y x₁ y₁ x₂ y₂ : H}
    (hx : x ∈ U) (hy : y ∈ U)
    (hx₁ : x₁ ∈ F₁ x) (hy₁ : y₁ ∈ F₁ y) (hx₂ : x₂ ∈ F₂ x) (hy₂ : y₂ ∈ F₂ y) :
    α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ :=
  h.2 hx hy hx₁ hy₁ hx₂ hy₂

/-- Antitonicity of `IsStronglyMonotonePairOn` with respect to subset inclusion. -/
theorem IsStronglyMonotonePairOn.mono {α : ℝ} {F₁ F₂ : H → Set H} {U V : Set H}
    (h : IsStronglyMonotonePairOn α F₁ F₂ V) (hUV : U ⊆ V) :
    IsStronglyMonotonePairOn α F₁ F₂ U :=
  ⟨h.pos, fun _ hx _ hy ↦ h.2 (hUV hx) (hUV hy)⟩

/-- Strong pair monotonicity on `Set.univ` coincides with global `IsStronglyMonotonePair`. -/
theorem isStronglyMonotonePairOn_univ_iff {α : ℝ} {F₁ F₂ : H → Set H} :
    IsStronglyMonotonePairOn α F₁ F₂ Set.univ ↔ IsStronglyMonotonePair α F₁ F₂ := by
  simp [isStronglyMonotonePairOn_iff, isStronglyMonotonePair_iff]

/-- Local uniqueness of zeros in $U \cap \mathrm{dom}(F_2)$ under `IsStronglyMonotonePairOn`. -/
theorem IsStronglyMonotonePairOn.eq_of_mem_zeroSet {α : ℝ} {F₁ F₂ : H → Set H} {U : Set H}
    (h : IsStronglyMonotonePairOn α F₁ F₂ U) {x₁ x₂ : H}
    (hx₁U : x₁ ∈ U) (hx₂U : x₂ ∈ U)
    (hx₁ : x₁ ∈ zeroSet F₁) (hx₂ : x₂ ∈ zeroSet F₁)
    (hne₁ : (F₂ x₁).Nonempty) (hne₂ : (F₂ x₂).Nonempty) :
    x₁ = x₂ := by
  obtain ⟨u₁, hu₁⟩ := hne₁
  obtain ⟨u₂, hu₂⟩ := hne₂
  have hineq := h.le_inner hx₁U hx₂U hx₁ hx₂ hu₁ hu₂
  rw [sub_self, inner_zero_left] at hineq
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hineq h.pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

end MonotonePairs

/-! ### Warped Resolvents and Well-Definedness -/

section WarpedResolvent

section General

variable {H : Type*}

section Add

variable [Add H]

/-- Well-definedness of the single-valued warped resolvent $J_F^v = (F + v)^{-1} \circ v$: the sum
$F + v$ is disjointly injective and $\mathrm{ran}(v) \subseteq \mathrm{ran}(F + v)$. -/
def IsWellDefinedWarpedResolvent (F : H → Set H) (v : H → H) : Prop :=
  IsDisjointlyInjective (opAdd F (ofFun v)) ∧ Set.range v ⊆ operatorRange (opAdd F (ofFun v))

/-- Definitional unfolding of `IsWellDefinedWarpedResolvent`. -/
theorem isWellDefinedWarpedResolvent_def (F : H → Set H) (v : H → H) :
    IsWellDefinedWarpedResolvent F v =
      (IsDisjointlyInjective (opAdd F (ofFun v)) ∧
        Set.range v ⊆ operatorRange (opAdd F (ofFun v))) :=
  rfl

@[simp, grind =]
theorem isWellDefinedWarpedResolvent_iff {F : H → Set H} {v : H → H} :
    IsWellDefinedWarpedResolvent F v ↔
      IsDisjointlyInjective (opAdd F (ofFun v)) ∧
        Set.range v ⊆ operatorRange (opAdd F (ofFun v)) :=
  Iff.rfl

/-- Relational warped resolvent $x \mapsto (F + v)^{-1}(v(x)) = \{z \mid v(x) \in (F + v)(z)\}$. -/
def setWarpedResolvent (F : H → Set H) (v : H → H) (x : H) : Set H :=
  opInv (opAdd F (ofFun v)) (v x)

/-- Definitional unfolding of `setWarpedResolvent`. -/
theorem setWarpedResolvent_def (F : H → Set H) (v : H → H) (x : H) :
    setWarpedResolvent F v x = opInv (opAdd F (ofFun v)) (v x) :=
  rfl

@[simp, grind =]
theorem mem_setWarpedResolvent_iff {F : H → Set H} {v : H → H} {x z : H} :
    z ∈ setWarpedResolvent F v x ↔ v x ∈ opAdd F (ofFun v) z :=
  Iff.rfl

end Add

section AddZero

variable [Add H] [Zero H]

/-- Single-valued warped resolvent $J_F^v(x) = ((F + v)^{-1} \circ v)(x)$, returning the unique
solution $z$ of $v(x) \in (F + v)(z)$ when one exists and `0` otherwise. -/
noncomputable def warpedResolvent (F : H → Set H) (v : H → H) (x : H) : H := by
  classical
  exact if h : ∃ z, v x ∈ opAdd F (ofFun v) z then Classical.choose h else 0

/-- Definitional unfolding of `warpedResolvent`. -/
theorem warpedResolvent_def (F : H → Set H) (v : H → H) (x : H) :
    warpedResolvent F v x = by
      classical
      exact if h : ∃ z, v x ∈ opAdd F (ofFun v) z then Classical.choose h else 0 :=
  rfl

/-- Totalized-value guard: when no $z$ satisfies $v(x) \in (F + v)(z)$, `warpedResolvent F v x = 0`.
-/
theorem warpedResolvent_eq_zero_of_not_exists {F : H → Set H} {v : H → H} {x : H}
    (h : ¬ ∃ z, v x ∈ opAdd F (ofFun v) z) :
    warpedResolvent F v x = 0 := by
  classical
  rw [warpedResolvent_def, dite_eq_right_of_eq_false (eq_false h)]

end AddZero

section AddCommGroup

variable [AddCommGroup H]

private lemma mem_opAdd_ofFun_iff_sub {F : H → Set H} {v : H → H} {z w : H} :
    w ∈ opAdd F (ofFun v) z ↔ w - v z ∈ F z := by
  simp only [mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, hv, hw⟩ ↦ by subst hv hw; simpa using hu,
    fun h ↦ ⟨w - v z, h, v z, rfl, sub_add_cancel w (v z)⟩⟩

/-- Additive-group characterization of the relational warped resolvent:
$z \in J_F^v(x) \iff v(x) - v(z) \in F(z)$. -/
theorem mem_setWarpedResolvent_iff_sub {F : H → Set H} {v : H → H} {x z : H} :
    z ∈ setWarpedResolvent F v x ↔ v x - v z ∈ F z := by
  rw [mem_setWarpedResolvent_iff, mem_opAdd_ofFun_iff_sub]

/-- Under `IsWellDefinedWarpedResolvent F v`, every $x \in H$ admits a unique $z \in H$ with
$v(x) \in (F + v)(z)$. -/
theorem IsWellDefinedWarpedResolvent.existsUnique_mem_opAdd {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) (x : H) :
    ∃! z, v x ∈ opAdd F (ofFun v) z := by
  obtain ⟨z, hz⟩ := mem_operatorRange_iff.mp (hw.2 (mem_range_self x))
  exact ⟨z, hz, fun z' hz' ↦ isDisjointlyInjective_iff.mp hw.1 hz' hz⟩

/-- Under `IsWellDefinedWarpedResolvent F v`, every $x \in H$ admits a unique $z \in H$ with
$v(x) - v(z) \in F(z)$. -/
theorem IsWellDefinedWarpedResolvent.existsUnique_mem {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) (x : H) :
    ∃! z, v x - v z ∈ F z := by
  simpa only [mem_opAdd_ofFun_iff_sub] using hw.existsUnique_mem_opAdd x

/-- Under `IsWellDefinedWarpedResolvent F v`, $v(x) \in (F + v)(J_F^v(x))$. -/
theorem IsWellDefinedWarpedResolvent.warpedResolvent_mem_opAdd {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) (x : H) :
    v x ∈ opAdd F (ofFun v) (warpedResolvent F v x) := by
  classical
  have hex : ∃ z, v x ∈ opAdd F (ofFun v) z := (hw.existsUnique_mem_opAdd x).exists
  have heq : warpedResolvent F v x = Classical.choose hex := by
    simp only [warpedResolvent_def, hex, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec hex

/-- Under `IsWellDefinedWarpedResolvent F v`, $v(x) - v(J_F^v(x)) \in F(J_F^v(x))$ for every
$x \in H$. -/
theorem IsWellDefinedWarpedResolvent.sub_warpedResolvent_mem {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) (x : H) :
    v x - v (warpedResolvent F v x) ∈ F (warpedResolvent F v x) :=
  mem_opAdd_ofFun_iff_sub.mp (hw.warpedResolvent_mem_opAdd x)

/-- Characterization of $z = J_F^v(x)$ via membership in $(F + v)(z)$ when `F, v` has a
well-defined warped resolvent. -/
theorem IsWellDefinedWarpedResolvent.eq_warpedResolvent_iff_mem_opAdd {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) {x z : H} :
    z = warpedResolvent F v x ↔ v x ∈ opAdd F (ofFun v) z := by
  refine ⟨fun h ↦ h ▸ hw.warpedResolvent_mem_opAdd x, fun hz ↦ ?_⟩
  obtain ⟨_, -, huniq⟩ := hw.existsUnique_mem_opAdd x
  exact (huniq z hz).trans (huniq (warpedResolvent F v x) (hw.warpedResolvent_mem_opAdd x)).symm

/-- Inclusion characterization of the warped resolvent under `IsWellDefinedWarpedResolvent F v`:
$z = J_F^v(x) \iff v(x) - v(z) \in F(z)$. -/
theorem IsWellDefinedWarpedResolvent.eq_warpedResolvent_iff {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) {x z : H} :
    z = warpedResolvent F v x ↔ v x - v z ∈ F z := by
  rw [hw.eq_warpedResolvent_iff_mem_opAdd, mem_opAdd_ofFun_iff_sub]

/-- When `IsWellDefinedWarpedResolvent F v` holds, the relational warped resolvent at `x` is the
singleton `{warpedResolvent F v x}`. -/
theorem IsWellDefinedWarpedResolvent.setWarpedResolvent_eq_singleton {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) (x : H) :
    setWarpedResolvent F v x = {warpedResolvent F v x} := by
  ext z
  rw [mem_setWarpedResolvent_iff_sub, Set.mem_singleton_iff, hw.eq_warpedResolvent_iff]

/-- Under `IsWellDefinedWarpedResolvent F v`, a point $x \in H$ is fixed by `warpedResolvent F v`
if and only if $x \in \mathrm{zer}(F)$. -/
theorem IsWellDefinedWarpedResolvent.warpedResolvent_eq_self_iff_mem_zeroSet {F : H → Set H}
    {v : H → H} (hw : IsWellDefinedWarpedResolvent F v) {x : H} :
    warpedResolvent F v x = x ↔ x ∈ zeroSet F := by
  rw [eq_comm, hw.eq_warpedResolvent_iff, sub_self, mem_zeroSet_iff]

/-- Under `IsWellDefinedWarpedResolvent F v`, the fixed-point set of `warpedResolvent F v` equals
`zeroSet F`. -/
theorem IsWellDefinedWarpedResolvent.fixedPoints_warpedResolvent {F : H → Set H} {v : H → H}
    (hw : IsWellDefinedWarpedResolvent F v) :
    Function.fixedPoints (warpedResolvent F v) = zeroSet F :=
  Set.ext fun _ ↦ hw.warpedResolvent_eq_self_iff_mem_zeroSet

end AddCommGroup

end General

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H]

/-- If an equivalence $e : H \simeq H$ has $K$-Lipschitz inverse with $K > 0$, then $e$ satisfies
the lower norm bound $K^{-1} \|x_1 - x_2\| \le \|e(x_1) - e(x_2)\|$ for all $x_1, x_2 \in H$. -/
theorem inv_mul_norm_sub_le_of_lipschitzWith_symm (e : H ≃ H) {K : ℝ≥0}
    (hK : LipschitzWith K e.symm) (hK_pos : 0 < (K : ℝ)) (x₁ x₂ : H) :
    (K : ℝ)⁻¹ * ‖x₁ - x₂‖ ≤ ‖e x₁ - e x₂‖ := by
  have hd : ‖x₁ - x₂‖ ≤ (K : ℝ) * ‖e x₁ - e x₂‖ := by
    have hlip := hK.dist_le_mul (e x₁) (e x₂)
    simpa only [Equiv.symm_apply_apply, dist_eq_norm] using hlip
  rwa [inv_mul_le_iff₀ hK_pos]

end Seminormed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $(F, v)$ is a monotone pair, $\alpha > 0$, $\alpha \|x_1 - x_2\| \le \|v(x_1) - v(x_2)\|$ for
all $x_1, x_2 \in H$, and $\gamma \ge 0$, then $(\gamma F + v, v)$ is an $\alpha^2$-strongly
monotone pair. -/
theorem IsMonotonePair.isStronglyMonotonePair_opAdd_opSmul_of_norm_sub_le
    {F : H → Set H} {v : H → H} (hFv : IsMonotonePair F (ofFun v))
    {α : ℝ} (hα : 0 < α) (hv : ∀ x₁ x₂ : H, α * ‖x₁ - x₂‖ ≤ ‖v x₁ - v x₂‖)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    IsStronglyMonotonePair (α ^ 2) (opAdd (opSmul γ F) (ofFun v)) (ofFun v) := by
  refine ⟨sq_pos_of_pos hα, ?_⟩
  rintro x₁ x₂ _ _ _ _ ⟨_, ⟨u₁, hu₁, rfl⟩, _, rfl, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, _, rfl, rfl⟩ rfl rfl
  have hsub : (γ • u₁ + v x₁) - (γ • u₂ + v x₂) = γ • (u₁ - u₂) + (v x₁ - v x₂) := by
    rw [smul_sub]
    abel
  have hmono : 0 ≤ ⟪u₁ - u₂, v x₁ - v x₂⟫_ℝ := hFv hu₁ hu₂ rfl rfl
  have hnorm_sq : α ^ 2 * ‖x₁ - x₂‖ ^ 2 ≤ ‖v x₁ - v x₂‖ ^ 2 := by
    have hmul := pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg _)) (hv x₁ x₂) 2
    rwa [mul_pow] at hmul
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg hγ hmono]

/-- Under pair monotonicity of $(F, v)$, a positive lower norm bound
$\alpha \|x_1 - x_2\| \le \|v(x_1) - v(x_2)\|$, and $\gamma \ge 0$, the perturbed operator
$\gamma F + v$ is disjointly injective. -/
theorem IsMonotonePair.isDisjointlyInjective_opAdd_opSmul_of_norm_sub_le
    {F : H → Set H} {v : H → H} (hFv : IsMonotonePair F (ofFun v))
    {α : ℝ} (hα : 0 < α) (hv : ∀ x₁ x₂ : H, α * ‖x₁ - x₂‖ ≤ ‖v x₁ - v x₂‖)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    IsDisjointlyInjective (opAdd (opSmul γ F) (ofFun v)) := by
  have hstrong := hFv.isStronglyMonotonePair_opAdd_opSmul_of_norm_sub_le hα hv hγ
  rw [isDisjointlyInjective_iff]
  intro x₁ x₂ w hw₁ hw₂
  have hineq := hstrong.le_inner hw₁ hw₂ rfl rfl
  rw [sub_self, inner_zero_left] at hineq
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hineq hstrong.pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

/-- On a real Hilbert space, if $f : H \to H$ is continuous, $v : H \simeq_L H$ is a continuous
linear equivalence such that $(f, v)$ is a monotone pair, and $\gamma \ge 0$, then the warped
resolvent $J_{\gamma f}^v$ is single-valued and everywhere defined. -/
theorem IsMonotonePair.isWellDefinedWarpedResolvent_opSmul_of_continuous [CompleteSpace H]
    {f : H → H} {v : H ≃L[ℝ] H} (hFv : IsMonotonePair (ofFun f) (ofFun v))
    (hf : Continuous f) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsWellDefinedWarpedResolvent (opSmul γ (ofFun f)) v := by
  let g : H → H := fun z ↦ γ • f (v.symm z) + z
  have hg_cont : Continuous g :=
    (continuous_const.smul (hf.comp v.symm.continuous)).add continuous_id
  have hg_strong : IsSetStronglyMonotone 1 (ofFun g) := by
    rw [isSetStronglyMonotone_iff]
    rintro z₁ z₂ _ _ rfl rfl
    have hpair : 0 ≤ ⟪f (v.symm z₁) - f (v.symm z₂), z₁ - z₂⟫_ℝ := by
      have h := (isMonotonePair_ofFun_iff.mp hFv) (v.symm z₁) (v.symm z₂)
      simpa only [v.apply_symm_apply] using h
    have hsub : g z₁ - g z₂ = γ • (f (v.symm z₁) - f (v.symm z₂)) + (z₁ - z₂) := by
      dsimp only [g]
      rw [smul_sub]
      abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, one_mul,
      real_inner_comm (f (v.symm z₁) - f (v.symm z₂)) (z₁ - z₂)]
    nlinarith [mul_nonneg hγ hpair]
  have hg_max : IsMaximalMonotone (ofFun g) := by
    refine isMaximalMonotone_ofFun_of_continuous ?_ hg_cont
    rw [isMonotoneOperator_iff]
    intro z₁ z₂
    have hle := hg_strong (x := z₁) (y := z₂) (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    rw [real_inner_comm]
    exact (mul_nonneg zero_le_one (sq_nonneg _)).trans hle
  rw [isWellDefinedWarpedResolvent_iff]
  refine ⟨?_, ?_⟩
  · rw [isDisjointlyInjective_iff]
    rintro x₁ x₂ w ⟨_, ⟨u₁, rfl, rfl⟩, _, rfl, hw₁⟩ ⟨_, ⟨u₂, rfl, rfl⟩, _, rfl, hw₂⟩
    obtain ⟨_, -, huniq⟩ :=
      VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
        hg_max zero_lt_one hg_strong w
    have hv₁ : v x₁ = v x₂ := by
      refine (huniq (v x₁) ?_).trans (huniq (v x₂) ?_).symm
      · dsimp only
        rw [mem_ofFun_iff]
        dsimp only [g]
        rw [v.symm_apply_apply]
        exact hw₁.symm
      · dsimp only
        rw [mem_ofFun_iff]
        dsimp only [g]
        rw [v.symm_apply_apply]
        exact hw₂.symm
    exact v.injective hv₁
  · rintro w -
    obtain ⟨z, hz, -⟩ :=
      VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
        hg_max zero_lt_one hg_strong w
    rw [mem_ofFun_iff] at hz
    refine mem_operatorRange_iff.mpr ⟨v.symm z, mem_opAdd_iff.mpr ?_⟩
    exact ⟨γ • f (v.symm z), mem_opSmul_iff.mpr ⟨f (v.symm z), mem_ofFun_iff.mpr rfl, rfl⟩,
      z, mem_ofFun_iff.mpr (v.apply_symm_apply z).symm, hz.symm⟩

/-- If $(F, v)$ is a $\beta$-strongly monotone pair and $\gamma > 0$, then $\gamma F + v$ is
disjointly injective (without any invertibility assumption on $v$). -/
theorem IsStronglyMonotonePair.isDisjointlyInjective_opAdd_opSmul
    {β : ℝ} {F : H → Set H} {v : H → H} (hFv : IsStronglyMonotonePair β F (ofFun v))
    {γ : ℝ} (hγ : 0 < γ) :
    IsDisjointlyInjective (opAdd (opSmul γ F) (ofFun v)) := by
  rw [isDisjointlyInjective_iff]
  rintro x₁ x₂ w ⟨_, ⟨u₁, hu₁, rfl⟩, _, rfl, hw₁⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, _, rfl, hw₂⟩
  have heq : γ • u₁ + v x₁ = γ • u₂ + v x₂ := hw₁.trans hw₂.symm
  have hsub : v x₁ - v x₂ = -(γ • (u₁ - u₂)) := by
    rw [smul_sub]
    calc v x₁ - v x₂ = (γ • u₁ + v x₁) - (γ • u₂ + v x₂) - (γ • u₁ - γ • u₂) := by abel
      _ = -(γ • u₁ - γ • u₂) := by rw [heq, sub_self, zero_sub]
  have hineq : β * ‖x₁ - x₂‖ ^ 2 ≤ ⟪u₁ - u₂, v x₁ - v x₂⟫_ℝ := hFv.le_inner hu₁ hu₂ rfl rfl
  have hnonpos : ⟪u₁ - u₂, v x₁ - v x₂⟫_ℝ ≤ 0 := by
    have hprod : 0 ≤ ⟪γ • (u₁ - u₂), γ • (u₁ - u₂)⟫_ℝ := real_inner_self_nonneg
    rw [real_inner_smul_left, real_inner_smul_right] at hprod
    have hinner_nn : 0 ≤ ⟪u₁ - u₂, u₁ - u₂⟫_ℝ := by
      have hγ2 : 0 < γ * γ := mul_pos hγ hγ
      exact nonneg_of_mul_nonneg_right (by linarith) hγ2
    rw [hsub, inner_neg_right, real_inner_smul_right]
    linarith [mul_nonneg hγ.le hinner_nn]
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hineq.trans hnonpos) hFv.pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

end InnerProduct

end WarpedResolvent

end Papers.arxiv_2601_12738
