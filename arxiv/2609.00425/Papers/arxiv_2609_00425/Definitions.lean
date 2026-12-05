module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, "Individual and Uniform
   Eventual Positivity of Self-Adjoint Semigroups", arXiv:2609.00425,
   https://arxiv.org/abs/2609.00425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Semigroups.Basic

/-!
# Hilbert Lattice Positivity Notions and Even/Odd Decomposition of $\ell^2(\mathbb{Z})$

This module formalizes the foundational Hilbert-lattice positivity definitions and the
even/odd orthogonal decomposition of $\ell^2(\mathbb{Z})$ from Alexander Dobrick's preprint
*Individual and Uniform Eventual Positivity of Self-Adjoint Semigroups* (`arXiv:2609.00425`).

## Main declarations

- General Hilbert-lattice positivity and semigroup definitions:
  `inner_nonneg_of_nonneg`, `isClosed_nonneg_cone`, `nonneg_of_forall_inner_nonneg`,
  `IsSelfAdjointSemigroup`, `IsPositiveOp`, `OpLe`, `rankOneOp`, `IsStrictlyPositive`,
  `IsIndividuallyEventuallyPositive`, `IsUniformlyEventuallyPositive`, `StrongPos`,
  `IsIndividuallyEventuallyStronglyPositive`, `IsUniformlyEventuallyPositiveWrt`, and the
  direct implications `IsIndividuallyEventuallyStronglyPositive.isIndividuallyEventuallyPositive`,
  `IsUniformlyEventuallyPositiveWrt.isUniformlyEventuallyPositive`, and
  `not_isUniformlyEventuallyPositive_of_not_isPositiveOp_nat`.
- Concrete space $\ell^2(\mathbb{Z})$ and even/odd decomposition:
  `l2Z`, `isClosed_nonneg_l2Z`, `e`, `orthonormal_e`, `hilbertBasis_e`, `Heven`, `Hodd`,
  `isClosed_Heven`, `isClosed_Hodd`, `p`, `q`, `orthonormal_p`, `orthonormal_q`,
  `orthogonal_Heven_Hodd`, `Heven_orthogonal_eq_Hodd`, `Hodd_orthogonal_eq_Heven`,
  `isCompl_Heven_Hodd`, `sup_Heven_Hodd_eq_top`, `hilbertBasis_p`, `hilbertBasis_q`,
  `e_pos_eq_add_p_q`, `e_neg_eq_sub_p_q`, `lemma_even_odd_decomp`.

## Source correspondence

- Introduction, "Basic notions and notation" (`final.tex`):
  `IsSelfAdjointSemigroup`, `IsPositiveOp`, `OpLe`, `rankOneOp`, `IsStrictlyPositive`,
  `IsIndividuallyEventuallyPositive`, `IsUniformlyEventuallyPositive`, `StrongPos`,
  `IsIndividuallyEventuallyStronglyPositive`, `IsUniformlyEventuallyPositiveWrt`, and the
  implications in the proof of the main theorem.
- Construction of the semigroup, even/odd decomposition
  (`final.tex`):
  `l2Z`, `e`, `Heven`, `Hodd`, `p`, `q`, `orthogonal_Heven_Hodd`, `Heven_orthogonal_eq_Hodd`,
  `Hodd_orthogonal_eq_Heven`, `isCompl_Heven_Hodd`, `sup_Heven_Hodd_eq_top`, `hilbertBasis_p`,
  `hilbertBasis_q`, `e_pos_eq_add_p_q`, `e_neg_eq_sub_p_q`, `lemma_even_odd_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open TauCeti.Semigroups
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2609_00425

/-! ### 1. General Real Hilbert Lattice Properties -/

section HilbertLattice

/-- In any real normed lattice with an inner product and solid norm, the inner product of two
nonnegative vectors is nonnegative. -/
theorem inner_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Lattice H] [IsOrderedAddMonoid H] [HasSolidNorm H] {x y : H} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ ⟪x, y⟫_ℝ := by
  have h1 : x - y ≤ x + y := by
    rw [sub_eq_add_neg]
    gcongr
    exact neg_le_self hy
  have h2 : -(x - y) ≤ x + y := by
    rw [neg_sub, sub_eq_add_neg, add_comm x y]
    gcongr
    exact neg_le_self hx
  have habs : |x - y| ≤ |x + y| :=
    (abs_le'.mpr ⟨h1, h2⟩).trans_eq (abs_of_nonneg (add_nonneg hx hy)).symm
  have hnorm : ‖x - y‖ ≤ ‖x + y‖ := HasSolidNorm.solid habs
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    gcongr
  rw [norm_sub_sq_real, norm_add_sq_real] at hsq
  linarith

/-- In any normed lattice-ordered group with a solid norm, the positive cone `{x : H | 0 ≤ x}` is
closed. -/
theorem isClosed_nonneg_cone {H : Type*} [NormedAddCommGroup H] [Lattice H]
    [IsOrderedAddMonoid H] [HasSolidNorm H] : IsClosed {x : H | 0 ≤ x} :=
  _root_.isClosed_nonneg

/-- In any real normed lattice with an inner product and solid norm, a vector having nonnegative
inner product with all nonnegative vectors is itself nonnegative. -/
theorem nonneg_of_forall_inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Lattice H] [IsOrderedAddMonoid H] [HasSolidNorm H] {z : H}
    (hz : ∀ y : H, 0 ≤ y → 0 ≤ ⟪z, y⟫_ℝ) : 0 ≤ z := by
  have hdisj : |z⁺| ⊓ |z⁻| = 0 := by
    rw [abs_of_nonneg (posPart_nonneg z), abs_of_nonneg (negPart_nonneg z)]
    exact posPart_inf_negPart_eq_zero z
  have hnorm : ‖z⁺ + z⁻‖ = ‖z⁺ - z⁻‖ := norm_add_eq_norm_sub_of_abs_inf_eq_zero hdisj
  have hsq : ‖z⁺ + z⁻‖ ^ 2 = ‖z⁺ - z⁻‖ ^ 2 := by rw [hnorm]
  rw [norm_add_sq_real, norm_sub_sq_real] at hsq
  have hinner0 : ⟪z⁺, z⁻⟫_ℝ = 0 := by linarith
  have hneg : 0 ≤ ⟪z, z⁻⟫_ℝ := hz z⁻ (negPart_nonneg z)
  nth_rw 1 [← posPart_sub_negPart z] at hneg
  rw [inner_sub_left, hinner0, zero_sub, real_inner_self_eq_norm_sq] at hneg
  have hnorm0 : ‖z⁻‖ = 0 := by nlinarith [norm_nonneg z⁻]
  exact negPart_eq_zero.mp (norm_eq_zero.mp hnorm0)

end HilbertLattice

/-! ### 2. Positivity and Eventual Positivity Definitions -/

section SemigroupPositivity

/-- A `C₀`-semigroup `S` on a real Hilbert space `H` is *self-adjoint* if each operator `S t`
(`t : ℝ≥0`) is self-adjoint. -/
def IsSelfAdjointSemigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : StronglyContinuousSemigroup H) : Prop :=
  ∀ t : ℝ≥0, IsSelfAdjoint (S t)

theorem isSelfAdjointSemigroup_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : StronglyContinuousSemigroup H) :
    IsSelfAdjointSemigroup S = ∀ t : ℝ≥0, IsSelfAdjoint (S t) :=
  rfl

@[simp, grind =]
theorem isSelfAdjointSemigroup_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : StronglyContinuousSemigroup H) :
    IsSelfAdjointSemigroup S ↔ ∀ t : ℝ≥0, IsSelfAdjoint (S t) :=
  Iff.rfl

theorem isSelfAdjointSemigroup_iff_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : StronglyContinuousSemigroup H) :
    IsSelfAdjointSemigroup S ↔ ∀ (t : ℝ≥0) (x y : H), ⟪S t x, y⟫_ℝ = ⟪x, S t y⟫_ℝ := by
  refine ⟨fun h t x y ↦ ?_, fun h t ↦ ?_⟩
  · exact (h t).isSymmetric x y
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ h t x y

theorem isSelfAdjointSemigroup_iff_realOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : StronglyContinuousSemigroup H) :
    IsSelfAdjointSemigroup S ↔ ∀ t : ℝ, IsSelfAdjoint (S.realOperator t) := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · rw [StronglyContinuousSemigroup.realOperator_def]
    exact h t.toNNReal
  · simpa only [StronglyContinuousSemigroup.realOperator_coe] using h t

theorem IsSelfAdjointSemigroup.isSelfAdjoint_realOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : StronglyContinuousSemigroup H}
    (hS : IsSelfAdjointSemigroup S) (t : ℝ) : IsSelfAdjoint (S.realOperator t) :=
  (isSelfAdjointSemigroup_iff_realOperator S).mp hS t

theorem IsSelfAdjointSemigroup.inner_realOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : StronglyContinuousSemigroup H}
    (hS : IsSelfAdjointSemigroup S) (t : ℝ) (x y : H) :
    ⟪S.realOperator t x, y⟫_ℝ = ⟪x, S.realOperator t y⟫_ℝ :=
  (hS.isSelfAdjoint_realOperator t).isSymmetric x y

/-- A bounded linear operator `T : H →L[ℝ] H` on an ordered normed space is *positive* (in the
Banach-lattice sense) if it maps nonnegative vectors to nonnegative vectors. -/
def IsPositiveOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (T : H →L[ℝ] H) : Prop :=
  ∀ ⦃x : H⦄, 0 ≤ x → 0 ≤ T x

theorem isPositiveOp_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (T : H →L[ℝ] H) : IsPositiveOp T = ∀ ⦃x : H⦄, 0 ≤ x → 0 ≤ T x :=
  rfl

@[simp, grind =]
theorem isPositiveOp_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (T : H →L[ℝ] H) : IsPositiveOp T ↔ ∀ ⦃x : H⦄, 0 ≤ x → 0 ≤ T x :=
  Iff.rfl

theorem IsPositiveOp.apply_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    {T : H →L[ℝ] H} (hT : IsPositiveOp T) {x : H} (hx : 0 ≤ x) : 0 ≤ T x :=
  hT hx

theorem IsPositiveOp.monotone {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    [IsOrderedAddMonoid H] {T : H →L[ℝ] H} (hT : IsPositiveOp T) : Monotone T := by
  intro x y hxy
  rw [← sub_nonneg] at hxy ⊢
  simpa only [map_sub] using hT hxy

theorem IsPositiveOp.inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Lattice H] [IsOrderedAddMonoid H] [HasSolidNorm H] {T : H →L[ℝ] H} (hT : IsPositiveOp T)
    {x y : H} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ ⟪T x, y⟫_ℝ :=
  inner_nonneg_of_nonneg (hT hx) hy

theorem not_isPositiveOp_of_inner_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Lattice H] [IsOrderedAddMonoid H] [HasSolidNorm H] {T : H →L[ℝ] H} {x y : H} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hneg : ⟪T x, y⟫_ℝ < 0) : ¬ IsPositiveOp T :=
  fun hT ↦ hneg.not_ge (hT.inner_nonneg hx hy)

theorem isPositiveOp_iff_inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Lattice H] [IsOrderedAddMonoid H] [HasSolidNorm H] (T : H →L[ℝ] H) :
    IsPositiveOp T ↔ ∀ ⦃x y : H⦄, 0 ≤ x → 0 ≤ y → 0 ≤ ⟪T x, y⟫_ℝ :=
  ⟨fun hT _ _ hx hy ↦ hT.inner_nonneg hx hy,
    fun h _ hx ↦ nonneg_of_forall_inner_nonneg fun _ hy ↦ h hx hy⟩

theorem isPositiveOp_id {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H] :
    IsPositiveOp (ContinuousLinearMap.id ℝ H) :=
  fun _ hx ↦ hx

theorem isPositiveOp_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H] :
    IsPositiveOp (0 : H →L[ℝ] H) :=
  fun _ _ ↦ le_rfl

theorem IsPositiveOp.add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    [IsOrderedAddMonoid H] {S T : H →L[ℝ] H} (hS : IsPositiveOp S) (hT : IsPositiveOp T) :
    IsPositiveOp (S + T) :=
  fun _ hx ↦ add_nonneg (hS hx) (hT hx)

theorem IsPositiveOp.smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    [PosSMulMono ℝ H] {c : ℝ} (hc : 0 ≤ c) {T : H →L[ℝ] H} (hT : IsPositiveOp T) :
    IsPositiveOp (c • T) :=
  fun _ hx ↦ smul_nonneg hc (hT hx)

theorem IsPositiveOp.comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    {S T : H →L[ℝ] H} (hS : IsPositiveOp S) (hT : IsPositiveOp T) : IsPositiveOp (S.comp T) :=
  fun _ hx ↦ hS (hT hx)

/-- Order relation `S ≤ T` on bounded linear operators defined by positivity of `T - S`. -/
def OpLe {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (S T : H →L[ℝ] H) : Prop :=
  IsPositiveOp (T - S)

theorem opLe_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (S T : H →L[ℝ] H) : OpLe S T = IsPositiveOp (T - S) :=
  rfl

@[simp, grind =]
theorem opLe_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    [IsOrderedAddMonoid H] (S T : H →L[ℝ] H) :
    OpLe S T ↔ ∀ ⦃x : H⦄, 0 ≤ x → S x ≤ T x := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [sub_nonneg] using h hx
  · simpa [sub_nonneg] using h hx

theorem OpLe.apply_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    [IsOrderedAddMonoid H] {S T : H →L[ℝ] H} (h : OpLe S T) {x : H} (hx : 0 ≤ x) :
    S x ≤ T x :=
  (opLe_iff S T).mp h hx

theorem OpLe.isPositiveOp_of_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] [IsOrderedAddMonoid H] {S T : H →L[ℝ] H} (hS : IsPositiveOp S)
    (hST : OpLe S T) : IsPositiveOp T :=
  fun _ hx ↦ (hS hx).trans (hST.apply_le hx)

@[simp]
theorem opLe_zero_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (T : H →L[ℝ] H) : OpLe 0 T ↔ IsPositiveOp T := by
  rw [opLe_def, sub_zero]

/-- The rank-one operator `(v ⊗ w) x = ⟪w, x⟫_ℝ • v` on a real inner product space. -/
def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v w : H) :
    H →L[ℝ] H :=
  InnerProductSpace.rankOne ℝ v w

theorem rankOneOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v w : H) :
    rankOneOp v w = InnerProductSpace.rankOne ℝ v w :=
  rfl

@[simp]
theorem rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v w x : H) :
    rankOneOp v w x = ⟪w, x⟫_ℝ • v :=
  rfl

@[simp]
theorem adjoint_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v w : H) : ContinuousLinearMap.adjoint (rankOneOp v w) = rankOneOp w v :=
  InnerProductSpace.adjoint_rankOne v w

theorem isSelfAdjoint_rankOneOp_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) : IsSelfAdjoint (rankOneOp u u) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_rankOneOp u u)

theorem isPositiveOp_rankOneOp_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Lattice H] [IsOrderedAddMonoid H] [PosSMulMono ℝ H] [HasSolidNorm H] {u : H}
    (hu : 0 ≤ u) : IsPositiveOp (rankOneOp u u) :=
  fun _ hx ↦ smul_nonneg (inner_nonneg_of_nonneg hu hx) hu

/-- A vector `u` in a real Hilbert lattice is *strictly positive* (quasi-interior) if `0 < u` and
`0 < ⟪u, x⟫_ℝ` for every nonzero nonnegative vector `x`. -/
def IsStrictlyPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [PartialOrder H]
    (u : H) : Prop :=
  0 < u ∧ ∀ x : H, 0 < x → 0 < ⟪u, x⟫_ℝ

theorem isStrictlyPositive_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [PartialOrder H] (u : H) :
    IsStrictlyPositive u = (0 < u ∧ ∀ x : H, 0 < x → 0 < ⟪u, x⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem isStrictlyPositive_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [PartialOrder H] (u : H) :
    IsStrictlyPositive u ↔ 0 < u ∧ ∀ x : H, 0 < x → 0 < ⟪u, x⟫_ℝ :=
  Iff.rfl

theorem IsStrictlyPositive.pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [PartialOrder H] {u : H} (hu : IsStrictlyPositive u) : 0 < u :=
  hu.1

theorem IsStrictlyPositive.nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [PartialOrder H] {u : H} (hu : IsStrictlyPositive u) : 0 ≤ u :=
  hu.1.le

theorem IsStrictlyPositive.ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [PartialOrder H] {u : H} (hu : IsStrictlyPositive u) : u ≠ 0 :=
  hu.1.ne'

theorem IsStrictlyPositive.inner_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [PartialOrder H] {u : H} (hu : IsStrictlyPositive u) {x : H} (hx : 0 < x) : 0 < ⟪u, x⟫_ℝ :=
  hu.2 x hx

/-- A `C₀`-semigroup `S` is *individually eventually positive* if for every `0 ≤ f`, there exists
`t₀ ≥ 0` such that `0 ≤ S.realOperator t f` for all `t ≥ t₀`. -/
def IsIndividuallyEventuallyPositive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) : Prop :=
  ∀ ⦃f : H⦄, 0 ≤ f → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 0 ≤ S.realOperator t f

theorem isIndividuallyEventuallyPositive_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) :
    IsIndividuallyEventuallyPositive S =
      ∀ ⦃f : H⦄, 0 ≤ f → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 0 ≤ S.realOperator t f :=
  rfl

@[simp, grind =]
theorem isIndividuallyEventuallyPositive_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) :
    IsIndividuallyEventuallyPositive S ↔
      ∀ ⦃f : H⦄, 0 ≤ f → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 0 ≤ S.realOperator t f :=
  Iff.rfl

/-- A `C₀`-semigroup `S` is *uniformly eventually positive* if there exists `t₀ ≥ 0` such that
`S.realOperator t` is a positive operator for all `t ≥ t₀`. -/
def IsUniformlyEventuallyPositive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) : Prop :=
  ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → IsPositiveOp (S.realOperator t)

theorem isUniformlyEventuallyPositive_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) :
    IsUniformlyEventuallyPositive S =
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → IsPositiveOp (S.realOperator t) :=
  rfl

@[simp, grind =]
theorem isUniformlyEventuallyPositive_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) :
    IsUniformlyEventuallyPositive S ↔
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → IsPositiveOp (S.realOperator t) :=
  Iff.rfl

/-- `StrongPos f u` expresses `f ⪰ u`, i.e., `c • u ≤ f` for some `c > 0`. -/
def StrongPos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (f u : H) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c • u ≤ f

theorem strongPos_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (f u : H) : StrongPos f u = ∃ c : ℝ, 0 < c ∧ c • u ≤ f :=
  rfl

@[simp, grind =]
theorem strongPos_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    (f u : H) : StrongPos f u ↔ ∃ c : ℝ, 0 < c ∧ c • u ≤ f :=
  Iff.rfl

theorem StrongPos.nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H]
    [PosSMulMono ℝ H] {f u : H} (hu : 0 ≤ u) (hfu : StrongPos f u) : 0 ≤ f := by
  obtain ⟨c, hc, hle⟩ := hfu
  exact (smul_nonneg hc.le hu).trans hle

/-- A `C₀`-semigroup `S` is *individually eventually strongly positive with respect to `u`* if for
every `0 < f`, there exists `t₀ ≥ 0` such that `StrongPos (S.realOperator t f) u` for all
`t ≥ t₀`. -/
def IsIndividuallyEventuallyStronglyPositive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) (u : H) : Prop :=
  ∀ ⦃f : H⦄, 0 < f → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → StrongPos (S.realOperator t f) u

theorem isIndividuallyEventuallyStronglyPositive_def {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Preorder H] (S : StronglyContinuousSemigroup H) (u : H) :
    IsIndividuallyEventuallyStronglyPositive S u =
      ∀ ⦃f : H⦄, 0 < f → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → StrongPos (S.realOperator t f) u :=
  rfl

@[simp, grind =]
theorem isIndividuallyEventuallyStronglyPositive_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Preorder H] (S : StronglyContinuousSemigroup H) (u : H) :
    IsIndividuallyEventuallyStronglyPositive S u ↔
      ∀ ⦃f : H⦄, 0 < f → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → StrongPos (S.realOperator t f) u :=
  Iff.rfl

/-- A `C₀`-semigroup `S` is *uniformly eventually positive with respect to `u ⊗ u`* if there exist
`t₀ ≥ 0` and `c > 0` such that `OpLe (c • rankOneOp u u) (S.realOperator t)` for all
`t ≥ t₀`. -/
def IsUniformlyEventuallyPositiveWrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Preorder H] (S : StronglyContinuousSemigroup H) (u : H) : Prop :=
  ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ 0 < c ∧ ∀ t : ℝ, t₀ ≤ t → OpLe (c • rankOneOp u u) (S.realOperator t)

theorem isUniformlyEventuallyPositiveWrt_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Preorder H] (S : StronglyContinuousSemigroup H) (u : H) :
    IsUniformlyEventuallyPositiveWrt S u =
      ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ 0 < c ∧
        ∀ t : ℝ, t₀ ≤ t → OpLe (c • rankOneOp u u) (S.realOperator t) :=
  rfl

@[simp, grind =]
theorem isUniformlyEventuallyPositiveWrt_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Preorder H] (S : StronglyContinuousSemigroup H) (u : H) :
    IsUniformlyEventuallyPositiveWrt S u ↔
      ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ 0 < c ∧
        ∀ t : ℝ, t₀ ≤ t → OpLe (c • rankOneOp u u) (S.realOperator t) :=
  Iff.rfl

/-- Individual eventual strong positivity with respect to a nonnegative vector `u` implies
individual eventual positivity. -/
theorem IsIndividuallyEventuallyStronglyPositive.isIndividuallyEventuallyPositive {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [PartialOrder H] [PosSMulMono ℝ H]
    {S : StronglyContinuousSemigroup H} {u : H} (hu : 0 ≤ u)
    (hS : IsIndividuallyEventuallyStronglyPositive S u) :
    IsIndividuallyEventuallyPositive S := by
  intro f hf
  rcases eq_or_ne f 0 with rfl | hf0
  · refine ⟨0, le_rfl, fun t _ ↦ ?_⟩
    rw [map_zero]
  · obtain ⟨t₀, ht₀, ht⟩ := hS (lt_of_le_of_ne hf (Ne.symm hf0))
    exact ⟨t₀, ht₀, fun t hle ↦ (ht t hle).nonneg hu⟩

/-- Uniform eventual positivity with respect to `u ⊗ u` (for `0 ≤ u`) implies uniform eventual
positivity. -/
theorem IsUniformlyEventuallyPositiveWrt.isUniformlyEventuallyPositive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Lattice H] [IsOrderedAddMonoid H]
    [PosSMulMono ℝ H] [HasSolidNorm H] {S : StronglyContinuousSemigroup H} {u : H}
    (hu : 0 ≤ u) (hS : IsUniformlyEventuallyPositiveWrt S u) :
    IsUniformlyEventuallyPositive S := by
  obtain ⟨t₀, c, ht₀, hc, hle⟩ := hS
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  exact (hle t ht).isPositiveOp_of_nonneg ((isPositiveOp_rankOneOp_self hu).smul hc.le)

/-- If `S.realOperator n` fails to be positive at arbitrarily large `n : ℕ+`, then `S` is not
uniformly eventually positive. -/
theorem not_isUniformlyEventuallyPositive_of_not_isPositiveOp_nat {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Preorder H] {S : StronglyContinuousSemigroup H}
    (h : ∀ N : ℕ+, ∃ n : ℕ+, N ≤ n ∧ ¬ IsPositiveOp (S.realOperator (n : ℕ))) :
    ¬ IsUniformlyEventuallyPositive S := by
  rintro ⟨t₀, _, ht₀⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t₀
  let Np : ℕ+ := ⟨max N 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)⟩
  obtain ⟨n, hNn, hnot⟩ := h Np
  have hle : t₀ ≤ ((n : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ (Np : ℕ) := by exact_mod_cast le_max_left N 1
    have h2 : ((Np : ℕ) : ℝ) ≤ (n : ℕ) := by exact_mod_cast hNn
    exact hN.trans (h1.trans h2)
  exact hnot (ht₀ ((n : ℕ) : ℝ) hle)

/-- If `S` is not uniformly eventually positive and `0 ≤ u`, then `S` is not uniformly eventually
positive with respect to `u ⊗ u`. -/
theorem not_isUniformlyEventuallyPositiveWrt_of_not_isUniformlyEventuallyPositive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Lattice H] [IsOrderedAddMonoid H]
    [PosSMulMono ℝ H] [HasSolidNorm H] {S : StronglyContinuousSemigroup H} {u : H}
    (hu : 0 ≤ u) (h : ¬ IsUniformlyEventuallyPositive S) :
    ¬ IsUniformlyEventuallyPositiveWrt S u :=
  fun hWrt ↦ h (hWrt.isUniformlyEventuallyPositive hu)

/-- If `S.realOperator n` fails to be positive at arbitrarily large `n : ℕ+` and `0 ≤ u`, then
`S` is not uniformly eventually positive with respect to `u ⊗ u`. -/
theorem not_isUniformlyEventuallyPositiveWrt_of_not_isPositiveOp_nat {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Lattice H] [IsOrderedAddMonoid H]
    [PosSMulMono ℝ H] [HasSolidNorm H] {S : StronglyContinuousSemigroup H} {u : H}
    (hu : 0 ≤ u) (h : ∀ N : ℕ+, ∃ n : ℕ+, N ≤ n ∧ ¬ IsPositiveOp (S.realOperator (n : ℕ))) :
    ¬ IsUniformlyEventuallyPositiveWrt S u :=
  not_isUniformlyEventuallyPositiveWrt_of_not_isUniformlyEventuallyPositive hu
    (not_isUniformlyEventuallyPositive_of_not_isPositiveOp_nat h)

end SemigroupPositivity

/-! ### 3. The Hilbert Lattice $\ell^2(\mathbb{Z})$ and Canonical Basis -/

section l2ZSpace

/-- The real Hilbert lattice $\ell^2(\mathbb{Z})$. -/
abbrev l2Z := lp (fun _ : ℤ ↦ ℝ) 2

/-- The positive cone `{x : l2Z | 0 ≤ x}` is closed in `l2Z`. -/
theorem isClosed_nonneg_l2Z : IsClosed {x : l2Z | 0 ≤ x} := by
  have heq : {x : l2Z | 0 ≤ x} =
      ⋂ k : ℤ, (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 k) ⁻¹' Set.Ici 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, lp.nonneg_iff]
    rfl
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_Ici.preimage (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 k).continuous

/-- The `k`-th canonical unit vector `e_k ∈ l2Z`. -/
def e (k : ℤ) : l2Z :=
  lp.single 2 k 1

theorem e_def (k : ℤ) : e k = lp.single 2 k 1 :=
  rfl

theorem e_apply (k j : ℤ) : e k j = if j = k then 1 else 0 := by
  rw [e, lp.coeFn_single, Pi.single_apply]

@[simp]
theorem e_apply_self (k : ℤ) : e k k = 1 := by
  rw [e_apply, ite_eq_left]
  rfl

@[simp]
theorem e_apply_ne {k j : ℤ} (h : j ≠ k) : e k j = 0 := by
  rw [e_apply, ite_eq_right]
  exact h

theorem e_nonneg (k : ℤ) : 0 ≤ e k :=
  (lp.single_nonneg_iff (E := fun _ : ℤ ↦ ℝ)).mpr zero_le_one

theorem e_ne_zero (k : ℤ) : e k ≠ 0 := by
  intro h
  have h0 : e k k = 0 := by rw [h]; rfl
  rw [e_apply_self] at h0
  exact one_ne_zero h0

theorem e_pos (k : ℤ) : 0 < e k :=
  lt_of_le_of_ne (e_nonneg k) (Ne.symm (e_ne_zero k))

@[simp]
theorem norm_e (k : ℤ) : ‖e k‖ = 1 := by
  simp [e]

theorem isPositiveOp_rankOneOp_e (k : ℤ) : IsPositiveOp (rankOneOp (e k) (e k)) :=
  isPositiveOp_rankOneOp_self (e_nonneg k)

theorem isSelfAdjoint_rankOneOp_e (k : ℤ) : IsSelfAdjoint (rankOneOp (e k) (e k)) :=
  isSelfAdjoint_rankOneOp_self (e k)

@[simp]
theorem inner_e_left (k : ℤ) (x : l2Z) : ⟪e k, x⟫_ℝ = x k := by
  rw [e, lp.inner_single_left]
  simp

@[simp]
theorem inner_e_right (k : ℤ) (x : l2Z) : ⟪x, e k⟫_ℝ = x k := by
  rw [real_inner_comm, inner_e_left]

/-- The canonical basis `(e_k)_{k ∈ ℤ}` is orthonormal in `l2Z`. -/
theorem orthonormal_e : Orthonormal ℝ e := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_e_left, e_apply]

/-- A vector in `l2Z` orthogonal to every `e k` is zero. -/
theorem l2Z_eq_zero_of_forall_inner_e {x : l2Z} (hx : ∀ k : ℤ, ⟪e k, x⟫_ℝ = 0) : x = 0 := by
  ext k
  simpa [inner_e_left] using hx k

/-- The span of `(e_k)_{k ∈ ℤ}` has trivial orthogonal complement in `l2Z`. -/
theorem span_e_orthogonal_eq_bot : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine l2Z_eq_zero_of_forall_inner_e fun k ↦ ?_
  exact (Submodule.mem_orthogonal _ x).mp hx (e k) (Submodule.subset_span ⟨k, rfl⟩)

/-- The canonical Hilbert basis of `l2Z` corresponding to `(e_k)_{k ∈ ℤ}`. -/
def hilbertBasis_e : HilbertBasis ℤ ℝ l2Z :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ l2Z)

@[simp]
theorem hilbertBasis_e_apply (k : ℤ) : hilbertBasis_e k = e k := by
  rw [← hilbertBasis_e.repr_symm_single k]
  change (LinearIsometryEquiv.refl ℝ l2Z).symm (lp.single 2 k 1) = e k
  rw [e]
  exact (LinearIsometryEquiv.refl ℝ l2Z).symm_apply_apply (lp.single 2 k 1)

end l2ZSpace

/-! ### 4. Even/Odd Decomposition of $\ell^2(\mathbb{Z})$ -/

section EvenOddDecomposition

/-- The closed subspace `H_even` of even sequences in `l2Z`. -/
def Heven : Submodule ℝ l2Z where
  carrier := {x : l2Z | ∀ n : ℤ, x n = x (-n)}
  zero_mem' _ := rfl
  add_mem' hx hy n := by simp [hx n, hy n]
  smul_mem' c _ hx n := by simp [hx n]

@[simp]
theorem mem_Heven_iff (x : l2Z) : x ∈ Heven ↔ ∀ n : ℤ, x n = x (-n) :=
  Iff.rfl

/-- The closed subspace `H_odd` of odd sequences in `l2Z`. -/
def Hodd : Submodule ℝ l2Z where
  carrier := {x : l2Z | ∀ n : ℤ, x n = -x (-n)}
  zero_mem' _ := by simp
  add_mem' hx hy n := by simp [hx n, hy n]; ring
  smul_mem' c _ hx n := by simp [hx n]

@[simp]
theorem mem_Hodd_iff (x : l2Z) : x ∈ Hodd ↔ ∀ n : ℤ, x n = -x (-n) :=
  Iff.rfl

/-- `Heven` is a closed subspace of `l2Z`. -/
theorem isClosed_Heven : IsClosed (Heven : Set l2Z) := by
  have heq : (Heven : Set l2Z) =
      ⋂ n : ℤ, (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 n -
        lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 (-n)) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, mem_Heven_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, sub_apply]
    exact forall_congr' fun n ↦ sub_eq_zero.symm
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_singleton.preimage
    ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 n - lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 (-n)).continuous)

/-- `Hodd` is a closed subspace of `l2Z`. -/
theorem isClosed_Hodd : IsClosed (Hodd : Set l2Z) := by
  have heq : (Hodd : Set l2Z) =
      ⋂ n : ℤ, (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 n +
        lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 (-n)) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, mem_Hodd_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, add_apply]
    exact forall_congr' fun n ↦ eq_neg_iff_add_eq_zero
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_singleton.preimage
    ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 n + lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 (-n)).continuous)

/-- `Heven` is complete as a closed subspace of `l2Z`. -/
instance instCompleteSpaceHeven : CompleteSpace Heven :=
  isClosed_Heven.completeSpace_coe

/-- `Hodd` is complete as a closed subspace of `l2Z`. -/
instance instCompleteSpaceHodd : CompleteSpace Hodd :=
  isClosed_Hodd.completeSpace_coe

private theorem inv_sqrt_two_mul_inv_sqrt_two :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- The even basis sequence `p_n ∈ l2Z` (`n : ℕ`), with `p_0 = e_0` and
`p_n = (1 / √2) (e_n + e_{-n})` for `n ≥ 1`. -/
def p (n : ℕ) : l2Z :=
  if n = 0 then e 0 else (Real.sqrt 2)⁻¹ • (e (n : ℤ) + e (-(n : ℤ)))

@[simp]
theorem p_zero : p 0 = e 0 := by
  simp [p]

theorem p_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    p n = (Real.sqrt 2)⁻¹ • (e (n : ℤ) + e (-(n : ℤ))) := by
  simp [p, hn]

theorem p_succ (n : ℕ) :
    p (n + 1) = (Real.sqrt 2)⁻¹ • (e ((n + 1 : ℕ) : ℤ) + e (-((n + 1 : ℕ) : ℤ))) :=
  p_of_ne_zero (Nat.succ_ne_zero n)

theorem p_pos (n : ℕ+) : p (n : ℕ) = (Real.sqrt 2)⁻¹ • (e (n : ℤ) + e (-(n : ℤ))) :=
  p_of_ne_zero n.ne_zero

theorem p_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    p n k = if k = (n : ℤ) ∨ k = -(n : ℤ) then (Real.sqrt 2)⁻¹ else 0 := by
  rw [p_of_ne_zero hn, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    e_apply, e_apply]
  have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
  split_ifs with h1 h2 h3 <;> simp_all

theorem p_apply_pos (n : ℕ+) (k : ℤ) :
    p (n : ℕ) k = if k = (n : ℤ) ∨ k = -(n : ℤ) then (Real.sqrt 2)⁻¹ else 0 :=
  p_apply_of_ne_zero n.ne_zero k

theorem p_apply (n : ℕ) (k : ℤ) :
    p n k = if n = 0 then (if k = 0 then 1 else 0)
      else if k = (n : ℤ) ∨ k = -(n : ℤ) then (Real.sqrt 2)⁻¹ else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [p_zero, e_apply]
  · simp [hn, p_apply_of_ne_zero hn]

theorem p_mem_Heven (n : ℕ) : p n ∈ Heven := by
  rw [mem_Heven_iff]
  intro k
  by_cases hn : n = 0
  · subst hn
    simp [p_zero, e_apply]
  · rw [p_apply_of_ne_zero hn, p_apply_of_ne_zero hn]
    have heqv : (k = (n : ℤ) ∨ k = -(n : ℤ)) ↔ (-k = (n : ℤ) ∨ -k = -(n : ℤ)) := by omega
    simp [heqv]

theorem inner_p_zero_left (x : l2Z) : ⟪p 0, x⟫_ℝ = x 0 := by
  rw [p_zero, inner_e_left]

theorem inner_p_zero_right (x : l2Z) : ⟪x, p 0⟫_ℝ = x 0 := by
  rw [real_inner_comm, inner_p_zero_left]

theorem inner_p_left_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : l2Z) :
    ⟪p n, x⟫_ℝ = (Real.sqrt 2)⁻¹ * (x (n : ℤ) + x (-(n : ℤ))) := by
  rw [p_of_ne_zero hn, inner_smul_left, inner_add_left, inner_e_left, inner_e_left]
  simp

theorem inner_p_right_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : l2Z) :
    ⟪x, p n⟫_ℝ = (Real.sqrt 2)⁻¹ * (x (n : ℤ) + x (-(n : ℤ))) := by
  rw [real_inner_comm, inner_p_left_of_ne_zero hn]

theorem inner_p_pos_left (n : ℕ+) (x : l2Z) :
    ⟪p (n : ℕ), x⟫_ℝ = (Real.sqrt 2)⁻¹ * (x (n : ℤ) + x (-(n : ℤ))) :=
  inner_p_left_of_ne_zero n.ne_zero x

theorem inner_p_pos_right (n : ℕ+) (x : l2Z) :
    ⟪x, p (n : ℕ)⟫_ℝ = (Real.sqrt 2)⁻¹ * (x (n : ℤ) + x (-(n : ℤ))) :=
  inner_p_right_of_ne_zero n.ne_zero x

theorem inner_p_left (n : ℕ) (x : l2Z) :
    ⟪p n, x⟫_ℝ = if n = 0 then x 0 else (Real.sqrt 2)⁻¹ * (x (n : ℤ) + x (-(n : ℤ))) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp [hn, inner_p_left_of_ne_zero hn]

theorem inner_p_right (n : ℕ) (x : l2Z) :
    ⟪x, p n⟫_ℝ = if n = 0 then x 0 else (Real.sqrt 2)⁻¹ * (x (n : ℤ) + x (-(n : ℤ))) := by
  rw [real_inner_comm, inner_p_left]

/-- The sequence `(p_n)_{n ∈ ℕ}` is orthonormal in `l2Z`. -/
theorem orthonormal_p : Orthonormal ℝ p := by
  rw [orthonormal_iff_ite]
  intro m n
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn
    simp [p_zero]
  · subst hm
    have h1 : (0 : ℤ) ≠ (n : ℤ) := by omega
    have h2 : (0 : ℤ) ≠ -(n : ℤ) := by omega
    rw [p_zero, inner_e_left, p_apply_of_ne_zero hn]
    simp [Ne.symm hn, h1, h2]
  · subst hn
    have h1 : (0 : ℤ) ≠ (m : ℤ) := by omega
    have h2 : (0 : ℤ) ≠ -(m : ℤ) := by omega
    rw [p_zero, inner_e_right, p_apply_of_ne_zero hm]
    simp [hm, h1, h2]
  · rw [inner_p_left_of_ne_zero hm, p_apply_of_ne_zero hn, p_apply_of_ne_zero hn]
    by_cases hmn : m = n
    · subst hmn
      simp [mul_add, inv_sqrt_two_mul_inv_sqrt_two]
      norm_num
    · have h1 : (m : ℤ) ≠ (n : ℤ) := by omega
      have h2 : (m : ℤ) ≠ -(n : ℤ) := by omega
      have h3 : -(m : ℤ) ≠ (n : ℤ) := by omega
      have h4 : -(m : ℤ) ≠ -(n : ℤ) := by omega
      simp [hmn, h1, h2, h3, h4]

/-- The odd basis sequence `q_n ∈ l2Z` (`n : ℕ+`), given by `q_n = (1 / √2) (e_n - e_{-n})`. -/
def q (n : ℕ+) : l2Z :=
  (Real.sqrt 2)⁻¹ • (e (n : ℤ) - e (-(n : ℤ)))

theorem q_def (n : ℕ+) : q n = (Real.sqrt 2)⁻¹ • (e (n : ℤ) - e (-(n : ℤ))) :=
  rfl

theorem q_apply (n : ℕ+) (k : ℤ) :
    q n k = if k = (n : ℤ) then (Real.sqrt 2)⁻¹
      else if k = -(n : ℤ) then -(Real.sqrt 2)⁻¹ else 0 := by
  rw [q, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e_apply, e_apply]
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast n.pos
  have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
  split_ifs with h1 h2 h3 <;> simp_all

theorem q_mem_Hodd (n : ℕ+) : q n ∈ Hodd := by
  rw [mem_Hodd_iff]
  intro k
  simp only [q, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e_apply]
  have h1 : (-k = (n : ℤ)) ↔ (k = -(n : ℤ)) := by omega
  have h2 : (-k = -(n : ℤ)) ↔ (k = (n : ℤ)) := by omega
  simp only [h1, h2]
  ring

theorem inner_q_left (n : ℕ+) (x : l2Z) :
    ⟪q n, x⟫_ℝ = (Real.sqrt 2)⁻¹ * (x (n : ℤ) - x (-(n : ℤ))) := by
  rw [q, inner_smul_left, inner_sub_left, inner_e_left, inner_e_left]
  simp

theorem inner_q_right (n : ℕ+) (x : l2Z) :
    ⟪x, q n⟫_ℝ = (Real.sqrt 2)⁻¹ * (x (n : ℤ) - x (-(n : ℤ))) := by
  rw [real_inner_comm, inner_q_left]

/-- The sequence `(q_n)_{n ∈ ℕ+}` is orthonormal in `l2Z`. -/
theorem orthonormal_q : Orthonormal ℝ q := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_q_left]
  simp only [q, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast n.pos
  have hne1 : (m : ℤ) ≠ -(n : ℤ) := by omega
  have hne2 : -(m : ℤ) ≠ (n : ℤ) := by omega
  rw [e_apply_ne hne1, e_apply_ne hne2]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, e_apply_self, sub_zero, zero_sub]
    calc
      (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 1 - (Real.sqrt 2)⁻¹ * -1)
          = 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
      _ = 1 := by rw [inv_sqrt_two_mul_inv_sqrt_two]; norm_num
  · have hmne : (m : ℤ) ≠ (n : ℤ) := by
      intro h
      exact hmn (PNat.coe_injective (Int.ofNat.inj h))
    have hmn_neg : -(m : ℤ) ≠ -(n : ℤ) := by omega
    rw [e_apply_ne hmne, e_apply_ne hmn_neg]
    simp [hmn]

/-- `Heven` and `Hodd` are mutually orthogonal in `l2Z`. -/
theorem orthogonal_Heven_Hodd {x y : l2Z} (hx : x ∈ Heven) (hy : y ∈ Hodd) : ⟪x, y⟫_ℝ = 0 := by
  have hinner : ∀ a b : l2Z, ⟪a, b⟫_ℝ = ∑' k : ℤ, a k * b k := fun a b ↦ by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [mul_comm]
  have hneg : ⟪x, y⟫_ℝ = -⟪x, y⟫_ℝ := by
    calc
      ⟪x, y⟫_ℝ = ∑' k : ℤ, x k * y k := hinner x y
      _ = ∑' k : ℤ, x (-k) * y (-k) := ((Equiv.neg ℤ).tsum_eq fun k ↦ x k * y k).symm
      _ = ∑' k : ℤ, -(x k * y k) := by
        refine tsum_congr fun k ↦ ?_
        have hxk : x (-k) = x k := (mem_Heven_iff x |>.mp hx k).symm
        have hyk : y (-k) = -y k := by linarith [mem_Hodd_iff y |>.mp hy k]
        rw [hxk, hyk]
        ring
      _ = -∑' k : ℤ, x k * y k := tsum_neg
      _ = -⟪x, y⟫_ℝ := by rw [hinner x y]
  linarith

@[simp]
theorem inner_p_q_eq_zero (m : ℕ) (n : ℕ+) : ⟪p m, q n⟫_ℝ = 0 :=
  orthogonal_Heven_Hodd (p_mem_Heven m) (q_mem_Hodd n)

@[simp]
theorem inner_q_p_eq_zero (n : ℕ+) (m : ℕ) : ⟪q n, p m⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_p_q_eq_zero]

/-- The orthogonal complement of `Heven` in `l2Z` is `Hodd`. -/
theorem Heven_orthogonal_eq_Hodd : Hevenᗮ = Hodd := by
  refine le_antisymm ?_ ?_
  · intro y hy k
    have hv : e k + e (-k) ∈ Heven := by
      intro j
      simp only [lp.coeFn_add, Pi.add_apply, e_apply]
      have h1 : (-j = k) ↔ (j = -k) := by omega
      have h2 : (-j = -k) ↔ (j = k) := by omega
      simp only [h1, h2]
      ring
    have h0 : ⟪e k + e (-k), y⟫_ℝ = 0 := (Submodule.mem_orthogonal _ y).mp hy _ hv
    rw [inner_add_left, inner_e_left, inner_e_left] at h0
    linarith
  · intro y hy x hx
    exact orthogonal_Heven_Hodd hx hy

/-- The orthogonal complement of `Hodd` in `l2Z` is `Heven`. -/
theorem Hodd_orthogonal_eq_Heven : Hoddᗮ = Heven := by
  rw [← Heven_orthogonal_eq_Hodd, Heven.orthogonal_orthogonal]

/-- `Heven` and `Hodd` form complementary orthogonal subspaces of `l2Z`. -/
theorem isCompl_Heven_Hodd : IsCompl Heven Hodd := by
  rw [← Heven_orthogonal_eq_Hodd]
  exact Heven.isCompl_orthogonal

/-- `Heven ⊔ Hodd = ⊤` in `l2Z`. -/
theorem sup_Heven_Hodd_eq_top : Heven ⊔ Hodd = ⊤ :=
  isCompl_Heven_Hodd.sup_eq_top

/-- `Heven ⊓ Hodd = ⊥` in `l2Z`. -/
theorem inf_Heven_Hodd_eq_bot : Heven ⊓ Hodd = ⊥ :=
  isCompl_Heven_Hodd.inf_eq_bot

/-- `p_n` viewed as an element of `Heven`. -/
def pSub (n : ℕ) : Heven :=
  ⟨p n, p_mem_Heven n⟩

@[simp]
theorem coe_pSub (n : ℕ) : (pSub n : l2Z) = p n :=
  rfl

theorem orthonormal_pSub : Orthonormal ℝ pSub := by
  rw [orthonormal_iff_ite]
  intro m n
  exact orthonormal_iff_ite.mp orthonormal_p m n

theorem span_pSub_orthogonal_eq_bot : (Submodule.span ℝ (Set.range pSub))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext1
  refine l2Z_eq_zero_of_forall_inner_e fun k ↦ ?_
  rw [inner_e_left]
  have hinner : ∀ n : ℕ, ⟪p n, (x : l2Z)⟫_ℝ = 0 := fun n ↦
    (Submodule.mem_orthogonal _ x).mp hx (pSub n) (Submodule.subset_span ⟨n, rfl⟩)
  have hsqrt : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  rcases Int.lt_trichotomy k 0 with hk | rfl | hk
  · have hkpos : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk.ne
    have h0 := hinner k.natAbs
    rw [inner_p_left_of_ne_zero hkpos] at h0
    have hcoe : ((k.natAbs : ℕ) : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk.le
    rw [hcoe, neg_neg, ← (x.2 k)] at h0
    have hsum := (mul_eq_zero.mp h0).resolve_left hsqrt
    linarith
  · simpa [inner_p_zero_left] using hinner 0
  · have hkpos : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk.ne'
    have h0 := hinner k.natAbs
    rw [inner_p_left_of_ne_zero hkpos] at h0
    have hcoe : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk.le
    rw [hcoe, ← (x.2 k)] at h0
    have hsum := (mul_eq_zero.mp h0).resolve_left hsqrt
    linarith

/-- `(p_n)_{n ∈ ℕ}` is a Hilbert basis of `Heven`. -/
def hilbertBasis_p : HilbertBasis ℕ ℝ Heven :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_pSub span_pSub_orthogonal_eq_bot

@[simp]
theorem coe_hilbertBasis_p (n : ℕ) : ((hilbertBasis_p n : Heven) : l2Z) = p n := by
  have h : hilbertBasis_p n = pSub n :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_pSub span_pSub_orthogonal_eq_bot) n
  rw [h]
  rfl

/-- `q_n` viewed as an element of `Hodd`. -/
def qSub (n : ℕ+) : Hodd :=
  ⟨q n, q_mem_Hodd n⟩

@[simp]
theorem coe_qSub (n : ℕ+) : (qSub n : l2Z) = q n :=
  rfl

theorem orthonormal_qSub : Orthonormal ℝ qSub := by
  rw [orthonormal_iff_ite]
  intro m n
  exact orthonormal_iff_ite.mp orthonormal_q m n

theorem span_qSub_orthogonal_eq_bot : (Submodule.span ℝ (Set.range qSub))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext1
  refine l2Z_eq_zero_of_forall_inner_e fun k ↦ ?_
  rw [inner_e_left]
  have hinner : ∀ n : ℕ+, (Real.sqrt 2)⁻¹ * ((x : l2Z) (n : ℤ) - (x : l2Z) (-(n : ℤ))) = 0 :=
    fun n ↦ by
      rw [← inner_q_left n (x : l2Z)]
      exact (Submodule.mem_orthogonal _ x).mp hx (qSub n) (Submodule.subset_span ⟨n, rfl⟩)
  have hsqrt : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  rcases Int.lt_trichotomy k 0 with hk | rfl | hk
  · have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk.ne
    let n : ℕ+ := ⟨k.natAbs, hkpos⟩
    have h0 := hinner n
    have hcoe : (n : ℤ) = -k := by
      simpa [n] using Int.ofNat_natAbs_of_nonpos hk.le
    rw [hcoe, neg_neg, x.2 (-k), neg_neg] at h0
    have hdiff := (mul_eq_zero.mp h0).resolve_left hsqrt
    linarith
  · have hzero := x.2 0
    simp only [neg_zero] at hzero
    linarith
  · have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk.ne'
    let n : ℕ+ := ⟨k.natAbs, hkpos⟩
    have h0 := hinner n
    have hcoe : (n : ℤ) = k := by
      simpa [n] using Int.natAbs_of_nonneg hk.le
    have hxk : (x : l2Z) (-k) = -(x : l2Z) k := by linarith [x.2 k]
    rw [hcoe, hxk] at h0
    have hdiff := (mul_eq_zero.mp h0).resolve_left hsqrt
    linarith

/-- `(q_n)_{n ∈ ℕ+}` is a Hilbert basis of `Hodd`. -/
def hilbertBasis_q : HilbertBasis ℕ+ ℝ Hodd :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_qSub span_qSub_orthogonal_eq_bot

@[simp]
theorem coe_hilbertBasis_q (n : ℕ+) : ((hilbertBasis_q n : Hodd) : l2Z) = q n := by
  have h : hilbertBasis_q n = qSub n :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_qSub span_qSub_orthogonal_eq_bot) n
  rw [h]
  rfl

/-- Reconstruction of `e_n` (`n : ℕ+`) from `p_n` and `q_n`: `e_n = (1 / √2) (p_n + q_n)`. -/
theorem e_pos_eq_add_p_q (n : ℕ+) :
    e (n : ℤ) = (Real.sqrt 2)⁻¹ • (p (n : ℕ) + q n) := by
  rw [p_pos n, q_def n]
  calc
    e (n : ℤ) = (2⁻¹ : ℝ) • ((e (n : ℤ) + e (-(n : ℤ))) + (e (n : ℤ) - e (-(n : ℤ)))) := by
      have hadd :
          (e (n : ℤ) + e (-(n : ℤ))) + (e (n : ℤ) - e (-(n : ℤ))) = (2 : ℝ) • e (n : ℤ) := by
        rw [two_smul]
        abel
      rw [hadd, smul_smul]
      norm_num
    _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) •
        ((e (n : ℤ) + e (-(n : ℤ))) + (e (n : ℤ) - e (-(n : ℤ)))) := by
      rw [inv_sqrt_two_mul_inv_sqrt_two]
    _ = (Real.sqrt 2)⁻¹ •
        ((Real.sqrt 2)⁻¹ • (e (n : ℤ) + e (-(n : ℤ))) +
          (Real.sqrt 2)⁻¹ • (e (n : ℤ) - e (-(n : ℤ)))) := by
      rw [← smul_add, smul_smul]

/-- Reconstruction of `e_{-n}` (`n : ℕ+`) from `p_n` and `q_n`: `e_{-n} = (1 / √2) (p_n - q_n)`. -/
theorem e_neg_eq_sub_p_q (n : ℕ+) :
    e (-(n : ℤ)) = (Real.sqrt 2)⁻¹ • (p (n : ℕ) - q n) := by
  rw [p_pos n, q_def n]
  calc
    e (-(n : ℤ)) = (2⁻¹ : ℝ) • ((e (n : ℤ) + e (-(n : ℤ))) - (e (n : ℤ) - e (-(n : ℤ)))) := by
      have hsub : (e (n : ℤ) + e (-(n : ℤ))) - (e (n : ℤ) - e (-(n : ℤ))) =
          (2 : ℝ) • e (-(n : ℤ)) := by
        rw [two_smul]
        abel
      rw [hsub, smul_smul]
      norm_num
    _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) •
        ((e (n : ℤ) + e (-(n : ℤ))) - (e (n : ℤ) - e (-(n : ℤ)))) := by
      rw [inv_sqrt_two_mul_inv_sqrt_two]
    _ = (Real.sqrt 2)⁻¹ •
        ((Real.sqrt 2)⁻¹ • (e (n : ℤ) + e (-(n : ℤ))) -
          (Real.sqrt 2)⁻¹ • (e (n : ℤ) - e (-(n : ℤ)))) := by
      rw [← smul_sub, smul_smul]

/-- Summary of the orthogonal decomposition `l2Z = Heven ⊕ Hodd` and the orthonormal bases `(p_n)`
of `Heven` and `(q_n)` of `Hodd`. -/
theorem lemma_even_odd_decomp :
    IsCompl Heven Hodd ∧
      (∀ x ∈ Heven, ∀ y ∈ Hodd, ⟪x, y⟫_ℝ = 0) ∧
      Hevenᗮ = Hodd ∧
      Hoddᗮ = Heven ∧
      Orthonormal ℝ pSub ∧
      (Submodule.span ℝ (Set.range pSub))ᗮ = ⊥ ∧
      Orthonormal ℝ qSub ∧
      (Submodule.span ℝ (Set.range qSub))ᗮ = ⊥ :=
  ⟨isCompl_Heven_Hodd, fun _ hx _ hy ↦ orthogonal_Heven_Hodd hx hy,
    Heven_orthogonal_eq_Hodd, Hodd_orthogonal_eq_Heven,
    orthonormal_pSub, span_pSub_orthogonal_eq_bot,
    orthonormal_qSub, span_qSub_orthogonal_eq_bot⟩

end EvenOddDecomposition

end Papers.arxiv_2609_00425

end
