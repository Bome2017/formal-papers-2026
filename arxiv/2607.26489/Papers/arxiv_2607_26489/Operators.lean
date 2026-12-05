module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "A new theorem of
   alternatives leading to sufficient conditions for the superiorization guarantee question of
   Dynamic String-Averaging in the inconsistent case", arXiv:2607.26489,
   https://arxiv.org/abs/2607.26489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Operator Classes, Projections, Bounded Regularity, Subdifferentials, and Perturbation Resilience

This module formalizes the Section 2 operator-theoretic and variational-analysis preliminaries of
Barshad and Censor (*"A new theorem of alternatives leading to sufficient conditions for the
superiorization guarantee question of Dynamic String-Averaging in the inconsistent case"*,
`arXiv:2607.26489`), proved in Lean under standard Lean axioms over `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Convex subdifferentials and extremal sets**: `subdiff` ($\partial\phi(x)$), `argminOn`, and
  `argmaxOn`, together with closedness and convexity of `subdiff φ x`, zero-subgradient optimality
  characterization, and nonemptiness of `subdiff φ x` for convex functions continuous at `x`.
- **Relaxed, reflected, nonexpansive, firmly nonexpansive, and quasi-nonexpansive operators**:
  reusing `krasnoselskiiAvg`, `IsFirmlyNonexpansive`, `convexProjection`, and
  `MonotoneOperator.IsQuasiNonexpansive`, defining `reflectOp` ($T_2 = 2T - \mathrm{Id}$),
  `IsNonexpansive`, `IsRelaxedNonexpansive`, and `IsRelaxedFirmlyNonexpansive`, proving closure of
  nonexpansive operators under composition, convex combinations, and $\lambda$-relaxation for
  $\lambda \in [0, 1]$, the three-way characterization of firm nonexpansiveness, firm
  nonexpansiveness and fixed-point identification of metric projections, and the quantitative
  dissipation bound for $\alpha$-relaxed firmly nonexpansive operators.
- **Bounded regularity and approximate shrinking**: `IsBoundedlyRegular` with both sufficient
  conditions (one locally compact member and finite-dimensional ambient space), and
  `IsApproxShrinking` with finite-dimensional continuity criterion and the metric projection
  example.
- **Bounded perturbation resilience**: `algoIter`, `perturbedAlgoIter`, `IsBoundedPerturbation`
  (including summability of `‖β k • v k‖`), `IsBoundedPerturbationResilient`, and
  `IsWeaklyBoundedPerturbationResilient`.

## Main declarations

All declarations live in `Papers.«arxiv-2607.26489»`:

- `subdiff`, `subdiff_def`, `mem_subdiff_iff`, `mem_subdiff_iff_add_le`, `zero_mem_subdiff_iff`,
  `isClosed_subdiff`, `convex_subdiff`, `argminOn`, `argminOn_def`, `mem_argminOn_iff`,
  `mem_argminOn_univ_iff`, `argmaxOn`, `argmaxOn_def`, `mem_argmaxOn_iff`,
  `mem_argmaxOn_univ_iff`, `zero_mem_subdiff_iff_mem_argminOn`, `subdiff_nonempty`.
- `reflectOp`, `reflectOp_def`, `reflectOp_apply`, `reflectOp_eq_krasnoselskiiAvg`.
- `IsNonexpansive`, `isNonexpansive_def`, `isNonexpansive_iff`,
  `isNonexpansive_iff_lipschitzWith_one`, `IsNonexpansive.lipschitzWith_one`,
  `IsNonexpansive.continuous`, `IsNonexpansive.isQuasiNonexpansive`, `IsRelaxedNonexpansive`,
  `isRelaxedNonexpansive_def`, `isRelaxedNonexpansive_iff`, `IsNonexpansive.comp`,
  `isNonexpansive_sum_smul`, `IsNonexpansive.krasnoselskiiAvg`.
- `isFirmlyNonexpansive_iff_inner`, `isFirmlyNonexpansive_iff_forall_relax_isNonexpansive`,
  `isFirmlyNonexpansive_iff_exists_half_id_add_isNonexpansive`,
  `isFirmlyNonexpansive_tfae_relaxation`.
- `isFirmlyNonexpansive_convexProjection`, `convexProjection_eq_self_iff`,
  `fixedPoints_convexProjection`, `norm_sub_convexProjection_eq_infDist`.
- `IsRelaxedFirmlyNonexpansive`, `isRelaxedFirmlyNonexpansive_def`,
  `isRelaxedFirmlyNonexpansive_iff`, `IsRelaxedFirmlyNonexpansive.isNonexpansive`,
  `IsRelaxedFirmlyNonexpansive.norm_sub_sq_add_mul_le`.
- `IsBoundedlyRegular`, `isBoundedlyRegular_def`, `isBoundedlyRegular_iff`,
  `isBoundedlyRegular_of_locallyCompactSpace`, `isBoundedlyRegular_of_finiteDimensional`.
- `IsApproxShrinking`, `isApproxShrinking_def`, `isApproxShrinking_iff`,
  `isApproxShrinking_of_finiteDimensional`, `isApproxShrinking_convexProjection`.
- `algoIter`, `algoIter_def`, `algoIter_zero`, `algoIter_succ`, `perturbedAlgoIter`,
  `perturbedAlgoIter_def`, `perturbedAlgoIter_zero`, `perturbedAlgoIter_succ`,
  `IsBoundedPerturbation`, `isBoundedPerturbation_def`, `isBoundedPerturbation_iff`,
  `IsBoundedPerturbation.summable_norm_smul`, `IsBoundedPerturbationResilient`,
  `isBoundedPerturbationResilient_def`, `isBoundedPerturbationResilient_iff`,
  `IsWeaklyBoundedPerturbationResilient`, `isWeaklyBoundedPerturbationResilient_def`,
  `isWeaklyBoundedPerturbationResilient_iff`.

## Source correspondence

Anchored to `thrm-alt-kb-yc-kb-yc-13072026.tex`, Section 2
(`\label{sec2}`, lines 312–527):

- Preliminaries (`\label{eq:-24}`): `subdiff`, `argminOn`, `argmaxOn`.
- Definition 2.1: `krasnoselskiiAvg` (`PaperLib`), `reflectOp`.
- Definition 2.2: `IsNonexpansive`, `IsRelaxedNonexpansive`.
- Remark 2.3 (`\label{conv_com_comp}`): `IsNonexpansive.comp`, `isNonexpansive_sum_smul`,
  `IsNonexpansive.krasnoselskiiAvg`.
- Definition 2.4 & Theorem 2.5 (`\label{FNE-equiv.cond}`): `IsFirmlyNonexpansive` (`PaperLib`),
  `isFirmlyNonexpansive_iff_inner`, `isFirmlyNonexpansive_tfae_relaxation`,
  `isFirmlyNonexpansive_iff_forall_relax_isNonexpansive`,
  `isFirmlyNonexpansive_iff_exists_half_id_add_isNonexpansive`.
- Example 2.6 (`\label{metric projection}`): `isFirmlyNonexpansive_convexProjection`,
  `convexProjection_eq_self_iff`, `fixedPoints_convexProjection`,
  `norm_sub_convexProjection_eq_infDist`.
- Definition 2.7: `IsRelaxedFirmlyNonexpansive`, `IsRelaxedFirmlyNonexpansive.isNonexpansive`,
  `IsRelaxedFirmlyNonexpansive.norm_sub_sq_add_mul_le`.
- Definition 2.8: `MonotoneOperator.IsQuasiNonexpansive` (`PaperLib`).
- Definition 2.9 (`\label{bound_reg}`) & Proposition 2.10 (`\label{bounded_reg}`):
  `IsBoundedlyRegular`, `isBoundedlyRegular_of_locallyCompactSpace`,
  `isBoundedlyRegular_of_finiteDimensional`.
- Definition 2.11 & Example 2.12 (`\label{ex_as}`): `IsApproxShrinking`,
  `isApproxShrinking_of_finiteDimensional`, `isApproxShrinking_convexProjection`.
- Theorem 2.13 (`\label{subdiff_ne+b}`): `subdiff_nonempty`.
- Definition 2.14: `algoIter`, `perturbedAlgoIter`, `IsBoundedPerturbation`,
  `IsBoundedPerturbationResilient`, `IsWeaklyBoundedPerturbationResilient`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2607_26489

/-! ### Subdifferentials and Extremal Sets -/

section SubdifferentialAndExtrema

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The convex subdifferential $\partial\phi(x) = \{g \in H \mid \forall y,\, \langle g, y - x
\rangle \le \phi(y) - \phi(x)\}$ of a real-valued function $\phi : H \to \mathbb{R}$ at
$x \in H$. -/
def subdiff (φ : H → ℝ) (x : H) : Set H :=
  {g : H | ∀ y : H, ⟪g, y - x⟫_ℝ ≤ φ y - φ x}

/-- Definitional equality for `subdiff`. -/
theorem subdiff_def (φ : H → ℝ) (x : H) :
    subdiff φ x = {g : H | ∀ y : H, ⟪g, y - x⟫_ℝ ≤ φ y - φ x} :=
  rfl

/-- Membership characterization for `subdiff`. -/
@[simp, grind =]
theorem mem_subdiff_iff {φ : H → ℝ} {x g : H} :
    g ∈ subdiff φ x ↔ ∀ y : H, ⟪g, y - x⟫_ℝ ≤ φ y - φ x :=
  Iff.rfl

/-- Subgradient inequality characterization $\phi(x) + \langle g, y - x \rangle \le \phi(y)$ for
membership in `subdiff φ x`. -/
theorem mem_subdiff_iff_add_le {φ : H → ℝ} {x g : H} :
    g ∈ subdiff φ x ↔ ∀ y : H, φ x + ⟪g, y - x⟫_ℝ ≤ φ y :=
  forall_congr' fun _ ↦ le_sub_iff_add_le'

/-- Zero belongs to `subdiff φ x` if and only if $x$ globally minimizes $\phi$. -/
theorem zero_mem_subdiff_iff {φ : H → ℝ} {x : H} :
    (0 : H) ∈ subdiff φ x ↔ ∀ y : H, φ x ≤ φ y := by
  simp [mem_subdiff_iff, inner_zero_left, sub_nonneg]

/-- The subdifferential `subdiff φ x` is topologically closed in $H$. -/
theorem isClosed_subdiff (φ : H → ℝ) (x : H) : IsClosed (subdiff φ x) := by
  have heq : subdiff φ x = ⋂ y : H, {g : H | ⟪g, y - x⟫_ℝ ≤ φ y - φ x} := by
    ext g
    simp [mem_subdiff_iff]
  rw [heq]
  exact isClosed_iInter fun y ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- The subdifferential `subdiff φ x` is convex in $H$. -/
theorem convex_subdiff (φ : H → ℝ) (x : H) : Convex ℝ (subdiff φ x) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_subdiff_iff]
  intro y
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hg₁ y) ha
  have h2 := mul_le_mul_of_nonneg_left (hg₂ y) hb
  calc a * ⟪g₁, y - x⟫_ℝ + b * ⟪g₂, y - x⟫_ℝ
      ≤ a * (φ y - φ x) + b * (φ y - φ x) := add_le_add h1 h2
    _ = (a + b) * (φ y - φ x) := (add_mul a b (φ y - φ x)).symm
    _ = φ y - φ x := by rw [hab, one_mul]

/-- The set of global minimizers of $f : \alpha \to \mathbb{R}$ on $A \subseteq \alpha$. -/
def argminOn {α : Type*} (f : α → ℝ) (A : Set α) : Set α :=
  {x ∈ A | IsMinOn f A x}

/-- Definitional equality for `argminOn`. -/
theorem argminOn_def {α : Type*} (f : α → ℝ) (A : Set α) :
    argminOn f A = {x ∈ A | IsMinOn f A x} :=
  rfl

/-- Membership characterization for `argminOn`. -/
@[simp, grind =]
theorem mem_argminOn_iff {α : Type*} {f : α → ℝ} {A : Set α} {x : α} :
    x ∈ argminOn f A ↔ x ∈ A ∧ IsMinOn f A x :=
  Iff.rfl

/-- Membership in `argminOn f Set.univ` is global minimization on $\alpha$. -/
theorem mem_argminOn_univ_iff {α : Type*} {f : α → ℝ} {x : α} :
    x ∈ argminOn f Set.univ ↔ ∀ y : α, f x ≤ f y := by
  simp [mem_argminOn_iff, IsMinOn, IsMinFilter]

/-- The set of global maximizers of $f : \alpha \to \mathbb{R}$ on $A \subseteq \alpha$. -/
def argmaxOn {α : Type*} (f : α → ℝ) (A : Set α) : Set α :=
  {x ∈ A | IsMaxOn f A x}

/-- Definitional equality for `argmaxOn`. -/
theorem argmaxOn_def {α : Type*} (f : α → ℝ) (A : Set α) :
    argmaxOn f A = {x ∈ A | IsMaxOn f A x} :=
  rfl

/-- Membership characterization for `argmaxOn`. -/
@[simp, grind =]
theorem mem_argmaxOn_iff {α : Type*} {f : α → ℝ} {A : Set α} {x : α} :
    x ∈ argmaxOn f A ↔ x ∈ A ∧ IsMaxOn f A x :=
  Iff.rfl

/-- Membership in `argmaxOn f Set.univ` is global maximization on $\alpha$. -/
theorem mem_argmaxOn_univ_iff {α : Type*} {f : α → ℝ} {x : α} :
    x ∈ argmaxOn f Set.univ ↔ ∀ y : α, f y ≤ f x := by
  simp [mem_argmaxOn_iff, IsMaxOn, IsMaxFilter]

/-- Zero belongs to `subdiff φ x` if and only if $x \in \mathrm{Argmin}_{H} \phi$. -/
theorem zero_mem_subdiff_iff_mem_argminOn {φ : H → ℝ} {x : H} :
    (0 : H) ∈ subdiff φ x ↔ x ∈ argminOn φ Set.univ :=
  zero_mem_subdiff_iff.trans mem_argminOn_univ_iff.symm

end SubdifferentialAndExtrema

/-! ### Reflections and Nonexpansive Operators -/

section ReflectionAndNonexpansive

/-- The reflection operator $T_2 = 2 T - \mathrm{Id}$ of $T : H \to H$, defined as the
$2$-relaxation `krasnoselskiiAvg (2 : ℝ) T`. -/
def reflectOp {H : Type*} [AddCommGroup H] [Module ℝ H] (T : H → H) : H → H :=
  krasnoselskiiAvg (2 : ℝ) T

/-- Definitional equality for `reflectOp`. -/
theorem reflectOp_def {H : Type*} [AddCommGroup H] [Module ℝ H] (T : H → H) :
    reflectOp T = fun x ↦ krasnoselskiiAvg (2 : ℝ) T x :=
  rfl

/-- Pointwise evaluation formula for the reflection operator: `reflectOp T x = 2 • T x - x`. -/
@[simp, grind =]
theorem reflectOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (T : H → H) (x : H) :
    reflectOp T x = (2 : ℝ) • T x - x := by
  rw [reflectOp_def]
  dsimp only
  rw [krasnoselskiiAvg_apply]
  module

/-- Equality identifying `reflectOp T` with the $2$-relaxation `krasnoselskiiAvg (2 : ℝ) T`. -/
theorem reflectOp_eq_krasnoselskiiAvg {H : Type*} [AddCommGroup H] [Module ℝ H] (T : H → H) :
    reflectOp T = krasnoselskiiAvg (2 : ℝ) T :=
  rfl

/-- An operator $T : H \to H$ is *nonexpansive* if $\|T(x) - T(y)\| \le \|x - y\|$ for all
$x, y \in H$. -/
def IsNonexpansive {H : Type*} [SeminormedAddCommGroup H] (T : H → H) : Prop :=
  ∀ x y : H, ‖T x - T y‖ ≤ ‖x - y‖

/-- Definitional equality for `IsNonexpansive`. -/
theorem isNonexpansive_def {H : Type*} [SeminormedAddCommGroup H] (T : H → H) :
    IsNonexpansive T = (∀ x y : H, ‖T x - T y‖ ≤ ‖x - y‖) :=
  rfl

/-- Pointwise norm characterization of `IsNonexpansive`. -/
@[simp, grind =]
theorem isNonexpansive_iff {H : Type*} [SeminormedAddCommGroup H] {T : H → H} :
    IsNonexpansive T ↔ ∀ x y : H, ‖T x - T y‖ ≤ ‖x - y‖ :=
  Iff.rfl

/-- An operator is nonexpansive if and only if it is $1$-Lipschitz. -/
theorem isNonexpansive_iff_lipschitzWith_one {H : Type*} [SeminormedAddCommGroup H] {T : H → H} :
    IsNonexpansive T ↔ LipschitzWith 1 T := by
  rw [isNonexpansive_iff, lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]

/-- Every nonexpansive operator is $1$-Lipschitz. -/
theorem IsNonexpansive.lipschitzWith_one {H : Type*} [SeminormedAddCommGroup H] {T : H → H}
    (hT : IsNonexpansive T) : LipschitzWith 1 T :=
  isNonexpansive_iff_lipschitzWith_one.mp hT

/-- Every nonexpansive operator is continuous. -/
theorem IsNonexpansive.continuous {H : Type*} [SeminormedAddCommGroup H] {T : H → H}
    (hT : IsNonexpansive T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- Every nonexpansive operator is quasi-nonexpansive. -/
theorem IsNonexpansive.isQuasiNonexpansive {H : Type*} [SeminormedAddCommGroup H] {T : H → H}
    (hT : IsNonexpansive T) : MonotoneOperator.IsQuasiNonexpansive T :=
  hT.lipschitzWith_one.isQuasiNonexpansive

/-- For $\lambda \in [0, 2]$, an operator $T : H \to H$ is *$\lambda$-relaxed nonexpansive* if
$\lambda \in [0, 2]$ and $T = U_\lambda$ for some nonexpansive operator $U : H \to H$. -/
def IsRelaxedNonexpansive {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (lam : ℝ) (T : H → H) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsNonexpansive U ∧ T = krasnoselskiiAvg lam U

/-- Definitional equality for `IsRelaxedNonexpansive`. -/
theorem isRelaxedNonexpansive_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (lam : ℝ) (T : H → H) :
    IsRelaxedNonexpansive lam T =
      (lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsNonexpansive U ∧ T = krasnoselskiiAvg lam U) :=
  rfl

/-- Characterization of `IsRelaxedNonexpansive`. -/
@[simp, grind =]
theorem isRelaxedNonexpansive_iff {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {lam : ℝ} {T : H → H} :
    IsRelaxedNonexpansive lam T ↔
      lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsNonexpansive U ∧ T = krasnoselskiiAvg lam U :=
  Iff.rfl

/-- Composition of two nonexpansive operators is nonexpansive. -/
theorem IsNonexpansive.comp {H : Type*} [SeminormedAddCommGroup H] {S T : H → H}
    (hS : IsNonexpansive S) (hT : IsNonexpansive T) : IsNonexpansive (S ∘ T) :=
  fun x y ↦ (hS (T x) (T y)).trans (hT x y)

/-- A finite convex combination of nonexpansive operators is nonexpansive. -/
theorem isNonexpansive_sum_smul {ι H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Finset ι} {w : ι → ℝ} {T : ι → H → H}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hT : ∀ i ∈ s, IsNonexpansive (T i)) :
    IsNonexpansive (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  intro x y
  have hsub :
      (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y) = ∑ i ∈ s, w i • (T i x - T i y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  rw [hsub]
  calc ‖∑ i ∈ s, w i • (T i x - T i y)‖
      ≤ ∑ i ∈ s, ‖w i • (T i x - T i y)‖ := norm_sum_le s _
    _ = ∑ i ∈ s, w i * ‖T i x - T i y‖ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i hi)]
    _ ≤ ∑ i ∈ s, w i * ‖x - y‖ :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hT i hi x y) (hw0 i hi)
    _ = (∑ i ∈ s, w i) * ‖x - y‖ := (Finset.sum_mul s w ‖x - y‖).symm
    _ = ‖x - y‖ := by rw [hw1, one_mul]

/-- For $\lambda \in [0, 1]$, the $\lambda$-relaxation of a nonexpansive operator is
nonexpansive. -/
theorem IsNonexpansive.krasnoselskiiAvg {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {T : H → H} (hT : IsNonexpansive T) :
    IsNonexpansive (krasnoselskiiAvg lam T) := by
  intro x y
  rw [krasnoselskiiAvg_sub_krasnoselskiiAvg]
  calc ‖(1 - lam) • (x - y) + lam • (T x - T y)‖
      ≤ ‖(1 - lam) • (x - y)‖ + ‖lam • (T x - T y)‖ := norm_add_le _ _
    _ = (1 - lam) * ‖x - y‖ + lam * ‖T x - T y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam.2),
          Real.norm_of_nonneg hlam.1]
    _ ≤ (1 - lam) * ‖x - y‖ + lam * ‖x - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hT x y) hlam.1)
    _ = ‖x - y‖ := by ring

end ReflectionAndNonexpansive

/-! ### Firmly Nonexpansive Operators and Metric Projections -/

section FirmlyNonexpansiveAndProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product characterization of `IsFirmlyNonexpansive`: $T$ is firmly nonexpansive if and
only if $\|T(x) - T(y)\|^2 \le \langle T(x) - T(y), x - y \rangle$ for all $x, y \in H$. -/
theorem isFirmlyNonexpansive_iff_inner {T : H → H} :
    IsFirmlyNonexpansive T ↔ ∀ x y : H, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  simp only [one_mul]

/-- An operator $T : H \to H$ is firmly nonexpansive if and only if every $\lambda$-relaxation
$T_\lambda$ with $\lambda \in [0, 2]$ is nonexpansive. -/
theorem isFirmlyNonexpansive_iff_forall_relax_isNonexpansive {T : H → H} :
    IsFirmlyNonexpansive T ↔
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, IsNonexpansive (krasnoselskiiAvg lam T) := by
  constructor
  · intro hT lam hlam
    have hrefl : IsNonexpansive (krasnoselskiiAvg (2 : ℝ) T) := by
      rw [isNonexpansive_iff_lipschitzWith_one]
      have hlip := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hT
      have heq : (fun x ↦ (2 : ℝ) • T x - x) = krasnoselskiiAvg (2 : ℝ) T := by
        ext x
        rw [← reflectOp_apply, reflectOp_eq_krasnoselskiiAvg]
      rwa [← heq]
    have havg : krasnoselskiiAvg (lam / 2) (krasnoselskiiAvg (2 : ℝ) T) =
        krasnoselskiiAvg lam T := by
      rw [krasnoselskiiAvg_krasnoselskiiAvg, div_mul_cancel₀ _ two_ne_zero]
    rw [← havg]
    exact hrefl.krasnoselskiiAvg ⟨div_nonneg hlam.1 zero_le_two,
      div_le_one_of_le₀ hlam.2 zero_le_two⟩
  · intro hforall
    have h2 : IsNonexpansive (krasnoselskiiAvg (2 : ℝ) T) :=
      hforall 2 ⟨zero_le_two, le_rfl⟩
    rw [isNonexpansive_iff_lipschitzWith_one] at h2
    have heq : krasnoselskiiAvg (2 : ℝ) T = fun x ↦ (2 : ℝ) • T x - x := by
      ext x
      rw [← reflectOp_eq_krasnoselskiiAvg, reflectOp_apply]
    rw [heq] at h2
    exact isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mpr h2

/-- An operator $T : H \to H$ is firmly nonexpansive if and only if $T = 2^{-1} (\mathrm{Id} + N)$
for some nonexpansive operator $N : H \to H$. -/
theorem isFirmlyNonexpansive_iff_exists_half_id_add_isNonexpansive {T : H → H} :
    IsFirmlyNonexpansive T ↔
      ∃ N : H → H, IsNonexpansive N ∧ T = fun x ↦ (2⁻¹ : ℝ) • (x + N x) := by
  rw [isFirmlyNonexpansive_iff_isAveraged_one_half, isAveraged_iff]
  constructor
  · rintro ⟨-, N, hN, hTN⟩
    refine ⟨N, isNonexpansive_iff_lipschitzWith_one.mpr hN, funext fun x ↦ ?_⟩
    rw [hTN x, smul_add]
    have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    have hdiv : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf, hdiv]
  · rintro ⟨N, hN, rfl⟩
    refine ⟨by norm_num, N, hN.lipschitzWith_one, fun x ↦ ?_⟩
    dsimp only
    rw [smul_add]
    have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    have hdiv : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf, hdiv]

/-- Three-way equivalence for firmly nonexpansive operators: firm nonexpansiveness of $T$,
nonexpansiveness of all $\lambda$-relaxations $T_\lambda$ ($\lambda \in [0, 2]$), and midpoint
representation $T = 2^{-1} (\mathrm{Id} + N)$ with $N$ nonexpansive. -/
theorem isFirmlyNonexpansive_tfae_relaxation (T : H → H) :
    List.TFAE [
      IsFirmlyNonexpansive T,
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, IsNonexpansive (krasnoselskiiAvg lam T),
      ∃ N : H → H, IsNonexpansive N ∧ T = fun x ↦ (2⁻¹ : ℝ) • (x + N x)] := by
  refine List.tfae_of_forall (b := IsFirmlyNonexpansive T) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isFirmlyNonexpansive_iff_forall_relax_isNonexpansive.symm
  · exact isFirmlyNonexpansive_iff_exists_half_id_add_isNonexpansive.symm

section MetricProjection

variable [CompleteSpace H]

/-- The metric projection `convexProjection C` onto a nonempty, closed, convex subset
$C \subseteq H$ is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_convexProjection {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    IsFirmlyNonexpansive (convexProjection C) := by
  rw [isFirmlyNonexpansive_iff_inner]
  intro x y
  have hx := convexProjection_inner_le_zero hCne hCcl hCconv x
    (convexProjection_mem hCne hCcl hCconv y)
  have hy := convexProjection_inner_le_zero hCne hCcl hCconv y
    (convexProjection_mem hCne hCcl hCconv x)
  have h1 : ⟪convexProjection C x - x, convexProjection C x - convexProjection C y⟫_ℝ ≤ 0 := by
    have hneg : ⟪x - convexProjection C x, convexProjection C y - convexProjection C x⟫_ℝ =
        ⟪convexProjection C x - x, convexProjection C x - convexProjection C y⟫_ℝ := by
      rw [← inner_neg_neg, neg_sub, neg_sub]
    rwa [hneg] at hx
  have hsum : ⟪(convexProjection C x - x) + (y - convexProjection C y),
      convexProjection C x - convexProjection C y⟫_ℝ ≤ 0 := by
    rw [inner_add_left]
    linarith
  have hlin : (convexProjection C x - x) + (y - convexProjection C y) =
      (convexProjection C x - convexProjection C y) - (x - y) := by
    abel
  rw [hlin, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hsum
  linarith

/-- For a nonempty, closed, convex subset $C \subseteq H$, `convexProjection C x = x` if and only
if $x \in C$. -/
theorem convexProjection_eq_self_iff {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {x : H} :
    convexProjection C x = x ↔ x ∈ C := by
  constructor
  · intro hx
    rw [← hx]
    exact convexProjection_mem hCne hCcl hCconv x
  · intro hx
    exact (convexProjection_eq_iff_inner_le_zero hCne hCcl hCconv x x).mpr
      ⟨hx, fun w _ ↦ by rw [sub_self, inner_zero_left]⟩

/-- The fixed-point set of `convexProjection C` equals $C$ for nonempty, closed, convex
$C \subseteq H$. -/
theorem fixedPoints_convexProjection {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    Function.fixedPoints (convexProjection C) = C := by
  ext x
  exact convexProjection_eq_self_iff hCne hCcl hCconv

/-- The distance from $x$ to `convexProjection C x` equals `Metric.infDist x C` for nonempty,
closed, convex $C \subseteq H$. -/
theorem norm_sub_convexProjection_eq_infDist {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) (x : H) :
    ‖x - convexProjection C x‖ = Metric.infDist x C := by
  rw [convexProjection_norm_sub_eq_iInf hCne hCcl hCconv x, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]

end MetricProjection

end FirmlyNonexpansiveAndProjection

/-! ### Relaxed Firmly Nonexpansive Operators -/

section RelaxedFirmlyNonexpansive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For $\lambda \in [0, 2]$, an operator $T : H \to H$ is *$\lambda$-relaxed firmly
nonexpansive* if $\lambda \in [0, 2]$ and $T = U_\lambda$ for some firmly nonexpansive operator
$U : H \to H$. -/
def IsRelaxedFirmlyNonexpansive (lam : ℝ) (T : H → H) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 2 ∧ ∃ U : H → H, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U

/-- Definitional equality for `IsRelaxedFirmlyNonexpansive`. -/
theorem isRelaxedFirmlyNonexpansive_def (lam : ℝ) (T : H → H) :
    IsRelaxedFirmlyNonexpansive lam T =
      (lam ∈ Set.Icc (0 : ℝ) 2 ∧
        ∃ U : H → H, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U) :=
  rfl

/-- Characterization of `IsRelaxedFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isRelaxedFirmlyNonexpansive_iff {lam : ℝ} {T : H → H} :
    IsRelaxedFirmlyNonexpansive lam T ↔
      lam ∈ Set.Icc (0 : ℝ) 2 ∧
        ∃ U : H → H, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U :=
  Iff.rfl

/-- Every $\lambda$-relaxed firmly nonexpansive operator is nonexpansive. -/
theorem IsRelaxedFirmlyNonexpansive.isNonexpansive {lam : ℝ} {T : H → H}
    (hT : IsRelaxedFirmlyNonexpansive lam T) : IsNonexpansive T := by
  rcases hT with ⟨hlam, U, hU, rfl⟩
  exact isFirmlyNonexpansive_iff_forall_relax_isNonexpansive.mp hU lam hlam

/-- Quantitative dissipation inequality for $\alpha$-relaxed firmly nonexpansive operators with
$\alpha > 0$:
$\|T(x) - T(y)\|^2 + (2 - \alpha)\alpha^{-1} \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$. -/
theorem IsRelaxedFirmlyNonexpansive.norm_sub_sq_add_mul_le {α : ℝ} {T : H → H}
    (hT : IsRelaxedFirmlyNonexpansive α T) (hα : 0 < α) (x y : H) :
    ‖T x - T y‖ ^ 2 + (2 - α) * α⁻¹ * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rcases hT with ⟨-, U, hU, rfl⟩
  let w : H := (x - U x) - (y - U y)
  have hU_sub : IsFirmlyNonexpansive (fun z ↦ z - U z) := isFirmlyNonexpansive_sub_id_iff.mpr hU
  have hw_inner : ‖w‖ ^ 2 ≤ ⟪x - y, w⟫_ℝ := by
    rw [real_inner_comm]
    exact isFirmlyNonexpansive_iff_inner.mp hU_sub x y
  have hT_diff : krasnoselskiiAvg α U x - krasnoselskiiAvg α U y = (x - y) - α • w := by
    simp only [krasnoselskiiAvg_apply, w]
    module
  have hres_diff :
      (x - krasnoselskiiAvg α U x) - (y - krasnoselskiiAvg α U y) = α • w := by
    simp only [krasnoselskiiAvg_apply, w]
    module
  rw [hT_diff, hres_diff, norm_sub_sq_real (x - y) (α • w), real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  have hcoef : (2 - α) * α⁻¹ * (α ^ 2 * ‖w‖ ^ 2) = (2 * α - α ^ 2) * ‖w‖ ^ 2 := by
    field_simp [hα.ne']
  rw [hcoef]
  have hmul : 2 * α * ‖w‖ ^ 2 ≤ 2 * α * ⟪x - y, w⟫_ℝ :=
    mul_le_mul_of_nonneg_left hw_inner (by positivity)
  linarith

end RelaxedFirmlyNonexpansive

/-! ### Bounded Regularity and Approximate Shrinking -/

section BoundedRegularityAndApproxShrinking

/-- A family $\{C_i\}_{i \in I}$ in a pseudometric space is *boundedly regular* if its intersection
$\bigcap_{i \in I} C_i$ is nonempty and whenever a bounded sequence $\{x^k\}_{k=0}^\infty$ satisfies
$d(x^k, C_i) \to 0$ for each $i \in I$, it also satisfies $d(x^k, \bigcap_{i \in I} C_i) \to 0$. -/
def IsBoundedlyRegular {ι H : Type*} [PseudoMetricSpace H] (I : Set ι) (C : ι → Set H) : Prop :=
  (⋂ i ∈ I, C i).Nonempty ∧
    ∀ x : ℕ → H, Bornology.IsBounded (Set.range x) →
      (∀ i ∈ I, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) →
      Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i ∈ I, C i)) atTop (𝓝 0)

/-- Definitional equality for `IsBoundedlyRegular`. -/
theorem isBoundedlyRegular_def {ι H : Type*} [PseudoMetricSpace H]
    (I : Set ι) (C : ι → Set H) :
    IsBoundedlyRegular I C =
      ((⋂ i ∈ I, C i).Nonempty ∧
        ∀ x : ℕ → H, Bornology.IsBounded (Set.range x) →
          (∀ i ∈ I, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) →
          Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i ∈ I, C i)) atTop (𝓝 0)) :=
  rfl

/-- Sequence characterization of `IsBoundedlyRegular`. -/
@[simp, grind =]
theorem isBoundedlyRegular_iff {ι H : Type*} [PseudoMetricSpace H]
    {I : Set ι} {C : ι → Set H} :
    IsBoundedlyRegular I C ↔
      (⋂ i ∈ I, C i).Nonempty ∧
        ∀ x : ℕ → H, Bornology.IsBounded (Set.range x) →
          (∀ i ∈ I, Tendsto (fun k ↦ Metric.infDist (x k) (C i)) atTop (𝓝 0)) →
          Tendsto (fun k ↦ Metric.infDist (x k) (⋂ i ∈ I, C i)) atTop (𝓝 0) :=
  Iff.rfl

private lemma isBoundedlyRegular_of_forall_isCompact_inter_closedBall
    {ι H : Type*} [NormedAddCommGroup H] {I : Set ι} {C : ι → Set H} {i₀ : ι} {p : H}
    (hp : p ∈ ⋂ i ∈ I, C i) (hi₀ : i₀ ∈ I) (hC_cl : ∀ i ∈ I, IsClosed (C i))
    (hcomp : ∀ R : ℝ, 0 < R → IsCompact (C i₀ ∩ Metric.closedBall p R)) :
    IsBoundedlyRegular I C := by
  rw [isBoundedlyRegular_iff]
  refine ⟨⟨p, hp⟩, fun x hx_bdd hx_lim ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  have hε_le : ∀ n : ℕ, ε ≤ Metric.infDist (x (φ n)) (⋂ i ∈ I, C i) := fun n ↦ by
    have h := hφ_ge n
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  have hp₀ : p ∈ C i₀ := Set.mem_iInter₂.mp hp i₀ hi₀
  have hy_ex : ∀ n : ℕ,
      ∃ y ∈ C i₀, dist (x (φ n)) y < Metric.infDist (x (φ n)) (C i₀) + 1 / ((n : ℝ) + 1) :=
    fun n ↦ (Metric.infDist_lt_iff ⟨p, hp₀⟩).mp
      (lt_add_of_pos_right _ (by positivity))
  choose y hyC hy_dist using hy_ex
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hx_bdd
  have hx_le : ∀ k : ℕ, dist (x k) p ≤ max M 0 := fun k ↦
    (Metric.mem_closedBall.mp (hM (Set.mem_range_self k))).trans (le_max_left M 0)
  let R : ℝ := 2 * max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hy_ball : ∀ n : ℕ, y n ∈ C i₀ ∩ Metric.closedBall p R := fun n ↦ by
    refine ⟨hyC n, Metric.mem_closedBall.mpr ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : Metric.infDist (x (φ n)) (C i₀) ≤ dist (x (φ n)) p :=
      Metric.infDist_le_dist_of_mem hp₀
    have h3 : dist (x (φ n)) (y n) ≤ max M 0 + 1 :=
      (hy_dist n).le.trans (add_le_add (h2.trans (hx_le (φ n))) h1)
    calc dist (y n) p ≤ dist (y n) (x (φ n)) + dist (x (φ n)) p := dist_triangle _ _ _
      _ = dist (x (φ n)) (y n) + dist (x (φ n)) p := by rw [dist_comm]
      _ ≤ (max M 0 + 1) + max M 0 := add_le_add h3 (hx_le (φ n))
      _ = R := by dsimp [R]; ring
  obtain ⟨z, -, ψ, hψ_mono, hz_lim⟩ := (hcomp R hR_pos).isSeqCompact hy_ball
  have hdist_xy_n : Tendsto (fun n ↦ dist (x (φ n)) (y n)) atTop (𝓝 0) := by
    have hinf := (hx_lim i₀ hi₀).comp hφ_mono.tendsto_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hy_dist n).le)
      (by simpa using hinf.add hinv)
  have hdist_xy : Tendsto (fun m ↦ dist (x (φ (ψ m))) (y (ψ m))) atTop (𝓝 0) :=
    hdist_xy_n.comp hψ_mono.tendsto_atTop
  have hdist_yz : Tendsto (fun m ↦ dist (y (ψ m)) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hz_lim
  have hx_sub_dist : Tendsto (fun m ↦ dist (x (φ (ψ m))) z) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ dist_triangle _ (y (ψ m)) z)
      (by simpa using hdist_xy.add hdist_yz)
  have hx_sub_lim : Tendsto (fun m ↦ x (φ (ψ m))) atTop (𝓝 z) :=
    tendsto_iff_dist_tendsto_zero.mpr hx_sub_dist
  have hz_mem : z ∈ ⋂ i ∈ I, C i := Set.mem_iInter₂.mpr fun i hi ↦ by
    have hi_lim : Tendsto (fun m ↦ Metric.infDist (x (φ (ψ m))) (C i)) atTop (𝓝 0) :=
      (hx_lim i hi).comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hi_cont :
        Tendsto (fun m ↦ Metric.infDist (x (φ (ψ m))) (C i)) atTop (𝓝 (Metric.infDist z (C i))) :=
      ((Metric.lipschitz_infDist_pt (C i)).continuous.tendsto z).comp hx_sub_lim
    have hzero : Metric.infDist z (C i) = 0 := tendsto_nhds_unique hi_cont hi_lim
    have hi_ne : (C i).Nonempty := ⟨p, Set.mem_iInter₂.mp hp i hi⟩
    rw [← (hC_cl i hi).closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero hi_ne).mpr hzero
  have hle_zero : ε ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hx_sub_dist fun m ↦
      (hε_le (ψ m)).trans (Metric.infDist_le_dist_of_mem hz_mem)
  linarith

/-- A family $\{C_i\}_{i \in I}$ of closed convex subsets of a real normed space with nonempty
intersection is boundedly regular whenever some $C_{i_0}$ ($i_0 \in I$) is locally compact in the
induced norm topology. -/
theorem isBoundedlyRegular_of_locallyCompactSpace {ι H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {I : Set ι} {C : ι → Set H} {i₀ : ι}
    (hC_cl : ∀ i ∈ I, IsClosed (C i)) (hC_conv : ∀ i ∈ I, Convex ℝ (C i))
    (h_inter : (⋂ i ∈ I, C i).Nonempty) (hi₀ : i₀ ∈ I) [LocallyCompactSpace (C i₀)] :
    IsBoundedlyRegular I C := by
  obtain ⟨p, hp⟩ := h_inter
  have hp₀ : p ∈ C i₀ := Set.mem_iInter₂.mp hp i₀ hi₀
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (⟨p, hp₀⟩ : C i₀)
  rw [nhds_subtype, Filter.mem_comap] at hK₀_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := hK₀_nhds
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have hB₀_sub : C i₀ ∩ Metric.closedBall p r ⊆ Subtype.val '' K₀ := by
    intro y ⟨hyC, hy_ball⟩
    have hyU : y ∈ U := hδ_ball (Metric.closedBall_subset_ball (half_lt_self hδ) hy_ball)
    exact ⟨⟨y, hyC⟩, hU_sub hyU, rfl⟩
  have hB₀_comp : IsCompact (C i₀ ∩ Metric.closedBall p r) :=
    (hK₀_comp.image continuous_subtype_val).of_isClosed_subset
      ((hC_cl i₀ hi₀).inter Metric.isClosed_closedBall) hB₀_sub
  refine isBoundedlyRegular_of_forall_isCompact_inter_closedBall hp hi₀ hC_cl fun R hR ↦ ?_
  by_cases hRr : R ≤ r
  · exact hB₀_comp.of_isClosed_subset ((hC_cl i₀ hi₀).inter Metric.isClosed_closedBall)
      (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hRr))
  · have hR_gt : r < R := lt_of_not_ge hRr
    let φ : H → H := fun z ↦ (1 - R / r) • p + (R / r) • z
    have hφ_cont : Continuous φ := continuous_const.add (continuous_const.smul continuous_id)
    have hsub : C i₀ ∩ Metric.closedBall p R ⊆ φ '' (C i₀ ∩ Metric.closedBall p r) := by
      intro y ⟨hyC, hy_ball⟩
      let t : ℝ := r / R
      have ht0 : 0 ≤ t := div_nonneg hr_pos.le hR.le
      have ht1 : t ≤ 1 := div_le_one_of_le₀ hR_gt.le hR.le
      let z : H := (1 - t) • p + t • y
      have hzC : z ∈ C i₀ :=
        hC_conv i₀ hi₀ hp₀ hyC (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      have hz_ball : z ∈ Metric.closedBall p r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hzp : z - p = t • (y - p) := by
          dsimp only [z]
          module
        rw [hzp, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
        calc t * dist y p ≤ t * R :=
              mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy_ball) ht0
          _ = r := by dsimp [t]; field_simp [hR.ne']
      have hφz : φ z = y := by
        dsimp only [φ, z, t]
        rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have h1 : (1 - R / r) + R / r * (1 - r / R) = 0 := by
          field_simp [hr_pos.ne', hR.ne']
          ring
        have h2 : R / r * (r / R) = 1 := by field_simp [hr_pos.ne', hR.ne']
        rw [h1, h2, zero_smul, zero_add, one_smul]
      exact ⟨z, ⟨hzC, hz_ball⟩, hφz⟩
    exact (hB₀_comp.image hφ_cont).of_isClosed_subset
      ((hC_cl i₀ hi₀).inter Metric.isClosed_closedBall) hsub

/-- Any family $\{C_i\}_{i \in I}$ of closed subsets with nonempty intersection in a
finite-dimensional real normed space is boundedly regular. -/
theorem isBoundedlyRegular_of_finiteDimensional {ι H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {I : Set ι} {C : ι → Set H} (hC_cl : ∀ i ∈ I, IsClosed (C i))
    (h_inter : (⋂ i ∈ I, C i).Nonempty) :
    IsBoundedlyRegular I C := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · refine ⟨h_inter, fun x _ _ ↦ ?_⟩
    simp [Metric.infDist_zero_of_mem (Set.mem_univ _)]
  · obtain ⟨p, hp⟩ := h_inter
    exact isBoundedlyRegular_of_forall_isCompact_inter_closedBall hp hi₀ hC_cl
      fun R _ ↦ (isCompact_closedBall p R).inter_left (hC_cl i₀ hi₀)

/-- A quasi-nonexpansive operator $T : H \to H$ is *approximately shrinking* if for every bounded
sequence $\{x^k\}_{k=0}^\infty$ in $H$, $\|T(x^k) - x^k\| \to 0$ implies that $\mathrm{Fix}(T)$ is
nonempty and $d(x^k, \mathrm{Fix}(T)) \to 0$. -/
def IsApproxShrinking {H : Type*} [NormedAddCommGroup H] (T : H → H) : Prop :=
  MonotoneOperator.IsQuasiNonexpansive T ∧
    ∀ x : ℕ → H, Bornology.IsBounded (Set.range x) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
      (Function.fixedPoints T).Nonempty ∧
        Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0)

/-- Definitional equality for `IsApproxShrinking`. -/
theorem isApproxShrinking_def {H : Type*} [NormedAddCommGroup H] (T : H → H) :
    IsApproxShrinking T =
      (MonotoneOperator.IsQuasiNonexpansive T ∧
        ∀ x : ℕ → H, Bornology.IsBounded (Set.range x) →
          Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
          (Function.fixedPoints T).Nonempty ∧
            Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `IsApproxShrinking`. -/
@[simp, grind =]
theorem isApproxShrinking_iff {H : Type*} [NormedAddCommGroup H] {T : H → H} :
    IsApproxShrinking T ↔
      MonotoneOperator.IsQuasiNonexpansive T ∧
        ∀ x : ℕ → H, Bornology.IsBounded (Set.range x) →
          Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
          (Function.fixedPoints T).Nonempty ∧
            Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0) :=
  Iff.rfl

/-- On a finite-dimensional real normed space, every continuous quasi-nonexpansive operator is
approximately shrinking. -/
theorem isApproxShrinking_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {T : H → H} (hT : MonotoneOperator.IsQuasiNonexpansive T) (hcont : Continuous T) :
    IsApproxShrinking T := by
  refine ⟨hT, fun x hx_bdd hx_lim ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hx_bdd
  obtain ⟨z₀, -, ψ₀, hψ₀_mono, hz₀_lim⟩ :=
    (isCompact_closedBall (0 : H) R).isSeqCompact fun n ↦ hR (Set.mem_range_self n)
  have hz₀_fix : z₀ ∈ Function.fixedPoints T := sub_eq_zero.mp (norm_eq_zero.mp
    (tendsto_nhds_unique (((hcont.sub continuous_id).norm.tendsto z₀).comp hz₀_lim)
      (hx_lim.comp hψ₀_mono.tendsto_atTop)))
  refine ⟨⟨z₀, hz₀_fix⟩, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  have hε_le : ∀ n : ℕ, ε ≤ Metric.infDist (x (φ n)) (Function.fixedPoints T) := fun n ↦ by
    have h := hφ_ge n
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  obtain ⟨z, -, ψ, hψ_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : H) R).isSeqCompact fun n ↦ hR (Set.mem_range_self (φ n))
  have hres_zero : Tendsto (fun m ↦ ‖T (x (φ (ψ m))) - x (φ (ψ m))‖) atTop (𝓝 0) :=
    hx_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hres_z : Tendsto (fun m ↦ ‖T (x (φ (ψ m))) - x (φ (ψ m))‖) atTop (𝓝 ‖T z - z‖) :=
    ((hcont.sub continuous_id).norm.tendsto z).comp hz_lim
  have hz_fix : z ∈ Function.fixedPoints T := by
    have hnorm0 : ‖T z - z‖ = 0 := tendsto_nhds_unique hres_z hres_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hx_dist : Tendsto (fun m ↦ dist (x (φ (ψ m))) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hz_lim
  have hle_zero : ε ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hx_dist fun m ↦
      (hε_le (ψ m)).trans (Metric.infDist_le_dist_of_mem hz_fix)
  linarith

/-- In a real Hilbert space, the metric projection `convexProjection C` onto a nonempty, closed,
convex subset $C \subseteq H$ is approximately shrinking. -/
theorem isApproxShrinking_convexProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    IsApproxShrinking (convexProjection C) := by
  refine ⟨(isFirmlyNonexpansive_convexProjection hCne hCcl hCconv).isQuasiNonexpansive, ?_⟩
  intro x _ hx_lim
  rw [fixedPoints_convexProjection hCne hCcl hCconv]
  refine ⟨hCne, hx_lim.congr fun k ↦ ?_⟩
  rw [norm_sub_rev, norm_sub_convexProjection_eq_infDist hCne hCcl hCconv (x k)]

end BoundedRegularityAndApproxShrinking

/-! ### Subdifferential Nonemptiness -/

section SubdifferentialNonempty

/-- A convex function $\phi : H \to \mathbb{R}$ on a real Hilbert space that is continuous at
$x \in H$ has a nonempty subdifferential $\partial\phi(x)$. -/
theorem subdiff_nonempty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → ℝ} {x : H} (hconv : ConvexOn ℝ Set.univ φ)
    (hcont : ContinuousAt φ x) :
    (subdiff φ x).Nonempty := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt φ x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont
  obtain ⟨g, hg⟩ := hlip.nonempty_clarkeGradSubdiff
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont] at hg
  exact ⟨g, mem_subdiff_iff_add_le.mpr hg⟩

end SubdifferentialNonempty

/-! ### Bounded Perturbation Resilience -/

section BoundedPerturbationResilience

/-- The unperturbed iterative sequence $x^{k+1} = S_k(x^k)$ starting at $x_0$. -/
def algoIter {H : Type*} (S : ℕ → H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => S k (algoIter S x₀ k)

/-- Stepwise definitional equality for `algoIter`. -/
theorem algoIter_def {H : Type*} (S : ℕ → H → H) (x₀ : H) :
    ∀ k : ℕ, algoIter S x₀ k = match k with | 0 => x₀ | n + 1 => S n (algoIter S x₀ n)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `algoIter` at index `0`. -/
@[simp, grind =]
theorem algoIter_zero {H : Type*} (S : ℕ → H → H) (x₀ : H) : algoIter S x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `algoIter` at index `k + 1`. -/
@[simp, grind =]
theorem algoIter_succ {H : Type*} (S : ℕ → H → H) (x₀ : H) (k : ℕ) :
    algoIter S x₀ (k + 1) = S k (algoIter S x₀ k) :=
  rfl

/-- The perturbed iterative sequence $y^{k+1} = S_k(y^k + \beta_k v^k)$ starting at $y_0$. -/
def perturbedAlgoIter {H : Type*} [Add H] [SMul ℝ H]
    (S : ℕ → H → H) (β : ℕ → ℝ) (v : ℕ → H) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => S k (perturbedAlgoIter S β v y₀ k + β k • v k)

/-- Stepwise definitional equality for `perturbedAlgoIter`. -/
theorem perturbedAlgoIter_def {H : Type*} [Add H] [SMul ℝ H]
    (S : ℕ → H → H) (β : ℕ → ℝ) (v : ℕ → H) (y₀ : H) :
    ∀ k : ℕ,
      perturbedAlgoIter S β v y₀ k =
        match k with
        | 0 => y₀
        | n + 1 => S n (perturbedAlgoIter S β v y₀ n + β n • v n)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `perturbedAlgoIter` at index `0`. -/
@[simp, grind =]
theorem perturbedAlgoIter_zero {H : Type*} [Add H] [SMul ℝ H]
    (S : ℕ → H → H) (β : ℕ → ℝ) (v : ℕ → H) (y₀ : H) :
    perturbedAlgoIter S β v y₀ 0 = y₀ :=
  rfl

/-- Recursive step of `perturbedAlgoIter` at index `k + 1`. -/
@[simp, grind =]
theorem perturbedAlgoIter_succ {H : Type*} [Add H] [SMul ℝ H]
    (S : ℕ → H → H) (β : ℕ → ℝ) (v : ℕ → H) (y₀ : H) (k : ℕ) :
    perturbedAlgoIter S β v y₀ (k + 1) = S k (perturbedAlgoIter S β v y₀ k + β k • v k) :=
  rfl

/-- A pair $(\beta, v)$ constitutes a *bounded perturbation* if $\beta_k > 0$ for all $k$,
$\sum_{k=0}^\infty \beta_k < \infty$, and $\{v^k\}_{k=0}^\infty$ is bounded. -/
def IsBoundedPerturbation {H : Type*} [PseudoMetricSpace H] (β : ℕ → ℝ) (v : ℕ → H) : Prop :=
  (∀ k, 0 < β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v)

/-- Definitional equality for `IsBoundedPerturbation`. -/
theorem isBoundedPerturbation_def {H : Type*} [PseudoMetricSpace H] (β : ℕ → ℝ) (v : ℕ → H) :
    IsBoundedPerturbation β v =
      ((∀ k, 0 < β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v)) :=
  rfl

/-- Characterization of `IsBoundedPerturbation`. -/
@[simp, grind =]
theorem isBoundedPerturbation_iff {H : Type*} [PseudoMetricSpace H] {β : ℕ → ℝ} {v : ℕ → H} :
    IsBoundedPerturbation β v ↔
      (∀ k, 0 < β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v) :=
  Iff.rfl

/-- For any bounded perturbation $(\beta, v)$, the perturbation norms $\|\beta_k v^k\|$ are
summable. -/
theorem IsBoundedPerturbation.summable_norm_smul {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {β : ℕ → ℝ} {v : ℕ → H}
    (h : IsBoundedPerturbation β v) :
    Summable (fun k ↦ ‖β k • v k‖) := by
  rcases h with ⟨hβ_pos, hβ_sum, hv_bdd⟩
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hv_bdd
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hβ_sum.mul_right C)
  have hvk : ‖v k‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self k)
  rw [norm_smul, Real.norm_of_nonneg (hβ_pos k).le]
  exact mul_le_mul_of_nonneg_left hvk (hβ_pos k).le

/-- An algorithmic operator sequence $\{S_k\}_{k=0}^\infty$ is *bounded perturbations resilient*
with respect to $\Gamma \subseteq H$ if whenever `algoIter S x₀` converges in norm to a point of
$\Gamma$ for every $x_0 \in H$, every perturbed iteration `perturbedAlgoIter S β v y₀` with bounded
perturbation $(\beta, v)$ also converges in norm to a point of $\Gamma$ for every $y_0 \in H$. -/
def IsBoundedPerturbationResilient {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    (S : ℕ → H → H) (Γ : Set H) : Prop :=
  (∀ x₀ : H, ∃ xStar ∈ Γ, Tendsto (algoIter S x₀) atTop (𝓝 xStar)) →
  ∀ (β : ℕ → ℝ) (v : ℕ → H), IsBoundedPerturbation β v →
    ∀ y₀ : H, ∃ yStar ∈ Γ, Tendsto (perturbedAlgoIter S β v y₀) atTop (𝓝 yStar)

/-- Definitional equality for `IsBoundedPerturbationResilient`. -/
theorem isBoundedPerturbationResilient_def {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    (S : ℕ → H → H) (Γ : Set H) :
    IsBoundedPerturbationResilient S Γ =
      ((∀ x₀ : H, ∃ xStar ∈ Γ, Tendsto (algoIter S x₀) atTop (𝓝 xStar)) →
      ∀ (β : ℕ → ℝ) (v : ℕ → H), IsBoundedPerturbation β v →
        ∀ y₀ : H, ∃ yStar ∈ Γ, Tendsto (perturbedAlgoIter S β v y₀) atTop (𝓝 yStar)) :=
  rfl

/-- Characterization of `IsBoundedPerturbationResilient`. -/
@[simp, grind =]
theorem isBoundedPerturbationResilient_iff {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    {S : ℕ → H → H} {Γ : Set H} :
    IsBoundedPerturbationResilient S Γ ↔
      ((∀ x₀ : H, ∃ xStar ∈ Γ, Tendsto (algoIter S x₀) atTop (𝓝 xStar)) →
      ∀ (β : ℕ → ℝ) (v : ℕ → H), IsBoundedPerturbation β v →
        ∀ y₀ : H, ∃ yStar ∈ Γ, Tendsto (perturbedAlgoIter S β v y₀) atTop (𝓝 yStar)) :=
  Iff.rfl

/-- Weak-topology counterpart of `IsBoundedPerturbationResilient`: if `algoIter S x₀` converges
weakly to a point of $\Gamma$ for every $x_0 \in H$, then every perturbed iteration
`perturbedAlgoIter S β v y₀` with bounded perturbation $(\beta, v)$ also converges weakly to a
point of $\Gamma$ for every $y_0 \in H$. -/
def IsWeaklyBoundedPerturbationResilient {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    (S : ℕ → H → H) (Γ : Set H) : Prop :=
  (∀ x₀ : H, ∃ xStar ∈ Γ,
      Tendsto (fun k ↦ toWeakSpace ℝ H (algoIter S x₀ k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) →
  ∀ (β : ℕ → ℝ) (v : ℕ → H), IsBoundedPerturbation β v →
    ∀ y₀ : H, ∃ yStar ∈ Γ,
      Tendsto (fun k ↦ toWeakSpace ℝ H (perturbedAlgoIter S β v y₀ k))
        atTop (𝓝 (toWeakSpace ℝ H yStar))

/-- Definitional equality for `IsWeaklyBoundedPerturbationResilient`. -/
theorem isWeaklyBoundedPerturbationResilient_def {H : Type*}
    [SeminormedAddCommGroup H] [Module ℝ H] (S : ℕ → H → H) (Γ : Set H) :
    IsWeaklyBoundedPerturbationResilient S Γ =
      ((∀ x₀ : H, ∃ xStar ∈ Γ,
          Tendsto (fun k ↦ toWeakSpace ℝ H (algoIter S x₀ k))
            atTop (𝓝 (toWeakSpace ℝ H xStar))) →
      ∀ (β : ℕ → ℝ) (v : ℕ → H), IsBoundedPerturbation β v →
        ∀ y₀ : H, ∃ yStar ∈ Γ,
          Tendsto (fun k ↦ toWeakSpace ℝ H (perturbedAlgoIter S β v y₀ k))
            atTop (𝓝 (toWeakSpace ℝ H yStar))) :=
  rfl

/-- Characterization of `IsWeaklyBoundedPerturbationResilient`. -/
@[simp, grind =]
theorem isWeaklyBoundedPerturbationResilient_iff {H : Type*}
    [SeminormedAddCommGroup H] [Module ℝ H] {S : ℕ → H → H} {Γ : Set H} :
    IsWeaklyBoundedPerturbationResilient S Γ ↔
      ((∀ x₀ : H, ∃ xStar ∈ Γ,
          Tendsto (fun k ↦ toWeakSpace ℝ H (algoIter S x₀ k))
            atTop (𝓝 (toWeakSpace ℝ H xStar))) →
      ∀ (β : ℕ → ℝ) (v : ℕ → H), IsBoundedPerturbation β v →
        ∀ y₀ : H, ∃ yStar ∈ Γ,
          Tendsto (fun k ↦ toWeakSpace ℝ H (perturbedAlgoIter S β v y₀ k))
            atTop (𝓝 (toWeakSpace ℝ H yStar))) :=
  Iff.rfl

end BoundedPerturbationResilience

end Papers.arxiv_2607_26489
