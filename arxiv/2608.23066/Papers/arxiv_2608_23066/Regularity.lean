module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regularity from Geometry: Semiconvexity, Semiconcavity, and `C^{1,1}` Smoothness

Coordinate-free first- and second-order characterizations of semiconvexity, semiconcavity,
one-sided Lipschitz (hypomonotone) gradients, and global quadratic Taylor bounds on arbitrary real
inner product spaces `H` (without finite-dimensionality or completeness assumptions), together with
the converse-Baillon–Haddad derivation of global `(L + C)`-Lipschitz gradient regularity and
`ContDiff ℝ 1` smoothness.

## Main declarations

* **Geometric and first-order predicates**:
  `Papers.arxiv_2608_23066.IsSemiconcave`, `Papers.arxiv_2608_23066.IsSemiconvex`,
  `Papers.arxiv_2608_23066.IsOneSidedLipschitzGrad`,
  `Papers.arxiv_2608_23066.HasQuadUpperBound`, `Papers.arxiv_2608_23066.HasQuadLowerBound`,
  together with `_def`, `@[simp, grind =] *_iff`, monotonicity lemmas, and
  `Papers.arxiv_2608_23066.two_sided_inner_grad_sub_of_osl_of_quadUpperBound`.
* **First-order and Loewner Hessian equivalences**:
  `Papers.arxiv_2608_23066.isSemiconvex_iff_hasQuadLowerBound`,
  `Papers.arxiv_2608_23066.hasQuadLowerBound_iff_isOneSidedLipschitzGrad`,
  `Papers.arxiv_2608_23066.isSemiconvex_iff_isOneSidedLipschitzGrad`,
  `Papers.arxiv_2608_23066.isSemiconcave_iff_hasQuadUpperBound`,
  `Papers.arxiv_2608_23066.hasQuadUpperBound_iff_inner_sub_le`,
  `Papers.arxiv_2608_23066.isSemiconcave_iff_inner_sub_le`,
  `Papers.arxiv_2608_23066.isOneSidedLipschitzGrad_iff_hess_ge`, and
  `Papers.arxiv_2608_23066.hasQuadUpperBound_iff_hess_le`.
* **Global gradient Lipschitzness and `C^{1,1}` regularity**:
  `Papers.arxiv_2608_23066.cocoercive_of_convexOn_of_semiconcave`,
  `Papers.arxiv_2608_23066.lipschitz_grad_of_convexOn_of_semiconcave_zero`,
  `Papers.arxiv_2608_23066.lipschitz_grad_of_convexOn_of_semiconcave`,
  `Papers.arxiv_2608_23066.lipschitz_grad_of_semiconvex_of_semiconcave`,
  `Papers.arxiv_2608_23066.lipschitz_grad_of_osl_of_quadUpperBound`,
  `Papers.arxiv_2608_23066.hasLipschitzGrad_of_osl_of_quadUpperBound`, and
  `Papers.arxiv_2608_23066.contDiff_one_of_osl_of_quadUpperBound`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2608_23066.nonconvexCboObjective`,
  `Papers.arxiv_2608_23066.nonconvexCboGrad`,
  `Papers.arxiv_2608_23066.exists_nontrivial_nonconvex_cbo_witness`,
  `Papers.arxiv_2608_23066.semiconvex_neg_one_semiconcave_one_not_lipschitz_sum`, and
  `Papers.arxiv_2608_23066.semiconvex_one_semiconcave_neg_one_not_lipschitz_sum`.

## Source correspondence

Read against `main.tex`:

* Section 4, Assumption 4.1 and Remark 4.2:
  `IsOneSidedLipschitzGrad`, `HasQuadUpperBound`, `HasQuadLowerBound`, `IsSemiconcave`,
  `IsSemiconvex`, `isSemiconcave_iff_hasQuadUpperBound`, `hasQuadUpperBound_iff_inner_sub_le`,
  `isSemiconvex_iff_hasQuadLowerBound`, `isSemiconvex_iff_isOneSidedLipschitzGrad`,
  `two_sided_inner_grad_sub_of_osl_of_quadUpperBound`, `isOneSidedLipschitzGrad_iff_hess_ge`, and
  `hasQuadUpperBound_iff_hess_le`.
* Appendix A, Lemma and Remark:
  `cocoercive_of_convexOn_of_semiconcave`, `lipschitz_grad_of_convexOn_of_semiconcave_zero`,
  `lipschitz_grad_of_convexOn_of_semiconcave`, `lipschitz_grad_of_semiconvex_of_semiconcave`,
  `lipschitz_grad_of_osl_of_quadUpperBound`, `hasLipschitzGrad_of_osl_of_quadUpperBound`, and
  `contDiff_one_of_osl_of_quadUpperBound`.

## Formalization notes

In Appendix A, the standalone lemma statement omits the sign conditions `0 ≤ C` and `0 ≤ L`
(which hold in the main text under Assumption 4.1 where `C_{\mathscr{E}} > 0` and
`L_{\mathscr{E}} > 0`). While `ContDiff ℝ 1` smoothness holds unconditionally for arbitrary
`C, L : ℝ` (`contDiff_one_of_semiconvex_of_semiconcave`, `contDiff_one_of_osl_of_quadUpperBound`),
the quantitative Lipschitz estimate `‖∇E(x) - ∇E(y)‖ ≤ (L + C) * ‖x - y‖` requires `0 ≤ C` and
`0 ≤ L`: on any nontrivial inner product space, `E(x) = (1 / 2) * ‖x‖ ^ 2` is simultaneously
`(-1)`-semiconvex and `1`-semiconcave (`L + C = 0`) with unit-Lipschitz gradient `id`
(`semiconvex_neg_one_semiconcave_one_not_lipschitz_sum`).
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2608_23066

section DefinitionsAndBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Semiconcavity, semiconvexity, and first-order gradient conditions -/

/-- A functional `Φ : H → ℝ` on a real inner product space is `M`-semiconcave if
`x ↦ Φ x - (M / 2) * ‖x‖ ^ 2` is concave on `Set.univ`. -/
def IsSemiconcave (M : ℝ) (Φ : H → ℝ) : Prop :=
  ConcaveOn ℝ Set.univ (fun x ↦ Φ x - (M / 2) * ‖x‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2608_23066.IsSemiconcave`. -/
theorem isSemiconcave_def (M : ℝ) (Φ : H → ℝ) :
    IsSemiconcave M Φ = ConcaveOn ℝ Set.univ (fun x ↦ Φ x - (M / 2) * ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem isSemiconcave_iff {M : ℝ} {Φ : H → ℝ} :
    IsSemiconcave M Φ ↔ ConcaveOn ℝ Set.univ (fun x ↦ Φ x - (M / 2) * ‖x‖ ^ 2) := Iff.rfl

/-- A functional `Φ : H → ℝ` on a real inner product space is `C`-semiconvex if
`x ↦ Φ x + (C / 2) * ‖x‖ ^ 2` is convex on `Set.univ`. -/
def IsSemiconvex (C : ℝ) (Φ : H → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x ↦ Φ x + (C / 2) * ‖x‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2608_23066.IsSemiconvex`. -/
theorem isSemiconvex_def (C : ℝ) (Φ : H → ℝ) :
    IsSemiconvex C Φ = ConvexOn ℝ Set.univ (fun x ↦ Φ x + (C / 2) * ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem isSemiconvex_iff {C : ℝ} {Φ : H → ℝ} :
    IsSemiconvex C Φ ↔ ConvexOn ℝ Set.univ (fun x ↦ Φ x + (C / 2) * ‖x‖ ^ 2) := Iff.rfl

/-- One-sided Lipschitz (hypomonotonicity) lower bound on a gradient field `grad : H → H` with
constant `C : ℝ`: `-C * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ` for all `x, y : H`. -/
def IsOneSidedLipschitzGrad (C : ℝ) (grad : H → H) : Prop :=
  ∀ x y : H, -C * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ

/-- Defining formula for `Papers.arxiv_2608_23066.IsOneSidedLipschitzGrad`. -/
theorem isOneSidedLipschitzGrad_def (C : ℝ) (grad : H → H) :
    IsOneSidedLipschitzGrad C grad =
      ∀ x y : H, -C * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ := rfl

@[simp, grind =]
theorem isOneSidedLipschitzGrad_iff {C : ℝ} {grad : H → H} :
    IsOneSidedLipschitzGrad C grad ↔
      ∀ x y : H, -C * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ := Iff.rfl

/-- Global quadratic Taylor upper bound on `Φ : H → ℝ` with gradient field `grad : H → H` and
constant `L : ℝ`: `Φ y - Φ x ≤ ⟪grad x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y : H`. -/
def HasQuadUpperBound (L : ℝ) (Φ : H → ℝ) (grad : H → H) : Prop :=
  ∀ x y : H, Φ y - Φ x ≤ ⟪grad x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2

/-- Defining formula for `Papers.arxiv_2608_23066.HasQuadUpperBound`. -/
theorem hasQuadUpperBound_def (L : ℝ) (Φ : H → ℝ) (grad : H → H) :
    HasQuadUpperBound L Φ grad =
      ∀ x y : H, Φ y - Φ x ≤ ⟪grad x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := rfl

@[simp, grind =]
theorem hasQuadUpperBound_iff {L : ℝ} {Φ : H → ℝ} {grad : H → H} :
    HasQuadUpperBound L Φ grad ↔
      ∀ x y : H, Φ y - Φ x ≤ ⟪grad x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := Iff.rfl

/-- Global quadratic Taylor lower bound on `Φ : H → ℝ` with gradient field `grad : H → H` and
constant `C : ℝ`: `Φ x + ⟪grad x, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ Φ y` for all `x, y : H`. -/
def HasQuadLowerBound (C : ℝ) (Φ : H → ℝ) (grad : H → H) : Prop :=
  ∀ x y : H, Φ x + ⟪grad x, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ Φ y

/-- Defining formula for `Papers.arxiv_2608_23066.HasQuadLowerBound`. -/
theorem hasQuadLowerBound_def (C : ℝ) (Φ : H → ℝ) (grad : H → H) :
    HasQuadLowerBound C Φ grad =
      ∀ x y : H, Φ x + ⟪grad x, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ Φ y := rfl

@[simp, grind =]
theorem hasQuadLowerBound_iff {C : ℝ} {Φ : H → ℝ} {grad : H → H} :
    HasQuadLowerBound C Φ grad ↔
      ∀ x y : H, Φ x + ⟪grad x, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ Φ y := Iff.rfl

/-- `C`-semiconvexity on `H` coincides with `(-C)`-strong convexity on `Set.univ`. -/
theorem isSemiconvex_iff_strongConvexOn {C : ℝ} {Φ : H → ℝ} :
    IsSemiconvex C Φ ↔ StrongConvexOn Set.univ (-C) Φ := by
  rw [isSemiconvex_iff, strongConvexOn_iff_convex]
  simp only [neg_div, neg_mul, sub_neg_eq_add]

/-- `M`-semiconcavity on `H` coincides with `(-M)`-strong concavity on `Set.univ`. -/
theorem isSemiconcave_iff_strongConcaveOn {M : ℝ} {Φ : H → ℝ} :
    IsSemiconcave M Φ ↔ StrongConcaveOn Set.univ (-M) Φ := by
  rw [isSemiconcave_iff, strongConcaveOn_iff_convex]
  simp only [neg_div, neg_mul, ← sub_eq_add_neg]

/-- Negation duality between `M`-semiconcavity of `Φ` and `M`-semiconvexity of `-Φ`. -/
theorem isSemiconcave_iff_isSemiconvex_neg {M : ℝ} {Φ : H → ℝ} :
    IsSemiconcave M Φ ↔ IsSemiconvex M (fun x ↦ -Φ x) := by
  rw [isSemiconcave_iff, isSemiconvex_iff, ← neg_convexOn_iff]
  exact ⟨fun h ↦ h.congr fun x _ ↦ by simp only [Pi.neg_apply]; ring,
    fun h ↦ h.congr fun x _ ↦ by simp only [Pi.neg_apply]; ring⟩

/-- Monotonicity of `IsSemiconvex` in the constant `C ≤ C'`. -/
theorem IsSemiconvex.mono {C C' : ℝ} {Φ : H → ℝ} (h : IsSemiconvex C Φ) (hCC' : C ≤ C') :
    IsSemiconvex C' Φ :=
  isSemiconvex_iff_strongConvexOn.2
    ((isSemiconvex_iff_strongConvexOn.1 h).mono (neg_le_neg hCC'))

/-- Monotonicity of `IsSemiconcave` in the constant `M ≤ M'`. -/
theorem IsSemiconcave.mono {M M' : ℝ} {Φ : H → ℝ} (h : IsSemiconcave M Φ) (hMM' : M ≤ M') :
    IsSemiconcave M' Φ :=
  isSemiconcave_iff_strongConcaveOn.2
    ((isSemiconcave_iff_strongConcaveOn.1 h).mono (neg_le_neg hMM'))

/-- Monotonicity of `IsOneSidedLipschitzGrad` in the constant `C ≤ C'`. -/
theorem IsOneSidedLipschitzGrad.mono {C C' : ℝ} {grad : H → H}
    (h : IsOneSidedLipschitzGrad C grad) (hCC' : C ≤ C') :
    IsOneSidedLipschitzGrad C' grad := fun x y ↦
  (mul_le_mul_of_nonneg_right (neg_le_neg hCC') (sq_nonneg _)).trans (h x y)

/-- Monotonicity of `HasQuadUpperBound` in the constant `L ≤ L'`. -/
theorem HasQuadUpperBound.mono {L L' : ℝ} {Φ : H → ℝ} {grad : H → H}
    (h : HasQuadUpperBound L Φ grad) (hLL' : L ≤ L') :
    HasQuadUpperBound L' Φ grad := fun x y ↦
  (h x y).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLL' zero_le_two) (sq_nonneg _)) _)

/-- Monotonicity of `HasQuadLowerBound` in the constant `C ≤ C'`. -/
theorem HasQuadLowerBound.mono {C C' : ℝ} {Φ : H → ℝ} {grad : H → H}
    (h : HasQuadLowerBound C Φ grad) (hCC' : C ≤ C') :
    HasQuadLowerBound C' Φ grad := fun x y ↦
  (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCC' zero_le_two) (sq_nonneg _))
    _).trans (h x y)

/-- Monotone-shift reformulation of `IsOneSidedLipschitzGrad`: `grad` is one-sided Lipschitz with
constant `C` iff `x ↦ grad x + C • x` is monotone (`0 ≤ ⟪(grad x + C • x) - (grad y + C • y),
x - y⟫_ℝ`). -/
theorem isOneSidedLipschitzGrad_iff_inner_add_smul_nonneg {C : ℝ} {grad : H → H} :
    IsOneSidedLipschitzGrad C grad ↔
      ∀ x y : H, 0 ≤ ⟪(grad x + C • x) - (grad y + C • y), x - y⟫_ℝ := by
  rw [isOneSidedLipschitzGrad_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (grad x + C • x) - (grad y + C • y) = (grad x - grad y) + C • (x - y) := by
    rw [smul_sub]
    abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith

/-- Symmetrizing `HasQuadUpperBound` by interchanging `x` and `y` yields the upper directional
variation bound `⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2`. -/
theorem HasQuadUpperBound.inner_sub_le {L : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hub : HasQuadUpperBound L Φ grad) (x y : H) :
    ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
  have h1 := hub x y
  have h2 := hub y x
  rw [norm_sub_rev y x] at h1
  have hin : ⟪grad x - grad y, x - y⟫_ℝ = -⟪grad x, y - x⟫_ℝ - ⟪grad y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- Symmetrizing `HasQuadLowerBound` by interchanging `x` and `y` yields
`IsOneSidedLipschitzGrad`. -/
theorem HasQuadLowerBound.isOneSidedLipschitzGrad {C : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hlb : HasQuadLowerBound C Φ grad) :
    IsOneSidedLipschitzGrad C grad := fun x y ↦ by
  have h1 := hlb x y
  have h2 := hlb y x
  rw [norm_sub_rev y x] at h1
  have hin : ⟪grad x - grad y, x - y⟫_ℝ = -⟪grad x, y - x⟫_ℝ - ⟪grad y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- Combining `IsOneSidedLipschitzGrad C grad` and `HasQuadUpperBound L Φ grad` gives two-sided
directional control `-C * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2`. -/
theorem two_sided_inner_grad_sub_of_osl_of_quadUpperBound {C L : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hosl : IsOneSidedLipschitzGrad C grad) (hub : HasQuadUpperBound L Φ grad) (x y : H) :
    -C * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ ∧
      ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 :=
  ⟨hosl x y, hub.inner_sub_le x y⟩

/-! ### First-order and Loewner Hessian characterizations -/

private lemma hasQuadUpperBound_iff_hasQuadLowerBound_neg {L : ℝ} {Φ : H → ℝ} {grad : H → H} :
    HasQuadUpperBound L Φ grad ↔
      HasQuadLowerBound L (fun x ↦ -Φ x) (fun x ↦ -grad x) := by
  simp only [hasQuadUpperBound_iff, hasQuadLowerBound_iff, inner_neg_left]
  exact forall₂_congr fun x y ↦ by constructor <;> intro h <;> linarith

private lemma hasFDerivAt_neg_innerSL {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) (x : H) :
    HasFDerivAt (fun z ↦ -Φ z) (innerSL ℝ (-grad x)) x := by
  simpa only [map_neg] using (hd x).fun_neg

/-- First-order paraboloid characterization of `C`-semiconvexity: for a Fréchet differentiable
functional `Φ : H → ℝ` with gradient `grad`, `IsSemiconvex C Φ` holds iff `HasQuadLowerBound C Φ
grad` holds (valid for every `C : ℝ`). -/
theorem isSemiconvex_iff_hasQuadLowerBound {C : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    IsSemiconvex C Φ ↔ HasQuadLowerBound C Φ grad := by
  rw [isSemiconvex_iff_strongConvexOn,
    strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hd x).hasFDerivWithinAt),
    hasQuadLowerBound_iff]
  simp only [mem_univ, forall_const, innerSL_apply_apply, neg_div, neg_mul, ← sub_eq_add_neg]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Equivalence between `HasQuadLowerBound C Φ grad` and `IsOneSidedLipschitzGrad C grad` for any
Fréchet differentiable functional `Φ : H → ℝ` with gradient `grad` and any `C : ℝ`. -/
theorem hasQuadLowerBound_iff_isOneSidedLipschitzGrad {C : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    HasQuadLowerBound C Φ grad ↔ IsOneSidedLipschitzGrad C grad := by
  have ht := tangent_le_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ (m := -C)
    (f := Φ) (f' := fun x ↦ innerSL ℝ (grad x)) (fun x _ ↦ (hd x).hasFDerivWithinAt)
  simp only [mem_univ, forall_const, sub_apply, innerSL_apply_apply,
    ← inner_sub_left, neg_div] at ht
  rw [hasQuadLowerBound_iff, isOneSidedLipschitzGrad_iff]
  exact ⟨fun h x y ↦ by linarith [(ht.1 fun u v ↦ by linarith [h v u]) x y],
    fun h x y ↦ by linarith [(ht.2 fun u v ↦ by linarith [h u v]) y x]⟩

/-- First-order gradient characterization of `C`-semiconvexity: for a Fréchet differentiable
functional `Φ : H → ℝ` with gradient `grad`, `IsSemiconvex C Φ` holds iff `IsOneSidedLipschitzGrad
C grad` holds (valid for every `C : ℝ`). -/
theorem isSemiconvex_iff_isOneSidedLipschitzGrad {C : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    IsSemiconvex C Φ ↔ IsOneSidedLipschitzGrad C grad :=
  (isSemiconvex_iff_hasQuadLowerBound hd).trans (hasQuadLowerBound_iff_isOneSidedLipschitzGrad hd)

/-- First-order paraboloid characterization of `L`-semiconcavity: for a Fréchet differentiable
functional `Φ : H → ℝ` with gradient `grad`, `IsSemiconcave L Φ` holds iff `HasQuadUpperBound L Φ
grad` holds (valid for every `L : ℝ`). -/
theorem isSemiconcave_iff_hasQuadUpperBound {L : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    IsSemiconcave L Φ ↔ HasQuadUpperBound L Φ grad := by
  rw [isSemiconcave_iff_isSemiconvex_neg,
    isSemiconvex_iff_hasQuadLowerBound (hasFDerivAt_neg_innerSL hd),
    hasQuadUpperBound_iff_hasQuadLowerBound_neg]

/-- Equivalence between the global quadratic upper bound `HasQuadUpperBound L Φ grad` and the
one-sided upper gradient inequality `∀ x y, ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2` for any
Fréchet differentiable functional `Φ : H → ℝ` with gradient `grad` and any `L : ℝ`. -/
theorem hasQuadUpperBound_iff_inner_sub_le {L : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    HasQuadUpperBound L Φ grad ↔
      ∀ x y : H, ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
  rw [hasQuadUpperBound_iff_hasQuadLowerBound_neg,
    hasQuadLowerBound_iff_isOneSidedLipschitzGrad (hasFDerivAt_neg_innerSL hd),
    isOneSidedLipschitzGrad_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [show -grad x - -grad y = -(grad x - grad y) by abel, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Equivalence between `L`-semiconcavity and the one-sided upper gradient bound
`∀ x y, ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2` for a Fréchet differentiable functional `Φ`
with gradient `grad`. -/
theorem isSemiconcave_iff_inner_sub_le {L : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    IsSemiconcave L Φ ↔
      ∀ x y : H, ⟪grad x - grad y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 :=
  (isSemiconcave_iff_hasQuadUpperBound hd).trans (hasQuadUpperBound_iff_inner_sub_le hd)

private lemma hasDerivAt_inner_grad_line {grad : H → H} {hess : H → H →L[ℝ] H}
    (hhess : ∀ x : H, HasFDerivAt grad (hess x) x) (x v : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪grad (x + s • v), v⟫_ℝ) ⟪hess (x + t • v) v, v⟫_ℝ t := by
  have hseg : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hg : HasDerivAt (fun s : ℝ ↦ grad (x + s • v)) (hess (x + t • v) v) t :=
    (hhess (x + t • v)).comp_hasDerivAt t hseg
  have hin : HasDerivAt (fun s : ℝ ↦ ⟪v, grad (x + s • v)⟫_ℝ) ⟪v, hess (x + t • v) v⟫_ℝ t :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hg
  simpa only [real_inner_comm v] using hin

/-- Loewner-order second-order characterization of `IsOneSidedLipschitzGrad`: if `grad : H → H`
has Fréchet derivative `hess x : H →L[ℝ] H` at every `x : H`, then `IsOneSidedLipschitzGrad C grad`
holds if and only if `-C * ‖v‖ ^ 2 ≤ ⟪hess x v, v⟫_ℝ` for all `x, v : H`. -/
theorem isOneSidedLipschitzGrad_iff_hess_ge {C : ℝ} {grad : H → H} {hess : H → H →L[ℝ] H}
    (hhess : ∀ x : H, HasFDerivAt grad (hess x) x) :
    IsOneSidedLipschitzGrad C grad ↔ ∀ x v : H, -C * ‖v‖ ^ 2 ≤ ⟪hess x v, v⟫_ℝ := by
  rw [isOneSidedLipschitzGrad_iff]
  constructor
  · intro hosl x v
    let ψ : ℝ → ℝ := fun t ↦ ⟪grad (x + t • v), v⟫_ℝ
    have hd0 : HasDerivAt ψ ⟪hess x v, v⟫_ℝ 0 := by
      simpa only [zero_smul, add_zero] using hasDerivAt_inner_grad_line hhess x v 0
    have hsl : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 ⟪hess x v, v⟫_ℝ) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd0.hasDerivWithinAt
    refine ge_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hstep := hosl (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      real_inner_smul_right] at hstep
    have hdiv : -C * ‖v‖ ^ 2 ≤ t⁻¹ * ⟪grad (x + t • v) - grad x, v⟫_ℝ := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      have hmul : t ^ 2 * (-C * ‖v‖ ^ 2) ≤ t ^ 2 * (t⁻¹ * ⟪grad (x + t • v) - grad x, v⟫_ℝ) := by
        have hts : t ^ 2 * (t⁻¹ * ⟪grad (x + t • v) - grad x, v⟫_ℝ) =
            t * ⟪grad (x + t • v) - grad x, v⟫_ℝ := by
          field_simp [ht.ne']
        linarith
      exact le_of_mul_le_mul_left hmul ht2
    simpa only [slope_def_field, ψ, sub_zero, zero_smul, add_zero, ← inner_sub_left,
      div_eq_inv_mul] using hdiv
  · intro hge x y
    set v : H := x - y
    let φ : ℝ → ℝ := fun t ↦ ⟪grad (y + t • v), v⟫_ℝ + C * ‖v‖ ^ 2 * t
    have hφ : ∀ t : ℝ, HasDerivAt φ (⟪hess (y + t • v) v, v⟫_ℝ + C * ‖v‖ ^ 2) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ C * ‖v‖ ^ 2 * s) (C * ‖v‖ ^ 2) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (C * ‖v‖ ^ 2)
      exact (hasDerivAt_inner_grad_line hhess y v t).add hlin
    have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
      fun t _ ↦ (hφ t).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
        HasDerivWithinAt φ (⟪hess (y + t • v) v, v⟫_ℝ + C * ‖v‖ ^ 2)
          (interior (Icc (0 : ℝ) 1)) t :=
      fun t _ ↦ (hφ t).hasDerivWithinAt
    have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1),
        0 ≤ ⟪hess (y + t • v) v, v⟫_ℝ + C * ‖v‖ ^ 2 := fun t _ ↦ by
      linarith [hge (y + t • v) v]
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hnonneg
    have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [φ, zero_smul, add_zero, mul_zero, one_smul, mul_one, v, add_sub_cancel] at h01
    rw [inner_sub_left]
    linarith

/-- Loewner-order second-order characterization of `HasQuadLowerBound`: for twice Fréchet
differentiable `Φ : H → ℝ` with gradient `grad` and Hessian operator `hess`, `HasQuadLowerBound C
Φ grad` holds iff `-C * ‖v‖ ^ 2 ≤ ⟪hess x v, v⟫_ℝ` for all `x, v : H`. -/
theorem hasQuadLowerBound_iff_hess_ge {C : ℝ} {Φ : H → ℝ} {grad : H → H}
    {hess : H → H →L[ℝ] H} (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    (hhess : ∀ x : H, HasFDerivAt grad (hess x) x) :
    HasQuadLowerBound C Φ grad ↔ ∀ x v : H, -C * ‖v‖ ^ 2 ≤ ⟪hess x v, v⟫_ℝ :=
  (hasQuadLowerBound_iff_isOneSidedLipschitzGrad hd).trans
    (isOneSidedLipschitzGrad_iff_hess_ge hhess)

/-- Loewner-order second-order characterization of `IsSemiconvex`: for twice Fréchet differentiable
`Φ : H → ℝ` with gradient `grad` and Hessian operator `hess`, `IsSemiconvex C Φ` holds iff
`-C * ‖v‖ ^ 2 ≤ ⟪hess x v, v⟫_ℝ` for all `x, v : H`. -/
theorem isSemiconvex_iff_hess_ge {C : ℝ} {Φ : H → ℝ} {grad : H → H}
    {hess : H → H →L[ℝ] H} (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    (hhess : ∀ x : H, HasFDerivAt grad (hess x) x) :
    IsSemiconvex C Φ ↔ ∀ x v : H, -C * ‖v‖ ^ 2 ≤ ⟪hess x v, v⟫_ℝ :=
  (isSemiconvex_iff_isOneSidedLipschitzGrad hd).trans (isOneSidedLipschitzGrad_iff_hess_ge hhess)

/-- Loewner-order second-order characterization of `HasQuadUpperBound`: for twice Fréchet
differentiable `Φ : H → ℝ` with gradient `grad` and Hessian operator `hess`, `HasQuadUpperBound L
Φ grad` holds iff `⟪hess x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2` for all `x, v : H`. -/
theorem hasQuadUpperBound_iff_hess_le {L : ℝ} {Φ : H → ℝ} {grad : H → H}
    {hess : H → H →L[ℝ] H} (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    (hhess : ∀ x : H, HasFDerivAt grad (hess x) x) :
    HasQuadUpperBound L Φ grad ↔ ∀ x v : H, ⟪hess x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
  rw [hasQuadUpperBound_iff_hasQuadLowerBound_neg,
    hasQuadLowerBound_iff_hess_ge (hasFDerivAt_neg_innerSL hd) (fun x ↦ (hhess x).fun_neg)]
  refine forall₂_congr fun x v ↦ ?_
  rw [neg_apply, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Loewner-order second-order characterization of `IsSemiconcave`: for twice Fréchet
differentiable `Φ : H → ℝ` with gradient `grad` and Hessian operator `hess`, `IsSemiconcave L Φ`
holds iff `⟪hess x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2` for all `x, v : H`. -/
theorem isSemiconcave_iff_hess_le {L : ℝ} {Φ : H → ℝ} {grad : H → H}
    {hess : H → H →L[ℝ] H} (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    (hhess : ∀ x : H, HasFDerivAt grad (hess x) x) :
    IsSemiconcave L Φ ↔ ∀ x v : H, ⟪hess x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2 :=
  (isSemiconcave_iff_hasQuadUpperBound hd).trans (hasQuadUpperBound_iff_hess_le hd hhess)

end DefinitionsAndBridges

/-! ### Global gradient Lipschitzness and `C^{1,1}` regularity from geometry -/

section RegularityFromGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Converse-Baillon–Haddad `(1 / M)`-cocoercivity: if `0 < M` and `Φ : H → ℝ` is convex,
`M`-semiconcave, and Fréchet differentiable with gradient `grad`, then
`(1 / M) * ‖grad x - grad y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ` for all `x, y : H`. -/
theorem cocoercive_of_convexOn_of_semiconcave {M : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hM : 0 < M) (hconv : ConvexOn ℝ Set.univ Φ) (hsemi : IsSemiconcave M Φ)
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) (x y : H) :
    (1 / M) * ‖grad x - grad y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ := by
  have hub := (isSemiconcave_iff_hasQuadUpperBound hd).1 hsemi
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hM hconv hd
    (fun u v ↦ by linarith [hub u v]) x y
  have hmul := mul_le_mul_of_nonneg_left hbh (one_div_nonneg.2 hM.le)
  rwa [← mul_assoc, one_div_mul_cancel hM.ne', one_mul] at hmul

/-- When `Φ : H → ℝ` is simultaneously convex and `0`-semiconcave (hence affine), its gradient
field `grad` is globally constant (`grad x = grad y`). -/
theorem grad_eq_of_convexOn_of_semiconcave_zero {Φ : H → ℝ} {grad : H → H}
    (hconv : ConvexOn ℝ Set.univ Φ) (hsemi : IsSemiconcave 0 Φ)
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) (x y : H) :
    grad x = grad y := by
  have hub := (isSemiconcave_iff_hasQuadUpperBound hd).1 hsemi
  have haff (u v : H) : Φ v - Φ u = ⟪grad u, v - u⟫_ℝ := by
    have hlow := hconv.add_inner_le_of_hasFDerivAt (hd u) v
    have hupp := hub u v
    linarith
  have horth (w : H) : ⟪grad x - grad y, w⟫_ℝ = 0 := by
    have h1 := haff x (y + w)
    have h2 := haff x y
    have h3 := haff y (y + w)
    rw [show y + w - x = (y - x) + w by abel, inner_add_right] at h1
    rw [add_sub_cancel_left] at h3
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (horth (grad x - grad y)))

/-- Degenerate `M = 0` gradient Lipschitz bound for a convex `0`-semiconcave functional:
`‖grad x - grad y‖ ≤ 0 * ‖x - y‖`. -/
theorem lipschitz_grad_of_convexOn_of_semiconcave_zero {Φ : H → ℝ} {grad : H → H}
    (hconv : ConvexOn ℝ Set.univ Φ) (hsemi : IsSemiconcave 0 Φ)
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) (x y : H) :
    ‖grad x - grad y‖ ≤ 0 * ‖x - y‖ := by
  rw [grad_eq_of_convexOn_of_semiconcave_zero hconv hsemi hd x y, sub_self, norm_zero, zero_mul]

/-- Convexity and `M`-semiconcavity (`0 ≤ M`) imply global `M`-Lipschitz continuity of the
gradient: `‖grad x - grad y‖ ≤ M * ‖x - y‖` for all `x, y : H`. -/
theorem lipschitz_grad_of_convexOn_of_semiconcave {M : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hM : 0 ≤ M) (hconv : ConvexOn ℝ Set.univ Φ) (hsemi : IsSemiconcave M Φ)
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) (x y : H) :
    ‖grad x - grad y‖ ≤ M * ‖x - y‖ := by
  rcases hM.eq_or_lt with rfl | hMpos
  · exact lipschitz_grad_of_convexOn_of_semiconcave_zero hconv hsemi hd x y
  · by_cases h0 : ‖grad x - grad y‖ = 0
    · rw [h0]
      exact mul_nonneg hMpos.le (norm_nonneg _)
    · have hgpos : 0 < ‖grad x - grad y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hcoc := cocoercive_of_convexOn_of_semiconcave hMpos hconv hsemi hd x y
      have hcs : (1 / M) * ‖grad x - grad y‖ ^ 2 ≤ ‖grad x - grad y‖ * ‖x - y‖ :=
        hcoc.trans (real_inner_le_norm (grad x - grad y) (x - y))
      have hmul := mul_le_mul_of_nonneg_left hcs hMpos.le
      rw [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul, sq] at hmul
      exact le_of_mul_le_mul_left (by linarith) hgpos

/-- Convexity and `M`-semiconcavity (`0 ≤ M`) yield `TauCeti.HasLipschitzGrad M Φ grad`. -/
theorem hasLipschitzGrad_of_convexOn_of_semiconcave {M : ℝ} {Φ : H → ℝ} {grad : H → H}
    (hM : 0 ≤ M) (hconv : ConvexOn ℝ Set.univ Φ) (hsemi : IsSemiconcave M Φ)
    (hd : ∀ x : H, HasFDerivAt Φ (innerSL ℝ (grad x)) x) :
    TauCeti.HasLipschitzGrad M Φ grad :=
  TauCeti.hasLipschitzGrad_iff.2
    ⟨hM, hd, lipschitz_grad_of_convexOn_of_semiconcave hM hconv hsemi hd⟩

private lemma hasFDerivAt_add_half_mul_norm_sq {c : ℝ} {f : H → ℝ} {g : H → H} {x : H}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasFDerivAt (fun z ↦ f z + (c / 2) * ‖z‖ ^ 2) (innerSL ℝ (g x + c • x)) x := by
  have hsub := TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := -c) hd
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
  · dsimp only
    ring
  · congr 1
    rw [neg_smul, sub_neg_eq_add]

/-- Simultaneous `C`-semiconvexity and `L`-semiconcavity (`0 ≤ C`, `0 ≤ L`) of a Fréchet
differentiable functional `E : H → ℝ` with gradient `grad` imply the global gradient Lipschitz
estimate `‖grad x - grad y‖ ≤ (L + C) * ‖x - y‖` for all `x, y : H`. -/
theorem lipschitz_grad_of_semiconvex_of_semiconcave {C L : ℝ} {E : H → ℝ} {grad : H → H}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hconv : IsSemiconvex C E) (hconc : IsSemiconcave L E) (x y : H) :
    ‖grad x - grad y‖ ≤ (L + C) * ‖x - y‖ := by
  let F : H → ℝ := fun z ↦ E z + (C / 2) * ‖z‖ ^ 2
  let G : H → ℝ := fun z ↦ (L / 2) * ‖z‖ ^ 2 - E z
  let gradF : H → H := fun z ↦ grad z + C • z
  let gradG : H → H := fun z ↦ L • z - grad z
  have hF_conv : ConvexOn ℝ Set.univ F := isSemiconvex_iff.1 hconv
  have hG_conv : ConvexOn ℝ Set.univ G :=
    (isSemiconcave_iff.1 hconc).neg.congr fun z _ ↦ by
      simp only [G, Pi.neg_apply]
      ring
  have hF_conc : IsSemiconcave (L + C) F :=
    isSemiconcave_iff.2 <| hG_conv.neg.congr fun z _ ↦ by
      simp only [F, G, Pi.neg_apply]
      ring
  have hG_conc : IsSemiconcave (L + C) G :=
    isSemiconcave_iff.2 <| hF_conv.neg.congr fun z _ ↦ by
      simp only [F, G, Pi.neg_apply]
      ring
  have hF_deriv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z := fun z ↦
    hasFDerivAt_add_half_mul_norm_sq (hd z)
  have hG_deriv : ∀ z : H, HasFDerivAt G (innerSL ℝ (gradG z)) z := fun z ↦ by
    have hneg := hasFDerivAt_add_half_mul_norm_sq (c := L) (f := fun w ↦ -E w)
      (g := fun w ↦ -grad w) (hasFDerivAt_neg_innerSL hd z)
    refine (hneg.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · simp only [G]
      ring
    · congr 1
      dsimp only [gradG]
      abel
  have hLC : 0 ≤ L + C := add_nonneg hL hC
  have hF_lip := lipschitz_grad_of_convexOn_of_semiconcave hLC hF_conv hF_conc hF_deriv x y
  have hG_lip := lipschitz_grad_of_convexOn_of_semiconcave hLC hG_conv hG_conc hG_deriv x y
  rcases hLC.eq_or_lt with hLC0 | hLC_pos
  · have hC0 : C = 0 := by linarith
    have hgradF : gradF x - gradF y = grad x - grad y := by simp [gradF, hC0]
    rw [hgradF] at hF_lip
    linarith
  · have hcomb : (L + C) • (grad x - grad y) = L • (gradF x - gradF y) - C • (gradG x - gradG y) :=
      by dsimp only [gradF, gradG]; module
    have hnorm : (L + C) * ‖grad x - grad y‖ ≤ (L + C) * ((L + C) * ‖x - y‖) := by
      calc (L + C) * ‖grad x - grad y‖
          = ‖(L + C) • (grad x - grad y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hLC_pos.le]
        _ = ‖L • (gradF x - gradF y) - C • (gradG x - gradG y)‖ := by rw [hcomb]
        _ ≤ ‖L • (gradF x - gradF y)‖ + ‖C • (gradG x - gradG y)‖ := norm_sub_le _ _
        _ = L * ‖gradF x - gradF y‖ + C * ‖gradG x - gradG y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hL, Real.norm_of_nonneg hC]
        _ ≤ L * ((L + C) * ‖x - y‖) + C * ((L + C) * ‖x - y‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hF_lip hL) (mul_le_mul_of_nonneg_left hG_lip hC)
        _ = (L + C) * ((L + C) * ‖x - y‖) := by ring
    exact le_of_mul_le_mul_left hnorm hLC_pos

/-- Simultaneous `C`-semiconvexity and `L`-semiconcavity (`0 ≤ C`, `0 ≤ L`) yield
`TauCeti.HasLipschitzGrad (L + C) E grad`. -/
theorem hasLipschitzGrad_of_semiconvex_of_semiconcave {C L : ℝ} {E : H → ℝ} {grad : H → H}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hconv : IsSemiconvex C E) (hconc : IsSemiconcave L E) :
    TauCeti.HasLipschitzGrad (L + C) E grad :=
  TauCeti.hasLipschitzGrad_iff.2
    ⟨add_nonneg hL hC, hd, lipschitz_grad_of_semiconvex_of_semiconcave hC hL hd hconv hconc⟩

/-- Every functional `E : H → ℝ` satisfying `TauCeti.HasLipschitzGrad M E grad` is continuously
Fréchet differentiable (`ContDiff ℝ 1 E`). -/
theorem contDiff_one_of_hasLipschitzGrad {M : ℝ} {E : H → ℝ} {grad : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad M E grad) :
    ContDiff ℝ 1 E :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨fun x ↦ innerSL ℝ (grad x), (innerSL ℝ).continuous.comp hsmooth.continuous_grad,
      hsmooth.hasFDerivAt⟩

/-- Every Fréchet differentiable functional `E : H → ℝ` that is simultaneously `C`-semiconvex and
`L`-semiconcave (for arbitrary `C, L : ℝ`) belongs to `C^1(H)` (`ContDiff ℝ 1 E`). -/
theorem contDiff_one_of_semiconvex_of_semiconcave {C L : ℝ} {E : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hconv : IsSemiconvex C E) (hconc : IsSemiconcave L E) :
    ContDiff ℝ 1 E :=
  contDiff_one_of_hasLipschitzGrad <|
    hasLipschitzGrad_of_semiconvex_of_semiconcave (le_max_right C 0) (le_max_right L 0) hd
      (hconv.mono (le_max_left C 0)) (hconc.mono (le_max_left L 0))

/-- Combining `IsOneSidedLipschitzGrad C grad` and `HasQuadUpperBound L E grad` (`0 ≤ C`, `0 ≤ L`)
for a Fréchet differentiable functional `E : H → ℝ` with gradient `grad` implies the global
`(L + C)`-Lipschitz gradient bound `‖grad x - grad y‖ ≤ (L + C) * ‖x - y‖`. -/
theorem lipschitz_grad_of_osl_of_quadUpperBound {C L : ℝ} {E : H → ℝ} {grad : H → H}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C grad) (hub : HasQuadUpperBound L E grad) (x y : H) :
    ‖grad x - grad y‖ ≤ (L + C) * ‖x - y‖ :=
  lipschitz_grad_of_semiconvex_of_semiconcave hC hL hd
    ((isSemiconvex_iff_isOneSidedLipschitzGrad hd).2 hosl)
    ((isSemiconcave_iff_hasQuadUpperBound hd).2 hub) x y

/-- Combining `IsOneSidedLipschitzGrad C grad` and `HasQuadUpperBound L E grad` (`0 ≤ C`, `0 ≤ L`)
for a Fréchet differentiable functional `E : H → ℝ` yields `TauCeti.HasLipschitzGrad (L + C) E
grad`. -/
theorem hasLipschitzGrad_of_osl_of_quadUpperBound {C L : ℝ} {E : H → ℝ} {grad : H → H}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C grad) (hub : HasQuadUpperBound L E grad) :
    TauCeti.HasLipschitzGrad (L + C) E grad :=
  TauCeti.hasLipschitzGrad_iff.2
    ⟨add_nonneg hL hC, hd, lipschitz_grad_of_osl_of_quadUpperBound hC hL hd hosl hub⟩

/-- Every Fréchet differentiable functional `E : H → ℝ` whose gradient satisfies
`IsOneSidedLipschitzGrad C grad` and `HasQuadUpperBound L E grad` (for arbitrary `C, L : ℝ`) is
continuously Fréchet differentiable (`ContDiff ℝ 1 E`). -/
theorem contDiff_one_of_osl_of_quadUpperBound {C L : ℝ} {E : H → ℝ} {grad : H → H}
    (hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x)
    (hosl : IsOneSidedLipschitzGrad C grad) (hub : HasQuadUpperBound L E grad) :
    ContDiff ℝ 1 E :=
  contDiff_one_of_semiconvex_of_semiconcave hd
    ((isSemiconvex_iff_isOneSidedLipschitzGrad hd).2 hosl)
    ((isSemiconcave_iff_hasQuadUpperBound hd).2 hub)

end RegularityFromGeometry

/-! ### Non-vacuity and sharpness witnesses on nontrivial inner product spaces -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth non-convex nonnegative objective `x ↦ (1 / 2) * ‖x‖ ^ 2 + 2 * (1 + Real.cos ⟪x, e⟫_ℝ)`
along a direction `e : H` on an arbitrary real inner product space `H`. -/
noncomputable def nonconvexCboObjective (e : H) (x : H) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2 + 2 * (1 + Real.cos ⟪x, e⟫_ℝ)

/-- Defining formula for `Papers.arxiv_2608_23066.nonconvexCboObjective`. -/
theorem nonconvexCboObjective_def (e : H) (x : H) :
    nonconvexCboObjective e x = (1 / 2) * ‖x‖ ^ 2 + 2 * (1 + Real.cos ⟪x, e⟫_ℝ) := rfl

@[simp, grind =]
theorem nonconvexCboObjective_apply (e : H) (x : H) :
    nonconvexCboObjective e x = (1 / 2) * ‖x‖ ^ 2 + 2 * (1 + Real.cos ⟪x, e⟫_ℝ) := rfl

/-- Gradient field `x ↦ x - (2 * Real.sin ⟪x, e⟫_ℝ) • e` of `nonconvexCboObjective e`. -/
noncomputable def nonconvexCboGrad (e : H) (x : H) : H :=
  x - (2 * Real.sin ⟪x, e⟫_ℝ) • e

/-- Defining formula for `Papers.arxiv_2608_23066.nonconvexCboGrad`. -/
theorem nonconvexCboGrad_def (e : H) (x : H) :
    nonconvexCboGrad e x = x - (2 * Real.sin ⟪x, e⟫_ℝ) • e := rfl

@[simp, grind =]
theorem nonconvexCboGrad_apply (e : H) (x : H) :
    nonconvexCboGrad e x = x - (2 * Real.sin ⟪x, e⟫_ℝ) • e := rfl

/-- Nonnegativity of `nonconvexCboObjective e x` for all `e, x : H`. -/
theorem nonconvexCboObjective_nonneg (e x : H) : 0 ≤ nonconvexCboObjective e x := by
  rw [nonconvexCboObjective_apply]
  have hcos : 0 ≤ 1 + Real.cos ⟪x, e⟫_ℝ := by linarith [Real.neg_one_le_cos ⟪x, e⟫_ℝ]
  positivity

private lemma hasFDerivAt_half_mul_norm_sq (x : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine hd.congr_fderiv ?_
  ext v
  simp [nsmul_eq_mul]

/-- Fréchet derivative of `nonconvexCboObjective e` with gradient `nonconvexCboGrad e`. -/
theorem hasFDerivAt_nonconvexCboObjective (e x : H) :
    HasFDerivAt (nonconvexCboObjective e) (innerSL ℝ (nonconvexCboGrad e x)) x := by
  have hq : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    hasFDerivAt_half_mul_norm_sq x
  have hcos : HasFDerivAt (fun z : H ↦ 2 * (1 + Real.cos ⟪e, z⟫_ℝ))
      ((2 : ℝ) • (-Real.sin ⟪e, x⟫_ℝ • innerSL ℝ e)) x := by
    have h1 : HasFDerivAt (fun z : H ↦ Real.cos (innerSL ℝ e z))
        (-Real.sin (innerSL ℝ e x) • innerSL ℝ e) x :=
      (Real.hasDerivAt_cos (innerSL ℝ e x)).comp_hasFDerivAt x (innerSL ℝ e).hasFDerivAt
    simpa only [innerSL_apply_apply] using (h1.const_add 1).const_mul (2 : ℝ)
  have hsum : HasFDerivAt (nonconvexCboObjective e)
      (innerSL ℝ x + (2 : ℝ) • (-Real.sin ⟪e, x⟫_ℝ • innerSL ℝ e)) x := by
    refine (hq.fun_add hcos).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp only [nonconvexCboObjective_apply, real_inner_comm z e]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, nonconvexCboGrad_apply, inner_sub_left,
    real_inner_smul_left, real_inner_comm x e, smul_eq_mul]
  ring

private lemma hasFDerivAt_nonconvexCboGrad (e x : H) :
    HasFDerivAt (nonconvexCboGrad e)
      (ContinuousLinearMap.id ℝ H -
        (2 * Real.cos ⟪x, e⟫_ℝ) • (innerSL ℝ e).smulRight e) x := by
  have hsin : HasFDerivAt (fun z : H ↦ 2 * Real.sin (innerSL ℝ e z))
      ((2 : ℝ) • (Real.cos (innerSL ℝ e x) • innerSL ℝ e)) x :=
    ((Real.hasDerivAt_sin (innerSL ℝ e x)).comp_hasFDerivAt x
      (innerSL ℝ e).hasFDerivAt).const_mul (2 : ℝ)
  have hsmul : HasFDerivAt (fun z : H ↦ (2 * Real.sin (innerSL ℝ e z)) • e)
      (((2 : ℝ) • (Real.cos (innerSL ℝ e x) • innerSL ℝ e)).smulRight e) x :=
    hsin.smul_const e
  have hsub : HasFDerivAt (nonconvexCboGrad e)
      (ContinuousLinearMap.id ℝ H -
        (((2 : ℝ) • (Real.cos (innerSL ℝ e x) • innerSL ℝ e)).smulRight e)) x := by
    refine ((hasFDerivAt_id x).fun_sub hsmul).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
    simp only [nonconvexCboGrad_apply, innerSL_apply_apply, real_inner_comm z e, id_eq]
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, id_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    real_inner_comm x e, smul_smul, smul_eq_mul]

/-- For any unit vector `e : H` (`‖e‖ = 1`), `nonconvexCboGrad e` satisfies
`IsOneSidedLipschitzGrad 1 (nonconvexCboGrad e)`. -/
theorem isOneSidedLipschitzGrad_nonconvexCboGrad {e : H} (he : ‖e‖ = 1) :
    IsOneSidedLipschitzGrad 1 (nonconvexCboGrad e) := by
  rw [isOneSidedLipschitzGrad_iff_hess_ge (hasFDerivAt_nonconvexCboGrad e)]
  intro x v
  simp only [sub_apply, id_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, smul_smul]
  have hcs : |⟪e, v⟫_ℝ| ≤ ‖v‖ := by
    simpa only [he, one_mul] using abs_real_inner_le_norm e v
  have hsq : ⟪e, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg v)])
  have hcos : Real.cos ⟪x, e⟫_ℝ ≤ 1 := Real.cos_le_one ⟪x, e⟫_ℝ
  nlinarith [sq_nonneg ⟪e, v⟫_ℝ]

/-- For any unit vector `e : H` (`‖e‖ = 1`), `nonconvexCboObjective e` satisfies
`HasQuadUpperBound 3 (nonconvexCboObjective e) (nonconvexCboGrad e)`. -/
theorem hasQuadUpperBound_nonconvexCboObjective {e : H} (he : ‖e‖ = 1) :
    HasQuadUpperBound 3 (nonconvexCboObjective e) (nonconvexCboGrad e) := by
  rw [hasQuadUpperBound_iff_hess_le (hasFDerivAt_nonconvexCboObjective e)
    (hasFDerivAt_nonconvexCboGrad e)]
  intro x v
  simp only [sub_apply, id_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, smul_smul]
  have hcs : |⟪e, v⟫_ℝ| ≤ ‖v‖ := by
    simpa only [he, one_mul] using abs_real_inner_le_norm e v
  have hsq : ⟪e, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg v)])
  have hcos : -1 ≤ Real.cos ⟪x, e⟫_ℝ := Real.neg_one_le_cos ⟪x, e⟫_ℝ
  nlinarith [sq_nonneg ⟪e, v⟫_ℝ]

/-- For any unit vector `e : H` (`‖e‖ = 1`), `nonconvexCboObjective e` is strictly non-convex on
`Set.univ`. -/
theorem not_convexOn_nonconvexCboObjective {e : H} (he : ‖e‖ = 1) :
    ¬ ConvexOn ℝ Set.univ (nonconvexCboObjective e) := by
  intro hconv
  set x₁ : H := (Real.pi / 2) • e
  set x₂ : H := -(Real.pi / 2) • e
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    dsimp only [x₁, x₂]
    module
  have hle := hconv.2 (mem_univ x₁) (mem_univ x₂) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hle
  have hx₁ : nonconvexCboObjective e x₁ = Real.pi ^ 2 / 8 + 2 := by
    simp only [nonconvexCboObjective_apply, x₁, norm_smul, Real.norm_of_nonneg
      (div_nonneg Real.pi_pos.le zero_le_two), he, mul_one, real_inner_smul_left,
      real_inner_self_eq_norm_sq, one_pow, Real.cos_pi_div_two]
    ring
  have hx₂ : nonconvexCboObjective e x₂ = Real.pi ^ 2 / 8 + 2 := by
    have hneg_norm : ‖-(Real.pi / 2)‖ = Real.pi / 2 := by
      rw [norm_neg, Real.norm_of_nonneg (div_nonneg Real.pi_pos.le zero_le_two)]
    simp only [nonconvexCboObjective_apply, x₂, norm_smul, hneg_norm, he, mul_one,
      real_inner_smul_left, real_inner_self_eq_norm_sq, one_pow, Real.cos_neg,
      Real.cos_pi_div_two]
    ring
  have h0 : nonconvexCboObjective e 0 = 4 := by
    simp only [nonconvexCboObjective_apply, norm_zero, inner_zero_left, Real.cos_zero]
    norm_num
  rw [hx₁, hx₂, h0] at hle
  simp only [smul_eq_mul] at hle
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [Real.pi_pos]

/-- For any unit vector `e : H` (`‖e‖ = 1`), `nonconvexCboObjective e` is also non-concave on
`Set.univ`. -/
theorem not_concaveOn_nonconvexCboObjective {e : H} (he : ‖e‖ = 1) :
    ¬ ConcaveOn ℝ Set.univ (nonconvexCboObjective e) := by
  intro hconc
  set x₁ : H := (2 * Real.pi) • e
  set x₂ : H := -(2 * Real.pi) • e
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    dsimp only [x₁, x₂]
    module
  have hge := hconc.2 (mem_univ x₁) (mem_univ x₂) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hge
  have hx₁ : nonconvexCboObjective e x₁ = 2 * Real.pi ^ 2 + 4 := by
    simp only [nonconvexCboObjective_apply, x₁, norm_smul, Real.norm_of_nonneg
      (mul_nonneg zero_le_two Real.pi_pos.le), he, mul_one, real_inner_smul_left,
      real_inner_self_eq_norm_sq, one_pow, Real.cos_two_pi]
    ring
  have hx₂ : nonconvexCboObjective e x₂ = 2 * Real.pi ^ 2 + 4 := by
    have hneg_norm : ‖-(2 * Real.pi)‖ = 2 * Real.pi := by
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)]
    simp only [nonconvexCboObjective_apply, x₂, norm_smul, hneg_norm, he, mul_one,
      real_inner_smul_left, real_inner_self_eq_norm_sq, one_pow, Real.cos_neg, Real.cos_two_pi]
    ring
  have h0 : nonconvexCboObjective e 0 = 4 := by
    simp only [nonconvexCboObjective_apply, norm_zero, inner_zero_left, Real.cos_zero]
    norm_num
  rw [hx₁, hx₂, h0] at hge
  simp only [smul_eq_mul] at hge
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Intended-domain non-vacuity witness on any nontrivial real inner product space `H`: there
exist a nonnegative, strictly non-convex and non-concave functional `E : H → ℝ` and gradient field
`grad : H → H` satisfying `IsOneSidedLipschitzGrad 1 grad`, `HasQuadUpperBound 3 E grad`,
`IsSemiconvex 1 E`, `IsSemiconcave 3 E`, `TauCeti.HasLipschitzGrad 4 E grad`, and `ContDiff ℝ 1
E`. -/
theorem exists_nontrivial_nonconvex_cbo_witness [Nontrivial H] :
    ∃ (E : H → ℝ) (grad : H → H),
      (∀ x : H, 0 ≤ E x) ∧
      ¬ ConvexOn ℝ Set.univ E ∧
      ¬ ConcaveOn ℝ Set.univ E ∧
      (∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x) ∧
      IsOneSidedLipschitzGrad 1 grad ∧
      HasQuadUpperBound 3 E grad ∧
      IsSemiconvex 1 E ∧
      IsSemiconcave 3 E ∧
      TauCeti.HasLipschitzGrad 4 E grad ∧
      ContDiff ℝ 1 E := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  let e : H := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
  have hd := hasFDerivAt_nonconvexCboObjective e
  have hosl := isOneSidedLipschitzGrad_nonconvexCboGrad he
  have hub := hasQuadUpperBound_nonconvexCboObjective he
  have hlip : TauCeti.HasLipschitzGrad 4 (nonconvexCboObjective e) (nonconvexCboGrad e) := by
    simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using
      hasLipschitzGrad_of_osl_of_quadUpperBound zero_le_one (by norm_num) hd hosl hub
  exact ⟨nonconvexCboObjective e, nonconvexCboGrad e, nonconvexCboObjective_nonneg e,
    not_convexOn_nonconvexCboObjective he, not_concaveOn_nonconvexCboObjective he, hd, hosl, hub,
    (isSemiconvex_iff_isOneSidedLipschitzGrad hd).2 hosl,
    (isSemiconcave_iff_hasQuadUpperBound hd).2 hub, hlip,
    contDiff_one_of_osl_of_quadUpperBound hd hosl hub⟩

/-- Sharpness of `0 ≤ C` in the `(L + C)` gradient Lipschitz bound: on any nontrivial real inner
product space `H`, `E(x) = (1 / 2) * ‖x‖ ^ 2` with gradient `id` satisfies `IsSemiconvex (-1) E`,
`IsSemiconcave 1 E`, `IsOneSidedLipschitzGrad (-1) id`, and `HasQuadUpperBound 1 E id`, yet fails
`∀ x y, ‖id x - id y‖ ≤ (1 + (-1)) * ‖x - y‖`. -/
theorem semiconvex_neg_one_semiconcave_one_not_lipschitz_sum [Nontrivial H] :
    (∀ x : H, HasFDerivAt (fun z : H ↦ (1 / 2) * ‖z‖ ^ 2) (innerSL ℝ (id x)) x) ∧
      IsSemiconvex (-1) (fun z : H ↦ (1 / 2) * ‖z‖ ^ 2) ∧
      IsSemiconcave 1 (fun z : H ↦ (1 / 2) * ‖z‖ ^ 2) ∧
      IsOneSidedLipschitzGrad (-1) (id : H → H) ∧
      HasQuadUpperBound 1 (fun z : H ↦ (1 / 2) * ‖z‖ ^ 2) id ∧
      ¬ ∀ x y : H, ‖id x - id y‖ ≤ ((1 : ℝ) + (-1)) * ‖x - y‖ := by
  let E : H → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
  have hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (id x)) x := fun x ↦ by
    simpa only [E, id_eq] using hasFDerivAt_half_mul_norm_sq x
  have hconv : IsSemiconvex (-1) E := by
    rw [isSemiconvex_iff]
    exact (convexOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by
      simp only [E]
      ring
  have hconc : IsSemiconcave 1 E := by
    rw [isSemiconcave_iff]
    exact (concaveOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by
      simp only [E]
      ring
  refine ⟨hd, hconv, hconc, (isSemiconvex_iff_isOneSidedLipschitzGrad hd).1 hconv,
    (isSemiconcave_iff_hasQuadUpperBound hd).1 hconc, fun hbad ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hv0 := hbad v 0
  simp only [id_eq, sub_zero] at hv0
  linarith

/-- Sharpness of `0 ≤ L` in the `(L + C)` gradient Lipschitz bound: on any nontrivial real inner
product space `H`, `E(x) = -((1 / 2) * ‖x‖ ^ 2)` with gradient `x ↦ -x` satisfies
`IsSemiconvex 1 E`, `IsSemiconcave (-1) E`, `IsOneSidedLipschitzGrad 1 (fun x ↦ -x)`, and
`HasQuadUpperBound (-1) E (fun x ↦ -x)`, yet fails
`∀ x y, ‖(-x) - (-y)‖ ≤ ((-1) + 1) * ‖x - y‖`. -/
theorem semiconvex_one_semiconcave_neg_one_not_lipschitz_sum [Nontrivial H] :
    (∀ x : H, HasFDerivAt (fun z : H ↦ -((1 / 2) * ‖z‖ ^ 2)) (innerSL ℝ (-x)) x) ∧
      IsSemiconvex 1 (fun z : H ↦ -((1 / 2) * ‖z‖ ^ 2)) ∧
      IsSemiconcave (-1) (fun z : H ↦ -((1 / 2) * ‖z‖ ^ 2)) ∧
      IsOneSidedLipschitzGrad 1 (fun z : H ↦ -z) ∧
      HasQuadUpperBound (-1) (fun z : H ↦ -((1 / 2) * ‖z‖ ^ 2)) (fun z : H ↦ -z) ∧
      ¬ ∀ x y : H, ‖(-x) - (-y)‖ ≤ ((-1 : ℝ) + 1) * ‖x - y‖ := by
  let E : H → ℝ := fun x ↦ -((1 / 2) * ‖x‖ ^ 2)
  let grad : H → H := fun x ↦ -x
  have hd : ∀ x : H, HasFDerivAt E (innerSL ℝ (grad x)) x := fun x ↦ by
    simpa only [E, grad, map_neg] using (hasFDerivAt_half_mul_norm_sq x).fun_neg
  have hconv : IsSemiconvex 1 E := by
    rw [isSemiconvex_iff]
    exact (convexOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by
      simp only [E]
      ring
  have hconc : IsSemiconcave (-1) E := by
    rw [isSemiconcave_iff]
    exact (concaveOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by
      simp only [E]
      ring
  refine ⟨hd, hconv, hconc, (isSemiconvex_iff_isOneSidedLipschitzGrad hd).1 hconv,
    (isSemiconcave_iff_hasQuadUpperBound hd).1 hconc, fun hbad ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hv0 := hbad v 0
  simp only [neg_zero, sub_zero, norm_neg] at hv0
  linarith

end Witnesses

end Papers.arxiv_2608_23066

end
