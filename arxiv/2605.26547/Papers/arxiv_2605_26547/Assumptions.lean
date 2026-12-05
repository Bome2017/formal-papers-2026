module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Problem Assumptions and Optimality Gap

Global `L`-smoothness, `μ`-strong convexity, convexity, and optimality gap on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2605_26547.HasLipschitzGradient` and its API (`hasLipschitzGrad`,
  `abs_sub_sub_inner_gradient_le`, `apply_le_add_inner_gradient_add_half_norm_sq`).
* `Papers.arxiv_2605_26547.strongConvexOn_univ_iff_tangent_gradient`,
  `Papers.arxiv_2605_26547.convexOn_univ_iff_tangent_gradient`,
  `Papers.arxiv_2605_26547.existsUnique_isMinOn_univ_of_strongConvexOn`,
  `Papers.arxiv_2605_26547.two_mul_sub_le_norm_gradient_sq_of_strongConvexOn`,
  `Papers.arxiv_2605_26547.le_of_strongConvexOn_of_hasLipschitzGradient`.
* `Papers.arxiv_2605_26547.solutionSet`, `Papers.arxiv_2605_26547.optVal`,
  `Papers.arxiv_2605_26547.optGap` and optimality-gap bounds
  (`optGap_le_norm_gradient_mul_infDist`,
  `two_mul_optGap_le_norm_gradient_sq_of_strongConvexOn`).

## Source correspondence

* `\label{ass:Lmu}`, `\eqref{eq:L}`, `\eqref{eq:mu}`:
  `Papers.arxiv_2605_26547.HasLipschitzGradient` and methods, together with
  `Papers.arxiv_2605_26547.strongConvexOn_univ_iff_tangent_gradient`,
  `Papers.arxiv_2605_26547.convexOn_univ_iff_tangent_gradient`,
  `Papers.arxiv_2605_26547.existsUnique_isMinOn_univ_of_strongConvexOn`,
  `Papers.arxiv_2605_26547.two_mul_sub_le_norm_gradient_sq_of_strongConvexOn`,
  `Papers.arxiv_2605_26547.le_of_strongConvexOn_of_hasLipschitzGradient`.
* Optimality gap and global minimizer set: `Papers.arxiv_2605_26547.solutionSet`,
  `Papers.arxiv_2605_26547.optVal`, `Papers.arxiv_2605_26547.optGap`, and optimality-gap
  bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Metric Set
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

/-! ### Smoothness -/

section Smoothness

/-- Global `L`-smoothness (`L`-Lipschitz gradient) of `f : EuclideanSpace ℝ (Fin d) → ℝ`:
`f` is differentiable everywhere and `‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖` for all
`x, y`. -/
def HasLipschitzGradient {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖

/-- Defining condition for `Papers.arxiv_2605_26547.HasLipschitzGradient`. -/
theorem hasLipschitzGradient_def {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLipschitzGradient L f =
      (Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) :=
  by rfl

@[grind =]
theorem hasLipschitzGradient_iff {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLipschitzGradient L f ↔
      Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ :=
  by rfl

/-- Global differentiability extracted from `HasLipschitzGradient`. -/
theorem HasLipschitzGradient.differentiable {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasLipschitzGradient L f) :
    Differentiable ℝ f :=
  hf.1

/-- Global `L`-Lipschitz bound on `gradient f` extracted from `HasLipschitzGradient`. -/
theorem HasLipschitzGradient.lipschitz_gradient {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasLipschitzGradient L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ :=
  hf.2 x y

/-- In positive ambient dimension `1 ≤ d`, any gradient Lipschitz constant `L` is nonnegative. -/
theorem HasLipschitzGradient.nonneg_of_pos_dim {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 1 ≤ d) (hf : HasLipschitzGradient L f) :
    0 ≤ L := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hnorm : ‖e₀ - 0‖ = 1 := by simp [e₀]
  have hlip := hf.lipschitz_gradient 0 e₀
  rw [hnorm, mul_one] at hlip
  exact (norm_nonneg _).trans hlip

/-- Bridge from `Papers.arxiv_2605_26547.HasLipschitzGradient` to `TauCeti.HasLipschitzGrad` for
`0 ≤ L`. -/
theorem HasLipschitzGradient.hasLipschitzGrad {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  exact ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf.differentiable x).hasGradientAt,
    fun x y ↦ hf.lipschitz_gradient y x⟩

/-- Global continuity of an `L`-smooth objective `f`. -/
theorem HasLipschitzGradient.continuous {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasLipschitzGradient L f) :
    Continuous f :=
  hf.differentiable.continuous

/-- Global continuity of `gradient f` for `0 ≤ L` under `HasLipschitzGradient L f`. -/
theorem HasLipschitzGradient.continuous_gradient {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) :
    Continuous (gradient f) :=
  (hf.hasLipschitzGrad hL).continuous_grad

/-- Two-sided quadratic Taylor remainder bound for `L`-smooth functions with `0 ≤ L`:
`|f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2`. -/
theorem HasLipschitzGradient.abs_sub_sub_inner_gradient_le {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2 :=
  (hf.hasLipschitzGrad hL).abs_sub_sub_inner_le x y

/-- Quadratic upper bound (`descent lemma`) for `L`-smooth functions with `0 ≤ L`:
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem HasLipschitzGradient.apply_le_add_inner_gradient_add_half_norm_sq {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  (hf.hasLipschitzGrad hL).apply_le_add_inner_add_div_norm_sq x y

end Smoothness

/-! ### Strong Convexity and Convexity -/

section Convexity

/-- First-order quadratic lower-bound characterization of `μ`-strong convexity on `Set.univ` for
differentiable functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem strongConvexOn_univ_iff_tangent_gradient {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  simpa using strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (m := μ)
    (g := gradient f) (fun x _ ↦ (hf x).hasGradientAt)

/-- First-order supporting-hyperplane characterization of convexity on `Set.univ` for
differentiable functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_univ_iff_tangent_gradient {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  simpa using convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (g := gradient f) (fun x _ ↦ (hf x).hasGradientAt)

/-- Every differentiable `μ`-strongly convex function (`0 < μ`) on `EuclideanSpace ℝ (Fin d)`
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_univ_of_strongConvexOn {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 < μ) (hf : Differentiable ℝ f)
    (hsc : StrongConvexOn Set.univ μ f) :
    ∃! xStar : EuclideanSpace ℝ (Fin d), IsMinOn f Set.univ xStar := by
  have htan := (strongConvexOn_univ_iff_tangent_gradient hf).mp hsc
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | f y ≤ f 0}
  let R : ℝ := 2 * ‖gradient f 0‖ / μ
  have hsub : S ⊆ closedBall 0 R := fun y hy ↦ by
    rw [Set.mem_ofPred_eq] at hy
    rw [mem_closedBall, dist_zero_right]
    have h0y := htan 0 y
    rw [sub_zero] at h0y
    have hcs : -⟪gradient f 0, y⟫_ℝ ≤ ‖gradient f 0‖ * ‖y‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have _hquad : μ / 2 * ‖y‖ ^ 2 ≤ ‖gradient f 0‖ * ‖y‖ := by linarith
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]; positivity
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      have hmul : (μ / 2 * ‖y‖) * ‖y‖ ≤ ‖gradient f 0‖ * ‖y‖ := by nlinarith
      have hle : μ / 2 * ‖y‖ ≤ ‖gradient f 0‖ := le_of_mul_le_mul_right hmul hypos
      rw [le_div_iff₀ hμ]
      linarith
  have hcpt : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
      (isClosed_le hf.continuous continuous_const) hsub
  obtain ⟨xStar, _, hxStar_min⟩ := hcpt.exists_isMinOn
    ⟨0, show f 0 ≤ f 0 from le_rfl⟩ hf.continuous.continuousOn
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    by_cases hy : y ∈ S
    · exact hxStar_min hy
    · exact (hxStar_min (show f 0 ≤ f 0 from le_rfl)).trans
        (lt_of_not_ge hy).le
  refine ⟨xStar, hmin, fun y hymin ↦ ?_⟩
  have hg0 : gradient f xStar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn (hsc.convexOn fun r ↦ by positivity)
      (fun z ↦ (hf z).hasGradientAt) xStar).mp hmin
  have hxy := htan xStar y
  rw [hg0, inner_zero_left, add_zero] at hxy
  have hfy : f y ≤ f xStar := hymin (mem_univ xStar)
  have hsq : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Polyak-Lojasiewicz gradient dominance for differentiable `μ`-strongly convex functions: for
`0 ≤ μ` and all `x, y : EuclideanSpace ℝ (Fin d)` (in particular at `y = x^*`),
`2 * μ * (f x - f y) ≤ ‖gradient f x‖ ^ 2`. -/
theorem two_mul_sub_le_norm_gradient_sq_of_strongConvexOn {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 ≤ μ) (hf : Differentiable ℝ f)
    (hsc : StrongConvexOn Set.univ μ f) (x y : EuclideanSpace ℝ (Fin d)) :
    2 * μ * (f x - f y) ≤ ‖gradient f x‖ ^ 2 := by
  have htan := (strongConvexOn_univ_iff_tangent_gradient hf).mp hsc x y
  have hcs : -⟪gradient f x, y - x⟫_ℝ ≤ ‖gradient f x‖ * ‖y - x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hdiff : f x - f y ≤ ‖gradient f x‖ * ‖y - x‖ - μ / 2 * ‖y - x‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * μ)
  have hrhs : 2 * μ * (‖gradient f x‖ * ‖y - x‖ - μ / 2 * ‖y - x‖ ^ 2) =
      ‖gradient f x‖ ^ 2 - (μ * ‖y - x‖ - ‖gradient f x‖) ^ 2 := by
    ring
  rw [hrhs] at hmul
  exact hmul.trans (sub_le_self _ (sq_nonneg _))

/-- In positive ambient dimension `1 ≤ d`, the strong convexity parameter `μ` cannot exceed the
gradient Lipschitz constant `L`. -/
theorem le_of_strongConvexOn_of_hasLipschitzGradient {d : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 1 ≤ d)
    (hsc : StrongConvexOn Set.univ μ f) (hf : HasLipschitzGradient L f) :
    μ ≤ L := by
  have hL : 0 ≤ L := hf.nonneg_of_pos_dim hd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have hn : ‖e₀‖ = 1 := by simp [e₀]
    simp [h0] at hn
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨e₀, 0, he₀⟩
  exact @StrongConvexOn.le_of_hasLipschitzGrad _ _ _ hnt _ _ _ _ hsc (hf.hasLipschitzGrad hL)

end Convexity

/-! ### Solution Set, Optimal Value, and Optimality Gap -/

section OptimalityGap

/-- Global minimizer set `{x | IsMinOn f Set.univ x}` of `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def solutionSet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | IsMinOn f Set.univ x}

/-- Defining formula for `Papers.arxiv_2605_26547.solutionSet`. -/
theorem solutionSet_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    solutionSet f = {x | IsMinOn f Set.univ x} :=
  by rfl

@[simp, grind =]
theorem mem_solutionSet_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ solutionSet f ↔ IsMinOn f Set.univ x :=
  by rfl

/-- Global infimum `sInf (Set.range f)` of `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def optVal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Defining formula for `Papers.arxiv_2605_26547.optVal`. -/
theorem optVal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    optVal f = sInf (Set.range f) :=
  by rfl

/-- Optimality gap `f x - optVal f` at `x : EuclideanSpace ℝ (Fin d)`. -/
def optGap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x - optVal f

/-- Defining formula for `Papers.arxiv_2605_26547.optGap`. -/
theorem optGap_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    optGap f = fun x ↦ f x - optVal f :=
  by rfl

@[grind =]
theorem optGap_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    optGap f x = f x - optVal f :=
  by rfl

/-- For a lower-bounded objective `f`, `optVal f ≤ f x` for every `x`. -/
theorem optVal_le_of_bddBelow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range f)) (x : EuclideanSpace ℝ (Fin d)) :
    optVal f ≤ f x :=
  csInf_le hbdd (Set.mem_range_self x)

/-- For a lower-bounded objective `f`, the optimality gap `optGap f x` is nonnegative. -/
theorem optGap_nonneg_of_bddBelow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range f)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ optGap f x :=
  sub_nonneg.mpr (optVal_le_of_bddBelow hbdd x)

/-- If `solutionSet f` is nonempty, then `Set.range f` is bounded below. -/
theorem bddBelow_range_of_solutionSet_nonempty {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : (solutionSet f).Nonempty) :
    BddBelow (Set.range f) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  exact ⟨f xStar, by rintro _ ⟨x, rfl⟩; exact hxStar (mem_univ x)⟩

/-- Every global minimizer `xStar ∈ solutionSet f` attains `f xStar = optVal f`. -/
theorem apply_eq_optVal_of_mem_solutionSet {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ solutionSet f) :
    f xStar = optVal f := by
  apply le_antisymm
  · exact le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hxStar (mem_univ x))
  · exact optVal_le_of_bddBelow (bddBelow_range_of_solutionSet_nonempty ⟨xStar, hxStar⟩) xStar

/-- When `solutionSet f` is nonempty, `x ∈ solutionSet f` if and only if `f x = optVal f`. -/
theorem mem_solutionSet_iff_apply_eq_optVal {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : (solutionSet f).Nonempty) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ solutionSet f ↔ f x = optVal f := by
  refine ⟨apply_eq_optVal_of_mem_solutionSet, fun hx y _ ↦ ?_⟩
  rw [hx]
  exact optVal_le_of_bddBelow (bddBelow_range_of_solutionSet_nonempty hsol) y

/-- For a continuous objective `f`, the global minimizer set `solutionSet f` is closed. -/
theorem isClosed_solutionSet {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) :
    IsClosed (solutionSet f) := by
  have heq : solutionSet f = ⋂ y : EuclideanSpace ℝ (Fin d), {x | f x ≤ f y} := by
    ext x
    simp [solutionSet_def, IsMinOn, IsMinFilter]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

/-- For a continuous objective `f` with nonempty `solutionSet f`, `x ∈ solutionSet f` if and only
if `Metric.infDist x (solutionSet f) = 0`. -/
theorem mem_solutionSet_iff_infDist_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hsol : (solutionSet f).Nonempty) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ solutionSet f ↔ Metric.infDist x (solutionSet f) = 0 :=
  (isClosed_solutionSet hf).mem_iff_infDist_zero hsol

/-- First-order convex optimality-gap bound: for differentiable convex `f` with nonempty
`solutionSet f`, `optGap f x ≤ ‖gradient f x‖ * Metric.infDist x (solutionSet f)`. -/
theorem optGap_le_norm_gradient_mul_infDist {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hsol : (solutionSet f).Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    optGap f x ≤ ‖gradient f x‖ * Metric.infDist x (solutionSet f) := by
  have hpt : ∀ xStar ∈ solutionSet f, optGap f x ≤ ‖gradient f x‖ * dist x xStar := by
    intro xStar hxStar
    have htan := (convexOn_univ_iff_tangent_gradient hf).mp hconv x xStar
    rw [apply_eq_optVal_of_mem_solutionSet hxStar] at htan
    have hinner : -⟪gradient f x, xStar - x⟫_ℝ ≤ ‖gradient f x‖ * dist x xStar := by
      rw [show -(⟪gradient f x, xStar - x⟫_ℝ) = ⟪gradient f x, x - xStar⟫_ℝ by
        rw [← inner_neg_right, neg_sub], dist_eq_norm]
      exact real_inner_le_norm _ _
    rw [optGap_apply]
    linarith
  by_cases hg : ‖gradient f x‖ = 0
  · obtain ⟨xStar, hxStar⟩ := hsol
    have h0 := hpt xStar hxStar
    simpa [hg] using h0
  · have hgpos : 0 < ‖gradient f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
    have hdiv : optGap f x / ‖gradient f x‖ ≤ Metric.infDist x (solutionSet f) :=
      (Metric.le_infDist hsol).mpr fun xStar hxStar ↦
        (div_le_iff₀ hgpos).mpr (by simpa [mul_comm] using hpt xStar hxStar)
    exact (div_le_iff₀ hgpos).mp hdiv |>.trans_eq (mul_comm _ _)

/-- Polyak-Lojasiewicz optimality-gap bound for differentiable `μ`-strongly convex functions
(`0 < μ`): `2 * μ * optGap f x ≤ ‖gradient f x‖ ^ 2`. -/
theorem two_mul_optGap_le_norm_gradient_sq_of_strongConvexOn {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 < μ) (hf : Differentiable ℝ f)
    (hsc : StrongConvexOn Set.univ μ f) (x : EuclideanSpace ℝ (Fin d)) :
    2 * μ * optGap f x ≤ ‖gradient f x‖ ^ 2 := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_univ_of_strongConvexOn hμ hf hsc
  rw [optGap_apply, ← apply_eq_optVal_of_mem_solutionSet hxStar]
  exact two_mul_sub_le_norm_gradient_sq_of_strongConvexOn hμ.le hf hsc x xStar

end OptimalityGap

end Papers.arxiv_2605_26547

end
