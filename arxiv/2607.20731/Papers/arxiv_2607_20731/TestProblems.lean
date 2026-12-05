module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Frommann, "Rule-Induced Behavior of
   Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making",
   arXiv:2607.20731, https://arxiv.org/abs/2607.20731v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Bi-Criteria Test Problems, Balanced Points, and Dominated-Reference Embedding

This module formalizes under standard Lean axioms the analytical bi-criteria test problems,
balanced-point compromises, and two-dimensional dominated-reference embedding from Section 3
(together with the balanced-point equation in Section 4.1 and dominated-reference dominance in
Section 4.2) of Olaf Frommann, *Rule-Induced Behavior of Fuzzy Scalar Objective Functions for
Reliable Multi-Criteria Decision Making*, `arXiv:2607.20731`:

- **Analytical convex and concave Pareto fronts**: `convexFront`, `concaveFrontParam`,
  `concaveFront`, and the bi-criteria curve `frontCriteria`, together with endpoint normalizations,
  unit-interval range invariance, continuity, exact first derivatives, strict antitonicity, strict
  convexity (`strictConvexOn_convexFront`) vs. strict concavity (`strictConcaveOn_concaveFront`),
  and exact one-dimensional Pareto optimality (`paretoSet_frontCriteria_of_strictAntiOn`,
  `paretoSet_convexFront`, `paretoSet_concaveFront`).
- **Supported vs. non-supported compromise separation**: explicit positive linear-scalarization
  weights `convexSupportWeights` supporting every point of `convexFront` as a strict unique
  minimizer (`strictMinOn_weightedObj_convexFront`,
  `exists_pos_weights_unique_isMinOn_convexFront`),
  strict interior non-support of `concaveFront` under every nonnegative nonzero weighted sum
  (`not_isMinOn_weightedObj_concaveFront_of_mem_Ioo`), and unconditional Chebyshev support on
  `concaveFront` (`exists_pos_weights_isMinOn_chebyshevObj_concaveFront`).
- **Balanced-point compromises**: unique existence and interiority of the equal-criterion fixed
  point $g(c_{1,\mathrm{bal}}) = c_{1,\mathrm{bal}}$ (`existsUnique_balancedPoint`,
  `balancedPoint`), closed-form evaluation `concaveBalancedPoint_eq`
  ($(\sqrt{17} - 3) / 2 \in (11/20, 3/5)$), and cubic characterization `convexBalancedPoint_cubic`
  ($3 b^3 + 7 b^2 + 5 b - 3 = 0$) with tight rational enclosure `convexBalancedPoint_mem_Ioo`
  and `convexBalancedPoint_mem_Ioo_tight` ($(37/100, 38/100) \subset (1/3, 2/5)$).
- **Two-dimensional dominated-reference embedding**: the unit-square `designSpace`, dominated-offset
  map `eta` (`etaMax = 1 / 2`), embedded bi-criteria objective `embeddedCriteria`, and dominated
  reference family `refDesign`, with `[0, 1]` criterion bounds, strict and strong Pareto dominance
  of `(x₁, 0)` over `(x₁, x₂)` for `x₂ > 0`, exact characterization of the Pareto set
  `{z ∈ designSpace | z.2 = 0}` and Pareto front `(frontCriteria g) '' Set.Icc 0 1`, and global
  criterion-space injectivity (`injOn_embeddedCriteria`).

## Main declarations

- `Papers.arxiv_2607_20731.convexFront`, `Papers.arxiv_2607_20731.concaveFrontParam`,
  `Papers.arxiv_2607_20731.concaveFront`, `Papers.arxiv_2607_20731.frontCriteria`.
- `Papers.arxiv_2607_20731.strictAntiOn_convexFront`,
  `Papers.arxiv_2607_20731.strictAntiOn_concaveFront`,
  `Papers.arxiv_2607_20731.strictConvexOn_convexFront`,
  `Papers.arxiv_2607_20731.strictConcaveOn_concaveFront`,
  `Papers.arxiv_2607_20731.paretoSet_frontCriteria_of_strictAntiOn`,
  `Papers.arxiv_2607_20731.exists_pos_weights_unique_isMinOn_convexFront`,
  `Papers.arxiv_2607_20731.not_isMinOn_weightedObj_concaveFront_of_mem_Ioo`,
  `Papers.arxiv_2607_20731.exists_pos_weights_isMinOn_chebyshevObj_concaveFront`.
- `Papers.arxiv_2607_20731.existsUnique_balancedPoint`,
  `Papers.arxiv_2607_20731.balancedPoint`,
  `Papers.arxiv_2607_20731.convexBalancedPoint`,
  `Papers.arxiv_2607_20731.concaveBalancedPoint`,
  `Papers.arxiv_2607_20731.concaveBalancedPoint_eq`,
  `Papers.arxiv_2607_20731.convexBalancedPoint_cubic`,
  `Papers.arxiv_2607_20731.convexBalancedPoint_mem_Ioo`.
- `Papers.arxiv_2607_20731.designSpace`, `Papers.arxiv_2607_20731.etaMax`,
  `Papers.arxiv_2607_20731.eta`, `Papers.arxiv_2607_20731.embeddedCriteria`,
  `Papers.arxiv_2607_20731.refDesign`,
  `Papers.arxiv_2607_20731.embeddedCriteria_lt_of_snd_pos`,
  `Papers.arxiv_2607_20731.stronglyDominates_embeddedCriteria_of_mem_Ioo`,
  `Papers.arxiv_2607_20731.paretoSet_embeddedCriteria`,
  `Papers.arxiv_2607_20731.paretoFront_embeddedCriteria`,
  `Papers.arxiv_2607_20731.injOn_embeddedCriteria`.

## Source correspondence

Anchored to `manuscript.tex`:
- Section 3, Eqs. `\label{eq:convex_front}` and
  `\label{eq:concave_front}` (lines 482–517), and Section 3.1 (`\label{sec:front_only_study}`,
  lines 519–536).
- Section 4.1, balanced-point definition
  `\label{eq:balanced_point_definition}` (lines 748–757).
- Section 3.2 (`\label{sec:2d_study}`, lines 538–599) and Section 4.2
  (`\label{sec:dominated_reference_metrics}`, lines 912–916).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20731

/-! ### Analytical convex and concave Pareto fronts -/

section AnalyticalFronts

/-- Analytical convex Pareto-front profile $g_{\mathrm{conv}}(c_1) = \frac{4}{3}((1 + c_1)^{-2}
- \frac{1}{4})$ on $[0, 1]$. -/
noncomputable def convexFront (c₁ : ℝ) : ℝ :=
  (4 / 3) * (1 / (1 + c₁) ^ 2 - 1 / 4)

/-- Definitional equality for `convexFront`. -/
theorem convexFront_def (c₁ : ℝ) :
    convexFront c₁ = (4 / 3) * (1 / (1 + c₁) ^ 2 - 1 / 4) := rfl

/-- Evaluation formula for `convexFront`. -/
@[simp, grind =]
theorem convexFront_apply (c₁ : ℝ) :
    convexFront c₁ = (4 / 3) * (1 / (1 + c₁) ^ 2 - 1 / 4) := rfl

/-- Parametric quadratic concave Pareto-front family
$g_{\mathrm{conc}, a}(c_1) = 1 - (1 - a) c_1 - a c_1^2$. -/
def concaveFrontParam (a c₁ : ℝ) : ℝ :=
  1 - (1 - a) * c₁ - a * c₁ ^ 2

/-- Definitional equality for `concaveFrontParam`. -/
theorem concaveFrontParam_def (a c₁ : ℝ) :
    concaveFrontParam a c₁ = 1 - (1 - a) * c₁ - a * c₁ ^ 2 := rfl

/-- Evaluation formula for `concaveFrontParam`. -/
@[simp, grind =]
theorem concaveFrontParam_apply (a c₁ : ℝ) :
    concaveFrontParam a c₁ = 1 - (1 - a) * c₁ - a * c₁ ^ 2 := rfl

/-- Analytical concave Pareto-front profile $g_{\mathrm{conc}}(c_1) = 1 - \frac{1}{2} c_1
- \frac{1}{2} c_1^2$ (`a = 1 / 2`) on $[0, 1]$. -/
noncomputable def concaveFront (c₁ : ℝ) : ℝ :=
  concaveFrontParam (1 / 2) c₁

/-- Definitional equality for `concaveFront`. -/
theorem concaveFront_def (c₁ : ℝ) :
    concaveFront c₁ = concaveFrontParam (1 / 2) c₁ := rfl

/-- Explicit quadratic expansion of `concaveFront`. -/
theorem concaveFront_eq (c₁ : ℝ) :
    concaveFront c₁ = 1 - (1 / 2) * c₁ - (1 / 2) * c₁ ^ 2 := by
  rw [concaveFront_def, concaveFrontParam_apply]
  ring

/-- Bi-criteria objective curve `c₁ ↦ ![c₁, g c₁]` parametrizing a one-dimensional front `g`. -/
def frontCriteria (g : ℝ → ℝ) (c₁ : ℝ) : Fin 2 → ℝ :=
  ![c₁, g c₁]

/-- Definitional equality for `frontCriteria`. -/
theorem frontCriteria_def (g : ℝ → ℝ) (c₁ : ℝ) :
    frontCriteria g c₁ = ![c₁, g c₁] := rfl

/-- First criterion coordinate of `frontCriteria`. -/
@[simp, grind =]
theorem frontCriteria_zero (g : ℝ → ℝ) (c₁ : ℝ) :
    frontCriteria g c₁ 0 = c₁ := rfl

/-- Second criterion coordinate of `frontCriteria`. -/
@[simp, grind =]
theorem frontCriteria_one (g : ℝ → ℝ) (c₁ : ℝ) :
    frontCriteria g c₁ 1 = g c₁ := rfl

/-- Left endpoint normalization `convexFront 0 = 1`. -/
theorem convexFront_zero : convexFront 0 = 1 := by
  simp only [convexFront_apply]
  norm_num

/-- Right endpoint normalization `convexFront 1 = 0`. -/
theorem convexFront_one : convexFront 1 = 0 := by
  simp only [convexFront_apply]
  norm_num

/-- Left endpoint normalization `concaveFrontParam a 0 = 1` for every parameter `a`. -/
theorem concaveFrontParam_zero (a : ℝ) : concaveFrontParam a 0 = 1 := by
  simp only [concaveFrontParam_apply]
  ring

/-- Right endpoint normalization `concaveFrontParam a 1 = 0` for every parameter `a`. -/
theorem concaveFrontParam_one (a : ℝ) : concaveFrontParam a 1 = 0 := by
  simp only [concaveFrontParam_apply]
  ring

/-- Left endpoint normalization `concaveFront 0 = 1`. -/
theorem concaveFront_zero : concaveFront 0 = 1 :=
  concaveFrontParam_zero (1 / 2)

/-- Right endpoint normalization `concaveFront 1 = 0`. -/
theorem concaveFront_one : concaveFront 1 = 0 :=
  concaveFrontParam_one (1 / 2)

/-- Rational factorization of `convexFront c₁` when `1 + c₁ ≠ 0`. -/
theorem convexFront_eq_div {c₁ : ℝ} (hc : 1 + c₁ ≠ 0) :
    convexFront c₁ = (1 - c₁) * (3 + c₁) / (3 * (1 + c₁) ^ 2) := by
  rw [convexFront_apply]
  field_simp [hc]
  ring

/-- Rational factorization of `1 - convexFront c₁` when `1 + c₁ ≠ 0`. -/
theorem one_sub_convexFront_eq_div {c₁ : ℝ} (hc : 1 + c₁ ≠ 0) :
    1 - convexFront c₁ = 4 * c₁ * (2 + c₁) / (3 * (1 + c₁) ^ 2) := by
  rw [convexFront_apply]
  field_simp [hc]
  ring

/-- Pairwise difference identity for `convexFront` away from `c₁ = -1`. -/
theorem convexFront_sub_convexFront {x y : ℝ} (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) :
    convexFront x - convexFront y =
      4 * (y - x) * (2 + x + y) / (3 * (1 + x) ^ 2 * (1 + y) ^ 2) := by
  simp only [convexFront_apply]
  field_simp [hx, hy]
  ring

/-- `convexFront` maps `[0, 1]` into `[0, 1]`. -/
theorem convexFront_mem_Icc {c₁ : ℝ} (hc : c₁ ∈ Set.Icc 0 1) :
    convexFront c₁ ∈ Set.Icc 0 1 := by
  have h1 : 0 < 1 + c₁ := by linarith [hc.1]
  have hden : 0 < 3 * (1 + c₁) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [convexFront_eq_div h1.ne']
    exact div_nonneg (mul_nonneg (by linarith [hc.2]) (by linarith [hc.1])) hden.le
  · have hsub : 0 ≤ 1 - convexFront c₁ := by
      rw [one_sub_convexFront_eq_div h1.ne']
      exact div_nonneg (mul_nonneg (by linarith [hc.1]) (by linarith [hc.1])) hden.le
    linarith

/-- `convexFront` maps `(0, 1)` into `(0, 1)`. -/
theorem convexFront_mem_Ioo {c₁ : ℝ} (hc : c₁ ∈ Set.Ioo 0 1) :
    convexFront c₁ ∈ Set.Ioo 0 1 := by
  have h1 : 0 < 1 + c₁ := by linarith [hc.1]
  have hden : 0 < 3 * (1 + c₁) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [convexFront_eq_div h1.ne']
    exact div_pos (mul_pos (by linarith [hc.2]) (by linarith [hc.1])) hden
  · have hsub : 0 < 1 - convexFront c₁ := by
      rw [one_sub_convexFront_eq_div h1.ne']
      exact div_pos (mul_pos (by linarith [hc.1]) (by linarith [hc.1])) hden
    linarith

/-- `concaveFront` maps `[0, 1]` into `[0, 1]`. -/
theorem concaveFront_mem_Icc {c₁ : ℝ} (hc : c₁ ∈ Set.Icc 0 1) :
    concaveFront c₁ ∈ Set.Icc 0 1 := by
  rw [concaveFront_eq]
  refine ⟨?_, ?_⟩ <;> nlinarith [hc.1, hc.2]

/-- `concaveFront` maps `(0, 1)` into `(0, 1)`. -/
theorem concaveFront_mem_Ioo {c₁ : ℝ} (hc : c₁ ∈ Set.Ioo 0 1) :
    concaveFront c₁ ∈ Set.Ioo 0 1 := by
  rw [concaveFront_eq]
  refine ⟨?_, ?_⟩ <;> nlinarith [hc.1, hc.2]

/-- Exact derivative of `convexFront` at any point `c₁` with `1 + c₁ ≠ 0`. -/
theorem hasDerivAt_convexFront {c₁ : ℝ} (hc : 1 + c₁ ≠ 0) :
    HasDerivAt convexFront (-8 / (3 * (1 + c₁) ^ 3)) c₁ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 c₁ := by
    simpa using (hasDerivAt_id c₁).const_add 1
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + c₁) ^ 1 * 1) c₁ :=
    hlin.pow 2
  have hpow_ne : (1 + c₁) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hinv : HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ 2)⁻¹)
      (-(2 * (1 + c₁) ^ 1 * 1) / ((1 + c₁) ^ 2) ^ 2) c₁ :=
    hpow.inv hpow_ne
  have hfun : convexFront = fun x : ℝ ↦ (4 / 3) * (((1 + x) ^ 2)⁻¹ - 1 / 4) := by
    ext x
    simp only [convexFront_apply, one_div]
  rw [hfun]
  refine ((hinv.sub_const (1 / 4)).const_mul (4 / 3)).congr_deriv ?_
  field_simp [hc]
  ring

/-- Exact derivative of `convexFront` at any nonnegative point `0 ≤ c₁`. -/
theorem hasDerivAt_convexFront_of_nonneg {c₁ : ℝ} (hc : 0 ≤ c₁) :
    HasDerivAt convexFront (-8 / (3 * (1 + c₁) ^ 3)) c₁ :=
  hasDerivAt_convexFront (by linarith)

/-- `convexFront` is continuous on `[0, 1]`. -/
theorem continuousOn_convexFront : ContinuousOn convexFront (Set.Icc 0 1) :=
  fun _ hx ↦ (hasDerivAt_convexFront_of_nonneg hx.1).continuousAt.continuousWithinAt

/-- Exact derivative of `concaveFrontParam a` at any `c₁ : ℝ`. -/
theorem hasDerivAt_concaveFrontParam (a c₁ : ℝ) :
    HasDerivAt (concaveFrontParam a) (-(1 - a) - 2 * a * c₁) c₁ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - a) * x) ((1 - a) * 1) c₁ :=
    (hasDerivAt_id c₁).const_mul (1 - a)
  have h2 : HasDerivAt (fun x : ℝ ↦ a * x ^ 2) (a * (2 * c₁ ^ 1 * 1)) c₁ :=
    ((hasDerivAt_id c₁).pow 2).const_mul a
  have hsub : HasDerivAt (concaveFrontParam a)
      (0 - (1 - a) * 1 - a * (2 * c₁ ^ 1 * 1)) c₁ :=
    ((hasDerivAt_const c₁ (1 : ℝ)).sub h1).sub h2
  exact hsub.congr_deriv (by ring)

/-- Exact derivative of `concaveFront` at any `c₁ : ℝ`. -/
theorem hasDerivAt_concaveFront (c₁ : ℝ) :
    HasDerivAt concaveFront (-(1 / 2) - c₁) c₁ :=
  (hasDerivAt_concaveFrontParam (1 / 2) c₁).congr_deriv (by ring)

/-- `concaveFront` is continuous on all of `ℝ`. -/
theorem continuous_concaveFront : Continuous concaveFront :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_concaveFront x).continuousAt

/-- `concaveFront` is continuous on `[0, 1]`. -/
theorem continuousOn_concaveFront : ContinuousOn concaveFront (Set.Icc 0 1) :=
  continuous_concaveFront.continuousOn

/-- `convexFront` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_convexFront : StrictAntiOn convexFront (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hdiff : 0 < convexFront x - convexFront y := by
    rw [convexFront_sub_convexFront hx1.ne' hy1.ne']
    have hnum : 0 < 4 * (y - x) * (2 + x + y) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxy)) (by linarith [hx.1, hy.1])
    have hden : 0 < 3 * (1 + x) ^ 2 * (1 + y) ^ 2 := by positivity
    exact div_pos hnum hden
  linarith

/-- `concaveFront` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_concaveFront : StrictAntiOn concaveFront (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hdiff : concaveFront x - concaveFront y = (y - x) * (1 + x + y) / 2 := by
    rw [concaveFront_eq, concaveFront_eq]
    ring
  have hpos : 0 < concaveFront x - concaveFront y := by
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hxy) (by linarith [hx.1, hy.1])) (by norm_num)
  linarith

/-- `convexFront` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_convexFront : StrictConvexOn ℝ (Set.Icc 0 1) convexFront := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) continuousOn_convexFront ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hasDerivAt_convexFront_of_nonneg hx.1.le).deriv,
    (hasDerivAt_convexFront_of_nonneg hy.1.le).deriv]
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hpow : (1 + x) ^ 3 < (1 + y) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) hx1.le (by decide)
  have hdenx : 0 < 3 * (1 + x) ^ 3 := by positivity
  have hdeny : 0 < 3 * (1 + y) ^ 3 := by positivity
  have hdiff : 0 < -8 / (3 * (1 + y) ^ 3) - (-8 / (3 * (1 + x) ^ 3)) := by
    have heq : -8 / (3 * (1 + y) ^ 3) - (-8 / (3 * (1 + x) ^ 3)) =
        24 * ((1 + y) ^ 3 - (1 + x) ^ 3) / ((3 * (1 + x) ^ 3) * (3 * (1 + y) ^ 3)) := by
      field_simp [hdenx.ne', hdeny.ne']
      ring
    rw [heq]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hpow)) (mul_pos hdenx hdeny)
  linarith

/-- `concaveFront` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_concaveFront : StrictConcaveOn ℝ (Set.Icc 0 1) concaveFront := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) continuousOn_concaveFront ?_
  rw [interior_Icc]
  intro x _ y _ hxy
  rw [(hasDerivAt_concaveFront x).deriv, (hasDerivAt_concaveFront y).deriv]
  linarith

/-- Every point of `[0, 1]` is Pareto efficient for `frontCriteria g` whenever `g` is strictly
decreasing on `[0, 1]`. -/
theorem isEfficient_frontCriteria {g : ℝ → ℝ} (hg : StrictAntiOn g (Set.Icc 0 1))
    {c₁ : ℝ} (hc : c₁ ∈ Set.Icc 0 1) :
    Multiobjective.IsEfficient (Set.Icc 0 1) (frontCriteria g) c₁ := by
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hc, fun c hc' hle ↦ ?_⟩
  have h0 : c ≤ c₁ := by simpa only [frontCriteria_zero] using hle 0
  have h1 : g c ≤ g c₁ := by simpa only [frontCriteria_one] using hle 1
  have heq : c = c₁ := by
    rcases lt_or_eq_of_le h0 with hlt | rfl
    · exact absurd (hg hc' hc hlt) (not_lt_of_ge h1)
    · rfl
  rw [heq]

/-- For any strictly decreasing profile `g` on `[0, 1]`, the Pareto set of `frontCriteria g` on
`[0, 1]` is the entire interval `[0, 1]`. -/
theorem paretoSet_frontCriteria_of_strictAntiOn {g : ℝ → ℝ}
    (hg : StrictAntiOn g (Set.Icc 0 1)) :
    Multiobjective.paretoSet (Set.Icc 0 1) (frontCriteria g) = Set.Icc 0 1 :=
  Set.Subset.antisymm (Multiobjective.paretoSet_subset _ _)
    fun _ hc ↦ Multiobjective.mem_paretoSet_iff.mpr (isEfficient_frontCriteria hg hc)

/-- Every point `c₁ ∈ [0, 1]` is Pareto efficient for `frontCriteria convexFront` on `[0, 1]`. -/
theorem isEfficient_convexFront {c₁ : ℝ} (hc : c₁ ∈ Set.Icc 0 1) :
    Multiobjective.IsEfficient (Set.Icc 0 1) (frontCriteria convexFront) c₁ :=
  isEfficient_frontCriteria strictAntiOn_convexFront hc

/-- The Pareto set of `frontCriteria convexFront` on `[0, 1]` is `[0, 1]`. -/
theorem paretoSet_convexFront :
    Multiobjective.paretoSet (Set.Icc 0 1) (frontCriteria convexFront) = Set.Icc 0 1 :=
  paretoSet_frontCriteria_of_strictAntiOn strictAntiOn_convexFront

/-- Every point `c₁ ∈ [0, 1]` is Pareto efficient for `frontCriteria concaveFront` on `[0, 1]`. -/
theorem isEfficient_concaveFront {c₁ : ℝ} (hc : c₁ ∈ Set.Icc 0 1) :
    Multiobjective.IsEfficient (Set.Icc 0 1) (frontCriteria concaveFront) c₁ :=
  isEfficient_frontCriteria strictAntiOn_concaveFront hc

/-- The Pareto set of `frontCriteria concaveFront` on `[0, 1]` is `[0, 1]`. -/
theorem paretoSet_concaveFront :
    Multiobjective.paretoSet (Set.Icc 0 1) (frontCriteria concaveFront) = Set.Icc 0 1 :=
  paretoSet_frontCriteria_of_strictAntiOn strictAntiOn_concaveFront

/-! ### Supported vs. non-supported compromise separation -/

/-- Canonical positive supporting weight vector `![8 / (3 * (1 + cStar) ^ 3), 1]` for `convexFront`
at `cStar`. -/
noncomputable def convexSupportWeights (cStar : ℝ) : Fin 2 → ℝ :=
  ![8 / (3 * (1 + cStar) ^ 3), 1]

/-- Definitional equality for `convexSupportWeights`. -/
theorem convexSupportWeights_def (cStar : ℝ) :
    convexSupportWeights cStar = ![8 / (3 * (1 + cStar) ^ 3), 1] := rfl

/-- First coordinate of `convexSupportWeights`. -/
@[simp, grind =]
theorem convexSupportWeights_zero (cStar : ℝ) :
    convexSupportWeights cStar 0 = 8 / (3 * (1 + cStar) ^ 3) := rfl

/-- Second coordinate of `convexSupportWeights`. -/
@[simp, grind =]
theorem convexSupportWeights_one (cStar : ℝ) :
    convexSupportWeights cStar 1 = 1 := rfl

/-- Both coordinates of `convexSupportWeights cStar` are strictly positive for `0 ≤ cStar`. -/
theorem convexSupportWeights_pos {cStar : ℝ} (hs : 0 ≤ cStar) :
    ∀ i, 0 < convexSupportWeights cStar i := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, convexSupportWeights_zero]
    have h1 : 0 < 1 + cStar := by linarith
    positivity
  · simp only [Fin.mk_one, convexSupportWeights_one, zero_lt_one]

/-- Exact rational quadratic-gap factorization for the weighted-sum scalarization of `convexFront`
with weights `convexSupportWeights cStar`. -/
theorem weightedObj_convexSupportWeights_sub {cStar c : ℝ}
    (hs : 1 + cStar ≠ 0) (hc : 1 + c ≠ 0) :
    Multiobjective.weightedObj (convexSupportWeights cStar) (frontCriteria convexFront) c -
      Multiobjective.weightedObj (convexSupportWeights cStar) (frontCriteria convexFront) cStar =
      4 * (c - cStar) ^ 2 * (3 + 2 * c + cStar) / (3 * (1 + cStar) ^ 3 * (1 + c) ^ 2) := by
  simp only [Multiobjective.weightedObj_fin_two, convexSupportWeights_zero,
    convexSupportWeights_one, frontCriteria_zero, frontCriteria_one, convexFront_apply, one_mul]
  field_simp [hs, hc]
  ring

/-- Every `cStar ∈ [0, 1]` is a strict global minimizer on `[0, 1]` of the linear scalarization
with positive weights `convexSupportWeights cStar`. -/
theorem strictMinOn_weightedObj_convexFront {cStar c : ℝ}
    (hs : cStar ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) (hne : c ≠ cStar) :
    Multiobjective.weightedObj (convexSupportWeights cStar) (frontCriteria convexFront) cStar <
      Multiobjective.weightedObj (convexSupportWeights cStar) (frontCriteria convexFront) c := by
  have hs1 : 0 < 1 + cStar := by linarith [hs.1]
  have hc1 : 0 < 1 + c := by linarith [hc.1]
  have hgap := weightedObj_convexSupportWeights_sub hs1.ne' hc1.ne'
  have hsq : 0 < (c - cStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hnum : 0 < 4 * (c - cStar) ^ 2 * (3 + 2 * c + cStar) :=
    mul_pos (mul_pos (by norm_num) hsq) (by linarith [hc.1, hs.1])
  have hden : 0 < 3 * (1 + cStar) ^ 3 * (1 + c) ^ 2 := by positivity
  have hpos : 0 < Multiobjective.weightedObj (convexSupportWeights cStar)
      (frontCriteria convexFront) c -
      Multiobjective.weightedObj (convexSupportWeights cStar)
      (frontCriteria convexFront) cStar := by
    rw [hgap]
    exact div_pos hnum hden
  linarith

/-- `cStar ∈ [0, 1]` minimizes
`weightedObj (convexSupportWeights cStar) (frontCriteria convexFront)` on `[0, 1]`. -/
theorem isMinOn_weightedObj_convexFront {cStar : ℝ} (hs : cStar ∈ Set.Icc 0 1) :
    IsMinOn (Multiobjective.weightedObj (convexSupportWeights cStar) (frontCriteria convexFront))
      (Set.Icc 0 1) cStar := by
  intro c hc
  by_cases hne : c = cStar
  · subst hne; exact le_rfl
  · exact (strictMinOn_weightedObj_convexFront hs hc hne).le

/-- **Convex front linear-scalarization completeness**: every compromise `cStar ∈ [0, 1]` on
`convexFront` is supported as the unique minimizer on `[0, 1]` of a strictly positive linear
scalarization. -/
theorem exists_pos_weights_unique_isMinOn_convexFront {cStar : ℝ} (hs : cStar ∈ Set.Icc 0 1) :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
      IsMinOn (Multiobjective.weightedObj w (frontCriteria convexFront)) (Set.Icc 0 1) cStar ∧
      ∀ c ∈ Set.Icc 0 1,
        IsMinOn (Multiobjective.weightedObj w (frontCriteria convexFront)) (Set.Icc 0 1) c →
          c = cStar := by
  refine ⟨convexSupportWeights cStar, convexSupportWeights_pos hs.1,
    isMinOn_weightedObj_convexFront hs, fun c hc hmin ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (hmin hs) (strictMinOn_weightedObj_convexFront hs hc hne)

/-- Convex-combination excess identity for any linear scalarization on `concaveFront`: at `cStar`,
the weighted objective exceeds the convex combination of its endpoint values at `0` and `1` by
`(1 / 2) * w 1 * cStar * (1 - cStar)`. -/
theorem weightedObj_concaveFront_convex_comb (w : Fin 2 → ℝ) (cStar : ℝ) :
    Multiobjective.weightedObj w (frontCriteria concaveFront) cStar =
      (1 - cStar) * Multiobjective.weightedObj w (frontCriteria concaveFront) 0 +
        cStar * Multiobjective.weightedObj w (frontCriteria concaveFront) 1 +
        (1 / 2) * w 1 * cStar * (1 - cStar) := by
  simp only [Multiobjective.weightedObj_fin_two, frontCriteria_zero, frontCriteria_one,
    concaveFront_eq]
  ring

/-- **Concave front interior non-support**: no interior point `cStar ∈ (0, 1)` of `concaveFront`
minimizes `weightedObj w (frontCriteria concaveFront)` on `[0, 1]` for any nonnegative nonzero
weight vector `w`. -/
theorem not_isMinOn_weightedObj_concaveFront_of_mem_Ioo {cStar : ℝ}
    (hs : cStar ∈ Set.Ioo 0 1) {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0) :
    ¬ IsMinOn (Multiobjective.weightedObj w (frontCriteria concaveFront)) (Set.Icc 0 1) cStar := by
  intro hmin
  have h0 : Multiobjective.weightedObj w (frontCriteria concaveFront) cStar ≤
      Multiobjective.weightedObj w (frontCriteria concaveFront) 0 :=
    hmin ⟨le_rfl, zero_le_one⟩
  have h1 : Multiobjective.weightedObj w (frontCriteria concaveFront) cStar ≤
      Multiobjective.weightedObj w (frontCriteria concaveFront) 1 :=
    hmin ⟨zero_le_one, le_rfl⟩
  have hcomb := weightedObj_concaveFront_convex_comb w cStar
  have hw1_nonpos : w 1 ≤ 0 := by
    have hmul : (1 / 2) * w 1 * (cStar * (1 - cStar)) ≤ 0 := by
      nlinarith [hs.1, hs.2, h0, h1, hcomb]
    have hprod_pos : 0 < cStar * (1 - cStar) := mul_pos hs.1 (sub_pos.mpr hs.2)
    nlinarith
  have hw1_zero : w 1 = 0 := le_antisymm hw1_nonpos (hw 1)
  simp only [Multiobjective.weightedObj_fin_two, frontCriteria_zero, frontCriteria_one,
    concaveFront_zero, hw1_zero, zero_mul, add_zero, mul_zero] at h0
  have hw0_nonpos : w 0 ≤ 0 := by nlinarith [hs.1, h0]
  have hw0_zero : w 0 = 0 := le_antisymm hw0_nonpos (hw 0)
  apply hw_ne
  ext i
  fin_cases i
  · exact hw0_zero
  · exact hw1_zero

/-- **Chebyshev completeness on `concaveFront`**: relative to any strictly utopian reference point
`zStar < 0`, every point `cStar ∈ [0, 1]` of `concaveFront` (including all interior points non-
supported under linear scalarization) is supported as the strict unique minimizer of a positively
weighted Chebyshev scalarization on `[0, 1]`. -/
theorem exists_pos_weights_isMinOn_chebyshevObj_concaveFront
    {zStar : Fin 2 → ℝ} (hz : ∀ i, zStar i < 0) {cStar : ℝ} (hs : cStar ∈ Set.Icc 0 1) :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
      IsMinOn (Multiobjective.chebyshevObj w zStar (frontCriteria concaveFront))
        (Set.Icc 0 1) cStar ∧
      ∀ c ∈ Set.Icc 0 1, c ≠ cStar →
        Multiobjective.chebyshevObj w zStar (frontCriteria concaveFront) cStar <
          Multiobjective.chebyshevObj w zStar (frontCriteria concaveFront) c := by
  have hz_lt : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ i, zStar i < frontCriteria concaveFront c i := by
    intro c hc i
    fin_cases i
    · exact (hz 0).trans_le hc.1
    · exact (hz 1).trans_le (concaveFront_mem_Icc hc).1
  obtain ⟨w, hw_pos, hmin, hstrict⟩ :=
    Multiobjective.exists_pos_weights_isMinOn_chebyshevObj_of_isEfficient
      (isEfficient_concaveFront hs) hz_lt
  refine ⟨w, hw_pos, hmin, fun c hc hne ↦ hstrict c hc fun heq ↦ hne ?_⟩
  simpa only [frontCriteria_zero] using congr_fun heq 0

end AnalyticalFronts

/-! ### Balanced-point compromises -/

section BalancedPoints

/-- For any continuous strictly decreasing front `g` on `[0, 1]` with `g 0 = 1` and `g 1 = 0`,
there exists a unique balanced point `c ∈ [0, 1]` satisfying `g c = c`. -/
theorem existsUnique_balancedPoint {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) :
    ∃! c, c ∈ Set.Icc (0 : ℝ) 1 ∧ g c = c := by
  obtain ⟨c, hc, hfix⟩ := exists_mem_Icc_isFixedPt hcont zero_le_one
    (by linarith : (0 : ℝ) ≤ g 0) (by linarith : g 1 ≤ 1)
  have hcfix : g c = c := hfix.eq
  refine ⟨c, ⟨hc, hcfix⟩, fun d ⟨hd, hdfix⟩ ↦ ?_⟩
  rcases lt_trichotomy d c with hlt | rfl | hgt
  · have hgc : g c < g d := hanti hd hc hlt
    linarith
  · rfl
  · have hgd : g d < g c := hanti hc hd hgt
    linarith

/-- The unique balanced compromise point $c_{1,\mathrm{bal}} \in [0, 1]$ satisfying
$g(c_{1,\mathrm{bal}}) = c_{1,\mathrm{bal}}$. -/
noncomputable def balancedPoint (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) : ℝ :=
  (existsUnique_balancedPoint hcont hanti h0 h1).exists.choose

/-- Definitional equality for `balancedPoint`. -/
theorem balancedPoint_def (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) :
    balancedPoint g hcont hanti h0 h1 =
      (existsUnique_balancedPoint hcont hanti h0 h1).exists.choose := rfl

/-- `balancedPoint` belongs to `[0, 1]`. -/
theorem balancedPoint_mem_Icc {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) :
    balancedPoint g hcont hanti h0 h1 ∈ Set.Icc 0 1 :=
  (existsUnique_balancedPoint hcont hanti h0 h1).exists.choose_spec.1

/-- Fixed-point equation `g (balancedPoint ...) = balancedPoint ...`. -/
theorem balancedPoint_fixed {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) :
    g (balancedPoint g hcont hanti h0 h1) = balancedPoint g hcont hanti h0 h1 :=
  (existsUnique_balancedPoint hcont hanti h0 h1).exists.choose_spec.2

/-- Uniqueness characterization of `balancedPoint` on `[0, 1]`. -/
theorem balancedPoint_unique {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) {c : ℝ} (hc : c ∈ Set.Icc 0 1) (hfix : g c = c) :
    c = balancedPoint g hcont hanti h0 h1 :=
  (existsUnique_balancedPoint hcont hanti h0 h1).unique ⟨hc, hfix⟩
    ⟨balancedPoint_mem_Icc hcont hanti h0 h1, balancedPoint_fixed hcont hanti h0 h1⟩

/-- `balancedPoint` lies strictly in the open unit interval `(0, 1)`. -/
theorem balancedPoint_mem_Ioo {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) :
    balancedPoint g hcont hanti h0 h1 ∈ Set.Ioo 0 1 := by
  have hmem := balancedPoint_mem_Icc hcont hanti h0 h1
  have hfix := balancedPoint_fixed hcont hanti h0 h1
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  · rw [← heq, h0] at hfix
    norm_num at hfix
  · rw [heq, h1] at hfix
    norm_num at hfix

/-- Lower comparison rule for `balancedPoint`: if `x ∈ [0, 1]` and `x < g x`, then
`x < balancedPoint`. -/
theorem lt_balancedPoint_of_lt {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hlt : x < g x) :
    x < balancedPoint g hcont hanti h0 h1 := by
  set b := balancedPoint g hcont hanti h0 h1
  have hb : b ∈ Set.Icc 0 1 := balancedPoint_mem_Icc hcont hanti h0 h1
  have hbfix : g b = b := balancedPoint_fixed hcont hanti h0 h1
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hbx
  · linarith
  · have hgb : g x < g b := hanti hb hx hbx
    linarith

/-- Upper comparison rule for `balancedPoint`: if `x ∈ [0, 1]` and `g x < x`, then
`balancedPoint < x`. -/
theorem balancedPoint_lt_of_lt {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) (h1 : g 1 = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hlt : g x < x) :
    balancedPoint g hcont hanti h0 h1 < x := by
  set b := balancedPoint g hcont hanti h0 h1
  have hb : b ∈ Set.Icc 0 1 := balancedPoint_mem_Icc hcont hanti h0 h1
  have hbfix : g b = b := balancedPoint_fixed hcont hanti h0 h1
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hxb
  · linarith
  · have hgb : g b < g x := hanti hx hb hxb
    linarith

/-- Balanced compromise point of `convexFront` on `[0, 1]`. -/
noncomputable def convexBalancedPoint : ℝ :=
  balancedPoint convexFront continuousOn_convexFront strictAntiOn_convexFront
    convexFront_zero convexFront_one

/-- Definitional equality for `convexBalancedPoint`. -/
theorem convexBalancedPoint_def :
    convexBalancedPoint =
      balancedPoint convexFront continuousOn_convexFront strictAntiOn_convexFront
        convexFront_zero convexFront_one := rfl

/-- `convexBalancedPoint` lies in `[0, 1]`. -/
theorem convexBalancedPoint_mem_Icc : convexBalancedPoint ∈ Set.Icc 0 1 :=
  balancedPoint_mem_Icc _ _ _ _

/-- Fixed-point equation `convexFront convexBalancedPoint = convexBalancedPoint`. -/
theorem convexBalancedPoint_fixed :
    convexFront convexBalancedPoint = convexBalancedPoint :=
  balancedPoint_fixed _ _ _ _

/-- Polynomial characterization of `convexBalancedPoint`:
`3 * b ^ 3 + 7 * b ^ 2 + 5 * b - 3 = 0`. -/
theorem convexBalancedPoint_cubic :
    3 * convexBalancedPoint ^ 3 + 7 * convexBalancedPoint ^ 2 +
      5 * convexBalancedPoint - 3 = 0 := by
  have hb0 : 0 ≤ convexBalancedPoint := convexBalancedPoint_mem_Icc.1
  have hb1 : 1 + convexBalancedPoint ≠ 0 := by linarith
  have hfix := convexBalancedPoint_fixed
  rw [convexFront_apply] at hfix
  field_simp [hb1] at hfix
  linarith

/-- Tight rational enclosure `convexBalancedPoint ∈ (37 / 100, 38 / 100)`. -/
theorem convexBalancedPoint_mem_Ioo_tight :
    convexBalancedPoint ∈ Set.Ioo (37 / 100) (38 / 100) := by
  refine ⟨?_, ?_⟩
  · refine lt_balancedPoint_of_lt continuousOn_convexFront strictAntiOn_convexFront
      convexFront_zero convexFront_one (by norm_num) ?_
    simp only [convexFront_apply]
    norm_num
  · refine balancedPoint_lt_of_lt continuousOn_convexFront strictAntiOn_convexFront
      convexFront_zero convexFront_one (by norm_num) ?_
    simp only [convexFront_apply]
    norm_num

/-- Rational interval enclosure `convexBalancedPoint ∈ (1 / 3, 2 / 5)`. -/
theorem convexBalancedPoint_mem_Ioo :
    convexBalancedPoint ∈ Set.Ioo (1 / 3) (2 / 5) := by
  have ht := convexBalancedPoint_mem_Ioo_tight
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `convexBalancedPoint` lies strictly inside the non-endpoint interior `(1 / 20, 19 / 20)`. -/
theorem convexBalancedPoint_mem_nonEndpoint :
    convexBalancedPoint ∈ Set.Ioo (1 / 20) (19 / 20) := by
  have ht := convexBalancedPoint_mem_Ioo_tight
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Balanced compromise point of `concaveFront` on `[0, 1]`. -/
noncomputable def concaveBalancedPoint : ℝ :=
  balancedPoint concaveFront continuousOn_concaveFront strictAntiOn_concaveFront
    concaveFront_zero concaveFront_one

/-- Definitional equality for `concaveBalancedPoint`. -/
theorem concaveBalancedPoint_def :
    concaveBalancedPoint =
      balancedPoint concaveFront continuousOn_concaveFront strictAntiOn_concaveFront
        concaveFront_zero concaveFront_one := rfl

/-- `concaveBalancedPoint` lies in `[0, 1]`. -/
theorem concaveBalancedPoint_mem_Icc : concaveBalancedPoint ∈ Set.Icc 0 1 :=
  balancedPoint_mem_Icc _ _ _ _

/-- Fixed-point equation `concaveFront concaveBalancedPoint = concaveBalancedPoint`. -/
theorem concaveBalancedPoint_fixed :
    concaveFront concaveBalancedPoint = concaveBalancedPoint :=
  balancedPoint_fixed _ _ _ _

/-- Exact radical formula `concaveBalancedPoint = (Real.sqrt 17 - 3) / 2`. -/
theorem concaveBalancedPoint_eq :
    concaveBalancedPoint = (Real.sqrt 17 - 3) / 2 := by
  have hlo : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 17 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmem : (Real.sqrt 17 - 3) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hfix : concaveFront ((Real.sqrt 17 - 3) / 2) = (Real.sqrt 17 - 3) / 2 := by
    rw [concaveFront_eq]
    linear_combination -(1 / 8) * hsq
  exact (balancedPoint_unique continuousOn_concaveFront strictAntiOn_concaveFront
    concaveFront_zero concaveFront_one hmem hfix).symm

/-- Rational interval enclosure `concaveBalancedPoint ∈ (11 / 20, 3 / 5)`. -/
theorem concaveBalancedPoint_mem_Ioo :
    concaveBalancedPoint ∈ Set.Ioo (11 / 20) (3 / 5) := by
  rw [concaveBalancedPoint_eq]
  have hlo : (41 / 10 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 41 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 17 < 21 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Tight rational enclosure `concaveBalancedPoint ∈ (14 / 25, 57 / 100)`. -/
theorem concaveBalancedPoint_mem_Ioo_tight :
    concaveBalancedPoint ∈ Set.Ioo (14 / 25) (57 / 100) := by
  rw [concaveBalancedPoint_eq]
  have hlo : (103 / 25 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 103 / 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 17 < 207 / 50 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 207 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- `concaveBalancedPoint` lies strictly inside the non-endpoint interior `(1 / 20, 19 / 20)`. -/
theorem concaveBalancedPoint_mem_nonEndpoint :
    concaveBalancedPoint ∈ Set.Ioo (1 / 20) (19 / 20) := by
  have ht := concaveBalancedPoint_mem_Ioo
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end BalancedPoints

/-! ### Two-dimensional dominated-reference embedding -/

section DominatedReferenceEmbedding

/-- Two-dimensional unit-square design space `[0, 1] × [0, 1]`. -/
def designSpace : Set (ℝ × ℝ) :=
  Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Definitional equality for `designSpace`. -/
theorem designSpace_def : designSpace = Set.Icc 0 1 ×ˢ Set.Icc 0 1 := rfl

/-- Coordinatewise membership characterization for `designSpace`. -/
@[simp, grind =]
theorem mem_designSpace_iff {z : ℝ × ℝ} :
    z ∈ designSpace ↔ z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 :=
  Set.mem_prod

/-- Maximum dominated-region interpolation factor `η_max = 1 / 2`. -/
noncomputable def etaMax : ℝ :=
  1 / 2

/-- Definitional equality for `etaMax`. -/
theorem etaMax_def : etaMax = 1 / 2 := rfl

/-- Linear dominated-offset factor `η(x₂) = η_max * x₂ = (1 / 2) * x₂`. -/
noncomputable def eta (x₂ : ℝ) : ℝ :=
  etaMax * x₂

/-- Definitional equality for `eta`. -/
theorem eta_def (x₂ : ℝ) : eta x₂ = etaMax * x₂ := rfl

/-- Explicit expansion `eta x₂ = (1 / 2) * x₂`. -/
theorem eta_eq (x₂ : ℝ) : eta x₂ = (1 / 2) * x₂ := rfl

/-- At `x₂ = 0`, the dominated offset `eta 0` vanishes. -/
@[simp, grind =]
theorem eta_zero : eta 0 = 0 := by
  simp only [eta_def, mul_zero]

/-- On `x₂ ∈ [0, 1]`, `eta x₂` maps into `[0, 1 / 2]`. -/
theorem eta_mem_Icc {x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc 0 1) :
    eta x₂ ∈ Set.Icc 0 (1 / 2) := by
  rw [eta_eq]
  exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩

/-- On `x₂ ∈ [0, 1]`, the contraction factor `1 - eta x₂` is bounded below by `1 / 2`. -/
theorem one_sub_eta_ge_half {x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc 0 1) :
    1 / 2 ≤ 1 - eta x₂ := by
  have h := (eta_mem_Icc hx₂).2
  linarith

/-- On `x₂ ∈ [0, 1]`, the contraction factor `1 - eta x₂` is strictly positive. -/
theorem one_sub_eta_pos {x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc 0 1) :
    0 < 1 - eta x₂ :=
  lt_of_lt_of_le (by norm_num) (one_sub_eta_ge_half hx₂)

/-- Two-dimensional embedded bi-criteria map `(x₁, x₂) ↦ ![x₁ + η(x₂)(1 - x₁),
g(x₁) + η(x₂)(1 - g(x₁))]`. -/
noncomputable def embeddedCriteria (g : ℝ → ℝ) (z : ℝ × ℝ) : Fin 2 → ℝ :=
  ![z.1 + eta z.2 * (1 - z.1), g z.1 + eta z.2 * (1 - g z.1)]

/-- Definitional equality for `embeddedCriteria`. -/
theorem embeddedCriteria_def (g : ℝ → ℝ) (z : ℝ × ℝ) :
    embeddedCriteria g z =
      ![z.1 + eta z.2 * (1 - z.1), g z.1 + eta z.2 * (1 - g z.1)] := rfl

/-- First criterion coordinate of `embeddedCriteria`. -/
@[simp, grind =]
theorem embeddedCriteria_zero_coord (g : ℝ → ℝ) (z : ℝ × ℝ) :
    embeddedCriteria g z 0 = z.1 + eta z.2 * (1 - z.1) := rfl

/-- Second criterion coordinate of `embeddedCriteria`. -/
@[simp, grind =]
theorem embeddedCriteria_one_coord (g : ℝ → ℝ) (z : ℝ × ℝ) :
    embeddedCriteria g z 1 = g z.1 + eta z.2 * (1 - g z.1) := rfl

/-- Along the slice `x₂ = 0`, `embeddedCriteria g (x₁, 0)` coincides with `frontCriteria g x₁`. -/
@[simp, grind =]
theorem embeddedCriteria_snd_zero (g : ℝ → ℝ) (x₁ : ℝ) :
    embeddedCriteria g (x₁, 0) = frontCriteria g x₁ := by
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, embeddedCriteria_zero_coord,
    embeddedCriteria_one_coord, eta_zero, zero_mul, add_zero, frontCriteria_zero,
    frontCriteria_one]

/-- Multiplicative complement identity `1 - c₁(x₁, x₂) = (1 - η(x₂))(1 - x₁)`. -/
theorem one_sub_embeddedCriteria_zero (g : ℝ → ℝ) (z : ℝ × ℝ) :
    1 - embeddedCriteria g z 0 = (1 - eta z.2) * (1 - z.1) := by
  rw [embeddedCriteria_zero_coord]
  ring

/-- Multiplicative complement identity `1 - c₂(x₁, x₂) = (1 - η(x₂))(1 - g(x₁))`. -/
theorem one_sub_embeddedCriteria_one (g : ℝ → ℝ) (z : ℝ × ℝ) :
    1 - embeddedCriteria g z 1 = (1 - eta z.2) * (1 - g z.1) := by
  rw [embeddedCriteria_one_coord]
  ring

/-- Dominated reference design `z_ref(λ) = (λ, 1 / 2)` in `designSpace`. -/
noncomputable def refDesign (lam : ℝ) : ℝ × ℝ :=
  (lam, 1 / 2)

/-- Definitional equality for `refDesign`. -/
theorem refDesign_def (lam : ℝ) : refDesign lam = (lam, 1 / 2) := rfl

/-- First design coordinate of `refDesign`. -/
@[simp, grind =]
theorem refDesign_fst (lam : ℝ) : (refDesign lam).1 = lam := rfl

/-- Second design coordinate of `refDesign`. -/
@[simp, grind =]
theorem refDesign_snd (lam : ℝ) : (refDesign lam).2 = 1 / 2 := rfl

/-- For `lam ∈ [0, 1]`, `refDesign lam` belongs to `designSpace`. -/
theorem refDesign_mem_designSpace {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    refDesign lam ∈ designSpace :=
  ⟨hlam, by norm_num⟩

/-- Helper bounding `u + eta x₂ * (1 - u)` inside `[0, 1]` for `u, x₂ ∈ [0, 1]`. -/
private lemma interp_mem_Icc {u x₂ : ℝ} (hu : u ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Icc 0 1) :
    u + eta x₂ * (1 - u) ∈ Set.Icc 0 1 := by
  have heta := eta_mem_Icc hx₂
  refine ⟨by nlinarith [hu.1, hu.2, heta.1], ?_⟩
  have hsub : 1 - (u + eta x₂ * (1 - u)) = (1 - eta x₂) * (1 - u) := by ring
  nlinarith [hu.2, heta.2, hsub]

/-- **Normalized criterion bounds**: if `g` maps `[0, 1]` into `[0, 1]`, then every design
`z ∈ designSpace` has both embedded criteria in `[0, 1]`. -/
theorem embeddedCriteria_mem_Icc {g : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ designSpace) (i : Fin 2) :
    embeddedCriteria g z i ∈ Set.Icc 0 1 := by
  fin_cases i
  · exact interp_mem_Icc hz.1 hz.2
  · exact interp_mem_Icc (hg z.1 hz.1) hz.2

/-- Every design `z ∈ designSpace` has `embeddedCriteria convexFront z i ∈ [0, 1]`. -/
theorem embeddedCriteria_convexFront_mem_Icc {z : ℝ × ℝ} (hz : z ∈ designSpace) (i : Fin 2) :
    embeddedCriteria convexFront z i ∈ Set.Icc 0 1 :=
  embeddedCriteria_mem_Icc (fun _ ht ↦ convexFront_mem_Icc ht) hz i

/-- Every design `z ∈ designSpace` has `embeddedCriteria concaveFront z i ∈ [0, 1]`. -/
theorem embeddedCriteria_concaveFront_mem_Icc {z : ℝ × ℝ} (hz : z ∈ designSpace) (i : Fin 2) :
    embeddedCriteria concaveFront z i ∈ Set.Icc 0 1 :=
  embeddedCriteria_mem_Icc (fun _ ht ↦ concaveFront_mem_Icc ht) hz i

/-- For `lam ∈ (0, 1)`, the dominated reference criterion vector
`embeddedCriteria g (refDesign lam)` lies strictly inside `(0, 1)` in every coordinate. -/
theorem embeddedCriteria_refDesign_mem_Ioo {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) (h1 : g 1 = 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) (i : Fin 2) :
    embeddedCriteria g (refDesign lam) i ∈ Set.Ioo 0 1 := by
  have hlam_Icc : lam ∈ Set.Icc 0 1 := ⟨hlam.1.le, hlam.2.le⟩
  have hglam_lt : g lam < 1 := by
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ hlam_Icc hlam.1
    linarith
  have hglam_gt : 0 < g lam := by
    have hlt := hanti hlam_Icc ⟨zero_le_one, le_rfl⟩ hlam.2
    linarith
  fin_cases i
  · simp only [Fin.zero_eta, embeddedCriteria_zero_coord, refDesign_fst, refDesign_snd, eta_eq]
    exact ⟨by linarith [hlam.1, hlam.2], by linarith [hlam.2]⟩
  · simp only [Fin.mk_one, embeddedCriteria_one_coord, refDesign_fst, refDesign_snd, eta_eq]
    exact ⟨by linarith, by linarith⟩

/-- Interior criterion bounds on `refDesign lam` (`lam ∈ (0, 1)`) for `convexFront`. -/
theorem embeddedCriteria_refDesign_convexFront_mem_Ioo {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (i : Fin 2) : embeddedCriteria convexFront (refDesign lam) i ∈ Set.Ioo 0 1 :=
  embeddedCriteria_refDesign_mem_Ioo strictAntiOn_convexFront convexFront_zero convexFront_one
    hlam i

/-- Interior criterion bounds on `refDesign lam` (`lam ∈ (0, 1)`) for `concaveFront`. -/
theorem embeddedCriteria_refDesign_concaveFront_mem_Ioo {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (i : Fin 2) : embeddedCriteria concaveFront (refDesign lam) i ∈ Set.Ioo 0 1 :=
  embeddedCriteria_refDesign_mem_Ioo strictAntiOn_concaveFront concaveFront_zero concaveFront_one
    hlam i

/-- Upper bound `g t ≤ 1` on `[0, 1]` for any decreasing profile with `g 0 = 1`. -/
private lemma le_one_of_strictAntiOn {g : ℝ → ℝ} (hanti : StrictAntiOn g (Set.Icc 0 1))
    (h0 : g 0 = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : g t ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · exact h0.le
  · have hlt := hanti ⟨le_rfl, zero_le_one⟩ ht hpos
    linarith

/-- Non-strict coordinatewise dominance of the Pareto projection `(z.1, 0)` over any
`z ∈ designSpace`. -/
theorem embeddedCriteria_le_of_snd_zero {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {z : ℝ × ℝ} (hz : z ∈ designSpace) :
    embeddedCriteria g (z.1, 0) ≤ embeddedCriteria g z := by
  intro i
  have heta : 0 ≤ eta z.2 := (eta_mem_Icc hz.2).1
  have hg1 : g z.1 ≤ 1 := le_one_of_strictAntiOn hanti h0 hz.1
  fin_cases i
  · simp only [Fin.zero_eta, embeddedCriteria_zero_coord, eta_zero, zero_mul, add_zero]
    nlinarith [hz.1.2]
  · simp only [Fin.mk_one, embeddedCriteria_one_coord, eta_zero, zero_mul, add_zero]
    nlinarith

/-- **Strict Pareto dominance of `(x₁, 0)` over `(x₁, x₂)` for `x₂ > 0`**: whenever `x₁ ∈ [0, 1]`
and `x₂ ∈ (0, 1]`, the front point `(x₁, 0)` strictly Pareto-dominates `(x₁, x₂)`. -/
theorem embeddedCriteria_lt_of_snd_pos {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Ioc 0 1) :
    embeddedCriteria g (x₁, 0) < embeddedCriteria g (x₁, x₂) := by
  have hz : (x₁, x₂) ∈ designSpace := ⟨hx₁, hx₂.1.le, hx₂.2⟩
  have hle := embeddedCriteria_le_of_snd_zero hanti h0 hz
  have heta_pos : 0 < eta x₂ := by
    rw [eta_eq]
    linarith [hx₂.1]
  refine Pi.lt_def.mpr ⟨hle, ?_⟩
  rcases lt_or_eq_of_le hx₁.2 with hlt1 | rfl
  · refine ⟨0, ?_⟩
    simp only [embeddedCriteria_zero_coord, eta_zero, zero_mul, add_zero]
    nlinarith
  · refine ⟨1, ?_⟩
    have hg1_lt : g 1 < 1 := by
      have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      linarith
    simp only [embeddedCriteria_one_coord, eta_zero, zero_mul, add_zero]
    nlinarith

/-- No point `(x₁, x₂)` with `x₁ ∈ [0, 1]` and `x₂ ∈ (0, 1]` is Pareto efficient on
`designSpace`. -/
theorem not_isEfficient_embeddedCriteria_of_snd_pos {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Ioc 0 1) :
    ¬ Multiobjective.IsEfficient designSpace (embeddedCriteria g) (x₁, x₂) := by
  intro hEff
  have hmem0 : (x₁, (0 : ℝ)) ∈ designSpace := ⟨hx₁, le_rfl, zero_le_one⟩
  exact hEff.not_lt hmem0 (embeddedCriteria_lt_of_snd_pos hanti h0 hx₁ hx₂)

/-- **Strong dominance on the interior `x₁ ∈ (0, 1)`**: for `x₁ ∈ (0, 1)` and `x₂ ∈ (0, 1]`,
`(x₁, 0)` strongly dominates `(x₁, x₂)` in both criteria simultaneously. -/
theorem stronglyDominates_embeddedCriteria_of_mem_Ioo {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo 0 1) (hx₂ : x₂ ∈ Set.Ioc 0 1) :
    Multiobjective.StronglyDominates
      (embeddedCriteria g (x₁, 0)) (embeddedCriteria g (x₁, x₂)) := by
  have heta_pos : 0 < eta x₂ := by
    rw [eta_eq]
    linarith [hx₂.1]
  have hg_lt : g x₁ < 1 := by
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨hx₁.1.le, hx₁.2.le⟩ hx₁.1
    linarith
  rw [Multiobjective.stronglyDominates_fin_two]
  simp only [embeddedCriteria_zero_coord, embeddedCriteria_one_coord, eta_zero, zero_mul, add_zero]
  exact ⟨by nlinarith [hx₁.2], by nlinarith⟩

/-- For `lam ∈ [0, 1]`, the front projection `(lam, 0)` strictly Pareto-dominates
`refDesign lam`. -/
theorem embeddedCriteria_pareto_lt_refDesign {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    embeddedCriteria g (lam, 0) < embeddedCriteria g (refDesign lam) :=
  embeddedCriteria_lt_of_snd_pos hanti h0 hlam ⟨by norm_num, by norm_num⟩

/-- `refDesign lam` is never Pareto efficient on `designSpace` for `lam ∈ [0, 1]`. -/
theorem not_isEfficient_refDesign {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    ¬ Multiobjective.IsEfficient designSpace (embeddedCriteria g) (refDesign lam) :=
  not_isEfficient_embeddedCriteria_of_snd_pos hanti h0 hlam ⟨by norm_num, by norm_num⟩

/-- For `lam ∈ (0, 1)`, the front projection `(lam, 0)` strongly dominates `refDesign lam` in both
criteria. -/
theorem stronglyDominates_pareto_refDesign {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    Multiobjective.StronglyDominates
      (embeddedCriteria g (lam, 0)) (embeddedCriteria g (refDesign lam)) :=
  stronglyDominates_embeddedCriteria_of_mem_Ioo hanti h0 hlam ⟨by norm_num, by norm_num⟩

/-- For `lam ∈ (0, 1)`, `refDesign lam` is not even weakly Pareto efficient on `designSpace`. -/
theorem not_isWeaklyEfficient_refDesign {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    ¬ Multiobjective.IsWeaklyEfficient designSpace (embeddedCriteria g) (refDesign lam) := by
  intro hW
  have hmem0 : (lam, (0 : ℝ)) ∈ designSpace := ⟨⟨hlam.1.le, hlam.2.le⟩, le_rfl, zero_le_one⟩
  exact hW.not_stronglyDominates hmem0 (stronglyDominates_pareto_refDesign hanti h0 hlam)

/-- `(lam, 0)` strictly Pareto-dominates `refDesign lam` (`lam ∈ [0, 1]`) on `convexFront`. -/
theorem embeddedCriteria_pareto_lt_refDesign_convexFront {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    embeddedCriteria convexFront (lam, 0) < embeddedCriteria convexFront (refDesign lam) :=
  embeddedCriteria_pareto_lt_refDesign strictAntiOn_convexFront convexFront_zero hlam

/-- `(lam, 0)` strongly dominates `refDesign lam` (`lam ∈ (0, 1)`) on `convexFront`. -/
theorem stronglyDominates_pareto_refDesign_convexFront {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    Multiobjective.StronglyDominates
      (embeddedCriteria convexFront (lam, 0)) (embeddedCriteria convexFront (refDesign lam)) :=
  stronglyDominates_pareto_refDesign strictAntiOn_convexFront convexFront_zero hlam

/-- `(lam, 0)` strictly Pareto-dominates `refDesign lam` (`lam ∈ [0, 1]`) on `concaveFront`. -/
theorem embeddedCriteria_pareto_lt_refDesign_concaveFront {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    embeddedCriteria concaveFront (lam, 0) < embeddedCriteria concaveFront (refDesign lam) :=
  embeddedCriteria_pareto_lt_refDesign strictAntiOn_concaveFront concaveFront_zero hlam

/-- `(lam, 0)` strongly dominates `refDesign lam` (`lam ∈ (0, 1)`) on `concaveFront`. -/
theorem stronglyDominates_pareto_refDesign_concaveFront {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    Multiobjective.StronglyDominates
      (embeddedCriteria concaveFront (lam, 0)) (embeddedCriteria concaveFront (refDesign lam)) :=
  stronglyDominates_pareto_refDesign strictAntiOn_concaveFront concaveFront_zero hlam

/-- Every boundary slice point `(x₁, 0)` (`x₁ ∈ [0, 1]`) is Pareto efficient on `designSpace`. -/
theorem isEfficient_embeddedCriteria_snd_zero {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc 0 1) :
    Multiobjective.IsEfficient designSpace (embeddedCriteria g) (x₁, 0) := by
  refine Multiobjective.isEfficient_iff.mpr ⟨⟨hx₁, le_rfl, zero_le_one⟩, fun z hz hlt ↦ ?_⟩
  have hproj : frontCriteria g z.1 < frontCriteria g x₁ := by
    have hle := embeddedCriteria_le_of_snd_zero hanti h0 hz
    simpa only [embeddedCriteria_snd_zero] using lt_of_le_of_lt hle hlt
  exact (isEfficient_frontCriteria hanti hx₁).not_lt hz.1 hproj

/-- **Analytical Pareto set of the two-dimensional embedding**: the Pareto set of
`embeddedCriteria g` on `designSpace` is `{z ∈ designSpace | z.2 = 0}`. -/
theorem paretoSet_embeddedCriteria {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) :
    Multiobjective.paretoSet designSpace (embeddedCriteria g) =
      {z ∈ designSpace | z.2 = 0} := by
  ext ⟨x₁, x₂⟩
  simp only [Multiobjective.mem_paretoSet_iff, Set.mem_ofPred_eq, mem_designSpace_iff]
  constructor
  · intro hEff
    have hz : x₁ ∈ Set.Icc 0 1 ∧ x₂ ∈ Set.Icc 0 1 := hEff.mem
    refine ⟨hz, ?_⟩
    rcases eq_or_lt_of_le hz.2.1 with hzero | hpos
    · exact hzero.symm
    · exact absurd hEff
        (not_isEfficient_embeddedCriteria_of_snd_pos hanti h0 hz.1 ⟨hpos, hz.2.2⟩)
  · rintro ⟨⟨hx₁, _⟩, rfl⟩
    exact isEfficient_embeddedCriteria_snd_zero hanti h0 hx₁

/-- **Analytical Pareto front of the two-dimensional embedding**: the Pareto front of
`embeddedCriteria g` on `designSpace` equals `(frontCriteria g) '' Set.Icc 0 1`. -/
theorem paretoFront_embeddedCriteria {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) :
    Multiobjective.paretoFront designSpace (embeddedCriteria g) =
      (frontCriteria g) '' Set.Icc 0 1 := by
  rw [Multiobjective.paretoFront_def, paretoSet_embeddedCriteria hanti h0]
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_designSpace_iff, Prod.exists]
  constructor
  · rintro ⟨x₁, x₂, ⟨⟨hx₁, _⟩, rfl⟩, rfl⟩
    exact ⟨x₁, hx₁, (embeddedCriteria_snd_zero g x₁).symm⟩
  · rintro ⟨x₁, hx₁, rfl⟩
    exact ⟨x₁, 0, ⟨⟨hx₁, le_rfl, zero_le_one⟩, rfl⟩, embeddedCriteria_snd_zero g x₁⟩

/-- Analytical Pareto set of `embeddedCriteria convexFront` on `designSpace`. -/
theorem paretoSet_embeddedConvexFront :
    Multiobjective.paretoSet designSpace (embeddedCriteria convexFront) =
      {z ∈ designSpace | z.2 = 0} :=
  paretoSet_embeddedCriteria strictAntiOn_convexFront convexFront_zero

/-- Analytical Pareto set of `embeddedCriteria concaveFront` on `designSpace`. -/
theorem paretoSet_embeddedConcaveFront :
    Multiobjective.paretoSet designSpace (embeddedCriteria concaveFront) =
      {z ∈ designSpace | z.2 = 0} :=
  paretoSet_embeddedCriteria strictAntiOn_concaveFront concaveFront_zero

/-- Analytical Pareto front of `embeddedCriteria convexFront` on `designSpace`. -/
theorem paretoFront_embeddedConvexFront :
    Multiobjective.paretoFront designSpace (embeddedCriteria convexFront) =
      (frontCriteria convexFront) '' Set.Icc 0 1 :=
  paretoFront_embeddedCriteria strictAntiOn_convexFront convexFront_zero

/-- Analytical Pareto front of `embeddedCriteria concaveFront` on `designSpace`. -/
theorem paretoFront_embeddedConcaveFront :
    Multiobjective.paretoFront designSpace (embeddedCriteria concaveFront) =
      (frontCriteria concaveFront) '' Set.Icc 0 1 :=
  paretoFront_embeddedCriteria strictAntiOn_concaveFront concaveFront_zero

/-- Helper ruling out `z.1 < w.1` when `embeddedCriteria g z = embeddedCriteria g w` on
`designSpace`. -/
private lemma not_fst_lt_of_embeddedCriteria_eq {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {z w : ℝ × ℝ} (hz : z ∈ designSpace) (hw : w ∈ designSpace)
    (heq : embeddedCriteria g z = embeddedCriteria g w) : ¬ z.1 < w.1 := by
  intro hlt
  have heq0 : (1 - eta z.2) * (1 - z.1) = (1 - eta w.2) * (1 - w.1) := by
    rw [← one_sub_embeddedCriteria_zero g z, ← one_sub_embeddedCriteria_zero g w, heq]
  have heq1 : (1 - eta z.2) * (1 - g z.1) = (1 - eta w.2) * (1 - g w.1) := by
    rw [← one_sub_embeddedCriteria_one g z, ← one_sub_embeddedCriteria_one g w, heq]
  have hetaz : 0 < 1 - eta z.2 := one_sub_eta_pos hz.2
  have hetaw : 0 < 1 - eta w.2 := one_sub_eta_pos hw.2
  have h1z : 0 < 1 - z.1 := by linarith [hw.1.2]
  have heta_lt : 1 - eta z.2 < 1 - eta w.2 := by
    have hmul : (1 - eta z.2) * (1 - z.1) < (1 - eta w.2) * (1 - z.1) := by
      rw [heq0]
      nlinarith [hetaw, hlt]
    nlinarith
  have hgz_le : g z.1 ≤ 1 := le_one_of_strictAntiOn hanti h0 hz.1
  have hgw_lt : g w.1 < g z.1 := hanti hz.1 hw.1 hlt
  have h1gz_nonneg : 0 ≤ 1 - g z.1 := by linarith
  have h1g_lt : 1 - g z.1 < 1 - g w.1 := by linarith
  have hstep1 : (1 - eta z.2) * (1 - g z.1) ≤ (1 - eta w.2) * (1 - g z.1) :=
    mul_le_mul_of_nonneg_right heta_lt.le h1gz_nonneg
  have hstep2 : (1 - eta w.2) * (1 - g z.1) < (1 - eta w.2) * (1 - g w.1) :=
    mul_lt_mul_of_pos_left h1g_lt hetaw
  linarith [lt_of_le_of_lt hstep1 hstep2, heq1]

/-- **Criterion-space injectivity of the two-dimensional embedding**: `embeddedCriteria g` is
injective on `designSpace`. -/
theorem injOn_embeddedCriteria {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1) :
    Set.InjOn (embeddedCriteria g) designSpace := by
  intro z hz w hw heq
  have hfsteq : z.1 = w.1 := le_antisymm
    (not_lt.mp (not_fst_lt_of_embeddedCriteria_eq hanti h0 hw hz heq.symm))
    (not_lt.mp (not_fst_lt_of_embeddedCriteria_eq hanti h0 hz hw heq))
  have heq0 : (1 - eta z.2) * (1 - z.1) = (1 - eta w.2) * (1 - w.1) := by
    rw [← one_sub_embeddedCriteria_zero g z, ← one_sub_embeddedCriteria_zero g w, heq]
  have heq1 : (1 - eta z.2) * (1 - g z.1) = (1 - eta w.2) * (1 - g w.1) := by
    rw [← one_sub_embeddedCriteria_one g z, ← one_sub_embeddedCriteria_one g w, heq]
  rw [hfsteq] at heq0 heq1
  have heta_eq : 1 - eta z.2 = 1 - eta w.2 := by
    rcases lt_or_eq_of_le hw.1.2 with hlt1 | h1
    · exact mul_right_cancel₀ (by linarith : 1 - w.1 ≠ 0) heq0
    · rw [h1] at heq1
      have hg1_lt : g 1 < 1 := by
        have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
        linarith
      exact mul_right_cancel₀ (by linarith : 1 - g 1 ≠ 0) heq1
  have hsndeq : z.2 = w.2 := by
    simp only [eta_eq] at heta_eq
    linarith
  exact Prod.ext hfsteq hsndeq

/-- `embeddedCriteria convexFront` is injective on `designSpace`. -/
theorem injOn_embeddedConvexFront :
    Set.InjOn (embeddedCriteria convexFront) designSpace :=
  injOn_embeddedCriteria strictAntiOn_convexFront convexFront_zero

/-- `embeddedCriteria concaveFront` is injective on `designSpace`. -/
theorem injOn_embeddedConcaveFront :
    Set.InjOn (embeddedCriteria concaveFront) designSpace :=
  injOn_embeddedCriteria strictAntiOn_concaveFront concaveFront_zero

end DominatedReferenceEmbedding

end Papers.arxiv_2607_20731

