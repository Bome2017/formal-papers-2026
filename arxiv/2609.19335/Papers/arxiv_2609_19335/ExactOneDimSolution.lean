

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badr Oulgiht, "Deep Learning for Singular
   PDEs: A Weighted Neural Network Approach", arXiv:2609.19335v1,
   https://arxiv.org/abs/2609.19335v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19335.ConstrainedNetwork
public import Papers.arxiv_2609_19335.VariationalTheory

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exact One-Dimensional Solution of the Weakly Singular Semilinear Elliptic Problem

Constructs under standard Lean axioms the exact classical positive solution of the unforced
one-dimensional weakly singular semilinear elliptic Dirichlet boundary-value problem
$$-u''(x) = \frac{1}{u(x)^\alpha} \quad (x \in (0, 1)), \qquad
  u(0) = u(1) = 0, \qquad
  u(x) > 0 \quad (x \in (0, 1)),$$
for every exponent $0 < \alpha < 1$ via desingularized phase-plane quadrature, evaluates the
explicit depressed-cubic closed form at the benchmark exponent $\alpha = 1 / 2$, proves existence
and uniqueness on $[0, 1]$, lifts the solution to `EuclideanSpace ℝ (Fin 1)` to inhabit
`Papers.arxiv_2609_19335.IsClassicalSingularDirichletSol`, and establishes finite Dirichlet energy
and Euler--Lagrange variational criticality for both `Papers.arxiv_2609_19335.singularEnergy1D` and
`Papers.arxiv_2609_19335.singularEnergy`.

## Main declarations

- **Desingularized quadrature map**: `singularQuadIntegrand`, `singularQuadIntegrand_def`,
  `singularQuadMap`, `singularQuadMap_def`, `singularHalfPeriod`, `singularHalfPeriod_def`,
  `hasStrictDerivAt_singularQuadMap`, `hasDerivAt_singularQuadMap`, `contDiffAt_singularQuadMap`,
  `singularHalfPeriod_pos`, `singularQuadMap_neg`, `strictMonoOn_singularQuadMap`,
  `image_singularQuadMap_Icc`, `image_singularQuadMap_Ioo`, `singularQuadMap_half`,
  `singularHalfPeriod_half`.
- **Inverse parameter map**: `singularQuadOrderIso`, `singularParam1D`, `singularParam1D_def`,
  `continuous_singularParam1D`, `singularParam1D_zero`, `singularParam1D_one`,
  `singularParam1D_half_pt`, `singularQuadMap_singularParam1D`, `singularParam1D_mem_Ioo`,
  `singularParam1D_one_sub`, `hasStrictDerivAt_singularParam1D`, `hasDerivAt_singularParam1D`,
  `contDiffAt_singularParam1D`, `singularParam1D_half_cubic`.
- **Exact one-dimensional classical positive solution**: `singularAmplitude1D`,
  `singularAmplitude1D_def`, `singularAmplitude1D_pos`, `singularAmplitude1D_half`,
  `exactSingularSol1D`, `exactSingularSol1D_def`, `continuous_exactSingularSol1D`,
  `continuousOn_exactSingularSol1D`, `exactSingularSol1D_zero`, `exactSingularSol1D_one`,
  `exactSingularSol1D_pos`, `exactSingularSol1D_one_sub`, `exactSingularSol1D_half_pt`,
  `exactSingularSol1D_le_amplitude`, `hasDerivAt_exactSingularSol1D`,
  `contDiffAt_exactSingularSol1D`, `integrableOn_sq_deriv_exactSingularSol1D`,
  `neg_deriv_deriv_exactSingularSol1D`, `tendsto_singularSource_exactSingularSol1D_zero`,
  `tendsto_singularSource_exactSingularSol1D_one`, `exactSingularSol1D_half`.
- **Euclidean lift, uniqueness, and variational criticality**: `exactSingularSolEuclid1D`,
  `exactSingularSolEuclid1D_def`, `exactSingularSolEuclid1D_euclid1D`,
  `isClassicalSingularDirichletSol_exactSingularSolEuclid1D`,
  `eqOn_Icc_exactSingularSol1D_of_classical`, `exists_unique_classical_singular_1d`,
  `integrableOn_norm_gradient_sq_exactSingularSolEuclid1D`,
  `hasDerivAt_singularEnergy1D_exactSingularSol1D_eq_eulerLagrange`,
  `deriv_singularEnergy1D_exactSingularSol1D_eq_zero`,
  `hasDerivAt_singularEnergy_exactSingularSolEuclid1D_eq_eulerLagrange`,
  `deriv_singularEnergy_exactSingularSolEuclid1D_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2609.19335v1`), lines 83–388 and 1584–1810:

- Section 2 (`\label{sec:mathematical_overview}`): `\label{eq:model}` and
  `\label{eq:alpha_range_math}` (`exactSingularSolEuclid1D`,
  `isClassicalSingularDirichletSol_exactSingularSolEuclid1D`); `\label{eq:singular_limit}`
  (`tendsto_singularSource_exactSingularSol1D_zero`,
  `tendsto_singularSource_exactSingularSol1D_one`); `\label{eq:energy}`
  (`integrableOn_sq_deriv_exactSingularSol1D`,
  `integrableOn_norm_gradient_sq_exactSingularSolEuclid1D`,
  `hasDerivAt_singularEnergy1D_exactSingularSol1D_eq_eulerLagrange`,
  `deriv_singularEnergy1D_exactSingularSol1D_eq_zero`,
  `hasDerivAt_singularEnergy_exactSingularSolEuclid1D_eq_eulerLagrange`,
  `deriv_singularEnergy_exactSingularSolEuclid1D_eq_zero`).
- Section 4.1 (`\label{subsec:1d_singular}`): `\label{eq:example1}` and `\label{eq:alpha_range}`
  (`exactSingularSol1D`, `hasDerivAt_exactSingularSol1D`, `contDiffAt_exactSingularSol1D`,
  `neg_deriv_deriv_exactSingularSol1D`, `eqOn_Icc_exactSingularSol1D_of_classical`,
  `exists_unique_classical_singular_1d`); `\label{eq:bc1}` (`exactSingularSol1D_zero`,
  `exactSingularSol1D_one`); `\label{eq:positivity1}` (`exactSingularSol1D_pos`);
  `\label{eq:alpha_example1}` (`singularQuadMap_half`, `singularHalfPeriod_half`,
  `singularParam1D_half_cubic`, `singularAmplitude1D_half`, `exactSingularSol1D_half`).

-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_19335

/-! ### 1. Desingularized Quadrature Diffeomorphism -/

section Quadrature

/-- Desingularized quadrature integrand `(1 - τ ^ 2) ^ (α / (1 - α))` on `[-1, 1]`. -/
def singularQuadIntegrand (α τ : ℝ) : ℝ :=
  (1 - τ ^ 2) ^ (α / (1 - α))

theorem singularQuadIntegrand_def (α τ : ℝ) :
    singularQuadIntegrand α τ = (1 - τ ^ 2) ^ (α / (1 - α)) := by
  rfl

@[simp, grind =]
theorem singularQuadIntegrand_neg (α τ : ℝ) :
    singularQuadIntegrand α (-τ) = singularQuadIntegrand α τ := by
  rw [singularQuadIntegrand_def, singularQuadIntegrand_def, neg_sq]

@[simp, grind =]
theorem singularQuadIntegrand_zero (α : ℝ) : singularQuadIntegrand α 0 = 1 := by
  rw [singularQuadIntegrand_def]; norm_num

@[simp]
theorem singularQuadIntegrand_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularQuadIntegrand α 1 = 0 := by
  rw [singularQuadIntegrand_def, one_pow, sub_self,
    Real.zero_rpow (div_pos hα₀ (sub_pos.mpr hα₁)).ne']

/-- Left-endpoint vanishing `singularQuadIntegrand α (-1) = 0` for `0 < α < 1`. -/
theorem singularQuadIntegrand_neg_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularQuadIntegrand α (-1) = 0 := by
  rw [singularQuadIntegrand_neg, singularQuadIntegrand_one hα₀ hα₁]

/-- Nonnegativity of `singularQuadIntegrand α` on `[-1, 1]`. -/
theorem singularQuadIntegrand_nonneg (α : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ singularQuadIntegrand α τ := by
  rw [singularQuadIntegrand_def]
  exact Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) _

/-- Strict positivity of `singularQuadIntegrand α` on `(-1, 1)`. -/
theorem singularQuadIntegrand_pos (α : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 1) :
    0 < singularQuadIntegrand α τ := by
  rw [singularQuadIntegrand_def]
  exact Real.rpow_pos_of_pos (by nlinarith [hτ.1, hτ.2]) _

/-- Global continuity of `singularQuadIntegrand α` when `0 ≤ α` and `α < 1`. -/
theorem continuous_singularQuadIntegrand {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Continuous (singularQuadIntegrand α) := by
  rw [show singularQuadIntegrand α = fun τ ↦ (1 - τ ^ 2) ^ (α / (1 - α)) from
    funext (singularQuadIntegrand_def α)]
  exact (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
    Or.inr (div_nonneg hα₀ (sub_pos.mpr hα₁).le)

/-- Continuity of `singularQuadIntegrand α` on `[-1, 1]` when `0 < α < 1`. -/
theorem continuousOn_singularQuadIntegrand {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ContinuousOn (singularQuadIntegrand α) (Icc (-1 : ℝ) 1) :=
  (continuous_singularQuadIntegrand hα₀.le hα₁).continuousOn

/-- Pointwise `C^n` smoothness (including `C^∞`) of `singularQuadIntegrand α` on `(-1, 1)`. -/
theorem contDiffAt_singularQuadIntegrand (α : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 1)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (singularQuadIntegrand α) τ := by
  have hpos : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  rw [show singularQuadIntegrand α = fun s ↦ (1 - s ^ 2) ^ (α / (1 - α)) from
    funext (singularQuadIntegrand_def α)]
  exact (Real.contDiffAt_rpow_const_of_ne hpos.ne').comp τ
    (contDiffAt_const.sub (contDiffAt_id.pow 2))

/-- Desingularized quadrature map `t ↦ ∫ τ in 0..t, singularQuadIntegrand α τ`. -/
noncomputable def singularQuadMap (α t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, singularQuadIntegrand α τ

theorem singularQuadMap_def (α t : ℝ) :
    singularQuadMap α t = ∫ τ in (0 : ℝ)..t, singularQuadIntegrand α τ := by
  rfl

/-- Half-period constant `singularHalfPeriod α = singularQuadMap α 1`. -/
noncomputable def singularHalfPeriod (α : ℝ) : ℝ :=
  singularQuadMap α 1

theorem singularHalfPeriod_def (α : ℝ) : singularHalfPeriod α = singularQuadMap α 1 := by
  rfl

@[simp, grind =]
theorem singularQuadMap_zero (α : ℝ) : singularQuadMap α 0 = 0 := by
  rw [singularQuadMap_def, intervalIntegral.integral_same]

@[simp, grind =]
theorem singularQuadMap_one (α : ℝ) : singularQuadMap α 1 = singularHalfPeriod α :=
  (singularHalfPeriod_def α).symm

/-- Strict derivative of `singularQuadMap α` at every real `t` when `0 < α < 1`. -/
theorem hasStrictDerivAt_singularQuadMap {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (t : ℝ) :
    HasStrictDerivAt (singularQuadMap α) (singularQuadIntegrand α t) t := by
  have hcont := continuous_singularQuadIntegrand hα₀.le hα₁
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt

/-- First derivative of `singularQuadMap α` at every real `t` when `0 < α < 1`. -/
theorem hasDerivAt_singularQuadMap {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (t : ℝ) :
    HasDerivAt (singularQuadMap α) (singularQuadIntegrand α t) t :=
  (hasStrictDerivAt_singularQuadMap hα₀ hα₁ t).hasDerivAt

/-- Global continuity of `singularQuadMap α` when `0 < α < 1`. -/
theorem continuous_singularQuadMap {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Continuous (singularQuadMap α) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_singularQuadMap hα₀ hα₁ t).differentiableAt

/-- Pointwise `C^∞` smoothness (`ContDiffAt ℝ (⊤ : ℕ∞)`) of `singularQuadMap α` on `(-1, 1)`. -/
theorem contDiffAt_singularQuadMap {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (singularQuadMap α) t := by
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (singularQuadMap α) (Ioo (-1 : ℝ) 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s _ ↦
      (hasDerivAt_singularQuadMap hα₀ hα₁ s).differentiableAt.differentiableWithinAt, ?_⟩
    rw [show deriv (singularQuadMap α) = singularQuadIntegrand α from
      funext fun s ↦ (hasDerivAt_singularQuadMap hα₀ hα₁ s).deriv]
    exact fun s hs ↦ (contDiffAt_singularQuadIntegrand α hs).contDiffWithinAt
  exact hcd.contDiffAt (isOpen_Ioo.mem_nhds ht)

@[simp, grind =]
theorem singularQuadMap_neg (α t : ℝ) : singularQuadMap α (-t) = -singularQuadMap α t := by
  rw [singularQuadMap_def, singularQuadMap_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (singularQuadIntegrand α)
  simp only [neg_zero, singularQuadIntegrand_neg] at hcomp
  rw [hcomp, intervalIntegral.integral_symm]

/-- Left-endpoint evaluation `singularQuadMap α (-1) = -singularHalfPeriod α`. -/
theorem singularQuadMap_neg_one (α : ℝ) : singularQuadMap α (-1) = -singularHalfPeriod α := by
  rw [singularQuadMap_neg, singularQuadMap_one]

/-- Strict monotonicity of `singularQuadMap α` on `[-1, 1]` when `0 < α < 1`. -/
theorem strictMonoOn_singularQuadMap {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictMonoOn (singularQuadMap α) (Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
    (continuous_singularQuadMap hα₀ hα₁).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_singularQuadMap hα₀ hα₁ t).deriv]
  exact singularQuadIntegrand_pos α ht

/-- Strict positivity `0 < singularHalfPeriod α` when `0 < α < 1`. -/
theorem singularHalfPeriod_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < singularHalfPeriod α := by
  have hlt := strictMonoOn_singularQuadMap hα₀ hα₁
    (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1) zero_lt_one
  rwa [singularQuadMap_zero, singularQuadMap_one] at hlt

/-- Image of `[-1, 1]` under `singularQuadMap α` equals
`[-singularHalfPeriod α, singularHalfPeriod α]`. -/
theorem image_singularQuadMap_Icc {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularQuadMap α '' Icc (-1 : ℝ) 1 = Icc (-singularHalfPeriod α) (singularHalfPeriod α) := by
  have himg := (continuous_singularQuadMap hα₀ hα₁).continuousOn.image_Icc_of_monotoneOn
    (by norm_num : (-1 : ℝ) ≤ 1) (strictMonoOn_singularQuadMap hα₀ hα₁).monotoneOn
  rwa [singularQuadMap_neg_one, singularQuadMap_one] at himg

/-- Image of `(-1, 1)` under `singularQuadMap α` equals
`(-singularHalfPeriod α, singularHalfPeriod α)`. -/
theorem image_singularQuadMap_Ioo {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularQuadMap α '' Ioo (-1 : ℝ) 1 = Ioo (-singularHalfPeriod α) (singularHalfPeriod α) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 := strictMonoOn_singularQuadMap hα₀ hα₁
      (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1) (Ioo_subset_Icc_self ht) ht.1
    have h2 := strictMonoOn_singularQuadMap hα₀ hα₁
      (Ioo_subset_Icc_self ht) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1) ht.2
    rw [singularQuadMap_neg_one] at h1; rw [singularQuadMap_one] at h2
    exact ⟨h1, h2⟩
  · intro hy
    have hy_mem : y ∈ singularQuadMap α '' Icc (-1 : ℝ) 1 := by
      rw [image_singularQuadMap_Icc hα₀ hα₁]; exact Ioo_subset_Icc_self hy
    rcases hy_mem with ⟨t, ht, rfl⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hy.1.ne (singularQuadMap_neg_one α).symm
    · rintro rfl; exact hy.2.ne (singularQuadMap_one α)

/-- Closed-form polynomial evaluation `singularQuadMap (1 / 2) t = t - t ^ 3 / 3`. -/
theorem singularQuadMap_half (t : ℝ) : singularQuadMap (1 / 2) t = t - t ^ 3 / 3 := by
  rw [singularQuadMap_def]
  have hint : ∀ τ : ℝ, singularQuadIntegrand (1 / 2) τ = 1 - τ ^ 2 := fun τ ↦ by
    rw [singularQuadIntegrand_def, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.rpow_one]
  simp_rw [hint]
  have hd : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - τ ^ 2) τ :=
    fun τ _ ↦ ((hasDerivAt_id' τ).sub ((hasDerivAt_pow 3 τ).div_const 3)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 t)]
  ring

/-- Benchmark half-period evaluation `singularHalfPeriod (1 / 2) = 2 / 3`. -/
theorem singularHalfPeriod_half : singularHalfPeriod (1 / 2) = 2 / 3 := by
  rw [singularHalfPeriod_def, singularQuadMap_half]; norm_num

end Quadrature

/-! ### 2. Inverse Parameter Map `singularParam1D` -/

section InverseParameter

/-- Order isomorphism between `[-1, 1]` and `[-singularHalfPeriod α, singularHalfPeriod α]` induced
by `singularQuadMap α` for `0 < α < 1`. -/
@[expose] noncomputable def singularQuadOrderIso {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Icc (-1 : ℝ) 1 ≃o Icc (-singularHalfPeriod α) (singularHalfPeriod α) :=
  ((strictMonoOn_singularQuadMap hα₀ hα₁).orderIso _ _).trans <|
    Set.orderIsoOfEq _ _ (image_singularQuadMap_Icc hα₀ hα₁)

@[simp]
theorem coe_singularQuadOrderIso_apply {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (t : Icc (-1 : ℝ) 1) :
    ((singularQuadOrderIso hα₀ hα₁ t : Icc (-singularHalfPeriod α) (singularHalfPeriod α)) : ℝ) =
      singularQuadMap α t :=
  rfl

@[simp]
theorem singularQuadMap_singularQuadOrderIso_symm {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (y : Icc (-singularHalfPeriod α) (singularHalfPeriod α)) :
    singularQuadMap α ((singularQuadOrderIso hα₀ hα₁).symm y : ℝ) = (y : ℝ) :=
  congrArg Subtype.val ((singularQuadOrderIso hα₀ hα₁).apply_symm_apply y)

/-- Globally continuous inverse phase-plane parameter map `singularParam1D α : ℝ → ℝ`.
For `0 < α < 1`, `singularParam1D α x` maps `x ∈ [0, 1]` (clamped outside `[0, 1]` via
`max 0 (min 1 x)`) to the unique `t ∈ [-1, 1]` satisfying
`singularQuadMap α t = singularHalfPeriod α * (2 * x - 1)`. -/
noncomputable def singularParam1D (α x : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then
    ((singularQuadOrderIso h.1 h.2).symm
      (projIcc (-singularHalfPeriod α) (singularHalfPeriod α)
        (by linarith [singularHalfPeriod_pos h.1 h.2])
        (singularHalfPeriod α * (2 * max 0 (min 1 x) - 1))) : ℝ)
  else 0

theorem singularParam1D_def (α x : ℝ) :
    singularParam1D α x =
      if h : 0 < α ∧ α < 1 then
        ((singularQuadOrderIso h.1 h.2).symm
          (projIcc (-singularHalfPeriod α) (singularHalfPeriod α)
            (by linarith [singularHalfPeriod_pos h.1 h.2])
            (singularHalfPeriod α * (2 * max 0 (min 1 x) - 1))) : ℝ)
      else 0 := by
  rfl

private lemma singularParam1D_of_mem_range {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x : ℝ) :
    singularParam1D α x =
      ((singularQuadOrderIso hα₀ hα₁).symm
        (projIcc (-singularHalfPeriod α) (singularHalfPeriod α)
          (by linarith [singularHalfPeriod_pos hα₀ hα₁])
          (singularHalfPeriod α * (2 * max 0 (min 1 x) - 1))) : ℝ) := by
  rw [singularParam1D_def]; exact dite_eq_left_of_eq_true (eq_true ⟨hα₀, hα₁⟩)

/-- Global continuity of `singularParam1D α` on `ℝ` for every `α`. -/
theorem continuous_singularParam1D (α : ℝ) : Continuous (singularParam1D α) := by
  by_cases h : 0 < α ∧ α < 1
  · rw [show singularParam1D α = _ from funext (singularParam1D_of_mem_range h.1 h.2)]
    refine continuous_subtype_val.comp
      ((singularQuadOrderIso h.1 h.2).symm.continuous.comp (continuous_projIcc.comp ?_))
    exact continuous_const.mul
      ((continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))).sub
        continuous_const)
  · rw [show singularParam1D α = fun _ ↦ 0 from
      funext fun x ↦ (singularParam1D_def α x).trans (dite_eq_right_of_eq_false (eq_false h))]
    exact continuous_const

private lemma singularParam1D_clamp (α x : ℝ) :
    singularParam1D α (max 0 (min 1 x)) = singularParam1D α x := by
  have hcl : max (0 : ℝ) (min 1 (max 0 (min 1 x))) = max 0 (min 1 x) := by
    rw [min_eq_right (max_le zero_le_one (min_le_left 1 x)), max_eq_right (le_max_left 0 _)]
  by_cases h : 0 < α ∧ α < 1
  · rw [singularParam1D_of_mem_range h.1 h.2, singularParam1D_of_mem_range h.1 h.2, hcl]
  · rw [singularParam1D_def, singularParam1D_def, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h)]

/-- For `0 < α < 1`, `singularParam1D α x ∈ [-1, 1]` for every real `x`. -/
theorem singularParam1D_mem_Icc {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x : ℝ) :
    singularParam1D α x ∈ Icc (-1 : ℝ) 1 := by
  rw [singularParam1D_of_mem_range hα₀ hα₁]; exact Subtype.coe_prop _

/-- Defining quadrature inversion identity on `[0, 1]`: for `0 < α < 1` and `x ∈ [0, 1]`,
`singularQuadMap α (singularParam1D α x) = singularHalfPeriod α * (2 * x - 1)`. -/
theorem singularQuadMap_singularParam1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    singularQuadMap α (singularParam1D α x) = singularHalfPeriod α * (2 * x - 1) := by
  have hK := (singularHalfPeriod_pos hα₀ hα₁).le
  rw [singularParam1D_of_mem_range hα₀ hα₁, singularQuadMap_singularQuadOrderIso_symm,
    min_eq_right hx.2, max_eq_right hx.1, coe_projIcc,
    min_eq_right (by nlinarith [hx.2]), max_eq_right (by nlinarith [hx.1])]

/-- Left-inverse characterization: if `t ∈ [-1, 1]` and
`singularQuadMap α t = singularHalfPeriod α * (2 * x - 1)` for `x ∈ [0, 1]`, then
`singularParam1D α x = t`. -/
theorem singularParam1D_eq_of_singularQuadMap_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (heq : singularQuadMap α t = singularHalfPeriod α * (2 * x - 1)) :
    singularParam1D α x = t := by
  apply (strictMonoOn_singularQuadMap hα₀ hα₁).injOn (singularParam1D_mem_Icc hα₀ hα₁ x) ht
  rw [singularQuadMap_singularParam1D hα₀ hα₁ hx, heq]

@[simp, grind =]
theorem singularParam1D_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularParam1D α 0 = -1 := by
  apply singularParam1D_eq_of_singularQuadMap_eq hα₀ hα₁
    (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr (by norm_num))
  rw [singularQuadMap_neg_one]; ring

@[simp, grind =]
theorem singularParam1D_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularParam1D α 1 = 1 := by
  apply singularParam1D_eq_of_singularQuadMap_eq hα₀ hα₁
    (right_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr (by norm_num))
  rw [singularQuadMap_one]; ring

/-- Midpoint evaluation `singularParam1D α (1 / 2) = 0` for `0 < α < 1`. -/
theorem singularParam1D_half_pt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singularParam1D α (1 / 2) = 0 := by
  apply singularParam1D_eq_of_singularQuadMap_eq hα₀ hα₁ (by norm_num) (by norm_num)
  rw [singularQuadMap_zero]; ring

/-- Strict interior range: for `0 < α < 1` and `x ∈ (0, 1)`, `singularParam1D α x ∈ (-1, 1)`. -/
theorem singularParam1D_mem_Ioo {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    singularParam1D α x ∈ Ioo (-1 : ℝ) 1 := by
  have hmem := singularParam1D_mem_Icc hα₀ hα₁ x
  have hK := singularHalfPeriod_pos hα₀ hα₁
  have hq := singularQuadMap_singularParam1D hα₀ hα₁ (Ioo_subset_Icc_self hx)
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro heq; rw [← heq, singularQuadMap_neg_one] at hq; nlinarith [hx.1]
  · intro heq; rw [heq, singularQuadMap_one] at hq; nlinarith [hx.2]

/-- Odd reflection symmetry `singularParam1D α (1 - x) = -singularParam1D α x` across `x = 1 / 2`
for every real `x`. -/
theorem singularParam1D_one_sub (α x : ℝ) :
    singularParam1D α (1 - x) = -singularParam1D α x := by
  by_cases h : 0 < α ∧ α < 1
  · set y := max (0 : ℝ) (min 1 x)
    have hy : y ∈ Icc (0 : ℝ) 1 := ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
    have hcl_sub : max (0 : ℝ) (min 1 (1 - x)) = 1 - y := by
      rcases le_total x 0 with hx0 | hx0
      · have hy0 : y = 0 := by
          dsimp [y]; rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]
        rw [hy0, sub_zero, min_eq_left (by linarith), max_eq_right zero_le_one]
      · rcases le_total 1 x with hx1 | hx1
        · have hy1 : y = 1 := by dsimp [y]; rw [min_eq_left hx1, max_eq_right zero_le_one]
          rw [hy1, sub_self, min_eq_right (by linarith), max_eq_left (by linarith)]
        · have hyx : y = x := by dsimp [y]; rw [min_eq_right hx1, max_eq_right hx0]
          rw [hyx, min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [← singularParam1D_clamp α (1 - x), hcl_sub, ← singularParam1D_clamp α x]
    have hm := singularParam1D_mem_Icc h.1 h.2 y
    apply singularParam1D_eq_of_singularQuadMap_eq h.1 h.2
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hm.2], by linarith [hm.1]⟩
    rw [singularQuadMap_neg, singularQuadMap_singularParam1D h.1 h.2 hy]; ring
  · rw [singularParam1D_def, singularParam1D_def, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h), neg_zero]

/-- Strict derivative of `singularParam1D α` on `(0, 1)` for `0 < α < 1`. -/
theorem hasStrictDerivAt_singularParam1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasStrictDerivAt (singularParam1D α)
      (2 * singularHalfPeriod α / singularQuadIntegrand α (singularParam1D α x)) x := by
  set t₀ := singularParam1D α x
  have ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1 := singularParam1D_mem_Ioo hα₀ hα₁ hx
  have hq_pos : 0 < singularQuadIntegrand α t₀ := singularQuadIntegrand_pos α ht₀
  have hK := singularHalfPeriod_pos hα₀ hα₁
  let ψ : ℝ → ℝ := fun y ↦
    ((singularQuadOrderIso hα₀ hα₁).symm
      (projIcc (-singularHalfPeriod α) (singularHalfPeriod α) (by linarith) y) : ℝ)
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp
      ((singularQuadOrderIso hα₀ hα₁).symm.continuous.comp continuous_projIcc)
  set y₀ := singularHalfPeriod α * (2 * x - 1)
  have hy₀ : y₀ ∈ Ioo (-singularHalfPeriod α) (singularHalfPeriod α) :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hψ_y₀ : ψ y₀ = t₀ := by
    dsimp [ψ, t₀, y₀]
    rw [singularParam1D_of_mem_range hα₀ hα₁, min_eq_right hx.2.le, max_eq_right hx.1.le]
  have hleft_inv : ∀ᶠ y in 𝓝 y₀, singularQuadMap α (ψ y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
    dsimp [ψ]
    rw [singularQuadMap_singularQuadOrderIso_symm, coe_projIcc,
      min_eq_right hy.2.le, max_eq_right hy.1.le]
  have hψ_deriv : HasStrictDerivAt ψ (singularQuadIntegrand α t₀)⁻¹ y₀ :=
    HasStrictDerivAt.of_local_left_inverse hψ_cont.continuousAt
      (by simpa only [hψ_y₀] using hasStrictDerivAt_singularQuadMap hα₀ hα₁ t₀)
      hq_pos.ne' hleft_inv
  let aff : ℝ → ℝ := fun z ↦ singularHalfPeriod α * (2 * z - 1)
  have haff : HasStrictDerivAt aff (2 * singularHalfPeriod α) x :=
    ((((hasStrictDerivAt_id x).const_mul 2).fun_sub
      (hasStrictDerivAt_const x (1 : ℝ))).const_mul (singularHalfPeriod α)).congr_deriv (by ring)
  have hcomp : HasStrictDerivAt (ψ ∘ aff)
      ((singularQuadIntegrand α t₀)⁻¹ * (2 * singularHalfPeriod α)) x :=
    hψ_deriv.comp x haff
  have heq : ψ ∘ aff =ᶠ[𝓝 x] singularParam1D α := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    dsimp [ψ, aff]
    rw [singularParam1D_of_mem_range hα₀ hα₁, min_eq_right hz.2.le, max_eq_right hz.1.le]
  exact (hcomp.congr_of_eventuallyEq heq).congr_deriv (by rw [div_eq_mul_inv, mul_comm])

/-- First derivative of `singularParam1D α` on `(0, 1)` for `0 < α < 1`, equal to
`2 * singularHalfPeriod α / singularQuadIntegrand α (singularParam1D α x)`. -/
theorem hasDerivAt_singularParam1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (singularParam1D α)
      (2 * singularHalfPeriod α / singularQuadIntegrand α (singularParam1D α x)) x :=
  (hasStrictDerivAt_singularParam1D hα₀ hα₁ hx).hasDerivAt

/-- Pointwise `C^∞` smoothness (`ContDiffAt ℝ (⊤ : ℕ∞)`) of `singularParam1D α` on `(0, 1)`. -/
theorem contDiffAt_singularParam1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (singularParam1D α) x := by
  have hdiff : DifferentiableOn ℝ (singularParam1D α) (Ioo (0 : ℝ) 1) :=
    fun z hz ↦ (hasDerivAt_singularParam1D hα₀ hα₁ hz).differentiableAt.differentiableWithinAt
  have hcd_n : ∀ m : ℕ, ContDiffOn ℝ m (singularParam1D α) (Ioo (0 : ℝ) 1) := by
    intro m
    induction m with
    | zero => exact contDiffOn_zero.mpr (continuous_singularParam1D α).continuousOn
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hdiff, fun hω ↦ by simp at hω, ContDiffOn.congr ?_ fun z hz ↦
        (hasDerivAt_singularParam1D hα₀ hα₁ hz).deriv⟩
      refine contDiffOn_const.div ?_
        (fun z hz ↦ (singularQuadIntegrand_pos α (singularParam1D_mem_Ioo hα₀ hα₁ hz)).ne')
      intro z hz
      exact ((contDiffAt_singularQuadIntegrand α (singularParam1D_mem_Ioo hα₀ hα₁ hz)).comp
        z (ih.contDiffAt (isOpen_Ioo.mem_nhds hz))).contDiffWithinAt
  exact (contDiffOn_infty.mpr hcd_n).contDiffAt (isOpen_Ioo.mem_nhds hx)

/-- Explicit depressed-cubic equation satisfied by `singularParam1D (1 / 2) x` on `[0, 1]`:
`3 * singularParam1D (1 / 2) x - (singularParam1D (1 / 2) x) ^ 3 = 4 * x - 2`. -/
theorem singularParam1D_half_cubic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    3 * singularParam1D (1 / 2) x - (singularParam1D (1 / 2) x) ^ 3 = 4 * x - 2 := by
  have hq := singularQuadMap_singularParam1D (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hx
  rw [singularQuadMap_half, singularHalfPeriod_half] at hq
  linarith

end InverseParameter

/-! ### 3. Exact One-Dimensional Classical Positive Solution -/

section ExactSolution1D

/-- Peak amplitude `((1 - α) / (8 * (singularHalfPeriod α) ^ 2)) ^ ((1 + α)⁻¹)` of the exact
one-dimensional singular Dirichlet solution at `x = 1 / 2`. -/
noncomputable def singularAmplitude1D (α : ℝ) : ℝ :=
  ((1 - α) / (8 * (singularHalfPeriod α) ^ 2)) ^ ((1 + α)⁻¹)

theorem singularAmplitude1D_def (α : ℝ) :
    singularAmplitude1D α = ((1 - α) / (8 * (singularHalfPeriod α) ^ 2)) ^ ((1 + α)⁻¹) := by
  rfl

/-- Strict positivity `0 < singularAmplitude1D α` for `0 < α < 1`. -/
theorem singularAmplitude1D_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < singularAmplitude1D α := by
  rw [singularAmplitude1D_def]
  have hK := singularHalfPeriod_pos hα₀ hα₁
  have h1 : 0 < 1 - α := sub_pos.mpr hα₁
  positivity

private lemma singularAmplitude1D_rpow_one_add {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (singularAmplitude1D α) ^ (1 + α) = (1 - α) / (8 * (singularHalfPeriod α) ^ 2) := by
  rw [singularAmplitude1D_def]
  have hK := singularHalfPeriod_pos hα₀ hα₁
  have hbase : 0 ≤ (1 - α) / (8 * (singularHalfPeriod α) ^ 2) := by
    have : 0 < 1 - α := sub_pos.mpr hα₁
    positivity
  rw [← Real.rpow_mul hbase, inv_mul_cancel₀ (by linarith), Real.rpow_one]

/-- Benchmark amplitude evaluation `singularAmplitude1D (1 / 2) = (9 / 64) ^ (2 / 3)`. -/
theorem singularAmplitude1D_half :
    singularAmplitude1D (1 / 2) = (9 / 64 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [singularAmplitude1D_def, singularHalfPeriod_half]; norm_num

/-- Exact positive classical solution
`u(x) = singularAmplitude1D α * (1 - (singularParam1D α x) ^ 2) ^ ((1 - α)⁻¹)`
of `-u''(x) = u(x)^{-α}` on `(0, 1)` with `u(0) = u(1) = 0`. -/
noncomputable def exactSingularSol1D (α x : ℝ) : ℝ :=
  singularAmplitude1D α * (1 - (singularParam1D α x) ^ 2) ^ ((1 - α)⁻¹)

theorem exactSingularSol1D_def (α x : ℝ) :
    exactSingularSol1D α x =
      singularAmplitude1D α * (1 - (singularParam1D α x) ^ 2) ^ ((1 - α)⁻¹) := by
  rfl

/-- Global continuity of `exactSingularSol1D α` on `ℝ` when `α < 1`. -/
theorem continuous_exactSingularSol1D {α : ℝ} (hα₁ : α < 1) :
    Continuous (exactSingularSol1D α) := by
  rw [show exactSingularSol1D α = fun x ↦
    singularAmplitude1D α * (1 - (singularParam1D α x) ^ 2) ^ ((1 - α)⁻¹) from
    funext (exactSingularSol1D_def α)]
  exact continuous_const.mul
    ((continuous_const.sub ((continuous_singularParam1D α).pow 2)).rpow_const fun _ ↦
      Or.inr (inv_nonneg.mpr (sub_pos.mpr hα₁).le))

/-- Continuity of `exactSingularSol1D α` on `[0, 1]` when `α < 1`. -/
theorem continuousOn_exactSingularSol1D {α : ℝ} (hα₁ : α < 1) :
    ContinuousOn (exactSingularSol1D α) (Icc (0 : ℝ) 1) :=
  (continuous_exactSingularSol1D hα₁).continuousOn

@[simp, grind =]
theorem exactSingularSol1D_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    exactSingularSol1D α 0 = 0 := by
  rw [exactSingularSol1D_def, singularParam1D_zero hα₀ hα₁, neg_one_sq, sub_self,
    Real.zero_rpow (inv_ne_zero (sub_pos.mpr hα₁).ne'), mul_zero]

@[simp, grind =]
theorem exactSingularSol1D_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    exactSingularSol1D α 1 = 0 := by
  rw [exactSingularSol1D_def, singularParam1D_one hα₀ hα₁, one_pow, sub_self,
    Real.zero_rpow (inv_ne_zero (sub_pos.mpr hα₁).ne'), mul_zero]

/-- Strict interior positivity `0 < exactSingularSol1D α x` for `x ∈ (0, 1)` and `0 < α < 1`. -/
theorem exactSingularSol1D_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < exactSingularSol1D α x := by
  rw [exactSingularSol1D_def]
  have ht := singularParam1D_mem_Ioo hα₀ hα₁ hx
  exact mul_pos (singularAmplitude1D_pos hα₀ hα₁)
    (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _)

/-- Reflection symmetry `exactSingularSol1D α (1 - x) = exactSingularSol1D α x`. -/
theorem exactSingularSol1D_one_sub (α x : ℝ) :
    exactSingularSol1D α (1 - x) = exactSingularSol1D α x := by
  rw [exactSingularSol1D_def, exactSingularSol1D_def, singularParam1D_one_sub, neg_sq]

/-- Midpoint evaluation `exactSingularSol1D α (1 / 2) = singularAmplitude1D α` for `0 < α < 1`. -/
theorem exactSingularSol1D_half_pt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    exactSingularSol1D α (1 / 2) = singularAmplitude1D α := by
  rw [exactSingularSol1D_def, singularParam1D_half_pt hα₀ hα₁]; norm_num

/-- Global upper bound `exactSingularSol1D α x ≤ singularAmplitude1D α` for `0 < α < 1`. -/
theorem exactSingularSol1D_le_amplitude {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x : ℝ) :
    exactSingularSol1D α x ≤ singularAmplitude1D α := by
  rw [exactSingularSol1D_def]
  have ht := singularParam1D_mem_Icc hα₀ hα₁ x
  exact mul_le_of_le_one_right (singularAmplitude1D_pos hα₀ hα₁).le
    (Real.rpow_le_one (by nlinarith [ht.1, ht.2])
      (by nlinarith [sq_nonneg (singularParam1D α x)]) (inv_nonneg.mpr (sub_pos.mpr hα₁).le))

/-- Exact first derivative of `exactSingularSol1D α` on `(0, 1)` for `0 < α < 1`:
the singular quadrature weight `(1 - t^2)^{α / (1 - α)}` cancels identically, leaving
`u'(x) = -(4 * singularHalfPeriod α / (1 - α)) * singularAmplitude1D α * singularParam1D α x`. -/
theorem hasDerivAt_exactSingularSol1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (exactSingularSol1D α)
      (-(4 * singularHalfPeriod α / (1 - α)) * singularAmplitude1D α * singularParam1D α x) x := by
  set t := singularParam1D α x
  have ht : t ∈ Ioo (-1 : ℝ) 1 := singularParam1D_mem_Ioo hα₀ hα₁ hx
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  have hd_quad : HasDerivAt (fun z ↦ 1 - (singularParam1D α z) ^ 2)
      (-(2 * t * (2 * singularHalfPeriod α / singularQuadIntegrand α t))) x := by
    have hpow : HasDerivAt (fun z ↦ (singularParam1D α z) ^ 2)
        (2 * t * (2 * singularHalfPeriod α / singularQuadIntegrand α t)) x := by
      have hp := (hasDerivAt_pow 2 t).comp x (hasDerivAt_singularParam1D hα₀ hα₁ hx)
      exact hp.congr_deriv (by dsimp [t]; ring)
    exact (hasDerivAt_const x (1 : ℝ)).sub hpow |>.congr_deriv (by ring)
  have hd_sol : HasDerivAt (exactSingularSol1D α)
      (singularAmplitude1D α *
        ((-(2 * t * (2 * singularHalfPeriod α / singularQuadIntegrand α t))) * ((1 - α)⁻¹) *
          (1 - t ^ 2) ^ ((1 - α)⁻¹ - 1))) x := by
    rw [show exactSingularSol1D α =
      fun z ↦ singularAmplitude1D α * (1 - (singularParam1D α z) ^ 2) ^ ((1 - α)⁻¹) from
      funext (exactSingularSol1D_def α)]
    exact (hd_quad.rpow_const (Or.inl h1t.ne')).const_mul (singularAmplitude1D α)
  refine hd_sol.congr_deriv ?_
  have hq_eq : (1 - t ^ 2) ^ ((1 - α)⁻¹ - 1) = singularQuadIntegrand α t := by
    rw [show (1 - α)⁻¹ - 1 = α / (1 - α) by field_simp [h1α]; ring, singularQuadIntegrand_def]
  have hq_ne : singularQuadIntegrand α t ≠ 0 := (singularQuadIntegrand_pos α ht).ne'
  rw [hq_eq]; field_simp [h1α, hq_ne]; ring

/-- Closed-form first derivative `deriv (exactSingularSol1D α) x` on `(0, 1)`. -/
theorem deriv_exactSingularSol1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (exactSingularSol1D α) x =
      -(4 * singularHalfPeriod α / (1 - α)) * singularAmplitude1D α * singularParam1D α x :=
  (hasDerivAt_exactSingularSol1D hα₀ hα₁ hx).deriv

/-- Pointwise `C^2` (in fact `C^∞`) interior regularity of `exactSingularSol1D α` on `(0, 1)`. -/
theorem contDiffAt_exactSingularSol1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (exactSingularSol1D α) x := by
  have hcd_top : ContDiffOn ℝ (⊤ : ℕ∞) (exactSingularSol1D α) (Ioo (0 : ℝ) 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun z hz ↦
      (hasDerivAt_exactSingularSol1D hα₀ hα₁ hz).differentiableAt.differentiableWithinAt, ?_⟩
    refine ContDiffOn.congr ?_ (fun z hz ↦ deriv_exactSingularSol1D hα₀ hα₁ hz)
    exact contDiffOn_const.mul
      (fun z hz ↦ (contDiffAt_singularParam1D hα₀ hα₁ hz).contDiffWithinAt)
  exact (hcd_top.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hx)

/-- Finite Dirichlet energy: `(deriv (exactSingularSol1D α))^2` is integrable on `(0, 1)` for
every `0 < α < 1` (indeed bounded up to the boundary despite the singular second derivative). -/
theorem integrableOn_sq_deriv_exactSingularSol1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (fun x ↦ (deriv (exactSingularSol1D α) x) ^ 2) (Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun x ↦
    (-(4 * singularHalfPeriod α / (1 - α)) * singularAmplitude1D α * singularParam1D α x) ^ 2
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) :=
    (((continuous_const.mul (continuous_singularParam1D α)).pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact hg_int.congr_fun (fun _ hx ↦ by dsimp [g]; rw [deriv_exactSingularSol1D hα₀ hα₁ hx])
    measurableSet_Ioo

/-- Second derivative of `exactSingularSol1D α` on `(0, 1)` and exact satisfaction of the weakly
singular differential equation `-u''(x) = u(x)^{-α}`. -/
theorem neg_deriv_deriv_exactSingularSol1D {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    -deriv (deriv (exactSingularSol1D α)) x = singularSource α (exactSingularSol1D α x) := by
  set t := singularParam1D α x
  have ht : t ∈ Ioo (-1 : ℝ) 1 := singularParam1D_mem_Ioo hα₀ hα₁ hx
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  have hA_pos : 0 < singularAmplitude1D α := singularAmplitude1D_pos hα₀ hα₁
  have hK_pos : 0 < singularHalfPeriod α := singularHalfPeriod_pos hα₀ hα₁
  have hev : deriv (exactSingularSol1D α) =ᶠ[𝓝 x] fun z ↦
      (-(4 * singularHalfPeriod α / (1 - α)) * singularAmplitude1D α) * singularParam1D α z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact deriv_exactSingularSol1D hα₀ hα₁ hz
  rw [(((hasDerivAt_singularParam1D hα₀ hα₁ hx).const_mul _).congr_of_eventuallyEq hev).deriv]
  have hA_inv : (8 * (singularHalfPeriod α) ^ 2 / (1 - α)) * singularAmplitude1D α =
      ((singularAmplitude1D α) ^ α)⁻¹ := by
    have h2 : singularAmplitude1D α * (singularAmplitude1D α) ^ α =
        (1 - α) / (8 * (singularHalfPeriod α) ^ 2) := by
      have hr := Real.rpow_add hA_pos 1 α
      rw [Real.rpow_one] at hr
      exact hr.symm.trans (singularAmplitude1D_rpow_one_add hα₀ hα₁)
    have hAα_ne : (singularAmplitude1D α) ^ α ≠ 0 := (Real.rpow_pos_of_pos hA_pos α).ne'
    field_simp [h1α, hK_pos.ne', hAα_ne] at h2 ⊢; linarith
  have hsrc : singularSource α (exactSingularSol1D α x) =
      ((singularAmplitude1D α) ^ α)⁻¹ * (singularQuadIntegrand α t)⁻¹ := by
    rw [singularSource_def, exactSingularSol1D_def,
      Real.mul_rpow hA_pos.le (Real.rpow_nonneg h1t.le _),
      ← Real.rpow_mul h1t.le, inv_mul_eq_div, ← singularQuadIntegrand_def α t, mul_inv]
  have hq_ne : singularQuadIntegrand α t ≠ 0 := (singularQuadIntegrand_pos α ht).ne'
  calc
    -(-(4 * singularHalfPeriod α / (1 - α)) * singularAmplitude1D α *
        (2 * singularHalfPeriod α / singularQuadIntegrand α t))
      = ((8 * (singularHalfPeriod α) ^ 2 / (1 - α)) * singularAmplitude1D α) *
          (singularQuadIntegrand α t)⁻¹ := by field_simp [h1α, hq_ne]; ring
    _ = ((singularAmplitude1D α) ^ α)⁻¹ * (singularQuadIntegrand α t)⁻¹ := by rw [hA_inv]
    _ = singularSource α (exactSingularSol1D α x) := hsrc.symm

/-- Boundary blow-up of the nonlinear source `u(x)^{-α} → +∞` as `x → 0⁺` for `0 < α < 1`. -/
theorem tendsto_singularSource_exactSingularSol1D_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun x ↦ singularSource α (exactSingularSol1D α x)) (𝓝[>] 0) atTop := by
  refine (tendsto_singularSource_nhdsGT_zero hα₀).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have ht0 := ((continuous_exactSingularSol1D hα₁).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [exactSingularSol1D_zero hα₀ hα₁] at ht0
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact exactSingularSol1D_pos hα₀ hα₁ hx

/-- Boundary blow-up of the nonlinear source `u(x)^{-α} → +∞` as `x → 1⁻` for `0 < α < 1`. -/
theorem tendsto_singularSource_exactSingularSol1D_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun x ↦ singularSource α (exactSingularSol1D α x)) (𝓝[<] 1) atTop := by
  refine (tendsto_singularSource_nhdsGT_zero hα₀).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have ht1 := ((continuous_exactSingularSol1D hα₁).continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rwa [exactSingularSol1D_one hα₀ hα₁] at ht1
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact exactSingularSol1D_pos hα₀ hα₁ hx

/-- Explicit closed-form formula at the benchmark exponent `α = 1 / 2`:
`exactSingularSol1D (1 / 2) x = (9 / 64) ^ (2 / 3) * (1 - (singularParam1D (1 / 2) x) ^ 2) ^ 2`,
where `singularParam1D (1 / 2) x` solves `3 t - t^3 = 4 x - 2`. -/
theorem exactSingularSol1D_half (x : ℝ) :
    exactSingularSol1D (1 / 2) x =
      (9 / 64 : ℝ) ^ (2 / 3 : ℝ) * (1 - (singularParam1D (1 / 2) x) ^ 2) ^ 2 := by
  rw [exactSingularSol1D_def, singularAmplitude1D_half,
    show ((1 : ℝ) - 1 / 2)⁻¹ = (2 : ℝ) by norm_num, Real.rpow_two]

end ExactSolution1D

/-! ### 4. Euclidean Lift, Uniqueness, and Variational Criticality -/

section EuclideanAndVariational

/-- Euclidean lift of `exactSingularSol1D α` to `EuclideanSpace ℝ (Fin 1)` via `euclid1D.symm`. -/
noncomputable def exactSingularSolEuclid1D (α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  exactSingularSol1D α (euclid1D.symm x)

theorem exactSingularSolEuclid1D_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    exactSingularSolEuclid1D α x = exactSingularSol1D α (euclid1D.symm x) := by
  rfl

@[simp, grind =]
theorem exactSingularSolEuclid1D_euclid1D (α x : ℝ) :
    exactSingularSolEuclid1D α (euclid1D x) = exactSingularSol1D α x := by
  rw [exactSingularSolEuclid1D_def, LinearIsometryEquiv.symm_apply_apply]

private lemma isClassicalSingularDirichletSol_comp_euclid1D_symm {α : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1))
    (hu_cd : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hu_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu_ode : ∀ x ∈ Ioo (0 : ℝ) 1, -deriv (deriv u) x = singularSource α (u x)) :
    IsClassicalSingularDirichletSol (euclid1D '' Ioo (0 : ℝ) 1) α (u ∘ euclid1D.symm) := by
  rw [isClassicalSingularDirichletSol_iff]
  have hcl : closure (euclid1D '' Ioo (0 : ℝ) 1) = euclid1D '' Icc (0 : ℝ) 1 := by
    have h1 := (euclid1D.toHomeomorph.image_closure (Ioo (0 : ℝ) 1)).symm
    rwa [closure_Ioo zero_ne_one] at h1
  have hfr : frontier (euclid1D '' Ioo (0 : ℝ) 1) = euclid1D '' frontier (Ioo (0 : ℝ) 1) :=
    (euclid1D.toHomeomorph.image_frontier (Ioo (0 : ℝ) 1)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl]
    refine hu_cont.comp euclid1D.symm.continuous.continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  · rintro _ ⟨x, hx, rfl⟩
    have hcd_x : ContDiffAt ℝ 2 u (euclid1D.symm (euclid1D x)) := by
      rw [LinearIsometryEquiv.symm_apply_apply]; exact hu_cd x hx
    exact hcd_x.comp (euclid1D x) euclid1D.symm.contDiff.contDiffAt
  · rintro _ ⟨x, hx, rfl⟩; simpa using hu_pos x hx
  · rw [hfr, frontier_Ioo_zero_one]
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · simpa using hu0
    · simpa using hu1
  · rintro _ ⟨x, hx, rfl⟩
    have hlap := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right euclid1D.symm u)
      (euclid1D x)
    simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
      laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_zero] at hlap ⊢
    rw [hlap, hu_ode x hx]

/-- **Intended-domain classical PDE inhabitation (`d = 1`, `0 < α < 1`).**
For every `0 < α < 1`, `exactSingularSolEuclid1D α` is a classical positive solution of the
unforced singular elliptic Dirichlet problem `IsClassicalSingularDirichletSol` on
`euclid1D '' Ioo 0 1`. -/
theorem isClassicalSingularDirichletSol_exactSingularSolEuclid1D {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsClassicalSingularDirichletSol (euclid1D '' Ioo (0 : ℝ) 1) α
      (exactSingularSolEuclid1D α) := by
  rw [show exactSingularSolEuclid1D α = exactSingularSol1D α ∘ euclid1D.symm from
    funext (exactSingularSolEuclid1D_def α)]
  exact isClassicalSingularDirichletSol_comp_euclid1D_symm
    (continuousOn_exactSingularSol1D hα₁)
    (fun _ hx ↦ contDiffAt_exactSingularSol1D hα₀ hα₁ hx)
    (fun _ hx ↦ exactSingularSol1D_pos hα₀ hα₁ hx)
    (exactSingularSol1D_zero hα₀ hα₁)
    (exactSingularSol1D_one hα₀ hα₁)
    (fun _ hx ↦ neg_deriv_deriv_exactSingularSol1D hα₀ hα₁ hx)

/-- **Uniqueness on `[0, 1]` for the one-dimensional classical singular Dirichlet problem.**
For `0 < α < 1`, every classical positive solution `u ∈ C([0, 1]) ∩ C^2((0, 1))` of
`-u''(x) = u(x)^{-α}` on `(0, 1)` with `u(0) = u(1) = 0` coincides on `[0, 1]` with
`exactSingularSol1D α`. -/
theorem eqOn_Icc_exactSingularSol1D_of_classical {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1))
    (hu_cd : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hu_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu_ode : ∀ x ∈ Ioo (0 : ℝ) 1, -deriv (deriv u) x = singularSource α (u x)) :
    EqOn u (exactSingularSol1D α) (Icc (0 : ℝ) 1) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := euclid1D '' Ioo (0 : ℝ) 1
  have hopen : IsOpen Ω := euclid1D.toHomeomorph.isOpenMap _ isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := euclid1D.lipschitzWith.isBounded_image (isBounded_Ioo 0 1)
  have hu_sol : IsClassicalSingularDirichletSol Ω α (u ∘ euclid1D.symm) :=
    isClassicalSingularDirichletSol_comp_euclid1D_symm hu_cont hu_cd hu_pos hu0 hu1 hu_ode
  have hex_sol : IsClassicalSingularDirichletSol Ω α (exactSingularSolEuclid1D α) :=
    isClassicalSingularDirichletSol_exactSingularSolEuclid1D hα₀ hα₁
  have heq_cl := eqOn_closure_of_isClassicalSingularDirichletSol hopen hbdd hα₀ hu_sol hex_sol
  have hcl : closure Ω = euclid1D '' Icc (0 : ℝ) 1 := by
    have h1 := (euclid1D.toHomeomorph.image_closure (Ioo (0 : ℝ) 1)).symm
    rwa [closure_Ioo zero_ne_one] at h1
  intro x hx
  have hmem : euclid1D x ∈ closure Ω := by rw [hcl]; exact ⟨x, hx, rfl⟩
  simpa [Function.comp_apply, exactSingularSolEuclid1D_euclid1D] using heq_cl hmem

/-- **Existence and uniqueness on `[0, 1]` for the one-dimensional weakly singular elliptic BVP.**
For every `0 < α < 1`, `exactSingularSol1D α` solves the homogeneous singular Dirichlet problem on
`(0, 1)` and any classical positive solution agrees with `exactSingularSol1D α` throughout
`[0, 1]`. -/
theorem exists_unique_classical_singular_1d {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc (0 : ℝ) 1) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, -deriv (deriv u) x = singularSource α (u x)) ∧
      ∀ w : ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w x) → (∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x) →
        w 0 = 0 → w 1 = 0 →
        (∀ x ∈ Ioo (0 : ℝ) 1, -deriv (deriv w) x = singularSource α (w x)) →
        EqOn w u (Icc (0 : ℝ) 1) :=
  ⟨exactSingularSol1D α, continuousOn_exactSingularSol1D hα₁,
    fun _ hx ↦ contDiffAt_exactSingularSol1D hα₀ hα₁ hx,
    fun _ hx ↦ exactSingularSol1D_pos hα₀ hα₁ hx, exactSingularSol1D_zero hα₀ hα₁,
    exactSingularSol1D_one hα₀ hα₁, fun _ hx ↦ neg_deriv_deriv_exactSingularSol1D hα₀ hα₁ hx,
    fun _ hw_cont hw_cd hw_pos hw0 hw1 hw_ode ↦
      eqOn_Icc_exactSingularSol1D_of_classical hα₀ hα₁ hw_cont hw_cd hw_pos hw0 hw1 hw_ode⟩

private lemma norm_gradient_exactSingularSolEuclid1D (α x : ℝ) :
    ‖∇ (exactSingularSolEuclid1D α) (euclid1D x)‖ = |deriv (exactSingularSol1D α) x| := by
  let e := euclid1D.symm.toContinuousLinearEquiv
  have heq : exactSingularSolEuclid1D α =
      exactSingularSol1D α ∘ (e : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    funext (exactSingularSolEuclid1D_def α)
  rw [gradient, LinearIsometryEquiv.norm_map, heq, e.comp_right_fderiv,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    show e (euclid1D x) = x from LinearIsometryEquiv.symm_apply_apply euclid1D x,
    ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]

/-- Finite Euclidean Dirichlet energy `∫_{Ω} ‖∇ u‖^2 < ∞` for `exactSingularSolEuclid1D α` on
`euclid1D '' Ioo 0 1` when `0 < α < 1`. -/
theorem integrableOn_norm_gradient_sq_exactSingularSolEuclid1D {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (fun y ↦ ‖∇ (exactSingularSolEuclid1D α) y‖ ^ 2)
      (euclid1D '' Ioo (0 : ℝ) 1) := by
  rw [euclid1D.measurePreserving.integrableOn_image
    euclid1D.toHomeomorph.measurableEmbedding]
  refine (integrableOn_sq_deriv_exactSingularSol1D hα₀ hα₁).congr_fun (fun x _ ↦ ?_)
    measurableSet_Ioo
  dsimp only [Function.comp_apply]
  rw [norm_gradient_exactSingularSolEuclid1D, sq_abs]

/-- **One-dimensional Euler--Lagrange Gâteaux derivative of `singularEnergy1D` at
`exactSingularSol1D α`.**
For every `0 < α < 1` and every compactly supported `C^1` variation `v` with
`tsupport v ⊆ (0, 1)`, `singularEnergy1D α (exactSingularSol1D α + ε • v)` is differentiable at
`ε = 0` with zero derivative. -/
theorem hasDerivAt_singularEnergy1D_exactSingularSol1D_eq_eulerLagrange {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvsupp : tsupport v ⊆ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ exactSingularSol1D α x + ε * v x)) 0 0 := by
  have hd := hasDerivAt_singularEnergy1D_eq_eulerLagrange_of_contDiffOn hα₁
    (continuousOn_exactSingularSol1D hα₁)
    (fun _ hx ↦ contDiffAt_exactSingularSol1D hα₀ hα₁ hx)
    (integrableOn_sq_deriv_exactSingularSol1D hα₀ hα₁)
    (fun _ hx ↦ exactSingularSol1D_pos hα₀ hα₁ hx) hv hvc hvsupp
  refine hd.congr_deriv ?_
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    simp [neg_deriv_deriv_exactSingularSol1D hα₀ hα₁ hx]

/-- **One-dimensional variational Euler--Lagrange criticality of `exactSingularSol1D α`.**
For every `0 < α < 1` and every smooth compactly supported interior test function
`v ∈ C_c^∞((0, 1))`, the Gâteaux first variation of `singularEnergy1D α` at
`exactSingularSol1D α` vanishes. -/
theorem deriv_singularEnergy1D_exactSingularSol1D_eq_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ Ioo (0 : ℝ) 1) :
    deriv (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ exactSingularSol1D α x + ε * v x)) 0 = 0 :=
  (neg_deriv_deriv_eq_singularSource_iff_deriv_singularEnergy1D_of_contDiffOn hα₁
    (continuousOn_exactSingularSol1D hα₁)
    (fun _ hx ↦ contDiffAt_exactSingularSol1D hα₀ hα₁ hx)
    (integrableOn_sq_deriv_exactSingularSol1D hα₀ hα₁)
    (fun _ hx ↦ exactSingularSol1D_pos hα₀ hα₁ hx)).mp
    (fun _ hx ↦ neg_deriv_deriv_exactSingularSol1D hα₀ hα₁ hx) v hv hvc hvsupp

/-- **Euclidean Euler--Lagrange Gâteaux derivative of `singularEnergy` at
`exactSingularSolEuclid1D α`.**
For every `0 < α < 1` and every smooth compactly supported interior test function
`v ∈ C_c^∞(euclid1D '' (0, 1))`, `singularEnergy (euclid1D '' (0, 1)) α` has Gâteaux derivative
`0` at `exactSingularSolEuclid1D α` along `v`. -/
theorem hasDerivAt_singularEnergy_exactSingularSolEuclid1D_eq_eulerLagrange {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {v : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ euclid1D '' Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy (euclid1D '' Ioo (0 : ℝ) 1) α
      (fun x ↦ exactSingularSolEuclid1D α x + ε * v x)) 0 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := euclid1D '' Ioo (0 : ℝ) 1
  have hopen : IsOpen Ω := euclid1D.toHomeomorph.isOpenMap _ isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := euclid1D.lipschitzWith.isBounded_image (isBounded_Ioo 0 1)
  have hsol := isClassicalSingularDirichletSol_iff.mp
    (isClassicalSingularDirichletSol_exactSingularSolEuclid1D hα₀ hα₁)
  have hd := hasDerivAt_singularEnergy_eq_eulerLagrange_of_contDiffOn hopen hbdd hα₁
    hsol.1 hsol.2.1 (integrableOn_norm_gradient_sq_exactSingularSolEuclid1D hα₀ hα₁)
    hsol.2.2.1 hv hvc hvsupp
  refine hd.congr_deriv ?_
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hsol.2.2.2.2 x hx]

/-- **Euclidean variational Euler--Lagrange criticality of `exactSingularSolEuclid1D α`.**
For every `0 < α < 1` and every smooth compactly supported interior test function
`v ∈ C_c^∞(euclid1D '' (0, 1))`, the Gâteaux first variation of `singularEnergy` at
`exactSingularSolEuclid1D α` vanishes. -/
theorem deriv_singularEnergy_exactSingularSolEuclid1D_eq_zero {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {v : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ euclid1D '' Ioo (0 : ℝ) 1) :
    deriv (fun ε : ℝ ↦ singularEnergy (euclid1D '' Ioo (0 : ℝ) 1) α
      (fun x ↦ exactSingularSolEuclid1D α x + ε * v x)) 0 = 0 :=
  (hasDerivAt_singularEnergy_exactSingularSolEuclid1D_eq_eulerLagrange hα₀ hα₁ hv hvc hvsupp).deriv

end EuclideanAndVariational

end Papers.arxiv_2609_19335
