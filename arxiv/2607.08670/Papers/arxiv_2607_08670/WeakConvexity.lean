/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.ExtendedCovariance
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Weak Convexity and Moreau–Yosida Proximal Calculus

Formalization of the weak convexity and proximal calculus preliminaries from Section 2 of Gonzalo
Contador, Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for stochastic proximal and
projection estimators via radial dominance* (`arXiv:2607.08670`,
`Rate.tex`).

## Main declarations

- `Papers.«arxiv-2607.08670».IsWeakConvexEReal`, `isWeakConvexEReal_def`,
  `isWeakConvexEReal_iff`, `isWeakConvexEReal_zero_iff`,
  `isWeakConvexEReal_iff_convex_epigraph_add`, `isWeakConvexEReal_coe_iff`,
  `IsWeakConvexEReal.mono`.
- `Papers.«arxiv-2607.08670».proxEnergy`, `proxEnergy_def`, `proxEnergy_apply`,
  `proxEnergy_ne_bot`, `lowerSemicontinuous_proxEnergy`, `isProperPotential_proxEnergy`,
  `IsWeakConvexEReal.isStronglyConvexWith_proxEnergy`.
- `Papers.«arxiv-2607.08670».weakProxShiftH`, `weakProxShiftH_def`, `weakProxShiftH_apply`,
  `proxEnergy_eq_weakProxShift`.
- `Papers.«arxiv-2607.08670».existsUnique_mem_moreauYosidaResolvent_of_weakConvex`,
  `proximalOp_mem_moreauYosidaResolvent_of_weakConvex`,
  `moreauYosidaResolvent_eq_singleton_proximalOp_of_weakConvex`,
  `moreauYosida_eq_apply_proximalOp_add_of_weakConvex`,
  `toReal_moreauYosida_eq_of_weakConvex`, `lipschitzWith_proximalOp_of_weakConvex`,
  `norm_proximalOp_sub_le_of_weakConvex`,
  `hasGradientAt_toReal_moreauYosida_of_weakConvex`,
  `contDiff_toReal_moreauYosida_of_weakConvex`,
  `proximalOp_charIndicator_eq_nearestPointProj`,
  `neg_half_norm_sq_isWeakConvexEReal_one`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`, `\label{preliminaries}`,
lines 269–293):

- Weakly convex functions, Moreau envelopes, and proximal mappings:
  `Papers.«arxiv-2607.08670».IsWeakConvexEReal`, `Papers.«arxiv-2607.08670».proxEnergy`,
  `Papers.«arxiv-2607.08670».weakProxShiftH`,
  `Papers.«arxiv-2607.08670».proxEnergy_eq_weakProxShift`,
  `Papers.«arxiv-2607.08670».existsUnique_mem_moreauYosidaResolvent_of_weakConvex`,
  `Papers.«arxiv-2607.08670».moreauYosida_eq_apply_proximalOp_add_of_weakConvex`,
  `Papers.«arxiv-2607.08670».hasGradientAt_toReal_moreauYosida_of_weakConvex`,
  `Papers.«arxiv-2607.08670».contDiff_toReal_moreauYosida_of_weakConvex`,
  `Papers.«arxiv-2607.08670».proximalOp_charIndicator_eq_nearestPointProj`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Extended-real weak convexity and proximal energy -/

section WeakConvexity

/-- An extended-real function `f : E → EReal` on a real inner product space is `ρ`-weakly convex
if it is `(-ρ)`-strongly convex in the sense of `VariationalAnalysis.IsStronglyConvexWith`, i.e.
`x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` has convex real epigraph. -/
@[expose] def IsWeakConvexEReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (f : E → EReal) : Prop :=
  VariationalAnalysis.IsStronglyConvexWith (-ρ) f

/-- Definitional unfolding of `IsWeakConvexEReal`. -/
theorem isWeakConvexEReal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (f : E → EReal) :
    IsWeakConvexEReal ρ f = VariationalAnalysis.IsStronglyConvexWith (-ρ) f :=
  rfl

/-- Characterization of `IsWeakConvexEReal` via `VariationalAnalysis.IsStronglyConvexWith (-ρ) f`.
-/
@[simp, grind =]
theorem isWeakConvexEReal_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (f : E → EReal) :
    IsWeakConvexEReal ρ f ↔ VariationalAnalysis.IsStronglyConvexWith (-ρ) f :=
  Iff.rfl

/-- At `ρ = 0`, `IsWeakConvexEReal 0 f` is convexity of the real epigraph of `f`. -/
theorem isWeakConvexEReal_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) :
    IsWeakConvexEReal 0 f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  simp [isWeakConvexEReal_iff]

private lemma sub_neg_half_norm_sq_eq_add {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : E → EReal) (x : E) :
    f x - (((-ρ) / 2 * ‖x‖ ^ 2 : ℝ) : EReal) = f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  ring

/-- Epigraph characterization of `IsWeakConvexEReal ρ f`: convexity of the real epigraph of
`x ↦ f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)`. -/
theorem isWeakConvexEReal_iff_convex_epigraph_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : ℝ) (f : E → EReal) :
    IsWeakConvexEReal ρ f ↔
      Convex ℝ {p : E × ℝ | f p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rw [isWeakConvexEReal_iff, VariationalAnalysis.isStronglyConvexWith_iff]
  simp_rw [sub_neg_half_norm_sq_eq_add]

/-- On a real inner product space, a coerced real function `fun x ↦ (f x : EReal)` is `ρ`-weakly
convex iff `fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2` is convex on `Set.univ`. -/
theorem isWeakConvexEReal_coe_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (f : E → ℝ) :
    IsWeakConvexEReal ρ (fun x ↦ (f x : EReal)) ↔
      ConvexOn ℝ Set.univ (fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2) := by
  rw [isWeakConvexEReal_iff_convex_epigraph_add, convexOn_iff_convex_epigraph]
  have heq :
      {p : E × ℝ | (f p.1 : EReal) + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ (Set.univ : Set E) ∧ f p.1 + ρ / 2 * ‖p.1‖ ^ 2 ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [heq]

/-- Monotonicity of `IsWeakConvexEReal` in the weak-convexity parameter `ρ`: if `ρ₁ ≤ ρ₂` and `f`
is `ρ₁`-weakly convex, then `f` is `ρ₂`-weakly convex. -/
theorem IsWeakConvexEReal.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ₁ ρ₂ : ℝ} {f : E → EReal} (h : ρ₁ ≤ ρ₂) (hf : IsWeakConvexEReal ρ₁ f) :
    IsWeakConvexEReal ρ₂ f :=
  VariationalAnalysis.IsStronglyConvexWith.mono (neg_le_neg h) hf

/-- The proximal energy `y ↦ f y + ‖x - y‖ ^ 2 / (2 * lam)` centered at `x` with parameter
`lam`. -/
@[expose] noncomputable def proxEnergy {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) (lam : ℝ) (x y : E) : EReal :=
  f y + ((‖x - y‖ ^ 2 / (2 * lam) : ℝ) : EReal)

/-- Definitional unfolding of `proxEnergy`. -/
theorem proxEnergy_def {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) (lam : ℝ) (x : E) :
    proxEnergy f lam x = fun y ↦ f y + ((‖x - y‖ ^ 2 / (2 * lam) : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `proxEnergy`. -/
@[simp, grind =]
theorem proxEnergy_apply {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) (lam : ℝ) (x y : E) :
    proxEnergy f lam x y = f y + ((‖x - y‖ ^ 2 / (2 * lam) : ℝ) : EReal) :=
  rfl

/-- The proximal energy never equals `⊥` at any point where `f y ≠ ⊥`. -/
theorem proxEnergy_ne_bot {E : Type*} [NormedAddCommGroup E] {f : E → EReal} {y : E}
    (hf : f y ≠ ⊥) (lam : ℝ) (x : E) : proxEnergy f lam x y ≠ ⊥ := by
  rw [proxEnergy_apply]
  simp [hf]

/-- Helper for adding a real-valued continuous perturbation to a lower semicontinuous `EReal`
potential while preserving lower semicontinuity. -/
theorem lowerSemicontinuous_add_continuous_coe {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {g : E → ℝ} (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun y ↦ f y + (g y : EReal)) := by
  intro x b hb
  induction b using EReal.rec with
  | bot =>
    have hx_nbot : ⊥ < f x := by
      rcases eq_or_ne (f x) ⊥ with hbot | hbot
      · exfalso; simp [hbot] at hb
      · exact bot_lt_iff_ne_bot.mpr hbot
    filter_upwards [hf x ⊥ hx_nbot] with y hy
    have hy_nbot : f y ≠ ⊥ := bot_lt_iff_ne_bot.mp hy
    rcases eq_or_ne (f y) ⊤ with htop | htop
    · rw [htop, EReal.top_add_coe]; exact bot_lt_top
    · lift f y to ℝ using ⟨htop, hy_nbot⟩ with r
      rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
  | coe r =>
    have hx_nbot : f x ≠ ⊥ := fun hbot ↦ by simp [hbot] at hb
    have hlt_rg : ((r - g x : ℝ) : EReal) < f x := by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      · lift f x to ℝ using ⟨htop, hx_nbot⟩ with v
        rw [← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hb
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    set s : ℝ := if f x = ⊤ then r - g x + 1 else (r - g x + (f x).toReal) / 2
    have hlt_s : r - g x < s := by
      by_cases htop : f x = ⊤
      · simp [s, htop]
      · simp only [s, htop, ↓reduceIte]
        have hlt_v : r - g x < (f x).toReal := by
          rw [← EReal.coe_toReal htop hx_nbot] at hlt_rg
          exact EReal.coe_lt_coe_iff.mp hlt_rg
        linarith
    have hs_lt : (s : EReal) < f x := by
      by_cases htop : f x = ⊤
      · rw [htop]; exact EReal.coe_lt_top _
      · simp only [s, htop, ↓reduceIte]
        have hlt_v : r - g x < (f x).toReal := by
          rw [← EReal.coe_toReal htop hx_nbot] at hlt_rg
          exact EReal.coe_lt_coe_iff.mp hlt_rg
        conv_rhs => rw [← EReal.coe_toReal htop hx_nbot]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    set ε : ℝ := s - (r - g x)
    have hε : 0 < ε := sub_pos.mpr hlt_s
    have hg_nhds : ∀ᶠ y in 𝓝 x, |g y - g x| < ε :=
      Metric.tendsto_nhds.mp hg.continuousAt.tendsto ε hε
    filter_upwards [hf x (s : EReal) hs_lt, hg_nhds] with y hy hgy
    have hy_nbot : f y ≠ ⊥ := bot_lt_iff_ne_bot.mp ((EReal.bot_lt_coe s).trans hy)
    rcases eq_or_ne (f y) ⊤ with htop | htop
    · rw [htop, EReal.top_add_coe]; exact EReal.coe_lt_top _
    · lift f y to ℝ using ⟨htop, hy_nbot⟩ with v
      have hsv : s < v := EReal.coe_lt_coe_iff.mp hy
      have hgy_gt : g x - ε < g y := by linarith [(abs_lt.mp hgy).1]
      rw [← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff]
      dsimp only [ε] at hgy_gt
      linarith
  | top => exact absurd hb not_top_lt

/-- Adding the quadratic proximal penalty preserves lower semicontinuity. -/
theorem lowerSemicontinuous_proxEnergy {E : Type*} [NormedAddCommGroup E] {f : E → EReal}
    (hf : LowerSemicontinuous f) (lam : ℝ) (x : E) :
    LowerSemicontinuous (proxEnergy f lam x) := by
  rw [proxEnergy_def]
  exact lowerSemicontinuous_add_continuous_coe hf
    ((((continuous_const.sub continuous_id).norm.pow 2)).div_const (2 * lam))

/-- Adding the quadratic proximal penalty preserves properness. -/
theorem isProperPotential_proxEnergy {E : Type*} [NormedAddCommGroup E] {f : E → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) (lam : ℝ) (x : E) :
    VariationalAnalysis.IsProperPotential (proxEnergy f lam x) := by
  refine ⟨fun y ↦ proxEnergy_ne_bot (hf.ne_bot y) lam x, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  exact ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩

/-- If `f` is `ρ`-weakly convex and `0 < lam`, then `proxEnergy f lam x` is
`(lam⁻¹ - ρ)`-strongly convex. -/
theorem IsWeakConvexEReal.isStronglyConvexWith_proxEnergy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} {f : E → EReal} (hf : IsWeakConvexEReal ρ f)
    {lam : ℝ} (hlam : 0 < lam) (x : E) :
    VariationalAnalysis.IsStronglyConvexWith (lam⁻¹ - ρ) (proxEnergy f lam x) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  rw [isWeakConvexEReal_iff_convex_epigraph_add] at hf
  have hrew : ∀ (y : E) (r : ℝ),
      (proxEnergy f lam x y - (((lam⁻¹ - ρ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)) ↔
        ((f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) +
          ((innerₗ E y (-lam⁻¹ • x) + ‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤ (r : EReal)) := by
    intro y r
    have hquad : ‖x - y‖ ^ 2 / (2 * lam) - (lam⁻¹ - ρ) / 2 * ‖y‖ ^ 2 =
        ρ / 2 * ‖y‖ ^ 2 + (innerₗ E y (-lam⁻¹ • x) + ‖x‖ ^ 2 / (2 * lam)) := by
      rw [innerₗ_apply_apply, norm_sub_sq_real x y, real_inner_smul_right,
        real_inner_comm y x]
      field_simp [hlam.ne']
      ring
    have heq : proxEnergy f lam x y - (((lam⁻¹ - ρ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) =
        (f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) +
          ((innerₗ E y (-lam⁻¹ • x) + ‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
      rw [proxEnergy_apply, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
        ← sub_eq_add_neg, hquad, EReal.coe_add, add_assoc]
    rw [heq]
  convert (TauCeti.convex_epigraph_add_affine_iff (innerₗ E) (-lam⁻¹ • x)
    (‖x‖ ^ 2 / (2 * lam)) (f := fun y ↦ f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))).mpr hf using 1
  ext ⟨y, r⟩
  exact hrew y r

/-- The quadratic convexification shift `y ↦ f y + (ρ / 2) * ‖y‖ ^ 2` of a `ρ`-weakly convex
function `f`. -/
@[expose] noncomputable def weakProxShiftH {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : E → EReal) (y : E) : EReal :=
  f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `weakProxShiftH`. -/
theorem weakProxShiftH_def {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) (f : E → EReal) :
    weakProxShiftH ρ f = fun y ↦ f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `weakProxShiftH`. -/
@[simp, grind =]
theorem weakProxShiftH_apply {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : E → EReal) (y : E) :
    weakProxShiftH ρ f y = f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) :=
  rfl

private lemma isProperPotential_weakProxShiftH {E : Type*} [NormedAddCommGroup E]
    {ρ : ℝ} {f : E → EReal} (hf : VariationalAnalysis.IsProperPotential f) :
    VariationalAnalysis.IsProperPotential (weakProxShiftH ρ f) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [weakProxShiftH_apply]
    simp only [ne_eq, EReal.add_eq_bot_iff, hf.ne_bot y, EReal.coe_ne_bot, or_self,
      not_false_eq_true]
  · obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
    exact ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩

private lemma lowerSemicontinuous_weakProxShiftH {E : Type*} [NormedAddCommGroup E]
    {ρ : ℝ} {f : E → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (weakProxShiftH ρ f) := by
  rw [weakProxShiftH_def]
  exact lowerSemicontinuous_add_continuous_coe hf (continuous_const.mul (continuous_norm.pow 2))

private lemma convex_epigraph_weakProxShiftH {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} {f : E → EReal} (hf : IsWeakConvexEReal ρ f) :
    Convex ℝ {p : E × ℝ | weakProxShiftH ρ f p.1 ≤ (p.2 : EReal)} := by
  rw [weakProxShiftH_def]
  exact (isWeakConvexEReal_iff_convex_epigraph_add ρ f).mp hf

/-- Algebraic shift identity relating the proximal energy of `f` to the proximal energy of its
convexified shift `weakProxShiftH ρ f` at rescaled step `τ = lam / (1 - ρ * lam)` and point
`u = (1 - ρ * lam)⁻¹ • x`. -/
theorem proxEnergy_eq_weakProxShift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ lam : ℝ} (f : E → EReal) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x y : E) :
    let τ := lam / (1 - ρ * lam)
    let u := (1 - ρ * lam)⁻¹ • x
    proxEnergy f lam x y =
      proxEnergy (weakProxShiftH ρ f) τ u y -
        (((ρ / (2 * (1 - ρ * lam))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  intro τ u
  have hθ : 0 < 1 - ρ * lam := sub_pos.mpr hrho
  have hreal : ‖x - y‖ ^ 2 / (2 * lam) =
      ρ / 2 * ‖y‖ ^ 2 + ‖u - y‖ ^ 2 / (2 * τ) + -(ρ / (2 * (1 - ρ * lam)) * ‖x‖ ^ 2) := by
    dsimp only [τ, u]
    rw [norm_sub_sq_real x y, norm_sub_sq_real ((1 - ρ * lam)⁻¹ • x) y, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hθ.le), real_inner_smul_left]
    set θ : ℝ := 1 - ρ * lam
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hu : (1 - ρ * lam)⁻¹ = θ⁻¹ := rfl
    have hτ_eq : lam / (1 - ρ * lam) = lam / θ := rfl
    rw [hu, hτ_eq, mul_pow, inv_pow]
    field_simp [hlam.ne', hθ_ne]
    dsimp only [θ]
    ring
  rw [proxEnergy_apply, proxEnergy_apply, weakProxShiftH_apply, hreal, EReal.coe_add,
    EReal.coe_add, EReal.coe_neg, ← add_assoc, ← add_assoc]
  conv_rhs => rw [sub_eq_add_neg]

end WeakConvexity

/-! ### Moreau–Yosida and proximal calculus for weakly convex potentials -/

section WeakConvexMoreauHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_moreauYosidaResolvent_iff_weakProxShift {ρ lam : ℝ} {f : E → EReal}
    (hlam : 0 < lam) (hrho : ρ * lam < 1) (x p : E) :
    let τ := lam / (1 - ρ * lam)
    let u := (1 - ρ * lam)⁻¹ • x
    have hτ : 0 < τ := div_pos hlam (sub_pos.mpr hrho)
    p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x ↔
      p ∈ TauCeti.moreauYosidaResolvent (weakProxShiftH ρ f) (⟨τ, hτ.le⟩ : ℝ≥0) u := by
  intro τ u hτ
  let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
  let τ_nn : ℝ≥0 := ⟨τ, hτ.le⟩
  have hlam_nn : (0 : ℝ≥0) < lam_nn := hlam
  have hτ_nn : (0 : ℝ≥0) < τ_nn := hτ
  change p ∈ TauCeti.moreauYosidaResolvent f lam_nn x ↔
    p ∈ TauCeti.moreauYosidaResolvent (weakProxShiftH ρ f) τ_nn u
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_nn,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_nn, dist_eq_norm]
  change (∀ z, proxEnergy f lam x p ≤ proxEnergy f lam x z) ↔
    (∀ z, proxEnergy (weakProxShiftH ρ f) τ u p ≤ proxEnergy (weakProxShiftH ρ f) τ u z)
  have hshift := fun z ↦ proxEnergy_eq_weakProxShift f hlam hrho x z
  refine forall_congr' fun z ↦ ?_
  dsimp only at hshift
  rw [hshift p, hshift z]
  set c : ℝ := ρ / (2 * (1 - ρ * lam)) * ‖x‖ ^ 2
  constructor
  · intro h
    rwa [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
      EReal.sub_add_cancel] at h
  · intro h
    exact EReal.sub_le_sub h le_rfl

private lemma moreauYosida_eq_weakProxShift {ρ lam : ℝ} {f : E → EReal}
    (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    let τ := lam / (1 - ρ * lam)
    let u := (1 - ρ * lam)⁻¹ • x
    have hτ : 0 < τ := div_pos hlam (sub_pos.mpr hrho)
    TauCeti.moreauYosida f ⟨lam, hlam.le⟩ x =
      TauCeti.moreauYosida (weakProxShiftH ρ f) (⟨τ, hτ.le⟩ : ℝ≥0) u -
        (((ρ / (2 * (1 - ρ * lam))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  intro τ u hτ
  let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
  let τ_nn : ℝ≥0 := ⟨τ, hτ.le⟩
  have hlam_nn : (0 : ℝ≥0) < lam_nn := hlam
  have hτ_nn : (0 : ℝ≥0) < τ_nn := hτ
  change TauCeti.moreauYosida f lam_nn x =
    TauCeti.moreauYosida (weakProxShiftH ρ f) τ_nn u -
      (((ρ / (2 * (1 - ρ * lam))) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hlam_coe : (lam_nn : ℝ) = lam := rfl
  have hτ_coe : (τ_nn : ℝ) = τ := rfl
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_nn,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_nn, dist_eq_norm, hlam_coe, hτ_coe]
  have hshift : (fun y ↦ f y + ((‖x - y‖ ^ 2 / (2 * lam) : ℝ) : EReal)) =
      fun y ↦ (weakProxShiftH ρ f y + ((‖u - y‖ ^ 2 / (2 * τ) : ℝ) : EReal)) -
        (((ρ / (2 * (1 - ρ * lam))) * ‖x‖ ^ 2 : ℝ) : EReal) :=
    funext fun y ↦ by rw [← proxEnergy_apply, ← proxEnergy_apply,
      proxEnergy_eq_weakProxShift f hlam hrho x y]
  rw [hshift, EReal.iInf_sub_coe]

end WeakConvexMoreauHelpers

section WeakConvexMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma proximalOp_eq_weakProxShift {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    let τ := lam / (1 - ρ * lam)
    let u := (1 - ρ * lam)⁻¹ • x
    have hτ : 0 < τ := div_pos hlam (sub_pos.mpr hrho)
    VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x =
      VariationalAnalysis.proximalOp (weakProxShiftH ρ f) (⟨τ, hτ.le⟩ : ℝ≥0) u := by
  intro τ u hτ
  let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
  let τ_nn : ℝ≥0 := ⟨τ, hτ.le⟩
  have hτ_nn : (0 : ℝ≥0) < τ_nn := hτ
  change VariationalAnalysis.proximalOp f lam_nn x =
    VariationalAnalysis.proximalOp (weakProxShiftH ρ f) τ_nn u
  have hsing := VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp
    (isProperPotential_weakProxShiftH hprop) (convex_epigraph_weakProxShiftH hwc)
    (lowerSemicontinuous_weakProxShiftH hlsc) hτ_nn u
  have hsing' : TauCeti.moreauYosidaResolvent f lam_nn x =
      {VariationalAnalysis.proximalOp (weakProxShiftH ρ f) τ_nn u} := by
    ext p
    have heq := mem_moreauYosidaResolvent_iff_weakProxShift (f := f) hlam hrho x p
    dsimp only at heq
    change p ∈ TauCeti.moreauYosidaResolvent f lam_nn x ↔ _ at heq
    rw [heq, hsing]
  exact VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hsing'

/-- Existence and uniqueness of the Moreau–Yosida resolvent for a proper, lower semicontinuous,
`ρ`-weakly convex potential when `0 < lam` and `ρ * lam < 1`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    ∃! p, p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x := by
  have hτ : 0 < lam / (1 - ρ * lam) := div_pos hlam (sub_pos.mpr hrho)
  have hτ_nn : (0 : ℝ≥0) < ⟨lam / (1 - ρ * lam), hτ.le⟩ := hτ
  have hex := VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    (isProperPotential_weakProxShiftH hprop) (convex_epigraph_weakProxShiftH hwc)
    (lowerSemicontinuous_weakProxShiftH hlsc) hτ_nn ((1 - ρ * lam)⁻¹ • x)
  obtain ⟨p, hp, huniq⟩ := hex
  refine ⟨p, (mem_moreauYosidaResolvent_iff_weakProxShift hlam hrho x p).mpr hp, fun q hq ↦ ?_⟩
  exact huniq q ((mem_moreauYosidaResolvent_iff_weakProxShift hlam hrho x q).mp hq)

/-- For a proper, lower semicontinuous, `ρ`-weakly convex potential with `0 < lam` and
`ρ * lam < 1`, the proximal operator lies in the Moreau–Yosida resolvent. -/
theorem proximalOp_mem_moreauYosidaResolvent_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x ∈
      TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x :=
  VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty
    (existsUnique_mem_moreauYosidaResolvent_of_weakConvex hprop hlsc hwc hlam hrho x).exists

/-- For a proper, lower semicontinuous, `ρ`-weakly convex potential with `0 < lam` and
`ρ * lam < 1`, the Moreau–Yosida resolvent is the singleton `{proximalOp f ⟨lam, hlam.le⟩ x}`. -/
theorem moreauYosidaResolvent_eq_singleton_proximalOp_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x =
      {VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x} := by
  obtain ⟨p, hp, huniq⟩ :=
    existsUnique_mem_moreauYosidaResolvent_of_weakConvex hprop hlsc hwc hlam hrho x
  have hprox := proximalOp_mem_moreauYosidaResolvent_of_weakConvex hprop hlsc hwc hlam hrho x
  ext q
  rw [Set.mem_singleton_iff]
  exact ⟨fun hq ↦ (huniq q hq).trans (huniq _ hprox).symm, fun hq ↦ hq ▸ hprox⟩

/-- Attainment of the extended-real Moreau–Yosida envelope at the proximal point for a proper,
lower semicontinuous, `ρ`-weakly convex potential (`0 < lam`, `ρ * lam < 1`). -/
theorem moreauYosida_eq_apply_proximalOp_add_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    TauCeti.moreauYosida f ⟨lam, hlam.le⟩ x =
      f (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x) +
        ((‖x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x‖ ^ 2 /
          (2 * lam) : ℝ) : EReal) := by
  have hlam_nn : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := hlam
  have hmem := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.mp
    (proximalOp_mem_moreauYosidaResolvent_of_weakConvex hprop hlsc hwc hlam hrho x)).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_nn, dist_eq_norm] at hmem
  exact hmem.symm

/-- Real-valued attainment formula for the Moreau–Yosida envelope of a proper, lower semicontinuous,
`ρ`-weakly convex potential (`0 < lam`, `ρ * lam < 1`). -/
theorem toReal_moreauYosida_eq_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ x).toReal =
      (f (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x)).toReal +
        ‖x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x‖ ^ 2 / (2 * lam) := by
  have hτ : 0 < lam / (1 - ρ * lam) := div_pos hlam (sub_pos.mpr hrho)
  have hτ_nn : (0 : ℝ≥0) < ⟨lam / (1 - ρ * lam), hτ.le⟩ := hτ
  have hp_eq := proximalOp_eq_weakProxShift hprop hlsc hwc hlam hrho x
  have hp_top : weakProxShiftH ρ f (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x) ≠ ⊤ := by
    rw [hp_eq]
    exact VariationalAnalysis.apply_proximalOp_ne_top (isProperPotential_weakProxShiftH hprop)
      (convex_epigraph_weakProxShiftH hwc) (lowerSemicontinuous_weakProxShiftH hlsc) hτ_nn
      ((1 - ρ * lam)⁻¹ • x)
  have hf_top : f (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x) ≠ ⊤ := by
    intro htop
    apply hp_top
    simp only [weakProxShiftH_apply, htop, EReal.top_add_coe]
  have hf_bot := hprop.ne_bot (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x)
  have heq := moreauYosida_eq_apply_proximalOp_add_of_weakConvex hprop hlsc hwc hlam hrho x
  conv_lhs =>
    rw [heq, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_add, EReal.toReal_coe]

/-- Lipschitz continuity of `VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩` with constant
`(1 - ρ * lam)⁻¹` for a proper, lower semicontinuous, `ρ`-weakly convex potential. -/
theorem lipschitzWith_proximalOp_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    LipschitzWith ⟨(1 - ρ * lam)⁻¹, inv_nonneg.mpr (sub_pos.mpr hrho).le⟩
      (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩) := by
  have hθ : 0 < 1 - ρ * lam := sub_pos.mpr hrho
  have hτ : 0 < lam / (1 - ρ * lam) := div_pos hlam hθ
  let τ_nn : ℝ≥0 := ⟨lam / (1 - ρ * lam), hτ.le⟩
  have hτ_nn : (0 : ℝ≥0) < τ_nn := hτ
  let K : ℝ≥0 := ⟨(1 - ρ * lam)⁻¹, inv_nonneg.mpr hθ.le⟩
  change LipschitzWith K (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩)
  have h1 := VariationalAnalysis.lipschitzWith_one_proximalOp
    (isProperPotential_weakProxShiftH hprop) (convex_epigraph_weakProxShiftH hwc)
    (lowerSemicontinuous_weakProxShiftH hlsc) hτ_nn
  have hfun : VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ =
      fun x ↦ VariationalAnalysis.proximalOp (weakProxShiftH ρ f) τ_nn
        ((1 - ρ * lam)⁻¹ • x) :=
    funext fun x ↦ proximalOp_eq_weakProxShift hprop hlsc hwc hlam hrho x
  rw [hfun]
  have hsmul : LipschitzWith K (fun x : E ↦ (1 - ρ * lam)⁻¹ • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hθ.le)]
    rfl
  rw [← one_mul K]
  exact h1.comp hsmul

/-- Norm Lipschitz bound for the proximal operator of a proper, lower semicontinuous, `ρ`-weakly
convex potential (`0 < lam`, `ρ * lam < 1`). -/
theorem norm_proximalOp_sub_le_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x y : E) :
    ‖VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x -
        VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ y‖ ≤
      (1 - ρ * lam)⁻¹ * ‖x - y‖ := by
  have hlip : LipschitzWith ⟨(1 - ρ * lam)⁻¹, inv_nonneg.mpr (sub_pos.mpr hrho).le⟩
      (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩) :=
    lipschitzWith_proximalOp_of_weakConvex hprop hlsc hwc hlam hrho
  have hdist := hlip.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist

/-- Fréchet gradient formula for the real Moreau–Yosida envelope of a proper, lower semicontinuous,
`ρ`-weakly convex potential (`0 < lam`, `ρ * lam < 1`). -/
theorem hasGradientAt_toReal_moreauYosida_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    HasGradientAt (fun z ↦ (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ z).toReal)
      (lam⁻¹ • (x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x)) x := by
  have hθ : 0 < 1 - ρ * lam := sub_pos.mpr hrho
  have hτ : 0 < lam / (1 - ρ * lam) := div_pos hlam hθ
  set h := weakProxShiftH ρ f
  set τ : ℝ := lam / (1 - ρ * lam)
  let τ_nn : ℝ≥0 := ⟨τ, hτ.le⟩
  have hτ_nn : (0 : ℝ≥0) < τ_nn := hτ
  set L : E →L[ℝ] E := (1 - ρ * lam)⁻¹ • ContinuousLinearMap.id ℝ E
  have hh_prop := isProperPotential_weakProxShiftH (ρ := ρ) hprop
  have hh_conv := convex_epigraph_weakProxShiftH hwc
  have hh_lsc := lowerSemicontinuous_weakProxShiftH (ρ := ρ) hlsc
  have hM_fun : (fun z ↦ (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ z).toReal) =
      fun z ↦ (TauCeti.moreauYosida h τ_nn (L z)).toReal -
        (ρ / (2 * (1 - ρ * lam))) * ‖z‖ ^ 2 := by
    ext z
    have heq := moreauYosida_eq_weakProxShift (f := f) hlam hrho z
    have hbot := VariationalAnalysis.moreauYosida_ne_bot hh_prop hh_conv hh_lsc hτ_nn (L z)
    have htop := VariationalAnalysis.moreauYosida_ne_top hh_prop hτ_nn (L z)
    change (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ z).toReal =
      (TauCeti.moreauYosida h τ_nn ((1 - ρ * lam)⁻¹ • z)).toReal -
        (ρ / (2 * (1 - ρ * lam))) * ‖z‖ ^ 2
    rw [heq]
    set m : EReal := TauCeti.moreauYosida h τ_nn ((1 - ρ * lam)⁻¹ • z)
    have hm_top : m ≠ ⊤ := htop
    have hm_bot : m ≠ ⊥ := hbot
    conv_lhs => rw [← EReal.coe_toReal hm_top hm_bot, ← EReal.coe_sub, EReal.toReal_coe]
  have hgrad_h := VariationalAnalysis.hasGradientAt_toReal_moreauYosida
    hh_prop hh_conv hh_lsc hτ_nn (L x)
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad_h ⊢
  have hfderiv_comp := hgrad_h.comp x L.hasFDerivAt
  have hfderiv_sq : HasFDerivAt (fun z : E ↦ (ρ / (2 * (1 - ρ * lam))) * ‖z‖ ^ 2)
      (innerSL ℝ ((ρ / (1 - ρ * lam)) • x)) x := by
    have h1 := (TauCeti.hasFDerivAt_norm_sq_sub (0 : E) x).const_mul (ρ / (2 * (1 - ρ * lam)))
    have h2 : (fun z : E ↦ (ρ / (2 * (1 - ρ * lam))) * ‖z - 0‖ ^ 2) =
        fun z : E ↦ (ρ / (2 * (1 - ρ * lam))) * ‖z‖ ^ 2 := by
      ext z; simp
    rw [h2, sub_zero] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left]
    field_simp [hθ.ne']
    ring
  rw [hM_fun]
  refine (hfderiv_comp.sub hfderiv_sq).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, innerSL_apply_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, L]
  have hp_eq : VariationalAnalysis.proximalOp h τ_nn ((1 - ρ * lam)⁻¹ • x) =
      VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x :=
    (proximalOp_eq_weakProxShift hprop hlsc hwc hlam hrho x).symm
  rw [hp_eq]
  set p := VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x
  rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, inner_sub_left]
  have hτ_coe : (τ_nn : ℝ) = τ := rfl
  rw [hτ_coe]
  set θ : ℝ := 1 - ρ * lam
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hτ_eq : τ = lam / θ := rfl
  rw [hτ_eq]
  field_simp [hlam.ne', hθ_ne]
  dsimp only [θ]
  ring

/-- Continuous differentiability (`C¹`) of the real Moreau–Yosida envelope of a proper, lower
semicontinuous, `ρ`-weakly convex potential (`0 < lam`, `ρ * lam < 1`). -/
theorem contDiff_toReal_moreauYosida_of_weakConvex {ρ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    ContDiff ℝ 1 (fun z ↦ (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ z).toReal) := by
  rw [contDiff_one_iff_fderiv]
  have hgrad : ∀ z : E, HasGradientAt (fun w ↦ (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ w).toReal)
      (lam⁻¹ • (z - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ z)) z :=
    hasGradientAt_toReal_moreauYosida_of_weakConvex hprop hlsc hwc hlam hrho
  refine ⟨fun z ↦ (hgrad z).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (fun w ↦ (TauCeti.moreauYosida f ⟨lam, hlam.le⟩ w).toReal) =
      fun z ↦ innerSL ℝ (lam⁻¹ • (z - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ z)) :=
    funext fun z ↦ (hasGradientAt_iff_hasFDerivAt.mp (hgrad z)).fderiv
  rw [hfderiv_eq]
  have hprox_cont : Continuous (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩) :=
    (lipschitzWith_proximalOp_of_weakConvex hprop hlsc hwc hlam hrho).continuous
  exact (innerSL ℝ).continuous.comp (continuous_const.smul (continuous_id.sub hprox_cont))

/-- For a nonempty, closed, convex subset `C` of a Hilbert space and `τ > 0`, the proximal
operator of the characteristic indicator `charIndicator C` coincides with the nearest-point
projection `Metric.nearestPointProj C`. -/
theorem proximalOp_charIndicator_eq_nearestPointProj {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {τ : ℝ≥0} (hτ : 0 < τ) (x : E) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ x =
      Metric.nearestPointProj C x := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    exact Set.mem_univ x
  set p := Metric.nearestPointProj C x
  have hp_proj : p ∈ Metric.metricProjSet C x :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  obtain ⟨hpC, hmin⟩ := Metric.mem_metricProjSet_iff_norm.mp hp_proj
  have hp_res : p ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator C) τ x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm, dist_eq_norm]
    by_cases hzC : z ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hpC,
        VariationalAnalysis.charIndicator_of_mem hzC, zero_add, zero_add, EReal.coe_le_coe_iff]
      have hτ_pos : (0 : ℝ) < 2 * τ := by have := NNReal.coe_pos.2 hτ; positivity
      exact div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg (x - p), norm_nonneg (x - z)]) (hmin z hzC))
        hτ_pos.le
    · rw [VariationalAnalysis.charIndicator_of_notMem hzC,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  obtain ⟨z₀, hz₀⟩ := hC_ne
  have hprop : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator C) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot C, z₀, by simp [hz₀]⟩
  have hconv : Convex ℝ {q : E × ℝ | VariationalAnalysis.charIndicator C q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_closed
  exact ((VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ).mpr
    hp_res).symm

end WeakConvexMoreau

section SanityWitnesses

/-- Non-vacuity and separation witness: on any nontrivial real inner product space `E`, the
inverted quadratic potential `y ↦ ((-(1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)` is a proper `1`-weakly
convex potential that is not convex (`0`-weakly convex). -/
theorem neg_half_norm_sq_isWeakConvexEReal_one (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    IsWeakConvexEReal 1 (fun y : E ↦ ((-(1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) ∧
      VariationalAnalysis.IsProperPotential
        (fun y : E ↦ ((-(1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) ∧
      ¬ IsWeakConvexEReal 0 (fun y : E ↦ ((-(1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨?_, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_⟩
  · rw [isWeakConvexEReal_coe_iff]
    have hzero : (fun x : E ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · rw [isWeakConvexEReal_coe_iff]
    intro hconv
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hmid := hconv.2 (Set.mem_univ v) (Set.mem_univ (-v))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero_comb : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by module
    simp only [hzero_comb, norm_zero, sq, mul_zero, zero_div, add_zero, norm_neg,
      smul_eq_mul] at hmid
    have hvpos : 0 < ‖v‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
    linarith

end SanityWitnesses

end Papers.arxiv_2607_08670
