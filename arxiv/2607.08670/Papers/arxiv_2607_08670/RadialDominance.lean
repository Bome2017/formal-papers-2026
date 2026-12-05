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
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2607_08670.AdmissibleProfile
public import Papers.arxiv_2607_08670.WeakConvexity

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Radial Dominance and Stability Properties

Formalization of the radial dominance condition, ray-monotonicity characterization, strong
convexity implication, stability under convex addition and star-shaped indicators, and concrete
non-vacuity witnesses from Section 3 of Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches,
*Sharp bounds for stochastic proximal and projection estimators via radial dominance*
(`arXiv:2607.08670`, `Rate.tex`).

## Main declarations

- `Papers.«arxiv-2607.08670».IsRadialDominated`, `isRadialDominated_def`,
  `isRadialDominated_iff`, `IsRadialDominated.coe_le_of_zero`,
  `IsRadialDominated.monotoneOn_sub`, `isRadialDominated_iff_monotoneOn_sub`.
- `Papers.«arxiv-2607.08670».isRadialDominated_half_mul_sq_of_isStronglyConvexWith`.
- `Papers.«arxiv-2607.08670».IsRadialDominated.add_convex`,
  `IsRadialDominated.add_charIndicator`, `IsRadialDominated.add_charIndicator_of_smul_mem`.
- `Papers.«arxiv-2607.08670».isRadialDominated_half_mul_sq_add_charIndicator_closedBall`,
  `isRadialDominated_half_mul_sq_add_norm_add_charIndicator_closedBall`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`,
`\label{radial-dominance-section}`, lines 502–563):

- `\label{dominance}`: `IsRadialDominated`, `isRadialDominated_def`, `isRadialDominated_iff`,
  `IsRadialDominated.coe_le_of_zero`.
- `\label{radial-monotonicity}`: `IsRadialDominated.monotoneOn_sub`,
  `isRadialDominated_iff_monotoneOn_sub`.
- `\label{dominance-strongly-convex}`: `isRadialDominated_half_mul_sq_of_isStronglyConvexWith`.
- `\label{stability}`: `IsRadialDominated.add_convex`, `IsRadialDominated.add_charIndicator`,
  `IsRadialDominated.add_charIndicator_of_smul_mem`.

## Formalization notes

None. Note that `IsRadialDominated.monotoneOn_sub` and
`isRadialDominated_half_mul_sq_of_isStronglyConvexWith` hold without requiring `G x ≠ ⊥` for the
monotonicity characterization and for all `μ : ℝ` in the ray-monotonicity argument.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_08670

/-! ### Radial Dominance and Ray Monotonicity -/

section RadialDominanceDefs

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- A potential `G : E → EReal` satisfies radial `ψ`-dominance if for every unit vector `ω`
(`‖ω‖ = 1`) and `0 ≤ r₁ ≤ r₂`, `G (r₁ • ω) + (ψ r₂ - ψ r₁) ≤ G (r₂ • ω)`. -/
@[expose] def IsRadialDominated (ψ : ℝ → ℝ) (G : E → EReal) : Prop :=
  ∀ ω : E, ‖ω‖ = 1 → ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ →
    G (r₁ • ω) + ((ψ r₂ - ψ r₁ : ℝ) : EReal) ≤ G (r₂ • ω)

/-- Definitional unfolding of `IsRadialDominated`. -/
theorem isRadialDominated_def (ψ : ℝ → ℝ) (G : E → EReal) :
    IsRadialDominated ψ G =
      (∀ ω : E, ‖ω‖ = 1 → ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ →
        G (r₁ • ω) + ((ψ r₂ - ψ r₁ : ℝ) : EReal) ≤ G (r₂ • ω)) :=
  rfl

/-- Logical equivalence characterizing `IsRadialDominated`. -/
@[simp, grind =]
theorem isRadialDominated_iff {ψ : ℝ → ℝ} {G : E → EReal} :
    IsRadialDominated ψ G ↔
      ∀ ω : E, ‖ω‖ = 1 → ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ →
        G (r₁ • ω) + ((ψ r₂ - ψ r₁ : ℝ) : EReal) ≤ G (r₂ • ω) :=
  Iff.rfl

private lemma ereal_add_sub_coe_le_iff {a b : EReal} {c d : ℝ} :
    a + ((d - c : ℝ) : EReal) ≤ b ↔ a - (c : EReal) ≤ b - (d : EReal) := by
  induction a <;> induction b <;>
    simp only [EReal.bot_add, bot_le, EReal.bot_sub, EReal.top_add_coe, top_le_iff,
      EReal.top_sub_coe, EReal.coe_ne_top, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      le_top]
  · simp only [le_bot_iff, EReal.coe_ne_bot]
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Radial `ψ`-dominance is equivalent to `r ↦ G (r • ω) - (ψ r : EReal)` being nondecreasing on
`[0, ∞)` for every unit direction `ω`. -/
theorem isRadialDominated_iff_monotoneOn_sub {ψ : ℝ → ℝ} {G : E → EReal} :
    IsRadialDominated ψ G ↔
      ∀ ω : E, ‖ω‖ = 1 → MonotoneOn (fun r : ℝ ↦ G (r • ω) - (ψ r : EReal)) (Ici 0) :=
  forall₂_congr fun _ _ ↦
    ⟨fun h _ hr₁ _ _ hr₁₂ ↦ ereal_add_sub_coe_le_iff.mp (h hr₁ hr₁₂),
      fun h _ _ hr₁ hr₁₂ ↦ ereal_add_sub_coe_le_iff.mpr (h hr₁ (hr₁.trans hr₁₂) hr₁₂)⟩

/-- Ray-monotonicity characterization: radial `ψ`-dominance implies that for every `ω` with
`‖ω‖ = 1`, `r ↦ G (r • ω) - (ψ r : EReal)` is nondecreasing on `[0, ∞)`. -/
theorem IsRadialDominated.monotoneOn_sub {ψ : ℝ → ℝ} {G : E → EReal}
    (hG : IsRadialDominated ψ G) {ω : E} (hω : ‖ω‖ = 1) :
    MonotoneOn (fun r : ℝ ↦ G (r • ω) - (ψ r : EReal)) (Ici 0) :=
  isRadialDominated_iff_monotoneOn_sub.mp hG ω hω

end RadialDominanceDefs

section RadialLowerBound

/-- If `G : E → EReal` is radially `ψ`-dominated with `G 0 = 0` and `ψ 0 = 0`, then
`ψ ‖z‖ ≤ G z` for every `z : E`. -/
theorem IsRadialDominated.coe_le_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {G : E → EReal} (hG : IsRadialDominated ψ G) (hG₀ : G 0 = 0)
    (hψ₀ : ψ 0 = 0) (z : E) : ((ψ ‖z‖ : ℝ) : EReal) ≤ G z := by
  by_cases hz : z = 0
  · simp [hz, hψ₀, hG₀]
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set ω : E := ‖z‖⁻¹ • z
    have hω : ‖ω‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnz.le), inv_mul_cancel₀ hnz.ne']
    have hdom := (isRadialDominated_iff.mp hG) ω hω le_rfl (norm_nonneg z)
    have hsmul : ‖z‖ • ω = z := by
      simp [ω, smul_smul, mul_inv_cancel₀ hnz.ne']
    simpa [hG₀, hψ₀, hsmul] using hdom

end RadialLowerBound

/-! ### Strong Convexity Implies Quadratic Radial Dominance -/

section StrongConvexRadialDominance

private lemma isRadialDominated_half_mul_sq_of_convexOn_ray {μ : ℝ} {g : ℝ → ℝ} {r₂ : ℝ}
    (hr₂ : 0 ≤ r₂) (hconv : ConvexOn ℝ (Icc 0 r₂) fun r ↦ g r - (μ / 2) * r ^ 2)
    (hmin : ∀ r ∈ Icc 0 r₂, g 0 ≤ g r) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    g r₁ + ((μ / 2) * r₂ ^ 2 - (μ / 2) * r₁ ^ 2) ≤ g r₂ := by
  set h : ℝ → ℝ := fun r ↦ g r - (μ / 2) * r ^ 2
  have h_min0 : ∀ r ∈ Icc 0 r₂, h 0 ≤ h r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact le_rfl
    have hstep : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * (μ / 2) * r ^ 2 ≤ g r - g 0 := by
      intro t ht
      have htr_mem : t * r ∈ Icc 0 r₂ := ⟨mul_nonneg ht.1.le hr.1, by nlinarith [ht.2, hr.1, hr.2]⟩
      have hcv := hconv.2 (left_mem_Icc.2 hr₂) hr (sub_nonneg.2 ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, zero_add] at hcv
      have hgm : g 0 ≤ g (t * r) := hmin (t * r) htr_mem
      dsimp only [h] at hcv
      rw [mul_pow] at hcv
      nlinarith [sq_nonneg r, ht.1, ht.2]
    have htend : Tendsto (fun t : ℝ ↦ (1 - t) * (μ / 2) * r ^ 2) (𝓝[>] 0)
        (𝓝 ((1 - 0) * (μ / 2) * r ^ 2)) :=
      (((continuous_const.sub continuous_id).mul continuous_const).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlb : (1 - 0) * (μ / 2) * r ^ 2 ≤ g r - g 0 :=
      le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hstep)
    dsimp only [h]
    linarith
  have hr₁_le_r₂ : h r₁ ≤ h r₂ := by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · exact h_min0 r₂ (right_mem_Icc.2 hr₂)
    rcases eq_or_lt_of_le hr₁₂ with rfl | hr₁_lt
    · exact le_rfl
    have hslope := hconv.slope_mono_adjacent (left_mem_Icc.2 hr₂) (right_mem_Icc.2 hr₂)
      hr₁_pos hr₁_lt
    have h0_le : 0 ≤ (h r₁ - h 0) / (r₁ - 0) :=
      div_nonneg (sub_nonneg.mpr (h_min0 r₁ ⟨hr₁, hr₁₂⟩)) (sub_nonneg.mpr hr₁)
    have hr_diff : 0 < r₂ - r₁ := sub_pos.mpr hr₁_lt
    have h2 : 0 ≤ (h r₂ - h r₁) / (r₂ - r₁) := h0_le.trans hslope
    exact sub_nonneg.mp ((div_nonneg_iff.mp h2).elim And.left fun hneg ↦ by linarith)
  dsimp only [h] at hr₁_le_r₂
  linarith

/-- Every `μ`-strongly convex extended-real potential `G : E → EReal` with `G x ≠ ⊥`, `G 0 ≠ ⊤`,
and global minimizer at `0` satisfies radial dominance with quadratic majorant
`r ↦ (μ / 2) * r ^ 2`. -/
theorem isRadialDominated_half_mul_sq_of_isStronglyConvexWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {G : E → EReal}
    (hG : VariationalAnalysis.IsStronglyConvexWith μ G) (hbot : ∀ x, G x ≠ ⊥) (htop : G 0 ≠ ⊤)
    (hmin : IsMinOn G Set.univ 0) :
    IsRadialDominated (fun r ↦ (μ / 2) * r ^ 2) G := by
  intro ω hω r₁ r₂ hr₁ hr₁₂
  rcases eq_or_ne (G (r₂ • ω)) ⊤ with hr₂_top | hr₂_top
  · rw [hr₂_top]; exact le_top
  rcases eq_or_lt_of_le (hr₁.trans hr₁₂) with hr₂_zero | hr₂_pos
  · subst hr₂_zero
    have hr₁_zero : r₁ = 0 := le_antisymm hr₁₂ hr₁
    subst hr₁_zero
    simp
  set H : E → EReal := fun x ↦ G x - (((μ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hH_conv : Convex ℝ {p : E × ℝ | H p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.isStronglyConvexWith_iff.mp hG
  have hH_bot : ∀ x : E, H x ≠ ⊥ := fun x ↦ by
    rcases eq_or_ne (G x) ⊤ with hxt | hxt
    · dsimp only [H]; rw [hxt, EReal.top_sub_coe]; exact top_ne_bot
    · dsimp only [H]
      rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hH_zero : H 0 ≠ ⊤ := by
    dsimp only [H]
    rw [← EReal.coe_toReal htop (hbot 0), ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hH_r₂ : H (r₂ • ω) ≠ ⊤ := by
    dsimp only [H]
    rw [← EReal.coe_toReal hr₂_top (hbot (r₂ • ω)), ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hmem_dom : ∀ r ∈ Icc 0 r₂, r • ω ∈ {x : E | H x ≠ ⊤} := by
    intro r hr
    have hr_mem : r • ω = (1 - r / r₂) • (0 : E) + (r / r₂) • (r₂ • ω) := by
      simp [smul_smul, div_mul_cancel₀ _ hr₂_pos.ne']
    rw [hr_mem]
    exact (TauCeti.convex_setOf_ne_top hH_conv) hH_zero hH_r₂
      (sub_nonneg.2 ((div_le_one hr₂_pos).2 hr.2)) (div_nonneg hr.1 hr₂_pos.le)
      (sub_add_cancel 1 (r / r₂))
  have hG_ne_top : ∀ r ∈ Icc 0 r₂, G (r • ω) ≠ ⊤ := by
    intro r hr htop_r
    have hr_dom := hmem_dom r hr
    simp only [Set.mem_ofPred_eq, H, htop_r, EReal.top_sub_coe, ne_eq, not_true_eq_false] at hr_dom
  have hconv_H_real := TauCeti.convexOn_toReal hH_conv hH_bot
  set g : ℝ → ℝ := fun r ↦ (G (r • ω)).toReal
  have hconv_ray : ConvexOn ℝ (Icc 0 r₂) fun r ↦ g r - (μ / 2) * r ^ 2 := by
    refine ⟨convex_Icc 0 r₂, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have hsub := hconv_H_real.2 (hmem_dom a ha) (hmem_dom b hb) hs ht hst
    have hcombo : (s • a + t • b) • ω = s • (a • ω) + t • (b • ω) := by
      simp only [smul_eq_mul, add_smul, smul_smul]
    have htoReal (r : ℝ) (hr : r ∈ Icc 0 r₂) :
        (H (r • ω)).toReal = g r - (μ / 2) * r ^ 2 := by
      have hnorm : ‖r • ω‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.1, hω, mul_one]
      have hgr : (G (r • ω) : EReal) = ((g r : ℝ) : EReal) :=
        (EReal.coe_toReal (hG_ne_top r hr) (hbot (r • ω))).symm
      dsimp only [H]
      rw [hgr, hnorm, ← EReal.coe_sub, EReal.toReal_coe]
    have hab_mem : s • a + t • b ∈ Icc 0 r₂ := (convex_Icc 0 r₂) ha hb hs ht hst
    dsimp only at hsub ⊢
    rw [← hcombo, htoReal a ha, htoReal b hb, htoReal (s • a + t • b) hab_mem] at hsub
    exact hsub
  have hg_min : ∀ r ∈ Icc 0 r₂, g 0 ≤ g r := by
    intro r hr
    have h0r : G 0 ≤ G (r • ω) := hmin (mem_univ (r • ω))
    simpa only [g, zero_smul] using EReal.toReal_le_toReal h0r (hbot 0) (hG_ne_top r hr)
  have hineq := isRadialDominated_half_mul_sq_of_convexOn_ray hr₂_pos.le hconv_ray hg_min hr₁ hr₁₂
  have h1_eq : G (r₁ • ω) = (g r₁ : EReal) :=
    (EReal.coe_toReal (hG_ne_top r₁ ⟨hr₁, hr₁₂⟩) (hbot (r₁ • ω))).symm
  have h2_eq : G (r₂ • ω) = (g r₂ : EReal) :=
    (EReal.coe_toReal hr₂_top (hbot (r₂ • ω))).symm
  rw [h1_eq, h2_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hineq

end StrongConvexRadialDominance

/-! ### Stability Under Convex Addition and Star-Shaped Constraints -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Radial `ψ`-dominance is preserved under adding a nonnegative convex extended-real potential
`G₂ : E → EReal` satisfying `G₂ 0 = 0`. -/
theorem IsRadialDominated.add_convex {ψ : ℝ → ℝ} {G₁ G₂ : E → EReal}
    (hG₁ : IsRadialDominated ψ G₁) (hbot : ∀ x, G₂ x ≠ ⊥) (hnn : ∀ x, 0 ≤ G₂ x)
    (hconv : Convex ℝ {p : E × ℝ | G₂ p.1 ≤ (p.2 : EReal)}) (hzero : G₂ 0 = 0) :
    IsRadialDominated ψ (fun x ↦ G₁ x + G₂ x) := by
  intro ω hω r₁ r₂ hr₁ hr₁₂
  have hG₂_mono : G₂ (r₁ • ω) ≤ G₂ (r₂ • ω) := by
    rcases eq_or_ne (G₂ (r₂ • ω)) ⊤ with hr₂_top | hr₂_top
    · rw [hr₂_top]; exact le_top
    rcases eq_or_lt_of_le (hr₁.trans hr₁₂) with hr₂_zero | hr₂_pos
    · subst hr₂_zero
      have hr₁_zero : r₁ = 0 := le_antisymm hr₁₂ hr₁
      subst hr₁_zero
      simp
    set t : ℝ := r₁ / r₂
    have ht0 : 0 ≤ t := div_nonneg hr₁ hr₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one hr₂_pos).mpr hr₁₂
    have hpt : (1 - t) • (0 : E) + t • (r₂ • ω) = r₁ • ω := by
      simp only [smul_zero, zero_add, smul_smul, t, div_mul_cancel₀ _ hr₂_pos.ne']
    have hzero_top : G₂ 0 ≠ ⊤ := by simp [hzero]
    have hcv := TauCeti.le_coe_of_convex_epigraph hconv hzero_top hr₂_top
      (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
    rw [hpt, hzero, EReal.toReal_zero, mul_zero, zero_add] at hcv
    have hr₂_nn : 0 ≤ (G₂ (r₂ • ω)).toReal := EReal.toReal_nonneg (hnn (r₂ • ω))
    have hle_real : t * (G₂ (r₂ • ω)).toReal ≤ (G₂ (r₂ • ω)).toReal :=
      mul_le_of_le_one_left hr₂_nn ht1
    exact hcv.trans (by
      rw [← EReal.coe_toReal hr₂_top (hbot (r₂ • ω)), EReal.coe_le_coe_iff]
      exact hle_real)
  have hG₁_step := (isRadialDominated_iff.mp hG₁) ω hω hr₁ hr₁₂
  calc (G₁ (r₁ • ω) + G₂ (r₁ • ω)) + ((ψ r₂ - ψ r₁ : ℝ) : EReal)
      = (G₁ (r₁ • ω) + ((ψ r₂ - ψ r₁ : ℝ) : EReal)) + G₂ (r₁ • ω) := add_right_comm _ _ _
    _ ≤ G₁ (r₂ • ω) + G₂ (r₂ • ω) := add_le_add hG₁_step hG₂_mono

/-- Radial `ψ`-dominance is preserved under adding the characteristic indicator of a set `C`
star-shaped at `0` (`StarConvex ℝ (0 : E) C`). -/
theorem IsRadialDominated.add_charIndicator {ψ : ℝ → ℝ} {G₁ : E → EReal}
    (hG₁ : IsRadialDominated ψ G₁) {C : Set E} (hC : StarConvex ℝ (0 : E) C) :
    IsRadialDominated ψ (fun x ↦ G₁ x + VariationalAnalysis.charIndicator C x) := by
  intro ω hω r₁ r₂ hr₁ hr₁₂
  have hind : VariationalAnalysis.charIndicator C (r₁ • ω) ≤
      VariationalAnalysis.charIndicator C (r₂ • ω) := by
    by_cases hr₂C : r₂ • ω ∈ C
    · rcases eq_or_lt_of_le (hr₁.trans hr₁₂) with hr₂_zero | hr₂_pos
      · subst hr₂_zero
        have hr₁_zero : r₁ = 0 := le_antisymm hr₁₂ hr₁
        subst hr₁_zero
        simp
      · have hsmul : r₁ • ω = (r₁ / r₂) • (r₂ • ω) := by
          rw [smul_smul, div_mul_cancel₀ _ hr₂_pos.ne']
        have hr₁C : r₁ • ω ∈ C := by
          rw [hsmul]
          exact hC.smul_mem hr₂C (div_nonneg hr₁ hr₂_pos.le) ((div_le_one hr₂_pos).mpr hr₁₂)
        simp [hr₁C, hr₂C]
    · simp [hr₂C]
  have hG₁_step := (isRadialDominated_iff.mp hG₁) ω hω hr₁ hr₁₂
  calc (G₁ (r₁ • ω) + VariationalAnalysis.charIndicator C (r₁ • ω)) +
        ((ψ r₂ - ψ r₁ : ℝ) : EReal)
      = (G₁ (r₁ • ω) + ((ψ r₂ - ψ r₁ : ℝ) : EReal)) +
          VariationalAnalysis.charIndicator C (r₁ • ω) := add_right_comm _ _ _
    _ ≤ G₁ (r₂ • ω) + VariationalAnalysis.charIndicator C (r₂ • ω) :=
        add_le_add hG₁_step hind

/-- Radial `ψ`-dominance is preserved under adding the characteristic indicator of a set `C`
closed under `[0, 1]`-rescalings toward `0`. -/
theorem IsRadialDominated.add_charIndicator_of_smul_mem {ψ : ℝ → ℝ} {G₁ : E → EReal}
    (hG₁ : IsRadialDominated ψ G₁) {C : Set E}
    (hC : ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → t • x ∈ C) :
    IsRadialDominated ψ (fun x ↦ G₁ x + VariationalAnalysis.charIndicator C x) :=
  hG₁.add_charIndicator (starConvex_zero_iff.mpr hC)

end Stability

/-! ### Concrete Non-Vacuity Witnesses -/

section SanityWitnesses

private lemma isRadialDominated_half_mul_sq_coe {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) :
    IsRadialDominated (fun r ↦ (μ / 2) * r ^ 2)
      (fun x : E ↦ ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have hsc : VariationalAnalysis.IsStronglyConvexWith μ
      (fun x : E ↦ ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    have heq : (fun x : E ↦ μ / 2 * ‖x‖ ^ 2 - μ / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; ring
    rw [heq]
    exact convexOn_const 0 convex_univ
  refine isRadialDominated_half_mul_sq_of_isStronglyConvexWith hsc (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (isMinOn_univ_iff.mpr fun x ↦ ?_)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    EReal.coe_zero, EReal.coe_nonneg]
  positivity

/-- On any inner product space, the quadratic potential `(μ / 2) * ‖x‖ ^ 2` (`0 ≤ μ`) plus the
indicator of the closed ball `Metric.closedBall 0 R` (`0 ≤ R`) satisfies radial
`(μ / 2) * r ^ 2`-dominance. -/
theorem isRadialDominated_half_mul_sq_add_charIndicator_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ R : ℝ} (hμ : 0 ≤ μ) (hR : 0 ≤ R) :
    IsRadialDominated (fun r ↦ (μ / 2) * r ^ 2)
      (fun x : E ↦
        ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) R) x) :=
  (isRadialDominated_half_mul_sq_coe hμ).add_charIndicator
    ((convex_closedBall (0 : E) R).starConvex (Metric.mem_closedBall_self hR))

/-- On any inner product space, adding the nonnegative convex norm term `‖x‖` and the closed-ball
indicator to `(μ / 2) * ‖x‖ ^ 2` (`0 ≤ μ`, `0 ≤ R`) preserves radial `(μ / 2) * r ^ 2`-dominance.
-/
theorem isRadialDominated_half_mul_sq_add_norm_add_charIndicator_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ R : ℝ} (hμ : 0 ≤ μ) (hR : 0 ≤ R) :
    IsRadialDominated (fun r ↦ (μ / 2) * r ^ 2)
      (fun x : E ↦
        (((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + (‖x‖ : EReal)) +
          VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) R) x) := by
  have hconv_norm : Convex ℝ {p : E × ℝ | (‖p.1‖ : EReal) ≤ (p.2 : EReal)} := by
    have hnorm : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖) := convexOn_norm convex_univ
    convert hnorm.convex_epigraph using 1
    ext ⟨x, t⟩
    simp [EReal.coe_le_coe_iff]
  have hadd := (isRadialDominated_half_mul_sq_coe hμ).add_convex (fun _ ↦ EReal.coe_ne_bot _)
    (fun x ↦ EReal.coe_nonneg.mpr (norm_nonneg x)) hconv_norm (by simp)
  exact hadd.add_charIndicator ((convex_closedBall (0 : E) R).starConvex
    (Metric.mem_closedBall_self hR))

end SanityWitnesses

end Papers.arxiv_2607_08670
