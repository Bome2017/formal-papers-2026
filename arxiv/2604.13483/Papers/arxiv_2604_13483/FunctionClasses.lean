/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvex
public import PaperLib.Optimization.PseudoConvex
public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Function Classes Contained in Broximal Alignment

Shows that several classical non-convex function classes belong to the Euclidean Broximal
Aligned class $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for every radius $t > 0$:

1. **Quasiconvexity**: sublevel-set characterization of quasiconvexity and inclusion of proper,
   lower semicontinuous, strictly quasiconvex functions with nonempty minimizer set in
   $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$.
2. **Pseudoconvexity**: inclusion of differentiable pseudoconvex functions with nonempty
   minimizer set in $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$.
3. **Generalized pseudoconvexity**: extension to nondifferentiable proper lower semicontinuous
   functions equipped with an abstract generalized subdifferential satisfying local-minimum
   stationarity and ball-minimization normal-cone optimality.
4. **Quasar convexity**: self-contained proof of the segment inequality for $\zeta$-quasar
   convex functions, the affine line-projection ordering lemma, and inclusion of $\zeta$-quasar
   convex functions in $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$.

## Main declarations

- `lineProj`, `lineProj_def`: orthogonal projection onto the affine line through two points.
- `convex_sublevel_le_of_quasiconvex`, `convex_sublevel_lt_of_quasiconvex`,
  `quasiconvexOn_univ_iff_convex_sublevel_le`: sublevel-set convexity characterization.
- `inBroximalAligned_of_strictQuasiconvexOn`, `inBroximalAligned_of_strictQuasiconvexOn_univ`:
  inclusion of strictly quasiconvex functions in $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$.
- `inBroximalAligned_of_isPseudoConvex`: inclusion of differentiable pseudoconvex functions.
- `IsGeneralizedSubdifferential`, `IsGeneralizedPseudoconvex`,
  `isGeneralizedPseudoconvex_singleton_gradient_iff`,
  `isGeneralizedSubdifferential_singleton_gradient`,
  `inBroximalAligned_of_isGeneralizedPseudoconvex`: generalized pseudoconvexity framework and
  inclusion in $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$.
- `IsQuasarConvex`, `quasarConvex_segment_le`, `quasarConvex_line_proj`,
  `inBroximalAligned_of_isQuasarConvex`: $\zeta$-quasar convexity, its segment inequality,
  line-projection lemma, and inclusion in $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Section 5.2 & Appendix C.3 (`\label{def:quasiconvex}`,
  Remark): `convex_sublevel_le_of_quasiconvex`,
  `convex_sublevel_lt_of_quasiconvex`, `quasiconvexOn_univ_iff_convex_sublevel_le`,
  `inBroximalAligned_of_strictQuasiconvexOn`, `inBroximalAligned_of_strictQuasiconvexOn_univ`.
- Section 5.3 & Appendix C.4:
  `inBroximalAligned_of_isPseudoConvex`.
- Appendix C.4.1 (`\label{as:gen-pseu-convx}`, Remark, Lemma):
  `IsGeneralizedSubdifferential`, `IsGeneralizedPseudoconvex`,
  `isGeneralizedPseudoconvex_singleton_gradient_iff`,
  `isGeneralizedSubdifferential_singleton_gradient`,
  `inBroximalAligned_of_isGeneralizedPseudoconvex`.
- Section 5.4 & Appendix C.5 (`\QUASARCONVDEF`):
  `IsQuasarConvex`, `quasarConvex_segment_le`, `lineProj`, `quasarConvex_line_proj`,
  `inBroximalAligned_of_isQuasarConvex`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

/-! ### Auxiliary Helpers and Affine Line Projection -/

section Helpers

variable {d : ℕ}

private lemma isProperPotential_coe (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) :=
  VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

private lemma lowerSemicontinuous_coe_of_differentiable {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : Differentiable ℝ f) :
    LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
  (continuous_coe_real_ereal.comp hdiff.continuous).lowerSemicontinuous

private lemma not_mem_globalMinimizers_of_not_mem_add_xBall {X : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x u : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : x ∉ globalMinimizers f + xBall X 0 t) (hu : u ∈ xBall X x t) :
    u ∉ globalMinimizers f := by
  intro hmin
  exact hx (mem_globalMinimizers_add_xBall_iff.mpr ⟨u, hmin, hu⟩)

private lemma not_mem_xBall_of_mem_globalMinimizers_of_not_mem_add {X : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x xStar : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : x ∉ globalMinimizers f + xBall X 0 t) (hxStar : xStar ∈ globalMinimizers f) :
    xStar ∉ xBall X x t := by
  intro hball
  exact hx (mem_globalMinimizers_add_xBall_iff.mpr ⟨xStar, hxStar, hball⟩)

private lemma apply_lt_of_mem_globalMinimizers_of_not_mem {E : Type*} {f : E → EReal} {xStar u : E}
    (hxStar : xStar ∈ globalMinimizers f) (hu : u ∉ globalMinimizers f) :
    f xStar < f u := by
  rw [mem_globalMinimizers_iff] at hxStar hu
  by_contra hle
  push Not at hle
  exact hu ⟨ne_top_of_le_ne_top hxStar.1 hle, fun y ↦ hle.trans (hxStar.2 y)⟩

/-- Orthogonal projection of $x$ onto the affine line passing through $u$ and $v$, given by
$\Pi_{u,v}(x) = u + \frac{\langle x - u, v - u \rangle}{\|v - u\|^2} (v - u)$. -/
noncomputable def lineProj (u v x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u + (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u)

/-- Definitional unfolding of `lineProj`. -/
theorem lineProj_def (u v x : EuclideanSpace ℝ (Fin d)) :
    lineProj u v x = u + (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u) := by rfl

private lemma inner_sub_lineProj_eq_zero {u v x : EuclideanSpace ℝ (Fin d)} (huv : u ≠ v) :
    ⟪x - lineProj u v x, v - u⟫ = 0 := by
  have hne : ‖v - u‖ ^ 2 ≠ 0 := by
    have hv : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsub : x - lineProj u v x = (x - u) - (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u) := by
    rw [lineProj_def]
    abel
  rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hne, sub_self]

private lemma norm_sub_sq_eq_add_lineProj {u v x : EuclideanSpace ℝ (Fin d)} (huv : u ≠ v) :
    ‖x - u‖ ^ 2 =
      ‖x - lineProj u v x‖ ^ 2 + (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2) ^ 2 * ‖v - u‖ ^ 2 := by
  let α : ℝ := ⟪x - u, v - u⟫ / ‖v - u‖ ^ 2
  have hsplit : x - u = (x - lineProj u v x) + α • (v - u) := by
    rw [lineProj_def]
    dsimp [α]
    abel
  have horth : ⟪x - lineProj u v x, α • (v - u)⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_lineProj_eq_zero huv, mul_zero]
  calc
    ‖x - u‖ ^ 2 = ‖(x - lineProj u v x) + α • (v - u)‖ ^ 2 := by rw [hsplit]
    _ = ‖x - lineProj u v x‖ ^ 2 + 2 * ⟪x - lineProj u v x, α • (v - u)⟫ +
        ‖α • (v - u)‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖x - lineProj u v x‖ ^ 2 + α ^ 2 * ‖v - u‖ ^ 2 := by
      rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma norm_sub_second_sq_eq_add_lineProj {u v x : EuclideanSpace ℝ (Fin d)} (huv : u ≠ v) :
    ‖x - v‖ ^ 2 =
      ‖x - lineProj u v x‖ ^ 2 + (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2 - 1) ^ 2 * ‖v - u‖ ^ 2 := by
  let α : ℝ := ⟪x - u, v - u⟫ / ‖v - u‖ ^ 2
  have hsplit : x - v = (x - lineProj u v x) + (α - 1) • (v - u) := by
    rw [lineProj_def]
    dsimp [α]
    module
  have horth : ⟪x - lineProj u v x, (α - 1) • (v - u)⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_lineProj_eq_zero huv, mul_zero]
  calc
    ‖x - v‖ ^ 2 = ‖(x - lineProj u v x) + (α - 1) • (v - u)‖ ^ 2 := by rw [hsplit]
    _ = ‖x - lineProj u v x‖ ^ 2 + 2 * ⟪x - lineProj u v x, (α - 1) • (v - u)⟫ +
        ‖(α - 1) • (v - u)‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖x - lineProj u v x‖ ^ 2 + (α - 1) ^ 2 * ‖v - u‖ ^ 2 := by
      rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma lineProj_mem_xBall_one {u v x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (huv : u ≠ v)
    (hu : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t) :
    lineProj u v x ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := by
  rw [mem_xBall_iff, xNorm_one] at hu ⊢
  rw [norm_sub_rev] at hu ⊢
  have hpyth := norm_sub_sq_eq_add_lineProj (x := x) huv
  have hnonneg : 0 ≤ (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2) ^ 2 * ‖v - u‖ ^ 2 := by positivity
  have hsq : ‖x - lineProj u v x‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by linarith
  have hle : ‖x - lineProj u v x‖ ≤ ‖x - u‖ := by
    nlinarith [norm_nonneg (x - lineProj u v x), norm_nonneg (x - u)]
  exact hle.trans hu

private lemma lineProj_coeff_lt_one {u v x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (huv : u ≠ v)
    (hu : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t)
    (hv : v ∉ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t) :
    ⟪x - u, v - u⟫ / ‖v - u‖ ^ 2 < 1 := by
  rw [mem_xBall_iff, xNorm_one, norm_sub_rev] at hu hv
  push Not at hv
  have ht0 : 0 ≤ t := (norm_nonneg (x - u)).trans hu
  have hvu_pos : 0 < ‖v - u‖ ^ 2 := by
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    positivity
  by_contra hge
  push Not at hge
  have hcoeff : (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2 - 1) ^ 2 < (⟪x - u, v - u⟫ / ‖v - u‖ ^ 2) ^ 2 := by
    nlinarith
  have hmul := mul_lt_mul_of_pos_right hcoeff hvu_pos
  have hpyth1 := norm_sub_sq_eq_add_lineProj (x := x) huv
  have hpyth2 := norm_sub_second_sq_eq_add_lineProj (x := x) huv
  have hlt : ‖x - v‖ ^ 2 < ‖x - u‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x - u), norm_nonneg (x - v)]

end Helpers

/-! ### 1. Quasiconvexity -/

section Quasiconvexity

/-- Every non-strict sublevel set $\{u : f(u) \le f(x)\}$ of a globally quasiconvex function is
convex. -/
theorem convex_sublevel_le_of_quasiconvex {E β : Type*} [AddCommMonoid E] [Module ℝ E]
    [LinearOrder β] {f : E → β} (hf : QuasiconvexOn ℝ Set.univ f) (x : E) :
    Convex ℝ {u | f u ≤ f x} := by
  rw [quasiconvexOn_iff_le_max] at hf
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  exact (hf.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab).trans (max_le hu₁ hu₂)

/-- Every strict sublevel set $\{u : f(u) < f(x)\}$ of a globally quasiconvex function is
convex. -/
theorem convex_sublevel_lt_of_quasiconvex {E β : Type*} [AddCommMonoid E] [Module ℝ E]
    [LinearOrder β] {f : E → β} (hf : QuasiconvexOn ℝ Set.univ f) (x : E) :
    Convex ℝ {u | f u < f x} := by
  simpa using hf.convex_lt (f x)

/-- A function is globally quasiconvex if and only if every sublevel set $\{u : f(u) \le f(x)\}$
is convex. -/
theorem quasiconvexOn_univ_iff_convex_sublevel_le {E β : Type*} [AddCommMonoid E] [Module ℝ E]
    [LinearOrder β] {f : E → β} :
    QuasiconvexOn ℝ Set.univ f ↔ ∀ x, Convex ℝ {u | f u ≤ f x} := by
  constructor
  · exact convex_sublevel_le_of_quasiconvex
  · intro h
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    rcases le_total (f u₁) (f u₂) with hle | hle
    · rw [max_eq_right hle]
      exact h u₂ hle le_rfl ha hb hab
    · rw [max_eq_left hle]
      exact h u₁ le_rfl hle ha hb hab

/-- Any proper, lower semicontinuous function with nonempty global minimizer set that is strictly
quasiconvex on its effective domain belongs to $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for
every $t > 0$. -/
theorem inBroximalAligned_of_strictQuasiconvexOn {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f)
    (hmin : (globalMinimizers f).Nonempty)
    (hsqc : StrictQuasiconvexOn ℝ (effDom f) f)
    {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t f := by
  obtain ⟨xStar, hxStar⟩ := hmin
  have hxStar_dom : xStar ∈ effDom f := globalMinimizers_subset_effDom f hxStar
  rw [inBroximalAligned_iff]
  refine ⟨hprop, hlsc, ?_, ?_⟩
  · rw [satisfiesAs1_iff]
    refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar, fun x hx u hu ↦ ?_⟩⟩
    rw [xInner_one]
    have hu_mem : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := (mem_brox_iff.mp hu).1
    have hu_dom : u ∈ effDom f := mem_effDom_of_mem_brox ht.le hx.1 hu
    have hu_not_min : u ∉ globalMinimizers f :=
      not_mem_globalMinimizers_of_not_mem_add_xBall hx.2 hu_mem
    have hxStar_not_ball : xStar ∉ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t :=
      not_mem_xBall_of_mem_globalMinimizers_of_not_mem_add hx.2 hxStar
    have huv : u ≠ xStar := fun heq ↦ hu_not_min (heq ▸ hxStar)
    have hlt_val : f xStar < f u :=
      apply_lt_of_mem_globalMinimizers_of_not_mem hxStar hu_not_min
    by_contra hpos
    push Not at hpos
    have hvu_pos : 0 < ‖xStar - u‖ ^ 2 := by
      have hne : xStar - u ≠ 0 := sub_ne_zero.mpr huv.symm
      positivity
    let α : ℝ := ⟪x - u, xStar - u⟫ / ‖xStar - u‖ ^ 2
    have hα_pos : 0 < α := div_pos hpos hvu_pos
    have hα_lt : α < 1 := lineProj_coeff_lt_one huv hu_mem hxStar_not_ball
    have hp_mem : lineProj u xStar x ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t :=
      lineProj_mem_xBall_one huv hu_mem
    have hfu_le : f u ≤ f (lineProj u xStar x) := (mem_brox_iff.mp hu).2 _ hp_mem
    have hp_comb : lineProj u xStar x = (1 - α) • u + α • xStar := by
      rw [lineProj_def]
      dsimp [α]
      module
    have hstrict :=
      (strictQuasiconvexOn_iff.mp hsqc).2 hu_dom hxStar_dom huv
        (sub_pos.mpr hα_lt) hα_pos (sub_add_cancel 1 α)
    rw [← hp_comb, max_eq_left hlt_val.le] at hstrict
    exact not_lt_of_ge hfu_le hstrict
  · rw [satisfiesAs2_iff]
    intro x hx_dom hbrox
    by_contra hx_not_min
    have hx_brox : x ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t f x := by
      rw [hbrox]
      exact mem_singleton x
    have hx_ne : x ≠ xStar := fun heq ↦ hx_not_min (heq ▸ hxStar)
    have hnorm_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    let lam : ℝ := min (1 / 2) (t / (2 * ‖x - xStar‖))
    have hlam_pos : 0 < lam := by
      exact lt_min (by norm_num) (div_pos ht (by positivity))
    have hlam_lt : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : EuclideanSpace ℝ (Fin d) := (1 - lam) • x + lam • xStar
    have hz_ball : z ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := by
      rw [mem_xBall_iff, xNorm_one]
      have hsub : z - x = lam • (xStar - x) := by
        dsimp [z]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, norm_sub_rev]
      have hle_half : lam ≤ t / (2 * ‖x - xStar‖) := min_le_right _ _
      have h1 : lam * ‖x - xStar‖ ≤ t / (2 * ‖x - xStar‖) * ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right hle_half hnorm_pos.le
      have h2 : t / (2 * ‖x - xStar‖) * ‖x - xStar‖ = t / 2 := by
        field_simp [hnorm_pos.ne']
      linarith
    have hfx_le : f x ≤ f z := (mem_brox_iff.mp hx_brox).2 z hz_ball
    have hlt_val : f xStar < f x :=
      apply_lt_of_mem_globalMinimizers_of_not_mem hxStar hx_not_min
    have hstrict :=
      (strictQuasiconvexOn_iff.mp hsqc).2 hx_dom hxStar_dom hx_ne
        (sub_pos.mpr hlam_lt) hlam_pos (sub_add_cancel 1 lam)
    rw [max_eq_left hlt_val.le] at hstrict
    exact not_lt_of_ge hfx_le hstrict

/-- Corollary of `inBroximalAligned_of_strictQuasiconvexOn` for functions that are strictly
quasiconvex on the entire ambient space $\mathbb{R}^d$. -/
theorem inBroximalAligned_of_strictQuasiconvexOn_univ {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f)
    (hmin : (globalMinimizers f).Nonempty)
    (hsqc : StrictQuasiconvexOn ℝ Set.univ f)
    {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t f := by
  have hdom_conv : Convex ℝ (effDom f) := by
    have hlt := hsqc.quasiconvexOn.convex_lt ⊤
    have heq : {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) | f x < ⊤} = effDom f := by
      ext x
      simp [lt_top_iff_ne_top]
    rwa [heq] at hlt
  exact inBroximalAligned_of_strictQuasiconvexOn hprop hlsc hmin
    (Convex.strictQuasiconvexOn_restrict hsqc (Set.subset_univ _) hdom_conv) ht

end Quasiconvexity

/-! ### 2. Pseudoconvexity -/

section Pseudoconvexity

/-- Any differentiable pseudoconvex function $f : \mathbb{R}^d \to \mathbb{R}$ with nonempty
global minimizer set belongs to $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for every $t > 0$. -/
theorem inBroximalAligned_of_isPseudoConvex {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : Differentiable ℝ f)
    (hmin : (globalMinimizers (fun z ↦ (f z : EReal))).Nonempty)
    (hpc : Optimization.IsPseudoConvex f (gradient f))
    {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) := by
  have hstat_min : ∀ y, gradient f y = 0 → y ∈ globalMinimizers (fun z ↦ (f z : EReal)) := by
    intro y hy
    exact mem_globalMinimizers_coe_iff.mpr fun z ↦
      (Optimization.isPseudoConvex_iff.mp hpc) y z (by simp [hy])
  obtain ⟨xStar, hxStar⟩ := hmin
  rw [inBroximalAligned_iff]
  refine ⟨isProperPotential_coe f, lowerSemicontinuous_coe_of_differentiable hdiff, ?_, ?_⟩
  · rw [satisfiesAs1_iff]
    refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar, fun x hx u hu ↦ ?_⟩⟩
    rw [xInner_one]
    have hu_mem : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := (mem_brox_iff.mp hu).1
    have hu_not_min : u ∉ globalMinimizers (fun z ↦ (f z : EReal)) :=
      not_mem_globalMinimizers_of_not_mem_add_xBall hx.2 hu_mem
    have hgrad_ne : gradient f u ≠ 0 := fun h0 ↦ hu_not_min (hstat_min u h0)
    have hnc : -(gradient f u) ∈
        Optimization.normalCone (xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t) u :=
      neg_gradient_mem_normalCone_of_mem_brox posDef_one hu (hdiff u)
    have hnorm_le : ‖x - u‖ ≤ t := by
      rw [mem_xBall_iff, xNorm_one, norm_sub_rev] at hu_mem
      exact hu_mem
    have hnorm_eq : ‖x - u‖ = t := by
      rcases lt_or_eq_of_le hnorm_le with hlt | heq
      · exfalso
        have hcone := normalCone_xBall_eq_of_lt (posDef_one (d := d))
          (by simpa [xNorm_one] using hlt)
        rw [hcone, mem_singleton_iff, neg_eq_zero] at hnc
        exact hgrad_ne hnc
      · exact heq
    rw [normalCone_xBall_one_eq_of_eq ht hnorm_eq] at hnc
    obtain ⟨c, hc0, hgeq⟩ := hnc
    have hgrad_eq : gradient f u = c • (x - u) := by
      calc
        gradient f u = -(-(gradient f u)) := (neg_neg _).symm
        _ = -(c • (u - x)) := by rw [hgeq]
        _ = c • (x - u) := by rw [← smul_neg, neg_sub]
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc0 with rfl | hpos
      · exfalso
        rw [zero_smul] at hgrad_eq
        exact hgrad_ne hgrad_eq
      · exact hpos
    by_contra hpos
    push Not at hpos
    have hinner_nonneg : 0 ≤ ⟪gradient f u, xStar - u⟫ := by
      rw [hgrad_eq, real_inner_smul_left]
      exact (mul_pos hc_pos hpos).le
    have hfu_le : f u ≤ f xStar := (Optimization.isPseudoConvex_iff.mp hpc) u xStar hinner_nonneg
    have hlt_val : (f xStar : EReal) < (f u : EReal) :=
      apply_lt_of_mem_globalMinimizers_of_not_mem (f := fun z ↦ (f z : EReal)) hxStar hu_not_min
    exact not_lt_of_ge hfu_le (EReal.coe_lt_coe_iff.mp hlt_val)
  · rw [satisfiesAs2_iff]
    intro x _ hbrox
    have hx_brox : x ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) x := by
      rw [hbrox]
      exact mem_singleton x
    have hnc : -(gradient f x) ∈
        Optimization.normalCone (xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t) x :=
      neg_gradient_mem_normalCone_of_mem_brox posDef_one hx_brox (hdiff x)
    have hcone := normalCone_xBall_eq_of_lt (posDef_one (d := d))
      (x := x) (y := x) (t := t) (by simpa [xNorm_one] using ht)
    rw [hcone, mem_singleton_iff, neg_eq_zero] at hnc
    exact hstat_min x hnc

end Pseudoconvexity

/-! ### 3. Generalized Pseudoconvexity -/

section GeneralizedPseudoconvexity

variable {d : ℕ}

/-- An abstract generalized subdifferential map `subdiff` for an extended-real function $f$ under
the $\mathbf{X}$-weighted geometry: it contains $0$ at every local minimizer in $\mathrm{dom}(f)$,
and for every $t > 0$, $x \in \mathrm{dom}(f)$, and $u \in \mathrm{brox}^t_f(x)$, there exists
$g \in \mathrm{subdiff}(u)$ with $-g \in \mathcal{N}_{\mathcal{B}_{\mathbf{X}}(x, t)}(u)$. -/
def IsGeneralizedSubdifferential (X : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal)
    (subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ effDom f, IsLocalMin f x → (0 : EuclideanSpace ℝ (Fin d)) ∈ subdiff x) ∧
    (∀ t > 0, ∀ x ∈ effDom f, ∀ u ∈ brox X t f x,
      ∃ g ∈ subdiff u, -g ∈ Optimization.normalCone (xBall X x t) u)

/-- Definitional unfolding of `IsGeneralizedSubdifferential`. -/
theorem isGeneralizedSubdifferential_def (X : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal)
    (subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    IsGeneralizedSubdifferential X f subdiff =
      ((∀ x ∈ effDom f, IsLocalMin f x → (0 : EuclideanSpace ℝ (Fin d)) ∈ subdiff x) ∧
        (∀ t > 0, ∀ x ∈ effDom f, ∀ u ∈ brox X t f x,
          ∃ g ∈ subdiff u, -g ∈ Optimization.normalCone (xBall X x t) u)) := by rfl

/-- Characterization of `IsGeneralizedSubdifferential`. -/
@[simp]
theorem isGeneralizedSubdifferential_iff {X : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    {subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))} :
    IsGeneralizedSubdifferential X f subdiff ↔
      (∀ x ∈ effDom f, IsLocalMin f x → (0 : EuclideanSpace ℝ (Fin d)) ∈ subdiff x) ∧
        (∀ t > 0, ∀ x ∈ effDom f, ∀ u ∈ brox X t f x,
          ∃ g ∈ subdiff u, -g ∈ Optimization.normalCone (xBall X x t) u) := by rfl

/-- Generalized pseudoconvexity of $f$ with respect to a generalized subdifferential map
`subdiff`: for all $x, y \in \mathrm{dom}(f)$, if there exists $g \in \mathrm{subdiff}(x)$ with
$\langle g, y - x \rangle \ge 0$, then $f(x) \le f(y)$. -/
def IsGeneralizedPseudoconvex (f : EuclideanSpace ℝ (Fin d) → EReal)
    (subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ effDom f, ∀ y ∈ effDom f, (∃ g ∈ subdiff x, 0 ≤ ⟪g, y - x⟫) → f x ≤ f y

/-- Definitional unfolding of `IsGeneralizedPseudoconvex`. -/
theorem isGeneralizedPseudoconvex_def (f : EuclideanSpace ℝ (Fin d) → EReal)
    (subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    IsGeneralizedPseudoconvex f subdiff =
      (∀ x ∈ effDom f, ∀ y ∈ effDom f, (∃ g ∈ subdiff x, 0 ≤ ⟪g, y - x⟫) → f x ≤ f y) := by rfl

/-- Characterization of `IsGeneralizedPseudoconvex`. -/
@[simp]
theorem isGeneralizedPseudoconvex_iff {f : EuclideanSpace ℝ (Fin d) → EReal}
    {subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))} :
    IsGeneralizedPseudoconvex f subdiff ↔
      ∀ x ∈ effDom f, ∀ y ∈ effDom f, (∃ g ∈ subdiff x, 0 ≤ ⟪g, y - x⟫) → f x ≤ f y := by rfl

/-- In the differentiable setting with singleton gradient map $x \mapsto \{\nabla f(x)\}$,
generalized pseudoconvexity reduces to standard pseudoconvexity. -/
theorem isGeneralizedPseudoconvex_singleton_gradient_iff (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGeneralizedPseudoconvex (fun z ↦ (f z : EReal)) (fun x ↦ {gradient f x}) ↔
      Optimization.IsPseudoConvex f (gradient f) := by
  simp [isGeneralizedPseudoconvex_iff, Optimization.isPseudoConvex_iff]

/-- For a differentiable function $f : \mathbb{R}^d \to \mathbb{R}$ and any positive definite
matrix $\mathbf{X}$, the singleton gradient map $x \mapsto \{\nabla f(x)\}$ satisfies the
generalized subdifferential axioms. -/
theorem isGeneralizedSubdifferential_singleton_gradient {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosDef) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f) :
    IsGeneralizedSubdifferential X (fun z ↦ (f z : EReal)) (fun x ↦ {gradient f x}) := by
  rw [isGeneralizedSubdifferential_iff]
  refine ⟨fun x _ hloc ↦ ?_, fun t _ x _ u hu ↦ ?_⟩
  · have hloc_real : IsLocalMin f x :=
      hloc.mono fun y hy ↦ EReal.coe_le_coe_iff.mp hy
    have hf0 := hloc_real.hasFDerivAt_eq_zero (hdiff x).hasGradientAt.hasFDerivAt
    have hgrad0 : gradient f x = 0 :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).map_eq_zero_iff.mp hf0
    simp [hgrad0]
  · exact ⟨gradient f u, mem_singleton _, neg_gradient_mem_normalCone_of_mem_brox hX hu (hdiff u)⟩

/-- Any proper, lower semicontinuous function with nonempty global minimizer set that is
generalized pseudoconvex with respect to a Euclidean generalized subdifferential belongs to
$\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for every $t > 0$. -/
theorem inBroximalAligned_of_isGeneralizedPseudoconvex
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    {subdiff : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f)
    (hmin : (globalMinimizers f).Nonempty)
    (hsub : IsGeneralizedSubdifferential (1 : Matrix (Fin d) (Fin d) ℝ) f subdiff)
    (hgpc : IsGeneralizedPseudoconvex f subdiff)
    {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t f := by
  have hzero_min : ∀ y ∈ effDom f, (0 : EuclideanSpace ℝ (Fin d)) ∈ subdiff y →
      y ∈ globalMinimizers f := by
    intro y hy_dom h0
    rw [mem_globalMinimizers_iff]
    refine ⟨mem_effDom_iff.mp hy_dom, fun z ↦ ?_⟩
    by_cases hz : f z = ⊤
    · rw [hz]
      exact le_top
    · have hz_dom : z ∈ effDom f := mem_effDom_iff.mpr hz
      exact (isGeneralizedPseudoconvex_iff.mp hgpc) y hy_dom z hz_dom ⟨0, h0, by simp⟩
  obtain ⟨xStar, hxStar⟩ := hmin
  have hxStar_dom : xStar ∈ effDom f := globalMinimizers_subset_effDom f hxStar
  rw [inBroximalAligned_iff]
  refine ⟨hprop, hlsc, ?_, ?_⟩
  · rw [satisfiesAs1_iff]
    refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar, fun x hx u hu ↦ ?_⟩⟩
    rw [xInner_one]
    have hu_mem : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := (mem_brox_iff.mp hu).1
    have hu_dom : u ∈ effDom f := mem_effDom_of_mem_brox ht.le hx.1 hu
    have hu_not_min : u ∉ globalMinimizers f :=
      not_mem_globalMinimizers_of_not_mem_add_xBall hx.2 hu_mem
    have hlt_val : f xStar < f u :=
      apply_lt_of_mem_globalMinimizers_of_not_mem hxStar hu_not_min
    have hneg_all : ∀ g ∈ subdiff u, ⟪g, xStar - u⟫ < 0 := by
      intro g hg
      by_contra hge
      push Not at hge
      have hle := (isGeneralizedPseudoconvex_iff.mp hgpc) u hu_dom xStar hxStar_dom ⟨g, hg, hge⟩
      exact not_lt_of_ge hle hlt_val
    obtain ⟨g, hg_mem, hg_nc⟩ :=
      (isGeneralizedSubdifferential_iff.mp hsub).2 t ht x hx.1 u hu
    have hg_lt : ⟪g, xStar - u⟫ < 0 := hneg_all g hg_mem
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hg_lt
      exact lt_irrefl 0 hg_lt
    have hnorm_le : ‖x - u‖ ≤ t := by
      rw [mem_xBall_iff, xNorm_one, norm_sub_rev] at hu_mem
      exact hu_mem
    have hnorm_eq : ‖x - u‖ = t := by
      rcases lt_or_eq_of_le hnorm_le with hlt | heq
      · exfalso
        have hcone := normalCone_xBall_eq_of_lt (posDef_one (d := d))
          (by simpa [xNorm_one] using hlt)
        rw [hcone, mem_singleton_iff, neg_eq_zero] at hg_nc
        exact hg_ne hg_nc
      · exact heq
    rw [normalCone_xBall_one_eq_of_eq ht hnorm_eq] at hg_nc
    obtain ⟨c, hc0, hgeq⟩ := hg_nc
    have hg_eq : g = c • (x - u) := by
      calc
        g = -(-g) := (neg_neg g).symm
        _ = -(c • (u - x)) := by rw [hgeq]
        _ = c • (x - u) := by rw [← smul_neg, neg_sub]
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc0 with rfl | hpos
      · exfalso
        rw [zero_smul] at hg_eq
        exact hg_ne hg_eq
      · exact hpos
    rw [hg_eq, real_inner_smul_left] at hg_lt
    have hinner_neg : ⟪x - u, xStar - u⟫ < 0 :=
      (mul_neg_iff.mp hg_lt).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt.mpr hc_pos.le))
    exact hinner_neg.le
  · rw [satisfiesAs2_iff]
    intro x hx_dom hbrox
    have hx_brox : x ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t f x := by
      rw [hbrox]
      exact mem_singleton x
    have hloc : IsLocalMin f x := by
      have hnhds : xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t ∈ 𝓝 x := by
        rw [xBall_one]
        exact Metric.closedBall_mem_nhds x ht
      exact Filter.mem_of_superset hnhds fun y hy ↦ (mem_brox_iff.mp hx_brox).2 y hy
    exact hzero_min x hx_dom ((isGeneralizedSubdifferential_iff.mp hsub).1 x hx_dom hloc)

end GeneralizedPseudoconvexity

/-! ### 4. Quasar Convexity -/

section QuasarConvexity

variable {d : ℕ}

/-- A differentiable function $f : \mathbb{R}^d \to \mathbb{R}$ is $\zeta$-quasar convex with
respect to a global minimizer $x_\star$ ($\zeta \in (0, 1]$) if
$f(x) - f(x_\star) \le \frac{1}{\zeta} \langle \nabla f(x), x - x_\star \rangle$
for all $x \in \mathbb{R}^d$. -/
def IsQuasarConvex (ζ : ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < ζ ∧ ζ ≤ 1 ∧ (∀ x, f xStar ≤ f x) ∧
    ∀ x, f x - f xStar ≤ (1 / ζ) * ⟪gradient f x, x - xStar⟫

/-- Definitional unfolding of `IsQuasarConvex`. -/
theorem isQuasarConvex_def (ζ : ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsQuasarConvex ζ xStar f =
      (0 < ζ ∧ ζ ≤ 1 ∧ (∀ x, f xStar ≤ f x) ∧
        ∀ x, f x - f xStar ≤ (1 / ζ) * ⟪gradient f x, x - xStar⟫) := by rfl

/-- Characterization of `IsQuasarConvex`. -/
@[simp]
theorem isQuasarConvex_iff {ζ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsQuasarConvex ζ xStar f ↔
      0 < ζ ∧ ζ ≤ 1 ∧ (∀ x, f xStar ≤ f x) ∧
        ∀ x, f x - f xStar ≤ (1 / ζ) * ⟪gradient f x, x - xStar⟫ := by rfl

private lemma one_sub_rpow_le {ζ lam : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (1 - lam) ^ ζ ≤ 1 - ζ * lam := by
  let ψ : ℝ → ℝ := fun r ↦ 1 - ζ * r - (1 - r) ^ ζ
  have hψ_deriv : ∀ r : ℝ, r < 1 →
      HasDerivAt ψ (ζ * ((1 - r) ^ (ζ - 1) - 1)) r := by
    intro r hr
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - ζ * s) (-ζ) r := by
      simpa using ((hasDerivAt_id r).const_mul ζ).const_sub 1
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ ζ) (ζ * (1 - r) ^ (ζ - 1)) (1 - r) := by
      simpa using Real.hasDerivAt_rpow_const (p := ζ) (x := 1 - r) (Or.inl (sub_pos.mpr hr).ne')
    have hcomp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ ζ) (ζ * (1 - r) ^ (ζ - 1) * (-1)) r :=
      hrpow.comp r hsub
    have hdiff := hlin.sub hcomp
    convert hdiff using 1
    ring
  have hmono : MonotoneOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun r hr ↦ (hψ_deriv r hr.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun r hr ↦ (hψ_deriv r hr.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro r hr
      rw [(hψ_deriv r hr.2).deriv]
      have hge1 : (1 : ℝ) ≤ (1 - r) ^ (ζ - 1) := by
        simpa using Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) (by linarith [hr.1] : 1 - r ≤ 1)
          (sub_nonpos.mpr hζ1)
      exact mul_nonneg hζ0.le (sub_nonneg.mpr hge1)
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hlam0, hlam1⟩ hlam0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at hle
  dsimp [ψ] at hle
  linarith

/-- Segment inequality for differentiable $\zeta$-quasar convex functions: for all
$x \in \mathbb{R}^d$ and $\lambda \in [0, 1]$,
$f(\lambda x_\star + (1 - \lambda) x) \le \zeta \lambda f(x_\star) + (1 - \zeta \lambda) f(x)$. -/
theorem quasarConvex_segment_le {ζ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f)
    (hqc : IsQuasarConvex ζ xStar f) (x : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    f (lam • xStar + (1 - lam) • x) ≤ ζ * lam * f xStar + (1 - ζ * lam) * f x := by
  obtain ⟨hζ0, hζ1, hmin, hineq⟩ := isQuasarConvex_iff.mp hqc
  rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt
  · simp only [one_smul, sub_self, zero_smul, add_zero, mul_one]
    have hfx : f xStar ≤ f x := hmin x
    nlinarith
  · let s₀ : ℝ := 1 - lam
    have hs₀_pos : 0 < s₀ := sub_pos.mpr hlam_lt
    have hs₀_le : s₀ ≤ 1 := by dsimp [s₀]; linarith
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ xStar + s • (x - xStar)
    let g : ℝ → ℝ := fun s ↦ f (γ s) - f xStar
    let h : ℝ → ℝ := fun s ↦ s ^ (-ζ) * g s
    have hg_deriv : ∀ s : ℝ, HasDerivAt g ⟪gradient f (γ s), x - xStar⟫ s := by
      intro s
      have hγ : HasDerivAt γ (x - xStar) s := by
        simpa [γ] using ((hasDerivAt_id s).smul_const (x - xStar)).const_add xStar
      have hf_at := (hdiff (γ s)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hγ
      simpa [g, Function.comp_def] using hf_at.sub_const (f xStar)
    have hh_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt h (s ^ (-ζ - 1) * (s * ⟪gradient f (γ s), x - xStar⟫ - ζ * g s)) s := by
      intro s hs
      have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (-ζ)) ((-ζ) * s ^ (-ζ - 1)) s := by
        simpa using Real.hasDerivAt_rpow_const (p := -ζ) (x := s) (Or.inl hs.ne')
      have hmul := hrpow.mul (hg_deriv s)
      have hrpow_split : s ^ (-ζ) = s ^ (-ζ - 1) * s := by
        calc
          s ^ (-ζ) = s ^ ((-ζ - 1) + 1) := by ring_nf
          _ = s ^ (-ζ - 1) * s ^ (1 : ℝ) := Real.rpow_add hs (-ζ - 1) 1
          _ = s ^ (-ζ - 1) * s := by rw [Real.rpow_one]
      convert hmul using 1
      rw [hrpow_split]
      ring
    have hmono : MonotoneOn h (Set.Ioi (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
      · exact fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt
      · rw [isOpen_Ioi.interior_eq]
        exact fun s hs ↦ (hh_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [isOpen_Ioi.interior_eq]
        intro s hs
        rw [(hh_deriv s hs).deriv]
        have hq := hineq (γ s)
        have hsub : γ s - xStar = s • (x - xStar) := by
          dsimp [γ]
          abel
        rw [hsub, real_inner_smul_right] at hq
        have hζg : ζ * g s ≤ s * ⟪gradient f (γ s), x - xStar⟫ := by
          have hmul := mul_le_mul_of_nonneg_left hq hζ0.le
          have hcancel : ζ * (1 / ζ * (s * ⟪gradient f (γ s), x - xStar⟫)) =
              s * ⟪gradient f (γ s), x - xStar⟫ := by
            field_simp [hζ0.ne']
          linarith
        exact mul_nonneg (Real.rpow_nonneg hs.le _) (sub_nonneg.mpr hζg)
    have hh_le : h s₀ ≤ h 1 := hmono hs₀_pos zero_lt_one hs₀_le
    have hg_le : g s₀ ≤ s₀ ^ ζ * g 1 := by
      have hh1 : h 1 = g 1 := by simp [h]
      rw [hh1] at hh_le
      have hpos : 0 < s₀ ^ ζ := Real.rpow_pos_of_pos hs₀_pos ζ
      have hmul := mul_le_mul_of_nonneg_left hh_le hpos.le
      have hcancel : s₀ ^ ζ * h s₀ = g s₀ := by
        dsimp [h]
        rw [← mul_assoc, ← Real.rpow_add hs₀_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      linarith
    have hbern : s₀ ^ ζ ≤ 1 - ζ * lam := one_sub_rpow_le hζ0 hζ1 hlam0 hlam_lt
    have hg1_nonneg : 0 ≤ g 1 := by
      have hγ1 : γ 1 = x := by simp [γ]
      dsimp [g]
      rw [hγ1]
      exact sub_nonneg.mpr (hmin x)
    have hbound : g s₀ ≤ (1 - ζ * lam) * g 1 :=
      hg_le.trans (mul_le_mul_of_nonneg_right hbern hg1_nonneg)
    have hγs₀ : γ s₀ = lam • xStar + (1 - lam) • x := by
      dsimp [γ, s₀]
      module
    have hγ1 : γ 1 = x := by simp [γ]
    dsimp [g] at hbound
    rw [hγs₀, hγ1] at hbound
    linarith

/-- For a differentiable $\zeta$-quasar convex function $f$ with respect to $x_\star$, any
$x \notin \mathcal{X}_f + \mathcal{B}_{\mathbf{I}}(0, t)$ ($t > 0$), and any
$u \in \mathrm{brox}^t_f(x)$, the point $u$ lies on the half-open segment from the line
projection $\Pi_{u, x_\star}(x)$ to $x_\star$: there exists $\lambda \in [0, 1)$ with
$u = \lambda x_\star + (1 - \lambda) \Pi_{u, x_\star}(x)$. -/
theorem quasarConvex_line_proj {ζ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f)
    (hqc : IsQuasarConvex ζ xStar f) {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ globalMinimizers (fun z ↦ (f z : EReal)) + xBall (1 : Matrix (Fin d) (Fin d) ℝ) 0 t)
    (hu : u ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ u = lam • xStar + (1 - lam) • lineProj u xStar x := by
  have hxStar : xStar ∈ globalMinimizers (fun z ↦ (f z : EReal)) :=
    mem_globalMinimizers_coe_iff.mpr (isQuasarConvex_iff.mp hqc).2.2.1
  have hζ0 : 0 < ζ := (isQuasarConvex_iff.mp hqc).1
  have hu_mem : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := (mem_brox_iff.mp hu).1
  have hu_not_min : u ∉ globalMinimizers (fun z ↦ (f z : EReal)) :=
    not_mem_globalMinimizers_of_not_mem_add_xBall hx hu_mem
  have hxStar_not_ball : xStar ∉ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t :=
    not_mem_xBall_of_mem_globalMinimizers_of_not_mem_add hx hxStar
  have huv : u ≠ xStar := fun heq ↦ hu_not_min (heq ▸ hxStar)
  have hlt_val : f xStar < f u :=
    EReal.coe_lt_coe_iff.mp
      (apply_lt_of_mem_globalMinimizers_of_not_mem (f := fun z ↦ (f z : EReal)) hxStar hu_not_min)
  let α : ℝ := ⟪x - u, xStar - u⟫ / ‖xStar - u‖ ^ 2
  have hα_lt : α < 1 := lineProj_coeff_lt_one huv hu_mem hxStar_not_ball
  have hp_mem : lineProj u xStar x ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t :=
    lineProj_mem_xBall_one huv hu_mem
  have hfu_le : f u ≤ f (lineProj u xStar x) :=
    EReal.coe_le_coe_iff.mp ((mem_brox_iff.mp hu).2 _ hp_mem)
  have hα_nonpos : α ≤ 0 := by
    by_contra hα_pos
    push Not at hα_pos
    have hp_comb : lineProj u xStar x = α • xStar + (1 - α) • u := by
      rw [lineProj_def]
      dsimp [α]
      module
    have hseg := quasarConvex_segment_le hdiff hqc u hα_pos.le hα_lt.le
    rw [← hp_comb] at hseg
    have hζα_pos : 0 < ζ * α := mul_pos hζ0 hα_pos
    nlinarith
  have hden_pos : 0 < 1 - α := by linarith
  refine ⟨(-α) / (1 - α), div_nonneg (by linarith) hden_pos.le,
    (div_lt_one hden_pos).mpr (by linarith), ?_⟩
  have h1sub : 1 - (-α) / (1 - α) = 1 / (1 - α) := by
    field_simp [hden_pos.ne']
    ring
  rw [h1sub, lineProj_def]
  change u = ((-α) / (1 - α)) • xStar + (1 / (1 - α)) • (u + α • (xStar - u))
  have hcomb :
      ((-α) / (1 - α)) • xStar + (1 / (1 - α)) • (u + α • (xStar - u)) =
        ((1 - α) / (1 - α)) • u + ((α - α) / (1 - α)) • xStar := by
    module
  rw [hcomb, div_self hden_pos.ne', sub_self, zero_div, one_smul, zero_smul, add_zero]

/-- Any differentiable $\zeta$-quasar convex function $f : \mathbb{R}^d \to \mathbb{R}$ belongs to
$\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for every $t > 0$. -/
theorem inBroximalAligned_of_isQuasarConvex {ζ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f)
    (hqc : IsQuasarConvex ζ xStar f) {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) := by
  have hxStar : xStar ∈ globalMinimizers (fun z ↦ (f z : EReal)) :=
    mem_globalMinimizers_coe_iff.mpr (isQuasarConvex_iff.mp hqc).2.2.1
  have hζ0 : 0 < ζ := (isQuasarConvex_iff.mp hqc).1
  rw [inBroximalAligned_iff]
  refine ⟨isProperPotential_coe f, lowerSemicontinuous_coe_of_differentiable hdiff, ?_, ?_⟩
  · rw [satisfiesAs1_iff]
    refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar, fun x hx u hu ↦ ?_⟩⟩
    rw [xInner_one]
    have hu_mem : u ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := (mem_brox_iff.mp hu).1
    have hu_not_min : u ∉ globalMinimizers (fun z ↦ (f z : EReal)) :=
      not_mem_globalMinimizers_of_not_mem_add_xBall hx.2 hu_mem
    have huv : u ≠ xStar := fun heq ↦ hu_not_min (heq ▸ hxStar)
    obtain ⟨lam, hlam0, hlam1, hu_eq⟩ := quasarConvex_line_proj hdiff hqc hx.2 hu
    let p : EuclideanSpace ℝ (Fin d) := lineProj u xStar x
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    have hxsu : xStar - u = (1 - lam) • (xStar - p) := by
      rw [hu_eq]
      dsimp [p]
      module
    have hpu : p - u = (-lam) • (xStar - p) := by
      rw [hu_eq]
      dsimp [p]
      module
    have horth_p : ⟪x - p, xStar - p⟫ = 0 := by
      have horth_u : ⟪x - p, xStar - u⟫ = 0 := inner_sub_lineProj_eq_zero huv
      rw [hxsu, real_inner_smul_right] at horth_u
      exact (mul_eq_zero.mp horth_u).resolve_left h1lam.ne'
    have hsplit : x - u = (x - p) + (p - u) := by abel
    have hcalc : ⟪x - u, xStar - u⟫ = -(1 - lam) * lam * ‖xStar - p‖ ^ 2 := by
      rw [hxsu, real_inner_smul_right, hsplit, inner_add_left, horth_p, zero_add, hpu,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [hcalc]
    have hnonneg : 0 ≤ (1 - lam) * lam * ‖xStar - p‖ ^ 2 := by positivity
    linarith
  · rw [satisfiesAs2_iff]
    intro x _ hbrox
    by_contra hx_not_min
    have hx_brox : x ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) x := by
      rw [hbrox]
      exact mem_singleton x
    have hx_ne : x ≠ xStar := fun heq ↦ hx_not_min (heq ▸ hxStar)
    have hnorm_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    let lam : ℝ := min (1 / 2) (t / (2 * ‖x - xStar‖))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos ht (by positivity))
    have hlam_le : lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let z : EuclideanSpace ℝ (Fin d) := lam • xStar + (1 - lam) • x
    have hz_ball : z ∈ xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t := by
      rw [mem_xBall_iff, xNorm_one]
      have hsub : z - x = lam • (xStar - x) := by
        dsimp [z]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, norm_sub_rev]
      have hle_half : lam ≤ t / (2 * ‖x - xStar‖) := min_le_right _ _
      have h1 : lam * ‖x - xStar‖ ≤ t / (2 * ‖x - xStar‖) * ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right hle_half hnorm_pos.le
      have h2 : t / (2 * ‖x - xStar‖) * ‖x - xStar‖ = t / 2 := by
        field_simp [hnorm_pos.ne']
      linarith
    have hfx_le : f x ≤ f z := EReal.coe_le_coe_iff.mp ((mem_brox_iff.mp hx_brox).2 z hz_ball)
    have hlt_val : f xStar < f x :=
      EReal.coe_lt_coe_iff.mp
        (apply_lt_of_mem_globalMinimizers_of_not_mem (f := fun z ↦ (f z : EReal))
          hxStar hx_not_min)
    have hseg := quasarConvex_segment_le hdiff hqc x hlam_pos.le hlam_le
    have hζlam_pos : 0 < ζ * lam := mul_pos hζ0 hlam_pos
    nlinarith

end QuasarConvexity

end Papers.arxiv_2604_13483
