module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BlockCoordinateDescent.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.Stationarity
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.VariationalAnalysis.MinimalTime
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Analysis Preliminaries for the Generalized Heron–Waist Problem

This module formalizes the first half of Section 2 (Preliminaries: effective domains, extended-real
convexity and closedness, distance functions and metric projections, hyperplane separation, and
normal cones) of *A Generalized Heron--Waist Problem: Optimality Conditions and Convergence
Analysis* (`Heron_Waist_Final.tex`), reusing
`Optimization.effectiveDomain` from `PaperLib.Optimization.BlockCoordinateDescent.Basic`,
`VariationalAnalysis.epigraph` from `PaperLib.Optimization.VariationalAnalysis.HorizonClarke`,
`Optimization.metricProj` and `Optimization.normalCone` from
`PaperLib.Optimization.TrustRegion.ProjectedGradient`,
`Optimization.normalCone_eq_singleton_zero_of_mem_interior` from
`PaperLib.Optimization.TrustRegion.Stationarity`, and minimal-time distance convexity from
`PaperLib.Optimization.VariationalAnalysis.MinimalTime`.

## Main declarations

- **Extended-real domains, convexity, epigraphs, and closedness**: `effectiveDomain`,
  `effectiveDomain_def`, `mem_effectiveDomain_iff`, `effectiveDomain_eq_setOf_ne_top`,
  `mem_effectiveDomain_iff_ne_top`, `coe_toReal_of_mem_effectiveDomain`, `IsConvexEFun`,
  `isConvexEFun_def`, `isConvexEFun_iff`, `IsStrictConvexEFun`, `isStrictConvexEFun_def`,
  `isStrictConvexEFun_iff`, `IsStrictConvexEFun.isConvexEFun`, `epigraph`, `epigraph_def`,
  `mem_epigraph_iff`, `IsClosedEFun`, `isClosedEFun_def`, `isClosedEFun_iff`,
  `isConvexEFun_iff_convex_epigraph`, `isConvexEFun_iff_convexOn_toReal`,
  `isStrictConvexEFun_iff_strictConvexOn_toReal`, `isClosedEFun_iff_lowerSemicontinuous`.
- **Distance function and metric projection**: `convexOn_infDist`, `lipschitzWith_one_infDist`,
  `dist_metricProj_eq_infDist`, `metricProj_unique`, `eq_metricProj_of_norm_sub_eq_infDist`.
- **Hyperplane separation theorems**: `exists_hyperplane_sep_point_closed`,
  `exists_hyperplane_sep_disjoint_convex`, `exists_strict_hyperplane_sep_compact_closed`.
- **Normal cones and product rule**: `normalCone_withLp_prod_eq` (with interior vanishing
  reused from `Optimization.normalCone_eq_singleton_zero_of_mem_interior`).

## Source correspondence

Anchored to Section 2 (`\label{sec:preliminaries}`, lines 307–455) of
`Heron_Waist_Final.tex`:
- `\label{def:effective_domain}`: `effectiveDomain`.
- `\label{def:convex_function}`: `IsConvexEFun`, `IsStrictConvexEFun`.
- `\label{def:epigraph}`: `epigraph`, `IsClosedEFun`, `isConvexEFun_iff_convex_epigraph`.
- Distance function & projection (Defs. 2.4–2.5): `convexOn_infDist`, `lipschitzWith_one_infDist`
  (via `Metric.lipschitz_infDist_pt`), `Optimization.metricProj`, `dist_metricProj_eq_infDist`,
  `metricProj_unique`.
- Indicator function & convex hull (Defs. 2.6–2.7):
  `Optimization.erealIndicator` and Mathlib's `convexHull ℝ`.
- Point-closed separation & `\label{seperationtheorem}` (Thms. 2.8–2.9):
  `exists_hyperplane_sep_point_closed`, `exists_hyperplane_sep_disjoint_convex`,
  `exists_strict_hyperplane_sep_compact_closed`.
- Normal cone & `\label{Normalcone_Product}` (Def. 2.10, Prop. 2.11):
  `Optimization.normalCone`, `normalCone_withLp_prod_eq` (and `Optimization.normalCone_productSet`),
  and `Optimization.normalCone_eq_singleton_zero_of_mem_interior`.

## Formalization notes

- For disjoint convex hyperplane separation, finite dimensionality
  matches the paper's ambient Euclidean setting and is necessary in general for arbitrary disjoint
  convex sets, whereas point-closed separation and compact-closed strict separation hold in
  arbitrary complete real inner product spaces.
- The product formula for normal cones holds without closedness or
  convexity of the constraint sets.
-/

public section

namespace Papers.arxiv_2603_00071

open Filter Set Topology
open scoped InnerProductSpace Pointwise

/-! ### Extended-real effective domains, convexity, epigraphs, and closedness -/

section ExtendedRealConvexity

/-- The effective domain `dom f = {x | f x < ⊤}` of an extended-real function `f : E → EReal`. -/
public abbrev effectiveDomain := @Optimization.effectiveDomain

/-- Definitional unfolding of `Papers.arxiv_2603_00071.effectiveDomain`. -/
theorem effectiveDomain_def {E : Type*} (f : E → EReal) :
    effectiveDomain f = {x | f x < ⊤} :=
  Optimization.effectiveDomain_def f

/-- Membership characterization for `Papers.arxiv_2603_00071.effectiveDomain`. -/
@[grind =]
theorem mem_effectiveDomain_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x < ⊤ :=
  Optimization.mem_effectiveDomain_iff

/-- `Papers.arxiv_2603_00071.effectiveDomain f` coincides with `{x | f x ≠ ⊤}`. -/
theorem effectiveDomain_eq_setOf_ne_top {E : Type*} (f : E → EReal) :
    effectiveDomain f = {x | f x ≠ ⊤} := by
  ext x; exact Optimization.mem_effectiveDomain_iff_ne_top

/-- Pointwise characterization of `Papers.arxiv_2603_00071.effectiveDomain` as `f x ≠ ⊤`. -/
theorem mem_effectiveDomain_iff_ne_top {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x ≠ ⊤ :=
  Optimization.mem_effectiveDomain_iff_ne_top

/-- On `effectiveDomain f`, a function never taking `⊥` equals its coerced `toReal`. -/
theorem coe_toReal_of_mem_effectiveDomain {E : Type*} {f : E → EReal}
    (hbot : ∀ y, f y ≠ ⊥) {x : E} (hx : x ∈ effectiveDomain f) :
    ((f x).toReal : EReal) = f x :=
  EReal.coe_toReal hx.ne (hbot x)

/-- Convexity of an extended-real function `f : E → (-∞, +∞]`: `f` never takes `⊥`,
`effectiveDomain f` is convex, and Jensen's inequality holds on `effectiveDomain f`. -/
@[expose] def IsConvexEFun {E : Type*} [AddCommMonoid E] [SMul ℝ E] (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ Convex ℝ (effectiveDomain f) ∧
    ∀ ⦃x⦄, x ∈ effectiveDomain f → ∀ ⦃y⦄, y ∈ effectiveDomain f →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsConvexEFun`. -/
theorem isConvexEFun_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (f : E → EReal) :
    IsConvexEFun f ↔
      (∀ x, f x ≠ ⊥) ∧ Convex ℝ (effectiveDomain f) ∧
        ∀ ⦃x⦄, x ∈ effectiveDomain f → ∀ ⦃y⦄, y ∈ effectiveDomain f →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
  Iff.rfl

/-- Logical equivalence unfolding `Papers.arxiv_2603_00071.IsConvexEFun`. -/
@[simp, grind =]
theorem isConvexEFun_iff {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f : E → EReal} :
    IsConvexEFun f ↔
      (∀ x, f x ≠ ⊥) ∧ Convex ℝ (effectiveDomain f) ∧
        ∀ ⦃x⦄, x ∈ effectiveDomain f → ∀ ⦃y⦄, y ∈ effectiveDomain f →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
  Iff.rfl

/-- Strict convexity of an extended-real function `f : E → (-∞, +∞]`: `f` never takes `⊥`,
`effectiveDomain f` is convex, and strict Jensen's inequality holds for distinct points of
`effectiveDomain f` and positive weights summing to `1`. -/
@[expose] def IsStrictConvexEFun {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ Convex ℝ (effectiveDomain f) ∧
    ∀ ⦃x⦄, x ∈ effectiveDomain f → ∀ ⦃y⦄, y ∈ effectiveDomain f → x ≠ y →
      ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        f (a • x + b • y) < (a : EReal) * f x + (b : EReal) * f y

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsStrictConvexEFun`. -/
theorem isStrictConvexEFun_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (f : E → EReal) :
    IsStrictConvexEFun f ↔
      (∀ x, f x ≠ ⊥) ∧ Convex ℝ (effectiveDomain f) ∧
        ∀ ⦃x⦄, x ∈ effectiveDomain f → ∀ ⦃y⦄, y ∈ effectiveDomain f → x ≠ y →
          ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
            f (a • x + b • y) < (a : EReal) * f x + (b : EReal) * f y :=
  Iff.rfl

/-- Logical equivalence unfolding `Papers.arxiv_2603_00071.IsStrictConvexEFun`. -/
@[simp, grind =]
theorem isStrictConvexEFun_iff {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f : E → EReal} :
    IsStrictConvexEFun f ↔
      (∀ x, f x ≠ ⊥) ∧ Convex ℝ (effectiveDomain f) ∧
        ∀ ⦃x⦄, x ∈ effectiveDomain f → ∀ ⦃y⦄, y ∈ effectiveDomain f → x ≠ y →
          ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
            f (a • x + b • y) < (a : EReal) * f x + (b : EReal) * f y :=
  Iff.rfl

/-- A strictly convex extended-real function is convex. -/
theorem IsStrictConvexEFun.isConvexEFun {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : IsStrictConvexEFun f) : IsConvexEFun f := by
  refine ⟨hf.1, hf.2.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [zero_smul, one_smul, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp [zero_smul, one_smul, add_zero]
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul, ← coe_toReal_of_mem_effectiveDomain hf.1 hx,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← add_mul, hab, one_mul]
  · exact le_of_lt (hf.2.2 hx hy hxy ha_pos hb_pos hab)

/-- The real epigraph `epi f = {(x, t) : E × ℝ | f x ≤ t}` of `f : E → EReal`. -/
public abbrev epigraph := @VariationalAnalysis.epigraph

/-- Definitional unfolding of `Papers.arxiv_2603_00071.epigraph`. -/
theorem epigraph_def {E : Type*} (f : E → EReal) :
    epigraph f = {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.epigraph_def f

/-- Membership characterization for `Papers.arxiv_2603_00071.epigraph`. -/
@[grind =]
theorem mem_epigraph_iff {E : Type*} {f : E → EReal} {p : E × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) :=
  VariationalAnalysis.mem_epigraph_iff

/-- An extended-real function `f : E → EReal` is closed if `epigraph f` is closed in `E × ℝ`. -/
@[expose] def IsClosedEFun {E : Type*} [TopologicalSpace E] (f : E → EReal) : Prop :=
  IsClosed (epigraph f)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsClosedEFun`. -/
theorem isClosedEFun_def {E : Type*} [TopologicalSpace E] (f : E → EReal) :
    IsClosedEFun f ↔ IsClosed (epigraph f) := Iff.rfl

/-- Logical equivalence unfolding `Papers.arxiv_2603_00071.IsClosedEFun`. -/
@[simp, grind =]
theorem isClosedEFun_iff {E : Type*} [TopologicalSpace E] {f : E → EReal} :
    IsClosedEFun f ↔ IsClosed (epigraph f) := Iff.rfl

/-- An extended-real function never taking `⊥` is convex in the sense of `IsConvexEFun` if and
only if its real epigraph is convex. -/
theorem isConvexEFun_iff_convex_epigraph {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsConvexEFun f ↔ Convex ℝ (epigraph f) := by
  constructor
  · rintro ⟨_, _, hconv⟩ ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
    rw [mem_epigraph_iff] at hxr hys ⊢
    have hx : x ∈ effectiveDomain f :=
      mem_effectiveDomain_iff.2 (lt_of_le_of_lt hxr (EReal.coe_lt_top r))
    have hy : y ∈ effectiveDomain f :=
      mem_effectiveDomain_iff.2 (lt_of_le_of_lt hys (EReal.coe_lt_top s))
    have hfx_le : (f x).toReal ≤ r := by
      rw [← coe_toReal_of_mem_effectiveDomain hbot hx, EReal.coe_le_coe_iff] at hxr; exact hxr
    have hfy_le : (f y).toReal ≤ s := by
      rw [← coe_toReal_of_mem_effectiveDomain hbot hy, EReal.coe_le_coe_iff] at hys; exact hys
    have hj := hconv hx hy ha hb hab
    rw [← coe_toReal_of_mem_effectiveDomain hbot hx, ← coe_toReal_of_mem_effectiveDomain hbot hy,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hj
    refine hj.trans ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
    nlinarith
  · intro hepi
    rw [epigraph_def] at hepi
    refine ⟨hbot, (effectiveDomain_eq_setOf_ne_top f).symm ▸ TauCeti.convex_setOf_ne_top hepi,
      fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [mem_effectiveDomain_iff_ne_top] at hx hy
    have hle := TauCeti.le_coe_of_convex_epigraph hepi hx hy ha hb hab
    rwa [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hy (hbot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- For a function `f : E → EReal` never taking `⊥`, `IsConvexEFun f` is equivalent to
`ConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x).toReal)`. -/
theorem isConvexEFun_iff_convexOn_toReal {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsConvexEFun f ↔ ConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x).toReal) := by
  refine ⟨fun ⟨_, hdom, hj⟩ ↦ ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun ⟨hdom, hj⟩ ↦ ⟨hbot, hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hxy := hj hx hy ha hb hab
    have hdom_mem := hdom hx hy ha hb hab
    rw [← coe_toReal_of_mem_effectiveDomain hbot hdom_mem,
      ← coe_toReal_of_mem_effectiveDomain hbot hx,
      ← coe_toReal_of_mem_effectiveDomain hbot hy,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxy
    simpa only [smul_eq_mul] using hxy
  · have hxy := hj hx hy ha hb hab
    have hdom_mem := hdom hx hy ha hb hab
    rw [← coe_toReal_of_mem_effectiveDomain hbot hdom_mem,
      ← coe_toReal_of_mem_effectiveDomain hbot hx,
      ← coe_toReal_of_mem_effectiveDomain hbot hy,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [smul_eq_mul] using hxy

/-- For a function `f : E → EReal` never taking `⊥`, `IsStrictConvexEFun f` is equivalent to
`StrictConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x).toReal)`. -/
theorem isStrictConvexEFun_iff_strictConvexOn_toReal {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsStrictConvexEFun f ↔ StrictConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x).toReal) := by
  refine ⟨fun ⟨_, hdom, hj⟩ ↦ ⟨hdom, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩,
    fun ⟨hdom, hj⟩ ↦ ⟨hbot, hdom, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩⟩
  · have hval := hj hx hy hxy ha hb hab
    have hdom_mem := hdom hx hy ha.le hb.le hab
    rw [← coe_toReal_of_mem_effectiveDomain hbot hdom_mem,
      ← coe_toReal_of_mem_effectiveDomain hbot hx,
      ← coe_toReal_of_mem_effectiveDomain hbot hy,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hval
    simpa only [smul_eq_mul] using hval
  · have hval := hj hx hy hxy ha hb hab
    have hdom_mem := hdom hx hy ha.le hb.le hab
    rw [← coe_toReal_of_mem_effectiveDomain hbot hdom_mem,
      ← coe_toReal_of_mem_effectiveDomain hbot hx,
      ← coe_toReal_of_mem_effectiveDomain hbot hy,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    simpa only [smul_eq_mul] using hval

/-- Closedness of the real epigraph `epigraph f` in `E × ℝ` is equivalent to lower
semicontinuity of `f : E → EReal`. -/
theorem isClosedEFun_iff_lowerSemicontinuous {E : Type*} [TopologicalSpace E] (f : E → EReal) :
    IsClosedEFun f ↔ LowerSemicontinuous f := by
  rw [isClosedEFun_iff, epigraph_def]
  constructor
  · intro hcl
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | top => simp [isClosed_univ]
    | coe r =>
      have heq :
          f ⁻¹' Set.Iic (r : EReal) =
            (fun x : E ↦ (x, r)) ⁻¹' {p | f p.1 ≤ (p.2 : EReal)} := rfl
      exact heq ▸ hcl.preimage (continuous_id.prodMk continuous_const)
    | bot =>
      have heq :
          f ⁻¹' Set.Iic (⊥ : EReal) =
            ⋂ n : ℕ, (fun x : E ↦ (x, -(n : ℝ))) ⁻¹' {p | f p.1 ≤ (p.2 : EReal)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_iInter,
          Set.mem_ofPred_eq]
        constructor
        · intro hx n; rw [hx]; exact bot_le
        · intro hx
          by_contra hne
          rcases eq_or_ne (f x) ⊤ with htop | htop
          · have h0 := hx 0; rw [htop] at h0; exact (EReal.coe_lt_top _).not_ge h0
          · obtain ⟨n, hn⟩ := exists_nat_gt (-(f x).toReal)
            have hn' := hx n
            rw [← EReal.coe_toReal htop hne, EReal.coe_le_coe_iff] at hn'
            linarith
      exact heq ▸ isClosed_iInter fun n ↦ hcl.preimage (continuous_id.prodMk continuous_const)
  · intro hlsc
    exact hlsc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

end ExtendedRealConvexity

/-! ### Distance function and metric projection -/

section DistanceAndProjection

/-- For a nonempty convex subset `C` of a real normed space, `x ↦ Metric.infDist x C` is
convex on `Set.univ`. -/
theorem convexOn_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hne : C.Nonempty) (hconv : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x C) := by
  simpa only [← VariationalAnalysis.minimalTime_closedBall_one_eq_infDist] using
    VariationalAnalysis.convexOn_minimalTime
      (VariationalAnalysis.isAdmissibleDynamics_closedBall_one E) hne hconv

/-- For any subset `C` of a seminormed additive commutative group (in particular, any real normed
space), the distance function `x ↦ Metric.infDist x C` is `1`-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_one_infDist {E : Type*} [SeminormedAddCommGroup E] (C : Set E) :
    LipschitzWith 1 (fun x ↦ Metric.infDist x C) :=
  Metric.lipschitz_infDist_pt C

/-- For a nonempty closed convex subset `C` of a complete real inner product space,
`‖x - Optimization.metricProj C x‖ = Metric.infDist x C`. -/
theorem dist_metricProj_eq_infDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : E) :
    ‖x - Optimization.metricProj C x‖ = Metric.infDist x C := by
  set p := Optimization.metricProj C x
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [dist_eq_norm]
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy
    have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
      rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
    have hle_sq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - p‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - y)]
  · simpa [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := x) (Optimization.metricProj_mem hne hclosed hconv x)

/-- Uniqueness of the metric projection: any point `p ∈ C` minimizing `y ↦ ‖x - y‖` over a
nonempty closed convex set `C` equals `Optimization.metricProj C x`. -/
theorem metricProj_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x p : E} (hp : p ∈ C) (hmin : ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖) :
    p = Optimization.metricProj C x := by
  set q := Optimization.metricProj C x
  have hvi : ⟪x - q, p - q⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hp
  have hle : ‖x - p‖ ≤ ‖x - q‖ := hmin q (Optimization.metricProj_mem hne hclosed hconv x)
  have hsq : ‖x - p‖ ^ 2 = ‖x - q‖ ^ 2 - 2 * ⟪x - q, p - q⟫_ℝ + ‖p - q‖ ^ 2 := by
    rw [show x - p = (x - q) - (p - q) by abel, norm_sub_sq_real]
  have hnorm_le : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]
  have hpq_zero : ‖p - q‖ = 0 := by nlinarith [sq_nonneg ‖p - q‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hpq_zero)

/-- Any point `p ∈ C` attaining `‖x - p‖ = Metric.infDist x C` equals
`Optimization.metricProj C x`. -/
theorem eq_metricProj_of_norm_sub_eq_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x p : E} (hp : p ∈ C)
    (hdist : ‖x - p‖ = Metric.infDist x C) :
    p = Optimization.metricProj C x :=
  metricProj_unique hne hclosed hconv hp fun y hy ↦ by
    rw [hdist, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy

end DistanceAndProjection

/-! ### Hyperplane separation theorems -/

section HyperplaneSeparation

/-- Strict hyperplane separation of a point `y ∉ C` from a nonempty closed convex set `C` in a
complete real inner product space. -/
theorem exists_hyperplane_sep_point_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {y : E} (hy : y ∉ C) :
    ∃ a : E, a ≠ 0 ∧ ∃ α : ℝ, (∀ x ∈ C, ⟪a, x⟫_ℝ ≤ α) ∧ α < ⟪a, y⟫_ℝ := by
  set p := Optimization.metricProj C y
  have hpC : p ∈ C := Optimization.metricProj_mem hne hclosed hconv y
  have ha_ne : y - p ≠ 0 := sub_ne_zero.2 fun h ↦ hy (h ▸ hpC)
  refine ⟨y - p, ha_ne, ⟪y - p, p⟫_ℝ, fun x hx ↦ ?_, ?_⟩
  · have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y hx
    rw [inner_sub_right] at hvi
    linarith
  · have hpos : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ha_ne)
    have hdiff : ⟪y - p, y⟫_ℝ - ⟪y - p, p⟫_ℝ = ‖y - p‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    linarith

/-- Weak hyperplane separation of two disjoint nonempty convex sets in a finite-dimensional real
inner product space. -/
theorem exists_hyperplane_sep_disjoint_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C D : Set E}
    (hC_ne : C.Nonempty) (hD_ne : D.Nonempty) (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hdisj : Disjoint C D) :
    ∃ a : E, a ≠ 0 ∧ ∃ α : ℝ, (∀ x ∈ C, ⟪a, x⟫_ℝ ≤ α) ∧ (∀ y ∈ D, α ≤ ⟪a, y⟫_ℝ) := by
  let K : Set E := C - D
  have hK_ne : K.Nonempty := hC_ne.sub hD_ne
  have hK_conv : Convex ℝ K := hC_conv.sub hD_conv
  have h0K : (0 : E) ∉ K := by
    rintro ⟨x, hx, y, hy, hxy⟩
    have heq : x = y := sub_eq_zero.mp hxy
    exact Set.disjoint_left.1 hdisj hx (heq ▸ hy)
  let A : AffineSubspace ℝ E := affineSpan ℝ K
  let V : Submodule ℝ E := A.direction
  have ha_exists : ∃ a : E, a ≠ 0 ∧ ∀ z ∈ K, ⟪a, z⟫_ℝ ≤ 0 := by
    by_cases h0A : (0 : E) ∈ A
    · have hK_sub_V : ∀ z ∈ K, z ∈ V := fun z hz ↦ by
        have hsub := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hz) h0A
        simpa [V, vsub_eq_sub, sub_zero] using hsub
      let K_V : Set V := Subtype.val ⁻¹' K
      have hK_V_conv : Convex ℝ K_V := hK_conv.linear_preimage V.subtype
      have h0_notMem_K_V : (0 : V) ∉ K_V := fun h ↦ h0K (by simpa [K_V] using h)
      obtain ⟨k₀, hk₀_int⟩ := hK_ne.intrinsicInterior hK_conv
      have hk₀_ev := TauCeti.mem_intrinsicInterior_iff_eventually.1 hk₀_int
      have hk₀_V : k₀ ∈ V := hK_sub_V k₀ (intrinsicInterior_subset hk₀_int)
      have hint_mem : (⟨k₀, hk₀_V⟩ : V) ∈ interior K_V := by
        rw [mem_interior_iff_mem_nhds]
        have hcont : Continuous (Subtype.val : V → E) := continuous_subtype_val
        refine Filter.mem_of_superset
          (hcont.continuousAt.preimage_mem_nhds hk₀_ev.2) fun v hv ↦ ?_
        exact hv (by simpa using AffineSubspace.vadd_mem_of_mem_direction v.2 h0A)
      have hint_ne : (interior K_V).Nonempty := ⟨⟨k₀, hk₀_V⟩, hint_mem⟩
      obtain ⟨f, hf_int⟩ :=
        geometric_hahn_banach_open_point hK_V_conv.interior isOpen_interior
          (fun h ↦ h0_notMem_K_V (interior_subset h))
      have hf_kv : ∀ v ∈ K_V, f v ≤ 0 := fun v hv ↦ by
        have hcl : v ∈ closure (interior K_V) := by
          rw [hK_V_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne]
          exact subset_closure hv
        exact closure_minimal (fun w hw ↦ (hf_int w hw).le.trans (by simp))
          (isClosed_Iic.preimage f.continuous) hcl
      obtain ⟨F, hF_eq, -⟩ := exists_extension_norm_eq V f
      let a : E := (InnerProductSpace.toDual ℝ E).symm F
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hF0 : F = 0 := by
          apply (InnerProductSpace.toDual ℝ E).symm.injective
          simpa [a] using ha0
        have hk₀_lt := hf_int ⟨k₀, hk₀_V⟩ hint_mem
        have hFk₀ : F k₀ = f ⟨k₀, hk₀_V⟩ := hF_eq ⟨k₀, hk₀_V⟩
        rw [hF0, zero_apply] at hFk₀
        rw [map_zero] at hk₀_lt
        linarith
      refine ⟨a, ha_ne, fun z hz ↦ ?_⟩
      have hFz : ⟪a, z⟫_ℝ = F z := InnerProductSpace.toDual_symm_apply
      rw [hFz]
      have hzv := hK_sub_V z hz
      rw [show F z = f ⟨z, hzv⟩ from hF_eq ⟨z, hzv⟩]
      exact hf_kv ⟨z, hzv⟩ hz
    · obtain ⟨c, hcK⟩ := hK_ne
      have hcA : c ∈ A := subset_affineSpan ℝ K hcK
      have hcV : c ∉ V := fun hcV ↦ h0A (by
        have hmem := AffineSubspace.vadd_mem_of_mem_direction (neg_mem hcV) hcA
        simpa [vadd_eq_add] using hmem)
      let p : E := V.starProjection c
      have hpV : p ∈ V := Submodule.starProjection_apply_mem V c
      have ha_ne : p - c ≠ 0 := sub_ne_zero.2 fun h ↦ hcV (h ▸ hpV)
      refine ⟨p - c, ha_ne, fun z hz ↦ ?_⟩
      have hzcV : z - c ∈ V := by
        simpa [V, vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hz) hcA
      have horth1 : ⟪c - p, z - c⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero c (z - c) hzcV
      have horth2 : ⟪c - p, p⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero c p hpV
      have hsub_eq : ⟪p - c, z⟫_ℝ = ⟪p - c, c⟫_ℝ := by
        have h0 : ⟪p - c, z - c⟫_ℝ = 0 := by
          rw [show p - c = -(c - p) by abel, inner_neg_left, horth1, neg_zero]
        rw [inner_sub_right] at h0
        linarith
      have hpos : 0 < ‖c - p‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hcV (h ▸ hpV)))
      have hc_val : ⟪p - c, c⟫_ℝ = -‖c - p‖ ^ 2 := by
        have h1 : ⟪c - p, c⟫_ℝ = ‖c - p‖ ^ 2 := by
          calc ⟪c - p, c⟫_ℝ = ⟪c - p, (c - p) + p⟫_ℝ := by congr 1; abel
            _ = ⟪c - p, c - p⟫_ℝ + ⟪c - p, p⟫_ℝ := inner_add_right _ _ _
            _ = ‖c - p‖ ^ 2 := by rw [horth2, add_zero, real_inner_self_eq_norm_sq]
        rw [show p - c = -(c - p) by abel, inner_neg_left, h1]
      linarith
  obtain ⟨a, ha_ne, ha_le⟩ := ha_exists
  obtain ⟨y₀, hy₀⟩ := hD_ne
  let α : ℝ := sSup ((fun x ↦ ⟪a, x⟫_ℝ) '' C)
  have hbdd : BddAbove ((fun x ↦ ⟪a, x⟫_ℝ) '' C) := by
    refine ⟨⟪a, y₀⟫_ℝ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxy := ha_le (x - y₀) (Set.sub_mem_sub hx hy₀)
    rw [inner_sub_right] at hxy
    linarith
  refine ⟨a, ha_ne, α, fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩, fun y hy ↦ ?_⟩
  refine csSup_le (hC_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxy := ha_le (x - y) (Set.sub_mem_sub hx hy)
  rw [inner_sub_right] at hxy
  linarith

/-- Strict hyperplane separation of a nonempty compact convex set `C` and a disjoint nonempty
closed convex set `D` in a complete real inner product space. -/
theorem exists_strict_hyperplane_sep_compact_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C D : Set E}
    (hC_ne : C.Nonempty) (hD_ne : D.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hdisj : Disjoint C D) :
    ∃ a : E, a ≠ 0 ∧ ∃ α : ℝ, (∀ x ∈ C, ⟪a, x⟫_ℝ < α) ∧ (∀ y ∈ D, α < ⟪a, y⟫_ℝ) := by
  obtain ⟨f, u, v, hC, huv, hD⟩ :=
    geometric_hahn_banach_compact_closed hC_conv hC_comp hD_conv hD_closed hdisj
  let a : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfa (z : E) : ⟪a, z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
  obtain ⟨x₀, hx₀⟩ := hC_ne
  obtain ⟨y₀, hy₀⟩ := hD_ne
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h1 := hC x₀ hx₀
    have h2 := hD y₀ hy₀
    rw [← hfa, ha0, inner_zero_left] at h1 h2
    linarith
  refine ⟨a, ha_ne, (u + v) / 2, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hfa]; linarith [hC x hx]
  · rw [hfa]; linarith [hD y hy]

end HyperplaneSeparation

/-! ### Normal cones and product rule -/

section NormalCones

/-- Product rule for normal cones on a binary `L²`-product `WithLp 2 (E₁ × E₂)`. -/
theorem normalCone_withLp_prod_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (C₁ : Set E₁) (C₂ : Set E₂) (u : WithLp 2 (E₁ × E₂)) :
    Optimization.normalCone (WithLp.ofLp ⁻¹' (C₁ ×ˢ C₂)) u =
      WithLp.ofLp ⁻¹'
        (Optimization.normalCone C₁ u.ofLp.1 ×ˢ Optimization.normalCone C₂ u.ofLp.2) := by
  ext v
  simp only [Set.mem_preimage, Set.mem_prod, Optimization.mem_normalCone_iff,
    WithLp.prod_inner_apply]
  refine ⟨fun ⟨⟨hu₁, hu₂⟩, h⟩ ↦ ⟨⟨hu₁, fun y₁ hy₁ ↦ ?_⟩, ⟨hu₂, fun y₂ hy₂ ↦ ?_⟩⟩,
    fun ⟨⟨hu₁, h₁⟩, ⟨hu₂, h₂⟩⟩ ↦ ⟨⟨hu₁, hu₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩⟩
  · have hle := h (WithLp.toLp 2 (y₁, u.ofLp.2)) ⟨hy₁, hu₂⟩
    simpa [WithLp.ofLp_toLp] using hle
  · have hle := h (WithLp.toLp 2 (u.ofLp.1, y₂)) ⟨hu₁, hy₂⟩
    simpa [WithLp.ofLp_toLp] using hle
  · exact add_nonpos (h₁ y.ofLp.1 hy₁) (h₂ y.ofLp.2 hy₂)

end NormalCones

end Papers.arxiv_2603_00071
