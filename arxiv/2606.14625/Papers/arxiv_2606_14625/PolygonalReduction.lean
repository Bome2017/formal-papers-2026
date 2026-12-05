module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Blaschke
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Path
public import Papers.arxiv_2606_14625.SupportGeometry

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Separation.Hausdorff

/-!
# Polygonal Arc Reduction, Ordered Chains, and Wedge Shortening

This module defines planar rectifiable simple arcs (`IsSimpleArcOfLengthAtMost`, `IsUnitArc`) and
unit-speed simple polygonal arcs (`SimplePolygonalArc`), establishes the convex-hull knot
representation (`SimplePolygonalArc.convexHull_arcImage_eq_knots`), proves the general
total-variation ordered polygonal chain bound (`lem:ordered-chain`) and planar wedge-shortening
principle (`lem:wedge`), and establishes the Wetzel--Wichiramala reduction from general simple
rectifiable arcs to simple polygonal arcs.

## Main declarations

- `Papers.arxiv_2606_14625.IsSimpleArcOfLengthAtMost`,
  `Papers.arxiv_2606_14625.IsUnitArc`,
  `Papers.arxiv_2606_14625.isUnitArc_of_path`: canonical planar rectifiable simple arcs and unit
  arcs.
- `Papers.arxiv_2606_14625.SimplePolygonalArc`,
  `Papers.arxiv_2606_14625.SimplePolygonalArc.convexHull_arcImage_eq_knots`: unit-speed simple
  polygonal arcs and finite knot convex-hull representation.
- `Papers.arxiv_2606_14625.rectifiable_ordered_chain_length_le`: general bounded-variation
  polygonal chain lower bound (`lem:ordered-chain`).
- `Papers.arxiv_2606_14625.wedge_shortening`: planar wedge-shortening and kink deletion
  (`lem:wedge`).
- `Papers.arxiv_2606_14625.wetzel_wichiramala_polygonal_reduction`: covering reduction from
  simple rectifiable arcs to simple polygonal arcs.

## Source correspondence

- Section 1 (`sec:prelim`, `thm:main`): planar unit arcs and simple rectifiable curves.
- Section 4 (`lem:ordered-chain`): bounded-variation ordered polygonal chain lower bound.
- Section 6 (`lem:wedge`): planar wedge-shortening and kink deletion principle.
- Section 2 / Appendix (`\cite[Cor.~5]{wetzel2010}`): polygonal arc approximation and covering
  reduction (`wetzel_wichiramala_polygonal_reduction`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open Filter Metric Real Set Topology
open scoped NNReal ENNReal

/-! ### 1. Canonical unit arcs and simple polygonal arcs -/

/-- `Γ ⊆ ℝ²` is a simple rectifiable arc of length at most `L` if `Γ = γ '' Set.Icc a b` for an
injective continuous map `γ : ℝ → Plane` on `[a, b]` (`a ≤ b`) with total variation at most `L`. -/
def IsSimpleArcOfLengthAtMost (L : ℝ) (Γ : Set Plane) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → Plane),
    a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.InjOn γ (Set.Icc a b) ∧
      eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L ∧ Γ = γ '' Set.Icc a b

/-- Unfolding characterization of `IsSimpleArcOfLengthAtMost`. -/
theorem isSimpleArcOfLengthAtMost_def (L : ℝ) (Γ : Set Plane) :
    IsSimpleArcOfLengthAtMost L Γ ↔
      ∃ (a b : ℝ) (γ : ℝ → Plane),
        a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.InjOn γ (Set.Icc a b) ∧
          eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L ∧ Γ = γ '' Set.Icc a b := by
  rfl

/-- Monotonicity of `IsSimpleArcOfLengthAtMost` in the length bound `L`. -/
theorem IsSimpleArcOfLengthAtMost.mono {L₁ L₂ : ℝ} {Γ : Set Plane}
    (h : IsSimpleArcOfLengthAtMost L₁ Γ) (hL : L₁ ≤ L₂) :
    IsSimpleArcOfLengthAtMost L₂ Γ := by
  rcases h with ⟨a, b, γ, hab, hcont, hinj, hvar, hΓ⟩
  exact ⟨a, b, γ, hab, hcont, hinj, hvar.trans (ENNReal.ofReal_le_ofReal hL), hΓ⟩

/-- A planar *unit arc* (`sec:prelim`, `thm:main`): a simple rectifiable curve in `ℝ²` of
arclength at most `1` (including every simple rectifiable curve of exact arclength `1`). -/
def IsUnitArc (Γ : Set Plane) : Prop :=
  IsSimpleArcOfLengthAtMost 1 Γ

@[simp]
theorem isUnitArc_iff (Γ : Set Plane) :
    IsUnitArc Γ ↔ IsSimpleArcOfLengthAtMost 1 Γ := by
  rfl

/-- Every singleton `{x}` in `ℝ²` is a planar unit arc. -/
theorem isUnitArc_singleton (x : Plane) : IsUnitArc {x} := by
  refine ⟨0, 0, fun _ => x, le_rfl, continuousOn_const, ?_, ?_, by simp⟩
  · intro s hs t ht _; simp only [mem_Icc] at hs ht; linarith
  · rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl)]; exact zero_le

/-- Bridge from Mathlib `Path P Q`: any injective `γ : Path P Q` of total variation at most `1`
defines a planar unit arc `Set.range γ`. -/
theorem isUnitArc_of_path {P Q : Plane} (γ : Path P Q) (hinj : Function.Injective γ)
    (hvar : eVariationOn γ Set.univ ≤ 1) : IsUnitArc (Set.range γ) := by
  refine ⟨0, 1, γ.extend, zero_le_one, γ.continuous_extend.continuousOn, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    rw [γ.extend_apply hs, γ.extend_apply ht] at hst
    exact congrArg Subtype.val (hinj hst)
  · have hφ : MonotoneOn (Subtype.val : unitInterval → ℝ) Set.univ := fun _ _ _ _ h => h
    have himg : (Subtype.val : unitInterval → ℝ) '' Set.univ = Set.Icc (0 : ℝ) 1 := by
      ext t; simp [unitInterval]
    have hcomp : (γ.extend : ℝ → Plane) ∘ (Subtype.val : unitInterval → ℝ) = γ :=
      funext fun x => γ.extend_extends' x
    have heq := eVariationOn.comp_eq_of_monotoneOn (γ.extend : ℝ → Plane) _ hφ
    rw [hcomp, himg] at heq
    rw [← heq, ENNReal.ofReal_one]
    exact hvar
  · ext X; simp only [mem_range, mem_image, mem_Icc]
    exact ⟨fun ⟨⟨t, ht⟩, hX⟩ => ⟨t, ht, (γ.extend_apply ht).trans hX⟩,
      fun ⟨t, ht, hX⟩ => ⟨⟨t, ht⟩, (γ.extend_apply ht).symm.trans hX⟩⟩

/-- A unit-speed simple polygonal curve in `ℝ²`, clamped constantly outside `[0, len]`, with
strictly increasing arclength knot parameters `0 = t_0 < t_1 < ... < t_m = len`. -/
structure SimplePolygonalArc where
  /-- Positive arclength `len > 0` of the simple polygonal arc. -/
  len : ℝ
  len_pos : 0 < len
  /-- Unit-speed curve `toFun : ℝ → Plane`, clamped constantly outside `[0, len]`. -/
  toFun : ℝ → Plane
  toFun_of_le_zero : ∀ t ≤ 0, toFun t = toFun 0
  toFun_of_len_le : ∀ t ≥ len, toFun t = toFun len
  lipschitz_one : ∀ s t : ℝ, dist (toFun s) (toFun t) ≤ |s - t|
  /-- Simplicity (injectivity) on `[0, len]`. -/
  injOn : Set.InjOn toFun (Set.Icc 0 len)
  /-- Strictly increasing arclength knot parameters `0 = t_0 < t_1 < ... < t_m = len`. -/
  knots : List ℝ
  knots_head : knots.head? = some 0
  knots_last : knots.getLast? = some len
  knots_pairwise_lt : knots.Pairwise (· < ·)
  /-- Unit-speed affine interpolation on each consecutive knot interval `[t_i, t_{i+1}]`. -/
  affine_on_knots : ∀ i : Nat, ∀ t0 t1 : ℝ,
    knots[i]? = some t0 → knots[i + 1]? = some t1 →
      dist (toFun t0) (toFun t1) = t1 - t0 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          toFun ((1 - u) * t0 + u * t1) = (1 - u) • toFun t0 + u • toFun t1

namespace SimplePolygonalArc

/-- Every `SimplePolygonalArc` is `1`-Lipschitz on all of `ℝ`. -/
theorem lipschitzWith_one_toFun (α : SimplePolygonalArc) : LipschitzWith 1 α.toFun :=
  lipschitzWith_iff_dist_le_mul.mpr fun s t => by simpa [Real.dist_eq] using α.lipschitz_one s t

/-- Continuity of `α.toFun : ℝ → Plane`. -/
theorem continuous_toFun (α : SimplePolygonalArc) : Continuous α.toFun :=
  α.lipschitzWith_one_toFun.continuous

/-- Planar trace `α.toFun '' [0, α.len]` of a simple polygonal arc. -/
def arcImage (α : SimplePolygonalArc) : Set Plane := α.toFun '' Set.Icc 0 α.len

/-- Unfolding equation for `SimplePolygonalArc.arcImage`. -/
theorem arcImage_def (α : SimplePolygonalArc) : α.arcImage = α.toFun '' Set.Icc 0 α.len := by rfl

@[simp]
theorem toFun_mem_arcImage (α : SimplePolygonalArc) (t : ℝ) : α.toFun t ∈ α.arcImage := by
  by_cases ht0 : t ≤ 0
  · rw [α.toFun_of_le_zero t ht0]; exact ⟨0, ⟨le_rfl, α.len_pos.le⟩, rfl⟩
  · by_cases htl : α.len ≤ t
    · rw [α.toFun_of_len_le t htl]; exact ⟨α.len, ⟨α.len_pos.le, le_rfl⟩, rfl⟩
    · exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩

@[simp]
theorem range_toFun_eq_arcImage (α : SimplePolygonalArc) : Set.range α.toFun = α.arcImage :=
  Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact α.toFun_mem_arcImage t)
    (by rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩)

/-- When `α.len ≤ 1`, the extended parametrization on `[0, 1]` has trace `α.arcImage`. -/
theorem image_Icc_zero_one_eq_arcImage (α : SimplePolygonalArc) (hlen : α.len ≤ 1) :
    α.toFun '' Set.Icc 0 1 = α.arcImage :=
  Subset.antisymm (by rintro _ ⟨t, _, rfl⟩; exact α.toFun_mem_arcImage t)
    (image_mono (Icc_subset_Icc_right hlen))

/-- `α.arcImage` is compact. -/
theorem isCompact_arcImage (α : SimplePolygonalArc) : IsCompact α.arcImage :=
  isCompact_Icc.image α.continuous_toFun

/-- `α.arcImage` is nonempty. -/
theorem arcImage_nonempty (α : SimplePolygonalArc) : α.arcImage.Nonempty :=
  ⟨α.toFun 0, α.toFun_mem_arcImage 0⟩

/-- `α.arcImage` is connected. -/
theorem isConnected_arcImage (α : SimplePolygonalArc) : IsConnected α.arcImage :=
  (isConnected_Icc α.len_pos.le).image α.toFun α.continuous_toFun.continuousOn

/-- Convex hull of `α.arcImage` packaged as a `ConvexBody Plane`. -/
noncomputable def hullBody (α : SimplePolygonalArc) : ConvexBody Plane :=
  TopologicalSpace.NonemptyCompacts.convexHullBody
    ⟨⟨α.arcImage, α.isCompact_arcImage⟩, α.arcImage_nonempty⟩

@[simp]
theorem coe_hullBody (α : SimplePolygonalArc) :
    (α.hullBody : Set Plane) = convexHull ℝ α.arcImage :=
  TopologicalSpace.NonemptyCompacts.coe_convexHullBody _

private lemma mem_Icc_of_knots {ts : List ℝ} {a b : ℝ} (hhd : ts.head? = some a)
    (hlast : ts.getLast? = some b) (hpw : ts.Pairwise (· < ·)) : ∀ t ∈ ts, t ∈ Set.Icc a b := by
  induction ts generalizing a with
  | nil => simp at hhd
  | cons x rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd; intro t ht
      rcases rest with _ | ⟨y, tail⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        simp only [List.mem_singleton] at ht; subst ht; exact ⟨le_rfl, le_rfl⟩
      · have hxy : x < y := List.rel_of_pairwise_cons hpw (by simp)
        have hlast' : (y :: tail).getLast? = some b := by simpa using hlast
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨le_rfl, hxy.le.trans (ih rfl hlast' hpw.of_cons y (by simp)).2⟩
        · have h := ih rfl hlast' hpw.of_cons t ht'; exact ⟨hxy.le.trans h.1, h.2⟩

private lemma exists_knot_interval {ts : List ℝ} {a b t : ℝ} (hhd : ts.head? = some a)
    (hlast : ts.getLast? = some b) (hpw : ts.Pairwise (· < ·)) (hab : a < b)
    (ht : t ∈ Set.Icc a b) : ∃ (i : ℕ) (t0 t1 : ℝ),
      ts[i]? = some t0 ∧ ts[i + 1]? = some t1 ∧ t0 < t1 ∧ t ∈ Set.Icc t0 t1 := by
  induction ts generalizing a with
  | nil => simp at hhd
  | cons x rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      rcases rest with _ | ⟨y, tail⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hlast; linarith
      · have hxy : x < y := List.rel_of_pairwise_cons hpw (by simp)
        have hlast' : (y :: tail).getLast? = some b := by simpa using hlast
        by_cases hty : t ≤ y
        · exact ⟨0, x, y, rfl, rfl, hxy, ⟨ht.1, hty⟩⟩
        · push Not at hty
          obtain ⟨j, t0, t1, hj0, hj1, hlt, hmem⟩ :=
            ih rfl hlast' hpw.of_cons (lt_of_lt_of_le hty ht.2) ⟨hty.le, ht.2⟩
          exact ⟨j + 1, t0, t1, hj0, hj1, hlt, hmem⟩

/-- The convex hull of `α.arcImage` equals the convex hull of its finite knot vertices. -/
theorem convexHull_arcImage_eq_knots (α : SimplePolygonalArc) :
    convexHull ℝ α.arcImage = convexHull ℝ {P | P ∈ α.knots.map α.toFun} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, t0, t1, hi0, hi1, hlt, ht01⟩ :=
      exists_knot_interval α.knots_head α.knots_last α.knots_pairwise_lt α.len_pos ht
    have hpos : 0 < t1 - t0 := sub_pos.mpr hlt
    set u : ℝ := (t - t0) / (t1 - t0)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht01.1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right ht01.2 t0)⟩
    have ht_eq : (1 - u) * t0 + u * t1 = t := by dsimp [u]; field_simp [hpos.ne']; ring
    rw [← ht_eq, (α.affine_on_knots i t0 t1 hi0 hi1).2 u hu]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (List.mem_map_of_mem (List.mem_of_getElem? hi0)))
      (subset_convexHull ℝ _ (List.mem_map_of_mem (List.mem_of_getElem? hi1)))
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  · refine convexHull_mono fun P hP => ?_
    simp only [mem_ofPred_eq, List.mem_map] at hP
    rcases hP with ⟨t, ht, rfl⟩
    exact ⟨t, mem_Icc_of_knots α.knots_head α.knots_last α.knots_pairwise_lt t ht, rfl⟩

/-- Total variation of `α.toFun` on `[0, α.len]` is at most `α.len`. -/
theorem eVariationOn_le_len (α : SimplePolygonalArc) :
    eVariationOn α.toFun (Set.Icc 0 α.len) ≤ ENNReal.ofReal α.len := by
  have hcomp := α.lipschitzWith_one_toFun.lipschitzOnWith.comp_eVariationOn_le
    (g := id) (s := Set.Icc 0 α.len) (mapsTo_id _)
  simpa [Function.comp_id, eVariationOn_id_Icc] using hcomp

/-- When `α.len ≤ 1`, the variation of `α.toFun` on `[0, 1]` is at most `1`. -/
theorem eVariationOn_Icc_zero_one_le (α : SimplePolygonalArc) (hlen : α.len ≤ 1) :
    eVariationOn α.toFun (Set.Icc 0 1) ≤ 1 := by
  let I01 : Set ℝ := Set.Icc 0 1
  have hsplit := eVariationOn.Icc_add_Icc (f := α.toFun) (s := I01)
    α.len_pos.le hlen ⟨α.len_pos.le, hlen⟩
  rw [inter_eq_self_of_subset_right (Icc_subset_Icc_right hlen),
    inter_eq_self_of_subset_right (Icc_subset_Icc_left α.len_pos.le), inter_self] at hsplit
  have hconst : eVariationOn α.toFun (Set.Icc α.len 1) = 0 :=
    eVariationOn.constant_on (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [α.toFun_of_len_le s hs.1, α.toFun_of_len_le t ht.1])
  change eVariationOn α.toFun I01 ≤ 1
  rw [← hsplit, hconst, add_zero]
  exact α.eVariationOn_le_len.trans (by simpa using ENNReal.ofReal_le_ofReal hlen)

end SimplePolygonalArc

/-- Every `SimplePolygonalArc` of length `α.len ≤ L` is a simple rectifiable arc of length at
most `L`. -/
theorem isSimpleArcOfLengthAtMost_of_simplePolygonalArc (α : SimplePolygonalArc) {L : ℝ}
    (hL : α.len ≤ L) : IsSimpleArcOfLengthAtMost L α.arcImage :=
  ⟨0, α.len, α.toFun, α.len_pos.le, α.continuous_toFun.continuousOn, α.injOn,
    α.eVariationOn_le_len.trans (ENNReal.ofReal_le_ofReal hL), α.arcImage_def⟩

/-- Every `SimplePolygonalArc` of length at most `1` is a planar unit arc. -/
theorem isUnitArc_of_simplePolygonalArc (α : SimplePolygonalArc) (hL : α.len ≤ 1) :
    IsUnitArc α.arcImage :=
  isSimpleArcOfLengthAtMost_of_simplePolygonalArc α hL

/-! ### 2. Rectifiable ordered-chain bound and wedge-shortening -/

/-- `polyChainLength` is nonnegative for every vertex list. -/
theorem polyChainLength_nonneg : ∀ pts : List Plane, 0 ≤ polyChainLength pts
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: Q :: rest => add_nonneg dist_nonneg (polyChainLength_nonneg (Q :: rest))

/-- Splitting `polyChainLength` across an interior vertex `P`. -/
theorem polyChainLength_append_cons :
    ∀ l₁ l₂ : List Plane, ∀ P : Plane,
      polyChainLength (l₁ ++ P :: l₂) = polyChainLength (l₁ ++ [P]) + polyChainLength (P :: l₂)
  | [], _, _ => by simp
  | [A], l₂, P => by simp
  | A :: B :: rest, l₂, P => by
      have ih := polyChainLength_append_cons (B :: rest) l₂ P
      simp only [List.cons_append, polyChainLength_cons_cons] at ih ⊢; rw [ih, add_assoc]

/-- Extended-real polygonal chain bound against `eVariationOn γ s` for monotone `ts` in `s`. -/
theorem ofReal_polyChainLength_le_eVariationOn {γ : ℝ → Plane} {s : Set ℝ} {ts : List ℝ}
    (hts_mem : ∀ t ∈ ts, t ∈ s) (hts_ord : ts.Pairwise (· ≤ ·)) :
    ENNReal.ofReal (polyChainLength (ts.map γ)) ≤ eVariationOn γ s := by
  induction ts generalizing s with
  | nil => simp
  | cons t0 rest ih =>
      rcases rest with _ | ⟨t1, tail⟩
      · simp
      · have ht01 : t0 ≤ t1 := List.rel_of_pairwise_cons hts_ord (by simp)
        have hs1 : IsGreatest (s ∩ Set.Iic t0) t0 :=
          ⟨⟨hts_mem t0 (by simp), le_rfl⟩, fun _ h => h.2⟩
        have hs2 : IsLeast (s ∩ Set.Ici t1) t1 :=
          ⟨⟨hts_mem t1 (by simp), le_rfl⟩, fun _ h => h.2⟩
        have hunion := eVariationOn.union' γ hs1 hs2 ht01
        have htail : ∀ t ∈ t1 :: tail, t ∈ s ∩ Set.Ici t1 := fun t ht =>
          ⟨hts_mem t (List.mem_cons_of_mem t0 ht), by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact le_rfl
            · exact List.rel_of_pairwise_cons hts_ord.of_cons ht'⟩
        have ih_step := ih htail hts_ord.of_cons
        simp only [List.map_cons, polyChainLength_cons_cons]
        rw [ENNReal.ofReal_add dist_nonneg (polyChainLength_nonneg _), ← edist_dist]
        calc
          edist (γ t0) (γ t1) + ENNReal.ofReal (polyChainLength ((t1 :: tail).map γ))
            ≤ edist (γ t0) (γ t1) + eVariationOn γ (s ∩ Set.Ici t1) := by gcongr
          _ = 0 + (edist (γ t0) (γ t1) + eVariationOn γ (s ∩ Set.Ici t1)) := (zero_add _).symm
          _ ≤ eVariationOn γ (s ∩ Set.Iic t0) +
                (edist (γ t0) (γ t1) + eVariationOn γ (s ∩ Set.Ici t1)) := by gcongr; exact zero_le
          _ = eVariationOn γ ((s ∩ Set.Iic t0) ∪ (s ∩ Set.Ici t1)) := by
              rw [← add_assoc]; exact hunion.symm
          _ ≤ eVariationOn γ s :=
              eVariationOn.mono γ (union_subset inter_subset_left inter_subset_left)

/-- **Ordered Contact Chains are Lower Bounds (`lem:ordered-chain`)**:
For any rectifiable curve `γ : ℝ → Plane` on `[0, ℓ]` and nondecreasing parameters `ts` in
`[0, ℓ]`, `polyChainLength (ts.map γ) ≤ (eVariationOn γ (Set.Icc 0 ℓ)).toReal`. -/
theorem rectifiable_ordered_chain_length_le {γ : ℝ → Plane} {ℓ : ℝ}
    (hrect : BoundedVariationOn γ (Set.Icc 0 ℓ)) {ts : List ℝ}
    (hts_mem : ∀ t ∈ ts, t ∈ Set.Icc 0 ℓ) (hts_ord : ts.Pairwise (· ≤ ·)) :
    polyChainLength (ts.map γ) ≤ (eVariationOn γ (Set.Icc 0 ℓ)).toReal := by
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hrect).mpr
    (ofReal_polyChainLength_le_eVariationOn hts_mem hts_ord)
  rwa [ENNReal.toReal_ofReal (polyChainLength_nonneg _)] at htr

/-- Closed planar ray `{V + s • u | 0 ≤ s}` from apex `V` in direction `u`. -/
def wedgeRay (V u : Plane) : Set Plane := {P | ∃ s : ℝ, 0 ≤ s ∧ P = V + s • u}

@[simp]
theorem mem_wedgeRay_iff {V u P : Plane} :
    P ∈ wedgeRay V u ↔ ∃ s : ℝ, 0 ≤ s ∧ P = V + s • u := by rfl

/-- The apex `V` lies on `wedgeRay V u`. -/
theorem self_mem_wedgeRay (V u : Plane) : V ∈ wedgeRay V u := ⟨0, le_rfl, by simp⟩

/-- Euclidean triangle equality holds if and only if `Y` lies on the closed segment `[X, Z]`. -/
theorem dist_add_dist_eq_iff_mem_segment (X Y Z : Plane) :
    dist X Y + dist Y Z = dist X Z ↔ Y ∈ segment ℝ X Z := by
  rw [dist_add_dist_eq_iff, mem_segment_iff_wbtw]

/-- Deleting an intermediate kink `Y` between `X` and `Z` never increases `polyChainLength`. -/
theorem polyChainLength_kink_erase (pre post : List Plane) (X Y Z : Plane) :
    polyChainLength (pre ++ [X, Z] ++ post) ≤ polyChainLength (pre ++ [X, Y, Z] ++ post) := by
  have h1 : pre ++ [X, Z] ++ post = pre ++ X :: Z :: post := by simp
  have h2 : pre ++ [X, Y, Z] ++ post = pre ++ X :: Y :: Z :: post := by simp
  rw [h1, h2, polyChainLength_append_cons pre (Z :: post) X,
    polyChainLength_append_cons pre (Y :: Z :: post) X]
  have h3 : polyChainLength (X :: Z :: post) = dist X Z + polyChainLength (Z :: post) := rfl
  have h4 : polyChainLength (X :: Y :: Z :: post) =
      dist X Y + dist Y Z + polyChainLength (Z :: post) := by
    simp only [polyChainLength_cons_cons, add_assoc]
  rw [h3, h4]; linarith [dist_triangle X Y Z]

/-- **Wedge-Shortening Principle (`lem:wedge`)**:
For `X ∈ wedgeRay V u₁` and `Z ∈ wedgeRay V u₂`, the boundary functional `Y ↦ dist X Y + dist Y Z`
attains its minimum `dist X Z` on `ℓ₁ ∪ ℓ₂` at `X` and `Z`, satisfies the triangle inequality with
equality iff `Y ∈ segment ℝ X Z`, and kink deletion never increases polygonal chain length. -/
theorem wedge_shortening {V u₁ u₂ X Z : Plane}
    (hX : X ∈ wedgeRay V u₁) (hZ : Z ∈ wedgeRay V u₂) :
    X ∈ segment ℝ X Z ∩ (wedgeRay V u₁ ∪ wedgeRay V u₂) ∧
      Z ∈ segment ℝ X Z ∩ (wedgeRay V u₁ ∪ wedgeRay V u₂) ∧
      IsLeast ((fun Y => dist X Y + dist Y Z) '' (wedgeRay V u₁ ∪ wedgeRay V u₂)) (dist X Z) ∧
      ∀ Y : Plane,
        dist X Z ≤ dist X Y + dist Y Z ∧
          (dist X Y + dist Y Z = dist X Z ↔ Y ∈ segment ℝ X Z) ∧
          ∀ pre post : List Plane,
            polyChainLength (pre ++ [X, Z] ++ post) ≤
              polyChainLength (pre ++ [X, Y, Z] ++ post) :=
  ⟨⟨left_mem_segment ℝ X Z, Or.inl hX⟩, ⟨right_mem_segment ℝ X Z, Or.inr hZ⟩,
    ⟨⟨X, Or.inl hX, by simp⟩, by rintro _ ⟨Y, _, rfl⟩; exact dist_triangle X Y Z⟩,
    fun Y => ⟨dist_triangle X Y Z, dist_add_dist_eq_iff_mem_segment X Y Z,
      fun pre post => polyChainLength_kink_erase pre post X Y Z⟩⟩

/-! ### 3. Wetzel--Wichiramala polygonal reduction -/

/-- Subset monotonicity of `IsCoveredBy`. -/
theorem IsCoveredBy.mono {C K₁ K₂ : Set Plane} (h : IsCoveredBy C K₂) (hsub : K₁ ⊆ K₂) :
    IsCoveredBy C K₁ := by rcases h with ⟨f, hf⟩; exact ⟨f, hsub.trans hf⟩

/-- A convex set `C` covers `convexHull ℝ K` if and only if it covers `K`. -/
theorem isCoveredBy_convexHull_iff {C : Set Plane} (hC : Convex ℝ C) (K : Set Plane) :
    IsCoveredBy C (convexHull ℝ K) ↔ IsCoveredBy C K :=
  ⟨fun h => h.mono (subset_convexHull ℝ K), fun ⟨f, hf⟩ =>
    ⟨f, convexHull_min hf (by
      simpa [IsometryEquiv.coeFn_toRealAffineIsometryEquiv] using
        hC.affine_image f.toRealAffineIsometryEquiv.toAffineMap)⟩⟩

private def polySegments : List Plane → Set Plane
  | P :: Q :: rest => segment ℝ P Q ∪ polySegments (Q :: rest)
  | _ => ∅

private noncomputable def segClamp (A B : Plane) (t : ℝ) : Plane :=
  let u := max 0 (min 1 (t / dist A B))
  (1 - u) • A + u • B

private lemma segClamp_of_le_zero (A B : Plane) {t : ℝ} (ht : t ≤ 0) : segClamp A B t = A := by
  unfold segClamp
  have hdiv : t / dist A B ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht dist_nonneg
  have hu : max 0 (min 1 (t / dist A B)) = 0 :=
    max_eq_left ((min_le_right 1 _).trans hdiv)
  simp [hu]

private lemma segClamp_of_dist_le (A B : Plane) (hAB : A ≠ B) {t : ℝ} (ht : dist A B ≤ t) :
    segClamp A B t = B := by
  unfold segClamp
  have hdiv : 1 ≤ t / dist A B := (one_le_div (dist_pos.mpr hAB)).mpr ht
  have hu : max 0 (min 1 (t / dist A B)) = 1 := by rw [min_eq_left hdiv, max_eq_right zero_le_one]
  simp [hu]

private lemma segClamp_eq_affine {A B : Plane} (hAB : A ≠ B) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (dist A B)) :
    segClamp A B t = (1 - t / dist A B) • A + (t / dist A B) • B := by
  unfold segClamp
  have hd : 0 < dist A B := dist_pos.mpr hAB
  rw [min_eq_right ((div_le_one hd).mpr ht.2), max_eq_right (div_nonneg ht.1 hd.le)]

private lemma segClamp_mem_segment (A B : Plane) (t : ℝ) : segClamp A B t ∈ segment ℝ A B := by
  rw [segment_eq_image]
  exact ⟨max 0 (min 1 (t / dist A B)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩

private lemma dist_segClamp_le (A B : Plane) (s t : ℝ) :
    dist (segClamp A B s) (segClamp A B t) ≤ |s - t| := by
  by_cases hAB : A = B
  · subst hAB; unfold segClamp; simp
  · have hd : 0 < dist A B := dist_pos.mpr hAB
    let u (x : ℝ) := max 0 (min 1 (x / dist A B))
    have hdiff : segClamp A B s - segClamp A B t = (u s - u t) • (B - A) := by
      unfold segClamp; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, u]; ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm B A]
    have hlip : LipschitzWith 1 (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
      (LipschitzWith.id.const_min 1).const_max 0
    have hu_le : |u s - u t| ≤ |s / dist A B - t / dist A B| := by
      simpa [Real.dist_eq, u] using hlip.dist_le_mul (s / dist A B) (t / dist A B)
    calc
      |u s - u t| * dist A B ≤ |s / dist A B - t / dist A B| * dist A B :=
        mul_le_mul_of_nonneg_right hu_le hd.le
      _ = |(s - t) / dist A B| * dist A B := by rw [sub_div]
      _ = |s - t| := by rw [abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']

private noncomputable def polyInterp : List Plane → ℝ → Plane
  | [], _ => 0
  | [P], _ => P
  | P :: Q :: rest, t =>
      if t ≤ dist P Q then segClamp P Q t else polyInterp (Q :: rest) (t - dist P Q)

private noncomputable def polyKnots : List Plane → List ℝ
  | [] => []
  | [_] => [0]
  | P :: Q :: rest => 0 :: (polyKnots (Q :: rest)).map (· + dist P Q)

private lemma polyInterp_zero_of_head {ws : List Plane} {P : Plane} (hhd : ws.head? = some P) :
    ∀ t ≤ 0, polyInterp ws t = P := by
  rcases ws with _ | ⟨A, _ | ⟨B, rest⟩⟩
  · simp only [List.head?_nil, reduceCtorEq] at hhd
  · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd; intro _ _; rfl
  · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    intro t ht
    change (if t ≤ dist A B then segClamp A B t else _) = A
    rw [ite_eq_left_iff.mpr fun h => False.elim (h (ht.trans dist_nonneg)),
      segClamp_of_le_zero A B ht]

private lemma polyInterp_of_len_le :
    ∀ {ws : List Plane} {Q : Plane}, ws.IsChain (· ≠ ·) → ws.getLast? = some Q →
      ∀ t ≥ polyChainLength ws, polyInterp ws t = Q
  | [], _, _, hlast, _, _ => by simp at hlast
  | [R], _, _, hlast, _, _ => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact hlast
  | A :: B :: rest, Q, hch, hlast, t, ht => by
      have hAB : A ≠ B := List.IsChain.rel hch
      have hlast' : (B :: rest).getLast? = some Q := by simpa using hlast
      change (if t ≤ dist A B then segClamp A B t else polyInterp (B :: rest) (t - dist A B)) = Q
      split_ifs with htd
      · have hlen0 : polyChainLength (B :: rest) = 0 :=
          le_antisymm (by simp only [polyChainLength_cons_cons] at ht; linarith)
            (polyChainLength_nonneg _)
        rcases rest with _ | ⟨C, tail⟩
        · simp only [List.getLast?_singleton, Option.some.injEq] at hlast'; subst hlast'
          exact segClamp_of_dist_le A B hAB
            (by simp only [polyChainLength_cons_cons, polyChainLength_singleton, add_zero] at ht
                exact ht)
        · have hBC : B ≠ C := List.IsChain.rel hch.tail
          simp only [polyChainLength_cons_cons] at hlen0
          linarith [dist_pos.mpr hBC, polyChainLength_nonneg (C :: tail)]
      · exact polyInterp_of_len_le hch.tail hlast' (t - dist A B)
          (by simp only [List.tail_cons, polyChainLength_cons_cons] at ht ⊢; linarith)

private lemma dist_polyInterp_le :
    ∀ (ws : List Plane), ws.IsChain (· ≠ ·) →
      ∀ s t : ℝ, dist (polyInterp ws s) (polyInterp ws t) ≤ |s - t|
  | [], _, _, _ => by simp [polyInterp]
  | [_], _, _, _ => by simp [polyInterp]
  | A :: B :: rest, hch, s, t => by
      have hAB : A ≠ B := List.IsChain.rel hch
      wlog hst : s ≤ t generalizing s t
      · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      set d := dist A B
      change dist (if s ≤ d then segClamp A B s else polyInterp (B :: rest) (s - d))
        (if t ≤ d then segClamp A B t else polyInterp (B :: rest) (t - d)) ≤ t - s
      by_cases htd : t ≤ d
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h (hst.trans htd)),
          ite_eq_left_iff.mpr fun h => False.elim (h htd)]
        have h := dist_segClamp_le A B s t
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h
      · push Not at htd
        rw [ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr htd h)]
        by_cases hsd : s ≤ d
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hsd)]
          have hB1 : segClamp A B d = B := segClamp_of_dist_le A B hAB le_rfl
          have hB2 : polyInterp (B :: rest) 0 = B := polyInterp_zero_of_head rfl 0 le_rfl
          have h1 : dist (segClamp A B s) B ≤ d - s := by
            have h := dist_segClamp_le A B s d
            rw [hB1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsd)] at h
            exact h
          have h2 : dist B (polyInterp (B :: rest) (t - d)) ≤ t - d := by
            have h := dist_polyInterp_le (B :: rest) hch.tail 0 (t - d)
            rw [hB2, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr htd.le)] at h
            exact h
          linarith [dist_triangle (segClamp A B s) B (polyInterp (B :: rest) (t - d))]
        · push Not at hsd
          rw [ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr hsd h)]
          have h := dist_polyInterp_le (B :: rest) hch.tail (s - d) (t - d)
          have hsub : (s - d) - (t - d) = s - t := by ring
          rwa [hsub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h

private lemma polyKnots_props :
    ∀ {ws : List Plane}, ws ≠ [] → ws.IsChain (· ≠ ·) →
      (polyKnots ws).head? = some 0 ∧
        (polyKnots ws).getLast? = some (polyChainLength ws) ∧
        (polyKnots ws).Pairwise (· < ·) ∧
        (∀ x ∈ polyKnots ws, 0 ≤ x) ∧
        ∀ (i : ℕ) (t0 t1 : ℝ),
          (polyKnots ws)[i]? = some t0 → (polyKnots ws)[i + 1]? = some t1 →
            dist (polyInterp ws t0) (polyInterp ws t1) = t1 - t0 ∧
              ∀ u ∈ Set.Icc (0 : ℝ) 1,
                polyInterp ws ((1 - u) * t0 + u * t1) =
                  (1 - u) • polyInterp ws t0 + u • polyInterp ws t1
  | [], hne, _ => False.elim (hne rfl)
  | [A], _, _ => ⟨rfl, rfl, by simp [polyKnots], by simp [polyKnots], fun i _ _ h0 h1 => by
      rcases i with _ | i <;> simp [polyKnots] at h0 h1⟩
  | A :: B :: rest, _, hch => by
      have hAB : A ≠ B := List.IsChain.rel hch
      have hd : 0 < dist A B := dist_pos.mpr hAB
      obtain ⟨hhd, hlast, hpw, hnn, haff_ih⟩ := polyKnots_props (by simp) hch.tail
      dsimp only [List.tail_cons] at hhd hlast hpw hnn haff_ih
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp only [polyKnots, polyChainLength_cons_cons]
        rcases hpk : polyKnots (B :: rest) with _ | ⟨k0, ktail⟩
        · simp [hpk] at hhd
        · rw [List.map_cons, List.getLast?_cons_cons]
          change ((k0 :: ktail).map (· + dist A B)).getLast? = _
          rw [List.getLast?_map]
          rw [hpk] at hlast
          rw [hlast]
          simp [add_comm]
      · simp only [polyKnots, List.pairwise_cons, List.mem_map]
        exact ⟨fun _ ⟨x, hx, heq⟩ => heq ▸ add_pos_of_nonneg_of_pos (hnn x hx) hd,
          hpw.map _ fun _ _ h => add_lt_add_of_lt_of_le h le_rfl⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · rcases List.mem_map.mp hy' with ⟨x, hx, rfl⟩; linarith [hnn x hx, hd]
      · intro i t0 t1 hi0 hi1
        have eval_shift : ∀ w ≥ 0, polyInterp (A :: B :: rest) (w + dist A B) =
            polyInterp (B :: rest) w := by
          intro w hw
          change (if w + dist A B ≤ dist A B then segClamp A B (w + dist A B)
            else polyInterp (B :: rest) (w + dist A B - dist A B)) = _
          by_cases hw0 : w = 0
          · subst hw0
            rw [zero_add, ite_eq_left_iff.mpr fun h => False.elim (h le_rfl),
              segClamp_of_dist_le A B hAB le_rfl, polyInterp_zero_of_head rfl 0 le_rfl]
          · have hpos : ¬ w + dist A B ≤ dist A B := by
              linarith [lt_of_le_of_ne hw (Ne.symm hw0)]
            rw [ite_eq_right_iff.mpr fun h => False.elim (hpos h), add_sub_cancel_right]
        rcases i with _ | j
        · rw [List.head?_eq_getElem?] at hhd
          simp only [polyKnots, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_map, hhd, Option.map_some, zero_add, Option.some.injEq] at hi0 hi1
          subst hi0 hi1
          have h0 : polyInterp (A :: B :: rest) 0 = A := polyInterp_zero_of_head rfl 0 le_rfl
          have hd_val : polyInterp (A :: B :: rest) (dist A B) = B := by
            have hB : polyInterp (B :: rest) 0 = B :=
              polyInterp_zero_of_head (ws := B :: rest) rfl 0 le_rfl
            simpa [hB] using eval_shift 0 le_rfl
          refine ⟨by rw [h0, hd_val, sub_zero], fun u hu => ?_⟩
          have hud : (1 - u) * 0 + u * dist A B ∈ Set.Icc 0 (dist A B) :=
            ⟨by nlinarith [hu.1, hd], by nlinarith [hu.2, hd]⟩
          rw [h0, hd_val]
          change (if (1 - u) * 0 + u * dist A B ≤ dist A B then _ else _) = _
          rw [ite_eq_left_iff.mpr fun h => False.elim (h hud.2), segClamp_eq_affine hAB hud]
          have hdiv : ((1 - u) * 0 + u * dist A B) / dist A B = u := by field_simp [hd.ne']; ring
          rw [hdiv]
        · simp only [polyKnots, List.getElem?_cons_succ, List.getElem?_map] at hi0 hi1
          rcases h0' : (polyKnots (B :: rest))[j]? with _ | z0
          · rw [h0'] at hi0; simp only [Option.map_none, reduceCtorEq] at hi0
          · rw [h0'] at hi0; simp only [Option.map_some, Option.some.injEq] at hi0
            rcases h1' : (polyKnots (B :: rest))[j + 1]? with _ | z1
            · rw [h1'] at hi1; simp only [Option.map_none, reduceCtorEq] at hi1
            · rw [h1'] at hi1; simp only [Option.map_some, Option.some.injEq] at hi1
              subst hi0 hi1
              obtain ⟨hdist, haff⟩ := haff_ih j z0 z1 h0' h1'
              have hz0 : 0 ≤ z0 := hnn z0 (List.mem_of_getElem? h0')
              have hz1 : 0 ≤ z1 := hnn z1 (List.mem_of_getElem? h1')
              refine ⟨by rw [eval_shift z0 hz0, eval_shift z1 hz1, hdist]; ring, fun u hu => ?_⟩
              have hw : 0 ≤ (1 - u) * z0 + u * z1 :=
                add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hz0) (mul_nonneg hu.1 hz1)
              have hlin : (1 - u) * (z0 + dist A B) + u * (z1 + dist A B) =
                  ((1 - u) * z0 + u * z1) + dist A B := by ring
              rw [hlin, eval_shift _ hw, eval_shift z0 hz0, eval_shift z1 hz1, haff u hu]

private lemma polyInterp_mem_segments :
    ∀ {ws : List Plane}, 2 ≤ ws.length → ∀ t, polyInterp ws t ∈ polySegments ws
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | A :: B :: rest, _, t => by
      change (if t ≤ dist A B then segClamp A B t else polyInterp (B :: rest) (t - dist A B)) ∈ _
      split_ifs with htd
      · exact Or.inl (segClamp_mem_segment A B t)
      · rcases rest with _ | ⟨C, tail⟩
        · exact Or.inl (by simpa [polyInterp] using right_mem_segment ℝ A B)
        · exact Or.inr (polyInterp_mem_segments (by simp) _)

private noncomputable def arcOfSimpleChain (ws : List Plane) (hlen2 : 2 ≤ ws.length)
    (hch : ws.IsChain (· ≠ ·)) (hinj : Set.InjOn (polyInterp ws) (Set.Icc 0 (polyChainLength ws))) :
    SimplePolygonalArc :=
  have hne : ws ≠ [] := by intro h; simp [h] at hlen2
  have hlen_pos : 0 < polyChainLength ws := by
    rcases ws with _ | ⟨A, _ | ⟨B, rest⟩⟩
    · simp at hlen2
    · simp at hlen2
    · simp only [polyChainLength_cons_cons]
      exact add_pos_of_pos_of_nonneg (dist_pos.mpr (List.IsChain.rel hch))
        (polyChainLength_nonneg _)
  let hkp := polyKnots_props hne hch
  { len := polyChainLength ws
    len_pos := hlen_pos
    toFun := polyInterp ws
    toFun_of_le_zero := fun t ht => by
      rcases hhd : ws.head? with _ | P
      · exact False.elim (hne (List.head?_eq_none_iff.mp hhd))
      · rw [polyInterp_zero_of_head hhd t ht, polyInterp_zero_of_head hhd 0 le_rfl]
    toFun_of_len_le := fun t ht => by
      rcases hlast : ws.getLast? with _ | Q
      · exact False.elim (hne (List.getLast?_eq_none_iff.mp hlast))
      · rw [polyInterp_of_len_le hch hlast t ht, polyInterp_of_len_le hch hlast _ le_rfl]
    lipschitz_one := dist_polyInterp_le ws hch
    injOn := hinj
    knots := polyKnots ws
    knots_head := hkp.1
    knots_last := hkp.2.1
    knots_pairwise_lt := hkp.2.2.1
    affine_on_knots := hkp.2.2.2.2 }

private lemma suffixChain_exists :
    ∀ {ws : List Plane} {Q : Plane}, ws.IsChain (· ≠ ·) → ws.getLast? = some Q →
      ∀ {t₀ : ℝ}, 0 ≤ t₀ → t₀ < polyChainLength ws →
        ∃ suf : List Plane,
          2 ≤ suf.length ∧ suf.IsChain (· ≠ ·) ∧
            suf.head? = some (polyInterp ws t₀) ∧ suf.getLast? = some Q ∧
            polyChainLength suf = polyChainLength ws - t₀ ∧
            polySegments suf ⊆ polySegments ws ∧
            ∀ s ≥ 0, polyInterp suf s = polyInterp ws (t₀ + s)
  | [], _, _, hlast, _, _, _ => by simp at hlast
  | [_], _, _, _, _, ht0, hlt => by simp at hlt; linarith
  | A :: B :: rest, Q, hch, hlast, t₀, ht0, hlt => by
      have hAB : A ≠ B := List.IsChain.rel hch
      have hlast' : (B :: rest).getLast? = some Q := by simpa using hlast
      set d := dist A B
      by_cases htd : t₀ < d
      · set Z := segClamp A B t₀
        have ht0_eq : polyInterp (A :: B :: rest) t₀ = Z := by
          change (if t₀ ≤ d then segClamp A B t₀ else _) = Z
          exact ite_eq_left_iff.mpr fun h => False.elim (h htd.le)
        have hZB : Z ≠ B := by
          intro hEq
          have h1 : Set.InjOn (polyInterp [A, B]) (Set.Icc 0 (polyChainLength [A, B])) := by
            intro s hs t ht heq
            have hs' : s ∈ Set.Icc 0 d := by simpa [d] using hs
            have ht' : t ∈ Set.Icc 0 d := by simpa [d] using ht
            change (if s ≤ d then segClamp A B s else _) =
              (if t ≤ d then segClamp A B t else _) at heq
            rw [ite_eq_left_iff.mpr fun h => False.elim (h hs'.2),
              ite_eq_left_iff.mpr fun h => False.elim (h ht'.2),
              segClamp_eq_affine hAB hs', segClamp_eq_affine hAB ht'] at heq
            have hsub : ((s - t) / d) • (B - A) = 0 := by
              have h0 := sub_eq_zero.mpr heq; convert h0 using 1
              ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, d]; ring
            rcases smul_eq_zero.mp hsub with hc | hv
            · exact sub_eq_zero.mp
                ((div_eq_zero_iff.mp hc).resolve_right (dist_pos.mpr hAB).ne')
            · exact False.elim (hAB (sub_eq_zero.mp hv).symm)
          have heqB : polyInterp [A, B] t₀ = polyInterp [A, B] d := by
            change (if t₀ ≤ d then segClamp A B t₀ else _) =
              (if d ≤ d then segClamp A B d else _)
            rw [ite_eq_left_iff.mpr fun h => False.elim (h htd.le),
              ite_eq_left_iff.mpr fun h => False.elim (h le_rfl),
              segClamp_of_dist_le A B hAB le_rfl]
            exact hEq
          have ht_eq := h1 ⟨ht0, by simpa [d] using htd.le⟩
            ⟨(dist_pos.mpr hAB).le, by simp⟩ heqB
          exact htd.ne ht_eq
        have hdist_ZB : dist Z B = d - t₀ := by
          dsimp [Z]
          rw [segClamp_eq_affine hAB ⟨ht0, htd.le⟩]
          have hdiff : ((1 - t₀ / d) • A + (t₀ / d) • B) - B = -((1 - t₀ / d) • (B - A)) := by
            ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
          have h1u : 0 ≤ 1 - t₀ / d :=
            sub_nonneg.mpr ((div_le_one (dist_pos.mpr hAB)).mpr htd.le)
          rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1u,
            ← dist_eq_norm, dist_comm B A, sub_mul, one_mul,
            div_mul_cancel₀ _ (dist_pos.mpr hAB).ne']
        refine ⟨Z :: B :: rest, by simp, List.IsChain.cons_cons hZB hch.tail,
          by simp [ht0_eq], by simpa using hlast',
          by simp [hdist_ZB]; ring, ?_, ?_⟩
        · refine union_subset_union_left _ ?_
          exact (convex_segment A B).segment_subset (segClamp_mem_segment A B t₀)
            (right_mem_segment ℝ A B)
        · intro s hs
          change (if s ≤ dist Z B then segClamp Z B s else polyInterp (B :: rest) (s - dist Z B)) =
            (if t₀ + s ≤ d then segClamp A B (t₀ + s) else polyInterp (B :: rest) (t₀ + s - d))
          rw [hdist_ZB]
          by_cases hsd : s ≤ d - t₀
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h hsd),
              ite_eq_left_iff.mpr fun h => False.elim (h (by linarith)),
              segClamp_eq_affine hZB ⟨hs, hdist_ZB ▸ hsd⟩,
              segClamp_eq_affine hAB ⟨by linarith, by linarith⟩, hdist_ZB]
            dsimp [Z]; rw [segClamp_eq_affine hAB ⟨ht0, htd.le⟩]
            have hd_ne : d ≠ 0 := (dist_pos.mpr hAB).ne'
            have hdt_ne : d - t₀ ≠ 0 := (sub_pos.mpr htd).ne'
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            dsimp [d] at hd_ne hdt_ne ⊢
            field_simp; ring
          · push Not at hsd
            rw [ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr hsd h),
              ite_eq_right_iff.mpr fun h => False.elim (by linarith)]
            congr 1; ring
      · push Not at htd
        have hlt' : t₀ - d < polyChainLength (B :: rest) := by
          simp only [polyChainLength_cons_cons] at hlt; linarith
        obtain ⟨suf, hlen2, hsuf_ch, hsuf_hd, hsuf_last, hsuf_len, hsuf_seg, hsuf_eval⟩ :=
          suffixChain_exists hch.tail hlast' (sub_nonneg.mpr htd) hlt'
        have ht0_eq : polyInterp (A :: B :: rest) t₀ = polyInterp (B :: rest) (t₀ - d) := by
          change (if t₀ ≤ d then segClamp A B t₀ else _) = _
          by_cases hteq : t₀ = d
          · subst hteq
            rw [ite_eq_left_iff.mpr fun h => False.elim (h le_rfl), sub_self,
              segClamp_of_dist_le A B hAB le_rfl, polyInterp_zero_of_head rfl 0 le_rfl]
          · rw [ite_eq_right_iff.mpr fun h =>
              False.elim (lt_of_le_of_ne htd (Ne.symm hteq) |>.not_ge h)]
        refine ⟨suf, hlen2, hsuf_ch, ht0_eq ▸ hsuf_hd, hsuf_last,
          by simp [hsuf_len, d]; ring, hsuf_seg.trans subset_union_right, ?_⟩
        intro s hs
        rw [hsuf_eval s hs]
        change _ = (if t₀ + s ≤ d then segClamp A B (t₀ + s) else _)
        by_cases hts0 : t₀ + s = d
        · have hs0 : s = 0 := by linarith
          have ht0d : t₀ = d := by linarith
          subst hs0 ht0d
          rw [add_zero, sub_self, add_zero, ite_eq_left_iff.mpr fun h => False.elim (h le_rfl),
            segClamp_of_dist_le A B hAB le_rfl, polyInterp_zero_of_head rfl 0 le_rfl]
        · have hgt : ¬ t₀ + s ≤ d := not_le.mpr (lt_of_le_of_ne (by linarith) (Ne.symm hts0))
          rw [ite_eq_right_iff.mpr fun h => False.elim (hgt h)]
          congr 1; ring

private lemma exists_simpleChain_of_list :
    ∀ (vs : List Plane) {P Q : Plane},
      vs.head? = some P → vs.getLast? = some Q → P ≠ Q →
        ∃ ws : List Plane,
          2 ≤ ws.length ∧ ws.IsChain (· ≠ ·) ∧
            ws.head? = some P ∧ ws.getLast? = some Q ∧
            Set.InjOn (polyInterp ws) (Set.Icc 0 (polyChainLength ws)) ∧
            polyChainLength ws ≤ polyChainLength vs ∧
            polySegments ws ⊆ polySegments vs
  | [], _, _, hhd, _, _ => by simp at hhd
  | [R], _, _, hhd, hlast, hPQ => by
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlast
      exact False.elim (hPQ (hhd ▸ hlast))
  | A :: B :: rest, P, Q, hhd, hlast, hPQ => by
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      have hlast' : (B :: rest).getLast? = some Q := by simpa using hlast
      have twoPt_inj : ∀ {X Y : Plane}, X ≠ Y →
          Set.InjOn (polyInterp [X, Y]) (Set.Icc 0 (polyChainLength [X, Y])) := by
        intro X Y hXY s hs t ht heq
        have hd : 0 < dist X Y := dist_pos.mpr hXY
        have hs' : s ∈ Set.Icc 0 (dist X Y) := by simpa using hs
        have ht' : t ∈ Set.Icc 0 (dist X Y) := by simpa using ht
        change (if s ≤ dist X Y then segClamp X Y s else _) =
          (if t ≤ dist X Y then segClamp X Y t else _) at heq
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hs'.2),
          ite_eq_left_iff.mpr fun h => False.elim (h ht'.2),
          segClamp_eq_affine hXY hs', segClamp_eq_affine hXY ht'] at heq
        have hsub : ((s - t) / dist X Y) • (Y - X) = 0 := by
          have h0 := sub_eq_zero.mpr heq; convert h0 using 1
          ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
        rcases smul_eq_zero.mp hsub with hc | hv
        · exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right hd.ne')
        · exact False.elim (hXY (sub_eq_zero.mp hv).symm)
      by_cases hBQ : B = Q
      · subst hBQ
        exact ⟨[A, B], by simp, by simp [hPQ], rfl, rfl, twoPt_inj hPQ,
          by simp only [polyChainLength_cons_cons, polyChainLength_singleton, add_zero,
               le_add_iff_nonneg_right]
             exact polyChainLength_nonneg _,
          by simp [polySegments]⟩
      · obtain ⟨ws0, hlen2, hch0, hhd0, hlast0, hinj0, hlen_le0, hseg0⟩ :=
          exists_simpleChain_of_list (B :: rest) rfl hlast' hBQ
        let β := arcOfSimpleChain ws0 hlen2 hch0 hinj0
        have hseg_comp : IsCompact (segment ℝ A B) := by
          rw [segment_eq_image]
          exact isCompact_Icc.image
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        let T : Set ℝ := {t ∈ Set.Icc 0 β.len | β.toFun t ∈ segment ℝ A B}
        have hT_cl : IsClosed T :=
          isClosed_Icc.inter (hseg_comp.isClosed.preimage β.continuous_toFun)
        have h0_T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, β.len_pos.le⟩, by
          change polyInterp ws0 0 ∈ segment ℝ A B
          rw [polyInterp_zero_of_head hhd0 0 le_rfl]; exact right_mem_segment ℝ A B⟩
        have hT_bdd : BddAbove T := ⟨β.len, fun _ ht => ht.1.2⟩
        set tstar := sSup T
        have ht_mem : tstar ∈ T := hT_cl.csSup_mem ⟨0, h0_T⟩ hT_bdd
        set Z := polyInterp ws0 tstar
        have hZ_seg : Z ∈ segment ℝ A B := ht_mem.2
        have hAZ_le : dist A Z ≤ dist A B := by
          rcases (segment_eq_image ℝ A B ▸ hZ_seg) with ⟨u, ⟨hu0, hu1⟩, hZu⟩
          have hd : ((1 - u) • A + u • B) - A = u • (B - A) := by
            ext k; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
          rw [← hZu, dist_comm, dist_eq_norm, hd, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hu0, ← dist_eq_norm, dist_comm B A]
          exact mul_le_of_le_one_left dist_nonneg hu1
        by_cases ht_end : tstar = polyChainLength ws0
        · have hZQ : Z = Q := by
            rw [← polyInterp_of_len_le hch0 hlast0 (polyChainLength ws0) le_rfl, ← ht_end]
          rw [hZQ] at hZ_seg hAZ_le
          refine ⟨[A, Q], by simp, by simp [hPQ], rfl, rfl, twoPt_inj hPQ,
            by simp; linarith [polyChainLength_nonneg (B :: rest)], ?_⟩
          simp only [polySegments, union_empty]
          exact ((convex_segment A B).segment_subset (left_mem_segment ℝ A B) hZ_seg).trans
            subset_union_left
        · have htl : tstar < polyChainLength ws0 := lt_of_le_of_ne ht_mem.1.2 ht_end
          obtain ⟨suf, hsuf2, hsuf_ch, hsuf_hd, hsuf_last, hsuf_len, hsuf_seg, hsuf_eval⟩ :=
            suffixChain_exists hch0 hlast0 ht_mem.1.1 htl
          have hsuf_inj : Set.InjOn (polyInterp suf) (Set.Icc 0 (polyChainLength suf)) := by
            intro s hs t ht heq
            rw [hsuf_eval s hs.1, hsuf_eval t ht.1] at heq
            linarith [hinj0 ⟨by linarith [ht_mem.1.1, hs.1], by linarith [hs.2, hsuf_len]⟩
              ⟨by linarith [ht_mem.1.1, ht.1], by linarith [ht.2, hsuf_len]⟩ heq]
          by_cases hAZ : A = Z
          · exact ⟨suf, hsuf2, hsuf_ch, hAZ ▸ hsuf_hd, hsuf_last, hsuf_inj,
              by simp; linarith [ht_mem.1.1, @dist_nonneg _ _ A B],
              hsuf_seg.trans (hseg0.trans subset_union_right)⟩
          · rcases suf with _ | ⟨W0, suf_tail⟩
            · simp at hsuf2
            · simp only [List.head?_cons, Option.some.injEq] at hsuf_hd; subst hsuf_hd
              refine ⟨A :: Z :: suf_tail, by simp, List.IsChain.cons_cons hAZ hsuf_ch,
                rfl, by simpa using hsuf_last, ?_,
                by simp at hsuf_len ⊢; linarith [ht_mem.1.1], ?_⟩
              · intro s hs t ht heq
                set d := dist A Z
                have hd : 0 < d := dist_pos.mpr hAZ
                change (if s ≤ d then segClamp A Z s else polyInterp (Z :: suf_tail) (s - d)) =
                  (if t ≤ d then segClamp A Z t else polyInterp (Z :: suf_tail) (t - d)) at heq
                have no_hit : ∀ r ∈ Set.Ioc 0 (polyChainLength (Z :: suf_tail)),
                    polyInterp (Z :: suf_tail) r ∉ segment ℝ A Z := by
                  intro r hr hmem
                  have hsub_AB := (convex_segment A B).segment_subset
                    (left_mem_segment ℝ A B) hZ_seg
                  have hmem' : polyInterp ws0 (tstar + r) ∈ segment ℝ A Z := by
                    rw [← hsuf_eval r hr.1.le]; exact hmem
                  have h_in_T : tstar + r ∈ T := ⟨⟨by linarith [ht_mem.1.1, hr.1],
                    by change tstar + r ≤ polyChainLength ws0; linarith [hr.2, hsuf_len]⟩,
                    hsub_AB hmem'⟩
                  linarith [le_csSup hT_bdd h_in_T, hr.1]
                by_cases hsd : s ≤ d <;> by_cases htd : t ≤ d
                · rw [ite_eq_left_iff.mpr fun h => False.elim (h hsd),
                    ite_eq_left_iff.mpr fun h => False.elim (h htd)] at heq
                  exact twoPt_inj hAZ ⟨hs.1, by simpa using hsd⟩
                    ⟨ht.1, by simpa using htd⟩ (by
                      change (if s ≤ d then _ else _) = (if t ≤ d then _ else _)
                      rwa [ite_eq_left_iff.mpr fun h => False.elim (h hsd),
                        ite_eq_left_iff.mpr fun h => False.elim (h htd)])
                · push Not at htd
                  rw [ite_eq_left_iff.mpr fun h => False.elim (h hsd),
                    ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr htd h)] at heq
                  exact False.elim (no_hit (t - d)
                    ⟨sub_pos.mpr htd, by simp at ht ⊢; linarith⟩
                    (heq ▸ segClamp_mem_segment A Z s))
                · push Not at hsd
                  rw [ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr hsd h),
                    ite_eq_left_iff.mpr fun h => False.elim (h htd)] at heq
                  exact False.elim (no_hit (s - d)
                    ⟨sub_pos.mpr hsd, by simp at hs ⊢; linarith⟩
                    (heq.symm ▸ segClamp_mem_segment A Z t))
                · push Not at hsd htd
                  rw [ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr hsd h),
                    ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr htd h)] at heq
                  linarith [hsuf_inj ⟨(sub_pos.mpr hsd).le, by simp at hs ⊢; linarith⟩
                    ⟨(sub_pos.mpr htd).le, by simp at ht ⊢; linarith⟩ heq]
              · exact union_subset_union
                  ((convex_segment A B).segment_subset (left_mem_segment ℝ A B) hZ_seg)
                  (hsuf_seg.trans hseg0)

private lemma isometryEquiv_plane_decomp (f : Plane ≃ᵢ Plane) :
    let u := f !₂[1, 0] - f 0
    let v := f !₂[0, 1] - f 0
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ ∀ p : Plane, f p = f 0 + p 0 • u + p 1 • v := by
  set g := f.toRealAffineIsometryEquiv
  set L := g.linearIsometryEquiv
  have hfg : ∀ p : Plane, f p = g p := fun _ =>
    (IsometryEquiv.coeFn_toRealAffineIsometryEquiv f ▸ rfl)
  have hgL : ∀ p : Plane, g p = g 0 + L p := fun p => by
    simpa [vadd_eq_add, add_comm] using g.toAffineMap.map_vadd 0 p
  have hu : f !₂[1, 0] - f 0 = L !₂[1, 0] := by rw [hfg, hfg, hgL]; abel
  have hv : f !₂[0, 1] - f 0 = L !₂[0, 1] := by rw [hfg, hfg, hgL]; abel
  have he1 : ‖(!₂[1, 0] : Plane)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have he2 : ‖(!₂[0, 1] : Plane)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have he12 : inner ℝ (!₂[1, 0] : Plane) (!₂[0, 1] : Plane) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨by rw [hu, L.norm_map, he1], by rw [hv, L.norm_map, he2],
    by rw [hu, hv, L.inner_map_map, he12], fun p => ?_⟩
  have hp : p = p 0 • (!₂[1, 0] : Plane) + p 1 • (!₂[0, 1] : Plane) := by
    ext i; fin_cases i <;> simp
  rw [hu, hv, hfg p, hfg 0, hgL p]
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, add_assoc]

private lemma exists_rigidMotion_of_frame (o u v : Plane)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ∃ f : Plane ≃ᵢ Plane, ∀ p : Plane, f p = o + p 0 • u + p 1 • v := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [Fin.sum_univ_two] using h
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [Fin.sum_univ_two] using h
  have huv_eq : u 0 * v 0 + u 1 * v 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using huv
  set eps := u 0 * v 1 - u 1 * v 0
  have heps : eps ^ 2 = 1 := by
    have hlag : eps ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by dsimp [eps]; ring
    rw [huv_eq, hu_sq, hv_sq] at hlag; linarith
  have hv0 : -eps * u 1 = v 0 := by
    dsimp [eps]
    linear_combination v 0 * hu_sq - u 0 * huv_eq
  have hv1 : eps * u 0 = v 1 := by
    dsimp [eps]
    linear_combination v 1 * hu_sq - u 1 * huv_eq
  refine ⟨rigidMotion o (u 0) (u 1) eps hu_sq heps, fun p => ?_⟩
  rw [rigidMotion_apply]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination p 1 * hv0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination p 1 * hv1

private lemma exists_ball_thickening {K U : Set Plane} (hK : IsCompact K) (hU : IsOpen U)
    (hsub : K ⊆ U) : ∃ r > 0, ∀ x ∈ K, Metric.ball x r ⊆ U := by
  classical
  by_cases hne : K.Nonempty
  · choose rad hrad_pos hrad_sub using fun x (hx : x ∈ K) => Metric.isOpen_iff.mp hU x (hsub hx)
    let rfn (x : Plane) : ℝ := if hx : x ∈ K then rad x hx / 2 else 1
    have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (rfn x) := fun x hx =>
      mem_biUnion hx (by
        simp only [rfn, dite_eq_left hx]
        exact Metric.mem_ball_self (half_pos (hrad_pos x hx)))
    obtain ⟨F, hFK, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball (x := x) (ε := rfn x)) hcov
    rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨y₀, hy₀F, _⟩ := mem_iUnion₂.mp (hFcov hx₀)
    have hFne : (hFfin.toFinset.image rfn).Nonempty :=
      ⟨rfn y₀, Finset.mem_image_of_mem rfn (hFfin.mem_toFinset.mpr hy₀F)⟩
    refine ⟨(hFfin.toFinset.image rfn).min' hFne, ?_, fun x hx z hz => ?_⟩
    · rcases Finset.mem_image.mp (Finset.min'_mem (hFfin.toFinset.image rfn) hFne) with
        ⟨w, hwF, hmin⟩
      have hwK : w ∈ K := hFK (hFfin.mem_toFinset.mp hwF)
      rw [← hmin]; simp only [rfn, dite_eq_left hwK]; exact half_pos (hrad_pos w hwK)
    · obtain ⟨w, hwF, hxw⟩ := mem_iUnion₂.mp (hFcov hx)
      have hwK : w ∈ K := hFK hwF
      have hr_le : (hFfin.toFinset.image rfn).min' hFne ≤ rad w hwK / 2 := by
        have hle := Finset.min'_le _ _
          (Finset.mem_image_of_mem rfn (hFfin.mem_toFinset.mpr hwF))
        simpa only [rfn, dite_eq_left hwK] using hle
      simp only [rfn, dite_eq_left hwK] at hxw
      apply hrad_sub w hwK
      rw [Metric.mem_ball] at hz hxw ⊢; linarith [dist_triangle z x w]
  · exact ⟨1, one_pos, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

/-- **Wetzel--Wichiramala Polygonal Reduction (`\cite[Cor.~5]{wetzel2010}`)**:
Let `C ⊆ ℝ²` be compact and `L > 0`. If `C` covers every `SimplePolygonalArc` of length at most
`L`, then `C` covers every simple rectifiable arc `Γ ⊆ ℝ²` of length at most `L`. -/
theorem wetzel_wichiramala_polygonal_reduction {C : Set Plane} (hC : IsCompact C)
    {L : ℝ} (hL : 0 < L)
    (hpoly : ∀ α : SimplePolygonalArc, α.len ≤ L → IsCoveredBy C α.arcImage) :
    ∀ Γ : Set Plane, IsSimpleArcOfLengthAtMost L Γ → IsCoveredBy C Γ := by
  rintro Γ ⟨a, b, γ, hab, hcont, hinj, hvar, rfl⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hne_pt : γ a ≠ γ a + !₂[L, 0] := fun heq => by
      have h0 := congrArg (fun p : Plane => p 0) heq; simp at h0; linarith
    obtain ⟨ws0, hlen2, hch0, hhd0, _, hinj0, hlen0, _⟩ :=
      exists_simpleChain_of_list [γ a, γ a + !₂[L, 0]] rfl rfl hne_pt
    let α₀ := arcOfSimpleChain ws0 hlen2 hch0 hinj0
    have hL0 : α₀.len ≤ L := by
      refine hlen0.trans ?_
      simp only [polyChainLength_cons_cons, polyChainLength_singleton, add_zero, dist_eq_norm]
      have hsub : γ a - (γ a + !₂[L, 0]) = -(!₂[L, 0] : Plane) := by abel
      rw [hsub, norm_neg, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq hL.le]
    refine (hpoly α₀ hL0).mono ?_
    rw [Icc_self, image_singleton, singleton_subset_iff]
    have ha_eq : α₀.toFun 0 = γ a := polyInterp_zero_of_head hhd0 0 le_rfl
    exact ha_eq ▸ α₀.toFun_mem_arcImage 0
  · set P := γ a
    set Q := γ b
    have hPQ : P ≠ Q := fun h => hab_lt.ne (hinj ⟨le_rfl, hab_lt.le⟩ ⟨hab_lt.le, le_rfl⟩ h)
    let gridPt (n k : ℕ) : ℝ := a + ((k : ℝ) / ((n : ℝ) + 1)) * (b - a)
    let ts (n : ℕ) : List ℝ := (List.range (n + 2)).map (gridPt n)
    have hts_mem : ∀ n, ∀ t ∈ ts n, t ∈ Set.Icc a b := by
      intro n t ht
      rcases List.mem_map.mp ht with ⟨k, hk, rfl⟩
      have hk_le : (k : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.le_of_lt_succ (List.mem_range.mp hk)
      have hdiv0 : 0 ≤ (k : ℝ) / ((n : ℝ) + 1) := by positivity
      have hdiv1 : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
      exact ⟨by nlinarith [sub_pos.mpr hab_lt], by nlinarith [sub_pos.mpr hab_lt]⟩
    have hts_ord : ∀ n, (ts n).Pairwise (· ≤ ·) := fun n =>
      (List.pairwise_lt_range.map (gridPt n) fun i j hij => by
        dsimp [gridPt]
        have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        have hdiv : (i : ℝ) / ((n : ℝ) + 1) < (j : ℝ) / ((n : ℝ) + 1) :=
          div_lt_div_of_pos_right hij' (by positivity)
        nlinarith [sub_pos.mpr hab_lt]).imp le_of_lt
    have hvs_head : ∀ n, ((ts n).map γ).head? = some P := fun n => by
      dsimp [ts]; rw [List.range_succ_eq_map]; simp [gridPt, P]
    have hvs_last : ∀ n, ((ts n).map γ).getLast? = some Q := fun n => by
      have hlr : (List.range (n + 2)).getLast? = some (n + 1) := by
        rw [List.range_succ, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      rw [List.getLast?_map, List.getLast?_map, hlr]
      simp only [Option.map_some, Option.some.injEq]
      congr 1; dsimp [gridPt]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; rw [div_self hne, one_mul, add_sub_cancel]
    have hvs_len : ∀ n, polyChainLength ((ts n).map γ) ≤ L := fun n =>
      (ENNReal.ofReal_le_ofReal_iff hL.le).mp
        ((ofReal_polyChainLength_le_eVariationOn (hts_mem n) (hts_ord n)).trans hvar)
    have hex_arc : ∀ n, ∃ α : SimplePolygonalArc,
        α.toFun 0 = P ∧ α.toFun α.len = Q ∧ α.len ≤ L ∧
          α.arcImage ⊆ polySegments ((ts n).map γ) := fun n => by
      obtain ⟨ws, h2, hch, hhd, hlast, hinj_ws, hlen_ws, hseg_ws⟩ :=
        exists_simpleChain_of_list ((ts n).map γ) (hvs_head n) (hvs_last n) hPQ
      let α := arcOfSimpleChain ws h2 hch hinj_ws
      refine ⟨α, polyInterp_zero_of_head hhd 0 le_rfl,
        polyInterp_of_len_le hch hlast _ le_rfl, hlen_ws.trans (hvs_len n), ?_⟩
      rintro _ ⟨s, _, rfl⟩; exact hseg_ws (polyInterp_mem_segments h2 s)
    choose α hα0 hαL hαlen hαsub using hex_arc
    choose f hf using fun n => hpoly (α n) (hαlen n)
    obtain ⟨R, hR⟩ := hC.isBounded.exists_pos_norm_le
    let o (n : ℕ) : Plane := f n 0
    let u (n : ℕ) : Plane := f n !₂[1, 0] - f n 0
    let v (n : ℕ) : Plane := f n !₂[0, 1] - f n 0
    have hframe := fun n => isometryEquiv_plane_decomp (f n)
    have ho_mem : ∀ n, o n ∈ Metric.closedBall P R := fun n => by
      rcases hf n (hα0 n ▸ (α n).toFun_mem_arcImage 0) with ⟨c, hcC, hfc⟩
      rw [Metric.mem_closedBall, ← hfc, (f n).dist_eq, dist_zero_left]
      exact hR.2 c hcC
    let box : Set (Plane × Plane × Plane) :=
      Metric.closedBall P R ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
    have hbox : IsCompact box := (isCompact_closedBall P R).prod
      ((isCompact_closedBall (0 : Plane) 1).prod (isCompact_closedBall (0 : Plane) 1))
    have hbox_mem : ∀ n, (o n, u n, v n) ∈ box := fun n =>
      ⟨ho_mem n,
        ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hframe n).1.le),
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hframe n).2.1.le)⟩⟩
    obtain ⟨⟨o_s, u_s, v_s⟩, _, φ, hφ_mono, hφ_tend⟩ := hbox.tendsto_subseq hbox_mem
    have ho_tend : Tendsto (o ∘ φ) atTop (𝓝 o_s) := (continuous_fst.tendsto _).comp hφ_tend
    have hu_tend : Tendsto (u ∘ φ) atTop (𝓝 u_s) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_tend
    have hv_tend : Tendsto (v ∘ φ) atTop (𝓝 v_s) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_tend
    have hu_norm : ‖u_s‖ = 1 := tendsto_nhds_unique hu_tend.norm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ((hframe (φ m)).1).symm))
    have hv_norm : ‖v_s‖ = 1 := tendsto_nhds_unique hv_tend.norm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ((hframe (φ m)).2.1).symm))
    have huv_in : inner ℝ u_s v_s = 0 := tendsto_nhds_unique (hu_tend.inner hv_tend)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ((hframe (φ m)).2.2.1).symm))
    obtain ⟨f_star, hf_star⟩ := exists_rigidMotion_of_frame o_s u_s v_s hu_norm hv_norm huv_in
    refine ⟨f_star, ?_⟩
    rintro _ ⟨tstar, htstar, rfl⟩
    rw [← (hC.image f_star.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    have hnear : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∃ y ∈ (α n).arcImage, dist (γ tstar) y < δ / 2 := by
      by_cases hdP : dist (γ tstar) P < δ / 2
      · exact ⟨0, fun n _ => ⟨P, hα0 n ▸ (α n).toFun_mem_arcImage 0, hdP⟩⟩
      · by_cases hdQ : dist (γ tstar) Q < δ / 2
        · exact ⟨0, fun n _ => ⟨Q, hαL n ▸ (α n).toFun_mem_arcImage (α n).len, hdQ⟩⟩
        · push Not at hdP hdQ
          let ε := δ / 2
          have hε : 0 < ε := half_pos hδ
          let K₁ := (γ '' Set.Icc a tstar) \ Metric.ball (γ tstar) (ε / 2)
          let K₂ := (γ '' Set.Icc tstar b) \ Metric.ball (γ tstar) (ε / 2)
          have hK₁ : IsCompact K₁ := (isCompact_Icc.image_of_continuousOn
            (hcont.mono (Icc_subset_Icc_right htstar.2))).diff Metric.isOpen_ball
          have hK₂ : IsCompact K₂ := (isCompact_Icc.image_of_continuousOn
            (hcont.mono (Icc_subset_Icc_left htstar.1))).diff Metric.isOpen_ball
          have hdisjK : Disjoint K₁ K₂ := Set.disjoint_left.mpr <| by
            rintro X ⟨⟨s₁, hs₁, rfl⟩, hnb⟩ ⟨⟨s₂, hs₂, heq⟩, _⟩
            have hst : s₁ = tstar := le_antisymm hs₁.2 ((hinj ⟨hs₁.1, hs₁.2.trans htstar.2⟩
              ⟨htstar.1.trans hs₂.1, hs₂.2⟩ heq.symm) ▸ hs₂.1)
            exact hnb (hst ▸ Metric.mem_ball_self (half_pos hε))
          obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hdisjU⟩ :=
            SeparatedNhds.of_isCompact_isCompact hK₁ hK₂ hdisjK
          obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_ball_thickening hK₁ hU₁ hsub₁
          obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_ball_thickening hK₂ hU₂ hsub₂
          let η := min (ε / 2) (min r₁ r₂)
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
            (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η
            (lt_min (half_pos hε) (lt_min hr₁_pos hr₂_pos))
          obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ₀)
          refine ⟨N₁, fun n hn => ?_⟩
          have hstep : (b - a) / ((n : ℝ) + 1) < δ₀ := by
            have h1 : (b - a) / δ₀ < (n : ℝ) + 1 :=
              hN₁.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
            rwa [div_lt_iff₀ hδ₀_pos, mul_comm, ← div_lt_iff₀ (by positivity)] at h1
          have hpoly_cov : polySegments ((ts n).map γ) ⊆ U₁ ∪ U₂ ∪ Metric.ball (γ tstar) ε := by
            have haux : ∀ m k : ℕ, k + m = n + 2 →
                polySegments ((List.range m).map fun j => γ (gridPt n (k + j))) ⊆
                  U₁ ∪ U₂ ∪ Metric.ball (γ tstar) ε := by
              intro m; induction m with
              | zero => intro _ _; simp [polySegments]
              | succ m ih =>
                  intro k hkm; rcases m with _ | m'
                  · simp [polySegments]
                  · rw [List.range_succ_eq_map, List.map_cons, List.map_map,
                      List.range_succ_eq_map, List.map_cons]
                    change segment ℝ (γ (gridPt n (k + 0))) (γ (gridPt n (k + 1))) ∪ _ ⊆ _
                    refine union_subset (fun Z hZ => ?_) ?_
                    · simp only [Nat.add_zero] at hZ
                      have hx0 : gridPt n k ∈ Set.Icc a b :=
                        hts_mem n _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                      have hx1 : gridPt n (k + 1) ∈ Set.Icc a b :=
                        hts_mem n _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                      have hdp : dist (gridPt n k) (gridPt n (k + 1)) < δ₀ := by
                        have hsub : gridPt n k - gridPt n (k + 1) = -((b - a) / ((n : ℝ) + 1)) := by
                          dsimp [gridPt]; push_cast; ring
                        rwa [Real.dist_eq, hsub, abs_neg,
                          abs_of_pos (div_pos (sub_pos.mpr hab_lt) (by positivity))]
                      have hZ_lt : dist Z (γ (gridPt n k)) < η := by
                        rw [segment_eq_image] at hZ
                        rcases hZ with ⟨w, ⟨hw0, hw1⟩, rfl⟩
                        have hd : ((1 - w) • γ (gridPt n k) + w • γ (gridPt n (k + 1))) -
                            γ (gridPt n k) = w • (γ (gridPt n (k + 1)) - γ (gridPt n k)) := by
                          ext j; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
                        rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0,
                          ← dist_eq_norm, dist_comm]
                        exact (mul_le_of_le_one_left dist_nonneg hw1).trans_lt (hδ₀ _ hx0 _ hx1 hdp)
                      by_cases hb : dist (γ (gridPt n k)) (γ tstar) < ε / 2
                      · right; rw [Metric.mem_ball, dist_comm]
                        have hZ_ε : dist Z (γ (gridPt n k)) < ε / 2 :=
                          hZ_lt.trans_le (min_le_left _ _)
                        linarith [dist_triangle Z (γ (gridPt n k)) (γ tstar),
                          dist_comm Z (γ tstar)]
                      · push Not at hb; left
                        by_cases hle : gridPt n k ≤ tstar
                        · exact Or.inl (hr₁ _ ⟨⟨_, ⟨hx0.1, hle⟩, rfl⟩,
                            by simpa [Metric.mem_ball, dist_comm] using hb⟩
                            (hZ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
                        · push Not at hle
                          exact Or.inr (hr₂ _ ⟨⟨_, ⟨hle.le, hx0.2⟩, rfl⟩,
                            by simpa [Metric.mem_ball, dist_comm] using hb⟩
                            (hZ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
                    · dsimp only [Function.comp_apply, Nat.add_zero]
                      have heq_l : (γ (gridPt n (k + 1)) ::
                          List.map ((fun j => γ (gridPt n (k + j))) ∘ Nat.succ)
                            (List.map Nat.succ (List.range m'))) =
                          (List.range (m' + 1)).map (fun j => γ (gridPt n (k + 1 + j))) := by
                        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                        congr 1; simp only [List.map_map]; congr 1
                        ext j; dsimp; ring_nf
                      rw [heq_l]; exact ih (k + 1) (by omega)
            have h0 := haux (n + 2) 0 (by omega)
            simp only [Nat.zero_add] at h0
            simp only [ts, List.map_map]
            exact h0
          by_contra! hno
          have hsub_U : (α n).arcImage ⊆ U₁ ∪ U₂ := fun y hy =>
            (hpoly_cov (hαsub n hy)).resolve_right fun hyB =>
              not_lt.mpr (hno y hy) (by simpa [Metric.mem_ball, dist_comm] using hyB)
          have hP_U1 : P ∈ (α n).arcImage ∩ U₁ :=
            ⟨hα0 n ▸ (α n).toFun_mem_arcImage 0, hsub₁ ⟨⟨a, ⟨le_rfl, htstar.1⟩, rfl⟩, by
              rw [Metric.mem_ball, dist_comm, not_lt]; dsimp [ε]; linarith⟩⟩
          have hQ_U2 : Q ∈ (α n).arcImage ∩ U₂ :=
            ⟨hαL n ▸ (α n).toFun_mem_arcImage (α n).len, hsub₂ ⟨⟨b, ⟨htstar.2, le_rfl⟩, rfl⟩, by
              rw [Metric.mem_ball, dist_comm, not_lt]; dsimp [ε]; linarith⟩⟩
          rcases (α n).isConnected_arcImage.isPreconnected.subset_or_subset hU₁ hU₂ hdisjU hsub_U
            with h1 | h2
          · exact Set.disjoint_left.mp hdisjU (h1 hQ_U2.1) hQ_U2.2
          · exact Set.disjoint_left.mp hdisjU hP_U1.2 (h2 hP_U1.1)
    obtain ⟨N₁, hN₁⟩ := hnear
    let η_f := (δ / 2) / (1 + 2 * R)
    have hη_f : 0 < η_f := div_pos (half_pos hδ) (by linarith [hR.1])
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp ho_tend η_f hη_f
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hu_tend η_f hη_f
    obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp hv_tend η_f hη_f
    let m := max (max M₁ M₂) (max M₃ N₁)
    obtain ⟨y, hy_arc, hy_dist⟩ := hN₁ (φ m)
      (((le_max_right _ _).trans (le_max_right _ _)).trans (hφ_mono.id_le m))
    obtain ⟨c, hcC, rfl⟩ := hf (φ m) hy_arc
    refine ⟨f_star c, ⟨c, hcC, rfl⟩, ?_⟩
    have hc0 : |c 0| ≤ R := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le c 0).trans (hR.2 c hcC)
    have hc1 : |c 1| ≤ R := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le c 1).trans (hR.2 c hcC)
    have hdiff : f (φ m) c - f_star c =
        (o (φ m) - o_s) + c 0 • (u (φ m) - u_s) + c 1 • (v (φ m) - v_s) := by
      rw [(hframe (φ m)).2.2.2 c, hf_star c]
      dsimp only [o, u, v]
      ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
    have hdf : dist (f (φ m) c) (f_star c) < δ / 2 := by
      rw [dist_eq_norm, hdiff]
      have htri : ‖(o (φ m) - o_s) + c 0 • (u (φ m) - u_s) + c 1 • (v (φ m) - v_s)‖ ≤
          ‖o (φ m) - o_s‖ + |c 0| * ‖u (φ m) - u_s‖ + |c 1| * ‖v (φ m) - v_s‖ := by
        calc
          ‖(o (φ m) - o_s) + c 0 • (u (φ m) - u_s) + c 1 • (v (φ m) - v_s)‖
            ≤ ‖(o (φ m) - o_s) + c 0 • (u (φ m) - u_s)‖ + ‖c 1 • (v (φ m) - v_s)‖ := norm_add_le _ _
          _ ≤ ‖o (φ m) - o_s‖ + ‖c 0 • (u (φ m) - u_s)‖ + ‖c 1 • (v (φ m) - v_s)‖ := by
                gcongr; exact norm_add_le _ _
          _ = ‖o (φ m) - o_s‖ + |c 0| * ‖u (φ m) - u_s‖ + |c 1| * ‖v (φ m) - v_s‖ := by
                simp [norm_smul, Real.norm_eq_abs]
      have ho' : ‖o (φ m) - o_s‖ < η_f :=
        dist_eq_norm (o (φ m)) o_s ▸ hM₁ m ((le_max_left _ _).trans (le_max_left _ _))
      have hu' : ‖u (φ m) - u_s‖ < η_f :=
        dist_eq_norm (u (φ m)) u_s ▸ hM₂ m ((le_max_right _ _).trans (le_max_left _ _))
      have hv' : ‖v (φ m) - v_s‖ < η_f :=
        dist_eq_norm (v (φ m)) v_s ▸ hM₃ m ((le_max_left _ _).trans (le_max_right _ _))
      have heq_δ : (1 + 2 * R) * η_f = δ / 2 := by
        dsimp [η_f]; field_simp [show 1 + 2 * R ≠ 0 by linarith [hR.1]]
      nlinarith [norm_nonneg (u (φ m) - u_s), norm_nonneg (v (φ m) - v_s), hR.1]
    linarith [dist_triangle (γ tstar) (f (φ m) c) (f_star c)]

end Papers.arxiv_2606_14625
