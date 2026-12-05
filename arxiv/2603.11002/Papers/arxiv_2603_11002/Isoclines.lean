module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import Papers.arxiv_2603_11002.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Boundary Growth Thresholds, Implicit Isoclines, and Coexistence Multiplicity

Boundary-profile attainment and threshold root criteria, ordered boundary root pairs, implicit
smoothness and derivative formulas for the planar mutualism isoclines `F₁` and `F₂`, positive
equilibrium characterization via isocline graph intersections, and generic finiteness and even
multiplicity of transversal coexistence equilibria.

## Main declarations

- **Boundary growth profiles & threshold roots**:
  `exists_isGreatest_boundaryGrowthProfile`,
  `mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq`,
  `exists_mem_Icc_boundaryGrowthProfile_eq_iff`,
  `exists_mem_Ioo_boundaryGrowthProfile_eq_iff`.
- **Ordered boundary roots & implicit isoclines**:
  `existsUnique_ordered_boundaryRoots`,
  `hasDerivAt_isoclineFnOne`, `deriv_isoclineFnOne`,
  `hasDerivAt_isoclineFnTwo`, `deriv_isoclineFnTwo`,
  `isoclineFnOne_properties_on_Icc`, `isoclineFnTwo_properties_on_Icc`.
- **Positive equilibria & transversal parity**:
  `isPositiveEquilibrium_iff_isocline_eq`,
  `hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium`,
  `exists_isPositiveEquilibrium_iff_isoclineGraph_Ioo_inter`,
  `exists_isPositiveEquilibrium_iff_isoclineGraph_inter`,
  `even_ncard_isPositiveEquilibrium_of_transversal`.

## Source correspondence

- Source preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 224–413).
- `\label{LemCondExis_xji}`, `\label{EquExis_xji}`, `\label{CondExis_xji}`:
  `exists_isGreatest_boundaryGrowthProfile`,
  `mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq`,
  `exists_mem_Icc_boundaryGrowthProfile_eq_iff`,
  `exists_mem_Ioo_boundaryGrowthProfile_eq_iff`.
- `\label{LemFi}`, `\label{ExpF1prim}`, `\label{ExpF2prim}`:
  `existsUnique_ordered_boundaryRoots`,
  `hasDerivAt_isoclineFnOne`, `deriv_isoclineFnOne`,
  `hasDerivAt_isoclineFnTwo`, `deriv_isoclineFnTwo`,
  `isoclineFnOne_properties_on_Icc`, `isoclineFnTwo_properties_on_Icc`.
- `\label{PropExEet}`, `\label{EquExisEet}`:
  `isPositiveEquilibrium_iff_isocline_eq`,
  `hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium`,
  `exists_isPositiveEquilibrium_iff_isoclineGraph_Ioo_inter`,
  `exists_isPositiveEquilibrium_iff_isoclineGraph_inter`,
  `even_ncard_isPositiveEquilibrium_of_transversal`.

## Formalization notes

- Statement discrepancies in `arXiv:2603.11002v1`, `\label{LemFi}` (lines 308–353):
  1. Line 309 states the non-strict threshold inequality `\eqref{CondExis_xji}` (`max φᵢ ≥ Dᵢ`)
     when introducing two distinct boundary roots `xⱼ¹ < xⱼ²`; at equality `max φᵢ = Dᵢ`, the two
     roots may coalesce into a single tangent point, so `existsUnique_ordered_boundaryRoots`
     and `isoclineFnOne_properties_on_Icc` / `isoclineFnTwo_properties_on_Icc` assume the
     strict threshold `HasStrictBoundaryGrowthThreshold` (`max φᵢ > Dᵢ`).
  2. Lines 322–324 and 345 write `(F₁(x₂), x₂) ∈ int(M)` for all `x₂ ∈ [x₂¹, x₂²]` (and
     symmetrically for `F₂`) immediately after `F₁(x₂¹) = F₁(x₂²) = 0`. At the endpoints,
     `(0, x₂)` lies on a coordinate edge of `M ⊆ ℝ₊²` rather than in the planar interior
     `interior (chemostatSimplexM P)`; planar interior membership holds on the open interval
     `(x₂¹, x₂²)`, while membership in `chemostatSimplexM P \ chemostatBoundaryDelta P` holds on
     the full closed interval `[x₂¹, x₂²]`.
-/

@[expose] public section

namespace Papers.arxiv_2603_11002

open Filter Function Metric ODE Real Set Topology

/-! ### 1. Boundary Growth Profile Attainment and Threshold Criterion -/

/-- Under positive feed concentration, dilution rate, and partner removal rate together with
`IsObligateMutualismGrowth`, `boundaryGrowthProfile` attains a strictly positive maximum on
`[0, D * S_in / D_partner]` at an interior point `xm ∈ (0, D * S_in / D_partner)`. -/
theorem exists_isGreatest_boundaryGrowthProfile {feedConc dilutionRate remPartner : ℝ}
    {f : ℝ × ℝ → ℝ} (hfeed : 0 < feedConc) (hdil : 0 < dilutionRate) (hpart : 0 < remPartner)
    (hf : IsObligateMutualismGrowth f) :
    ∃ xm ∈ Ioo 0 (dilutionRate * feedConc / remPartner),
      IsGreatest (boundaryGrowthProfile feedConc dilutionRate remPartner f ''
          Icc 0 (dilutionRate * feedConc / remPartner))
        (boundaryGrowthProfile feedConc dilutionRate remPartner f xm) ∧
      sSup (boundaryGrowthProfile feedConc dilutionRate remPartner f ''
          Icc 0 (dilutionRate * feedConc / remPartner)) =
        boundaryGrowthProfile feedConc dilutionRate remPartner f xm ∧
      0 < boundaryGrowthProfile feedConc dilutionRate remPartner f xm := by
  let B := dilutionRate * feedConc / remPartner
  let φ := boundaryGrowthProfile feedConc dilutionRate remPartner f
  have hB : 0 < B := div_pos (mul_pos hdil hfeed) hpart
  obtain ⟨xm, hxm_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hB.le)
    (continuousOn_boundaryGrowthProfile feedConc hf hdil hpart)
  have hgreat : IsGreatest (φ '' Icc 0 B) (φ xm) :=
    ⟨mem_image_of_mem φ hxm_mem, forall_mem_image.mpr fun x hx ↦ hmax hx⟩
  have hmid_pos : 0 < φ (B / 2) := by
    change 0 < boundaryGrowthProfile feedConc dilutionRate remPartner f (B / 2)
    rw [boundaryGrowthProfile_apply]
    have hsub : feedConc - (remPartner / dilutionRate) * (B / 2) = feedConc / 2 := by
      have hd : dilutionRate ≠ 0 := hdil.ne'; have hp : remPartner ≠ 0 := hpart.ne'
      dsimp [B]; field_simp; ring
    rw [hsub]
    exact hf.pos_of_pos (half_pos hfeed) (half_pos hB)
  have hφ_pos : 0 < φ xm := hmid_pos.trans_le (hmax ⟨by linarith, by linarith⟩)
  have hxm_ne0 : xm ≠ 0 := fun h0 ↦ by
    have hpos' : 0 < boundaryGrowthProfile feedConc dilutionRate remPartner f 0 := h0 ▸ hφ_pos
    rw [boundaryGrowthProfile_zero dilutionRate remPartner hf hfeed.le] at hpos'
    exact lt_irrefl 0 hpos'
  have hxm_neB : xm ≠ B := fun hB_eq ↦ by
    have hpos' : 0 < boundaryGrowthProfile feedConc dilutionRate remPartner f B := hB_eq ▸ hφ_pos
    dsimp only [B] at hpos'
    rw [boundaryGrowthProfile_right_endpoint hf hfeed.le hdil hpart] at hpos'
    exact lt_irrefl 0 hpos'
  exact ⟨xm, ⟨hxm_mem.1.lt_of_ne' hxm_ne0, hxm_mem.2.lt_of_ne hxm_neB⟩,
    hgreat, hgreat.csSup_eq, hφ_pos⟩

/-- Any solution of `boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf` on
`[0, D * S_in / D_partner]` with `remSelf > 0` lies in `(0, D * S_in / D_partner)`. -/
theorem mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq
    {feedConc dilutionRate remSelf remPartner x : ℝ} {f : ℝ × ℝ → ℝ}
    (hfeed : 0 < feedConc) (hdil : 0 < dilutionRate) (hself : 0 < remSelf)
    (hpart : 0 < remPartner) (hf : IsObligateMutualismGrowth f)
    (hx : x ∈ Icc 0 (dilutionRate * feedConc / remPartner))
    (heq : boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf) :
    x ∈ Ioo 0 (dilutionRate * feedConc / remPartner) := by
  refine ⟨hx.1.lt_of_ne' fun h0 ↦ ?_, hx.2.lt_of_ne fun hB ↦ ?_⟩
  · rw [h0, boundaryGrowthProfile_zero dilutionRate remPartner hf hfeed.le] at heq
    exact hself.ne heq
  · rw [hB, boundaryGrowthProfile_right_endpoint hf hfeed.le hdil hpart] at heq
    exact hself.ne heq

/-- Necessary and sufficient condition for the boundary threshold equation
`boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf` to admit a solution in
`[0, D * S_in / D_partner]`. -/
theorem exists_mem_Icc_boundaryGrowthProfile_eq_iff
    {feedConc dilutionRate remSelf remPartner : ℝ} {f : ℝ × ℝ → ℝ}
    (hfeed : 0 < feedConc) (hdil : 0 < dilutionRate) (hself : 0 < remSelf)
    (hpart : 0 < remPartner) (hf : IsObligateMutualismGrowth f) :
    (∃ x ∈ Icc 0 (dilutionRate * feedConc / remPartner),
        boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf) ↔
      HasBoundaryGrowthThreshold feedConc dilutionRate remSelf remPartner f := by
  obtain ⟨xm, hxm, hgreat, hsup, _⟩ :=
    exists_isGreatest_boundaryGrowthProfile hfeed hdil hpart hf
  rw [hasBoundaryGrowthThreshold_iff, hsup]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hgreat.2 (mem_image_of_mem _ hx), fun hle ↦ ?_⟩
  have hcont := (continuousOn_boundaryGrowthProfile feedConc hf hdil hpart).mono
    (Icc_subset_Icc_right hxm.2.le)
  have hmem : remSelf ∈ Icc (boundaryGrowthProfile feedConc dilutionRate remPartner f 0)
      (boundaryGrowthProfile feedConc dilutionRate remPartner f xm) := by
    rw [boundaryGrowthProfile_zero dilutionRate remPartner hf hfeed.le]
    exact ⟨hself.le, hle⟩
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hxm.1.le hcont hmem
  exact ⟨x, Icc_subset_Icc_right hxm.2.le hx, heq⟩

/-- Open-interval version of `exists_mem_Icc_boundaryGrowthProfile_eq_iff`: a boundary root in
`(0, D * S_in / D_partner)` exists if and only if `HasBoundaryGrowthThreshold` holds. -/
theorem exists_mem_Ioo_boundaryGrowthProfile_eq_iff
    {feedConc dilutionRate remSelf remPartner : ℝ} {f : ℝ × ℝ → ℝ}
    (hfeed : 0 < feedConc) (hdil : 0 < dilutionRate) (hself : 0 < remSelf)
    (hpart : 0 < remPartner) (hf : IsObligateMutualismGrowth f) :
    (∃ x ∈ Ioo 0 (dilutionRate * feedConc / remPartner),
        boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf) ↔
      HasBoundaryGrowthThreshold feedConc dilutionRate remSelf remPartner f := by
  rw [← exists_mem_Icc_boundaryGrowthProfile_eq_iff hfeed hdil hself hpart hf]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, Ioo_subset_Icc_self hx, heq⟩, fun ⟨x, hx, heq⟩ ↦
    ⟨x, mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hfeed hdil hself hpart hf hx heq, heq⟩⟩

/-! ### 2. Ordered Boundary Roots and Implicit Isocline Smoothness -/

private theorem uIcc_subset_Ioo_of_mem {r₁ r₂ a b : ℝ} (ha : a ∈ Ioo r₁ r₂) (hb : b ∈ Ioo r₁ r₂) :
    uIcc a b ⊆ Ioo r₁ r₂ :=
  fun _ hw ↦ ⟨(lt_min ha.1 hb.1).trans_le hw.1, hw.2.trans_lt (max_lt ha.2 hb.2)⟩

/-- Under `HasStrictBoundaryGrowthThreshold` and `HasAtMostTwoBoundaryRoots`, there exists
a unique ordered pair `(x₁, x₂)` of boundary roots in `(0, D * S_in / D_partner)`, with the
boundary growth profile strictly exceeding `remSelf` on `(x₁, x₂)` and strictly below `remSelf`
outside `[x₁, x₂]`. -/
theorem existsUnique_ordered_boundaryRoots
    {feedConc dilutionRate remSelf remPartner : ℝ} {f : ℝ × ℝ → ℝ}
    (hfeed : 0 < feedConc) (hdil : 0 < dilutionRate) (hself : 0 < remSelf)
    (hpart : 0 < remPartner) (hf : IsObligateMutualismGrowth f)
    (hstrict : HasStrictBoundaryGrowthThreshold feedConc dilutionRate remSelf remPartner f)
    (hroots : HasAtMostTwoBoundaryRoots feedConc dilutionRate remSelf remPartner f) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ p.1 < p.2 ∧ p.2 < dilutionRate * feedConc / remPartner ∧
      {x ∈ Ioo 0 (dilutionRate * feedConc / remPartner) |
          boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf} = {p.1, p.2} ∧
      (∀ x ∈ Ioo p.1 p.2,
        remSelf < boundaryGrowthProfile feedConc dilutionRate remPartner f x) ∧
      (∀ x ∈ Icc 0 (dilutionRate * feedConc / remPartner), x ∉ Icc p.1 p.2 →
        boundaryGrowthProfile feedConc dilutionRate remPartner f x < remSelf) := by
  let B := dilutionRate * feedConc / remPartner
  let φ := boundaryGrowthProfile feedConc dilutionRate remPartner f
  let S : Set ℝ := {x ∈ Ioo 0 B | φ x = remSelf}
  obtain ⟨xm, hxm, _, hsup, _⟩ := exists_isGreatest_boundaryGrowthProfile hfeed hdil hpart hf
  have hxm_gt : remSelf < φ xm := by rwa [hasStrictBoundaryGrowthThreshold_iff, hsup] at hstrict
  have hcont : ContinuousOn φ (Icc 0 B) :=
    continuousOn_boundaryGrowthProfile feedConc hf hdil hpart
  have h0 : φ 0 = 0 := boundaryGrowthProfile_zero dilutionRate remPartner hf hfeed.le
  have hB : φ B = 0 := boundaryGrowthProfile_right_endpoint hf hfeed.le hdil hpart
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hxm.1.le
    (hcont.mono (Icc_subset_Icc_right hxm.2.le)) (by rw [h0]; exact ⟨hself.le, hxm_gt.le⟩)
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' hxm.2.le
    (hcont.mono (Icc_subset_Icc_left hxm.1.le)) (by rw [hB]; exact ⟨hself.le, hxm_gt.le⟩)
  have hr₁_lt_xm : r₁ < xm := hr₁_mem.2.lt_of_ne fun h ↦ hxm_gt.ne (h ▸ hr₁_eq).symm
  have hxm_lt_r₂ : xm < r₂ := hr₂_mem.1.lt_of_ne' fun h ↦ hxm_gt.ne (h ▸ hr₂_eq).symm
  have hr₁_Ioo : r₁ ∈ Ioo 0 B := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq
    hfeed hdil hself hpart hf (Icc_subset_Icc_right hxm.2.le hr₁_mem) hr₁_eq
  have hr₂_Ioo : r₂ ∈ Ioo 0 B := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq
    hfeed hdil hself hpart hf (Icc_subset_Icc_left hxm.1.le hr₂_mem) hr₂_eq
  have hr_lt : r₁ < r₂ := hr₁_lt_xm.trans hxm_lt_r₂
  have hS_eq : S = {r₁, r₂} := by
    have hpair_sub : ({r₁, r₂} : Set ℝ) ⊆ S := by
      rintro x (rfl | rfl); exacts [⟨hr₁_Ioo, hr₁_eq⟩, ⟨hr₂_Ioo, hr₂_eq⟩]
    have henc : S.encard ≤ ({r₁, r₂} : Set ℝ).encard := by
      rw [Set.encard_pair hr_lt.ne]; exact hasAtMostTwoBoundaryRoots_iff.mp hroots
    exact (((finite_singleton r₂).insert r₁).eq_of_subset_of_encard_le hpair_sub henc).symm
  have hmid_gt : ∀ x ∈ Ioo r₁ r₂, remSelf < φ x := by
    intro x hx; by_contra! hle
    have hne : φ x ≠ remSelf := fun heq ↦ by
      have hxS : x ∈ ({r₁, r₂} : Set ℝ) :=
        hS_eq ▸ ⟨⟨hr₁_Ioo.1.trans hx.1, hx.2.trans hr₂_Ioo.2⟩, heq⟩
      rcases hxS with rfl | rfl <;> linarith [hx.1, hx.2]
    have huIcc_sub := uIcc_subset_Ioo_of_mem hx ⟨hr₁_lt_xm, hxm_lt_r₂⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc
      (hcont.mono (huIcc_sub.trans (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc hr₁_Ioo.1.le hr₂_Ioo.2.le))))
      ⟨min_le_of_left_le (hle.lt_of_ne hne).le, le_max_of_le_right hxm_gt.le⟩
    have hz_Ioo := huIcc_sub hz_mem
    have hzS : z ∈ ({r₁, r₂} : Set ℝ) :=
      hS_eq ▸ ⟨⟨hr₁_Ioo.1.trans hz_Ioo.1, hz_Ioo.2.trans hr₂_Ioo.2⟩, hz_eq⟩
    rcases hzS with rfl | rfl <;> linarith [hz_Ioo.1, hz_Ioo.2]
  have hout_lt : ∀ x ∈ Icc 0 B, x ∉ Icc r₁ r₂ → φ x < remSelf := by
    intro x hx hnot; by_contra! hge
    have hne : φ x ≠ remSelf := fun heq ↦ by
      have hx_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hfeed hdil hself hpart hf hx heq
      have hxS : x ∈ ({r₁, r₂} : Set ℝ) := hS_eq ▸ ⟨hx_Ioo, heq⟩
      rcases hxS with rfl | rfl; exacts [hnot ⟨le_rfl, hr_lt.le⟩, hnot ⟨hr_lt.le, le_rfl⟩]
    have hgt_x : remSelf < φ x := hge.lt_of_ne' hne
    have hne_r₁ : x ≠ r₁ := by rintro rfl; exact hnot ⟨le_rfl, hr_lt.le⟩
    rcases lt_or_gt_of_ne hne_r₁ with hxl | hxr
    · obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hx.1
        (hcont.mono (Icc_subset_Icc_right hx.2)) (by rw [h0]; exact ⟨hself.le, hgt_x.le⟩)
      have hz_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hfeed hdil hself hpart hf
        (Icc_subset_Icc_right hx.2 hz_mem) hz_eq
      have hzS : z ∈ ({r₁, r₂} : Set ℝ) := hS_eq ▸ ⟨hz_Ioo, hz_eq⟩
      rcases hzS with rfl | rfl <;> linarith [hz_mem.2]
    · have hxr₂ : r₂ < x := lt_of_not_ge fun hle ↦ hnot ⟨hxr.le, hle⟩
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hx.2
        (hcont.mono (Icc_subset_Icc_left hx.1)) (by rw [hB]; exact ⟨hself.le, hgt_x.le⟩)
      have hz_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hfeed hdil hself hpart hf
        (Icc_subset_Icc_left hx.1 hz_mem) hz_eq
      have hzS : z ∈ ({r₁, r₂} : Set ℝ) := hS_eq ▸ ⟨hz_Ioo, hz_eq⟩
      rcases hzS with rfl | rfl <;> linarith [hz_mem.1]
  refine ⟨(r₁, r₂), ⟨hr₁_Ioo.1, hr_lt, hr₂_Ioo.2, hS_eq, hmid_gt, hout_lt⟩, ?_⟩
  rintro ⟨y₁, y₂⟩ ⟨_, hy_lt, _, hyS_eq, _, _⟩
  have hpair_eq : ({y₁, y₂} : Set ℝ) = {r₁, r₂} := hyS_eq.symm.trans hS_eq
  have hy₁_mem : y₁ ∈ ({r₁, r₂} : Set ℝ) := hpair_eq ▸ mem_insert y₁ {y₂}
  have hy₂_mem : y₂ ∈ ({r₁, r₂} : Set ℝ) := hpair_eq ▸ mem_insert_of_mem y₁ rfl
  ext <;> dsimp
  · rcases hy₁_mem with rfl | rfl; · rfl
    rcases hy₂_mem with rfl | rfl <;> linarith
  · rcases hy₂_mem with rfl | rfl
    · rcases hy₁_mem with rfl | rfl <;> linarith
    · rfl

/-- Parameter-swapping helper turning species-2 isocline statements into species-1 ones. -/
private def swapChemostatParams (P : ChemostatParams) : ChemostatParams :=
  ⟨P.feedConc, P.dilutionRate, P.removalRateTwo, P.removalRateOne⟩

private theorem swapChemostatParams_hasPosRates {P : ChemostatParams} (hP : P.HasPosRates) :
    (swapChemostatParams P).HasPosRates :=
  ⟨hP.feedConc_pos, hP.dilutionRate_pos, hP.removalRateTwo_pos, hP.removalRateOne_pos⟩

private theorem equilibriumSubstrate_swapChemostatParams (P : ChemostatParams) (x₁ x₂ : ℝ) :
    equilibriumSubstrate (swapChemostatParams P) x₂ x₁ = equilibriumSubstrate P x₁ x₂ := by
  simp only [equilibriumSubstrate_def, swapChemostatParams]; ring

private theorem isoclineFnTwo_eq_isoclineFnOne_swap (P : ChemostatParams) (f₂ : ℝ × ℝ → ℝ) :
    isoclineFnTwo P f₂ = isoclineFnOne (swapChemostatParams P) f₂ := by
  ext x₁
  rw [isoclineFnTwo_def, isoclineFnOne_def]
  congr 1; ext x₂
  simp only [mem_ofPred_eq, equilibriumSubstrate_swapChemostatParams]
  simp only [ChemostatParams.hasPosRates_iff, swapChemostatParams]
  tauto

private theorem mem_chemostatSimplexM_swap_iff {P : ChemostatParams} {x₁ x₂ : ℝ} :
    (x₁, x₂) ∈ chemostatSimplexM P ↔ (x₂, x₁) ∈ chemostatSimplexM (swapChemostatParams P) := by
  simp only [mem_chemostatSimplexM_iff, swapChemostatParams]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h2, h1, ?_⟩ <;> linarith

private theorem mem_chemostatBoundaryDelta_swap_iff {P : ChemostatParams} {x₁ x₂ : ℝ} :
    (x₁, x₂) ∈ chemostatBoundaryDelta P ↔
      (x₂, x₁) ∈ chemostatBoundaryDelta (swapChemostatParams P) := by
  simp only [mem_chemostatBoundaryDelta_iff, swapChemostatParams]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h2, h1, ?_⟩ <;> linarith

private theorem mem_interior_chemostatSimplexM_swap_iff {P : ChemostatParams} (hP : P.HasPosRates)
    {x₁ x₂ : ℝ} :
    (x₁, x₂) ∈ interior (chemostatSimplexM P) ↔
      (x₂, x₁) ∈ interior (chemostatSimplexM (swapChemostatParams P)) := by
  rw [interior_chemostatSimplexM hP,
    interior_chemostatSimplexM (swapChemostatParams_hasPosRates hP)]
  simp only [mem_ofPred_eq, swapChemostatParams]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h2, h1, ?_⟩ <;> linarith

private theorem sum_lt_feedConc_of_lt_div {P : ChemostatParams} (hP : P.HasPosRates) {x₁ x₂ : ℝ}
    (hlt : x₁ < (P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) :
    (P.removalRateOne / P.dilutionRate) * x₁ +
      (P.removalRateTwo / P.dilutionRate) * x₂ < P.feedConc := by
  have hmul : x₁ * P.removalRateOne < P.dilutionRate * P.feedConc - P.removalRateTwo * x₂ :=
    (lt_div_iff₀ hP.removalRateOne_pos).mp hlt
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hP.dilutionRate_pos]
  linarith

private theorem equilibriumSubstrate_pos_of_lt_div {P : ChemostatParams} (hP : P.HasPosRates)
    {x₁ x₂ : ℝ}
    (hlt : x₁ < (P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) :
    0 < equilibriumSubstrate P x₁ x₂ := by
  have hsum := sum_lt_feedConc_of_lt_div hP hlt
  rw [equilibriumSubstrate_def]; linarith

private theorem isInvertible_smul_id {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext; simpa using inv_mul_cancel₀ hc
  · ext; simpa using mul_inv_cancel₀ hc

/-- Unified local implicit-function helper for `isoclineFnOne`: at any `x₂` in
`(0, D * S_in / D₂)` satisfying `D₁ ≤ φ₁(x₂)`, the implicit equation admits a local `C¹`
solution `ψ` around `x₂` with derivative `(-D₂ * E + D * G) / (D₁ * E)` agreeing with
`isoclineFnOne P f₁` at every nearby point where `D₁ ≤ φ₁`. -/
private theorem exists_local_contDiffAt_isoclineFnOne {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) {x₂ : ℝ}
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne ≤
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂) :
    ∃ (ψ : ℝ → ℝ) (U : Set ℝ),
      IsOpen U ∧ x₂ ∈ U ∧ U ⊆ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      ContDiffAt ℝ 1 ψ x₂ ∧
      HasDerivAt ψ
        ((-P.removalRateTwo *
            growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂ +
          P.dilutionRate *
            growthPartialPartner f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂) /
          (P.removalRateOne *
            growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂)) x₂ ∧
      ψ x₂ = isoclineFnOne P f₁ x₂ ∧
      ∀ y ∈ U,
        P.removalRateOne ≤
          boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ y →
          isoclineFnOne P f₁ y = ψ y := by
  let x₁ := isoclineFnOne P f₁ x₂
  obtain ⟨⟨hx₁_mem, hx₁_eq⟩, _⟩ := isoclineFnOne_spec hP hf₁ hx₂ hbound
  let s₀ := equilibriumSubstrate P x₁ x₂
  have hs₀_pos : 0 < s₀ := equilibriumSubstrate_pos_of_lt_div hP hx₁_mem.2
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ (equilibriumSubstrate P q.2 q.1, q.1)
  let Φ : ℝ × ℝ → ℝ := f₁ ∘ g
  have hg_contDiff : ContDiff ℝ 1 g := by dsimp [g]; simp_rw [equilibriumSubstrate_def]; fun_prop
  have hcdf_Φ : ContDiffAt ℝ 1 Φ (x₂, x₁) :=
    (hf₁.contDiffAt hs₀_pos.le hx₂.1.le).comp (x₂, x₁) hg_contDiff.contDiffAt
  let E := growthPartialS f₁ s₀ x₂
  let G := growthPartialPartner f₁ s₀ x₂
  have hE_pos : 0 < E := hf₁.growthPartialS_pos hs₀_pos.le hx₂.1
  have hg_fderiv : HasFDerivAt g
      ((-(P.removalRateTwo / P.dilutionRate) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (P.removalRateOne / P.dilutionRate) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (x₂, x₁) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ equilibriumSubstrate P q.2 q.1)
        (-(P.removalRateTwo / P.dilutionRate) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (P.removalRateOne / P.dilutionRate) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₂, x₁) := by
      simp_rw [equilibriumSubstrate_def]
      have ha := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x₂, x₁))
      have hb := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x₂, x₁))
      refine (((hasFDerivAt_const P.feedConc (x₂, x₁)).sub
        (ha.const_mul (P.removalRateOne / P.dilutionRate))).sub
        (hb.const_mul (P.removalRateTwo / P.dilutionRate))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [zero_sub, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul, ContinuousLinearMap.coe_fst', neg_smul]
      ring
    exact h1.prodMk (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hΦ_fderiv :=
    (hasFDerivAt_of_contDiffAt (hf₁.contDiffAt hs₀_pos.le hx₂.1.le)).comp (x₂, x₁) hg_fderiv
  have hinr_eq : fderiv ℝ Φ (x₂, x₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (-(P.removalRateOne / P.dilutionRate) * E) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hΦ_fderiv.fderiv]; ext
    simp only [neg_smul, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.fst_comp_prod, ContinuousLinearMap.snd_comp_prod,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.neg_comp, ContinuousLinearMap.fst_comp_inr,
      smul_zero, neg_zero, ContinuousLinearMap.snd_comp_inr, zero_sub, smul_neg, add_zero,
      neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, neg_mul, neg_inj]
    ring
  have hinv : (fderiv ℝ Φ (x₂, x₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hinr_eq]
    exact isInvertible_smul_id (mul_ne_zero
      (neg_ne_zero.mpr (div_pos hP.removalRateOne_pos hP.dilutionRate_pos).ne') hE_pos.ne')
  let ψ : ℝ → ℝ := hcdf_Φ.implicitFunction one_ne_zero hinv
  have hψ_self : ψ x₂ = x₁ := hcdf_Φ.implicitFunction_apply_self one_ne_zero hinv
  have hψ_cd : ContDiffAt ℝ 1 ψ x₂ := hcdf_Φ.contDiffAt_implicitFunction one_ne_zero hinv
  have hψ_ev : ∀ᶠ y in 𝓝 x₂, Φ (y, ψ y) = P.removalRateOne := by
    filter_upwards [hcdf_Φ.eventually_apply_implicitFunction one_ne_zero hinv] with y hy
    exact hy.trans hx₁_eq
  have hψ_diff : DifferentiableAt ℝ ψ x₂ := hψ_cd.differentiableAt one_ne_zero
  have hcomp_deriv : HasDerivAt (fun y ↦ Φ (y, ψ y))
      ((G - (P.removalRateTwo / P.dilutionRate) * E) +
        (-(P.removalRateOne / P.dilutionRate) * E) * deriv ψ x₂) x₂ := by
    refine ((hψ_self.symm ▸ hΦ_fderiv).comp_hasDerivAt x₂
      ((hasDerivAt_id x₂).prodMk hψ_diff.hasDerivAt)).congr_deriv ?_
    simp only [neg_smul, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.fst_comp_prod, ContinuousLinearMap.snd_comp_prod, add_apply, smul_apply,
      sub_apply, neg_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one,
      ContinuousLinearMap.coe_snd', neg_mul]
    ring
  have hlin_eq := hcomp_deriv.unique
    ((hasDerivAt_const x₂ P.removalRateOne).congr_of_eventuallyEq hψ_ev)
  have hderiv_val : deriv ψ x₂ =
      (-P.removalRateTwo * E + P.dilutionRate * G) / (P.removalRateOne * E) := by
    have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
    have hscaled := congrArg (fun z ↦ P.dilutionRate * z) hlin_eq
    field_simp at hscaled
    exact eq_div_of_mul_eq (mul_ne_zero hP.removalRateOne_pos.ne' hE_pos.ne') (by linarith)
  let upper : ℝ → ℝ := fun y ↦
    (P.dilutionRate * P.feedConc - P.removalRateTwo * y) / P.removalRateOne
  have hupper_lt : ∀ᶠ y in 𝓝 x₂, ψ y < upper y := by
    have hcont_diff : ContinuousAt (fun y ↦ upper y - ψ y) x₂ :=
      ContinuousAt.sub (by dsimp [upper]; fun_prop) hψ_cd.continuousAt
    have hpos_at : 0 < upper x₂ - ψ x₂ := by rw [hψ_self]; exact sub_pos.mpr hx₁_mem.2
    filter_upwards [hcont_diff.eventually (Ioi_mem_nhds hpos_at)] with y hy
    exact sub_pos.mp hy
  have hIoo_ev : ∀ᶠ y in 𝓝 x₂, y ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) :=
    isOpen_Ioo.mem_nhds hx₂
  obtain ⟨U, hU_sub, hU_open, hx₂_U⟩ := _root_.mem_nhds_iff.mp
    (hIoo_ev.and (hψ_ev.and hupper_lt))
  refine ⟨ψ, U, hU_open, hx₂_U, fun y hy ↦ (hU_sub hy).1, hψ_cd,
    hderiv_val ▸ hψ_diff.hasDerivAt, hψ_self, ?_⟩
  intro y hy hy_bound
  rcases hU_sub hy with ⟨hy_Ioo, hy_Φ, hy_upper⟩
  have hψ_nonneg : 0 ≤ ψ y := by
    by_contra! hneg
    have hsub0_pos : 0 < equilibriumSubstrate P 0 y := by
      have hmul : y * P.removalRateTwo < P.dilutionRate * P.feedConc :=
        (lt_div_iff₀ hP.removalRateTwo_pos).mp hy_Ioo.2
      rw [equilibriumSubstrate_def, mul_zero, sub_zero]
      have hdiv : (P.removalRateTwo / P.dilutionRate) * y < P.feedConc := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hP.dilutionRate_pos]; linarith
      linarith
    have hsub_lt : equilibriumSubstrate P 0 y < equilibriumSubstrate P (ψ y) y := by
      rw [equilibriumSubstrate_def, equilibriumSubstrate_def, mul_zero, sub_zero]
      linarith [mul_neg_of_pos_of_neg (div_pos hP.removalRateOne_pos hP.dilutionRate_pos) hneg]
    have hlt_f : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ y <
        f₁ (equilibriumSubstrate P (ψ y) y, y) := by
      rw [boundaryGrowthProfile_apply,
        show P.feedConc - (P.removalRateTwo / P.dilutionRate) * y = equilibriumSubstrate P 0 y by
          rw [equilibriumSubstrate_def, mul_zero, sub_zero]]
      exact hf₁.strictMonoOn_fst hy_Ioo.1 hsub0_pos.le (hsub0_pos.trans hsub_lt).le hsub_lt
    exact (hy_bound.trans_lt (hlt_f.trans_eq hy_Φ)).false
  exact ((isoclineFnOne_spec hP hf₁ hy_Ioo hy_bound).2 (ψ y) ⟨hψ_nonneg, hy_upper⟩ hy_Φ).symm

/-- Pointwise positivity, planar simplex-interior membership, `C¹` smoothness, and explicit
derivative formula for `isoclineFnOne` whenever `D₁ < φ₁(x₂)` on `(0, D * S_in / D₂)`. -/
theorem hasDerivAt_isoclineFnOne {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) {x₂ : ℝ}
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂) :
    0 < isoclineFnOne P f₁ x₂ ∧
      (isoclineFnOne P f₁ x₂, x₂) ∈ interior (chemostatSimplexM P) ∧
      ContDiffAt ℝ 1 (isoclineFnOne P f₁) x₂ ∧
      HasDerivAt (isoclineFnOne P f₁)
        ((-P.removalRateTwo *
            growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂ +
          P.dilutionRate *
            growthPartialPartner f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂) /
          (P.removalRateOne *
            growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂)) x₂ := by
  obtain ⟨⟨hx₁_mem, hx₁_eq⟩, _⟩ := isoclineFnOne_spec hP hf₁ hx₂ hbound.le
  have hx₁_pos : 0 < isoclineFnOne P f₁ x₂ := by
    refine hx₁_mem.1.lt_of_ne' fun h0 ↦ hbound.ne ?_
    rw [← hx₁_eq, h0, equilibriumSubstrate_def, mul_zero, sub_zero, boundaryGrowthProfile_apply]
  have hint : (isoclineFnOne P f₁ x₂, x₂) ∈ interior (chemostatSimplexM P) := by
    rw [interior_chemostatSimplexM hP]
    exact ⟨hx₁_pos, hx₂.1, sum_lt_feedConc_of_lt_div hP hx₁_mem.2⟩
  obtain ⟨ψ, U, hU_open, hx₂_U, _, hψ_cd, hψ_hd, _, hψ_eq⟩ :=
    exists_local_contDiffAt_isoclineFnOne hP hf₁ hx₂ hbound.le
  have hcont_φ := (continuousOn_boundaryGrowthProfile P.feedConc hf₁ hP.dilutionRate_pos
    hP.removalRateTwo_pos).continuousAt (Icc_mem_nhds hx₂.1 hx₂.2)
  have hev_eq : isoclineFnOne P f₁ =ᶠ[𝓝 x₂] ψ := by
    filter_upwards [hU_open.mem_nhds hx₂_U,
      hcont_φ.eventually (Ioi_mem_nhds hbound)] with y hyU hy_gt
    exact hψ_eq y hyU hy_gt.le
  exact ⟨hx₁_pos, hint, hψ_cd.congr_of_eventuallyEq hev_eq, hψ_hd.congr_of_eventuallyEq hev_eq⟩

/-- Explicit derivative value of `isoclineFnOne` at any `x₂ ∈ (0, D * S_in / D₂)` where
`D₁ < φ₁(x₂)`. -/
theorem deriv_isoclineFnOne {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) {x₂ : ℝ}
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂) :
    deriv (isoclineFnOne P f₁) x₂ =
      (-P.removalRateTwo *
          growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂ +
        P.dilutionRate *
          growthPartialPartner f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂) /
        (P.removalRateOne *
          growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂) :=
  (hasDerivAt_isoclineFnOne hP hf₁ hx₂ hbound).2.2.2.deriv

/-- Pointwise positivity, planar simplex-interior membership, `C¹` smoothness, and explicit
derivative formula for `isoclineFnTwo` whenever `D₂ < φ₂(x₁)` on `(0, D * S_in / D₁)`. -/
theorem hasDerivAt_isoclineFnTwo {P : ChemostatParams} (hP : P.HasPosRates)
    {f₂ : ℝ × ℝ → ℝ} (hf₂ : IsObligateMutualismGrowth f₂) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (hbound : P.removalRateTwo <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁) :
    0 < isoclineFnTwo P f₂ x₁ ∧
      (x₁, isoclineFnTwo P f₂ x₁) ∈ interior (chemostatSimplexM P) ∧
      ContDiffAt ℝ 1 (isoclineFnTwo P f₂) x₁ ∧
      HasDerivAt (isoclineFnTwo P f₂)
        ((-P.removalRateOne *
            growthPartialS f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)) x₁ +
          P.dilutionRate *
            growthPartialPartner f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)) x₁) /
          (P.removalRateTwo *
            growthPartialS f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)) x₁)) x₁ := by
  have h := hasDerivAt_isoclineFnOne (swapChemostatParams_hasPosRates hP) hf₂ hx₁ hbound
  rw [← isoclineFnTwo_eq_isoclineFnOne_swap P f₂] at h
  rw [← mem_interior_chemostatSimplexM_swap_iff hP] at h
  simp only [equilibriumSubstrate_swapChemostatParams] at h
  simpa only [swapChemostatParams] using h

/-- Explicit derivative value of `isoclineFnTwo` at any `x₁ ∈ (0, D * S_in / D₁)` where
`D₂ < φ₂(x₁)`. -/
theorem deriv_isoclineFnTwo {P : ChemostatParams} (hP : P.HasPosRates)
    {f₂ : ℝ × ℝ → ℝ} (hf₂ : IsObligateMutualismGrowth f₂) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (hbound : P.removalRateTwo <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁) :
    deriv (isoclineFnTwo P f₂) x₁ =
      (-P.removalRateOne *
          growthPartialS f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)) x₁ +
        P.dilutionRate *
          growthPartialPartner f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)) x₁) /
        (P.removalRateTwo *
          growthPartialS f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)) x₁) :=
  (hasDerivAt_isoclineFnTwo hP hf₂ hx₁ hbound).2.2.2.deriv

/-- Helper identifying any ordered pair of boundary roots in `[0, D * S_in / D_partner]` with the
unique ordered root pair of `existsUnique_ordered_boundaryRoots`. -/
private theorem ordered_boundaryRoots_eq_spec
    {feedConc dilutionRate remSelf remPartner r₁ r₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hfeed : 0 < feedConc) (hdil : 0 < dilutionRate) (hself : 0 < remSelf)
    (hpart : 0 < remPartner) (hf : IsObligateMutualismGrowth f)
    (hstrict : HasStrictBoundaryGrowthThreshold feedConc dilutionRate remSelf remPartner f)
    (hroots : HasAtMostTwoBoundaryRoots feedConc dilutionRate remSelf remPartner f)
    (hlt : r₁ < r₂)
    (hr₁ : r₁ ∈ Icc 0 (dilutionRate * feedConc / remPartner))
    (heq₁ : boundaryGrowthProfile feedConc dilutionRate remPartner f r₁ = remSelf)
    (hr₂ : r₂ ∈ Icc 0 (dilutionRate * feedConc / remPartner))
    (heq₂ : boundaryGrowthProfile feedConc dilutionRate remPartner f r₂ = remSelf) :
    0 < r₁ ∧ r₂ < dilutionRate * feedConc / remPartner ∧
      {x ∈ Ioo 0 (dilutionRate * feedConc / remPartner) |
          boundaryGrowthProfile feedConc dilutionRate remPartner f x = remSelf} = {r₁, r₂} ∧
      (∀ x ∈ Ioo r₁ r₂,
        remSelf < boundaryGrowthProfile feedConc dilutionRate remPartner f x) ∧
      (∀ x ∈ Icc 0 (dilutionRate * feedConc / remPartner), x ∉ Icc r₁ r₂ →
        boundaryGrowthProfile feedConc dilutionRate remPartner f x < remSelf) := by
  obtain ⟨⟨q₁, q₂⟩, ⟨hq₁_pos, hq_lt, hq₂_lt, hS_eq, hmid, hout⟩, _⟩ :=
    existsUnique_ordered_boundaryRoots hfeed hdil hself hpart hf hstrict hroots
  have hr₁_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hfeed hdil hself hpart hf hr₁ heq₁
  have hr₂_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hfeed hdil hself hpart hf hr₂ heq₂
  have hr₁_mem : r₁ ∈ ({q₁, q₂} : Set ℝ) := hS_eq ▸ ⟨hr₁_Ioo, heq₁⟩
  have hr₂_mem : r₂ ∈ ({q₁, q₂} : Set ℝ) := hS_eq ▸ ⟨hr₂_Ioo, heq₂⟩
  have heq_pair : r₁ = q₁ ∧ r₂ = q₂ := by
    rcases hr₁_mem with rfl | rfl <;> rcases hr₂_mem with rfl | rfl
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨rfl, rfl⟩
    · exact (hlt.trans hq_lt).false.elim
    · exact (lt_irrefl _ hlt).elim
  rcases heq_pair with ⟨rfl, rfl⟩
  exact ⟨hq₁_pos, hq₂_lt, hS_eq, hmid, hout⟩

/-- Global properties of the first mutualism isocline `isoclineFnOne` on `[x₂₁, x₂₂]`:
`C¹` regularity on `[x₂₁, x₂₂]`, vanishing at the boundary roots `x₂₁, x₂₂`, range bounds and
implicit equation identity, planar simplex-interior membership on `(x₂₁, x₂₂)` and `M \ δ`
membership on `[x₂₁, x₂₂]`, and closed-interval `HasDerivWithinAt` / `derivWithin` and interior
`deriv` formulas. -/
theorem isoclineFnOne_properties_on_Icc {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hstrict : HasStrictBoundaryGrowthThreshold
      P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁)
    (hroots : HasAtMostTwoBoundaryRoots
      P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁)
    {x₂₁ x₂₂ : ℝ} (hlt : x₂₁ < x₂₂)
    (hx₂₁ : x₂₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂₁ =
      P.removalRateOne)
    (hx₂₂ : x₂₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂₂ =
      P.removalRateOne) :
    ContDiffOn ℝ 1 (isoclineFnOne P f₁) (Icc x₂₁ x₂₂) ∧
      (isoclineFnOne P f₁ x₂₁ = 0 ∧ isoclineFnOne P f₁ x₂₂ = 0) ∧
      (∀ x₂ ∈ Icc x₂₁ x₂₂,
        isoclineFnOne P f₁ x₂ ∈ Ico 0 (P.dilutionRate * P.feedConc / P.removalRateOne) ∧
          f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂, x₂) = P.removalRateOne) ∧
      (∀ x₂ ∈ Ioo x₂₁ x₂₂, (isoclineFnOne P f₁ x₂, x₂) ∈ interior (chemostatSimplexM P)) ∧
      (∀ x₂ ∈ Icc x₂₁ x₂₂,
        (isoclineFnOne P f₁ x₂, x₂) ∈ chemostatSimplexM P \ chemostatBoundaryDelta P) ∧
      (∀ x₂ ∈ Icc x₂₁ x₂₂,
        let s := equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂
        let E := growthPartialS f₁ s x₂
        let G := growthPartialPartner f₁ s x₂
        HasDerivWithinAt (isoclineFnOne P f₁)
          ((-P.removalRateTwo * E + P.dilutionRate * G) / (P.removalRateOne * E))
          (Icc x₂₁ x₂₂) x₂ ∧
        derivWithin (isoclineFnOne P f₁) (Icc x₂₁ x₂₂) x₂ =
          (-P.removalRateTwo * E + P.dilutionRate * G) / (P.removalRateOne * E)) ∧
      (∀ x₂ ∈ Ioo x₂₁ x₂₂,
        let s := equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂
        let E := growthPartialS f₁ s x₂
        let G := growthPartialPartner f₁ s x₂
        deriv (isoclineFnOne P f₁) x₂ =
          (-P.removalRateTwo * E + P.dilutionRate * G) / (P.removalRateOne * E)) := by
  obtain ⟨hx₂₁_pos, hx₂₂_lt, _, hmid_gt, _⟩ := ordered_boundaryRoots_eq_spec
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateOne_pos hP.removalRateTwo_pos
    hf₁ hstrict hroots hlt hx₂₁ heq₁ hx₂₂ heq₂
  have hIoo_of_Icc : ∀ x₂ ∈ Icc x₂₁ x₂₂,
      x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) :=
    fun x₂ hx₂ ↦ ⟨hx₂₁_pos.trans_le hx₂.1, hx₂.2.trans_lt hx₂₂_lt⟩
  have hbound_of_Icc : ∀ x₂ ∈ Icc x₂₁ x₂₂,
      P.removalRateOne ≤
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂ := by
    intro x₂ hx₂
    rcases hx₂.1.eq_or_lt with rfl | hgt1
    · exact heq₁.symm.le
    · rcases hx₂.2.eq_or_lt with rfl | hlt2
      · exact heq₂.symm.le
      · exact (hmid_gt x₂ ⟨hgt1, hlt2⟩).le
  have hzero_of_root : ∀ x₂ ∈ Icc x₂₁ x₂₂,
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂ = P.removalRateOne →
        isoclineFnOne P f₁ x₂ = 0 := by
    intro x₂ hx₂ heq
    have hx_Ioo := hIoo_of_Icc x₂ hx₂
    have hB_pos : 0 < (P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne :=
      div_pos (by linarith [(lt_div_iff₀ hP.removalRateTwo_pos).mp hx_Ioo.2]) hP.removalRateOne_pos
    have h0_eq : f₁ (equilibriumSubstrate P 0 x₂, x₂) = P.removalRateOne := by
      rw [← heq, boundaryGrowthProfile_apply, equilibriumSubstrate_def, mul_zero, sub_zero]
    exact ((isoclineFnOne_spec hP hf₁ hx_Ioo heq.symm.le).2 0 ⟨le_rfl, hB_pos⟩ h0_eq).symm
  have hlocal : ∀ x₂ ∈ Icc x₂₁ x₂₂,
      ContDiffWithinAt ℝ 1 (isoclineFnOne P f₁) (Icc x₂₁ x₂₂) x₂ ∧
        HasDerivWithinAt (isoclineFnOne P f₁)
          ((-P.removalRateTwo *
              growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂ +
            P.dilutionRate *
              growthPartialPartner f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂) /
            (P.removalRateOne *
              growthPartialS f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂) x₂))
          (Icc x₂₁ x₂₂) x₂ := by
    intro x₂ hx₂
    obtain ⟨ψ, U, hU_open, hx₂_U, _, hψ_cd, hψ_hd, hψ_self, hψ_eq⟩ :=
      exists_local_contDiffAt_isoclineFnOne hP hf₁ (hIoo_of_Icc x₂ hx₂) (hbound_of_Icc x₂ hx₂)
    have hev : isoclineFnOne P f₁ =ᶠ[𝓝[Icc x₂₁ x₂₂] x₂] ψ := by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hx₂_U), self_mem_nhdsWithin]
        with y hyU hyIcc
      exact hψ_eq y hyU (hbound_of_Icc y hyIcc)
    exact ⟨hψ_cd.contDiffWithinAt.congr_of_eventuallyEq hev hψ_self.symm,
      hψ_hd.hasDerivWithinAt.congr_of_eventuallyEq hev hψ_self.symm⟩
  refine ⟨fun x₂ hx₂ ↦ (hlocal x₂ hx₂).1,
    ⟨hzero_of_root x₂₁ ⟨le_rfl, hlt.le⟩ heq₁, hzero_of_root x₂₂ ⟨hlt.le, le_rfl⟩ heq₂⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x₂ hx₂
    have hx_Ioo := hIoo_of_Icc x₂ hx₂
    obtain ⟨⟨hx₁_mem, hx₁_eq⟩, _⟩ := isoclineFnOne_spec hP hf₁ hx_Ioo (hbound_of_Icc x₂ hx₂)
    have hlt_top : (P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne <
        P.dilutionRate * P.feedConc / P.removalRateOne :=
      div_lt_div_of_pos_right (by linarith [mul_pos hP.removalRateTwo_pos hx_Ioo.1])
        hP.removalRateOne_pos
    exact ⟨⟨hx₁_mem.1, hx₁_mem.2.trans hlt_top⟩, hx₁_eq⟩
  · intro x₂ hx₂
    exact (hasDerivAt_isoclineFnOne hP hf₁
      (hIoo_of_Icc x₂ (Ioo_subset_Icc_self hx₂)) (hmid_gt x₂ hx₂)).2.1
  · intro x₂ hx₂
    have hx_Ioo := hIoo_of_Icc x₂ hx₂
    obtain ⟨⟨hx₁_mem, _⟩, _⟩ := isoclineFnOne_spec hP hf₁ hx_Ioo (hbound_of_Icc x₂ hx₂)
    have hstrict_sum := sum_lt_feedConc_of_lt_div hP hx₁_mem.2
    exact ⟨⟨hx₁_mem.1, hx_Ioo.1.le, hstrict_sum.le⟩, fun hδ ↦ hstrict_sum.ne hδ.2.2⟩
  · intro x₂ hx₂
    have hhd := (hlocal x₂ hx₂).2
    exact ⟨hhd, hhd.derivWithin (uniqueDiffOn_Icc hlt x₂ hx₂)⟩
  · intro x₂ hx₂
    exact deriv_isoclineFnOne hP hf₁ (hIoo_of_Icc x₂ (Ioo_subset_Icc_self hx₂)) (hmid_gt x₂ hx₂)

/-- Global properties of the second mutualism isocline `isoclineFnTwo` on `[x₁₁, x₁₂]`:
`C¹` regularity on `[x₁₁, x₁₂]`, vanishing at the boundary roots `x₁₁, x₁₂`, range bounds and
implicit equation identity, planar simplex-interior membership on `(x₁₁, x₁₂)` and `M \ δ`
membership on `[x₁₁, x₁₂]`, and closed-interval `HasDerivWithinAt` / `derivWithin` and interior
`deriv` formulas. -/
theorem isoclineFnTwo_properties_on_Icc {P : ChemostatParams} (hP : P.HasPosRates)
    {f₂ : ℝ × ℝ → ℝ} (hf₂ : IsObligateMutualismGrowth f₂)
    (hstrict : HasStrictBoundaryGrowthThreshold
      P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂)
    (hroots : HasAtMostTwoBoundaryRoots
      P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂)
    {x₁₁ x₁₂ : ℝ} (hlt : x₁₁ < x₁₂)
    (hx₁₁ : x₁₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (heq₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁₁ =
      P.removalRateTwo)
    (hx₁₂ : x₁₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (heq₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁₂ =
      P.removalRateTwo) :
    ContDiffOn ℝ 1 (isoclineFnTwo P f₂) (Icc x₁₁ x₁₂) ∧
      (isoclineFnTwo P f₂ x₁₁ = 0 ∧ isoclineFnTwo P f₂ x₁₂ = 0) ∧
      (∀ x₁ ∈ Icc x₁₁ x₁₂,
        isoclineFnTwo P f₂ x₁ ∈ Ico 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
          f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁), x₁) = P.removalRateTwo) ∧
      (∀ x₁ ∈ Ioo x₁₁ x₁₂, (x₁, isoclineFnTwo P f₂ x₁) ∈ interior (chemostatSimplexM P)) ∧
      (∀ x₁ ∈ Icc x₁₁ x₁₂,
        (x₁, isoclineFnTwo P f₂ x₁) ∈ chemostatSimplexM P \ chemostatBoundaryDelta P) ∧
      (∀ x₁ ∈ Icc x₁₁ x₁₂,
        let s := equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)
        let F := growthPartialS f₂ s x₁
        let H := growthPartialPartner f₂ s x₁
        HasDerivWithinAt (isoclineFnTwo P f₂)
          ((-P.removalRateOne * F + P.dilutionRate * H) / (P.removalRateTwo * F))
          (Icc x₁₁ x₁₂) x₁ ∧
        derivWithin (isoclineFnTwo P f₂) (Icc x₁₁ x₁₂) x₁ =
          (-P.removalRateOne * F + P.dilutionRate * H) / (P.removalRateTwo * F)) ∧
      (∀ x₁ ∈ Ioo x₁₁ x₁₂,
        let s := equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁)
        let F := growthPartialS f₂ s x₁
        let H := growthPartialPartner f₂ s x₁
        deriv (isoclineFnTwo P f₂) x₁ =
          (-P.removalRateOne * F + P.dilutionRate * H) / (P.removalRateTwo * F)) := by
  have h := isoclineFnOne_properties_on_Icc (swapChemostatParams_hasPosRates hP) hf₂
    hstrict hroots hlt hx₁₁ heq₁ hx₁₂ heq₂
  rw [← isoclineFnTwo_eq_isoclineFnOne_swap P f₂] at h
  rcases h with ⟨hcd, hzero, hspec, hint, hM, hdwithin, hderiv⟩
  refine ⟨hcd, hzero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁
    have hs := hspec x₁ hx₁
    simp only [equilibriumSubstrate_swapChemostatParams] at hs
    simpa only [swapChemostatParams] using hs
  · intro x₁ hx₁
    exact (mem_interior_chemostatSimplexM_swap_iff hP).mpr (hint x₁ hx₁)
  · intro x₁ hx₁
    rcases hM x₁ hx₁ with ⟨hm, hnotδ⟩
    exact ⟨mem_chemostatSimplexM_swap_iff.mpr hm,
      fun hδ ↦ hnotδ (mem_chemostatBoundaryDelta_swap_iff.mp hδ)⟩
  · intro x₁ hx₁
    have hd := hdwithin x₁ hx₁
    simp only [equilibriumSubstrate_swapChemostatParams] at hd
    simpa only [swapChemostatParams] using hd
  · intro x₁ hx₁
    have hd := hderiv x₁ hx₁
    simp only [equilibriumSubstrate_swapChemostatParams] at hd
    simpa only [swapChemostatParams] using hd

/-! ### 3. Positive Equilibrium Characterization and Generic Even Multiplicity -/

/-- Helper extracting `x₂ ∈ (0, D * S_in / D₂)` and `D₁ ≤ φ₁(x₂)` whenever
`0 < isoclineFnOne P f₁ x₂`. -/
private theorem domain_of_isoclineFnOne_pos {P : ChemostatParams} {f₁ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) {x₂ : ℝ} (hpos : 0 < isoclineFnOne P f₁ x₂) :
    P.HasPosRates ∧ x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      P.removalRateOne ≤
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂ := by
  let S := {x₁ : ℝ | P.HasPosRates ∧
    x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
    x₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) ∧
    f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne}
  have hne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpos' : 0 < sInf S := by rwa [← isoclineFnOne_def]
    rw [hemp, Real.sInf_empty] at hpos'; exact lt_irrefl 0 hpos'
  obtain ⟨x₁, hP, hx₂, hx₁_mem, hx₁_eq⟩ := hne
  have hs_pos := equilibriumSubstrate_pos_of_lt_div hP hx₁_mem.2
  have hs_le : equilibriumSubstrate P x₁ x₂ ≤
      P.feedConc - (P.removalRateTwo / P.dilutionRate) * x₂ := by
    rw [equilibriumSubstrate_def]
    linarith [mul_nonneg (div_nonneg hP.removalRateOne_pos.le hP.dilutionRate_pos.le) hx₁_mem.1]
  refine ⟨hP, hx₂, ?_⟩
  rw [← hx₁_eq, boundaryGrowthProfile_apply]
  exact hf₁.monotoneOn_fst hx₂.1.le hs_pos.le (hs_pos.le.trans hs_le) hs_le

/-- Coordinate identities satisfied by any positive coexistence equilibrium. -/
private theorem isPositiveEquilibrium_eqs {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ f₁ (u 0, u 2) = P.removalRateOne ∧
      f₂ (u 0, u 1) = P.removalRateTwo ∧ u 0 = equilibriumSubstrate P (u 1) (u 2) := by
  obtain ⟨hu0, hu1, hu2, hfield⟩ := isPositiveEquilibrium_iff.mp hu
  have hc0 : P.dilutionRate * (P.feedConc - u 0) - f₁ (u 0, u 2) * u 1 -
      f₂ (u 0, u 1) * u 2 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hfield
  have hc1 : (f₁ (u 0, u 2) - P.removalRateOne) * u 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hfield
  have hc2 : (f₂ (u 0, u 1) - P.removalRateTwo) * u 2 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hfield
  have hf1 : f₁ (u 0, u 2) = P.removalRateOne :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hu1.ne')
  have hf2 : f₂ (u 0, u 1) = P.removalRateTwo :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hu2.ne')
  rw [hf1, hf2] at hc0
  refine ⟨hu0, hu1, hu2, hf1, hf2, ?_⟩
  have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
  rw [equilibriumSubstrate_def]; field_simp; linarith

/-- Every positive coexistence equilibrium forces `HasStrictBoundaryGrowthThreshold` for both
species, together with strict boundary-profile inequalities at `u 2` and `u 1`. -/
theorem hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium
    {P : ChemostatParams} (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    u 2 ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      P.removalRateOne <
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ (u 2) ∧
      HasStrictBoundaryGrowthThreshold
        P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁ ∧
      u 1 ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne) ∧
      P.removalRateTwo <
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ (u 1) ∧
      HasStrictBoundaryGrowthThreshold
        P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂ := by
  obtain ⟨hu0, hu1, hu2, hf1, hf2, hs⟩ := isPositiveEquilibrium_eqs hP hu
  have hsum_lt : P.removalRateOne * u 1 + P.removalRateTwo * u 2 <
      P.dilutionRate * P.feedConc := by
    have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
    have hsub : 0 < P.feedConc - (P.removalRateOne / P.dilutionRate) * u 1 -
        (P.removalRateTwo / P.dilutionRate) * u 2 := by rwa [← equilibriumSubstrate_def, ← hs]
    have hmul := mul_pos hP.dilutionRate_pos hsub
    field_simp at hmul; linarith
  have hu2_Ioo : u 2 ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) :=
    ⟨hu2, (lt_div_iff₀ hP.removalRateTwo_pos).mpr
      (by linarith [mul_pos hP.removalRateOne_pos hu1])⟩
  have hu1_Ioo : u 1 ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne) :=
    ⟨hu1, (lt_div_iff₀ hP.removalRateOne_pos).mpr
      (by linarith [mul_pos hP.removalRateTwo_pos hu2])⟩
  have hlt1 : P.removalRateOne <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ (u 2) := by
    rw [← hf1, boundaryGrowthProfile_apply]
    have hslt : u 0 < P.feedConc - (P.removalRateTwo / P.dilutionRate) * u 2 := by
      rw [hs, equilibriumSubstrate_def]
      linarith [mul_pos (div_pos hP.removalRateOne_pos hP.dilutionRate_pos) hu1]
    exact hf₁.strictMonoOn_fst hu2 hu0.le (hu0.le.trans hslt.le) hslt
  have hlt2 : P.removalRateTwo <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ (u 1) := by
    rw [← hf2, boundaryGrowthProfile_apply]
    have hslt : u 0 < P.feedConc - (P.removalRateOne / P.dilutionRate) * u 1 := by
      rw [hs, equilibriumSubstrate_def]
      linarith [mul_pos (div_pos hP.removalRateTwo_pos hP.dilutionRate_pos) hu2]
    exact hf₂.strictMonoOn_fst hu1 hu0.le (hu0.le.trans hslt.le) hslt
  obtain ⟨_, _, hgreat1, hsup1, _⟩ := exists_isGreatest_boundaryGrowthProfile
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateTwo_pos hf₁
  obtain ⟨_, _, hgreat2, hsup2, _⟩ := exists_isGreatest_boundaryGrowthProfile
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateOne_pos hf₂
  refine ⟨hu2_Ioo, hlt1, ?_, hu1_Ioo, hlt2, ?_⟩
  · rw [hasStrictBoundaryGrowthThreshold_iff, hsup1]
    exact hlt1.trans_le (hgreat1.2 (mem_image_of_mem _ (Ioo_subset_Icc_self hu2_Ioo)))
  · rw [hasStrictBoundaryGrowthThreshold_iff, hsup2]
    exact hlt2.trans_le (hgreat2.2 (mem_image_of_mem _ (Ioo_subset_Icc_self hu1_Ioo)))

/-- Characterization of positive coexistence equilibria in terms of the implicit isocline maps
`isoclineFnOne`, `isoclineFnTwo`, and `equilibriumSubstrate`. -/
theorem isPositiveEquilibrium_iff_isocline_eq {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (u : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveEquilibrium P f₁ f₂ u ↔
      0 < u 1 ∧ 0 < u 2 ∧ u 1 = isoclineFnOne P f₁ (u 2) ∧ u 2 = isoclineFnTwo P f₂ (u 1) ∧
        u 0 = equilibriumSubstrate P (u 1) (u 2) := by
  refine ⟨fun hu ↦ ?_, fun ⟨hu1, hu2, hx1, hx2, hs⟩ ↦ ?_⟩
  · obtain ⟨hu0, hu1, hu2, hf1, hf2, hs⟩ := isPositiveEquilibrium_eqs hP hu
    obtain ⟨hu2_Ioo, hlt1, _, hu1_Ioo, hlt2, _⟩ :=
      hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium hP hf₁ hf₂ hu
    have hsum_lt : P.removalRateOne * u 1 + P.removalRateTwo * u 2 <
        P.dilutionRate * P.feedConc := by
      have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
      have hmul := mul_pos hP.dilutionRate_pos hu0
      rw [hs, equilibriumSubstrate_def] at hmul; field_simp at hmul; linarith
    have hu1_Ico : u 1 ∈
        Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * u 2) / P.removalRateOne) :=
      ⟨hu1.le, (lt_div_iff₀ hP.removalRateOne_pos).mpr (by linarith)⟩
    have hu2_Ico : u 2 ∈
        Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * u 1) / P.removalRateTwo) :=
      ⟨hu2.le, (lt_div_iff₀ hP.removalRateTwo_pos).mpr (by linarith)⟩
    exact ⟨hu1, hu2,
      (isoclineFnOne_spec hP hf₁ hu2_Ioo hlt1.le).2 (u 1) hu1_Ico (hs ▸ hf1),
      (isoclineFnTwo_spec hP hf₂ hu1_Ioo hlt2.le).2 (u 2) hu2_Ico (hs ▸ hf2), hs⟩
  · obtain ⟨_, hu2_Ioo, hbound1⟩ := domain_of_isoclineFnOne_pos hf₁ (hx1 ▸ hu1)
    obtain ⟨_, hu1_Ioo, hbound2⟩ := domain_of_isoclineFnOne_pos hf₂
      (by rw [← isoclineFnTwo_eq_isoclineFnOne_swap P f₂, ← hx2]; exact hu2)
    obtain ⟨⟨hx1_Ico, hf1_eq⟩, _⟩ := isoclineFnOne_spec hP hf₁ hu2_Ioo hbound1
    obtain ⟨⟨_, hf2_eq⟩, _⟩ := isoclineFnTwo_spec hP hf₂ hu1_Ioo hbound2
    rw [← hx1] at hx1_Ico hf1_eq; rw [← hx2] at hf2_eq; rw [← hs] at hf1_eq hf2_eq
    rw [isPositiveEquilibrium_iff, chemostatField_def, hf1_eq, hf2_eq,
      ← chemostatVec_zero, chemostatVec_ext_iff]
    refine ⟨hs ▸ equilibriumSubstrate_pos_of_lt_div hP hx1_Ico.2, hu1, hu2, ?_, by ring, by ring⟩
    have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
    rw [hs, equilibriumSubstrate_def]; field_simp; ring

/-- Hypothesis-free graph-intersection criterion for the existence of a positive coexistence
equilibrium: under only `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁` and `f₂`, a
positive equilibrium exists if and only if the isocline graphs `γ₁` and `γ₂` over their natural
open intervals `(0, D * S_in / D₂)` and `(0, D * S_in / D₁)` intersect at a positive planar
point `(x₁*, x₂*)`. -/
theorem exists_isPositiveEquilibrium_iff_isoclineGraph_Ioo_inter
    {P : ChemostatParams} (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    (∃ u, IsPositiveEquilibrium P f₁ f₂ u) ↔
      ∃ p ∈ isoclineGraphOne P f₁ (Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo)) ∩
          isoclineGraphTwo P f₂ (Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne)),
        0 < p.1 ∧ 0 < p.2 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨⟨x₁, x₂⟩, hp_mem, hx₁_pos, hx₂_pos⟩ ↦ ?_⟩
  · obtain ⟨hu1, hu2, hx1, hx2, _⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu
    obtain ⟨hu2_Ioo, _, _, hu1_Ioo, _, _⟩ :=
      hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium hP hf₁ hf₂ hu
    exact ⟨(u 1, u 2), ⟨mem_isoclineGraphOne_iff.mpr ⟨hu2_Ioo, hx1⟩,
      mem_isoclineGraphTwo_iff.mpr ⟨hu1_Ioo, hx2⟩⟩, hu1, hu2⟩
  · dsimp only at hx₁_pos hx₂_pos
    rw [mem_inter_iff, mem_isoclineGraphOne_iff, mem_isoclineGraphTwo_iff] at hp_mem
    rcases hp_mem with ⟨⟨_, hx₁_eq⟩, ⟨_, hx₂_eq⟩⟩
    dsimp only at hx₁_eq hx₂_eq
    refine ⟨chemostatVec (equilibriumSubstrate P x₁ x₂) x₁ x₂, ?_⟩
    rw [isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂]
    simp [hx₁_pos, hx₂_pos, ← hx₁_eq, ← hx₂_eq]

/-- Graph-intersection criterion for the existence of a positive coexistence equilibrium: under the
ordered boundary-root hypotheses on `[x₂₁, x₂₂]` and `[x₁₁, x₁₂]`, a positive equilibrium exists
if and only if the isocline graphs `γ₁` and `γ₂` intersect at a positive planar point. -/
theorem exists_isPositiveEquilibrium_iff_isoclineGraph_inter
    {P : ChemostatParams} (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hstrict₁ : HasStrictBoundaryGrowthThreshold
      P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁)
    (hroots₁ : HasAtMostTwoBoundaryRoots
      P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁)
    (hstrict₂ : HasStrictBoundaryGrowthThreshold
      P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂)
    (hroots₂ : HasAtMostTwoBoundaryRoots
      P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂)
    {x₂₁ x₂₂ x₁₁ x₁₂ : ℝ} (hx₂_lt : x₂₁ < x₂₂)
    (hx₂₁ : x₂₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₂₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂₁ =
      P.removalRateOne)
    (hx₂₂ : x₂₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₂₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂₂ =
      P.removalRateOne)
    (hx₁_lt : x₁₁ < x₁₂)
    (hx₁₁ : x₁₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (heq₁₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁₁ =
      P.removalRateTwo)
    (hx₁₂ : x₁₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (heq₁₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁₂ =
      P.removalRateTwo) :
    (∃ u, IsPositiveEquilibrium P f₁ f₂ u) ↔
      ∃ p ∈ isoclineGraphOne P f₁ (Icc x₂₁ x₂₂) ∩ isoclineGraphTwo P f₂ (Icc x₁₁ x₁₂),
        0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨_, _, _, _, hout₁⟩ := ordered_boundaryRoots_eq_spec
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateOne_pos hP.removalRateTwo_pos
    hf₁ hstrict₁ hroots₁ hx₂_lt hx₂₁ heq₂₁ hx₂₂ heq₂₂
  obtain ⟨_, _, _, _, hout₂⟩ := ordered_boundaryRoots_eq_spec
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateTwo_pos hP.removalRateOne_pos
    hf₂ hstrict₂ hroots₂ hx₁_lt hx₁₁ heq₁₁ hx₁₂ heq₁₂
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨⟨x₁, x₂⟩, hp_mem, hx₁_pos, hx₂_pos⟩ ↦ ?_⟩
  · obtain ⟨hu1, hu2, hx1, hx2, _⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu
    obtain ⟨hu2_Ioo, hlt1, _, hu1_Ioo, hlt2, _⟩ :=
      hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium hP hf₁ hf₂ hu
    have hu2_Icc : u 2 ∈ Icc x₂₁ x₂₂ := by
      by_contra hnot; exact (hlt1.trans (hout₁ (u 2) (Ioo_subset_Icc_self hu2_Ioo) hnot)).false
    have hu1_Icc : u 1 ∈ Icc x₁₁ x₁₂ := by
      by_contra hnot; exact (hlt2.trans (hout₂ (u 1) (Ioo_subset_Icc_self hu1_Ioo) hnot)).false
    exact ⟨(u 1, u 2), ⟨mem_isoclineGraphOne_iff.mpr ⟨hu2_Icc, hx1⟩,
      mem_isoclineGraphTwo_iff.mpr ⟨hu1_Icc, hx2⟩⟩, hu1, hu2⟩
  · dsimp only at hx₁_pos hx₂_pos
    rw [mem_inter_iff, mem_isoclineGraphOne_iff, mem_isoclineGraphTwo_iff] at hp_mem
    rcases hp_mem with ⟨⟨_, hx₁_eq⟩, ⟨_, hx₂_eq⟩⟩
    dsimp only at hx₁_eq hx₂_eq
    refine ⟨chemostatVec (equilibriumSubstrate P x₁ x₂) x₁ x₂, ?_⟩
    rw [isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂]
    simp [hx₁_pos, hx₂_pos, ← hx₁_eq, ← hx₂_eq]

/-- Compactness and isolation imply finiteness of simple interior zeros on a closed interval. -/
private theorem finite_simple_zeros_on_Icc {a b : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc a b)) (ha : h a < 0) (hb : h b < 0)
    (hderiv : ∀ x ∈ Ioo a b, h x = 0 → ∃ d ≠ 0, HasDerivAt h d x) :
    {x ∈ Icc a b | h x = 0}.Finite := by
  let Z : Set ℝ := {x ∈ Icc a b | h x = 0}
  have hZ_closed : IsClosed Z := by
    rw [← closure_subset_iff_isClosed]; intro x hx
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have hx_Icc : x ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto hu_lim (Eventually.of_forall fun n ↦ (hu_mem n).1)
    have hlim_val : Tendsto (h ∘ u) atTop (𝓝 (h x)) := (hcont x hx_Icc).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n ↦ (hu_mem n).1))
    have hconst : h ∘ u = fun _ ↦ (0 : ℝ) := funext fun n ↦ (hu_mem n).2
    exact ⟨hx_Icc, tendsto_nhds_unique hlim_val (hconst ▸ tendsto_const_nhds)⟩
  have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ hx ↦ hx.1
  have hisol : ∀ x ∈ Z, ∃ ε > 0, ball x ε ∩ Z = {x} := by
    rintro x ⟨hx_Icc, hx0⟩
    have hx_Ioo : x ∈ Ioo a b :=
      ⟨hx_Icc.1.lt_of_ne' fun he ↦ ha.ne (he ▸ hx0), hx_Icc.2.lt_of_ne fun he ↦ hb.ne (he ▸ hx0)⟩
    obtain ⟨d, hd_ne, hhd⟩ := hderiv x hx_Ioo hx0
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hhd).eventually (isOpen_ne.mem_nhds hd_ne))
    refine ⟨ε, hε_pos,
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨mem_ball_self hε_pos, hx_Icc, hx0⟩, ?_⟩⟩
    rintro y ⟨hy_ball, _, hy0⟩; by_contra hy_ne
    have hsl : slope h x y ≠ 0 := hball ⟨hy_ball, hy_ne⟩
    rw [slope_def_field, hy0, hx0, sub_self, zero_div] at hsl; exact hsl rfl
  choose ε hε_pos hε_eq using hisol
  obtain ⟨t, ht_cover⟩ := hZ_compact.elim_finite_subcover
    (fun x : Z ↦ ball (x : ℝ) (ε x.1 x.2)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hε_pos x hx)⟩)
  have hsub : Z ⊆ ⋃ x ∈ t, ({(x : ℝ)} : Set ℝ) := fun y hy ↦ by
    obtain ⟨x, hx_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cover hy)
    exact mem_iUnion₂.mpr ⟨x, hx_t, (hε_eq x.1 x.2) ▸ ⟨hy_ball, hy⟩⟩
  exact (t.finite_toSet.biUnion fun x _ ↦ finite_singleton (x : ℝ)).subset hsub

/-- Local sign-crossing helper: if `h r = 0`, `HasDerivAt h d r` with `d ≠ 0`, and `h < 0` on
`(a, r)` with `a < r < b`, then `0 < d` and `0 < h` on `(r, c]` for some `c ∈ (r, b)`. -/
private theorem exists_Ioc_pos_of_neg_left_hasDerivAt {a r b d : ℝ} {h : ℝ → ℝ}
    (har : a < r) (hrb : r < b) (hr0 : h r = 0) (hneg : ∀ x ∈ Ioo a r, h x < 0)
    (hd_ne : d ≠ 0) (hhd : HasDerivAt h d r) :
    ∃ c ∈ Ioo r b, ∀ x ∈ Ioc r c, 0 < h x := by
  have hd_pos : 0 < d := by
    refine lt_of_le_of_ne' ?_ hd_ne; by_contra! hd_neg
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hhd).eventually (Iio_mem_nhds hd_neg))
    let δ := min ((r - a) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr har)) (half_pos hε_pos)
    have hx_Ioo : r - δ ∈ Ioo a r :=
      ⟨by linarith [min_le_left ((r - a) / 2) (ε / 2)], by linarith⟩
    have hx_ball : r - δ ∈ ball r ε := by
      rw [mem_ball, Real.dist_eq, show r - δ - r = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith [min_le_right ((r - a) / 2) (ε / 2)]
    have hsl_neg : slope h r (r - δ) < 0 := hball ⟨hx_ball, hx_Ioo.2.ne⟩
    rw [slope_def_field, hr0, sub_zero] at hsl_neg
    have hden_neg : r - δ - r < 0 := by linarith
    exact (hsl_neg.trans (div_pos_of_neg_of_neg (hneg (r - δ) hx_Ioo) hden_neg)).false
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hhd).eventually (Ioi_mem_nhds hd_pos))
  let c := r + min ((b - r) / 2) (ε / 2)
  refine ⟨c, ⟨by linarith [lt_min (half_pos (sub_pos.mpr hrb)) (half_pos hε_pos)],
    by linarith [min_le_left ((b - r) / 2) (ε / 2)]⟩, fun x hx ↦ ?_⟩
  have hx_ball : x ∈ ball r ε := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2, min_le_right ((b - r) / 2) (ε / 2)]
  have hsl_pos : 0 < slope h r x := hball ⟨hx_ball, hx.1.ne'⟩
  rwa [slope_def_field, hr0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hx.1)] at hsl_pos

/-- Strong-induction parity step: if `h` is continuous on `[a, b]` with `h a < 0`, `h b < 0`, and
nonzero derivative at every interior root, then the number of roots on `[a, b]` is even. -/
private theorem even_ncard_simple_zeros_aux :
    ∀ (n : ℕ) {a b : ℝ} {h : ℝ → ℝ},
      a < b → ContinuousOn h (Icc a b) → h a < 0 → h b < 0 →
      (∀ x ∈ Ioo a b, h x = 0 → ∃ d ≠ 0, HasDerivAt h d x) →
      {x ∈ Icc a b | h x = 0}.Finite → {x ∈ Icc a b | h x = 0}.ncard = n → Even n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b h hab hcont ha hb hderiv hfin hcard
    rcases eq_or_ne n 0 with rfl | hn_ne
    · exact Even.zero
    · let Z : Set ℝ := {x ∈ Icc a b | h x = 0}
      change Z.ncard = n at hcard
      have hZ_ne : Z.Nonempty := (Set.ncard_pos hfin).mp (Nat.pos_of_ne_zero (hcard ▸ hn_ne))
      let F := hfin.toFinset
      have hF_ne : F.Nonempty := hfin.toFinset_nonempty.mpr hZ_ne
      let r₁ := F.min' hF_ne
      have hr₁_Z : r₁ ∈ Z := hfin.mem_toFinset.mp (F.min'_mem hF_ne)
      have hr₁_min : ∀ x ∈ Z, r₁ ≤ x := fun x hx ↦ F.min'_le x (hfin.mem_toFinset.mpr hx)
      have hr₁_Ioo : r₁ ∈ Ioo a b :=
        ⟨hr₁_Z.1.1.lt_of_ne' fun he ↦ ha.ne (he ▸ hr₁_Z.2),
          hr₁_Z.1.2.lt_of_ne fun he ↦ hb.ne (he ▸ hr₁_Z.2)⟩
      have hneg_left : ∀ x ∈ Ioo a r₁, h x < 0 := by
        intro x hx; by_contra! hge
        have hne : h x ≠ 0 := fun hz ↦
          (hx.2.trans_le (hr₁_min x ⟨⟨hx.1.le, hx.2.le.trans hr₁_Ioo.2.le⟩, hz⟩)).false
        obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hx.1.le
          (hcont.mono (Icc_subset_Icc_right (hx.2.le.trans hr₁_Ioo.2.le)))
          ⟨ha.le, (hge.lt_of_ne' hne).le⟩
        exact ((hz_mem.2.trans_lt hx.2).trans_le
          (hr₁_min z ⟨⟨hz_mem.1, (hz_mem.2.trans hx.2.le).trans hr₁_Ioo.2.le⟩, hz0⟩)).false
      obtain ⟨d₁, hd₁_ne, hhd₁⟩ := hderiv r₁ hr₁_Ioo hr₁_Z.2
      obtain ⟨c, hc_Ioo, hc_pos_on⟩ := exists_Ioc_pos_of_neg_left_hasDerivAt
        hr₁_Ioo.1 hr₁_Ioo.2 hr₁_Z.2 hneg_left hd₁_ne hhd₁
      obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc' hc_Ioo.2.le
        (hcont.mono (Icc_subset_Icc_left (hr₁_Ioo.1.trans hc_Ioo.1).le))
        ⟨hb.le, (hc_pos_on c ⟨hc_Ioo.1, le_rfl⟩).le⟩
      let Z₁ : Set ℝ := {x ∈ Z | r₁ < x}
      have hZ₁_fin : Z₁.Finite := hfin.subset fun _ hx ↦ hx.1
      have hZ₁_ne : Z₁.Nonempty :=
        ⟨z₀, ⟨⟨(hr₁_Ioo.1.trans hc_Ioo.1).le.trans hz₀_mem.1, hz₀_mem.2⟩, hz₀_eq⟩,
          hc_Ioo.1.trans_le hz₀_mem.1⟩
      let r₂ := hZ₁_fin.toFinset.min' (hZ₁_fin.toFinset_nonempty.mpr hZ₁_ne)
      have hr₂_Z₁ : r₂ ∈ Z₁ := hZ₁_fin.mem_toFinset.mp
        (hZ₁_fin.toFinset.min'_mem (hZ₁_fin.toFinset_nonempty.mpr hZ₁_ne))
      have hr₂_min : ∀ x ∈ Z₁, r₂ ≤ x :=
        fun x hx ↦ hZ₁_fin.toFinset.min'_le x (hZ₁_fin.mem_toFinset.mpr hx)
      have hr₁_lt_r₂ : r₁ < r₂ := hr₂_Z₁.2
      have hr₂_lt_b : r₂ < b := hr₂_Z₁.1.1.2.lt_of_ne fun he ↦ hb.ne (he ▸ hr₂_Z₁.1.2)
      have hr₂_Ioo : r₂ ∈ Ioo a b := ⟨hr₁_Ioo.1.trans hr₁_lt_r₂, hr₂_lt_b⟩
      have hpos_mid : ∀ x ∈ Ioo r₁ r₂, 0 < h x := by
        let c' := min c ((r₁ + r₂) / 2)
        have hc'_Ioo : c' ∈ Ioo r₁ r₂ :=
          ⟨lt_min hc_Ioo.1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
        have hc'_pos : 0 < h c' := hc_pos_on c' ⟨hc'_Ioo.1, min_le_left _ _⟩
        intro x hx; by_contra! hle
        have hne : h x ≠ 0 := fun hz ↦
          (hx.2.trans_le (hr₂_min x ⟨⟨⟨(hr₁_Ioo.1.trans hx.1).le,
            (hx.2.trans hr₂_lt_b).le⟩, hz⟩, hx.1⟩)).false
        have huIcc := uIcc_subset_Ioo_of_mem hx hc'_Ioo
        obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_uIcc
          (hcont.mono (huIcc.trans (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc hr₁_Ioo.1.le hr₂_lt_b.le))))
          ⟨min_le_of_left_le (hle.lt_of_ne hne).le, le_max_of_le_right hc'_pos.le⟩
        have hw_Ioo := huIcc hw_mem
        exact (hw_Ioo.2.trans_le (hr₂_min w ⟨⟨⟨(hr₁_Ioo.1.trans hw_Ioo.1).le,
          (hw_Ioo.2.trans hr₂_lt_b).le⟩, hw0⟩, hw_Ioo.1⟩)).false
      obtain ⟨d₂, hd₂_ne, hhd₂⟩ := hderiv r₂ hr₂_Ioo hr₂_Z₁.1.2
      obtain ⟨a', ha'_Ioo, ha'_pos_neg⟩ := exists_Ioc_pos_of_neg_left_hasDerivAt
        hr₁_lt_r₂ hr₂_lt_b (h := fun y ↦ -h y) (by simp [hr₂_Z₁.1.2])
        (fun x hx ↦ neg_lt_zero.mpr (hpos_mid x hx)) (neg_ne_zero.mpr hd₂_ne) hhd₂.neg
      have hneg_after : ∀ x ∈ Ioc r₂ a', h x < 0 := fun x hx ↦ neg_pos.mp (ha'_pos_neg x hx)
      let Z' : Set ℝ := {x ∈ Icc a' b | h x = 0}
      have ha_lt_a' : a < a' := hr₂_Ioo.1.trans ha'_Ioo.1
      have hZ'_fin : Z'.Finite :=
        hfin.subset fun x hx ↦ ⟨⟨ha_lt_a'.le.trans hx.1.1, hx.1.2⟩, hx.2⟩
      have hZ_decomp : Z = insert r₁ (insert r₂ Z') := by
        ext x; refine ⟨fun hx ↦ ?_, ?_⟩
        · rcases (hr₁_min x hx).eq_or_lt with rfl | hgt1
          · exact mem_insert _ _
          · rcases (hr₂_min x ⟨hx, hgt1⟩).eq_or_lt with rfl | hgt2
            · exact mem_insert_of_mem _ (mem_insert _ _)
            · refine mem_insert_of_mem _ (mem_insert_of_mem _ ⟨⟨?_, hx.1.2⟩, hx.2⟩)
              by_contra! hlt_a'; exact (hneg_after x ⟨hgt2, hlt_a'.le⟩).ne hx.2
        · rintro (rfl | rfl | hx)
          · exact hr₁_Z
          · exact hr₂_Z₁.1
          · exact ⟨⟨ha_lt_a'.le.trans hx.1.1, hx.1.2⟩, hx.2⟩
      have hr₂_notMem : r₂ ∉ Z' := fun hx ↦ (ha'_Ioo.1.trans_le hx.1.1).false
      have hr₁_notMem : r₁ ∉ insert r₂ Z' := by
        rintro (heq | hx)
        · exact hr₁_lt_r₂.ne heq
        · exact ((hr₁_lt_r₂.trans ha'_Ioo.1).trans_le hx.1.1).false
      have hcard_eq : n = Z'.ncard + 2 := by
        rw [← hcard, hZ_decomp, Set.ncard_insert_of_notMem hr₁_notMem (hZ'_fin.insert r₂),
          Set.ncard_insert_of_notMem hr₂_notMem hZ'_fin]
      rw [hcard_eq]
      exact (ih Z'.ncard (by omega) ha'_Ioo.2 (hcont.mono (Icc_subset_Icc_left ha_lt_a'.le))
        (hneg_after a' ⟨ha'_Ioo.1, le_rfl⟩) hb
        (fun x hx hx0 ↦ hderiv x ⟨ha_lt_a'.trans hx.1, hx.2⟩ hx0) hZ'_fin rfl).add even_two

/-- Generic finiteness and even multiplicity of positive coexistence equilibria: under the
strict boundary-threshold and at-most-two-boundary-roots hypotheses for both species, if every
positive equilibrium `u` is transversal (`F₁'(u 2) * F₂'(u 1) ≠ 1`), then the set of positive
equilibria is finite and has even cardinality. -/
theorem even_ncard_isPositiveEquilibrium_of_transversal
    {P : ChemostatParams} (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hstrict₁ : HasStrictBoundaryGrowthThreshold
      P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁)
    (hroots₁ : HasAtMostTwoBoundaryRoots
      P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo f₁)
    (hstrict₂ : HasStrictBoundaryGrowthThreshold
      P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂)
    (hroots₂ : HasAtMostTwoBoundaryRoots
      P.feedConc P.dilutionRate P.removalRateTwo P.removalRateOne f₂)
    (htrans : ∀ u, IsPositiveEquilibrium P f₁ f₂ u →
      deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) ≠ 1) :
    {u | IsPositiveEquilibrium P f₁ f₂ u}.Finite ∧
      Even {u | IsPositiveEquilibrium P f₁ f₂ u}.ncard := by
  obtain ⟨⟨x₂₁, x₂₂⟩, ⟨hx₂₁_pos, hx₂_lt, hx₂₂_lt, hS₁_eq, _, hout₁⟩, _⟩ :=
    existsUnique_ordered_boundaryRoots
      hP.feedConc_pos hP.dilutionRate_pos hP.removalRateOne_pos hP.removalRateTwo_pos
      hf₁ hstrict₁ hroots₁
  obtain ⟨⟨x₁₁, x₁₂⟩, ⟨hx₁₁_pos, hx₁_lt, hx₁₂_lt, hS₂_eq, _, hout₂⟩, _⟩ :=
    existsUnique_ordered_boundaryRoots
      hP.feedConc_pos hP.dilutionRate_pos hP.removalRateTwo_pos hP.removalRateOne_pos
      hf₂ hstrict₂ hroots₂
  dsimp only at hx₂₁_pos hx₂_lt hx₂₂_lt hS₁_eq hout₁ hx₁₁_pos hx₁_lt hx₁₂_lt hS₂_eq hout₂
  have hx₂₁_root := ((Set.ext_iff.mp hS₁_eq x₂₁).mpr (mem_insert x₂₁ {x₂₂})).2
  have hx₂₂_root := ((Set.ext_iff.mp hS₁_eq x₂₂).mpr (mem_insert_of_mem x₂₁ rfl)).2
  have hx₁₁_root := ((Set.ext_iff.mp hS₂_eq x₁₁).mpr (mem_insert x₁₁ {x₁₂})).2
  have hx₁₂_root := ((Set.ext_iff.mp hS₂_eq x₁₂).mpr (mem_insert_of_mem x₁₁ rfl)).2
  obtain ⟨_, ⟨hF₁_left, hF₁_right⟩, _, _, _, _, hF₁_deriv⟩ :=
    isoclineFnOne_properties_on_Icc hP hf₁ hstrict₁ hroots₁ hx₂_lt
      ⟨hx₂₁_pos.le, (hx₂_lt.trans hx₂₂_lt).le⟩ hx₂₁_root
      ⟨(hx₂₁_pos.trans hx₂_lt).le, hx₂₂_lt.le⟩ hx₂₂_root
  obtain ⟨hF₂_cd, ⟨hF₂_left, hF₂_right⟩, hF₂_spec, hF₂_int, hF₂_M, _, _⟩ :=
    isoclineFnTwo_properties_on_Icc hP hf₂ hstrict₂ hroots₂ hx₁_lt
      ⟨hx₁₁_pos.le, (hx₁_lt.trans hx₁₂_lt).le⟩ hx₁₁_root
      ⟨(hx₁₁_pos.trans hx₁_lt).le, hx₁₂_lt.le⟩ hx₁₂_root
  let h : ℝ → ℝ := fun x₁ ↦
    f₁ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁), isoclineFnTwo P f₂ x₁) -
      P.removalRateOne
  have hsub_nonneg : ∀ x₁ ∈ Icc x₁₁ x₁₂,
      0 ≤ equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁) := by
    intro x₁ hx₁; have hM := (hF₂_M x₁ hx₁).1.2.2; rw [equilibriumSubstrate_def]; linarith
  have hh_cont : ContinuousOn h (Icc x₁₁ x₁₂) := by
    have hF₂_cont := hF₂_cd.continuousOn
    have hpair_cont : ContinuousOn
        (fun x₁ ↦ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁), isoclineFnTwo P f₂ x₁))
        (Icc x₁₁ x₁₂) := by
      refine ContinuousOn.prodMk ?_ hF₂_cont
      simp_rw [equilibriumSubstrate_def]
      exact (continuousOn_const.sub (continuousOn_id.const_mul _)).sub (hF₂_cont.const_mul _)
    exact (hf₁.continuousOn.comp hpair_cont
      fun x₁ hx₁ ↦ ⟨hsub_nonneg x₁ hx₁, (hF₂_spec x₁ hx₁).1.1⟩).sub continuousOn_const
  have hh_left : h x₁₁ < 0 := by
    have hs1 := hsub_nonneg x₁₁ ⟨le_rfl, hx₁_lt.le⟩
    dsimp [h]; rw [hF₂_left] at hs1 ⊢; rw [hf₁.zero_right hs1, zero_sub]
    exact neg_lt_zero.mpr hP.removalRateOne_pos
  have hh_right : h x₁₂ < 0 := by
    have hs2 := hsub_nonneg x₁₂ ⟨hx₁_lt.le, le_rfl⟩
    dsimp [h]; rw [hF₂_right] at hs2 ⊢; rw [hf₁.zero_right hs2, zero_sub]
    exact neg_lt_zero.mpr hP.removalRateOne_pos
  have hmk_posEq : ∀ x₁ ∈ Ioo x₁₁ x₁₂, h x₁ = 0 →
      IsPositiveEquilibrium P f₁ f₂
        (chemostatVec (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁))
          x₁ (isoclineFnTwo P f₂ x₁)) := by
    intro x₁ hx₁ hx0
    let x₂ := isoclineFnTwo P f₂ x₁; let s := equilibriumSubstrate P x₁ x₂
    have hint := hF₂_int x₁ hx₁; rw [interior_chemostatSimplexM hP] at hint
    rcases hint with ⟨hx₁_pos, hx₂_pos, hsum_lt⟩
    have hs_pos : 0 < s := by dsimp [s]; rw [equilibriumSubstrate_def]; linarith
    have hf₁_eq : f₁ (s, x₂) = P.removalRateOne := sub_eq_zero.mp hx0
    have hf₂_eq : f₂ (s, x₁) = P.removalRateTwo := (hF₂_spec x₁ (Ioo_subset_Icc_self hx₁)).2
    dsimp only [s, x₂] at hf₁_eq hf₂_eq
    rw [isPositiveEquilibrium_iff, chemostatField_def]
    simp only [chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two,
      hf₁_eq, hf₂_eq, ← chemostatVec_zero, chemostatVec_ext_iff]
    refine ⟨hs_pos, hx₁_pos, hx₂_pos, ?_, by ring, by ring⟩
    have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
    rw [equilibriumSubstrate_def]; field_simp; ring
  have hh_deriv : ∀ x₁ ∈ Ioo x₁₁ x₁₂, h x₁ = 0 → ∃ d ≠ 0, HasDerivAt h d x₁ := by
    intro x₁ hx₁ hx0
    let x₂ := isoclineFnTwo P f₂ x₁; let s := equilibriumSubstrate P x₁ x₂
    let u := chemostatVec s x₁ x₂
    have hu : IsPositiveEquilibrium P f₁ f₂ u := hmk_posEq x₁ hx₁ hx0
    obtain ⟨hs_pos, hx₁_pos, hx₂_pos, _, _, _⟩ := isPositiveEquilibrium_eqs hP hu
    obtain ⟨hu2_Ioo, hlt1, _, hu1_Ioo, hlt2, _⟩ :=
      hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium hP hf₁ hf₂ hu
    have hx₁_eq_F₁ : x₁ = isoclineFnOne P f₁ x₂ :=
      ((isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu).2.2.1
    have hu2_Icc : x₂ ∈ Icc x₂₁ x₂₂ := by
      by_contra hnot; exact (hlt1.trans (hout₁ x₂ (Ioo_subset_Icc_self hu2_Ioo) hnot)).false
    have hu2_Ioo_roots : x₂ ∈ Ioo x₂₁ x₂₂ :=
      ⟨hu2_Icc.1.lt_of_ne' fun he ↦ hx₁_pos.ne' (hx₁_eq_F₁.trans (he ▸ hF₁_left)),
        hu2_Icc.2.lt_of_ne fun he ↦ hx₁_pos.ne' (hx₁_eq_F₁.trans (he ▸ hF₁_right))⟩
    have hdF₁ : deriv (isoclineFnOne P f₁) x₂ =
        (-P.removalRateTwo * growthPartialS f₁ s x₂ +
          P.dilutionRate * growthPartialPartner f₁ s x₂) /
          (P.removalRateOne * growthPartialS f₁ s x₂) := by
      have hd := hF₁_deriv x₂ hu2_Ioo_roots; dsimp at hd; rwa [← hx₁_eq_F₁] at hd
    have hdF₂ : HasDerivAt (isoclineFnTwo P f₂) (deriv (isoclineFnTwo P f₂) x₁) x₁ :=
      (hasDerivAt_isoclineFnTwo hP hf₂ hu1_Ioo hlt2).2.2.2.deriv ▸
        (hasDerivAt_isoclineFnTwo hP hf₂ hu1_Ioo hlt2).2.2.2
    have hsub_hd : HasDerivAt (fun y ↦ equilibriumSubstrate P y (isoclineFnTwo P f₂ y))
        (-(P.removalRateOne / P.dilutionRate) -
          (P.removalRateTwo / P.dilutionRate) * deriv (isoclineFnTwo P f₂) x₁) x₁ := by
      simp_rw [equilibriumSubstrate_def]
      refine (((hasDerivAt_const x₁ P.feedConc).sub
        ((hasDerivAt_id x₁).const_mul (P.removalRateOne / P.dilutionRate))).sub
        (hdF₂.const_mul (P.removalRateTwo / P.dilutionRate))).congr_deriv ?_
      ring
    let E := growthPartialS f₁ s x₂; let G := growthPartialPartner f₁ s x₂
    have hE_pos : 0 < E := hf₁.growthPartialS_pos hs_pos.le hx₂_pos
    have hcomp_hd : HasDerivAt h
        (E * (-(P.removalRateOne / P.dilutionRate) -
            (P.removalRateTwo / P.dilutionRate) * deriv (isoclineFnTwo P f₂) x₁) +
          G * deriv (isoclineFnTwo P f₂) x₁) x₁ := by
      refine (((hasFDerivAt_of_contDiffAt (hf₁.contDiffAt hs_pos.le hx₂_pos.le)).comp_hasDerivAt
        x₁ (hsub_hd.prodMk hdF₂)).sub (hasDerivAt_const x₁ P.removalRateOne)).congr_deriv ?_
      simp [u, E, G]
    have hval_eq : E * (-(P.removalRateOne / P.dilutionRate) -
          (P.removalRateTwo / P.dilutionRate) * deriv (isoclineFnTwo P f₂) x₁) +
        G * deriv (isoclineFnTwo P f₂) x₁ =
        (P.removalRateOne * E / P.dilutionRate) *
          (deriv (isoclineFnOne P f₁) x₂ * deriv (isoclineFnTwo P f₂) x₁ - 1) := by
      rw [hdF₁]
      have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
      have hr1 : P.removalRateOne ≠ 0 := hP.removalRateOne_pos.ne'
      have hE : growthPartialS f₁ s x₂ ≠ 0 := hE_pos.ne'
      dsimp [E, G]; field_simp; ring
    have hne : (P.removalRateOne * E / P.dilutionRate) *
        (deriv (isoclineFnOne P f₁) x₂ * deriv (isoclineFnTwo P f₂) x₁ - 1) ≠ 0 :=
      mul_ne_zero (div_pos (mul_pos hP.removalRateOne_pos hE_pos) hP.dilutionRate_pos).ne'
        (sub_ne_zero.mpr (htrans u hu))
    exact ⟨_, hval_eq ▸ hne, hval_eq ▸ hcomp_hd⟩
  let Z : Set ℝ := {x₁ ∈ Icc x₁₁ x₁₂ | h x₁ = 0}
  have hZ_fin : Z.Finite := finite_simple_zeros_on_Icc hh_cont hh_left hh_right hh_deriv
  have hZ_even : Even Z.ncard :=
    even_ncard_simple_zeros_aux Z.ncard hx₁_lt hh_cont hh_left hh_right hh_deriv hZ_fin rfl
  let EqSet : Set (EuclideanSpace ℝ (Fin 3)) := {u | IsPositiveEquilibrium P f₁ f₂ u}
  have hbij : Set.BijOn (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) EqSet Z := by
    refine ⟨fun u hu ↦ ?_, fun u hu v hv heq ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
    · obtain ⟨_, _, _, hu1_Ioo, hlt2, _⟩ :=
        hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium hP hf₁ hf₂ hu
      have hu1_Icc : u 1 ∈ Icc x₁₁ x₁₂ := by
        by_contra hnot; exact (hlt2.trans (hout₂ (u 1) (Ioo_subset_Icc_self hu1_Ioo) hnot)).false
      obtain ⟨_, _, _, hf1_eq, _, _⟩ := isPositiveEquilibrium_eqs hP hu
      obtain ⟨_, _, _, hx2, hs⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu
      refine ⟨hu1_Icc, ?_⟩; dsimp [h]; rw [← hx2, ← hs, hf1_eq, sub_self]
    · dsimp only at heq
      obtain ⟨_, _, _, hu2, hu0⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu
      obtain ⟨_, _, _, hv2, hv0⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ v).mp hv
      have h2 : u 2 = v 2 := by rw [hu2, heq, ← hv2]
      have h0 : u 0 = v 0 := by rw [hu0, heq, h2, ← hv0]
      rw [← chemostatVec_eta u, ← chemostatVec_eta v, h0, heq, h2]
    · have hx₁_Ioo : x₁ ∈ Ioo x₁₁ x₁₂ :=
        ⟨hx₁.1.1.lt_of_ne' fun he ↦ hh_left.ne (he ▸ hx₁.2),
          hx₁.1.2.lt_of_ne fun he ↦ hh_right.ne (he ▸ hx₁.2)⟩
      exact ⟨chemostatVec (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁))
        x₁ (isoclineFnTwo P f₂ x₁), hmk_posEq x₁ hx₁_Ioo hx₁.2, rfl⟩
  exact ⟨hZ_fin.of_injOn hbij.mapsTo hbij.injOn, hbij.ncard_eq ▸ hZ_even⟩

end Papers.arxiv_2603_11002
