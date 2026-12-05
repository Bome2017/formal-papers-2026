module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22456.Heuristics
import Papers.arxiv_2603_22456.TwoSAT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossing-Reduction Bounds, Sequence Reversal/Midpoint Concatenation, and Distance Stability

Formalizes the convex-position Hanke–Ottmann–Schuierer (1996) crossing-reduction bound
(`main.tex:396, 404`), parallel-flip sequence reversal and midpoint concatenation
(`main.tex:404-408`), and the single-flip Lipschitz-1 distance bound together with a concrete
5-point pentagon `Δd = 0` witness (`main.tex:448`).

## Main definitions

* `Papers.arxiv_2603_22456.ParallelFlipSeq`, `Papers.arxiv_2603_22456.ParallelFlipSeq.reverse`,
  `Papers.arxiv_2603_22456.ParallelFlipSeq.concat`,
  `Papers.arxiv_2603_22456.ParallelFlipSeq.midpointCombine`.
* `Papers.arxiv_2603_22456.pentPts`, `Papers.arxiv_2603_22456.pentTriFan`.

## Main results

* `Papers.arxiv_2603_22456.exists_crossing_decreasing_flip_convex`,
  `Papers.arxiv_2603_22456.pflipDist_le_crossingCount_convex`.
* `Papers.arxiv_2603_22456.ParallelFlipSeq.reach`,
  `Papers.arxiv_2603_22456.ParallelFlipSeq.exists_best_midpoint`.
* `Papers.arxiv_2603_22456.parallelFlipStep_pflipDist_lipschitz`,
  `Papers.arxiv_2603_22456.singleFlip_pflipDist_lipschitz`,
  `Papers.arxiv_2603_22456.singleFlip_pflipDist_eq_pentagon_witness`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set

/-! ### Section 6.3: Hanke–Ottmann–Schuierer (1996) Crossing Decrease on Convex Position -/

/-- Helper: on a point set in convex position, two segments `s(x, y)` and `s(u, v)` with endpoints
in `P` cross iff `u` and `v` lie on strictly opposite sides of the directed line `x → y`. -/
private theorem segCross_iff_orient_mul_neg_of_convex {P : Finset Point2D}
    (hP : InGeneralPosition P) (hconv : EuclideanGeometry.IsInConvexPosition P)
    {x y u v : P} :
    SegCross x.1 y.1 u.1 v.1 ↔ orient2d x.1 y.1 u.1 * orient2d x.1 y.1 v.1 < 0 := by
  rw [segCross_iff]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  have hxy : x ≠ y := fun h ↦ by subst h; simp at h1
  have hxu : x ≠ u := fun h ↦ by subst h; simp at h1
  have hxv : x ≠ v := fun h ↦ by subst h; simp at h1
  have hyu : y ≠ u := fun h ↦ by subst h; simp at h1
  have hyv : y ≠ v := fun h ↦ by subst h; simp at h1
  have huv : u ≠ v := fun h ↦ by subst h; nlinarith [sq_nonneg (orient2d x.1 y.1 u.1)]
  have hne_x : orient2d u.1 v.1 x.1 ≠ 0 :=
    (inGeneralPosition_iff_orient2d.mp hP) u.1 u.2 v.1 v.2 x.1 x.2
      (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr hxu.symm)
      (Subtype.coe_ne_coe.mpr hxv.symm)
  have hne_y : orient2d u.1 v.1 y.1 ≠ 0 :=
    (inGeneralPosition_iff_orient2d.mp hP) u.1 u.2 v.1 v.2 y.1 y.2
      (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr hyu.symm)
      (Subtype.coe_ne_coe.mpr hyv.symm)
  by_contra hge
  push Not at hge
  have hpos_prod : 0 < orient2d u.1 v.1 x.1 * orient2d u.1 v.1 y.1 :=
    lt_of_le_of_ne hge (mul_ne_zero hne_x hne_y).symm
  -- Helper: if `o(u, v, x) > 0, o(u, v, y) > 0, o(x, y, u) > 0, o(x, y, v) < 0` then
  -- `x ∈ convexHull ℝ {u, v, y}`, contradicting `IsInConvexPosition P`.
  have hcontra : ∀ (a b p q : P),
      0 < orient2d a.1 b.1 p.1 → 0 < orient2d a.1 b.1 q.1 →
      0 < orient2d p.1 q.1 a.1 → orient2d p.1 q.1 b.1 < 0 → False := by
    intro a b p q h1' h2' h3' h4'
    have hdet : orient2d a.1 b.1 q.1 > 0 := h2'
    have hmem : p.1 ∈ convexHull ℝ ({a.1, b.1, q.1} : Set Point2D) := by
      rw [mem_convexHull_triple_iff hdet.ne']
      refine ⟨div_nonneg ?_ hdet.le, div_nonneg ?_ hdet.le, div_nonneg h1'.le hdet.le⟩
      · have : orient2d p.1 b.1 q.1 = -orient2d p.1 q.1 b.1 := orient2d_swap_right _ _ _
        linarith
      · have : orient2d a.1 p.1 q.1 = orient2d p.1 q.1 a.1 := orient2d_cyclic _ _ _
        linarith
    have hsub : ({a.1, b.1, q.1} : Set Point2D) ⊆ (P : Set Point2D) \ {p.1} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      refine ⟨?_, ?_⟩
      · rcases hw with rfl | rfl | rfl <;> exact Subtype.prop _
      · rcases hw with rfl | rfl | rfl
        · intro heq; rw [heq] at h1'; simp at h1'
        · intro heq; rw [heq] at h1'; simp at h1'
        · intro heq; rw [heq] at h3'; simp at h3'
    exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv p.1 p.2)
      (convexHull_mono hsub hmem)
  rcases lt_or_gt_of_ne hne_x with hxneg | hxpos
  · have hyneg : orient2d u.1 v.1 y.1 < 0 := by nlinarith
    have h1' : 0 < orient2d v.1 u.1 x.1 := by rw [orient2d_swap_left]; linarith
    have h2' : 0 < orient2d v.1 u.1 y.1 := by rw [orient2d_swap_left]; linarith
    have hu_ne : orient2d x.1 y.1 u.1 ≠ 0 := fun h ↦ by simp [h] at h1
    rcases lt_or_gt_of_ne hu_ne with hu | hu
    · have hv : 0 < orient2d x.1 y.1 v.1 := by nlinarith
      exact hcontra v u x y h1' h2' hv hu
    · have hv : orient2d x.1 y.1 v.1 < 0 := by nlinarith
      have h3' : 0 < orient2d y.1 x.1 v.1 := by rw [orient2d_swap_left]; linarith
      have h4' : orient2d y.1 x.1 u.1 < 0 := by rw [orient2d_swap_left]; linarith
      exact hcontra v u y x h2' h1' h3' h4'
  · have hypos : 0 < orient2d u.1 v.1 y.1 := by nlinarith
    have hu_ne : orient2d x.1 y.1 u.1 ≠ 0 := fun h ↦ by simp [h] at h1
    rcases lt_or_gt_of_ne hu_ne with hu | hu
    · have hv : 0 < orient2d x.1 y.1 v.1 := by nlinarith
      have h3' : 0 < orient2d y.1 x.1 u.1 := by rw [orient2d_swap_left]; linarith
      have h4' : orient2d y.1 x.1 v.1 < 0 := by rw [orient2d_swap_left]; linarith
      exact hcontra u v y x hypos hxpos h3' h4'
    · have hv : orient2d x.1 y.1 v.1 < 0 := by nlinarith
      exact hcontra u v x y hxpos hypos hu hv

/-- Helper: if an edge `e₁ = s(u, z)` starts at vertex `u` of a CCW convex empty quad `(u, v, w, r)`
and crosses the opposite boundary edge `s(v, w)`, then every edge `h` not crossing `e₁` that
crosses diagonal `s(u, w)` must also cross `s(v, w)`. -/
private theorem cross_side_of_endpoint_ray_convex {P : Finset Point2D}
    (hP : InGeneralPosition P) (hconv : EuclideanGeometry.IsInConvexPosition P)
    {u v w z x y : P} (hcr_ray : SegCross u.1 z.1 v.1 w.1)
    (hcr_uw : SegCross x.1 y.1 u.1 w.1) (hnc : ¬ SegCross x.1 y.1 u.1 z.1) :
    SegCross x.1 y.1 v.1 w.1 := by
  rw [segCross_iff_orient_mul_neg_of_convex hP hconv] at hcr_uw hnc ⊢
  push Not at hnc
  -- The crossing point `p ∈ openSegment ℝ u z ∩ openSegment ℝ v w` lies on both segments.
  obtain ⟨p, hp_uz, hp_vw⟩ := hcr_ray.openSegment_inter_nonempty
  rw [openSegment_eq_image] at hp_uz hp_vw
  rcases hp_uz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hp_vw with ⟨t, ⟨ht0, ht1⟩, hp_eq⟩
  dsimp only at hp_eq
  have hor_uz : orient2d x.1 y.1 ((1 - s) • u.1 + s • z.1) =
      (1 - s) * orient2d x.1 y.1 u.1 + s * orient2d x.1 y.1 z.1 :=
    orient2d_affine_right x.1 y.1 u.1 z.1 (1 - s) s (by ring)
  have hor_vw : orient2d x.1 y.1 ((1 - t) • v.1 + t • w.1) =
      (1 - t) * orient2d x.1 y.1 v.1 + t * orient2d x.1 y.1 w.1 :=
    orient2d_affine_right x.1 y.1 v.1 w.1 (1 - t) t (by ring)
  have hcomb : (1 - s) * orient2d x.1 y.1 u.1 + s * orient2d x.1 y.1 z.1 =
      (1 - t) * orient2d x.1 y.1 v.1 + t * orient2d x.1 y.1 w.1 := by
    rw [← hor_uz, ← hor_vw, ← hp_eq]
  have hu_ne : orient2d x.1 y.1 u.1 ≠ 0 := fun h ↦ by simp [h] at hcr_uw
  rcases lt_or_gt_of_ne hu_ne with hu | hu
  · have hw : 0 < orient2d x.1 y.1 w.1 := by nlinarith
    have hz : orient2d x.1 y.1 z.1 ≤ 0 := by nlinarith
    have hval : (1 - s) * orient2d x.1 y.1 u.1 + s * orient2d x.1 y.1 z.1 < 0 := by nlinarith
    have hv : orient2d x.1 y.1 v.1 < 0 := by nlinarith
    nlinarith
  · have hw : orient2d x.1 y.1 w.1 < 0 := by nlinarith
    have hz : 0 ≤ orient2d x.1 y.1 z.1 := by nlinarith
    have hval : 0 < (1 - s) * orient2d x.1 y.1 u.1 + s * orient2d x.1 y.1 z.1 := by nlinarith
    have hv : 0 < orient2d x.1 y.1 v.1 := by nlinarith
    nlinarith

/-- Helper: an `H`-type edge (crossing `bc` and `da`) and a `V`-type edge (crossing `ab` and `cd`)
of a CCW convex quadrilateral `(a, b, c, d)` must cross each other. -/
private theorem cross_H_V_convex {P : Finset Point2D}
    (hP : InGeneralPosition P) (hconv : EuclideanGeometry.IsInConvexPosition P)
    {a b c d x₁ y₁ x₂ y₂ : P}
    (h1_ab : SegCross x₁.1 y₁.1 a.1 b.1) (h1_cd : SegCross x₁.1 y₁.1 c.1 d.1)
    (h2_bc : SegCross x₂.1 y₂.1 b.1 c.1) (h2_da : SegCross x₂.1 y₂.1 d.1 a.1)
    (h2_ac : SegCross x₂.1 y₂.1 a.1 c.1) :
    SegCross x₁.1 y₁.1 x₂.1 y₂.1 := by
  by_contra hnc
  have hnc' : ¬ SegCross x₂.1 y₂.1 x₁.1 y₁.1 := fun h ↦ hnc (segCross_symm h)
  obtain ⟨p, hp1, hp_ab⟩ := h1_ab.openSegment_inter_nonempty
  obtain ⟨q, hq1, hq_cd⟩ := h1_cd.openSegment_inter_nonempty
  rw [segCross_iff_orient_mul_neg_of_convex hP hconv] at h2_bc h2_da h2_ac hnc'
  push Not at hnc'
  rw [openSegment_eq_image] at hp1 hp_ab hq1 hq_cd
  rcases hp1 with ⟨s₁, ⟨hs10, hs11⟩, rfl⟩
  rcases hp_ab with ⟨t₁, ⟨ht10, ht11⟩, hp_eq⟩
  rcases hq1 with ⟨s₂, ⟨hs20, hs21⟩, rfl⟩
  rcases hq_cd with ⟨t₂, ⟨ht20, ht21⟩, hq_eq⟩
  dsimp only at hp_eq hq_eq
  have hp_val : (1 - s₁) * orient2d x₂.1 y₂.1 x₁.1 + s₁ * orient2d x₂.1 y₂.1 y₁.1 =
      (1 - t₁) * orient2d x₂.1 y₂.1 a.1 + t₁ * orient2d x₂.1 y₂.1 b.1 := by
    rw [← orient2d_affine_right _ _ _ _ (1 - s₁) s₁ (by ring),
      ← orient2d_affine_right _ _ _ _ (1 - t₁) t₁ (by ring), ← hp_eq]
  have hq_val : (1 - s₂) * orient2d x₂.1 y₂.1 x₁.1 + s₂ * orient2d x₂.1 y₂.1 y₁.1 =
      (1 - t₂) * orient2d x₂.1 y₂.1 c.1 + t₂ * orient2d x₂.1 y₂.1 d.1 := by
    rw [← orient2d_affine_right _ _ _ _ (1 - s₂) s₂ (by ring),
      ← orient2d_affine_right _ _ _ _ (1 - t₂) t₂ (by ring), ← hq_eq]
  have hbot : ∀ (u v : ℝ), 0 ≤ u * v →
      ∀ s : ℝ, 0 < s → s < 1 → (1 - s) * u + s * v < 0 →
      ∀ r : ℝ, 0 < r → r < 1 → 0 < (1 - r) * u + r * v → False := by
    intro u v huv s hs0 hs1 hneg r hr0 hr1 hpos
    rcases le_or_gt 0 u with hu | hu
    · rcases le_or_gt 0 v with hv | hv
      · linarith [mul_nonneg (sub_pos.mpr hs1).le hu, mul_nonneg hs0.le hv]
      · rcases eq_or_lt_of_le hu with rfl | hu'
        · linarith [mul_nonpos_of_nonneg_of_nonpos hr0.le hv.le]
        · linarith [mul_neg_of_pos_of_neg hu' hv]
    · rcases le_or_gt v 0 with hv | hv
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hr1).le hu.le,
          mul_nonpos_of_nonneg_of_nonpos hr0.le hv]
      · linarith [mul_neg_of_neg_of_pos hu hv]
  -- `h2` has `a, b` on one strict side and `c, d` on the opposite strict side.
  have ha_ne : orient2d x₂.1 y₂.1 a.1 ≠ 0 := fun h ↦ by simp [h] at h2_ac
  rcases lt_or_gt_of_ne ha_ne with ha | ha
  · have hc : 0 < orient2d x₂.1 y₂.1 c.1 := by nlinarith
    have hd : 0 < orient2d x₂.1 y₂.1 d.1 := by nlinarith
    have hb : orient2d x₂.1 y₂.1 b.1 < 0 := by nlinarith
    have hp_neg : (1 - s₁) * orient2d x₂.1 y₂.1 x₁.1 + s₁ * orient2d x₂.1 y₂.1 y₁.1 < 0 := by
      rw [hp_val]; linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht11) ha,
        mul_neg_of_pos_of_neg ht10 hb]
    have hq_pos : 0 < (1 - s₂) * orient2d x₂.1 y₂.1 x₁.1 + s₂ * orient2d x₂.1 y₂.1 y₁.1 := by
      rw [hq_val]; linarith [mul_pos (sub_pos.mpr ht21) hc, mul_pos ht20 hd]
    exact hbot _ _ hnc' s₁ hs10 hs11 hp_neg s₂ hs20 hs21 hq_pos
  · have hc : orient2d x₂.1 y₂.1 c.1 < 0 := by nlinarith
    have hd : orient2d x₂.1 y₂.1 d.1 < 0 := by nlinarith
    have hb : 0 < orient2d x₂.1 y₂.1 b.1 := by nlinarith
    have hp_pos : 0 < (1 - s₁) * orient2d x₂.1 y₂.1 x₁.1 + s₁ * orient2d x₂.1 y₂.1 y₁.1 := by
      rw [hp_val]; linarith [mul_pos (sub_pos.mpr ht11) ha, mul_pos ht10 hb]
    have hq_neg : (1 - s₂) * orient2d x₂.1 y₂.1 x₁.1 + s₂ * orient2d x₂.1 y₂.1 y₁.1 < 0 := by
      rw [hq_val]; linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht21) hc,
        mul_neg_of_pos_of_neg ht20 hd]
    exact hbot _ _ hnc' s₂ hs20 hs21 hq_neg s₁ hs10 hs11 hp_pos

/-- Core local crossing inequality on a convex empty quadrilateral `(a, b, c, d)` in a convex-
position point set: if `c(ac) > 0`, `c(ab) < c(ac)`, `c(bc) < c(ac)`, `c(cd) ≤ c(ac)`, and
`c(da) ≤ c(ac)`, then flipping `s(a, c) → s(b, d)` strictly reduces crossings with `T₂`
(`c(bd) < c(ac)`). -/
private theorem local_crossing_decrease_convex {P : Finset Point2D}
    (hP : InGeneralPosition P) (hconv : EuclideanGeometry.IsInConvexPosition P)
    (T₂ : Triangulation P) {a b c d : P}
    (o1 : 0 < orient2d a.1 b.1 c.1) (o2 : 0 < orient2d b.1 c.1 d.1)
    (o3 : 0 < orient2d c.1 d.1 a.1) (o4 : 0 < orient2d d.1 a.1 b.1)
    (hpos : 0 < edgeCrossings s(a, c) T₂)
    (hab : edgeCrossings s(a, b) T₂ < edgeCrossings s(a, c) T₂)
    (hbc : edgeCrossings s(b, c) T₂ < edgeCrossings s(a, c) T₂)
    (hcd : edgeCrossings s(c, d) T₂ ≤ edgeCrossings s(a, c) T₂)
    (hda : edgeCrossings s(d, a) T₂ ≤ edgeCrossings s(a, c) T₂) :
    edgeCrossings s(b, d) T₂ < edgeCrossings s(a, c) T₂ := by
  classical
  have hCF := (isCrossingFree_iff_not_edgeCross hP).mp T₂.crossingFree
  have hac_ne : a ≠ c := fun h ↦ by subst h; simp at o1
  have hbd_ne : b ≠ d := fun h ↦ by subst h; simp at o2
  have hab_ne : a ≠ b := fun h ↦ by subst h; simp at o1
  have hbc_ne : b ≠ c := fun h ↦ by subst h; simp at o1
  have hcd_ne : c ≠ d := fun h ↦ by subst h; simp at o2
  have hda_ne : d ≠ a := fun h ↦ by subst h; simp at o4
  have hac_not : s(a, c) ∉ T₂.edgeFinset := fun h ↦ by
    have := edgeCrossings_eq_zero_of_mem hP h; omega
  -- First, if `s(b, d) ∈ T₂`, then `edgeCrossings s(b, d) T₂ = 0 < edgeCrossings s(a, c) T₂`.
  by_cases hbd_mem : s(b, d) ∈ T₂.edgeFinset
  · rw [edgeCrossings_eq_zero_of_mem hP hbd_mem]; exact hpos
  -- Helper: no edge of `T₂` can start at `a` or `c` and cross a boundary edge opposite to it,
  -- because that would force `c(side) ≥ c(ac) + 1 > c(ac)`.
  have hno_ray_ac : ∀ (u v w : P),
      (u = a ∨ u = c) → (w = a ∨ w = c) → u ≠ w →
      edgeCrossings s(v, w) T₂ ≤ edgeCrossings s(a, c) T₂ →
      ∀ z : P, s(u, z) ∈ T₂.edgeFinset → ¬ SegCross u.1 z.1 v.1 w.1 := by
    intro u v w hu hw huw hside z huz hcr
    have hsuw : s(u, w) = s(a, c) := by
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl huw
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huw
    have hsub : (T₂.edgeFinset.filter fun f ↦ PEdgeCross s(a, c) f) ⊂
        (T₂.edgeFinset.filter fun f ↦ PEdgeCross s(v, w) f) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun f hf ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hfT, hcr_ac⟩ := Finset.mem_filter.mp hf
        rw [Finset.mem_filter]
        refine ⟨hfT, ?_⟩
        induction f using Sym2.ind with | _ x y =>
        rw [← hsuw] at hcr_ac
        have hnc : ¬ SegCross x.1 y.1 u.1 z.1 := fun h ↦
          hCF s(x, y) (T₂.mem_edgeFinset.mp hfT) s(u, z) (T₂.mem_edgeFinset.mp huz)
            (pEdgeCross_mk_iff.mpr h)
        exact pEdgeCross_symm (pEdgeCross_mk_iff.mpr
          (cross_side_of_endpoint_ray_convex hP hconv hcr
            (pEdgeCross_mk_iff.mp (pEdgeCross_symm hcr_ac)) hnc))
      · have hmem_vw : s(u, z) ∈ T₂.edgeFinset.filter fun f ↦ PEdgeCross s(v, w) f :=
          Finset.mem_filter.mpr ⟨huz, pEdgeCross_symm (pEdgeCross_mk_iff.mpr hcr)⟩
        rw [← heq, Finset.mem_filter] at hmem_vw
        have hcr_ac := hmem_vw.2
        rw [← hsuw, pEdgeCross_mk_iff, segCross_iff] at hcr_ac
        simp at hcr_ac
    have hlt := Finset.card_lt_card hsub
    rw [edgeCrossings_eq_card_filter, edgeCrossings_eq_card_filter] at hside
    omega
  -- Symmetrically, if any edge of `T₂` starts at `b` or `d` and crosses an opposite boundary edge,
  -- then `edgeCrossings s(b, d) T₂ < edgeCrossings s(side) T₂ ≤ edgeCrossings s(a, c) T₂`.
  have hkill_ray_bd : ∀ (u v w : P),
      (u = b ∨ u = d) → (w = b ∨ w = d) → u ≠ w →
      edgeCrossings s(v, w) T₂ ≤ edgeCrossings s(a, c) T₂ →
      (∃ z : P, s(u, z) ∈ T₂.edgeFinset ∧ SegCross u.1 z.1 v.1 w.1) →
      edgeCrossings s(b, d) T₂ < edgeCrossings s(a, c) T₂ := by
    intro u v w hu hw huw hside ⟨z, huz, hcr⟩
    have hsuw : s(u, w) = s(b, d) := by
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl huw
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huw
    have hsub : (T₂.edgeFinset.filter fun f ↦ PEdgeCross s(b, d) f) ⊂
        (T₂.edgeFinset.filter fun f ↦ PEdgeCross s(v, w) f) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun f hf ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hfT, hcr_bd⟩ := Finset.mem_filter.mp hf
        rw [Finset.mem_filter]
        refine ⟨hfT, ?_⟩
        induction f using Sym2.ind with | _ x y =>
        rw [← hsuw] at hcr_bd
        have hnc : ¬ SegCross x.1 y.1 u.1 z.1 := fun h ↦
          hCF s(x, y) (T₂.mem_edgeFinset.mp hfT) s(u, z) (T₂.mem_edgeFinset.mp huz)
            (pEdgeCross_mk_iff.mpr h)
        exact pEdgeCross_symm (pEdgeCross_mk_iff.mpr
          (cross_side_of_endpoint_ray_convex hP hconv hcr
            (pEdgeCross_mk_iff.mp (pEdgeCross_symm hcr_bd)) hnc))
      · have hmem_vw : s(u, z) ∈ T₂.edgeFinset.filter fun f ↦ PEdgeCross s(v, w) f :=
          Finset.mem_filter.mpr ⟨huz, pEdgeCross_symm (pEdgeCross_mk_iff.mpr hcr)⟩
        rw [← heq, Finset.mem_filter] at hmem_vw
        have hcr_bd := hmem_vw.2
        rw [← hsuw, pEdgeCross_mk_iff, segCross_iff] at hcr_bd
        simp at hcr_bd
    have hlt := Finset.card_lt_card hsub
    rw [edgeCrossings_eq_card_filter, edgeCrossings_eq_card_filter] at hside ⊢
    omega
  -- Check whether any `b`-ray or `d`-ray exists in `T₂`.
  by_cases hbcd : ∃ z : P, s(b, z) ∈ T₂.edgeFinset ∧ SegCross b.1 z.1 c.1 d.1
  · exact hkill_ray_bd b c d (Or.inl rfl) (Or.inr rfl) hbd_ne hcd hbcd
  by_cases hbda : ∃ z : P, s(b, z) ∈ T₂.edgeFinset ∧ SegCross b.1 z.1 a.1 d.1
  · exact hkill_ray_bd b a d (Or.inl rfl) (Or.inr rfl) hbd_ne
      (by simpa [Sym2.eq_swap] using hda) hbda
  by_cases hdab : ∃ z : P, s(d, z) ∈ T₂.edgeFinset ∧ SegCross d.1 z.1 a.1 b.1
  · exact hkill_ray_bd d a b (Or.inr rfl) (Or.inl rfl) hbd_ne.symm hab.le hdab
  by_cases hdbc : ∃ z : P, s(d, z) ∈ T₂.edgeFinset ∧ SegCross d.1 z.1 c.1 b.1
  · exact hkill_ray_bd d c b (Or.inr rfl) (Or.inl rfl) hbd_ne.symm
      (by simpa [Sym2.eq_swap] using hbc.le) hdbc
  push Not at hbcd hbda hdab hdbc
  -- Helper: if `s(u, z) ∈ T₂` crosses `s(v₁, v₂)` and `u ≠ w`, `z ≠ w`, then `s(u, z)` crosses
  -- either `s(v₁, w)` or `s(v₂, w)`.
  have hsplit_ray : ∀ (u z v₁ v₂ w : P), u ≠ w → z ≠ w → u ≠ z →
      SegCross u.1 z.1 v₁.1 v₂.1 → SegCross u.1 z.1 v₁.1 w.1 ∨ SegCross u.1 z.1 v₂.1 w.1 := by
    intro u z v₁ v₂ w huw hzw huz hcr
    simp only [segCross_iff_orient_mul_neg_of_convex hP hconv] at hcr ⊢
    have hw_ne : orient2d u.1 z.1 w.1 ≠ 0 :=
      (inGeneralPosition_iff_orient2d.mp hP) u.1 u.2 z.1 z.2 w.1 w.2
        (Subtype.coe_ne_coe.mpr huz) (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hzw)
    have hv1_ne : orient2d u.1 z.1 v₁.1 ≠ 0 := fun h ↦ by simp [h] at hcr
    rcases lt_or_gt_of_ne hv1_ne with h1 | h1
    · have h2 : 0 < orient2d u.1 z.1 v₂.1 := by nlinarith
      rcases lt_or_gt_of_ne hw_ne with hw | hw
      · exact Or.inr (mul_neg_of_pos_of_neg h2 hw)
      · exact Or.inl (mul_neg_of_neg_of_pos h1 hw)
    · have h2 : orient2d u.1 z.1 v₂.1 < 0 := by nlinarith
      rcases lt_or_gt_of_ne hw_ne with hw | hw
      · exact Or.inl (mul_neg_of_pos_of_neg h1 hw)
      · exact Or.inr (mul_neg_of_neg_of_pos h2 hw)
  -- Now NO edge `f ∈ T₂` crossing `ac` or `bd` has any endpoint in `{a, b, c, d}`!
  have hno_endpt : ∀ f ∈ T₂.edgeFinset, PEdgeCross s(a, c) f ∨ PEdgeCross s(b, d) f →
      a ∉ f ∧ b ∉ f ∧ c ∉ f ∧ d ∉ f := by
    intro f hfT hcr
    have hnd_f : ¬ f.IsDiag := T₂.not_isDiag_of_mem hfT
    have hk_a : a ∉ f := by
      intro haf
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp haf
      have haz : a ≠ z := fun h ↦ hnd_f (by simp [h])
      have hzc : z ≠ c := fun h ↦ hac_not (h ▸ hfT)
      have hcr_bd : SegCross a.1 z.1 b.1 d.1 := by
        rcases hcr with h1 | h2
        · rw [pEdgeCross_mk_iff, segCross_iff] at h1; simp at h1
        · exact pEdgeCross_mk_iff.mp (pEdgeCross_symm h2)
      rcases hsplit_ray a z b d c hac_ne hzc haz hcr_bd with h1 | h2
      · exact hno_ray_ac a b c (Or.inl rfl) (Or.inr rfl) hac_ne hbc.le z hfT h1
      · exact hno_ray_ac a d c (Or.inl rfl) (Or.inr rfl) hac_ne
          (by simpa [Sym2.eq_swap] using hcd) z hfT h2
    have hk_c : c ∉ f := by
      intro hcf
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hcf
      have hcz : c ≠ z := fun h ↦ hnd_f (by simp [h])
      have hza : z ≠ a := fun h ↦ hac_not (by simpa [h, Sym2.eq_swap] using hfT)
      have hcr_bd : SegCross c.1 z.1 b.1 d.1 := by
        rcases hcr with h1 | h2
        · rw [pEdgeCross_mk_iff, segCross_iff] at h1; simp at h1
        · exact pEdgeCross_mk_iff.mp (pEdgeCross_symm h2)
      rcases hsplit_ray c z b d a hac_ne.symm hza hcz hcr_bd with h1 | h2
      · exact hno_ray_ac c b a (Or.inr rfl) (Or.inl rfl) hac_ne.symm
          (by simpa [Sym2.eq_swap] using hab.le) z hfT h1
      · exact hno_ray_ac c d a (Or.inr rfl) (Or.inl rfl) hac_ne.symm hda z hfT h2
    have hk_b : b ∉ f := by
      intro hbf
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hbf
      have hbz : b ≠ z := fun h ↦ hnd_f (by simp [h])
      have hzd : z ≠ d := fun h ↦ hbd_mem (h ▸ hfT)
      have hcr_ac : SegCross b.1 z.1 a.1 c.1 := by
        rcases hcr with h1 | h2
        · exact pEdgeCross_mk_iff.mp (pEdgeCross_symm h1)
        · rw [pEdgeCross_mk_iff, segCross_iff] at h2; simp at h2
      rcases hsplit_ray b z a c d hbd_ne hzd hbz hcr_ac with h1 | h2
      · exact hbda z hfT h1
      · exact hbcd z hfT h2
    have hk_d : d ∉ f := by
      intro hdf
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hdf
      have hdz : d ≠ z := fun h ↦ hnd_f (by simp [h])
      have hzb : z ≠ b := fun h ↦ hbd_mem (by simpa [h, Sym2.eq_swap] using hfT)
      have hcr_ac : SegCross d.1 z.1 a.1 c.1 := by
        rcases hcr with h1 | h2
        · exact pEdgeCross_mk_iff.mp (pEdgeCross_symm h1)
        · rw [pEdgeCross_mk_iff, segCross_iff] at h2; simp at h2
      rcases hsplit_ray d z a c b hbd_ne.symm hzb hdz hcr_ac with h1 | h2
      · exact hdab z hfT h1
      · exact hdbc z hfT h2
    exact ⟨hk_a, hk_b, hk_c, hk_d⟩
  -- Helper: reduce crossing sign checks for four non-collinear vertices to 4 Booleans.
  have hsign_iff : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 →
      (u * v < 0 ↔ (decide (0 < u) != decide (0 < v)) = true) := by
    intro u v hu hv
    rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2
    · simp [not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le]
    · simp [not_lt.mpr h1.le, h2, mul_neg_of_neg_of_pos h1 h2]
    · simp [h1, not_lt.mpr h2.le, mul_neg_of_pos_of_neg h1 h2]
    · simp [h1, h2, not_lt.mpr (mul_pos h1 h2).le]
  have hbool_H : ∀ (b1 b2 b3 b4 : Bool),
      ¬ ((b2 != b3) = true ∧ (b4 != b1) = true ∧ (b1 != b3) = true ∧ (b2 != b4) = true) →
      (if (b1 != b3) = true then 1 else 0) + (if (b2 != b4) = true then 1 else 0) ≤
      (if (b1 != b2) = true then 1 else 0) + (if (b3 != b4) = true then 1 else 0) := by
    decide
  have hbool_V : ∀ (b1 b2 b3 b4 : Bool),
      ¬ ((b1 != b2) = true ∧ (b3 != b4) = true ∧ (b1 != b3) = true ∧ (b2 != b4) = true) →
      (if (b1 != b3) = true then 1 else 0) + (if (b2 != b4) = true then 1 else 0) ≤
      (if (b2 != b3) = true then 1 else 0) + (if (b4 != b1) = true then 1 else 0) := by
    decide
  have hsum_card : ∀ e : Sym2 P, edgeCrossings e T₂ =
      ∑ f ∈ T₂.edgeFinset, if PEdgeCross e f then 1 else 0 := fun e ↦
    edgeCrossings_eq_sum e T₂
  -- Split by whether any `V`-type edge exists in `T₂`.
  by_cases hV : ∃ f ∈ T₂.edgeFinset,
      PEdgeCross s(a, b) f ∧ PEdgeCross s(c, d) f ∧ PEdgeCross s(a, c) f ∧ PEdgeCross s(b, d) f
  · -- No `H`-type edge can exist in `T₂` (by `cross_H_V_convex` and `T₂.crossingFree`).
    have hnoH : ∀ f ∈ T₂.edgeFinset,
        ¬ (PEdgeCross s(b, c) f ∧ PEdgeCross s(d, a) f ∧ PEdgeCross s(a, c) f ∧
          PEdgeCross s(b, d) f) := by
      rintro f hfT ⟨hbc', hda', hac', -⟩
      obtain ⟨g, hgT, gab, gcd, -, -⟩ := hV
      induction g using Sym2.ind with | _ x₁ y₁ =>
      induction f using Sym2.ind with | _ x₂ y₂ =>
      have hcr := cross_H_V_convex hP hconv
        (pEdgeCross_mk_iff.mp (pEdgeCross_symm gab)) (pEdgeCross_mk_iff.mp (pEdgeCross_symm gcd))
        (pEdgeCross_mk_iff.mp (pEdgeCross_symm hbc')) (pEdgeCross_mk_iff.mp (pEdgeCross_symm hda'))
        (pEdgeCross_mk_iff.mp (pEdgeCross_symm hac'))
      exact hCF s(x₁, y₁) (T₂.mem_edgeFinset.mp hgT) s(x₂, y₂) (T₂.mem_edgeFinset.mp hfT)
        (pEdgeCross_mk_iff.mpr hcr)
    have hpt : ∀ f ∈ T₂.edgeFinset,
        (if PEdgeCross s(a, c) f then 1 else 0) + (if PEdgeCross s(b, d) f then 1 else 0) ≤
        (if PEdgeCross s(a, b) f then 1 else 0) + (if PEdgeCross s(c, d) f then 1 else 0) := by
      intro f hfT
      by_cases hcr : PEdgeCross s(a, c) f ∨ PEdgeCross s(b, d) f
      · obtain ⟨ha, hb, hc, hd⟩ := hno_endpt f hfT hcr
        have hnd : ¬ f.IsDiag := T₂.not_isDiag_of_mem hfT
        induction f using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := fun h ↦ hnd (by simp [h])
        have hne : ∀ u : P, u ∉ s(x, y) → orient2d x.1 y.1 u.1 ≠ 0 := fun u hu ↦ by
          simp only [Sym2.mem_iff, not_or] at hu
          exact (inGeneralPosition_iff_orient2d.mp hP) x.1 x.2 y.1 y.2 u.1 u.2
            (Subtype.coe_ne_coe.mpr hxy) (Subtype.coe_ne_coe.mpr (Ne.symm hu.1))
            (Subtype.coe_ne_coe.mpr (Ne.symm hu.2))
        have hiff : ∀ u v : P, u ∉ s(x, y) → v ∉ s(x, y) →
            (PEdgeCross s(u, v) s(x, y) ↔
              (decide (0 < orient2d x.1 y.1 u.1) != decide (0 < orient2d x.1 y.1 v.1)) = true) :=
          fun u v hu hv ↦ by
            rw [pEdgeCross_comm, pEdgeCross_mk_iff,
              segCross_iff_orient_mul_neg_of_convex hP hconv,
              hsign_iff _ _ (hne u hu) (hne v hv)]
        have hnoH' := hnoH s(x, y) hfT
        simp only [hiff a c ha hc, hiff b d hb hd, hiff a b ha hb, hiff c d hc hd,
          hiff b c hb hc, hiff d a hd ha] at hnoH' ⊢
        exact hbool_H _ _ _ _ hnoH'
      · push Not at hcr
        simp [hcr.1, hcr.2]
    have hle := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← hsum_card] at hle
    omega
  · push Not at hV
    have hpt : ∀ f ∈ T₂.edgeFinset,
        (if PEdgeCross s(a, c) f then 1 else 0) + (if PEdgeCross s(b, d) f then 1 else 0) ≤
        (if PEdgeCross s(b, c) f then 1 else 0) + (if PEdgeCross s(d, a) f then 1 else 0) := by
      intro f hfT
      by_cases hcr : PEdgeCross s(a, c) f ∨ PEdgeCross s(b, d) f
      · obtain ⟨ha, hb, hc, hd⟩ := hno_endpt f hfT hcr
        have hnd : ¬ f.IsDiag := T₂.not_isDiag_of_mem hfT
        induction f using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := fun h ↦ hnd (by simp [h])
        have hne : ∀ u : P, u ∉ s(x, y) → orient2d x.1 y.1 u.1 ≠ 0 := fun u hu ↦ by
          simp only [Sym2.mem_iff, not_or] at hu
          exact (inGeneralPosition_iff_orient2d.mp hP) x.1 x.2 y.1 y.2 u.1 u.2
            (Subtype.coe_ne_coe.mpr hxy) (Subtype.coe_ne_coe.mpr (Ne.symm hu.1))
            (Subtype.coe_ne_coe.mpr (Ne.symm hu.2))
        have hiff : ∀ u v : P, u ∉ s(x, y) → v ∉ s(x, y) →
            (PEdgeCross s(u, v) s(x, y) ↔
              (decide (0 < orient2d x.1 y.1 u.1) != decide (0 < orient2d x.1 y.1 v.1)) = true) :=
          fun u v hu hv ↦ by
            rw [pEdgeCross_comm, pEdgeCross_mk_iff,
              segCross_iff_orient_mul_neg_of_convex hP hconv,
              hsign_iff _ _ (hne u hu) (hne v hv)]
        have hnoV' : ¬ (PEdgeCross s(a, b) s(x, y) ∧ PEdgeCross s(c, d) s(x, y) ∧
            PEdgeCross s(a, c) s(x, y) ∧ PEdgeCross s(b, d) s(x, y)) :=
          fun ⟨h1, h2, h3, h4⟩ ↦ hV s(x, y) hfT h1 h2 h3 h4
        simp only [hiff a c ha hc, hiff b d hb hd, hiff a b ha hb, hiff c d hc hd,
          hiff b c hb hc, hiff d a hd ha] at hnoV' ⊢
        exact hbool_V _ _ _ _ hnoV'
      · push Not at hcr
        simp [hcr.1, hcr.2]
    have hle := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← hsum_card] at hle
    omega

/-- **Hanke–Ottmann–Schuierer (1996) strict crossing decrease on convex-position point sets
(`main.tex:396, 404`)**: for any two distinct triangulations `T₁ ≠ T₂` of a finite planar point set
`P` in convex and general position, there exists a flippable convex empty quadrilateral `q` in `T₁`
whose flip strictly reduces the crossing count with `T₂`. -/
theorem exists_crossing_decreasing_flip_convex {P : Finset Point2D}
    (hP : InGeneralPosition P) (hconv : EuclideanGeometry.IsInConvexPosition P)
    {T₁ T₂ : Triangulation P} (hne : T₁ ≠ T₂) :
    ∃ (q : ConvexEmptyQuad P) (_ : IsFlippableIn T₁ q),
      edgeCrossings (q.absentDiag T₁) T₂ < edgeCrossings (q.presentDiag T₁) T₂ := by
  classical
  have hpos_tot : 0 < crossingCount T₁ T₂ :=
    Nat.pos_of_ne_zero fun h0 ↦ hne ((crossingCount_eq_zero_iff hP).mp h0)
  have hex_pos : ∃ e ∈ T₁.edgeFinset, 0 < edgeCrossings e T₂ := by
    by_contra hall; push Not at hall
    have h0 : crossingCount T₁ T₂ = 0 := by
      rw [crossingCount_eq_sum]
      exact Finset.sum_eq_zero fun e he ↦ Nat.eq_zero_of_le_zero (hall e he)
    omega
  have hT1_ne : T₁.edgeFinset.Nonempty := by
    rcases hex_pos with ⟨e, he, _⟩; exact ⟨e, he⟩
  -- Let `M` be the maximum `edgeCrossings e T₂` over `e ∈ T₁.edgeFinset`.
  obtain ⟨eMax, heMax_mem, hMax⟩ :=
    Finset.exists_max_image T₁.edgeFinset (fun e ↦ edgeCrossings e T₂) hT1_ne
  set M := edgeCrossings eMax T₂
  have hM_pos : 0 < M := by
    rcases hex_pos with ⟨e, he, hpos⟩
    exact lt_of_lt_of_le hpos (hMax e he)
  -- For any edge `s(u, v)`, `sideSize` measures the smaller strict half-plane count of `P`.
  let sideCount : Point2D → Point2D → ℕ := fun u v ↦
    (P.filter fun x ↦ orient2d u v x < 0).card
  let sideSize : Sym2 P → ℕ :=
    Sym2.lift ⟨fun u v ↦ min (sideCount u.1 v.1) (sideCount v.1 u.1), fun u v ↦ by
      simp [min_comm]⟩
  let maxEdges : Finset (Sym2 P) := T₁.edgeFinset.filter fun e ↦ edgeCrossings e T₂ = M
  have hmaxEdges_ne : maxEdges.Nonempty := ⟨eMax, Finset.mem_filter.mpr ⟨heMax_mem, rfl⟩⟩
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image maxEdges sideSize hmaxEdges_ne
  obtain ⟨he₀T, he₀M⟩ := Finset.mem_filter.mp he₀_mem
  -- `e₀` cannot be a convex hull edge (since hull edges lie in `T₂`, so have 0 crossings).
  have hnot_hull : ¬ IsConvexHullEdge P e₀ := fun hh ↦ by
    have h0 := edgeCrossings_eq_zero_of_mem hP (hh.mem_triangulation hP T₂)
    omega
  -- In convex position, every interior edge of `T₁` is flippable (no `NonConvexEmptyQuad` exists).
  obtain ⟨q, hq_fl, hq_pres⟩ | ⟨nq, _, _⟩ :=
    interior_edge_flippable_or_nonConvex hP T₁ he₀T hnot_hull
  · -- Orient `q` CCW as `(a, b, c, d)` with `presentDiag = s(a, c)`, `absentDiag = s(b, d)`.
    obtain ⟨u₁, u₂, u₃, u₄, hv, o1, o2, o3, o4⟩ := q.exists_ccw_cycle hP
    obtain ⟨hdf, _⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv o1 o2 o3 o4
    have hp_mem : q.presentDiag T₁ ∈ q.diagFinset :=
      q.mem_diagFinset.mpr (hq_fl.presentDiag_spec hP).1
    have ha_mem : q.absentDiag T₁ ∈ q.diagFinset :=
      q.mem_diagFinset.mpr (hq_fl.absentDiag_spec hP).1
    have hdiag_ne := (hq_fl.absentDiag_spec hP).2.2.1
    rw [hdf, Finset.mem_insert, Finset.mem_singleton] at hp_mem ha_mem
    have hex_align : ∃ a b c d : P,
        q.verts = {a, b, c, d} ∧ q.presentDiag T₁ = s(a, c) ∧ q.absentDiag T₁ = s(b, d) ∧
        0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
        0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 := by
      rcases hp_mem with hp | hp
      · refine ⟨u₁, u₂, u₃, u₄, hv, hp, ?_, o1, o2, o3, o4⟩
        rcases ha_mem with ha | ha
        · exact absurd (ha.trans hp.symm) hdiag_ne
        · exact ha
      · refine ⟨u₂, u₃, u₄, u₁, ?_, hp, ?_, o2, o3, o4, o1⟩
        · rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · rcases ha_mem with ha | ha
          · exact ha.trans Sym2.eq_swap
          · exact absurd (ha.trans hp.symm) hdiag_ne
    obtain ⟨a₀, b₀, c₀, d₀, hqv₀, hp₀, ha₀, p1₀, p2₀, p3₀, p4₀⟩ := hex_align
    -- Swap `(a, b, c, d) ↔ (c, d, a, b)` if needed so `sideCount a.1 c.1 ≤ sideCount c.1 a.1`.
    have hex_small : ∃ a b c d : P,
        q.verts = {a, b, c, d} ∧ q.presentDiag T₁ = s(a, c) ∧ q.absentDiag T₁ = s(b, d) ∧
        0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
        0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 ∧
        sideCount a.1 c.1 ≤ sideCount c.1 a.1 := by
      rcases le_total (sideCount a₀.1 c₀.1) (sideCount c₀.1 a₀.1) with hle | hle
      · exact ⟨a₀, b₀, c₀, d₀, hqv₀, hp₀, ha₀, p1₀, p2₀, p3₀, p4₀, hle⟩
      · refine ⟨c₀, d₀, a₀, b₀, ?_, hp₀.trans Sym2.eq_swap, ha₀.trans Sym2.eq_swap,
          p3₀, p4₀, p1₀, p2₀, hle⟩
        rw [hqv₀]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    obtain ⟨a, b, c, d, hqv, hp_eq, ha_eq, p1, p2, p3, p4, hsc_le⟩ := hex_small
    obtain ⟨_, hbe⟩ := q.diagFinset_and_boundaryEdges_of_ccw hqv p1 p2 p3 p4
    have hfl := isFlippableIn_iff.mp hq_fl
    have habT : s(a, b) ∈ T₁.edgeFinset := hfl (by simp [hbe])
    have hbcT : s(b, c) ∈ T₁.edgeFinset := hfl (by simp [hbe])
    have hcdT : s(c, d) ∈ T₁.edgeFinset := hfl (by simp [hbe])
    have hdaT : s(d, a) ∈ T₁.edgeFinset := hfl (by simp [hbe])
    have he₀_ac : e₀ = s(a, c) := hq_pres.symm.trans hp_eq
    have hM_ac : edgeCrossings s(a, c) T₂ = M := he₀_ac ▸ he₀M
    -- Show `sideCount a.1 b.1 < sideCount a.1 c.1` and `sideCount b.1 c.1 < sideCount a.1 c.1`.
    have hsub_ab : (P.filter fun x ↦ orient2d a.1 b.1 x < 0) ⊂
        (P.filter fun x ↦ orient2d a.1 c.1 x < 0) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hxP, hxab⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_filter]
        refine ⟨hxP, ?_⟩
        by_contra hge; push Not at hge
        have hxac : 0 < orient2d a.1 c.1 x := by
          refine lt_of_le_of_ne hge fun h0 ↦ ?_
          have hxa : x ≠ a.1 := fun h ↦ by subst h; simp at hxab
          have hxc : x ≠ c.1 := fun h ↦ by subst h; linarith
          have hac_ne : a.1 ≠ c.1 := fun h ↦ by
            have := p1; rw [h] at this; simp at this
          exact (inGeneralPosition_iff_orient2d.mp hP) a.1 a.2 c.1 c.2 x hxP hac_ne hxa.symm
            hxc.symm h0.symm
        -- Then `a.1 ∈ convexHull ℝ {b.1, c.1, x}`, contradicting `hconv`!
        have hdet : 0 < orient2d b.1 c.1 x := by
          have hid : orient2d b.1 c.1 x =
              orient2d a.1 b.1 c.1 + orient2d a.1 c.1 x - orient2d a.1 b.1 x := by
            simp only [orient2d_eq_det]; ring
          linarith
        have hmem : a.1 ∈ convexHull ℝ ({b.1, c.1, x} : Set Point2D) := by
          rw [mem_convexHull_triple_iff hdet.ne']
          refine ⟨div_nonneg ?_ hdet.le, div_nonneg ?_ hdet.le, div_nonneg ?_ hdet.le⟩
          · have : orient2d a.1 c.1 x = orient2d a.1 c.1 x := rfl
            linarith
          · have : orient2d b.1 a.1 x = -orient2d a.1 b.1 x := orient2d_swap_left _ _ _
            linarith
          · have : orient2d b.1 c.1 a.1 = orient2d a.1 b.1 c.1 := (orient2d_cyclic _ _ _).symm
            linarith
        have hsub : ({b.1, c.1, x} : Set Point2D) ⊆ (P : Set Point2D) \ {a.1} := by
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          refine ⟨?_, ?_⟩
          · rcases hw with rfl | rfl | rfl
            · exact b.2
            · exact c.2
            · exact hxP
          · rcases hw with rfl | rfl | rfl
            · intro h; have := p1; rw [h] at this; simp at this
            · intro h; have := p1; rw [h] at this; simp at this
            · intro h; rw [h] at hxab; simp at hxab
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv a.1 a.2)
          (convexHull_mono hsub hmem)
      · have hb_in : b.1 ∈ P.filter fun x ↦ orient2d a.1 c.1 x < 0 :=
          Finset.mem_filter.mpr ⟨b.2, by rw [orient2d_swap_right]; linarith⟩
        rw [← heq, Finset.mem_filter] at hb_in
        simp at hb_in
    have hsub_bc : (P.filter fun x ↦ orient2d b.1 c.1 x < 0) ⊂
        (P.filter fun x ↦ orient2d a.1 c.1 x < 0) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hxP, hxbc⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_filter]
        refine ⟨hxP, ?_⟩
        by_contra hge; push Not at hge
        have hxac : 0 < orient2d a.1 c.1 x := by
          refine lt_of_le_of_ne hge fun h0 ↦ ?_
          have hxa : x ≠ a.1 := fun h ↦ by subst h; rw [← orient2d_cyclic] at hxbc; linarith
          have hxc : x ≠ c.1 := fun h ↦ by subst h; simp at hxbc
          have hac_ne : a.1 ≠ c.1 := fun h ↦ by
            have := p1; rw [h] at this; simp at this
          exact (inGeneralPosition_iff_orient2d.mp hP) a.1 a.2 c.1 c.2 x hxP hac_ne hxa.symm
            hxc.symm h0.symm
        -- Then `c.1 ∈ convexHull ℝ {a.1, b.1, x}`, contradicting `hconv`!
        have hdet : 0 < orient2d a.1 b.1 x := by
          have hid : orient2d a.1 b.1 x =
              orient2d a.1 b.1 c.1 + orient2d a.1 c.1 x - orient2d b.1 c.1 x := by
            simp only [orient2d_eq_det]; ring
          linarith
        have hmem : c.1 ∈ convexHull ℝ ({a.1, b.1, x} : Set Point2D) := by
          rw [mem_convexHull_triple_iff hdet.ne']
          refine ⟨div_nonneg ?_ hdet.le, div_nonneg ?_ hdet.le, div_nonneg p1.le hdet.le⟩
          · have : orient2d c.1 b.1 x = -orient2d b.1 c.1 x := orient2d_swap_left _ _ _
            linarith
          · exact hxac.le
        have hsub : ({a.1, b.1, x} : Set Point2D) ⊆ (P : Set Point2D) \ {c.1} := by
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          refine ⟨?_, ?_⟩
          · rcases hw with rfl | rfl | rfl
            · exact a.2
            · exact b.2
            · exact hxP
          · rcases hw with rfl | rfl | rfl
            · intro h; have := p1; rw [h] at this; simp at this
            · intro h; have := p1; rw [h] at this; simp at this
            · intro h; rw [h] at hxbc; simp at hxbc
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv c.1 c.2)
          (convexHull_mono hsub hmem)
      · have hb_in : b.1 ∈ P.filter fun x ↦ orient2d a.1 c.1 x < 0 :=
          Finset.mem_filter.mpr ⟨b.2, by rw [orient2d_swap_right]; linarith⟩
        rw [← heq, Finset.mem_filter] at hb_in
        simp at hb_in
    have hss_ab : sideSize s(a, b) < sideSize e₀ := by
      rw [he₀_ac]
      change min (sideCount a.1 b.1) (sideCount b.1 a.1) <
        min (sideCount a.1 c.1) (sideCount c.1 a.1)
      rw [min_eq_left hsc_le]
      exact lt_of_le_of_lt (min_le_left _ _) (Finset.card_lt_card hsub_ab)
    have hss_bc : sideSize s(b, c) < sideSize e₀ := by
      rw [he₀_ac]
      change min (sideCount b.1 c.1) (sideCount c.1 b.1) <
        min (sideCount a.1 c.1) (sideCount c.1 a.1)
      rw [min_eq_left hsc_le]
      exact lt_of_le_of_lt (min_le_left _ _) (Finset.card_lt_card hsub_bc)
    have hab_lt : edgeCrossings s(a, b) T₂ < edgeCrossings s(a, c) T₂ := by
      rw [hM_ac]
      refine lt_of_le_of_ne (hMax _ habT) fun heq ↦ ?_
      have hle := he₀_min s(a, b) (Finset.mem_filter.mpr ⟨habT, heq⟩)
      omega
    have hbc_lt : edgeCrossings s(b, c) T₂ < edgeCrossings s(a, c) T₂ := by
      rw [hM_ac]
      refine lt_of_le_of_ne (hMax _ hbcT) fun heq ↦ ?_
      have hle := he₀_min s(b, c) (Finset.mem_filter.mpr ⟨hbcT, heq⟩)
      omega
    have hcd_le : edgeCrossings s(c, d) T₂ ≤ edgeCrossings s(a, c) T₂ := by
      rw [hM_ac]; exact hMax _ hcdT
    have hda_le : edgeCrossings s(d, a) T₂ ≤ edgeCrossings s(a, c) T₂ := by
      rw [hM_ac]; exact hMax _ hdaT
    refine ⟨q, hq_fl, ?_⟩
    rw [hp_eq, ha_eq]
    exact local_crossing_decrease_convex hP hconv T₂ p1 p2 p3 p4 (hM_ac ▸ hM_pos)
      hab_lt hbc_lt hcd_le hda_le
  · -- Impossible in convex position: a `NonConvexEmptyQuad` has a reflex vertex inside the convex
    -- hull of the other three vertices.
    exfalso
    have hnot_cr : ¬ SegCross nq.a.1 nq.c.1 nq.b.1 nq.d.1 := nq.nonConvex
    rw [segCross_iff_orient_mul_neg_of_convex hP hconv] at hnot_cr
    have h1 : orient2d nq.a.1 nq.c.1 nq.b.1 < 0 := by
      rw [orient2d_swap_right]; linarith [nq.orient_abc]
    have h2 : 0 < orient2d nq.a.1 nq.c.1 nq.d.1 := by
      rw [orient2d_cyclic]; exact nq.orient_cda
    exact hnot_cr (mul_neg_of_neg_of_pos h1 h2)

/-- **Hanke–Ottmann–Schuierer (1996) upper bound on convex-position point sets (`main.tex:404`)**:
for any two triangulations `T₁, T₂` of a convex-position point set `P`, the parallel flip distance
is at most `crossingCount T₁ T₂`. -/
theorem pflipDist_le_crossingCount_convex {P : Finset Point2D}
    (hP : InGeneralPosition P) (hconv : EuclideanGeometry.IsInConvexPosition P)
    (T₁ T₂ : Triangulation P) :
    pflipDist hP T₁ T₂ ≤ crossingCount T₁ T₂ := by
  classical
  obtain ⟨k, hk, hreach⟩ := greedy_crossing_heuristic_terminates hP T₂ (fun T hne ↦ by
    obtain ⟨q, hq, hdec⟩ := exists_crossing_decreasing_flip_convex hP hconv hne
    exact ⟨{q}, isValidParallelFlip_singleton hq, Finset.singleton_nonempty q,
      fun q' hq' ↦ by rw [Finset.mem_singleton.mp hq']; exact hdec⟩) T₁
  exact (pflipDist_le_iff.mpr hreach).trans (Nat.cast_le.mpr hk)

/-! ### Section 6.4: Flip-Sequence Reversal and Midpoint Concatenation (`main.tex:404-408`) -/

/-- A concrete parallel-flip transformation sequence `τ₀ = T → τ₁ → ... → τ_len = T'`
(`main.tex:404`). -/
structure ParallelFlipSeq {P : Finset Point2D} (hP : InGeneralPosition P)
    (T T' : Triangulation P) where
  /-- Number of parallel flip rounds in the transformation sequence. -/
  len : ℕ
  /-- Intermediate triangulations `τ₀, τ₁, ..., τ_len`. -/
  tri : Fin (len + 1) → Triangulation P
  /-- Parallel flip sets applied at each round `t ∈ {0, ..., len - 1}`. -/
  flips : Fin len → Finset (ConvexEmptyQuad P)
  valid : ∀ t : Fin len, IsValidParallelFlip (tri t.castSucc) (flips t)
  start_eq : tri 0 = T
  end_eq : tri (Fin.last len) = T'
  step_eq : ∀ t : Fin len,
    applyParallelFlip hP (tri t.castSucc) (flips t) (valid t) = tri t.succ

/-- Every `ParallelFlipSeq` of length `k` certifies `ParallelFlipReach hP k T T'`. -/
theorem ParallelFlipSeq.reach {P : Finset Point2D} {hP : InGeneralPosition P}
    {T T' : Triangulation P} (seq : ParallelFlipSeq hP T T') :
    ParallelFlipReach hP seq.len T T' := by
  have hgo : ∀ (k : ℕ) (τ : Fin (k + 1) → Triangulation P)
      (F : Fin k → Finset (ConvexEmptyQuad P))
      (hv : ∀ t : Fin k, IsValidParallelFlip (τ t.castSucc) (F t)),
      (∀ t : Fin k, applyParallelFlip hP (τ t.castSucc) (F t) (hv t) = τ t.succ) →
      ParallelFlipReach hP k (τ 0) (τ (Fin.last k)) := by
    intro k
    induction k with
    | zero =>
      intro τ _ _ _
      exact ParallelFlipReach.refl (τ 0)
    | succ k ih =>
      intro τ F hv hs
      have hfirst : ParallelFlipStep hP (τ 0) (τ 1) :=
        parallelFlipStep_iff.mpr ⟨F 0, hv 0, hs 0⟩
      have hrest := ih (fun t ↦ τ t.succ) (fun t ↦ F t.succ)
        (fun t ↦ hv t.succ) (fun t ↦ hs t.succ)
      exact ParallelFlipReach.step hfirst hrest
  simpa [seq.start_eq, seq.end_eq] using hgo seq.len seq.tri seq.flips seq.valid seq.step_eq

/-- **Reversed parallel-flip sequence (`main.tex:404`)**: reverses the order of parallel flips and
inverts each flip `e → e'` to `e' → e` (using `applyParallelFlip_involutive`), producing a valid
sequence from `T'` to `T` of the exact same length. -/
noncomputable def ParallelFlipSeq.reverse {P : Finset Point2D} {hP : InGeneralPosition P}
    {T T' : Triangulation P} (seq : ParallelFlipSeq hP T T') :
    ParallelFlipSeq hP T' T where
  len := seq.len
  tri t := seq.tri t.rev
  flips t := seq.flips t.rev
  valid t := by
    have hprev := seq.step_eq t.rev
    have hcast : t.castSucc.rev = t.rev.succ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [hcast, ← hprev]
    exact applyParallelFlip_isValid_rev hP _ _ (seq.valid t.rev)
  start_eq := by simpa [Fin.rev_zero] using seq.end_eq
  end_eq := by simpa [Fin.rev_last] using seq.start_eq
  step_eq t := by
    have hprev := seq.step_eq t.rev
    have hcast : t.castSucc.rev = t.rev.succ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    have hsucc : t.succ.rev = t.rev.castSucc := by
      apply Fin.ext; simp [Fin.val_rev]
    rw [hsucc]
    -- Transport across `hcast` and `hprev` and invoke `applyParallelFlip_involutive`.
    have hinv := applyParallelFlip_involutive hP (seq.tri t.rev.castSucc) (seq.flips t.rev)
      (seq.valid t.rev)
    have hcongr : ∀ (A B : Triangulation P) (hAB : A = B) (F : Finset (ConvexEmptyQuad P))
        (hA : IsValidParallelFlip A F) (hB : IsValidParallelFlip B F),
        applyParallelFlip hP A F hA = applyParallelFlip hP B F hB := by
      rintro A _ rfl F hA hB; rfl
    exact (hcongr _ _ (by rw [hcast, ← hprev]) _ _ _).trans hinv

theorem ParallelFlipSeq.reverse_len {P : Finset Point2D} {hP : InGeneralPosition P}
    {T T' : Triangulation P} (seq : ParallelFlipSeq hP T T') :
    seq.reverse.len = seq.len := by rfl

/-- Concatenation of two parallel-flip sequences `T₁ → T₂` and `T₂ → T₃`. -/
noncomputable def ParallelFlipSeq.concat {P : Finset Point2D} {hP : InGeneralPosition P}
    {T₁ T₂ T₃ : Triangulation P}
    (s₁ : ParallelFlipSeq hP T₁ T₂) (s₂ : ParallelFlipSeq hP T₂ T₃) :
    ParallelFlipSeq hP T₁ T₃ where
  len := s₁.len + s₂.len
  tri t :=
    if h : t.1 ≤ s₁.len then s₁.tri ⟨t.1, by omega⟩
    else s₂.tri ⟨t.1 - s₁.len, by omega⟩
  flips t :=
    if h : t.1 < s₁.len then s₁.flips ⟨t.1, h⟩
    else s₂.flips ⟨t.1 - s₁.len, by omega⟩
  valid t := by
    by_cases h : t.1 < s₁.len
    · have hle : t.castSucc.1 ≤ s₁.len := by simp; omega
      simp only [h, hle, ↓reduceDIte]
      exact s₁.valid ⟨t.1, h⟩
    · have hge : s₁.len ≤ t.1 := by omega
      by_cases heq : t.1 = s₁.len
      · have hle : t.castSucc.1 ≤ s₁.len := by simp; omega
        simp only [h, hle, ↓reduceDIte]
        have htri : s₁.tri ⟨t.castSucc.1, by omega⟩ = s₂.tri ⟨0, by omega⟩ := by
          have h1 : (⟨t.castSucc.1, by omega⟩ : Fin (s₁.len + 1)) = Fin.last s₁.len :=
            Fin.ext (by simp [heq])
          have h2 : (⟨0, by omega⟩ : Fin (s₂.len + 1)) = 0 := Fin.ext rfl
          rw [h1, h2, s₁.end_eq, s₂.start_eq]
        have hf : (⟨t.1 - s₁.len, by omega⟩ : Fin s₂.len) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [heq])
        have hc0 : (⟨0, by omega⟩ : Fin s₂.len).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
        rw [htri, hf, ← hc0]
        exact s₂.valid ⟨0, by omega⟩
      · have hnot : ¬ t.castSucc.1 ≤ s₁.len := by simp; omega
        simp only [h, hnot, ↓reduceDIte]
        exact s₂.valid ⟨t.1 - s₁.len, by omega⟩
  start_eq := by
    have h0 : (0 : Fin (s₁.len + s₂.len + 1)).1 ≤ s₁.len := Nat.zero_le _
    simp only [h0, ↓reduceDIte]
    exact s₁.start_eq
  end_eq := by
    by_cases h2 : s₂.len = 0
    · have hle : (Fin.last (s₁.len + s₂.len)).1 ≤ s₁.len := by simp [h2]
      simp only [hle, ↓reduceDIte]
      have h1 : (⟨(Fin.last (s₁.len + s₂.len)).1, by omega⟩ : Fin (s₁.len + 1)) =
          Fin.last s₁.len := Fin.ext (by simp [h2])
      have h3 : T₂ = T₃ :=
        s₂.start_eq.symm.trans ((congrArg s₂.tri (Fin.ext (by simp [h2]))).trans s₂.end_eq)
      rw [h1, s₁.end_eq, h3]
    · have hnot : ¬ (Fin.last (s₁.len + s₂.len)).1 ≤ s₁.len := by simp; omega
      simp only [hnot, ↓reduceDIte]
      have h1 : (⟨(Fin.last (s₁.len + s₂.len)).1 - s₁.len, by omega⟩ : Fin (s₂.len + 1)) =
          Fin.last s₂.len := Fin.ext (by simp)
      rw [h1, s₂.end_eq]
  step_eq t := by
    have hcongr : ∀ (A B : Triangulation P) (hAB : A = B) (F : Finset (ConvexEmptyQuad P))
        (hA : IsValidParallelFlip A F) (hB : IsValidParallelFlip B F),
        applyParallelFlip hP A F hA = applyParallelFlip hP B F hB := by
      rintro A _ rfl F hA hB; rfl
    by_cases h : t.1 < s₁.len
    · have hle1 : t.castSucc.1 ≤ s₁.len := by simp; omega
      have hle2 : t.succ.1 ≤ s₁.len := by simp; omega
      simp only [h, hle1, hle2, ↓reduceDIte]
      exact s₁.step_eq ⟨t.1, h⟩
    · by_cases heq : t.1 = s₁.len
      · have hle1 : t.castSucc.1 ≤ s₁.len := by simp; omega
        have hnot2 : ¬ t.succ.1 ≤ s₁.len := by simp; omega
        simp only [h, hle1, hnot2, ↓reduceDIte]
        have htri : s₁.tri ⟨t.castSucc.1, by omega⟩ = s₂.tri ⟨0, by omega⟩ := by
          have h1 : (⟨t.castSucc.1, by omega⟩ : Fin (s₁.len + 1)) = Fin.last s₁.len :=
            Fin.ext (by simp [heq])
          have h2 : (⟨0, by omega⟩ : Fin (s₂.len + 1)) = 0 := Fin.ext rfl
          rw [h1, h2, s₁.end_eq, s₂.start_eq]
        have hf : (⟨t.1 - s₁.len, by omega⟩ : Fin s₂.len) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [heq])
        have hs2 := s₂.step_eq ⟨0, by omega⟩
        have hsucc : (⟨t.succ.1 - s₁.len, by omega⟩ : Fin (s₂.len + 1)) =
            (⟨0, by omega⟩ : Fin s₂.len).succ := Fin.ext (by simp [heq])
        rw [hsucc, ← hs2]
        have hcongr2 : ∀ (A B : Triangulation P) (_ : A = B)
            (F₁ F₂ : Finset (ConvexEmptyQuad P)) (_ : F₁ = F₂)
            (hA : IsValidParallelFlip A F₁) (hB : IsValidParallelFlip B F₂),
            applyParallelFlip hP A F₁ hA = applyParallelFlip hP B F₂ hB := by
          rintro A _ rfl F₁ _ rfl hA hB; rfl
        have hcast0 : (⟨0, by omega⟩ : Fin s₂.len).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
        have hfl_eq : s₂.flips ⟨t.1 - s₁.len, by omega⟩ = s₂.flips ⟨0, by omega⟩ := by rw [hf]
        have htri' : s₁.tri ⟨t.castSucc.1, by omega⟩ =
            s₂.tri (⟨0, by omega⟩ : Fin s₂.len).castSucc := htri.trans (congrArg s₂.tri hcast0.symm)
        exact hcongr2 _ _ htri' _ _ hfl_eq _ _
      · have hnot1 : ¬ t.castSucc.1 ≤ s₁.len := by simp; omega
        have hnot2 : ¬ t.succ.1 ≤ s₁.len := by simp; omega
        simp only [h, hnot1, hnot2, ↓reduceDIte]
        have hcast : (⟨t.castSucc.1 - s₁.len, by omega⟩ : Fin (s₂.len + 1)) =
            (⟨t.1 - s₁.len, by omega⟩ : Fin s₂.len).castSucc := Fin.ext (by simp)
        have hsucc : (⟨t.succ.1 - s₁.len, by omega⟩ : Fin (s₂.len + 1)) =
            (⟨t.1 - s₁.len, by omega⟩ : Fin s₂.len).succ := Fin.ext (by simp; omega)
        rw [hsucc, ← s₂.step_eq ⟨t.1 - s₁.len, by omega⟩]
        exact hcongr _ _ (by rw [hcast]) _ _ _

theorem ParallelFlipSeq.concat_len {P : Finset Point2D} {hP : InGeneralPosition P}
    {T₁ T₂ T₃ : Triangulation P}
    (s₁ : ParallelFlipSeq hP T₁ T₂) (s₂ : ParallelFlipSeq hP T₂ T₃) :
    (s₁.concat s₂).len = s₁.len + s₂.len := by rfl

/-- **Midpoint sequence combination (`main.tex:406-408`)**: given an intermediate triangulation
`τ_k` and heuristic sequences `sL : T → τ_k` and `sR : T' → τ_k`, concatenates `sL` with
`sR.reverse` to obtain a valid flip sequence `T → T'` of length `sL.len + sR.len`. -/
noncomputable def ParallelFlipSeq.midpointCombine {P : Finset Point2D} {hP : InGeneralPosition P}
    {T T' M : Triangulation P}
    (sL : ParallelFlipSeq hP T M) (sR : ParallelFlipSeq hP T' M) :
    ParallelFlipSeq hP T T' :=
  sL.concat sR.reverse

theorem ParallelFlipSeq.midpointCombine_len {P : Finset Point2D} {hP : InGeneralPosition P}
    {T T' M : Triangulation P}
    (sL : ParallelFlipSeq hP T M) (sR : ParallelFlipSeq hP T' M) :
    (sL.midpointCombine sR).len = sL.len + sR.len := by rfl

/-- Taking the shortest midpoint-combined sequence over all intermediate triangulations `τ_k`
(`k ∈ [0, seq.len]`) yields a valid sequence `T → T'` of length at most every candidate
`(sL k).len + (sR k).len` (`main.tex:406-408`). -/
theorem ParallelFlipSeq.exists_best_midpoint {P : Finset Point2D} {hP : InGeneralPosition P}
    {T T' : Triangulation P} (seq : ParallelFlipSeq hP T T')
    (sL : ∀ k : Fin (seq.len + 1), ParallelFlipSeq hP T (seq.tri k))
    (sR : ∀ k : Fin (seq.len + 1), ParallelFlipSeq hP T' (seq.tri k)) :
    ∃ best : ParallelFlipSeq hP T T',
      ∀ k : Fin (seq.len + 1), best.len ≤ (sL k).len + (sR k).len := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (seq.len + 1)))
    (fun k ↦ (sL k).len + (sR k).len) ⟨0, Finset.mem_univ 0⟩
  exact ⟨(sL k₀).midpointCombine (sR k₀), fun k ↦ hk₀ k (Finset.mem_univ k)⟩

/-! ### Section 8: Single-Flip Lipschitz-1 Distance Bound and Pentagon Witness (`main.tex:448`) -/

/-- **Parallel-flip Lipschitz-1 distance bound (`main.tex:448`)**: one parallel flip step changes
the parallel flip distance to any target triangulation `C` by at most `1` (so the signed change
lies in `{-1, 0, +1}`). -/
theorem parallelFlipStep_pflipDist_lipschitz {P : Finset Point2D} (hP : InGeneralPosition P)
    {T₁ T₂ : Triangulation P} (hstep : ParallelFlipStep hP T₁ T₂) (C : Triangulation P) :
    pflipDist hP T₁ C ≤ pflipDist hP T₂ C + 1 ∧ pflipDist hP T₂ C ≤ pflipDist hP T₁ C + 1 := by
  have h12 : pflipDist hP T₁ T₂ ≤ 1 :=
    pflipDist_le_iff.mpr (parallelFlipReach_one_iff.mpr hstep)
  have h21 : pflipDist hP T₂ T₁ ≤ 1 := by
    rw [pflipDist_symm]; exact h12
  exact ⟨(pflipDist_triangle hP T₁ T₂ C).trans (add_le_add_left h12 _ |>.trans (by rw [add_comm])),
    (pflipDist_triangle hP T₂ T₁ C).trans (add_le_add_left h21 _ |>.trans (by rw [add_comm]))⟩

/-- **Single-flip Lipschitz-1 distance bound (`main.tex:448`)**: a single edge flip alters the
parallel flip distance to any target triangulation `C` by at most `1` (i.e., `Δd ∈ {-1, 0, +1}`). -/
theorem singleFlip_pflipDist_lipschitz {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q)
    (C : Triangulation P) :
    pflipDist hP (singleFlip hP T q hq) C ≤ pflipDist hP T C + 1 ∧
      pflipDist hP T C ≤ pflipDist hP (singleFlip hP T q hq) C + 1 := by
  have hstep : ParallelFlipStep hP T (singleFlip hP T q hq) :=
    parallelFlipStep_iff.mpr ⟨{q}, isValidParallelFlip_singleton hq,
      applyParallelFlip_singleton hP T q hq⟩
  exact (parallelFlipStep_pflipDist_lipschitz hP hstep C).symm

/-- Five rational points on the unit circle in CCW order forming a convex pentagon:
`0 ↦ (1, 0)`, `1 ↦ (3/5, 4/5)`, `2 ↦ (-3/5, 4/5)`, `3 ↦ (-4/5, -3/5)`, `4 ↦ (3/5, -4/5)`. -/
noncomputable def pentVertex : Fin 5 → Point2D
  | 0 => mkPoint 1 0
  | 1 => mkPoint (3 / 5) (4 / 5)
  | 2 => mkPoint (-3 / 5) (4 / 5)
  | 3 => mkPoint (-4 / 5) (-3 / 5)
  | 4 => mkPoint (3 / 5) (-4 / 5)

private theorem pentVertex_on_unitCircle (k : Fin 5) :
    (pentVertex k 0) ^ 2 + (pentVertex k 1) ^ 2 = 1 := by
  fin_cases k <;> simp only [pentVertex, mkPoint_zero, mkPoint_one] <;> norm_num

private theorem pentVertex_injective : Function.Injective pentVertex := by
  intro i j h
  have h0 := congrArg (fun p : Point2D ↦ p 0) h
  have h1 := congrArg (fun p : Point2D ↦ p 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp only [pentVertex, mkPoint_zero, mkPoint_one] at h0 h1
       first | (norm_num at h0; done) | norm_num at h1)

/-- The 5-point rational circle pentagon. -/
noncomputable def pentPts : Finset Point2D :=
  Finset.univ.image pentVertex

theorem pentPts_inGeneralPosition : InGeneralPosition pentPts := by
  apply inGeneralPosition_of_on_unitCircle
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
  exact pentVertex_on_unitCircle k

theorem pentPts_isInConvexPosition : EuclideanGeometry.IsInConvexPosition pentPts := by
  apply isInConvexPosition_of_on_unitCircle
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
  exact pentVertex_on_unitCircle k

/-- Equivalence indexing `pentPts` in CCW order `0, 1, 2, 3, 4`. -/
noncomputable def pentEquiv : Fin 5 ≃ pentPts :=
  Equiv.ofBijective (fun k ↦ ⟨pentVertex k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun _ _ h ↦ pentVertex_injective (congrArg Subtype.val h),
     fun ⟨p, hp⟩ ↦ by
       rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
       exact ⟨k, rfl⟩⟩

private theorem pentEquiv_ccw : ∀ i j k : Fin 5, i < j → j < k →
    0 < orient2d (pentEquiv i).1 (pentEquiv j).1 (pentEquiv k).1 := by
  intro i j k hij hjk
  change 0 < orient2d (pentVertex i) (pentVertex j) (pentVertex k)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | (exfalso; revert hij hjk; decide)
    | (simp only [orient2d_eq_det, pentVertex, mkPoint_zero, mkPoint_one]; norm_num)

/-- Rotated CCW equivalence of `pentPts` starting at vertex `r : Fin 5`. -/
private noncomputable def pentEquivRot (r : Fin 5) : Fin 5 ≃ pentPts :=
  ({ toFun := fun i : Fin 5 ↦ i + r
     invFun := fun i : Fin 5 ↦ i - r
     left_inv := fun i ↦ add_sub_cancel_right i r
     right_inv := fun i ↦ sub_add_cancel i r } : Fin 5 ≃ Fin 5).trans pentEquiv

private theorem pentEquivRot_ccw (r : Fin 5) : ∀ i j k : Fin 5, i < j → j < k →
    0 < orient2d (pentEquivRot r i).1 (pentEquivRot r j).1 (pentEquivRot r k).1 := by
  intro i j k hij hjk
  change 0 < orient2d (pentEquiv (i + r)).1 (pentEquiv (j + r)).1 (pentEquiv (k + r)).1
  have hord : ((i + r) < (j + r) ∧ (j + r) < (k + r)) ∨
      ((j + r) < (k + r) ∧ (k + r) < (i + r)) ∨
      ((k + r) < (i + r) ∧ (i + r) < (j + r)) := by
    change ((i.1 + r.1) % 5 < (j.1 + r.1) % 5 ∧ (j.1 + r.1) % 5 < (k.1 + r.1) % 5) ∨
      ((j.1 + r.1) % 5 < (k.1 + r.1) % 5 ∧ (k.1 + r.1) % 5 < (i.1 + r.1) % 5) ∨
      ((k.1 + r.1) % 5 < (i.1 + r.1) % 5 ∧ (i.1 + r.1) % 5 < (j.1 + r.1) % 5)
    have hi := i.2; have hj := j.2; have hk := k.2; have hr := r.2
    have h1 : i.1 < j.1 := hij
    have h2 : j.1 < k.1 := hjk
    omega
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pentEquiv_ccw _ _ _ h1 h2
  · rw [orient2d_cyclic]; exact pentEquiv_ccw _ _ _ h1 h2
  · rw [← orient2d_cyclic]; exact pentEquiv_ccw _ _ _ h1 h2

/-- The fan triangulation of `pentPts` centered at vertex `r : Fin 5`. -/
noncomputable def pentTriFan (r : Fin 5) : Triangulation pentPts :=
  fanTriangulation pentPts_inGeneralPosition (by norm_num) (pentEquivRot r) (pentEquivRot_ccw r)

private theorem mem_pentTriFan_edgeFinset (r a b : Fin 5) :
    s(pentEquiv a, pentEquiv b) ∈ (pentTriFan r).edgeFinset ↔
      a ≠ b ∧
        ((a - r).1 = 0 ∨ (b - r).1 = 0 ∨ (a - r).1 + 1 = (b - r).1 ∨
          (b - r).1 + 1 = (a - r).1) := by
  have hfa : pentEquiv a = pentEquivRot r (a - r) := by
    simp [pentEquivRot, sub_add_cancel]
  have hfb : pentEquiv b = pentEquivRot r (b - r) := by
    simp [pentEquivRot, sub_add_cancel]
  rw [hfa, hfb, pentTriFan, mem_fanTriangulation_edgeFinset]
  simp only [Equiv.symm_apply_apply, ne_eq, (pentEquivRot r).injective.eq_iff, sub_left_inj]

/-- **Concrete `Δd = 0` pentagon witness (`main.tex:448`)**: on the 5-point convex pentagon
`pentPts`, the fan triangulation `pentTriFan 4` (diagonals `14, 24`) transforms to `pentTriFan 1`
(diagonals `13, 14`) via a **single edge flip** (`24 → 13` on `{1, 2, 3, 4}`), yet **both**
triangulations lie at exact parallel flip distance `2` from the target `pentTriFan 0`
(diagonals `02, 03`). Thus a single edge flip can preserve the distance (`Δd = 0`), sharpening the
informal `"alters the distance by exactly ± 1"` remark in Section 8 (`main.tex:448`). -/
theorem singleFlip_pflipDist_eq_pentagon_witness :
    ∃ (q : ConvexEmptyQuad pentPts) (hq : IsFlippableIn (pentTriFan 4) q),
      singleFlip pentPts_inGeneralPosition (pentTriFan 4) q hq = pentTriFan 1 ∧
      pflipDist pentPts_inGeneralPosition (pentTriFan 4) (pentTriFan 0) = 2 ∧
      pflipDist pentPts_inGeneralPosition (pentTriFan 1) (pentTriFan 0) = 2 := by
  classical
  -- Helper: build any `ConvexEmptyQuad pentPts` from four distinct vertices of `Fin 5`.
  let mkPQ : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ConvexEmptyQuad pentPts := fun a b c d hab hac had hbc hbd hcd ↦
    ⟨{pentEquiv a, pentEquiv b, pentEquiv c, pentEquiv d}, by
      let s : Finset pentPts := {pentEquiv a, pentEquiv b, pentEquiv c, pentEquiv d}
      have hs_card : s.card = 4 := by
        have hinj := pentEquiv.injective
        simp only [s, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
          Finset.mem_singleton, hinj.eq_iff, hab, hac, had, hbc, hbd, hcd, or_self,
          not_false_eq_true]
      let pts : Finset Point2D := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hpts_sub : pts ⊆ pentPts := fun p hp ↦ by
        rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩; exact x.2
      have hpts_isl : EuclideanGeometry.IsIslandIn pentPts pts := by
        rw [EuclideanGeometry.isIslandIn_iff]
        refine ⟨hpts_sub, Set.Subset.antisymm ?_
          (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
        rintro p ⟨hpmem, hpP⟩
        rw [Finset.mem_coe] at hpP ⊢
        by_contra hpnot
        have hsub : (pts : Set Point2D) ⊆ (pentPts : Set Point2D) \ {p} := fun x hx ↦
          ⟨hpts_sub (Finset.mem_coe.mp hx), fun hxp ↦ hpnot (hxp ▸ Finset.mem_coe.mp hx)⟩
        exact (EuclideanGeometry.isInConvexPosition_iff.mp pentPts_isInConvexPosition p hpP)
          (convexHull_mono hsub hpmem)
      exact EuclideanGeometry.isKHoleIn_iff.mpr
        ⟨hpts_sub, by rw [Finset.card_map]; exact hs_card,
          pentPts_isInConvexPosition.subset hpts_sub, hpts_isl⟩⟩
  -- Quads: `q1234 = {1,2,3,4}` (`24 ↔ 13`: `F4 → F1`),
  -- `q0124 = {0,1,2,4}` (`14 ↔ 02`: `F4 → F2`), `q0234 = {0,2,3,4}` (`24 ↔ 03`: `F2 → F0`),
  -- `q0134 = {0,1,3,4}` (`14 ↔ 03`: `F1 → F3`), `q0123 = {0,1,2,3}` (`13 ↔ 02`: `F3 → F0`).
  let q1234 := mkPQ 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let q0124 := mkPQ 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let q0234 := mkPQ 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let q0134 := mkPQ 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let q0123 := mkPQ 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq1234_bd := q1234.diagFinset_and_boundaryEdges_of_ccw rfl
    (pentEquiv_ccw 1 2 3 (by decide) (by decide)) (pentEquiv_ccw 2 3 4 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact pentEquiv_ccw 1 3 4 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact pentEquiv_ccw 1 2 4 (by decide) (by decide))
  have hq0124_bd := q0124.diagFinset_and_boundaryEdges_of_ccw rfl
    (pentEquiv_ccw 0 1 2 (by decide) (by decide)) (pentEquiv_ccw 1 2 4 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact pentEquiv_ccw 0 2 4 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact pentEquiv_ccw 0 1 4 (by decide) (by decide))
  have hq0234_bd := q0234.diagFinset_and_boundaryEdges_of_ccw rfl
    (pentEquiv_ccw 0 2 3 (by decide) (by decide)) (pentEquiv_ccw 2 3 4 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact pentEquiv_ccw 0 3 4 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact pentEquiv_ccw 0 2 4 (by decide) (by decide))
  have hq0134_bd := q0134.diagFinset_and_boundaryEdges_of_ccw rfl
    (pentEquiv_ccw 0 1 3 (by decide) (by decide)) (pentEquiv_ccw 1 3 4 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact pentEquiv_ccw 0 3 4 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact pentEquiv_ccw 0 1 4 (by decide) (by decide))
  have hq0123_bd := q0123.diagFinset_and_boundaryEdges_of_ccw rfl
    (pentEquiv_ccw 0 1 2 (by decide) (by decide)) (pentEquiv_ccw 1 2 3 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact pentEquiv_ccw 0 2 3 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact pentEquiv_ccw 0 1 3 (by decide) (by decide))
  have hfl_1234 : IsFlippableIn (pentTriFan 4) q1234 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq1234_bd.2] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rw [mem_pentTriFan_edgeFinset] <;> decide
  have hfl_0124 : IsFlippableIn (pentTriFan 4) q0124 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq0124_bd.2] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rw [mem_pentTriFan_edgeFinset] <;> decide
  have hfl_0234 : IsFlippableIn (pentTriFan 2) q0234 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq0234_bd.2] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rw [mem_pentTriFan_edgeFinset] <;> decide
  have hfl_0134 : IsFlippableIn (pentTriFan 1) q0134 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq0134_bd.2] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rw [mem_pentTriFan_edgeFinset] <;> decide
  have hfl_0123 : IsFlippableIn (pentTriFan 3) q0123 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq0123_bd.2] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rw [mem_pentTriFan_edgeFinset] <;> decide
  -- Helper: check `singleFlip (pentTriFan r₁) q hq = pentTriFan r₂` from present/absent diags.
  have hflip_eq : ∀ (r₁ r₂ : Fin 5) (q : ConvexEmptyQuad pentPts)
      (hq : IsFlippableIn (pentTriFan r₁) q) (a b c d : Fin 5),
      q.presentDiag (pentTriFan r₁) = s(pentEquiv a, pentEquiv b) →
      q.absentDiag (pentTriFan r₁) = s(pentEquiv c, pentEquiv d) →
      (∀ i j : Fin 5,
        ((s(pentEquiv i, pentEquiv j) = s(pentEquiv c, pentEquiv d) ∨
          (s(pentEquiv i, pentEquiv j) ≠ s(pentEquiv a, pentEquiv b) ∧
            s(pentEquiv i, pentEquiv j) ∈ (pentTriFan r₁).edgeFinset)) ↔
          s(pentEquiv i, pentEquiv j) ∈ (pentTriFan r₂).edgeFinset)) →
      singleFlip pentPts_inGeneralPosition (pentTriFan r₁) q hq = pentTriFan r₂ := by
    intro r₁ r₂ q hq a b c d hp ha hiff
    apply Triangulation.edgeFinset_ext
    ext e
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨i, rfl⟩ := pentEquiv.surjective x
    obtain ⟨j, rfl⟩ := pentEquiv.surjective y
    rw [singleFlip_edgeFinset, Finset.mem_insert, Finset.mem_erase, hp, ha]
    exact hiff i j
  have hpres_abs : ∀ (r : Fin 5) (q : ConvexEmptyQuad pentPts) (hq : IsFlippableIn (pentTriFan r) q)
      (e₁ e₂ : Sym2 pentPts),
      q.diagFinset = {e₁, e₂} → e₁ ∈ (pentTriFan r).edgeFinset →
      q.presentDiag (pentTriFan r) = e₁ ∧ q.absentDiag (pentTriFan r) = e₂ := by
    intro r q hq e₁ e₂ hdf he₁
    have hp : q.presentDiag (pentTriFan r) = e₁ :=
      hq.presentDiag_eq pentPts_inGeneralPosition (by rw [← q.mem_diagFinset, hdf]; simp) he₁
    have ha_mem : q.absentDiag (pentTriFan r) ∈ q.diagFinset :=
      q.mem_diagFinset.mpr (hq.absentDiag_spec pentPts_inGeneralPosition).1
    have hne := (hq.absentDiag_spec pentPts_inGeneralPosition).2.2.1
    rw [hdf, Finset.mem_insert, Finset.mem_singleton] at ha_mem
    refine ⟨hp, ?_⟩
    rcases ha_mem with ha | ha
    · exact absurd (ha.trans hp.symm) hne
    · exact ha
  have hsym_eq : ∀ a b c d : Fin 5,
      s(pentEquiv a, pentEquiv b) = s(pentEquiv c, pentEquiv d) ↔
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := fun a b c d ↦ by
    simp only [Sym2.eq_iff, pentEquiv.injective.eq_iff]
  have h41 : singleFlip pentPts_inGeneralPosition (pentTriFan 4) q1234 hfl_1234 = pentTriFan 1 := by
    have ⟨hp, ha⟩ := hpres_abs 4 q1234 hfl_1234 s(pentEquiv 2, pentEquiv 4)
      s(pentEquiv 1, pentEquiv 3) (by rw [hq1234_bd.1, Finset.pair_comm])
      (by rw [mem_pentTriFan_edgeFinset]; decide)
    exact hflip_eq 4 1 q1234 hfl_1234 2 4 1 3 hp ha fun i j ↦ by
      simp only [ne_eq, hsym_eq, mem_pentTriFan_edgeFinset]; revert i j; decide
  have h42 : singleFlip pentPts_inGeneralPosition (pentTriFan 4) q0124 hfl_0124 = pentTriFan 2 := by
    have ⟨hp, ha⟩ := hpres_abs 4 q0124 hfl_0124 s(pentEquiv 1, pentEquiv 4)
      s(pentEquiv 0, pentEquiv 2) (by rw [hq0124_bd.1, Finset.pair_comm])
      (by rw [mem_pentTriFan_edgeFinset]; decide)
    exact hflip_eq 4 2 q0124 hfl_0124 1 4 0 2 hp ha fun i j ↦ by
      simp only [ne_eq, hsym_eq, mem_pentTriFan_edgeFinset]; revert i j; decide
  have h20 : singleFlip pentPts_inGeneralPosition (pentTriFan 2) q0234 hfl_0234 = pentTriFan 0 := by
    have ⟨hp, ha⟩ := hpres_abs 2 q0234 hfl_0234 s(pentEquiv 2, pentEquiv 4)
      s(pentEquiv 0, pentEquiv 3) (by rw [hq0234_bd.1, Finset.pair_comm])
      (by rw [mem_pentTriFan_edgeFinset]; decide)
    exact hflip_eq 2 0 q0234 hfl_0234 2 4 0 3 hp ha fun i j ↦ by
      simp only [ne_eq, hsym_eq, mem_pentTriFan_edgeFinset]; revert i j; decide
  have h13 : singleFlip pentPts_inGeneralPosition (pentTriFan 1) q0134 hfl_0134 = pentTriFan 3 := by
    have ⟨hp, ha⟩ := hpres_abs 1 q0134 hfl_0134 s(pentEquiv 1, pentEquiv 4)
      s(pentEquiv 0, pentEquiv 3) (by rw [hq0134_bd.1, Finset.pair_comm])
      (by rw [mem_pentTriFan_edgeFinset]; decide)
    exact hflip_eq 1 3 q0134 hfl_0134 1 4 0 3 hp ha fun i j ↦ by
      simp only [ne_eq, hsym_eq, mem_pentTriFan_edgeFinset]; revert i j; decide
  have h30 : singleFlip pentPts_inGeneralPosition (pentTriFan 3) q0123 hfl_0123 = pentTriFan 0 := by
    have ⟨hp, ha⟩ := hpres_abs 3 q0123 hfl_0123 s(pentEquiv 1, pentEquiv 3)
      s(pentEquiv 0, pentEquiv 2) (by rw [hq0123_bd.1, Finset.pair_comm])
      (by rw [mem_pentTriFan_edgeFinset]; decide)
    exact hflip_eq 3 0 q0123 hfl_0123 1 3 0 2 hp ha fun i j ↦ by
      simp only [ne_eq, hsym_eq, mem_pentTriFan_edgeFinset]; revert i j; decide
  -- Upper bounds: `pflipDist F4 F0 ≤ 2` and `pflipDist F1 F0 ≤ 2`.
  have hd40_le : pflipDist pentPts_inGeneralPosition (pentTriFan 4) (pentTriFan 0) ≤ 2 :=
    pflipDist_le_iff.mpr (ParallelFlipReach.step (T₂ := pentTriFan 2)
      (parallelFlipStep_iff.mpr ⟨{q0124}, isValidParallelFlip_singleton hfl_0124,
        (applyParallelFlip_singleton _ _ _ _).trans h42⟩)
      (ParallelFlipReach.step (T₂ := pentTriFan 0)
        (parallelFlipStep_iff.mpr ⟨{q0234}, isValidParallelFlip_singleton hfl_0234,
          (applyParallelFlip_singleton _ _ _ _).trans h20⟩)
        (ParallelFlipReach.refl _)))
  have hd10_le : pflipDist pentPts_inGeneralPosition (pentTriFan 1) (pentTriFan 0) ≤ 2 :=
    pflipDist_le_iff.mpr (ParallelFlipReach.step (T₂ := pentTriFan 3)
      (parallelFlipStep_iff.mpr ⟨{q0134}, isValidParallelFlip_singleton hfl_0134,
        (applyParallelFlip_singleton _ _ _ _).trans h13⟩)
      (ParallelFlipReach.step (T₂ := pentTriFan 0)
        (parallelFlipStep_iff.mpr ⟨{q0123}, isValidParallelFlip_singleton hfl_0123,
          (applyParallelFlip_singleton _ _ _ _).trans h30⟩)
        (ParallelFlipReach.refl _)))
  -- Every `ConvexEmptyQuad pentPts` is one of the 5 quads omitting one vertex of `Fin 5`.
  have hquad_cases : ∀ q : ConvexEmptyQuad pentPts,
      q = q1234 ∨ q = q0124 ∨ q = q0234 ∨ q = q0134 ∨ q = q0123 := by
    intro q
    have hcard_univ : (Finset.univ : Finset pentPts).card = 5 := by
      rw [Finset.card_univ, Fintype.card_congr pentEquiv.symm, Fintype.card_fin]
    have hlt : q.verts.card < (Finset.univ : Finset pentPts).card := by
      rw [q.card_verts, hcard_univ]; norm_num
    obtain ⟨v, -, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨k, rfl⟩ := pentEquiv.surjective v
    have hcompl : ∀ w : ConvexEmptyQuad pentPts, pentEquiv k ∉ w.verts → q = w := by
      intro w hkw
      apply ConvexEmptyQuad.ext
      have hsub1 : q.verts ⊆ Finset.univ.erase (pentEquiv k) := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hx), Finset.mem_univ x⟩
      have hsub2 : w.verts ⊆ Finset.univ.erase (pentEquiv k) := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hkw (h ▸ hx), Finset.mem_univ x⟩
      have hce : (Finset.univ.erase (pentEquiv k)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
      exact (Finset.eq_of_subset_of_card_le hsub1 (by rw [q.card_verts, hce])).trans
        (Finset.eq_of_subset_of_card_le hsub2 (by rw [w.card_verts, hce])).symm
    fin_cases k
    · left; exact hcompl q1234 (by simp [q1234, mkPQ, pentEquiv.injective.eq_iff])
    · right; right; left; exact hcompl q0234 (by simp [q0234, mkPQ, pentEquiv.injective.eq_iff])
    · right; right; right; left
      exact hcompl q0134 (by simp [q0134, mkPQ, pentEquiv.injective.eq_iff])
    · right; left; exact hcompl q0124 (by simp [q0124, mkPQ, pentEquiv.injective.eq_iff])
    · right; right; right; right
      exact hcompl q0123 (by simp [q0123, mkPQ, pentEquiv.injective.eq_iff])
  -- Lower bound `¬ ParallelFlipStep F4 F0`: `s(0, 3) ∈ F0 \ F4` is not an absent diagonal of any
  -- quad flippable in `F4`!
  have hnot_step40 :
      ¬ ParallelFlipStep pentPts_inGeneralPosition (pentTriFan 4) (pentTriFan 0) := by
    intro hstep
    obtain ⟨F, hF, hEq⟩ := parallelFlipStep_iff.mp hstep
    have h03_in : s(pentEquiv 0, pentEquiv 3) ∈ (pentTriFan 0).edgeFinset := by
      rw [mem_pentTriFan_edgeFinset]; decide
    have h03_not : s(pentEquiv 0, pentEquiv 3) ∉ (pentTriFan 4).edgeFinset := by
      rw [mem_pentTriFan_edgeFinset]; decide
    rw [← hEq, applyParallelFlip_edgeFinset] at h03_in
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at h03_in
    rcases h03_in with ⟨h4, _⟩ | ⟨q, hqF, hq_abs⟩
    · exact h03_not h4
    · have hq_fl := isFlippableIn_iff.mp (hF.flippable hqF)
      have hq_diag : q.IsDiag s(pentEquiv 0, pentEquiv 3) :=
        hq_abs ▸ ((hF.flippable hqF).absentDiag_spec pentPts_inGeneralPosition).1
      rcases hquad_cases q with rfl | rfl | rfl | rfl | rfl
      · have hm := q1234.mem_diagFinset.mpr hq_diag
        rw [hq1234_bd.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hsym_eq] at hm
        revert hm; decide
      · have hm := q0124.mem_diagFinset.mpr hq_diag
        rw [hq0124_bd.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hsym_eq] at hm
        revert hm; decide
      · have h02 : s(pentEquiv 0, pentEquiv 2) ∈ (pentTriFan 4).edgeFinset :=
          hq_fl (by rw [hq0234_bd.2]; simp)
        rw [mem_pentTriFan_edgeFinset] at h02; revert h02; decide
      · have h13 : s(pentEquiv 1, pentEquiv 3) ∈ (pentTriFan 4).edgeFinset :=
          hq_fl (by rw [hq0134_bd.2]; simp)
        rw [mem_pentTriFan_edgeFinset] at h13; revert h13; decide
      · have hm := q0123.mem_diagFinset.mpr hq_diag
        rw [hq0123_bd.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hsym_eq] at hm
        revert hm; decide
  -- Lower bound `¬ ParallelFlipStep F1 F0`: `s(0, 2) ∈ F0 \ F1` is not an absent diagonal of any
  -- quad flippable in `F1`!
  have hnot_step10 :
      ¬ ParallelFlipStep pentPts_inGeneralPosition (pentTriFan 1) (pentTriFan 0) := by
    intro hstep
    obtain ⟨F, hF, hEq⟩ := parallelFlipStep_iff.mp hstep
    have h02_in : s(pentEquiv 0, pentEquiv 2) ∈ (pentTriFan 0).edgeFinset := by
      rw [mem_pentTriFan_edgeFinset]; decide
    have h02_not : s(pentEquiv 0, pentEquiv 2) ∉ (pentTriFan 1).edgeFinset := by
      rw [mem_pentTriFan_edgeFinset]; decide
    rw [← hEq, applyParallelFlip_edgeFinset] at h02_in
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at h02_in
    rcases h02_in with ⟨h1, _⟩ | ⟨q, hqF, hq_abs⟩
    · exact h02_not h1
    · have hq_fl := isFlippableIn_iff.mp (hF.flippable hqF)
      have hq_diag : q.IsDiag s(pentEquiv 0, pentEquiv 2) :=
        hq_abs ▸ ((hF.flippable hqF).absentDiag_spec pentPts_inGeneralPosition).1
      rcases hquad_cases q with rfl | rfl | rfl | rfl | rfl
      · have hm := q1234.mem_diagFinset.mpr hq_diag
        rw [hq1234_bd.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hsym_eq] at hm
        revert hm; decide
      · have h24 : s(pentEquiv 2, pentEquiv 4) ∈ (pentTriFan 1).edgeFinset :=
          hq_fl (by rw [hq0124_bd.2]; simp)
        rw [mem_pentTriFan_edgeFinset] at h24; revert h24; decide
      · have hm := q0234.mem_diagFinset.mpr hq_diag
        rw [hq0234_bd.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hsym_eq] at hm
        revert hm; decide
      · have hm := q0134.mem_diagFinset.mpr hq_diag
        rw [hq0134_bd.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hsym_eq] at hm
        revert hm; decide
      · have h03 : s(pentEquiv 3, pentEquiv 0) ∈ (pentTriFan 1).edgeFinset :=
          hq_fl (by rw [hq0123_bd.2]; simp)
        rw [mem_pentTriFan_edgeFinset] at h03; revert h03; decide
  have hd_eq_two : ∀ (r : Fin 5),
      pflipDist pentPts_inGeneralPosition (pentTriFan r) (pentTriFan 0) ≤ 2 →
      ¬ ParallelFlipStep pentPts_inGeneralPosition (pentTriFan r) (pentTriFan 0) →
      pflipDist pentPts_inGeneralPosition (pentTriFan r) (pentTriFan 0) = 2 := by
    intro r hle hns
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hle1 : pflipDist pentPts_inGeneralPosition (pentTriFan r) (pentTriFan 0) ≤ (1 : ℕ) := by
      cases hval : pflipDist pentPts_inGeneralPosition (pentTriFan r) (pentTriFan 0) with
      | top => rw [hval] at hlt; simp at hlt
      | coe k =>
        rw [hval] at hlt
        have hk : k < 2 := by exact_mod_cast hlt
        exact_mod_cast (show k ≤ 1 by omega)
    have hreach1 := pflipDist_le_iff.mp hle1
    exact hns (parallelFlipReach_one_iff.mp hreach1)
  exact ⟨q1234, hfl_1234, h41, hd_eq_two 4 hd40_le hnot_step40, hd_eq_two 1 hd10_le hnot_step10⟩

end Papers.arxiv_2603_22456
