module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Sym.Sym2
public import PaperLib.Geometry.Euclidean.PointVisibility.Basic

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Greedy Triangulation, and Blocker Property

Core geometric and graph-theoretic definitions for the formalization of
Prosenjit Bose, Jean Lou de Carufel, Anil Maheshwari, Bobby Miraftab, Michiel Smid,
and Leonidas Theocharous, *On the Spanning Ratio of the Greedy Triangulation for Convex
Point Sets* (`arXiv:2608.09854`, Section 2 `sec:prelim`).

## Main definitions

* `Point`: planar Euclidean points `EuclideanSpace ℝ (Fin 2)`.
* `orient`: signed twice-area orientation determinant of three planar points.
* `SegmentsCross`, `sym2Cross`: proper crossing of two segments (intersecting relative interiors).
* `IsGreedyOrder`, `greedyEdgesList`, `greedyTriangulation`: deterministic greedy triangulation
  built by processing candidate segments in nondecreasing order of Euclidean length.
* `chainLength`, `walkLength`, `graphDist`, `IsTSpanner`: polygonal path length, shortest-path
  graph distance, and `t`-spanner property.
* `kappaGT`: the explicit spanning-ratio constant `6 + 72/17 + √2 + 2√(9 + 144/289) < 17.814`.

## Main results

* `exists_isGreedyOrder`: every finite planar point set admits a greedy edge ordering.
* `greedyTriangulation_noncrossing`: distinct edges of the greedy triangulation do not cross.
* `greedyTriangulation_exists_blocker` (Observation `obs:blocker`): every non-edge of the greedy
  triangulation is crossed by an edge of the triangulation of at most its length.
* `mem_greedyTriangulation_of_not_cross_any`: every candidate segment crossing no other candidate
  segment belongs to the greedy triangulation.
* `kappaGT_lt`, `kappaGT_lt_eighteen`, `sqrt_290_lt_kappaGT`, `per_Q2_coeff_lt_kappaGT`:
  numerical inequalities for `kappaGT`.
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-! ### Planar points and coordinate helpers -/

/-- Planar Euclidean points `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def mkPt (x y : ℝ) : Point := WithLp.toLp 2 ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by
  unfold mkPt; rfl

@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by
  unfold mkPt; rfl

/-- Coordinate extensionality for planar points. -/
theorem point_ext {a b : Point} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Squared Euclidean distance formula in `ℝ²`. -/
theorem dist_sq_eq (a b : Point) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Horizontal separation is at most Euclidean distance. -/
theorem abs_sub_zero_le_dist (a b : Point) : |a 0 - b 0| ≤ dist a b := by
  have h1 : |a 0 - b 0| ^ 2 ≤ dist a b ^ 2 := by
    rw [sq_abs, dist_sq_eq]; nlinarith [sq_nonneg (a 1 - b 1)]
  nlinarith [abs_nonneg (a 0 - b 0), dist_nonneg (x := a) (y := b)]

/-- Vertical separation is at most Euclidean distance. -/
theorem abs_sub_one_le_dist (a b : Point) : |a 1 - b 1| ≤ dist a b := by
  have h1 : |a 1 - b 1| ^ 2 ≤ dist a b ^ 2 := by
    rw [sq_abs, dist_sq_eq]; nlinarith [sq_nonneg (a 0 - b 0)]
  nlinarith [abs_nonneg (a 1 - b 1), dist_nonneg (x := a) (y := b)]

/-- Euclidean distance is at most the `L¹` (Manhattan) distance. -/
theorem dist_le_abs_add_abs (a b : Point) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  have h1 : dist a b ^ 2 ≤ (|a 0 - b 0| + |a 1 - b 1|) ^ 2 := by
    rw [dist_sq_eq]
    have h0 : |a 0 - b 0| ^ 2 = (a 0 - b 0) ^ 2 := sq_abs _
    have h2 : |a 1 - b 1| ^ 2 = (a 1 - b 1) ^ 2 := sq_abs _
    nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]
  nlinarith [dist_nonneg (x := a) (y := b), abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1)]

/-! ### Orientation determinant and non-collinearity -/

/-- Twice the signed area of triangle `(a, b, c)` in `ℝ²`: positive iff `(a, b, c)` is
counterclockwise. -/
def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Coordinate expansion of `orient`. -/
theorem orient_eq (a b c : Point) :
    orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rfl

/-- Convex combination linearity of `orient` in the third argument. -/
theorem orient_convex_combo_right (a b u v : Point) {r s : ℝ} (hrs : r + s = 1) :
    orient a b (r • u + s • v) = r * orient a b u + s * orient a b v := by
  have hs : s = 1 - r := by linarith
  rw [hs]
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem orient_self_left (a b : Point) : orient a a b = 0 := by
  simp [orient]

@[simp] theorem orient_self_mid (a b : Point) : orient a b b = 0 := by
  simp only [orient]; ring

@[simp] theorem orient_self_right (a b : Point) : orient a b a = 0 := by
  simp [orient]

/-- Cyclic invariance of `orient`. -/
theorem orient_cycle (a b c : Point) : orient a b c = orient b c a := by
  simp only [orient]; ring

/-- Swapping the last two arguments negates `orient`. -/
theorem orient_swap_bc (a b c : Point) : orient a c b = -orient a b c := by
  simp only [orient]; ring

/-- Swapping the first two arguments negates `orient`. -/
theorem orient_swap_ab (a b c : Point) : orient b a c = -orient a b c := by
  simp only [orient]; ring

/-- Swapping the first and last arguments negates `orient`. -/
theorem orient_swap_ac (a b c : Point) : orient c b a = -orient a b c := by
  simp only [orient]; ring

/-- Affine linearity of `orient` in the third argument along `AffineMap.lineMap`. -/
theorem orient_lineMap_right (a b c d : Point) (t : ℝ) :
    orient a b (AffineMap.lineMap c d t) =
      (1 - t) * orient a b c + t * orient a b d := by
  simp only [orient, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Translation invariance of `orient`. -/
theorem orient_add_const (a b c v : Point) : orient (a + v) (b + v) (c + v) = orient a b c := by
  simp only [orient, PiLp.add_apply]; ring

/-- `orient a b c = 0` iff `{a, b, c}` is collinear in `ℝ²`. -/
theorem orient_eq_zero_iff_collinear (a b c : Point) :
    orient a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set Point) := by
  constructor
  · intro h
    rw [collinear_iff_of_mem (mem_insert a _)]
    by_cases hab : b = a
    · refine ⟨c - a, fun p hp ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b - a, fun p hp ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hab (point_ext (by linarith [h0.1]) (by linarith [h0.2]))
        have h' : (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) := by
          unfold orient at h; linarith
        rcases hne with hx | hy
        · refine ⟨(p 0 - a 0) / (b 0 - a 0), point_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hx]; ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hx]; linarith
        · refine ⟨(p 1 - a 1) / (b 1 - a 1), point_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hy]; linarith
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hy]; ring
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨x₀, v, hv⟩
    obtain ⟨ta, hta⟩ := hv a (by simp)
    obtain ⟨tb, htb⟩ := hv b (by simp)
    obtain ⟨tc, htc⟩ := hv c (by simp)
    simp only [vadd_eq_add] at hta htb htc
    simp only [orient, hta, htb, htc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- No three distinct points of a finite set in convex position are collinear, so their
orientation determinant is nonzero. -/
theorem orient_ne_zero_of_isInConvexPosition {P : Finset Point}
    (hP : EuclideanGeometry.IsInConvexPosition P) {a b c : Point}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient a b c ≠ 0 := by
  intro h0
  have hcol : Collinear ℝ ({a, b, c} : Set Point) := (orient_eq_zero_iff_collinear a b c).mp h0
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨x₀, v, hv⟩
  obtain ⟨ta, hta⟩ := hv a (by simp)
  obtain ⟨tb, htb⟩ := hv b (by simp)
  obtain ⟨tc, htc⟩ := hv c (by simp)
  have hmid : ∀ (p q r : Point), p ∈ P → q ∈ P → r ∈ P → p ≠ q → p ≠ r → q ≠ r →
      ∀ tp tq tr : ℝ, p = tp • v +ᵥ x₀ → q = tq • v +ᵥ x₀ → r = tr • v +ᵥ x₀ →
      tp ≤ tq → tq ≤ tr → False := by
    intro p q r hp hq hr hpq hpr hqr tp tq tr hpe hqe hre h1 h2
    have hlt : tp < tr := lt_of_le_of_ne (h1.trans h2) fun heq ↦ hpr (by rw [hpe, hre, heq])
    have hd : 0 < tr - tp := sub_pos.mpr hlt
    let s : ℝ := (tq - tp) / (tr - tp)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr h1) hd.le
    have hs1 : s ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right h2 tp)
    have hseg : q ∈ segment ℝ p r := by
      rw [segment_eq_image]
      refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
      have hst : (1 - s) * tp + s * tr = tq := by dsimp [s]; field_simp [hd.ne']; ring
      calc (1 - s) • p + s • r
          = (1 - s) • (tp • v + x₀) + s • (tr • v + x₀) := by rw [hpe, hre]; rfl
        _ = ((1 - s) * tp + s * tr) • v + ((1 - s) + s) • x₀ := by
            simp only [smul_add, add_smul, mul_smul]; abel
        _ = tq • v + x₀ := by rw [hst, sub_add_cancel, one_smul]
        _ = q := hqe.symm
    have hch : q ∈ convexHull ℝ ((P : Set Point) \ {q}) := by
      rw [← convexHull_pair p r] at hseg
      refine convexHull_mono (fun z hz ↦ ?_) hseg
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, Finset.mem_coe] at hz ⊢
      rcases hz with rfl | rfl
      · exact ⟨hp, hpq⟩
      · exact ⟨hr, hqr.symm⟩
    exact EuclideanGeometry.isInConvexPosition_iff.mp hP q hq hch
  rcases le_total ta tb with h1 | h1 <;>
    rcases le_total tb tc with h2 | h2 <;>
    rcases le_total ta tc with h3 | h3
  · exact hmid a b c ha hb hc hab hac hbc ta tb tc hta htb htc h1 h2
  · exact hmid c a b hc ha hb hac.symm hbc.symm hab tc ta tb htc hta htb h3 h1
  · exact hmid a c b ha hc hb hac hab hbc.symm ta tc tb hta htc htb h3 h2
  · exact hmid c a b hc ha hb hac.symm hbc.symm hab tc ta tb htc hta htb h3 h1
  · exact hmid b a c hb ha hc hab.symm hbc hac tb ta tc htb hta htc h1 h3
  · exact hmid b c a hb hc ha hbc hab.symm hac.symm tb tc ta htb htc hta h2 h3
  · exact hmid b a c hb ha hc hab.symm hbc hac tb ta tc htb hta htc h1 h3
  · exact hmid c b a hc hb ha hbc.symm hac.symm hab.symm tc tb ta htc htb hta h2 h1

/-! ### Segment crossing -/

/-- Two planar segments `ab` and `cd` *cross* when their relative interiors (`openSegment`)
intersect. -/
def SegmentsCross (a b c d : Point) : Prop :=
  (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty

/-- Characterization of `SegmentsCross`. -/
theorem segmentsCross_iff (a b c d : Point) :
    SegmentsCross a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by rfl

/-- Symmetry of segment crossing. -/
theorem SegmentsCross.symm {a b c d : Point} (h : SegmentsCross a b c d) :
    SegmentsCross c d a b := by
  simpa only [SegmentsCross, inter_comm] using h

/-- Reversing the first segment preserves crossing. -/
theorem SegmentsCross.swap_left {a b c d : Point} (h : SegmentsCross a b c d) :
    SegmentsCross b a c d := by
  simpa only [SegmentsCross, openSegment_symm] using h

/-- Reversing the second segment preserves crossing. -/
theorem SegmentsCross.swap_right {a b c d : Point} (h : SegmentsCross a b c d) :
    SegmentsCross a b d c :=
  h.symm.swap_left.symm

/-- Crossing predicate lifted to unordered pairs `Sym2 Point`. -/
def sym2Cross : Sym2 Point → Sym2 Point → Prop :=
  Sym2.lift₂
    ⟨SegmentsCross, fun _ _ _ _ ↦
      ⟨propext ⟨SegmentsCross.swap_left, SegmentsCross.swap_left⟩,
       propext ⟨SegmentsCross.swap_right, SegmentsCross.swap_right⟩⟩⟩

@[simp] theorem sym2Cross_mk (a b c d : Point) :
    sym2Cross s(a, b) s(c, d) ↔ SegmentsCross a b c d := by
  unfold sym2Cross; rfl

/-- Symmetry of `sym2Cross`. -/
theorem sym2Cross_symm {e₁ e₂ : Sym2 Point} (h : sym2Cross e₁ e₂) : sym2Cross e₂ e₁ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  exact SegmentsCross.symm ((sym2Cross_mk a b c d).mp h)

/-- Euclidean length of an unordered segment `s(a, b)`. -/
noncomputable def sym2Len : Sym2 Point → ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩

@[simp] theorem sym2Len_mk (a b : Point) : sym2Len s(a, b) = dist a b := by
  unfold sym2Len; rfl

/-- Segment length is nonnegative. -/
theorem sym2Len_nonneg (e : Sym2 Point) : 0 ≤ sym2Len e := by
  induction e using Sym2.ind with | _ a b =>
  rw [sym2Len_mk]
  exact dist_nonneg (x := a) (y := b)

/-- Strict opposite orientation signs on both lines imply that two segments cross. -/
theorem segmentsCross_of_orient_signs {a b c d : Point}
    (hab : orient a b c * orient a b d < 0)
    (hcd : orient c d a * orient c d b < 0) :
    SegmentsCross a b c d := by
  have h1 : orient a b c ≠ orient a b d := by
    intro heq; rw [heq] at hab; linarith [sq_nonneg (orient a b d)]
  have h2 : orient c d a ≠ orient c d b := by
    intro heq; rw [heq] at hcd; linarith [sq_nonneg (orient c d b)]
  let t : ℝ := orient a b c / (orient a b c - orient a b d)
  let s : ℝ := orient c d a / (orient c d a - orient c d b)
  have ht_pos : 0 < t := by
    dsimp only [t]
    rcases lt_or_gt_of_ne (show orient a b c ≠ 0 by intro h; simp [h] at hab) with hc | hc
    · have hd : 0 < orient a b d := by nlinarith
      exact div_pos_of_neg_of_neg hc (by linarith)
    · have hd : orient a b d < 0 := by nlinarith
      exact div_pos hc (by linarith)
  have ht_lt : t < 1 := by
    dsimp only [t]
    rcases lt_or_gt_of_ne (show orient a b c ≠ 0 by intro h; simp [h] at hab) with hc | hc
    · have hd : 0 < orient a b d := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hd : orient a b d < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  have hs_pos : 0 < s := by
    dsimp only [s]
    rcases lt_or_gt_of_ne (show orient c d a ≠ 0 by intro h; simp [h] at hcd) with ha | ha
    · have hb : 0 < orient c d b := by nlinarith
      exact div_pos_of_neg_of_neg ha (by linarith)
    · have hb : orient c d b < 0 := by nlinarith
      exact div_pos ha (by linarith)
  have hs_lt : s < 1 := by
    dsimp only [s]
    rcases lt_or_gt_of_ne (show orient c d a ≠ 0 by intro h; simp [h] at hcd) with ha | ha
    · have hb : 0 < orient c d b := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hb : orient c d b < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  have hden_ne : orient a b c - orient a b d ≠ 0 := sub_ne_zero.mpr h1
  have hden2_ne : orient c d a - orient c d b ≠ 0 := sub_ne_zero.mpr h2
  have hpt : AffineMap.lineMap a b s = AffineMap.lineMap c d t := by
    refine point_ext ?_ ?_
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [s, t]
      field_simp [hden_ne, hden2_ne]
      simp only [orient]
      ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [s, t]
      field_simp [hden_ne, hden2_ne]
      simp only [orient]
      ring
  refine ⟨AffineMap.lineMap a b s, ?_, ?_⟩
  · rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs_pos, hs_lt⟩, rfl⟩
  · rw [hpt, openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht_pos, ht_lt⟩, rfl⟩

/-- If `c` and `d` lie on the same closed side of line `ab` and not both on the line,
then `ab` and `cd` do not cross. -/
theorem not_segmentsCross_of_orient_nonneg {a b c d : Point}
    (hc : 0 ≤ orient a b c) (hd : 0 ≤ orient a b d)
    (hpos : 0 < orient a b c ∨ 0 < orient a b d) :
    ¬ SegmentsCross a b c d := by
  rintro ⟨p, hp1, hp2⟩
  rw [openSegment_eq_image_lineMap] at hp1 hp2
  rcases hp1 with ⟨s, _, rfl⟩
  rcases hp2 with ⟨t, ⟨ht0, ht1⟩, hp⟩
  have h0 : orient a b (AffineMap.lineMap a b s) = 0 := by
    rw [orient_lineMap_right, orient_self_right, orient_self_mid]; ring
  rw [← hp, orient_lineMap_right] at h0
  rcases hpos with hc' | hd'
  · nlinarith
  · nlinarith

/-- Symmetric version for the negative side of line `ab`. -/
theorem not_segmentsCross_of_orient_nonpos {a b c d : Point}
    (hc : orient a b c ≤ 0) (hd : orient a b d ≤ 0)
    (hneg : orient a b c < 0 ∨ orient a b d < 0) :
    ¬ SegmentsCross a b c d := by
  intro h
  have h' : SegmentsCross b a c d := h.swap_left
  refine not_segmentsCross_of_orient_nonneg ?_ ?_ ?_ h'
  · rw [orient_swap_ab]; linarith
  · rw [orient_swap_ab]; linarith
  · rcases hneg with h1 | h2
    · left; rw [orient_swap_ab]; linarith
    · right; rw [orient_swap_ab]; linarith

/-! ### Greedy triangulation and Observation `obs:blocker` -/

/-- A list `L` is a valid greedy edge order for a finite point set `P` if it lists every
non-diagonal unordered pair of points in `P` exactly once in nondecreasing order of Euclidean
length. -/
def IsGreedyOrder (P : Finset Point) (L : List (Sym2 Point)) : Prop :=
  L.Nodup ∧
    (∀ e, e ∈ L ↔ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ e = s(a, b)) ∧
    L.Pairwise (fun e₁ e₂ ↦ sym2Len e₁ ≤ sym2Len e₂)

/-- Every finite point set `P` admits at least one greedy edge ordering. -/
theorem exists_isGreedyOrder (P : Finset Point) : ∃ L, IsGreedyOrder P L := by
  classical
  let E : Finset (Sym2 Point) := P.sym2.filter (fun e ↦ ¬ e.IsDiag)
  let L : List (Sym2 Point) := E.toList.mergeSort (fun e₁ e₂ ↦ decide (sym2Len e₁ ≤ sym2Len e₂))
  refine ⟨L, ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList E)
  · intro e
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_sym2_iff]
    constructor
    · intro ⟨hmem, hnd⟩
      induction e using Sym2.ind with | _ a b =>
      refine ⟨a, hmem a (Sym2.mem_mk_left a b), b, hmem b (Sym2.mem_mk_right a b), ?_, rfl⟩
      intro hab; exact hnd (by simp [hab])
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      refine ⟨fun x hx ↦ ?_, by simpa [Sym2.mk_isDiag_iff] using hab⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact hb
  · have hp := List.pairwise_mergeSort (l := E.toList)
      (le := fun e₁ e₂ ↦ decide (sym2Len e₁ ≤ sym2Len e₂))
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (sym2Len a) (sym2Len b) with h | h
        · left; exact decide_eq_true h
        · right; exact decide_eq_true h)
    exact hp.imp (fun h ↦ of_decide_eq_true h)

/-- Single greedy step: insert `e` into `acc` iff `e` crosses no edge already in `acc`. -/
private noncomputable def greedyInsert (acc : Finset (Sym2 Point)) (e : Sym2 Point) :
    Finset (Sym2 Point) := by
  classical
  exact if ∀ e' ∈ acc, ¬ sym2Cross e e' then insert e acc else acc

/-- Process a list of candidate segments greedily starting from an initial edge set `acc`. -/
private noncomputable def greedyFold (acc : Finset (Sym2 Point)) (L : List (Sym2 Point)) :
    Finset (Sym2 Point) :=
  L.foldl greedyInsert acc

/-- The set of undirected edges produced by running the greedy triangulation algorithm on
candidate list `L`. -/
noncomputable def greedyEdgesList (L : List (Sym2 Point)) : Finset (Sym2 Point) :=
  greedyFold ∅ L

private lemma subset_greedyInsert (acc : Finset (Sym2 Point)) (e : Sym2 Point) :
    acc ⊆ greedyInsert acc e := by
  classical
  unfold greedyInsert
  split_ifs
  · exact Finset.subset_insert e acc
  · exact Finset.Subset.rfl

private lemma subset_greedyFold (acc : Finset (Sym2 Point)) (L : List (Sym2 Point)) :
    acc ⊆ greedyFold acc L := by
  induction L generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons e t ih =>
    exact (subset_greedyInsert acc e).trans (ih (greedyInsert acc e))

private lemma mem_greedyFold_imp (acc : Finset (Sym2 Point)) (L : List (Sym2 Point))
    {e : Sym2 Point} (he : e ∈ greedyFold acc L) : e ∈ acc ∨ e ∈ L := by
  induction L generalizing acc with
  | nil => left; exact he
  | cons x t ih =>
    rcases ih (greedyInsert acc x) he with h1 | h2
    · classical
      unfold greedyInsert at h1
      split_ifs at h1 with hc
      · rcases Finset.mem_insert.mp h1 with rfl | hacc
        · right; exact List.mem_cons_self
        · left; exact hacc
      · left; exact h1
    · right; exact List.mem_cons_of_mem x h2

private lemma greedyFold_noncrossing (acc : Finset (Sym2 Point)) (L : List (Sym2 Point))
    (hacc : ∀ e₁ ∈ acc, ∀ e₂ ∈ acc, e₁ ≠ e₂ → ¬ sym2Cross e₁ e₂) :
    ∀ e₁ ∈ greedyFold acc L, ∀ e₂ ∈ greedyFold acc L, e₁ ≠ e₂ → ¬ sym2Cross e₁ e₂ := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons x t ih =>
    apply ih
    intro e₁ he₁ e₂ he₂ hne
    classical
    unfold greedyInsert at he₁ he₂
    split_ifs at he₁ he₂ with hc
    · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2
      · exact (hne rfl).elim
      · exact hc e₂ h2
      · exact fun h ↦ hc e₁ h1 (sym2Cross_symm h)
      · exact hacc e₁ h1 e₂ h2 hne
    · exact hacc e₁ he₁ e₂ he₂ hne

private lemma greedyFold_blocker (acc : Finset (Sym2 Point)) (L : List (Sym2 Point))
    (hpair : L.Pairwise (fun e₁ e₂ ↦ sym2Len e₁ ≤ sym2Len e₂))
    (hacc_len : ∀ e' ∈ acc, ∀ e ∈ L, sym2Len e' ≤ sym2Len e)
    {e : Sym2 Point} (heL : e ∈ L) (henot : e ∉ greedyFold acc L) :
    ∃ e' ∈ greedyFold acc L, sym2Cross e' e ∧ sym2Len e' ≤ sym2Len e := by
  induction L generalizing acc with
  | nil => cases heL
  | cons x t ih =>
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp heL with rfl | het
    · have hnotins : e ∉ greedyInsert acc e := fun h ↦
        henot (subset_greedyFold (greedyInsert acc e) t h)
      classical
      unfold greedyInsert at hnotins
      have hex : ∃ e' ∈ acc, sym2Cross e e' := by
        by_contra hno
        push Not at hno
        split_ifs at hnotins
        exact hnotins (Finset.mem_insert_self e acc)
      rcases hex with ⟨e', he'acc, hcross⟩
      refine ⟨e', subset_greedyFold (greedyInsert acc e) t (subset_greedyInsert acc e he'acc),
        sym2Cross_symm hcross, hacc_len e' he'acc e List.mem_cons_self⟩
    · apply ih (greedyInsert acc x) hpair.2 _ het henot
      intro e' he' y hy
      classical
      unfold greedyInsert at he'
      split_ifs at he' with hc
      · rcases Finset.mem_insert.mp he' with rfl | h1
        · exact hpair.1 y hy
        · exact hacc_len e' h1 y (List.mem_cons_of_mem x hy)
      · exact hacc_len e' he' y (List.mem_cons_of_mem x hy)

/-- The greedy triangulation `SimpleGraph` on `Point` supported on `P` for greedy edge order `L`. -/
noncomputable def greedyTriangulation (P : Finset Point) (L : List (Sym2 Point)) :
    SimpleGraph Point where
  Adj u v := u ∈ P ∧ v ∈ P ∧ u ≠ v ∧ s(u, v) ∈ greedyEdgesList L
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by simpa only [Sym2.eq_swap] using h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Adjacency characterization for `greedyTriangulation`. -/
theorem greedyTriangulation_adj_iff {P : Finset Point} {L : List (Sym2 Point)} {u v : Point} :
    (greedyTriangulation P L).Adj u v ↔
      u ∈ P ∧ v ∈ P ∧ u ≠ v ∧ s(u, v) ∈ greedyEdgesList L := by rfl

theorem greedyTriangulation_adj_mem_left {P : Finset Point} {L : List (Sym2 Point)}
    {u v : Point} (h : (greedyTriangulation P L).Adj u v) : u ∈ P := h.1

theorem greedyTriangulation_adj_mem_right {P : Finset Point} {L : List (Sym2 Point)}
    {u v : Point} (h : (greedyTriangulation P L).Adj u v) : v ∈ P := h.2.1

theorem greedyTriangulation_adj_ne {P : Finset Point} {L : List (Sym2 Point)}
    {u v : Point} (h : (greedyTriangulation P L).Adj u v) : u ≠ v := h.2.2.1

private lemma sym2Map_injective {f : Point → Point} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  change s(f a, f b) = s(f c, f d) at h
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma sym2Cross_map {f : Point → Point}
    (hcross : ∀ a b c d, SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d)
    (e₁ e₂ : Sym2 Point) :
    sym2Cross (Sym2.map f e₁) (Sym2.map f e₂) ↔ sym2Cross e₁ e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  change sym2Cross s(f a, f b) s(f c, f d) ↔ sym2Cross s(a, b) s(c, d)
  simp only [sym2Cross_mk]
  exact hcross a b c d

private lemma sym2Len_map {f : Point → Point}
    (hdist : ∀ p q, dist (f p) (f q) = dist p q) (e : Sym2 Point) :
    sym2Len (Sym2.map f e) = sym2Len e := by
  induction e using Sym2.ind with | _ a b =>
  change sym2Len s(f a, f b) = sym2Len s(a, b)
  simp only [sym2Len_mk]
  exact hdist a b

private lemma greedyInsert_image {f : Point → Point}
    (hcross : ∀ a b c d, SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d)
    (acc : Finset (Sym2 Point)) (e : Sym2 Point) :
    greedyInsert (acc.image (Sym2.map f)) (Sym2.map f e) =
      (greedyInsert acc e).image (Sym2.map f) := by
  classical
  unfold greedyInsert
  have hiff : (∀ e' ∈ acc.image (Sym2.map f), ¬ sym2Cross (Sym2.map f e) e') ↔
      (∀ e' ∈ acc, ¬ sym2Cross e e') := by
    constructor
    · intro h e' he'
      have h1 := h (Sym2.map f e') (Finset.mem_image_of_mem _ he')
      rwa [sym2Cross_map hcross] at h1
    · intro h e' he'
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
      rw [sym2Cross_map hcross]
      exact h e₀ he₀
  split_ifs with h1 h2 h2
  · rw [Finset.image_insert]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

private lemma greedyFold_image {f : Point → Point}
    (hcross : ∀ a b c d, SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d)
    (acc : Finset (Sym2 Point)) (L : List (Sym2 Point)) :
    greedyFold (acc.image (Sym2.map f)) (L.map (Sym2.map f)) =
      (greedyFold acc L).image (Sym2.map f) := by
  induction L generalizing acc with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, greedyFold, List.foldl_cons] at ih ⊢
    rw [greedyInsert_image hcross, ih]

/-- Injective crossing-preserving maps commute with `greedyEdgesList`. -/
theorem mem_greedyEdgesList_map {f : Point → Point} (hf : Function.Injective f)
    (hcross : ∀ a b c d, SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d)
    (L : List (Sym2 Point)) (e : Sym2 Point) :
    Sym2.map f e ∈ greedyEdgesList (L.map (Sym2.map f)) ↔ e ∈ greedyEdgesList L := by
  classical
  have hfold := greedyFold_image hcross ∅ L
  simp only [Finset.image_empty] at hfold
  change Sym2.map f e ∈ greedyFold ∅ (L.map (Sym2.map f)) ↔ e ∈ greedyFold ∅ L
  rw [hfold, Finset.mem_image]
  constructor
  · rintro ⟨e', he', heq⟩
    exact sym2Map_injective hf heq ▸ he'
  · intro he
    exact ⟨e, he, rfl⟩

/-- Distance-preserving injective maps preserve `IsGreedyOrder`. -/
theorem isGreedyOrder_map {f : Point → Point} (hf : Function.Injective f)
    (hdist : ∀ p q, dist (f p) (f q) = dist p q)
    {P : Finset Point} {L : List (Sym2 Point)} (hL : IsGreedyOrder P L) :
    IsGreedyOrder (P.image f) (L.map (Sym2.map f)) := by
  classical
  refine ⟨hL.1.map (sym2Map_injective hf), fun e ↦ ?_, ?_⟩
  · constructor
    · intro he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := (hL.2.1 e₀).mp he₀
      exact ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun h ↦ hab (hf h), rfl⟩
    · rintro ⟨fa, hfa, fb, hfb, hne, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hfa
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hfb
      have hab : a ≠ b := fun h ↦ hne (congrArg f h)
      exact List.mem_map.mpr ⟨s(a, b), (hL.2.1 s(a, b)).mpr ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
  · rw [List.pairwise_map]
    exact hL.2.2.imp fun {e₁ e₂} hle ↦ by simpa only [sym2Len_map hdist] using hle

/-- Injective crossing-preserving maps preserve adjacency in `greedyTriangulation`. -/
theorem greedyTriangulation_adj_map {f : Point → Point} (hf : Function.Injective f)
    (hcross : ∀ a b c d, SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d)
    {P : Finset Point} {L : List (Sym2 Point)} {u v : Point} :
    (greedyTriangulation (P.image f) (L.map (Sym2.map f))).Adj (f u) (f v) ↔
      (greedyTriangulation P L).Adj u v := by
  classical
  simp only [greedyTriangulation_adj_iff]
  have hmem : ∀ x, f x ∈ P.image f ↔ x ∈ P := fun x ↦
    ⟨fun h ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h; exact hf hyx ▸ hy,
     fun h ↦ Finset.mem_image_of_mem f h⟩
  have hne : (f u ≠ f v) ↔ u ≠ v := not_congr hf.eq_iff
  have hedge : s(f u, f v) ∈ greedyEdgesList (L.map (Sym2.map f)) ↔ s(u, v) ∈ greedyEdgesList L :=
    mem_greedyEdgesList_map hf hcross L s(u, v)
  rw [hmem u, hmem v, hne, hedge]

/-- Planarity of the greedy triangulation: no two distinct edges cross. -/
theorem greedyTriangulation_noncrossing (P : Finset Point) (L : List (Sym2 Point))
    {a b c d : Point} (hab : (greedyTriangulation P L).Adj a b)
    (hcd : (greedyTriangulation P L).Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    ¬ SegmentsCross a b c d := by
  have h := greedyFold_noncrossing ∅ L (fun _ h ↦ by simp at h)
    s(a, b) hab.2.2.2 s(c, d) hcd.2.2.2 hne
  exact fun hc ↦ h ((sym2Cross_mk a b c d).mpr hc)

/-- **Observation `obs:blocker`**: If `ab` is a segment with endpoints in `P` and `ab ∉ E(T)`,
then there exists an edge `pq ∈ E(T)` crossing `ab` with `dist p q ≤ dist a b`. -/
theorem greedyTriangulation_exists_blocker {P : Finset Point} {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) {a b : Point} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hnot : ¬ (greedyTriangulation P L).Adj a b) :
    ∃ p ∈ P, ∃ q ∈ P, (greedyTriangulation P L).Adj p q ∧
      SegmentsCross p q a b ∧ dist p q ≤ dist a b := by
  have heL : s(a, b) ∈ L := (hL.2.1 s(a, b)).mpr ⟨a, ha, b, hb, hab, rfl⟩
  have henot : s(a, b) ∉ greedyEdgesList L := fun hmem ↦ hnot ⟨ha, hb, hab, hmem⟩
  obtain ⟨e', he'mem, hcross, hlen⟩ :=
    greedyFold_blocker ∅ L hL.2.2 (fun _ h ↦ by simp at h) heL henot
  have he'L : e' ∈ L := (mem_greedyFold_imp ∅ L he'mem).resolve_left (by simp)
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := (hL.2.1 e').mp he'L
  exact ⟨p, hp, q, hq, ⟨hp, hq, hpq, he'mem⟩, (sym2Cross_mk p q a b).mp hcross,
    by simpa only [sym2Len_mk] using hlen⟩

/-- Any candidate segment of `P` that crosses no other candidate segment of `P` belongs to
the greedy triangulation. -/
theorem mem_greedyTriangulation_of_not_cross_any {P : Finset Point} {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) {a b : Point} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hnc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → s(p, q) ≠ s(a, b) → ¬ SegmentsCross a b p q) :
    (greedyTriangulation P L).Adj a b := by
  refine ⟨ha, hb, hab, ?_⟩
  have heL : s(a, b) ∈ L := (hL.2.1 s(a, b)).mpr ⟨a, ha, b, hb, hab, rfl⟩
  have haux : ∀ (acc : Finset (Sym2 Point)) (M : List (Sym2 Point)),
      M.Nodup → s(a, b) ∈ M → (∀ e' ∈ acc, e' ≠ s(a, b) ∧ ¬ sym2Cross s(a, b) e') →
      (∀ e' ∈ M, e' ≠ s(a, b) → ¬ sym2Cross s(a, b) e') → s(a, b) ∈ greedyFold acc M := by
    intro acc M
    induction M generalizing acc with
    | nil => intro _ h; cases h
    | cons x t ih =>
      intro hnd hm hacc hM
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with hxe | ht
      · subst hxe
        change s(a, b) ∈ greedyFold (greedyInsert acc s(a, b)) t
        apply subset_greedyFold
        classical
        unfold greedyInsert
        split_ifs with hc
        · exact Finset.mem_insert_self s(a, b) acc
        · exact absurd (fun e' he' ↦ (hacc e' he').2) hc
      · have hne : x ≠ s(a, b) := fun h ↦ hnd.1 (h ▸ ht)
        apply ih (greedyInsert acc x) hnd.2 ht _ (fun e' he' ↦ hM e' (List.mem_cons_of_mem x he'))
        intro e' he'
        classical
        unfold greedyInsert at he'
        split_ifs at he' with hc
        · rcases Finset.mem_insert.mp he' with rfl | h1
          · exact ⟨hne, hM e' List.mem_cons_self hne⟩
          · exact hacc e' h1
        · exact hacc e' he'
  refine haux ∅ L hL.1 heL (fun _ h ↦ by simp at h) fun e' he' hne ↦ ?_
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := (hL.2.1 e').mp he'
  exact fun hc ↦ hnc p hp q hq hpq hne ((sym2Cross_mk a b p q).mp hc)

/-! ### Polygonal chains, walk lengths, graph distances, and `kappaGT` -/

/-- Euclidean length of a polygonal chain `γ = [v₀, v₁, ..., vₖ]`. -/
noncomputable def chainLength : List Point → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => dist a b + chainLength (b :: t)

@[simp] theorem chainLength_nil : chainLength [] = 0 := by
  unfold chainLength; rfl

@[simp] theorem chainLength_singleton (a : Point) : chainLength [a] = 0 := by
  unfold chainLength; rfl

@[simp] theorem chainLength_cons_cons (a b : Point) (t : List Point) :
    chainLength (a :: b :: t) = dist a b + chainLength (b :: t) := by rfl

theorem chainLength_pair (a b : Point) : chainLength [a, b] = dist a b := by
  simp

/-- Polygonal chain length is nonnegative. -/
theorem chainLength_nonneg (γ : List Point) : 0 ≤ chainLength γ := by
  match γ with
  | [] => simp
  | [_] => simp
  | a :: b :: t =>
    rw [chainLength_cons_cons]
    exact add_nonneg dist_nonneg (chainLength_nonneg (b :: t))

/-- Reversing a polygonal chain preserves its Euclidean length. -/
theorem chainLength_reverse (γ : List Point) : chainLength γ.reverse = chainLength γ := by
  have hcons : ∀ (l : List Point) (x : Point),
      chainLength (l ++ [x]) = match l.getLast? with
        | none => 0
        | some y => chainLength l + dist y x := by
    intro l x
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t' =>
        simp only [List.cons_append, chainLength_cons_cons, List.getLast?_cons_cons] at ih ⊢
        rw [ih]
        cases hlast : (b :: t').getLast? with
        | none => simp at hlast
        | some y => simp [add_assoc]
  induction γ with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, hcons]
    cases t with
    | nil => simp
    | cons b t' =>
      have hlast : (b :: t').reverse.getLast? = some b := by
        simp [List.getLast?_reverse]
      rw [hlast, ih, chainLength_cons_cons, dist_comm, add_comm]

/-- Euclidean length of a walk in a geometric graph on `Point`. -/
noncomputable def walkLength {G : SimpleGraph Point} : ∀ {u v : Point}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ rest => dist a b + walkLength rest

@[simp] theorem walkLength_nil {G : SimpleGraph Point} (u : Point) :
    walkLength (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by
  unfold walkLength; rfl

@[simp] theorem walkLength_cons {G : SimpleGraph Point} {a b c : Point}
    (h : G.Adj a b) (w : G.Walk b c) :
    walkLength (SimpleGraph.Walk.cons h w) = dist a b + walkLength w := by rfl

/-- Copying a walk across endpoint equalities preserves its Euclidean length. -/
@[simp] theorem walkLength_copy {G : SimpleGraph Point} {u v u' v' : Point}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkLength (w.copy hu hv) = walkLength w := by
  subst hu hv; rfl

/-- Walk length is nonnegative. -/
theorem walkLength_nonneg {G : SimpleGraph Point} {u v : Point} (w : G.Walk u v) :
    0 ≤ walkLength w := by
  induction w with
  | nil => rw [walkLength_nil]
  | cons _ _ ih => rw [walkLength_cons]; exact add_nonneg dist_nonneg ih

/-- Walk length is additive under walk concatenation. -/
@[simp] theorem walkLength_append {G : SimpleGraph Point} {u v z : Point}
    (w₁ : G.Walk u v) (w₂ : G.Walk v z) :
    walkLength (w₁.append w₂) = walkLength w₁ + walkLength w₂ := by
  induction w₁ with
  | nil => simp
  | cons h rest ih => simp [ih, add_assoc]

/-- Walk length is preserved under reversal. -/
@[simp] theorem walkLength_reverse {G : SimpleGraph Point} {u v : Point} (w : G.Walk u v) :
    walkLength w.reverse = walkLength w := by
  induction w with
  | nil => simp
  | cons h rest ih =>
    simp [SimpleGraph.Walk.reverse_cons, walkLength_append, ih, dist_comm, add_comm]

/-- Euclidean walk length agrees with `chainLength` of the walk's vertex support list. -/
theorem walkLength_eq_chainLength_support {G : SimpleGraph Point} {u v : Point} (w : G.Walk u v) :
    walkLength w = chainLength w.support := by
  induction w with
  | nil => simp
  | cons h rest ih =>
    cases rest with
    | nil => simp
    | cons h' rest' =>
      simp only [walkLength_cons, SimpleGraph.Walk.support_cons, chainLength_cons_cons] at ih ⊢
      linarith

/-- Shortest-path Euclidean distance `d_G(u, v)` between `u` and `v` in a geometric graph `G`. -/
noncomputable def graphDist (G : SimpleGraph Point) (u v : Point) : ℝ :=
  sInf { r : ℝ | ∃ w : G.Walk u v, walkLength w = r }

/-- `graphDist` is bounded above by the length of any `u`–`v` walk. -/
theorem graphDist_le_walkLength {G : SimpleGraph Point} {u v : Point} (w : G.Walk u v) :
    graphDist G u v ≤ walkLength w := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨w', rfl⟩
  exact walkLength_nonneg w'

/-- `graphDist` is nonnegative. -/
theorem graphDist_nonneg (G : SimpleGraph Point) (u v : Point) : 0 ≤ graphDist G u v := by
  by_cases h : G.Reachable u v
  · obtain ⟨w⟩ := h
    refine le_csInf ⟨walkLength w, w, rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    exact walkLength_nonneg w'
  · have hemp : { r : ℝ | ∃ w : G.Walk u v, walkLength w = r } = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨w, _⟩ ↦ h ⟨w⟩
    simp [graphDist, hemp]

@[simp] theorem graphDist_self (G : SimpleGraph Point) (u : Point) : graphDist G u u = 0 :=
  le_antisymm (graphDist_le_walkLength SimpleGraph.Walk.nil) (graphDist_nonneg G u u)

/-- Symmetry of shortest-path distance in an undirected geometric graph. -/
theorem graphDist_symm (G : SimpleGraph Point) (u v : Point) :
    graphDist G u v = graphDist G v u := by
  unfold graphDist
  congr 1
  ext r
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w.reverse, walkLength_reverse w⟩
  · rintro ⟨w, rfl⟩; exact ⟨w.reverse, walkLength_reverse w⟩

/-- Adjacent vertices have graph distance at most their Euclidean distance. -/
theorem graphDist_le_of_adj {G : SimpleGraph Point} {u v : Point} (h : G.Adj u v) :
    graphDist G u v ≤ dist u v := by
  simpa using graphDist_le_walkLength (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

/-- A geometric graph `G` on `P` is a `t`-spanner if every pair `u, v ∈ P` is connected by a walk
in `G` and satisfies `d_G(u, v) ≤ t * |uv|`. -/
def IsTSpanner (P : Finset Point) (G : SimpleGraph Point) (t : ℝ) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, G.Reachable u v ∧ graphDist G u v ≤ t * dist u v

/-- Characterization of `IsTSpanner`. -/
theorem isTSpanner_iff (P : Finset Point) (G : SimpleGraph Point) (t : ℝ) :
    IsTSpanner P G t ↔ ∀ u ∈ P, ∀ v ∈ P, G.Reachable u v ∧ graphDist G u v ≤ t * dist u v := by rfl

private noncomputable def mapWalk {G₁ G₂ : SimpleGraph Point} (f : Point → Point)
    (hadj : ∀ a b, G₁.Adj a b → G₂.Adj (f a) (f b)) :
    ∀ {u v : Point}, G₁.Walk u v → G₂.Walk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h rest => .cons (hadj _ _ h) (mapWalk f hadj rest)

private lemma walkLength_mapWalk {G₁ G₂ : SimpleGraph Point} (f : Point → Point)
    (hdist : ∀ p q, dist (f p) (f q) = dist p q)
    (hadj : ∀ a b, G₁.Adj a b → G₂.Adj (f a) (f b))
    {u v : Point} (w : G₁.Walk u v) :
    walkLength (mapWalk f hadj w) = walkLength w := by
  induction w with
  | nil => simp [mapWalk]
  | cons h rest ih => simp [mapWalk, hdist, ih]

/-- Bijective crossing-preserving isometries preserve reachability and `graphDist` in
`greedyTriangulation`. -/
theorem greedyTriangulation_reachable_and_graphDist_map {f g : Point → Point}
    (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p)
    (hdist : ∀ p q, dist (f p) (f q) = dist p q)
    (hcross : ∀ a b c d, SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d)
    {P : Finset Point} {L : List (Sym2 Point)} (u v : Point) :
    let G₁ := greedyTriangulation P L
    let G₂ := greedyTriangulation (P.image f) (L.map (Sym2.map f))
    (G₂.Reachable (f u) (f v) ↔ G₁.Reachable u v) ∧
      graphDist G₂ (f u) (f v) = graphDist G₁ u v := by
  classical
  have hf : Function.Injective f := fun a b h ↦ by simpa [hgf] using congrArg g h
  have hadj_fwd : ∀ a b, (greedyTriangulation P L).Adj a b →
      (greedyTriangulation (P.image f) (L.map (Sym2.map f))).Adj (f a) (f b) :=
    fun a b h ↦ (greedyTriangulation_adj_map hf hcross).mpr h
  have hadj_bwd : ∀ a b, (greedyTriangulation (P.image f) (L.map (Sym2.map f))).Adj a b →
      (greedyTriangulation P L).Adj (g a) (g b) := by
    intro a b h
    rw [← hfg a, ← hfg b] at h
    exact (greedyTriangulation_adj_map hf hcross).mp h
  have hdist_g : ∀ p q, dist (g p) (g q) = dist p q := fun p q ↦ by
    rw [← hdist (g p) (g q), hfg p, hfg q]
  constructor
  · constructor
    · rintro ⟨w⟩
      exact ⟨(mapWalk g hadj_bwd w).copy (hgf u) (hgf v)⟩
    · rintro ⟨w⟩
      exact ⟨mapWalk f hadj_fwd w⟩
  · unfold graphDist
    congr 1
    ext r
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(mapWalk g hadj_bwd w).copy (hgf u) (hgf v), ?_⟩
      rw [walkLength_copy, walkLength_mapWalk g hdist_g hadj_bwd]
    · rintro ⟨w, rfl⟩
      exact ⟨mapWalk f hadj_fwd w, walkLength_mapWalk f hdist hadj_fwd w⟩

/-- The explicit spanning-ratio constant `κ = 6 + 72/17 + √2 + 2√(9 + 144/289)` from Theorem 1. -/
noncomputable def kappaGT : ℝ :=
  6 + 72 / 17 + Real.sqrt 2 + 2 * Real.sqrt (9 + 144 / 289)

/-- Formula for `kappaGT`. -/
theorem kappaGT_eq :
    kappaGT = 6 + 72 / 17 + Real.sqrt 2 + 2 * Real.sqrt (9 + 144 / 289) := by rfl

/-- Strict upper bound `κ < 17.814` (Theorem 1). -/
theorem kappaGT_lt : kappaGT < 17.814 := by
  unfold kappaGT
  have h1 : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : Real.sqrt (9 + 144 / 289 : ℝ) < 3.08193 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- In particular, `κ < 18`. -/
theorem kappaGT_lt_eighteen : kappaGT < 18 := by
  linarith [kappaGT_lt]

/-- `κ` is strictly greater than `1`. -/
theorem one_lt_kappaGT : 1 < kappaGT := by
  unfold kappaGT
  have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (9 + 144 / 289 : ℝ) := Real.sqrt_nonneg _
  linarith

/-- `√290 < κ` (used to discharge Lemma `lem:rectangle` outcome (1) in Theorem 1). -/
theorem sqrt_290_lt_kappaGT : Real.sqrt 290 < kappaGT := by
  unfold kappaGT
  have h0 : Real.sqrt 290 < 17.03 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : 1.41 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : 3.08 < Real.sqrt (9 + 144 / 289 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `252 / 17 < κ` (perimeter of `Q₂` in Lemma `lem:local-chains`). -/
theorem per_Q2_coeff_lt_kappaGT : (252 : ℝ) / 17 < kappaGT := by
  unfold kappaGT
  have h1 : 1.4 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : 3 < Real.sqrt (9 + 144 / 289 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end Papers.arxiv_2608_09854
