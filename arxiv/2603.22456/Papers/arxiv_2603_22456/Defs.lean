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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Geometry.Euclidean.PointVisibility.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Triangulations, Convex Empty Quadrilaterals, and Parallel Edge Flips

Core geometric definitions and foundational theorems for the formalization of
Lorenzo Battini and Marko Milenković, *"ETH Flippers Approach to Parallel Reconfiguration of
Triangulations: SAT formulation and Heuristics"* (`arXiv:2603.22456`, Section 1, `main.tex:99-104`).

## Main definitions

* `Papers.arxiv_2603_22456.Point2D`: planar points `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2603_22456.orient2d`: signed orientation determinant of three planar points.
* `Papers.arxiv_2603_22456.SegCross`, `Papers.arxiv_2603_22456.EdgeCross`: proper segment
  crossing on planar points and unordered pairs.
* `Papers.arxiv_2603_22456.InGeneralPosition`: no three points of `P` are collinear.
* `Papers.arxiv_2603_22456.Triangulation`: maximal straight-line crossing-free graph on a
  finite planar point set `P`.
* `Papers.arxiv_2603_22456.ConvexEmptyQuad`: canonical unordered empty convex quadrilateral
  (a `4`-hole in `P`, via `EuclideanGeometry.IsKHoleIn 4 P`).
* `Papers.arxiv_2603_22456.IsFlippableIn`, `Papers.arxiv_2603_22456.singleFlip`: single
  edge flip replacing the present diagonal of a convex empty quadrilateral by its opposite
  diagonal.
* `Papers.arxiv_2603_22456.IsValidParallelFlip`, `Papers.arxiv_2603_22456.applyParallelFlip`:
  simultaneous triangle-disjoint parallel edge flips (Hurtado–Noy–Urrutia 1998).
* `Papers.arxiv_2603_22456.ParallelFlipReach`, `Papers.arxiv_2603_22456.pflipDist`:
  parallel flip reachability and parallel flip distance.
* `Papers.arxiv_2603_22456.IsConvexHullEdge`: convex hull boundary edges.

## Main results

* `Papers.arxiv_2603_22456.segCross_iff_openSegment_inter`: equivalence of algebraic sign
  crossing and open-segment intersection for points in general position.
* `Papers.arxiv_2603_22456.ConvexEmptyQuad.exists_ccw_cycle`: every convex empty quadrilateral
  in general position admits a CCW vertex ordering with unique crossing diagonal pair and four
  boundary edges.
* `Papers.arxiv_2603_22456.singleFlip_edgeFinset`: single edge flips preserve triangulations.
* `Papers.arxiv_2603_22456.applyParallelFlip_involutive`: parallel flips preserve
  triangulations and are involutive (reversible).
* `Papers.arxiv_2603_22456.pflipDist_triangle`: symmetry and triangle inequality for parallel
  flip distance.
* `Papers.arxiv_2603_22456.IsConvexHullEdge.mem_triangulation`: convex hull edges belong to
  every triangulation and are never diagonals of convex empty quadrilaterals.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set

/-- Planar Euclidean space $\mathbb{R}^2$. -/
abbrev Point2D := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `Point2D`. -/
def mkPoint (x y : ℝ) : Point2D := WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by rfl

@[simp]
theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by rfl

theorem point2D_ext {p q : Point2D} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> assumption

/-- Two-dimensional signed area / orientation determinant
$(q_x - p_x)(r_y - p_y) - (q_y - p_y)(r_x - p_x)$. -/
def orient2d (p q r : Point2D) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem orient2d_eq_det (p q r : Point2D) :
    orient2d p q r = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by rfl

theorem orient2d_cyclic (p q r : Point2D) : orient2d p q r = orient2d q r p := by
  simp only [orient2d]; ring

theorem orient2d_swap_right (p q r : Point2D) : orient2d p r q = -orient2d p q r := by
  simp only [orient2d]; ring

theorem orient2d_swap_left (p q r : Point2D) : orient2d q p r = -orient2d p q r := by
  simp only [orient2d]; ring

@[simp]
theorem orient2d_self_left (p q : Point2D) : orient2d p p q = 0 := by
  simp only [orient2d]; ring

@[simp]
theorem orient2d_self_right (p q : Point2D) : orient2d p q q = 0 := by
  simp only [orient2d]; ring

@[simp]
theorem orient2d_self_outer (p q : Point2D) : orient2d p q p = 0 := by
  simp only [orient2d]; ring

/-- Additive cocycle identity for `orient2d` with respect to four planar points. -/
theorem orient2d_quad_sum (a b c d : Point2D) :
    orient2d a b c + orient2d a c d = orient2d a b d + orient2d b c d := by
  simp only [orient2d]; ring

/-- Linearity of `orient2d` in its third argument under affine combinations. -/
theorem orient2d_affine_right (p q a b : Point2D) (s t : ℝ) (hst : s + t = 1) :
    orient2d p q (s • a + t • b) = s * orient2d p q a + t * orient2d p q b := by
  have hx : (s • a + t • b) 0 = s * a 0 + t * b 0 := rfl
  have hy : (s • a + t • b) 1 = s * a 1 + t * b 1 := rfl
  simp only [orient2d, hx, hy]
  have hs : s = 1 - t := by linarith
  rw [hs]; ring

/-- Three planar points are collinear if and only if their signed orientation vanishes. -/
theorem orient2d_eq_zero_iff_collinear (p q r : Point2D) :
    orient2d p q r = 0 ↔ Collinear ℝ ({p, q, r} : Set Point2D) := by
  constructor
  · intro h
    by_cases hpq : p = q
    · subst hpq
      simpa using collinear_pair ℝ p r
    · have hneq : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hpq
        exact point2D_ext (by linarith) (by linarith)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q - p, fun x hx ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact ⟨0, by simp⟩
      · rw [hx]; exact ⟨1, by simp⟩
      · rw [hx]
        rcases hneq with hx0 | hy0
        · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
          apply point2D_ext
          · change r 0 = (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0
            field_simp [hx0]; ring
          · change r 1 = (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1
            have hor : (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
              unfold orient2d at h; linarith
            field_simp [hx0]; linarith
        · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
          apply point2D_ext
          · change r 0 = (r 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0
            have hor : (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
              unfold orient2d at h; linarith
            field_simp [hy0]; linarith
          · change r 1 = (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1
            field_simp [hy0]; ring
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨tp, htp⟩ := hv p (by simp)
    obtain ⟨tq, htq⟩ := hv q (by simp)
    obtain ⟨tr, htr⟩ := hv r (by simp)
    have hp0 : p 0 = tp * v 0 + p₀ 0 := congrArg (fun z : Point2D ↦ z 0) htp
    have hp1 : p 1 = tp * v 1 + p₀ 1 := congrArg (fun z : Point2D ↦ z 1) htp
    have hq0 : q 0 = tq * v 0 + p₀ 0 := congrArg (fun z : Point2D ↦ z 0) htq
    have hq1 : q 1 = tq * v 1 + p₀ 1 := congrArg (fun z : Point2D ↦ z 1) htq
    have hr0 : r 0 = tr * v 0 + p₀ 0 := congrArg (fun z : Point2D ↦ z 0) htr
    have hr1 : r 1 = tr * v 1 + p₀ 1 := congrArg (fun z : Point2D ↦ z 1) htr
    simp only [orient2d, hp0, hp1, hq0, hq1, hr0, hr1]
    ring

/-- A finite planar point set is in general position when it contains no three collinear points. -/
def InGeneralPosition (P : Finset Point2D) : Prop :=
  ¬ EuclideanGeometry.HasCollinearSubset 3 P

theorem inGeneralPosition_iff_orient2d {P : Finset Point2D} :
    InGeneralPosition P ↔
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → orient2d a b c ≠ 0 := by
  constructor
  · intro hP a ha b hb c hc hab hac hbc hor
    apply hP
    rw [EuclideanGeometry.hasCollinearSubset_iff]
    refine ⟨{a, b, c}, ?_, ?_, ?_⟩
    · simp [Finset.insert_subset_iff, ha, hb, hc]
    · simp [hab, hac, hbc]
    · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      exact (orient2d_eq_zero_iff_collinear a b c).mp hor
  · intro h hcol3
    rw [EuclideanGeometry.hasCollinearSubset_iff] at hcol3
    obtain ⟨L, hLP, hcard, hcol⟩ := hcol3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha : a ∈ P := hLP (by simp)
    have hb : b ∈ P := hLP (by simp)
    have hc : c ∈ P := hLP (by simp)
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hcol
    exact h a ha b hb c hc hab hac hbc ((orient2d_eq_zero_iff_collinear a b c).mpr hcol)

/-- Any two points of a general-position point set are mutually visible. -/
theorem InGeneralPosition.areVisibleIn {P : Finset Point2D} (hP : InGeneralPosition P)
    {u v : Point2D} (hu : u ∈ P) (hv : v ∈ P) :
    EuclideanGeometry.AreVisibleIn P u v :=
  (EuclideanGeometry.isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three hP).areVisibleIn
    hu hv

/-- In general position, no third point of `P` lies on the open segment between two points of
`P`. -/
theorem InGeneralPosition.notMem_openSegment {P : Finset Point2D} (hP : InGeneralPosition P)
    {u v r : Point2D} (hu : u ∈ P) (hv : v ∈ P) (hr : r ∈ P) (hru : r ≠ u) (hrv : r ≠ v) :
    r ∉ openSegment ℝ u v :=
  (EuclideanGeometry.areVisibleIn_iff_forall_notMem_openSegment.mp
    (hP.areVisibleIn hu hv)).2.2 r hr hru hrv

/-- Barycentric decomposition of a planar point with respect to a non-collinear triple `a, b, c`. -/
theorem barycentric_coords {a b c x : Point2D} (h : orient2d a b c ≠ 0) :
    let α := orient2d x b c / orient2d a b c
    let β := orient2d a x c / orient2d a b c
    let γ := orient2d a b x / orient2d a b c
    α + β + γ = 1 ∧ α • a + β • b + γ • c = x := by
  dsimp only
  constructor
  · field_simp [h]; simp only [orient2d]; ring
  · apply point2D_ext
    · change orient2d x b c / orient2d a b c * a 0 + orient2d a x c / orient2d a b c * b 0 +
          orient2d a b x / orient2d a b c * c 0 = x 0
      field_simp [h]; simp only [orient2d]; ring
    · change orient2d x b c / orient2d a b c * a 1 + orient2d a x c / orient2d a b c * b 1 +
          orient2d a b x / orient2d a b c * c 1 = x 1
      field_simp [h]; simp only [orient2d]; ring

/-- Characterization of membership in the convex hull of a non-collinear planar triangle. -/
theorem mem_convexHull_triple_iff {a b c x : Point2D} (h : orient2d a b c ≠ 0) :
    x ∈ convexHull ℝ ({a, b, c} : Set Point2D) ↔
      0 ≤ orient2d x b c / orient2d a b c ∧
      0 ≤ orient2d a x c / orient2d a b c ∧
      0 ≤ orient2d a b x / orient2d a b c := by
  have hlin : ∀ {ι : Type} (t : Finset ι) (w : ι → ℝ) (z : ι → Point2D)
      (p q : Point2D), ∑ i ∈ t, w i = 1 →
      orient2d (t.centerMass w z) p q = ∑ i ∈ t, w i * orient2d (z i) p q := by
    intro ι t w z p q hw1
    rw [t.centerMass_eq_of_sum_1 z hw1]
    have h0 : (∑ i ∈ t, w i • z i) 0 = ∑ i ∈ t, w i * z i 0 := by simp [Finset.sum_apply]
    have h1 : (∑ i ∈ t, w i • z i) 1 = ∑ i ∈ t, w i * z i 1 := by simp [Finset.sum_apply]
    simp only [orient2d, h0, h1]
    have hp0 : p 0 = ∑ i ∈ t, w i * p 0 := by rw [← Finset.sum_mul, hw1, one_mul]
    have hp1 : p 1 = ∑ i ∈ t, w i * p 1 := by rw [← Finset.sum_mul, hw1, one_mul]
    have hrewrite : (p 0 - ∑ i ∈ t, w i * z i 0) * (q 1 - ∑ i ∈ t, w i * z i 1) -
        (p 1 - ∑ i ∈ t, w i * z i 1) * (q 0 - ∑ i ∈ t, w i * z i 0) =
        (q 1 - p 1) * (p 0 - ∑ i ∈ t, w i * z i 0) -
        (q 0 - p 0) * (p 1 - ∑ i ∈ t, w i * z i 1) := by ring
    rw [hrewrite]
    calc
      (q 1 - p 1) * (p 0 - ∑ i ∈ t, w i * z i 0) -
          (q 0 - p 0) * (p 1 - ∑ i ∈ t, w i * z i 1)
        = (q 1 - p 1) * (∑ i ∈ t, w i * p 0 - ∑ i ∈ t, w i * z i 0) -
            (q 0 - p 0) * (∑ i ∈ t, w i * p 1 - ∑ i ∈ t, w i * z i 1) := by
            rw [← hp0, ← hp1]
      _ = ∑ i ∈ t, w i * ((p 0 - z i 0) * (q 1 - z i 1) - (p 1 - z i 1) * (q 0 - z i 0)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
              Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  constructor
  · intro hx
    rw [_root_.convexHull_eq] at hx
    obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hlin t w z b c hw1, Finset.sum_div]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hzi : z i = a ∨ z i = b ∨ z i = c := by simpa using hz i hi
      rcases hzi with hzi | hzi | hzi <;> simp [hzi, mul_div_assoc, div_self h, hw0 i hi]
    · have hβ : orient2d a (t.centerMass w z) c = ∑ i ∈ t, w i * orient2d a (z i) c := by
        rw [orient2d_cyclic, hlin t w z c a hw1]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← orient2d_cyclic]
      rw [hβ, Finset.sum_div]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hzi : z i = a ∨ z i = b ∨ z i = c := by simpa using hz i hi
      rcases hzi with hzi | hzi | hzi <;> simp [hzi, mul_div_assoc, div_self h, hw0 i hi]
    · have hγ : orient2d a b (t.centerMass w z) = ∑ i ∈ t, w i * orient2d a b (z i) := by
        rw [← orient2d_cyclic, hlin t w z a b hw1]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [orient2d_cyclic]
      rw [hγ, Finset.sum_div]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hzi : z i = a ∨ z i = b ∨ z i = c := by simpa using hz i hi
      rcases hzi with hzi | hzi | hzi <;> simp [hzi, mul_div_assoc, div_self h, hw0 i hi]
  · rintro ⟨hα, hβ, hγ⟩
    obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := x) h
    rw [_root_.convexHull_eq]
    refine ⟨Fin 3, Finset.univ, ![orient2d x b c / orient2d a b c, orient2d a x c / orient2d a b c,
      orient2d a b x / orient2d a b c], ![a, b, c], ?_, ?_, ?_, ?_⟩
    · intro i _; fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three, add_assoc] using hsum
    · intro i _; fin_cases i <;> simp
    · rw [Finset.univ.centerMass_eq_of_sum_1 ![a, b, c]
        (by simpa [Fin.sum_univ_three, add_assoc] using hsum)]
      simpa [Fin.sum_univ_three, add_assoc] using hcomb

/-! ### Segment crossing -/

/-- Two planar segments `ab` and `cd` properly cross when `c, d` lie on strictly opposite sides
of the line `ab` and `a, b` lie on strictly opposite sides of the line `cd`. -/
def SegCross (a b c d : Point2D) : Prop :=
  orient2d a b c * orient2d a b d < 0 ∧ orient2d c d a * orient2d c d b < 0

theorem segCross_iff {a b c d : Point2D} :
    SegCross a b c d ↔
      orient2d a b c * orient2d a b d < 0 ∧ orient2d c d a * orient2d c d b < 0 := by rfl

theorem segCross_symm {a b c d : Point2D} (h : SegCross a b c d) : SegCross c d a b :=
  ⟨h.2, h.1⟩

theorem segCross_comm {a b c d : Point2D} : SegCross a b c d ↔ SegCross c d a b :=
  ⟨segCross_symm, segCross_symm⟩

theorem segCross_swap_left {a b c d : Point2D} : SegCross b a c d ↔ SegCross a b c d := by
  unfold SegCross
  rw [orient2d_swap_left b a c, orient2d_swap_left b a d, neg_mul_neg, mul_comm (orient2d c d b)]

theorem segCross_swap_right {a b c d : Point2D} : SegCross a b d c ↔ SegCross a b c d := by
  rw [segCross_comm, segCross_swap_left, segCross_comm]

theorem SegCross.ne_ac {a b c d : Point2D} (h : SegCross a b c d) : a ≠ c := by
  rintro rfl; have := h.1; simp at this

theorem SegCross.ne_ad {a b c d : Point2D} (h : SegCross a b c d) : a ≠ d := by
  rintro rfl; have := h.1; simp at this

theorem SegCross.ne_bc {a b c d : Point2D} (h : SegCross a b c d) : b ≠ c := by
  rintro rfl; have := h.1; simp at this

theorem SegCross.ne_bd {a b c d : Point2D} (h : SegCross a b c d) : b ≠ d := by
  rintro rfl; have := h.1; simp at this

theorem SegCross.ne_ab {a b c d : Point2D} (h : SegCross a b c d) : a ≠ b := by
  rintro rfl; have := h.1; simp at this

theorem SegCross.ne_cd {a b c d : Point2D} (h : SegCross a b c d) : c ≠ d := by
  rintro rfl; have := h.2; simp at this

/-- Properly crossing segments intersect at a point lying in both open segments. -/
theorem SegCross.openSegment_inter_nonempty {a b c d : Point2D} (h : SegCross a b c d) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  rcases h with ⟨h1, h2⟩
  have hd1 : orient2d a b c - orient2d a b d ≠ 0 := by
    intro heq
    have : orient2d a b d = orient2d a b c := by linarith
    rw [this] at h1; nlinarith [sq_nonneg (orient2d a b c)]
  have hd2 : orient2d c d a - orient2d c d b ≠ 0 := by
    intro heq
    have : orient2d c d b = orient2d c d a := by linarith
    rw [this] at h2; nlinarith [sq_nonneg (orient2d c d a)]
  let s : ℝ := orient2d c d a / (orient2d c d a - orient2d c d b)
  let t : ℝ := orient2d a b c / (orient2d a b c - orient2d a b d)
  have hs0 : 0 < s := by
    dsimp only [s]
    rcases lt_or_gt_of_ne (show orient2d c d a ≠ 0 by intro hz; simp [hz] at h2) with ha | ha
    · have hb : 0 < orient2d c d b := by nlinarith
      exact div_pos_of_neg_of_neg ha (by linarith)
    · have hb : orient2d c d b < 0 := by nlinarith
      exact div_pos ha (by linarith)
  have hs1 : s < 1 := by
    dsimp only [s]
    rcases lt_or_gt_of_ne (show orient2d c d a ≠ 0 by intro hz; simp [hz] at h2) with ha | ha
    · have hb : 0 < orient2d c d b := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hb : orient2d c d b < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  have ht0 : 0 < t := by
    dsimp only [t]
    rcases lt_or_gt_of_ne (show orient2d a b c ≠ 0 by intro hz; simp [hz] at h1) with hc | hc
    · have hd : 0 < orient2d a b d := by nlinarith
      exact div_pos_of_neg_of_neg hc (by linarith)
    · have hd : orient2d a b d < 0 := by nlinarith
      exact div_pos hc (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rcases lt_or_gt_of_ne (show orient2d a b c ≠ 0 by intro hz; simp [hz] at h1) with hc | hc
    · have hd : 0 < orient2d a b d := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hd : orient2d a b d < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  have heq : (1 - s) • a + s • b = (1 - t) • c + t • d := by
    apply point2D_ext
    · change (1 - s) * a 0 + s * b 0 = (1 - t) * c 0 + t * d 0
      dsimp only [s, t]; field_simp [hd1, hd2]; simp only [orient2d]; ring
    · change (1 - s) * a 1 + s * b 1 = (1 - t) * c 1 + t * d 1
      dsimp only [s, t]; field_simp [hd1, hd2]; simp only [orient2d]; ring
  refine ⟨(1 - s) • a + s • b, ?_, ?_⟩
  · rw [openSegment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
  · rw [heq, openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- Conversely, for four points with no collinear triple, an intersection of open segments implies
proper crossing. -/
theorem segCross_of_openSegment_inter {a b c d : Point2D}
    (h1 : orient2d a b c ≠ 0) (h3 : orient2d c d a ≠ 0)
    (hint : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) :
    SegCross a b c d := by
  obtain ⟨x, hx1, hx2⟩ := hint
  rw [openSegment_eq_image] at hx1 hx2
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx1
  obtain ⟨t, ⟨ht0, ht1⟩, hst⟩ := hx2
  dsimp only at hst
  have hlin1 : (1 - t) * orient2d a b c + t * orient2d a b d = 0 := by
    have h0 := orient2d_affine_right a b c d (1 - t) t (by ring)
    rw [hst, orient2d_affine_right a b a b (1 - s) s (by ring)] at h0
    simp at h0; linarith
  have hlin2 : (1 - s) * orient2d c d a + s * orient2d c d b = 0 := by
    have h0 := orient2d_affine_right c d a b (1 - s) s (by ring)
    rw [← hst, orient2d_affine_right c d c d (1 - t) t (by ring)] at h0
    simp at h0; linarith
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (1 - t) * orient2d a b c ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero h1)
    have hmul : t * (orient2d a b c * orient2d a b d) = -((1 - t) * orient2d a b c ^ 2) := by
      have := congrArg (orient2d a b c * ·) hlin1
      simp only [mul_zero] at this
      linarith
    nlinarith
  · have hpos : 0 < (1 - s) * orient2d c d a ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero h3)
    have hmul : s * (orient2d c d a * orient2d c d b) = -((1 - s) * orient2d c d a ^ 2) := by
      have := congrArg (orient2d c d a * ·) hlin2
      simp only [mul_zero] at this
      linarith
    nlinarith

/-- Equivalence of `SegCross` and open-segment intersection for points in general position. -/
theorem segCross_iff_openSegment_inter {P : Finset Point2D} (hP : InGeneralPosition P)
    {a b c d : Point2D} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : s(a, b) ≠ s(c, d)) :
    SegCross a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  constructor
  · exact SegCross.openSegment_inter_nonempty
  · intro hint
    have hor := inGeneralPosition_iff_orient2d.mp hP
    by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun h ↦ hne (by rw [h])
      obtain ⟨x, hx1, hx2⟩ := hint
      rw [openSegment_eq_image] at hx1 hx2
      obtain ⟨s, ⟨_, _⟩, rfl⟩ := hx1
      obtain ⟨t, ⟨ht0, _⟩, hst⟩ := hx2
      dsimp only at hst
      have h0 : orient2d a b d = 0 := by
        have hlin := orient2d_affine_right a b a d (1 - t) t (by ring)
        rw [hst, orient2d_affine_right a b a b (1 - s) s (by ring)] at hlin
        simp only [orient2d_self_outer, orient2d_self_right, mul_zero, zero_add] at hlin
        exact (mul_eq_zero.mp hlin.symm).resolve_left (ne_of_gt ht0)
      exact absurd h0 (hor a ha b hb d hd hab hcd hbd)
    · by_cases had : a = d
      · subst had
        have hbc : b ≠ c := fun h ↦ hne (by rw [h]; exact Sym2.eq_swap)
        obtain ⟨x, hx1, hx2⟩ := hint
        rw [openSegment_eq_image] at hx1 hx2
        obtain ⟨s, ⟨_, _⟩, rfl⟩ := hx1
        obtain ⟨t, ⟨_, ht1⟩, hst⟩ := hx2
        dsimp only at hst
        have h0 : orient2d a b c = 0 := by
          have hlin := orient2d_affine_right a b c a (1 - t) t (by ring)
          rw [hst, orient2d_affine_right a b a b (1 - s) s (by ring)] at hlin
          simp only [orient2d_self_outer, orient2d_self_right, mul_zero, add_zero] at hlin
          exact (mul_eq_zero.mp hlin.symm).resolve_left (by linarith)
        exact absurd h0 (hor a ha b hb c hc hab hac hbc)
      · by_cases hbc : b = c
        · subst hbc
          obtain ⟨x, hx1, hx2⟩ := hint
          rw [openSegment_eq_image] at hx1 hx2
          obtain ⟨s, ⟨_, _⟩, rfl⟩ := hx1
          obtain ⟨t, ⟨ht0, _⟩, hst⟩ := hx2
          dsimp only at hst
          have h0 : orient2d a b d = 0 := by
            have hlin := orient2d_affine_right a b b d (1 - t) t (by ring)
            rw [hst, orient2d_affine_right a b a b (1 - s) s (by ring)] at hlin
            simp only [orient2d_self_outer, orient2d_self_right, mul_zero, zero_add] at hlin
            exact (mul_eq_zero.mp hlin.symm).resolve_left (ne_of_gt ht0)
          exact absurd h0 (hor a ha b hb d hd hab had hcd)
        · by_cases hbd : b = d
          · subst hbd
            obtain ⟨x, hx1, hx2⟩ := hint
            rw [openSegment_eq_image] at hx1 hx2
            obtain ⟨s, ⟨_, _⟩, rfl⟩ := hx1
            obtain ⟨t, ⟨_, ht1⟩, hst⟩ := hx2
            dsimp only at hst
            have h0 : orient2d a b c = 0 := by
              have hlin := orient2d_affine_right a b c b (1 - t) t (by ring)
              rw [hst, orient2d_affine_right a b a b (1 - s) s (by ring)] at hlin
              simp only [orient2d_self_outer, orient2d_self_right, mul_zero, add_zero] at hlin
              exact (mul_eq_zero.mp hlin.symm).resolve_left (by linarith)
            exact absurd h0 (hor a ha b hb c hc hab hac hbc)
          · exact segCross_of_openSegment_inter
              (hor a ha b hb c hc hab hac hbc)
              (hor c hc d hd a ha hcd (Ne.symm hac) (Ne.symm had))
              hint

/-- Triangle Exit Lemma: if a segment `xy` crosses side `ac` of a CCW triangle `△abc` from the
`b`-side (`orient2d a c x < 0`), and `x` lies outside `convexHull ℝ {a, b, c}` and is not collinear
with `b, y` (i.e., `orient2d x y b ≠ 0`), then `xy` must cross either `ab` or `bc`. -/
theorem segCross_triangle_exit {a b c x y : Point2D}
    (habc : 0 < orient2d a b c)
    (hx_side : orient2d a c x < 0)
    (hxy_ac : SegCross x y a c)
    (hx_out : x ∉ convexHull ℝ ({a, b, c} : Set Point2D))
    (hxyb : orient2d x y b ≠ 0) :
    SegCross x y a b ∨ SegCross x y b c := by
  obtain ⟨p, hp1, hp2⟩ := hxy_ac.openSegment_inter_nonempty
  rw [openSegment_eq_image] at hp1 hp2
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp1
  obtain ⟨t, ⟨ht0, ht1⟩, hst⟩ := hp2
  dsimp only at hst
  have h0_eq : (1 - t) * a 0 + t * c 0 = (1 - s) * x 0 + s * y 0 :=
    congrArg (fun z : Point2D ↦ z 0) hst
  have h1_eq : (1 - t) * a 1 + t * c 1 = (1 - s) * x 1 + s * y 1 :=
    congrArg (fun z : Point2D ↦ z 1) hst
  have hsy0 : s * (y 0 - x 0) = (1 - t) * (a 0 - x 0) + t * (c 0 - x 0) := by linarith
  have hsy1 : s * (y 1 - x 1) = (1 - t) * (a 1 - x 1) + t * (c 1 - x 1) := by linarith
  -- Establish `0 < orient2d x y a` and `orient2d x y c < 0` from crossing direction.
  have hxya : 0 < orient2d x y a := by
    have hid : s * orient2d x y a = t * (-orient2d a c x) := by
      have hfactor : s * orient2d x y a =
          (s * (y 0 - x 0)) * (a 1 - x 1) - (s * (y 1 - x 1)) * (a 0 - x 0) := by
        simp only [orient2d]; ring
      rw [hfactor, hsy0, hsy1]; simp only [orient2d]; ring
    nlinarith
  have hxyc : orient2d x y c < 0 := by
    have hmul := hxy_ac.1
    nlinarith
  -- Key identity: `s * orient2d x y b = (1 - t) * orient2d a b x - t * orient2d b c x`.
  have hkey : s * orient2d x y b = (1 - t) * orient2d a b x - t * orient2d b c x := by
    have hfactor : s * orient2d x y b =
        (s * (y 0 - x 0)) * (b 1 - x 1) - (s * (y 1 - x 1)) * (b 0 - x 0) := by
      simp only [orient2d]; ring
    rw [hfactor, hsy0, hsy1]; simp only [orient2d]; ring
  -- Since `x ∉ convexHull {a, b, c}` and `orient2d c a x > 0`, either `orient2d a b x < 0`
  -- or `orient2d b c x < 0`.
  have hneg_ab_or_bc : orient2d a b x < 0 ∨ orient2d b c x < 0 := by
    by_contra hc
    push Not at hc
    apply hx_out
    rw [mem_convexHull_triple_iff habc.ne']
    refine ⟨?_, ?_, div_nonneg hc.1 habc.le⟩
    · rw [orient2d_cyclic x b c]; exact div_nonneg hc.2 habc.le
    · rw [orient2d_swap_right a c x]; exact div_nonneg (by linarith) habc.le
  -- Linear relations along `x y` for edges `ab` and `bc`.
  have hab_lin : (1 - s) * orient2d a b x + s * orient2d a b y = t * orient2d a b c := by
    have h1' := orient2d_affine_right a b x y (1 - s) s (by ring)
    have h2' := orient2d_affine_right a b a c (1 - t) t (by ring)
    rw [← hst] at h1'
    simp only [orient2d_self_outer, mul_zero, zero_add] at h2'
    linarith
  have hbc_lin : (1 - s) * orient2d b c x + s * orient2d b c y = (1 - t) * orient2d a b c := by
    have h1' := orient2d_affine_right b c x y (1 - s) s (by ring)
    have h2' := orient2d_affine_right b c a c (1 - t) t (by ring)
    rw [← hst] at h1'
    simp only [orient2d_self_right, mul_zero, add_zero] at h2'
    have hrot : orient2d b c a = orient2d a b c := (orient2d_cyclic a b c).symm
    rw [hrot] at h2'
    linarith
  rcases lt_or_gt_of_ne hxyb with hlt | hgt
  · left
    have habx : orient2d a b x < 0 := by
      rcases hneg_ab_or_bc with h | h
      · exact h
      · by_contra hge; push Not at hge
        nlinarith
    have haby : 0 < orient2d a b y := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · right
    have hbcx : orient2d b c x < 0 := by
      rcases hneg_ab_or_bc with h | h
      · by_contra hge; push Not at hge
        nlinarith
      · exact h
    have hbcy : 0 < orient2d b c y := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩

/-- Proper crossing relation lifted to unordered pairs of planar points (`Sym2 Point2D`). -/
def EdgeCross (e₁ e₂ : Sym2 Point2D) : Prop :=
  Sym2.lift₂ ⟨fun a b c d ↦ SegCross a b c d, by
    intro a b c d
    exact ⟨propext segCross_swap_left, propext segCross_swap_right⟩⟩ e₁ e₂

@[simp]
theorem edgeCross_mk (a b c d : Point2D) : EdgeCross s(a, b) s(c, d) ↔ SegCross a b c d :=
  Iff.rfl

theorem edgeCross_symm {e₁ e₂ : Sym2 Point2D} (h : EdgeCross e₁ e₂) : EdgeCross e₂ e₁ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  exact segCross_symm h

theorem edgeCross_comm (e₁ e₂ : Sym2 Point2D) : EdgeCross e₁ e₂ ↔ EdgeCross e₂ e₁ :=
  ⟨edgeCross_symm, edgeCross_symm⟩

theorem edgeCross_irrefl (e : Sym2 Point2D) : ¬ EdgeCross e e := by
  induction e using Sym2.ind with | _ a b =>
  intro h; exact h.ne_ac rfl

theorem EdgeCross.ne {e₁ e₂ : Sym2 Point2D} (h : EdgeCross e₁ e₂) : e₁ ≠ e₂ := by
  rintro rfl; exact edgeCross_irrefl e₁ h

theorem EdgeCross.not_isDiag_left {e₁ e₂ : Sym2 Point2D} (h : EdgeCross e₁ e₂) : ¬ e₁.IsDiag := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simpa using h.ne_ab

theorem EdgeCross.not_isDiag_right {e₁ e₂ : Sym2 Point2D} (h : EdgeCross e₁ e₂) : ¬ e₂.IsDiag :=
  (edgeCross_symm h).not_isDiag_left

/-- Open segment associated to an unordered pair of planar points. -/
def edgeOpenSegment (e : Sym2 Point2D) : Set Point2D :=
  Sym2.lift ⟨fun a b ↦ openSegment ℝ a b, fun a b ↦ openSegment_symm ℝ a b⟩ e

@[simp]
theorem edgeOpenSegment_mk (a b : Point2D) : edgeOpenSegment s(a, b) = openSegment ℝ a b := by rfl

/-- Embed an unordered pair of vertices of `P` into `Sym2 Point2D`. -/
def liftEdge {P : Finset Point2D} (e : Sym2 P) : Sym2 Point2D :=
  e.map Subtype.val

theorem liftEdge_injective {P : Finset Point2D} : Function.Injective (liftEdge (P := P)) :=
  Sym2.map.injective Subtype.val_injective

@[simp]
theorem liftEdge_mk {P : Finset Point2D} (u v : P) : liftEdge s(u, v) = s(u.1, v.1) := by rfl

@[simp]
theorem liftEdge_isDiag_iff {P : Finset Point2D} {e : Sym2 P} :
    (liftEdge e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with | _ u v =>
  simp only [liftEdge_mk, Sym2.mk_isDiag_iff, Subtype.ext_iff]

/-- Proper crossing relation on unordered pairs of vertices in `P`. -/
def PEdgeCross {P : Finset Point2D} (e₁ e₂ : Sym2 P) : Prop :=
  EdgeCross (liftEdge e₁) (liftEdge e₂)

theorem pEdgeCross_mk_iff {P : Finset Point2D} {u v w z : P} :
    PEdgeCross s(u, v) s(w, z) ↔ SegCross u.1 v.1 w.1 z.1 := by rfl

theorem PEdgeCross.not_isDiag_left {P : Finset Point2D} {e₁ e₂ : Sym2 P}
    (h : PEdgeCross e₁ e₂) : ¬ e₁.IsDiag := by
  simpa [liftEdge_isDiag_iff] using EdgeCross.not_isDiag_left h

theorem PEdgeCross.not_isDiag_right {P : Finset Point2D} {e₁ e₂ : Sym2 P}
    (h : PEdgeCross e₁ e₂) : ¬ e₂.IsDiag := by
  simpa [liftEdge_isDiag_iff] using EdgeCross.not_isDiag_right h

theorem pEdgeCross_symm {P : Finset Point2D} {e₁ e₂ : Sym2 P} (h : PEdgeCross e₁ e₂) :
    PEdgeCross e₂ e₁ := edgeCross_symm h

theorem pEdgeCross_comm {P : Finset Point2D} (e₁ e₂ : Sym2 P) :
    PEdgeCross e₁ e₂ ↔ PEdgeCross e₂ e₁ := edgeCross_comm _ _

theorem pEdgeCross_irrefl {P : Finset Point2D} (e : Sym2 P) : ¬ PEdgeCross e e :=
  edgeCross_irrefl _

/-! ### Crossing-free straight-line graphs and triangulations -/

/-- A simple graph on a finite planar point set `P` is straight-line crossing-free when every edge
connects mutually visible points of `P` and distinct edges have disjoint open segments. -/
def IsCrossingFree (P : Finset Point2D) (G : SimpleGraph P) : Prop :=
  (∀ u v : P, G.Adj u v → EuclideanGeometry.AreVisibleIn P u.1 v.1) ∧
    ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, e₁ ≠ e₂ →
      Disjoint (edgeOpenSegment (liftEdge e₁)) (edgeOpenSegment (liftEdge e₂))

/-- In general position, `IsCrossingFree` reduces to having no properly crossing pair of edges. -/
theorem isCrossingFree_iff_not_edgeCross {P : Finset Point2D} (hP : InGeneralPosition P)
    {G : SimpleGraph P} :
    IsCrossingFree P G ↔ ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, ¬ PEdgeCross e₁ e₂ := by
  constructor
  · intro hCF e₁ he₁ e₂ he₂ hcross
    have hne : e₁ ≠ e₂ := fun h ↦ pEdgeCross_irrefl e₁ (h ▸ hcross)
    have hdisj := hCF.2 e₁ he₁ e₂ he₂ hne
    induction e₁ using Sym2.ind with | _ u v =>
    induction e₂ using Sym2.ind with | _ w z =>
    obtain ⟨x, hx1, hx2⟩ := hcross.openSegment_inter_nonempty
    exact Set.disjoint_left.mp hdisj hx1 hx2
  · intro hno
    refine ⟨fun u v _ ↦ hP.areVisibleIn u.2 v.2, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hint
    induction e₁ using Sym2.ind with | _ u v =>
    induction e₂ using Sym2.ind with | _ w z =>
    have huv : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj he₁ (Subtype.ext h)
    have hwz : w.1 ≠ z.1 := fun h ↦ G.ne_of_adj he₂ (Subtype.ext h)
    have hne' : s(u.1, v.1) ≠ s(w.1, z.1) := fun h ↦ hne (liftEdge_injective h)
    have hcross : SegCross u.1 v.1 w.1 z.1 :=
      (segCross_iff_openSegment_inter hP u.2 v.2 w.2 z.2 huv hwz hne').mpr hint
    exact hno s(u, v) he₁ s(w, z) he₂ hcross

/-- Monotonicity of `IsCrossingFree` under passing to subgraphs. -/
theorem IsCrossingFree.mono {P : Finset Point2D} {G H : SimpleGraph P}
    (hH : IsCrossingFree P H) (hGH : G ≤ H) : IsCrossingFree P G :=
  ⟨fun u v huv ↦ hH.1 u v (hGH huv),
   fun e₁ he₁ e₂ he₂ hne ↦ hH.2 e₁ (SimpleGraph.edgeSet_mono hGH he₁) e₂
     (SimpleGraph.edgeSet_mono hGH he₂) hne⟩

/-- A **triangulation** of a finite planar point set `P` (`main.tex:100`): a maximal straight-line
crossing-free graph with vertices in `P`. -/
@[ext]
structure Triangulation (P : Finset Point2D) where
  /-- Underlying simple graph on the vertex set `P`. -/
  graph : SimpleGraph P
  /-- The straight-line drawing of `graph` is crossing-free. -/
  crossingFree : IsCrossingFree P graph
  /-- Maximality: no proper crossing-free supergraph exists on `P`. -/
  maximal : ∀ G : SimpleGraph P, graph ≤ G → IsCrossingFree P G → G = graph

/-- The finite set of edges of a triangulation. -/
noncomputable def Triangulation.edgeFinset {P : Finset Point2D} (T : Triangulation P) :
    Finset (Sym2 P) :=
  let _ : DecidableRel T.graph.Adj := Classical.decRel _
  T.graph.edgeFinset

theorem Triangulation.mem_edgeFinset {P : Finset Point2D} (T : Triangulation P) {e : Sym2 P} :
    e ∈ T.edgeFinset ↔ e ∈ T.graph.edgeSet := by
  classical
  simp [Triangulation.edgeFinset]

theorem Triangulation.not_isDiag_of_mem {P : Finset Point2D} (T : Triangulation P) {e : Sym2 P}
    (he : e ∈ T.edgeFinset) : ¬ e.IsDiag :=
  T.graph.not_isDiag_of_mem_edgeSet (T.mem_edgeFinset.mp he)

theorem Triangulation.edgeFinset_ext {P : Finset Point2D} {T₁ T₂ : Triangulation P}
    (h : T₁.edgeFinset = T₂.edgeFinset) : T₁ = T₂ := by
  ext u v
  have hmem : s(u, v) ∈ T₁.edgeFinset ↔ s(u, v) ∈ T₂.edgeFinset := by rw [h]
  simpa [Triangulation.mem_edgeFinset] using hmem

/-- In general position, a non-edge of a triangulation crosses at least one edge of the
triangulation. -/
theorem Triangulation.exists_crossing_of_notMem {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) {e : Sym2 P} (hnd : ¬ e.IsDiag) (he : e ∉ T.edgeFinset) :
    ∃ e' ∈ T.edgeFinset, PEdgeCross e e' := by
  by_contra hnone
  push Not at hnone
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using hnd
  let G : SimpleGraph P := T.graph ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hle : T.graph ≤ G := le_sup_left
  have hCF : IsCrossingFree P G := by
    rw [isCrossingFree_iff_not_edgeCross hP]
    intro e₁ he₁ e₂ he₂
    have hmem : ∀ x ∈ G.edgeSet, x ∈ T.edgeFinset ∨ x = s(u, v) := by
      intro x hx
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet] at hx
      rcases hx with hx | hx
      · exact Or.inl (T.mem_edgeFinset.mpr hx)
      · exact Or.inr hx.1
    rcases hmem e₁ he₁ with h1 | rfl <;> rcases hmem e₂ he₂ with h2 | rfl
    · exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree e₁
        (T.mem_edgeFinset.mp h1) e₂ (T.mem_edgeFinset.mp h2)
    · exact fun hc ↦ hnone e₁ h1 (pEdgeCross_symm hc)
    · exact hnone e₂ h2
    · exact pEdgeCross_irrefl _
  have hGeq : G = T.graph := T.maximal G hle hCF
  have hadj : G.Adj u v := Or.inr ⟨Set.mem_singleton s(u, v), huv⟩
  rw [hGeq] at hadj
  exact he (T.mem_edgeFinset.mpr hadj)

/-- Every crossing-free graph on a finite point set extends to a triangulation. -/
theorem exists_triangulation_of_isCrossingFree {P : Finset Point2D} {G : SimpleGraph P}
    (hG : IsCrossingFree P G) : ∃ T : Triangulation P, G ≤ T.graph := by
  classical
  let S : Finset (SimpleGraph P) :=
    Finset.univ.filter fun H ↦ G ≤ H ∧ IsCrossingFree P H
  have hne : S.Nonempty := ⟨G, by simp [S, hG]⟩
  obtain ⟨H, hHS, hmax⟩ := S.exists_max_image (fun H ↦ H.edgeFinset.card) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hHS
  refine ⟨⟨H, hHS.2, fun K hHK hKCF ↦ ?_⟩, hHS.1⟩
  have hKS : K ∈ S := by simp [S, hHS.1.trans hHK, hKCF]
  have hcard_le : K.edgeFinset.card ≤ H.edgeFinset.card := hmax K hKS
  have hsub : H.edgeFinset ⊆ K.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hHK he
  have heq : H.edgeFinset = K.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
  ext u v
  have : s(u, v) ∈ H.edgeFinset ↔ s(u, v) ∈ K.edgeFinset := by rw [heq]
  simpa using this.symm

/-- Every finite planar point set admits at least one triangulation. -/
theorem exists_triangulation (P : Finset Point2D) : Nonempty (Triangulation P) := by
  have hbot : IsCrossingFree P (⊥ : SimpleGraph P) := ⟨by simp, by simp⟩
  obtain ⟨T, -⟩ := exists_triangulation_of_isCrossingFree hbot
  exact ⟨T⟩

/-- Every finite point set `P` admits only finitely many triangulations. -/
noncomputable instance instFintypeTriangulation (P : Finset Point2D) :
    Fintype (Triangulation P) :=
  Fintype.ofInjective (fun T : Triangulation P ↦ T.graph) fun _ _ h ↦ Triangulation.ext h

/-! ### Empty triangles and convex empty quadrilaterals -/

/-- A 3-vertex subset of `P` is an empty triangle when its image in `Point2D` is a `3`-hole. -/
def IsEmptyTriangle (P : Finset Point2D) (t : Finset P) : Prop :=
  EuclideanGeometry.IsKHoleIn 3 P (t.map ⟨Subtype.val, Subtype.val_injective⟩)

theorem isEmptyTriangle_iff {P : Finset Point2D} {t : Finset P} :
    IsEmptyTriangle P t ↔
      EuclideanGeometry.IsKHoleIn 3 P (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

/-- A 3-vertex subset `t` is a facial triangle of a triangulation `T` when it is an empty triangle
and all three of its edges belong to `T`. -/
def IsFacialTriangle {P : Finset Point2D} (T : Triangulation P) (t : Finset P) : Prop :=
  IsEmptyTriangle P t ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → T.graph.Adj u v

/-- A canonical unordered **convex empty quadrilateral** (`4`-hole) in a finite planar point set
`P` (`main.tex:102, 133, 143, 177`). -/
@[ext]
structure ConvexEmptyQuad (P : Finset Point2D) where
  /-- The four vertices of the convex empty quadrilateral. -/
  verts : Finset P
  /-- The four vertices form a `4`-hole in `P` (convex position and empty convex hull). -/
  isFourHole : EuclideanGeometry.IsKHoleIn 4 P (verts.map ⟨Subtype.val, Subtype.val_injective⟩)

noncomputable instance instFintypeConvexEmptyQuad (P : Finset Point2D) :
    Fintype (ConvexEmptyQuad P) :=
  Fintype.ofInjective (fun q : ConvexEmptyQuad P ↦ q.verts) fun _ _ h ↦ ConvexEmptyQuad.ext h

/-- The embedded finset of four points in `Point2D`. -/
def ConvexEmptyQuad.points {P : Finset Point2D} (q : ConvexEmptyQuad P) : Finset Point2D :=
  q.verts.map ⟨Subtype.val, Subtype.val_injective⟩

theorem ConvexEmptyQuad.points_eq {P : Finset Point2D} (q : ConvexEmptyQuad P) :
    q.points = q.verts.map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

theorem ConvexEmptyQuad.card_verts {P : Finset Point2D} (q : ConvexEmptyQuad P) :
    q.verts.card = 4 := by
  have := q.isFourHole.card_eq
  simpa using this

/-- An edge `e : Sym2 P` is a **diagonal** of `q` when its endpoints lie in `q.verts` and it
properly crosses another edge with endpoints in `q.verts`. -/
def ConvexEmptyQuad.IsDiag {P : Finset Point2D} (q : ConvexEmptyQuad P) (e : Sym2 P) : Prop :=
  (∀ v ∈ e, v ∈ q.verts) ∧
    ∃ e' : Sym2 P, (∀ v ∈ e', v ∈ q.verts) ∧ PEdgeCross e e'

/-- An edge `e : Sym2 P` is a **boundary edge** of `q` when it connects two distinct vertices of
`q` and is not a diagonal of `q`. -/
def ConvexEmptyQuad.IsBoundaryEdge {P : Finset Point2D} (q : ConvexEmptyQuad P) (e : Sym2 P) :
    Prop :=
  ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ q.verts) ∧ ¬ q.IsDiag e

theorem ConvexEmptyQuad.isBoundaryEdge_iff {P : Finset Point2D} (q : ConvexEmptyQuad P)
    {e : Sym2 P} :
    q.IsBoundaryEdge e ↔ ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ q.verts) ∧ ¬ q.IsDiag e := by rfl

/-- The finite set of boundary edges of a convex empty quadrilateral. -/
noncomputable def ConvexEmptyQuad.boundaryEdges {P : Finset Point2D} (q : ConvexEmptyQuad P) :
    Finset (Sym2 P) :=
  let _ : DecidablePred q.IsBoundaryEdge := Classical.decPred _
  Finset.univ.filter q.IsBoundaryEdge

theorem ConvexEmptyQuad.mem_boundaryEdges {P : Finset Point2D} (q : ConvexEmptyQuad P)
    {e : Sym2 P} : e ∈ q.boundaryEdges ↔ q.IsBoundaryEdge e := by
  classical
  simp [ConvexEmptyQuad.boundaryEdges]

/-- The finite set of diagonals of a convex empty quadrilateral. -/
noncomputable def ConvexEmptyQuad.diagFinset {P : Finset Point2D} (q : ConvexEmptyQuad P) :
    Finset (Sym2 P) :=
  let _ : DecidablePred q.IsDiag := Classical.decPred _
  Finset.univ.filter q.IsDiag

theorem ConvexEmptyQuad.mem_diagFinset {P : Finset Point2D} (q : ConvexEmptyQuad P)
    {e : Sym2 P} : e ∈ q.diagFinset ↔ q.IsDiag e := by
  classical
  simp [ConvexEmptyQuad.diagFinset]

/-- Four planar points with crossing diagonals `ac` and `bd` satisfy the CCW/CW cyclic sign
pattern. -/
theorem segCross_cyclic_orient {a b c d : Point2D} (h : SegCross a c b d) :
    (0 < orient2d a b c ∧ 0 < orient2d b c d ∧ 0 < orient2d c d a ∧ 0 < orient2d d a b) ∨
    (orient2d a b c < 0 ∧ orient2d b c d < 0 ∧ orient2d c d a < 0 ∧ orient2d d a b < 0) := by
  rcases h with ⟨h1, h2⟩
  have h1' : orient2d a b c * orient2d c d a > 0 := by
    have hb : orient2d a c b = -orient2d a b c := orient2d_swap_right a b c
    have hd : orient2d a c d = orient2d c d a := orient2d_cyclic a c d
    rw [hb, hd] at h1
    nlinarith
  have h2' : orient2d b c d * orient2d d a b > 0 := by
    have ha : orient2d b d a = orient2d d a b := orient2d_cyclic b d a
    have hc : orient2d b d c = -orient2d b c d := orient2d_swap_right b c d
    rw [ha, hc] at h2
    nlinarith
  have hsum : orient2d a b c + orient2d c d a = orient2d b c d + orient2d d a b := by
    simp only [orient2d]; ring
  rcases lt_or_gt_of_ne (show orient2d a b c ≠ 0 by intro hz; simp [hz] at h1') with habc | habc
  · have hcda : orient2d c d a < 0 := by nlinarith
    have hbcd : orient2d b c d < 0 := by
      by_contra hge; push Not at hge
      have hdab : 0 ≤ orient2d d a b := by nlinarith
      linarith
    have hdab : orient2d d a b < 0 := by nlinarith
    exact Or.inr ⟨habc, hbcd, hcda, hdab⟩
  · have hcda : 0 < orient2d c d a := by nlinarith
    have hbcd : 0 < orient2d b c d := by
      by_contra hle; push Not at hle
      have hdab : orient2d d a b ≤ 0 := by nlinarith
      linarith
    have hdab : 0 < orient2d d a b := by nlinarith
    exact Or.inl ⟨habc, hbcd, hcda, hdab⟩

/-- Conversely, four planar points with strictly positive cyclic orientation turns have properly
crossing diagonals `ac` and `bd`. -/
theorem segCross_of_ccw {a b c d : Point2D}
    (h1 : 0 < orient2d a b c) (h2 : 0 < orient2d b c d)
    (h3 : 0 < orient2d c d a) (h4 : 0 < orient2d d a b) :
    SegCross a c b d := by
  refine ⟨?_, ?_⟩
  · have hb : orient2d a c b = -orient2d a b c := orient2d_swap_right a b c
    have hd : orient2d a c d = orient2d c d a := orient2d_cyclic a c d
    rw [hb, hd]; nlinarith
  · have ha : orient2d b d a = orient2d d a b := orient2d_cyclic b d a
    have hc : orient2d b d c = -orient2d b c d := orient2d_swap_right b c d
    rw [ha, hc]; nlinarith

/-- In a CCW convex quadrilateral `(a, b, c, d)`, no opposite pair of boundary edges crosses. -/
theorem not_segCross_sides_of_ccw {a b c d : Point2D}
    (h1 : 0 < orient2d a b c) (h2 : 0 < orient2d b c d)
    (h4 : 0 < orient2d d a b) :
    ¬ SegCross a b c d ∧ ¬ SegCross b c d a := by
  constructor
  · intro hc
    have hd : 0 < orient2d a b d := by
      rw [← orient2d_cyclic]; exact h4
    nlinarith [hc.1]
  · intro hc
    have ha : 0 < orient2d b c a := by
      rw [← orient2d_cyclic]; exact h1
    nlinarith [hc.1]

/-- Helper for `exists_ccw_cycle`: extract a CCW ordering from a barycentric crossing
certificate. -/
private theorem exists_ccw_cycle_of_barycentric {P : Finset Point2D} (hP : InGeneralPosition P)
    {q : ConvexEmptyQuad P} (p₁ p₂ p₃ p₄ : P) (hq : q.verts = {p₁, p₂, p₃, p₄})
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ < 0) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hcs : c₁ + c₂ + c₃ = 1) (hcb : c₁ • p₁.1 + c₂ • p₂.1 + c₃ • p₄.1 = p₃.1)
    (h13 : p₁.1 ≠ p₃.1) (h24 : p₂.1 ≠ p₄.1) (hne : s(p₁.1, p₃.1) ≠ s(p₂.1, p₄.1)) :
    ∃ a b c d : P,
      q.verts = {a, b, c, d} ∧
      0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
      0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 := by
  have hint : (openSegment ℝ p₁.1 p₃.1 ∩ openSegment ℝ p₂.1 p₄.1).Nonempty := by
    refine ⟨(1 / (1 - c₁)) • p₃.1 + (-c₁ / (1 - c₁)) • p₁.1, ?_, ?_⟩
    · rw [openSegment_eq_image]
      refine ⟨1 / (1 - c₁), ⟨div_pos one_pos (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · apply point2D_ext
        · change (1 - 1 / (1 - c₁)) * p₁.1 0 + 1 / (1 - c₁) * p₃.1 0 =
              1 / (1 - c₁) * p₃.1 0 + -c₁ / (1 - c₁) * p₁.1 0
          field_simp [show 1 - c₁ ≠ 0 by linarith]; ring
        · change (1 - 1 / (1 - c₁)) * p₁.1 1 + 1 / (1 - c₁) * p₃.1 1 =
              1 / (1 - c₁) * p₃.1 1 + -c₁ / (1 - c₁) * p₁.1 1
          field_simp [show 1 - c₁ ≠ 0 by linarith]; ring
    · rw [openSegment_eq_image]
      refine ⟨c₃ / (c₂ + c₃), ⟨div_pos hc₃ (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · apply point2D_ext
        · have h0 := congrArg (fun p : Point2D ↦ p 0) hcb
          change c₁ * p₁.1 0 + c₂ * p₂.1 0 + c₃ * p₄.1 0 = p₃.1 0 at h0
          change (1 - c₃ / (c₂ + c₃)) * p₂.1 0 + c₃ / (c₂ + c₃) * p₄.1 0 =
              1 / (1 - c₁) * p₃.1 0 + -c₁ / (1 - c₁) * p₁.1 0
          have h1c : 1 - c₁ = c₂ + c₃ := by linarith
          rw [h1c]; field_simp [show c₂ + c₃ ≠ 0 by linarith]; nlinarith
        · have h1 := congrArg (fun p : Point2D ↦ p 1) hcb
          change c₁ * p₁.1 1 + c₂ * p₂.1 1 + c₃ * p₄.1 1 = p₃.1 1 at h1
          change (1 - c₃ / (c₂ + c₃)) * p₂.1 1 + c₃ / (c₂ + c₃) * p₄.1 1 =
              1 / (1 - c₁) * p₃.1 1 + -c₁ / (1 - c₁) * p₁.1 1
          have h1c : 1 - c₁ = c₂ + c₃ := by linarith
          rw [h1c]; field_simp [show c₂ + c₃ ≠ 0 by linarith]; nlinarith
  have hcr := (segCross_iff_openSegment_inter hP p₁.2 p₃.2 p₂.2 p₄.2 h13 h24 hne).mpr hint
  rcases segCross_cyclic_orient hcr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨p₁, p₂, p₃, p₄, hq, h1, h2, h3, h4⟩
  · refine ⟨p₁, p₄, p₃, p₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · have : orient2d p₁.1 p₄.1 p₃.1 = -orient2d p₃.1 p₄.1 p₁.1 := by simp only [orient2d]; ring
      linarith
    · have : orient2d p₄.1 p₃.1 p₂.1 = -orient2d p₂.1 p₃.1 p₄.1 := by simp only [orient2d]; ring
      linarith
    · have : orient2d p₃.1 p₂.1 p₁.1 = -orient2d p₁.1 p₂.1 p₃.1 := by simp only [orient2d]; ring
      linarith
    · have : orient2d p₂.1 p₁.1 p₄.1 = -orient2d p₄.1 p₁.1 p₂.1 := by simp only [orient2d]; ring
      linarith

/-- Any four points in convex position and general position admit a CCW cyclic ordering
`(a, b, c, d)`. -/
theorem ConvexEmptyQuad.exists_ccw_cycle {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) :
    ∃ a b c d : P,
      q.verts = {a, b, c, d} ∧
      0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
      0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 := by
  obtain ⟨u, v, w, z, huv, huw, huz, hvw, hvz, hwz, hverts⟩ :=
    Finset.card_eq_four.mp q.card_verts
  have hor := inGeneralPosition_iff_orient2d.mp hP
  have hconv := EuclideanGeometry.isInConvexPosition_iff.mp q.isFourHole.isInConvexPosition
  have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have huw' : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
  have huz' : u.1 ≠ z.1 := fun h ↦ huz (Subtype.ext h)
  have hvw' : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
  have hvz' : v.1 ≠ z.1 := fun h ↦ hvz (Subtype.ext h)
  have hwz' : w.1 ≠ z.1 := fun h ↦ hwz (Subtype.ext h)
  have huvw : orient2d u.1 v.1 w.1 ≠ 0 := hor u.1 u.2 v.1 v.2 w.1 w.2 huv' huw' hvw'
  obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := z.1) huvw
  generalize hα_def : orient2d z.1 v.1 w.1 / orient2d u.1 v.1 w.1 = α at hsum hcomb
  generalize hβ_def : orient2d u.1 z.1 w.1 / orient2d u.1 v.1 w.1 = β at hsum hcomb
  generalize hγ_def : orient2d u.1 v.1 z.1 / orient2d u.1 v.1 w.1 = γ at hsum hcomb
  have hα0 : α ≠ 0 :=
    hα_def ▸ div_ne_zero (hor z.1 z.2 v.1 v.2 w.1 w.2 hvz'.symm hwz'.symm hvw') huvw
  have hβ0 : β ≠ 0 :=
    hβ_def ▸ div_ne_zero (hor u.1 u.2 z.1 z.2 w.1 w.2 huz' huw' hwz'.symm) huvw
  have hγ0 : γ ≠ 0 :=
    hγ_def ▸ div_ne_zero (hor u.1 u.2 v.1 v.2 z.1 z.2 huv' huz' hvz') huvw
  have hpts : q.points = {u.1, v.1, w.1, z.1} := by simp [ConvexEmptyQuad.points, hverts]
  have hnot_in_other : ∀ p₁ p₂ p₃ p₄ : Point2D,
      ({p₁, p₂, p₃, p₄} : Set Point2D) = (q.points : Set Point2D) →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₁ ≠ p₄ →
      ∀ c₂ c₃ c₄ : ℝ, 0 ≤ c₂ → 0 ≤ c₃ → 0 ≤ c₄ → c₂ + c₃ + c₄ = 1 →
      c₂ • p₂ + c₃ • p₃ + c₄ • p₄ = p₁ → False := by
    intro p₁ p₂ p₃ p₄ hset h12 h13 h14 c₂ c₃ c₄ hc₂ hc₃ hc₄ hcs hcomb'
    have hp1_mem : p₁ ∈ q.points := by
      rw [← Finset.mem_coe, ← hset]; simp
    have hmem : p₁ ∈ convexHull ℝ ({p₂, p₃, p₄} : Set Point2D) := by
      rw [_root_.convexHull_eq]
      refine ⟨Fin 3, Finset.univ, ![c₂, c₃, c₄], ![p₂, p₃, p₄], ?_, ?_, ?_, ?_⟩
      · intro i _; fin_cases i <;> assumption
      · simpa [Fin.sum_univ_three, add_assoc] using hcs
      · intro i _; fin_cases i <;> simp
      · rw [Finset.univ.centerMass_eq_of_sum_1 ![p₂, p₃, p₄]
          (by simpa [Fin.sum_univ_three, add_assoc] using hcs)]
        simpa [Fin.sum_univ_three, add_assoc] using hcomb'
    have hsub : ({p₂, p₃, p₄} : Set Point2D) ⊆ (q.points : Set Point2D) \ {p₁} := by
      intro x hx
      rw [← hset]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h13.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h14.symm⟩
    exact hconv p₁ hp1_mem (convexHull_mono hsub hmem)
  have hnot_u : ¬ (0 < α ∧ β < 0 ∧ γ < 0) := by
    rintro ⟨ha, hb, hc⟩
    refine hnot_in_other u.1 z.1 v.1 w.1 ?_ huz' huv' huw' (1 / α) (-β / α) (-γ / α)
      (div_nonneg zero_le_one ha.le) (div_nonneg (by linarith) ha.le)
      (div_nonneg (by linarith) ha.le) (by field_simp [ha.ne']; linarith) ?_
    · rw [hpts]; ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · apply point2D_ext
      · have h0 := congrArg (fun p : Point2D ↦ p 0) hcomb
        change α * u.1 0 + β * v.1 0 + γ * w.1 0 = z.1 0 at h0
        change (1 / α) * z.1 0 + (-β / α) * v.1 0 + (-γ / α) * w.1 0 = u.1 0
        field_simp [ha.ne']; linarith
      · have h1 := congrArg (fun p : Point2D ↦ p 1) hcomb
        change α * u.1 1 + β * v.1 1 + γ * w.1 1 = z.1 1 at h1
        change (1 / α) * z.1 1 + (-β / α) * v.1 1 + (-γ / α) * w.1 1 = u.1 1
        field_simp [ha.ne']; linarith
  have hnot_v : ¬ (α < 0 ∧ 0 < β ∧ γ < 0) := by
    rintro ⟨ha, hb, hc⟩
    refine hnot_in_other v.1 z.1 u.1 w.1 ?_ hvz' huv'.symm hvw' (1 / β) (-α / β) (-γ / β)
      (div_nonneg zero_le_one hb.le) (div_nonneg (by linarith) hb.le)
      (div_nonneg (by linarith) hb.le) (by field_simp [hb.ne']; linarith) ?_
    · rw [hpts]; ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · apply point2D_ext
      · have h0 := congrArg (fun p : Point2D ↦ p 0) hcomb
        change α * u.1 0 + β * v.1 0 + γ * w.1 0 = z.1 0 at h0
        change (1 / β) * z.1 0 + (-α / β) * u.1 0 + (-γ / β) * w.1 0 = v.1 0
        field_simp [hb.ne']; linarith
      · have h1 := congrArg (fun p : Point2D ↦ p 1) hcomb
        change α * u.1 1 + β * v.1 1 + γ * w.1 1 = z.1 1 at h1
        change (1 / β) * z.1 1 + (-α / β) * u.1 1 + (-γ / β) * w.1 1 = v.1 1
        field_simp [hb.ne']; linarith
  have hnot_w : ¬ (α < 0 ∧ β < 0 ∧ 0 < γ) := by
    rintro ⟨ha, hb, hc⟩
    refine hnot_in_other w.1 z.1 u.1 v.1 ?_ hwz' huw'.symm hvw'.symm (1 / γ) (-α / γ) (-β / γ)
      (div_nonneg zero_le_one hc.le) (div_nonneg (by linarith) hc.le)
      (div_nonneg (by linarith) hc.le) (by field_simp [hc.ne']; linarith) ?_
    · rw [hpts]; ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · apply point2D_ext
      · have h0 := congrArg (fun p : Point2D ↦ p 0) hcomb
        change α * u.1 0 + β * v.1 0 + γ * w.1 0 = z.1 0 at h0
        change (1 / γ) * z.1 0 + (-α / γ) * u.1 0 + (-β / γ) * v.1 0 = w.1 0
        field_simp [hc.ne']; linarith
      · have h1 := congrArg (fun p : Point2D ↦ p 1) hcomb
        change α * u.1 1 + β * v.1 1 + γ * w.1 1 = z.1 1 at h1
        change (1 / γ) * z.1 1 + (-α / γ) * u.1 1 + (-β / γ) * v.1 1 = w.1 1
        field_simp [hc.ne']; linarith
  have hnot_z : ¬ (0 < α ∧ 0 < β ∧ 0 < γ) := by
    rintro ⟨ha, hb, hc⟩
    exact hnot_in_other z.1 u.1 v.1 w.1
      (by
        rw [hpts]; ext x
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      huz'.symm hvz'.symm hwz'.symm α β γ ha.le hb.le hc.le hsum hcomb
  rcases lt_or_gt_of_ne hα0 with hαn | hαp <;>
  rcases lt_or_gt_of_ne hβ0 with hβn | hβp <;>
  rcases lt_or_gt_of_ne hγ0 with hγn | hγp
  · linarith
  · exact absurd ⟨hαn, hβn, hγp⟩ hnot_w
  · exact absurd ⟨hαn, hβp, hγn⟩ hnot_v
  · exact exists_ccw_cycle_of_barycentric hP u v z w
      (by rw [hverts]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      α β γ hαn hβp hγp hsum hcomb huz' hvw' (by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv' h1
        · exact huw' h1)
  · exact absurd ⟨hαp, hβn, hγn⟩ hnot_u
  · exact exists_ccw_cycle_of_barycentric hP v u z w
      (by rw [hverts]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      β α γ hβn hαp hγp (by linarith) (by
        rw [← hcomb]; apply point2D_ext <;>
          (change β * v.1 _ + α * u.1 _ + γ * w.1 _ = α * u.1 _ + β * v.1 _ + γ * w.1 _; ring))
      hvz' huw' (by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv'.symm h1
        · exact hvw' h1)
  · exact exists_ccw_cycle_of_barycentric hP w u z v
      (by rw [hverts]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      γ α β hγn hαp hβp (by linarith) (by
        rw [← hcomb]; apply point2D_ext <;>
          (change γ * w.1 _ + α * u.1 _ + β * v.1 _ = α * u.1 _ + β * v.1 _ + γ * w.1 _; ring))
      hwz' huv' (by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huw'.symm h1
        · exact hvw'.symm h1)
  · exact absurd ⟨hαp, hβp, hγp⟩ hnot_z

/-- Diagonals and boundary edges of a CCW-ordered convex empty quadrilateral `(a, b, c, d)`. -/
theorem ConvexEmptyQuad.diagFinset_and_boundaryEdges_of_ccw {P : Finset Point2D}
    {q : ConvexEmptyQuad P} {a b c d : P}
    (hv : q.verts = {a, b, c, d})
    (h1 : 0 < orient2d a.1 b.1 c.1) (h2 : 0 < orient2d b.1 c.1 d.1)
    (h3 : 0 < orient2d c.1 d.1 a.1) (h4 : 0 < orient2d d.1 a.1 b.1) :
    q.diagFinset = {s(a, c), s(b, d)} ∧
      q.boundaryEdges = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
  have hcr : SegCross a.1 c.1 b.1 d.1 := segCross_of_ccw h1 h2 h3 h4
  have ⟨hns1, hns2⟩ := not_segCross_sides_of_ccw h1 h2 h4
  have hab : a ≠ b := fun h ↦ by subst h; simp at h1
  have hbc : b ≠ c := fun h ↦ by subst h; simp at h1
  have hcd : c ≠ d := fun h ↦ by subst h; simp at h2
  have hda : d ≠ a := fun h ↦ by subst h; simp at h3
  have hac : a ≠ c := fun h ↦ hcr.ne_ab (congrArg Subtype.val h)
  have hbd : b ≠ d := fun h ↦ hcr.ne_cd (congrArg Subtype.val h)
  have hdiag : ∀ e : Sym2 P, q.IsDiag e ↔ e = s(a, c) ∨ e = s(b, d) := by
    intro e
    induction e using Sym2.ind with | _ x y =>
    constructor
    · rintro ⟨hxy, e', he', hcross⟩
      induction e' using Sym2.ind with | _ u v =>
      have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa [hv] using hxy x (by simp)
      have hy : y = a ∨ y = b ∨ y = c ∨ y = d := by simpa [hv] using hxy y (by simp)
      have hu : u = a ∨ u = b ∨ u = c ∨ u = d := by simpa [hv] using he' u (by simp)
      have hv' : v = a ∨ v = b ∨ v = c ∨ v = d := by simpa [hv] using he' v (by simp)
      rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl rfl
      | exact Or.inl Sym2.eq_swap
      | exact Or.inr rfl
      | exact Or.inr Sym2.eq_swap
      | exact absurd hcross (fun h ↦ h.ne_ab rfl)
      | exact absurd hcross (fun h ↦ h.ne_cd rfl)
      | exact absurd hcross (fun h ↦ h.ne_ac rfl)
      | exact absurd hcross (fun h ↦ h.ne_ad rfl)
      | exact absurd hcross (fun h ↦ h.ne_bc rfl)
      | exact absurd hcross (fun h ↦ h.ne_bd rfl)
      | exact absurd hcross hns1
      | exact absurd (segCross_swap_left.mp hcross) hns1
      | exact absurd (segCross_swap_right.mp hcross) hns1
      | exact absurd (segCross_swap_left.mp (segCross_swap_right.mp hcross)) hns1
      | exact absurd (segCross_symm hcross) hns1
      | exact absurd (segCross_swap_left.mp (segCross_symm hcross)) hns1
      | exact absurd (segCross_swap_right.mp (segCross_symm hcross)) hns1
      | exact absurd (segCross_swap_left.mp (segCross_swap_right.mp (segCross_symm hcross))) hns1
      | exact absurd hcross hns2
      | exact absurd (segCross_swap_left.mp hcross) hns2
      | exact absurd (segCross_swap_right.mp hcross) hns2
      | exact absurd (segCross_swap_left.mp (segCross_swap_right.mp hcross)) hns2
      | exact absurd (segCross_symm hcross) hns2
      | exact absurd (segCross_swap_left.mp (segCross_symm hcross)) hns2
      | exact absurd (segCross_swap_right.mp (segCross_symm hcross)) hns2
      | exact absurd (segCross_swap_left.mp (segCross_swap_right.mp (segCross_symm hcross))) hns2
    · rintro (he | he) <;> rw [he]
      · exact ⟨by simp [hv], s(b, d), by simp [hv], hcr⟩
      · exact ⟨by simp [hv], s(a, c), by simp [hv], segCross_symm hcr⟩
  constructor
  · ext e; simp [ConvexEmptyQuad.mem_diagFinset, hdiag]
  · ext e
    simp only [ConvexEmptyQuad.mem_boundaryEdges, ConvexEmptyQuad.IsBoundaryEdge, hdiag,
      Finset.mem_insert, Finset.mem_singleton]
    induction e using Sym2.ind with | _ x y =>
    constructor
    · rintro ⟨hnd, hxy, hnotd⟩
      have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa [hv] using hxy x (by simp)
      have hy : y = a ∨ y = b ∨ y = c ∨ y = d := by simpa [hv] using hxy y (by simp)
      have hne : x ≠ y := by simpa using hnd
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp_all [Sym2.eq_swap]
    · rintro (he | he | he | he) <;> rw [he]
      · refine ⟨by simpa using hab, by simp [hv], ?_⟩
        rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h', h''⟩ | ⟨h', h''⟩ <;> simp_all
      · refine ⟨by simpa using hbc, by simp [hv], ?_⟩
        rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h', h''⟩ | ⟨h', h''⟩ <;> simp_all
      · refine ⟨by simpa using hcd, by simp [hv], ?_⟩
        rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h', h''⟩ | ⟨h', h''⟩ <;> simp_all
      · refine ⟨by simpa using hda, by simp [hv], ?_⟩
        rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h', h''⟩ | ⟨h', h''⟩ <;> simp_all

/-- Every convex empty quadrilateral in general position has exactly two diagonals. -/
theorem ConvexEmptyQuad.card_diagFinset {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) : q.diagFinset.card = 2 := by
  obtain ⟨a, b, c, d, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
  obtain ⟨hd, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
  have hne : s(a, c) ≠ s(b, d) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
  rw [hd, Finset.card_pair hne]

/-- Every convex empty quadrilateral in general position has exactly four boundary edges. -/
theorem ConvexEmptyQuad.card_boundaryEdges {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) : q.boundaryEdges.card = 4 := by
  obtain ⟨a, b, c, d, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
  obtain ⟨-, hb⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
  have hcr : SegCross a.1 c.1 b.1 d.1 := segCross_of_ccw h1 h2 h3 h4
  have hab : a ≠ b := fun h ↦ by subst h; simp at h1
  have hbc : b ≠ c := fun h ↦ by subst h; simp at h1
  have hcd : c ≠ d := fun h ↦ by subst h; simp at h2
  have hda : d ≠ a := fun h ↦ by subst h; simp at h3
  have hac : a ≠ c := fun h ↦ hcr.ne_ab (congrArg Subtype.val h)
  have hbd : b ≠ d := fun h ↦ hcr.ne_cd (congrArg Subtype.val h)
  rw [hb]
  simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff, hab, hab.symm, hbc, hcd, hda, hda.symm, hac, hac.symm, hbd,
    and_false, false_and, or_self, not_false_eq_true]

/-- Any two distinct diagonals of `q` properly cross. -/
theorem ConvexEmptyQuad.diag_cross_of_ne {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) {d₁ d₂ : Sym2 P} (hd₁ : q.IsDiag d₁) (hd₂ : q.IsDiag d₂)
    (hne : d₁ ≠ d₂) : PEdgeCross d₁ d₂ := by
  obtain ⟨a, b, c, d, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
  obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
  have h1' : d₁ = s(a, c) ∨ d₁ = s(b, d) := by
    have hm := q.mem_diagFinset.mpr hd₁
    rw [hdf] at hm
    simpa using hm
  have h2' : d₂ = s(a, c) ∨ d₂ = s(b, d) := by
    have hm := q.mem_diagFinset.mpr hd₂
    rw [hdf] at hm
    simpa using hm
  rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
  · exact absurd rfl hne
  · exact segCross_of_ccw h1 h2 h3 h4
  · exact segCross_symm (segCross_of_ccw h1 h2 h3 h4)
  · exact absurd rfl hne

/-- The unique other diagonal of `q` opposite to a given diagonal `d`. -/
noncomputable def ConvexEmptyQuad.otherDiag {P : Finset Point2D} (q : ConvexEmptyQuad P)
    (d : Sym2 P) : Sym2 P :=
  let _ : DecidableEq (Sym2 P) := Classical.decEq _
  if h : ∃ d' ∈ q.diagFinset, d' ≠ d then h.choose else d

theorem ConvexEmptyQuad.otherDiag_mem {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) (d : Sym2 P) :
    q.IsDiag (q.otherDiag d) ∧ q.otherDiag d ≠ d := by
  classical
  have hcard := q.card_diagFinset hP
  have hex : ∃ d' ∈ q.diagFinset, d' ≠ d := by
    obtain ⟨d', hd', hne⟩ := Finset.exists_mem_ne (by omega : 1 < q.diagFinset.card) d
    exact ⟨d', hd', hne⟩
  have h_eq : q.otherDiag d = hex.choose := by
    unfold ConvexEmptyQuad.otherDiag
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [h_eq]
  exact ⟨q.mem_diagFinset.mp hex.choose_spec.1, hex.choose_spec.2⟩

theorem ConvexEmptyQuad.otherDiag_eq_of_mem_ne {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) {d d' : Sym2 P} (hd : q.IsDiag d) (hd' : q.IsDiag d')
    (hne : d' ≠ d) : q.otherDiag d = d' := by
  obtain ⟨a, b, c, d₀, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
  obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
  obtain ⟨ho_diag, ho_ne⟩ := q.otherDiag_mem hP d
  have hm1 : d = s(a, c) ∨ d = s(b, d₀) := by
    have hm := q.mem_diagFinset.mpr hd; rw [hdf] at hm; simpa using hm
  have hm2 : d' = s(a, c) ∨ d' = s(b, d₀) := by
    have hm := q.mem_diagFinset.mpr hd'; rw [hdf] at hm; simpa using hm
  have hm3 : q.otherDiag d = s(a, c) ∨ q.otherDiag d = s(b, d₀) := by
    have hm := q.mem_diagFinset.mpr ho_diag; rw [hdf] at hm; simpa using hm
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> rcases hm3 with h3 | h3 <;>
    simp_all

theorem ConvexEmptyQuad.otherDiag_otherDiag {P : Finset Point2D} (hP : InGeneralPosition P)
    (q : ConvexEmptyQuad P) {d : Sym2 P} (hd : q.IsDiag d) :
    q.otherDiag (q.otherDiag d) = d := by
  obtain ⟨ho, hne⟩ := q.otherDiag_mem hP d
  exact q.otherDiag_eq_of_mem_ne hP ho hd hne.symm

/-- Key geometric lemma: for a convex empty quad `q` in `P`, any edge `e` of `P` that crosses a
diagonal `d` of `q` and is not the other diagonal `q.otherDiag d` must cross at least one boundary
edge of `q`. -/
theorem ConvexEmptyQuad.cross_boundary_of_cross_diag {P : Finset Point2D}
    (hP : InGeneralPosition P) (q : ConvexEmptyQuad P) {d e : Sym2 P}
    (hd : q.IsDiag d) (hcr : PEdgeCross e d) (hne : e ≠ q.otherDiag d) :
    ∃ b ∈ q.boundaryEdges, PEdgeCross e b := by
  obtain ⟨a, b, c, d₀, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
  obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
  have hisl := q.isFourHole.isIslandIn
  have hor := inGeneralPosition_iff_orient2d.mp hP
  -- Reduce to the case `d = s(a, c)` (and `otherDiag d = s(b, d₀)`), since `(b, c, d₀, a)` is also
  -- a CCW cycle for `q`!
  have hmain : ∀ a' b' c' d' : P, q.verts = {a', b', c', d'} →
      0 < orient2d a'.1 b'.1 c'.1 → 0 < orient2d b'.1 c'.1 d'.1 →
      0 < orient2d c'.1 d'.1 a'.1 → 0 < orient2d d'.1 a'.1 b'.1 →
      ∀ u v : P, SegCross u.1 v.1 a'.1 c'.1 → s(u, v) ≠ s(b', d') →
      ∃ eb ∈ q.boundaryEdges, PEdgeCross s(u, v) eb := by
    intro a' b' c' d' hv' o1 o2 o3 o4 u v huv hne'
    obtain ⟨-, hbe'⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv' o1 o2 o3 o4
    have hpts' : q.points = {a'.1, b'.1, c'.1, d'.1} := by simp [ConvexEmptyQuad.points, hv']
    have hdir : ∀ x y : P, orient2d a'.1 c'.1 x.1 < 0 → 0 < orient2d a'.1 c'.1 y.1 →
        SegCross x.1 y.1 a'.1 c'.1 → s(x, y) ≠ s(b', d') →
        ∃ eb ∈ q.boundaryEdges, PEdgeCross s(x, y) eb := by
      intro x y hx_neg hy_pos hxy hxyne
      have hxb_or_yd : x ≠ b' ∨ y ≠ d' := by
        by_contra h; push Not at h; exact hxyne (by rw [h.1, h.2])
      rcases hxb_or_yd with hxb | hyd
      · -- `x ≠ b'`: apply `segCross_triangle_exit` to CCW triangle `(a', b', c')`.
        have hx_out : x.1 ∉ convexHull ℝ ({a'.1, b'.1, c'.1} : Set Point2D) := by
          intro hmem
          have hsub : ({a'.1, b'.1, c'.1} : Set Point2D) ⊆ (q.points : Set Point2D) := by
            intro p hp
            simp only [hpts', Finset.coe_insert, Finset.coe_singleton,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
            rcases hp with rfl | rfl | rfl <;> simp
          have hxm : x.1 ∈ q.points := hisl.mem_of_mem_convexHull x.2 (convexHull_mono hsub hmem)
          simp only [hpts', Finset.mem_insert, Finset.mem_singleton] at hxm
          rcases hxm with h | h | h | h
          · rw [h] at hx_neg; simp at hx_neg
          · exact hxb (Subtype.ext h)
          · rw [h] at hx_neg; simp at hx_neg
          · have : 0 < orient2d a'.1 c'.1 d'.1 := by rw [orient2d_cyclic]; exact o3
            rw [h] at hx_neg; linarith
        have hyb : y.1 ≠ b'.1 := by
          intro h
          have : orient2d a'.1 c'.1 b'.1 < 0 := by rw [orient2d_swap_right]; linarith
          rw [h] at hy_pos; linarith
        have hxyb : orient2d x.1 y.1 b'.1 ≠ 0 :=
          hor x.1 x.2 y.1 y.2 b'.1 b'.2 (hxy.ne_ab) (fun h ↦ hxb (Subtype.ext h)) hyb
        rcases segCross_triangle_exit o1 hx_neg hxy hx_out hxyb with hcab | hcbc
        · exact ⟨s(a', b'), by simp [hbe'], hcab⟩
        · exact ⟨s(b', c'), by simp [hbe'], hcbc⟩
      · -- `y ≠ d'`: apply `segCross_triangle_exit` to CCW triangle `(c', d', a')` with `y, x`!
        have hocda : 0 < orient2d c'.1 d'.1 a'.1 := o3
        have hy_neg' : orient2d c'.1 a'.1 y.1 < 0 := by rw [orient2d_swap_left]; linarith
        have hyx : SegCross y.1 x.1 c'.1 a'.1 :=
          segCross_swap_left.mpr (segCross_swap_right.mpr hxy)
        have hy_out : y.1 ∉ convexHull ℝ ({c'.1, d'.1, a'.1} : Set Point2D) := by
          intro hmem
          have hsub : ({c'.1, d'.1, a'.1} : Set Point2D) ⊆ (q.points : Set Point2D) := by
            intro p hp
            simp only [hpts', Finset.coe_insert, Finset.coe_singleton,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
            rcases hp with rfl | rfl | rfl <;> simp
          have hym : y.1 ∈ q.points := hisl.mem_of_mem_convexHull y.2 (convexHull_mono hsub hmem)
          simp only [hpts', Finset.mem_insert, Finset.mem_singleton] at hym
          rcases hym with h | h | h | h
          · rw [h] at hy_pos; simp at hy_pos
          · have : orient2d a'.1 c'.1 b'.1 < 0 := by rw [orient2d_swap_right]; linarith
            rw [h] at hy_pos; linarith
          · rw [h] at hy_pos; simp at hy_pos
          · exact hyd (Subtype.ext h)
        have hxd : x.1 ≠ d'.1 := by
          intro h
          have : 0 < orient2d a'.1 c'.1 d'.1 := by rw [orient2d_cyclic]; exact o3
          rw [h] at hx_neg; linarith
        have hyxd : orient2d y.1 x.1 d'.1 ≠ 0 :=
          hor y.1 y.2 x.1 x.2 d'.1 d'.2 (hyx.ne_ab) (fun h ↦ hyd (Subtype.ext h)) hxd
        rcases segCross_triangle_exit hocda hy_neg' hyx hy_out hyxd with hccd | hcda
        · exact ⟨s(c', d'), by simp [hbe'], segCross_swap_left.mp hccd⟩
        · exact ⟨s(d', a'), by simp [hbe'], segCross_swap_left.mp hcda⟩
    have hmul := huv.2
    rcases lt_or_gt_of_ne (show orient2d a'.1 c'.1 u.1 ≠ 0 by intro hz; simp [hz] at hmul) with
        hu | hu
    · exact hdir u v hu (by nlinarith) huv hne'
    · have hv_neg : orient2d a'.1 c'.1 v.1 < 0 := by nlinarith
      obtain ⟨eb, heb, hceb⟩ := hdir v u hv_neg hu (segCross_swap_left.mpr huv)
        (by rwa [Sym2.eq_swap])
      exact ⟨eb, heb, by simpa [Sym2.eq_swap] using hceb⟩
  induction e using Sym2.ind with | _ u v =>
  have hdm : d = s(a, c) ∨ d = s(b, d₀) := by
    have hm := q.mem_diagFinset.mpr hd; rw [hdf] at hm; simpa using hm
  rcases hdm with rfl | rfl
  · have hother : q.otherDiag s(a, c) = s(b, d₀) := by
      apply q.otherDiag_eq_of_mem_ne hP hd
      · rw [← q.mem_diagFinset, hdf]; simp
      · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
    rw [hother] at hne
    exact hmain a b c d₀ hv h1 h2 h3 h4 u v hcr hne
  · have hother : q.otherDiag s(b, d₀) = s(a, c) := by
      apply q.otherDiag_eq_of_mem_ne hP hd
      · rw [← q.mem_diagFinset, hdf]; simp
      · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
    rw [hother] at hne
    exact hmain b c d₀ a
      (by rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      h2 h3 h4 h1 u v hcr (by simpa [Sym2.eq_swap] using hne)

/-! ### Convex hull boundary edges (`main.tex:155, 168`) -/

/-- An edge `s(u, v)` on `P` is a **convex hull boundary edge** when `u ≠ v` and all remaining
points of `P` lie strictly on one side of the line through `u` and `v`. -/
def IsConvexHullEdge (P : Finset Point2D) (e : Sym2 P) : Prop :=
  ¬ e.IsDiag ∧
    Sym2.lift ⟨fun u v ↦
      (∀ r : P, r ≠ u → r ≠ v → 0 < orient2d u.1 v.1 r.1) ∨
      (∀ r : P, r ≠ u → r ≠ v → orient2d u.1 v.1 r.1 < 0),
      by
        intro u v
        refine propext ⟨?_, ?_⟩ <;> rintro (h | h)
        · exact Or.inr fun r h1 h2 ↦ by rw [orient2d_swap_left]; linarith [h r h2 h1]
        · exact Or.inl fun r h1 h2 ↦ by rw [orient2d_swap_left]; linarith [h r h2 h1]
        · exact Or.inr fun r h1 h2 ↦ by rw [orient2d_swap_left]; linarith [h r h2 h1]
        · exact Or.inl fun r h1 h2 ↦ by rw [orient2d_swap_left]; linarith [h r h2 h1]⟩ e

theorem isConvexHullEdge_mk_iff {P : Finset Point2D} {u v : P} :
    IsConvexHullEdge P s(u, v) ↔
      u ≠ v ∧ ((∀ r : P, r ≠ u → r ≠ v → 0 < orient2d u.1 v.1 r.1) ∨
        (∀ r : P, r ≠ u → r ≠ v → orient2d u.1 v.1 r.1 < 0)) := by
  simp [IsConvexHullEdge]

/-- No edge of `P` can properly cross a convex hull boundary edge. -/
theorem IsConvexHullEdge.not_pEdgeCross {P : Finset Point2D} {e e' : Sym2 P}
    (he : IsConvexHullEdge P e) : ¬ PEdgeCross e e' := by
  induction e using Sym2.ind with | _ u v =>
  induction e' using Sym2.ind with | _ w z =>
  intro hcr
  change SegCross u.1 v.1 w.1 z.1 at hcr
  have hwu : w ≠ u := fun h ↦ hcr.ne_ac (congrArg Subtype.val h.symm)
  have hwv : w ≠ v := fun h ↦ hcr.ne_bc (congrArg Subtype.val h.symm)
  have hzu : z ≠ u := fun h ↦ hcr.ne_ad (congrArg Subtype.val h.symm)
  have hzv : z ≠ v := fun h ↦ hcr.ne_bd (congrArg Subtype.val h.symm)
  rcases he.2 with hpos | hneg
  · have h1 := hpos w hwu hwv
    have h2 := hpos z hzu hzv
    nlinarith [hcr.1]
  · have h1 := hneg w hwu hwv
    have h2 := hneg z hzu hzv
    nlinarith [hcr.1]

/-- Every convex hull boundary edge belongs to every triangulation of `P` (`main.tex:168`). -/
theorem IsConvexHullEdge.mem_triangulation {P : Finset Point2D} (hP : InGeneralPosition P)
    {e : Sym2 P} (he : IsConvexHullEdge P e) (T : Triangulation P) :
    e ∈ T.edgeFinset := by
  by_contra hnot
  obtain ⟨e', -, hcr⟩ := T.exists_crossing_of_notMem hP he.1 hnot
  exact he.not_pEdgeCross hcr

/-- No convex empty quadrilateral has a convex hull boundary edge as a diagonal
(`main.tex:155`: "For edges on the convex hull, the set $\mathcal{Q}_{uv}$ is empty"). -/
theorem IsConvexHullEdge.not_isDiag {P : Finset Point2D} {e : Sym2 P}
    (he : IsConvexHullEdge P e) (q : ConvexEmptyQuad P) : ¬ q.IsDiag e := by
  rintro ⟨-, e', -, hcr⟩
  exact he.not_pEdgeCross hcr

end Papers.arxiv_2603_22456

