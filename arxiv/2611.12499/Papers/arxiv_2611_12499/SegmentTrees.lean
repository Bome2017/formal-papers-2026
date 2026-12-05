module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.OpenBallRefinement

import Mathlib.Analysis.Convex.Segment

/-!
# Segment Trees, Tree Maps, Pinching, and Embeddings in $\mathbb{R}^2$

Formalization of the first half of Section 5 of David Fern\'andez-Duque, *Dynamic Topological
Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` lines 443–550):

- **Axis-aligned segments and segment trees**: `AxisSegment`, `SegmentTree` (`(seg1)`–`(seg4)`),
  `AttachRel` (`b ⊣ b'`), `SegmentTree.im`, and `SegmentTree.branchAt` (`\phi`).
- **Tree maps and pinching**: `IsTreeMap`, `IsPinching` (`(pin1)`–`(pin4)`), and `exists_pinch`
  (`Lemma \ref{pinch}`, with the attachment-near-`f(B_0)` hypothesis; see
  `Papers/arxiv_2611_12499/README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section AxisSegments

/-- A non-degenerate horizontal or vertical closed line segment in `Plane`
(`DTLR2.tex` lines 451–452). -/
@[ext]
structure AxisSegment where
  /-- `true` for a horizontal segment, `false` for a vertical segment. -/
  isHoriz : Bool
  /-- Constant coordinate (`y` if horizontal, `x` if vertical). -/
  fixed : ℝ
  /-- Lower endpoint coordinate along the varying axis. -/
  lo : ℝ
  /-- Upper endpoint coordinate along the varying axis. -/
  hi : ℝ
  /-- The segment has positive length. -/
  lo_lt_hi : lo < hi

namespace AxisSegment

/-- Lower endpoint of an `AxisSegment`. -/
noncomputable def p1 (b : AxisSegment) : Plane :=
  if b.isHoriz then mkPlane b.lo b.fixed else mkPlane b.fixed b.lo

/-- Upper endpoint of an `AxisSegment`. -/
noncomputable def p2 (b : AxisSegment) : Plane :=
  if b.isHoriz then mkPlane b.hi b.fixed else mkPlane b.fixed b.hi

/-- Underlying closed point set of an `AxisSegment`. -/
def toSet (b : AxisSegment) : Set Plane :=
  if b.isHoriz then horizSeg (b.fixed, b.lo, b.hi) else vertSeg (b.fixed, b.lo, b.hi)

/-- The two-element endpoint set of an `AxisSegment`. -/
noncomputable def endpoints (b : AxisSegment) : Set Plane :=
  {b.p1, b.p2}

/-- Length of an `AxisSegment`. -/
def length (b : AxisSegment) : ℝ :=
  b.hi - b.lo

@[simp]
lemma length_def (b : AxisSegment) : b.length = b.hi - b.lo := rfl

lemma p1_def (b : AxisSegment) :
    b.p1 = if b.isHoriz then mkPlane b.lo b.fixed else mkPlane b.fixed b.lo := rfl

lemma p2_def (b : AxisSegment) :
    b.p2 = if b.isHoriz then mkPlane b.hi b.fixed else mkPlane b.fixed b.hi := rfl

lemma length_pos (b : AxisSegment) : 0 < b.length := sub_pos.mpr b.lo_lt_hi

lemma p1_ne_p2 (b : AxisSegment) : b.p1 ≠ b.p2 := by
  intro h
  cases hh : b.isHoriz
  · have h1 := congrArg (fun p : Plane ↦ p 1) h
    simp only [p1, p2, hh, Bool.false_eq_true, ↓reduceIte, mkPlane_one] at h1
    linarith [b.lo_lt_hi]
  · have h0 := congrArg (fun p : Plane ↦ p 0) h
    simp only [p1, p2, hh, ↓reduceIte, mkPlane_zero] at h0
    linarith [b.lo_lt_hi]

lemma mem_toSet_of_horiz {b : AxisSegment} (hh : b.isHoriz = true) {p : Plane} :
    p ∈ b.toSet ↔ p 1 = b.fixed ∧ b.lo ≤ p 0 ∧ p 0 ≤ b.hi := by
  simp only [toSet, hh, ↓reduceIte]; exact Iff.rfl

lemma mem_toSet_of_vert {b : AxisSegment} (hh : b.isHoriz = false) {p : Plane} :
    p ∈ b.toSet ↔ p 0 = b.fixed ∧ b.lo ≤ p 1 ∧ p 1 ≤ b.hi := by
  simp only [toSet, hh, Bool.false_eq_true, ↓reduceIte]; exact Iff.rfl

lemma p1_mem_toSet (b : AxisSegment) : b.p1 ∈ b.toSet := by
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh]; simp [p1, hh, b.lo_lt_hi.le]
  · rw [b.mem_toSet_of_horiz hh]; simp [p1, hh, b.lo_lt_hi.le]

lemma p2_mem_toSet (b : AxisSegment) : b.p2 ∈ b.toSet := by
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh]; simp [p2, hh, b.lo_lt_hi.le]
  · rw [b.mem_toSet_of_horiz hh]; simp [p2, hh, b.lo_lt_hi.le]

lemma endpoints_subset_toSet (b : AxisSegment) : b.endpoints ⊆ b.toSet := by
  rintro p (rfl | rfl)
  · exact b.p1_mem_toSet
  · exact b.p2_mem_toSet

lemma p1_mem_endpoints (b : AxisSegment) : b.p1 ∈ b.endpoints := Or.inl rfl

lemma p2_mem_endpoints (b : AxisSegment) : b.p2 ∈ b.endpoints := Or.inr rfl

lemma dist_p1_p2 (b : AxisSegment) : dist b.p1 b.p2 = b.length := by
  cases hh : b.isHoriz
  · simp only [p1, p2, hh, Bool.false_eq_true, ↓reduceIte, length]
    have hsq : dist (mkPlane b.fixed b.lo) (mkPlane b.fixed b.hi) ^ 2 = (b.hi - b.lo) ^ 2 := by
      rw [dist_sq_plane]; simp; ring
    have hnn : 0 ≤ b.hi - b.lo := sub_nonneg.mpr b.lo_lt_hi.le
    nlinarith [dist_nonneg (x := mkPlane b.fixed b.lo) (y := mkPlane b.fixed b.hi)]
  · simp only [p1, p2, hh, ↓reduceIte, length]
    have hsq : dist (mkPlane b.lo b.fixed) (mkPlane b.hi b.fixed) ^ 2 = (b.hi - b.lo) ^ 2 := by
      rw [dist_sq_plane]; simp; ring
    have hnn : 0 ≤ b.hi - b.lo := sub_nonneg.mpr b.lo_lt_hi.le
    nlinarith [dist_nonneg (x := mkPlane b.lo b.fixed) (y := mkPlane b.hi b.fixed)]

lemma toSet_eq_segment (b : AxisSegment) : b.toSet = segment ℝ b.p1 b.p2 := by
  ext p
  rw [segment_eq_image]
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh]
    simp only [p1, p2, hh, Bool.false_eq_true, ↓reduceIte, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨hp0, hlo, hhi⟩
      refine ⟨(p 1 - b.lo) / (b.hi - b.lo),
        ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr b.lo_lt_hi).le,
         (div_le_one (sub_pos.mpr b.lo_lt_hi)).mpr (by linarith)⟩, ?_⟩
      refine PiLp.ext fun i ↦ ?_
      match i with
      | 0 => simp [hp0]; ring
      | 1 =>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one]
        have hne : b.hi - b.lo ≠ 0 := (sub_pos.mpr b.lo_lt_hi).ne'
        field_simp [hne]; ring
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp; ring
      · simp; nlinarith [b.lo_lt_hi]
      · simp; nlinarith [b.lo_lt_hi]
  · rw [b.mem_toSet_of_horiz hh]
    simp only [p1, p2, hh, ↓reduceIte, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨hp1, hlo, hhi⟩
      refine ⟨(p 0 - b.lo) / (b.hi - b.lo),
        ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr b.lo_lt_hi).le,
         (div_le_one (sub_pos.mpr b.lo_lt_hi)).mpr (by linarith)⟩, ?_⟩
      refine PiLp.ext fun i ↦ ?_
      match i with
      | 0 =>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero]
        have hne : b.hi - b.lo ≠ 0 := (sub_pos.mpr b.lo_lt_hi).ne'
        field_simp [hne]; ring
      | 1 => simp [hp1]; ring
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp; ring
      · simp; nlinarith [b.lo_lt_hi]
      · simp; nlinarith [b.lo_lt_hi]

lemma convex_toSet (b : AxisSegment) : Convex ℝ b.toSet := by
  rw [b.toSet_eq_segment]; exact convex_segment b.p1 b.p2

lemma isClosed_toSet (b : AxisSegment) : IsClosed b.toSet := by
  cases hh : b.isHoriz <;> simp [toSet, hh, isClosed_horizSeg, isClosed_vertSeg]

lemma isCompact_toSet (b : AxisSegment) : IsCompact b.toSet := by
  rw [b.toSet_eq_segment, segment_eq_image]
  have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) • b.p1 + θ • b.p2) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  simpa [AffineMap.lineMap_apply_module] using isCompact_Icc.image hcont

lemma isConnected_toSet (b : AxisSegment) : IsConnected b.toSet := by
  rw [b.toSet_eq_segment]
  exact ⟨⟨b.p1, left_mem_segment ℝ b.p1 b.p2⟩, (convex_segment b.p1 b.p2).isPreconnected⟩

lemma diam_le_length (b : AxisSegment) {x y : Plane} (hx : x ∈ b.toSet) (hy : y ∈ b.toSet) :
    dist x y ≤ b.length := by
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh] at hx hy
    have hsq : dist x y ^ 2 ≤ b.length ^ 2 := by
      rw [dist_sq_plane, hx.1, hy.1, sub_self, zero_pow two_ne_zero, zero_add, length]
      have h1 : |x 1 - y 1| ≤ b.hi - b.lo := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (x 1 - y 1), sq_abs (x 1 - y 1), b.length_pos]
    nlinarith [dist_nonneg (x := x) (y := y), b.length_pos]
  · rw [b.mem_toSet_of_horiz hh] at hx hy
    have hsq : dist x y ^ 2 ≤ b.length ^ 2 := by
      rw [dist_sq_plane, hx.1, hy.1, sub_self, zero_pow two_ne_zero, add_zero, length]
      have h1 : |x 0 - y 0| ≤ b.hi - b.lo := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (x 0 - y 0), sq_abs (x 0 - y 0), b.length_pos]
    nlinarith [dist_nonneg (x := x) (y := y), b.length_pos]

lemma subset_ball_of_mem_toSet {b : AxisSegment} {y₀ c : Plane} {r : ℝ}
    (hy₀ : y₀ ∈ b.toSet) (hy₀c : dist y₀ c + b.length < r) :
    b.toSet ⊆ Metric.ball c r := fun z hz ↦ by
  rw [Metric.mem_ball]
  linarith [dist_triangle z y₀ c, b.diam_le_length hz hy₀]

lemma mem_toSet_diff_endpoints_closure (b : AxisSegment) {y : Plane} (hy : y ∈ b.toSet) :
    y ∈ closure (b.toSet \ b.endpoints) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh] at hy
    let δ := min (ε / 2) ((b.hi - b.lo) / 3)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith [b.lo_lt_hi])
    let t := if y 1 ≤ (b.lo + b.hi) / 2 then y 1 + δ else y 1 - δ
    have ht_lo : b.lo < t := by
      dsimp only [t]; split_ifs with h
      · linarith [hy.2.1, hδ]
      · have hmin : δ ≤ (b.hi - b.lo) / 3 := min_le_right _ _
        linarith [not_le.mp h, hmin]
    have ht_hi : t < b.hi := by
      dsimp only [t]; split_ifs with h
      · have hmin : δ ≤ (b.hi - b.lo) / 3 := min_le_right _ _
        linarith [h, hmin]
      · linarith [hy.2.2, hδ]
    refine ⟨mkPlane b.fixed t, ⟨?_, ?_⟩, ?_⟩
    · rw [b.mem_toSet_of_vert hh]; simp [ht_lo.le, ht_hi.le]
    · rintro (h1 | h2)
      · have := congrArg (fun p : Plane ↦ p 1) h1
        simp [p1, hh] at this; linarith
      · have := congrArg (fun p : Plane ↦ p 1) h2
        simp [p2, hh] at this; linarith
    · have hsq : dist y (mkPlane b.fixed t) ^ 2 = δ ^ 2 := by
        rw [dist_sq_plane, hy.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, zero_add]
        dsimp only [t]; split_ifs <;> ring
      have hmin : δ ≤ ε / 2 := min_le_left _ _
      nlinarith [dist_nonneg (x := y) (y := mkPlane b.fixed t), hδ, hε]
  · rw [b.mem_toSet_of_horiz hh] at hy
    let δ := min (ε / 2) ((b.hi - b.lo) / 3)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith [b.lo_lt_hi])
    let t := if y 0 ≤ (b.lo + b.hi) / 2 then y 0 + δ else y 0 - δ
    have ht_lo : b.lo < t := by
      dsimp only [t]; split_ifs with h
      · linarith [hy.2.1, hδ]
      · have hmin : δ ≤ (b.hi - b.lo) / 3 := min_le_right _ _
        linarith [not_le.mp h, hmin]
    have ht_hi : t < b.hi := by
      dsimp only [t]; split_ifs with h
      · have hmin : δ ≤ (b.hi - b.lo) / 3 := min_le_right _ _
        linarith [h, hmin]
      · linarith [hy.2.2, hδ]
    refine ⟨mkPlane t b.fixed, ⟨?_, ?_⟩, ?_⟩
    · rw [b.mem_toSet_of_horiz hh]; simp [ht_lo.le, ht_hi.le]
    · rintro (h1 | h2)
      · have := congrArg (fun p : Plane ↦ p 0) h1
        simp [p1, hh] at this; linarith
      · have := congrArg (fun p : Plane ↦ p 0) h2
        simp [p2, hh] at this; linarith
    · have hsq : dist y (mkPlane t b.fixed) ^ 2 = δ ^ 2 := by
        rw [dist_sq_plane, hy.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, add_zero]
        dsimp only [t]; split_ifs <;> ring
      have hmin : δ ≤ ε / 2 := min_le_left _ _
      nlinarith [dist_nonneg (x := y) (y := mkPlane t b.fixed), hδ, hε]

/-- A line segment and the boundary circle of an open ball intersect in finitely many points. -/
lemma inter_frontier_ball_finite (b : AxisSegment) (B : OpenBall) :
    (b.toSet ∩ frontier B.toSet).Finite := by
  have hQuadFin : ∀ (a c d r : ℝ),
      {t : ℝ | (t - a) ^ 2 + (c - d) ^ 2 = r ^ 2}.Finite := by
    intro a c d r
    let s : ℝ := r ^ 2 - (c - d) ^ 2
    by_cases hs : 0 ≤ s
    · refine ((Set.finite_singleton (a + Real.sqrt s)).insert (a - Real.sqrt s)).subset ?_
      intro t ht
      have ht' : (t - a) ^ 2 + (c - d) ^ 2 = r ^ 2 := ht
      have hsq : (t - a) ^ 2 = Real.sqrt s ^ 2 := by
        rw [Real.sq_sqrt hs]; dsimp only [s]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inr (by change t = a + Real.sqrt s; linarith)
      · exact Or.inl (by linarith)
    · refine Set.finite_empty.subset ?_
      intro t ht
      have ht' : (t - a) ^ 2 + (c - d) ^ 2 = r ^ 2 := ht
      have hs' : r ^ 2 - (c - d) ^ 2 < 0 := not_le.mp hs
      have : 0 ≤ (t - a) ^ 2 := sq_nonneg _
      linarith
  cases hh : b.isHoriz
  · refine ((hQuadFin (B.center 1) b.fixed (B.center 0) B.radius).image
      (fun t ↦ mkPlane b.fixed t)).subset ?_
    intro p ⟨hp, hfr⟩
    rw [B.frontier_toSet, Metric.mem_sphere] at hfr
    rw [b.mem_toSet_of_vert hh] at hp
    refine ⟨p 1, ?_, ?_⟩
    · have hsq : dist p B.center ^ 2 = B.radius ^ 2 := by rw [hfr]
      rw [dist_sq_plane, hp.1] at hsq
      change (p 1 - B.center 1) ^ 2 + (b.fixed - B.center 0) ^ 2 = B.radius ^ 2
      linarith
    · ext i; fin_cases i <;> simp [hp.1]
  · refine ((hQuadFin (B.center 0) b.fixed (B.center 1) B.radius).image
      (fun t ↦ mkPlane t b.fixed)).subset ?_
    intro p ⟨hp, hfr⟩
    rw [B.frontier_toSet, Metric.mem_sphere] at hfr
    rw [b.mem_toSet_of_horiz hh] at hp
    refine ⟨p 0, ?_, ?_⟩
    · have hsq : dist p B.center ^ 2 = B.radius ^ 2 := by rw [hfr]
      rw [dist_sq_plane, hp.1] at hsq
      change (p 0 - B.center 0) ^ 2 + (b.fixed - B.center 1) ^ 2 = B.radius ^ 2
      linarith
    · ext i; fin_cases i <;> simp [hp.1]

/-- An open ball intersecting an `AxisSegment` contains infinitely many points of it. -/
lemma inter_ball_infinite (b : AxisSegment) {B : OpenBall}
    (hne : (b.toSet ∩ B.toSet).Nonempty) : (b.toSet ∩ B.toSet).Infinite := by
  obtain ⟨y, hyb, hyB⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp B.isOpen_toSet y hyB
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh] at hyb
    let a := max b.lo (y 1 - r / 2)
    let c := min b.hi (y 1 + r / 2)
    have hac : a < c := by
      dsimp only [a, c]
      exact max_lt (lt_min b.lo_lt_hi (by linarith [hyb.2.1]))
        (lt_min (by linarith [hyb.2.2]) (by linarith))
    have hIoo : (Set.Ioo a c).Infinite := Set.Ioo_infinite hac
    refine (hIoo.image (f := fun t ↦ mkPlane b.fixed t) (fun t₁ _ t₂ _ heq ↦ by
      have := congrArg (fun p : Plane ↦ p 1) heq; simpa using this)).mono ?_
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only [a, c] at ht
      refine ⟨?_, hr_sub (Metric.mem_ball.mpr ?_)⟩
      · rw [b.mem_toSet_of_vert hh]; simp only [mkPlane_zero, mkPlane_one]
        exact ⟨trivial, (le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      · have hsq : dist (mkPlane b.fixed t) y ^ 2 < r ^ 2 := by
          rw [dist_sq_plane, hyb.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
            zero_pow two_ne_zero, zero_add]
          have h1 : -(r / 2) < t - y 1 := by linarith [(le_max_right _ _).trans_lt ht.1]
          have h2 : t - y 1 < r / 2 := by linarith [ht.2.trans_le (min_le_right _ _)]
          nlinarith
        nlinarith [dist_nonneg (x := mkPlane b.fixed t) (y := y), hr_pos]
  · rw [b.mem_toSet_of_horiz hh] at hyb
    let a := max b.lo (y 0 - r / 2)
    let c := min b.hi (y 0 + r / 2)
    have hac : a < c := by
      dsimp only [a, c]
      exact max_lt (lt_min b.lo_lt_hi (by linarith [hyb.2.1]))
        (lt_min (by linarith [hyb.2.2]) (by linarith))
    refine ((Set.Ioo_infinite hac).image (f := fun t ↦ mkPlane t b.fixed)
      (fun t₁ _ t₂ _ heq ↦ by
        have := congrArg (fun p : Plane ↦ p 0) heq; simpa using this)).mono ?_
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only [a, c] at ht
      refine ⟨?_, hr_sub (Metric.mem_ball.mpr ?_)⟩
      · rw [b.mem_toSet_of_horiz hh]; simp only [mkPlane_zero, mkPlane_one]
        exact ⟨trivial, (le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      · have hsq : dist (mkPlane t b.fixed) y ^ 2 < r ^ 2 := by
          rw [dist_sq_plane, hyb.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
            zero_pow two_ne_zero, add_zero]
          have h1 : -(r / 2) < t - y 0 := by linarith [(le_max_right _ _).trans_lt ht.1]
          have h2 : t - y 0 < r / 2 := by linarith [ht.2.trans_le (min_le_right _ _)]
          nlinarith
        nlinarith [dist_nonneg (x := mkPlane t b.fixed) (y := y), hr_pos]

end AxisSegment

end AxisSegments

section SegmentTrees

/-- Attachment relation `b ⊣ b'` between segments: `b ≠ b'` and an endpoint of `b` lies in `b'`
(`DTLR2.tex:457–458`). -/
def AttachRel (b b' : AxisSegment) : Prop :=
  b ≠ b' ∧ (b.endpoints ∩ b'.toSet).Nonempty

/-- Segment tree in `Plane` satisfying `(seg1)`–`(seg4)` (`DTLR2.tex:450–461`). -/
structure SegmentTree where
  /-- Set of axis-aligned line segments (branches) in the tree. -/
  branches : Set AxisSegment
  /-- Root branch of the segment tree. -/
  root : AxisSegment
  /-- `(seg1)` membership: the root belongs to `branches`. -/
  root_mem : root ∈ branches
  /-- `(seg1)` endpoints: the endpoints of `root` are disjoint from every other branch. -/
  seg1 : ∀ b ∈ branches, b ≠ root → Disjoint root.endpoints b.toSet
  /-- `(seg2)`: distinct intersecting branches meet at a single point, which is an endpoint of
  exactly one of them. -/
  seg2 : ∀ b₀ ∈ branches, ∀ b₁ ∈ branches, b₀ ≠ b₁ →
    (b₀.toSet ∩ b₁.toSet).Nonempty →
    ∃ y : Plane, b₀.toSet ∩ b₁.toSet = {y} ∧
      ((y ∈ b₀.endpoints ∧ y ∉ b₁.endpoints) ∨
       (y ∈ b₁.endpoints ∧ y ∉ b₀.endpoints))
  /-- `(seg3)`: for every non-root branch `b`, there is a unique branch `b' ≠ b` intersecting an
  endpoint of `b` (at a unique endpoint of `b`). -/
  seg3 : ∀ b ∈ branches, b ≠ root →
    ∃! p : Plane × AxisSegment,
      p.1 ∈ b.endpoints ∧ p.2 ∈ branches ∧ p.2 ≠ b ∧ p.1 ∈ p.2.toSet
  /-- `(seg4)`: there is no infinite ascending chain `b₀ ⊣ b₁ ⊣ b₂ ⊣ ...` in
  `branches`. -/
  seg4 : ¬ ∃ seq : ℕ → AxisSegment,
    (∀ n, seq n ∈ branches) ∧ (∀ n, AttachRel (seq n) (seq (n + 1)))

namespace SegmentTree

/-- Reflexive-transitive closure `b ⊣* b'` of `AttachRel` restricted to `Φ.branches`
(`DTLR2.tex:477`). -/
def AttachRelStar (Φ : SegmentTree) : AxisSegment → AxisSegment → Prop :=
  Relation.ReflTransGen (fun b b' ↦ b ∈ Φ.branches ∧ b' ∈ Φ.branches ∧ AttachRel b b')

/-- Image `im(Φ) = ⋃ b ∈ Φ, b` (`DTLR2.tex:482`). -/
def im (Φ : SegmentTree) : Set Plane :=
  ⋃ b ∈ Φ.branches, b.toSet

lemma mem_im_iff {Φ : SegmentTree} {y : Plane} :
    y ∈ Φ.im ↔ ∃ b ∈ Φ.branches, y ∈ b.toSet := by
  simp [im]

lemma subset_im {Φ : SegmentTree} {b : AxisSegment} (hb : b ∈ Φ.branches) : b.toSet ⊆ Φ.im :=
  Set.subset_biUnion_of_mem hb

lemma attachRel_irrefl (b : AxisSegment) : ¬ AttachRel b b := fun h ↦ h.1 rfl

lemma not_attachRel_root (Φ : SegmentTree) {b : AxisSegment} (hb : b ∈ Φ.branches) :
    ¬ AttachRel Φ.root b := by
  rintro ⟨hne, y, hy1, hy2⟩
  exact Set.disjoint_left.mp (Φ.seg1 b hb hne.symm) hy1 hy2

lemma attachRelStar_parent_mem_branches {Φ : SegmentTree} {b b' : AxisSegment}
    (hb : b ∈ Φ.branches) (hstar : Φ.AttachRelStar b b') : b' ∈ Φ.branches := by
  induction hstar with
  | refl => exact hb
  | tail _ hstep _ => exact hstep.2.1

lemma attachRelStar_trans {Φ : SegmentTree} {b₁ b₂ b₃ : AxisSegment}
    (h12 : Φ.AttachRelStar b₁ b₂) (h23 : Φ.AttachRelStar b₂ b₃) :
    Φ.AttachRelStar b₁ b₃ :=
  Relation.ReflTransGen.trans h12 h23

lemma attachRelStar_antisymm {Φ : SegmentTree} {b₁ b₂ : AxisSegment}
    (h12 : Φ.AttachRelStar b₁ b₂) (h21 : Φ.AttachRelStar b₂ b₁) : b₁ = b₂ := by
  by_contra hne
  have hstep : ∀ {u v : AxisSegment},
      Φ.AttachRelStar u v → u ≠ v →
      ∃ w, u ∈ Φ.branches ∧ w ∈ Φ.branches ∧ AttachRel u w ∧
        Φ.AttachRelStar w v := by
    intro u v huv hne'
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hne'
    | head hfirst _ _ => exact ⟨_, hfirst.1, hfirst.2.1, hfirst.2.2, ‹_›⟩
  obtain ⟨c₁, hb1, hc1, har1, hc1_2⟩ := hstep h12 hne
  have step_cycle : ∀ u : AxisSegment,
      (u ∈ Φ.branches ∧ Φ.AttachRelStar u b₁ ∧ Φ.AttachRelStar b₁ u) →
      ∃ v, v ∈ Φ.branches ∧ AttachRel u v ∧
        Φ.AttachRelStar v b₁ ∧ Φ.AttachRelStar b₁ v := by
    intro u ⟨hu, hu1, h1u⟩
    by_cases hEq : u = b₁
    · subst u
      exact ⟨c₁, hc1, har1, hc1_2.trans h21,
        Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨hb1, hc1, har1⟩⟩
    · obtain ⟨v, _, hv, huv, hv1⟩ := hstep hu1 hEq
      exact ⟨v, hv, huv, hv1, Relation.ReflTransGen.tail h1u ⟨hu, hv, huv⟩⟩
  let S :=
    {u : AxisSegment // u ∈ Φ.branches ∧ Φ.AttachRelStar u b₁ ∧ Φ.AttachRelStar b₁ u}
  let next : S → S := fun s ↦
    let h := step_cycle s.1 s.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  let seq : ℕ → S :=
    Nat.rec ⟨b₁, hb1, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      (fun _ s ↦ next s)
  refine Φ.seg4 ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ ?_⟩
  exact (step_cycle (seq n).1 (seq n).2).choose_spec.2.1

/-- Canonical parent branch of a non-root branch `b ≠ Φ.root` (`DTLR2.tex:457`). -/
noncomputable def parent (Φ : SegmentTree) {b : AxisSegment} (hb : b ∈ Φ.branches)
    (hroot : b ≠ Φ.root) : AxisSegment :=
  (Φ.seg3 b hb hroot).choose.2

lemma parent_spec (Φ : SegmentTree) {b : AxisSegment} (hb : b ∈ Φ.branches)
    (hroot : b ≠ Φ.root) :
    Φ.parent hb hroot ∈ Φ.branches ∧ AttachRel b (Φ.parent hb hroot) := by
  have h := (Φ.seg3 b hb hroot).choose_spec.1
  exact ⟨h.2.1, h.2.2.1.symm, ⟨_, h.1, h.2.2.2⟩⟩

/-- Every branch in `Φ.branches` satisfies `b ⊣* Φ.root` (`DTLR2.tex:459–460`). -/
lemma attachRelStar_root (Φ : SegmentTree) {b : AxisSegment} (hb : b ∈ Φ.branches) :
    Φ.AttachRelStar b Φ.root := by
  by_contra hnot
  have hstep : ∀ u : AxisSegment, u ∈ Φ.branches ∧ ¬ Φ.AttachRelStar u Φ.root →
      ∃ v, v ∈ Φ.branches ∧ AttachRel u v ∧ ¬ Φ.AttachRelStar v Φ.root := by
    intro u ⟨hu, hun⟩
    have hne : u ≠ Φ.root := fun h ↦ hun (h ▸ Relation.ReflTransGen.refl)
    obtain ⟨hv_mem, huv⟩ := Φ.parent_spec hu hne
    exact ⟨Φ.parent hu hne, hv_mem, huv, fun hv_root ↦
      hun (Relation.ReflTransGen.head ⟨hu, hv_mem, huv⟩ hv_root)⟩
  let next : {u : AxisSegment // u ∈ Φ.branches ∧ ¬ Φ.AttachRelStar u Φ.root} →
      {u : AxisSegment // u ∈ Φ.branches ∧ ¬ Φ.AttachRelStar u Φ.root} :=
    fun s ↦ let h := hstep s.1 s.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  let seq : ℕ → {u : AxisSegment // u ∈ Φ.branches ∧ ¬ Φ.AttachRelStar u Φ.root} :=
    Nat.rec ⟨b, hb, hnot⟩ (fun _ s ↦ next s)
  exact Φ.seg4 ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1,
    fun n ↦ (hstep (seq n).1 (seq n).2).choose_spec.2.1⟩

/-- If `y ∈ b₀ ∩ b₁` for distinct `b₀, b₁ ∈ Φ.branches`, then `b₀ ⊣ b₁` or `b₁ ⊣ b₀`. -/
lemma attachRel_or_symm_of_mem_inter {Φ : SegmentTree} {b₀ b₁ : AxisSegment}
    (h0 : b₀ ∈ Φ.branches) (h1 : b₁ ∈ Φ.branches) (hne : b₀ ≠ b₁)
    {y : Plane} (hy0 : y ∈ b₀.toSet) (hy1 : y ∈ b₁.toSet) :
    (AttachRel b₀ b₁ ∧ y ∈ b₀.endpoints ∧ y ∉ b₁.endpoints) ∨
      (AttachRel b₁ b₀ ∧ y ∈ b₁.endpoints ∧ y ∉ b₀.endpoints) := by
  obtain ⟨y', hy'eq, (⟨hy'0, hy'1⟩ | ⟨hy'1, hy'0⟩)⟩ :=
    Φ.seg2 b₀ h0 b₁ h1 hne ⟨y, hy0, hy1⟩
  · have hyy' : y = y' := by
      have : y ∈ ({y'} : Set Plane) := hy'eq ▸ ⟨hy0, hy1⟩; exact this
    subst hyy'
    exact Or.inl ⟨⟨hne, y, hy'0, hy1⟩, hy'0, hy'1⟩
  · have hyy' : y = y' := by
      have : y ∈ ({y'} : Set Plane) := hy'eq ▸ ⟨hy0, hy1⟩; exact this
    subst hyy'
    exact Or.inr ⟨⟨hne.symm, y, hy'1, hy0⟩, hy'1, hy'0⟩

/-- Every `y ∈ Φ.im` belongs to a unique branch `b₀ ∈ Φ.branches` that is not attached to
any other branch at `y` (`DTLR2.tex:484–485`). -/
lemma exists_unique_parent_branch_at {Φ : SegmentTree} {y : Plane} (hy : y ∈ Φ.im) :
    ∃! b₀ : AxisSegment, b₀ ∈ Φ.branches ∧ y ∈ b₀.toSet ∧
      ∀ b₁ ∈ Φ.branches, y ∈ b₁.toSet → b₁ ≠ b₀ → AttachRel b₁ b₀ := by
  classical
  by_cases hInt : ∃ b₀ ∈ Φ.branches, y ∈ b₀.toSet ∧ y ∉ b₀.endpoints
  · obtain ⟨b₀, hb0, hy0, hnot0⟩ := hInt
    refine ⟨b₀, ⟨hb0, hy0, fun b₁ hb1 hy1 hne1 ↦ ?_⟩, ?_⟩
    · rcases Φ.attachRel_or_symm_of_mem_inter hb1 hb0 hne1 hy1 hy0 with h | h
      · exact h.1
      · exact False.elim (hnot0 h.2.1)
    · rintro b₀' ⟨hb0', hy0', hfor⟩
      by_contra hne
      rcases Φ.attachRel_or_symm_of_mem_inter hb0' hb0 hne hy0' hy0 with h | h
      · exact hne (Φ.attachRelStar_antisymm
          (Relation.ReflTransGen.single ⟨hb0', hb0, h.1⟩)
          (Relation.ReflTransGen.single ⟨hb0, hb0', hfor b₀ hb0 hy0 (Ne.symm hne)⟩))
      · exact hnot0 h.2.1
  · push Not at hInt
    obtain ⟨b₀, hb0, hy0⟩ := mem_im_iff.mp hy
    refine ⟨b₀, ⟨hb0, hy0, fun b₁ hb1 hy1 hne1 ↦ ?_⟩, ?_⟩
    · exfalso
      rcases Φ.attachRel_or_symm_of_mem_inter hb1 hb0 hne1 hy1 hy0 with h | h
      · exact h.2.2 (hInt b₀ hb0 hy0)
      · exact h.2.2 (hInt b₁ hb1 hy1)
    · rintro b₀' ⟨hb0', hy0', _⟩
      by_contra hne
      rcases Φ.attachRel_or_symm_of_mem_inter hb0' hb0 hne hy0' hy0 with h | h
      · exact h.2.2 (hInt b₀ hb0 hy0)
      · exact h.2.2 (hInt b₀' hb0' hy0')

/-- The canonical map `φ : im(Φ) → Φ` (`DTLR2.tex:484–485`), extended arbitrarily outside
`Φ.im`. -/
noncomputable def branchAt (Φ : SegmentTree) (y : Plane) : AxisSegment :=
  let _ := Classical.propDecidable
  if hy : y ∈ Φ.im then (Φ.exists_unique_parent_branch_at hy).choose else Φ.root

lemma branchAt_mem (Φ : SegmentTree) {y : Plane} (hy : y ∈ Φ.im) :
    Φ.branchAt y ∈ Φ.branches := by
  classical
  dsimp only [branchAt]; split_ifs
  exact (Φ.exists_unique_parent_branch_at hy).choose_spec.1.1

lemma mem_branchAt (Φ : SegmentTree) {y : Plane} (hy : y ∈ Φ.im) :
    y ∈ (Φ.branchAt y).toSet := by
  classical
  dsimp only [branchAt]; split_ifs
  exact (Φ.exists_unique_parent_branch_at hy).choose_spec.1.2.1

lemma branchAt_attachRel_of_mem (Φ : SegmentTree) {y : Plane} (hy : y ∈ Φ.im)
    {b₁ : AxisSegment} (hb1 : b₁ ∈ Φ.branches) (hy1 : y ∈ b₁.toSet) (hne : b₁ ≠ Φ.branchAt y) :
    AttachRel b₁ (Φ.branchAt y) := by
  classical
  have hspec := (Φ.exists_unique_parent_branch_at hy).choose_spec.1.2.2
  have hch : Φ.branchAt y = (Φ.exists_unique_parent_branch_at hy).choose := by
    dsimp only [branchAt]; split_ifs; rfl
  rw [hch]
  exact hspec b₁ hb1 hy1 (hch ▸ hne)

lemma branchAt_eq_of_spec (Φ : SegmentTree) {y : Plane} (hy : y ∈ Φ.im)
    {b₀ : AxisSegment} (hb0 : b₀ ∈ Φ.branches) (hy0 : y ∈ b₀.toSet)
    (hfor : ∀ b₁ ∈ Φ.branches, y ∈ b₁.toSet → b₁ ≠ b₀ → AttachRel b₁ b₀) :
    Φ.branchAt y = b₀ := by
  classical
  have hch : Φ.branchAt y = (Φ.exists_unique_parent_branch_at hy).choose := by
    dsimp only [branchAt]; split_ifs; rfl
  rw [hch]
  exact ((Φ.exists_unique_parent_branch_at hy).choose_spec.2 b₀ ⟨hb0, hy0, hfor⟩).symm

lemma branchAt_eq_of_not_endpoints (Φ : SegmentTree) {b : AxisSegment} (hb : b ∈ Φ.branches)
    {y : Plane} (hy : y ∈ b.toSet) (hnot : y ∉ b.endpoints) :
    Φ.branchAt y = b := by
  classical
  have hyim : y ∈ Φ.im := mem_im_iff.mpr ⟨b, hb, hy⟩
  dsimp only [branchAt]; split_ifs
  symm
  apply (Φ.exists_unique_parent_branch_at hyim).choose_spec.2 b
  refine ⟨hb, hy, fun b₁ hb1 hy1 hne ↦ ?_⟩
  rcases Φ.attachRel_or_symm_of_mem_inter hb1 hb hne hy1 hy with h | h
  · exact h.1
  · exact False.elim (hnot h.2.1)

lemma branchAt_eq_of_attach (Φ : SegmentTree) {b₀ b₁ : AxisSegment}
    (hb0 : b₀ ∈ Φ.branches) (hb1 : b₁ ∈ Φ.branches) (har : AttachRel b₁ b₀)
    {y : Plane} (hy0 : y ∈ b₀.toSet) (hy1 : y ∈ b₁.toSet) :
    Φ.branchAt y = b₀ := by
  have hne : b₁ ≠ b₀ := har.1
  rcases Φ.attachRel_or_symm_of_mem_inter hb1 hb0 hne hy1 hy0 with h | h
  · exact Φ.branchAt_eq_of_not_endpoints hb0 hy0 h.2.2
  · exfalso
    exact hne (Φ.attachRelStar_antisymm
      (Relation.ReflTransGen.single ⟨hb1, hb0, har⟩)
      (Relation.ReflTransGen.single ⟨hb0, hb1, h.1⟩))

lemma branchAt_eq_of_mem_diff (Φ : SegmentTree) {b : AxisSegment} (hb : b ∈ Φ.branches)
    {y : Plane} (hy : y ∈ b.toSet)
    (hother : ∀ b' ∈ Φ.branches, b' ≠ b → y ∉ b'.toSet) :
    Φ.branchAt y = b := by
  classical
  have hyim : y ∈ Φ.im := mem_im_iff.mpr ⟨b, hb, hy⟩
  dsimp only [branchAt]; split_ifs
  symm
  refine (Φ.exists_unique_parent_branch_at hyim).choose_spec.2 b
    ⟨hb, hy, fun b₁ hb1 hy1 hne ↦ ?_⟩
  exact False.elim (hother b₁ hb1 hne hy1)

lemma isClosed_im_of_finite {Φ : SegmentTree} (hΦ : Φ.branches.Finite) : IsClosed Φ.im :=
  hΦ.isClosed_biUnion fun b _ ↦ b.isClosed_toSet

lemma interior_im_eq_empty_of_finite {Φ : SegmentTree} (hΦ : Φ.branches.Finite) :
    interior Φ.im = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let B : OpenBall := ⟨x, r, hr_pos⟩
  have hB_sub : B.toSet ⊆ Φ.im := hr_sub.trans interior_subset
  have hnot : ∃ z ∈ B.toSet, z ∉ Φ.im := by
    let H : Finset (ℝ × ℝ × ℝ) :=
      (hΦ.toFinset.filter (fun b ↦ b.isHoriz = true)).image (fun b ↦ (b.fixed, b.lo, b.hi))
    let V : Finset (ℝ × ℝ × ℝ) :=
      (hΦ.toFinset.filter (fun b ↦ b.isHoriz = false)).image (fun b ↦ (b.fixed, b.lo, b.hi))
    let BadY : Finset ℝ := H.image Prod.fst
    let BadX : Finset ℝ := V.image Prod.fst
    have hx_ex : ∃ x₀ ∈ Set.Ioo (x 0 - r / 2) (x 0 + r / 2), x₀ ∉ (BadX : Set ℝ) :=
      (Set.Ioo_infinite (by linarith : x 0 - r / 2 < x 0 + r / 2)).sdiff BadX.finite_toSet
        |>.nonempty
    have hy_ex : ∃ y₀ ∈ Set.Ioo (x 1 - r / 2) (x 1 + r / 2), y₀ ∉ (BadY : Set ℝ) :=
      (Set.Ioo_infinite (by linarith : x 1 - r / 2 < x 1 + r / 2)).sdiff BadY.finite_toSet
        |>.nonempty
    obtain ⟨x₀, hx₀, hx₀_not⟩ := hx_ex
    obtain ⟨y₀, hy₀, hy₀_not⟩ := hy_ex
    refine ⟨mkPlane x₀ y₀, ?_, ?_⟩
    · rw [OpenBall.mem_toSet]
      have hsq : dist (mkPlane x₀ y₀) x ^ 2 < r ^ 2 := by
        rw [dist_sq_plane]; simp only [mkPlane_zero, mkPlane_one]
        have hx1 : (x₀ - x 0) ^ 2 < (r / 2) ^ 2 := by nlinarith [hx₀.1, hx₀.2]
        have hy1 : (y₀ - x 1) ^ 2 < (r / 2) ^ 2 := by nlinarith [hy₀.1, hy₀.2]
        nlinarith
      nlinarith [dist_nonneg (x := mkPlane x₀ y₀) (y := x), hr_pos]
    · rw [mem_im_iff]; rintro ⟨b, hb, hmem⟩
      cases hh : b.isHoriz
      · rw [b.mem_toSet_of_vert hh] at hmem
        apply hy₀_not
        have hmemV : (b.fixed, b.lo, b.hi) ∈ V := Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨hΦ.mem_toFinset.mpr hb, hh⟩, rfl⟩
        exact False.elim (hx₀_not (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨_, hmemV, by simpa using hmem.1.symm⟩)))
      · rw [b.mem_toSet_of_horiz hh] at hmem
        exact hy₀_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨_, Finset.mem_image.mpr
            ⟨b, Finset.mem_filter.mpr ⟨hΦ.mem_toFinset.mpr hb, hh⟩, rfl⟩,
            by simpa using hmem.1.symm⟩))
  obtain ⟨z, hzB, hznot⟩ := hnot
  exact hznot (hB_sub hzB)

lemma epsGrid_finite_diff_im {ε : ℝ} (hε : 0 < ε) (Θ : OpenBallTree) (hΘ : Θ.balls.Finite)
    (Φ : SegmentTree) (hΦ : Φ.branches.Finite) :
    (epsGrid ε (Θ.treeInterior \ Φ.im)).Finite := by
  let H : Set (ℝ × ℝ × ℝ) :=
    (fun b : AxisSegment ↦ (b.fixed, b.lo, b.hi)) '' {b ∈ Φ.branches | b.isHoriz = true}
  let V : Set (ℝ × ℝ × ℝ) :=
    (fun b : AxisSegment ↦ (b.fixed, b.lo, b.hi)) '' {b ∈ Φ.branches | b.isHoriz = false}
  have hH : H.Finite := (hΦ.subset (Set.sep_subset Φ.branches _)).image _
  have hV : V.Finite := (hΦ.subset (Set.sep_subset Φ.branches _)).image _
  have him : Φ.im = (⋃ s ∈ H, horizSeg s) ∪ (⋃ s ∈ V, vertSeg s) := by
    ext p
    simp only [mem_im_iff, Set.mem_union, Set.mem_iUnion, H, V, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, hp⟩
      cases hh : b.isHoriz
      · right; refine ⟨(b.fixed, b.lo, b.hi), ⟨b, ⟨hb, hh⟩, rfl⟩, ?_⟩
        rw [b.mem_toSet_of_vert hh] at hp; exact hp
      · left; refine ⟨(b.fixed, b.lo, b.hi), ⟨b, ⟨hb, hh⟩, rfl⟩, ?_⟩
        rw [b.mem_toSet_of_horiz hh] at hp; exact hp
    · rintro (⟨_, ⟨b, ⟨hb, hh⟩, rfl⟩, hp⟩ | ⟨_, ⟨b, ⟨hb, hh⟩, rfl⟩, hp⟩)
      · exact ⟨b, hb, (b.mem_toSet_of_horiz hh).mpr hp⟩
      · exact ⟨b, hb, (b.mem_toSet_of_vert hh).mpr hp⟩
  rw [him]
  exact epsGrid_finite_diff_hv hε Θ hΘ hH hV

end SegmentTree

end SegmentTrees

section TreeMapsAndPinching

/-- Tree map from an open ball tree `Θ` to a segment tree `Φ` (`Definition \ref{treemaps}`,
`DTLR2.tex:486–503`). -/
structure IsTreeMap (f : Plane → Plane) (Θ : OpenBallTree) (Φ : SegmentTree)
    (f_ : OpenBall → AxisSegment) : Prop where
  /-- `f` is continuous on `Θ.root`. -/
  cont : ContinuousOn f Θ.root.toSet
  /-- `f_` is a bijection between `Θ.balls` and `Φ.branches`. -/
  bijOn : Set.BijOn f_ Θ.balls Φ.branches
  /-- `f_` is an order isomorphism (`B₂ ⊆ B₁ ↔ f_(B₂) ⊣* f_(B₁)`). -/
  order_iso : ∀ B₁ ∈ Θ.balls, ∀ B₂ ∈ Θ.balls,
    B₂.toSet ⊆ B₁.toSet ↔ Φ.AttachRelStar (f_ B₂) (f_ B₁)
  /-- `f` maps `Θ.dom` into `Φ.im`. -/
  maps_dom : ∀ x ∈ Θ.dom, f x ∈ Φ.im
  /-- `φ ∘ f = f_ ∘ θ` on `Θ.dom`. -/
  commutes_dom : ∀ x (hx : x ∈ Θ.dom), Φ.branchAt (f x) = f_ (Θ.minBall x hx)

lemma IsTreeMap.mapsTo_dom {f : Plane → Plane} {Θ : OpenBallTree} {Φ : SegmentTree}
    {f_ : OpenBall → AxisSegment} (hf : IsTreeMap f Θ Φ f_)
    {B : OpenBall} (hB : B ∈ Θ.balls) {x : Plane} (hx : x ∈ Θ.dom) (hxB : x ∈ B.toSet) :
    f x ∈ (f_ B).toSet ∨
      ∃ b' ∈ Φ.branches, Φ.AttachRelStar b' (f_ B) ∧ f x ∈ b'.toSet := by
  have hsub : (Θ.minBall x hx).toSet ⊆ B.toSet :=
    Θ.minBall_subset_of_mem_ancestors hx ⟨hB, hxB⟩
  have hstar : Φ.AttachRelStar (f_ (Θ.minBall x hx)) (f_ B) :=
    (hf.order_iso B hB (Θ.minBall x hx) (Θ.minBall_mem_ancestors hx).1).mp hsub
  rw [← hf.commutes_dom x hx] at hstar
  exact Or.inr ⟨Φ.branchAt (f x), Φ.branchAt_mem (hf.maps_dom x hx), hstar,
    Φ.mem_branchAt (hf.maps_dom x hx)⟩

/-- Pinching predicate `fhat ≻_{B₀}^{B₁ → b₁} f` (`DTLR2.tex:508–519`). -/
structure IsPinching (U : Set Plane) (f fhat : Plane → Plane)
    (B₀ B₁ : OpenBall) (b₀ b₁ : AxisSegment) : Prop where
  /-- `(pin1)` `fhat` is continuous on `U`. -/
  pin1 : ContinuousOn fhat U
  /-- `(pin2)` `fhat` agrees with `f` on `U \ B₀`. -/
  pin2 : ∀ x ∈ U \ B₀.toSet, fhat x = f x
  /-- `(pin3)` `fhat` maps `B₀ \ B₁` into `b₀`. -/
  pin3 : ∀ x ∈ B₀.toSet \ B₁.toSet, fhat x ∈ b₀.toSet
  /-- `(pin4)` `fhat '' B₁ = b₁ \ b₀`. -/
  pin4 : fhat '' B₁.toSet = b₁.toSet \ b₀.toSet

/-- **`Lemma \ref{pinch}` (`DTLR2.tex:520–550`)**: Constructive pinching of `B₁` at `B₀` onto
`b₁` (with `b₁ ⊆ Metric.ball c r` and `f(B₀) ⊆ Metric.ball c r`, giving `IsPinching` and
the tight `Metric.ball c r` image bound used in `Lemma \ref{next}`; see
`Papers/arxiv_2611_12499/README.md`). -/
theorem exists_pinch {U : Set Plane} {f : Plane → Plane}
    (hf : ContinuousOn f U) {B₀ B₁ : OpenBall}
    (hB1_cl : closure B₁.toSet ⊆ B₀.toSet)
    {b₀ b₁ : AxisSegment}
    (hinter_eq : ∃ y₀ : Plane, b₁.toSet ∩ b₀.toSet = {y₀} ∧
      y₀ ∈ b₁.endpoints ∧ y₀ ∉ b₀.endpoints)
    (hfb0 : ∀ x ∈ B₀.toSet, f x ∈ b₀.toSet)
    {c : Plane} {r : ℝ} (hr_pos : 0 < r)
    (hf_ball : ∀ x ∈ B₀.toSet, f x ∈ Metric.ball c r)
    (hb1_ball : b₁.toSet ⊆ Metric.ball c r) :
    ∃ fhat : Plane → Plane,
      IsPinching U f fhat B₀ B₁ b₀ b₁ ∧
      (∀ x ∈ B₀.toSet, fhat x ∈ Metric.ball c r) ∧
      (∀ x ∈ U, dist (fhat x) (f x) < 2 * r) ∧
      (∀ x ∈ B₀.toSet \ B₁.toSet, ∀ p ∈ b₀.endpoints, f x ≠ p → fhat x ≠ p) := by
  classical
  obtain ⟨y₀, hy0_inter, hy0_end, hy0_not_b0⟩ := hinter_eq
  have hy0_b1 : y₀ ∈ b₁.toSet := b₁.endpoints_subset_toSet hy0_end
  have hy0_b0 : y₀ ∈ b₀.toSet := by
    have : y₀ ∈ ({y₀} : Set Plane) := rfl
    exact (hy0_inter ▸ this).2
  have hy0_ball : y₀ ∈ Metric.ball c r := hb1_ball hy0_b1
  let y₁ : Plane := if y₀ = b₁.p1 then b₁.p2 else b₁.p1
  have hy1_end : y₁ ∈ b₁.endpoints := by
    dsimp only [y₁]; split_ifs <;> [exact b₁.p2_mem_endpoints; exact b₁.p1_mem_endpoints]
  have hy1_ne : y₁ ≠ y₀ := by
    dsimp only [y₁]; split_ifs with h
    · exact fun h' ↦ b₁.p1_ne_p2 (h ▸ h'.symm)
    · exact fun h' ↦ b₁.p1_ne_p2 (h'.trans (hy0_end.resolve_left h))
  have hy1_not_b0 : y₁ ∉ b₀.toSet := fun h ↦ hy1_ne (by
    have hy1_mem : y₁ ∈ ({y₀} : Set Plane) :=
      hy0_inter ▸ ⟨b₁.endpoints_subset_toSet hy1_end, h⟩
    exact hy1_mem)
  have hdist_lt : dist B₁.center B₀.center + B₁.radius < B₀.radius := by
    let dir : Plane := if B₁.center = B₀.center then mkPlane 1 0
      else (1 / dist B₁.center B₀.center) • (B₁.center - B₀.center)
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp only [dir]; split_ifs with h
      · exact norm_mkPlane_one_zero
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dist_pos.mpr h)),
          ← dist_eq_norm, one_div_mul_cancel (dist_pos.mpr h).ne']
    let z : Plane := B₁.center + B₁.radius • dir
    have hz_cl : z ∈ closure B₁.toSet := by
      rw [OpenBall.closure_toSet B₁, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, hdir_norm, mul_one, Real.norm_eq_abs, abs_of_pos B₁.radius_pos]
    have hz_B0 : z ∈ B₀.toSet := hB1_cl hz_cl
    rw [OpenBall.mem_toSet] at hz_B0
    have hz_dist : dist z B₀.center = dist B₁.center B₀.center + B₁.radius := by
      dsimp only [z, dir]; split_ifs with h
      · rw [h, dist_self, zero_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
          norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos B₁.radius_pos]
      · have hpos : 0 < 1 + B₁.radius / dist B₁.center B₀.center :=
          add_pos_of_pos_of_nonneg zero_lt_one
            (div_nonneg B₁.radius_pos.le (dist_pos.mpr h).le)
        have hvec : (B₁.center + B₁.radius • ((1 / dist B₁.center B₀.center) •
            (B₁.center - B₀.center))) - B₀.center =
            (1 + B₁.radius / dist B₁.center B₀.center) • (B₁.center - B₀.center) := by
          module
        rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm]
        have hne : dist B₁.center B₀.center ≠ 0 := (dist_pos.mpr h).ne'
        field_simp [hne]
    linarith
  let r₀ : ℝ := B₁.radius + (B₀.radius - dist B₁.center B₀.center - B₁.radius) / 2
  have hr1_lt_r0 : B₁.radius < r₀ := by dsimp only [r₀]; linarith
  have hr0_ub : r₀ + dist B₁.center B₀.center < B₀.radius := by dsimp only [r₀]; linarith
  let u : Plane → ℝ := fun x ↦
    max 0 (min 1 ((r₀ - dist x B₁.center) / (r₀ - B₁.radius)))
  let v : Plane → ℝ := fun x ↦
    max 0 (min 1 (1 - dist x B₁.center / B₁.radius))
  let p₀ : Plane → Plane := fun x ↦ (1 - u x) • f x + u x • y₀
  let fhat : Plane → Plane := fun x ↦ (1 - v x) • p₀ x + v x • y₁
  have hu_cont : Continuous u := by
    refine continuous_const.max (continuous_const.min ?_)
    exact (continuous_const.sub (continuous_id.dist continuous_const)).div_const _
  have hv_cont : Continuous v := by
    refine continuous_const.max (continuous_const.min ?_)
    exact continuous_const.sub ((continuous_id.dist continuous_const).div_const _)
  have hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hv_bounds : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hu_one : ∀ x ∈ B₁.toSet, u x = 1 := fun x hx ↦ by
    rw [OpenBall.mem_toSet] at hx
    have hge : 1 ≤ (r₀ - dist x B₁.center) / (r₀ - B₁.radius) :=
      (one_le_div (sub_pos.mpr hr1_lt_r0)).mpr (by linarith)
    dsimp only [u]; rw [min_eq_left hge, max_eq_right zero_le_one]
  have hv_pos : ∀ x ∈ B₁.toSet, 0 < v x := fun x hx ↦ by
    rw [OpenBall.mem_toSet] at hx
    have hlt : 0 < 1 - dist x B₁.center / B₁.radius :=
      sub_pos.mpr ((div_lt_one B₁.radius_pos).mpr hx)
    have hle : 1 - dist x B₁.center / B₁.radius ≤ 1 :=
      sub_le_self _ (div_nonneg dist_nonneg B₁.radius_pos.le)
    dsimp only [v]; rw [min_eq_right hle, max_eq_right hlt.le]
    exact hlt
  have hv_zero : ∀ x ∉ B₁.toSet, v x = 0 := fun x hx ↦ by
    rw [OpenBall.mem_toSet, not_lt] at hx
    have hle : 1 - dist x B₁.center / B₁.radius ≤ 0 :=
      sub_nonpos.mpr ((one_le_div B₁.radius_pos).mpr hx)
    dsimp only [v]; rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hu_zero : ∀ x ∉ B₀.toSet, u x = 0 := fun x hx ↦ by
    rw [OpenBall.mem_toSet, not_lt] at hx
    have htri := dist_triangle B₀.center B₁.center x
    rw [dist_comm B₀.center x, dist_comm B₀.center B₁.center, dist_comm B₁.center x] at htri
    have hle : r₀ ≤ dist x B₁.center := by linarith [hr0_ub]
    have hdiv : (r₀ - dist x B₁.center) / (r₀ - B₁.radius) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hr1_lt_r0).le
    dsimp only [u]; rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]
  have hb1_seg : b₁.toSet = segment ℝ y₀ y₁ := by
    rw [b₁.toSet_eq_segment]
    dsimp only [y₁]; split_ifs with h
    · rw [h]
    · have h0 : y₀ = b₁.p2 := hy0_end.resolve_left h
      rw [h0, segment_symm]
  have hp0_mem_b0 : ∀ x ∈ B₀.toSet, p₀ x ∈ b₀.toSet := fun x hx ↦ by
    have hconv := b₀.convex_toSet
    rw [convex_iff_segment_subset] at hconv
    exact hconv (hfb0 x hx) hy0_b0
      ⟨1 - u x, u x, sub_nonneg.mpr (hu_bounds x).2, (hu_bounds x).1,
        sub_add_cancel _ _, rfl⟩
  have hp0_mem_ball : ∀ x ∈ B₀.toSet, p₀ x ∈ Metric.ball c r := fun x hx ↦ by
    have hconv := convex_ball c r
    rw [convex_iff_segment_subset] at hconv
    exact hconv (hf_ball x hx) hy0_ball
      ⟨1 - u x, u x, sub_nonneg.mpr (hu_bounds x).2, (hu_bounds x).1,
        sub_add_cancel _ _, rfl⟩
  have hpin1 : ContinuousOn fhat U := by
    have hp0_cont : ContinuousOn p₀ U :=
      ((continuousOn_const.sub hu_cont.continuousOn).smul hf).add
        (hu_cont.continuousOn.smul continuousOn_const)
    exact ((continuousOn_const.sub hv_cont.continuousOn).smul hp0_cont).add
      (hv_cont.continuousOn.smul continuousOn_const)
  have hpin2 : ∀ x ∈ U \ B₀.toSet, fhat x = f x := fun x ⟨_, hx⟩ ↦ by
    have hx1 : x ∉ B₁.toSet := fun h ↦ hx (hB1_cl (subset_closure h))
    simp only [fhat, p₀, hu_zero x hx, hv_zero x hx1, sub_zero, one_smul, zero_smul, add_zero]
  have hpin3 : ∀ x ∈ B₀.toSet \ B₁.toSet, fhat x ∈ b₀.toSet :=
    fun x ⟨hx0, hx1⟩ ↦ by
      simp only [fhat, hv_zero x hx1, sub_zero, one_smul, zero_smul, add_zero]
      exact hp0_mem_b0 x hx0
  have hpin4 : fhat '' B₁.toSet = b₁.toSet \ b₀.toSet := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hfx : fhat x = (1 - v x) • y₀ + v x • y₁ := by
        simp only [fhat, p₀, hu_one x hx, sub_self, zero_smul, one_smul, zero_add]
      rw [hfx]
      refine ⟨?_, fun hb0 ↦ ?_⟩
      · rw [hb1_seg]
        exact ⟨1 - v x, v x, sub_nonneg.mpr (hv_bounds x).2, (hv_bounds x).1,
          sub_add_cancel _ _, rfl⟩
      · have hz1 : (1 - v x) • y₀ + v x • y₁ ∈ b₁.toSet := by
          rw [hb1_seg]
          exact ⟨1 - v x, v x, sub_nonneg.mpr (hv_bounds x).2, (hv_bounds x).1,
            sub_add_cancel _ _, rfl⟩
        have hzeq : (1 - v x) • y₀ + v x • y₁ = y₀ := by
          have hz_mem : (1 - v x) • y₀ + v x • y₁ ∈ ({y₀} : Set Plane) :=
            hy0_inter ▸ ⟨hz1, hb0⟩
          exact hz_mem
        have hsub : v x • (y₁ - y₀) = 0 := by
          calc v x • (y₁ - y₀) = ((1 - v x) • y₀ + v x • y₁) - y₀ := by module
            _ = 0 := sub_eq_zero.mpr hzeq
        rcases smul_eq_zero.mp hsub with hv0 | hy01
        · exact (hv_pos x hx).ne' hv0
        · exact hy1_ne (sub_eq_zero.mp hy01)
    · rintro ⟨hz1, hzb0⟩
      rw [hb1_seg, segment_eq_image] at hz1
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz1
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht0 with rfl | ht
        · exfalso; apply hzb0
          simpa [AffineMap.lineMap_apply_module] using hy0_b0
        · exact ht
      let x := B₁.center + ((1 - t) * B₁.radius) • mkPlane 1 0
      have hx_dist : dist x B₁.center = (1 - t) * B₁.radius := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mkPlane_one_zero, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht1) B₁.radius_pos.le)]
      have hx_mem : x ∈ B₁.toSet := by
        rw [OpenBall.mem_toSet, hx_dist]
        nlinarith [B₁.radius_pos, ht_pos]
      have hv_eq : v x = t := by
        have h1 : 1 - dist x B₁.center / B₁.radius = t := by
          rw [hx_dist]; have hne : B₁.radius ≠ 0 := B₁.radius_pos.ne'
          field_simp [hne]; ring
        dsimp only [v]; rw [h1, min_eq_right ht1, max_eq_right ht0]
      refine ⟨x, hx_mem, ?_⟩
      simp only [fhat, p₀, hu_one x hx_mem, hv_eq, sub_self, zero_smul, one_smul, zero_add]
  have hfhat_ball : ∀ x ∈ B₀.toSet, fhat x ∈ Metric.ball c r := fun x hx ↦ by
    have hconv := convex_ball c r
    rw [convex_iff_segment_subset] at hconv
    exact hconv (hp0_mem_ball x hx) (hb1_ball (b₁.endpoints_subset_toSet hy1_end))
      ⟨1 - v x, v x, sub_nonneg.mpr (hv_bounds x).2, (hv_bounds x).1,
        sub_add_cancel _ _, rfl⟩
  refine ⟨fhat, ⟨hpin1, hpin2, hpin3, hpin4⟩, hfhat_ball, ?_, ?_⟩
  · intro x hxU
    by_cases hx0 : x ∈ B₀.toSet
    · have h1 := Metric.mem_ball.mp (hfhat_ball x hx0)
      have h2 := Metric.mem_ball.mp (hf_ball x hx0)
      rw [dist_comm (f x) c] at h2
      linarith [dist_triangle (fhat x) c (f x)]
    · rw [hpin2 x ⟨hxU, hx0⟩, dist_self]; positivity
  · intro x ⟨hx0, hx1⟩ p hp hfx_ne heq
    have hfhat_eq : fhat x = (1 - u x) • f x + u x • y₀ := by
      simp only [fhat, hv_zero x hx1, sub_zero, one_smul, zero_smul, add_zero]; rfl
    rw [hfhat_eq] at heq
    rcases eq_or_lt_of_le (hu_bounds x).1 with hu0 | hu0
    · rw [← hu0, sub_zero, one_smul, zero_smul, add_zero] at heq
      exact hfx_ne heq
    · rcases eq_or_lt_of_le (hu_bounds x).2 with hu1 | hu1
      · rw [hu1, sub_self, zero_smul, one_smul, zero_add] at heq
        exact hy0_not_b0 (heq ▸ hp)
      · have h1u : 0 < 1 - u x := sub_pos.mpr hu1
        have hfx_b0 := hfb0 x hx0
        have hy0_ne_p1 : y₀ ≠ b₀.p1 := fun h ↦ hy0_not_b0 (h ▸ b₀.p1_mem_endpoints)
        have hy0_ne_p2 : y₀ ≠ b₀.p2 := fun h ↦ hy0_not_b0 (h ▸ b₀.p2_mem_endpoints)
        cases hh : b₀.isHoriz
        · rw [b₀.mem_toSet_of_vert hh] at hfx_b0 hy0_b0
          have hcoord : (1 - u x) * (f x 1) + u x * (y₀ 1) = p 1 := by
            have := congrArg (fun q : Plane ↦ q 1) heq
            simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
          rcases hp with rfl | rfl
          · have hp1 : b₀.p1 1 = b₀.lo := by simp [AxisSegment.p1_def, hh]
            rw [hp1] at hcoord
            have hy1_eq : y₀ 1 = b₀.lo := by nlinarith [hfx_b0.2.1, hy0_b0.2.1]
            exact hy0_ne_p1 (PiLp.ext fun i ↦ match i with
              | 0 => hy0_b0.1.trans (by simp [AxisSegment.p1_def, hh])
              | 1 => hy1_eq.trans (by simp [AxisSegment.p1_def, hh]))
          · have hp2 : b₀.p2 1 = b₀.hi := by simp [AxisSegment.p2_def, hh]
            rw [hp2] at hcoord
            have hy1_eq : y₀ 1 = b₀.hi := by nlinarith [hfx_b0.2.2, hy0_b0.2.2]
            exact hy0_ne_p2 (PiLp.ext fun i ↦ match i with
              | 0 => hy0_b0.1.trans (by simp [AxisSegment.p2_def, hh])
              | 1 => hy1_eq.trans (by simp [AxisSegment.p2_def, hh]))
        · rw [b₀.mem_toSet_of_horiz hh] at hfx_b0 hy0_b0
          have hcoord : (1 - u x) * (f x 0) + u x * (y₀ 0) = p 0 := by
            have := congrArg (fun q : Plane ↦ q 0) heq
            simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
          rcases hp with rfl | rfl
          · have hp1 : b₀.p1 0 = b₀.lo := by simp [AxisSegment.p1_def, hh]
            rw [hp1] at hcoord
            have hy0_eq : y₀ 0 = b₀.lo := by nlinarith [hfx_b0.2.1, hy0_b0.2.1]
            exact hy0_ne_p1 (PiLp.ext fun i ↦ match i with
              | 0 => hy0_eq.trans (by simp [AxisSegment.p1_def, hh])
              | 1 => hy0_b0.1.trans (by simp [AxisSegment.p1_def, hh]))
          · have hp2 : b₀.p2 0 = b₀.hi := by simp [AxisSegment.p2_def, hh]
            rw [hp2] at hcoord
            have hy0_eq : y₀ 0 = b₀.hi := by nlinarith [hfx_b0.2.2, hy0_b0.2.2]
            exact hy0_ne_p2 (PiLp.ext fun i ↦ match i with
              | 0 => hy0_eq.trans (by simp [AxisSegment.p2_def, hh])
              | 1 => hy0_b0.1.trans (by simp [AxisSegment.p2_def, hh]))

/-- **Erratum counterexample for literal `Lemma \ref{pinch}` (`DTLR2.tex:520–524`,
`arXiv:2611.12499`)**: without requiring `b₁` to lie in the same `ε/3`-ball as `f(B₀)`,
`b₁` can attach far along `b₀` (`{10} × [0, 1/6]` vs `f(B₀) = {(0, 0)}`, `ε = 1`), forcing
every `IsPinching U f fhat B₀ B₁ b₀ b₁` map to satisfy `1 ≤ dist (fhat x) (f x)` at some
`x ∈ U`. -/
theorem erratum_pinch_distance :
    let U : Set Plane := Set.univ
    let B₀ : OpenBall := ⟨mkPlane 0 0, 2, two_pos⟩
    let B₁ : OpenBall := ⟨mkPlane 0 0, 1, one_pos⟩
    let b₀ : AxisSegment := ⟨true, 0, -1, 11, by norm_num⟩
    let b₁ : AxisSegment := ⟨false, 10, 0, 1 / 6, by norm_num⟩
    let f : Plane → Plane := fun _ ↦ mkPlane 0 0
    let ε : ℝ := 1
    ContinuousOn f U ∧
    closure B₁.toSet ⊆ B₀.toSet ∧
    closure B₀.toSet ⊆ U ∧
    AttachRel b₁ b₀ ∧
    (∀ x ∈ B₀.toSet, f x ∈ b₀.toSet) ∧
    b₁.hi - b₁.lo < ε / 3 ∧
    (∀ x ∈ B₀.toSet, f x ∈ Metric.ball (mkPlane 0 0) (ε / 3)) ∧
    ∀ fhat : Plane → Plane, IsPinching U f fhat B₀ B₁ b₀ b₁ →
      ∃ x ∈ U, ε ≤ dist (fhat x) (f x) := by
  intro U B₀ B₁ b₀ b₁ f ε
  refine ⟨continuousOn_const, ?_, Set.subset_univ _, ⟨?_, mkPlane 10 0, ?_, ?_⟩,
    fun x _ ↦ ?_, by norm_num [b₁, ε], fun x _ ↦ ?_, fun fhat hpin ↦ ?_⟩
  · rw [B₁.closure_toSet, B₀.toSet_def]; exact Metric.closedBall_subset_ball (by norm_num)
  · intro h; simp [b₀, b₁] at h
  · exact Or.inl (by simp [AxisSegment.p1_def, b₁])
  · rw [b₀.mem_toSet_of_horiz rfl]; norm_num [b₀]
  · rw [b₀.mem_toSet_of_horiz rfl]; norm_num [b₀, f]
  · simp [f, ε]
  · let p : Plane := mkPlane 10 (1 / 6)
    have hp1 : p ∈ b₁.toSet := by rw [b₁.mem_toSet_of_vert rfl]; norm_num [p, b₁]
    have hp0 : p ∉ b₀.toSet := by rw [b₀.mem_toSet_of_horiz rfl]; norm_num [p, b₀]
    have hp_im : p ∈ fhat '' B₁.toSet := hpin.pin4 ▸ ⟨hp1, hp0⟩
    obtain ⟨x, _, hfx⟩ := hp_im
    refine ⟨x, Set.mem_univ x, ?_⟩
    rw [hfx, dist_eq_norm]
    have hsq : (1 : ℝ) ^ 2 ≤ ‖p - f x‖ ^ 2 := by
      have h0 : (p - f x) 0 = 10 := by simp [p, f]
      have h1 : (p - f x) 1 = 1 / 6 := by simp [p, f]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two, h0, h1]
      norm_num
    nlinarith [norm_nonneg (p - f x)]

end TreeMapsAndPinching

end Papers.arxiv_2611_12499

