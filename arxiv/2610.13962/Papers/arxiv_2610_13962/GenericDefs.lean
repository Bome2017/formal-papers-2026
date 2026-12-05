module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.Defs
public import Papers.arxiv_2610_13962.PolygonInequality

/-!
# Unit-Square Boundary Stratification, Generic Clipped Power Diagrams, and Cell Polygons

This module defines the corner-and-open-side stratification of the unit coordinate square
$Q = [0, 1]^2 \subseteq \mathbb{R}^2$, the geometric genericity predicate for clipped power
diagrams in $Q$, the canonical irredundant convex polygonization of each clipped power cell, and
the combinatorial side, boundary-transition, and interior-vertex invariants $(m_i, M, T, I)$.

## Main declarations

- `Papers.arxiv_2610_13962.unitSquareCorner`, `Papers.arxiv_2610_13962.openSquareSide`:
  the four counterclockwise corners $(0, 0), (1, 0), (1, 1), (0, 1)$ and four open boundary sides
  of $Q = [0, 1]^2$, with wall-slack and `openSegment` characterizations and the disjoint
  stratification of $Q$ and $\partial Q$.
- `Papers.arxiv_2610_13962.IsGenericClippedPowerDiagram`: genericity of the clipped power
  diagram of $(z, r)$ on $Q$ (simple three-cell interior vertices with non-collinear generators,
  transverse two-cell open-side transitions with no third tied cell, and unique square-corner
  owners).
- `Papers.arxiv_2610_13962.IsUnitSquareDiskPacking.cellSideCount`,
  `Papers.arxiv_2610_13962.IsUnitSquareDiskPacking.cellPolygon`,
  `Papers.arxiv_2610_13962.cellHalfPlaneIdx`,
  `Papers.arxiv_2610_13962.IsUnitSquareDiskPacking.totalSideCount`: canonical irredundant
  strictly positively convex $m_i$-gon realizing $P_i$ ($3 \le m_i \le (n - 1) + 4$, hence
  $3 \le m_i \le 29$ for $n = 26$) and total side count $M = \sum_i m_i$.
- `Papers.arxiv_2610_13962.boundaryCells`,
  `Papers.arxiv_2610_13962.boundaryTransitionSet`,
  `Papers.arxiv_2610_13962.transitionCount`,
  `Papers.arxiv_2610_13962.interiorPowerVertexSet`,
  `Papers.arxiv_2610_13962.interiorVertexCount`: boundary cell finset, open-side transition set
  and count $T$, and interior three-cell power-vertex set and count $I$.

## Source correspondence

- `sections/proof.tex` (`\label{sec:upper-proof}`):
  - Side-count range $3 \le m_i \le 29$ (`\label{eq:m-range}`):
    `IsUnitSquareDiskPacking.three_le_cellSideCount`,
    `IsUnitSquareDiskPacking.cellSideCount_le`,
    `IsUnitSquareDiskPacking.cellSideCount_le_twentyNine`.
  - Generic clipped power diagram conditions (lines 130--142), total side count $M$, transition
    count $T$, and interior vertex count $I$: `IsGenericClippedPowerDiagram`,
    `IsUnitSquareDiskPacking.totalSideCount`, `boundaryTransitionSet`, `transitionCount`,
    `interiorPowerVertexSet`, `interiorVertexCount`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry Function MeasureTheory Metric Polygon Real Set
open scoped RealInnerProductSpace

/-! ### Corners, open sides, and wall stratification of the unit square -/

section SquareStratification

/-- Counterclockwise enumeration of the four corners of $Q = [0, 1]^2$:
`0` $= (0, 0)$, `1` $= (1, 0)$, `2` $= (1, 1)$, `3` $= (0, 1)$. -/
def unitSquareCorner : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint 0 0
  | 1 => planarPoint 1 0
  | 2 => planarPoint 1 1
  | 3 => planarPoint 0 1

/-- Definitional unfolding of `unitSquareCorner`. -/
lemma unitSquareCorner_def (c : Fin 4) :
    unitSquareCorner c =
      match c with
      | 0 => planarPoint 0 0
      | 1 => planarPoint 1 0
      | 2 => planarPoint 1 1
      | 3 => planarPoint 0 1 := by
  rfl

@[simp, grind =]
lemma unitSquareCorner_zero : unitSquareCorner 0 = planarPoint 0 0 := by rfl

@[simp, grind =]
lemma unitSquareCorner_one : unitSquareCorner 1 = planarPoint 1 0 := by rfl

@[simp, grind =]
lemma unitSquareCorner_two : unitSquareCorner 2 = planarPoint 1 1 := by rfl

@[simp, grind =]
lemma unitSquareCorner_three : unitSquareCorner 3 = planarPoint 0 1 := by rfl

/-- The four corners of $[0, 1]^2$ are pairwise distinct. -/
theorem injective_unitSquareCorner : Function.Injective unitSquareCorner := by
  intro c₁ c₂ h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  fin_cases c₁ <;> fin_cases c₂ <;>
    first
    | rfl
    | (exfalso; simp at h0 h1)

/-- Every corner of $[0, 1]^2$ belongs to $[0, 1]^2$. -/
theorem unitSquareCorner_mem_unitCoordSquare (c : Fin 4) :
    unitSquareCorner c ∈ unitCoordSquare := by
  rw [mem_unitCoordSquare_iff]
  fin_cases c <;> simp

private lemma finRotate4_symm_vals :
    (finRotate 4).symm 0 = 3 ∧ (finRotate 4).symm 1 = 0 ∧
      (finRotate 4).symm 2 = 1 ∧ (finRotate 4).symm 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (finRotate 4).injective <;> decide

/-- Outgoing wall `c` holds with equality at `unitSquareCorner c`. -/
@[simp, grind =]
theorem inner_unitSquareWallNormal_unitSquareCorner_self (c : Fin 4) :
    ⟪unitSquareWallNormal c, unitSquareCorner c⟫ = unitSquareWallRhs c := by
  fin_cases c <;> simp

/-- Incoming wall `(finRotate 4).symm c` holds with equality at `unitSquareCorner c`. -/
theorem inner_unitSquareWallNormal_unitSquareCorner_pred (c : Fin 4) :
    ⟪unitSquareWallNormal ((finRotate 4).symm c), unitSquareCorner c⟫ =
      unitSquareWallRhs ((finRotate 4).symm c) := by
  rcases finRotate4_symm_vals with ⟨h0, h1, h2, h3⟩
  fin_cases c <;> simp [h0, h1, h2, h3]

/-- At `unitSquareCorner c`, every wall other than `c` and `(finRotate 4).symm c` is strictly
slack (`< unitSquareWallRhs w`). -/
theorem inner_unitSquareWallNormal_unitSquareCorner_lt {c w : Fin 4}
    (hwc : w ≠ c) (hwp : w ≠ (finRotate 4).symm c) :
    ⟪unitSquareWallNormal w, unitSquareCorner c⟫ < unitSquareWallRhs w := by
  rcases finRotate4_symm_vals with ⟨h0, h1, h2, h3⟩
  fin_cases c <;> fin_cases w <;>
    simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false,
      unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
      unitSquareWallNormal_three, unitSquareCorner_zero, unitSquareCorner_one,
      unitSquareCorner_two, unitSquareCorner_three, unitSquareWallRhs_zero,
      unitSquareWallRhs_one, unitSquareWallRhs_two, unitSquareWallRhs_three,
      inner_planarPoint_left, planarPoint_apply_zero, planarPoint_apply_one] <;>
    norm_num

/-- Consecutive wall outward normals at `unitSquareCorner c` are orthogonal. -/
theorem inner_unitSquareWallNormal_pred_self (c : Fin 4) :
    ⟪unitSquareWallNormal ((finRotate 4).symm c), unitSquareWallNormal c⟫ = 0 := by
  rcases finRotate4_symm_vals with ⟨h0, h1, h2, h3⟩
  fin_cases c <;> simp [h0, h1, h2, h3]

/-- Consecutive wall outward normals at `unitSquareCorner c` have positive unit area form. -/
theorem areaForm_unitSquareWallNormal_pred_self (c : Fin 4) :
    stdPlaneOrientation.areaForm
      (unitSquareWallNormal ((finRotate 4).symm c)) (unitSquareWallNormal c) = 1 := by
  rcases finRotate4_symm_vals with ⟨h0, h1, h2, h3⟩
  fin_cases c <;> simp [h0, h1, h2, h3, stdPlaneOrientation_areaForm_apply]

/-- Every corner of $[0, 1]^2$ is an extreme point of any subset $S \subseteq [0, 1]^2$ that
contains it. -/
theorem unitSquareCorner_mem_extremePoints_of_subset {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ unitCoordSquare) {c : Fin 4} (hc : unitSquareCorner c ∈ S) :
    unitSquareCorner c ∈ S.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hc, fun x hx y hy hxy ↦ ?_⟩
  rw [openSegment_eq_image] at hxy
  obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hxy
  have hxQ := mem_unitCoordSquare_iff.mp (hS hx)
  have hyQ := mem_unitCoordSquare_iff.mp (hS hy)
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hcomb
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hcomb
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  ext k
  fin_cases c <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unitSquareCorner_zero,
      unitSquareCorner_one, unitSquareCorner_two, unitSquareCorner_three,
      planarPoint_apply_zero, planarPoint_apply_one] at h0 h1 ⊢ <;>
    nlinarith [hxQ.1.1, hxQ.1.2, hxQ.2.1, hxQ.2.2, hyQ.1.1, hyQ.1.2, hyQ.2.1, hyQ.2.2, ht0, ht1]

/-- Every corner of $[0, 1]^2$ is an extreme point of $[0, 1]^2$. -/
theorem unitSquareCorner_mem_extremePoints_unitCoordSquare (c : Fin 4) :
    unitSquareCorner c ∈ unitCoordSquare.extremePoints ℝ :=
  unitSquareCorner_mem_extremePoints_of_subset Subset.rfl (unitSquareCorner_mem_unitCoordSquare c)

/-- The `w`-th open side of $Q = [0, 1]^2$: the set of points on wall `w` where all three other
walls are strictly slack. -/
def openSquareSide (w : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) |
    ⟪unitSquareWallNormal w, x⟫ = unitSquareWallRhs w ∧
      ∀ w' : Fin 4, w' ≠ w → ⟪unitSquareWallNormal w', x⟫ < unitSquareWallRhs w'}

/-- Definitional unfolding of `openSquareSide`. -/
lemma openSquareSide_def (w : Fin 4) :
    openSquareSide w =
      {x : EuclideanSpace ℝ (Fin 2) |
        ⟪unitSquareWallNormal w, x⟫ = unitSquareWallRhs w ∧
          ∀ w' : Fin 4, w' ≠ w → ⟪unitSquareWallNormal w', x⟫ < unitSquareWallRhs w'} := by
  rfl

@[simp, grind =]
lemma mem_openSquareSide_iff {w : Fin 4} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openSquareSide w ↔
      ⟪unitSquareWallNormal w, x⟫ = unitSquareWallRhs w ∧
        ∀ w' : Fin 4, w' ≠ w → ⟪unitSquareWallNormal w', x⟫ < unitSquareWallRhs w' :=
  Iff.rfl

/-- Every open side of $[0, 1]^2$ is contained in $[0, 1]^2$. -/
theorem openSquareSide_subset_unitCoordSquare (w : Fin 4) :
    openSquareSide w ⊆ unitCoordSquare := by
  intro x hx
  rw [unitCoordSquare_eq_iInter_halfPlane, mem_iInter]
  intro w'
  rw [mem_ofPred_eq]
  rcases eq_or_ne w' w with rfl | hne
  · exact hx.1.le
  · exact (hx.2 w' hne).le

/-- Explicit `openSegment` representation of `openSquareSide w` from `unitSquareCorner w` to
`unitSquareCorner (finRotate 4 w)`. -/
theorem openSquareSide_eq_openSegment (w : Fin 4) :
    openSquareSide w =
      openSegment ℝ (unitSquareCorner w) (unitSquareCorner (finRotate 4 w)) := by
  have hrot : finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by
    decide
  rcases hrot with ⟨hr0, hr1, hr2, hr3⟩
  ext x
  rw [mem_openSquareSide_iff, openSegment_eq_image]
  constructor
  · rintro ⟨heq, hlt⟩
    have h0 := fun h : (0 : Fin 4) ≠ w ↦ hlt 0 h
    have h1 := fun h : (1 : Fin 4) ≠ w ↦ hlt 1 h
    have h2 := fun h : (2 : Fin 4) ≠ w ↦ hlt 2 h
    have h3 := fun h : (3 : Fin 4) ≠ w ↦ hlt 3 h
    fin_cases w
    · simp only [Fin.zero_eta, hr0, ne_eq, Fin.reduceEq, not_false_eq_true, forall_const,
        unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
        unitSquareWallNormal_three, unitSquareWallRhs_zero, unitSquareWallRhs_one,
        unitSquareWallRhs_two, unitSquareWallRhs_three, inner_planarPoint_left] at heq h1 h2 h3 ⊢
      refine ⟨x 0, ⟨by linarith, by linarith⟩, ?_⟩
      ext k; fin_cases k <;> simp; linarith
    · simp only [Fin.mk_one, hr1, ne_eq, Fin.reduceEq, not_false_eq_true, forall_const,
        unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
        unitSquareWallNormal_three, unitSquareWallRhs_zero, unitSquareWallRhs_one,
        unitSquareWallRhs_two, unitSquareWallRhs_three, inner_planarPoint_left] at heq h0 h2 h3 ⊢
      refine ⟨x 1, ⟨by linarith, by linarith⟩, ?_⟩
      ext k; fin_cases k <;> simp; linarith
    · simp only [Fin.reduceFinMk, hr2, ne_eq, Fin.reduceEq, not_false_eq_true, forall_const,
        unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
        unitSquareWallNormal_three, unitSquareWallRhs_zero, unitSquareWallRhs_one,
        unitSquareWallRhs_two, unitSquareWallRhs_three, inner_planarPoint_left] at heq h0 h1 h3 ⊢
      refine ⟨1 - x 0, ⟨by linarith, by linarith⟩, ?_⟩
      ext k; fin_cases k <;> simp; linarith
    · simp only [Fin.reduceFinMk, hr3, ne_eq, Fin.reduceEq, not_false_eq_true, forall_const,
        unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
        unitSquareWallNormal_three, unitSquareWallRhs_zero, unitSquareWallRhs_one,
        unitSquareWallRhs_two, unitSquareWallRhs_three, inner_planarPoint_left] at heq h0 h1 h2 ⊢
      refine ⟨1 - x 1, ⟨by linarith, by linarith⟩, ?_⟩
      ext k; fin_cases k <;> simp; linarith
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    fin_cases w <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, hr3] <;>
      (refine ⟨by simp, fun w' hw' ↦ ?_⟩;
       fin_cases w' <;> first | contradiction | (simp; done) | (simp; linarith))

/-- Distinct open sides of $[0, 1]^2$ are disjoint. -/
theorem disjoint_openSquareSide {w₁ w₂ : Fin 4} (hne : w₁ ≠ w₂) :
    Disjoint (openSquareSide w₁) (openSquareSide w₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact (hx₁.2 w₂ hne.symm).ne hx₂.1

/-- No square corner belongs to any open side of $[0, 1]^2$. -/
theorem unitSquareCorner_notMem_openSquareSide (c w : Fin 4) :
    unitSquareCorner c ∉ openSquareSide w := by
  intro hmem
  by_cases hwc : w = c
  · rw [hwc] at hmem
    have hpred_ne : (finRotate 4).symm c ≠ c := by
      rcases finRotate4_symm_vals with ⟨h0, h1, h2, h3⟩
      fin_cases c <;> simp [h0, h1, h2, h3]
    exact (hmem.2 _ hpred_ne).ne (inner_unitSquareWallNormal_unitSquareCorner_pred c)
  · exact (hmem.2 c (Ne.symm hwc)).ne (inner_unitSquareWallNormal_unitSquareCorner_self c)

/-- Characterization of `interior unitCoordSquare` via open coordinate intervals $(0, 1)^2$. -/
theorem mem_interior_unitCoordSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior unitCoordSquare ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 := by
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hsub : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        x + (ε / 2) • v ∈ unitCoordSquare := fun v hv ↦ by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hv, mul_one]
      linarith
    have h0 := mem_unitCoordSquare_iff.mp (hsub (planarPoint (-1) 0) (by
      simpa using norm_unitSquareWallNormal 3))
    have h1 := mem_unitCoordSquare_iff.mp (hsub (planarPoint 1 0) (by
      simpa using norm_unitSquareWallNormal 1))
    have h2 := mem_unitCoordSquare_iff.mp (hsub (planarPoint 0 (-1)) (by
      simpa using norm_unitSquareWallNormal 0))
    have h3 := mem_unitCoordSquare_iff.mp (hsub (planarPoint 0 1) (by
      simpa using norm_unitSquareWallNormal 2))
    simp only [PiLp.add_apply, PiLp.smul_apply, planarPoint_apply_zero, planarPoint_apply_one,
      smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, mem_Icc] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    let δ := min (min (x 0) (1 - x 0)) (min (x 1) (1 - x 1))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    have hsq : dist y x ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hy dist_nonneg (by norm_num)
    rw [dist_sq_eq] at hsq
    have hdx : -δ < y 0 - x 0 ∧ y 0 - x 0 < δ :=
      abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (y 1 - x 1)]) hδ.le
    have hdy : -δ < y 1 - x 1 ∧ y 1 - x 1 < δ :=
      abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (y 0 - x 0)]) hδ.le
    have hδ0 : δ ≤ x 0 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 - x 0 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ2 : δ ≤ x 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ 1 - x 1 := (min_le_right _ _).trans (min_le_right _ _)
    rw [mem_unitCoordSquare_iff, mem_Icc, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Characterization of `interior unitCoordSquare` via strict inequality on all four wall
half-planes. -/
theorem mem_interior_unitCoordSquare_iff_wall_lt {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior unitCoordSquare ↔
      ∀ w : Fin 4, ⟪unitSquareWallNormal w, x⟫ < unitSquareWallRhs w := by
  rw [mem_interior_unitCoordSquare_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ w
    fin_cases w <;> simp <;> linarith
  · intro hw
    have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
    simp only [unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
      unitSquareWallNormal_three, unitSquareWallRhs_zero, unitSquareWallRhs_one,
      unitSquareWallRhs_two, unitSquareWallRhs_three, inner_planarPoint_left] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- If $x \in [0, 1]^2$ satisfies equality on two distinct walls $w_1 \ne w_2$, then $x$ is one of
the four corners `unitSquareCorner c` with $\{w_1, w_2\} = \{(\mathrm{finRotate}\,4)^{-1} c, c\}$.
-/
theorem eq_unitSquareCorner_of_two_walls_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCoordSquare) {w₁ w₂ : Fin 4} (hne : w₁ ≠ w₂)
    (hw₁ : ⟪unitSquareWallNormal w₁, x⟫ = unitSquareWallRhs w₁)
    (hw₂ : ⟪unitSquareWallNormal w₂, x⟫ = unitSquareWallRhs w₂) :
    ∃ c : Fin 4, x = unitSquareCorner c ∧
      (({w₁, w₂} : Finset (Fin 4)) = {(finRotate 4).symm c, c}) := by
  rw [mem_unitCoordSquare_iff, mem_Icc, mem_Icc] at hx
  rcases finRotate4_symm_vals with ⟨hr0, hr1, hr2, hr3⟩
  fin_cases w₁ <;> fin_cases w₂
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hne
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unitSquareWallNormal_zero,
      unitSquareWallNormal_one, unitSquareWallNormal_two, unitSquareWallNormal_three,
      unitSquareWallRhs_zero, unitSquareWallRhs_one, unitSquareWallRhs_two,
      unitSquareWallRhs_three, inner_planarPoint_left] at hw₁ hw₂
  · refine ⟨1, ?_, by rw [hr1]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · exfalso; linarith
  · refine ⟨0, ?_, by rw [hr0]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · refine ⟨1, ?_, by rw [hr1]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · refine ⟨2, ?_, by rw [hr2]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨2, ?_, by rw [hr2]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · refine ⟨3, ?_, by rw [hr3]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · refine ⟨0, ?_, by rw [hr0]; decide⟩; ext k; fin_cases k <;> simp <;> linarith
  · exfalso; linarith
  · refine ⟨3, ?_, by rw [hr3]; decide⟩; ext k; fin_cases k <;> simp <;> linarith

/-- Stratification of $Q = [0, 1]^2$ into its interior, its four open boundary sides, and its four
corners. -/
theorem mem_unitCoordSquare_trichotomy {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCoordSquare) :
    x ∈ interior unitCoordSquare ∨
      (∃ w : Fin 4, x ∈ openSquareSide w) ∨
      (∃ c : Fin 4, x = unitSquareCorner c) := by
  have hle : ∀ w : Fin 4, ⟪unitSquareWallNormal w, x⟫ ≤ unitSquareWallRhs w := fun w ↦ by
    have hx' := hx; rw [unitCoordSquare_eq_iInter_halfPlane] at hx'
    exact mem_ofPred_eq.mp (mem_iInter.mp hx' w)
  by_cases hall : ∀ w : Fin 4, ⟪unitSquareWallNormal w, x⟫ < unitSquareWallRhs w
  · exact Or.inl (mem_interior_unitCoordSquare_iff_wall_lt.mpr hall)
  · push Not at hall
    obtain ⟨w, hw_ge⟩ := hall
    have hw_eq : ⟪unitSquareWallNormal w, x⟫ = unitSquareWallRhs w := le_antisymm (hle w) hw_ge
    by_cases hother : ∀ w' : Fin 4, w' ≠ w → ⟪unitSquareWallNormal w', x⟫ < unitSquareWallRhs w'
    · exact Or.inr (Or.inl ⟨w, hw_eq, hother⟩)
    · push Not at hother
      obtain ⟨w', hw'ne, hw'ge⟩ := hother
      have hw'eq : ⟪unitSquareWallNormal w', x⟫ = unitSquareWallRhs w' :=
        le_antisymm (hle w') hw'ge
      obtain ⟨c, rfl, _⟩ := eq_unitSquareCorner_of_two_walls_eq hx hw'ne.symm hw_eq hw'eq
      exact Or.inr (Or.inr ⟨c, rfl⟩)

/-- Explicit stratification of $\partial Q = \mathrm{frontier}([0, 1]^2)$ into the four corners
and the four open sides. -/
theorem frontier_unitCoordSquare_eq :
    frontier unitCoordSquare =
      (⋃ c : Fin 4, {unitSquareCorner c}) ∪ ⋃ w : Fin 4, openSquareSide w := by
  rw [isClosed_unitCoordSquare.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, mem_union, mem_iUnion, mem_singleton_iff]
  constructor
  · rintro ⟨hxQ, hx_not_int⟩
    rcases mem_unitCoordSquare_trichotomy hxQ with hint | ⟨w, hw⟩ | ⟨c, hc⟩
    · exact False.elim (hx_not_int hint)
    · exact Or.inr ⟨w, hw⟩
    · exact Or.inl ⟨c, hc⟩
  · rintro (⟨c, rfl⟩ | ⟨w, hw⟩)
    · refine ⟨unitSquareCorner_mem_unitCoordSquare c, fun hint ↦ ?_⟩
      have hlt := mem_interior_unitCoordSquare_iff_wall_lt.mp hint c
      exact hlt.ne (inner_unitSquareWallNormal_unitSquareCorner_self c)
    · refine ⟨openSquareSide_subset_unitCoordSquare w hw, fun hint ↦ ?_⟩
      have hlt := mem_interior_unitCoordSquare_iff_wall_lt.mp hint w
      exact hlt.ne hw.1

end SquareStratification

/-! ### Generic clipped power diagrams and canonical cell polygonization -/

section GenericDiagramAndCells

/-- A clipped power diagram of $(z, r)$ in $Q = [0, 1]^2$ is *generic* if:
1. every interior point of $Q$ belongs to at most three clipped power cells, and at every interior
   three-cell point the three generating disk centers are non-collinear;
2. every point on an open side of $Q$ belongs to at most two clipped power cells, and at every
   two-cell open-side point the radical line meets that wall transversely;
3. every corner of $Q$ belongs to at most one (hence, for $n \ge 1$, a unique) clipped power cell.
Redundant half-planes and collinear degree-two vertices are canonically suppressed by the strictly
positively convex polygonization `IsUnitSquareDiskPacking.cellPolygon`. -/
structure IsGenericClippedPowerDiagram {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) : Prop where
  /-- Every point of $\mathrm{int}(Q)$ belongs to at most three cells. -/
  interior_ncard_le_three :
    ∀ x ∈ interior unitCoordSquare,
      ({i : Fin n | x ∈ clippedPowerCell z r i}).ncard ≤ 3
  /-- At every interior three-cell vertex, the three generating centers are non-collinear. -/
  interior_noncollinear :
    ∀ ⦃i j k : Fin n⦄, i ≠ j → i ≠ k → j ≠ k →
      ∀ x ∈ interior unitCoordSquare,
        x ∈ clippedPowerCell z r i → x ∈ clippedPowerCell z r j → x ∈ clippedPowerCell z r k →
          stdPlaneOrientation.areaForm (z j - z i) (z k - z i) ≠ 0
  /-- Every point on an open side of $Q$ belongs to at most two cells. -/
  openSide_ncard_le_two :
    ∀ (w : Fin 4), ∀ x ∈ openSquareSide w,
      ({i : Fin n | x ∈ clippedPowerCell z r i}).ncard ≤ 2
  /-- At every open-side two-cell transition, the radical line crosses the wall transversely. -/
  openSide_transverse :
    ∀ (w : Fin 4) ⦃i j : Fin n⦄, i ≠ j →
      ∀ x ∈ openSquareSide w,
        x ∈ clippedPowerCell z r i → x ∈ clippedPowerCell z r j →
          stdPlaneOrientation.areaForm (z j - z i) (unitSquareWallNormal w) ≠ 0
  /-- Every corner of $Q$ belongs to at most one cell (no corner ties). -/
  corner_ncard_le_one :
    ∀ (c : Fin 4),
      ({i : Fin n | unitSquareCorner c ∈ clippedPowerCell z r i}).ncard ≤ 1

/-- Unfolding equivalence for `IsGenericClippedPowerDiagram`. -/
theorem isGenericClippedPowerDiagram_iff {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} :
    IsGenericClippedPowerDiagram z r ↔
      (∀ x ∈ interior unitCoordSquare,
        ({i : Fin n | x ∈ clippedPowerCell z r i}).ncard ≤ 3) ∧
      (∀ ⦃i j k : Fin n⦄, i ≠ j → i ≠ k → j ≠ k →
        ∀ x ∈ interior unitCoordSquare,
          x ∈ clippedPowerCell z r i → x ∈ clippedPowerCell z r j → x ∈ clippedPowerCell z r k →
            stdPlaneOrientation.areaForm (z j - z i) (z k - z i) ≠ 0) ∧
      (∀ (w : Fin 4), ∀ x ∈ openSquareSide w,
        ({i : Fin n | x ∈ clippedPowerCell z r i}).ncard ≤ 2) ∧
      (∀ (w : Fin 4) ⦃i j : Fin n⦄, i ≠ j →
        ∀ x ∈ openSquareSide w,
          x ∈ clippedPowerCell z r i → x ∈ clippedPowerCell z r j →
            stdPlaneOrientation.areaForm (z j - z i) (unitSquareWallNormal w) ≠ 0) ∧
      (∀ (c : Fin 4),
        ({i : Fin n | unitSquareCorner c ∈ clippedPowerCell z r i}).ncard ≤ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- If $x \in P_i$, then $x \in P_j$ if and only if disks $i$ and $j$ have equal Laguerre power at
$x$. -/
theorem mem_clippedPowerCell_iff_laguerrePower_eq_of_mem {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} {i j : Fin n}
    {x : EuclideanSpace ℝ (Fin 2)} (hxi : x ∈ clippedPowerCell z r i) :
    x ∈ clippedPowerCell z r j ↔
      Metric.laguerrePower (z j) ((r j) ^ 2) x = Metric.laguerrePower (z i) ((r i) ^ 2) x := by
  rw [mem_clippedPowerCell_iff_laguerrePower] at hxi ⊢
  constructor
  · intro hxj
    exact le_antisymm (hxj.2 i) (hxi.2 j)
  · intro heq
    exact ⟨hxi.1, fun m ↦ heq.trans_le (hxi.2 m)⟩

/-- If $x \in P_i$, then for any $k \in \mathrm{Fin}(n - 1)$,
$x \in P_{\mathrm{otherDiskIndex}\,i\,k}$ if and only if the $k$-th radical half-plane of $P_i$
holds with equality at $x$. -/
theorem mem_clippedPowerCell_otherDiskIndex_iff_inner_eq {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin 2)} (hxi : x ∈ clippedPowerCell z r i) (k : Fin (n - 1)) :
    x ∈ clippedPowerCell z r (otherDiskIndex i k) ↔
      ⟪clippedPowerCellNormal z i (Fin.castAdd 4 k), x⟫ =
        clippedPowerCellRhs z r i (Fin.castAdd 4 k) := by
  rw [mem_clippedPowerCell_iff_laguerrePower_eq_of_mem hxi, clippedPowerCellNormal_castAdd,
    clippedPowerCellRhs_castAdd, Metric.laguerrePower_def, Metric.laguerrePower_def,
    dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_smul_left,
    inner_sub_left, real_inner_comm x (z (otherDiskIndex i k)), real_inner_comm x (z i)]
  simp only [conj_trivial]
  constructor <;> intro h <;> linarith

private lemma exists_cellPolygon_aux {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    ∃ (m : ℕ) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m)
      (idx : Fin m → Fin ((n - 1) + 4)),
      (3 ≤ m ∧ m ≤ (n - 1) + 4) ∧
      Function.Injective idx ∧
      poly.IsStrictlyPosConvex stdPlaneOrientation ∧
      poly.hull ℝ = clippedPowerCell z r i ∧
      (∀ j : Fin m, clippedPowerCellNormal z i (idx j) ≠ 0 ∧
        outwardEdgeNormal poly j =
          ‖clippedPowerCellNormal z i (idx j)‖⁻¹ • clippedPowerCellNormal z i (idx j) ∧
        ⟪clippedPowerCellNormal z i (idx j), poly j⟫ =
          clippedPowerCellRhs z r i (idx j) ∧
        ⟪clippedPowerCellNormal z i (idx j), poly (finRotate m j)⟫ =
          clippedPowerCellRhs z r i (idx j)) := by
  have hcomp : IsCompact
      (⋂ t : Fin ((n - 1) + 4),
        {x : EuclideanSpace ℝ (Fin 2) |
          ⟪clippedPowerCellNormal z i t, x⟫ ≤ clippedPowerCellRhs z r i t}) := by
    rw [← clippedPowerCell_eq_iInter_halfPlane]; exact isCompact_clippedPowerCell z r i
  have hint :
      (interior (⋂ t : Fin ((n - 1) + 4),
        {x : EuclideanSpace ℝ (Fin 2) |
          ⟪clippedPowerCellNormal z i t, x⟫ ≤ clippedPowerCellRhs z r i t})).Nonempty := by
    rw [← clippedPowerCell_eq_iInter_halfPlane]; exact h.interior_clippedPowerCell_nonempty i
  simpa only [← clippedPowerCell_eq_iInter_halfPlane] using
    exists_strictlyPosConvex_polygon_of_iInter_halfPlane
      (clippedPowerCellNormal z i) (clippedPowerCellRhs z r i) hcomp hint

/-- Number of sides $m_i$ of the irredundant convex polygon realizing the $i$-th clipped power cell
$P_i$ (equals the cardinality of extreme points of $P_i$). -/
noncomputable def IsUnitSquareDiskPacking.cellSideCount {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) : ℕ :=
  (exists_cellPolygon_aux h i).choose

/-- Canonical strictly positively convex $m_i$-gon whose convex hull is $P_i$, with redundant
half-planes and collinear degree-two vertices suppressed. -/
noncomputable def IsUnitSquareDiskPacking.cellPolygon {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (h.cellSideCount i) :=
  (exists_cellPolygon_aux h i).choose_spec.choose

/-- Injection from the $m_i$ edges of `h.cellPolygon i` into the $(n - 1) + 4$ defining half-planes
of $P_i$. -/
noncomputable def IsUnitSquareDiskPacking.cellHalfPlaneIdx {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Fin (h.cellSideCount i) → Fin ((n - 1) + 4) :=
  (exists_cellPolygon_aux h i).choose_spec.choose_spec.choose

private lemma cellPolygon_spec_bundle {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    (3 ≤ h.cellSideCount i ∧ h.cellSideCount i ≤ (n - 1) + 4) ∧
    Function.Injective (h.cellHalfPlaneIdx i) ∧
    (h.cellPolygon i).IsStrictlyPosConvex stdPlaneOrientation ∧
    (h.cellPolygon i).hull ℝ = clippedPowerCell z r i ∧
    (∀ j : Fin (h.cellSideCount i),
      clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j) ≠ 0 ∧
      outwardEdgeNormal (h.cellPolygon i) j =
        ‖clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j)‖⁻¹ •
          clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j) ∧
      ⟪clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j), h.cellPolygon i j⟫ =
        clippedPowerCellRhs z r i (h.cellHalfPlaneIdx i j) ∧
      ⟪clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j),
          h.cellPolygon i (finRotate (h.cellSideCount i) j)⟫ =
        clippedPowerCellRhs z r i (h.cellHalfPlaneIdx i j)) :=
  (exists_cellPolygon_aux h i).choose_spec.choose_spec.choose_spec

/-- Every clipped power cell has at least $3$ sides ($3 \le m_i$). -/
theorem IsUnitSquareDiskPacking.three_le_cellSideCount {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    3 ≤ h.cellSideCount i :=
  (cellPolygon_spec_bundle h i).1.1

/-- Every clipped power cell of an $n$-disk packing has at most $(n - 1) + 4$ sides. -/
theorem IsUnitSquareDiskPacking.cellSideCount_le {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    h.cellSideCount i ≤ (n - 1) + 4 :=
  (cellPolygon_spec_bundle h i).1.2

/-- For a $26$-disk packing in $[0, 1]^2$, every clipped power cell satisfies
$3 \le m_i \le 29$. -/
theorem IsUnitSquareDiskPacking.cellSideCount_le_twentyNine
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin 26) :
    h.cellSideCount i ≤ 29 :=
  h.cellSideCount_le i

/-- `h.cellHalfPlaneIdx i` is injective. -/
theorem IsUnitSquareDiskPacking.injective_cellHalfPlaneIdx {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Function.Injective (h.cellHalfPlaneIdx i) :=
  (cellPolygon_spec_bundle h i).2.1

/-- `h.cellPolygon i` is strictly positively convex under `stdPlaneOrientation`. -/
theorem IsUnitSquareDiskPacking.isStrictlyPosConvex_cellPolygon {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    (h.cellPolygon i).IsStrictlyPosConvex stdPlaneOrientation :=
  (cellPolygon_spec_bundle h i).2.2.1

/-- The convex hull of `h.cellPolygon i` equals `clippedPowerCell z r i`. -/
@[simp, grind =]
theorem IsUnitSquareDiskPacking.hull_cellPolygon {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    (h.cellPolygon i).hull ℝ = clippedPowerCell z r i :=
  (cellPolygon_spec_bundle h i).2.2.2.1

/-- Intrinsic characterization: `h.cellSideCount i` equals the cardinality of extreme points of
`clippedPowerCell z r i`. -/
theorem IsUnitSquareDiskPacking.cellSideCount_eq_ncard_extremePoints {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    h.cellSideCount i = ((clippedPowerCell z r i).extremePoints ℝ).ncard := by
  rw [← h.hull_cellPolygon i, ncard_extremePoints_hull (h.isStrictlyPosConvex_cellPolygon i)]

/-- Outward unit normal of the $j$-th edge of `h.cellPolygon i`. -/
theorem IsUnitSquareDiskPacking.outwardEdgeNormal_cellPolygon {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) (j : Fin (h.cellSideCount i)) :
    outwardEdgeNormal (h.cellPolygon i) j =
      ‖clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j)‖⁻¹ •
        clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j) :=
  ((cellPolygon_spec_bundle h i).2.2.2.2 j).2.1

/-- The $j$-th vertex of `h.cellPolygon i` lies on the `cellHalfPlaneIdx i j` bounding line. -/
theorem IsUnitSquareDiskPacking.inner_cellHalfPlaneIdx_self {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) (j : Fin (h.cellSideCount i)) :
    ⟪clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j), h.cellPolygon i j⟫ =
      clippedPowerCellRhs z r i (h.cellHalfPlaneIdx i j) :=
  ((cellPolygon_spec_bundle h i).2.2.2.2 j).2.2.1

/-- The next vertex `finRotate m_i j` of `h.cellPolygon i` also lies on the `cellHalfPlaneIdx i j`
bounding line. -/
theorem IsUnitSquareDiskPacking.inner_cellHalfPlaneIdx_next {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) (j : Fin (h.cellSideCount i)) :
    ⟪clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j),
        h.cellPolygon i (finRotate (h.cellSideCount i) j)⟫ =
      clippedPowerCellRhs z r i (h.cellHalfPlaneIdx i j) :=
  ((cellPolygon_spec_bundle h i).2.2.2.2 j).2.2.2

/-- Every vertex of `h.cellPolygon i` belongs to `clippedPowerCell z r i`. -/
theorem IsUnitSquareDiskPacking.cellPolygon_mem_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) (j : Fin (h.cellSideCount i)) :
    h.cellPolygon i j ∈ clippedPowerCell z r i := by
  rw [← h.hull_cellPolygon i]
  exact subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Total side count $M = \sum_{i = 1}^n m_i$ across all $n$ clipped power cells. -/
noncomputable def IsUnitSquareDiskPacking.totalSideCount {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) : ℕ :=
  ∑ i : Fin n, h.cellSideCount i

/-- Definitional unfolding of `IsUnitSquareDiskPacking.totalSideCount`. -/
lemma IsUnitSquareDiskPacking.totalSideCount_def {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    h.totalSideCount = ∑ i : Fin n, h.cellSideCount i := by
  rfl

/-- Finset of boundary cells: indices $i \in \mathrm{Fin}\,n$ whose clipped power cell $P_i$ meets
$\partial Q = \mathrm{frontier}([0, 1]^2)$. -/
noncomputable def boundaryCells {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun i : Fin n ↦
    (clippedPowerCell z r i ∩ frontier unitCoordSquare).Nonempty

/-- Membership in `boundaryCells z r`. -/
@[simp, grind =]
theorem mem_boundaryCells_iff {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} {i : Fin n} :
    i ∈ boundaryCells z r ↔ (clippedPowerCell z r i ∩ frontier unitCoordSquare).Nonempty := by
  classical simp [boundaryCells]

/-- Set of open-side boundary transition points of the clipped power diagram: points on one of the
four open sides of $Q$ belonging to at least two distinct clipped power cells. -/
def boundaryTransitionSet {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ ⋃ w : Fin 4, openSquareSide w |
    ∃ i j : Fin n, i ≠ j ∧ x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j}

/-- Definitional unfolding of `boundaryTransitionSet`. -/
lemma boundaryTransitionSet_def {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    boundaryTransitionSet z r =
      {x ∈ ⋃ w : Fin 4, openSquareSide w |
        ∃ i j : Fin n, i ≠ j ∧ x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j} := by
  rfl

@[simp, grind =]
lemma mem_boundaryTransitionSet_iff {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ boundaryTransitionSet z r ↔
      (∃ w : Fin 4, x ∈ openSquareSide w) ∧
        ∃ i j : Fin n, i ≠ j ∧ x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j := by
  simp [boundaryTransitionSet]

/-- Number $T$ of open-side boundary transitions of the clipped power diagram. -/
noncomputable def transitionCount {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) : ℕ :=
  (boundaryTransitionSet z r).ncard

/-- Definitional unfolding of `transitionCount`. -/
lemma transitionCount_def {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    transitionCount z r = (boundaryTransitionSet z r).ncard := by
  rfl

/-- Set of interior power vertices of the clipped power diagram: points in $\mathrm{int}(Q)$
belonging to at least three pairwise distinct clipped power cells. -/
def interiorPowerVertexSet {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ interior unitCoordSquare |
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j ∧ x ∈ clippedPowerCell z r k}

/-- Definitional unfolding of `interiorPowerVertexSet`. -/
lemma interiorPowerVertexSet_def {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    interiorPowerVertexSet z r =
      {x ∈ interior unitCoordSquare |
        ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j ∧
            x ∈ clippedPowerCell z r k} := by
  rfl

@[simp, grind =]
lemma mem_interiorPowerVertexSet_iff {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interiorPowerVertexSet z r ↔
      x ∈ interior unitCoordSquare ∧
        ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j ∧
            x ∈ clippedPowerCell z r k :=
  Iff.rfl

/-- Number $I$ of interior power vertices of the clipped power diagram. -/
noncomputable def interiorVertexCount {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) : ℕ :=
  (interiorPowerVertexSet z r).ncard

/-- Definitional unfolding of `interiorVertexCount`. -/
lemma interiorVertexCount_def {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    interiorVertexCount z r = (interiorPowerVertexSet z r).ncard := by
  rfl

end GenericDiagramAndCells

end Papers.arxiv_2610_13962
