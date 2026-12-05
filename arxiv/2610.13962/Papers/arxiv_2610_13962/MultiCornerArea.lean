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

public import Papers.arxiv_2610_13962.FiniteCertificate
public import Papers.arxiv_2610_13962.GenericDefs

/-!
# Multi-Corner Cell Area Lower Bounds and the Multi-Corner Upper-Bound Branch

This module formalizes the subsection *"A cell owning two corners"* of `sections/proof.tex`
(lines 345--390) for $26$ variable-radius disks in the unit square $Q = [0, 1]^2$:

* **Multi-corner cell area lower bounds** (`\label{eq:multicorner-area}`):
  - `IsUnitSquareDiskPacking.radius_le_volume_real_of_adjacent_corners`: if a clipped power cell
    $P_i$ contains two adjacent corners of $Q$, inscribing the triangle formed by that unit square
    side and the disk boundary point opposite the wall yields $\mathrm{area}(P_i) \ge r_i$.
  - `IsUnitSquareDiskPacking.sqrt_two_mul_radius_le_volume_real_of_opposite_corners`: if $P_i$
    contains two opposite corners of $Q$, combining the square diagonal of length $\sqrt{2}$ with
    the disk diameter perpendicular to it yields $\mathrm{area}(P_i) \ge \sqrt{2}\, r_i$.
  - `IsUnitSquareDiskPacking.radius_le_volume_real_of_two_corners`: consequently, whenever $P_i$
    contains any two distinct corners of $Q$, $\mathrm{area}(P_i) \ge r_i$.
* **Multi-corner $25$-cell reciprocal-cost bound and total radii bound**
  (`\label{eq:multicorner-qsum}`, `\label{eq:multicorner-bound}`):
  - `multiCornerConst` ($K = 2 g_5 + 23 g_6$),
    `twentyFive_oldPlaneA_add_oldPlaneB_eq_multiCornerConst` ($25 A + 148 B = K$), and
    `sum_erase_regularRecipCost_le_multiCornerConst` ($\sum_{i \ne i_*} g_{m_i} \le K$ whenever
    $m_i \ge 3$ and $\sum_{i \ne i_*} m_i \le 148$).
  - `add_sqrt_multiCornerConst_mul_one_sub_le` ($r_0 + \sqrt{K(1 - r_0)} \le \sqrt{K}$ for
    $r_0 \in [0, 1]$) and `sqrt_multiCornerConst_lt_upperBound26` ($\sqrt{K} < U$).
  - `IsUnitSquareDiskPacking.radiiSum_le_add_sqrt_multiCornerConst_of_two_corners`,
    `IsUnitSquareDiskPacking.radiiSum_le_sqrt_multiCornerConst_of_two_corners`,
    `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_two_corners`, and Euler-budget wrappers
    deducing $S(\mathcal{D}) \le \sqrt{K} < U$ whenever a cell owns two distinct corners of $Q$.

## Source correspondence

* `sections/proof.tex` (`\label{sec:upper-proof}`, lines 345--390):
  - Side-budget deduction $\sum_{i \ne i_*} m_i \le 148$ (lines 348--352):
    `IsUnitSquareDiskPacking.sum_erase_cellSideCount_le_of_totalSideCount_le`.
  - `\label{eq:multicorner-qsum}`: `multiCornerConst`, `multiCornerConst_def`,
    `twentyFive_oldPlaneA_add_oldPlaneB_eq_multiCornerConst`,
    `sum_erase_regularRecipCost_le_multiCornerConst`.
  - `\label{eq:multicorner-area}`:
    `IsUnitSquareDiskPacking.radius_le_volume_real_of_adjacent_corners`,
    `IsUnitSquareDiskPacking.sqrt_two_mul_radius_le_volume_real_of_opposite_corners`,
    `IsUnitSquareDiskPacking.radius_le_volume_real_of_two_corners`.
  - `\label{eq:multicorner-bound}` (and lines 375--390): `four_lt_multiCornerConst`,
    `multiCornerConst_pos`, `add_sqrt_multiCornerConst_mul_one_sub_le`,
    `sqrt_multiCornerConst_lt_upperBound26`,
    `IsUnitSquareDiskPacking.radiiSum_le_add_sqrt_multiCornerConst_of_two_corners`,
    `IsUnitSquareDiskPacking.radiiSum_le_sqrt_multiCornerConst_of_two_corners`,
    `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_two_corners`,
    `IsUnitSquareDiskPacking.radiiSum_le_sqrt_multiCornerConst_of_two_corners_euler`,
    `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_two_corners_euler`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry MeasureTheory Metric Polygon Real Set

/-! ### Section 1: Convex-Set Triangle/Quadrilateral Area Helpers and Multi-Corner Cell Area -/

section MultiCornerCellArea

private lemma half_areaForm_le_measureReal_of_mem_three {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ S) (hvol : MeasureTheory.volume S ≠ ⊤)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hpos : 0 < stdPlaneOrientation.areaForm (B - A) (C - A)) :
    (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (B - A) (C - A) ≤ MeasureTheory.volume.real S := by
  let tri : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![A, B, C]⟩
  have htri : tri.IsStrictlyPosConvex stdPlaneOrientation := by
    rcases (by decide : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0) with
      ⟨hr0, hr1, hr2⟩
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hpos
    fin_cases i <;> fin_cases k
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
    all_goals first
      | exact (hki rfl).elim
      | exact (hkr (by decide)).elim
      | (simp only [tri, hr0, hr1, hr2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; nlinarith)
  have hsub : tri.hull ℝ ⊆ S := by
    rw [Polygon.hull_def]; refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩; fin_cases i <;> simpa [tri]
  calc
    (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (B - A) (C - A)
      = tri.signedArea stdPlaneOrientation := by
        rw [Polygon.signedArea_three]; simp [tri, vsub_eq_sub, one_div]
    _ = MeasureTheory.volume.real (tri.hull ℝ) := htri.measureReal_hull_eq_signedArea.symm
    _ ≤ MeasureTheory.volume.real S := measureReal_mono hsub hvol

private lemma half_areaForm_diag_le_measureReal_of_mem_four {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ S) (hvol : MeasureTheory.volume S ≠ ⊤)
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S)
    (hABC : 0 < stdPlaneOrientation.areaForm (B - A) (C - A))
    (hBCD : 0 < stdPlaneOrientation.areaForm (C - B) (D - B))
    (hCDA : 0 < stdPlaneOrientation.areaForm (D - C) (A - C))
    (hDAB : 0 < stdPlaneOrientation.areaForm (A - D) (B - D)) :
    (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (C - A) (D - B) ≤ MeasureTheory.volume.real S := by
  let quad : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![A, B, C, D]⟩
  have hquad : quad.IsStrictlyPosConvex stdPlaneOrientation := by
    rcases (by decide : finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧
      finRotate 4 3 = 0) with ⟨hr0, hr1, hr2, hr3⟩
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hABC hBCD hCDA hDAB
    fin_cases i <;> fin_cases k
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
    all_goals first
      | exact (hki rfl).elim
      | exact (hkr (by decide)).elim
      | (simp only [quad, hr0, hr1, hr2, hr3, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; nlinarith)
  have hsub : quad.hull ℝ ⊆ S := by
    rw [Polygon.hull_def]; refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩; fin_cases i <;> simpa [quad]
  calc
    (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (C - A) (D - B)
      = quad.signedArea stdPlaneOrientation := by
        rw [Polygon.signedArea_four_eq_diag]; simp [quad, vsub_eq_sub, one_div]
    _ = MeasureTheory.volume.real (quad.hull ℝ) := hquad.measureReal_hull_eq_signedArea.symm
    _ ≤ MeasureTheory.volume.real S := measureReal_mono hsub hvol

private lemma mem_closedBall_add_sub_smul {z u : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (hu : ‖u‖ = 1) :
    z + r • u ∈ Metric.closedBall z r ∧ z - r • u ∈ Metric.closedBall z r := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one]
  · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one]

private lemma chord_perp_diameter_area_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ S) (hvol : MeasureTheory.volume S ≠ ⊤)
    {A C z u : EuclideanSpace ℝ (Fin 2)} {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hA : A ∈ S) (hC : C ∈ S) (hp₁ : z + r • u ∈ S) (hp₂ : z - r • u ∈ S)
    (huCA : stdPlaneOrientation.areaForm u (C - A) = L)
    (huA : 0 < stdPlaneOrientation.areaForm (A - z) u)
    (huC : 0 < stdPlaneOrientation.areaForm u (C - z)) :
    L * r ≤ MeasureTheory.volume.real S := by
  set p₁ := z + r • u; set p₂ := z - r • u
  set σ := stdPlaneOrientation.areaForm (z - A) (C - A)
  have huCA_c : u 0 * (C 1 - A 1) - u 1 * (C 0 - A 0) = L := by
    simpa [stdPlaneOrientation_areaForm_apply] using huCA
  have hσ_c : (z 0 - A 0) * (C 1 - A 1) - (z 1 - A 1) * (C 0 - A 0) = σ := by
    simp [σ, stdPlaneOrientation_areaForm_apply]
  have hAp₁C : stdPlaneOrientation.areaForm (p₁ - A) (C - A) = σ + r * L := by
    simp only [p₁, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; linear_combination hσ_c + r * huCA_c
  have hACp₂ : stdPlaneOrientation.areaForm (C - A) (p₂ - A) = -σ + r * L := by
    simp only [p₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hσ_c + r * huCA_c
  have hCp₂A : stdPlaneOrientation.areaForm (p₂ - C) (A - C) = -σ + r * L := by
    simp only [p₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hσ_c + r * huCA_c
  have hp₁Cp₂ : stdPlaneOrientation.areaForm (C - p₁) (p₂ - p₁) =
      2 * r * stdPlaneOrientation.areaForm u (C - z) := by
    simp only [p₁, p₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hp₂Ap₁ : stdPlaneOrientation.areaForm (A - p₂) (p₁ - p₂) =
      2 * r * stdPlaneOrientation.areaForm (A - z) u := by
    simp only [p₁, p₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hdiag : stdPlaneOrientation.areaForm (C - A) (p₂ - p₁) = 2 * (L * r) := by
    simp only [p₁, p₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; linear_combination 2 * r * huCA_c
  rcases le_or_gt (r * L) σ with hσ_ge | hσ_lt
  · have htri := half_areaForm_le_measureReal_of_mem_three hconv hvol hA hp₁ hC
      (by rw [hAp₁C]; nlinarith)
    rw [hAp₁C] at htri; linarith
  · rcases le_or_gt σ (-(r * L)) with hσ_le | hσ_gt
    · have htri := half_areaForm_le_measureReal_of_mem_three hconv hvol hA hC hp₂
        (by rw [hACp₂]; nlinarith)
      rw [hACp₂] at htri; linarith
    · have hquad := half_areaForm_diag_le_measureReal_of_mem_four hconv hvol hA hp₁ hC hp₂
        (by rw [hAp₁C]; linarith) (by rw [hp₁Cp₂]; exact mul_pos (mul_pos two_pos hr) huC)
        (by rw [hCp₂A]; linarith) (by rw [hp₂Ap₁]; exact mul_pos (mul_pos two_pos hr) huA)
      rw [hdiag] at hquad; linarith

private lemma radius_le_volume_real_of_wall_corners {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i : Fin n} {w : Fin 4}
    (hc₁ : unitSquareCorner w ∈ clippedPowerCell z r i)
    (hc₂ : unitSquareCorner (finRotate 4 w) ∈ clippedPowerCell z r i) :
    r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := by
  let p := z i - r i • unitSquareWallNormal w
  have hp_mem : p ∈ clippedPowerCell z r i := h.closedBall_subset_clippedPowerCell i
    (mem_closedBall_add_sub_smul (h.radius_nonneg i) (norm_unitSquareWallNormal w)).2
  obtain ⟨hx0, hx1, hy0, hy1⟩ := h.wall_le i
  have h2r : 2 * r i ≤ stdPlaneOrientation.areaForm
      (unitSquareCorner (finRotate 4 w) - unitSquareCorner w) (p - unitSquareCorner w) := by
    rcases (by decide : finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧
      finRotate 4 3 = 0) with ⟨hr0, hr1, hr2, hr3⟩
    fin_cases w <;>
      simp only [p, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, hr3,
        unitSquareCorner_zero, unitSquareCorner_one, unitSquareCorner_two, unitSquareCorner_three,
        unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
        unitSquareWallNormal_three, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, planarPoint_apply_zero, planarPoint_apply_one] <;> linarith
  have htri := half_areaForm_le_measureReal_of_mem_three (convex_clippedPowerCell z r i)
    (volume_clippedPowerCell_ne_top z r i) hc₁ hc₂ hp_mem (by linarith [h.radius_pos i])
  linarith

/-- **Adjacent-corner cell area lower bound**: if $P_i$ contains two adjacent corners of $[0, 1]^2$,
then $\mathrm{area}(P_i) \ge r_i$. -/
theorem IsUnitSquareDiskPacking.radius_le_volume_real_of_adjacent_corners
    {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i : Fin n} {c₁ c₂ : Fin 4}
    (hadj : c₂ = finRotate 4 c₁ ∨ c₁ = finRotate 4 c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r i)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r i) :
    r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := by
  rcases hadj with rfl | rfl
  · exact radius_le_volume_real_of_wall_corners h hc₁ hc₂
  · exact radius_le_volume_real_of_wall_corners h hc₂ hc₁

private lemma norm_diagUnit_eq_one (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ‖planarPoint (Real.sqrt 2)⁻¹ (sgn * (Real.sqrt 2)⁻¹)‖ = 1 := by
  have hsq : ‖planarPoint (Real.sqrt 2)⁻¹ (sgn * (Real.sqrt 2)⁻¹)‖ ^ 2 = 1 := by
    rw [norm_planarPoint_sq, mul_pow, hsgn, one_mul, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith [norm_nonneg (planarPoint (Real.sqrt 2)⁻¹ (sgn * (Real.sqrt 2)⁻¹))]

/-- **Opposite-corner cell area lower bound**: if $P_i$ contains two opposite corners of $[0, 1]^2$,
then $\mathrm{area}(P_i) \ge \sqrt{2}\, r_i$. -/
theorem IsUnitSquareDiskPacking.sqrt_two_mul_radius_le_volume_real_of_opposite_corners
    {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i : Fin n} {c₁ c₂ : Fin 4}
    (hopp : (c₁ = 0 ∧ c₂ = 2) ∨ (c₁ = 2 ∧ c₂ = 0) ∨ (c₁ = 1 ∧ c₂ = 3) ∨ (c₁ = 3 ∧ c₂ = 1))
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r i)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r i) :
    Real.sqrt 2 * r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := by
  have hs2_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have htwo_s2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 :=
    (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr two_pos).ne').mpr
      (Real.mul_self_sqrt two_pos.le).symm
  obtain ⟨hx0, hx1, hy0, hy1⟩ := h.wall_le i
  have hr_pos := h.radius_pos i
  have hdiag02 : unitSquareCorner 0 ∈ clippedPowerCell z r i →
      unitSquareCorner 2 ∈ clippedPowerCell z r i →
      Real.sqrt 2 * r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := fun h0 h2 ↦ by
    obtain ⟨hp₁, hp₂⟩ :=
      mem_closedBall_add_sub_smul hr_pos.le (norm_diagUnit_eq_one (-1) (by norm_num))
    refine chord_perp_diameter_area_le (convex_clippedPowerCell z r i)
      (volume_clippedPowerCell_ne_top z r i) hr_pos (Real.sqrt_pos.mpr two_pos) h0 h2
      (h.closedBall_subset_clippedPowerCell i hp₁) (h.closedBall_subset_clippedPowerCell i hp₂)
      ?_ ?_ ?_ <;>
      (simp only [unitSquareCorner_zero, unitSquareCorner_two, stdPlaneOrientation_areaForm_apply,
        PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]; nlinarith)
  have hdiag13 : unitSquareCorner 1 ∈ clippedPowerCell z r i →
      unitSquareCorner 3 ∈ clippedPowerCell z r i →
      Real.sqrt 2 * r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := fun h1 h3 ↦ by
    obtain ⟨hp₁, hp₂⟩ :=
      mem_closedBall_add_sub_smul hr_pos.le (norm_diagUnit_eq_one 1 (by norm_num))
    refine chord_perp_diameter_area_le (convex_clippedPowerCell z r i)
      (volume_clippedPowerCell_ne_top z r i) hr_pos (Real.sqrt_pos.mpr two_pos) h1 h3
      (h.closedBall_subset_clippedPowerCell i hp₁) (h.closedBall_subset_clippedPowerCell i hp₂)
      ?_ ?_ ?_ <;>
      (simp only [unitSquareCorner_one, unitSquareCorner_three, stdPlaneOrientation_areaForm_apply,
        PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]; nlinarith)
  rcases hopp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hdiag02 hc₁ hc₂, hdiag02 hc₂ hc₁, hdiag13 hc₁ hc₂, hdiag13 hc₂ hc₁]

/-- **Multi-corner cell area lower bound**: if a clipped power cell $P_i$ of any unit-square disk
packing contains two distinct corners of $[0, 1]^2$, then $\mathrm{area}(P_i) \ge r_i$. -/
theorem IsUnitSquareDiskPacking.radius_le_volume_real_of_two_corners
    {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i : Fin n} {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r i)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r i) :
    r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hopp_le : (c₁ = 0 ∧ c₂ = 2) ∨ (c₁ = 2 ∧ c₂ = 0) ∨ (c₁ = 1 ∧ c₂ = 3) ∨ (c₁ = 3 ∧ c₂ = 1) →
      r i ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := fun hopp ↦ by
    have h2 := h.sqrt_two_mul_radius_le_volume_real_of_opposite_corners hopp hc₁ hc₂
    nlinarith [h.radius_nonneg i]
  fin_cases c₁ <;> fin_cases c₂
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hne
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inl (by decide)) hc₁ hc₂
  · exact hopp_le (Or.inl ⟨rfl, rfl⟩)
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inr (by decide)) hc₁ hc₂
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inr (by decide)) hc₁ hc₂
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inl (by decide)) hc₁ hc₂
  · exact hopp_le (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact hopp_le (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inr (by decide)) hc₁ hc₂
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inl (by decide)) hc₁ hc₂
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inl (by decide)) hc₁ hc₂
  · exact hopp_le (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact h.radius_le_volume_real_of_adjacent_corners (Or.inr (by decide)) hc₁ hc₂

end MultiCornerCellArea

/-! ### Section 2: Multi-Corner Constant $K$, 25-Cell $g_m$ Sum Bound, and Total Radii Bound -/

section MultiCornerBound

/-- Multi-corner $25$-cell reciprocal-cost constant $K = 2 g_5 + 23 g_6$. -/
noncomputable def multiCornerConst : ℝ := 2 * regularRecipCost 5 + 23 * regularRecipCost 6

/-- Definitional unfolding of `multiCornerConst`. -/
lemma multiCornerConst_def :
    multiCornerConst = 2 * regularRecipCost 5 + 23 * regularRecipCost 6 := by rfl

/-- Strict lower bound $4 < K$ on `multiCornerConst`. -/
theorem four_lt_multiCornerConst : 4 < multiCornerConst := by
  rw [multiCornerConst_def]; exact multiCornerConst_mem_Ioo.1

/-- Strict positivity $0 < K$ of `multiCornerConst`. -/
theorem multiCornerConst_pos : 0 < multiCornerConst := by linarith [four_lt_multiCornerConst]

/-- Supporting-line identity $25 A + 148 B = 2 g_5 + 23 g_6 = K$. -/
theorem twentyFive_oldPlaneA_add_oldPlaneB_eq_multiCornerConst :
    25 * oldPlaneA + 148 * oldPlaneB = multiCornerConst := by
  rw [oldPlaneA_def, oldPlaneB_def, multiCornerConst_def]; ring

/-- **Multi-corner 25-cell reciprocal-cost sum bound**: if $m_i \ge 3$ for all
$i \in \mathrm{Fin}\,26$ and $\sum_{i \ne i_*} m_i \le 148$, then $\sum_{i \ne i_*} g_{m_i} \le K$.
-/
theorem sum_erase_regularRecipCost_le_multiCornerConst (iStar : Fin 26) {m : Fin 26 → ℕ}
    (hm : ∀ i, 3 ≤ m i) (hsum : ∑ i ∈ Finset.univ.erase iStar, m i ≤ 148) :
    ∑ i ∈ Finset.univ.erase iStar, regularRecipCost (m i) ≤ multiCornerConst := by
  let I := Finset.univ.erase iStar
  have hcard : I.card = 25 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_fin]
  have hsum_real : ∑ i ∈ I, (m i : ℝ) ≤ 148 := by rw [← Nat.cast_sum]; exact_mod_cast hsum
  calc
    ∑ i ∈ I, regularRecipCost (m i)
      ≤ ∑ i ∈ I, (oldPlaneA + oldPlaneB * (m i : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ regularRecipCost_le_oldPlane (hm i)
    _ = 25 * oldPlaneA + oldPlaneB * ∑ i ∈ I, (m i : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
        norm_num
    _ ≤ 25 * oldPlaneA + 148 * oldPlaneB := by nlinarith [oldPlaneB_pos]
    _ = multiCornerConst := twentyFive_oldPlaneA_add_oldPlaneB_eq_multiCornerConst

/-- Scalar optimization inequality $r_0 + \sqrt{K(1 - r_0)} \le \sqrt{K}$ for $r_0 \in [0, 1]$. -/
theorem add_sqrt_multiCornerConst_mul_one_sub_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ ≤ 1) :
    r₀ + Real.sqrt (multiCornerConst * (1 - r₀)) ≤ Real.sqrt multiCornerConst := by
  set t := Real.sqrt (1 - r₀)
  have ht_le1 : t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have ht_sq : t ^ 2 = 1 - r₀ := Real.sq_sqrt (by linarith)
  have hmul_sqrt : Real.sqrt (multiCornerConst * (1 - r₀)) = Real.sqrt multiCornerConst * t :=
    Real.sqrt_mul multiCornerConst_pos.le (1 - r₀)
  have h2_lt_sqrtK : 2 < Real.sqrt multiCornerConst := by
    have h4 := Real.sqrt_lt_sqrt (by norm_num) four_lt_multiCornerConst
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hfac : Real.sqrt multiCornerConst - (r₀ + Real.sqrt (multiCornerConst * (1 - r₀))) =
      (1 - t) * (Real.sqrt multiCornerConst - 1 - t) := by
    rw [hmul_sqrt]; linear_combination -ht_sq
  have hprod_nn : 0 ≤ (1 - t) * (Real.sqrt multiCornerConst - 1 - t) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Strict numerical comparison $\sqrt{K} < U$. -/
theorem sqrt_multiCornerConst_lt_upperBound26 : Real.sqrt multiCornerConst < upperBound26 := by
  have hlt_sq : multiCornerConst < upperBound26Sq := by
    rw [multiCornerConst_def]; linarith [multiCornerConst_mem_Ioo.2, upperBound26Sq_mem_Ioo.1]
  rw [upperBound26_def]
  exact Real.sqrt_lt_sqrt multiCornerConst_pos.le hlt_sq

private lemma sq_radius_le_volume_real_mul_regularRecipCost {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    (r i) ^ 2 ≤ volume.real (clippedPowerCell z r i) * regularRecipCost (h.cellSideCount i) := by
  have hball : Metric.closedBall (z i) (r i) ⊆ (h.cellPolygon i).hull ℝ := by
    rw [h.hull_cellPolygon i]; exact h.closedBall_subset_clippedPowerCell i
  have hloc := sq_le_volume_real_hull_mul_markedRecipCost
    (h.isStrictlyPosConvex_cellPolygon i) (h.radius_pos i) hball ∅ (by simp)
  rwa [h.hull_cellPolygon i, Finset.card_empty, markedRecipCost_zero] at hloc

/-- **Intermediate multi-corner Cauchy--Schwarz bound**: if $P_{i_*}$ contains two distinct corners
of $[0, 1]^2$ and $\sum_{i \ne i_*} m_i \le 148$, then
$S(\mathcal{D}) \le r_{i_*} + \sqrt{K(1 - r_{i_*})}$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_add_sqrt_multiCornerConst_of_two_corners
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) {iStar : Fin 26} {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r iStar)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r iStar)
    (hM : ∑ i ∈ Finset.univ.erase iStar, h.cellSideCount i ≤ 148) :
    radiiSum r ≤ r iStar + Real.sqrt (multiCornerConst * (1 - r iStar)) := by
  let I := Finset.univ.erase iStar
  have hsplit_r : radiiSum r = r iStar + ∑ i ∈ I, r i := by
    rw [radiiSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
  have hsplit_area : MeasureTheory.volume.real (clippedPowerCell z r iStar) +
      ∑ i ∈ I, MeasureTheory.volume.real (clippedPowerCell z r i) = 1 := by
    dsimp [I]
    rw [Finset.add_sum_erase Finset.univ
      (fun i ↦ MeasureTheory.volume.real (clippedPowerCell z r i)) (Finset.mem_univ iStar)]
    exact h.sum_volume_real_clippedPowerCell (by norm_num)
  have harea_iStar := h.radius_le_volume_real_of_two_corners hne hc₁ hc₂
  have harea_rem_nn : 0 ≤ ∑ i ∈ I, MeasureTheory.volume.real (clippedPowerCell z r i) :=
    Finset.sum_nonneg fun i _ ↦ (h.volume_real_clippedPowerCell_pos i).le
  have harea_rem_le : ∑ i ∈ I, MeasureTheory.volume.real (clippedPowerCell z r i) ≤ 1 - r iStar :=
    by linarith
  have hq_rem_le := sum_erase_regularRecipCost_le_multiCornerConst iStar h.three_le_cellSideCount hM
  have hcs := sq_sum_le_sum_mul_sum_of_sq_le_mul I (fun i _ ↦ h.radius_nonneg i)
    (fun i _ ↦ (h.volume_real_clippedPowerCell_pos i).le)
    (fun i _ ↦ (regularRecipCost_pos (h.three_le_cellSideCount i)).le)
    (fun i _ ↦ sq_radius_le_volume_real_mul_regularRecipCost h i)
  have hprod_le : (∑ i ∈ I, MeasureTheory.volume.real (clippedPowerCell z r i)) *
      (∑ i ∈ I, regularRecipCost (h.cellSideCount i)) ≤ multiCornerConst * (1 - r iStar) := by
    rw [mul_comm multiCornerConst (1 - r iStar)]
    exact mul_le_mul harea_rem_le hq_rem_le
      (Finset.sum_nonneg fun i _ ↦ (regularRecipCost_pos (h.three_le_cellSideCount i)).le)
      (by linarith)
  have hrem_le : ∑ i ∈ I, r i ≤ Real.sqrt (multiCornerConst * (1 - r iStar)) :=
    Real.le_sqrt_of_sq_le (hcs.trans hprod_le)
  linarith

/-- **Multi-corner upper bound**: if $P_{i_*}$ contains two distinct corners of $[0, 1]^2$ and
$\sum_{i \ne i_*} m_i \le 148$, then $S(\mathcal{D}) \le \sqrt{2 g_5 + 23 g_6}$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_sqrt_multiCornerConst_of_two_corners
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) {iStar : Fin 26} {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r iStar)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r iStar)
    (hM : ∑ i ∈ Finset.univ.erase iStar, h.cellSideCount i ≤ 148) :
    radiiSum r ≤ Real.sqrt multiCornerConst :=
  (h.radiiSum_le_add_sqrt_multiCornerConst_of_two_corners hne hc₁ hc₂ hM).trans
    (add_sqrt_multiCornerConst_mul_one_sub_le (h.radius_nonneg iStar)
      (by linarith [h.radius_le_half iStar]))

/-- **Strict multi-corner upper bound**: if $P_{i_*}$ contains two distinct corners of $[0, 1]^2$
and $\sum_{i \ne i_*} m_i \le 148$, then $S(\mathcal{D}) < U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_two_corners
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) {iStar : Fin 26} {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r iStar)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r iStar)
    (hM : ∑ i ∈ Finset.univ.erase iStar, h.cellSideCount i ≤ 148) :
    radiiSum r < upperBound26 :=
  (h.radiiSum_le_sqrt_multiCornerConst_of_two_corners hne hc₁ hc₂ hM).trans_lt
    sqrt_multiCornerConst_lt_upperBound26

/-- **Multi-corner 25-cell side-budget deduction**: if $T \ge 3$ and $M \le 154 - T$, then
$\sum_{i \ne i_*} m_i \le 148$. -/
theorem IsUnitSquareDiskPacking.sum_erase_cellSideCount_le_of_totalSideCount_le
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (iStar : Fin 26)
    (hT : 3 ≤ transitionCount z r) (hEuler : h.totalSideCount ≤ 154 - transitionCount z r) :
    ∑ i ∈ Finset.univ.erase iStar, h.cellSideCount i ≤ 148 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ h.cellSideCount i)
    (Finset.mem_univ iStar)
  rw [← h.totalSideCount_def] at hsplit
  have hm_ge := h.three_le_cellSideCount iStar
  omega

/-- **Multi-corner upper bound from Euler budget**: if $P_{i_*}$ contains two distinct corners of
$[0, 1]^2$, $T \ge 3$, and $M = 154 - T$, then $S(\mathcal{D}) \le \sqrt{2 g_5 + 23 g_6}$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_sqrt_multiCornerConst_of_two_corners_euler
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) {iStar : Fin 26} {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r iStar)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r iStar)
    (hT : 3 ≤ transitionCount z r) (hEuler : h.totalSideCount = 154 - transitionCount z r) :
    radiiSum r ≤ Real.sqrt multiCornerConst :=
  h.radiiSum_le_sqrt_multiCornerConst_of_two_corners hne hc₁ hc₂
    (h.sum_erase_cellSideCount_le_of_totalSideCount_le iStar hT hEuler.le)

/-- **Strict multi-corner upper bound from Euler budget**: if $P_{i_*}$ contains two distinct
corners of $[0, 1]^2$, $T \ge 3$, and $M = 154 - T$, then $S(\mathcal{D}) < U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_two_corners_euler
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) {iStar : Fin 26} {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂)
    (hc₁ : unitSquareCorner c₁ ∈ clippedPowerCell z r iStar)
    (hc₂ : unitSquareCorner c₂ ∈ clippedPowerCell z r iStar)
    (hT : 3 ≤ transitionCount z r) (hEuler : h.totalSideCount = 154 - transitionCount z r) :
    radiiSum r < upperBound26 :=
  h.radiiSum_lt_upperBound26_of_two_corners hne hc₁ hc₂
    (h.sum_erase_cellSideCount_le_of_totalSideCount_le iStar hT hEuler.le)

end MultiCornerBound

end Papers.arxiv_2610_13962
