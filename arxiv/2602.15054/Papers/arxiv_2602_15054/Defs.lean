module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Vassilev, "A note on an inequality
   involving the sides and medians in a triangle", arXiv:2602.15054 (v2),
   https://arxiv.org/abs/2602.15054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CevianSimplex.Volume
public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Triangle Sides, Medians, Altitudes, Internal Angle Bisectors, and Cevians

This module establishes the geometric carrier interfaces on `Affine.Triangle ℝ P` used across the
formalization of Peter Vassilev, *A note on an inequality involving the sides and medians in a
triangle* (`arXiv:2602.15054v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_15054.sideLength`: opposite side length $a_i$ of a Euclidean triangle at
  vertex index $i \in \{0, 1, 2\}$.
* `Papers.arxiv_2602_15054.medianLength`: length $m_i$ of the median from vertex $i$ to the
  midpoint `T.faceOppositeCentroid i` of the opposite side, together with Apollonius's formula.
* `Papers.arxiv_2602_15054.angleBisectorFoot` and
  `Papers.arxiv_2602_15054.angleBisectorLength`: foot `T.cevianPoint T.incenter i` and length
  $l_i$ of the internal angle bisector from vertex $i$, proved to bisect the interior angle at
  vertex $i$, lie strictly on the opposite open edge, and satisfy Stewart's length formula.
* `Papers.arxiv_2602_15054.IsIsosceles`: predicate that at least two sides of a Euclidean
  triangle have equal length (`¬ T.Scalene`).
* `Papers.arxiv_2602_15054.IsInternalCevianFamily`: predicate that a triple of points lies in
  the open interiors of the respective opposite edges of `T`.
* `Papers.arxiv_2602_15054.exists_triangle_of_side_lengths`: realization of any positive real
  triple $(a, b, c)$ satisfying the strict triangle inequalities as the side lengths of a
  non-degenerate Euclidean triangle in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Standing geometric setup for sides $a, b, c$, medians $m_a, m_b, m_c$, altitudes $h_a, h_b, h_c$
  (`Affine.Simplex.height`), area $S$ (`Affine.Triangle.volume`), internal angle bisectors
  $l_a, l_b, l_c$, and Cevians $C_a, C_b, C_c$ in `mediansinequalityv2.tex` (`arXiv:2602.15054v2`).
* Area-altitude identity $a h_a = b h_b = c h_c = 2 S$ (`mediansinequalityv2.tex`, line 258):
  `sideLength_mul_height_eq_two_mul_volume`.
-/

public section

namespace Papers.arxiv_2602_15054

open scoped RealInnerProductSpace
open EuclideanGeometry Affine PaperLib.Affine.Simplex

section EuclideanTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Opposite side lengths and reindexing -/

/-- Length of the side of a Euclidean triangle `T` opposite vertex `i : Fin 3`. For `i = 0, 1, 2`
this gives $a = \mathrm{dist}(p_1, p_2)$, $b = \mathrm{dist}(p_0, p_2)$, and
$c = \mathrm{dist}(p_0, p_1)$, respectively. -/
noncomputable def sideLength (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  dist ((T.faceOpposite i).points 0) ((T.faceOpposite i).points 1)

theorem sideLength_def (T : Affine.Triangle ℝ P) :
    sideLength T = fun i ↦ dist ((T.faceOpposite i).points 0) ((T.faceOpposite i).points 1) := by
  rfl

@[simp]
theorem sideLength_zero (T : Affine.Triangle ℝ P) :
    sideLength T 0 = dist (T.points 1) (T.points 2) := by
  rw [sideLength, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  rfl

@[simp]
theorem sideLength_one (T : Affine.Triangle ℝ P) :
    sideLength T 1 = dist (T.points 0) (T.points 2) := by
  rw [sideLength, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  rfl

@[simp]
theorem sideLength_two (T : Affine.Triangle ℝ P) :
    sideLength T 2 = dist (T.points 0) (T.points 1) := by
  rw [sideLength, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  rfl

/-- For pairwise distinct indices `i, j, k : Fin 3`, the side opposite vertex `i` has length
`dist (T.points j) (T.points k)`. -/
theorem sideLength_eq_dist (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : sideLength T i = dist (T.points j) (T.points k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    sideLength_zero, sideLength_one, sideLength_two] at *
  all_goals first | contradiction | exact dist_comm _ _

/-- Every side length of a non-degenerate Euclidean triangle is strictly positive. -/
theorem sideLength_pos (T : Affine.Triangle ℝ P) (i : Fin 3) : 0 < sideLength T i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      sideLength_zero, sideLength_one, sideLength_two]
  · exact T.dist_points_pos (by decide)
  · exact T.dist_points_pos (by decide)
  · exact T.dist_points_pos (by decide)

theorem sideLength_nonneg (T : Affine.Triangle ℝ P) (i : Fin 3) : 0 ≤ sideLength T i :=
  (sideLength_pos T i).le

theorem sideLength_ne_zero (T : Affine.Triangle ℝ P) (i : Fin 3) : sideLength T i ≠ 0 :=
  (sideLength_pos T i).ne'

@[simp]
theorem sideLength_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    sideLength (T.reindex e) i = sideLength T (e.symm i) := by
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  rw [sideLength_eq_dist (T.reindex e) hij hjk hik]
  have hij' : e.symm i ≠ e.symm j := e.symm.injective.ne hij
  have hjk' : e.symm j ≠ e.symm k := e.symm.injective.ne hjk
  have hik' : e.symm i ≠ e.symm k := e.symm.injective.ne hik
  rw [sideLength_eq_dist T hij' hjk' hik']
  rfl

/-- Strict triangle inequality for the side lengths of a non-degenerate Euclidean triangle: any
side is strictly shorter than the sum of the other two (`\eqref{triangle}`). -/
theorem sideLength_lt_add (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : sideLength T k < sideLength T i + sideLength T j := by
  rw [sideLength_eq_dist T hik.symm hij hjk.symm,
    sideLength_eq_dist T hij hjk hik,
    sideLength_eq_dist T hij.symm hik hjk]
  have hle := dist_triangle (T.points i) (T.points k) (T.points j)
  have hne : dist (T.points i) (T.points j) ≠
      dist (T.points i) (T.points k) + dist (T.points k) (T.points j) := by
    intro heq
    set u := T.points k -ᵥ T.points i
    set v := T.points j -ᵥ T.points k
    have hu_pos : 0 < ‖u‖ :=
      norm_pos_iff.mpr (vsub_ne_zero.mpr (T.independent.injective.ne hik.symm))
    have hv_pos : 0 < ‖v‖ :=
      norm_pos_iff.mpr (vsub_ne_zero.mpr (T.independent.injective.ne hjk))
    have huv : v + u = T.points j -ᵥ T.points i :=
      vsub_add_vsub_cancel (T.points j) (T.points k) (T.points i)
    have hnorm_sum : ‖u + v‖ = ‖u‖ + ‖v‖ := by
      rw [add_comm, huv, ← dist_eq_norm_vsub', ← dist_eq_norm_vsub', ← dist_eq_norm_vsub']
      exact heq
    have hinner : ⟪u, v⟫ = ‖u‖ * ‖v‖ := by
      have hsq := norm_add_sq_real u v
      rw [hnorm_sum] at hsq
      linarith
    have hdiff_sq : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hv_pos.le,
        Real.norm_of_nonneg hu_pos.le, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, hinner]
      ring
    have hdiff : ‖v‖ • u = ‖u‖ • v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ T.points i).mp T.independent
    rw [Fintype.linearIndependent_iff] at hlin
    let g : {r : Fin 3 // r ≠ i} → ℝ := fun r ↦
      if r.1 = k then ‖v‖ + ‖u‖ else if r.1 = j then -‖u‖ else 0
    have hg : ∑ r : {r : Fin 3 // r ≠ i}, g r • (T.points r.1 -ᵥ T.points i) = 0 := by
      have huniv : (Finset.univ : Finset {r : Fin 3 // r ≠ i}) =
          {⟨j, hij.symm⟩, ⟨k, hik.symm⟩} := by
        ext ⟨r, hr⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        have : r.1 < 3 ∧ i.1 < 3 ∧ j.1 < 3 ∧ k.1 < 3 := ⟨r.2, i.2, j.2, k.2⟩
        have : r.1 ≠ i.1 := Fin.val_ne_of_ne hr
        have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        have : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        have : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
        omega
      have hpair : (⟨j, hij.symm⟩ : {r : Fin 3 // r ≠ i}) ≠ ⟨k, hik.symm⟩ := by
        simp [hjk]
      rw [huniv, Finset.sum_pair hpair]
      simp only [g, hjk, ↓reduceIte]
      have hv_eq : T.points j -ᵥ T.points i = v + u := huv.symm
      rw [hv_eq]
      calc
        (-‖u‖) • (v + u) + (‖v‖ + ‖u‖) • u
          = ‖v‖ • u - ‖u‖ • v := by module
        _ = 0 := sub_eq_zero.mpr hdiff
    have hgk := hlin g hg ⟨k, hik.symm⟩
    simp only [g, ↓reduceIte] at hgk
    linarith
  have hlt : dist (T.points i) (T.points j) <
      dist (T.points i) (T.points k) + dist (T.points k) (T.points j) :=
    lt_of_le_of_ne hle hne
  linarith [dist_comm (T.points j) (T.points k), dist_comm (T.points i) (T.points k)]

/-- Every non-degenerate triangle `T` admits a vertex permutation `e : Fin 3 ≃ Fin 3` sorting its
side lengths into nondecreasing order `sideLength (T.reindex e) 0 ≤ sideLength (T.reindex e) 1 ≤
sideLength (T.reindex e) 2`. -/
theorem exists_reindex_sideLength_mono (T : Affine.Triangle ℝ P) :
    ∃ e : Fin 3 ≃ Fin 3,
      sideLength (T.reindex e) 0 ≤ sideLength (T.reindex e) 1 ∧
      sideLength (T.reindex e) 1 ≤ sideLength (T.reindex e) 2 := by
  have perm_of_triple : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k →
      sideLength T i ≤ sideLength T j → sideLength T j ≤ sideLength T k →
      ∃ e : Fin 3 ≃ Fin 3,
        sideLength (T.reindex e) 0 ≤ sideLength (T.reindex e) 1 ∧
        sideLength (T.reindex e) 1 ≤ sideLength (T.reindex e) 2 := by
    intro i j k hij hjk hik h1 h2
    have hnodup : ([i, j, k] : List (Fin 3)).Nodup := by simp [hij, hjk, hik]
    have hmem : ∀ x : Fin 3, x ∈ ([i, j, k] : List (Fin 3)) := by
      intro x
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all
    let σ : Fin 3 ≃ Fin 3 := List.Nodup.getEquivOfForallMemList [i, j, k] hnodup hmem
    refine ⟨σ.symm, ?_, ?_⟩
    · rw [sideLength_reindex, sideLength_reindex]
      exact h1
    · rw [sideLength_reindex, sideLength_reindex]
      exact h2
  rcases le_total (sideLength T 0) (sideLength T 1) with h01 | h10
  · rcases le_total (sideLength T 1) (sideLength T 2) with h12 | h21
    · exact perm_of_triple (by decide) (by decide) (by decide) h01 h12
    · rcases le_total (sideLength T 0) (sideLength T 2) with h02 | h20
      · exact perm_of_triple (by decide) (by decide) (by decide) h02 h21
      · exact perm_of_triple (by decide) (by decide) (by decide) h20 h01
  · rcases le_total (sideLength T 0) (sideLength T 2) with h02 | h20
    · exact perm_of_triple (by decide) (by decide) (by decide) h10 h02
    · rcases le_total (sideLength T 1) (sideLength T 2) with h12 | h21
      · exact perm_of_triple (by decide) (by decide) (by decide) h12 h20
      · exact perm_of_triple (by decide) (by decide) (by decide) h21 h10

/-! ### Isosceles predicate and equivalence with non-scalene triangles -/

/-- A Euclidean triangle is isosceles if at least two of its sides have equal length (including
the equilateral case). -/
def IsIsosceles (T : Affine.Triangle ℝ P) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ sideLength T i = sideLength T j

theorem isIsosceles_def (T : Affine.Triangle ℝ P) :
    IsIsosceles T = ∃ i j : Fin 3, i ≠ j ∧ sideLength T i = sideLength T j := by
  rfl

@[simp]
theorem isIsosceles_iff (T : Affine.Triangle ℝ P) :
    IsIsosceles T ↔
      sideLength T 0 = sideLength T 1 ∨
      sideLength T 1 = sideLength T 2 ∨
      sideLength T 2 = sideLength T 0 := by
  rw [isIsosceles_def]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · rintro (h | h | h)
    · exact ⟨0, 1, by decide, h⟩
    · exact ⟨1, 2, by decide, h⟩
    · exact ⟨2, 0, by decide, h⟩

theorem isIsosceles_reindex_iff (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    IsIsosceles (T.reindex e) ↔ IsIsosceles T := by
  rw [isIsosceles_def, isIsosceles_def]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    exact ⟨e.symm i, e.symm j, e.symm.injective.ne hij, by simpa using heq⟩
  · rintro ⟨i, j, hij, heq⟩
    exact ⟨e i, e j, e.injective.ne hij, by simpa using heq⟩

/-- Every equilateral triangle is isosceles. -/
theorem isIsosceles_of_equilateral {T : Affine.Triangle ℝ P} (h : T.Equilateral) :
    IsIsosceles T := by
  rw [isIsosceles_def]
  refine ⟨0, 1, by decide, ?_⟩
  rw [sideLength_zero, sideLength_one]
  exact h.dist_eq (by decide) (by decide)

/-- A Euclidean triangle is isosceles if and only if it is not scalene (`¬ T.Scalene`). -/
theorem isIsosceles_iff_not_scalene (T : Affine.Triangle ℝ P) :
    IsIsosceles T ↔ ¬ T.Scalene := by
  rw [Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne, isIsosceles_iff]
  simp only [sideLength_zero, sideLength_one, sideLength_two]
  tauto

/-! ### Median lengths and Apollonius's formula -/

/-- Length of the median of a Euclidean triangle `T` from vertex `i` to the midpoint
`T.faceOppositeCentroid i` of the opposite side. -/
noncomputable def medianLength (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  dist (T.points i) (T.faceOppositeCentroid i)

theorem medianLength_def (T : Affine.Triangle ℝ P) :
    medianLength T = fun i ↦ dist (T.points i) (T.faceOppositeCentroid i) := by
  rfl

@[simp]
theorem medianLength_apply (T : Affine.Triangle ℝ P) (i : Fin 3) :
    medianLength T i = dist (T.points i) (T.faceOppositeCentroid i) := by
  rfl

/-- For pairwise distinct indices `i, j, k : Fin 3`, `medianLength T i` is the distance from
`T.points i` to `midpoint ℝ (T.points j) (T.points k)`. -/
theorem medianLength_eq_dist_midpoint (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    medianLength T i = dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) := by
  rw [medianLength_apply, T.faceOppositeCentroid_eq_midpoint hij hjk hik]

/-- Every median of a non-degenerate Euclidean triangle has strictly positive length. -/
theorem medianLength_pos (T : Affine.Triangle ℝ P) (i : Fin 3) : 0 < medianLength T i :=
  dist_pos.mpr (T.point_ne_faceOppositeCentroid i)

theorem medianLength_nonneg (T : Affine.Triangle ℝ P) (i : Fin 3) : 0 ≤ medianLength T i :=
  (medianLength_pos T i).le

theorem medianLength_ne_zero (T : Affine.Triangle ℝ P) (i : Fin 3) : medianLength T i ≠ 0 :=
  (medianLength_pos T i).ne'

theorem medianLength_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    medianLength (T.reindex e) i = medianLength T (e.symm i) := by
  simp [Affine.Simplex.faceOppositeCentroid_reindex]

/-- Apollonius's identity for the squared median length of a Euclidean triangle:
$4 m_i^2 = 2 a_j^2 + 2 a_k^2 - a_i^2$ for pairwise distinct `i, j, k : Fin 3`. -/
theorem four_mul_medianLength_sq (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    4 * medianLength T i ^ 2 =
      2 * sideLength T j ^ 2 + 2 * sideLength T k ^ 2 - sideLength T i ^ 2 := by
  rw [medianLength_eq_dist_midpoint T hij hjk hik,
    sideLength_eq_dist T hij hjk hik,
    sideLength_eq_dist T hij.symm hik hjk,
    sideLength_eq_dist T hik.symm hij hjk.symm]
  have hap :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (T.points i) (T.points j) (T.points k)
  linarith

/-- Explicit square-root formula for the median length of a Euclidean triangle:
$m_i = \frac{1}{2}\sqrt{2 a_j^2 + 2 a_k^2 - a_i^2}$. -/
theorem medianLength_eq_sqrt (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    medianLength T i =
      Real.sqrt (2 * sideLength T j ^ 2 + 2 * sideLength T k ^ 2 - sideLength T i ^ 2) / 2 := by
  have hm : 0 ≤ medianLength T i := medianLength_nonneg T i
  have hsq := four_mul_medianLength_sq T hij hjk hik
  have hrad : (2 * medianLength T i) ^ 2 =
      2 * sideLength T j ^ 2 + 2 * sideLength T k ^ 2 - sideLength T i ^ 2 := by linarith
  rw [← hrad, Real.sqrt_sq (by linarith)]
  ring

/-- Strictly positive radicand in Apollonius's formula: $2 a_j^2 + 2 a_k^2 - a_i^2 > 0$. -/
theorem median_radicand_pos (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    0 < 2 * sideLength T j ^ 2 + 2 * sideLength T k ^ 2 - sideLength T i ^ 2 := by
  have hm : 0 < medianLength T i := medianLength_pos T i
  have hsq := four_mul_medianLength_sq T hij hjk hik
  nlinarith

/-! ### Altitudes and area relation -/

/-- Twice the Euclidean area of `T` equals each side length multiplied by the corresponding
altitude (`a_i * T.height i = 2 * T.volume`). -/
theorem sideLength_mul_height_eq_two_mul_volume (T : Affine.Triangle ℝ P) (i : Fin 3) :
    sideLength T i * T.height i = 2 * T.volume := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      sideLength_zero, sideLength_one, sideLength_two]
  · have hv := T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    linarith
  · have hv := T.volume_eq_height_mul (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    linarith
  · have hv := T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)
    linarith

/-- Every Euclidean triangle has strictly positive area (`0 < T.volume`). -/
theorem triangle_volume_pos (T : Affine.Triangle ℝ P) : 0 < T.volume := by
  have h := sideLength_mul_height_eq_two_mul_volume T 0
  have hs := sideLength_pos T 0
  have hh := T.height_pos 0
  have hmul : 0 < sideLength T 0 * T.height 0 := mul_pos hs hh
  linarith

/-! ### General internal Cevians and Stewart's Cevian formula -/

/-- A family `D : Fin 3 → P` of internal Cevian feet on `T` places each point `D i` strictly in
the open interior of the edge `T.faceOpposite i` opposite vertex `i`. -/
def IsInternalCevianFamily (T : Affine.Triangle ℝ P) (D : Fin 3 → P) : Prop :=
  ∀ i : Fin 3, D i ∈ (T.faceOpposite i).interior

theorem isInternalCevianFamily_def (T : Affine.Triangle ℝ P) (D : Fin 3 → P) :
    IsInternalCevianFamily T D = ∀ i : Fin 3, D i ∈ (T.faceOpposite i).interior := by
  rfl

@[simp]
theorem isInternalCevianFamily_iff (T : Affine.Triangle ℝ P) (D : Fin 3 → P) :
    IsInternalCevianFamily T D ↔ ∀ i : Fin 3, D i ∈ (T.faceOpposite i).interior := by
  rfl

/-- For any interior point `M ∈ T.interior`, its Cevian projections `fun i ↦ T.cevianPoint M i`
form an internal Cevian family on `T`. -/
theorem isInternalCevianFamily_cevianPoint (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) : IsInternalCevianFamily T (fun i ↦ cevianPoint T M i) := by
  rw [isInternalCevianFamily_iff]
  intro i
  have hsum := sum_cevianWeights_eq_one T hM i
  have hfs : (Finset.univ.erase i).card = 1 + 1 := by
    fin_cases i <;> decide
  have hface : T.faceOpposite i = T.face hfs := by
    rw [Affine.Simplex.faceOpposite]
    congr 1
    ext x
    fin_cases i <;> fin_cases x <;> decide
  rw [hface, cevianPoint_def T M i,
    T.affineCombination_mem_interior_face_iff_pos hfs hsum]
  refine ⟨?_, by simp⟩
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [hji, ↓reduceIte]
  have hpos : 0 < barycentricCoord T M j := barycentricCoord_pos_of_mem_interior T hM j
  have hlt : barycentricCoord T M i < 1 := barycentricCoord_lt_one_of_mem_interior T hM i
  exact div_pos hpos (sub_pos.mpr hlt)

/-- Expressing the `i`-th Cevian foot of an interior point `M ∈ T.interior` as a strict convex
combination along the opposite edge `[T.points j, T.points k]`. -/
theorem cevianPoint_eq_lineMap_opposite (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    cevianPoint T M i = AffineMap.lineMap (T.points j) (T.points k)
      (barycentricCoord T M k / (barycentricCoord T M j + barycentricCoord T M k)) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range T.points) :=
    T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM)
  have hsum_M : ∑ r : Fin 3, barycentricCoord T M r = 1 := sum_barycentricCoord_eq_one T hM_span
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext r; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp_all
  have hsum3 : barycentricCoord T M i + barycentricCoord T M j + barycentricCoord T M k = 1 := by
    rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hsum_M
    linarith
  have hjk_eq : 1 - barycentricCoord T M i =
      barycentricCoord T M j + barycentricCoord T M k := by linarith
  have hjk_pos : 0 < barycentricCoord T M j + barycentricCoord T M k :=
    add_pos (barycentricCoord_pos_of_mem_interior T hM j)
      (barycentricCoord_pos_of_mem_interior T hM k)
  rw [cevianPoint_def T M i]
  set t := barycentricCoord T M k / (barycentricCoord T M j + barycentricCoord T M k)
  have hline : AffineMap.lineMap (T.points j) (T.points k) t =
      Finset.univ.affineCombination ℝ T.points
        (Finset.affineCombinationLineMapWeights j k t) := by
    rw [Finset.univ.affineCombination_affineCombinationLineMapWeights T.points
      (Finset.mem_univ j) (Finset.mem_univ k)]
  rw [hline]
  congr 1
  ext r
  have hr : r = i ∨ r = j ∨ r = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp_all
  rcases hr with rfl | rfl | rfl
  · simp [Finset.affineCombinationLineMapWeights, hij, hik]
  · simp only [hij.symm, ↓reduceIte, hjk_eq]
    rw [Finset.affineCombinationLineMapWeights_apply_left hjk]
    dsimp [t]
    field_simp [hjk_pos.ne']
    ring
  · simp only [hik.symm, ↓reduceIte, hjk_eq]
    rw [Finset.affineCombinationLineMapWeights_apply_right hjk]

/-- Strict betweenness of `T.cevianPoint M i` on the opposite side `[T.points j, T.points k]` for
any interior point `M ∈ T.interior`. -/
theorem sbtw_cevianPoint (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Sbtw ℝ (T.points j) (cevianPoint T M i) (T.points k) := by
  rw [cevianPoint_eq_lineMap_opposite T hM hij hjk hik, sbtw_lineMap_iff]
  have hj := barycentricCoord_pos_of_mem_interior T hM j
  have hk := barycentricCoord_pos_of_mem_interior T hM k
  have hjk_pos : 0 < barycentricCoord T M j + barycentricCoord T M k := add_pos hj hk
  exact ⟨T.independent.injective.ne hjk, div_pos hk hjk_pos,
    (div_lt_one hjk_pos).mpr (by linarith)⟩

/-- Stewart's formula for the squared distance from vertex `T.points i` to a point
`AffineMap.lineMap (T.points j) (T.points k) t` with `t ∈ [0, 1]` on the opposite side:
$\mathrm{dist}(p_i, D)^2 = (1 - t) a_k^2 + t a_j^2 - t(1 - t) a_i^2$. -/
theorem dist_point_lineMap_opposite_sq (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (T.points i) (AffineMap.lineMap (T.points j) (T.points k) t) ^ 2 =
      (1 - t) * sideLength T k ^ 2 + t * sideLength T j ^ 2 -
        t * (1 - t) * sideLength T i ^ 2 := by
  set D := AffineMap.lineMap (T.points j) (T.points k) t
  rw [sideLength_eq_dist T hij hjk hik,
    sideLength_eq_dist T hij.symm hik hjk,
    sideLength_eq_dist T hik.symm hij hjk.symm]
  by_cases ht_zero : t = 0
  · subst ht_zero
    simp [D]
  by_cases ht_one : t = 1
  · subst ht_one
    simp [D]
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_one
  have hsbtw : Sbtw ℝ (T.points j) D (T.points k) :=
    sbtw_lineMap_iff.mpr ⟨T.independent.injective.ne hjk, ht_pos, ht_lt⟩
  have hpi : ∠ (T.points j) D (T.points k) = Real.pi := hsbtw.angle₁₂₃_eq_pi
  have hstew :=
    EuclideanGeometry.dist_sq_mul_dist_add_dist_sq_mul_dist (T.points i) (T.points j)
      (T.points k) D hpi
  have hd_j : dist (T.points j) D = t * dist (T.points j) (T.points k) := by
    rw [dist_comm (T.points j) D, dist_comm (T.points j) (T.points k), dist_eq_norm_vsub,
      dist_eq_norm_vsub]
    simp only [D, AffineMap.lineMap_apply, vadd_vsub, norm_smul, Real.norm_of_nonneg ht0]
  have hd_k : dist (T.points k) D = (1 - t) * dist (T.points j) (T.points k) := by
    have hv : T.points k -ᵥ D = (1 - t) • (T.points k -ᵥ T.points j) := by
      simp only [D, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub]
      module
    rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
      ← dist_eq_norm_vsub, dist_comm]
  have hbc_pos : 0 < dist (T.points j) (T.points k) := T.dist_points_pos hjk
  rw [hd_j, hd_k] at hstew
  nlinarith [hstew, hbc_pos]

/-! ### Internal angle bisectors: foot, equal-angle property, and Stewart's formula -/

/-- Foot of the internal angle bisector of a Euclidean triangle `T` from vertex `i` on the
opposite side, defined canonically as `T.cevianPoint T.incenter i`. -/
noncomputable def angleBisectorFoot (T : Affine.Triangle ℝ P) (i : Fin 3) : P :=
  cevianPoint T T.incenter i

theorem angleBisectorFoot_def (T : Affine.Triangle ℝ P) :
    angleBisectorFoot T = fun i ↦ cevianPoint T T.incenter i := by
  rfl

@[simp]
theorem angleBisectorFoot_apply (T : Affine.Triangle ℝ P) (i : Fin 3) :
    angleBisectorFoot T i = cevianPoint T T.incenter i := by
  rfl

/-- Length $l_i$ of the internal angle bisector of a Euclidean triangle `T` from vertex `i` to
`angleBisectorFoot T i` on the opposite side. -/
noncomputable def angleBisectorLength (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  dist (T.points i) (angleBisectorFoot T i)

theorem angleBisectorLength_def (T : Affine.Triangle ℝ P) :
    angleBisectorLength T = fun i ↦ dist (T.points i) (angleBisectorFoot T i) := by
  rfl

@[simp]
theorem angleBisectorLength_apply (T : Affine.Triangle ℝ P) (i : Fin 3) :
    angleBisectorLength T i = dist (T.points i) (cevianPoint T T.incenter i) := by
  rfl

/-- The barycentric coordinates of the incenter `T.incenter` are proportional to the opposite side
lengths: `T.barycentricCoord T.incenter i = sideLength T i / ∑ r, sideLength T r`. -/
theorem barycentricCoord_incenter_eq_sideLength_div (T : Affine.Triangle ℝ P) (i : Fin 3) :
    barycentricCoord T T.incenter i = sideLength T i / ∑ r : Fin 3, sideLength T r := by
  have hsum_w : ∑ r : Fin 3, T.excenterWeights ∅ r = 1 :=
    T.sum_excenterWeights_eq_one_iff.mpr T.excenterExists_empty
  have hbary : barycentricCoord T T.incenter = T.excenterWeights ∅ := by
    rw [T.incenter_eq_affineCombination]
    exact barycentricCoord_affineCombination T hsum_w
  rw [congrFun hbary i, Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul]
  have hvol0 : 0 < T.volume := triangle_volume_pos T
  have hvol : 0 < 2 * T.volume := by linarith
  have hinv : ∀ r : Fin 3, T.excenterWeightsUnnorm ∅ r = sideLength T r / (2 * T.volume) := by
    intro r
    rw [T.excenterWeightsUnnorm_empty_apply]
    have hmul := sideLength_mul_height_eq_two_mul_volume T r
    have hhr : T.height r ≠ 0 := (T.height_pos r).ne'
    have hsr : sideLength T r ≠ 0 := sideLength_ne_zero T r
    rw [inv_eq_iff_eq_inv]
    field_simp [hhr, hsr, hvol0.ne']
    linarith
  simp only [hinv, ← Finset.sum_div]
  have hsum_pos : 0 < ∑ r : Fin 3, sideLength T r :=
    Finset.sum_pos (fun r _ ↦ sideLength_pos T r) Finset.univ_nonempty
  field_simp [hvol0.ne', hsum_pos.ne']

/-- The foot `angleBisectorFoot T i` divides the opposite side `[T.points j, T.points k]` in the
ratio `sideLength T k : sideLength T j` (Angle Bisector Theorem in `lineMap` form). -/
theorem angleBisectorFoot_eq_lineMap (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    angleBisectorFoot T i = AffineMap.lineMap (T.points j) (T.points k)
      (sideLength T k / (sideLength T j + sideLength T k)) := by
  rw [angleBisectorFoot_apply,
    cevianPoint_eq_lineMap_opposite T T.incenter_mem_interior hij hjk hik,
    barycentricCoord_incenter_eq_sideLength_div, barycentricCoord_incenter_eq_sideLength_div]
  have hsum_pos : 0 < ∑ r : Fin 3, sideLength T r :=
    Finset.sum_pos (fun r _ ↦ sideLength_pos T r) Finset.univ_nonempty
  have hjk_pos : 0 < sideLength T j + sideLength T k :=
    add_pos (sideLength_pos T j) (sideLength_pos T k)
  congr 1
  field_simp [hsum_pos.ne', hjk_pos.ne']

/-- The internal angle bisector foot `angleBisectorFoot T i` lies strictly between `T.points j`
and `T.points k`. -/
theorem sbtw_angleBisectorFoot (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    Sbtw ℝ (T.points j) (angleBisectorFoot T i) (T.points k) :=
  sbtw_cevianPoint T T.incenter_mem_interior hij hjk hik

/-- The incenter `T.incenter` lies strictly between vertex `T.points i` and
`angleBisectorFoot T i`. -/
theorem sbtw_point_incenter_angleBisectorFoot (T : Affine.Triangle ℝ P) (i : Fin 3) :
    Sbtw ℝ (T.points i) T.incenter (angleBisectorFoot T i) := by
  rw [angleBisectorFoot_apply]
  have hline := lineMap_cevianPoint_self T T.incenter_mem_interior i
  have hb := barycentricCoord_mem_Ioo_of_mem_interior T T.incenter_mem_interior i
  have hne : cevianPoint T T.incenter i ≠ T.points i := by
    intro heq
    have hface := cevianPoint_mem_affineSpan_faceOpposite T T.incenter_mem_interior i
    rw [heq] at hface
    exact T.points_notMem_affineSpan_faceOpposite i hface
  have hsbtw :
      Sbtw ℝ (cevianPoint T T.incenter i)
        (AffineMap.lineMap (cevianPoint T T.incenter i) (T.points i)
          (barycentricCoord T T.incenter i))
        (T.points i) :=
    sbtw_lineMap_iff.mpr ⟨hne, hb.1, hb.2⟩
  rw [hline] at hsbtw
  exact hsbtw.symm

/-- Geometric angle-bisection theorem: `angleBisectorFoot T i` bisects the interior angle at
vertex `T.points i`, i.e., `∠ (T.points j) (T.points i) (angleBisectorFoot T i) =
∠ (angleBisectorFoot T i) (T.points i) (T.points k)`. -/
theorem angle_angleBisectorFoot_eq (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ (T.points j) (T.points i) (angleBisectorFoot T i) =
      ∠ (angleBisectorFoot T i) (T.points i) (T.points k) := by
  rw [angleBisectorFoot_eq_lineMap T hij hjk hik]
  set b := sideLength T j
  set c := sideLength T k
  have hb : 0 < b := sideLength_pos T j
  have hc : 0 < c := sideLength_pos T k
  have hbc : 0 < b + c := add_pos hb hc
  set u := T.points j -ᵥ T.points i
  set v := T.points k -ᵥ T.points i
  have hu : ‖u‖ = c := by
    dsimp [u, c]
    rw [← dist_eq_norm_vsub, sideLength_eq_dist T hik.symm hij hjk.symm, dist_comm]
  have hv : ‖v‖ = b := by
    dsimp [v, b]
    rw [← dist_eq_norm_vsub, sideLength_eq_dist T hij.symm hik hjk, dist_comm]
  set x := c⁻¹ • u
  set y := b⁻¹ • v
  have hx_norm : ‖x‖ = 1 := by simp [x, norm_smul, hu, abs_of_pos hc, inv_mul_cancel₀ hc.ne']
  have hy_norm : ‖y‖ = 1 := by simp [y, norm_smul, hv, abs_of_pos hb, inv_mul_cancel₀ hb.ne']
  have hw : AffineMap.lineMap (T.points j) (T.points k) (c / (b + c)) -ᵥ T.points i =
      (b * c / (b + c)) • (x + y) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc]
    dsimp [x, y, u, v]
    have hcoef : (1 : ℝ) - c / (b + c) = b / (b + c) := by
      field_simp [hbc.ne']
      ring
    have h1 : (c / (b + c)) • (T.points k -ᵥ T.points j) + (T.points j -ᵥ T.points i) =
        (b / (b + c)) • (T.points j -ᵥ T.points i) +
          (c / (b + c)) • (T.points k -ᵥ T.points i) := by
      rw [← vsub_sub_vsub_cancel_right (T.points k) (T.points j) (T.points i), smul_sub]
      calc
        (c / (b + c)) • (T.points k -ᵥ T.points i) -
            (c / (b + c)) • (T.points j -ᵥ T.points i) + (T.points j -ᵥ T.points i)
          = ((1 : ℝ) - c / (b + c)) • (T.points j -ᵥ T.points i) +
              (c / (b + c)) • (T.points k -ᵥ T.points i) := by
              rw [sub_smul, one_smul]
              abel
        _ = (b / (b + c)) • (T.points j -ᵥ T.points i) +
              (c / (b + c)) • (T.points k -ᵥ T.points i) := by rw [hcoef]
    rw [h1, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hb.ne', hc.ne', hbc.ne']
    · congr 1; field_simp [hb.ne', hc.ne', hbc.ne']
  have hpos_scale : 0 < b * c / (b + c) := div_pos (mul_pos hb hc) hbc
  have hu_eq : u = c • x := by simp [x, smul_smul, mul_inv_cancel₀ hc.ne']
  have hv_eq : v = b • y := by simp [y, smul_smul, mul_inv_cancel₀ hb.ne']
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hw]
  change InnerProductGeometry.angle u ((b * c / (b + c)) • (x + y)) =
    InnerProductGeometry.angle ((b * c / (b + c)) • (x + y)) v
  rw [hu_eq, hv_eq,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hc,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hpos_scale,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hpos_scale,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hb,
    InnerProductGeometry.angle_comm (x + y) y]
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle]
  congr 1
  rw [hx_norm, hy_norm, one_mul, inner_add_right, real_inner_self_eq_norm_sq,
    inner_add_right, real_inner_self_eq_norm_sq, hx_norm, hy_norm, real_inner_comm x y, add_comm]

theorem angleBisectorFoot_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    angleBisectorFoot (T.reindex e) i = angleBisectorFoot T (e.symm i) := by
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hij' : e.symm i ≠ e.symm j := e.symm.injective.ne hij
  have hjk' : e.symm j ≠ e.symm k := e.symm.injective.ne hjk
  have hik' : e.symm i ≠ e.symm k := e.symm.injective.ne hik
  rw [angleBisectorFoot_eq_lineMap (T.reindex e) hij hjk hik,
    angleBisectorFoot_eq_lineMap T hij' hjk' hik']
  simp

theorem angleBisectorLength_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    angleBisectorLength (T.reindex e) i = angleBisectorLength T (e.symm i) := by
  have hfoot := angleBisectorFoot_reindex T e i
  rw [angleBisectorLength_apply, ← angleBisectorFoot_apply, hfoot]
  rfl

/-- Every internal angle bisector of a non-degenerate Euclidean triangle has strictly positive
length. -/
theorem angleBisectorLength_pos (T : Affine.Triangle ℝ P) (i : Fin 3) :
    0 < angleBisectorLength T i := by
  rw [angleBisectorLength_apply, dist_pos]
  exact (sbtw_point_incenter_angleBisectorFoot T i).left_ne_right

theorem angleBisectorLength_nonneg (T : Affine.Triangle ℝ P) (i : Fin 3) :
    0 ≤ angleBisectorLength T i :=
  (angleBisectorLength_pos T i).le

theorem angleBisectorLength_ne_zero (T : Affine.Triangle ℝ P) (i : Fin 3) :
    angleBisectorLength T i ≠ 0 :=
  (angleBisectorLength_pos T i).ne'

/-- Stewart's squared-length identity for the internal angle bisector from vertex `i`:
$l_i^2 = \frac{a_j a_k (a_i + a_j + a_k)(a_j + a_k - a_i)}{(a_j + a_k)^2}$. -/
theorem angleBisectorLength_sq (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    angleBisectorLength T i ^ 2 =
      sideLength T j * sideLength T k *
        (sideLength T i + sideLength T j + sideLength T k) *
        (sideLength T j + sideLength T k - sideLength T i) /
        (sideLength T j + sideLength T k) ^ 2 := by
  rw [angleBisectorLength_apply, ← angleBisectorFoot_apply,
    angleBisectorFoot_eq_lineMap T hij hjk hik]
  have hb := sideLength_pos T j
  have hc := sideLength_pos T k
  have hbc : 0 < sideLength T j + sideLength T k := add_pos hb hc
  have ht0 : 0 ≤ sideLength T k / (sideLength T j + sideLength T k) := div_nonneg hc.le hbc.le
  have ht1 : sideLength T k / (sideLength T j + sideLength T k) ≤ 1 :=
    (div_le_one hbc).mpr (by linarith)
  rw [dist_point_lineMap_opposite_sq T hij hjk hik ht0 ht1]
  field_simp [hbc.ne']
  ring

/-- Explicit formula for the length of the internal angle bisector from vertex `i`:
$l_i = \frac{\sqrt{a_j a_k (a_i + a_j + a_k)(a_j + a_k - a_i)}}{a_j + a_k}$. -/
theorem angleBisectorLength_eq_sqrt (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    angleBisectorLength T i =
      Real.sqrt (sideLength T j * sideLength T k *
        (sideLength T i + sideLength T j + sideLength T k) *
        (sideLength T j + sideLength T k - sideLength T i)) /
        (sideLength T j + sideLength T k) := by
  have hl : 0 ≤ angleBisectorLength T i := angleBisectorLength_nonneg T i
  have hbc : 0 < sideLength T j + sideLength T k :=
    add_pos (sideLength_pos T j) (sideLength_pos T k)
  have hsq := angleBisectorLength_sq T hij hjk hik
  have hprod : (angleBisectorLength T i * (sideLength T j + sideLength T k)) ^ 2 =
      sideLength T j * sideLength T k *
        (sideLength T i + sideLength T j + sideLength T k) *
        (sideLength T j + sideLength T k - sideLength T i) := by
    field_simp [hbc.ne'] at hsq
    linarith
  rw [← hprod, Real.sqrt_sq (mul_nonneg hl hbc.le), mul_div_cancel_right₀ _ hbc.ne']

end EuclideanTorsor

/-! ### Euclidean realization of positive side-length triples -/

/-- Any positive real numbers $a, b, c > 0$ satisfying the strict triangle inequalities
$a + b > c$, $b + c > a$, and $c + a > b$ occur as the side lengths $(a_0, a_1, a_2) = (a, b, c)$
of a non-degenerate triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_triangle_of_side_lengths {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      sideLength T 0 = a ∧ sideLength T 1 = b ∧ sideLength T 2 = c := by
  set x : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)
  have hheron : 0 < (a + b + c) * (b + c - a) * (a - b + c) * (a + b - c) := by
    have h1 : 0 < a + b + c := by linarith
    have h2 : 0 < b + c - a := by linarith
    have h3 : 0 < a - b + c := by linarith
    have h4 : 0 < a + b - c := by linarith
    positivity
  set y : ℝ := Real.sqrt ((a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)) / (2 * c)
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hheron) (by positivity)
  have hy_sq : y ^ 2 = ((a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)) / (2 * c) ^ 2 := by
    dsimp [y]
    rw [div_pow, Real.sq_sqrt hheron.le]
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[c, 0], !₂[x, y]]
  have hp_ind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
    intro g hg i
    have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨r, hr⟩
      fin_cases r
      · exact (hr rfl).elim
      · simp
      · simp
    change ∑ j ∈ (Finset.univ : Finset {j : Fin 3 // j ≠ 0}),
      g j • (p j -ᵥ p 0) = 0 at hg
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hc0 : g ⟨1, by decide⟩ * c + g ⟨2, by decide⟩ * x = 0 := by
      simpa [p, vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hc1 : g ⟨2, by decide⟩ * y = 0 := by
      simpa [p, vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp hc1).resolve_right hy_pos.ne'
    rw [hg2, zero_mul, add_zero] at hc0
    have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hc0).resolve_right hc.ne'
    rcases i with ⟨r, hr⟩
    fin_cases r
    · exact (hr rfl).elim
    · exact hg1
    · exact hg2
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨p, hp_ind⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [sideLength_zero]
    have hd_sq : dist (T.points 1) (T.points 2) ^ 2 = a ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [T, p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_sub, neg_sq]
      rw [hy_sq]
      dsimp [x]
      field_simp [hc.ne']
      ring
    exact (sq_eq_sq₀ dist_nonneg ha.le).mp hd_sq
  · rw [sideLength_one]
    have hd_sq : dist (T.points 0) (T.points 2) ^ 2 = b ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [T, p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_sub, neg_sq]
      rw [hy_sq]
      dsimp [x]
      field_simp [hc.ne']
      ring
    exact (sq_eq_sq₀ dist_nonneg hb.le).mp hd_sq
  · rw [sideLength_two]
    have hd_sq : dist (T.points 0) (T.points 1) ^ 2 = c ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [T, p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_sub, neg_sq, sub_zero]
      ring
    exact (sq_eq_sq₀ dist_nonneg hc.le).mp hd_sq

end Papers.arxiv_2602_15054
