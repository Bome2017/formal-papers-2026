module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.NumberTheory.Denumerant.Binner

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection Upper Bound, General GCD Reduction, and Quasi-Polynomial Bound Definitions

This module formalizes the geometric coordinate-projection upper bound via two-dimensional Pick's
theorem (including leastness of the `yz`-projection for `a ≤ b ≤ c` and the repaired sharpness
criterion `a = 1, b ∣ n, c ∣ n`), the general greatest common divisor reduction for ternary
denumerants, and the closed-form rational approximations `N`, `U`, `L`, and `U - L` from Section
`\label{subsec:bounds}` and Theorem `\label{thm:C}` of Aldrich, Gulbrandsen, and Keddy
(`arXiv:2610.20899`).

## Main declarations

- `Papers.arxiv_2610_20899.solutionTriangleSet`,
  `Papers.arxiv_2610_20899.projTriangleSet`,
  `Papers.arxiv_2610_20899.projTriangle_injOn`,
  `Papers.arxiv_2610_20899.projTriangle_mapsTo`,
  `Papers.arxiv_2610_20899.projTriangleSet_subset_latticeTriangle`,
  `Papers.arxiv_2610_20899.denumerant_le_proj_pick`,
  `Papers.arxiv_2610_20899.proj_pick_yz_le_xz`,
  `Papers.arxiv_2610_20899.proj_pick_yz_le_xy`,
  `Papers.arxiv_2610_20899.denumerant_eq_proj_pick_of_one_dvd`.
- `Papers.arxiv_2610_20899.gcd_div_gcd_three_eq_one`,
  `Papers.arxiv_2610_20899.denumerant_gcd_reduction`.
- `Papers.arxiv_2610_20899.denumerantBoundN`,
  `Papers.arxiv_2610_20899.denumerantUpperBound`,
  `Papers.arxiv_2610_20899.denumerantLowerBound`,
  `Papers.arxiv_2610_20899.denumerantBoundGap`,
  `Papers.arxiv_2610_20899.denumerantBoundGap_eq`.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), Section `\label{subsec:bounds}`
(`L689-731`) and Theorem `\label{thm:C}` (`L102-109`, `L716-731`).

## Formalization Notes

- In Section `\label{subsec:bounds}` (`L701`), equality for the projection upper bound is stated
  for `$a=0$, $b|n$, and $c|n$`. Since `a` is a standing positive coefficient (`n / a` in `L694`)
  and `a = 0` yields infinitely many nonnegative integer solutions when `b ∣ n` and `c ∣ n`, the
  sharp equality condition is `a = 1`, `b ∣ n`, `c ∣ n`
  (`Papers.arxiv_2610_20899.denumerant_eq_proj_pick_of_one_dvd`).
-/

public section

namespace Papers.arxiv_2610_20899

open Set AlgebraicGeometry EuclideanGeometry

/-! ### Section 1: Projection Upper Bound -/

/-- The triangle of nonnegative real points `(x, y, z)` satisfying `a * x + b * y + c * z = n`
in `EuclideanSpace ℝ (Fin 3)`. -/
def solutionTriangleSet (a b c n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (a : ℝ) * p 0 + (b : ℝ) * p 1 + (c : ℝ) * p 2 = n}

/-- Definitional unfolding of `solutionTriangleSet`. -/
theorem solutionTriangleSet_def (a b c n : ℕ) :
    solutionTriangleSet a b c n =
      {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (a : ℝ) * p 0 + (b : ℝ) * p 1 + (c : ℝ) * p 2 = n} := by
  rfl

/-- Membership characterization for `solutionTriangleSet`. -/
@[simp, grind =]
theorem mem_solutionTriangleSet_iff (a b c n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ solutionTriangleSet a b c n ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (a : ℝ) * p 0 + (b : ℝ) * p 1 + (c : ℝ) * p 2 = n := by
  rfl

/-- The two-dimensional `yz`-projection triangle `{(y, z) | 0 ≤ y ∧ 0 ≤ z ∧ b * y + c * z ≤ n}`
in `EuclideanSpace ℝ (Fin 2)`. -/
def projTriangleSet (b c n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ (b : ℝ) * q 0 + (c : ℝ) * q 1 ≤ n}

/-- Definitional unfolding of `projTriangleSet`. -/
theorem projTriangleSet_def (b c n : ℕ) :
    projTriangleSet b c n = {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ (b : ℝ) * q 0 + (c : ℝ) * q 1 ≤ n} := by
  rfl

/-- Membership characterization for `projTriangleSet`. -/
@[simp, grind =]
theorem mem_projTriangleSet_iff (b c n : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ projTriangleSet b c n ↔ 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ (b : ℝ) * q 0 + (c : ℝ) * q 1 ≤ n := by
  rfl

/-- For `0 < a`, the coordinate projection `p ↦ !₂[p 1, p 2]` is injective on
`solutionTriangleSet a b c n`. -/
theorem projTriangle_injOn {a b c n : ℕ} (ha : 0 < a) :
    Set.InjOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ !₂[p 1, p 2])
      (solutionTriangleSet a b c n) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  rw [mem_solutionTriangleSet_iff] at hp₁ hp₂
  have h1 : p₁ 1 = p₂ 1 := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hEq
  have h2 : p₁ 2 = p₂ 2 := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hEq
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hsum : (a : ℝ) * p₁ 0 + (b : ℝ) * p₁ 1 + (c : ℝ) * p₁ 2 =
      (a : ℝ) * p₂ 0 + (b : ℝ) * p₂ 1 + (c : ℝ) * p₂ 2 := hp₁.2.2.2.trans hp₂.2.2.2.symm
  rw [h1, h2] at hsum
  have h0 : p₁ 0 = p₂ 0 := mul_left_cancel₀ ha_ne (by linarith)
  ext i
  fin_cases i <;> assumption

/-- The coordinate projection `p ↦ !₂[p 1, p 2]` maps `solutionTriangleSet a b c n`
into `projTriangleSet b c n`. -/
theorem projTriangle_mapsTo (a b c n : ℕ) :
    Set.MapsTo (fun p : EuclideanSpace ℝ (Fin 3) ↦ !₂[p 1, p 2])
      (solutionTriangleSet a b c n) (projTriangleSet b c n) := by
  intro p hp
  rw [mem_solutionTriangleSet_iff] at hp
  rw [mem_projTriangleSet_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha0 : 0 ≤ (a : ℝ) * p 0 := mul_nonneg (Nat.cast_nonneg a) hp.1
  exact ⟨hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩

/-- For `0 < b` and `0 < c`, `projTriangleSet b c n` embeds into the lattice triangle with
vertices `(0, 0)`, `(⌈n / b⌉, 0)`, and `(0, ⌈n / c⌉)`. -/
theorem projTriangleSet_subset_latticeTriangle {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    projTriangleSet b c n ⊆
      Polygon.latticeTriangle ![0, 0] ![(Nat.ceil ((n : ℝ) / b) : ℤ), 0]
        ![0, (Nat.ceil ((n : ℝ) / c) : ℤ)] := by
  intro q hq
  rw [mem_projTriangleSet_iff] at hq
  rw [Polygon.latticeTriangle_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
    simp only [Nat.cast_zero] at hq
    have hq0 : q 0 = 0 := (mul_eq_zero.mp (by nlinarith [hq.1, hq.2.1, hq.2.2] :
      (b : ℝ) * q 0 = 0)).resolve_left hb_pos.ne'
    have hq1 : q 1 = 0 := (mul_eq_zero.mp (by nlinarith [hq.1, hq.2.1, hq.2.2] :
      (c : ℝ) * q 1 = 0)).resolve_left hc_pos.ne'
    have hq_eq : q = intToEuclidean 2 ![0, 0] := by ext i; fin_cases i <;> simp [hq0, hq1]
    rw [hq_eq]
    exact subset_convexHull ℝ _ (by simp)
  · set B : ℕ := Nat.ceil ((n : ℝ) / b)
    set C : ℕ := Nat.ceil ((n : ℝ) / c)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
    have hB_ge : (n : ℝ) / b ≤ B := Nat.le_ceil _
    have hC_ge : (n : ℝ) / c ≤ C := Nat.le_ceil _
    have hB_pos : (0 : ℝ) < B := lt_of_lt_of_le (div_pos hn_pos hb_pos) hB_ge
    have hC_pos : (0 : ℝ) < C := lt_of_lt_of_le (div_pos hn_pos hc_pos) hC_ge
    let α : ℝ := q 0 / B
    let β : ℝ := q 1 / C
    have hα_le : α ≤ (b : ℝ) * q 0 / n := by
      dsimp [α]; rw [div_le_div_iff₀ hB_pos hn_pos]
      have hnb : (n : ℝ) ≤ B * b := (div_le_iff₀ hb_pos).mp hB_ge
      nlinarith [hq.1]
    have hβ_le : β ≤ (c : ℝ) * q 1 / n := by
      dsimp [β]; rw [div_le_div_iff₀ hC_pos hn_pos]
      have hnc : (n : ℝ) ≤ C * c := (div_le_iff₀ hc_pos).mp hC_ge
      nlinarith [hq.2.1]
    have hαβ_le : α + β ≤ 1 := by
      calc α + β ≤ ((b : ℝ) * q 0 + (c : ℝ) * q 1) / n := by
            rw [add_div]; exact add_le_add hα_le hβ_le
        _ ≤ n / n := div_le_div_of_nonneg_right hq.2.2 hn_pos.le
        _ = 1 := div_self hn_pos.ne'
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![intToEuclidean 2 ![0, 0], intToEuclidean 2 ![(B : ℤ), 0], intToEuclidean 2 ![0, (C : ℤ)]]
    let w : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hcomb : Finset.univ.affineCombination ℝ v w = q := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext i; fin_cases i
      · simp [v, w, α]; field_simp [hB_pos.ne']
      · simp [v, w, β]; field_simp [hC_pos.ne']
    have hv_range : Set.range v = {intToEuclidean 2 ![0, 0], intToEuclidean 2 ![(B : ℤ), 0],
        intToEuclidean 2 ![0, (C : ℤ)]} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [v, ← hi], ?_⟩
      rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    rw [← hcomb, ← hv_range]
    exact affineCombination_mem_convexHull (fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;> [linarith; exact div_nonneg hq.1 hB_pos.le;
        exact div_nonneg hq.2.1 hC_pos.le]) hw_sum

private lemma isBounded_axesLatticeTriangle (B C : ℕ) :
    Bornology.IsBounded (Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)]) := by
  rw [Polygon.latticeTriangle_def]
  exact ((Set.toFinite _).isCompact_convexHull ℝ).isBounded

private lemma segment_axes_inter_x {B C : ℕ} (hC : 0 < C) :
    segment ℝ (intToEuclidean 2 ![0, 0]) (intToEuclidean 2 ![(B : ℤ), 0]) ∩
      segment ℝ (intToEuclidean 2 ![(B : ℤ), 0]) (intToEuclidean 2 ![0, (C : ℤ)]) =
      {intToEuclidean 2 ![(B : ℤ), 0]} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  rintro p ⟨⟨s₁, t₁, hs₁, ht₁, hst₁, hp₁⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, hp₂⟩⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hp₁
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hp₂
  have h02 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp₂
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast, mul_zero,
    add_zero] at h1 h2 h02
  have hC_ne : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have ht₂0 : t₂ = 0 := mul_right_cancel₀ hC_ne (by linarith)
  have hs₂1 : s₂ = 1 := by linarith
  ext i; fin_cases i <;> simp [← h02, hs₂1, h1.symm]

private lemma segment_axes_inter_o (B C : ℕ) :
    segment ℝ (intToEuclidean 2 ![0, 0]) (intToEuclidean 2 ![(B : ℤ), 0]) ∩
      segment ℝ (intToEuclidean 2 ![0, (C : ℤ)]) (intToEuclidean 2 ![0, 0]) =
      {intToEuclidean 2 ![0, 0]} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨left_mem_segment _ _ _, right_mem_segment _ _ _⟩)
  rintro p ⟨⟨s₁, t₁, hs₁, ht₁, hst₁, hp₁⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, hp₂⟩⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp₂
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hp₁
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, mul_zero, add_zero] at h0 h1
  ext i; fin_cases i <;> simp [← h0, ← h1]

private lemma segment_axes_inter_y {B C : ℕ} (hB : 0 < B) :
    segment ℝ (intToEuclidean 2 ![(B : ℤ), 0]) (intToEuclidean 2 ![0, (C : ℤ)]) ∩
      segment ℝ (intToEuclidean 2 ![0, (C : ℤ)]) (intToEuclidean 2 ![0, 0]) =
      {intToEuclidean 2 ![0, (C : ℤ)]} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  rintro p ⟨⟨s₁, t₁, hs₁, ht₁, hst₁, hp₁⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, hp₂⟩⟩
  have h01 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp₁
  have h02 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp₂
  have h11 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hp₁
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast, mul_zero,
    zero_add, add_zero] at h01 h02 h11
  have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hs₁0 : s₁ = 0 := mul_right_cancel₀ hB_ne (by linarith)
  have ht₁1 : t₁ = 1 := by linarith
  ext i; fin_cases i <;> simp [← h02, ← h11, ht₁1]

private lemma ncard_latticePoints_axesTriangle {B C : ℕ} (hB : 0 < B) (hC : 0 < C) :
    ((Polygon.latticePoints
        (Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)])).ncard : ℝ) =
      ((B * C : ℕ) : ℝ) / 2 + ((B : ℝ) + C + Nat.gcd B C) / 2 + 1 := by
  let v₀ := intToEuclidean 2 ![0, 0]
  let v₁ := intToEuclidean 2 ![(B : ℤ), 0]
  let v₂ := intToEuclidean 2 ![0, (C : ℤ)]
  have harea : 0 < stdPlaneOrientation.areaForm (v₁ - v₀) (v₂ - v₀) := by
    simp only [v₀, v₁, v₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, intToEuclidean_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast, sub_zero,
      mul_zero]
    positivity
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![v₀, v₁, v₂],
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp harea.ne'⟩
  have hconv : T.toPolygon.IsStrictlyPosConvex stdPlaneOrientation := by
    rw [T.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation, Polygon.signedArea_three]
    exact mul_pos (by positivity) harea
  have hhull : T.toPolygon.hull ℝ =
      Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)] := by
    rw [Polygon.hull_def, Polygon.latticeTriangle_def]
    congr 1; ext p; simp only [Polygon.mem_vertexSet_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, T, v₀, v₁, v₂], ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  let S₀₁ := segment ℝ v₀ v₁
  let S₁₂ := segment ℝ v₁ v₂
  let S₂₀ := segment ℝ v₂ v₀
  have hfr : frontier (Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)]) =
      S₀₁ ∪ S₁₂ ∪ S₂₀ := by
    rw [← hhull, hconv.frontier_hull_eq_boundary]
    ext p; rw [Polygon.mem_boundary_iff]; simp only [mem_union]; dsimp only [S₀₁, S₁₂, S₂₀]
    rw [segment_eq_image_lineMap, segment_eq_image_lineMap, segment_eq_image_lineMap]
    simp only [mem_image]
    refine ⟨fun ⟨i, t, ht, hp⟩ ↦ ?_, ?_⟩
    · fin_cases i
      · exact Or.inl (Or.inl ⟨t, ht, by simpa [Polygon.edgePath, T, v₀, v₁] using hp⟩)
      · exact Or.inl (Or.inr ⟨t, ht, by simpa [Polygon.edgePath, T, v₁, v₂] using hp⟩)
      · exact Or.inr ⟨t, ht, by simpa [Polygon.edgePath, T, v₂, v₀] using hp⟩
    · rintro ((⟨t, ht, hp⟩ | ⟨t, ht, hp⟩) | ⟨t, ht, hp⟩)
      · exact ⟨0, t, ht, by simpa [Polygon.edgePath, T, v₀, v₁] using hp⟩
      · exact ⟨1, t, ht, by simpa [Polygon.edgePath, T, v₁, v₂] using hp⟩
      · exact ⟨2, t, ht, by simpa [Polygon.edgePath, T, v₂, v₀] using hp⟩
  have hb01 : Bornology.IsBounded S₀₁ := by
    rw [show S₀₁ = convexHull ℝ {v₀, v₁} from (convexHull_pair v₀ v₁).symm]
    exact ((Set.toFinite _).isCompact_convexHull ℝ).isBounded
  have hb12 : Bornology.IsBounded S₁₂ := by
    rw [show S₁₂ = convexHull ℝ {v₁, v₂} from (convexHull_pair v₁ v₂).symm]
    exact ((Set.toFinite _).isCompact_convexHull ℝ).isBounded
  have hb20 : Bornology.IsBounded S₂₀ := by
    rw [show S₂₀ = convexHull ℝ {v₂, v₀} from (convexHull_pair v₂ v₀).symm]
    exact ((Set.toFinite _).isCompact_convexHull ℝ).isBounded
  have hu1 := Set.ncard_union_add_ncard_inter
    (Polygon.latticePoints S₀₁) (Polygon.latticePoints S₁₂)
    (Polygon.finite_latticePoints_of_isBounded hb01)
    (Polygon.finite_latticePoints_of_isBounded hb12)
  have hu2 := Set.ncard_union_add_ncard_inter
    (Polygon.latticePoints (S₀₁ ∪ S₁₂)) (Polygon.latticePoints S₂₀)
    (Polygon.finite_latticePoints_of_isBounded (hb01.union hb12))
    (Polygon.finite_latticePoints_of_isBounded hb20)
  rw [← Polygon.latticePoints_union, ← Polygon.latticePoints_inter,
    segment_axes_inter_x hC] at hu1
  rw [← Polygon.latticePoints_union, ← Polygon.latticePoints_inter, union_inter_distrib_right,
    segment_axes_inter_o B C, segment_axes_inter_y hB] at hu2
  have hlat_v1 : Polygon.latticePoints {intToEuclidean 2 ![(B : ℤ), 0]} = {![(B : ℤ), 0]} := by
    ext z; simp
  have hlat_v02 : Polygon.latticePoints
      ({intToEuclidean 2 ![0, 0]} ∪ {intToEuclidean 2 ![0, (C : ℤ)]}) =
      {![0, 0], ![0, (C : ℤ)]} := by
    ext z
    simp only [Polygon.mem_latticePoints, mem_union, mem_singleton_iff, mem_insert_iff,
      intToEuclidean_eq_iff]
  have hne02 : (![0, 0] : Fin 2 → ℤ) ≠ ![0, (C : ℤ)] := fun h ↦ by
    have h1 := congrFun h 1
    simp at h1
    omega
  rw [hlat_v1, Set.ncard_singleton] at hu1
  rw [hlat_v02, Set.ncard_pair hne02] at hu2
  have hs01 : (Polygon.latticePoints S₀₁).ncard = B + 1 := by
    simpa [S₀₁, v₀, v₁] using Polygon.ncard_latticePoints_segment ![0, 0] ![(B : ℤ), 0]
  have hs12 : (Polygon.latticePoints S₁₂).ncard = Nat.gcd B C + 1 := by
    have h := Polygon.ncard_latticePoints_segment ![(B : ℤ), 0] ![0, (C : ℤ)]
    have hgcd : Int.gcd (0 - (B : ℤ)) ((C : ℤ) - 0) = Nat.gcd B C := by simp [Int.gcd_def]
    simpa [S₁₂, v₁, v₂, hgcd] using h
  have hs20 : (Polygon.latticePoints S₂₀).ncard = C + 1 := by
    have h := Polygon.ncard_latticePoints_segment ![0, (C : ℤ)] ![0, 0]
    have hgcd : Int.gcd (0 - 0 : ℤ) (0 - (C : ℤ)) = C := by simp [Int.gcd_def]
    simpa [S₂₀, v₂, v₀, hgcd] using h
  have hfr_card : (Polygon.latticePoints
      (frontier (Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)]))).ncard =
      B + C + Nat.gcd B C := by
    rw [hfr]; omega
  have hdet : Polygon.intDet2 (![(B : ℤ), 0] - ![0, 0]) (![0, (C : ℤ)] - ![0, 0]) =
      (B : ℤ) * C := by simp [Polygon.intDet2_def]
  have hpick := Polygon.pick_latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)] (by
    rw [hdet]; exact mul_ne_zero (by exact_mod_cast hB.ne') (by exact_mod_cast hC.ne'))
  rw [hdet, ← Nat.cast_mul, Int.natAbs_natCast, hfr_card] at hpick
  have hpick_r := congrArg (Int.cast : ℤ → ℝ) hpick
  push_cast at hpick_r; rw [Nat.cast_mul]; linarith

private lemma denumerant_le_ncard_axesTriangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) :
    Nat.denumerant ![a, b, c] n ≤
      (Polygon.latticePoints
        (Polygon.latticeTriangle ![0, 0] ![(Nat.ceil ((n : ℝ) / b) : ℤ), 0]
          ![0, (Nat.ceil ((n : ℝ) / c) : ℤ)])).ncard := by
  set B : ℕ := Nat.ceil ((n : ℝ) / b)
  set C : ℕ := Nat.ceil ((n : ℝ) / c)
  let T := Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)]
  have hfinT : Finite (Polygon.latticePoints T) :=
    (Polygon.finite_latticePoints_of_isBounded (isBounded_axesLatticeTriangle B C)).to_subtype
  let f : {x : Fin 3 → ℕ // a * x 0 + b * x 1 + c * x 2 = n} → Fin 2 → ℤ :=
    fun x ↦ ![(x.1 1 : ℤ), (x.1 2 : ℤ)]
  have hf_maps : ∀ x, f x ∈ Polygon.latticePoints T := fun x ↦ by
    have hp_sol : intToEuclidean 3 (fun i ↦ (x.1 i : ℤ)) ∈ solutionTriangleSet a b c n := by
      rw [mem_solutionTriangleSet_iff]
      refine ⟨by simp, by simp, by simp, ?_⟩
      have hx_r : (a : ℝ) * (x.1 0 : ℝ) + (b : ℝ) * (x.1 1 : ℝ) + (c : ℝ) * (x.1 2 : ℝ) = n := by
        exact_mod_cast x.2
      simpa [intToEuclidean_apply] using hx_r
    have hproj := projTriangleSet_subset_latticeTriangle hb hc n
      (projTriangle_mapsTo a b c n hp_sol)
    rw [Polygon.mem_latticePoints]
    have hpt : intToEuclidean 2 (f x) =
        !₂[(intToEuclidean 3 (fun i ↦ (x.1 i : ℤ))) 1,
          (intToEuclidean 3 (fun i ↦ (x.1 i : ℤ))) 2] := by
      ext i; fin_cases i <;> simp [f]
    rwa [hpt]
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦ by
    have h1 : x₁.1 1 = x₂.1 1 := by
      have h := congrFun hEq 0; dsimp [f] at h; exact_mod_cast h
    have h2 : x₁.1 2 = x₂.1 2 := by
      have h := congrFun hEq 1; dsimp [f] at h; exact_mod_cast h
    have hx₁ := x₁.2
    have hx₂ := x₂.2
    rw [← h1, ← h2] at hx₂
    have h0 : x₁.1 0 = x₂.1 0 := Nat.eq_of_mul_eq_mul_left ha (by omega)
    exact Subtype.ext (funext fun i ↦ by fin_cases i <;> assumption)
  have hle := Nat.card_le_card_of_injective (fun x ↦ (⟨f x, hf_maps x⟩ : Polygon.latticePoints T))
    (fun x₁ x₂ hEq ↦ hf_inj (congrArg Subtype.val hEq))
  have hden : Nat.denumerant ![a, b, c] n =
      Nat.card {x : Fin 3 → ℕ // a * x 0 + b * x 1 + c * x 2 = n} := by
    rw [Nat.denumerant_fin_three_eq_ncard, Set.ncard_ofPred]
  rwa [← hden, Nat.card_coe_set_eq] at hle

/-- **Projection Upper Bound**: for all `0 < a, b, c` and `n : ℕ`, the ternary denumerant
`Nat.denumerant ![a, b, c] n` is bounded above by Pick's count for the enclosing lattice triangle
of the `yz`-projection. -/
theorem denumerant_le_proj_pick {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    (Nat.denumerant ![a, b, c] n : ℝ) ≤
      ((Nat.ceil ((n : ℝ) / b) * Nat.ceil ((n : ℝ) / c) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((n : ℝ) / b) : ℝ) + Nat.ceil ((n : ℝ) / c) +
          Nat.gcd (Nat.ceil ((n : ℝ) / b)) (Nat.ceil ((n : ℝ) / c))) / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := Nat.denumerant_zero (a := ![a, b, c]) (fun i ↦ by fin_cases i <;> assumption)
    simp [h0]
  · set B : ℕ := Nat.ceil ((n : ℝ) / b)
    set C : ℕ := Nat.ceil ((n : ℝ) / c)
    have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
    have hC : 0 < C := Nat.ceil_pos.mpr (by positivity)
    have hle : (Nat.denumerant ![a, b, c] n : ℝ) ≤
        ((Polygon.latticePoints
          (Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)])).ncard : ℝ) := by
      exact_mod_cast denumerant_le_ncard_axesTriangle ha hb hc n
    exact hle.trans_eq (ncard_latticePoints_axesTriangle hB hC)

private lemma proj_pick_mono_left {x₁ x₂ y : ℕ} (hx : x₁ ≤ x₂) :
    ((x₁ * y : ℕ) : ℝ) / 2 + ((x₁ : ℝ) + y + Nat.gcd x₁ y) / 2 + 1 ≤
      ((x₂ * y : ℕ) : ℝ) / 2 + ((x₂ : ℝ) + y + Nat.gcd x₂ y) / 2 + 1 := by
  have hnat : x₁ * y + x₁ + y + x₁.gcd y ≤ x₂ * y + x₂ + y + x₂.gcd y := by
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [mul_zero, add_zero, Nat.gcd_zero_right]; omega
    · rcases eq_or_lt_of_le hx with rfl | hlt
      · exact le_rfl
      · have hgcd : x₁.gcd y ≤ y := Nat.gcd_le_right x₁ hy
        have hmul : (x₁ + 1) * y ≤ x₂ * y := Nat.mul_le_mul_right y hlt
        nlinarith
  have hcast : ((x₁ * y + x₁ + y + x₁.gcd y : ℕ) : ℝ) ≤
      ((x₂ * y + x₂ + y + x₂.gcd y : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast ⊢; linarith

/-- When `0 < a ≤ b ≤ c`, the `yz`-projection bound is less than or equal to the
`xz`-projection bound. -/
theorem proj_pick_yz_le_xz {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ((Nat.ceil ((n : ℝ) / b) * Nat.ceil ((n : ℝ) / c) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((n : ℝ) / b) : ℝ) + Nat.ceil ((n : ℝ) / c) +
          Nat.gcd (Nat.ceil ((n : ℝ) / b)) (Nat.ceil ((n : ℝ) / c))) / 2 + 1 ≤
      ((Nat.ceil ((n : ℝ) / a) * Nat.ceil ((n : ℝ) / c) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((n : ℝ) / a) : ℝ) + Nat.ceil ((n : ℝ) / c) +
          Nat.gcd (Nat.ceil ((n : ℝ) / a)) (Nat.ceil ((n : ℝ) / c))) / 2 + 1 :=
  proj_pick_mono_left (Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
    (by exact_mod_cast ha) (by exact_mod_cast hab)))

/-- When `0 < a ≤ b ≤ c`, the `yz`-projection bound is less than or equal to the
`xy`-projection bound. -/
theorem proj_pick_yz_le_xy {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    ((Nat.ceil ((n : ℝ) / b) * Nat.ceil ((n : ℝ) / c) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((n : ℝ) / b) : ℝ) + Nat.ceil ((n : ℝ) / c) +
          Nat.gcd (Nat.ceil ((n : ℝ) / b)) (Nat.ceil ((n : ℝ) / c))) / 2 + 1 ≤
      ((Nat.ceil ((n : ℝ) / a) * Nat.ceil ((n : ℝ) / b) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((n : ℝ) / a) : ℝ) + Nat.ceil ((n : ℝ) / b) +
          Nat.gcd (Nat.ceil ((n : ℝ) / a)) (Nat.ceil ((n : ℝ) / b))) / 2 + 1 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hdiv1 : (n : ℝ) / c ≤ (n : ℝ) / b :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by exact_mod_cast hb) (by exact_mod_cast hbc)
  have hdiv2 : (n : ℝ) / b ≤ (n : ℝ) / a :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by exact_mod_cast ha) (by exact_mod_cast hab)
  have h1 := proj_pick_mono_left (y := Nat.ceil ((n : ℝ) / b)) (Nat.ceil_mono hdiv1)
  have h2 := proj_pick_mono_left (y := Nat.ceil ((n : ℝ) / b)) (Nat.ceil_mono hdiv2)
  rw [mul_comm (Nat.ceil ((n : ℝ) / c)), add_comm (Nat.ceil ((n : ℝ) / c) : ℝ),
    Nat.gcd_comm (Nat.ceil ((n : ℝ) / c))] at h1
  exact h1.trans h2

/-- **Sharpness of the projection upper bound**: equality holds in `denumerant_le_proj_pick`
whenever `a = 1`, `b ∣ n`, and `c ∣ n` (repairing the source typo `a = 0`). -/
theorem denumerant_eq_proj_pick_of_one_dvd {b c : ℕ} (hb : 0 < b) (hc : 0 < c) {n : ℕ}
    (hbn : b ∣ n) (hcn : c ∣ n) :
    (Nat.denumerant ![1, b, c] n : ℝ) =
      ((Nat.ceil ((n : ℝ) / b) * Nat.ceil ((n : ℝ) / c) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((n : ℝ) / b) : ℝ) + Nat.ceil ((n : ℝ) / c) +
          Nat.gcd (Nat.ceil ((n : ℝ) / b)) (Nat.ceil ((n : ℝ) / c))) / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := Nat.denumerant_zero (a := ![1, b, c]) (fun i ↦ by
      fin_cases i <;> [exact Nat.one_pos; exact hb; exact hc])
    simp [h0]
  · set B : ℕ := Nat.ceil ((n : ℝ) / b)
    set C : ℕ := Nat.ceil ((n : ℝ) / c)
    have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
    have hC : 0 < C := Nat.ceil_pos.mpr (by positivity)
    obtain ⟨kb, hkb⟩ := hbn
    obtain ⟨kc, hkc⟩ := hcn
    have hB_eq : B = kb := by
      have hdiv : (n : ℝ) / b = (kb : ℝ) := by
        rw [hkb, Nat.cast_mul]; field_simp [(by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0)]
      simp [B, hdiv]
    have hC_eq : C = kc := by
      have hdiv : (n : ℝ) / c = (kc : ℝ) := by
        rw [hkc, Nat.cast_mul]; field_simp [(by exact_mod_cast hc.ne' : (c : ℝ) ≠ 0)]
      simp [C, hdiv]
    let T := Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)]
    have hT_sub : T ⊆ projTriangleSet b c n := by
      rw [show T = Polygon.latticeTriangle ![0, 0] ![(B : ℤ), 0] ![0, (C : ℤ)] from rfl,
        Polygon.latticeTriangle_def]
      refine convexHull_min ?_ ?_
      · rintro p (rfl | rfl | rfl)
        · rw [mem_projTriangleSet_iff]; simp
        · rw [mem_projTriangleSet_iff]
          simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_natCast, Int.cast_zero, mul_zero, add_zero]
          refine ⟨by positivity, le_rfl, ?_⟩
          exact_mod_cast (show b * B ≤ n by rw [hB_eq, hkb])
        · rw [mem_projTriangleSet_iff]
          simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_zero, Int.cast_natCast, mul_zero, zero_add]
          refine ⟨le_rfl, by positivity, ?_⟩
          exact_mod_cast (show c * C ≤ n by rw [hC_eq, hkc])
      · rw [projTriangleSet_def]
        intro x hx y hy s t hs ht _
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩
    let g : Polygon.latticePoints T → {x : Fin 3 → ℕ // ∑ i, (![1, b, c] i : ℤ) * (x i : ℤ) = n} :=
      fun z ↦ ⟨![n - b * (z.1 0).toNat - c * (z.1 1).toNat, (z.1 0).toNat, (z.1 1).toNat], by
        have hz : intToEuclidean 2 z.1 ∈ projTriangleSet b c n :=
          hT_sub (Polygon.mem_latticePoints.mp z.2)
        rw [mem_projTriangleSet_iff] at hz
        simp only [intToEuclidean_apply] at hz
        have hz0 : 0 ≤ z.1 0 := by exact_mod_cast hz.1
        have hz1 : 0 ≤ z.1 1 := by exact_mod_cast hz.2.1
        have hle_z : (b : ℤ) * z.1 0 + (c : ℤ) * z.1 1 ≤ n := by exact_mod_cast hz.2.2
        have h0z : ((z.1 0).toNat : ℤ) = z.1 0 := Int.toNat_of_nonneg hz0
        have h1z : ((z.1 1).toNat : ℤ) = z.1 1 := Int.toNat_of_nonneg hz1
        have hle_n : b * (z.1 0).toNat + c * (z.1 1).toNat ≤ n :=
          Int.ofNat_le.mp (by push_cast; rw [h0z, h1z]; exact hle_z)
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_one, one_mul]
        omega⟩
    have hg_inj : Function.Injective g := fun z₁ z₂ hEq ↦ by
      have hz₁ := (mem_projTriangleSet_iff b c n _).mp
        (hT_sub (Polygon.mem_latticePoints.mp z₁.2))
      have hz₂ := (mem_projTriangleSet_iff b c n _).mp
        (hT_sub (Polygon.mem_latticePoints.mp z₂.2))
      simp only [intToEuclidean_apply] at hz₁ hz₂
      have h0z : z₁.1 0 = z₂.1 0 := by
        have h0 : (z₁.1 0).toNat = (z₂.1 0).toNat := by
          simpa [g] using congrFun (congrArg Subtype.val hEq) 1
        have h0' := congrArg (Nat.cast : ℕ → ℤ) h0
        rwa [Int.toNat_of_nonneg (by exact_mod_cast hz₁.1),
          Int.toNat_of_nonneg (by exact_mod_cast hz₂.1)] at h0'
      have h1z : z₁.1 1 = z₂.1 1 := by
        have h1 : (z₁.1 1).toNat = (z₂.1 1).toNat := by
          simpa [g] using congrFun (congrArg Subtype.val hEq) 2
        have h1' := congrArg (Nat.cast : ℕ → ℤ) h1
        rwa [Int.toNat_of_nonneg (by exact_mod_cast hz₁.2.1),
          Int.toNat_of_nonneg (by exact_mod_cast hz₂.2.1)] at h1'
      exact Subtype.ext (funext fun i ↦ by fin_cases i <;> assumption)
    have hcard_ge : (Polygon.latticePoints T).ncard ≤ Nat.denumerant ![1, b, c] n := by
      have hfinS : Finite {x : Fin 3 → ℕ // ∑ i, (![1, b, c] i : ℤ) * (x i : ℤ) = n} := by
        have hf := (Nat.finite_coinRepSet (a := ![1, b, c]) (fun i ↦ by
          fin_cases i <;> [exact Nat.one_pos; exact hb; exact hc]) n).to_subtype
        rwa [Nat.coinRepSet_def] at hf
      have hle := Nat.card_le_card_of_injective g hg_inj
      rwa [← Nat.denumerant_eq_natCard, Nat.card_coe_set_eq] at hle
    have hcard_eq : Nat.denumerant ![1, b, c] n = (Polygon.latticePoints T).ncard :=
      le_antisymm (denumerant_le_ncard_axesTriangle Nat.one_pos hb hc n) hcard_ge
    rw [hcard_eq]
    exact ncard_latticePoints_axesTriangle hB hC

/-! ### Section 2: General GCD Reduction -/

/-- Dividing positive weights `a, b, c` by `d = Nat.gcd a (Nat.gcd b c)` yields positive weights
with overall greatest common divisor `1`. -/
theorem gcd_div_gcd_three_eq_one {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let d := Nat.gcd a (Nat.gcd b c)
    0 < a / d ∧ 0 < b / d ∧ 0 < c / d ∧ Nat.gcd (Nat.gcd (a / d) (b / d)) (c / d) = 1 := by
  dsimp only
  set d := Nat.gcd a (Nat.gcd b c)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hdb : d ∣ b := (Nat.gcd_dvd_right a (b.gcd c)).trans (Nat.gcd_dvd_left b c)
  have hdc : d ∣ c := (Nat.gcd_dvd_right a (b.gcd c)).trans (Nat.gcd_dvd_right b c)
  refine ⟨Nat.div_pos (Nat.le_of_dvd ha hda) hd_pos,
    Nat.div_pos (Nat.le_of_dvd hb hdb) hd_pos,
    Nat.div_pos (Nat.le_of_dvd hc hdc) hd_pos, ?_⟩
  set g := Nat.gcd (Nat.gcd (a / d) (b / d)) (c / d)
  have hdg_a : d * g ∣ a := by
    rw [← Nat.mul_div_cancel' hda]
    exact Nat.mul_dvd_mul_left d ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hdg_b : d * g ∣ b := by
    rw [← Nat.mul_div_cancel' hdb]
    exact Nat.mul_dvd_mul_left d ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hdg_c : d * g ∣ c := by
    rw [← Nat.mul_div_cancel' hdc]
    exact Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _)
  obtain ⟨k, hk⟩ := Nat.dvd_gcd hdg_a (Nat.dvd_gcd hdg_b hdg_c)
  exact Nat.dvd_one.mp ⟨k, (Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)).symm⟩

/-- **General GCD reduction**: for `a, b, c, n : ℕ` and `d = Nat.gcd a (Nat.gcd b c)`,
`Nat.denumerant ![a, b, c] n` vanishes when `¬ d ∣ n` and equals
`Nat.denumerant ![a / d, b / d, c / d] (n / d)` when `d ∣ n`. -/
theorem denumerant_gcd_reduction (a b c n : ℕ) :
    let d := Nat.gcd a (Nat.gcd b c)
    Nat.denumerant ![a, b, c] n =
      if d ∣ n then Nat.denumerant ![a / d, b / d, c / d] (n / d) else 0 := by
  dsimp only
  set d := Nat.gcd a (Nat.gcd b c)
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hdb : d ∣ b := (Nat.gcd_dvd_right a (b.gcd c)).trans (Nat.gcd_dvd_left b c)
  have hdc : d ∣ c := (Nat.gcd_dvd_right a (b.gcd c)).trans (Nat.gcd_dvd_right b c)
  split_ifs with hdn
  · rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have ha0 : a = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ hda)
      have hb0 : b = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ hdb)
      have hc0 : c = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ hdc)
      have hn0 : n = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ hdn)
      subst ha0; subst hb0; subst hc0; subst hn0; simp
    · rw [← Int.natCast_ediv, Nat.denumerant_fin_three_eq_ncard,
        Nat.denumerant_fin_three_eq_ncard]
      congr 1; ext x; simp only [Set.mem_ofPred_eq]
      have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hda
      have hb_eq : d * (b / d) = b := Nat.mul_div_cancel' hdb
      have hc_eq : d * (c / d) = c := Nat.mul_div_cancel' hdc
      have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
      constructor
      · intro h
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        calc d * (a / d * x 0 + b / d * x 1 + c / d * x 2)
            = (d * (a / d)) * x 0 + (d * (b / d)) * x 1 + (d * (c / d)) * x 2 := by ring
          _ = a * x 0 + b * x 1 + c * x 2 := by rw [ha_eq, hb_eq, hc_eq]
          _ = n := h
          _ = d * (n / d) := hn_eq.symm
      · intro h
        calc a * x 0 + b * x 1 + c * x 2
            = (d * (a / d)) * x 0 + (d * (b / d)) * x 1 + (d * (c / d)) * x 2 := by
                rw [ha_eq, hb_eq, hc_eq]
          _ = d * (a / d * x 0 + b / d * x 1 + c / d * x 2) := by ring
          _ = d * (n / d) := by rw [h]
          _ = n := hn_eq
  · rw [Nat.denumerant_fin_three_eq_ncard]
    have hempty : {x : Fin 3 → ℕ | a * x 0 + b * x 1 + c * x 2 = n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦
        hdn (hx ▸ dvd_add (dvd_add (hda.mul_right _) (hdb.mul_right _)) (hdc.mul_right _))
    rw [hempty, Set.ncard_empty]

/-! ### Section 3: Closed-Form Quasi-Polynomial Bound Definitions -/

/-- The leading quadratic approximation `N_{\{a,b,c\}}(n)` in `ℚ`. -/
def denumerantBoundN (a b c n : ℕ) : ℚ :=
  ((n / c + 1 : ℕ) : ℚ) * (((n : ℚ) + ((n % c : ℕ) : ℚ)) / (2 * (a : ℚ) * (b : ℚ)) + 1)

/-- Definitional unfolding of `denumerantBoundN`. -/
theorem denumerantBoundN_def (a b c n : ℕ) :
    denumerantBoundN a b c n =
      ((n / c + 1 : ℕ) : ℚ) * (((n : ℚ) + ((n % c : ℕ) : ℚ)) / (2 * (a : ℚ) * (b : ℚ)) + 1) := by
  rfl

/-- Evaluation of `denumerantBoundN` at `n = 0`. -/
@[simp, grind =]
theorem denumerantBoundN_zero (a b c : ℕ) : denumerantBoundN a b c 0 = 1 := by
  simp [denumerantBoundN_def]

/-- The closed-form quasi-polynomial upper bound `U_{\{a,b,c\}}(n)` in `ℚ`. -/
def denumerantUpperBound (a b c n : ℕ) : ℚ :=
  denumerantBoundN a b c n -
    (((a : ℚ) - 1) / 2 * ((n / (a * c) : ℕ) : ℚ) +
      (((n / c % a : ℕ) : ℚ) * (((n / c % a : ℕ) : ℚ) + 1)) / (2 * (a : ℚ))) -
    (((b : ℚ) - 1) / 2 * ((n / (b * c) : ℕ) : ℚ) +
      (((n / c % b : ℕ) : ℚ) * (((n / c % b : ℕ) : ℚ) + 1)) / (2 * (b : ℚ)))

/-- Definitional unfolding of `denumerantUpperBound`. -/
theorem denumerantUpperBound_def (a b c n : ℕ) :
    denumerantUpperBound a b c n =
      denumerantBoundN a b c n -
        (((a : ℚ) - 1) / 2 * ((n / (a * c) : ℕ) : ℚ) +
          (((n / c % a : ℕ) : ℚ) * (((n / c % a : ℕ) : ℚ) + 1)) / (2 * (a : ℚ))) -
        (((b : ℚ) - 1) / 2 * ((n / (b * c) : ℕ) : ℚ) +
          (((n / c % b : ℕ) : ℚ) * (((n / c % b : ℕ) : ℚ) + 1)) / (2 * (b : ℚ))) := by
  rfl

/-- Evaluation of `denumerantUpperBound` at `n = 0`. -/
@[simp, grind =]
theorem denumerantUpperBound_zero (a b c : ℕ) : denumerantUpperBound a b c 0 = 1 := by
  simp [denumerantUpperBound_def]

/-- When `a = 1` and `b = 1`, `denumerantUpperBound` simplifies to `denumerantBoundN`. -/
@[simp, grind =]
theorem denumerantUpperBound_one_one (c n : ℕ) :
    denumerantUpperBound 1 1 c n = denumerantBoundN 1 1 c n := by
  simp [denumerantUpperBound_def, Nat.mod_one]

/-- The closed-form quasi-polynomial lower bound `L_{\{a,b,c\}}(n)` in `ℚ`. -/
def denumerantLowerBound (a b c n : ℕ) : ℚ :=
  denumerantBoundN a b c n -
    (((a : ℚ) - 1) / 2 * ((n / (a * c) : ℕ) : ℚ) +
      ((((n / c % a : ℕ) : ℚ) + 1) * (2 * (a : ℚ) - ((n / c % a : ℕ) : ℚ) - 2)) /
        (2 * (a : ℚ))) -
    (((b : ℚ) - 1) / 2 * ((n / (b * c) : ℕ) : ℚ) +
      ((((n / c % b : ℕ) : ℚ) + 1) * (2 * (b : ℚ) - ((n / c % b : ℕ) : ℚ) - 2)) /
        (2 * (b : ℚ)))

/-- Definitional unfolding of `denumerantLowerBound`. -/
theorem denumerantLowerBound_def (a b c n : ℕ) :
    denumerantLowerBound a b c n =
      denumerantBoundN a b c n -
        (((a : ℚ) - 1) / 2 * ((n / (a * c) : ℕ) : ℚ) +
          ((((n / c % a : ℕ) : ℚ) + 1) * (2 * (a : ℚ) - ((n / c % a : ℕ) : ℚ) - 2)) /
            (2 * (a : ℚ))) -
        (((b : ℚ) - 1) / 2 * ((n / (b * c) : ℕ) : ℚ) +
          ((((n / c % b : ℕ) : ℚ) + 1) * (2 * (b : ℚ) - ((n / c % b : ℕ) : ℚ) - 2)) /
            (2 * (b : ℚ))) := by
  rfl

/-- When `a = 1` and `b = 1`, `denumerantLowerBound` simplifies to `denumerantBoundN`. -/
@[simp, grind =]
theorem denumerantLowerBound_one_one (c n : ℕ) :
    denumerantLowerBound 1 1 c n = denumerantBoundN 1 1 c n := by
  simp [denumerantLowerBound_def, Nat.mod_one]

/-- The gap `U_{\{a,b,c\}}(n) - L_{\{a,b,c\}}(n)` between the upper and lower bounds in `ℚ`. -/
def denumerantBoundGap (a b c n : ℕ) : ℚ :=
  denumerantUpperBound a b c n - denumerantLowerBound a b c n

/-- Definitional unfolding of `denumerantBoundGap`. -/
theorem denumerantBoundGap_def (a b c n : ℕ) :
    denumerantBoundGap a b c n = denumerantUpperBound a b c n - denumerantLowerBound a b c n := by
  rfl

/-- When `a = 1` and `b = 1`, the bound gap vanishes identically. -/
@[simp, grind =]
theorem denumerantBoundGap_one_one (c n : ℕ) : denumerantBoundGap 1 1 c n = 0 := by
  simp [denumerantBoundGap_def]

/-- Exact algebraic formula for `denumerantBoundGap` when `0 < a` and `0 < b`. -/
theorem denumerantBoundGap_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c n : ℕ) :
    denumerantBoundGap a b c n =
      (((n / c % a : ℕ) : ℚ) + 1) * ((a : ℚ) - ((n / c % a : ℕ) : ℚ) - 1) / (a : ℚ) +
        (((n / c % b : ℕ) : ℚ) + 1) * ((b : ℚ) - ((n / c % b : ℕ) : ℚ) - 1) / (b : ℚ) := by
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [denumerantBoundGap_def, denumerantUpperBound_def, denumerantLowerBound_def]
  field_simp [ha_ne, hb_ne]
  ring

end Papers.arxiv_2610_20899

end
