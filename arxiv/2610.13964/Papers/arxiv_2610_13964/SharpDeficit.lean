module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2610_13964.Constants

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Sharp Edge-Deficit Estimate and Tetrahedron Volume Lower Bound (`arXiv:2610.13964`)

Formalization of Section 3 (`\eqref{eq:Didentity}`, the barycenter offset bound, Lemma
`lem:sharpD`, `\eqref{eq:sharpD}`, and its equality witness) and Section 4 Lemma `lem:tet` of
*A 0.41275 lower bound for the three-dimensional Blaschke--Lebesgue problem* by Yunjiang Jiang
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`).

## Main declarations

- **Deficits and barycenter offset**: `Papers.«arxiv-2610.13964».edgeDeficit`,
  `Papers.«arxiv-2610.13964».totalDeficit`, `Papers.«arxiv-2610.13964».barycenterOffset`,
  `Papers.«arxiv-2610.13964».edgeDeficit_self`, `Papers.«arxiv-2610.13964».edgeDeficit_comm`,
  `Papers.«arxiv-2610.13964».edgeDeficit_nonneg_of_norm_le_one`,
  `Papers.«arxiv-2610.13964».totalDeficit_nonneg`.
- **Sphere-deficit identity and balanced bounds**: `Papers.«arxiv-2610.13964».totalDeficit_eq`,
  `Papers.«arxiv-2610.13964».norm_barycenterOffset_le`,
  `Papers.«arxiv-2610.13964».totalDeficit_le_of_balanced`,
  `Papers.«arxiv-2610.13964».totalDeficit_lt_one_of_radius_ge_point_six`.
- **Sharp deficit comparison and witness**: `Papers.«arxiv-2610.13964».norm_barycenterOffset_sq_le`,
  `Papers.«arxiv-2610.13964».totalDeficit_le_sharp`,
  `Papers.«arxiv-2610.13964».totalDeficit_le_DZero`,
  `Papers.«arxiv-2610.13964».exists_eq_norm_barycenterOffset_sq`.
- **Tetrahedron volume lower bound**:
  `Papers.«arxiv-2610.13964».tetrahedron_simplex_volume_ge_of_lt_one`,
  `Papers.«arxiv-2610.13964».tetrahedron_simplex_volume_ge`,
  `Papers.«arxiv-2610.13964».tetrahedron_volume_ge`.

## Source correspondence

- Section 3 (lines 204–215): `edgeDeficit`, `totalDeficit`, `barycenterOffset`, `totalDeficit_eq`
  (`\eqref{eq:Didentity}`), `norm_barycenterOffset_le`, `totalDeficit_le_of_balanced`,
  `totalDeficit_lt_one_of_radius_ge_point_six`.
- Section 3 (lines 216–243): `norm_barycenterOffset_sq_le` (`lem:sharpD`),
  `totalDeficit_le_sharp` (`\eqref{eq:sharpD}`), `totalDeficit_le_DZero`,
  `exists_eq_norm_barycenterOffset_sq` (equality witness for `lem:sharpD`).
- Section 4 (lines 248–260): `tetrahedron_simplex_volume_ge_of_lt_one`,
  `tetrahedron_simplex_volume_ge`, `tetrahedron_volume_ge` (`lem:tet`).

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open scoped RealInnerProductSpace

/-! ### 1. Edge Deficits, Total Deficit, and Barycenter Offset -/

/-- Squared-edge deficit `1 - ‖x i - x j‖ ^ 2` between vertices `i` and `j`. -/
noncomputable def edgeDeficit (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) : ℝ :=
  1 - ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `edgeDeficit`. -/
theorem edgeDeficit_def (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) :
    edgeDeficit x i j = 1 - ‖x i - x j‖ ^ 2 := rfl

/-- Diagonal edge deficit equals `1`. -/
@[simp, grind =]
theorem edgeDeficit_self (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    edgeDeficit x i i = 1 := by
  simp [edgeDeficit_def]

/-- Symmetry of `edgeDeficit`. -/
theorem edgeDeficit_comm (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) :
    edgeDeficit x i j = edgeDeficit x j i := by
  simp [edgeDeficit_def, norm_sub_rev]

/-- Nonnegativity of `edgeDeficit` when `‖x i - x j‖ ≤ 1`. -/
theorem edgeDeficit_nonneg_of_norm_le_one {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} {i j : Fin 4}
    (h : ‖x i - x j‖ ≤ 1) : 0 ≤ edgeDeficit x i j := by
  rw [edgeDeficit_def]
  nlinarith [norm_nonneg (x i - x j)]

/-- Total squared-edge deficit `D = ∑ i < j, (1 - ‖x i - x j‖ ^ 2)` of four points in `ℝ^3`. -/
noncomputable def totalDeficit (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then 1 - ‖x i - x j‖ ^ 2 else 0

/-- Definitional unfolding of `totalDeficit`. -/
theorem totalDeficit_def (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    totalDeficit x = ∑ i : Fin 4, ∑ j : Fin 4, if i < j then 1 - ‖x i - x j‖ ^ 2 else 0 := rfl

/-- Nonnegativity of `totalDeficit` under pairwise distance bound `≤ 1`. -/
theorem totalDeficit_nonneg {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1) : 0 ≤ totalDeficit x := by
  rw [totalDeficit_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact edgeDeficit_nonneg_of_norm_le_one (hdiam i j)
  · exact le_rfl

/-- Barycenter offset `b = (1 / 4) ∑ i, (x i - c)` relative to center `c`. -/
noncomputable def barycenterOffset (x : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 4 : ℝ) • ∑ i : Fin 4, (x i - c)

/-- Definitional unfolding of `barycenterOffset`. -/
theorem barycenterOffset_def (x : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    barycenterOffset x c = (1 / 4 : ℝ) • ∑ i : Fin 4, (x i - c) := rfl

/-! ### 2. Sphere-Deficit Identity (`\eqref{eq:Didentity}`) and Balanced Contact Bounds -/

private lemma totalDeficit_eq_six_sub (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    totalDeficit x = 6 - (‖x 0 - x 1‖ ^ 2 + ‖x 0 - x 2‖ ^ 2 + ‖x 0 - x 3‖ ^ 2 +
      ‖x 1 - x 2‖ ^ 2 + ‖x 1 - x 3‖ ^ 2 + ‖x 2 - x 3‖ ^ 2) := by
  rw [totalDeficit_def]
  simp only [Fin.sum_univ_four, Fin.isValue]
  simp only [show ¬((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
    show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show ¬((1 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
    show ¬((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
    show ¬((3 : Fin 4) < 0) by decide, show ¬((3 : Fin 4) < 1) by decide,
    show ¬((3 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide,
    ite_true, ite_false]
  ring

/-- Elementary sphere-deficit identity `D = 16 (3 / 8 - R ^ 2) + 16 ‖b‖ ^ 2`
(`\eqref{eq:Didentity}`) for four points on a common sphere of radius `R` centered at `c`. -/
theorem totalDeficit_eq {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} {c : EuclideanSpace ℝ (Fin 3)}
    {R : ℝ} (hx : ∀ i, ‖x i - c‖ = R) :
    totalDeficit x = 16 * (3 / 8 - R ^ 2) + 16 * ‖barycenterOffset x c‖ ^ 2 := by
  let y : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ x i - c
  have hy : ∀ i, ‖y i‖ ^ 2 = R ^ 2 := fun i ↦ by rw [hx i]
  have hdiff : ∀ i j, ‖x i - x j‖ ^ 2 = 2 * R ^ 2 - 2 * ⟪y i, y j⟫ := fun i j ↦ by
    have hsub : x i - x j = y i - y j := by simp only [y]; abel
    rw [hsub, norm_sub_sq_real, hy i, hy j]
    ring
  have hb_sq : 16 * ‖barycenterOffset x c‖ ^ 2 = ‖∑ i : Fin 4, y i‖ ^ 2 := by
    rw [barycenterOffset_def, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    change 16 * ((1 / 4 : ℝ) ^ 2 * ‖∑ i : Fin 4, y i‖ ^ 2) = ‖∑ i : Fin 4, y i‖ ^ 2
    ring
  have hsum_sq : ‖∑ i : Fin 4, y i‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, ⟪y i, y j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [totalDeficit_eq_six_sub, hb_sq, hsum_sq]
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [hdiff 0 1, hdiff 0 2, hdiff 0 3, hdiff 1 2, hdiff 1 3, hdiff 2 3]
  have hdiag : ∀ a, ⟪y a, y a⟫ = R ^ 2 := fun a ↦ by rw [real_inner_self_eq_norm_sq, hy a]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    real_inner_comm (y 1) (y 0), real_inner_comm (y 2) (y 0), real_inner_comm (y 2) (y 1),
    real_inner_comm (y 3) (y 0), real_inner_comm (y 3) (y 1), real_inner_comm (y 3) (y 2)]
  ring

private lemma three_eighths_sub_sq_nonneg {R : ℝ} {lam : Fin 4 → ℝ}
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2) (hlam_sum : ∑ i, lam i = 1) :
    0 ≤ 3 / 8 - R ^ 2 := by
  have hsum_le : ∑ i : Fin 4, lam i ≤ ∑ _i : Fin 4, (1 - 2 * R ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ hlam_le i
  rw [hlam_sum] at hsum_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  norm_num at hsum_le
  linarith

/-- Weight bound on the barycenter offset: for balanced points of diameter `≤ 1` with weights
`lam i ≤ 1 - 2 * R ^ 2` summing to `1`, `‖barycenterOffset x c‖ ≤ 6 * (3 / 8 - R ^ 2)`. -/
theorem norm_barycenterOffset_le {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {lam : Fin 4 → ℝ}
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1) (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2)
    (hlam_sum : ∑ i, lam i = 1) (hbal : ∑ i, lam i • (x i - c) = 0) :
    ‖barycenterOffset x c‖ ≤ 6 * (3 / 8 - R ^ 2) := by
  have hd_nonneg : 0 ≤ 3 / 8 - R ^ 2 := three_eighths_sub_sq_nonneg hlam_le hlam_sum
  let p : Fin 4 → ℝ := fun i ↦ max (lam i - 1 / 4) 0
  let q : Fin 4 → ℝ := fun i ↦ max (1 / 4 - lam i) 0
  let S : ℝ := ∑ i : Fin 4, p i
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ le_max_right _ _
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦ le_max_right _ _
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hp_nonneg i
  have hp_le : ∀ i, p i ≤ 2 * (3 / 8 - R ^ 2) := fun i ↦
    max_le (by linarith [hlam_le i]) (by linarith)
  have hex_zero : ∃ i₀ : Fin 4, p i₀ = 0 := by
    by_contra hall
    push Not at hall
    have hgt : ∀ i, 1 / 4 < lam i := fun i ↦ by
      have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm (hall i))
      by_contra hle
      push Not at hle
      have hp0 : p i = 0 := max_eq_right (by linarith)
      linarith
    rw [Fin.sum_univ_four] at hlam_sum
    linarith [hgt 0, hgt 1, hgt 2, hgt 3]
  have hS_le : S ≤ 6 * (3 / 8 - R ^ 2) := by
    obtain ⟨i₀, hi₀⟩ := hex_zero
    have hsplit : S = p i₀ + ∑ i ∈ Finset.univ.erase i₀, p i :=
      (Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)).symm
    rw [hsplit, hi₀, zero_add]
    have hcard : (Finset.univ.erase i₀).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    calc ∑ i ∈ Finset.univ.erase i₀, p i
        ≤ ∑ _i ∈ Finset.univ.erase i₀, 2 * (3 / 8 - R ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hp_le i
      _ = 6 * (3 / 8 - R ^ 2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          ring
  have hq_sub_hp : ∀ i, q i - p i = 1 / 4 - lam i := fun i ↦ by
    rcases le_total (lam i) (1 / 4) with h | h
    · have hp0 : p i = 0 := max_eq_right (by linarith)
      have hq0 : q i = 1 / 4 - lam i := max_eq_left (by linarith)
      linarith
    · have hp0 : p i = lam i - 1 / 4 := max_eq_left (by linarith)
      have hq0 : q i = 0 := max_eq_right (by linarith)
      linarith
  have hq_sum : ∑ i : Fin 4, q i = S := by
    have hdiff : ∑ i : Fin 4, (q i - p i) = 0 := by
      simp_rw [hq_sub_hp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hlam_sum]
      norm_num
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hb_eq : barycenterOffset x c = ∑ i : Fin 4, q i • x i - ∑ j : Fin 4, p j • x j := by
    have h1 : barycenterOffset x c = (1 / 4 : ℝ) • ∑ i : Fin 4, (x i - c) -
        ∑ i : Fin 4, lam i • (x i - c) := by
      rw [barycenterOffset_def, hbal, sub_zero]
    rw [h1, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin 4, ((1 / 4 : ℝ) • (x i - c) - lam i • (x i - c)) =
        ∑ i : Fin 4, (q i • (x i - c) - p i • (x i - c)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul, ← sub_smul, hq_sub_hp i]
    rw [h2, Finset.sum_sub_distrib]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq_sum]
    change (∑ i, q i • x i - S • c) - (∑ i, p i • x i - S • c) =
      ∑ i, q i • x i - ∑ j, p j • x j
    abel
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hp0 : ∀ i, p i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp_nonneg j).mp hS0.symm i (Finset.mem_univ i)
    have hq0 : ∀ i, q i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq_nonneg j).mp
        (hq_sum.trans hS0.symm) i (Finset.mem_univ i)
    have hb0 : barycenterOffset x c = 0 := by
      rw [hb_eq]
      simp [hp0, hq0]
    rw [hb0, norm_zero]
    linarith
  · have hSb : S • barycenterOffset x c =
        ∑ i : Fin 4, ∑ j : Fin 4, (q i * p j) • (x i - x j) := by
      rw [hb_eq, smul_sub]
      have hL : S • ∑ i : Fin 4, q i • x i =
          ∑ i : Fin 4, ∑ j : Fin 4, (q i * p j) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hS' : S = ∑ j : Fin 4, p j := rfl
        rw [hS', Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_comm]
      have hR : S • ∑ j : Fin 4, p j • x j =
          ∑ i : Fin 4, ∑ j : Fin 4, (q i * p j) • x j := by
        rw [← hq_sum, Finset.smul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      rw [hL, hR, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_sub]
    have hnorm : S * ‖barycenterOffset x c‖ ≤ S * S := by
      calc S * ‖barycenterOffset x c‖
          = ‖S • barycenterOffset x c‖ := by
            rw [norm_smul, Real.norm_of_nonneg hSpos.le]
        _ = ‖∑ i : Fin 4, ∑ j : Fin 4, (q i * p j) • (x i - x j)‖ := by rw [hSb]
        _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, (q i * p j) • (x i - x j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖(q i * p j) • (x i - x j)‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
        _ = ∑ i : Fin 4, ∑ j : Fin 4, (q i * p j) * ‖x i - x j‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hq_nonneg i) (hp_nonneg j))]
        _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, (q i * p j) * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hdiam i j)
              (mul_nonneg (hq_nonneg i) (hp_nonneg j))
        _ = (∑ i : Fin 4, q i) * (∑ j : Fin 4, p j) := by
            simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = S * S := by rw [hq_sum]
    have hle_S : ‖barycenterOffset x c‖ ≤ S := le_of_mul_le_mul_left hnorm hSpos
    exact hle_S.trans hS_le

/-- Quadratic deficit bound `D ≤ 16 d + 576 d ^ 2` for balanced contacts on a common sphere. -/
theorem totalDeficit_le_of_balanced {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {lam : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i - c‖ = R) (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1)
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • (x i - c) = 0) :
    totalDeficit x ≤ 16 * (3 / 8 - R ^ 2) + 576 * (3 / 8 - R ^ 2) ^ 2 := by
  rw [totalDeficit_eq hx]
  have hb := norm_barycenterOffset_le hdiam hlam_le hlam_sum hbal
  have hbn : 0 ≤ ‖barycenterOffset x c‖ := norm_nonneg _
  nlinarith

/-- Strict deficit upper bound `D < 1` for balanced contacts with `R ≥ 0.6 = 3 / 5`. -/
theorem totalDeficit_lt_one_of_radius_ge_point_six {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {lam : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i - c‖ = R) (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1)
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • (x i - c) = 0) (hR : (3 / 5 : ℝ) ≤ R) :
    totalDeficit x < 1 := by
  have hd_nonneg : 0 ≤ 3 / 8 - R ^ 2 := three_eighths_sub_sq_nonneg hlam_le hlam_sum
  have hd_le : 3 / 8 - R ^ 2 ≤ 3 / 200 := by nlinarith
  have hD := totalDeficit_le_of_balanced hx hdiam hlam_le hlam_sum hbal
  nlinarith

/-! ### 3. Sharp Deficit Comparison (`lem:sharpD` and `\eqref{eq:sharpD}`) -/

private def pairOf : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

private def edgeKernel (a b : Fin 4) (D : ℝ) (i j : Fin 4) : ℝ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then D else 0

private lemma edgeKernel_symm (a b : Fin 4) (D : ℝ) (i j : Fin 4) :
    edgeKernel a b D i j = edgeKernel a b D j i := by
  simp only [edgeKernel]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    exact h2 (h1.elim (fun ⟨hi, hj⟩ ↦ Or.inr ⟨hj, hi⟩) (fun ⟨hi, hj⟩ ↦ Or.inl ⟨hj, hi⟩))
  · exfalso
    exact h1 (h2.elim (fun ⟨hi, hj⟩ ↦ Or.inr ⟨hj, hi⟩) (fun ⟨hi, hj⟩ ↦ Or.inl ⟨hj, hi⟩))
  · rfl

private lemma edgeKernel_nonneg {a b : Fin 4} {D : ℝ} (hD : 0 ≤ D) (i j : Fin 4) :
    0 ≤ edgeKernel a b D i j := by
  simp only [edgeKernel]
  split_ifs
  · exact hD
  · exact le_rfl

private noncomputable def offDiagDeficit (x : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (i j : Fin 4) : ℝ :=
  if i = j then 0 else edgeDeficit x i j

private lemma offDiagDeficit_symm (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) :
    offDiagDeficit x i j = offDiagDeficit x j i := by
  simp only [offDiagDeficit]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false, edgeDeficit_comm]

private lemma offDiagDeficit_nonneg {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1) (i j : Fin 4) : 0 ≤ offDiagDeficit x i j := by
  simp only [offDiagDeficit]
  split_ifs
  · exact le_rfl
  · exact edgeDeficit_nonneg_of_norm_le_one (hdiam i j)

private lemma totalDeficit_eq_sum_pairOf (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    totalDeficit x = ∑ k : Fin 6, offDiagDeficit x (pairOf k).1 (pairOf k).2 := by
  rw [totalDeficit_eq_six_sub]
  simp only [Fin.sum_univ_six, pairOf, offDiagDeficit, edgeDeficit_def, Fin.isValue]
  simp only [show ¬((0 : Fin 4) = 1) by decide, show ¬((0 : Fin 4) = 2) by decide,
    show ¬((0 : Fin 4) = 3) by decide, show ¬((1 : Fin 4) = 2) by decide,
    show ¬((1 : Fin 4) = 3) by decide, show ¬((2 : Fin 4) = 3) by decide,
    ite_false]
  ring

private lemma offDiagDeficit_eq_zero_of_totalDeficit_zero
    {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1)
    (hD0 : totalDeficit x = 0) (i j : Fin 4) : offDiagDeficit x i j = 0 := by
  have hsum0 : ∑ k : Fin 6, offDiagDeficit x (pairOf k).1 (pairOf k).2 = 0 :=
    (totalDeficit_eq_sum_pairOf x).symm.trans hD0
  have hk0 : ∀ k : Fin 6, offDiagDeficit x (pairOf k).1 (pairOf k).2 = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ offDiagDeficit_nonneg hdiam _ _).mp
      hsum0 k (Finset.mem_univ k)
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [offDiagDeficit]; done)
    | exact hk0 0 | exact hk0 1 | exact hk0 2 | exact hk0 3 | exact hk0 4 | exact hk0 5
    | (rw [offDiagDeficit_symm]; first
        | exact hk0 0 | exact hk0 1 | exact hk0 2 | exact hk0 3 | exact hk0 4 | exact hk0 5)

private lemma offDiagDeficit_eq_sum_edgeKernel {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hDpos : 0 < totalDeficit x) (i j : Fin 4) :
    offDiagDeficit x i j = ∑ k : Fin 6,
      (offDiagDeficit x (pairOf k).1 (pairOf k).2 / totalDeficit x) *
        edgeKernel (pairOf k).1 (pairOf k).2 (totalDeficit x) i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [offDiagDeficit, Fin.sum_univ_six, pairOf, edgeKernel,
        div_mul_cancel₀ _ hDpos.ne']; done)
    | (rw [offDiagDeficit_symm]
       simp [Fin.sum_univ_six, pairOf, edgeKernel, div_mul_cancel₀ _ hDpos.ne'])

private def sumZeroLinearMap : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin 4, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r v := by simp [Finset.mul_sum]

private def zeroSumSubmodule : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker sumZeroLinearMap

private lemma finrank_zeroSumSubmodule : Module.finrank ℝ zeroSumSubmodule = 3 := by
  have hrange : LinearMap.range sumZeroLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨fun i ↦ if i = 0 then r else 0, ?_⟩
    simp [sumZeroLinearMap]
  have hdim := LinearMap.finrank_range_add_finrank_ker sumZeroLinearMap
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hdim
  change 1 + Module.finrank ℝ zeroSumSubmodule = 4 at hdim
  omega

private noncomputable def quadSymm (κ : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin 4, v i ^ 2 + ∑ i : Fin 4, ∑ j : Fin 4,
    if i = j then 0 else v i * v j * κ i j)

private lemma quadSymm_ge {κ : Fin 4 → Fin 4 → ℝ} (hκ_symm : ∀ i j, κ i j = κ j i)
    (hκ_nonneg : ∀ i j, i ≠ j → 0 ≤ κ i j) (v : Fin 4 → ℝ) :
    ((1 - ∑ k : Fin 6, κ (pairOf k).1 (pairOf k).2) / 2) * ∑ i : Fin 4, v i ^ 2 ≤
      quadSymm κ v := by
  have h01 : 0 ≤ κ 0 1 := hκ_nonneg 0 1 (by decide)
  have h02 : 0 ≤ κ 0 2 := hκ_nonneg 0 2 (by decide)
  have h03 : 0 ≤ κ 0 3 := hκ_nonneg 0 3 (by decide)
  have h12 : 0 ≤ κ 1 2 := hκ_nonneg 1 2 (by decide)
  have h13 : 0 ≤ κ 1 3 := hκ_nonneg 1 3 (by decide)
  have h23 : 0 ≤ κ 2 3 := hκ_nonneg 2 3 (by decide)
  have hdiff :
      quadSymm κ v -
          ((1 - ∑ k : Fin 6, κ (pairOf k).1 (pairOf k).2) / 2) * ∑ i : Fin 4, v i ^ 2 =
        (1 / 2 : ℝ) * (κ 0 1 * ((v 0 + v 1) ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
          κ 0 2 * ((v 0 + v 2) ^ 2 + v 1 ^ 2 + v 3 ^ 2) +
          κ 0 3 * ((v 0 + v 3) ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          κ 1 2 * ((v 1 + v 2) ^ 2 + v 0 ^ 2 + v 3 ^ 2) +
          κ 1 3 * ((v 1 + v 3) ^ 2 + v 0 ^ 2 + v 2 ^ 2) +
          κ 2 3 * ((v 2 + v 3) ^ 2 + v 0 ^ 2 + v 1 ^ 2)) := by
    simp only [quadSymm, Fin.sum_univ_four, Fin.sum_univ_six, pairOf, Fin.isValue]
    simp only [show ¬((0 : Fin 4) = 1) by decide, show ¬((0 : Fin 4) = 2) by decide,
      show ¬((0 : Fin 4) = 3) by decide, show ¬((1 : Fin 4) = 0) by decide,
      show ¬((1 : Fin 4) = 2) by decide, show ¬((1 : Fin 4) = 3) by decide,
      show ¬((2 : Fin 4) = 0) by decide, show ¬((2 : Fin 4) = 1) by decide,
      show ¬((2 : Fin 4) = 3) by decide, show ¬((3 : Fin 4) = 0) by decide,
      show ¬((3 : Fin 4) = 1) by decide, show ¬((3 : Fin 4) = 2) by decide,
      ite_true, ite_false]
    rw [hκ_symm 1 0, hκ_symm 2 0, hκ_symm 2 1, hκ_symm 3 0, hκ_symm 3 1, hκ_symm 3 2]
    ring
  have hpos : 0 ≤ (1 / 2 : ℝ) * (κ 0 1 * ((v 0 + v 1) ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
      κ 0 2 * ((v 0 + v 2) ^ 2 + v 1 ^ 2 + v 3 ^ 2) +
      κ 0 3 * ((v 0 + v 3) ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
      κ 1 2 * ((v 1 + v 2) ^ 2 + v 0 ^ 2 + v 3 ^ 2) +
      κ 1 3 * ((v 1 + v 3) ^ 2 + v 0 ^ 2 + v 2 ^ 2) +
      κ 2 3 * ((v 2 + v 3) ^ 2 + v 0 ^ 2 + v 1 ^ 2)) := by
    positivity
  linarith

private lemma norm_linearComb_sq_eq_quadSymm {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c b : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hx : ∀ i, ‖x i - c‖ = R)
    {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i = 0) :
    ‖∑ i : Fin 4, v i • ((x i - c) - b)‖ ^ 2 = quadSymm (offDiagDeficit x) v := by
  let y : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ x i - c
  let δ : Fin 4 → Fin 4 → ℝ := offDiagDeficit x
  have hcomb : ∑ i : Fin 4, v i • (y i - b) = ∑ i : Fin 4, v i • y i := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
  have hinner : ∀ i j, ⟪y i, y j⟫ =
      R ^ 2 - 1 / 2 + (if i = j then 1 / 2 else (1 / 2) * δ i j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, real_inner_self_eq_norm_sq, y, hx i]
      ring
    · simp only [hij, ite_false, δ, offDiagDeficit, edgeDeficit_def]
      have hsub : y i - y j = x i - x j := by simp only [y]; abel
      have hsq : ‖x i - x j‖ ^ 2 = R ^ 2 - 2 * ⟪y i, y j⟫ + R ^ 2 := by
        rw [← hsub, norm_sub_sq_real]
        dsimp only [y]
        rw [hx i, hx j]
      linarith
  have hnorm_sq : ‖∑ i : Fin 4, v i • y i‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * ⟪y i, y j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  change ‖∑ i : Fin 4, v i • (y i - b)‖ ^ 2 = quadSymm δ v
  rw [hcomb, hnorm_sq]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  have hzero : ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * (R ^ 2 - 1 / 2) = 0 := by
    have hfact : ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * (R ^ 2 - 1 / 2) =
        (∑ i : Fin 4, v i) * (∑ j : Fin 4, v j) * (R ^ 2 - 1 / 2) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfact, hv, zero_mul, zero_mul]
  rw [hzero, zero_add]
  have hsplit : ∑ i : Fin 4, ∑ j : Fin 4,
        v i * v j * (if i = j then (1 / 2 : ℝ) else 1 / 2 * δ i j) =
      ∑ i : Fin 4, ((1 / 2 : ℝ) * v i ^ 2 +
        ∑ j : Fin 4, (1 / 2 : ℝ) * if i = j then 0 else v i * v j * δ i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : (v i * v i * if i = i then (1 / 2 : ℝ) else 1 / 2 * δ i i) =
        (1 / 2 : ℝ) * v i ^ 2 := by
      simp only [ite_true]
      ring
    have hoff : ∑ j ∈ Finset.univ.erase i,
          v i * v j * (if i = j then (1 / 2 : ℝ) else 1 / 2 * δ i j) =
        ∑ j : Fin 4, (1 / 2 : ℝ) * if i = j then 0 else v i * v j * δ i j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [hij, ite_false]
      ring
    rw [hdiag, hoff]
  rw [hsplit, Finset.sum_add_distrib]
  simp only [quadSymm, mul_add, Finset.mul_sum]

private noncomputable def zVec (κ : Fin 4 → Fin 4 → ℝ) (D : ℝ) (i : Fin 4) : ℝ :=
  ((∑ j : Fin 4, κ i j) - D / 2) / 8

private lemma vertex_variational_le (k : Fin 6) {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D < 1)
    {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i = 0) :
    let a := (pairOf k).1
    let b := (pairOf k).2
    let κ := edgeKernel a b D
    2 * (∑ i : Fin 4, v i * zVec κ D i) - quadSymm κ v ≤ D ^ 2 / (16 * (2 + D)) := by
  intro a b κ
  let w : Fin 4 → ℝ := fun i ↦ (4 / (2 + D)) * zVec κ D i
  have hD2 : 2 + D ≠ 0 := by linarith
  have hv3 : v 3 = -(v 0 + v 1 + v 2) := by
    rw [Fin.sum_univ_four] at hv
    linarith
  have hid : 2 * (∑ i : Fin 4, v i * zVec κ D i) - quadSymm κ v =
      D ^ 2 / (16 * (2 + D)) - quadSymm κ (v - w) := by
    fin_cases k
    all_goals
      simp only [a, b, κ, w, pairOf, quadSymm, zVec, edgeKernel, Fin.sum_univ_four,
        Pi.sub_apply, Fin.isValue]
      rw [hv3]
      norm_num
      field_simp [hD2]
      ring
  have hsum_k : ∑ m : Fin 6, κ (pairOf m).1 (pairOf m).2 = D := by
    fin_cases k <;> simp [a, b, κ, Fin.sum_univ_six, pairOf, edgeKernel]
  have hnonneg : 0 ≤ quadSymm κ (v - w) := by
    have hge := quadSymm_ge (edgeKernel_symm a b D)
      (fun i j _ ↦ edgeKernel_nonneg hD0 i j) (v - w)
    rw [hsum_k] at hge
    have h1D : 0 ≤ (1 - D) / 2 := by linarith
    have hsq : 0 ≤ ∑ i : Fin 4, (v i - w i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact le_trans (mul_nonneg h1D hsq) hge
  linarith

/-- Sharp barycenter-offset bound (`lem:sharpD`, Part 1): for four points on a common sphere
with pairwise distances `≤ 1` and total deficit `D < 1`,
`‖barycenterOffset x c‖ ^ 2 ≤ D ^ 2 / (16 * (2 + D))`. -/
theorem norm_barycenterOffset_sq_le {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hx : ∀ i, ‖x i - c‖ = R)
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1) (hD : totalDeficit x < 1) :
    ‖barycenterOffset x c‖ ^ 2 ≤
      totalDeficit x ^ 2 / (16 * (2 + totalDeficit x)) := by
  let y : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ x i - c
  let b : EuclideanSpace ℝ (Fin 3) := barycenterOffset x c
  let D : ℝ := totalDeficit x
  let δ : Fin 4 → Fin 4 → ℝ := offDiagDeficit x
  have hD_nonneg : 0 ≤ D := totalDeficit_nonneg hdiam
  have hD_sum : ∑ k : Fin 6, δ (pairOf k).1 (pairOf k).2 = D :=
    (totalDeficit_eq_sum_pairOf x).symm
  let L : zeroSumSubmodule →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ ∑ i : Fin 4, (v.1 i) • (y i - b)
      map_add' := fun u v ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, mul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_sum : ∑ i : Fin 4, v.1 i = 0 := v.2
    have hnorm0 : ‖L v‖ ^ 2 = 0 := by rw [hv, norm_zero, sq, zero_mul]
    have hquad : ‖L v‖ ^ 2 = quadSymm δ v.1 := norm_linearComb_sq_eq_quadSymm hx hv_sum
    have hge := quadSymm_ge (offDiagDeficit_symm x)
      (fun i j _ ↦ offDiagDeficit_nonneg hdiam i j) v.1
    rw [hD_sum, ← hquad, hnorm0] at hge
    have h1D : 0 < (1 - D) / 2 := by linarith
    have hsum_le : ∑ i : Fin 4, v.1 i ^ 2 ≤ 0 := by nlinarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin 4, v.1 i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum0 : ∑ i : Fin 4, v.1 i ^ 2 = 0 := le_antisymm hsum_le hsum_nonneg
    ext i
    have hi : v.1 i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hfin : Module.finrank ℝ zeroSumSubmodule =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_zeroSumSubmodule, finrank_euclideanSpace_fin]
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj
  obtain ⟨vStar, hvStar⟩ := hL_surj b
  have hinner_b : ∀ i : Fin 4, ⟪b, y i - b⟫ = zVec δ D i := fun i ↦ by
    let e : Fin 4 → ℝ := fun j ↦ (if i = j then 1 else 0) - 1 / 4
    have he_sum : ∑ j : Fin 4, e j = 0 := by
      simp only [e, Fin.sum_univ_four]
      fin_cases i <;> norm_num
    have hsum_yb : ∑ j : Fin 4, (y j - b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hb4 : (4 : ℕ) • b = ∑ j : Fin 4, y j := by
        simp only [b, barycenterOffset_def, y, ← Nat.cast_smul_eq_nsmul ℝ 4, smul_smul]
        norm_num
      rw [hb4, sub_self]
    have he_comb : ∑ j : Fin 4, e j • (y j - b) = y i - b := by
      simp only [e, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.smul_sum, hsum_yb, smul_zero, sub_zero]
    have hquad_e : ‖y i - b‖ ^ 2 = quadSymm δ e := by
      rw [← he_comb]
      exact norm_linearComb_sq_eq_quadSymm hx he_sum
    have hdiag_d : ∀ j : Fin 4, δ j j = 0 := fun j ↦ by
      simp only [δ, offDiagDeficit, ↓reduceIte]
    have hδ_symm : ∀ a b, δ a b = δ b a := offDiagDeficit_symm x
    have hquad_eval : quadSymm δ e = 3 / 8 - (∑ j : Fin 4, δ i j) / 4 + D / 16 := by
      rw [← hD_sum]
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi_cases with rfl | rfl | rfl | rfl
      all_goals
        simp only [quadSymm, e, Fin.sum_univ_four, Fin.sum_univ_six, pairOf, Fin.isValue]
        simp only [show ¬((0 : Fin 4) = 1) by decide, show ¬((0 : Fin 4) = 2) by decide,
          show ¬((0 : Fin 4) = 3) by decide, show ¬((1 : Fin 4) = 0) by decide,
          show ¬((1 : Fin 4) = 2) by decide, show ¬((1 : Fin 4) = 3) by decide,
          show ¬((2 : Fin 4) = 0) by decide, show ¬((2 : Fin 4) = 1) by decide,
          show ¬((2 : Fin 4) = 3) by decide, show ¬((3 : Fin 4) = 0) by decide,
          show ¬((3 : Fin 4) = 1) by decide, show ¬((3 : Fin 4) = 2) by decide,
          ite_true, ite_false]
        rw [hδ_symm 1 0, hδ_symm 2 0, hδ_symm 2 1, hδ_symm 3 0, hδ_symm 3 1, hδ_symm 3 2, hdiag_d]
        ring
    have hnorm_yb : ‖y i - b‖ ^ 2 = R ^ 2 - ‖b‖ ^ 2 - 2 * ⟪b, y i - b⟫ := by
      have h1 : R ^ 2 = ‖y i‖ ^ 2 := (hx i).symm ▸ rfl
      have h2 : y i = (y i - b) + b := by abel
      rw [h2, norm_add_sq_real] at h1
      linarith [real_inner_comm (y i - b) b]
    have hD_id : R ^ 2 - ‖b‖ ^ 2 = 3 / 8 - D / 16 := by
      have htot := totalDeficit_eq hx
      change D = 16 * (3 / 8 - R ^ 2) + 16 * ‖b‖ ^ 2 at htot
      linarith
    rw [hquad_e, hquad_eval, hD_id] at hnorm_yb
    simp only [zVec]
    linarith
  have hb_lin : ‖b‖ ^ 2 = ∑ i : Fin 4, vStar.1 i * zVec δ D i := by
    calc ‖b‖ ^ 2 = ⟪b, b⟫ := (real_inner_self_eq_norm_sq b).symm
      _ = ⟪b, L vStar⟫ := by rw [hvStar]
      _ = ∑ i : Fin 4, vStar.1 i * ⟪b, y i - b⟫ := by
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
      _ = ∑ i : Fin 4, vStar.1 i * zVec δ D i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hinner_b i]
  have hb_quad : ‖b‖ ^ 2 = quadSymm δ vStar.1 := by
    rw [← hvStar]
    exact norm_linearComb_sq_eq_quadSymm hx vStar.2
  have hb_var : ‖b‖ ^ 2 = 2 * (∑ i : Fin 4, vStar.1 i * zVec δ D i) - quadSymm δ vStar.1 := by
    linarith
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have hz0 : ∀ i, zVec δ D i = 0 := fun i ↦ by
      simp [zVec, δ, offDiagDeficit_eq_zero_of_totalDeficit_zero hdiam hD0.symm, ← hD0]
    rw [hb_lin]
    simp only [hz0, mul_zero, Finset.sum_const_zero]
    change (0 : ℝ) ≤ D ^ 2 / (16 * (2 + D))
    rw [← hD0]
    norm_num
  · let wt : Fin 6 → ℝ := fun k ↦ δ (pairOf k).1 (pairOf k).2 / D
    have hwt_nonneg : ∀ k, 0 ≤ wt k := fun k ↦
      div_nonneg (offDiagDeficit_nonneg hdiam _ _) hDpos.le
    have hwt_sum : ∑ k : Fin 6, wt k = 1 := by
      simp only [wt, ← Finset.sum_div, hD_sum]
      exact div_self hDpos.ne'
    have hδ_combo : ∀ i j, δ i j =
        ∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D i j :=
      fun i j ↦ offDiagDeficit_eq_sum_edgeKernel hDpos i j
    have hz_combo : ∀ i, zVec δ D i =
        ∑ k : Fin 6, wt k * zVec (edgeKernel (pairOf k).1 (pairOf k).2 D) D i := fun i ↦ by
      simp only [zVec]
      have hr : ∑ j : Fin 4, δ i j =
          ∑ k : Fin 6, wt k * ∑ j : Fin 4, edgeKernel (pairOf k).1 (pairOf k).2 D i j := by
        calc ∑ j : Fin 4, δ i j
            = ∑ j : Fin 4, ∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D i j :=
              Finset.sum_congr rfl fun j _ ↦ hδ_combo i j
          _ = ∑ k : Fin 6, ∑ j : Fin 4, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D i j :=
              Finset.sum_comm
          _ = ∑ k : Fin 6, wt k * ∑ j : Fin 4, edgeKernel (pairOf k).1 (pairOf k).2 D i j :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hr]
      have hD_wt : D / 2 = ∑ k : Fin 6, wt k * (D / 2) := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      conv_lhs => rw [hD_wt, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hquad_combo : quadSymm δ vStar.1 =
        ∑ k : Fin 6, wt k * quadSymm (edgeKernel (pairOf k).1 (pairOf k).2 D) vStar.1 := by
      have hsq_wt : ∑ i : Fin 4, vStar.1 i ^ 2 =
          ∑ k : Fin 6, wt k * ∑ i : Fin 4, vStar.1 i ^ 2 := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      have hoff_wt :
          ∑ i : Fin 4, ∑ j : Fin 4, (if i = j then 0 else vStar.1 i * vStar.1 j * δ i j) =
            ∑ k : Fin 6, wt k * ∑ i : Fin 4, ∑ j : Fin 4,
              if i = j then 0 else
                vStar.1 i * vStar.1 j * edgeKernel (pairOf k).1 (pairOf k).2 D i j := by
        calc ∑ i : Fin 4, ∑ j : Fin 4, (if i = j then 0 else vStar.1 i * vStar.1 j * δ i j)
            = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 6, wt k * (if i = j then 0 else
                vStar.1 i * vStar.1 j * edgeKernel (pairOf k).1 (pairOf k).2 D i j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hij : i = j
              · simp [hij]
              · simp only [hij, ite_false]
                rw [hδ_combo i j, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ i : Fin 4, ∑ k : Fin 6, ∑ j : Fin 4, wt k * (if i = j then 0 else
                vStar.1 i * vStar.1 j * edgeKernel (pairOf k).1 (pairOf k).2 D i j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k : Fin 6, ∑ i : Fin 4, ∑ j : Fin 4, wt k * (if i = j then 0 else
                vStar.1 i * vStar.1 j * edgeKernel (pairOf k).1 (pairOf k).2 D i j) :=
              Finset.sum_comm
          _ = ∑ k : Fin 6, wt k * ∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else
                vStar.1 i * vStar.1 j * edgeKernel (pairOf k).1 (pairOf k).2 D i j :=
              Finset.sum_congr rfl fun k _ ↦ by simp_rw [← Finset.mul_sum]
      simp only [quadSymm]
      conv_lhs => rw [hsq_wt, hoff_wt, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hlin_combo : ∑ i : Fin 4, vStar.1 i * zVec δ D i =
        ∑ k : Fin 6, wt k *
          ∑ i : Fin 4, vStar.1 i * zVec (edgeKernel (pairOf k).1 (pairOf k).2 D) D i := by
      calc ∑ i : Fin 4, vStar.1 i * zVec δ D i
          = ∑ i : Fin 4, ∑ k : Fin 6,
              wt k * (vStar.1 i * zVec (edgeKernel (pairOf k).1 (pairOf k).2 D) D i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hz_combo i, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin 6, wt k *
              ∑ i : Fin 4, vStar.1 i * zVec (edgeKernel (pairOf k).1 (pairOf k).2 D) D i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hb_var, hlin_combo, hquad_combo, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ k : Fin 6, (2 * (wt k * ∑ i : Fin 4,
            vStar.1 i * zVec (edgeKernel (pairOf k).1 (pairOf k).2 D) D i) -
            wt k * quadSymm (edgeKernel (pairOf k).1 (pairOf k).2 D) vStar.1)
        = ∑ k : Fin 6, wt k * (2 * (∑ i : Fin 4,
            vStar.1 i * zVec (edgeKernel (pairOf k).1 (pairOf k).2 D) D i) -
            quadSymm (edgeKernel (pairOf k).1 (pairOf k).2 D) vStar.1) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin 6, wt k * (D ^ 2 / (16 * (2 + D))) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (vertex_variational_le k hDpos.le hD vStar.2) (hwt_nonneg k)
      _ = D ^ 2 / (16 * (2 + D)) := by rw [← Finset.sum_mul, hwt_sum, one_mul]

/-- Sharp total deficit upper bound (`\eqref{eq:sharpD}`): for balanced contacts on a common
sphere of radius `R ≥ 0.6 = 3 / 5`, `D ≤ 16 d / (1 - 8 d)` where `d = 3 / 8 - R ^ 2`. -/
theorem totalDeficit_le_sharp {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {lam : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i - c‖ = R) (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1)
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • (x i - c) = 0) (hR : (3 / 5 : ℝ) ≤ R) :
    totalDeficit x ≤ 16 * (3 / 8 - R ^ 2) / (1 - 8 * (3 / 8 - R ^ 2)) := by
  have hD_lt : totalDeficit x < 1 :=
    totalDeficit_lt_one_of_radius_ge_point_six hx hdiam hlam_le hlam_sum hbal hR
  have hD_nonneg : 0 ≤ totalDeficit x := totalDeficit_nonneg hdiam
  have hb_sq := norm_barycenterOffset_sq_le hx hdiam hD_lt
  have hD_eq := totalDeficit_eq hx
  set D : ℝ := totalDeficit x
  set d : ℝ := 3 / 8 - R ^ 2
  have h2D_pos : 0 < 2 + D := by linarith
  have hd_le : d ≤ 3 / 200 := by
    dsimp [d]
    nlinarith
  have hden_pos : 0 < 1 - 8 * d := by linarith
  have hD_bound : D ≤ 16 * d + D ^ 2 / (2 + D) := by
    have h16 : 16 * ‖barycenterOffset x c‖ ^ 2 ≤ D ^ 2 / (2 + D) := by
      calc 16 * ‖barycenterOffset x c‖ ^ 2
          ≤ 16 * (D ^ 2 / (16 * (2 + D))) := by linarith
        _ = D ^ 2 / (2 + D) := by field_simp
    linarith
  have hstep : 2 * D / (2 + D) ≤ 16 * d := by
    have hdiff : D - D ^ 2 / (2 + D) = 2 * D / (2 + D) := by
      field_simp
      ring
    linarith
  have hmul : 2 * D ≤ 16 * d * (2 + D) := (div_le_iff₀ h2D_pos).mp hstep
  have hmul2 : (1 - 8 * d) * D ≤ 16 * d := by linarith
  exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- Specialization of `\eqref{eq:sharpD}` at `RZero ≤ R`: `totalDeficit x ≤ DZero`. -/
theorem totalDeficit_le_DZero {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {lam : Fin 4 → ℝ}
    (hx : ∀ i, ‖x i - c‖ = R) (hdiam : ∀ i j, ‖x i - x j‖ ≤ 1)
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • (x i - c) = 0) (hR : RZero ≤ R) :
    totalDeficit x ≤ DZero := by
  have hR0 : (3 / 5 : ℝ) ≤ RZero := by
    rw [RZero_def]
    norm_num
  have hR6 : (3 / 5 : ℝ) ≤ R := hR0.trans hR
  have hsharp := totalDeficit_le_sharp hx hdiam hlam_le hlam_sum hbal hR6
  have hRsq : RZero ^ 2 ≤ R ^ 2 := by nlinarith
  have hd_le : 3 / 8 - R ^ 2 ≤ 3 / 8 - RZero ^ 2 := by linarith
  have hd0_le : 3 / 8 - RZero ^ 2 ≤ 3 / 200 := by
    rw [RZero_def]
    norm_num
  have hden1 : 0 < 1 - 8 * (3 / 8 - R ^ 2) := by linarith
  have hden2 : 0 < 1 - 8 * (3 / 8 - RZero ^ 2) := by linarith
  have hmono : 16 * (3 / 8 - R ^ 2) / (1 - 8 * (3 / 8 - R ^ 2)) ≤
      16 * (3 / 8 - RZero ^ 2) / (1 - 8 * (3 / 8 - RZero ^ 2)) := by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  exact hsharp.trans (hmono.trans_eq sharpDeficit_at_RZero)

private noncomputable def e3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun
    | 0 => a
    | 1 => b
    | 2 => c

private lemma e3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    e3 a₁ b₁ c₁ - e3 a₂ b₂ c₂ = e3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i
  fin_cases i <;> rfl

private lemma e3_norm_sq (a b c : ℝ) : ‖e3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [e3, Real.norm_eq_abs, sq_abs]

/-- Equality witness for `lem:sharpD`: for every `0 ≤ D < 1`, there exist four points on a
common sphere with diameter `≤ 1`, total deficit `D`, and `‖barycenterOffset x c‖ ^ 2 =
D ^ 2 / (16 * (2 + D))`. -/
theorem exists_eq_norm_barycenterOffset_sq {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D < 1) :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      (∀ i, ‖x i - c‖ = R) ∧ (∀ i j, ‖x i - x j‖ ≤ 1) ∧
      totalDeficit x = D ∧
      ‖barycenterOffset x c‖ ^ 2 = D ^ 2 / (16 * (2 + D)) := by
  let s : ℝ := Real.sqrt (2 + D)
  let a : ℝ := Real.sqrt (1 - D) / 2
  let c₀ : ℝ := (1 + D) / (2 * s)
  let c₁ : ℝ := -1 / (2 * s)
  let R : ℝ := Real.sqrt (1 / 4 + c₁ ^ 2)
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun
    | 0 => e3 a 0 c₀
    | 1 => e3 (-a) 0 c₀
    | 2 => e3 0 (1 / 2) c₁
    | 3 => e3 0 (-1 / 2) c₁
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 + D := Real.sq_sqrt (by linarith)
  have ha_sq : a ^ 2 = (1 - D) / 4 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 1 / 4 + c₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hc_diff : c₀ - c₁ = s / 2 := by dsimp [c₀, c₁]; field_simp [hs_pos.ne']; nlinarith [hs_sq]
  have hc_sum : c₀ + c₁ = D / (2 * s) := by dsimp [c₀, c₁]; field_simp [hs_pos.ne']; ring
  have hc_prod : (c₀ - c₁) * (c₀ + c₁) = D / 4 := by
    rw [hc_diff, hc_sum]; field_simp [hs_pos.ne']; ring
  have hx_norm_sq : ∀ i, ‖x i - 0‖ ^ 2 = R ^ 2 := fun i ↦ by
    rw [sub_zero]
    fin_cases i
    · simp only [x, e3_norm_sq]; rw [ha_sq, hR_sq]; nlinarith [hc_prod]
    · simp only [x, e3_norm_sq]; rw [neg_sq, ha_sq, hR_sq]; nlinarith [hc_prod]
    · simp only [x, e3_norm_sq, hR_sq]; ring
    · simp only [x, e3_norm_sq, hR_sq]; ring
  have hx_norm : ∀ i, ‖x i - 0‖ = R := fun i ↦ by
    have hsq := hx_norm_sq i
    nlinarith [norm_nonneg (x i - 0), hR_nonneg]
  have h01 : ‖x 0 - x 1‖ ^ 2 = 1 - D := by simp only [x, e3_sub, e3_norm_sq]; nlinarith [ha_sq]
  have h23 : ‖x 2 - x 3‖ ^ 2 = 1 := by simp only [x, e3_sub, e3_norm_sq]; norm_num
  have hcsq : (c₀ - c₁) ^ 2 = (2 + D) / 4 := by rw [hc_diff]; nlinarith [hs_sq]
  have h02 : ‖x 0 - x 2‖ ^ 2 = 1 := by simp only [x, e3_sub, e3_norm_sq]; linarith [ha_sq, hcsq]
  have h03 : ‖x 0 - x 3‖ ^ 2 = 1 := by simp only [x, e3_sub, e3_norm_sq]; linarith [ha_sq, hcsq]
  have h12 : ‖x 1 - x 2‖ ^ 2 = 1 := by simp only [x, e3_sub, e3_norm_sq]; linarith [ha_sq, hcsq]
  have h13 : ‖x 1 - x 3‖ ^ 2 = 1 := by simp only [x, e3_sub, e3_norm_sq]; linarith [ha_sq, hcsq]
  have h10 : ‖x 1 - x 0‖ ^ 2 = 1 - D := by rw [norm_sub_rev]; exact h01
  have h20 : ‖x 2 - x 0‖ ^ 2 = 1 := by rw [norm_sub_rev]; exact h02
  have h30 : ‖x 3 - x 0‖ ^ 2 = 1 := by rw [norm_sub_rev]; exact h03
  have h21 : ‖x 2 - x 1‖ ^ 2 = 1 := by rw [norm_sub_rev]; exact h12
  have h31 : ‖x 3 - x 1‖ ^ 2 = 1 := by rw [norm_sub_rev]; exact h13
  have h32 : ‖x 3 - x 2‖ ^ 2 = 1 := by rw [norm_sub_rev]; exact h23
  have hdiam : ∀ i j, ‖x i - x j‖ ≤ 1 := fun i j ↦ by
    have hsq1 : ‖x i - x j‖ ^ 2 ≤ 1 := by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
        rfl | rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
          rfl | rfl | rfl | rfl <;>
        simp only [sub_self, norm_zero, zero_pow two_ne_zero,
          h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32] <;>
        linarith only [hD0]
    nlinarith only [hsq1, norm_nonneg (x i - x j)]
  have htot : totalDeficit x = D := by
    rw [totalDeficit_eq_six_sub, h01, h02, h03, h12, h13, h23]
    ring
  have hb_eq : barycenterOffset x 0 = e3 0 0 ((c₀ + c₁) / 2) := by
    rw [barycenterOffset_def]
    ext k
    fin_cases k
    · simp [x, e3, Fin.sum_univ_four]
    · simp [x, e3, Fin.sum_univ_four]; norm_num
    · simp only [x, e3, Fin.sum_univ_four, sub_zero, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul]
      ring
  have hb_sq : ‖barycenterOffset x 0‖ ^ 2 = D ^ 2 / (16 * (2 + D)) := by
    rw [hb_eq, e3_norm_sq, hc_sum]
    field_simp [hs_pos.ne']
    nlinarith only [hs_sq]
  exact ⟨x, 0, R, hx_norm, hdiam, htot, hb_sq⟩

/-! ### 4. Tetrahedron Volume Lower Bound (`lem:tet`) -/

private noncomputable def tetGramMat (κ : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - κ 0 i.succ else (1 - κ 0 i.succ - κ 0 j.succ + κ i.succ j.succ) / 2

private lemma tetGramMat_isHermitian {κ : Fin 4 → Fin 4 → ℝ} (hκ : ∀ i j, κ i j = κ j i) :
    (tetGramMat κ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, tetGramMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false]
    rw [hκ j.succ i.succ]
    ring

private lemma gram_eq_tetGramMat (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    Matrix.gram ℝ (fun i : Fin 3 ↦ T.points i.succ -ᵥ T.points 0) =
      tetGramMat (offDiagDeficit T.points) := by
  ext i j
  simp only [Matrix.gram_apply, tetGramMat, Matrix.of_apply, vsub_eq_sub]
  by_cases hij : i = j
  · subst hij
    have h0 : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp only [ite_true, real_inner_self_eq_norm_sq, offDiagDeficit, h0, ite_false,
      edgeDeficit_def]
    rw [norm_sub_rev (T.points 0) (T.points i.succ)]
    ring
  · have h0i : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have h0j : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective 3 h)
    simp only [hij, h0i, h0j, hij', ite_false, offDiagDeficit, edgeDeficit_def]
    have hsub : (T.points i.succ - T.points 0) - (T.points j.succ - T.points 0) =
        T.points i.succ - T.points j.succ := by abel
    have hsq := norm_sub_sq_real (T.points i.succ - T.points 0) (T.points j.succ - T.points 0)
    rw [hsub] at hsq
    rw [norm_sub_rev (T.points 0) (T.points i.succ),
      norm_sub_rev (T.points 0) (T.points j.succ)]
    linarith

private lemma tetGramMat_zero_det :
    (tetGramMat (fun _ _ ↦ 0)).det = 1 / 2 := by
  rw [Matrix.det_fin_three]
  simp [tetGramMat]
  ring

private lemma tetGramMat_vertex_det (k : Fin 6) (D : ℝ) :
    (tetGramMat (edgeKernel (pairOf k).1 (pairOf k).2 D)).det = (1 - D) * (2 + D) / 4 := by
  fin_cases k <;>
    simp [pairOf, Matrix.det_fin_three, tetGramMat, edgeKernel] <;> ring

private lemma sos_type_zero_pos {D a b c : ℝ} (hD0 : 0 ≤ D) (hD1 : D < 1)
    (hne : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0) :
    0 < (1 - D) * (a + (b + c) / 2) ^ 2 + ((1 + D) / 4) * (b + c) ^ 2 +
      (1 / 2) * (b ^ 2 + c ^ 2) := by
  have h1 : 0 ≤ (1 - D) * (a + (b + c) / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ ((1 + D) / 4) * (b + c) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * (b ^ 2 + c ^ 2) := by positivity
  refine lt_of_le_of_ne (by linarith) (Ne.symm fun heq ↦ hne ?_)
  have hb2c2 : b ^ 2 + c ^ 2 = 0 := by linarith
  have ha_term : (1 - D) * (a + (b + c) / 2) ^ 2 = 0 := by linarith
  have hb0 : b = 0 := by nlinarith
  have hc0 : c = 0 := by nlinarith
  have ha0 : a = 0 := by
    rw [hb0, hc0] at ha_term
    rcases mul_eq_zero.mp ha_term with h | h
    · linarith
    · exact sq_eq_zero_iff.mp (by linarith)
  simp [ha0, hb0, hc0]

private lemma sos_type_one_pos {D a b c : ℝ} (hD0 : 0 ≤ D) (hD1 : D < 1)
    (hne : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0) :
    0 < (c + (a + b) / 2) ^ 2 + ((1 + 2 * D) / 4) * (a + b) ^ 2 +
      ((1 - D) / 2) * (a ^ 2 + b ^ 2) := by
  have h1 : 0 ≤ (c + (a + b) / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((1 + 2 * D) / 4) * (a + b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ ((1 - D) / 2) * (a ^ 2 + b ^ 2) := mul_nonneg (by linarith) (by positivity)
  refine lt_of_le_of_ne (by linarith) (Ne.symm fun heq ↦ hne ?_)
  have hab_term : ((1 - D) / 2) * (a ^ 2 + b ^ 2) = 0 := by linarith
  have hab2 : a ^ 2 + b ^ 2 = 0 := by
    rcases mul_eq_zero.mp hab_term with h | h
    · linarith
    · exact h
  have ha0 : a = 0 := by nlinarith
  have hb0 : b = 0 := by nlinarith
  have hc0 : c = 0 := by
    have hc_term : (c + (a + b) / 2) ^ 2 = 0 := by linarith
    rw [ha0, hb0] at hc_term
    exact sq_eq_zero_iff.mp (by linarith)
  simp [ha0, hb0, hc0]

private lemma tetGramMat_vertex_posDef (k : Fin 6) {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D < 1) :
    (tetGramMat (edgeKernel (pairOf k).1 (pairOf k).2 D)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (tetGramMat_isHermitian (edgeKernel_symm _ _ _)) fun w hw ↦ ?_
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≠ 0 := by
    intro h0
    apply hw
    have hw0 : w 0 = 0 := by nlinarith
    have hw1 : w 1 = 0 := by nlinarith
    have hw2 : w 2 = 0 := by nlinarith
    ext i
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
  have h102 : w 1 ^ 2 + w 0 ^ 2 + w 2 ^ 2 ≠ 0 := fun h ↦ hw_sq (by linarith)
  have h201 : w 2 ^ 2 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := fun h ↦ hw_sq (by linarith)
  have h021 : w 0 ^ 2 + w 2 ^ 2 + w 1 ^ 2 ≠ 0 := fun h ↦ hw_sq (by linarith)
  have h120 : w 1 ^ 2 + w 2 ^ 2 + w 0 ^ 2 ≠ 0 := fun h ↦ hw_sq (by linarith)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · convert sos_type_zero_pos hD0 hD1 hw_sq using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pairOf, tetGramMat,
      edgeKernel, Fin.isValue]; norm_num; ring
  · convert sos_type_zero_pos hD0 hD1 h102 using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pairOf, tetGramMat,
      edgeKernel, Fin.isValue]; norm_num; ring
  · convert sos_type_zero_pos hD0 hD1 h201 using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pairOf, tetGramMat,
      edgeKernel, Fin.isValue]; norm_num; ring
  · convert sos_type_one_pos hD0 hD1 hw_sq using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pairOf, tetGramMat,
      edgeKernel, Fin.isValue]; norm_num; ring
  · convert sos_type_one_pos hD0 hD1 h021 using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pairOf, tetGramMat,
      edgeKernel, Fin.isValue]; norm_num; ring
  · convert sos_type_one_pos hD0 hD1 h120 using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pairOf, tetGramMat,
      edgeKernel, Fin.isValue]; norm_num; ring

/-- Tetrahedron simplex volume lower bound under `totalDeficit T.points < 1`:
`Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤ T.volume`. -/
theorem tetrahedron_simplex_volume_ge_of_lt_one
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points < 1) :
    Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤ T.volume := by
  let D : ℝ := totalDeficit T.points
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.gram ℝ (fun i : Fin 3 ↦ T.points i.succ -ᵥ T.points 0)
  have hD_nonneg : 0 ≤ D := totalDeficit_nonneg hdiam
  have hG_det : G.det = 36 * T.volume ^ 2 := by
    rw [Affine.Simplex.det_gram_eq_factorial_mul_volume_sq T]
    norm_num [Nat.factorial]
    ring
  have hvol_nonneg : 0 ≤ T.volume := T.volume_pos.le
  have hG_pos : 0 < G.det := by
    rw [hG_det]
    exact mul_pos (by norm_num) (sq_pos_of_pos T.volume_pos)
  have hG_eq : G = tetGramMat (offDiagDeficit T.points) := gram_eq_tetGramMat T
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have hδ0 : offDiagDeficit T.points = fun _ _ ↦ 0 := by
      ext i j
      exact offDiagDeficit_eq_zero_of_totalDeficit_zero hdiam hD0.symm i j
    have hdet_half : G.det = 1 / 2 := by
      rw [hG_eq, hδ0, tetGramMat_zero_det]
    have hvol_sq : T.volume ^ 2 = 2 / 144 := by linarith
    have hvol_eq : T.volume = Real.sqrt 2 / 12 := by
      have hsq : Real.sqrt (T.volume ^ 2) = T.volume := Real.sqrt_sq hvol_nonneg
      rw [← hsq, hvol_sq, Real.sqrt_div (by norm_num),
        show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change Real.sqrt ((1 - D) * (2 + D)) / 12 ≤ T.volume
    rw [← hD0, hvol_eq]
    norm_num
  · let wt : Fin 6 → ℝ := fun k ↦ offDiagDeficit T.points (pairOf k).1 (pairOf k).2 / D
    have hwt_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ wt k := fun k _ ↦
      div_nonneg (offDiagDeficit_nonneg hdiam _ _) hDpos.le
    have hwt_sum : ∑ k : Fin 6, wt k = 1 := by
      simp only [wt, ← Finset.sum_div, ← totalDeficit_eq_sum_pairOf]
      exact div_self hDpos.ne'
    let Gk : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun k ↦ tetGramMat (edgeKernel (pairOf k).1 (pairOf k).2 D)
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin 6)),
        Gk k ∈ {A : Matrix (Fin 3) (Fin 3) ℝ | A.PosDef} :=
      fun k _ ↦ tetGramMat_vertex_posDef k hDpos.le hD
    have hG_combo : ∑ k : Fin 6, wt k • Gk k = G := by
      rw [hG_eq]
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Gk, tetGramMat, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have h1 : ∑ k : Fin 6, wt k * (1 - edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ) =
            (∑ k : Fin 6, wt k) -
              ∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [h1, hwt_sum, ← offDiagDeficit_eq_sum_edgeKernel hDpos 0 i.succ]
      · simp only [hij, ite_false]
        have h1 : ∑ k : Fin 6, wt k *
              ((1 - edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ -
                edgeKernel (pairOf k).1 (pairOf k).2 D 0 j.succ +
                edgeKernel (pairOf k).1 (pairOf k).2 D i.succ j.succ) / 2) =
            ((∑ k : Fin 6, wt k) -
              (∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ) -
              (∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 j.succ) +
              (∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D i.succ j.succ)) / 2 := by
          calc ∑ k : Fin 6, wt k *
                ((1 - edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ -
                  edgeKernel (pairOf k).1 (pairOf k).2 D 0 j.succ +
                  edgeKernel (pairOf k).1 (pairOf k).2 D i.succ j.succ) / 2)
              = (∑ k : Fin 6, (wt k -
                  wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ -
                  wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 j.succ +
                  wt k * edgeKernel (pairOf k).1 (pairOf k).2 D i.succ j.succ)) / 2 := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                ring
            _ = ((∑ k : Fin 6, wt k) -
                  (∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 i.succ) -
                  (∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D 0 j.succ) +
                  (∑ k : Fin 6, wt k * edgeKernel (pairOf k).1 (pairOf k).2 D i.succ j.succ)) /
                  2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [h1, hwt_sum, ← offDiagDeficit_eq_sum_edgeKernel hDpos 0 i.succ,
          ← offDiagDeficit_eq_sum_edgeKernel hDpos 0 j.succ,
          ← offDiagDeficit_eq_sum_edgeKernel hDpos i.succ j.succ]
    have hconc := Matrix.concaveOn_log_det_posDef.le_map_sum hwt_nonneg hwt_sum hmem
    rw [hG_combo] at hconc
    have hGk_det : ∀ k : Fin 6, (Gk k).det = (1 - D) * (2 + D) / 4 :=
      fun k ↦ tetGramMat_vertex_det k D
    simp only [smul_eq_mul, hGk_det] at hconc
    rw [← Finset.sum_mul, hwt_sum, one_mul] at hconc
    have hprod_pos : 0 < (1 - D) * (2 + D) / 4 := by nlinarith
    have hdet_le : (1 - D) * (2 + D) / 4 ≤ G.det :=
      (Real.log_le_log_iff hprod_pos hG_pos).mp hconc
    have hvol_sq : (1 - D) * (2 + D) / 144 ≤ T.volume ^ 2 := by linarith
    have hsqrt := Real.sqrt_le_sqrt hvol_sq
    rw [Real.sqrt_sq hvol_nonneg, Real.sqrt_div (by nlinarith),
      show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt

/-- Tetrahedron simplex volume lower bound (`lem:tet`):
`Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤ T.volume`
when pairwise edge lengths are `≤ 1` and `totalDeficit T.points ≤ 6 / 100`. -/
theorem tetrahedron_simplex_volume_ge
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) :
    Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤ T.volume :=
  tetrahedron_simplex_volume_ge_of_lt_one T hdiam (lt_of_le_of_lt hD (by norm_num))

/-- Tetrahedron Lebesgue volume lower bound (`lem:tet`):
`Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤`
`MeasureTheory.volume.real (T.closedInterior : Set (EuclideanSpace ℝ (Fin 3)))`
when pairwise edge lengths are `≤ 1` and `totalDeficit T.points ≤ 6 / 100`. -/
theorem tetrahedron_volume_ge
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) :
    Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤
      MeasureTheory.volume.real (T.closedInterior : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← T.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin]
  exact tetrahedron_simplex_volume_ge T hdiam hD

end Papers.arxiv_2610_13964
