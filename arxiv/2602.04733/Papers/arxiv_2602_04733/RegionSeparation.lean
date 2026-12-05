module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04733.Regions

/-!
# Bilinear Reflection Identities, Lemma `l1`, Tie Locus, and Corner Homotheties

Develops the metric-separation theory of `regionG1`..`regionG4`, `sigmaUnion`, and corner
homotheties on `openSquare`: bilinear `D_j^2 - D_k^2` identities and `det2` sign criteria,
`closure_openG1_eq`..`closure_openG4_eq`, `lemma_l1_G1`..`lemma_l1_G4`, `lemma_l1_closure_openG1`..
`lemma_l1_closure_openG4`, `openSquare_subset_union_regionG`, `mem_sigmaUnion_iff_tie`,
`mem_sigmaUnion_iff_exists_ne_minimizer`, `strict_sep_segSigma1`..`strict_sep_segSigma4`,
`cornerHomothety` scaling, `openSquare_ssubset_image_cornerHomothety`, and
`homothety_sK_eq_segSigma1`..`homothety_sK_eq_segSigma4`.

## Source correspondence & errata

Formalizes Lemma `l1`, its tie-locus proof, and the `s_K` scaling step in Lemma `t4` of
`arXiv:2602.04733`. Source discrepancies: none for the material formalized in this module.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. Bilinear Differences `D_j^2 - D_k^2`, `det2` Sign Criteria, and Lemma `l1` -/

/-- Nonnegativity of `D1 x y`. -/
theorem D1_nonneg (x y : ℂ) : 0 ≤ D1 x y := norm_nonneg _
/-- Nonnegativity of `D2 x y`. -/
theorem D2_nonneg (x y : ℂ) : 0 ≤ D2 x y := norm_nonneg _
/-- Nonnegativity of `D3 x y`. -/
theorem D3_nonneg (x y : ℂ) : 0 ≤ D3 x y := norm_nonneg _
/-- Nonnegativity of `D4 x y`. -/
theorem D4_nonneg (x y : ℂ) : 0 ≤ D4 x y := norm_nonneg _

/-- Strict positivity of `D1 x y` for `x ∈ openSquare` and `y ∈ closure openSquare`. -/
theorem D1_pos_of_mem_openSquare {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ closure openSquare) :
    0 < D1 x y := by
  rw [mem_openSquare] at hx; rw [mem_closure_openSquare_iff_abs] at hy
  have h : 0 < (x - conj y + 2 * I).im := by simp; linarith [(abs_le.mp hy.2).1, hx.2.1]
  rw [D1_def]; exact h.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- Strict positivity of `D2 x y` for `x ∈ openSquare` and `y ∈ closure openSquare`. -/
theorem D2_pos_of_mem_openSquare {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ closure openSquare) :
    0 < D2 x y := by
  rw [mem_openSquare] at hx; rw [mem_closure_openSquare_iff_abs] at hy
  have h : 0 < (x + conj y + 2).re := by simp; linarith [(abs_le.mp hy.1).1, hx.1.1]
  rw [D2_def]; exact h.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Strict positivity of `D3 x y` for `x ∈ openSquare` and `y ∈ closure openSquare`. -/
theorem D3_pos_of_mem_openSquare {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ closure openSquare) :
    0 < D3 x y := by
  rw [mem_openSquare] at hx; rw [mem_closure_openSquare_iff_abs] at hy
  have h : 0 < -(x - conj y - 2 * I).im := by simp; linarith [(abs_le.mp hy.2).2, hx.2.2]
  rw [D3_def]; exact h.trans_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

/-- Strict positivity of `D4 x y` for `x ∈ openSquare` and `y ∈ closure openSquare`. -/
theorem D4_pos_of_mem_openSquare {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ closure openSquare) :
    0 < D4 x y := by
  rw [mem_openSquare] at hx; rw [mem_closure_openSquare_iff_abs] at hy
  have h : 0 < -(x + conj y - 2).re := by simp; linarith [(abs_le.mp hy.1).2, hx.1.2]
  rw [D4_def]; exact h.trans_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

/-- Coordinate formula for `D1 x y ^ 2`. -/
theorem D1_sq (x y : ℂ) : D1 x y ^ 2 = (x.re - y.re) ^ 2 + (x.im + y.im + 2) ^ 2 := by
  rw [D1_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
/-- Coordinate formula for `D2 x y ^ 2`. -/
theorem D2_sq (x y : ℂ) : D2 x y ^ 2 = (x.re + y.re + 2) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [D2_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
/-- Coordinate formula for `D3 x y ^ 2`. -/
theorem D3_sq (x y : ℂ) : D3 x y ^ 2 = (x.re - y.re) ^ 2 + (x.im + y.im - 2) ^ 2 := by
  rw [D3_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
/-- Coordinate formula for `D4 x y ^ 2`. -/
theorem D4_sq (x y : ℂ) : D4 x y ^ 2 = (x.re + y.re - 2) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [D4_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- Bilinear identity `D1^2 - D2^2 = 4 * ((1 + x.im) * (1 + y.im) - (1 + x.re) * (1 + y.re))`. -/
theorem D1_sq_sub_D2_sq (x y : ℂ) :
    D1 x y ^ 2 - D2 x y ^ 2 = 4 * ((1 + x.im) * (1 + y.im) - (1 + x.re) * (1 + y.re)) := by
  rw [D1_sq, D2_sq]; ring

/-- Bilinear identity `D2^2 - D3^2 = 4 * ((1 + x.re) * (1 + y.re) - (1 - x.im) * (1 - y.im))`. -/
theorem D2_sq_sub_D3_sq (x y : ℂ) :
    D2 x y ^ 2 - D3 x y ^ 2 = 4 * ((1 + x.re) * (1 + y.re) - (1 - x.im) * (1 - y.im)) := by
  rw [D2_sq, D3_sq]; ring

/-- Bilinear identity `D3^2 - D4^2 = 4 * ((1 - x.im) * (1 - y.im) - (1 - x.re) * (1 - y.re))`. -/
theorem D3_sq_sub_D4_sq (x y : ℂ) :
    D3 x y ^ 2 - D4 x y ^ 2 = 4 * ((1 - x.im) * (1 - y.im) - (1 - x.re) * (1 - y.re)) := by
  rw [D3_sq, D4_sq]; ring

/-- Bilinear identity `D4^2 - D1^2 = 4 * ((1 - x.re) * (1 - y.re) - (1 + x.im) * (1 + y.im))`. -/
theorem D4_sq_sub_D1_sq (x y : ℂ) :
    D4 x y ^ 2 - D1 x y ^ 2 = 4 * ((1 - x.re) * (1 - y.re) - (1 + x.im) * (1 + y.im)) := by
  rw [D4_sq, D1_sq]; ring

/-- Exact vertical identity `D1^2 - D3^2 = 8 * (x.im + y.im)`. -/
theorem D1_sq_sub_D3_sq (x y : ℂ) : D1 x y ^ 2 - D3 x y ^ 2 = 8 * (x.im + y.im) := by
  rw [D1_sq, D3_sq]; ring

/-- Exact horizontal identity `D2^2 - D4^2 = 8 * (x.re + y.re)`. -/
theorem D2_sq_sub_D4_sq (x y : ℂ) : D2 x y ^ 2 - D4 x y ^ 2 = 8 * (x.re + y.re) := by
  rw [D2_sq, D4_sq]; ring

/-- Exact relation between `D1^2 - D2^2` and `det2 vertexA (pPoint x) y`. -/
theorem D1_sq_sub_D2_sq_eq_det2 {x : ℂ} (hx1 : 1 + x.re ≠ 0) (hx2 : 1 - x.im ≠ 0) (y : ℂ) :
    D1 x y ^ 2 - D2 x y ^ 2 = 4 * (1 + x.re) / (1 - x.im) * det2 vertexA (pPoint x) y := by
  rw [D1_sq_sub_D2_sq, det2_vertexA_pPoint_eq hx1]; field_simp [hx1, hx2]

/-- Exact relation between `D2^2 - D3^2` and `det2 vertexB (pPoint x) y`. -/
theorem D2_sq_sub_D3_sq_eq_det2 {x : ℂ} (hx1 : 1 + x.re ≠ 0) (hx2 : 1 + x.im ≠ 0) (y : ℂ) :
    D2 x y ^ 2 - D3 x y ^ 2 = 4 * (1 + x.re) / (1 + x.im) * det2 vertexB (pPoint x) y := by
  rw [D2_sq_sub_D3_sq, det2_vertexB_pPoint_eq hx1]; field_simp [hx1, hx2]

/-- Exact relation between `D3^2 - D4^2` and `det2 vertexC (qPoint x) y`. -/
theorem D3_sq_sub_D4_sq_eq_det2 {x : ℂ} (hx1 : 1 - x.re ≠ 0) (hx2 : 1 + x.im ≠ 0) (y : ℂ) :
    D3 x y ^ 2 - D4 x y ^ 2 = 4 * (1 - x.re) / (1 + x.im) * det2 vertexC (qPoint x) y := by
  rw [D3_sq_sub_D4_sq, det2_vertexC_qPoint_eq hx1]; field_simp [hx1, hx2]

/-- Exact relation between `D4^2 - D1^2` and `det2 vertexD (qPoint x) y`. -/
theorem D4_sq_sub_D1_sq_eq_det2 {x : ℂ} (hx1 : 1 - x.re ≠ 0) (hx2 : 1 - x.im ≠ 0) (y : ℂ) :
    D4 x y ^ 2 - D1 x y ^ 2 = 4 * (1 - x.re) / (1 - x.im) * det2 vertexD (qPoint x) y := by
  rw [D4_sq_sub_D1_sq, det2_vertexD_qPoint_eq hx1]; field_simp [hx1, hx2]

private lemma mul_nonpos_left_pos {c u : ℝ} (hc : 0 < c) : c * u ≤ 0 ↔ u ≤ 0 := by
  simpa only [mul_zero] using mul_le_mul_iff_of_pos_left hc (b := u) (c := 0)
private lemma mul_neg_left_pos {c u : ℝ} (hc : 0 < c) : c * u < 0 ↔ u < 0 := by
  simpa only [mul_zero] using mul_lt_mul_iff_of_pos_left hc (b := u) (c := 0)
private lemma mul_nonneg_left_pos {c u : ℝ} (hc : 0 < c) : 0 ≤ c * u ↔ 0 ≤ u := by
  simpa only [mul_zero] using mul_le_mul_iff_of_pos_left hc (b := 0) (c := u)
private lemma mul_pos_left_pos {c u : ℝ} (hc : 0 < c) : 0 < c * u ↔ 0 < u := by
  simpa only [mul_zero] using mul_lt_mul_iff_of_pos_left hc (b := 0) (c := u)

private abbrev Signs4 (a b d : ℝ) : Prop :=
  (a ≤ b ↔ d ≤ 0) ∧ (a < b ↔ d < 0) ∧ (a = b ↔ d = 0) ∧ (0 ≤ d → b ≤ a) ∧ (0 < d → b < a)

private lemma sq_sub_signs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (heq : a ^ 2 - b ^ 2 = c * d) : Signs4 a b d := by
  have h1 : a ≤ b ↔ d ≤ 0 := by rw [← sq_le_sq₀ ha hb, ← sub_nonpos, heq, mul_nonpos_left_pos hc]
  have h2 : a < b ↔ d < 0 := by rw [← sq_lt_sq₀ ha hb, ← sub_neg, heq, mul_neg_left_pos hc]
  have h3 : a = b ↔ d = 0 := by
    rw [← sq_eq_sq₀ ha hb, ← sub_eq_zero, heq, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc.ne', Or.inr⟩
  exact ⟨h1, h2, h3, fun hd ↦ not_lt.mp fun hlt ↦ not_le.mpr (h2.mp hlt) hd,
    fun hd ↦ not_le.mp fun hle ↦ not_lt.mpr (h1.mp hle) hd⟩

private lemma det2_A_signs {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    Signs4 (D1 x y) (D2 x y) (det2 vertexA (pPoint x) y) :=
  sq_sub_signs (D1_nonneg x y) (D2_nonneg x y)
    (div_pos (mul_pos (by norm_num) (one_add_re_pos_of_mem_triangleAOD hx))
      (one_sub_im_pos_of_mem_triangleAOD hx))
    (D1_sq_sub_D2_sq_eq_det2 (one_add_re_pos_of_mem_triangleAOD hx).ne'
      (one_sub_im_pos_of_mem_triangleAOD hx).ne' y)

private lemma det2_B_signs {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    Signs4 (D2 x y) (D3 x y) (det2 vertexB (pPoint x) y) :=
  sq_sub_signs (D2_nonneg x y) (D3_nonneg x y)
    (div_pos (mul_pos (by norm_num) (one_add_re_pos_of_mem_triangleAOD hx))
      (one_add_im_pos_of_mem_triangleAOD hx))
    (D2_sq_sub_D3_sq_eq_det2 (one_add_re_pos_of_mem_triangleAOD hx).ne'
      (one_add_im_pos_of_mem_triangleAOD hx).ne' y)

private lemma det2_C_signs {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    Signs4 (D3 x y) (D4 x y) (det2 vertexC (qPoint x) y) :=
  sq_sub_signs (D3_nonneg x y) (D4_nonneg x y)
    (div_pos (mul_pos (by norm_num) (one_sub_re_pos_of_mem_triangleAOD hx))
      (one_add_im_pos_of_mem_triangleAOD hx))
    (D3_sq_sub_D4_sq_eq_det2 (one_sub_re_pos_of_mem_triangleAOD hx).ne'
      (one_add_im_pos_of_mem_triangleAOD hx).ne' y)

private lemma det2_D_signs {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    Signs4 (D4 x y) (D1 x y) (det2 vertexD (qPoint x) y) :=
  sq_sub_signs (D4_nonneg x y) (D1_nonneg x y)
    (div_pos (mul_pos (by norm_num) (one_sub_re_pos_of_mem_triangleAOD hx))
      (one_sub_im_pos_of_mem_triangleAOD hx))
    (D4_sq_sub_D1_sq_eq_det2 (one_sub_re_pos_of_mem_triangleAOD hx).ne'
      (one_sub_im_pos_of_mem_triangleAOD hx).ne' y)

/-- Characterization `D1 x y ≤ D2 x y ↔ det2 vertexA (pPoint x) y ≤ 0`. -/
theorem D1_le_D2_iff_det2_A_nonpos {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D1 x y ≤ D2 x y ↔ det2 vertexA (pPoint x) y ≤ 0 := (det2_A_signs hx y).1
/-- Characterization `D1 x y < D2 x y ↔ det2 vertexA (pPoint x) y < 0`. -/
theorem D1_lt_D2_iff_det2_A_neg {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D1 x y < D2 x y ↔ det2 vertexA (pPoint x) y < 0 := (det2_A_signs hx y).2.1
/-- Characterization `D1 x y = D2 x y ↔ det2 vertexA (pPoint x) y = 0`. -/
theorem D1_eq_D2_iff_det2_A_eq_zero {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D1 x y = D2 x y ↔ det2 vertexA (pPoint x) y = 0 := (det2_A_signs hx y).2.2.1
/-- If `x ∈ triangleAOD` and `det2 vertexA (pPoint x) y ≤ 0`, then `D1 x y ≤ D2 x y`. -/
theorem D1_le_D2_of_det2_A_nonpos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexA (pPoint x) y ≤ 0) : D1 x y ≤ D2 x y := (det2_A_signs hx y).1.mpr h
/-- If `x ∈ triangleAOD` and `det2 vertexA (pPoint x) y < 0`, then `D1 x y < D2 x y`. -/
theorem D1_lt_D2_of_det2_A_neg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexA (pPoint x) y < 0) : D1 x y < D2 x y := (det2_A_signs hx y).2.1.mpr h
/-- If `x ∈ triangleAOD` and `0 ≤ det2 vertexA (pPoint x) y`, then `D2 x y ≤ D1 x y`. -/
theorem D2_le_D1_of_det2_A_nonneg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 ≤ det2 vertexA (pPoint x) y) : D2 x y ≤ D1 x y := (det2_A_signs hx y).2.2.2.1 h
/-- If `x ∈ triangleAOD` and `0 < det2 vertexA (pPoint x) y`, then `D2 x y < D1 x y`. -/
theorem D2_lt_D1_of_det2_A_pos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 < det2 vertexA (pPoint x) y) : D2 x y < D1 x y := (det2_A_signs hx y).2.2.2.2 h

/-- Characterization `D2 x y ≤ D3 x y ↔ det2 vertexB (pPoint x) y ≤ 0`. -/
theorem D2_le_D3_iff_det2_B_nonpos {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D2 x y ≤ D3 x y ↔ det2 vertexB (pPoint x) y ≤ 0 := (det2_B_signs hx y).1
/-- Characterization `D2 x y < D3 x y ↔ det2 vertexB (pPoint x) y < 0`. -/
theorem D2_lt_D3_iff_det2_B_neg {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D2 x y < D3 x y ↔ det2 vertexB (pPoint x) y < 0 := (det2_B_signs hx y).2.1
/-- Characterization `D2 x y = D3 x y ↔ det2 vertexB (pPoint x) y = 0`. -/
theorem D2_eq_D3_iff_det2_B_eq_zero {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D2 x y = D3 x y ↔ det2 vertexB (pPoint x) y = 0 := (det2_B_signs hx y).2.2.1
/-- If `x ∈ triangleAOD` and `det2 vertexB (pPoint x) y ≤ 0`, then `D2 x y ≤ D3 x y`. -/
theorem D2_le_D3_of_det2_B_nonpos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexB (pPoint x) y ≤ 0) : D2 x y ≤ D3 x y := (det2_B_signs hx y).1.mpr h
/-- If `x ∈ triangleAOD` and `det2 vertexB (pPoint x) y < 0`, then `D2 x y < D3 x y`. -/
theorem D2_lt_D3_of_det2_B_neg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexB (pPoint x) y < 0) : D2 x y < D3 x y := (det2_B_signs hx y).2.1.mpr h
/-- If `x ∈ triangleAOD` and `0 ≤ det2 vertexB (pPoint x) y`, then `D3 x y ≤ D2 x y`. -/
theorem D3_le_D2_of_det2_B_nonneg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 ≤ det2 vertexB (pPoint x) y) : D3 x y ≤ D2 x y := (det2_B_signs hx y).2.2.2.1 h
/-- If `x ∈ triangleAOD` and `0 < det2 vertexB (pPoint x) y`, then `D3 x y < D2 x y`. -/
theorem D3_lt_D2_of_det2_B_pos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 < det2 vertexB (pPoint x) y) : D3 x y < D2 x y := (det2_B_signs hx y).2.2.2.2 h

/-- Characterization `D3 x y ≤ D4 x y ↔ det2 vertexC (qPoint x) y ≤ 0`. -/
theorem D3_le_D4_iff_det2_C_nonpos {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D3 x y ≤ D4 x y ↔ det2 vertexC (qPoint x) y ≤ 0 := (det2_C_signs hx y).1
/-- Characterization `D3 x y < D4 x y ↔ det2 vertexC (qPoint x) y < 0`. -/
theorem D3_lt_D4_iff_det2_C_neg {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D3 x y < D4 x y ↔ det2 vertexC (qPoint x) y < 0 := (det2_C_signs hx y).2.1
/-- Characterization `D3 x y = D4 x y ↔ det2 vertexC (qPoint x) y = 0`. -/
theorem D3_eq_D4_iff_det2_C_eq_zero {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D3 x y = D4 x y ↔ det2 vertexC (qPoint x) y = 0 := (det2_C_signs hx y).2.2.1
/-- If `x ∈ triangleAOD` and `det2 vertexC (qPoint x) y ≤ 0`, then `D3 x y ≤ D4 x y`. -/
theorem D3_le_D4_of_det2_C_nonpos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexC (qPoint x) y ≤ 0) : D3 x y ≤ D4 x y := (det2_C_signs hx y).1.mpr h
/-- If `x ∈ triangleAOD` and `det2 vertexC (qPoint x) y < 0`, then `D3 x y < D4 x y`. -/
theorem D3_lt_D4_of_det2_C_neg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexC (qPoint x) y < 0) : D3 x y < D4 x y := (det2_C_signs hx y).2.1.mpr h
/-- If `x ∈ triangleAOD` and `0 ≤ det2 vertexC (qPoint x) y`, then `D4 x y ≤ D3 x y`. -/
theorem D4_le_D3_of_det2_C_nonneg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 ≤ det2 vertexC (qPoint x) y) : D4 x y ≤ D3 x y := (det2_C_signs hx y).2.2.2.1 h
/-- If `x ∈ triangleAOD` and `0 < det2 vertexC (qPoint x) y`, then `D4 x y < D3 x y`. -/
theorem D4_lt_D3_of_det2_C_pos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 < det2 vertexC (qPoint x) y) : D4 x y < D3 x y := (det2_C_signs hx y).2.2.2.2 h

/-- Characterization `D4 x y ≤ D1 x y ↔ det2 vertexD (qPoint x) y ≤ 0`. -/
theorem D4_le_D1_iff_det2_D_nonpos {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D4 x y ≤ D1 x y ↔ det2 vertexD (qPoint x) y ≤ 0 := (det2_D_signs hx y).1
/-- Characterization `D4 x y < D1 x y ↔ det2 vertexD (qPoint x) y < 0`. -/
theorem D4_lt_D1_iff_det2_D_neg {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D4 x y < D1 x y ↔ det2 vertexD (qPoint x) y < 0 := (det2_D_signs hx y).2.1
/-- Characterization `D4 x y = D1 x y ↔ det2 vertexD (qPoint x) y = 0`. -/
theorem D4_eq_D1_iff_det2_D_eq_zero {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    D4 x y = D1 x y ↔ det2 vertexD (qPoint x) y = 0 := (det2_D_signs hx y).2.2.1
/-- If `x ∈ triangleAOD` and `det2 vertexD (qPoint x) y ≤ 0`, then `D4 x y ≤ D1 x y`. -/
theorem D4_le_D1_of_det2_D_nonpos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexD (qPoint x) y ≤ 0) : D4 x y ≤ D1 x y := (det2_D_signs hx y).1.mpr h
/-- If `x ∈ triangleAOD` and `det2 vertexD (qPoint x) y < 0`, then `D4 x y < D1 x y`. -/
theorem D4_lt_D1_of_det2_D_neg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : det2 vertexD (qPoint x) y < 0) : D4 x y < D1 x y := (det2_D_signs hx y).2.1.mpr h
/-- If `x ∈ triangleAOD` and `0 ≤ det2 vertexD (qPoint x) y`, then `D1 x y ≤ D4 x y`. -/
theorem D1_le_D4_of_det2_D_nonneg {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 ≤ det2 vertexD (qPoint x) y) : D1 x y ≤ D4 x y := (det2_D_signs hx y).2.2.2.1 h
/-- If `x ∈ triangleAOD` and `0 < det2 vertexD (qPoint x) y`, then `D1 x y < D4 x y`. -/
theorem D1_lt_D4_of_det2_D_pos {x y : ℂ} (hx : x ∈ triangleAOD)
    (h : 0 < det2 vertexD (qPoint x) y) : D1 x y < D4 x y := (det2_D_signs hx y).2.2.2.2 h

/-- Characterization `D1 x y ≤ D3 x y ↔ y.im ≤ -x.im`. -/
theorem D1_le_D3_iff (x y : ℂ) : D1 x y ≤ D3 x y ↔ y.im ≤ -x.im :=
  (sq_sub_signs (D1_nonneg x y) (D3_nonneg x y) (by norm_num) (D1_sq_sub_D3_sq x y)).1.trans
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Characterization `D1 x y < D3 x y ↔ y.im < -x.im`. -/
theorem D1_lt_D3_iff (x y : ℂ) : D1 x y < D3 x y ↔ y.im < -x.im :=
  (sq_sub_signs (D1_nonneg x y) (D3_nonneg x y) (by norm_num) (D1_sq_sub_D3_sq x y)).2.1.trans
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Characterization `D3 x y ≤ D1 x y ↔ -x.im ≤ y.im`. -/
theorem D3_le_D1_iff (x y : ℂ) : D3 x y ≤ D1 x y ↔ -x.im ≤ y.im := by
  simpa only [not_lt] using not_congr (D1_lt_D3_iff x y)
/-- Characterization `D3 x y < D1 x y ↔ -x.im < y.im`. -/
theorem D3_lt_D1_iff (x y : ℂ) : D3 x y < D1 x y ↔ -x.im < y.im := by
  simpa only [not_le] using not_congr (D1_le_D3_iff x y)
/-- Characterization `D1 x y = D3 x y ↔ y.im = -x.im`. -/
theorem D1_eq_D3_iff (x y : ℂ) : D1 x y = D3 x y ↔ y.im = -x.im :=
  (sq_sub_signs (D1_nonneg x y) (D3_nonneg x y) (by norm_num) (D1_sq_sub_D3_sq x y)).2.2.1.trans
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Characterization `D2 x y ≤ D4 x y ↔ x.re + y.re ≤ 0`. -/
theorem D2_le_D4_iff (x y : ℂ) : D2 x y ≤ D4 x y ↔ x.re + y.re ≤ 0 :=
  (sq_sub_signs (D2_nonneg x y) (D4_nonneg x y) (by norm_num) (D2_sq_sub_D4_sq x y)).1
/-- Characterization `D2 x y < D4 x y ↔ x.re + y.re < 0`. -/
theorem D2_lt_D4_iff (x y : ℂ) : D2 x y < D4 x y ↔ x.re + y.re < 0 :=
  (sq_sub_signs (D2_nonneg x y) (D4_nonneg x y) (by norm_num) (D2_sq_sub_D4_sq x y)).2.1
/-- Characterization `D4 x y ≤ D2 x y ↔ 0 ≤ x.re + y.re`. -/
theorem D4_le_D2_iff (x y : ℂ) : D4 x y ≤ D2 x y ↔ 0 ≤ x.re + y.re := by
  simpa only [not_lt] using not_congr (D2_lt_D4_iff x y)
/-- Characterization `D4 x y < D2 x y ↔ 0 < x.re + y.re`. -/
theorem D4_lt_D2_iff (x y : ℂ) : D4 x y < D2 x y ↔ 0 < x.re + y.re := by
  simpa only [not_le] using not_congr (D2_le_D4_iff x y)
/-- Characterization `D2 x y = D4 x y ↔ x.re + y.re = 0`. -/
theorem D2_eq_D4_iff (x y : ℂ) : D2 x y = D4 x y ↔ x.re + y.re = 0 :=
  (sq_sub_signs (D2_nonneg x y) (D4_nonneg x y) (by norm_num) (D2_sq_sub_D4_sq x y)).2.2.1

private lemma min_bilinear_le_one_sub_im_sq (a v : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    min ((1 - a) * (1 + v)) ((1 + a) * (1 - v)) ≤ 1 - a ^ 2 := by
  rcases le_total v a with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

private lemma x_re_add_y_re_nonpos_of_det2_AB {x y : ℂ} (hx : x ∈ triangleAOD)
    (hA : 0 ≤ det2 vertexA (pPoint x) y) (hB : det2 vertexB (pPoint x) y ≤ 0) :
    x.re + y.re ≤ 0 := by
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexA_pPoint_eq hx1.ne',
    mul_nonneg_left_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1), sub_nonneg] at hA
  rw [det2_vertexB_pPoint_eq hx1.ne',
    mul_nonpos_left_pos (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1), sub_nonpos] at hB
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hle : (1 + x.re) * (1 + y.re) ≤ 1 - (-x.im) ^ 2 :=
    (le_min (by linarith) (by linarith)).trans (min_bilinear_le_one_sub_im_sq (-x.im) y.im ha0 ha1)
  have hsq : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]; exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  linarith [(mul_le_mul_iff_of_pos_left hx1).mp (by linarith :
    (1 + x.re) * (1 + y.re) ≤ (1 + x.re) * (1 - x.re))]

private lemma x_re_add_y_re_nonneg_of_det2_CD {x y : ℂ} (hx : x ∈ triangleAOD)
    (hC : 0 ≤ det2 vertexC (qPoint x) y) (hD : det2 vertexD (qPoint x) y ≤ 0) :
    0 ≤ x.re + y.re := by
  have hx1 := one_sub_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexC_qPoint_eq hx1.ne',
    mul_nonneg_left_pos (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1), sub_nonneg] at hC
  rw [det2_vertexD_qPoint_eq hx1.ne',
    mul_nonpos_left_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1), sub_nonpos] at hD
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hle : (1 - x.re) * (1 - y.re) ≤ 1 - (-x.im) ^ 2 :=
    (le_min (by linarith) (by linarith)).trans (min_bilinear_le_one_sub_im_sq (-x.im) y.im ha0 ha1)
  have hsq : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]; exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  linarith [(mul_le_mul_iff_of_pos_left hx1).mp (by linarith :
    (1 - x.re) * (1 - y.re) ≤ (1 - x.re) * (1 + x.re))]

private lemma openG1_nonempty {x : ℂ} (hx : x ∈ triangleAOD) : (openG1 x).Nonempty := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx; have h2 := one_sub_re_pos_of_mem_triangleAOD hx
  have h4 := one_sub_im_pos_of_mem_triangleAOD hx
  have ha0 := (neg_im_mem_Ico_of_mem_triangleAOD hx).1
  let δ := min ((1 + x.re) / 4) ((1 - x.re) / 4)
  have hδ : 0 < δ ∧ δ ≤ 1 / 4 := ⟨lt_min (by positivity) (by positivity), by
    dsimp [δ]; linarith [min_le_left ((1 + x.re) / 4) ((1 - x.re) / 4),
      min_le_right ((1 + x.re) / 4) ((1 - x.re) / 4)]⟩
  refine ⟨((-1 + δ : ℝ) : ℂ) * I,
    mem_openSquare.mpr ⟨by simp, by simp; constructor <;> linarith⟩, ?_, ?_, ?_⟩
  · rw [det2_vertexA_pPoint_eq h1.ne', mul_neg_left_pos (div_pos h4 h1), sub_neg]; simp
    dsimp [δ]; nlinarith [min_le_left ((1 + x.re) / 4) ((1 - x.re) / 4)]
  · rw [det2_vertexD_qPoint_eq h2.ne', mul_pos_left_pos (div_pos h4 h2), sub_pos]; simp
    dsimp [δ]; nlinarith [min_le_right ((1 + x.re) / 4) ((1 - x.re) / 4)]
  · simp; linarith

private lemma openG2_nonempty {x : ℂ} (hx : x ∈ triangleAOD) : (openG2 x).Nonempty := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx; have h3 := one_add_im_pos_of_mem_triangleAOD hx
  let δ := (1 + x.im) / 4
  have hδ : 0 < δ ∧ δ ≤ 1 / 4 := ⟨by positivity, by dsimp [δ]; linarith [hx.2, abs_nonneg x.re]⟩
  have hmul : (1 + x.re) * δ < 2 * δ :=
    mul_lt_mul_of_pos_right (by linarith [(mem_openSquare.mp hx.1).1.2]) hδ.1
  refine ⟨((-1 + δ : ℝ) : ℂ), mem_openSquare.mpr ⟨by simp; constructor <;> linarith,
    by simp⟩, ?_, ?_⟩
  · rw [det2_vertexA_pPoint_eq h1.ne',
      mul_pos_left_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) h1), sub_pos]
    simp; dsimp [δ] at hmul ⊢; linarith
  · rw [det2_vertexB_pPoint_eq h1.ne', mul_neg_left_pos (div_pos h3 h1), sub_neg]; simp
    linarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).1]

private lemma openG3_nonempty {x : ℂ} (hx : x ∈ triangleAOD) : (openG3 x).Nonempty := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx; have h2 := one_sub_re_pos_of_mem_triangleAOD hx
  have h3 := one_add_im_pos_of_mem_triangleAOD hx
  let δ := min ((1 + x.im) / 2) (min ((1 + x.re) / 4) ((1 - x.re) / 4))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδr : δ ≤ min ((1 + x.re) / 4) ((1 - x.re) / 4) := min_le_right _ _
  have hδ1 : δ ≤ 1 / 4 := by
    linarith [hδr.trans (min_le_left _ _), hδr.trans (min_le_right _ _)]
  have hmul : (1 - x.im) * δ < 2 * δ :=
    mul_lt_mul_of_pos_right (by linarith [(mem_openSquare.mp hx.1).2.1]) hδ0
  refine ⟨((1 - δ : ℝ) : ℂ) * I,
    mem_openSquare.mpr ⟨by simp, by simp; constructor <;> linarith⟩, ?_, ?_, ?_⟩
  · rw [det2_vertexB_pPoint_eq h1.ne', mul_pos_left_pos (div_pos h3 h1), sub_pos]; simp
    linarith [hδr.trans (min_le_left _ _)]
  · rw [det2_vertexC_qPoint_eq h2.ne', mul_neg_left_pos (div_pos h3 h2), sub_neg]; simp
    linarith [hδr.trans (min_le_right _ _)]
  · simp; dsimp [δ]
    linarith [min_le_left ((1 + x.im) / 2) (min ((1 + x.re) / 4) ((1 - x.re) / 4))]

private lemma openG4_nonempty {x : ℂ} (hx : x ∈ triangleAOD) : (openG4 x).Nonempty := by
  have h2 := one_sub_re_pos_of_mem_triangleAOD hx; have h3 := one_add_im_pos_of_mem_triangleAOD hx
  let δ := (1 + x.im) / 4
  have hδ : 0 < δ ∧ δ ≤ 1 / 4 := ⟨by positivity, by dsimp [δ]; linarith [hx.2, abs_nonneg x.re]⟩
  have hmul : (1 - x.re) * δ < 2 * δ :=
    mul_lt_mul_of_pos_right (by linarith [(mem_openSquare.mp hx.1).1.1]) hδ.1
  refine ⟨((1 - δ : ℝ) : ℂ), mem_openSquare.mpr ⟨by simp; constructor <;> linarith,
    by simp⟩, ?_, ?_⟩
  · rw [det2_vertexC_qPoint_eq h2.ne', mul_pos_left_pos (div_pos h3 h2), sub_pos]; simp
    linarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).1]
  · rw [det2_vertexD_qPoint_eq h2.ne',
      mul_neg_left_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) h2), sub_neg]
    simp; dsimp [δ] at hmul ⊢; linarith

private lemma mem_openSquare_combo {y y₀ : ℂ} (hy : y ∈ closure openSquare) (hy₀ : y₀ ∈ openSquare)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • y + t • y₀ ∈ openSquare := by
  rw [mem_closure_openSquare_iff_abs] at hy; rw [mem_openSquare_iff_abs] at hy₀ ⊢
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hbd : ∀ a b : ℝ, |a| ≤ 1 → |b| < 1 → |(1 - t) * a + t * b| < 1 := fun a b ha hb ↦
    calc |(1 - t) * a + t * b| ≤ |(1 - t) * a| + |t * b| := abs_add_le _ _
      _ = (1 - t) * |a| + t * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_pos ht0]
      _ < (1 - t) * 1 + t * 1 := by nlinarith
      _ = 1 := by ring
  have hre : ((1 - t) • y + t • y₀).re = (1 - t) * y.re + t * y₀.re := by simp [real_smul]
  have him : ((1 - t) • y + t • y₀).im = (1 - t) * y.im + t * y₀.im := by simp [real_smul]
  exact ⟨hre ▸ hbd _ _ hy.1 hy₀.1, him ▸ hbd _ _ hy.2 hy₀.2⟩

private lemma det2_combo (a b y y₀ : ℂ) (t : ℝ) :
    det2 a b ((1 - t) • y + t • y₀) = (1 - t) * det2 a b y + t * det2 a b y₀ := by
  simp only [det2_def, add_re, add_im, real_smul, ofReal_re, ofReal_im, mul_re, mul_im, zero_mul,
    sub_zero, add_zero]; ring

private lemma tendsto_combo_zero (y y₀ : ℂ) :
    Tendsto (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 1))) • y + (1 / ((n : ℝ) + 1)) • y₀) atTop
      (𝓝 y) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h0
  simpa using (h1.smul_const y).add (h0.smul_const y₀)

private lemma continuous_det2_right_fn (a b : ℂ) : Continuous (det2 a b) := by
  have h : det2 a b = fun c ↦
      (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := rfl
  rw [h]; fun_prop

private lemma closure_eq_of_combo {S_open S_cl : Set ℂ} (hsub : S_open ⊆ S_cl)
    (hclosed : IsClosed S_cl) {y₀ : ℂ} (_hy₀ : y₀ ∈ S_open)
    (hcombo : ∀ y ∈ S_cl, ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) • y + t • y₀ ∈ S_open) :
    closure S_open = S_cl :=
  subset_antisymm (closure_minimal hsub hclosed) fun y hy ↦
    mem_closure_of_tendsto (tendsto_combo_zero y y₀) (Eventually.of_forall fun n ↦
      hcombo y hy (1 / ((n : ℝ) + 1)) (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))

private lemma isClosed_sep2 {P Q : ℂ → Prop} (hP : IsClosed {y | P y}) (hQ : IsClosed {y | Q y}) :
    IsClosed {y ∈ closure openSquare | P y ∧ Q y} :=
  isClosed_closure.inter (hP.inter hQ)

private lemma isClosed_sep3 {P Q R : ℂ → Prop} (hP : IsClosed {y | P y}) (hQ : IsClosed {y | Q y})
    (hR : IsClosed {y | R y}) : IsClosed {y ∈ closure openSquare | P y ∧ Q y ∧ R y} :=
  isClosed_closure.inter (hP.inter (hQ.inter hR))

/-- Exact closure characterization of `openG1 x` for `x ∈ triangleAOD`. -/
theorem closure_openG1_eq {x : ℂ} (hx : x ∈ triangleAOD) :
    closure (openG1 x) = {y ∈ closure openSquare |
      det2 vertexA (pPoint x) y ≤ 0 ∧ 0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im} := by
  obtain ⟨y₀, hy₀⟩ := openG1_nonempty hx
  refine closure_eq_of_combo (fun _ h ↦ ⟨subset_closure h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
    (isClosed_sep3 (isClosed_le (continuous_det2_right_fn _ _) continuous_const)
      (isClosed_le continuous_const (continuous_det2_right_fn _ _))
      (isClosed_le Complex.continuous_im continuous_const)) hy₀
    fun y hy t ht0 ht1 ↦ ⟨mem_openSquare_combo hy.1 hy₀.1 ht0 ht1,
      by rw [det2_combo]; nlinarith [hy.2.1, hy₀.2.1, sub_nonneg.mpr ht1],
      by rw [det2_combo]; nlinarith [hy.2.2.1, hy₀.2.2.1, sub_nonneg.mpr ht1],
      by have him : ((1 - t) • y + t • y₀).im = (1 - t) * y.im + t * y₀.im := by simp [real_smul]
         rw [him]; nlinarith [hy.2.2.2, hy₀.2.2.2, sub_nonneg.mpr ht1]⟩

/-- Exact closure characterization of `openG2 x` for `x ∈ triangleAOD`. -/
theorem closure_openG2_eq {x : ℂ} (hx : x ∈ triangleAOD) :
    closure (openG2 x) = {y ∈ closure openSquare |
      0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0} := by
  obtain ⟨y₀, hy₀⟩ := openG2_nonempty hx
  refine closure_eq_of_combo (fun _ h ↦ ⟨subset_closure h.1, h.2.1.le, h.2.2.le⟩)
    (isClosed_sep2 (isClosed_le continuous_const (continuous_det2_right_fn _ _))
      (isClosed_le (continuous_det2_right_fn _ _) continuous_const)) hy₀
    fun y hy t ht0 ht1 ↦ ⟨mem_openSquare_combo hy.1 hy₀.1 ht0 ht1,
      by rw [det2_combo]; nlinarith [hy.2.1, hy₀.2.1, sub_nonneg.mpr ht1],
      by rw [det2_combo]; nlinarith [hy.2.2, hy₀.2.2, sub_nonneg.mpr ht1]⟩

/-- Exact closure characterization of `openG3 x` for `x ∈ triangleAOD`. -/
theorem closure_openG3_eq {x : ℂ} (hx : x ∈ triangleAOD) :
    closure (openG3 x) = {y ∈ closure openSquare |
      0 ≤ det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im} := by
  obtain ⟨y₀, hy₀⟩ := openG3_nonempty hx
  refine closure_eq_of_combo (fun _ h ↦ ⟨subset_closure h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
    (isClosed_sep3 (isClosed_le continuous_const (continuous_det2_right_fn _ _))
      (isClosed_le (continuous_det2_right_fn _ _) continuous_const)
      (isClosed_le continuous_const Complex.continuous_im)) hy₀
    fun y hy t ht0 ht1 ↦ ⟨mem_openSquare_combo hy.1 hy₀.1 ht0 ht1,
      by rw [det2_combo]; nlinarith [hy.2.1, hy₀.2.1, sub_nonneg.mpr ht1],
      by rw [det2_combo]; nlinarith [hy.2.2.1, hy₀.2.2.1, sub_nonneg.mpr ht1],
      by have him : ((1 - t) • y + t • y₀).im = (1 - t) * y.im + t * y₀.im := by simp [real_smul]
         rw [him]; nlinarith [hy.2.2.2, hy₀.2.2.2, sub_nonneg.mpr ht1]⟩

/-- Exact closure characterization of `openG4 x` for `x ∈ triangleAOD`. -/
theorem closure_openG4_eq {x : ℂ} (hx : x ∈ triangleAOD) :
    closure (openG4 x) = {y ∈ closure openSquare |
      0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0} := by
  obtain ⟨y₀, hy₀⟩ := openG4_nonempty hx
  refine closure_eq_of_combo (fun _ h ↦ ⟨subset_closure h.1, h.2.1.le, h.2.2.le⟩)
    (isClosed_sep2 (isClosed_le continuous_const (continuous_det2_right_fn _ _))
      (isClosed_le (continuous_det2_right_fn _ _) continuous_const)) hy₀
    fun y hy t ht0 ht1 ↦ ⟨mem_openSquare_combo hy.1 hy₀.1 ht0 ht1,
      by rw [det2_combo]; nlinarith [hy.2.1, hy₀.2.1, sub_nonneg.mpr ht1],
      by rw [det2_combo]; nlinarith [hy.2.2, hy₀.2.2, sub_nonneg.mpr ht1]⟩

/-- Inclusion `regionG1 x ⊆ closure (openG1 x)` for `x ∈ triangleAOD`. -/
theorem regionG1_subset_closure_openG1 {x : ℂ} (hx : x ∈ triangleAOD) :
    regionG1 x ⊆ closure (openG1 x) := by
  rw [closure_openG1_eq hx]; exact fun _ h ↦ ⟨subset_closure h.1, h.2⟩
/-- Inclusion `regionG2 x ⊆ closure (openG2 x)` for `x ∈ triangleAOD`. -/
theorem regionG2_subset_closure_openG2 {x : ℂ} (hx : x ∈ triangleAOD) :
    regionG2 x ⊆ closure (openG2 x) := by
  rw [closure_openG2_eq hx]; exact fun _ h ↦ ⟨subset_closure h.1, h.2⟩
/-- Inclusion `regionG3 x ⊆ closure (openG3 x)` for `x ∈ triangleAOD`. -/
theorem regionG3_subset_closure_openG3 {x : ℂ} (hx : x ∈ triangleAOD) :
    regionG3 x ⊆ closure (openG3 x) := by
  rw [closure_openG3_eq hx]; exact fun _ h ↦ ⟨subset_closure h.1, h.2⟩
/-- Inclusion `regionG4 x ⊆ closure (openG4 x)` for `x ∈ triangleAOD`. -/
theorem regionG4_subset_closure_openG4 {x : ℂ} (hx : x ∈ triangleAOD) :
    regionG4 x ⊆ closure (openG4 x) := by
  rw [closure_openG4_eq hx]; exact fun _ h ↦ ⟨subset_closure h.1, h.2⟩

private lemma lemma_l1_tail {x y : ℂ} {D : ℝ} {S : Set ℂ}
    (hsum : Metric.triangularBoundarySum openSquare x y = D)
    (hex : ∃ z ∈ S, dist x z + dist z y = D) :
    Metric.triangularRatioDist openSquare x y = dist x y / D ∧
      ∃ z ∈ S, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y :=
  let ⟨z, hz, hdz⟩ := hex
  ⟨by rw [Metric.triangularRatioDist_def, dist_eq_norm, hsum], z, hz, hdz.trans hsum.symm⟩

/-- **Lemma `l1` on `closure (openG1 x)`**. -/
theorem lemma_l1_closure_openG1 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ closure (openG1 x)) :
    D1 x y ≤ D2 x y ∧ D1 x y ≤ D3 x y ∧ D1 x y ≤ D4 x y ∧
      Metric.triangularBoundarySum openSquare x y = D1 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D1 x y ∧
      ∃ z ∈ sideAD, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y := by
  rw [closure_openG1_eq hx] at hy; rcases hy with ⟨hy_cl, hA, hD, him⟩
  have h12 := D1_le_D2_of_det2_A_nonpos hx hA; have h13 := (D1_le_D3_iff x y).mpr him
  have h14 := D1_le_D4_of_det2_D_nonneg hx hD
  have hsum : Metric.triangularBoundarySum openSquare x y = D1 x y := by
    rw [triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx.1) hy_cl,
      min_eq_left h12, min_eq_left (le_min h13 h14)]
  exact ⟨h12, h13, h14, hsum, lemma_l1_tail hsum
    (exists_mem_sideAD_dist_add_eq (subset_closure hx.1) hy_cl)⟩

/-- **Lemma `l1` on `regionG1 x`**. -/
theorem lemma_l1_G1 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG1 x) :
    D1 x y ≤ D2 x y ∧ D1 x y ≤ D3 x y ∧ D1 x y ≤ D4 x y ∧
      Metric.triangularBoundarySum openSquare x y = D1 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D1 x y ∧
      ∃ z ∈ sideAD, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y :=
  lemma_l1_closure_openG1 hx (regionG1_subset_closure_openG1 hx hy)

/-- **Lemma `l1` on `closure (openG2 x)`**. -/
theorem lemma_l1_closure_openG2 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ closure (openG2 x)) :
    D2 x y ≤ D1 x y ∧ D2 x y ≤ D3 x y ∧ D2 x y ≤ D4 x y ∧
      Metric.triangularBoundarySum openSquare x y = D2 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D2 x y ∧
      ∃ z ∈ sideAB, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y := by
  rw [closure_openG2_eq hx] at hy; rcases hy with ⟨hy_cl, hA, hB⟩
  have h21 := D2_le_D1_of_det2_A_nonneg hx hA; have h23 := D2_le_D3_of_det2_B_nonpos hx hB
  have h24 := (D2_le_D4_iff x y).mpr (x_re_add_y_re_nonpos_of_det2_AB hx hA hB)
  have hsum : Metric.triangularBoundarySum openSquare x y = D2 x y := by
    rw [triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx.1) hy_cl,
      min_eq_right h21, min_eq_left (le_min h23 h24)]
  exact ⟨h21, h23, h24, hsum, lemma_l1_tail hsum
    (exists_mem_sideAB_dist_add_eq (subset_closure hx.1) hy_cl)⟩

/-- **Lemma `l1` on `regionG2 x`**. -/
theorem lemma_l1_G2 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG2 x) :
    D2 x y ≤ D1 x y ∧ D2 x y ≤ D3 x y ∧ D2 x y ≤ D4 x y ∧
      Metric.triangularBoundarySum openSquare x y = D2 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D2 x y ∧
      ∃ z ∈ sideAB, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y :=
  lemma_l1_closure_openG2 hx (regionG2_subset_closure_openG2 hx hy)

/-- **Lemma `l1` on `closure (openG3 x)`**. -/
theorem lemma_l1_closure_openG3 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ closure (openG3 x)) :
    D3 x y ≤ D1 x y ∧ D3 x y ≤ D2 x y ∧ D3 x y ≤ D4 x y ∧
      Metric.triangularBoundarySum openSquare x y = D3 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D3 x y ∧
      ∃ z ∈ sideBC, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y := by
  rw [closure_openG3_eq hx] at hy; rcases hy with ⟨hy_cl, hB, hC, him⟩
  have h31 := (D3_le_D1_iff x y).mpr him; have h32 := D3_le_D2_of_det2_B_nonneg hx hB
  have h34 := D3_le_D4_of_det2_C_nonpos hx hC
  have hsum : Metric.triangularBoundarySum openSquare x y = D3 x y := by
    rw [triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx.1) hy_cl,
      min_eq_left h34, min_eq_right (le_min h31 h32)]
  exact ⟨h31, h32, h34, hsum, lemma_l1_tail hsum
    (exists_mem_sideBC_dist_add_eq (subset_closure hx.1) hy_cl)⟩

/-- **Lemma `l1` on `regionG3 x`**. -/
theorem lemma_l1_G3 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG3 x) :
    D3 x y ≤ D1 x y ∧ D3 x y ≤ D2 x y ∧ D3 x y ≤ D4 x y ∧
      Metric.triangularBoundarySum openSquare x y = D3 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D3 x y ∧
      ∃ z ∈ sideBC, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y :=
  lemma_l1_closure_openG3 hx (regionG3_subset_closure_openG3 hx hy)

/-- **Lemma `l1` on `closure (openG4 x)`**. -/
theorem lemma_l1_closure_openG4 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ closure (openG4 x)) :
    D4 x y ≤ D1 x y ∧ D4 x y ≤ D2 x y ∧ D4 x y ≤ D3 x y ∧
      Metric.triangularBoundarySum openSquare x y = D4 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D4 x y ∧
      ∃ z ∈ sideCD, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y := by
  rw [closure_openG4_eq hx] at hy; rcases hy with ⟨hy_cl, hC, hD⟩
  have h41 := D4_le_D1_of_det2_D_nonpos hx hD
  have h42 := (D4_le_D2_iff x y).mpr (x_re_add_y_re_nonneg_of_det2_CD hx hC hD)
  have h43 := D4_le_D3_of_det2_C_nonneg hx hC
  have hsum : Metric.triangularBoundarySum openSquare x y = D4 x y := by
    rw [triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx.1) hy_cl,
      min_eq_right h43, min_eq_right (le_min h41 h42)]
  exact ⟨h41, h42, h43, hsum, lemma_l1_tail hsum
    (exists_mem_sideCD_dist_add_eq (subset_closure hx.1) hy_cl)⟩

/-- **Lemma `l1` on `regionG4 x`**. -/
theorem lemma_l1_G4 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG4 x) :
    D4 x y ≤ D1 x y ∧ D4 x y ≤ D2 x y ∧ D4 x y ≤ D3 x y ∧
      Metric.triangularBoundarySum openSquare x y = D4 x y ∧
      Metric.triangularRatioDist openSquare x y = dist x y / D4 x y ∧
      ∃ z ∈ sideCD, dist x z + dist z y = Metric.triangularBoundarySum openSquare x y :=
  lemma_l1_closure_openG4 hx (regionG4_subset_closure_openG4 hx hy)

/-! ### 2. Covering of `openSquare` and Tie-Locus Characterization -/

private lemma min_four_cases (a b c d : ℝ) :
    (a ≤ b ∧ a ≤ c ∧ a ≤ d) ∨ (b ≤ a ∧ b ≤ c ∧ b ≤ d) ∨
      (c ≤ a ∧ c ≤ b ∧ c ≤ d) ∨ (d ≤ a ∧ d ≤ b ∧ d ≤ c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rcases le_total a c with hac | hca
    · exact Or.inl ⟨hab, hac, hac.trans hcd⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hca, hca.trans hab, hcd⟩))
  · rcases le_total a d with had | hda
    · exact Or.inl ⟨hab, had.trans hdc, had⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hda, hda.trans hab, hdc⟩))
  · rcases le_total b c with hbc | hcb
    · exact Or.inr (Or.inl ⟨hba, hbc, hbc.trans hcd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hcb.trans hba, hcb, hcd⟩))
  · rcases le_total b d with hbd | hdb
    · exact Or.inr (Or.inl ⟨hba, hbd.trans hdc, hbd⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hdb.trans hba, hdb, hdc⟩))

private lemma region_ineqs_cases {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    (det2 vertexA (pPoint x) y ≤ 0 ∧ 0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im) ∨
    (0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0) ∨
    (0 ≤ det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im) ∨
    (0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0) := by
  rcases min_four_cases (D1 x y) (D2 x y) (D3 x y) (D4 x y) with
    ⟨h12, h13, h14⟩ | ⟨h21, h23, _⟩ | ⟨h31, h32, h34⟩ | ⟨h41, _, h43⟩
  · exact Or.inl ⟨(D1_le_D2_iff_det2_A_nonpos hx y).mp h12,
      not_lt.mp fun hlt ↦ not_le.mpr (D4_lt_D1_of_det2_D_neg hx hlt) h14,
      (D1_le_D3_iff x y).mp h13⟩
  · exact Or.inr (Or.inl ⟨not_lt.mp fun hlt ↦ not_le.mpr (D1_lt_D2_of_det2_A_neg hx hlt) h21,
      (D2_le_D3_iff_det2_B_nonpos hx y).mp h23⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨not_lt.mp fun hlt ↦ not_le.mpr (D2_lt_D3_of_det2_B_neg hx hlt) h32,
        (D3_le_D4_iff_det2_C_nonpos hx y).mp h34, (D3_le_D1_iff x y).mp h31⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨not_lt.mp fun hlt ↦ not_le.mpr (D3_lt_D4_of_det2_C_neg hx hlt) h43,
        (D4_le_D1_iff_det2_D_nonpos hx y).mp h41⟩))

/-- For `x ∈ triangleAOD`, the regions `regionG1 x`..`regionG4 x` cover `openSquare`. -/
theorem openSquare_subset_union_regionG {x : ℂ} (hx : x ∈ triangleAOD) :
    openSquare ⊆ regionG1 x ∪ regionG2 x ∪ regionG3 x ∪ regionG4 x := fun y hy ↦ by
  rcases region_ineqs_cases hx y with h | h | h | h
  exacts [Or.inl (Or.inl (Or.inl ⟨hy, h⟩)), Or.inl (Or.inl (Or.inr ⟨hy, h⟩)),
    Or.inl (Or.inr ⟨hy, h⟩), Or.inr ⟨hy, h⟩]

/-- For `x ∈ triangleAOD`, the closures `closure (openG1 x)`..`closure (openG4 x)` cover
`closure openSquare`. -/
theorem closure_openSquare_subset_union_closure_openG {x : ℂ} (hx : x ∈ triangleAOD) :
    closure openSquare ⊆
      closure (openG1 x) ∪ closure (openG2 x) ∪ closure (openG3 x) ∪ closure (openG4 x) := by
  intro y hy
  rw [closure_openG1_eq hx, closure_openG2_eq hx, closure_openG3_eq hx, closure_openG4_eq hx]
  rcases region_ineqs_cases hx y with h | h | h | h
  exacts [Or.inl (Or.inl (Or.inl ⟨hy, h⟩)), Or.inl (Or.inl (Or.inr ⟨hy, h⟩)),
    Or.inl (Or.inr ⟨hy, h⟩), Or.inr ⟨hy, h⟩]

private lemma collinear_of_norm_add_eq {u v : ℂ} (h : ‖u‖ + ‖v‖ = ‖u + v‖) :
    u.re * v.im = u.im * v.re := by
  have h1 : ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 = ‖u + v‖ ^ 2 := by rw [← h]; ring
  rw [← Complex.normSq_eq_norm_sq u, ← Complex.normSq_eq_norm_sq v,
    ← Complex.normSq_eq_norm_sq (u + v), Complex.normSq_apply, Complex.normSq_apply,
    Complex.normSq_apply] at h1
  have h2 : ‖u‖ * ‖v‖ = u.re * v.re + u.im * v.im := by simp only [add_re, add_im] at h1; linarith
  have h3 : Complex.normSq u * Complex.normSq v = (‖u‖ * ‖v‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring
  rw [Complex.normSq_apply, Complex.normSq_apply, h2] at h3
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- For `x, y ∈ openSquare`, any `z ∈ sideAD` minimizing `dist x z + dist z y = D1 x y` is uniquely
determined and lies in `Set.Ioo (-1) 1`. -/
theorem re_eq_of_mem_sideAD_dist_add_eq {x y z : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hz : z ∈ sideAD) (h : dist x z + dist z y = D1 x y) :
    z.re * (x.im + y.im + 2) = x.re * (y.im + 1) + y.re * (x.im + 1) ∧
      z.re ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hzc : conj z = z + 2 * I :=
    Complex.ext (by simp) (by simp [(mem_sideAD.mp hz).2]; norm_num)
  let yStar : ℂ := conj y - 2 * I
  have hdz : dist z y = dist z yStar := by
    rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (z - y), map_sub, hzc]
    congr 1; simp only [yStar]; ring
  have hcol := collinear_of_norm_add_eq (u := x - z) (v := z - yStar) (by
    rw [show (x - z) + (z - yStar) = x - conj y + 2 * I by simp only [yStar]; ring,
      ← D1_def, ← dist_eq_norm, ← dist_eq_norm, ← hdz, h])
  have hre : z.re * (x.im + y.im + 2) = x.re * (y.im + 1) + y.re * (x.im + 1) := by
    simp only [sub_re, sub_im, conj_re, conj_im, mul_re, mul_im, re_ofNat, im_ofNat, I_re, I_im,
      (mem_sideAD.mp hz).2, yStar] at hcol; linarith
  rw [mem_openSquare] at hx hy
  have hpos : 0 < x.im + y.im + 2 := by linarith [hx.2.1, hy.2.1]
  exact ⟨hre, ⟨by nlinarith [hx.1.1, hy.1.1, hx.2.1, hy.2.1],
    by nlinarith [hx.1.2, hy.1.2, hx.2.1, hy.2.1]⟩⟩

private lemma dist_mul_unit {a : ℂ} (ha : ‖a‖ = 1) (u v : ℂ) :
    dist (a * u) (a * v) = dist u v := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul, dist_eq_norm]

private lemma D2_eq_D1_rot (x y : ℂ) : D2 x y = D1 (I * x) (I * y) := by
  rw [D1_def, D2_def, map_mul, conj_I,
    show I * x - (-I * conj y) + 2 * I = I * (x + conj y + 2) by ring, norm_mul, norm_I, one_mul]
private lemma D3_eq_D1_rot (x y : ℂ) : D3 x y = D1 (-1 * x) (-1 * y) := by
  rw [D1_def, D3_def, map_mul, map_neg, map_one,
    show -1 * x - -1 * conj y + 2 * I = -(x - conj y - 2 * I) by ring, norm_neg]
private lemma D4_eq_D1_rot (x y : ℂ) : D4 x y = D1 (-I * x) (-I * y) := by
  rw [D1_def, D4_def, map_mul, map_neg, conj_I,
    show -I * x - (-(-I) * conj y) + 2 * I = -I * (x + conj y - 2) by ring, norm_mul, norm_neg,
    norm_I, one_mul]

private lemma sideAB_rot {w : ℂ} (hw : w ∈ sideAB) : I * w ∈ sideAD := by
  rw [mem_sideAB] at hw; exact mem_sideAD.mpr ⟨⟨by simp; linarith, by simp; linarith⟩,
    by simp [hw.1]⟩
private lemma sideBC_rot {w : ℂ} (hw : w ∈ sideBC) : -1 * w ∈ sideAD := by
  rw [mem_sideBC] at hw; exact mem_sideAD.mpr ⟨⟨by simp; linarith, by simp; linarith⟩,
    by simp [hw.2]⟩
private lemma sideCD_rot {w : ℂ} (hw : w ∈ sideCD) : -I * w ∈ sideAD := by
  rw [mem_sideCD] at hw; exact mem_sideAD.mpr ⟨⟨by simp; linarith, by simp; linarith⟩,
    by simp [hw.1]⟩
private lemma neg_I_mul_mem_openSquare {u : ℂ} (hu : u ∈ openSquare) : -I * u ∈ openSquare := by
  rw [show -I * u = -(I * u) by ring]; exact neg_mem_openSquare (I_mul_mem_openSquare hu)

/-- Uniqueness on `sideAD` for `x, y ∈ openSquare`. -/
theorem unique_mem_sideAD_dist_add_eq {x y z₁ z₂ : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hz₁ : z₁ ∈ sideAD) (hz₂ : z₂ ∈ sideAD) (h₁ : dist x z₁ + dist z₁ y = D1 x y)
    (h₂ : dist x z₂ + dist z₂ y = D1 x y) : z₁ = z₂ := by
  obtain ⟨he1, _⟩ := re_eq_of_mem_sideAD_dist_add_eq hx hy hz₁ h₁
  obtain ⟨he2, _⟩ := re_eq_of_mem_sideAD_dist_add_eq hx hy hz₂ h₂
  rw [mem_openSquare] at hx hy
  have hpos : 0 < x.im + y.im + 2 := by linarith [hx.2.1, hy.2.1]
  exact Complex.ext (mul_right_cancel₀ hpos.ne' (he1.trans he2.symm))
    ((mem_sideAD.mp hz₁).2.trans (mem_sideAD.mp hz₂).2.symm)

private lemma mem_Ioo_of_side_rot {a : ℂ} (ha : ‖a‖ = 1) {S : Set ℂ} {D : ℂ → ℂ → ℝ}
    (hS : ∀ z ∈ S, a * z ∈ sideAD) (hsq : ∀ u ∈ openSquare, a * u ∈ openSquare)
    (hD : ∀ u v, D u v = D1 (a * u) (a * v)) {x y z : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hz : z ∈ S) (h : dist x z + dist z y = D x y) :
    (a * z).re ∈ Set.Ioo (-1 : ℝ) 1 :=
  (re_eq_of_mem_sideAD_dist_add_eq (hsq x hx) (hsq y hy) (hS z hz)
    (by rw [dist_mul_unit ha, dist_mul_unit ha, ← hD, h])).2

private lemma unique_mem_side_rot {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ = 1) {S : Set ℂ} {D : ℂ → ℂ → ℝ}
    (hS : ∀ z ∈ S, a * z ∈ sideAD) (hsq : ∀ u ∈ openSquare, a * u ∈ openSquare)
    (hD : ∀ u v, D u v = D1 (a * u) (a * v)) {x y z₁ z₂ : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (h₁ : dist x z₁ + dist z₁ y = D x y)
    (h₂ : dist x z₂ + dist z₂ y = D x y) : z₁ = z₂ :=
  mul_left_cancel₀ ha0 (unique_mem_sideAD_dist_add_eq (hsq x hx) (hsq y hy) (hS z₁ hz₁)
    (hS z₂ hz₂) (by rw [dist_mul_unit ha, dist_mul_unit ha, ← hD, h₁])
    (by rw [dist_mul_unit ha, dist_mul_unit ha, ← hD, h₂]))

/-- Interiority `z.im ∈ Set.Ioo (-1) 1` for a minimizer `z ∈ sideAB` (`x, y ∈ openSquare`). -/
theorem im_mem_Ioo_of_mem_sideAB_dist_add_eq {x y z : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hz : z ∈ sideAB) (h : dist x z + dist z y = D2 x y) :
    z.im ∈ Set.Ioo (-1 : ℝ) 1 := by
  have him := mem_Ioo_of_side_rot norm_I (fun _ ↦ sideAB_rot) (fun _ ↦ I_mul_mem_openSquare)
    D2_eq_D1_rot hx hy hz h
  simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, mem_Ioo] at him
  exact ⟨by linarith [him.2], by linarith [him.1]⟩

/-- Uniqueness on `sideAB` for `x, y ∈ openSquare`. -/
theorem unique_mem_sideAB_dist_add_eq {x y z₁ z₂ : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hz₁ : z₁ ∈ sideAB) (hz₂ : z₂ ∈ sideAB) (h₁ : dist x z₁ + dist z₁ y = D2 x y)
    (h₂ : dist x z₂ + dist z₂ y = D2 x y) : z₁ = z₂ :=
  unique_mem_side_rot I_ne_zero norm_I (fun _ ↦ sideAB_rot) (fun _ ↦ I_mul_mem_openSquare)
    D2_eq_D1_rot hx hy hz₁ hz₂ h₁ h₂

/-- Interiority `z.re ∈ Set.Ioo (-1) 1` for a minimizer `z ∈ sideBC` (`x, y ∈ openSquare`). -/
theorem re_mem_Ioo_of_mem_sideBC_dist_add_eq {x y z : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hz : z ∈ sideBC) (h : dist x z + dist z y = D3 x y) :
    z.re ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hre := mem_Ioo_of_side_rot (a := -1) (by simp) (fun _ ↦ sideBC_rot)
    (fun _ hu ↦ by simpa using neg_mem_openSquare hu) D3_eq_D1_rot hx hy hz h
  simp only [neg_mul, one_mul, neg_re, mem_Ioo] at hre
  exact ⟨by linarith [hre.2], by linarith [hre.1]⟩

/-- Uniqueness on `sideBC` for `x, y ∈ openSquare`. -/
theorem unique_mem_sideBC_dist_add_eq {x y z₁ z₂ : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hz₁ : z₁ ∈ sideBC) (hz₂ : z₂ ∈ sideBC) (h₁ : dist x z₁ + dist z₁ y = D3 x y)
    (h₂ : dist x z₂ + dist z₂ y = D3 x y) : z₁ = z₂ :=
  unique_mem_side_rot (neg_ne_zero.mpr one_ne_zero) (by simp) (fun _ ↦ sideBC_rot)
    (fun _ hu ↦ by simpa using neg_mem_openSquare hu) D3_eq_D1_rot hx hy hz₁ hz₂ h₁ h₂

/-- Interiority `z.im ∈ Set.Ioo (-1) 1` for a minimizer `z ∈ sideCD` (`x, y ∈ openSquare`). -/
theorem im_mem_Ioo_of_mem_sideCD_dist_add_eq {x y z : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hz : z ∈ sideCD) (h : dist x z + dist z y = D4 x y) :
    z.im ∈ Set.Ioo (-1 : ℝ) 1 := by
  have him := mem_Ioo_of_side_rot (a := -I) (by simp) (fun _ ↦ sideCD_rot)
    (fun _ ↦ neg_I_mul_mem_openSquare) D4_eq_D1_rot hx hy hz h
  simpa [neg_mul, neg_re, mul_re, I_re, I_im] using him

/-- Uniqueness on `sideCD` for `x, y ∈ openSquare`. -/
theorem unique_mem_sideCD_dist_add_eq {x y z₁ z₂ : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hz₁ : z₁ ∈ sideCD) (hz₂ : z₂ ∈ sideCD) (h₁ : dist x z₁ + dist z₁ y = D4 x y)
    (h₂ : dist x z₂ + dist z₂ y = D4 x y) : z₁ = z₂ :=
  unique_mem_side_rot (neg_ne_zero.mpr I_ne_zero) (by simp) (fun _ ↦ sideCD_rot)
    (fun _ ↦ neg_I_mul_mem_openSquare) D4_eq_D1_rot hx hy hz₁ hz₂ h₁ h₂

private lemma det2_D_qPoint_vertexA_pos {x : ℂ} (hx : x ∈ triangleAOD) :
    0 < det2 vertexD (qPoint x) vertexA := by
  have hx1 := one_sub_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexD_qPoint_eq hx1.ne', vertexA_re, vertexA_im,
    show (1 - x.re) * (1 - (-1)) - (1 + x.im) * (1 + (-1)) = 2 * (1 - x.re) by ring]
  exact mul_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1) (by linarith)

private lemma det2_D_qPoint_pPoint_nonneg {x : ℂ} (hx : x ∈ triangleAOD) :
    0 ≤ det2 vertexD (qPoint x) (pPoint x) := by
  have hx1 := one_sub_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexD_qPoint_eq hx1.ne', pPoint_im]
  refine mul_nonneg (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1).le ?_
  have hpq := pPoint_re_le_qPoint_re hx
  rw [show (1 + x.im) * (1 + -x.im) = 1 - (-x.im) ^ 2 by ring, ← (corollary_cr1 hx).2]
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - (qPoint x).re ≤ 1 - (pPoint x).re) hx1.le]

private lemma det2_A_pPoint_vertexB_pos {x : ℂ} (hx : x ∈ triangleAOD) :
    0 < det2 vertexA (pPoint x) vertexB := by
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexA_pPoint_eq hx1.ne', vertexB_re, vertexB_im,
    show (1 + x.im) * (1 + 1) - (1 + x.re) * (1 + (-1)) = 2 * (1 + x.im) by ring]
  exact mul_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1)
    (by linarith [one_add_im_pos_of_mem_triangleAOD hx])

private lemma det2_B_pPoint_vertexC_pos {x : ℂ} (hx : x ∈ triangleAOD) :
    0 < det2 vertexB (pPoint x) vertexC := by
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexB_pPoint_eq hx1.ne', vertexC_re, vertexC_im,
    show (1 + x.re) * (1 + 1) - (1 - x.im) * (1 - 1) = 2 * (1 + x.re) by ring]
  exact mul_pos (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1) (by linarith)

private lemma det2_B_pPoint_qPoint_nonneg {x : ℂ} (hx : x ∈ triangleAOD) :
    0 ≤ det2 vertexB (pPoint x) (qPoint x) := by
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexB_pPoint_eq hx1.ne', qPoint_im]
  refine mul_nonneg (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1).le ?_
  have hpq := pPoint_re_le_qPoint_re hx
  rw [show (1 - x.im) * (1 - -x.im) = 1 - (-x.im) ^ 2 by ring, ← (corollary_cr1 hx).1]
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + (pPoint x).re ≤ 1 + (qPoint x).re) hx1.le]

private lemma det2_C_qPoint_vertexD_pos {x : ℂ} (hx : x ∈ triangleAOD) :
    0 < det2 vertexC (qPoint x) vertexD := by
  have hx1 := one_sub_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexC_qPoint_eq hx1.ne', vertexD_re, vertexD_im,
    show (1 - x.im) * (1 - (-1)) - (1 - x.re) * (1 - 1) = 2 * (1 - x.im) by ring]
  exact mul_pos (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1)
    (by linarith [one_sub_im_pos_of_mem_triangleAOD hx])

private lemma det2_self_right (a b : ℂ) : det2 a b b = 0 := by simp only [det2_def]; ring

private lemma det2_nonneg_of_segment {a b u v y : ℂ} (hy : y ∈ segment ℝ u v)
    (hu : 0 ≤ det2 a b u) (hv : 0 ≤ det2 a b v) : 0 ≤ det2 a b y := by
  rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [det2_combo]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hu) (mul_nonneg ht0 hv)

private lemma eq_neg_im_of_min_bilinear {a v xre : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : xre ^ 2 ≤ a ^ 2) (h1 : 1 - xre ^ 2 ≤ (1 - a) * (1 + v))
    (h2 : 1 - xre ^ 2 ≤ (1 + a) * (1 - v)) : xre ^ 2 = a ^ 2 ∧ v = a := by
  have hsq : xre ^ 2 = a ^ 2 := by
    linarith [le_min h1 h2, min_bilinear_le_one_sub_im_sq a v ha0 ha1]
  refine ⟨hsq, by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith

private lemma eq_pPoint_of_D2_eq_D4_of_G2 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hA : 0 ≤ det2 vertexA (pPoint x) y) (hB : det2 vertexB (pPoint x) y ≤ 0)
    (h24 : D2 x y = D4 x y) : y = pPoint x := by
  have hyre : y.re = -x.re := by linarith [(D2_eq_D4_iff x y).mp h24]
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexA_pPoint_eq hx1.ne',
    mul_nonneg_left_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1), sub_nonneg] at hA
  rw [det2_vertexB_pPoint_eq hx1.ne',
    mul_nonpos_left_pos (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1), sub_nonpos] at hB
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hsq : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]; exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  have hprod : (1 + x.re) * (1 + y.re) = 1 - x.re ^ 2 := by rw [hyre]; ring
  obtain ⟨hsq_eq, hyim⟩ :=
    eq_neg_im_of_min_bilinear (v := y.im) ha0 ha1 hsq (by linarith) (by linarith)
  exact Complex.ext (by rw [pPoint_re, ← hsq_eq, eq_div_iff hx1.ne', hyre]; ring) hyim

private lemma eq_qPoint_of_D2_eq_D4_of_G4 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hC : 0 ≤ det2 vertexC (qPoint x) y) (hD : det2 vertexD (qPoint x) y ≤ 0)
    (h24 : D2 x y = D4 x y) : y = qPoint x := by
  have hyre : y.re = -x.re := by linarith [(D2_eq_D4_iff x y).mp h24]
  have hx1 := one_sub_re_pos_of_mem_triangleAOD hx
  rw [det2_vertexC_qPoint_eq hx1.ne',
    mul_nonneg_left_pos (div_pos (one_add_im_pos_of_mem_triangleAOD hx) hx1), sub_nonneg] at hC
  rw [det2_vertexD_qPoint_eq hx1.ne',
    mul_nonpos_left_pos (div_pos (one_sub_im_pos_of_mem_triangleAOD hx) hx1), sub_nonpos] at hD
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hsq : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]; exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  have hprod : (1 - x.re) * (1 - y.re) = 1 - x.re ^ 2 := by rw [hyre]; ring
  obtain ⟨hsq_eq, hyim⟩ :=
    eq_neg_im_of_min_bilinear (v := y.im) ha0 ha1 hsq (by linarith) (by linarith)
  exact Complex.ext (by rw [qPoint_re, ← hsq_eq, eq_div_iff hx1.ne', hyre]; ring) hyim

private lemma det2_AD_on_im_neg_im {x y : ℂ} (hx : x ∈ triangleAOD) (him : y.im = -x.im) :
    (det2 vertexA (pPoint x) y ≤ 0 ↔ (pPoint x).re ≤ y.re) ∧
      (0 ≤ det2 vertexD (qPoint x) y ↔ y.re ≤ (qPoint x).re) := by
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx; have hx2 := one_sub_re_pos_of_mem_triangleAOD hx
  have hx3 := one_sub_im_pos_of_mem_triangleAOD hx; have hcr := corollary_cr1 hx
  have hp : (1 + x.im) * (1 + y.im) = 1 - (-x.im) ^ 2 := by rw [him]; ring
  constructor
  · rw [det2_vertexA_pPoint_eq hx1.ne', mul_nonpos_left_pos (div_pos hx3 hx1), sub_nonpos, hp,
      ← hcr.1, mul_le_mul_iff_of_pos_left hx1]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [det2_vertexD_qPoint_eq hx2.ne', mul_nonneg_left_pos (div_pos hx3 hx2), sub_nonneg, hp,
      ← hcr.2, mul_le_mul_iff_of_pos_left hx2]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Five-pair tie characterization of `sigmaUnion x` on `closure openSquare`. -/
theorem mem_sigmaUnion_iff_tie_five {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ closure openSquare) :
    y ∈ sigmaUnion x ↔
      (D1 x y = D2 x y ∧ D1 x y = Metric.triangularBoundarySum openSquare x y) ∨
      (D2 x y = D3 x y ∧ D2 x y = Metric.triangularBoundarySum openSquare x y) ∨
      (D3 x y = D4 x y ∧ D3 x y = Metric.triangularBoundarySum openSquare x y) ∨
      (D4 x y = D1 x y ∧ D4 x y = Metric.triangularBoundarySum openSquare x y) ∨
      (D1 x y = D3 x y ∧ D1 x y = Metric.triangularBoundarySum openSquare x y) := by
  have hmin := triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx.1) hy
  constructor
  · intro hmem; rcases hmem with (((h1 | h2) | h3) | h4) | h5
    · obtain ⟨hdet, him⟩ := (mem_segSigma1_iff_of_mem_closure hx hy).mp h1
      have h12 := (D1_eq_D2_iff_det2_A_eq_zero hx y).mpr hdet
      have h14 := D1_le_D4_of_det2_D_nonneg hx (det2_nonneg_of_segment h1
        (det2_D_qPoint_vertexA_pos hx).le (det2_D_qPoint_pPoint_nonneg hx))
      exact Or.inl ⟨h12, by rw [hmin, min_eq_left h12.le,
        min_eq_left (le_min ((D1_le_D3_iff x y).mpr him) h14)]⟩
    · obtain ⟨hdet, _⟩ := (mem_segSigma2_iff_of_mem_closure hx hy).mp h2
      have h23 := (D2_eq_D3_iff_det2_B_eq_zero hx y).mpr hdet
      have hA := det2_nonneg_of_segment h2 (det2_A_pPoint_vertexB_pos hx).le
        (by rw [det2_self_right])
      exact Or.inr (Or.inl ⟨h23, by rw [hmin, min_eq_right (D2_le_D1_of_det2_A_nonneg hx hA),
        min_eq_left (le_min h23.le ((D2_le_D4_iff x y).mpr
          (x_re_add_y_re_nonpos_of_det2_AB hx hA hdet.le)))]⟩)
    · obtain ⟨hdet, him⟩ := (mem_segSigma3_iff_of_mem_closure hx hy).mp h3
      have h34 := (D3_eq_D4_iff_det2_C_eq_zero hx y).mpr hdet
      have h32 := D3_le_D2_of_det2_B_nonneg hx (det2_nonneg_of_segment h3
        (det2_B_pPoint_vertexC_pos hx).le (det2_B_pPoint_qPoint_nonneg hx))
      exact Or.inr (Or.inr (Or.inl ⟨h34, by rw [hmin, min_eq_left h34.le,
        min_eq_right (le_min ((D3_le_D1_iff x y).mpr him) h32)]⟩))
    · obtain ⟨hdet, _⟩ := (mem_segSigma4_iff_of_mem_closure hx hy).mp h4
      have h41 := (D4_eq_D1_iff_det2_D_eq_zero hx y).mpr hdet
      have hC := det2_nonneg_of_segment h4 (det2_C_qPoint_vertexD_pos hx).le
        (by rw [det2_self_right])
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h41, by
        rw [hmin, min_eq_right (D4_le_D3_of_det2_C_nonneg hx hC),
          min_eq_right (le_min h41.le ((D4_le_D2_iff x y).mpr
            (x_re_add_y_re_nonneg_of_det2_CD hx hC hdet.le)))]⟩)))
    · obtain ⟨hlo, hhi, him⟩ := (mem_segSigma5_iff hx).mp h5
      have had := det2_AD_on_im_neg_im hx him
      have h12 := D1_le_D2_of_det2_A_nonpos hx (had.1.mpr hlo)
      have h14 := D1_le_D4_of_det2_D_nonneg hx (had.2.mpr hhi)
      have h13 := (D1_eq_D3_iff x y).mpr him
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h13, by
        rw [hmin, min_eq_left h12, min_eq_left (le_min h13.le h14)]⟩)))
  · rintro (⟨h12, hm⟩ | ⟨h23, hm⟩ | ⟨h34, hm⟩ | ⟨h41, hm⟩ | ⟨h13, hm⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ((mem_segSigma1_iff_of_mem_closure hx hy).mpr
        ⟨(D1_eq_D2_iff_det2_A_eq_zero hx y).mp h12, (D1_le_D3_iff x y).mp
          (by rw [hm, hmin]; exact min_le_of_right_le (min_le_left _ _))⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ((mem_segSigma2_iff_of_mem_closure hx hy).mpr
        ⟨(D2_eq_D3_iff_det2_B_eq_zero hx y).mp h23, (D3_le_D1_iff x y).mp
          (by rw [← h23, hm, hmin]; exact min_le_of_left_le (min_le_left _ _))⟩))))
    · exact Or.inl (Or.inl (Or.inr ((mem_segSigma3_iff_of_mem_closure hx hy).mpr
        ⟨(D3_eq_D4_iff_det2_C_eq_zero hx y).mp h34, (D3_le_D1_iff x y).mp
          (by rw [hm, hmin]; exact min_le_of_left_le (min_le_left _ _))⟩)))
    · exact Or.inl (Or.inr ((mem_segSigma4_iff_of_mem_closure hx hy).mpr
        ⟨(D4_eq_D1_iff_det2_D_eq_zero hx y).mp h41, (D1_le_D3_iff x y).mp
          (by rw [← h41, hm, hmin]; exact min_le_of_right_le (min_le_left _ _))⟩))
    · have him : y.im = -x.im := (D1_eq_D3_iff x y).mp h13
      have had := det2_AD_on_im_neg_im hx him
      exact Or.inr ((mem_segSigma5_iff hx).mpr
        ⟨had.1.mp ((D1_le_D2_iff_det2_A_nonpos hx y).mp
          (by rw [hm, hmin]; exact min_le_of_left_le (min_le_right _ _))),
         had.2.mp (not_lt.mp fun hlt ↦ not_le.mpr (D4_lt_D1_of_det2_D_neg hx hlt)
          (by rw [hm, hmin]; exact min_le_of_right_le (min_le_right _ _))), him⟩)

/-- **Tie-locus characterization of `sigmaUnion`**: for `x ∈ triangleAOD` and
`y ∈ closure openSquare`, `y ∈ sigmaUnion x` iff two distinct reflection distances among
`D1..D4` both attain `Metric.triangularBoundarySum openSquare x y`. -/
theorem mem_sigmaUnion_iff_tie {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ closure openSquare) :
    y ∈ sigmaUnion x ↔
      ∃ j k : Fin 4, j ≠ k ∧
        ![D1 x y, D2 x y, D3 x y, D4 x y] j = Metric.triangularBoundarySum openSquare x y ∧
        ![D1 x y, D2 x y, D3 x y, D4 x y] k = Metric.triangularBoundarySum openSquare x y := by
  let D : Fin 4 → ℝ := ![D1 x y, D2 x y, D3 x y, D4 x y]
  have hD0 : D 0 = D1 x y := rfl; have hD1 : D 1 = D2 x y := rfl
  have hD2 : D 2 = D3 x y := rfl; have hD3 : D 3 = D4 x y := rfl
  constructor
  · intro hmem
    rcases (mem_sigmaUnion_iff_tie_five hx hy).mp hmem with
      ⟨h12, hm⟩ | ⟨h23, hm⟩ | ⟨h34, hm⟩ | ⟨h41, hm⟩ | ⟨h13, hm⟩
    · exact ⟨0, 1, by decide, hm, h12.symm.trans hm⟩
    · exact ⟨1, 2, by decide, hm, h23.symm.trans hm⟩
    · exact ⟨2, 3, by decide, hm, h34.symm.trans hm⟩
    · exact ⟨3, 0, by decide, hm, h41.symm.trans hm⟩
    · exact ⟨0, 2, by decide, hm, h13.symm.trans hm⟩
  · rintro ⟨j, k, hne, hj, hk⟩
    change D j = _ at hj; change D k = _ at hk
    have hmin := triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx.1) hy
    rw [mem_sigmaUnion_iff_tie_five hx hy]
    fin_cases j <;> fin_cases k <;> dsimp [D] at hj hk <;>
      try (first
        | exact absurd rfl hne | exact Or.inl ⟨hj.trans hk.symm, hj⟩
        | exact Or.inl ⟨hk.trans hj.symm, hk⟩
        | exact Or.inr (Or.inl ⟨hj.trans hk.symm, hj⟩)
        | exact Or.inr (Or.inl ⟨hk.trans hj.symm, hk⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨hj.trans hk.symm, hj⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨hk.trans hj.symm, hk⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj.trans hk.symm, hj⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk.trans hj.symm, hk⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hj.trans hk.symm, hj⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk.trans hj.symm, hk⟩))))
    · have h21 : D2 x y ≤ D1 x y := by rw [hj, hmin]; exact min_le_of_left_le (min_le_left _ _)
      have h23 : D2 x y ≤ D3 x y := by rw [hj, hmin]; exact min_le_of_right_le (min_le_left _ _)
      obtain rfl := eq_pPoint_of_D2_eq_D4_of_G2 hx
        (not_lt.mp fun hlt ↦ not_le.mpr (D1_lt_D2_of_det2_A_neg hx hlt) h21)
        ((D2_le_D3_iff_det2_B_nonpos hx y).mp h23) (hj.trans hk.symm)
      have h12 := (D1_eq_D2_iff_det2_A_eq_zero hx _).mpr (det2_self_right _ _)
      exact Or.inl ⟨h12, h12.trans hj⟩
    · have h43 : D4 x y ≤ D3 x y := by rw [hj, hmin]; exact min_le_of_right_le (min_le_left _ _)
      have h41 : D4 x y ≤ D1 x y := by rw [hj, hmin]; exact min_le_of_left_le (min_le_left _ _)
      obtain rfl := eq_qPoint_of_D2_eq_D4_of_G4 hx
        (not_lt.mp fun hlt ↦ not_le.mpr (D3_lt_D4_of_det2_C_neg hx hlt) h43)
        ((D4_le_D1_iff_det2_D_nonpos hx y).mp h41) (hk.trans hj.symm)
      have h34 := (D3_eq_D4_iff_det2_C_eq_zero hx _).mpr (det2_self_right _ _)
      exact Or.inr (Or.inr (Or.inl ⟨h34, h34.trans hj⟩))

private lemma frontier_minimizer_side {x y z : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hz : z ∈ frontier openSquare) (hdz : dist x z + dist z y =
      Metric.triangularBoundarySum openSquare x y) :
    ∃ j : Fin 4,
      ![D1 x y, D2 x y, D3 x y, D4 x y] j = Metric.triangularBoundarySum openSquare x y ∧
      (j = 0 → z ∈ sideAD) ∧ (j = 1 → z ∈ sideAB) ∧
      (j = 2 → z ∈ sideBC) ∧ (j = 3 → z ∈ sideCD) := by
  have hs := (triangularBoundarySum_openSquare_eq_min hx hy).symm; rw [frontier_openSquare] at hz
  rcases hz with ((h | h) | h) | h
  · exact ⟨0, le_antisymm (hdz ▸ D1_le_dist_add_of_mem_sideAD h)
      (hs ▸ (min_le_left _ _).trans (min_le_left _ _)), fun _ ↦ h, by simp, by simp, by simp⟩
  · exact ⟨1, le_antisymm (hdz ▸ D2_le_dist_add_of_mem_sideAB h)
      (hs ▸ (min_le_left _ _).trans (min_le_right _ _)), by simp, fun _ ↦ h, by simp, by simp⟩
  · exact ⟨2, le_antisymm (hdz ▸ D3_le_dist_add_of_mem_sideBC h)
      (hs ▸ (min_le_right _ _).trans (min_le_left _ _)), by simp, by simp, fun _ ↦ h, by simp⟩
  · exact ⟨3, le_antisymm (hdz ▸ D4_le_dist_add_of_mem_sideCD h)
      (hs ▸ (min_le_right _ _).trans (min_le_right _ _)), by simp, by simp, by simp, fun _ ↦ h⟩

/-- Geometric tie characterization on `openSquare`: for `x ∈ triangleAOD` and `y ∈ openSquare`,
`y ∈ sigmaUnion x` iff `Metric.triangularBoundarySum openSquare x y` is attained at two distinct
boundary points `z₁ ≠ z₂ ∈ frontier openSquare`. -/
theorem mem_sigmaUnion_iff_exists_ne_minimizer {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ openSquare) :
    y ∈ sigmaUnion x ↔
      ∃ z₁ ∈ frontier openSquare, ∃ z₂ ∈ frontier openSquare, z₁ ≠ z₂ ∧
        dist x z₁ + dist z₁ y = Metric.triangularBoundarySum openSquare x y ∧
        dist x z₂ + dist z₂ y = Metric.triangularBoundarySum openSquare x y := by
  have hclx := subset_closure hx.1; have hcly := subset_closure hy
  constructor
  · intro hmem
    rcases (mem_sigmaUnion_iff_tie_five hx hcly).mp hmem with
      ⟨h12, hm⟩ | ⟨h23, hm⟩ | ⟨h34, hm⟩ | ⟨h41, hm⟩ | ⟨h13, hm⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_sideAD_dist_add_eq hclx hcly
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_sideAB_dist_add_eq hclx hcly
      exact ⟨z₁, sideAD_subset_frontier_openSquare hz₁, z₂, sideAB_subset_frontier_openSquare hz₂,
        fun h ↦ by
          have hr := (re_eq_of_mem_sideAD_dist_add_eq hx.1 hy hz₁ hd₁).2
          rw [h] at hr; linarith [(mem_sideAB.mp hz₂).1, hr.1],
        hd₁.trans hm, hd₂.trans (h12.symm.trans hm)⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_sideAB_dist_add_eq hclx hcly
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_sideBC_dist_add_eq hclx hcly
      exact ⟨z₁, sideAB_subset_frontier_openSquare hz₁, z₂, sideBC_subset_frontier_openSquare hz₂,
        fun h ↦ by
          have hi := im_mem_Ioo_of_mem_sideAB_dist_add_eq hx.1 hy hz₁ hd₁
          rw [h] at hi; linarith [(mem_sideBC.mp hz₂).2, hi.2],
        hd₁.trans hm, hd₂.trans (h23.symm.trans hm)⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_sideBC_dist_add_eq hclx hcly
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_sideCD_dist_add_eq hclx hcly
      exact ⟨z₁, sideBC_subset_frontier_openSquare hz₁, z₂, sideCD_subset_frontier_openSquare hz₂,
        fun h ↦ by
          have hr := re_mem_Ioo_of_mem_sideBC_dist_add_eq hx.1 hy hz₁ hd₁
          rw [h] at hr; linarith [(mem_sideCD.mp hz₂).1, hr.2],
        hd₁.trans hm, hd₂.trans (h34.symm.trans hm)⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_sideCD_dist_add_eq hclx hcly
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_sideAD_dist_add_eq hclx hcly
      exact ⟨z₁, sideCD_subset_frontier_openSquare hz₁, z₂, sideAD_subset_frontier_openSquare hz₂,
        fun h ↦ by
          have hi := im_mem_Ioo_of_mem_sideCD_dist_add_eq hx.1 hy hz₁ hd₁
          rw [h] at hi; linarith [(mem_sideAD.mp hz₂).2, hi.1],
        hd₁.trans hm, hd₂.trans (h41.symm.trans hm)⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_sideAD_dist_add_eq hclx hcly
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_sideBC_dist_add_eq hclx hcly
      exact ⟨z₁, sideAD_subset_frontier_openSquare hz₁, z₂, sideBC_subset_frontier_openSquare hz₂,
        fun h ↦ by
          have := (mem_sideAD.mp hz₁).2; have := (mem_sideBC.mp hz₂).2
          rw [h] at *; linarith,
        hd₁.trans hm, hd₂.trans (h13.symm.trans hm)⟩
  · rintro ⟨z₁, hz₁, z₂, hz₂, hne, hd₁, hd₂⟩; rw [mem_sigmaUnion_iff_tie hx hcly]
    obtain ⟨j, hj, hAD₁, hAB₁, hBC₁, hCD₁⟩ := frontier_minimizer_side hx.1 hy hz₁ hd₁
    obtain ⟨k, hk, hAD₂, hAB₂, hBC₂, hCD₂⟩ := frontier_minimizer_side hx.1 hy hz₂ hd₂
    refine ⟨j, k, ?_, hj, hk⟩; rintro rfl; fin_cases j
    · exact hne (unique_mem_sideAD_dist_add_eq hx.1 hy (hAD₁ rfl) (hAD₂ rfl)
        (hd₁.trans hj.symm) (hd₂.trans hk.symm))
    · exact hne (unique_mem_sideAB_dist_add_eq hx.1 hy (hAB₁ rfl) (hAB₂ rfl)
        (hd₁.trans hj.symm) (hd₂.trans hk.symm))
    · exact hne (unique_mem_sideBC_dist_add_eq hx.1 hy (hBC₁ rfl) (hBC₂ rfl)
        (hd₁.trans hj.symm) (hd₂.trans hk.symm))
    · exact hne (unique_mem_sideCD_dist_add_eq hx.1 hy (hCD₁ rfl) (hCD₂ rfl)
        (hd₁.trans hj.symm) (hd₂.trans hk.symm))

/-! ### 3. Strict Separation Along `Σ₁..Σ₄` Away from `p` and `q` -/

/-- **Strict separation along `segSigma1`** away from `pPoint x`. -/
theorem strict_sep_segSigma1 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ segSigma1 x)
    (hne : y ≠ pPoint x) : D1 x y = D2 x y ∧ D1 x y < D3 x y ∧ D1 x y < D4 x y := by
  obtain ⟨hdetA, _⟩ := (mem_segSigma1_iff_of_mem_closure hx
    (segSigma1_subset_closure_openSquare hx hy)).mp hy
  rw [segSigma1_def, segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ hne (by simp [h1])
  have him : ((1 - t) • vertexA + t • pPoint x).im < -x.im := by
    simp [real_smul]; nlinarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).1]
  have hdetD : 0 < det2 vertexD (qPoint x) ((1 - t) • vertexA + t • pPoint x) := by
    rw [det2_combo]; linarith [mul_pos (sub_pos.mpr ht_lt) (det2_D_qPoint_vertexA_pos hx),
      mul_nonneg ht0 (det2_D_qPoint_pPoint_nonneg hx)]
  exact ⟨(D1_eq_D2_iff_det2_A_eq_zero hx _).mpr hdetA,
    (D1_lt_D3_iff x _).mpr him, D1_lt_D4_of_det2_D_pos hx hdetD⟩

/-- **Strict separation along `segSigma2`** away from `pPoint x`. -/
theorem strict_sep_segSigma2 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ segSigma2 x)
    (hne : y ≠ pPoint x) : D2 x y = D3 x y ∧ D2 x y < D1 x y ∧ D2 x y < D4 x y := by
  obtain ⟨hdetB, _⟩ := (mem_segSigma2_iff_of_mem_closure hx
    (segSigma2_subset_closure_openSquare hx hy)).mp hy
  rw [segSigma2_def, segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ hne (by simp [h1])
  have hdetA : 0 < det2 vertexA (pPoint x) ((1 - t) • vertexB + t • pPoint x) := by
    rw [det2_combo, det2_self_right, mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr ht_lt) (det2_A_pPoint_vertexB_pos hx)
  have hsum : x.re + ((1 - t) • vertexB + t • pPoint x).re < 0 := by
    have hp := x_re_add_y_re_nonpos_of_det2_AB hx (by rw [det2_self_right])
      (by rw [det2_self_right])
    have hre : ((1 - t) • vertexB + t • pPoint x).re = (1 - t) * (-1) + t * (pPoint x).re := by
      simp [real_smul]
    rw [hre]; nlinarith [(mem_openSquare.mp hx.1).1.2]
  exact ⟨(D2_eq_D3_iff_det2_B_eq_zero hx _).mpr hdetB,
    D2_lt_D1_of_det2_A_pos hx hdetA, (D2_lt_D4_iff x _).mpr hsum⟩

/-- **Strict separation along `segSigma3`** away from `qPoint x`. -/
theorem strict_sep_segSigma3 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ segSigma3 x)
    (hne : y ≠ qPoint x) : D3 x y = D4 x y ∧ D3 x y < D1 x y ∧ D3 x y < D2 x y := by
  obtain ⟨hdetC, _⟩ := (mem_segSigma3_iff_of_mem_closure hx
    (segSigma3_subset_closure_openSquare hx hy)).mp hy
  rw [segSigma3_def, segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ hne (by simp [h1])
  have him : -x.im < ((1 - t) • vertexC + t • qPoint x).im := by
    simp [real_smul]; nlinarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).2]
  have hdetB : 0 < det2 vertexB (pPoint x) ((1 - t) • vertexC + t • qPoint x) := by
    rw [det2_combo]; linarith [mul_pos (sub_pos.mpr ht_lt) (det2_B_pPoint_vertexC_pos hx),
      mul_nonneg ht0 (det2_B_pPoint_qPoint_nonneg hx)]
  exact ⟨(D3_eq_D4_iff_det2_C_eq_zero hx _).mpr hdetC,
    (D3_lt_D1_iff x _).mpr him, D3_lt_D2_of_det2_B_pos hx hdetB⟩

/-- **Strict separation along `segSigma4`** away from `qPoint x`. -/
theorem strict_sep_segSigma4 {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ segSigma4 x)
    (hne : y ≠ qPoint x) : D4 x y = D1 x y ∧ D4 x y < D2 x y ∧ D4 x y < D3 x y := by
  obtain ⟨hdetD, _⟩ := (mem_segSigma4_iff_of_mem_closure hx
    (segSigma4_subset_closure_openSquare hx hy)).mp hy
  rw [segSigma4_def, segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ hne (by simp [h1])
  have hdetC : 0 < det2 vertexC (qPoint x) ((1 - t) • vertexD + t • qPoint x) := by
    rw [det2_combo, det2_self_right, mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr ht_lt) (det2_C_qPoint_vertexD_pos hx)
  have hsum : 0 < x.re + ((1 - t) • vertexD + t • qPoint x).re := by
    have hq := x_re_add_y_re_nonneg_of_det2_CD hx (by rw [det2_self_right])
      (by rw [det2_self_right])
    have hre : ((1 - t) • vertexD + t • qPoint x).re = (1 - t) * 1 + t * (qPoint x).re := by
      simp [real_smul]
    rw [hre]; nlinarith [one_add_re_pos_of_mem_triangleAOD hx]
  exact ⟨(D4_eq_D1_iff_det2_D_eq_zero hx _).mpr hdetD,
    (D4_lt_D2_iff x _).mpr hsum, D4_lt_D3_of_det2_C_pos hx hdetC⟩

/-! ### 4. Corner Homothety Scaling and `s_K` Invariance -/

/-- Corner homothety centered at `v` with real scale factor `α`: `z ↦ v + α * (z - v)`. -/
def cornerHomothety (v : ℂ) (α : ℝ) (z : ℂ) : ℂ := v + (α : ℂ) * (z - v)

/-- Definitional formula for `cornerHomothety`. -/
theorem cornerHomothety_def (v : ℂ) (α : ℝ) (z : ℂ) :
    cornerHomothety v α z = v + (α : ℂ) * (z - v) := rfl

/-- Explicit form of `cornerHomothety vertexA α z`. -/
theorem cornerHomothety_vertexA_eq (α : ℝ) (z : ℂ) :
    cornerHomothety vertexA α z = (α : ℂ) * (z + (1 + I)) - (1 + I) := by
  rw [cornerHomothety_def, vertexA_def]; ring

/-- Corner homothety at scale `1` is the identity. -/
@[simp] theorem cornerHomothety_one (v z : ℂ) : cornerHomothety v 1 z = z := by
  simp [cornerHomothety_def]

/-- Distance scaling under `cornerHomothety`: `dist (ϕ x) (ϕ y) = |α| * dist x y`. -/
theorem dist_cornerHomothety (v : ℂ) (α : ℝ) (x y : ℂ) :
    dist (cornerHomothety v α x) (cornerHomothety v α y) = |α| * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, cornerHomothety_def, cornerHomothety_def,
    show v + (α : ℂ) * (x - v) - (v + (α : ℂ) * (y - v)) = (α : ℂ) * (x - y) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_cornerHomothety_refl {v c : ℂ} {s : ℝ} (hvc : v + (s : ℂ) * conj v + c = 0)
    {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    ‖cornerHomothety v α x + (s : ℂ) * conj (cornerHomothety v α y) + c‖ =
      α * ‖x + (s : ℂ) * conj y + c‖ := by
  have hid : cornerHomothety v α x + (s : ℂ) * conj (cornerHomothety v α y) + c =
      (α : ℂ) * (x + (s : ℂ) * conj y + c) := by
    rw [cornerHomothety_def, cornerHomothety_def, map_add, map_mul, Complex.conj_ofReal, map_sub]
    linear_combination (1 - (α : ℂ)) * hvc
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]

/-- Exact scaling of `D1` under homothety centered at `vertexA`. -/
theorem D1_cornerHomothety_vertexA {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D1 (cornerHomothety vertexA α x) (cornerHomothety vertexA α y) = α * D1 x y := by
  simpa [D1_def, sub_eq_add_neg] using norm_cornerHomothety_refl (v := vertexA) (c := 2 * I)
    (s := -1) (by simp [vertexA_def]; ring) hα x y

/-- Exact scaling of `D2` under homothety centered at `vertexA`. -/
theorem D2_cornerHomothety_vertexA {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D2 (cornerHomothety vertexA α x) (cornerHomothety vertexA α y) = α * D2 x y := by
  simpa [D2_def] using norm_cornerHomothety_refl (v := vertexA) (c := 2) (s := 1)
    (by simp [vertexA_def]; ring) hα x y

/-- Exact scaling of `D2` under homothety centered at `vertexB`. -/
theorem D2_cornerHomothety_vertexB {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D2 (cornerHomothety vertexB α x) (cornerHomothety vertexB α y) = α * D2 x y := by
  simpa [D2_def] using norm_cornerHomothety_refl (v := vertexB) (c := 2) (s := 1)
    (by simp [vertexB_def]; ring) hα x y

/-- Exact scaling of `D3` under homothety centered at `vertexB`. -/
theorem D3_cornerHomothety_vertexB {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D3 (cornerHomothety vertexB α x) (cornerHomothety vertexB α y) = α * D3 x y := by
  simpa [D3_def, sub_eq_add_neg] using norm_cornerHomothety_refl (v := vertexB) (c := -2 * I)
    (s := -1) (by simp [vertexB_def]; ring) hα x y

/-- Exact scaling of `D3` under homothety centered at `vertexC`. -/
theorem D3_cornerHomothety_vertexC {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D3 (cornerHomothety vertexC α x) (cornerHomothety vertexC α y) = α * D3 x y := by
  simpa [D3_def, sub_eq_add_neg] using norm_cornerHomothety_refl (v := vertexC) (c := -2 * I)
    (s := -1) (by simp [vertexC_def]; ring) hα x y

/-- Exact scaling of `D4` under homothety centered at `vertexC`. -/
theorem D4_cornerHomothety_vertexC {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D4 (cornerHomothety vertexC α x) (cornerHomothety vertexC α y) = α * D4 x y := by
  simpa [D4_def, sub_eq_add_neg] using norm_cornerHomothety_refl (v := vertexC) (c := -2) (s := 1)
    (by simp [vertexC_def]; ring) hα x y

/-- Exact scaling of `D4` under homothety centered at `vertexD`. -/
theorem D4_cornerHomothety_vertexD {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D4 (cornerHomothety vertexD α x) (cornerHomothety vertexD α y) = α * D4 x y := by
  simpa [D4_def, sub_eq_add_neg] using norm_cornerHomothety_refl (v := vertexD) (c := -2) (s := 1)
    (by simp [vertexD_def]; ring) hα x y

/-- Exact scaling of `D1` under homothety centered at `vertexD`. -/
theorem D1_cornerHomothety_vertexD {α : ℝ} (hα : 0 ≤ α) (x y : ℂ) :
    D1 (cornerHomothety vertexD α x) (cornerHomothety vertexD α y) = α * D1 x y := by
  simpa [D1_def, sub_eq_add_neg] using norm_cornerHomothety_refl (v := vertexD) (c := 2 * I)
    (s := -1) (by simp [vertexD_def]; ring) hα x y

/-- Strict inclusion `openSquare ⊂ cornerHomothety v (1 + ε) '' openSquare` (`0 < ε`). -/
theorem openSquare_ssubset_image_cornerHomothety {v : ℂ} (hre : |v.re| = 1) (him : |v.im| = 1)
    {ε : ℝ} (hε : 0 < ε) : openSquare ⊂ cornerHomothety v (1 + ε) '' openSquare := by
  let α : ℝ := 1 + ε; let β : ℝ := α⁻¹
  have hβ0 : 0 < β := inv_pos.mpr (by linarith)
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hαβ : (α : ℂ) * (β : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith : α ≠ 0), Complex.ofReal_one]
  refine ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_openSquare_iff_abs] at hw; let z : ℂ := v + (β : ℂ) * (w - v)
    have hbd : ∀ a b : ℝ, |a| = 1 → |b| < 1 → |(1 - β) * a + β * b| < 1 := fun a b ha hb ↦
      (abs_add_le _ _).trans_lt (by
        rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hβ1), abs_of_pos hβ0]; nlinarith)
    exact ⟨z, mem_openSquare_iff_abs.mpr
      ⟨by rw [show z.re = (1 - β) * v.re + β * w.re by simp [z]; ring]; exact hbd _ _ hre hw.1,
       by rw [show z.im = (1 - β) * v.im + β * w.im by simp [z]; ring]; exact hbd _ _ him hw.2⟩,
      by rw [cornerHomothety_def, show v + (α : ℂ) * (z - v) =
          v + ((α : ℂ) * (β : ℂ)) * (w - v) by simp [z]; ring, hαβ, one_mul]; ring⟩
  · let z₀ : ℂ := ((1 - 2 * β : ℝ) : ℂ) * v
    have hc : |1 - 2 * β| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hm : -v ∈ cornerHomothety v (1 + ε) '' openSquare := ⟨z₀, by
      rw [mem_openSquare_iff_abs, show |z₀.re| = |1 - 2 * β| * |v.re| by simp [z₀, abs_mul],
        show |z₀.im| = |1 - 2 * β| * |v.im| by simp [z₀, abs_mul], hre, him, mul_one]
      exact ⟨hc, hc⟩, by
      rw [cornerHomothety_def, show v + (α : ℂ) * (z₀ - v) = v - 2 * ((α : ℂ) * (β : ℂ)) * v by
          simp only [z₀, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_ofNat]; ring, hαβ]; ring⟩
    rw [← heq, mem_openSquare_iff_abs] at hm
    simp only [neg_re, abs_neg, hre] at hm; linarith [hm.1]

/-- Strict domain inclusion `openSquare ⊂ cornerHomothety vertexA (1 + ε) '' openSquare`. -/
theorem openSquare_ssubset_image_cornerHomothety_vertexA {ε : ℝ} (hε : 0 < ε) :
    openSquare ⊂ cornerHomothety vertexA (1 + ε) '' openSquare :=
  openSquare_ssubset_image_cornerHomothety (by simp) (by simp) hε
/-- Strict domain inclusion `openSquare ⊂ cornerHomothety vertexB (1 + ε) '' openSquare`. -/
theorem openSquare_ssubset_image_cornerHomothety_vertexB {ε : ℝ} (hε : 0 < ε) :
    openSquare ⊂ cornerHomothety vertexB (1 + ε) '' openSquare :=
  openSquare_ssubset_image_cornerHomothety (by simp) (by simp) hε
/-- Strict domain inclusion `openSquare ⊂ cornerHomothety vertexC (1 + ε) '' openSquare`. -/
theorem openSquare_ssubset_image_cornerHomothety_vertexC {ε : ℝ} (hε : 0 < ε) :
    openSquare ⊂ cornerHomothety vertexC (1 + ε) '' openSquare :=
  openSquare_ssubset_image_cornerHomothety (by simp) (by simp) hε
/-- Strict domain inclusion `openSquare ⊂ cornerHomothety vertexD (1 + ε) '' openSquare`. -/
theorem openSquare_ssubset_image_cornerHomothety_vertexD {ε : ℝ} (hε : 0 < ε) :
    openSquare ⊂ cornerHomothety vertexD (1 + ε) '' openSquare :=
  openSquare_ssubset_image_cornerHomothety (by simp) (by simp) hε

private lemma continuous_cornerHomothety_factor (v z : ℂ) :
    Continuous (fun ε : ℝ ↦ cornerHomothety v (1 + ε) z) :=
  continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
    continuous_const)

private lemma continuous_D_refl (v x y c : ℂ) (s : ℝ) : Continuous (fun ε : ℝ ↦
    ‖cornerHomothety v (1 + ε) x + (s : ℂ) * conj (cornerHomothety v (1 + ε) y) + c‖) :=
  (((continuous_cornerHomothety_factor v x).add (continuous_const.mul
    (Complex.continuous_conj.comp (continuous_cornerHomothety_factor v y)))).add
      continuous_const).norm

private lemma homothety_sK_eq_two_min (v : ℂ) {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (Da Db Dc Dd : ℂ → ℂ → ℝ)
    (hperm : ∀ u w, min (min (D1 u w) (D2 u w)) (min (D3 u w) (D4 u w)) =
      min (min (Da u w) (Db u w)) (min (Dc u w) (Dd u w)))
    (hab : Da x y = Db x y) (hac : Da x y < Dc x y) (had : Da x y < Dd x y)
    (hsa : ∀ α : ℝ, 0 ≤ α → Da (cornerHomothety v α x) (cornerHomothety v α y) = α * Da x y)
    (hsb : ∀ α : ℝ, 0 ≤ α → Db (cornerHomothety v α x) (cornerHomothety v α y) = α * Db x y)
    (hc_cont : Continuous (fun ε : ℝ ↦
      Dc (cornerHomothety v (1 + ε) x) (cornerHomothety v (1 + ε) y)))
    (hd_cont : Continuous (fun ε : ℝ ↦
      Dd (cornerHomothety v (1 + ε) x) (cornerHomothety v (1 + ε) y))) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety v (1 + ε) x; let y' := cornerHomothety v (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' =
          Metric.triangularRatioDist openSquare x y := by
  have hca : Continuous (fun ε : ℝ ↦ (1 + ε) * Da x y) := by fun_prop
  have mem0 := fun z (hz : z ∈ openSquare) ↦
    ((continuous_cornerHomothety_factor v z).continuousAt (x := (0 : ℝ))).tendsto.eventually
      (isOpen_openSquare.mem_nhds
        ((by simp : cornerHomothety v (1 + (0 : ℝ)) z = z).symm ▸ hz))
  have lt0 := fun (Dc' : ℝ → ℝ) (hc : Continuous Dc') (h : Da x y < Dc' 0) ↦
    (((hc.sub hca).continuousAt (x := (0 : ℝ))).tendsto.eventually
      (isOpen_Ioi.mem_nhds (sub_pos.mpr (by simpa using h)))).mono fun _ h' ↦ sub_pos.mp h'
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (((mem0 x hx).and (mem0 y hy)).and
      ((lt0 _ hc_cont (by simpa using hac)).and (lt0 _ hd_cont (by simpa using had))))
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hball ε (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) with
    ⟨⟨hx'', hy''⟩, hac', had'⟩
  have hα : 0 < 1 + ε := by linarith [hε.1]
  have hsum : Metric.triangularBoundarySum openSquare x y = Da x y := by
    rw [triangularBoundarySum_openSquare_eq_min hx hy, hperm, ← hab, min_self,
      min_eq_left (le_min hac.le had.le)]
  have hsum' : Metric.triangularBoundarySum openSquare (cornerHomothety v (1 + ε) x)
      (cornerHomothety v (1 + ε) y) = (1 + ε) * Metric.triangularBoundarySum openSquare x y := by
    rw [triangularBoundarySum_openSquare_eq_min hx'' hy'', hperm, hsa (1 + ε) hα.le,
      hsb (1 + ε) hα.le, ← hab, min_self, min_eq_left (le_min hac'.le had'.le), hsum]
  exact ⟨hx'', hy'', hsum', by rw [Metric.triangularRatioDist_def, Metric.triangularRatioDist_def,
    hsum', dist_cornerHomothety, abs_of_pos hα, mul_div_mul_left _ _ hα.ne']⟩

/-- Local `s_K` invariance under `vertexA` homothety when `D1 = D2 < D3, D4`. -/
theorem homothety_sK_eq_of_D1_eq_D2_lt {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (h12 : D1 x y = D2 x y) (h13 : D1 x y < D3 x y) (h14 : D1 x y < D4 x y) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexA (1 + ε) x; let y' := cornerHomothety vertexA (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  homothety_sK_eq_two_min vertexA hx hy D1 D2 D3 D4 (fun _ _ ↦ rfl) h12 h13 h14
    (fun _ hα ↦ D1_cornerHomothety_vertexA hα x y) (fun _ hα ↦ D2_cornerHomothety_vertexA hα x y)
    (by simpa [D3_def, sub_eq_add_neg] using continuous_D_refl vertexA x y (-2 * I) (-1))
    (by simpa [D4_def, sub_eq_add_neg] using continuous_D_refl vertexA x y (-2) 1)

/-- Local `s_K` invariance under `vertexB` homothety when `D2 = D3 < D1, D4`. -/
theorem homothety_sK_eq_of_D2_eq_D3_lt {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (h23 : D2 x y = D3 x y) (h21 : D2 x y < D1 x y) (h24 : D2 x y < D4 x y) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexB (1 + ε) x; let y' := cornerHomothety vertexB (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  homothety_sK_eq_two_min vertexB hx hy D2 D3 D1 D4
    (fun _ _ ↦ by simp only [min_assoc, min_left_comm]) h23 h21 h24
    (fun _ hα ↦ D2_cornerHomothety_vertexB hα x y) (fun _ hα ↦ D3_cornerHomothety_vertexB hα x y)
    (by simpa [D1_def, sub_eq_add_neg] using continuous_D_refl vertexB x y (2 * I) (-1))
    (by simpa [D4_def, sub_eq_add_neg] using continuous_D_refl vertexB x y (-2) 1)

/-- Local `s_K` invariance under `vertexC` homothety when `D3 = D4 < D1, D2`. -/
theorem homothety_sK_eq_of_D3_eq_D4_lt {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (h34 : D3 x y = D4 x y) (h31 : D3 x y < D1 x y) (h32 : D3 x y < D2 x y) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexC (1 + ε) x; let y' := cornerHomothety vertexC (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  homothety_sK_eq_two_min vertexC hx hy D3 D4 D1 D2 (fun _ _ ↦ min_comm _ _) h34 h31 h32
    (fun _ hα ↦ D3_cornerHomothety_vertexC hα x y) (fun _ hα ↦ D4_cornerHomothety_vertexC hα x y)
    (by simpa [D1_def, sub_eq_add_neg] using continuous_D_refl vertexC x y (2 * I) (-1))
    (by simpa [D2_def] using continuous_D_refl vertexC x y 2 1)

/-- Local `s_K` invariance under `vertexD` homothety when `D4 = D1 < D2, D3`. -/
theorem homothety_sK_eq_of_D4_eq_D1_lt {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (h41 : D4 x y = D1 x y) (h42 : D4 x y < D2 x y) (h43 : D4 x y < D3 x y) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexD (1 + ε) x; let y' := cornerHomothety vertexD (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  homothety_sK_eq_two_min vertexD hx hy D4 D1 D2 D3
    (fun _ _ ↦ by simp only [min_comm, min_assoc, min_left_comm]) h41 h42 h43
    (fun _ hα ↦ D4_cornerHomothety_vertexD hα x y) (fun _ hα ↦ D1_cornerHomothety_vertexD hα x y)
    (by simpa [D2_def] using continuous_D_refl vertexD x y 2 1)
    (by simpa [D3_def, sub_eq_add_neg] using continuous_D_refl vertexD x y (-2 * I) (-1))

/-- Local `s_K` invariance along `segSigma1 x ∩ openSquare` away from `pPoint x`. -/
theorem homothety_sK_eq_segSigma1 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ segSigma1 x ∩ openSquare) (hne : y ≠ pPoint x) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexA (1 + ε) x; let y' := cornerHomothety vertexA (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  let h := strict_sep_segSigma1 hx hy.1 hne
  homothety_sK_eq_of_D1_eq_D2_lt hx.1 hy.2 h.1 h.2.1 h.2.2

/-- Local `s_K` invariance along `segSigma2 x ∩ openSquare` away from `pPoint x`. -/
theorem homothety_sK_eq_segSigma2 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ segSigma2 x ∩ openSquare) (hne : y ≠ pPoint x) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexB (1 + ε) x; let y' := cornerHomothety vertexB (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  let h := strict_sep_segSigma2 hx hy.1 hne
  homothety_sK_eq_of_D2_eq_D3_lt hx.1 hy.2 h.1 h.2.1 h.2.2

/-- Local `s_K` invariance along `segSigma3 x ∩ openSquare` away from `qPoint x`. -/
theorem homothety_sK_eq_segSigma3 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ segSigma3 x ∩ openSquare) (hne : y ≠ qPoint x) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexC (1 + ε) x; let y' := cornerHomothety vertexC (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  let h := strict_sep_segSigma3 hx hy.1 hne
  homothety_sK_eq_of_D3_eq_D4_lt hx.1 hy.2 h.1 h.2.1 h.2.2

/-- Local `s_K` invariance along `segSigma4 x ∩ openSquare` away from `qPoint x`. -/
theorem homothety_sK_eq_segSigma4 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ segSigma4 x ∩ openSquare) (hne : y ≠ qPoint x) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety vertexD (1 + ε) x; let y' := cornerHomothety vertexD (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y :=
  let h := strict_sep_segSigma4 hx hy.1 hne
  homothety_sK_eq_of_D4_eq_D1_lt hx.1 hy.2 h.1 h.2.1 h.2.2

end Papers.arxiv_2602_04733
