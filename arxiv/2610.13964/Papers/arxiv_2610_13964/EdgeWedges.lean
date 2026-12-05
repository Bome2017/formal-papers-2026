module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjiang Jiang, "A 0.41275 lower bound for
   the three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13964.EdgeSpindles

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith

/-!
# Face-Edge Flank Sectors and Total Edge-Wedge Volume (`arXiv:2610.13964`, Section 5.3)

Formalization of the radial-projection containment of spherical face-flank sectors in `K`,
cylindrical polar sector integration, and the total exterior edge-wedge volume lower bound
`\eqref{eq:flankfinal}` from Yunjiang Jiang,
*A $0.41275$ lower bound for the three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 452--520).

## Main declarations

- **Spherical triangle flank containment (`Section 5.3`)**:
  `Papers.«arxiv-2610.13964».flank_mem_of_hasConstantWidth`.
- **Edge-wedge volume bounds (`\eqref{eq:flank}`, `\eqref{eq:flankfinal}`)**:
  `Papers.«arxiv-2610.13964».volume_real_inter_edgeWedgeOpen_ge`,
  `Papers.«arxiv-2610.13964».edge_wedges_total_volume_ge`.

## Source correspondence

Source: `Blaschke_Lebesgue_ANALYTIC_FINAL.tex`:
- Section 5.3 (lines 458--476): `flank_mem_of_hasConstantWidth`.
- Section 5.3 (lines 477--520, `\eqref{eq:flank}`, `\eqref{eq:flankfinal}`):
  `volume_real_inter_edgeWedgeOpen_ge`, `edge_wedges_total_volume_ge`.

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma faceEdgeSq_bounds (T : Affine.Simplex ℝ E3 3)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100) (k : Fin 4) :
    (94 / 100 ≤ (faceEdgeSq T k).1 ∧ (faceEdgeSq T k).1 ≤ 1) ∧
      (94 / 100 ≤ (faceEdgeSq T k).2.1 ∧ (faceEdgeSq T k).2.1 ≤ 1) ∧
      (94 / 100 ≤ (faceEdgeSq T k).2.2 ∧ (faceEdgeSq T k).2.2 ≤ 1) ∧
      3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2) ≤
        totalDeficit T.points := by
  have hbound : ∀ m n : Fin 3, m ≠ n →
      1 - ‖(T.faceOpposite k).points m - (T.faceOpposite k).points n‖ ^ 2 ≤
          totalDeficit T.points ∧
        ‖(T.faceOpposite k).points m - (T.faceOpposite k).points n‖ ^ 2 ≤ 1 := by
    intro m n hmn
    have hm : (T.faceOpposite k).points m = T.points (k.succAbove m) := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    have hn : (T.faceOpposite k).points n = T.points (k.succAbove n) := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rw [hm, hn]
    have hne : k.succAbove m ≠ k.succAbove n := Fin.succAbove_right_injective.ne hmn
    have hd1 := edgeDeficit_le_totalDeficit hdiam hne
    rw [edgeDeficit_def] at hd1
    have hd2 : ‖T.points (k.succAbove m) - T.points (k.succAbove n)‖ ^ 2 ≤ 1 := by
      nlinarith [hdiam (k.succAbove m) (k.succAbove n),
        norm_nonneg (T.points (k.succAbove m) - T.points (k.succAbove n))]
    exact ⟨hd1, hd2⟩
  obtain ⟨hb1_lo, hb1_hi⟩ := hbound 1 2 (by decide)
  obtain ⟨hb2_lo, hb2_hi⟩ := hbound 2 0 (by decide)
  obtain ⟨hb3_lo, hb3_hi⟩ := hbound 0 1 (by decide)
  have hsum_le :
      3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2) ≤
        totalDeficit T.points := by
    have he_nn : ∀ a b : Fin 4, ‖T.points a - T.points b‖ ^ 2 ≤ 1 := fun a b ↦ by
      nlinarith [hdiam a b, norm_nonneg (T.points a - T.points b)]
    rw [faceEdgeSq_def, totalDeficit_def]
    simp only [Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.sum_univ_four]
    fin_cases k
    all_goals {
      simp only [Fin.succAbove, Fin.lt_def, Fin.isValue]
      norm_num
      try rw [norm_sub_rev (T.points 2) (T.points 0)]
      try rw [norm_sub_rev (T.points 3) (T.points 0)]
      try rw [norm_sub_rev (T.points 3) (T.points 1)]
      linarith [he_nn 0 1, he_nn 0 2, he_nn 0 3, he_nn 1 2, he_nn 1 3, he_nn 2 3]
    }
  rw [faceEdgeSq_def]
  exact ⟨⟨by linarith, hb1_hi⟩, ⟨by linarith, hb2_hi⟩, ⟨by linarith, hb3_hi⟩, hsum_le⟩

private lemma ball_projection_mem_of_hasConstantWidth {K : ConvexBody E3}
    (hw : K.HasConstantWidth 1) {f₀ : Fin 3 → E3} (hf₀_mem : ∀ m₀ : Fin 3, f₀ m₀ ∈ (K : Set E3))
    {yBall x pProj : E3} (hyBall_vert : ∀ m₀ : Fin 3, ‖f₀ m₀ - yBall‖ ^ 2 = 1)
    (hx_ball_sq : ‖x - yBall‖ ^ 2 ≤ 1)
    {α : Fin 3 → ℝ} (hα0 : ∀ m₀, 0 ≤ α m₀) (hα1 : ∑ m₀, α m₀ = 1)
    (hαp : ∑ m₀, α m₀ • f₀ m₀ = pProj)
    {lamP : ℝ} (hlam_pos : 0 < lamP) (hlam_le : lamP ≤ 1)
    (hray : pProj - yBall = lamP • (x - yBall)) :
    x ∈ (K : Set E3) := by
  change x ∈ K
  rw [hw.mem_iff_forall_dist_le]
  intro y hy
  have hy_vert : ∀ m₀ : Fin 3, ‖y - yBall‖ ^ 2 ≤ 2 * ⟪y - yBall, f₀ m₀ - yBall⟫ := by
    intro m₀
    have hdist_le : ‖(y - yBall) - (f₀ m₀ - yBall)‖ ≤ 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← hw.diam_coe]
      exact Metric.dist_le_diam_of_mem K.isCompact.isBounded hy (hf₀_mem m₀)
    have hdist : ‖(y - yBall) - (f₀ m₀ - yBall)‖ ^ 2 ≤ 1 := by
      nlinarith [hdist_le, norm_nonneg ((y - yBall) - (f₀ m₀ - yBall))]
    rw [norm_sub_sq_real, hyBall_vert m₀] at hdist
    linarith only [hdist]
  have hpProj_ineq : ‖y - yBall‖ ^ 2 ≤ 2 * ⟪y - yBall, pProj - yBall⟫ := by
    have hsum_y : ∑ m₀ : Fin 3, α m₀ • yBall = yBall := by
      rw [← Finset.sum_smul, hα1, one_smul]
    have hsub_p : pProj - yBall = ∑ m₀ : Fin 3, α m₀ • (f₀ m₀ - yBall) := by
      calc pProj - yBall
          = (∑ m₀ : Fin 3, α m₀ • f₀ m₀) - ∑ m₀ : Fin 3, α m₀ • yBall := by
              conv_lhs => rw [← hαp, ← hsum_y]
        _ = ∑ m₀ : Fin 3, (α m₀ • f₀ m₀ - α m₀ • yBall) :=
              (Finset.sum_sub_distrib _ _).symm
        _ = ∑ m₀ : Fin 3, α m₀ • (f₀ m₀ - yBall) := by
              refine Finset.sum_congr rfl fun m₀ _ ↦ (smul_sub _ _ _).symm
    rw [hsub_p, inner_sum, Finset.mul_sum]
    calc ‖y - yBall‖ ^ 2 = ∑ m₀ : Fin 3, α m₀ * ‖y - yBall‖ ^ 2 := by
          rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ ∑ m₀ : Fin 3, 2 * ⟪y - yBall, α m₀ • (f₀ m₀ - yBall)⟫ := by
          refine Finset.sum_le_sum fun m₀ _ ↦ ?_
          rw [real_inner_smul_right]
          nlinarith [hα0 m₀, hy_vert m₀]
  rw [hray, real_inner_smul_right] at hpProj_ineq
  have hx_inner : ‖y - yBall‖ ^ 2 ≤ 2 * ⟪y - yBall, x - yBall⟫ := by
    have hnn : 0 ≤ 2 * ⟪y - yBall, x - yBall⟫ := by
      have h0 : 0 ≤ 2 * (lamP * ⟪y - yBall, x - yBall⟫) := (sq_nonneg _).trans hpProj_ineq
      have h1 : 0 ≤ lamP * (2 * ⟪y - yBall, x - yBall⟫) := by linarith only [h0]
      exact nonneg_of_mul_nonneg_right h1 hlam_pos
    nlinarith [hpProj_ineq, hlam_le, hnn]
  have hxy_sq : ‖x - y‖ ^ 2 ≤ 1 := by
    have h1 : x - y = (x - yBall) - (y - yBall) := by abel
    rw [h1, norm_sub_sq_real, real_inner_comm (y - yBall) (x - yBall)]
    linarith only [hx_ball_sq, hx_inner]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

/-- Spherical triangle radial-projection inclusion in `K` (`Section 5.3`): for `0 ≤ φ ≤ φ_F` and
`0 ≤ t ≤ √(A(φ)^2 + ℓ^2 / 4 - z^2) - A(φ)`, the flank point
`edgeMidpoint T i j + z • e + t • (cos φ • n₁ + sin φ • edgeOrthoNormal T k l)` belongs to `K`.
-/
theorem flank_mem_of_hasConstantWidth {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (T : Affine.Simplex ℝ E3 3) {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) (hverts : ∀ m : Fin 4, T.points m ∈ (K : Set E3))
    {z φ t : ℝ} (hz : |z| ≤ dist (T.points i) (T.points j) / 2)
    (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤
      Real.arctan (Real.sqrt (faceCircumSq T R k - dist (T.points i) (T.points j) ^ 2 / 4) /
      Real.sqrt (1 - faceCircumSq T R k)))
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ Real.sqrt ((Real.sqrt (1 - faceCircumSq T R k) * Real.cos φ +
        Real.sqrt (faceCircumSq T R k - dist (T.points i) (T.points j) ^ 2 / 4) * Real.sin φ) ^ 2 +
        dist (T.points i) (T.points j) ^ 2 / 4 - z ^ 2) -
      (Real.sqrt (1 - faceCircumSq T R k) * Real.cos φ +
        Real.sqrt (faceCircumSq T R k - dist (T.points i) (T.points j) ^ 2 / 4) * Real.sin φ)) :
    edgeMidpoint T i j + z • edgeUnitVec T i j +
        t • (Real.cos φ • faceOutNormal T k + Real.sin φ • edgeOrthoNormal T k l) ∈
      (K : Set E3) := by
  set ℓ := dist (T.points i) (T.points j)
  set q := faceCircumSq T R k
  set h := Real.sqrt (1 - q)
  set kE := Real.sqrt (q - ℓ ^ 2 / 4)
  set m := edgeMidpoint T i j
  set e := edgeUnitVec T i j
  set n₁ := faceOutNormal T k
  set f := -edgeOrthoNormal T k l
  set c₀ := faceCircumcenter T k
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  have hℓ_le : ℓ ≤ 1 := hw.diam_coe ▸ Metric.dist_le_diam_of_mem K.isCompact.isBounded
    (hverts i) (hverts j)
  have hq_lo : 1 / 3 - (3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2)) / 9
    ≤ q := by
    have := faceCircumSq_ge_s_div_three hsph k; linarith
  obtain ⟨⟨ha1_lo, ha1_hi⟩, ⟨ha2_lo, ha2_hi⟩, ⟨ha3_lo, ha3_hi⟩, hτ_le⟩ :=
    faceEdgeSq_bounds T hdiam hD k
  have hq_ge : 31 / 100 ≤ q := by linarith
  have hq_lt : q < 1 := by
    have hq_eq : q = (faceEdgeSq T k).1 * (faceEdgeSq T k).2.1 * (faceEdgeSq T k).2.2 /
        faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 :=
      faceCircumSq_eq_div_faceHeron hsph k
    have ha12_le : (faceEdgeSq T k).1 * (faceEdgeSq T k).2.1 ≤ 1 := by nlinarith
    have ha123_le : (faceEdgeSq T k).1 * (faceEdgeSq T k).2.1 * (faceEdgeSq T k).2.2 ≤ 1 := by
      nlinarith
    have hH_ge : 2 ≤ faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 := by
      rw [faceHeron_def]; nlinarith
    have hH_pos : 0 < faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 := by
      linarith only [hH_ge]
    have hH_gt : (faceEdgeSq T k).1 * (faceEdgeSq T k).2.1 * (faceEdgeSq T k).2.2 <
        faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 := by
      linarith only [ha123_le, hH_ge]
    rw [hq_eq, div_lt_one hH_pos]; exact hH_gt
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith only [hq_lt])
  have hkE_pos : 0 < kE := Real.sqrt_pos.mpr (by nlinarith)
  have hφ_lt_pi2 : φ < Real.pi / 2 := hφ1.trans_lt (Real.arctan_lt_pi_div_two _)
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt_pi2⟩
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  set A := h * Real.cos φ + kE * Real.sin φ
  have hA_pos : 0 < A :=
    add_pos_of_pos_of_nonneg (mul_pos hh_pos hcos_pos) (mul_nonneg hkE_pos.le hsin_nn)
  set yBall := c₀ - h • n₁
  have hc₀_eq : c₀ = m + kE • f :=
    faceCircumcenter_eq_midpoint_add_k T hsph hdiam hD hij hki hkj hli hlj hkl
  have he_norm : ‖e‖ = 1 := norm_edgeUnitVec T hij
  have hn₁_norm : ‖n₁‖ = 1 := norm_faceOutNormal T k
  have hf_norm : ‖f‖ = 1 := by simp [f, norm_edgeOrthoNormal T hkl]
  have hef : ⟪e, f⟫ = 0 := by
    simp only [f, inner_neg_right, neg_eq_zero]
    rw [real_inner_comm]
    exact inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj
  have hen₁ : ⟪e, n₁⟫ = 0 := by
    rw [real_inner_comm]; exact inner_faceOutNormal_edgeUnitVec T hki hkj
  have hfn₁ : ⟪f, n₁⟫ = 0 := by
    simp only [f, inner_neg_left, neg_eq_zero]
    exact inner_edgeOrthoNormal_faceOutNormal T k l
  have hyBall_vert : ∀ m₀ : Fin 3, ‖(T.faceOpposite k).points m₀ - yBall‖ ^ 2 = 1 := by
    intro m₀
    have horth : ⟪(T.faceOpposite k).points m₀ - c₀, n₁⟫ = 0 := by
      rw [inner_sub_left, real_inner_comm n₁ ((T.faceOpposite k).points m₀)]
      dsimp only [c₀, n₁]
      rw [inner_faceOutNormal_faceOpposite_point, faceCircumcenter_def, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_faceOutNormal, one_pow, mul_one, sub_self]
    have hsplit : (T.faceOpposite k).points m₀ - yBall =
        ((T.faceOpposite k).points m₀ - c₀) + h • n₁ := by simp [yBall]; abel
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg hh_pos.le, mul_pow, hn₁_norm, one_pow, mul_one,
      norm_sub_faceCircumcenter_sq hsph k m₀, Real.sq_sqrt (by linarith only [hq_lt])]
    ring
  set x := m + z • e + t • (Real.cos φ • n₁ + Real.sin φ • edgeOrthoNormal T k l)
  have hx_vec : x - yBall = z • e + (t * Real.cos φ + h) • n₁ - (t * Real.sin φ + kE) • f := by
    simp only [x, yBall, hc₀_eq, f]
    module
  have hx_ball_sq : ‖x - yBall‖ ^ 2 ≤ 1 := by
    have hnorm_xyz : ‖x - yBall‖ ^ 2 =
      z ^ 2 + (t * Real.cos φ + h) ^ 2 + (t * Real.sin φ + kE) ^ 2 := by
      rw [hx_vec, norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
        sq_abs, sq_abs, sq_abs, he_norm, hn₁_norm, hf_norm, one_pow, mul_one, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hen₁, inner_add_left,
        real_inner_smul_left, real_inner_smul_right, hef,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm f n₁, hfn₁]
      ring
    have hcross : (t * Real.cos φ + h) ^ 2 + (t * Real.sin φ + kE) ^ 2 =
        (t + A) ^ 2 + (h ^ 2 + kE ^ 2 - A ^ 2) := by
      have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq φ]
      dsimp [A]; linear_combination t ^ 2 * hsc
    have hhk_eq : h ^ 2 + kE ^ 2 = 1 - ℓ ^ 2 / 4 := by
      dsimp [h, kE]
      rw [Real.sq_sqrt (by linarith only [hq_lt]), Real.sq_sqrt (by nlinarith)]
      ring
    have hz_sq : z ^ 2 ≤ ℓ ^ 2 / 4 := by
      rw [← sq_abs]
      calc |z| ^ 2 ≤ (ℓ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
        _ = ℓ ^ 2 / 4 := by ring
    have hz_sqrt_nn : 0 ≤ A ^ 2 + ℓ ^ 2 / 4 - z ^ 2 :=
      sub_nonneg.mpr (hz_sq.trans (le_add_of_nonneg_left (sq_nonneg A)))
    have htA_le : (t + A) ^ 2 ≤ A ^ 2 + ℓ ^ 2 / 4 - z ^ 2 := by
      have h1 : t + A ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) :=
        (add_le_add_left ht1 A).trans_eq (sub_add_cancel _ _)
      calc (t + A) ^ 2 ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg ht0 hA_pos.le) h1 2
        _ = A ^ 2 + ℓ ^ 2 / 4 - z ^ 2 := Real.sq_sqrt hz_sqrt_nn
    calc ‖x - yBall‖ ^ 2
        = z ^ 2 + ((t * Real.cos φ + h) ^ 2 + (t * Real.sin φ + kE) ^ 2) := by
            rw [hnorm_xyz]; ring
      _ = z ^ 2 + ((t + A) ^ 2 + (h ^ 2 + kE ^ 2 - A ^ 2)) := by rw [hcross]
      _ = (t + A) ^ 2 + (1 - ℓ ^ 2 / 4 - A ^ 2 + z ^ 2) := by rw [hhk_eq]; ring
      _ ≤ (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) + (1 - ℓ ^ 2 / 4 - A ^ 2 + z ^ 2) :=
            add_le_add_left htA_le _
      _ = 1 := by ring
  have hden_pos : 0 < h + t * Real.cos φ :=
    add_pos_of_pos_of_nonneg hh_pos (mul_nonneg ht0 hcos_pos.le)
  set lamP := h / (h + t * Real.cos φ)
  have hlam_pos : 0 < lamP := div_pos hh_pos hden_pos
  have hlam_le : lamP ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith only [mul_nonneg ht0 hcos_pos.le])
  set w₂ := lamP * t * Real.sin φ / kE
  set w₁ := 1 - lamP - w₂
  have hw₂_nn : 0 ≤ w₂ :=
    div_nonneg (mul_nonneg (mul_nonneg hlam_pos.le ht0) hsin_nn) hkE_pos.le
  have hw₁_nn : 0 ≤ w₁ := by
    have htan_le : Real.tan φ ≤ kE / h := by
      have h1 := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hφ0, Real.pi_pos], hφ_lt_pi2⟩
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (kE / h)], Real.arctan_lt_pi_div_two _⟩ hφ1
      rwa [Real.tan_arctan] at h1
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos hh_pos] at htan_le
    dsimp [w₁, w₂, lamP]
    have hden : 0 < (h + t * Real.cos φ) * kE := mul_pos hden_pos hkE_pos
    rw [show 1 - h / (h + t * Real.cos φ) - h / (h + t * Real.cos φ) * t * Real.sin φ / kE =
        t * (Real.cos φ * kE - Real.sin φ * h) / ((h + t * Real.cos φ) * kE) by field_simp; ring]
    exact div_nonneg (mul_nonneg ht0 (by linarith only [htan_le])) hden.le
  set pProj := lamP • (m + z • e) + w₁ • c₀ + w₂ • m
  have hpProj_mem : pProj ∈ ((T.faceOpposite k).closedInterior : Set E3) := by
    have hconv : Convex ℝ ((T.faceOpposite k).closedInterior : Set E3) :=
      (T.faceOpposite k).closedSimplex_eq_closedInterior ▸ (T.faceOpposite k).convex_closedSimplex
    have hi_mem : T.points i ∈ ((T.faceOpposite k).closedInterior : Set E3) := by
      obtain ⟨mi, hmi⟩ := Fin.exists_succAbove_eq hki.symm
      have hpt : T.points (k.succAbove mi) = (T.faceOpposite k).points mi := by
        simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      rw [← hmi, hpt, ← (T.faceOpposite k).closedSimplex_eq_closedInterior,
        (T.faceOpposite k).mem_closedSimplex_iff]
      exact ⟨Pi.single mi 1, fun m₀ ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
        by simp, by simp⟩
    have hj_mem : T.points j ∈ ((T.faceOpposite k).closedInterior : Set E3) := by
      obtain ⟨mj, hmj⟩ := Fin.exists_succAbove_eq hkj.symm
      have hpt : T.points (k.succAbove mj) = (T.faceOpposite k).points mj := by
        simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      rw [← hmj, hpt, ← (T.faceOpposite k).closedSimplex_eq_closedInterior,
        (T.faceOpposite k).mem_closedSimplex_iff]
      exact ⟨Pi.single mj 1, fun m₀ ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
        by simp, by simp⟩
    have hm_mem : m ∈ ((T.faceOpposite k).closedInterior : Set E3) := by
      have hm_eq : (1 / 2 : ℝ) • T.points i + (1 / 2 : ℝ) • T.points j = m := by
        dsimp only [m]; rw [edgeMidpoint_def]; module
      rw [← hm_eq]
      exact hconv hi_mem hj_mem (by norm_num) (by norm_num) (by norm_num)
    have hze_mem : m + z • e ∈ ((T.faceOpposite k).closedInterior : Set E3) := by
      have hp_i : T.points i = m - (ℓ / 2) • e := point_i_eq_midpoint_sub T hij
      have hp_j : T.points j = m + (ℓ / 2) • e := point_j_eq_midpoint_add T hij
      have hcombo : m + z • e = (1 / 2 - z / ℓ) • T.points i + (1 / 2 + z / ℓ) • T.points j := by
        have hd : ℓ ≠ 0 := hℓ_pos.ne'
        have h1 : (1 / 2 - z / ℓ) * (ℓ / 2) = ℓ / 4 - z / 2 := by field_simp; ring
        have h2 : (1 / 2 + z / ℓ) * (ℓ / 2) = ℓ / 4 + z / 2 := by field_simp; ring
        simp only [hp_i, hp_j, sub_smul, add_smul, smul_sub, smul_add, smul_smul, h1, h2]
        module
      obtain ⟨hz1, hz2⟩ := abs_le.mp hz
      rw [hcombo]
      refine hconv hi_mem hj_mem ?_ ?_ (by ring)
      · rw [sub_nonneg, div_le_iff₀ hℓ_pos]; linarith only [hz2]
      · have : -1 / 2 ≤ z / ℓ := by rw [le_div_iff₀ hℓ_pos]; linarith only [hz1]
        linarith only [this]
    have hc₀_mem := faceCircumcenter_mem_faceOpposite T hsph hdiam hD k
    have hpw_pos : 0 < lamP + w₁ := add_pos_of_pos_of_nonneg hlam_pos hw₁_nn
    have h12 : (lamP + w₁) • ((lamP / (lamP + w₁)) • (m + z • e) + (w₁ / (lamP + w₁)) • c₀) +
        w₂ • m = pProj := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpw_pos.ne',
        mul_div_cancel₀ _ hpw_pos.ne']
    rw [← h12]
    refine hconv (hconv hze_mem hc₀_mem (div_nonneg hlam_pos.le hpw_pos.le)
      (div_nonneg hw₁_nn hpw_pos.le)
      (by rw [← add_div, div_self hpw_pos.ne'])) hm_mem hpw_pos.le hw₂_nn
      (by dsimp [w₁]; ring)
  have hray : pProj - yBall = lamP • (x - yBall) := by
    have hden1 : h + t * Real.cos φ ≠ 0 := hden_pos.ne'
    have hkE_ne : kE ≠ 0 := hkE_pos.ne'
    dsimp [pProj, w₁, w₂, lamP]
    rw [hx_vec]
    simp only [yBall, hc₀_eq, f]
    ext a
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp; ring
  rw [← (T.faceOpposite k).closedSimplex_eq_closedInterior,
    (T.faceOpposite k).mem_closedSimplex_iff] at hpProj_mem
  obtain ⟨α, hα0, hα1, hαp⟩ := hpProj_mem
  exact ball_projection_mem_of_hasConstantWidth hw
    (fun m₀ ↦ by rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]; exact hverts _)
    hyBall_vert hx_ball_sq hα0 hα1 hαp hlam_pos hlam_le hray

/-! ### 3. Cylindrical polar integration and total edge-wedge volume bound (`Section 5.3`) -/

private lemma flank_angle_lt_half_extDihedralAngle (T : Affine.Simplex ℝ E3 3)
    {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    let ℓ := dist (T.points i) (T.points j)
    let q := faceCircumSq T R k
    0 < Real.arctan (Real.sqrt (q - ℓ ^ 2 / 4) / Real.sqrt (1 - q)) ∧
      Real.arctan (Real.sqrt (q - ℓ ^ 2 / 4) / Real.sqrt (1 - q)) < extDihedralAngle T k l / 2 := by
  intro ℓ q
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  have hℓ_le : ℓ ≤ 1 := by dsimp [ℓ]; rw [dist_eq_norm, norm_sub_rev]; exact hdiam j i
  have hℓ_ge : 94 / 100 ≤ ℓ ^ 2 := by
    have := edgeDeficit_le_totalDeficit hdiam hij
    rw [edgeDeficit_def] at this
    dsimp [ℓ]; rw [dist_eq_norm]; linarith
  set a₁ := (faceEdgeSq T k).1; set a₂ := (faceEdgeSq T k).2.1; set a₃ := (faceEdgeSq T k).2.2
  obtain ⟨ha₁, ha₂, ha₃, _⟩ := faceEdgeSq_bounds T hdiam hD k
  set s := (a₁ + a₂ + a₃) / 3
  have hs_lo : 94 / 100 ≤ s := by dsimp [s]; linarith
  have hs_hi : s ≤ 1 := by dsimp [s]; linarith
  have hH_ge : 29 / 10 * s ^ 2 ≤ faceHeron a₁ a₂ a₃ := by
    have hv1 : (a₁ - s) ^ 2 ≤ (6 / 100) ^ 2 := by nlinarith
    have hv2 : (a₂ - s) ^ 2 ≤ (6 / 100) ^ 2 := by nlinarith
    have hv3 : (a₃ - s) ^ 2 ≤ (6 / 100) ^ 2 := by nlinarith
    have hH_id : faceHeron a₁ a₂ a₃ =
      3 * s ^ 2 - 2 * ((a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2) := by
      rw [faceHeron_def]; dsimp [s]; ring
    nlinarith
  have hamgm : a₁ * a₂ * a₃ ≤ s ^ 3 := by
    have h1 : 0 ≤ ((a₁ + a₂ + a₃) / 2 + 3 * a₃) * (a₁ - a₂) ^ 2 +
        ((a₁ + a₂ + a₃) / 2 + 3 * a₁) * (a₂ - a₃) ^ 2 +
        ((a₁ + a₂ + a₃) / 2 + 3 * a₂) * (a₃ - a₁) ^ 2 := by
      have c1 : 0 ≤ (a₁ + a₂ + a₃) / 2 + 3 * a₃ := by linarith
      have c2 : 0 ≤ (a₁ + a₂ + a₃) / 2 + 3 * a₁ := by linarith
      have c3 : 0 ≤ (a₁ + a₂ + a₃) / 2 + 3 * a₂ := by linarith
      positivity
    have hid : 27 * (s ^ 3 - a₁ * a₂ * a₃) =
        ((a₁ + a₂ + a₃) / 2 + 3 * a₃) * (a₁ - a₂) ^ 2 +
        ((a₁ + a₂ + a₃) / 2 + 3 * a₁) * (a₂ - a₃) ^ 2 +
        ((a₁ + a₂ + a₃) / 2 + 3 * a₂) * (a₃ - a₁) ^ 2 := by
      dsimp [s]; ring
    linarith
  have hH_pos : 0 < faceHeron a₁ a₂ a₃ := by nlinarith
  have hq_le : q ≤ 35 / 100 := by
    rw [show q = faceCircumSq T R k from rfl, faceCircumSq_eq_div_faceHeron hsph k]
    rw [div_le_iff₀ hH_pos]
    calc a₁ * a₂ * a₃ ≤ s ^ 3 := hamgm
      _ ≤ s ^ 2 * 1 := by nlinarith
      _ ≤ (35 / 100) * (29 / 10 * s ^ 2) := by nlinarith
      _ ≤ (35 / 100) * faceHeron a₁ a₂ a₃ := by nlinarith
  have hq_ge : 31 / 100 ≤ q := by
    have h1 := faceCircumSq_ge_s_div_three hsph k
    have hs_lo' :
        94 / 100 ≤ ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2) / 3 :=
      hs_lo
    linarith [show (1 - (3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 +
      (faceEdgeSq T k).2.2)) / 3) / 3 =
      ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2) / 9 by ring]
  have hℓ_sq_le : ℓ ^ 2 ≤ 1 := by nlinarith [hℓ_le, hℓ_pos]
  have hk_pos : 0 < Real.sqrt (q - ℓ ^ 2 / 4) := Real.sqrt_pos.mpr (by linarith)
  have hh_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (by linarith)
  have hdiv_pos : 0 < Real.sqrt (q - ℓ ^ 2 / 4) / Real.sqrt (1 - q) := div_pos hk_pos hh_pos
  refine ⟨Real.arctan_pos.mpr hdiv_pos, ?_⟩
  have hdiv_lt : Real.sqrt (q - ℓ ^ 2 / 4) / Real.sqrt (1 - q) < 3 / 4 := by
    rw [div_lt_iff₀ hh_pos]
    have hsq_lt : q - ℓ ^ 2 / 4 < (3 / 4) ^ 2 * (1 - q) := by linarith
    have hrhs_pos : 0 < (3 / 4) * Real.sqrt (1 - q) := by positivity
    nlinarith [Real.sq_sqrt (show 0 ≤ q - ℓ ^ 2 / 4 by linarith),
      Real.sq_sqrt (show 0 ≤ 1 - q by linarith)]
  have harctan_lt : Real.arctan (Real.sqrt (q - ℓ ^ 2 / 4) / Real.sqrt (1 - q)) < Real.pi / 4 :=
    (Real.arctan_strictMono (by linarith)).trans_eq Real.arctan_one
  have hβ_gt := pi_div_two_lt_extDihedralAngle T hdiam hD hkl
  linarith

private lemma measurableSet_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : α → β} {s : Set α} {t : Set β} (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have heq : s ∩ f ⁻¹' t = Subtype.val '' (s.domRestrict f ⁻¹' t) := by
    ext p; exact ⟨fun ⟨hp, hfp⟩ ↦ ⟨⟨p, hp⟩, hfp, rfl⟩, fun ⟨⟨p, hp⟩, hfp, h⟩ ↦ h ▸ ⟨hp, hfp⟩⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    ((Continuous.measurable hf.domRestrict) ht)

/-- Polar area of an open sector `{(r cos θ, r sin θ) : θ₀ < θ < θ₁, 0 < r < R_prof θ}` in `ℝ × ℝ`
for `-π ≤ θ₀ ≤ θ₁ ≤ π` and continuous nonnegative `R_prof` on `[θ₀, θ₁]`. -/
private lemma volume_polarSector_Ioo {θ₀ θ₁ : ℝ} (hθ_lo : -Real.pi ≤ θ₀) (hθ01 : θ₀ ≤ θ₁)
    (hθ_hi : θ₁ ≤ Real.pi) {R_prof : ℝ → ℝ} (hR_cont : ContinuousOn R_prof (Icc θ₀ θ₁))
    (hR_nn : ∀ θ ∈ Icc θ₀ θ₁, 0 ≤ R_prof θ) :
    volume {p : ℝ × ℝ | ∃ r θ : ℝ, θ₀ < θ ∧ θ < θ₁ ∧ 0 < r ∧ r < R_prof θ ∧
      p = (r * Real.cos θ, r * Real.sin θ)} =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, R_prof θ ^ 2) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ r θ : ℝ, θ₀ < θ ∧ θ < θ₁ ∧ 0 < r ∧ r < R_prof θ ∧
    p = (r * Real.cos θ, r * Real.sin θ)}
  have hmeas_dom : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧ q.1 < R_prof q.2} := by
    have h1 : MeasurableSet ((Ioi (0 : ℝ)) ×ˢ (Ioo θ₀ θ₁)) :=
      measurableSet_Ioi.prod measurableSet_Ioo
    have hcont_pair : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, R_prof q.2))
        ((Set.univ : Set ℝ) ×ˢ Icc θ₀ θ₁) :=
      continuous_fst.continuousOn.prodMk (hR_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2)
    have h2 : MeasurableSet (((Set.univ : Set ℝ) ×ˢ Icc θ₀ θ₁) ∩
        (fun q : ℝ × ℝ ↦ (q.1, R_prof q.2)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2}) :=
      measurableSet_inter_preimage_of_continuousOn hcont_pair
        (MeasurableSet.univ.prod measurableSet_Icc)
        (measurableSet_lt measurable_fst measurable_snd)
    have heq_set : {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧ q.1 < R_prof q.2} =
        ((Ioi (0 : ℝ)) ×ˢ (Ioo θ₀ θ₁)) ∩ (((Set.univ : Set ℝ) ×ˢ Icc θ₀ θ₁) ∩
          (fun q : ℝ × ℝ ↦ (q.1, R_prof q.2)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2}) := by
      ext ⟨r, θ⟩; simp only [mem_inter_iff, prodMk_mem_set_prod_eq, mem_Ioi, mem_Ioo, mem_Icc,
        mem_preimage, mem_univ, true_and, mem_ofPred_eq]
      exact ⟨fun ⟨hθ, hr, hlt⟩ ↦ ⟨⟨hr, hθ⟩, ⟨hθ.1.le, hθ.2.le⟩, hlt⟩,
        fun ⟨⟨hr, hθ⟩, _, hlt⟩ ↦ ⟨hθ, hr, hlt⟩⟩
    rw [heq_set]; exact h1.inter h2
  have hS_meas : MeasurableSet S := by
    have h_eq : S =
      polarCoord.symm '' ({q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧ q.1 < R_prof q.2}) := by
      ext p; simp [S, polarCoord_symm_apply, eq_comm, and_left_comm, and_assoc]
    rw [h_eq]
    have hsub : {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧ q.1 < R_prof q.2} ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨⟨h1, h2⟩, hr0, _⟩
      exact ⟨hr0, hθ_lo.trans_lt h1, h2.trans_le hθ_hi⟩
    rw [polarCoord.symm_image_eq_source_inter_preimage hsub]
    exact measurableSet_inter_preimage_of_continuousOn polarCoord.continuousOn_toFun
      polarCoord.open_source.measurableSet hmeas_dom
  rw [← lintegral_indicator_one hS_meas, ← lintegral_comp_polarCoord_symm]
  have h_ind : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm q) =
        ((Ioo θ₀ θ₁).indicator (fun θ ↦ (Ioo 0 (R_prof θ)).indicator
          (fun r ↦ ENNReal.ofReal r) q.1) q.2) := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ_l, hθ_r⟩
    have hmem : polarCoord.symm (r, θ) ∈ S ↔ θ ∈ Ioo θ₀ θ₁ ∧ r < R_prof θ := by
      constructor
      · rintro ⟨r', θ', hθ'0, hθ'1, hr'0, hr'lt, heq⟩
        have hq' : (r', θ') ∈ polarCoord.target :=
          ⟨hr'0, hθ_lo.trans_lt hθ'0, hθ'1.trans_le hθ_hi⟩
        have h_inv : polarCoord (polarCoord.symm (r', θ')) = (r', θ') := polarCoord.right_inv' hq'
        have h_inv0 : polarCoord (polarCoord.symm (r, θ)) = (r, θ) :=
          polarCoord.right_inv' (show (r, θ) ∈ polarCoord.target from ⟨hr0, hθ_l, hθ_r⟩)
        have h_ap := congrArg polarCoord heq
        rw [h_inv0, ← polarCoord_symm_apply (r', θ'), h_inv] at h_ap
        cases h_ap
        exact ⟨⟨hθ'0, hθ'1⟩, hr'lt⟩
      · rintro ⟨⟨hθ1, hθ2⟩, hrlt⟩
        exact ⟨r, θ, hθ1, hθ2, hr0, hrlt, rfl⟩
    by_cases hθ_in : θ ∈ Ioo θ₀ θ₁
    · rw [indicator_of_mem hθ_in]
      by_cases hr_in : r < R_prof θ
      · rw [indicator_of_mem (hmem.mpr ⟨hθ_in, hr_in⟩),
          indicator_of_mem (show r ∈ Ioo 0 (R_prof θ) from ⟨hr0, hr_in⟩),
          Pi.one_apply, smul_eq_mul, mul_one]
      · rw [indicator_of_notMem (fun h ↦ hr_in (hmem.mp h).2),
          indicator_of_notMem (show r ∉ Ioo 0 (R_prof θ) from fun h ↦ hr_in h.2),
          smul_eq_mul, mul_zero]
    · rw [indicator_of_notMem hθ_in, indicator_of_notMem (fun h ↦ hθ_in (hmem.mp h).1),
        smul_eq_mul, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet h_ind,
    ← lintegral_indicator polarCoord.open_target.measurableSet, Measure.volume_eq_prod]
  change ∫⁻ x : ℝ × ℝ,
      polarCoord.target.indicator (fun q : ℝ × ℝ ↦ (Ioo θ₀ θ₁).indicator
        (fun θ ↦ (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) q.1) q.2) x
        ∂Measure.prod volume volume =
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, R_prof θ ^ 2)
  rw [lintegral_prod]
  swap
  · refine Measurable.aemeasurable ?_
    have h_eq_ind : polarCoord.target.indicator (fun q : ℝ × ℝ ↦ (Ioo θ₀ θ₁).indicator (fun θ ↦
        (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) q.1) q.2) =
        {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧ q.1 < R_prof q.2}.indicator
          (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) := by
      ext ⟨r, θ⟩
      by_cases hθ : θ ∈ Ioo θ₀ θ₁
      · have hθ' : θ₀ < θ ∧ θ < θ₁ := hθ
        by_cases hr0 : 0 < r
        · have hq : (r, θ) ∈ polarCoord.target :=
            ⟨hr0, hθ_lo.trans_lt hθ'.1, hθ'.2.trans_le hθ_hi⟩
          by_cases hr1 : r < R_prof θ
          · rw [indicator_of_mem hq]
            dsimp only
            rw [indicator_of_mem hθ,
              indicator_of_mem (show r ∈ Ioo 0 (R_prof θ) from ⟨hr0, hr1⟩),
              indicator_of_mem (show (r, θ) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
                q.1 < R_prof q.2} from ⟨hθ, hr0, hr1⟩)]
          · rw [indicator_of_mem hq]
            dsimp only
            rw [indicator_of_mem hθ,
              indicator_of_notMem (show r ∉ Ioo 0 (R_prof θ) from fun h ↦ hr1 h.2),
              indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
                q.1 < R_prof q.2} from fun h ↦ hr1 h.2.2)]
        · rw [indicator_of_notMem (show (r, θ) ∉ polarCoord.target from fun h ↦ hr0 h.1),
            indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
              q.1 < R_prof q.2} from fun h ↦ hr0 h.2.1)]
      · rw [indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
          q.1 < R_prof q.2} from fun h ↦ hθ h.1)]
        by_cases hq : (r, θ) ∈ polarCoord.target
        · rw [indicator_of_mem hq]; dsimp only; rw [indicator_of_notMem hθ]
        · rw [indicator_of_notMem hq]
    rw [h_eq_ind]; exact (ENNReal.measurable_ofReal.comp measurable_fst).indicator hmeas_dom
  have h_inner : ∀ r : ℝ,
      ∫⁻ θ : ℝ, polarCoord.target.indicator (fun q : ℝ × ℝ ↦ (Ioo θ₀ θ₁).indicator
        (fun θ ↦ (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) q.1) q.2) (r, θ) =
      ∫⁻ θ in Ioo θ₀ θ₁, (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r := by
    intro r
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioo θ₀ θ₁
    · by_cases hr0 : 0 < r
      · have hq : (r, θ) ∈ polarCoord.target :=
          ⟨hr0, hθ_lo.trans_lt hθ.1, hθ.2.trans_le hθ_hi⟩
        rw [indicator_of_mem hq]
      · rw [indicator_of_mem hθ,
          indicator_of_notMem (show r ∉ Ioo 0 (R_prof θ) from fun h ↦ hr0 h.1)]
        by_cases hq : (r, θ) ∈ polarCoord.target
        · rw [indicator_of_mem hq]
          dsimp only
          rw [indicator_of_mem hθ,
            indicator_of_notMem (show r ∉ Ioo 0 (R_prof θ) from fun h ↦ hr0 h.1)]
        · rw [indicator_of_notMem hq]
    · rw [indicator_of_notMem hθ]
      by_cases hq : (r, θ) ∈ polarCoord.target
      · rw [indicator_of_mem hq]
        dsimp only
        rw [indicator_of_notMem hθ]
      · rw [indicator_of_notMem hq]
  have h_eq_uncurry : Function.uncurry (fun r θ : ℝ ↦ (Ioo θ₀ θ₁).indicator
      (fun θ ↦ (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r) θ) =
      {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧ q.1 < R_prof q.2}.indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) := by
    ext ⟨r, θ⟩
    dsimp only [Function.uncurry]
    by_cases hθ : θ ∈ Ioo θ₀ θ₁
    · rw [indicator_of_mem hθ]
      by_cases hr0 : 0 < r
      · by_cases hr1 : r < R_prof θ
        · rw [indicator_of_mem (show r ∈ Ioo 0 (R_prof θ) from ⟨hr0, hr1⟩),
            indicator_of_mem (show (r, θ) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
              q.1 < R_prof q.2} from ⟨hθ, hr0, hr1⟩)]
        · rw [indicator_of_notMem (show r ∉ Ioo 0 (R_prof θ) from fun h ↦ hr1 h.2),
            indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
              q.1 < R_prof q.2} from fun h ↦ hr1 h.2.2)]
      · rw [indicator_of_notMem (show r ∉ Ioo 0 (R_prof θ) from fun h ↦ hr0 h.1),
          indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
            q.1 < R_prof q.2} from fun h ↦ hr0 h.2.1)]
    · rw [indicator_of_notMem hθ,
        indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.2 ∈ Ioo θ₀ θ₁ ∧ 0 < q.1 ∧
          q.1 < R_prof q.2} from fun h ↦ hθ h.1)]
  simp_rw [h_inner, ← lintegral_indicator measurableSet_Ioo]
  rw [lintegral_lintegral_swap
    (h_eq_uncurry ▸
      ((ENNReal.measurable_ofReal.comp measurable_fst).indicator hmeas_dom).aemeasurable)]
  have h_pull : ∀ θ : ℝ,
      (∫⁻ r : ℝ, (Ioo θ₀ θ₁).indicator
        (fun θ ↦ (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r) θ) =
      (Ioo θ₀ θ₁).indicator
        (fun θ ↦ ∫⁻ r : ℝ, (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r) θ := by
    intro θ
    by_cases hθ : θ ∈ Ioo θ₀ θ₁ <;> simp [hθ]
  have h_radial : ∀ θ ∈ Ioo θ₀ θ₁,
      ∫⁻ r : ℝ, (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r =
        ENNReal.ofReal ((1 / 2 : ℝ) * R_prof θ ^ 2) := by
    intro θ hθ
    have hnn := hR_nn θ ⟨hθ.1.le, hθ.2.le⟩
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x * x / 2) (id x) x := fun x ↦ by
      convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1
      · ext y; rfl
      · dsimp [id]; ring
    rw [lintegral_indicator measurableSet_Ioo]
    change ∫⁻ a in Ioo 0 (R_prof θ), ENNReal.ofReal (id a) = _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (IntegrableOn.mono_set (continuous_id.intervalIntegrable 0 (R_prof θ)).1 Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hr.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hnn,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (continuous_id.intervalIntegrable 0 (R_prof θ))]
    congr 1; ring
  have hsq_cont : ContinuousOn (fun θ : ℝ ↦ (1 / 2 : ℝ) * R_prof θ ^ 2) (Icc θ₀ θ₁) :=
    continuousOn_const.mul (hR_cont.pow 2)
  have h_pull' : (∫⁻ θ : ℝ, ∫⁻ r : ℝ, (Ioo θ₀ θ₁).indicator
        (fun θ ↦ (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r) θ) =
      ∫⁻ θ in Ioo θ₀ θ₁, ∫⁻ r : ℝ, (Ioo 0 (R_prof θ)).indicator (fun r ↦ ENNReal.ofReal r) r := by
    simp_rw [h_pull]
    exact lintegral_indicator measurableSet_Ioo _
  rw [h_pull', setLIntegral_congr_fun measurableSet_Ioo h_radial,
    ← ofReal_integral_eq_lintegral_ofReal
      (IntegrableOn.mono_set (hsq_cont.intervalIntegrable_of_Icc hθ01).1 Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ01,
    intervalIntegral.integral_const_mul]

private noncomputable def cylSector (ℓ θ₀ θ₁ : ℝ) (R_prof : ℝ → ℝ → ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 ∈ Ioo (-ℓ / 2) (ℓ / 2) ∧ ∃ r θ : ℝ, θ₀ < θ ∧ θ < θ₁ ∧ 0 < r ∧ r < R_prof p.1 θ ∧
    p.2 = (r * Real.cos θ, r * Real.sin θ)}

private lemma integrableOn_intervalIntegral_sq {a b c d : ℝ} (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun x : ℝ ↦ ∫ y in c..d, F x y ^ 2) (Icc a b) := by
  have hsq_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2 ^ 2) (Icc a b ×ˢ Icc c d) :=
    hF_cont.pow 2
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hsq_cont
  have h_aesm_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ F q.1 q.2 ^ 2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hsq_cont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have h_aesm : AEStronglyMeasurable (fun x : ℝ ↦ ∫ y in c..d, F x y ^ 2)
      (volume.restrict (Icc a b)) := by
    have h_eq : (fun x : ℝ ↦ ∫ y in c..d, F x y ^ 2) =
        fun x : ℝ ↦ ∫ y in Icc c d, F x y ^ 2 := by
      ext x; rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
    rw [h_eq]; exact h_aesm_prod.integral_prod_right'
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  refine Integrable.of_bound h_aesm (M * |d - c|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
    hM (x, y) ⟨hx, Ioc_subset_Icc_self (by rwa [uIoc_of_le hcd] at hy)⟩

private lemma volume_cylSector {ℓ θ₀ θ₁ : ℝ} (hℓ : 0 ≤ ℓ) (hθ_lo : -Real.pi ≤ θ₀)
    (hθ01 : θ₀ ≤ θ₁) (hθ_hi : θ₁ ≤ Real.pi) {R_prof : ℝ → ℝ → ℝ}
    (hR_cont : ContinuousOn (fun q : ℝ × ℝ ↦ R_prof q.1 q.2) (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc θ₀ θ₁))
    (hR_nn : ∀ z ∈ Icc (-ℓ / 2) (ℓ / 2), ∀ θ ∈ Icc θ₀ θ₁, 0 ≤ R_prof z θ) :
    MeasurableSet (cylSector ℓ θ₀ θ₁ R_prof) ∧
      volume (cylSector ℓ θ₀ θ₁ R_prof) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, ∫ z in (-ℓ / 2)..(ℓ / 2), R_prof z θ ^ 2) := by
  let D_dom : Set ((ℝ × ℝ) × ℝ) :=
    ((Ioo (-ℓ / 2) (ℓ / 2) ×ˢ Ioo θ₀ θ₁) ×ˢ Ioi (0 : ℝ)) ∩
      (((Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc θ₀ θ₁) ×ˢ (Set.univ : Set ℝ)) ∩
        (fun x : (ℝ × ℝ) × ℝ ↦ (x.2, R_prof x.1.1 x.1.2)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2})
  have hD_meas : MeasurableSet D_dom := by
    have hcont_pair : ContinuousOn (fun x : (ℝ × ℝ) × ℝ ↦ (x.2, R_prof x.1.1 x.1.2))
        ((Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc θ₀ θ₁) ×ˢ (Set.univ : Set ℝ)) :=
      continuous_snd.continuousOn.prodMk (hR_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1)
    exact ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioi).inter
      (measurableSet_inter_preimage_of_continuousOn hcont_pair
        ((measurableSet_Icc.prod measurableSet_Icc).prod MeasurableSet.univ)
        (measurableSet_lt measurable_fst measurable_snd))
  let hMap : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun x ↦ (x.1.1, polarCoord.symm (x.2, x.1.2))
  let hInv : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun p ↦ ((p.1, (polarCoord p.2).2), (polarCoord p.2).1)
  have hcyl_eq : cylSector ℓ θ₀ θ₁ R_prof = hMap '' D_dom := by
    ext ⟨z, u, w⟩
    simp only [cylSector, D_dom, hMap, mem_image, mem_inter_iff, mem_Ioo, mem_preimage,
      mem_ofPred_eq, polarCoord_symm_apply]
    constructor
    · rintro ⟨hz, r, θ, hθ1, hθ2, hr0, hr1, heq⟩
      exact ⟨((z, θ), r), ⟨⟨⟨hz, ⟨hθ1, hθ2⟩⟩, hr0⟩,
        ⟨⟨⟨hz.1.le, hz.2.le⟩, ⟨hθ1.le, hθ2.le⟩⟩, trivial⟩, hr1⟩, Prod.ext rfl heq.symm⟩
    · rintro ⟨⟨⟨z', θ⟩, r⟩, ⟨⟨⟨hz, ⟨hθ1, hθ2⟩⟩, hr0⟩, _, hr1⟩, heq⟩
      have hz_eq : z' = z := congrArg Prod.fst heq
      have huw_eq : (r * Real.cos θ, r * Real.sin θ) = (u, w) := congrArg Prod.snd heq
      subst hz_eq
      exact ⟨hz, r, θ, hθ1, hθ2, hr0, hr1, huw_eq.symm⟩
  have hmeas_cyl : MeasurableSet (cylSector ℓ θ₀ θ₁ R_prof) := by
    rw [hcyl_eq]
    have h_eq_pre : hMap '' D_dom =
        {p : ℝ × (ℝ × ℝ) | p.2 ∈ polarCoord.source} ∩ hInv ⁻¹' D_dom := by
      ext ⟨z, u, w⟩
      simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq, hMap, hInv]
      constructor
      · rintro ⟨⟨⟨z', θ⟩, r⟩, hx, heq⟩
        have hθ_mem : θ ∈ Ioo θ₀ θ₁ := hx.1.1.2
        have hr0 : 0 < r := hx.1.2
        have hq : (r, θ) ∈ polarCoord.target :=
          ⟨hr0, hθ_lo.trans_lt hθ_mem.1, hθ_mem.2.trans_le hθ_hi⟩
        have hp_eq : (u, w) = polarCoord.symm (r, θ) := (congrArg Prod.snd heq).symm
        have hz_eq : z' = z := congrArg Prod.fst heq
        subst hz_eq
        refine ⟨hp_eq ▸ polarCoord.map_target hq, ?_⟩
        have h_inv : polarCoord (polarCoord.symm (r, θ)) = (r, θ) := polarCoord.right_inv' hq
        rw [hp_eq, h_inv]
        exact hx
      · rintro ⟨hsrc, hinv⟩
        refine ⟨((z, (polarCoord (u, w)).2), (polarCoord (u, w)).1), hinv, ?_⟩
        ext
        · rfl
        · exact congrArg Prod.fst (polarCoord.left_inv' hsrc)
        · exact congrArg Prod.snd (polarCoord.left_inv' hsrc)
    rw [h_eq_pre]
    have hsrc_open : IsOpen {p : ℝ × (ℝ × ℝ) | p.2 ∈ polarCoord.source} :=
      polarCoord.open_source.preimage continuous_snd
    have hinv_cont : ContinuousOn hInv {p : ℝ × (ℝ × ℝ) | p.2 ∈ polarCoord.source} := by
      refine ContinuousOn.prodMk (ContinuousOn.prodMk continuous_fst.continuousOn ?_) ?_
      · exact continuous_snd.comp_continuousOn
          (polarCoord.continuousOn_toFun.comp continuous_snd.continuousOn fun _ hp ↦ hp)
      · exact continuous_fst.comp_continuousOn
          (polarCoord.continuousOn_toFun.comp continuous_snd.continuousOn fun _ hp ↦ hp)
    exact measurableSet_inter_preimage_of_continuousOn hinv_cont hsrc_open.measurableSet hD_meas
  refine ⟨hmeas_cyl, ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_cyl]
  have hslice : ∀ z ∈ Ioo (-ℓ / 2) (ℓ / 2),
      volume (Prod.mk z ⁻¹' cylSector ℓ θ₀ θ₁ R_prof) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, R_prof z θ ^ 2) := by
    intro z hz
    have hpre : Prod.mk z ⁻¹' cylSector ℓ θ₀ θ₁ R_prof =
        {p : ℝ × ℝ | ∃ r θ : ℝ, θ₀ < θ ∧ θ < θ₁ ∧ 0 < r ∧ r < R_prof z θ ∧
          p = (r * Real.cos θ, r * Real.sin θ)} := by
      ext p; simp only [mem_preimage, cylSector, mem_ofPred_eq]; exact and_iff_right hz
    rw [hpre]
    exact volume_polarSector_Ioo hθ_lo hθ01 hθ_hi
      (hR_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨⟨hz.1.le, hz.2.le⟩, hθ⟩)
      (fun θ hθ ↦ hR_nn z ⟨hz.1.le, hz.2.le⟩ θ hθ)
  have h_out : (∫⁻ z : ℝ, volume (Prod.mk z ⁻¹' cylSector ℓ θ₀ θ₁ R_prof)) =
      ∫⁻ z in Ioo (-ℓ / 2) (ℓ / 2),
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, R_prof z θ ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Ioo (-ℓ / 2) (ℓ / 2)
    · rw [indicator_of_mem hz, hslice z hz]
    · have hempty : Prod.mk z ⁻¹' cylSector ℓ θ₀ θ₁ R_prof = ∅ := by
        ext p; simp only [mem_preimage, mem_empty_iff_false, iff_false, cylSector]
        rintro ⟨h1, _⟩; exact hz h1
      rw [indicator_of_notMem hz, hempty, measure_empty]
  have hsq_cont : ContinuousOn (fun q : ℝ × ℝ ↦ R_prof q.1 q.2 ^ 2)
      (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc θ₀ θ₁) := hR_cont.pow 2
  have h_int_ioo : IntegrableOn (fun z : ℝ ↦ (1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, R_prof z θ ^ 2)
      (Ioo (-ℓ / 2) (ℓ / 2)) :=
    IntegrableOn.mono_set
      ((integrableOn_intervalIntegral_sq hθ01 hR_cont).const_mul (1 / 2 : ℝ))
      Ioo_subset_Icc_self
  have hℓ_neg : -ℓ / 2 ≤ ℓ / 2 := by linarith
  rw [h_out, ← ofReal_integral_eq_lintegral_ofReal h_int_ioo
    (ae_restrict_of_forall_mem measurableSet_Ioo fun z _ ↦
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hθ01 fun θ _ ↦ sq_nonneg _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hℓ_neg,
    intervalIntegral.integral_const_mul]
  congr 1
  have h_fub : (∫ z in (-ℓ / 2)..(ℓ / 2), ∫ θ in θ₀..θ₁, R_prof z θ ^ 2) =
      ∫ θ in θ₀..θ₁, ∫ z in (-ℓ / 2)..(ℓ / 2), R_prof z θ ^ 2 := by
    rw [intervalIntegral.integral_of_le hℓ_neg, intervalIntegral.integral_of_le hθ01]
    simp_rw [intervalIntegral.integral_of_le hθ01, intervalIntegral.integral_of_le hℓ_neg]
    have h_ae : (∫ z in Ioc (-ℓ / 2) (ℓ / 2), ∫ θ in Ioc θ₀ θ₁, R_prof z θ ^ 2) =
        ∫ z in Icc (-ℓ / 2) (ℓ / 2), ∫ θ in Icc θ₀ θ₁, R_prof z θ ^ 2 := by
      simp_rw [← integral_Icc_eq_integral_Ioc]
    have h_ae2 : (∫ θ in Ioc θ₀ θ₁, ∫ z in Ioc (-ℓ / 2) (ℓ / 2), R_prof z θ ^ 2) =
        ∫ θ in Icc θ₀ θ₁, ∫ z in Icc (-ℓ / 2) (ℓ / 2), R_prof z θ ^ 2 := by
      simp_rw [← integral_Icc_eq_integral_Ioc]
    rw [h_ae, h_ae2]
    have hint_prod : Integrable (fun q : ℝ × ℝ ↦ R_prof q.1 q.2 ^ 2)
        ((volume.restrict (Icc (-ℓ / 2) (ℓ / 2))).prod (volume.restrict (Icc θ₀ θ₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hsq_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [h_fub]

private lemma faceCircumSq_lt_one (T : Affine.Simplex ℝ E3 3)
    {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    (m : Fin 4) :
    faceCircumSq T R m < 1 := by
  obtain ⟨⟨ha1_lo, ha1_hi⟩, ⟨ha2_lo, ha2_hi⟩, ⟨ha3_lo, ha3_hi⟩, _⟩ :=
    faceEdgeSq_bounds T hdiam hD m
  have hq_eq : faceCircumSq T R m =
      (faceEdgeSq T m).1 * (faceEdgeSq T m).2.1 * (faceEdgeSq T m).2.2 /
        faceHeron (faceEdgeSq T m).1 (faceEdgeSq T m).2.1 (faceEdgeSq T m).2.2 :=
    faceCircumSq_eq_div_faceHeron hsph m
  have ha12_le : (faceEdgeSq T m).1 * (faceEdgeSq T m).2.1 ≤ 1 := by nlinarith
  have ha123_le : (faceEdgeSq T m).1 * (faceEdgeSq T m).2.1 * (faceEdgeSq T m).2.2 ≤ 1 := by
    nlinarith
  have hH_ge : 2 ≤ faceHeron (faceEdgeSq T m).1 (faceEdgeSq T m).2.1 (faceEdgeSq T m).2.2 := by
    rw [faceHeron_def]; nlinarith
  have hH_pos : 0 < faceHeron (faceEdgeSq T m).1 (faceEdgeSq T m).2.1 (faceEdgeSq T m).2.2 := by
    linarith only [hH_ge]
  have hH_gt : (faceEdgeSq T m).1 * (faceEdgeSq T m).2.1 * (faceEdgeSq T m).2.2 <
      faceHeron (faceEdgeSq T m).1 (faceEdgeSq T m).2.1 (faceEdgeSq T m).2.2 := by
    linarith only [ha123_le, hH_ge]
  rw [hq_eq, div_lt_one hH_pos]; exact hH_gt

private lemma tZero_le_flankProfile (T : Affine.Simplex ℝ E3 3)
    {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    {i j m : Fin 4} (hij : i ≠ j)
    {z φ : ℝ}
    (hz : z ∈ Icc (-dist (T.points i) (T.points j) / 2) (dist (T.points i) (T.points j) / 2))
    (hφ0 : 0 ≤ φ) (hφ_pi2 : φ ≤ Real.pi / 2) :
    let ℓ := dist (T.points i) (T.points j)
    let q := faceCircumSq T R m
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    tZero ℓ z ≤ Real.sqrt ((h * Real.cos φ + k * Real.sin φ) ^ 2 + ℓ ^ 2 / 4 - z ^ 2) -
      (h * Real.cos φ + k * Real.sin φ) := by
  intro ℓ q h k
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  have hℓ_le : ℓ ≤ 1 := by dsimp [ℓ]; rw [dist_eq_norm, norm_sub_rev]; exact hdiam j i
  obtain ⟨_, _, _, hτ_le⟩ := faceEdgeSq_bounds T hdiam hD m
  have hq_lo : 1 / 3 -
      (3 - ((faceEdgeSq T m).1 + (faceEdgeSq T m).2.1 + (faceEdgeSq T m).2.2)) / 9 ≤ q := by
    have := faceCircumSq_ge_s_div_three hsph m; dsimp [q]; linarith
  have hq_lt : q < 1 := faceCircumSq_lt_one T hsph hdiam hD m
  have hA_nn : 0 ≤ h * Real.cos φ + k * Real.sin φ := by
    have hc : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ0, Real.pi_pos], hφ_pi2⟩
    have hs : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [hφ_pi2])
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) (mul_nonneg (Real.sqrt_nonneg _) hs)
  have hA_le_b : h * Real.cos φ + k * Real.sin φ ≤ bEdge ℓ := by
    have hcs : (h * Real.cos φ + k * Real.sin φ) ^ 2 ≤
        (h ^ 2 + k ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      nlinarith [sq_nonneg (h * Real.sin φ - k * Real.cos φ)]
    have hhk_sq : h ^ 2 + k ^ 2 = bEdge ℓ ^ 2 := by
      dsimp [h, k]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by nlinarith), bEdge_sq (by nlinarith)]
      ring
    rw [hhk_sq, Real.cos_sq_add_sin_sq, mul_one] at hcs
    nlinarith [bEdge_nonneg ℓ]
  have hz_sq : z ^ 2 ≤ ℓ ^ 2 / 4 := by nlinarith [hz.1, hz.2]
  rw [tZero_def]
  set A := h * Real.cos φ + k * Real.sin φ
  set B := bEdge ℓ
  have h1_nn : 0 ≤ 1 - z ^ 2 := by nlinarith
  have h2_nn : 0 ≤ A ^ 2 + ℓ ^ 2 / 4 - z ^ 2 := by nlinarith
  have hsum_pos : 0 < Real.sqrt (1 - z ^ 2) + Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by
    have h1 : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    linarith [Real.sqrt_nonneg (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2)]
  have hrat : Real.sqrt (1 - z ^ 2) - Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) =
      (B ^ 2 - A ^ 2) / (Real.sqrt (1 - z ^ 2) + Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2)) := by
    rw [eq_div_iff hsum_pos.ne', bEdge_sq (by nlinarith)]
    nlinarith [Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
  have hden_ge : B + A ≤ Real.sqrt (1 - z ^ 2) + Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by
    have hB_le : B ≤ Real.sqrt (1 - z ^ 2) := by
      dsimp [B]
      rw [← Real.sqrt_sq (bEdge_nonneg ℓ), bEdge_sq (by nlinarith)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hA_le : A ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) :=
      calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_nn).symm
        _ ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hdiv_le : (B ^ 2 - A ^ 2) / (Real.sqrt (1 - z ^ 2) + Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2))
      ≤ B - A := by
    rw [div_le_iff₀ hsum_pos]
    have hBA : 0 ≤ B - A := sub_nonneg.mpr hA_le_b
    calc B ^ 2 - A ^ 2 = (B - A) * (B + A) := by ring
      _ ≤ (B - A) * (Real.sqrt (1 - z ^ 2) + Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2)) :=
          mul_le_mul_of_nonneg_left hden_ge hBA
  linarith

private lemma volume_real_cylSector_sdiff {ℓ θ₀ θ₁ : ℝ} (hℓ : 0 ≤ ℓ) (hθ_lo : -Real.pi ≤ θ₀)
    (hθ01 : θ₀ ≤ θ₁) (hθ_hi : θ₁ ≤ Real.pi) {R_prof : ℝ → ℝ → ℝ}
    (hR_cont : ContinuousOn (fun q : ℝ × ℝ ↦ R_prof q.1 q.2) (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc θ₀ θ₁))
    (ht0_le : ∀ z ∈ Icc (-ℓ / 2) (ℓ / 2), ∀ θ ∈ Icc θ₀ θ₁, tZero ℓ z ≤ R_prof z θ) :
    MeasurableSet (cylSector ℓ θ₀ θ₁ R_prof \ cylSector ℓ θ₀ θ₁ (fun z _ ↦ tZero ℓ z)) ∧
      volume (cylSector ℓ θ₀ θ₁ R_prof \ cylSector ℓ θ₀ θ₁ (fun z _ ↦ tZero ℓ z)) ≠ ⊤ ∧
      volume.real (cylSector ℓ θ₀ θ₁ R_prof \ cylSector ℓ θ₀ θ₁ (fun z _ ↦ tZero ℓ z)) =
        (1 / 2 : ℝ) * ∫ θ in θ₀..θ₁,
          ((∫ z in (-ℓ / 2)..(ℓ / 2), R_prof z θ ^ 2) - spindleJ ℓ) := by
  have ht0_cont : ContinuousOn (fun q : ℝ × ℝ ↦ tZero ℓ q.1)
      (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc θ₀ θ₁) := by
    simp only [tZero_def]; fun_prop
  have ht0_nn : ∀ z ∈ Icc (-ℓ / 2) (ℓ / 2), ∀ _θ ∈ Icc θ₀ θ₁, 0 ≤ tZero ℓ z :=
    fun z hz _ _ ↦ tZero_nonneg (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
  obtain ⟨hm1, hv1⟩ := volume_cylSector hℓ hθ_lo hθ01 hθ_hi hR_cont
    (fun z hz θ hθ ↦ (ht0_nn z hz θ hθ).trans (ht0_le z hz θ hθ))
  obtain ⟨hm0, hv0⟩ := volume_cylSector hℓ hθ_lo hθ01 hθ_hi ht0_cont ht0_nn
  have hsub : cylSector ℓ θ₀ θ₁ (fun z _ ↦ tZero ℓ z) ⊆ cylSector ℓ θ₀ θ₁ R_prof := by
    rintro ⟨z, u, w⟩ ⟨hz, r, θ, hθ1, hθ2, hr0, hr1, heq⟩
    exact ⟨hz, r, θ, hθ1, hθ2, hr0,
      hr1.trans_le (ht0_le z ⟨hz.1.le, hz.2.le⟩ θ ⟨hθ1.le, hθ2.le⟩), heq⟩
  have hdiff_v : volume (cylSector ℓ θ₀ θ₁ R_prof \ cylSector ℓ θ₀ θ₁ (fun z _ ↦ tZero ℓ z)) =
      volume (cylSector ℓ θ₀ θ₁ R_prof) - volume (cylSector ℓ θ₀ θ₁ (fun z _ ↦ tZero ℓ z)) :=
    measure_sdiff hsub hm0.nullMeasurableSet (by rw [hv0]; exact ENNReal.ofReal_ne_top)
  refine ⟨hm1.diff hm0, by rw [hdiff_v, hv1]; exact ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hint_R : IntervalIntegrable
      (fun θ ↦ ∫ z in (-ℓ / 2)..(ℓ / 2), R_prof z θ ^ 2) volume θ₀ θ₁ := by
    have hswap0 : ContinuousOn (fun p : ℝ × ℝ ↦ R_prof p.2 p.1)
        (Icc θ₀ θ₁ ×ˢ Icc (-ℓ / 2) (ℓ / 2)) :=
      hR_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ h ↦ ⟨h.2, h.1⟩
    have hint_on : IntegrableOn (fun θ : ℝ ↦ ∫ z in (-ℓ / 2)..(ℓ / 2), R_prof z θ ^ 2)
        (Icc θ₀ θ₁) :=
      integrableOn_intervalIntegral_sq (by linarith) hswap0
    exact ⟨hint_on.mono_set Ioc_subset_Icc_self, by simp [Ioc_eq_empty (not_lt.mpr hθ01)]⟩
  have hint_0 : IntervalIntegrable
      (fun _θ : ℝ ↦ ∫ z in (-ℓ / 2)..(ℓ / 2), tZero ℓ z ^ 2) volume θ₀ θ₁ :=
    intervalIntegrable_const
  have hle : (1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, ∫ z in (-ℓ / 2)..(ℓ / 2), tZero ℓ z ^ 2 ≤
      (1 / 2 : ℝ) * ∫ θ in θ₀..θ₁, ∫ z in (-ℓ / 2)..(ℓ / 2), R_prof z θ ^ 2 := by
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hθ01 hint_0 hint_R
      fun θ hθ ↦ intervalIntegral.integral_mono_on (by linarith)
        ((ht0_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, hθ⟩).pow 2 |>.intervalIntegrable_of_Icc (by linarith))
        ((hR_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, hθ⟩).pow 2 |>.intervalIntegrable_of_Icc (by linarith))
        fun z hz ↦ pow_le_pow_left₀ (ht0_nn z hz θ hθ) (ht0_le z hz θ hθ) 2) (by positivity)
  rw [measureReal_def, hdiff_v, hv1, hv0, ← ENNReal.ofReal_sub _
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hθ01
      fun θ _ ↦ intervalIntegral.integral_nonneg (by linarith) fun z _ ↦ sq_nonneg _)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle), ← mul_sub,
    ← intervalIntegral.integral_sub hint_R hint_0, ← spindleJ_def]

/-- Lower bound on the volume of `(K : Set E3) ∩ edgeWedgeOpen T i j` for a single edge `(i, j)`
with opposite vertices `k, l`: at least `(1 / 2) * β_e * J(ℓ_e)` plus the two incident face-edge
flank contributions (`\eqref{eq:flank}`, `\eqref{eq:flankfinal}`). -/
theorem volume_real_inter_edgeWedgeOpen_ge {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (T : Affine.Simplex ℝ E3 3) {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    (hverts : ∀ m : Fin 4, T.points m ∈ (K : Set E3))
    {i j k l : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hkl : k ≠ l) :
    let ℓ := dist (T.points i) (T.points j)
    let τk := 3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2)
    let τl := 3 - ((faceEdgeSq T l).1 + (faceEdgeSq T l).2.1 + (faceEdgeSq T l).2.2)
    (1 / 2 : ℝ) * extDihedralAngle T k l * spindleJ ℓ +
      (flankLower 0 0 - (115 / 1000000 : ℝ) * τk) +
      (flankLower 0 0 - (115 / 1000000 : ℝ) * τl) ≤
      volume.real ((K : Set E3) ∩ edgeWedgeOpen T i j) := by
  intro ℓ τk τl
  set δ := edgeDeficit T.points i j
  have hℓ_pos : 0 < ℓ := dist_edge_pos T hij
  have hℓ_le : ℓ ≤ 1 := by dsimp [ℓ]; rw [dist_eq_norm, norm_sub_rev]; exact hdiam j i
  have hδ_eq : δ = 1 - ℓ ^ 2 := by
    dsimp [δ, ℓ]; rw [edgeDeficit_def, dist_eq_norm, norm_sub_rev]
  have hδ0 : 0 ≤ δ := by rw [hδ_eq]; nlinarith
  have hδ_le_D : δ ≤ totalDeficit T.points := edgeDeficit_le_totalDeficit hdiam hij
  have hτ_le_D : ∀ m : Fin 4,
      3 - ((faceEdgeSq T m).1 + (faceEdgeSq T m).2.1 + (faceEdgeSq T m).2.2) ≤
        totalDeficit T.points :=
    fun m ↦ (faceEdgeSq_bounds T hdiam hD m).2.2.2
  have hδ_le_τ : ∀ m : Fin 4, m ≠ i → m ≠ j →
      δ ≤ 3 - ((faceEdgeSq T m).1 + (faceEdgeSq T m).2.1 + (faceEdgeSq T m).2.2) := by
    intro m hmi hmj
    obtain ⟨mi, rfl⟩ := Fin.exists_succAbove_eq hmi.symm
    obtain ⟨mj, rfl⟩ := Fin.exists_succAbove_eq hmj.symm
    have hmij : mi ≠ mj := fun h ↦ hij (by rw [h])
    obtain ⟨⟨_, h01⟩, ⟨_, h02⟩, ⟨_, h03⟩, _⟩ := faceEdgeSq_bounds T hdiam hD m
    have hpi : T.points (m.succAbove mi) = (T.faceOpposite m).points mi := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    have hpj : T.points (m.succAbove mj) = (T.faceOpposite m).points mj := by
      simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rw [hδ_eq, show ℓ ^ 2 = ‖(T.faceOpposite m).points mi - (T.faceOpposite m).points mj‖ ^ 2 by
      dsimp [ℓ]; rw [dist_eq_norm, hpi, hpj], faceEdgeSq_def] at *
    fin_cases mi <;> fin_cases mj
    all_goals {
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
      first
      | exact absurd hmij (by decide)
      | (try rw [norm_sub_rev ((T.faceOpposite m).points 2) ((T.faceOpposite m).points 1)]
         try rw [norm_sub_rev ((T.faceOpposite m).points 0) ((T.faceOpposite m).points 2)]
         try rw [norm_sub_rev ((T.faceOpposite m).points 1) ((T.faceOpposite m).points 0)]
         linarith [h01, h02, h03])
    }
  set b := edgeOrthonormalBasis T hij hki hkj hli hlj hkl
  obtain ⟨hb0, hb1, hb2⟩ := edgeOrthonormalBasis_apply T hij hki hkj hli hlj hkl
  set β := extDihedralAngle T k l
  have hβ_obtuse : Real.pi / 2 < β := pi_div_two_lt_extDihedralAngle T hdiam hD hkl
  have hβ_lt : β < Real.pi := extDihedralAngle_lt_pi T hkl
  set qk := faceCircumSq T R k; set ql := faceCircumSq T R l
  set hk := Real.sqrt (1 - qk); set kk := Real.sqrt (qk - ℓ ^ 2 / 4)
  set hl := Real.sqrt (1 - ql); set kl := Real.sqrt (ql - ℓ ^ 2 / 4)
  set φk := Real.arctan (kk / hk); set φl := Real.arctan (kl / hl)
  obtain ⟨hφk0, hφk_lt⟩ := flank_angle_lt_half_extDihedralAngle T hsph hdiam hD hij hkl
  obtain ⟨hφl0, hφl_lt⟩ := flank_angle_lt_half_extDihedralAngle T hsph hdiam hD hij hkl.symm
  have hφl_lt' : φl < β / 2 := by
    have hcomm : extDihedralAngle T l k = β := extDihedralAngle_comm T l k
    exact hcomm ▸ hφl_lt
  let tFk : ℝ → ℝ → ℝ := fun z θ ↦
    Real.sqrt ((hk * Real.cos θ + kk * Real.sin θ) ^ 2 + ℓ ^ 2 / 4 - z ^ 2) -
      (hk * Real.cos θ + kk * Real.sin θ)
  let tFl : ℝ → ℝ → ℝ := fun z φ ↦
    Real.sqrt ((hl * Real.cos φ + kl * Real.sin φ) ^ 2 + ℓ ^ 2 / 4 - z ^ 2) -
      (hl * Real.cos φ + kl * Real.sin φ)
  have ht0_le_tFk : ∀ z ∈ Icc (-ℓ / 2) (ℓ / 2), ∀ θ ∈ Icc 0 φk, tZero ℓ z ≤ tFk z θ :=
    fun z hz θ hθ ↦ tZero_le_flankProfile T hsph hdiam hD hij hz hθ.1
      (hθ.2.trans (by linarith))
  have ht0_le_tFl : ∀ z ∈ Icc (-ℓ / 2) (ℓ / 2), ∀ φ ∈ Icc 0 φl, tZero ℓ z ≤ tFl z φ :=
    fun z hz φ hφ ↦ tZero_le_flankProfile T hsph hdiam hD hij hz hφ.1
      (hφ.2.trans (by linarith))
  let Ψ : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.toMeasurableEquiv.trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))))
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).comp
        ((PiLp.volume_preserving_ofLp (Fin 3)).comp b.repr.measurePreserving))
  let Φ : ℝ × (ℝ × ℝ) → E3 := fun p ↦
    edgeMidpoint T i j + p.1 • edgeUnitVec T i j +
      p.2.1 • faceOutNormal T k + p.2.2 • edgeOrthoNormal T k l
  have hΦ_eq : Φ = (fun x : E3 ↦ edgeMidpoint T i j + x) ∘ Ψ.symm := by
    ext ⟨z, u, w⟩
    have hsymm : Ψ.symm (z, (u, w)) =
        z • edgeUnitVec T i j + u • faceOutNormal T k + w • edgeOrthoNormal T k l := by
      have hrepr : b.repr (z • edgeUnitVec T i j + u • faceOutNormal T k + w • edgeOrthoNormal T k
        l) =
          WithLp.toLp 2 ![z, u, w] := by
        ext m; fin_cases m
        · dsimp
          rw [OrthonormalBasis.repr_apply_apply, hb0, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, norm_edgeUnitVec T hij]
          rw [real_inner_comm, inner_faceOutNormal_edgeUnitVec T hki hkj]
          rw [real_inner_comm, inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj]
          ring
        · dsimp
          rw [OrthonormalBasis.repr_apply_apply, hb1, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            inner_faceOutNormal_edgeUnitVec T hki hkj,
            real_inner_self_eq_norm_sq, norm_faceOutNormal T k]
          rw [real_inner_comm, inner_edgeOrthoNormal_faceOutNormal T k l]
          ring
        · dsimp
          rw [OrthonormalBasis.repr_apply_apply, hb2, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj,
            inner_edgeOrthoNormal_faceOutNormal T k l,
            real_inner_self_eq_norm_sq, norm_edgeOrthoNormal T hkl]
          ring
      have hΨ_val : Ψ (z • edgeUnitVec T i j + u • faceOutNormal T k + w • edgeOrthoNormal T k l) =
          (z, (u, w)) := by
        change ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
            (WithLp.ofLp (b.repr (z • edgeUnitVec T i j + u • faceOutNormal T k +
              w • edgeOrthoNormal T k l)))) = (z, (u, w))
        rw [hrepr]
        rfl
      exact (Ψ.symm_apply_eq).mpr hΨ_val.symm
    simp only [Function.comp_apply, Φ, hsymm, add_assoc]
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    rw [hΦ_eq]; exact (measurePreserving_add_left volume (edgeMidpoint T i j)).comp hΨ_mp.symm
  let Usp := cylSector ℓ 0 β (fun z _ ↦ tZero ℓ z)
  let Uf1Full := cylSector ℓ 0 φk tFk
  let UspSub1 := cylSector ℓ 0 φk (fun z _ ↦ tZero ℓ z)
  let Uf2Full := cylSector ℓ (β - φl) β (fun z θ ↦ tFl z (β - θ))
  let UspSub2 := cylSector ℓ (β - φl) β (fun z _ ↦ tZero ℓ z)
  let Uf1 := Uf1Full \ UspSub1
  let Uf2 := Uf2Full \ UspSub2
  have hsub_1 : UspSub1 ⊆ Uf1Full := by
    rintro ⟨z, u, w⟩ ⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩
    exact ⟨hz, r, θ, hθ0, hθ1, hr0, hr1.trans_le
      (ht0_le_tFk z ⟨hz.1.le, hz.2.le⟩ θ ⟨hθ0.le, hθ1.le⟩), heq⟩
  have hsub_1_sp : UspSub1 ⊆ Usp := by
    rintro ⟨z, u, w⟩ ⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩
    exact ⟨hz, r, θ, hθ0, hθ1.trans (by linarith), hr0, hr1, heq⟩
  have hsub_2 : UspSub2 ⊆ Uf2Full := by
    rintro ⟨z, u, w⟩ ⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩
    exact ⟨hz, r, θ, hθ0, hθ1, hr0, hr1.trans_le
      (ht0_le_tFl z ⟨hz.1.le, hz.2.le⟩ (β - θ) ⟨by linarith, by linarith⟩), heq⟩
  have hsub_2_sp : UspSub2 ⊆ Usp := by
    rintro ⟨z, u, w⟩ ⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩
    exact ⟨hz, r, θ, by linarith, hθ1, hr0, hr1, heq⟩
  have hU_sub : Φ '' (Usp ∪ Uf1 ∪ Uf2) ⊆ (K : Set E3) ∩ edgeWedgeOpen T i j := by
    rintro _ ⟨⟨z, u, w⟩, hp, rfl⟩
    rcases hp with (⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩ | ⟨⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩,
      _⟩) |
      ⟨⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩, _⟩
    · have hz' : |z| < dist (T.points i) (T.points j) / 2 :=
        abs_lt.mpr ⟨by dsimp [ℓ] at hz; linarith [hz.1], by dsimp [ℓ] at hz; linarith [hz.2]⟩
      have hz_abs_le : |z| ≤ dist (T.points i) (T.points j) / 2 := hz'.le
      have huw : u • faceOutNormal T k + w • edgeOrthoNormal T k l =
          r • (Real.cos θ • faceOutNormal T k + Real.sin θ • edgeOrthoNormal T k l) := by
        cases heq; rw [smul_add, smul_smul, smul_smul]
      rw [show Φ (z, (u, w)) = edgeMidpoint T i j + z • edgeUnitVec T i j +
          r • (Real.cos θ • faceOutNormal T k + Real.sin θ • edgeOrthoNormal T k l) by
        dsimp [Φ]; rw [add_assoc (edgeMidpoint T i j + z • edgeUnitVec T i j), huw]]
      refine ⟨?_, mem_edgeWedgeOpen_of_cyl T hij hki hkj hli hlj hkl hβ_obtuse
        hz' hr0 hθ0 hθ1⟩
      set v := Real.cos θ • faceOutNormal T k + Real.sin θ • edgeOrthoNormal T k l
      have hv_norm : ‖v‖ = 1 := by
        have hv_sq : ‖v‖ ^ 2 = 1 := by
          simp only [v, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs,
            norm_faceOutNormal, norm_edgeOrthoNormal T hkl, mul_one,
            real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_comm, inner_edgeOrthoNormal_faceOutNormal T k l]
          linarith [Real.sin_sq_add_cos_sq θ]
        rw [← Real.sqrt_sq (norm_nonneg v), hv_sq, Real.sqrt_one]
      have hv_orth : ⟪v, edgeUnitVec T i j⟫ = 0 := by
        simp only [v, inner_add_left, real_inner_smul_left,
          inner_faceOutNormal_edgeUnitVec T hki hkj,
          inner_edgeOrthoNormal_edgeUnitVec T hki hkj hli hlj]
        ring
      have hr1' : r ≤ tZero (dist (T.points i) (T.points j)) z := hr1.le
      exact spindle_mem_of_hasConstantWidth hw T hij (hverts i) (hverts j) hv_norm hv_orth
        hz_abs_le hr0.le hr1'
    · have hz' : |z| < dist (T.points i) (T.points j) / 2 :=
        abs_lt.mpr ⟨by dsimp [ℓ] at hz; linarith [hz.1], by dsimp [ℓ] at hz; linarith [hz.2]⟩
      have hz_abs_le : |z| ≤ dist (T.points i) (T.points j) / 2 := hz'.le
      have huw : u • faceOutNormal T k + w • edgeOrthoNormal T k l =
          r • (Real.cos θ • faceOutNormal T k + Real.sin θ • edgeOrthoNormal T k l) := by
        cases heq; rw [smul_add, smul_smul, smul_smul]
      rw [show Φ (z, (u, w)) = edgeMidpoint T i j + z • edgeUnitVec T i j +
          r • (Real.cos θ • faceOutNormal T k + Real.sin θ • edgeOrthoNormal T k l) by
        dsimp [Φ]; rw [add_assoc (edgeMidpoint T i j + z • edgeUnitVec T i j), huw]]
      have hr1' : r ≤ Real.sqrt ((Real.sqrt (1 - faceCircumSq T R k) * Real.cos θ +
          Real.sqrt (faceCircumSq T R k - dist (T.points i) (T.points j) ^ 2 / 4) *
            Real.sin θ) ^ 2 + dist (T.points i) (T.points j) ^ 2 / 4 - z ^ 2) -
          (Real.sqrt (1 - faceCircumSq T R k) * Real.cos θ +
            Real.sqrt (faceCircumSq T R k - dist (T.points i) (T.points j) ^ 2 / 4) *
              Real.sin θ) := hr1.le
      exact ⟨flank_mem_of_hasConstantWidth hw T hsph hdiam hD hij hki hkj hli hlj hkl hverts
        hz_abs_le hθ0.le hθ1.le hr0.le hr1',
        mem_edgeWedgeOpen_of_cyl T hij hki hkj hli hlj hkl hβ_obtuse
          hz' hr0 hθ0 (hθ1.trans (by linarith))⟩
    · have hz' : |z| < dist (T.points i) (T.points j) / 2 :=
        abs_lt.mpr ⟨by dsimp [ℓ] at hz; linarith [hz.1], by dsimp [ℓ] at hz; linarith [hz.2]⟩
      have hz_abs_le : |z| ≤ dist (T.points i) (T.points j) / 2 := hz'.le
      set φ := β - θ
      have hθ_eq : θ = β - φ := by dsimp [φ]; ring
      have huw : u • faceOutNormal T k + w • edgeOrthoNormal T k l =
          r • (Real.cos (β - φ) • faceOutNormal T k + Real.sin (β - φ) • edgeOrthoNormal T k l) :=
          by
        cases heq; rw [hθ_eq, smul_add, smul_smul, smul_smul]
      have hrot : Real.cos (β - φ) • faceOutNormal T k + Real.sin (β - φ) • edgeOrthoNormal T k l =
          Real.cos φ • faceOutNormal T l + Real.sin φ • edgeOrthoNormal T l k := by
        dsimp only [β]
        rw [faceOutNormal_other_eq T hkl, edgeOrthoNormal_swap_eq T hkl]
        simp only [Real.cos_sub, Real.sin_sub]
        ext a
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hr1' : r ≤ Real.sqrt ((Real.sqrt (1 - faceCircumSq T R l) * Real.cos φ +
          Real.sqrt (faceCircumSq T R l - dist (T.points i) (T.points j) ^ 2 / 4) *
            Real.sin φ) ^ 2 + dist (T.points i) (T.points j) ^ 2 / 4 - z ^ 2) -
          (Real.sqrt (1 - faceCircumSq T R l) * Real.cos φ +
            Real.sqrt (faceCircumSq T R l - dist (T.points i) (T.points j) ^ 2 / 4) *
              Real.sin φ) := hr1.le
      refine ⟨?_, ?_⟩
      · rw [show Φ (z, (u, w)) = edgeMidpoint T i j + z • edgeUnitVec T i j +
            r • (Real.cos φ • faceOutNormal T l + Real.sin φ • edgeOrthoNormal T l k) by
          dsimp [Φ]; rw [add_assoc (edgeMidpoint T i j + z • edgeUnitVec T i j), huw, hrot]]
        exact flank_mem_of_hasConstantWidth hw T hsph hdiam hD hij hli hlj hki hkj hkl.symm hverts
          hz_abs_le (sub_nonneg.mpr hθ1.le) (by dsimp [φ]; linarith)
          hr0.le hr1'
      · rw [show Φ (z, (u, w)) = edgeMidpoint T i j + z • edgeUnitVec T i j +
            r • (Real.cos (β - φ) • faceOutNormal T k + Real.sin (β - φ) • edgeOrthoNormal T k l) by
          dsimp [Φ]; rw [add_assoc (edgeMidpoint T i j + z • edgeUnitVec T i j), huw]]
        exact mem_edgeWedgeOpen_of_cyl T hij hki hkj hli hlj hkl hβ_obtuse
          hz' hr0 (by linarith) (by linarith)
  have hdisj_12 : Disjoint Usp Uf1 :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ hp2.2 (by
      rcases hp1 with ⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩
      rcases hp2 with ⟨⟨_, r', θ', hθ'0, hθ'1, hr'0, _, heq'⟩, _⟩
      have hq : (r, θ) ∈ polarCoord.target :=
        ⟨hr0, by linarith [Real.pi_pos], hθ1.trans_le hβ_lt.le⟩
      have hq' : (r', θ') ∈ polarCoord.target :=
        ⟨hr'0, by linarith [Real.pi_pos], hθ'1.trans_le (by linarith)⟩
      have h_eq_rt : (r, θ) = (r', θ') :=
        (polarCoord.right_inv' hq).symm.trans
          ((congrArg polarCoord (heq.symm.trans heq')).trans (polarCoord.right_inv' hq'))
      cases h_eq_rt
      exact ⟨hz, r, θ, hθ'0, hθ'1, hr0, hr1, heq⟩)
  have hdisj_13 : Disjoint Usp Uf2 :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ hp2.2 (by
      rcases hp1 with ⟨hz, r, θ, hθ0, hθ1, hr0, hr1, heq⟩
      rcases hp2 with ⟨⟨_, r', θ', hθ'0, hθ'1, hr'0, _, heq'⟩, _⟩
      have hq : (r, θ) ∈ polarCoord.target :=
        ⟨hr0, by linarith [Real.pi_pos], hθ1.trans_le hβ_lt.le⟩
      have hq' : (r', θ') ∈ polarCoord.target :=
        ⟨hr'0, by linarith [Real.pi_pos], hθ'1.trans_le hβ_lt.le⟩
      have h_eq_rt : (r, θ) = (r', θ') :=
        (polarCoord.right_inv' hq).symm.trans
          ((congrArg polarCoord (heq.symm.trans heq')).trans (polarCoord.right_inv' hq'))
      cases h_eq_rt
      exact ⟨hz, r, θ, hθ'0, hθ'1, hr0, hr1, heq⟩)
  have hdisj_23 : Disjoint Uf1 Uf2 :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases hp1 with ⟨⟨_, r, θ, hθ0, hθ1, hr0, _, heq⟩, _⟩
      rcases hp2 with ⟨⟨_, r', θ', hθ'0, hθ'1, hr'0, _, heq'⟩, _⟩
      have hq : (r, θ) ∈ polarCoord.target :=
        ⟨hr0, by linarith [Real.pi_pos], hθ1.trans_le (by linarith)⟩
      have hq' : (r', θ') ∈ polarCoord.target :=
        ⟨hr'0, by linarith [Real.pi_pos], hθ'1.trans_le hβ_lt.le⟩
      have h_eq_rt : (r, θ) = (r', θ') :=
        (polarCoord.right_inv' hq).symm.trans
          ((congrArg polarCoord (heq.symm.trans heq')).trans (polarCoord.right_inv' hq'))
      cases h_eq_rt
      linarith
  have ht0_cont : ContinuousOn (fun q : ℝ × ℝ ↦ tZero ℓ q.1)
      (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc 0 β) := by
    simp only [tZero_def]; fun_prop
  have ht0_nn_box : ∀ z ∈ Icc (-ℓ / 2) (ℓ / 2), ∀ _θ ∈ Icc 0 β, 0 ≤ tZero ℓ z :=
    fun z hz _ _ ↦ tZero_nonneg (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
  have htFk_cont : ContinuousOn (fun q : ℝ × ℝ ↦ tFk q.1 q.2)
      (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc 0 φk) := by
    dsimp [tFk]; fun_prop
  have htFl_cont : ContinuousOn (fun q : ℝ × ℝ ↦ tFl q.1 (β - q.2))
      (Icc (-ℓ / 2) (ℓ / 2) ×ˢ Icc (β - φl) β) := by
    dsimp [tFl]; fun_prop
  obtain ⟨hUsp_m, hUsp_v⟩ := volume_cylSector hℓ_pos.le (by linarith [Real.pi_pos])
    (extDihedralAngle_pos T hkl).le hβ_lt.le ht0_cont ht0_nn_box
  obtain ⟨hUf1_m, hUf1_fin, hUf1_r⟩ := volume_real_cylSector_sdiff hℓ_pos.le
    (by linarith [Real.pi_pos]) hφk0.le (by linarith) htFk_cont ht0_le_tFk
  obtain ⟨hUf2_m, hUf2_fin, hUf2_r⟩ := volume_real_cylSector_sdiff hℓ_pos.le
    (by linarith) (show β - φl ≤ β by linarith) hβ_lt.le htFl_cont
    (fun z hz θ hθ ↦ ht0_le_tFl z hz (β - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  have hΦ_inj : Function.Injective Φ := by
    rw [hΦ_eq]; exact (add_right_injective _).comp Ψ.symm.injective
  have hU_meas : MeasurableSet (Usp ∪ Uf1 ∪ Uf2) :=
    (hUsp_m.union hUf1_m).union hUf2_m
  have h_meas_mono : volume.real (Usp ∪ Uf1 ∪ Uf2) ≤
      volume.real ((K : Set E3) ∩ edgeWedgeOpen T i j) := by
    let Φ_equiv : (ℝ × ℝ × ℝ) ≃ᵐ E3 :=
      Ψ.symm.trans (MeasurableEquiv.addLeft (edgeMidpoint T i j))
    have hΦ_img_meas : MeasurableSet (Φ '' (Usp ∪ Uf1 ∪ Uf2)) := by
      have h_eq_fn : (Φ : (ℝ × ℝ × ℝ) → E3) = Φ_equiv := hΦ_eq
      rw [h_eq_fn]
      exact Φ_equiv.measurableSet_image.mpr hU_meas
    have hpre : Φ ⁻¹' (Φ '' (Usp ∪ Uf1 ∪ Uf2)) = Usp ∪ Uf1 ∪ Uf2 := hΦ_inj.preimage_image _
    have h_eq_vol : volume (Φ '' (Usp ∪ Uf1 ∪ Uf2)) = volume (Usp ∪ Uf1 ∪ Uf2) := by
      calc volume (Φ '' (Usp ∪ Uf1 ∪ Uf2))
          = volume (Φ ⁻¹' (Φ '' (Usp ∪ Uf1 ∪ Uf2))) :=
            (hΦ_mp.measure_preimage hΦ_img_meas.nullMeasurableSet).symm
        _ = volume (Usp ∪ Uf1 ∪ Uf2) := by rw [hpre]
    have hK_fin : volume ((K : Set E3) ∩ edgeWedgeOpen T i j) ≠ ⊤ :=
      ne_top_of_le_ne_top K.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
    rw [measureReal_def, measureReal_def, ← h_eq_vol]
    exact ENNReal.toReal_mono hK_fin (measure_mono hU_sub)
  have h_union_vol : volume (Usp ∪ Uf1 ∪ Uf2) = volume Usp + volume Uf1 + volume Uf2 := by
    rw [measure_union (Disjoint.union_left hdisj_13 hdisj_23) hUf2_m,
      measure_union hdisj_12 hUf1_m]
  have h_sp_val : volume.real Usp = (1 / 2 : ℝ) * β * spindleJ ℓ := by
    rw [measureReal_def, hUsp_v, ENNReal.toReal_ofReal]
    · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← spindleJ_def]
      ring
    · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (extDihedralAngle_pos T
      hkl).le
        fun θ _ ↦ intervalIntegral.integral_nonneg (by linarith) fun z _ ↦ sq_nonneg _)
  have h_f1_val : volume.real Uf1 =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..φk,
        (flankJ ℓ (hk * Real.cos θ + kk * Real.sin θ) - spindleJ ℓ) := hUf1_r
  have h_f2_val : volume.real Uf2 =
      (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..φl,
        (flankJ ℓ (hl * Real.cos φ + kl * Real.sin φ) - spindleJ ℓ) := by
    rw [hUf2_r]
    congr 1
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun φ ↦ (∫ z in (-ℓ / 2)..(ℓ / 2), tFl z φ ^ 2) - spindleJ ℓ) β (a := β - φl) (b := β)
    simpa [sub_sub_cancel, flankJ_def] using h1
  have h_tot_real : volume.real (Usp ∪ Uf1 ∪ Uf2) =
      volume.real Usp + volume.real Uf1 + volume.real Uf2 := by
    rw [measureReal_def, h_union_vol, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨by rw [hUsp_v]; exact ENNReal.ofReal_ne_top, hUf1_fin⟩)
      hUf2_fin,
      ENNReal.toReal_add (by rw [hUsp_v]; exact ENNReal.ofReal_ne_top) hUf1_fin]
    rfl
  have hflk := flankJ_integral_ge_final hℓ_pos.le hδ_eq hδ0 (hδ_le_τ k hki hkj)
    (by linarith [hτ_le_D k, hD])
    (by
      have := faceCircumSq_ge_s_div_three hsph k
      linarith [show (1 - (3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 +
        (faceEdgeSq T k).2.2)) / 3) / 3 =
        ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2) / 9 by ring])
    (faceCircumSq_lt_one T hsph hdiam hD k)
  have hfll := flankJ_integral_ge_final hℓ_pos.le hδ_eq hδ0 (hδ_le_τ l hli hlj)
    (by linarith [hτ_le_D l, hD])
    (by
      have := faceCircumSq_ge_s_div_three hsph l
      linarith [show (1 - (3 - ((faceEdgeSq T l).1 + (faceEdgeSq T l).2.1 +
        (faceEdgeSq T l).2.2)) / 3) / 3 =
        ((faceEdgeSq T l).1 + (faceEdgeSq T l).2.1 + (faceEdgeSq T l).2.2) / 9 by ring])
    (faceCircumSq_lt_one T hsph hdiam hD l)
  dsimp only at hflk hfll
  linarith

/-- Total volume lower bound across all six exterior edge wedges (`\eqref{eq:flankfinal}`):
the sum of `volume.real ((K : Set E3) ∩ edgeWedgeOpen T i j)` over the six edges is at least
`(1 / 2) ∑_e β_e J(ℓ_e) + 12 E_0 - 0.00069 D`. -/
theorem edge_wedges_total_volume_ge {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (T : Affine.Simplex ℝ E3 3) {R : ℝ} (hsph : ∀ i, ‖T.points i‖ = R)
    (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hD : totalDeficit T.points ≤ 6 / 100)
    (hverts : ∀ m : Fin 4, T.points m ∈ (K : Set E3)) :
    (1 / 2 : ℝ) * (extDihedralAngle T 2 3 * spindleJ (dist (T.points 0) (T.points 1)) +
      extDihedralAngle T 1 3 * spindleJ (dist (T.points 0) (T.points 2)) +
      extDihedralAngle T 1 2 * spindleJ (dist (T.points 0) (T.points 3)) +
      extDihedralAngle T 0 3 * spindleJ (dist (T.points 1) (T.points 2)) +
      extDihedralAngle T 0 2 * spindleJ (dist (T.points 1) (T.points 3)) +
      extDihedralAngle T 0 1 * spindleJ (dist (T.points 2) (T.points 3))) +
      (12 * EZero - (69 / 100000 : ℝ) * totalDeficit T.points) ≤
      volume.real ((K : Set E3) ∩ edgeWedgeOpen T 0 1) +
        volume.real ((K : Set E3) ∩ edgeWedgeOpen T 0 2) +
        volume.real ((K : Set E3) ∩ edgeWedgeOpen T 0 3) +
        volume.real ((K : Set E3) ∩ edgeWedgeOpen T 1 2) +
        volume.real ((K : Set E3) ∩ edgeWedgeOpen T 1 3) +
        volume.real ((K : Set E3) ∩ edgeWedgeOpen T 2 3) := by
  have he01 := volume_real_inter_edgeWedgeOpen_ge hw T hsph hdiam hD hverts
    (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have he02 := volume_real_inter_edgeWedgeOpen_ge hw T hsph hdiam hD hverts
    (i := 0) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have he03 := volume_real_inter_edgeWedgeOpen_ge hw T hsph hdiam hD hverts
    (i := 0) (j := 3) (k := 1) (l := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have he12 := volume_real_inter_edgeWedgeOpen_ge hw T hsph hdiam hD hverts
    (i := 1) (j := 2) (k := 0) (l := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have he13 := volume_real_inter_edgeWedgeOpen_ge hw T hsph hdiam hD hverts
    (i := 1) (j := 3) (k := 0) (l := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have he23 := volume_real_inter_edgeWedgeOpen_ge hw T hsph hdiam hD hverts
    (i := 2) (j := 3) (k := 0) (l := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  dsimp only at he01 he02 he03 he12 he13 he23
  have hsum_τ :
      (3 - ((faceEdgeSq T 0).1 + (faceEdgeSq T 0).2.1 + (faceEdgeSq T 0).2.2)) +
      (3 - ((faceEdgeSq T 1).1 + (faceEdgeSq T 1).2.1 + (faceEdgeSq T 1).2.2)) +
      (3 - ((faceEdgeSq T 2).1 + (faceEdgeSq T 2).2.1 + (faceEdgeSq T 2).2.2)) +
      (3 - ((faceEdgeSq T 3).1 + (faceEdgeSq T 3).2.1 + (faceEdgeSq T 3).2.2)) =
      2 * totalDeficit T.points := by
    rw [totalDeficit_eq_sum_six]
    simp only [faceEdgeSq_def, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
      edgeDeficit_def, Fin.succAbove]
    norm_num
    simp only [norm_sub_rev (T.points 2) (T.points 0), norm_sub_rev (T.points 3) (T.points 0),
      norm_sub_rev (T.points 3) (T.points 1)]
    ring
  have hfl0 : flankLower 0 0 = EZero := by
    have hasin : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    have hsp1 : spindleJ 1 = JZero := by
      rw [spindleJ_eq zero_le_one (by norm_num), bEdge_one, hasin, JZero_def]
      ring
    rw [flankLower_zero_zero, hsp1, EZero_def, bZero_def, phiZero_def, kZero_def]
  rw [← hfl0]
  linarith

end Papers.arxiv_2610_13964
