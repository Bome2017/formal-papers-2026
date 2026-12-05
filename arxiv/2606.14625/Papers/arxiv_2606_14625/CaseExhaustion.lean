module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.BranchCertificates
public import Papers.arxiv_2606_14625.ContactOrder

/-!
# Finite Case-Tree Exhaustion, Wetzel's Triangle Covering Theorem, and Scaled Cover

This module completes the unconditional formalization of `arXiv:2606.14625` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). It combines the contact-order reductions from
`ContactOrder` with the $599$ verified representative/raw-order SOCP dual witnesses and $24$
companion Subcase 1.1/2.1 witnesses from `BranchCertificates` to establish finite case-tree
exhaustion (`prop:case-tree`), proves Wetzel's triangle covering theorem for all planar simple
rectifiable arcs of length at most $1.0048$ and in particular for all planar unit arcs (`thm:main`),
establishes the homothetic scaling theorem and scaled cover of area $< \pi / 12$ (`prop:scale`,
`prop:scaled-cover`, `rem:conditional-scale`), and records explicit non-collinear intended-domain
inhabitants verifying joint non-vacuity.

## Main declarations

- `Papers.arxiv_2606_14625.wetzelTriangle_vertex_distances`: side-length verification (`sideA`,
  `sideB`, `sideC`) of `wetzelTriangle`.
- `Papers.arxiv_2606_14625.finite_case_tree_exhaustion`: finite exhaustion of all nine role
  branches (`prop:case-tree`), exhibiting a certified feasible model and parameter-ordered chain
  yielding `1.0048 < L` for any noncovered `NormalizedSupportObstruction L`.
- `Papers.arxiv_2606_14625.wetzel_triangle_covers_arcs_le_margin`: coverage by `wetzelTriangle`
  for every simple rectifiable arc of length at most `10048 / 10000`.
- `Papers.arxiv_2606_14625.wetzel_triangle_covers_unit_arcs`: main theorem (`thm:main`) that
  every planar unit arc is contained in a congruent copy of `wetzelTriangle`.
- `Papers.arxiv_2606_14625.isCoveredBy_smul_iff`,
  `Papers.arxiv_2606_14625.scaled_wetzel_triangle_covers_unit_arcs`: homothety scaling
  invariance (`prop:scale`) and coverage by `scaledCoverFactor • wetzelTriangle` of Lebesgue area
  strictly below `π / 12` (`prop:scaled-cover`, `rem:conditional-scale`).
- `Papers.arxiv_2606_14625.unitVeeArc`,
  `Papers.arxiv_2606_14625.noncoveredEllObstruction_nonempty`,
  `Papers.arxiv_2606_14625.case11b_modelFeasible_nonempty`,
  `Papers.arxiv_2606_14625.case11c_modelFeasible_nonempty`: concrete non-collinear and polygonal
  intended-domain witnesses confirming non-vacuity of the main covering theorems,
  `finite_case_tree_exhaustion`, and the representative `1.1b`/`1.1c` closed SOCP models.

## Source correspondence

- `arXiv:2606.14625`, Section 1 (`thm:main`, `rem:conditional-scale`).
- `arXiv:2606.14625`, Section 4 (`prop:case-tree`, Cases 1--3).
- `arXiv:2606.14625`, Section 5 (`prop:scale`, `prop:scaled-cover`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open MeasureTheory Metric Real Set
open scoped NNReal Pointwise

/-! ### 1. Exact vertex side lengths and diameter of Wetzel's triangle -/

private lemma plane_ext_iff_ce (p q : Plane) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma plane_ofLp_zero_ce (x y : ℝ) : (!₂[x, y] : Plane).ofLp 0 = x := rfl
private lemma plane_ofLp_one_ce (x y : ℝ) : (!₂[x, y] : Plane).ofLp 1 = y := rfl
private lemma plane_vec2_zero (x y : ℝ) : (!₂[x, y] : Plane) 0 = x := rfl
private lemma plane_vec2_one (x y : ℝ) : (!₂[x, y] : Plane) 1 = y := rfl

private lemma dist_plane_eq (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma wetzelV0_eq : wetzelV0 = !₂[0, 0] := rfl
private lemma wetzelV1_eq : wetzelV1 = !₂[sideC, 0] := rfl
private lemma wetzelV2_eq : wetzelV2 = !₂[Real.sqrt 3 / 2 * sideB, 1 / 2 * sideB] := rfl

/-- Exact Euclidean side lengths `(a, b, c) = (sideA, sideB, sideC)` between the three vertices
`wetzelV0`, `wetzelV1`, and `wetzelV2` of `wetzelTriangle`. -/
theorem wetzelTriangle_vertex_distances :
    dist wetzelV1 wetzelV2 = sideA ∧
      dist wetzelV0 wetzelV2 = sideB ∧
      dist wetzelV0 wetzelV1 = sideC := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb_eq : sideB = Real.sqrt 3 * sideA := sideB_eq_sqrt3_mul_sideA
  have hc_eq : sideC = 2 * sideA := sideC_eq_two_mul_sideA
  have hv01 : dist wetzelV0 wetzelV1 = sideC := by
    rw [dist_plane_eq, wetzelV0_eq, wetzelV1_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
      plane_ofLp_zero_ce, plane_ofLp_one_ce, Real.sqrt_eq_iff_eq_sq (by positivity) sideC_pos.le]
    ring
  have hv02 : dist wetzelV0 wetzelV2 = sideB := by
    rw [dist_plane_eq, wetzelV0_eq, wetzelV2_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
      plane_ofLp_zero_ce, plane_ofLp_one_ce, Real.sqrt_eq_iff_eq_sq (by positivity) sideB_pos.le]
    nlinarith [hsq3]
  have hv12 : dist wetzelV1 wetzelV2 = sideA := by
    rw [dist_plane_eq, wetzelV1_eq, wetzelV2_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
      plane_ofLp_zero_ce, plane_ofLp_one_ce, Real.sqrt_eq_iff_eq_sq (by positivity) sideA_pos.le,
      hc_eq, hb_eq]
    calc
      (2 * sideA - Real.sqrt 3 / 2 * (Real.sqrt 3 * sideA)) ^ 2 +
          (0 - 1 / 2 * (Real.sqrt 3 * sideA)) ^ 2
        = (2 * sideA - Real.sqrt 3 ^ 2 / 2 * sideA) ^ 2 +
            (Real.sqrt 3 ^ 2 / 4) * sideA ^ 2 := by ring
      _ = (2 * sideA - 3 / 2 * sideA) ^ 2 + (3 / 4) * sideA ^ 2 := by rw [hsq3]
      _ = sideA ^ 2 := by ring
  exact ⟨hv12, hv02, hv01⟩

private lemma diam_wetzelTriangle_aux {X Y : Plane} (hX : X ∈ wetzelTriangle)
    (hY : Y ∈ wetzelTriangle) (hXY : Y 0 ≤ X 0) : dist X Y ≤ sideC := by
  obtain ⟨hX1, hX01, hX_side⟩ := (mem_wetzelTriangle_iff X).mp hX
  obtain ⟨hY1, hY01, hY_side⟩ := (mem_wetzelTriangle_iff Y).mp hY
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  have hb_eq : sideB = Real.sqrt 3 * sideA := sideB_eq_sqrt3_mul_sideA
  have hc_eq : sideC = 2 * sideA := sideC_eq_two_mul_sideA
  have hX0_le : X 0 ≤ 2 * sideA := by
    have hmul : Real.sqrt 3 * ((Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1) ≤
        Real.sqrt 3 * sideB := mul_le_mul_of_nonneg_left hX_side hsq3_pos.le
    rw [hb_eq] at hmul
    have h1 : Real.sqrt 3 * ((Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1) =
        (3 / 2) * X 0 + (Real.sqrt 3 / 2) * X 1 := by
      calc
        Real.sqrt 3 * ((Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1)
          = (Real.sqrt 3 ^ 2 / 2) * X 0 + (Real.sqrt 3 / 2) * X 1 := by ring
        _ = (3 / 2) * X 0 + (Real.sqrt 3 / 2) * X 1 := by rw [hsq3]
    have h2 : Real.sqrt 3 * (Real.sqrt 3 * sideA) = 3 * sideA := by
      calc
        Real.sqrt 3 * (Real.sqrt 3 * sideA) = Real.sqrt 3 ^ 2 * sideA := by ring
        _ = 3 * sideA := by rw [hsq3]
    rw [h1, h2] at hmul
    nlinarith [hX1, hsq3_pos]
  rw [dist_plane_eq, Real.sqrt_le_iff]
  refine ⟨sideC_pos.le, ?_⟩
  rw [hc_eq]
  by_cases h1 : Y 1 ≤ X 1
  · have hY0_nn : 0 ≤ Y 0 := by nlinarith [hY1, hY01, hsq3_pos]
    have hx_sq : (X 0 - Y 0) ^ 2 ≤ X 0 ^ 2 := by nlinarith
    have hy_sq : (X 1 - Y 1) ^ 2 ≤ X 1 ^ 2 := by nlinarith
    let u : ℝ := X 0 - Real.sqrt 3 * X 1
    have hu_nn : 0 ≤ u := sub_nonneg.mpr hX01
    have hu_sum : (Real.sqrt 3 / 2) * u + 2 * X 1 =
        (Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1 := by
      calc
        (Real.sqrt 3 / 2) * (X 0 - Real.sqrt 3 * X 1) + 2 * X 1
          = (Real.sqrt 3 / 2) * X 0 + (2 - Real.sqrt 3 ^ 2 / 2) * X 1 := by ring
        _ = (Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1 := by rw [hsq3]; ring
    have hu_le : (Real.sqrt 3 / 2) * u + 2 * X 1 ≤ Real.sqrt 3 * sideA := by
      rw [hu_sum, ← hb_eq]; exact hX_side
    have hu_bound : u ≤ 2 * sideA := by
      have h1_le : (Real.sqrt 3 / 2) * u ≤ Real.sqrt 3 * sideA := by linarith
      nlinarith [hsq3_pos]
    have hsq_sum : ((Real.sqrt 3 / 2) * u + 2 * X 1) ^ 2 ≤ (Real.sqrt 3 * sideA) ^ 2 :=
      sq_le_sq' (by nlinarith [hsq3_pos, sideA_pos, hu_nn, hX1]) hu_le
    have hid : X 0 ^ 2 + X 1 ^ 2 =
        ((Real.sqrt 3 / 2) * u + 2 * X 1) ^ 2 + (1 / 4) * u ^ 2 := by
      calc
        X 0 ^ 2 + X 1 ^ 2 = (u + Real.sqrt 3 * X 1) ^ 2 + X 1 ^ 2 := by dsimp [u]; ring
        _ = (u ^ 2 + 2 * Real.sqrt 3 * u * X 1 + Real.sqrt 3 ^ 2 * X 1 ^ 2) + X 1 ^ 2 := by ring
        _ = (u ^ 2 + 2 * Real.sqrt 3 * u * X 1 + 3 * X 1 ^ 2) + X 1 ^ 2 := by rw [hsq3]
        _ = (3 / 4 * u ^ 2 + 2 * Real.sqrt 3 * u * X 1 + 4 * X 1 ^ 2) + (1 / 4) * u ^ 2 := by ring
        _ = (Real.sqrt 3 ^ 2 / 4 * u ^ 2 + 2 * Real.sqrt 3 * u * X 1 + 4 * X 1 ^ 2) +
              (1 / 4) * u ^ 2 := by rw [hsq3]
        _ = ((Real.sqrt 3 / 2) * u + 2 * X 1) ^ 2 + (1 / 4) * u ^ 2 := by ring
    have h4 : (1 / 4 : ℝ) * u ^ 2 ≤ sideA ^ 2 := by nlinarith [hu_nn, hu_bound, sideA_pos]
    have h3 : (Real.sqrt 3 * sideA) ^ 2 = 3 * sideA ^ 2 := by
      calc
        (Real.sqrt 3 * sideA) ^ 2 = Real.sqrt 3 ^ 2 * sideA ^ 2 := by ring
        _ = 3 * sideA ^ 2 := by rw [hsq3]
    linarith
  · push Not at h1
    have hx_le : X 0 - Y 0 ≤ 2 * sideA - Real.sqrt 3 * Y 1 := by linarith
    have hx_nn : 0 ≤ X 0 - Y 0 := sub_nonneg.mpr hXY
    have hx_sq : (X 0 - Y 0) ^ 2 ≤ (2 * sideA - Real.sqrt 3 * Y 1) ^ 2 := by nlinarith
    have hy_sq : (X 1 - Y 1) ^ 2 ≤ Y 1 ^ 2 := by nlinarith
    have hY1_le : 2 * Y 1 ≤ Real.sqrt 3 * sideA := by
      have hlin : (Real.sqrt 3 / 2) * (Real.sqrt 3 * Y 1) + (1 / 2) * Y 1 ≤
          (Real.sqrt 3 / 2) * Y 0 + (1 / 2) * Y 1 := by nlinarith [hY01, hsq3_pos]
      have hlhs : (Real.sqrt 3 / 2) * (Real.sqrt 3 * Y 1) + (1 / 2) * Y 1 = 2 * Y 1 := by
        calc
          (Real.sqrt 3 / 2) * (Real.sqrt 3 * Y 1) + (1 / 2) * Y 1
            = (Real.sqrt 3 ^ 2 / 2 + 1 / 2) * Y 1 := by ring
          _ = 2 * Y 1 := by rw [hsq3]; ring
      linarith [hY_side, hb_eq]
    have hY1_lt : Y 1 ≤ Real.sqrt 3 * sideA := by linarith [hY1, hY1_le]
    have hrem : 0 ≤ 4 * Y 1 * (Real.sqrt 3 * sideA - Y 1) := by nlinarith [hY1, hY1_lt]
    have hid2 : (2 * sideA - Real.sqrt 3 * Y 1) ^ 2 + Y 1 ^ 2 =
        (2 * sideA) ^ 2 - 4 * Y 1 * (Real.sqrt 3 * sideA - Y 1) := by
      calc
        (2 * sideA - Real.sqrt 3 * Y 1) ^ 2 + Y 1 ^ 2
          = (2 * sideA) ^ 2 - 4 * Real.sqrt 3 * sideA * Y 1 +
              (Real.sqrt 3 ^ 2 + 1) * Y 1 ^ 2 := by ring
        _ = (2 * sideA) ^ 2 - 4 * Y 1 * (Real.sqrt 3 * sideA - Y 1) := by rw [hsq3]; ring
    linarith

/-- Every pair of points in `wetzelTriangle` has Euclidean distance at most `sideC`. -/
theorem diam_wetzelTriangle_le_sideC {X Y : Plane} (hX : X ∈ wetzelTriangle)
    (hY : Y ∈ wetzelTriangle) : dist X Y ≤ sideC := by
  rcases le_total (X 0) (Y 0) with hXY | hYX
  · rw [dist_comm]; exact diam_wetzelTriangle_aux hY hX hXY
  · exact diam_wetzelTriangle_aux hX hY hYX

/-! ### 2. Finite case-tree exhaustion (`prop:case-tree`) -/

private lemma posTouch {L : ℝ} (M : NormalizedRoleData L) {a : PosSpecialAngle} {k2 : Int}
    {θ : ℝ} (hθ : a.rad = θ) (hp : M.paramAt k2 = M.posParam a) :
    TouchesSupport M.hull θ (M.pointAt k2) := by
  have hpt : M.pointAt k2 = M.curve (M.paramAt k2) := rfl
  rw [← hθ, hpt, hp]; exact M.pos_touches a

private lemma negTouch {L : ℝ} (M : NormalizedRoleData L) {b : NegSpecialAngle} {k2 : Int}
    {θ : ℝ} (hθ : b.rad = θ) (hp : M.paramAt k2 = M.negParam b) :
    TouchesSupport M.hull θ (M.pointAt k2) := by
  have hpt : M.pointAt k2 = M.curve (M.paramAt k2) := rfl
  rw [← hθ, hpt, hp]; exact M.neg_touches b

private lemma case11_exhaust_branch {L : ℝ} (N : NormalizedSupportObstruction L)
    (huncov : ¬ IsCoveredBy wetzelTriangle N.hull)
    (hn150 : N.negOuter .degNeg150 = false) (hn120 : N.negOuter .degNeg120 = false)
    (hp150 : N.posOuter .deg150 = false) (hp120 : N.posOuter .deg120 = false) :
    (∃ b ∈ allCertifiedBranchKinds, ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel b) z) ∧
      (∃ (M : NormalizedRoleData L) (pts : List Int),
        (M = N.toNormalizedRoleData ∨ M = N.reflect) ∧
        pts.Pairwise (fun i j => M.paramAt i ≤ M.paramAt j) ∧
        (10048 : ℝ) / 10000 < polyChainLength (pts.map M.pointAt) ∧
        (pts = [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] ∨
          AuxBranchKind.case11Sub pts ∈ certBatch13Kinds ∨
          pts = [-6, -4, -2, 2, 6, 14] ∨
          pts = [-14, -6, -2, 2, 6, 14] ∨
          (∃ rp, rp.Perm [8, 14, 16] ∧
            (pts = [-10, -6, -4, -2, 0, 6] ++ rp ∨
              pts = [-6, -10, -4, -2, 0, 6] ++ rp)) ∨
          (∃ (leftAlt : Bool) (rp : List Int), rp.Perm [8, 14, 16] ∧
            pts = (if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp) ∨
          (∃ lp rp, lp.Perm [-16, -14, -10, -8] ∧ rp.Perm [8, 10, 14, 16] ∧
            pts = lp ++ [-6, 0, 6] ++ rp))) ∧
      (10048 : ℝ) / 10000 < L := by
  let D := N.toNormalizedRoleData
  have hcert := branch_cert_case11 D.isCompact_hull huncov D.pointAt_mem_hull
    D.eval_t_neg3 D.touches_zero_neg3 D.eval_t3_y D.eval_t3_x_nonneg D.touches_zero_3
    (negTouch D NegSpecialAngle.rad_degNeg150 D.paramAt_neg2)
    (posTouch D PosSpecialAngle.rad_deg150 D.paramAt_two)
    (negTouch D NegSpecialAngle.rad_degNeg120 D.paramAt_neg4)
    (posTouch D PosSpecialAngle.rad_deg120 D.paramAt_four)
    (negTouch D NegSpecialAngle.rad_degNeg105 D.paramAt_neg5)
    (posTouch D PosSpecialAngle.rad_deg105 D.paramAt_five)
    (negTouch D NegSpecialAngle.rad_degNeg15 D.paramAt_neg7)
    (posTouch D PosSpecialAngle.rad_deg15 D.paramAt_seven)
    (negTouch D NegSpecialAngle.rad_degNeg90 D.paramAt_neg12)
    (posTouch D PosSpecialAngle.rad_deg90 D.paramAt_twelve)
  obtain ⟨_, hord11⟩ := subcase11_tail_reduction D hn150 hn120 hp150 hp120
  rcases hord11 with h11a | ⟨cs, hcs_mem, hcs_ord⟩
  · exact ⟨⟨.case11a, case11a_mem_allCertified, hcert.1⟩,
      ⟨D, _, Or.inl rfl, h11a, hcert.2.1, Or.inl rfl⟩,
      hcert.2.1.trans_le (N.polyChainLength_pointAt_le h11a)⟩
  · have hlen := hcert.2.2 cs hcs_mem
    exact ⟨⟨.case11a, case11a_mem_allCertified, hcert.1⟩,
      ⟨D, cs, Or.inl rfl, hcs_ord, hlen, Or.inr (Or.inl hcs_mem)⟩,
      hlen.trans_le (N.polyChainLength_pointAt_le hcs_ord)⟩

private lemma case12_exhaust_branch {L : ℝ} (N : NormalizedSupportObstruction L)
    (M : NormalizedRoleData L) (hM : M = N.toNormalizedRoleData ∨ M = N.reflect)
    (huncov : ¬ IsCoveredBy wetzelTriangle M.hull)
    (hle : ∀ {ks : List Int},
      ks.Pairwise (fun i j => M.paramAt i ≤ M.paramAt j) → polyChainLength (ks.map M.pointAt) ≤ L)
    (hn150 : M.negOuter .degNeg150 = false) (hn120 : M.negOuter .degNeg120 = false)
    (hp150 : M.posOuter .deg150 = false) (hp120 : M.posOuter .deg120 = true) :
    (∃ b ∈ allCertifiedBranchKinds, ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel b) z) ∧
      (∃ (M' : NormalizedRoleData L) (pts : List Int),
        (M' = N.toNormalizedRoleData ∨ M' = N.reflect) ∧
        pts.Pairwise (fun i j => M'.paramAt i ≤ M'.paramAt j) ∧
        (10048 : ℝ) / 10000 < polyChainLength (pts.map M'.pointAt) ∧
        (pts = [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] ∨
          AuxBranchKind.case11Sub pts ∈ certBatch13Kinds ∨
          pts = [-6, -4, -2, 2, 6, 14] ∨
          pts = [-14, -6, -2, 2, 6, 14] ∨
          (∃ rp, rp.Perm [8, 14, 16] ∧
            (pts = [-10, -6, -4, -2, 0, 6] ++ rp ∨
              pts = [-6, -10, -4, -2, 0, 6] ++ rp)) ∨
          (∃ (leftAlt : Bool) (rp : List Int), rp.Perm [8, 14, 16] ∧
            pts = (if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp) ∨
          (∃ lp rp, lp.Perm [-16, -14, -10, -8] ∧ rp.Perm [8, 10, 14, 16] ∧
            pts = lp ++ [-6, 0, 6] ++ rp))) ∧
      (10048 : ℝ) / 10000 < L := by
  have hcert := branch_cert_case12 M.isCompact_hull huncov M.pointAt_mem_hull
    M.eval_t_neg3 M.touches_zero_neg3 M.eval_t3_y M.eval_t3_x_nonneg
    (negTouch M NegSpecialAngle.rad_degNeg150 M.paramAt_neg2)
    (posTouch M PosSpecialAngle.rad_deg150 M.paramAt_two)
    (negTouch M NegSpecialAngle.rad_degNeg120 M.paramAt_neg4)
    (posTouch M PosSpecialAngle.rad_deg120 M.paramAt_fourteen)
  have hord := case12_order_reduction M hn150 hn120 hp150 hp120
  exact ⟨⟨.case12, case12_mem_allCertified, hcert.1⟩,
    ⟨M, _, hM, hord, hcert.2, Or.inr (Or.inr (Or.inl rfl))⟩, hcert.2.trans_le (hle hord)⟩

private lemma case21_exhaust_branch {L : ℝ} (N : NormalizedSupportObstruction L)
    (M : NormalizedRoleData L) (hM : M = N.toNormalizedRoleData ∨ M = N.reflect)
    (huncov : ¬ IsCoveredBy wetzelTriangle M.hull)
    (hle : ∀ {ks : List Int},
      ks.Pairwise (fun i j => M.paramAt i ≤ M.paramAt j) → polyChainLength (ks.map M.pointAt) ≤ L)
    (hn150 : M.negOuter .degNeg150 = false) (hn120 : M.negOuter .degNeg120 = false)
    (hp150 : M.posOuter .deg150 = true) :
    (∃ b ∈ allCertifiedBranchKinds, ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel b) z) ∧
      (∃ (M' : NormalizedRoleData L) (pts : List Int),
        (M' = N.toNormalizedRoleData ∨ M' = N.reflect) ∧
        pts.Pairwise (fun i j => M'.paramAt i ≤ M'.paramAt j) ∧
        (10048 : ℝ) / 10000 < polyChainLength (pts.map M'.pointAt) ∧
        (pts = [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] ∨
          AuxBranchKind.case11Sub pts ∈ certBatch13Kinds ∨
          pts = [-6, -4, -2, 2, 6, 14] ∨
          pts = [-14, -6, -2, 2, 6, 14] ∨
          (∃ rp, rp.Perm [8, 14, 16] ∧
            (pts = [-10, -6, -4, -2, 0, 6] ++ rp ∨
              pts = [-6, -10, -4, -2, 0, 6] ++ rp)) ∨
          (∃ (leftAlt : Bool) (rp : List Int), rp.Perm [8, 14, 16] ∧
            pts = (if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp) ∨
          (∃ lp rp, lp.Perm [-16, -14, -10, -8] ∧ rp.Perm [8, 10, 14, 16] ∧
            pts = lp ++ [-6, 0, 6] ++ rp))) ∧
      (10048 : ℝ) / 10000 < L := by
  obtain ⟨rp, hrp, _, h21, _⟩ := case2_order_reduction M hn150 hp150
  have hcert := branch_cert_case21 M.isCompact_hull huncov M.pointAt_mem_hull
    M.eval_t_neg3 M.touches_zero_neg3 M.eval_t3_y M.eval_t3_x_nonneg M.touches_pi_0
    (negTouch M NegSpecialAngle.rad_degNeg150 M.paramAt_neg2)
    (posTouch M PosSpecialAngle.rad_deg150 M.paramAt_sixteen)
    (negTouch M NegSpecialAngle.rad_degNeg120 M.paramAt_neg4)
    (posTouch M PosSpecialAngle.rad_deg120 M.paramAt_fourteen)
    (posTouch M PosSpecialAngle.rad_deg30 M.paramAt_eight)
    (negTouch M NegSpecialAngle.rad_degNeg60 M.paramAt_neg10) hrp
  rcases h21 hn120 with hord | hord
  · exact ⟨⟨.case21 rp, hcert.1, hcert.2.1⟩,
      ⟨M, _, hM, hord, hcert.2.2.1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rp, hrp, Or.inl rfl⟩))))⟩,
      hcert.2.2.1.trans_le (hle hord)⟩
  · exact ⟨⟨.case21 rp, hcert.1, hcert.2.1⟩,
      ⟨M, _, hM, hord, hcert.2.2.2,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rp, hrp, Or.inr rfl⟩))))⟩,
      hcert.2.2.2.trans_le (hle hord)⟩

private lemma case22_exhaust_branch {L : ℝ} (N : NormalizedSupportObstruction L)
    (M : NormalizedRoleData L) (hM : M = N.toNormalizedRoleData ∨ M = N.reflect)
    (huncov : ¬ IsCoveredBy wetzelTriangle M.hull)
    (hle : ∀ {ks : List Int},
      ks.Pairwise (fun i j => M.paramAt i ≤ M.paramAt j) → polyChainLength (ks.map M.pointAt) ≤ L)
    (hn150 : M.negOuter .degNeg150 = false) (hn120 : M.negOuter .degNeg120 = true)
    (hp150 : M.posOuter .deg150 = true) :
    (∃ b ∈ allCertifiedBranchKinds, ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel b) z) ∧
      (∃ (M' : NormalizedRoleData L) (pts : List Int),
        (M' = N.toNormalizedRoleData ∨ M' = N.reflect) ∧
        pts.Pairwise (fun i j => M'.paramAt i ≤ M'.paramAt j) ∧
        (10048 : ℝ) / 10000 < polyChainLength (pts.map M'.pointAt) ∧
        (pts = [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] ∨
          AuxBranchKind.case11Sub pts ∈ certBatch13Kinds ∨
          pts = [-6, -4, -2, 2, 6, 14] ∨
          pts = [-14, -6, -2, 2, 6, 14] ∨
          (∃ rp, rp.Perm [8, 14, 16] ∧
            (pts = [-10, -6, -4, -2, 0, 6] ++ rp ∨
              pts = [-6, -10, -4, -2, 0, 6] ++ rp)) ∨
          (∃ (leftAlt : Bool) (rp : List Int), rp.Perm [8, 14, 16] ∧
            pts = (if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp) ∨
          (∃ lp rp, lp.Perm [-16, -14, -10, -8] ∧ rp.Perm [8, 10, 14, 16] ∧
            pts = lp ++ [-6, 0, 6] ++ rp))) ∧
      (10048 : ℝ) / 10000 < L := by
  obtain ⟨rp, hrp, _, _, h22⟩ := case2_order_reduction M hn150 hp150
  obtain ⟨leftAlt, hord⟩ := h22 hn120
  have hcert := branch_cert_case22 M.isCompact_hull huncov M.pointAt_mem_hull
    M.eval_t_neg3 M.touches_zero_neg3 M.eval_t3_y M.eval_t3_x_nonneg M.touches_pi_0
    (negTouch M NegSpecialAngle.rad_degNeg150 M.paramAt_neg2)
    (posTouch M PosSpecialAngle.rad_deg150 M.paramAt_sixteen)
    (negTouch M NegSpecialAngle.rad_degNeg120 M.paramAt_neg14)
    (posTouch M PosSpecialAngle.rad_deg120 M.paramAt_fourteen)
    (posTouch M PosSpecialAngle.rad_deg30 M.paramAt_eight)
    (negTouch M NegSpecialAngle.rad_degNeg90 M.paramAt_neg12) leftAlt hrp
  exact ⟨⟨.case22 leftAlt rp, hcert.1, hcert.2.1⟩,
    ⟨M, _, hM, hord, hcert.2.2,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨leftAlt, rp, hrp, rfl⟩)))))⟩,
    hcert.2.2.trans_le (hle hord)⟩

/-- **Finite Case-Tree Exhaustion (`prop:case-tree`)**:
Every normalized support-reduced weak obstruction `N : NormalizedSupportObstruction L` whose convex
hull is not covered by `wetzelTriangle` falls into one of the $599$ certified closed branch models
(together with the $18$ Subcase 1.1 companion chain orders in `certBatch13Kinds`), exhibits a
feasible coordinate assignment and parameter-ordered polygonal chain of length $> 1.0048$, and
therefore satisfies `10048 / 10000 < L`. -/
theorem finite_case_tree_exhaustion {L : ℝ} (N : NormalizedSupportObstruction L)
    (huncov : ¬ IsCoveredBy wetzelTriangle N.hull) :
    (∃ (b : BranchKind) (z : Nat → ℝ),
      b ∈ allCertifiedBranchKinds ∧ ModelFeasible (buildBranchModel b) z) ∧
    (∃ (M : NormalizedRoleData L) (pts : List Int),
      (M = N.toNormalizedRoleData ∨ M = N.reflect) ∧
      pts.Pairwise (fun i j => M.paramAt i ≤ M.paramAt j) ∧
      (10048 : ℝ) / 10000 < polyChainLength (pts.map M.pointAt) ∧
      (pts = [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] ∨
        AuxBranchKind.case11Sub pts ∈ certBatch13Kinds ∨
        pts = [-6, -4, -2, 2, 6, 14] ∨
        pts = [-14, -6, -2, 2, 6, 14] ∨
        (∃ rp, rp.Perm [8, 14, 16] ∧
          (pts = [-10, -6, -4, -2, 0, 6] ++ rp ∨
            pts = [-6, -10, -4, -2, 0, 6] ++ rp)) ∨
        (∃ (leftAlt : Bool) (rp : List Int), rp.Perm [8, 14, 16] ∧
          pts = (if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp) ∨
        (∃ lp rp, lp.Perm [-16, -14, -10, -8] ∧ rp.Perm [8, 10, 14, 16] ∧
          pts = lp ++ [-6, 0, 6] ++ rp))) ∧
    (10048 : ℝ) / 10000 < L := by
  let D := N.toNormalizedRoleData
  have hfin := finite_support_contact_input D
  have huncov_ref : ¬ IsCoveredBy wetzelTriangle N.reflect.hull := by
    rwa [N.isCoveredBy_reflect_hull_iff]
  have hle_id : ∀ {ks : List Int},
      ks.Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) →
      polyChainLength (ks.map D.pointAt) ≤ L := N.polyChainLength_pointAt_le
  have hle_ref : ∀ {ks : List Int},
      ks.Pairwise (fun i j => N.reflect.paramAt i ≤ N.reflect.paramAt j) →
      polyChainLength (ks.map N.reflect.pointAt) ≤ L := N.polyChainLength_reflect_pointAt_le
  have hres :
      (∃ b ∈ allCertifiedBranchKinds, ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel b) z) ∧
        (∃ (M : NormalizedRoleData L) (pts : List Int),
          (M = D ∨ M = N.reflect) ∧
          pts.Pairwise (fun i j => M.paramAt i ≤ M.paramAt j) ∧
          (10048 : ℝ) / 10000 < polyChainLength (pts.map M.pointAt) ∧
          (pts = [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] ∨
            AuxBranchKind.case11Sub pts ∈ certBatch13Kinds ∨
            pts = [-6, -4, -2, 2, 6, 14] ∨
            pts = [-14, -6, -2, 2, 6, 14] ∨
            (∃ rp, rp.Perm [8, 14, 16] ∧
              (pts = [-10, -6, -4, -2, 0, 6] ++ rp ∨
                pts = [-6, -10, -4, -2, 0, 6] ++ rp)) ∨
            (∃ (leftAlt : Bool) (rp : List Int), rp.Perm [8, 14, 16] ∧
              pts = (if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp) ∨
            (∃ lp rp, lp.Perm [-16, -14, -10, -8] ∧ rp.Perm [8, 10, 14, 16] ∧
              pts = lp ++ [-6, 0, 6] ++ rp))) ∧
        (10048 : ℝ) / 10000 < L := by
    rcases hfin.2.1.1 with ⟨hn150, hn120⟩ | ⟨hn150, hn120⟩ | ⟨hn150, hn120⟩ <;>
      rcases hfin.1.1 with ⟨hp150, hp120⟩ | ⟨hp150, hp120⟩ | ⟨hp150, hp120⟩
    · exact case11_exhaust_branch N huncov hn150 hn120 hp150 hp120
    · exact case12_exhaust_branch N D (Or.inl rfl) huncov hle_id hn150 hn120 hp150 hp120
    · exact case21_exhaust_branch N D (Or.inl rfl) huncov hle_id hn150 hn120 hp150
    · exact case12_exhaust_branch N N.reflect (Or.inr rfl) huncov_ref hle_ref
        hp150 hp120 hn150 hn120
    · have hcert := branch_cert_case13 D.isCompact_hull huncov D.pointAt_mem_hull
        D.eval_t_neg3 D.touches_zero_neg3 D.eval_t3_y D.eval_t3_x_nonneg
        (negTouch D NegSpecialAngle.rad_degNeg150 D.paramAt_neg2)
        (posTouch D PosSpecialAngle.rad_deg150 D.paramAt_two)
        (negTouch D NegSpecialAngle.rad_degNeg120 D.paramAt_neg14)
        (posTouch D PosSpecialAngle.rad_deg120 D.paramAt_fourteen)
      have hord := case13_order_reduction D hn150 hn120 hp150 hp120
      exact ⟨⟨.case13, case13_mem_allCertified, hcert.1⟩,
        ⟨D, _, Or.inl rfl, hord, hcert.2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
        hcert.2.trans_le (hle_id hord)⟩
    · exact case22_exhaust_branch N D (Or.inl rfl) huncov hle_id hn150 hn120 hp150
    · exact case21_exhaust_branch N N.reflect (Or.inr rfl) huncov_ref hle_ref
        hp150 hp120 hn150
    · exact case22_exhaust_branch N N.reflect (Or.inr rfl) huncov_ref hle_ref
        hp150 hp120 hn150
    · obtain ⟨lp, rp, hlp, hrp, hord⟩ := case3_order_reduction D hn150 hp150
      have hcert := branch_cert_case3 D.isCompact_hull huncov D.pointAt_mem_hull
        D.eval_t_neg3 D.touches_zero_neg3 D.eval_t3_y D.eval_t3_x_nonneg D.touches_pi_0
        (negTouch D NegSpecialAngle.rad_degNeg150 D.paramAt_neg16)
        (posTouch D PosSpecialAngle.rad_deg150 D.paramAt_sixteen)
        (negTouch D NegSpecialAngle.rad_degNeg120 D.paramAt_neg14)
        (posTouch D PosSpecialAngle.rad_deg120 D.paramAt_fourteen)
        (negTouch D NegSpecialAngle.rad_degNeg30 D.paramAt_neg8)
        (posTouch D PosSpecialAngle.rad_deg30 D.paramAt_eight)
        (negTouch D NegSpecialAngle.rad_degNeg60 D.paramAt_neg10)
        (posTouch D PosSpecialAngle.rad_deg60 D.paramAt_ten) hlp hrp
      exact ⟨⟨.case3 lp rp, hcert.1, hcert.2.1⟩,
        ⟨D, _, Or.inl rfl, hord, hcert.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lp, rp, hlp, hrp, rfl⟩)))))⟩,
        hcert.2.2.trans_le (hle_id hord)⟩
  rcases hres with ⟨⟨b, hb, z, hz⟩, hchain, hL⟩
  exact ⟨⟨b, z, hb, hz⟩, hchain, hL⟩

/-! ### 3. Main theorem (`thm:main`), scaling margin (`prop:scale`, `prop:scaled-cover`) -/

private lemma covered_of_nonpos_length {L : ℝ} (hL : L ≤ 0) {Γ : Set Plane}
    (hΓ : IsSimpleArcOfLengthAtMost L Γ) : IsCoveredBy wetzelTriangle Γ := by
  rcases (isSimpleArcOfLengthAtMost_def L Γ).mp hΓ with ⟨a, b, γ, hab, _, _, hvar, rfl⟩
  have hvar0 : eVariationOn γ (Set.Icc a b) = 0 :=
    le_antisymm (hvar.trans (by rw [ENNReal.ofReal_eq_zero.mpr hL])) zero_le
  have himg : γ '' Set.Icc a b = {γ a} := by
    ext X; constructor
    · rintro ⟨t, ht, rfl⟩
      have hed : edist (γ t) (γ a) = 0 :=
        le_antisymm ((eVariationOn.edist_le γ ht ⟨le_rfl, hab⟩).trans hvar0.le) zero_le
      exact mem_singleton_iff.mpr (edist_eq_zero.mp hed)
    · rintro rfl; exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  rw [himg]
  refine ⟨rigidMotion (γ a) 1 0 1 (by norm_num) (by norm_num), fun x hx => ?_⟩
  rcases mem_singleton_iff.mp hx with rfl
  refine ⟨wetzelV0, subset_convexHull ℝ _ (by simp), ?_⟩
  rw [rigidMotion_apply, wetzelV0_eq, plane_ext_iff_ce]
  have h00 : (!₂[(0 : ℝ), 0] : Plane) 0 = 0 := rfl
  have h01 : (!₂[(0 : ℝ), 0] : Plane) 1 = 0 := rfl
  rw [h00, h01]
  change ((γ a) 0 + 1 * 0 - 1 * 0 * 0 = (γ a) 0) ∧ ((γ a) 1 + 0 * 0 + 1 * 1 * 0 = (γ a) 1)
  exact ⟨by ring, by ring⟩

/-- Every simple rectifiable planar arc of length at most `10048 / 10000` is contained in a
congruent copy of `wetzelTriangle`. -/
theorem wetzel_triangle_covers_arcs_le_margin {L : ℝ} (hL : L ≤ (10048 : ℝ) / 10000)
    (Γ : Set Plane) (hΓ : IsSimpleArcOfLengthAtMost L Γ) : IsCoveredBy wetzelTriangle Γ := by
  by_cases hpos : 0 < L
  · by_contra huncov
    obtain ⟨N, _, hN_uncov⟩ := reduction_to_support_reduced_of_length hpos
      (hL.trans sideC_gt_scaledMargin.le) ⟨Γ, hΓ, huncov⟩
    linarith [(finite_case_tree_exhaustion N hN_uncov).2.2]
  · exact covered_of_nonpos_length (not_lt.mp hpos) hΓ

/-- **Main Theorem (`thm:main`)**:
Every planar unit arc (simple rectifiable curve of length at most `1`) is contained in a congruent
copy of Wetzel's $30^\circ\!-\!60^\circ\!-\!90^\circ$ triangle `wetzelTriangle`. -/
theorem wetzel_triangle_covers_unit_arcs (Γ : Set Plane) (hΓ : IsUnitArc Γ) :
    IsCoveredBy wetzelTriangle Γ :=
  wetzel_triangle_covers_arcs_le_margin (by norm_num) Γ ((isUnitArc_iff Γ).mp hΓ)

private noncomputable def rescaleIsometry (s : ℝ) (hs : 0 < s) (f : Plane ≃ᵢ Plane) :
    Plane ≃ᵢ Plane where
  toFun p := s • f (s⁻¹ • p)
  invFun q := s • f.symm (s⁻¹ • q)
  left_inv p := by simp [smul_smul, hs.ne']
  right_inv q := by simp [smul_smul, hs.ne']
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    rw [dist_smul₀, f.dist_eq, dist_smul₀, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- **Scale Invariance of Covering (`prop:scale`)**:
For `s > 0`, `IsCoveredBy C Γ` holds iff `IsCoveredBy (s • C) ((fun X => s • X) '' Γ)`. -/
theorem isCoveredBy_smul_iff {s : ℝ} (hs : 0 < s) (C Γ : Set Plane) :
    IsCoveredBy (s • C) ((fun X : Plane => s • X) '' Γ) ↔ IsCoveredBy C Γ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨rescaleIsometry s⁻¹ (inv_pos.mpr hs) f, fun x hx => ?_⟩
    obtain ⟨_, ⟨c, hcC, rfl⟩, hfc⟩ := hf ⟨x, hx, rfl⟩
    refine ⟨c, hcC, ?_⟩
    change s⁻¹ • f ((s⁻¹)⁻¹ • c) = x
    rw [inv_inv, hfc, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  · rintro ⟨f, hf⟩
    refine ⟨rescaleIsometry s hs f, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hcC, hfc⟩ := hf hx
    refine ⟨s • c, Set.smul_mem_smul_set hcC, ?_⟩
    change s • f (s⁻¹ • (s • c)) = s • x
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, hfc]

/-- Homothety scaling preserves `IsSimpleArcOfLengthAtMost` with length scaled by `s > 0`. -/
theorem isSimpleArcOfLengthAtMost_smul {s L : ℝ} (hs : 0 < s) {Γ : Set Plane}
    (hΓ : IsSimpleArcOfLengthAtMost L Γ) :
    IsSimpleArcOfLengthAtMost (s * L) ((fun X : Plane => s • X) '' Γ) := by
  rcases (isSimpleArcOfLengthAtMost_def L Γ).mp hΓ with
    ⟨a, b, γ, hab, hcont, hinj, hvar, rfl⟩
  rw [isSimpleArcOfLengthAtMost_def]
  refine ⟨a, b, fun t => s • γ t, hab, hcont.const_smul s, ?_, ?_, by rw [Set.image_image]⟩
  · intro x hx y hy hxy
    exact hinj hx hy (smul_right_injective Plane hs.ne' hxy)
  · let sNN : ℝ≥0 := ⟨s, hs.le⟩
    have hlip : LipschitzWith sNN (fun p : Plane => s • p) :=
      lipschitzWith_iff_dist_le_mul.mpr fun x y => by
        rw [dist_smul₀, Real.norm_of_nonneg hs.le]; rfl
    have hcomp := hlip.lipschitzOnWith.comp_eVariationOn_le (g := γ) (s := Set.Icc a b)
      (mapsTo_univ _ _)
    have hmul : (sNN : ENNReal) * eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal (s * L) := by
      have h1 : (sNN : ENNReal) = ENNReal.ofReal s := (ENNReal.ofReal_eq_coe_nnreal hs.le).symm
      rw [h1]
      by_cases hL : 0 ≤ L
      · rw [ENNReal.ofReal_mul hs.le]
        exact mul_le_mul_of_nonneg_left hvar zero_le
      · have hvar0 : eVariationOn γ (Set.Icc a b) = 0 :=
          le_antisymm (hvar.trans (by rw [ENNReal.ofReal_eq_zero.mpr (not_le.mp hL).le])) zero_le
        rw [hvar0, mul_zero]; exact zero_le
    exact hcomp.trans hmul

/-- **Certified Scaled Triangular Cover (`prop:scaled-cover`, `rem:conditional-scale`)**:
1. The homothetic copy `scaledCoverFactor • wetzelTriangle` (`T / 1.0048`) covers every planar
   unit arc.
2. Its planar Lebesgue area equals `scaledCoverFactor ^ 2 * wetzelArea` (`< Real.pi / 12`). -/
theorem scaled_wetzel_triangle_covers_unit_arcs :
    (∀ Γ : Set Plane, IsUnitArc Γ → IsCoveredBy (scaledCoverFactor • wetzelTriangle) Γ) ∧
      volume.real (scaledCoverFactor • wetzelTriangle) = scaledCoverFactor ^ 2 * wetzelArea ∧
      volume.real (scaledCoverFactor • wetzelTriangle) < Real.pi / 12 := by
  refine ⟨fun Γ hΓ => ?_, volume_real_scaledWetzelTriangle,
    volume_real_scaledWetzelTriangle_lt_sector⟩
  let r : ℝ := (10048 : ℝ) / 10000
  have hr_pos : 0 < r := by norm_num [r]
  have hcov_scaled := wetzel_triangle_covers_arcs_le_margin (L := r) (by norm_num [r])
    ((fun X : Plane => r • X) '' Γ)
    (by simpa [mul_one] using isSimpleArcOfLengthAtMost_smul hr_pos ((isUnitArc_iff Γ).mp hΓ))
  have hinv_img : (fun X : Plane => scaledCoverFactor • X) ''
      ((fun X : Plane => r • X) '' Γ) = Γ := by
    rw [Set.image_image]
    have hsm : (fun X : Plane => scaledCoverFactor • (r • X)) = id := by
      ext X; rw [smul_smul, scaledCoverFactor_def]; simp [r]
    simp [hsm]
  rw [← hinv_img, isCoveredBy_smul_iff scaledCoverFactor_pos]
  exact hcov_scaled

/-! ### 4. Non-collinear intended-domain non-vacuity checks -/

private noncomputable def bentArcCurve (a b t : ℝ) : Plane :=
  !₂[min a (max 0 t), max 0 (min b (t - a))]

private lemma bentArcCurve_fst (a b t : ℝ) : (bentArcCurve a b t) 0 = min a (max 0 t) := rfl
private lemma bentArcCurve_snd (a b t : ℝ) :
    (bentArcCurve a b t) 1 = max 0 (min b (t - a)) := rfl

private lemma bentArcCurve_zero {a b : ℝ} (ha : 0 < a) :
    bentArcCurve a b 0 = !₂[0, 0] := by
  rw [plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd, plane_ofLp_zero_ce, plane_ofLp_one_ce]
  exact ⟨by rw [max_eq_left le_rfl, min_eq_right ha.le],
    max_eq_left (min_le_of_right_le (by linarith))⟩

private lemma bentArcCurve_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bentArcCurve a b a = !₂[a, 0] := by
  rw [plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd, plane_ofLp_zero_ce, plane_ofLp_one_ce]
  exact ⟨by rw [max_eq_right ha.le, min_eq_left le_rfl],
    by rw [sub_self, min_eq_right hb.le, max_eq_left le_rfl]⟩

private lemma bentArcCurve_ab {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) :
    bentArcCurve a b (a + b) = !₂[a, b] := by
  rw [plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd, plane_ofLp_zero_ce, plane_ofLp_one_ce]
  exact ⟨min_eq_left (le_max_of_le_right (by linarith)),
    by rw [add_sub_cancel_left, min_eq_left le_rfl, max_eq_right hb.le]⟩

private lemma bentArcCurve_lipschitz {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    ∀ s t : ℝ, dist (bentArcCurve a b s) (bentArcCurve a b t) ≤ |s - t| := by
  intro s t
  let x : ℝ → ℝ := fun u => min a (max 0 u)
  let y : ℝ → ℝ := fun u => max 0 (min b (u - a))
  have hx : ∀ u v : ℝ, |x u - x v| ≤ |u - v| := fun u v => by
    have h1 : LipschitzWith 1 (fun u : ℝ => max (0 : ℝ) u) := LipschitzWith.id.const_max 0
    have h2 : LipschitzWith 1 x := h1.const_min a
    simpa [Real.dist_eq] using h2.dist_le_mul u v
  have hy : ∀ u v : ℝ, |y u - y v| ≤ |u - v| := fun u v => by
    have h0 : LipschitzWith 1 (fun u : ℝ => u - a) :=
      LipschitzWith.of_dist_le_mul fun p q => by simp [Real.dist_eq]
    have h1 : LipschitzWith 1 (fun u : ℝ => min b (u - a)) := h0.const_min b
    have h2 : LipschitzWith 1 y := h1.const_max 0
    simpa [Real.dist_eq] using h2.dist_le_mul u v
  have hsplit : ∀ u v : ℝ, u ≤ v →
      (x u - x v) ^ 2 + (y u - y v) ^ 2 ≤ (v - u) ^ 2 := fun u v huv => by
    by_cases hva : v ≤ a
    · have hyu : y u = 0 := max_eq_left (min_le_of_right_le (by linarith))
      have hyv : y v = 0 := max_eq_left (min_le_of_right_le (by linarith))
      rw [hyu, hyv, sub_zero, zero_pow two_ne_zero, add_zero]
      have hxa := hx u v; rw [abs_of_nonpos (sub_nonpos.mpr huv)] at hxa
      nlinarith [sq_abs (x u - x v), abs_nonneg (x u - x v)]
    · by_cases hua : a ≤ u
      · have hxu : x u = a := min_eq_left (le_max_of_le_right hua)
        have hxv : x v = a := min_eq_left (le_max_of_le_right (hua.trans huv))
        rw [hxu, hxv, sub_self, zero_pow two_ne_zero, zero_add]
        have hya := hy u v; rw [abs_of_nonpos (sub_nonpos.mpr huv)] at hya
        nlinarith [sq_abs (y u - y v), abs_nonneg (y u - y v)]
      · push Not at hva hua
        have hxv : x v = a := min_eq_left (le_max_of_le_right hva.le)
        have hyu : y u = 0 := max_eq_left (min_le_of_right_le (by linarith))
        have hxa_a : x a = a := min_eq_left (le_max_of_le_right le_rfl)
        have hya_a : y a = 0 := max_eq_left (min_le_of_right_le (sub_self a).le)
        have hxa : |x u - x v| ≤ a - u := by
          have h := hx u a; rw [hxv]
          rw [hxa_a, abs_of_nonpos (sub_nonpos.mpr hua.le)] at h; linarith
        have hyv : |y u - y v| ≤ v - a := by
          have h := hy a v; rw [hyu]
          rw [hya_a, abs_of_nonpos (sub_nonpos.mpr hva.le)] at h; linarith
        have hx2 : (x u - x v) ^ 2 ≤ (a - u) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x u - x v)]) hxa
        have hy2 : (y u - y v) ^ 2 ≤ (v - a) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y u - y v)]) hyv
        have hnn : 0 ≤ 2 * (a - u) * (v - a) := by positivity
        linarith
  rw [dist_plane_eq, bentArcCurve_fst, bentArcCurve_snd, bentArcCurve_fst, bentArcCurve_snd,
    Real.sqrt_le_iff]
  refine ⟨abs_nonneg _, ?_⟩
  rcases le_total s t with hst | hts
  · rw [sq_abs, show (s - t) ^ 2 = (t - s) ^ 2 by ring]; exact hsplit s t hst
  · rw [add_comm ((x s - x t) ^ 2), show (x s - x t) ^ 2 = (x t - x s) ^ 2 by ring,
      show (y s - y t) ^ 2 = (y t - y s) ^ 2 by ring, add_comm ((y t - y s) ^ 2), sq_abs]
    exact hsplit t s hts

private noncomputable def mkBentArc (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    SimplePolygonalArc where
  len := a + b
  len_pos := add_pos ha hb
  toFun := bentArcCurve a b
  toFun_of_le_zero t ht := by
    rw [bentArcCurve_zero ha, plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd,
      plane_ofLp_zero_ce, plane_ofLp_one_ce]
    exact ⟨by rw [max_eq_left ht, min_eq_right ha.le],
      max_eq_left (min_le_of_right_le (by linarith))⟩
  toFun_of_len_le t ht := by
    rw [bentArcCurve_ab ha hb, plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd,
      plane_ofLp_zero_ce, plane_ofLp_one_ce]
    exact ⟨min_eq_left (le_max_of_le_right (by linarith)),
      by rw [min_eq_left (by linarith), max_eq_right hb.le]⟩
  lipschitz_one := bentArcCurve_lipschitz ha hb
  injOn := by
    intro s hs t ht heq
    have h0 : min a (max 0 s) = min a (max 0 t) := congrArg (· 0) heq
    have h1 : max 0 (min b (s - a)) = max 0 (min b (t - a)) := congrArg (· 1) heq
    by_cases hs_le : s ≤ a <;> by_cases ht_le : t ≤ a
    · rw [max_eq_right hs.1, max_eq_right ht.1, min_eq_right hs_le, min_eq_right ht_le] at h0
      exact h0
    · push Not at ht_le
      have hx_s : min a (max 0 s) = s := by rw [max_eq_right hs.1, min_eq_right hs_le]
      have hx_t : min a (max 0 t) = a := min_eq_left (le_max_of_le_right ht_le.le)
      have hhy_s : max 0 (min b (s - a)) = 0 := max_eq_left (min_le_of_right_le (by linarith))
      have hhy_t : max 0 (min b (t - a)) = t - a := by
        rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith)]
      linarith
    · push Not at hs_le
      have hx_t : min a (max 0 t) = t := by rw [max_eq_right ht.1, min_eq_right ht_le]
      have hx_s : min a (max 0 s) = a := min_eq_left (le_max_of_le_right hs_le.le)
      have hhy_t : max 0 (min b (t - a)) = 0 := max_eq_left (min_le_of_right_le (by linarith))
      have hhy_s : max 0 (min b (s - a)) = s - a := by
        rw [min_eq_right (by linarith [hs.2]), max_eq_right (by linarith)]
      linarith
    · push Not at hs_le ht_le
      rw [min_eq_right (by linarith [hs.2]), min_eq_right (by linarith [ht.2]),
        max_eq_right (by linarith), max_eq_right (by linarith)] at h1
      linarith
  knots := [0, a, a + b]
  knots_head := rfl
  knots_last := rfl
  knots_pairwise_lt := by simp [ha, hb, add_pos ha hb]
  affine_on_knots := fun i t0 t1 hi0 hi1 => by
    have hvec0 : ∀ x y : ℝ, (![x, y] : Fin 2 → ℝ) 0 = x := fun _ _ => rfl
    have hvec1 : ∀ x y : ℝ, (![x, y] : Fin 2 → ℝ) 1 = y := fun _ _ => rfl
    rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi0 hi1
      subst hi0 hi1
      rw [bentArcCurve_zero ha, bentArcCurve_a ha hb]
      refine ⟨?_, fun u hu => ?_⟩
      · rw [dist_plane_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
          plane_ofLp_zero_ce, plane_ofLp_one_ce, sub_zero, sub_zero,
          Real.sqrt_eq_iff_eq_sq (by positivity) ha.le]
        ring
      · rw [plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd]
        have hua : (1 - u) * 0 + u * a = u * a := by ring
        rw [hua, max_eq_right (mul_nonneg hu.1 ha.le),
          min_eq_right (mul_le_of_le_one_left ha.le hu.2),
          max_eq_left (min_le_of_right_le (by nlinarith [hu.2, ha]))]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change u * a = (1 - u) * (![0, 0] : Fin 2 → ℝ) 0 + u * (![a, 0] : Fin 2 → ℝ) 0 ∧
          0 = (1 - u) * (![0, 0] : Fin 2 → ℝ) 1 + u * (![a, 0] : Fin 2 → ℝ) 1
        rw [hvec0, hvec0, hvec1, hvec1]
        exact ⟨by ring, by ring⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi0 hi1
      subst hi0 hi1
      rw [bentArcCurve_a ha hb, bentArcCurve_ab ha hb]
      refine ⟨?_, fun u hu => ?_⟩
      · rw [dist_plane_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
          plane_ofLp_zero_ce, plane_ofLp_one_ce,
          Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith : (0 : ℝ) ≤ a + b - a)]
        ring
      · rw [plane_ext_iff_ce, bentArcCurve_fst, bentArcCurve_snd]
        have huab : (1 - u) * a + u * (a + b) = a + u * b := by ring
        rw [huab, min_eq_left (le_max_of_le_right (by nlinarith [hu.1, ha, hb])),
          add_sub_cancel_left, min_eq_right (mul_le_of_le_one_left hb.le hu.2),
          max_eq_right (mul_nonneg hu.1 hb.le)]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change a = (1 - u) * (![a, 0] : Fin 2 → ℝ) 0 + u * (![a, b] : Fin 2 → ℝ) 0 ∧
          u * b = (1 - u) * (![a, 0] : Fin 2 → ℝ) 1 + u * (![a, b] : Fin 2 → ℝ) 1
        rw [hvec0, hvec0, hvec1, hvec1]
        exact ⟨by ring, by ring⟩
    · simp at hi1

/-- Explicit non-collinear bent unit V-arc (`(0, 0) -- (1/2, 0) -- (1/2, 1/2)`), witnessing
intended-domain non-vacuity of `wetzel_triangle_covers_unit_arcs` and
`scaled_wetzel_triangle_covers_unit_arcs`. -/
noncomputable def unitVeeArc : SimplePolygonalArc :=
  mkBentArc (1 / 2) (1 / 2) (by norm_num) (by norm_num)

/-- Non-collinearity of the three vertices of `unitVeeArc`. -/
theorem unitVeeArc_noncollinear :
    cross2 (unitVeeArc.toFun (1 / 2) - unitVeeArc.toFun 0)
      (unitVeeArc.toFun 1 - unitVeeArc.toFun 0) ≠ 0 := by
  have h0 : unitVeeArc.toFun 0 = !₂[0, 0] := bentArcCurve_zero (by norm_num)
  have h1 : unitVeeArc.toFun (1 / 2) = !₂[1 / 2, 0] := bentArcCurve_a (by norm_num) (by norm_num)
  have h2 : unitVeeArc.toFun 1 = !₂[1 / 2, 1 / 2] := by
    have hsum : bentArcCurve (1 / 2) (1 / 2) 1 = bentArcCurve (1 / 2) (1 / 2) (1 / 2 + 1 / 2) := by
      congr 1; norm_num
    exact hsum.trans (bentArcCurve_ab (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num))
  rw [h0, h1, h2, cross2_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    plane_ofLp_zero_ce, plane_ofLp_one_ce, plane_ofLp_zero_ce, plane_ofLp_one_ce,
    plane_ofLp_zero_ce, plane_ofLp_one_ce]
  norm_num

/-- `unitVeeArc.arcImage` is a genuine planar unit arc. -/
theorem unitVeeArc_isUnitArc : IsUnitArc unitVeeArc.arcImage :=
  isUnitArc_of_simplePolygonalArc unitVeeArc (by
    change (1 / 2 : ℝ) + 1 / 2 ≤ 1; norm_num)

/-- `unitVeeArc.arcImage` is covered both by `wetzelTriangle` and by the shrunk cover
`scaledCoverFactor • wetzelTriangle`. -/
theorem unitVeeArc_covered_by_scaledWetzel :
    IsCoveredBy wetzelTriangle unitVeeArc.arcImage ∧
      IsCoveredBy (scaledCoverFactor • wetzelTriangle) unitVeeArc.arcImage :=
  ⟨wetzel_triangle_covers_unit_arcs _ unitVeeArc_isUnitArc,
    scaled_wetzel_triangle_covers_unit_arcs.1 _ unitVeeArc_isUnitArc⟩

/-- Explicit non-collinear polygonal L-arc of length `2` (`(0, 0) -- (1, 0) -- (1, 1)`) whose
diameter `√2 > sideC` prevents covering by `wetzelTriangle`. -/
noncomputable def noncoveredEllArc : SimplePolygonalArc :=
  mkBentArc 1 1 one_pos one_pos

/-- `noncoveredEllArc.arcImage` is not contained in any congruent copy of `wetzelTriangle`. -/
theorem noncoveredEllArc_not_covered : ¬ IsCoveredBy wetzelTriangle noncoveredEllArc.arcImage := by
  rintro ⟨f, hf⟩
  obtain ⟨c₀, hc₀, hfc₀⟩ := hf (noncoveredEllArc.toFun_mem_arcImage 0)
  obtain ⟨c₂, hc₂, hfc₂⟩ := hf (noncoveredEllArc.toFun_mem_arcImage 2)
  have hdist_le : dist (noncoveredEllArc.toFun 0) (noncoveredEllArc.toFun 2) ≤ sideC := by
    rw [← hfc₀, ← hfc₂, f.dist_eq]; exact diam_wetzelTriangle_le_sideC hc₀ hc₂
  have h0 : noncoveredEllArc.toFun 0 = !₂[0, 0] := bentArcCurve_zero one_pos
  have h2 : noncoveredEllArc.toFun 2 = !₂[1, 1] := by
    have hsum : bentArcCurve 1 1 2 = bentArcCurve 1 1 (1 + 1) := by congr 1; norm_num
    exact hsum.trans (bentArcCurve_ab (a := 1) (b := 1) one_pos one_pos)
  have hdist_eq : dist (noncoveredEllArc.toFun 0) (noncoveredEllArc.toFun 2) = Real.sqrt 2 := by
    rw [h0, h2, dist_plane_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
      plane_ofLp_zero_ce, plane_ofLp_one_ce]
    norm_num
  have hsideC_lt : sideC < Real.sqrt 2 := by
    have hsq3 : Real.sqrt 3 < (1733 : ℝ) / 1000 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1733 / 1000 by norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hsq2 : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1414 / 1000 by norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hlt1 : sideC < (12 : ℝ) / 10 := by
      rw [show sideC = (3 + 4 * Real.sqrt 3) / 9 from rfl]; linarith
    linarith
  linarith

/-- Non-vacuity witness for `finite_case_tree_exhaustion`: there exists a genuine non-collinear
`NormalizedSupportObstruction 2` whose hull is not covered by `wetzelTriangle`. -/
theorem noncoveredEllObstruction_nonempty :
    ∃ N : NormalizedSupportObstruction 2, ¬ IsCoveredBy wetzelTriangle N.hull := by
  have h0 : noncoveredEllArc.toFun 0 = !₂[0, 0] := bentArcCurve_zero one_pos
  have h1 : noncoveredEllArc.toFun 1 = !₂[1, 0] := bentArcCurve_a one_pos one_pos
  have h2 : noncoveredEllArc.toFun 2 = !₂[1, 1] := by
    have hsum : bentArcCurve 1 1 2 = bentArcCurve 1 1 (1 + 1) := by congr 1; norm_num
    exact hsum.trans (bentArcCurve_ab (a := 1) (b := 1) one_pos one_pos)
  have hint : (interior (convexHull ℝ noncoveredEllArc.arcImage)).Nonempty := by
    refine interior_nonempty_of_three_noncollinear (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (noncoveredEllArc.toFun_mem_arcImage 0))
      (subset_convexHull ℝ _ (noncoveredEllArc.toFun_mem_arcImage 1))
      (subset_convexHull ℝ _ (noncoveredEllArc.toFun_mem_arcImage 2)) ?_
    rw [h0, h1, h2, cross2_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      plane_ofLp_zero_ce, plane_ofLp_one_ce, plane_ofLp_zero_ce, plane_ofLp_one_ce,
      plane_ofLp_zero_ce, plane_ofLp_one_ce]
    norm_num
  obtain ⟨f, t_neg3, t_0, t_3, hΛ⟩ := exists_parallel_lambda_contacts noncoveredEllArc hint
  have hlen : noncoveredEllArc.len ≤ 2 := by change (1 : ℝ) + 1 ≤ 2; norm_num
  let N := NormalizedSupportObstruction.ofLambdaPolygonalArc (by norm_num) noncoveredEllArc
    hlen f hΛ
  refine ⟨N, ?_⟩
  rw [NormalizedSupportObstruction.ofLambdaPolygonalArc_hull,
    isCoveredBy_convexHull_iff convex_wetzelTriangle]
  rintro ⟨g, hg⟩
  refine noncoveredEllArc_not_covered ⟨g.trans f.symm, fun x hx => ?_⟩
  obtain ⟨c, hc, hgc⟩ := hg ⟨x, hx, rfl⟩
  exact ⟨c, hc, by simpa using congrArg f.symm hgc⟩

/-- Explicit 5-vertex convex pentagon `conv{(0,0), (1,0), (-1, 1/10), (2, 1/10), (1/2, 7/2)}`
witnessing joint non-vacuity of the `TouchesSupport` hypotheses and `ModelFeasible` sets of
`buildBranchModel .case11b` and `buildBranchModel .case11c`. -/
noncomputable def noncoveredCase11Pentagon : Set Plane :=
  convexHull ℝ
    ({!₂[0, 0], !₂[1, 0], !₂[-1, 1 / 10], !₂[2, 1 / 10], !₂[1 / 2, 7 / 2]} : Set Plane)

private noncomputable def pentagonContacts (k2 : Int) : Plane :=
  if k2 = -6 then !₂[0, 0]
  else if k2 = 6 then !₂[1, 0]
  else if k2 = -13 ∨ k2 = -12 then !₂[-1, 1 / 10]
  else if k2 = 7 ∨ k2 = 12 ∨ k2 = 13 then !₂[2, 1 / 10]
  else !₂[1 / 2, 7 / 2]

private lemma isCompact_noncoveredCase11Pentagon : IsCompact noncoveredCase11Pentagon := by
  have hfin : ({!₂[0, 0], !₂[1, 0], !₂[-1, 1 / 10], !₂[2, 1 / 10], !₂[1 / 2, 7 / 2]} :
      Set Plane).Finite := by simp
  exact hfin.isCompact_convexHull ℝ

/-- `noncoveredCase11Pentagon` has diameter strictly exceeding `sideC` and is not covered by
`wetzelTriangle`. -/
theorem noncoveredCase11Pentagon_not_covered :
    ¬ IsCoveredBy wetzelTriangle noncoveredCase11Pentagon := by
  rintro ⟨f, hf⟩
  have h0 : (!₂[0, 0] : Plane) ∈ noncoveredCase11Pentagon :=
    subset_convexHull ℝ _ (by simp)
  have h4 : (!₂[1 / 2, 7 / 2] : Plane) ∈ noncoveredCase11Pentagon :=
    subset_convexHull ℝ _ (by simp)
  obtain ⟨c₀, hc₀, hfc₀⟩ := hf h0
  obtain ⟨c₄, hc₄, hfc₄⟩ := hf h4
  have hdist_le : dist (!₂[0, 0] : Plane) (!₂[1 / 2, 7 / 2] : Plane) ≤ sideC := by
    rw [← hfc₀, ← hfc₄, f.dist_eq]; exact diam_wetzelTriangle_le_sideC hc₀ hc₄
  have hdist_gt : (2 : ℝ) < dist (!₂[0, 0] : Plane) (!₂[1 / 2, 7 / 2] : Plane) := by
    rw [dist_plane_eq, plane_ofLp_zero_ce, plane_ofLp_one_ce,
      plane_ofLp_zero_ce, plane_ofLp_one_ce]
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsideC_lt : sideC < 2 := by
    have hsq3 : Real.sqrt 3 < (174 : ℝ) / 100 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 174 / 100 by norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rw [show sideC = (3 + 4 * Real.sqrt 3) / 9 from rfl]; linarith
  linarith

private lemma sqrt2_gt_lo : (141 : ℝ) / 100 < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 141 / 100 by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt2_lt_hi : Real.sqrt 2 < (142 : ℝ) / 100 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 142 / 100 by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt3_gt_lo : (173 : ℝ) / 100 < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 173 / 100 by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt3_lt_hi : Real.sqrt 3 < (174 : ℝ) / 100 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 174 / 100 by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt6_gt_lo : (244 : ℝ) / 100 < Real.sqrt 6 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 244 / 100 by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt6_lt_hi : Real.sqrt 6 < (245 : ℝ) / 100 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 245 / 100 by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma pentagon_touches (θ : ℝ) (X : Plane)
    (hX : X ∈ ({!₂[0, 0], !₂[1, 0], !₂[-1, 1 / 10], !₂[2, 1 / 10], !₂[1 / 2, 7 / 2]} : Set Plane))
    (hmax : ∀ Y : Plane,
      Y ∈ ({!₂[0, 0], !₂[1, 0], !₂[-1, 1 / 10], !₂[2, 1 / 10], !₂[1 / 2, 7 / 2]} : Set Plane) →
      Y 0 * Real.sin θ - Y 1 * Real.cos θ ≤ X 0 * Real.sin θ - X 1 * Real.cos θ) :
    TouchesSupport noncoveredCase11Pentagon θ X := by
  let S : Set Plane := {!₂[0, 0], !₂[1, 0], !₂[-1, 1 / 10], !₂[2, 1 / 10], !₂[1 / 2, 7 / 2]}
  have hS_fin : S.Finite := by simp [S]
  have hS_comp : IsCompact S := hS_fin.isCompact
  have hS_ne : S.Nonempty := ⟨!₂[0, 0], by simp [S]⟩
  rw [noncoveredCase11Pentagon, touchesSupport_convexHull hS_comp hS_ne hX,
    touchesSupport_iff_forall_le hS_comp]
  refine ⟨hX, fun Y hY => ?_⟩
  simpa only [supportProj_def] using hmax Y hY

private lemma pentagon_touches_all :
    (∀ k2, pentagonContacts k2 ∈ noncoveredCase11Pentagon) ∧
    TouchesSupport noncoveredCase11Pentagon 0 (!₂[0, 0]) ∧
    TouchesSupport noncoveredCase11Pentagon 0 (!₂[1, 0]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg (-150)) (!₂[1 / 2, 7 / 2]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg 150) (!₂[1 / 2, 7 / 2]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg (-120)) (!₂[1 / 2, 7 / 2]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg 120) (!₂[1 / 2, 7 / 2]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg (-105)) (!₂[-1, 1 / 10]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg 105) (!₂[2, 1 / 10]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg (-15)) (!₂[-1, 1 / 10]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg 15) (!₂[2, 1 / 10]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg (-90)) (!₂[-1, 1 / 10]) ∧
    TouchesSupport noncoveredCase11Pentagon (deg 90) (!₂[2, 1 / 10]) := by
  have h2l := sqrt2_gt_lo; have h2u := sqrt2_lt_hi
  have h3l := sqrt3_gt_lo; have h3u := sqrt3_lt_hi
  have h6l := sqrt6_gt_lo; have h6u := sqrt6_lt_hi
  have hvec0 : ∀ a b : ℝ, (![a, b] : Fin 2 → ℝ) 0 = a := fun _ _ => rfl
  have hvec1 : ∀ a b : ℝ, (![a, b] : Fin 2 → ℝ) 1 = b := fun _ _ => rfl
  have hpk : ∀ k2, pentagonContacts k2 ∈ noncoveredCase11Pentagon := fun k2 => by
    apply subset_convexHull ℝ _
    dsimp [pentagonContacts]
    split_ifs <;> simp
  have hcos150 : Real.cos (deg 150) = -(Real.sqrt 3 / 2) := by
    rw [show deg 150 = Real.pi - Real.pi / 6 by simp [deg_def]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin150 : Real.sin (deg 150) = 1 / 2 := by
    rw [show deg 150 = Real.pi - Real.pi / 6 by simp [deg_def]; ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos_n150 : Real.cos (deg (-150)) = -(Real.sqrt 3 / 2) := by
    rw [show deg (-150) = -deg 150 by simp [deg_def], Real.cos_neg, hcos150]
  have hsin_n150 : Real.sin (deg (-150)) = -(1 / 2) := by
    rw [show deg (-150) = -deg 150 by simp [deg_def], Real.sin_neg, hsin150]
  have hcos120 : Real.cos (deg 120) = -(1 / 2) := by
    rw [show deg 120 = Real.pi - Real.pi / 3 by simp [deg_def]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin120 : Real.sin (deg 120) = Real.sqrt 3 / 2 := by
    rw [show deg 120 = Real.pi - Real.pi / 3 by simp [deg_def]; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos_n120 : Real.cos (deg (-120)) = -(1 / 2) := by
    rw [show deg (-120) = -deg 120 by simp [deg_def], Real.cos_neg, hcos120]
  have hsin_n120 : Real.sin (deg (-120)) = -(Real.sqrt 3 / 2) := by
    rw [show deg (-120) = -deg 120 by simp [deg_def], Real.sin_neg, hsin120]
  have hcos105 : Real.cos (deg 105) = -(Real.sqrt 6 - Real.sqrt 2) / 4 := by
    rw [show deg 105 = Real.pi - deg 75 by simp [deg_def]; ring,
      Real.cos_pi_sub, cos_deg_75]; ring
  have hsin105 : Real.sin (deg 105) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
    rw [show deg 105 = Real.pi - deg 75 by simp [deg_def]; ring,
      Real.sin_pi_sub, sin_deg_75]
  have hcos_n105 : Real.cos (deg (-105)) = -(Real.sqrt 6 - Real.sqrt 2) / 4 := by
    rw [show deg (-105) = -deg 105 by simp [deg_def], Real.cos_neg, hcos105]
  have hsin_n105 : Real.sin (deg (-105)) = -(Real.sqrt 6 + Real.sqrt 2) / 4 := by
    rw [show deg (-105) = -deg 105 by simp [deg_def], Real.sin_neg, hsin105]; ring
  have hcos15 : Real.cos (deg 15) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
    rw [show deg 15 = Real.pi / 2 - deg 75 by simp [deg_def]; ring,
      Real.cos_pi_div_two_sub, sin_deg_75]
  have hsin15 : Real.sin (deg 15) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
    rw [show deg 15 = Real.pi / 2 - deg 75 by simp [deg_def]; ring,
      Real.sin_pi_div_two_sub, cos_deg_75]
  have hcos_n15 : Real.cos (deg (-15)) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
    rw [show deg (-15) = -deg 15 by simp [deg_def], Real.cos_neg, hcos15]
  have hsin_n15 : Real.sin (deg (-15)) = -(Real.sqrt 6 - Real.sqrt 2) / 4 := by
    rw [show deg (-15) = -deg 15 by simp [deg_def], Real.sin_neg, hsin15]; ring
  have hcos90 : Real.cos (deg 90) = 0 := by
    rw [show deg 90 = Real.pi / 2 by simp [deg_def]; ring, Real.cos_pi_div_two]
  have hsin90 : Real.sin (deg 90) = 1 := by
    rw [show deg 90 = Real.pi / 2 by simp [deg_def]; ring, Real.sin_pi_div_two]
  have hcos_n90 : Real.cos (deg (-90)) = 0 := by
    rw [show deg (-90) = -deg 90 by simp [deg_def], Real.cos_neg, hcos90]
  have hsin_n90 : Real.sin (deg (-90)) = -1 := by
    rw [show deg (-90) = -deg 90 by simp [deg_def], Real.sin_neg, hsin90]
  refine ⟨hpk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine pentagon_touches _ _ (by simp) fun Y hY => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [hvec0, hvec1, Real.sin_zero, Real.cos_zero,
        hcos150, hsin150, hcos_n150, hsin_n150, hcos120, hsin120, hcos_n120, hsin_n120,
        hcos105, hsin105, hcos_n105, hsin_n105, hcos15, hsin15, hcos_n15, hsin_n15,
        hcos90, hsin90, hcos_n90, hsin_n90]
      linarith

/-- Non-vacuity of `branch_cert_case11b` and `buildBranchModel .case11b`:
the closed SOCP model `.case11b` admits a feasible point realized by genuine `TouchesSupport`
contacts on `noncoveredCase11Pentagon`. -/
theorem case11b_modelFeasible_nonempty :
    ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel .case11b) z := by
  obtain ⟨hpk, h0a, h0b, hm150, h150, hm120, h120, hm105, h105, _, h15, hm90, h90⟩ :=
    pentagon_touches_all
  have hPn6 : pentagonContacts (-6) = !₂[0, 0] := by simp [pentagonContacts]
  have hP6 : pentagonContacts 6 = !₂[1, 0] := by simp [pentagonContacts]
  have hPm2 : pentagonContacts (-2) = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hP2 : pentagonContacts 2 = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hPm4 : pentagonContacts (-4) = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hP4 : pentagonContacts 4 = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hPm13 : pentagonContacts (-13) = !₂[-1, 1 / 10] := by simp [pentagonContacts]
  have hP7 : pentagonContacts 7 = !₂[2, 1 / 10] := by simp [pentagonContacts]
  have hPm12 : pentagonContacts (-12) = !₂[-1, 1 / 10] := by simp [pentagonContacts]
  have hP12 : pentagonContacts 12 = !₂[2, 1 / 10] := by simp [pentagonContacts]
  have hP6y : (pentagonContacts 6) 1 = 0 := by rw [hP6]; exact plane_vec2_one 1 0
  have hP6x : 0 ≤ (pentagonContacts 6) 0 := by
    rw [hP6, plane_vec2_zero]; norm_num
  exact (branch_cert_case11b isCompact_noncoveredCase11Pentagon noncoveredCase11Pentagon_not_covered
    hpk hPn6 (hPn6.symm ▸ h0a) hP6y hP6x (hP6.symm ▸ h0b) (hPm2.symm ▸ hm150) (hP2.symm ▸ h150)
    (hPm4.symm ▸ hm120) (hP4.symm ▸ h120) (hPm13.symm ▸ hm105) h105 (hP7.symm ▸ h15)
    (hPm12.symm ▸ hm90) (hP12.symm ▸ h90)).1

/-- Non-vacuity of `branch_cert_case11c` and `buildBranchModel .case11c`:
the closed 23-variable, 95-inequality SOCP model `.case11c` admits a feasible point realized by
genuine `TouchesSupport` contacts on `noncoveredCase11Pentagon`. -/
theorem case11c_modelFeasible_nonempty :
    ∃ z : Nat → ℝ, ModelFeasible (buildBranchModel .case11c) z := by
  obtain ⟨hpk, h0a, h0b, hm150, h150, hm120, h120, hm105, h105, hm15, h15, hm90, h90⟩ :=
    pentagon_touches_all
  have hPn6 : pentagonContacts (-6) = !₂[0, 0] := by simp [pentagonContacts]
  have hP6 : pentagonContacts 6 = !₂[1, 0] := by simp [pentagonContacts]
  have hPm2 : pentagonContacts (-2) = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hP2 : pentagonContacts 2 = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hPm4 : pentagonContacts (-4) = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hP4 : pentagonContacts 4 = !₂[1 / 2, 7 / 2] := by simp [pentagonContacts]
  have hPm13 : pentagonContacts (-13) = !₂[-1, 1 / 10] := by simp [pentagonContacts]
  have hP13 : pentagonContacts 13 = !₂[2, 1 / 10] := by simp [pentagonContacts]
  have hPm12 : pentagonContacts (-12) = !₂[-1, 1 / 10] := by simp [pentagonContacts]
  have hP12 : pentagonContacts 12 = !₂[2, 1 / 10] := by simp [pentagonContacts]
  have hP6y : (pentagonContacts 6) 1 = 0 := by rw [hP6]; exact plane_vec2_one 1 0
  have hP6x : 0 ≤ (pentagonContacts 6) 0 := by
    rw [hP6, plane_vec2_zero]; norm_num
  exact (branch_cert_case11c isCompact_noncoveredCase11Pentagon noncoveredCase11Pentagon_not_covered
    hpk hPn6 (hPn6.symm ▸ h0a) hP6y hP6x (hP6.symm ▸ h0b) (hPm2.symm ▸ hm150) (hP2.symm ▸ h150)
    (hPm4.symm ▸ hm120) (hP4.symm ▸ h120) (hPm13.symm ▸ hm105) (hP13.symm ▸ h105)
    (hPm13.symm ▸ hm15) (hP13.symm ▸ h15) (hPm12.symm ▸ hm90) (hP12.symm ▸ h90)).1

end Papers.arxiv_2606_14625
