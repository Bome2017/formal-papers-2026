module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.ChainBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded-Angle Hull Path Lemma and Corollary

Proves Lemma 1 (`lem:bounded-angle`) and Corollary 1 (`cor:bounded-angle`) of `arXiv:2608.09854`:
if a vertex `u ∈ P` has interior angle `∠ u ≤ θ < π`, then for every `v ∈ P` at least one of the
two convex-hull paths from `u` to `v` has length at most `|uv| / sin((π - θ) / 4)`. In particular,
when `∠ u ≤ 2π / 3`, `d_T(u, v) ≤ (√2 + √6) |uv|` (and `< 4 |uv|` for `u ≠ v`).

## Main results

* `CCWPolygon.exists_hullPath_le_of_angle_le` (Lemma `lem:bounded-angle`, hull-path bound).
* `CCWPolygon.graphDist_le_of_angle_le` (Lemma `lem:bounded-angle`, greedy-triangulation bound).
* `sin_pi_div_twelve`, `one_div_sin_pi_div_twelve`: exact trigonometric evaluation
  `1 / sin(π / 12) = √2 + √6`.
* `CCWPolygon.graphDist_le_of_angle_le_two_thirds_pi` (Corollary `cor:bounded-angle`).
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-! ### Helper geometric and trigonometric lemmas -/

/-- Exact evaluation `sin(π / 12) = (√6 - √2) / 4`. -/
theorem sin_pi_div_twelve : Real.sin (Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  have h12 : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [h12, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_four,
    Real.cos_pi_div_three, Real.sin_pi_div_four]
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq : Real.sqrt 3 / 2 * (Real.sqrt 2 / 2) - 1 / 2 * (Real.sqrt 2 / 2) =
      (Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4 := by ring
  rw [hsq, h6]

/-- Exact identity `1 / sin(π / 12) = √2 + √6`. -/
theorem one_div_sin_pi_div_twelve :
    1 / Real.sin (Real.pi / 12) = Real.sqrt 2 + Real.sqrt 6 := by
  rw [sin_pi_div_twelve]
  have hne : Real.sqrt 6 - Real.sqrt 2 ≠ 0 := by
    intro h
    have h1 : Real.sqrt 6 = Real.sqrt 2 := sub_eq_zero.mp h
    have h2 : (Real.sqrt 6) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [h1]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2
  have hprod : (Real.sqrt 6 - Real.sqrt 2) * (Real.sqrt 2 + Real.sqrt 6) = 4 := by
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  field_simp [hne]
  linarith

/-- Strict bound `√2 + √6 < 4`. -/
theorem sqrt_two_add_sqrt_six_lt_four : Real.sqrt 2 + Real.sqrt 6 < 4 := by
  have h1 : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : Real.sqrt 6 < 2.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- For nonzero vectors `e₁, e₂` and scalars `c₁ ≥ 0, c₂ > 0`, the angle between `-e₁` and
`c₁ • e₁ + c₂ • e₂` is at least `π - angle e₁ e₂`. -/
private lemma angle_neg_left_add_ge_pi_sub {e₁ e₂ : Point} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (hnonneg_col : ¬ ∃ t : ℝ, 0 ≤ t ∧ e₂ = (-t) • e₁)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    Real.pi - InnerProductGeometry.angle e₁ e₂ ≤
      InnerProductGeometry.angle (-e₁) (c₁ • e₁ + c₂ • e₂) := by
  -- Normalize to unit vectors `u₁, u₂`
  let u₁ : Point := (‖e₁‖)⁻¹ • e₁
  let u₂ : Point := (‖e₂‖)⁻¹ • e₂
  have hn1 : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁
  have hn2 : 0 < ‖e₂‖ := norm_pos_iff.mpr he₂
  have hu1_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le),
      inv_mul_cancel₀ hn1.ne']
  have hu2_norm : ‖u₂‖ = 1 := by
    dsimp [u₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le),
      inv_mul_cancel₀ hn2.ne']
  set a : ℝ := c₁ * ‖e₁‖
  set b : ℝ := c₂ * ‖e₂‖
  have ha : 0 ≤ a := mul_nonneg hc₁ hn1.le
  have hb : 0 < b := mul_pos hc₂ hn2
  have hv_eq : c₁ • e₁ + c₂ • e₂ = a • u₁ + b • u₂ := by
    dsimp [a, b, u₁, u₂]
    rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hn1.ne', mul_one,
      mul_assoc, mul_inv_cancel₀ hn2.ne', mul_one]
  have hang12 : InnerProductGeometry.angle e₁ e₂ = InnerProductGeometry.angle u₁ u₂ := by
    dsimp [u₁, u₂]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hn1),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hn2)]
  have hang_rhs : InnerProductGeometry.angle (-e₁) (c₁ • e₁ + c₂ • e₂) =
      InnerProductGeometry.angle (-u₁) (a • u₁ + b • u₂) := by
    rw [hv_eq]
    have hneg : -e₁ = ‖e₁‖ • (-u₁) := by
      dsimp [u₁]; rw [smul_neg, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul]
    rw [hneg, InnerProductGeometry.angle_smul_left_of_pos _ _ hn1]
  rw [hang12, hang_rhs]
  set v : Point := a • u₁ + b • u₂
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hnonneg_col
    refine ⟨(c₁ / c₂), div_nonneg hc₁ hc₂.le, ?_⟩
    have h1 : c₂ • e₂ = (-c₁) • e₁ := by
      have : c₁ • e₁ + c₂ • e₂ = 0 := hv_eq.trans h0
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
    have h2 : e₂ = (c₂⁻¹) • ((-c₁) • e₁) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hc₂.ne', one_smul]
    rw [h2, smul_smul]
    congr 1; ring
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set θ := InnerProductGeometry.angle u₁ u₂
  set c := Real.cos θ
  have hc_eq : @inner ℝ Point _ u₁ u₂ = c := by
    have h := InnerProductGeometry.cos_angle u₁ u₂
    rw [hu1_norm, hu2_norm, mul_one, div_one] at h
    exact h.symm
  have hc_ge : -1 ≤ c := Real.neg_one_le_cos θ
  have hc_le : c ≤ 1 := Real.cos_le_one θ
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hv_norm_sq : ‖v‖ ^ 2 = a ^ 2 + 2 * a * b * c + b ^ 2 := by
    dsimp [v]
    rw [norm_add_sq_real, norm_smul a u₁, norm_smul b u₂, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb.le, hu1_norm, hu2_norm, mul_one, mul_one,
      real_inner_smul_left u₁ (b • u₂) a, real_inner_smul_right u₁ u₂ b, hc_eq]
    ring
  have hinner_neg : @inner ℝ Point _ (-u₁) v = -(a + b * c) := by
    dsimp [v]
    rw [inner_neg_left, inner_add_right, real_inner_smul_right u₁ u₁ a,
      real_inner_smul_right u₁ u₂ b, real_inner_self_eq_norm_sq, hu1_norm, one_pow, mul_one, hc_eq]
  have hcos_rhs : Real.cos (InnerProductGeometry.angle (-u₁) v) = -(a + b * c) / ‖v‖ := by
    rw [InnerProductGeometry.cos_angle, hinner_neg, norm_neg, hu1_norm, one_mul]
  have hcos_lhs : Real.cos (Real.pi - θ) = -c := Real.cos_pi_sub θ
  have hcos_ineq : Real.cos (InnerProductGeometry.angle (-u₁) v) ≤ Real.cos (Real.pi - θ) := by
    rw [hcos_rhs, hcos_lhs, div_le_iff₀ hvn_pos]
    -- Need: -(a + b * c) ≤ -c * ‖v‖, i.e., c * ‖v‖ ≤ a + b * c
    by_cases hsign : a + b * c ≥ 0
    · by_cases hc0 : c ≤ 0
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc0 hvn_pos.le]
      · push Not at hc0
        have hsq : (c * ‖v‖) ^ 2 ≤ (a + b * c) ^ 2 := by
          have hdiff : (a + b * c) ^ 2 - c ^ 2 * (a ^ 2 + 2 * a * b * c + b ^ 2) =
              a * (1 - c ^ 2) * (a + 2 * b * c) := by ring
          rw [mul_pow, hv_norm_sq]
          have hpos2 : 0 ≤ a * (1 - c ^ 2) * (a + 2 * b * c) :=
            mul_nonneg (mul_nonneg ha h1c) (by nlinarith)
          linarith
        nlinarith [mul_nonneg hc0.le hvn_pos.le]
    · push Not at hsign
      have hc_neg : c < 0 := by nlinarith
      -- Both `-(a + b * c) > 0` and `-c * ‖v‖ > 0`; compare squares!
      have hsq : (-(a + b * c)) ^ 2 ≤ (-c * ‖v‖) ^ 2 := by
        have hdiff : c ^ 2 * (a ^ 2 + 2 * a * b * c + b ^ 2) - (a + b * c) ^ 2 =
            a * (1 - c ^ 2) * (-(a + 2 * b * c)) := by ring
        rw [mul_pow, hv_norm_sq]
        have hneg2 : 0 ≤ -(a + 2 * b * c) := by nlinarith
        have hpos2 : 0 ≤ a * (1 - c ^ 2) * (-(a + 2 * b * c)) :=
          mul_nonneg (mul_nonneg ha h1c) hneg2
        linarith
      nlinarith [mul_nonneg (show 0 ≤ -c by linarith) hvn_pos.le]
  have hmem1 : Real.pi - θ ∈ Icc 0 Real.pi :=
    ⟨by linarith [InnerProductGeometry.angle_le_pi u₁ u₂],
      by linarith [InnerProductGeometry.angle_nonneg u₁ u₂]⟩
  have hmem2 : InnerProductGeometry.angle (-u₁) v ∈ Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  by_contra hlt
  have hgt := Real.strictAntiOn_cos hmem2 hmem1 (not_le.mp hlt)
  linarith

/-- Positive scaling of rays preserves `EuclideanGeometry.angle`. -/
private lemma angle_add_smul_eq (u a b : Point) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    EuclideanGeometry.angle (u + s • (a - u)) u (u + t • (b - u)) =
      EuclideanGeometry.angle a u b := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht]

/-- If `v = λ₁ • w₁ + λ₂ • w₂` with `λ₁, λ₂ > 0` and `λ₁ + λ₂ = 1`, then
`angle u w₁ v = angle u w₁ w₂`. -/
private lemma angle_eq_of_mem_openSegment (u w₁ w₂ : Point) {t : ℝ} (ht0 : 0 < t) :
    EuclideanGeometry.angle u w₁ (AffineMap.lineMap w₁ w₂ t) =
      EuclideanGeometry.angle u w₁ w₂ := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, AffineMap.lineMap_apply_module]
  have hsub : (1 - t) • w₁ + t • w₂ - w₁ = t • (w₂ - w₁) := by module
  rw [hsub, InnerProductGeometry.angle_smul_right_of_pos _ _ ht0]

/-- Supporting-line orientation scaling identity: if `φ(w) = φ(v)` for the normal of edge `v' → v`,
then `orient w v p * orient v' v u = orient w v u * orient v' v p`. -/
private lemma orient_support_scale {v' v w u p : Point}
    (hsupp : orient v' v w = 0) :
    orient w v p * orient v' v u = orient w v u * orient v' v p := by
  rw [orient_eq] at hsupp
  simp only [orient_eq]
  have h1 : (v 0 - v' 0) * (w 1 - v 1) - (v 1 - v' 1) * (w 0 - v 0) = 0 := by linarith
  have hdiff : ((v 0 - w 0) * (p 1 - w 1) - (v 1 - w 1) * (p 0 - w 0)) *
        ((v 0 - v' 0) * (u 1 - v' 1) - (v 1 - v' 1) * (u 0 - v' 0)) -
      ((v 0 - w 0) * (u 1 - w 1) - (v 1 - w 1) * (u 0 - w 0)) *
        ((v 0 - v' 0) * (p 1 - v' 1) - (v 1 - v' 1) * (p 0 - v' 0)) =
      -((v 0 - v' 0) * (w 1 - v 1) - (v 1 - v' 1) * (w 0 - v 0)) *
        ((u 0 - v 0) * (p 1 - v 1) - (u 1 - v 1) * (p 0 - v 0)) := by ring
  rw [h1, neg_zero, zero_mul] at hdiff
  linarith

/-! ### Lemma 1 (`lem:bounded-angle`) and Corollary 1 (`cor:bounded-angle`) -/

namespace CCWPolygon

variable {P : Finset Point}

private lemma mem_ccwHullPath_shift_iff (C : CCWPolygon P) (i j : Fin P.card) (p : Point) :
    p ∈ C.ccwHullPath i j ↔ ∃ s ≤ cycDist i j, C.pt (cycShift i s) = p := by
  rw [ccwHullPath_eq, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, Nat.lt_succ_iff.mp (List.mem_range.mp hs), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, List.mem_range.mpr (Nat.lt_succ_of_le hs), rfl⟩

private lemma ccwHullPath_head (C : CCWPolygon P) (i j : Fin P.card) :
    (C.ccwHullPath i j).head? = some (C.pt i) := by
  rw [ccwHullPath_eq, List.head?_map]
  have hne : 0 < cycDist i j + 1 := Nat.succ_pos _
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_range]
  simp

private lemma ccwHullPath_getLast (C : CCWPolygon P) (i j : Fin P.card) :
    (C.ccwHullPath i j).getLast? = some (C.pt j) := by
  rw [ccwHullPath_eq, List.getLast?_map, List.getLast?_range]
  simp [cycShift_cycDist]

private lemma cwHullPath_head (C : CCWPolygon P) (i j : Fin P.card) :
    (C.cwHullPath i j).head? = some (C.pt i) := by
  rw [cwHullPath_eq, List.head?_reverse, C.ccwHullPath_getLast]

private lemma cwHullPath_getLast (C : CCWPolygon P) (i j : Fin P.card) :
    (C.cwHullPath i j).getLast? = some (C.pt j) := by
  rw [cwHullPath_eq, List.getLast?_reverse, C.ccwHullPath_head]

/-- **Lemma 1 (`lem:bounded-angle`, hull-path form)**: If vertex `i` has interior angle
`∠ u ≤ θ < π`, then for every vertex `j`, at least one of the two hull paths from `u` to `v`
has length at most `|uv| / sin((π - θ) / 4)`. -/
theorem exists_hullPath_le_of_angle_le (C : CCWPolygon P) (i j : Fin P.card) {θ : ℝ}
    (hθ : C.interiorAngle i ≤ θ) (hθπ : θ < Real.pi) :
    chainLength (C.ccwHullPath i j) ≤
        dist (C.pt i) (C.pt j) / Real.sin ((Real.pi - θ) / 4) ∨
      chainLength (C.cwHullPath i j) ≤
        dist (C.pt i) (C.pt j) / Real.sin ((Real.pi - θ) / 4) := by
  have h3 := C.three_le
  have hθ0 : 0 ≤ θ := by
    rw [C.interiorAngle_eq] at hθ
    exact le_trans (EuclideanGeometry.angle_nonneg _ _ _) hθ
  have hsin_pos : 0 < Real.sin ((Real.pi - θ) / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_le1 : Real.sin ((Real.pi - θ) / 4) ≤ 1 := Real.sin_le_one _
  have hdist_le_div : ∀ d : ℝ, 0 ≤ d → d ≤ d / Real.sin ((Real.pi - θ) / 4) := fun d hd ↦ by
    rw [le_div_iff₀ hsin_pos]; nlinarith
  by_cases hji : j = i
  · left; subst hji
    simp [ccwHullPath_eq, chainLength_singleton]
  · by_cases hjn : j = cycNext i
    · left; subst hjn
      rw [ccwHullPath_eq, cycDist_cycNext (by omega)]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.singleton_append,
        List.map_cons, List.map_nil, cycShift_zero, cycShift_one, chainLength_pair]
      exact hdist_le_div _ dist_nonneg
    · by_cases hjp : j = cycPrev i
      · right; subst hjp
        rw [cwHullPath_eq, chainLength_reverse, ccwHullPath_eq]
        have hd : cycDist (cycPrev i) i = 1 := by
          have := cycDist_cycNext (by omega) (cycPrev i)
          rwa [cycNext_cycPrev] at this
        rw [hd]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.singleton_append,
          List.map_cons, List.map_nil, cycShift_zero, cycShift_one, cycNext_cycPrev,
          chainLength_pair]
        rw [dist_comm]
        exact hdist_le_div _ dist_nonneg
      · -- General nonadjacent case: `j ∉ {i, cycNext i, cycPrev i}`
        set u := C.pt i
        set u₁ := C.pt (cycNext i)
        set u₂ := C.pt (cycPrev i)
        set v := C.pt j
        set v' := C.pt (cycPrev j)
        have hord_i : CycOrder (cycPrev i) i (cycNext i) := cycOrder_cycPrev_self_cycNext h3 i
        have hD_u : 0 < orient u u₁ u₂ := C.orient_pos_pt hord_i.cycle
        have hord_n_j : CycOrder i (cycNext i) j := cycOrder_cycNext_of_ne (by omega) hji hjn
        have hord_j_p : CycOrder i j (cycPrev i) := by
          have h1 : cycDist i (cycPrev i) = P.card - 1 := by
            have := cycDist_add_symm (cycPrev_ne (by omega) i)
            have h2 := cycDist_cycNext (by omega) (cycPrev i)
            rw [cycNext_cycPrev] at h2
            omega
          have hdj_pos : 0 < cycDist i j := (cycDist_pos_iff i j).mpr (Ne.symm hji)
          have hdj_lt : cycDist i j < P.card := cycDist_lt i j
          have hdj_ne : cycDist i j ≠ P.card - 1 := by
            intro heq
            have hshift := cycShift_cycDist i j
            have hshift2 := cycShift_cycDist i (cycPrev i)
            rw [heq, ← h1, hshift2] at hshift
            exact hjp hshift.symm
          exact (cycOrder_iff _ _ _).mpr ⟨hdj_pos, by omega⟩
        have ho_uu1v : 0 < orient u u₁ v := C.orient_pos_pt hord_n_j
        have ho_uvu2 : 0 < orient u v u₂ := C.orient_pos_pt hord_j_p
        -- Express `v - u = α • (u₁ - u) + β • (u₂ - u)` with `α, β > 0`
        set α := orient u v u₂ / orient u u₁ u₂
        set β := orient u u₁ v / orient u u₁ u₂
        have hα_pos : 0 < α := div_pos ho_uvu2 hD_u
        have hβ_pos : 0 < β := div_pos ho_uu1v hD_u
        have hv_vec : v - u = α • (u₁ - u) + β • (u₂ - u) := by
          refine point_ext ?_ ?_
          · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            dsimp [α, β]; field_simp [hD_u.ne']; simp only [orient_eq]; ring
          · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            dsimp [α, β]; field_simp [hD_u.ne']; simp only [orient_eq]; ring
        -- Supporting linear functional along edge `v' → v`
        let φ : Point → ℝ := fun z ↦ (v 1 - v' 1) * z 0 - (v 0 - v' 0) * z 1
        have hφ_sub : ∀ p : Point, φ v - φ p = orient v' v p := fun p ↦ by
          dsimp [φ]; rw [orient_eq]; ring
        have hφ_lin : ∀ a b : Point, ∀ r s : ℝ,
            φ (r • a + s • b) = r * φ a + s * φ b := fun a b r s ↦ by
          dsimp [φ]; ring
        have hφ_diff : ∀ a b : Point, φ (a - b) = φ a - φ b := fun a b ↦ by
          dsimp [φ]; ring
        have hv'_ne_i : i ≠ cycPrev j := by
          intro h
          have h1 := congrArg cycNext h
          rw [cycNext_cycPrev] at h1
          exact hjn h1.symm
        have hM_pos : 0 < orient v' v u := by
          have h1 : j = cycNext (cycPrev j) := (cycNext_cycPrev j).symm
          have hord := cycOrder_cycNext_of_ne (by omega) (i := cycPrev j) (k := i) hv'_ne_i
            (by rw [cycNext_cycPrev]; exact Ne.symm hji)
          rw [cycNext_cycPrev] at hord
          exact C.orient_pos_pt hord
        set M := φ (v - u)
        have hM_eq : M = orient v' v u := by dsimp [M]; rw [hφ_diff, hφ_sub]
        have hM_gt : 0 < M := hM_eq ▸ hM_pos
        set d₁ := φ (u₁ - u)
        set d₂ := φ (u₂ - u)
        have hM_comb : M = α * d₁ + β * d₂ := by
          dsimp [M, d₁, d₂]; rw [hv_vec, hφ_lin]
        -- Helper: CCW hull path lies in `△ u w₁ v` whenever `d₁ > 0`
        have hccw_in_tri : ∀ (hd₁ : 0 < d₁),
            let w₁ := u + (M / d₁) • (u₁ - u)
            ∀ z ∈ C.ccwHullPath i j, z ∈ convexHull ℝ ({u, w₁, v} : Set Point) := by
          intro hd₁ w₁ z hz
          have hw₁_supp : orient v' v w₁ = 0 := by
            rw [← hφ_sub]
            have h1 : φ (w₁ - u) = M := by
              dsimp [w₁]; rw [add_sub_cancel_left]
              have : φ ((M / d₁) • (u₁ - u) + (0 : ℝ) • 0) = (M / d₁) * d₁ + 0 * φ 0 :=
                hφ_lin (u₁ - u) 0 (M / d₁) 0
              simp only [zero_smul, add_zero, zero_mul] at this
              rw [this, div_mul_cancel₀ _ hd₁.ne']
            rw [hφ_diff] at h1
            dsimp [M] at h1; rw [hφ_diff] at h1; linarith
          have ho_uw1v : 0 < orient u w₁ v := by
            have heq : orient u w₁ v = (M / d₁) * orient u u₁ v := by
              dsimp [w₁]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
                smul_eq_mul]; ring
            rw [heq]; exact mul_pos (div_pos hM_gt hd₁) ho_uu1v
          rw [mem_convexHull_triple_iff_orient ho_uw1v]
          obtain ⟨s, hs_le, rfl⟩ := (C.mem_ccwHullPath_shift_iff i j z).mp hz
          set k := cycShift i s
          have h1 : 0 ≤ orient u w₁ (C.pt k) := by
            have heq : orient u w₁ (C.pt k) = (M / d₁) * orient u u₁ (C.pt k) := by
              dsimp [w₁]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
                smul_eq_mul]; ring
            rw [heq]; exact mul_nonneg (div_pos hM_gt hd₁).le (C.orient_hullEdge_nonneg i k)
          have h2 : 0 ≤ orient w₁ v (C.pt k) := by
            have hscale := orient_support_scale (u := u) (p := C.pt k) hw₁_supp
            have hnonneg_vp : 0 ≤ orient v' v (C.pt k) := by
              have := C.orient_hullEdge_nonneg (cycPrev j) k
              rwa [cycNext_cycPrev] at this
            have hpos_wvu : 0 < orient w₁ v u := by rwa [← orient_cycle u w₁ v]
            nlinarith [mul_nonneg hpos_wvu.le hnonneg_vp]
          have h3 : 0 ≤ orient v u (C.pt k) := by
            rw [orient_swap_ab, orient_swap_bc, neg_neg]
            by_cases hs0 : s = 0
            · subst hs0; simp [k, u]
            · by_cases hsj : s = cycDist i j
              · subst hsj; simp [k, cycShift_cycDist, v]
              · have hord_ikj : CycOrder i k j := by
                  rw [cycOrder_iff, cycDist_cycShift i (lt_of_le_of_lt hs_le (cycDist_lt i j))]
                  omega
                exact (C.orient_pos_pt hord_ikj).le
          exact ⟨h1, h2, h3⟩
        -- Helper: CW hull path lies in `△ u v w₂` whenever `d₂ > 0`
        have hcw_in_tri : ∀ (hd₂ : 0 < d₂),
            let w₂ := u + (M / d₂) • (u₂ - u)
            ∀ z ∈ C.cwHullPath i j, z ∈ convexHull ℝ ({u, v, w₂} : Set Point) := by
          intro hd₂ w₂ z hz
          have hw₂_supp : orient v' v w₂ = 0 := by
            rw [← hφ_sub]
            have h1 : φ (w₂ - u) = M := by
              dsimp [w₂]; rw [add_sub_cancel_left]
              have : φ ((M / d₂) • (u₂ - u) + (0 : ℝ) • 0) = (M / d₂) * d₂ + 0 * φ 0 :=
                hφ_lin (u₂ - u) 0 (M / d₂) 0
              simp only [zero_smul, add_zero, zero_mul] at this
              rw [this, div_mul_cancel₀ _ hd₂.ne']
            rw [hφ_diff] at h1
            dsimp [M] at h1; rw [hφ_diff] at h1; linarith
          have ho_uvw2 : 0 < orient u v w₂ := by
            have heq : orient u v w₂ = (M / d₂) * orient u v u₂ := by
              dsimp [w₂]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
                smul_eq_mul]; ring
            rw [heq]; exact mul_pos (div_pos hM_gt hd₂) ho_uvu2
          rw [mem_convexHull_triple_iff_orient ho_uvw2]
          rw [cwHullPath_eq, List.mem_reverse] at hz
          obtain ⟨s, hs_le, rfl⟩ := (C.mem_ccwHullPath_shift_iff j i z).mp hz
          set k := cycShift j s
          have h1 : 0 ≤ orient u v (C.pt k) := by
            by_cases hs0 : s = 0
            · subst hs0; simp [k, v]
            · by_cases hsi : s = cycDist j i
              · subst hsi; simp [k, cycShift_cycDist, u]
              · have hord_jki : CycOrder j k i := by
                  rw [cycOrder_iff, cycDist_cycShift j (lt_of_le_of_lt hs_le (cycDist_lt j i))]
                  omega
                exact (C.orient_pos_pt hord_jki.cycle.cycle).le
          have h2 : 0 ≤ orient v w₂ (C.pt k) := by
            have hscale := orient_support_scale (u := u) (p := C.pt k) hw₂_supp
            have hnonneg_vp : 0 ≤ orient v' v (C.pt k) := by
              have := C.orient_hullEdge_nonneg (cycPrev j) k
              rwa [cycNext_cycPrev] at this
            have hneg_w2vu : orient w₂ v u < 0 := by
              rw [orient_swap_ac]; linarith
            rw [orient_swap_ab]
            nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg_w2vu.le hnonneg_vp]
          have h3 : 0 ≤ orient w₂ u (C.pt k) := by
            have heq : orient w₂ u (C.pt k) = (M / d₂) * orient u₂ u (C.pt k) := by
              dsimp [w₂]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
                smul_eq_mul]; ring
            rw [heq]
            have hnonneg : 0 ≤ orient u₂ u (C.pt k) := by
              have := C.orient_hullEdge_nonneg (cycPrev i) k
              rwa [cycNext_cycPrev] at this
            exact mul_nonneg (div_pos hM_gt hd₂).le hnonneg
          exact ⟨h1, h2, h3⟩
        -- Helper: conclude from an angle lower bound `(π - θ) / 2 ≤ angle u w v`
        have hfinish_ccw : ∀ (hd₁ : 0 < d₁),
            let w₁ := u + (M / d₁) • (u₁ - u)
            (Real.pi - θ) / 2 ≤ EuclideanGeometry.angle u w₁ v →
            chainLength (C.ccwHullPath i j) ≤
              dist u v / Real.sin ((Real.pi - θ) / 4) := by
          intro hd₁ w₁ hang
          have hlen_le := convexChain_length_le_triangle_sides
            (C.ccwHullPath_isStrictConvexChain i j)
            (C.ccwHullPath_head i j) (C.ccwHullPath_getLast i j) (hccw_in_tri hd₁)
          have htri_le := dist_add_dist_le_div_sin_half_angle u v w₁ (φ := (Real.pi - θ) / 2)
            (by linarith) (by linarith [Real.pi_pos]) hang
          have hdiv : (Real.pi - θ) / 2 / 2 = (Real.pi - θ) / 4 := by ring
          rw [hdiv] at htri_le
          linarith
        have hfinish_cw : ∀ (hd₂ : 0 < d₂),
            let w₂ := u + (M / d₂) • (u₂ - u)
            (Real.pi - θ) / 2 ≤ EuclideanGeometry.angle u w₂ v →
            chainLength (C.cwHullPath i j) ≤
              dist u v / Real.sin ((Real.pi - θ) / 4) := by
          intro hd₂ w₂ hang
          have hsub : ∀ z ∈ C.cwHullPath i j, z ∈ convexHull ℝ ({u, w₂, v} : Set Point) := by
            intro z hz
            have heq : ({u, w₂, v} : Set Point) = {u, v, w₂} := by
              ext p; simp [or_comm]
            rw [heq]; exact hcw_in_tri hd₂ z hz
          have hlen_le := convexChain_length_le_triangle_sides
            (C.cwHullPath_isStrictConvexChain i j)
            (C.cwHullPath_head i j) (C.cwHullPath_getLast i j) hsub
          have htri_le := dist_add_dist_le_div_sin_half_angle u v w₂ (φ := (Real.pi - θ) / 2)
            (by linarith) (by linarith [Real.pi_pos]) hang
          have hdiv : (Real.pi - θ) / 2 / 2 = (Real.pi - θ) / 4 := by ring
          rw [hdiv] at htri_le
          linarith
        -- Non-collinearity of `u₁ - u` and `u₂ - u`
        have hu1_ne : u₁ - u ≠ 0 := by
          intro h; have h1 : u₁ = u := sub_eq_zero.mp h
          rw [h1] at hD_u; simp at hD_u
        have hu2_ne : u₂ - u ≠ 0 := by
          intro h; have h1 : u₂ = u := sub_eq_zero.mp h
          rw [h1] at hD_u; simp at hD_u
        have hnot_opp12 : ¬ ∃ t : ℝ, 0 ≤ t ∧ u₂ - u = (-t) • (u₁ - u) := by
          rintro ⟨t, _, ht⟩
          have h0 : orient u u₁ u₂ = 0 := by
            have h0' : (u₂ - u) 0 = (-t) * (u₁ - u) 0 := by
              have := congrArg (fun p : Point ↦ p 0) ht; simpa using this
            have h1' : (u₂ - u) 1 = (-t) * (u₁ - u) 1 := by
              have := congrArg (fun p : Point ↦ p 1) ht; simpa using this
            simp only [PiLp.sub_apply] at h0' h1'
            rw [orient_eq, h0', h1']; ring
          linarith
        have hnot_opp21 : ¬ ∃ t : ℝ, 0 ≤ t ∧ u₁ - u = (-t) • (u₂ - u) := by
          rintro ⟨t, _, ht⟩
          have h0 : orient u u₁ u₂ = 0 := by
            have h0' : (u₁ - u) 0 = (-t) * (u₂ - u) 0 := by
              have := congrArg (fun p : Point ↦ p 0) ht; simpa using this
            have h1' : (u₁ - u) 1 = (-t) * (u₂ - u) 1 := by
              have := congrArg (fun p : Point ↦ p 1) ht; simpa using this
            simp only [PiLp.sub_apply] at h0' h1'
            rw [orient_eq, h0', h1']; ring
          linarith
        -- Three cases on signs of `d₁, d₂`
        by_cases hd₁ : 0 < d₁
        · by_cases hd₂ : 0 < d₂
          · -- Case 1: supporting line hits BOTH rays at `w₁` and `w₂`
            let w₁ := u + (M / d₁) • (u₁ - u)
            let w₂ := u + (M / d₂) • (u₂ - u)
            have ht_pos : 0 < β * d₂ / M := div_pos (mul_pos hβ_pos hd₂) hM_gt
            have ht_lt1 : β * d₂ / M < 1 := by
              rw [div_lt_one hM_gt]
              have : 0 < α * d₁ := mul_pos hα_pos hd₁
              linarith
            have hv_line : v = AffineMap.lineMap w₁ w₂ (β * d₂ / M) := by
              rw [AffineMap.lineMap_apply_module]
              have h1t : 1 - β * d₂ / M = α * d₁ / M := by field_simp [hM_gt.ne']; linarith
              rw [h1t]
              refine point_ext ?_ ?_
              · have hx := congrArg (fun p : Point ↦ p 0) hv_vec
                dsimp only [w₁, w₂]
                simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx ⊢
                field_simp [hM_gt.ne', hd₁.ne', hd₂.ne']
                have hx' : v 0 = u 0 + α * (u₁ 0 - u 0) + β * (u₂ 0 - u 0) := by linarith
                rw [hx', hM_comb]; ring
              · have hy := congrArg (fun p : Point ↦ p 1) hv_vec
                dsimp only [w₁, w₂]
                simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy ⊢
                field_simp [hM_gt.ne', hd₁.ne', hd₂.ne']
                have hy' : v 1 = u 1 + α * (u₁ 1 - u 1) + β * (u₂ 1 - u 1) := by linarith
                rw [hy', hM_comb]; ring
            have hv_line_rev : v = AffineMap.lineMap w₂ w₁ (α * d₁ / M) := by
              rw [hv_line]
              have h1s : 1 - (α * d₁ / M) = β * d₂ / M := by field_simp [hM_gt.ne']; linarith
              rw [← h1s, AffineMap.lineMap_apply_one_sub]
            have hang1 : EuclideanGeometry.angle u w₁ v = EuclideanGeometry.angle u w₁ w₂ := by
              rw [hv_line]; exact angle_eq_of_mem_openSegment u w₁ w₂ ht_pos
            have hang2 : EuclideanGeometry.angle u w₂ v = EuclideanGeometry.angle u w₂ w₁ := by
              rw [hv_line_rev]
              exact angle_eq_of_mem_openSegment u w₂ w₁ (div_pos (mul_pos hα_pos hd₁) hM_gt)
            have hw1_ne_w2 : w₁ ≠ w₂ := by
              intro h
              have ho : orient u w₁ w₂ = (M / d₁) * (M / d₂) * orient u u₁ u₂ := by
                dsimp [w₁, w₂]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply,
                  PiLp.sub_apply, smul_eq_mul]; ring
              rw [h, orient_self_mid] at ho
              have hpos : 0 < (M / d₁) * (M / d₂) * orient u u₁ u₂ :=
                mul_pos (mul_pos (div_pos hM_gt hd₁) (div_pos hM_gt hd₂)) hD_u
              linarith
            have hsum_tri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi u hw1_ne_w2
            have hang_u : EuclideanGeometry.angle w₁ u w₂ = C.interiorAngle i := by
              rw [C.interiorAngle_eq]
              dsimp only [w₁, w₂]
              rw [angle_add_smul_eq u u₁ u₂ (div_pos hM_gt hd₁) (div_pos hM_gt hd₂),
                EuclideanGeometry.angle_comm]
            have hsum_ge : Real.pi - θ ≤
                EuclideanGeometry.angle u w₁ v + EuclideanGeometry.angle u w₂ v := by
              rw [hang1, hang2]
              rw [EuclideanGeometry.angle_comm w₂ w₁ u] at hsum_tri
              linarith
            rcases le_total (EuclideanGeometry.angle u w₁ v) (EuclideanGeometry.angle u w₂ v)
              with hle | hle
            · right; exact hfinish_cw hd₂ (by linarith)
            · left; exact hfinish_ccw hd₁ (by linarith)
          · -- Case 2: `d₁ > 0` and `d₂ ≤ 0`
            left
            push Not at hd₂
            let w₁ := u + (M / d₁) • (u₁ - u)
            refine hfinish_ccw hd₁ ?_
            have hv_sub : v - w₁ = (-β * d₂ / d₁) • (u₁ - u) + β • (u₂ - u) := by
              have h1 : α - M / d₁ = -β * d₂ / d₁ := by
                field_simp [hd₁.ne']; linarith
              calc v - w₁ = (v - u) - (M / d₁) • (u₁ - u) := by dsimp [w₁]; abel
                _ = (α • (u₁ - u) + β • (u₂ - u)) - (M / d₁) • (u₁ - u) := by rw [hv_vec]
                _ = (α - M / d₁) • (u₁ - u) + β • (u₂ - u) := by module
                _ = (-β * d₂ / d₁) • (u₁ - u) + β • (u₂ - u) := by rw [h1]
            have hu_sub : u - w₁ = (M / d₁) • (-(u₁ - u)) := by
              dsimp [w₁]; rw [smul_neg]; abel
            have hang_eq : EuclideanGeometry.angle u w₁ v =
                InnerProductGeometry.angle (-(u₁ - u))
                  ((-β * d₂ / d₁) • (u₁ - u) + β • (u₂ - u)) := by
              simp only [EuclideanGeometry.angle, vsub_eq_sub, hu_sub, hv_sub]
              exact InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hM_gt hd₁)
            have hnum : 0 ≤ -β * d₂ := by
              rw [neg_mul]
              exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hβ_pos.le hd₂)
            have hc1 : 0 ≤ -β * d₂ / d₁ := div_nonneg hnum hd₁.le
            have hge := angle_neg_left_add_ge_pi_sub hu1_ne hu2_ne hnot_opp12 hc1 hβ_pos
            have hiu : InnerProductGeometry.angle (u₁ - u) (u₂ - u) = C.interiorAngle i := by
              rw [C.interiorAngle_eq, EuclideanGeometry.angle_comm]; rfl
            rw [hang_eq]
            linarith
        · -- Case 3: `d₁ ≤ 0`, so `d₂ > 0`
          right
          push Not at hd₁
          have hd₂ : 0 < d₂ := by
            have h1 : α * d₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hd₁
            have h2 : 0 < β * d₂ := by linarith [hM_gt, hM_comb]
            exact pos_of_mul_pos_right h2 hβ_pos.le
          let w₂ := u + (M / d₂) • (u₂ - u)
          refine hfinish_cw hd₂ ?_
          have hv_sub : v - w₂ = (-α * d₁ / d₂) • (u₂ - u) + α • (u₁ - u) := by
            have h1 : β - M / d₂ = -α * d₁ / d₂ := by
              field_simp [hd₂.ne']; linarith
            calc v - w₂ = (v - u) - (M / d₂) • (u₂ - u) := by dsimp [w₂]; abel
              _ = (α • (u₁ - u) + β • (u₂ - u)) - (M / d₂) • (u₂ - u) := by rw [hv_vec]
              _ = (β - M / d₂) • (u₂ - u) + α • (u₁ - u) := by module
              _ = (-α * d₁ / d₂) • (u₂ - u) + α • (u₁ - u) := by rw [h1]
          have hu_sub : u - w₂ = (M / d₂) • (-(u₂ - u)) := by
            dsimp [w₂]; rw [smul_neg]; abel
          have hang_eq : EuclideanGeometry.angle u w₂ v =
              InnerProductGeometry.angle (-(u₂ - u))
                ((-α * d₁ / d₂) • (u₂ - u) + α • (u₁ - u)) := by
            simp only [EuclideanGeometry.angle, vsub_eq_sub, hu_sub, hv_sub]
            exact InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hM_gt hd₂)
          have hnum : 0 ≤ -α * d₁ := by
            rw [neg_mul]
            exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hα_pos.le hd₁)
          have hc1 : 0 ≤ -α * d₁ / d₂ := div_nonneg hnum hd₂.le
          have hge := angle_neg_left_add_ge_pi_sub hu2_ne hu1_ne hnot_opp21 hc1 hα_pos
          have hiu : InnerProductGeometry.angle (u₂ - u) (u₁ - u) = C.interiorAngle i := by
            rw [C.interiorAngle_eq]; rfl
          rw [hang_eq]
          linarith

/-- **Lemma 1 (`lem:bounded-angle`, greedy-triangulation form)**: If `∠ u ≤ θ < π`, then for
every vertex `v ∈ P`, `d_T(u, v) ≤ |uv| / sin((π - θ) / 4)`. -/
theorem graphDist_le_of_angle_le (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) {θ : ℝ}
    (hθ : C.interiorAngle i ≤ θ) (hθπ : θ < Real.pi) :
    graphDist (greedyTriangulation P L) (C.pt i) (C.pt j) ≤
      dist (C.pt i) (C.pt j) / Real.sin ((Real.pi - θ) / 4) := by
  rcases C.exists_hullPath_le_of_angle_le i j hθ hθπ with h1 | h2
  · exact (C.graphDist_le_ccwHullPath hL i j).trans h1
  · exact (C.graphDist_le_cwHullPath hL i j).trans h2

/-- **Corollary 1 (`cor:bounded-angle`)**: If `∠ u ≤ 2π / 3`, then for every `v ∈ P`,
`d_T(u, v) ≤ (1 / sin(π / 12)) |uv| = (√2 + √6) |uv|`, and in particular `d_T(u, v) < 4 |uv|`
when `u ≠ v`. -/
theorem graphDist_le_of_angle_le_two_thirds_pi (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card)
    (hθ : C.interiorAngle i ≤ 2 * Real.pi / 3) :
    graphDist (greedyTriangulation P L) (C.pt i) (C.pt j) ≤
      (Real.sqrt 2 + Real.sqrt 6) * dist (C.pt i) (C.pt j) ∧
    (i ≠ j → graphDist (greedyTriangulation P L) (C.pt i) (C.pt j) <
      4 * dist (C.pt i) (C.pt j)) := by
  have h1 := C.graphDist_le_of_angle_le hL i j hθ (by linarith [Real.pi_pos])
  have hpi12 : (Real.pi - 2 * Real.pi / 3) / 4 = Real.pi / 12 := by ring
  rw [hpi12, div_eq_mul_inv, mul_comm] at h1
  have hinv : (Real.sin (Real.pi / 12))⁻¹ = Real.sqrt 2 + Real.sqrt 6 := by
    simpa [one_div] using one_div_sin_pi_div_twelve
  rw [hinv] at h1
  refine ⟨h1, fun hij ↦ ?_⟩
  have hpos : 0 < dist (C.pt i) (C.pt j) :=
    dist_pos.mpr (fun heq ↦ hij (C.pt_injective heq))
  have hlt : (Real.sqrt 2 + Real.sqrt 6) * dist (C.pt i) (C.pt j) <
      4 * dist (C.pt i) (C.pt j) :=
    mul_lt_mul_of_pos_right sqrt_two_add_sqrt_six_lt_four hpos
  linarith

end CCWPolygon

end Papers.arxiv_2608_09854
