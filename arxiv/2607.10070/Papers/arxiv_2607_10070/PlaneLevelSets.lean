module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, "Characterization of
   bichromatic maximum-sum matchings of points and matching equilibrium", arXiv:2607.10070,
   https://arxiv.org/abs/2607.10070. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10070.Defs
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Planar Distance-Difference Level Sets

Geometric and cardinality properties of distance-difference level sets in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` for both squared Euclidean distance and Euclidean distance.

## Main declarations

- `hasPathConnectedLevelSets_sqDist`, `isAdmissiblePlaneSemimetric_sqDist`: path-connectedness of
  distance-difference level sets and admissibility of squared Euclidean distance.
- `hasPathConnectedLevelSets_dist`, `isAdmissiblePlaneSemimetric_dist`: path-connectedness of
  distance-difference level sets (lines, exterior rays, and hyperbola branches) and admissibility of
  Euclidean distance.
- `encard_inter_dist_diff_levelSet_le_two`, `finite_inter_dist_diff_levelSet`,
  `ncard_inter_dist_diff_levelSet_le_two`: two Euclidean distance-difference level sets with
  noncollinear foci intersect in at most two points.
- `line_inter_dist_diff_levelSet_trichotomy`: a line meeting a Euclidean distance-difference level
  set in at least three points is either the perpendicular bisector of the foci or the line
  through the foci with all intersection points on a single exterior ray.

## Source correspondence

- `main.tex`: Subsection `\label{subsec:bic-1}` (property P4 for
  squared Euclidean and Euclidean distances) and Subsubsection `\label{subsubsec:bic-2-2}`
  (`\label{lem:tech-1}` and `\label{lem:tech-2}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10070

open scoped RealInnerProductSpace unitInterval

/-! ### Path-Connectedness of Level Sets for `sqDist` and `dist` -/

private lemma sqDist_diff_eq (p q z : EuclideanSpace ℝ (Fin 2)) :
    sqDist p z - sqDist q z = 2 * ⟪z, q - p⟫ + (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
  rw [sqDist_eq_norm_sq, sqDist_eq_norm_sq, norm_sub_sq_real, norm_sub_sq_real]
  rw [real_inner_comm (q - p) z, inner_sub_left]
  ring

/-- Distance-difference level sets for squared Euclidean distance are path-connected. -/
theorem hasPathConnectedLevelSets_sqDist : HasPathConnectedLevelSets sqDist := by
  rw [hasPathConnectedLevelSets_def]
  intro p q _ t x hx y hy
  simp only [Set.mem_ofPred_eq] at hx hy
  refine JoinedIn.of_segment_subset ?_
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  rcases hz with ⟨s, _, rfl⟩
  change sqDist p (AffineMap.lineMap x y s) - sqDist q (AffineMap.lineMap x y s) = t
  rw [sqDist_diff_eq, AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  have hx' := hx
  have hy' := hy
  rw [sqDist_diff_eq] at hx' hy'
  linear_combination (1 - s) * hx' + s * hy'

/-- Squared Euclidean distance is an admissible planar semimetric. -/
theorem isAdmissiblePlaneSemimetric_sqDist : IsAdmissiblePlaneSemimetric sqDist := by
  exact isAdmissiblePlaneSemimetric_iff.mpr
    ⟨continuous_sqDist, isPlaneSemimetric_sqDist, hasPathConnectedLevelSets_sqDist⟩

private lemma joinedIn_dist_diff_zero (p q x y : EuclideanSpace ℝ (Fin 2))
    (hx : dist p x - dist q x = 0) (hy : dist p y - dist q y = 0) :
    JoinedIn {z : EuclideanSpace ℝ (Fin 2) | dist p z - dist q z = 0} x y := by
  have hx' : x ∈ AffineSubspace.perpBisector p q := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq']
    linarith
  have hy' : y ∈ AffineSubspace.perpBisector p q := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq']
    linarith
  refine JoinedIn.of_segment_subset ?_
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  rcases hz with ⟨s, _, rfl⟩
  have hz' : AffineMap.lineMap x y s ∈ AffineSubspace.perpBisector p q :=
    AffineMap.lineMap_mem s hx' hy'
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq'] at hz'
  change dist p (AffineMap.lineMap x y s) - dist q (AffineMap.lineMap x y s) = 0
  linarith

private lemma joinedIn_dist_diff_pos_endpoint {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : dist p x - dist q x = dist p q)
    (hy : dist p y - dist q y = dist p q) :
    JoinedIn {z : EuclideanSpace ℝ (Fin 2) | dist p z - dist q z = dist p q} x y := by
  have hwx : Wbtw ℝ p q x := by
    rw [← dist_add_dist_eq_iff]
    linarith
  have hwy : Wbtw ℝ p q y := by
    rw [← dist_add_dist_eq_iff]
    linarith
  obtain ⟨r₁, hr₁, rfl⟩ := hwx.right_mem_image_Ici_of_left_ne hpq
  obtain ⟨r₂, hr₂, rfl⟩ := hwy.right_mem_image_Ici_of_left_ne hpq
  rw [Set.mem_Ici] at hr₁ hr₂
  refine JoinedIn.of_segment_subset ?_
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  rcases hz with ⟨s, hs, rfl⟩
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hline :
      AffineMap.lineMap (AffineMap.lineMap p q r₁) (AffineMap.lineMap p q r₂) s =
        AffineMap.lineMap p q ((1 - s) * r₁ + s * r₂) := by
    simp only [AffineMap.lineMap_apply_module]
    module
  have hr : 1 ≤ (1 - s) * r₁ + s * r₂ := by nlinarith
  have hwz : Wbtw ℝ p q (AffineMap.lineMap p q ((1 - s) * r₁ + s * r₂)) := by
    rw [wbtw_iff_left_eq_or_right_mem_image_Ici]
    exact Or.inr ⟨(1 - s) * r₁ + s * r₂, hr, rfl⟩
  rw [← dist_add_dist_eq_iff] at hwz
  change dist p (AffineMap.lineMap _ _ s) - dist q (AffineMap.lineMap _ _ s) = dist p q
  rw [hline]
  linarith

private lemma norm_sq_ortho_comb (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (h1 : ⟪e₁, e₁⟫ = 1) (h2 : ⟪e₂, e₂⟫ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (u v : ℝ) :
    ‖u • e₁ + v • e₂‖ ^ 2 = u ^ 2 + v ^ 2 := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h1, h2, h12, h21]
  ring

private lemma norm_sq_sub_unit_smul (h w : EuclideanSpace ℝ (Fin 2)) (hw : ⟪w, w⟫ = 1) (α : ℝ) :
    ‖h - α • w‖ ^ 2 = ‖h‖ ^ 2 - 2 * α * ⟪h, w⟫ + α ^ 2 := by
  have hw_sq : ‖w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hw]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw_sq,
    real_inner_comm h w]
  ring

private lemma norm_sq_add_add_smul (q h w : EuclideanSpace ℝ (Fin 2))
    (hqw : ⟪q, w⟫ = 0) (hw : ⟪w, w⟫ = 1) (s : ℝ) :
    ‖q + h + s • w‖ ^ 2 = ‖q‖ ^ 2 + ‖h‖ ^ 2 + s ^ 2 + 2 * ⟪q, h⟫ + 2 * ⟪h, w⟫ * s := by
  have hw_sq : ‖w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hw]
  have hwq : ⟪w, q⟫ = 0 := by rw [real_inner_comm q w, hqw]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw_sq, hwq]
  rw [real_inner_comm q h, real_inner_comm h w, hqw]
  ring

private lemma ortho_decomp_plane (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (hsq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) (he₂ : e₂ = !₂[-e₁ 1, e₁ 0])
    (w : EuclideanSpace ℝ (Fin 2)) : w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  subst he₂
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linear_combination -w 0 * hsq, by linear_combination -w 1 * hsq⟩

private lemma joinedIn_dist_diff_strict_branch {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    {t : ℝ} (ht_pos : 0 < |t|) (ht_lt : |t| < dist p q)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : dist p x - dist q x = t)
    (hy : dist p y - dist q y = t) :
    JoinedIn {z : EuclideanSpace ℝ (Fin 2) | dist p z - dist q z = t} x y := by
  set d := dist p q
  have hd_pos : 0 < d := dist_pos.mpr hpq
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set c := d / 2
  have hc_pos : 0 < c := by positivity
  set m := midpoint ℝ p q
  set e₁ : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (q - p)
  set e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
  have hqp_norm : ‖q - p‖ = d := by rw [← dist_eq_norm, dist_comm]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hqp_norm, inv_mul_cancel₀ hd_ne]
  have he₁_inner : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq e₁
    rw [Fin.sum_univ_two, he₁_norm, one_pow] at h
    exact h.symm
  have he₂_inner : ⟪e₂, e₂⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, e₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [he₁_sq]
  have he₁₂_inner : ⟪e₁, e₂⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, e₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ :=
    ortho_decomp_plane e₁ e₂ he₁_sq rfl
  have hm_sub_p : m - p = c • e₁ := by
    change midpoint ℝ p q -ᵥ p = c • e₁
    rw [midpoint_vsub_left, invOf_eq_inv, vsub_eq_sub]
    have hqp : q - p = d • e₁ := by
      simp only [e₁, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
    rw [hqp, smul_smul]
    congr 1
    dsimp only [c]
    ring
  have hm_sub_q : m - q = (-c) • e₁ := by
    change midpoint ℝ p q -ᵥ q = (-c) • e₁
    rw [midpoint_vsub_right, invOf_eq_inv, vsub_eq_sub]
    have hpq_vec : p - q = (-d) • e₁ := by
      simp only [e₁, smul_smul, neg_mul, mul_inv_cancel₀ hd_ne, neg_smul, one_smul, neg_sub]
    rw [hpq_vec, smul_smul]
    congr 1
    dsimp only [c]
    ring
  have hdist_pt : ∀ u v : ℝ,
      dist p (m + u • e₁ + v • e₂) = √((u + c) ^ 2 + v ^ 2) ∧
        dist q (m + u • e₁ + v • e₂) = √((u - c) ^ 2 + v ^ 2) := by
    intro u v
    have hzp : m + u • e₁ + v • e₂ - p = (u + c) • e₁ + v • e₂ := by
      calc m + u • e₁ + v • e₂ - p = (m - p) + u • e₁ + v • e₂ := by abel
        _ = c • e₁ + u • e₁ + v • e₂ := by rw [hm_sub_p]
        _ = (u + c) • e₁ + v • e₂ := by module
    have hzq : m + u • e₁ + v • e₂ - q = (u - c) • e₁ + v • e₂ := by
      calc m + u • e₁ + v • e₂ - q = (m - q) + u • e₁ + v • e₂ := by abel
        _ = (-c) • e₁ + u • e₁ + v • e₂ := by rw [hm_sub_q]
        _ = (u - c) • e₁ + v • e₂ := by module
    constructor
    · rw [dist_comm, dist_eq_norm, hzp, ← Real.sqrt_sq (norm_nonneg _),
        norm_sq_ortho_comb e₁ e₂ he₁_inner he₂_inner he₁₂_inner]
    · rw [dist_comm, dist_eq_norm, hzq, ← Real.sqrt_sq (norm_nonneg _),
        norm_sq_ortho_comb e₁ e₂ he₁_inner he₂_inner he₁₂_inner]
  set a := t / 2
  have ha_ne : a ≠ 0 := div_ne_zero (abs_pos.mp ht_pos) two_ne_zero
  have ha_abs_lt : |a| < c := by
    have ht_abs : |t| = 2 * |a| := by
      dsimp only [a]
      rw [abs_div, abs_two]
      ring
    have hd_c : d = 2 * c := by dsimp only [c]; ring
    linarith
  have hca_pos : 0 < c ^ 2 - a ^ 2 := by
    have hsq : a ^ 2 < c ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hc_pos])
    linarith
  set b := √(c ^ 2 - a ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hca_pos
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hb_sq : b ^ 2 = c ^ 2 - a ^ 2 := Real.sq_sqrt hca_pos.le
  have hfwd : ∀ z : EuclideanSpace ℝ (Fin 2), dist p z - dist q z = t →
      ⟪z - m, e₁⟫ = a * √(1 + ⟪z - m, e₂⟫ ^ 2 / b ^ 2) := by
    intro z hz
    set u := ⟪z - m, e₁⟫
    set v := ⟪z - m, e₂⟫
    have hz_eq : z = m + u • e₁ + v • e₂ := by
      calc z = m + (z - m) := by abel
        _ = m + (u • e₁ + v • e₂) := by rw [← hdecomp (z - m)]
        _ = m + u • e₁ + v • e₂ := by abel
    obtain ⟨hr₁, hr₂⟩ := hdist_pt u v
    rw [← hz_eq] at hr₁ hr₂
    set r₁ := dist p z
    set r₂ := dist q z
    have hr₁_sq : r₁ ^ 2 = (u + c) ^ 2 + v ^ 2 := by
      rw [hr₁, Real.sq_sqrt (by positivity)]
    have hr₂_sq : r₂ ^ 2 = (u - c) ^ 2 + v ^ 2 := by
      rw [hr₂, Real.sq_sqrt (by positivity)]
    have htri : 2 * c ≤ r₁ + r₂ := by
      have htri' := dist_triangle p z q
      rw [dist_comm z q] at htri'
      have hd_c : d = 2 * c := by dsimp only [c]; ring
      linarith
    have hsum_pos : 0 < r₁ + r₂ := by linarith
    have hdiff : r₁ - r₂ = 2 * a := by
      have ht_a : t = 2 * a := by dsimp only [a]; ring
      linarith
    have hprod : 2 * a * (r₁ + r₂) = 4 * c * u := by
      calc 2 * a * (r₁ + r₂) = (r₁ - r₂) * (r₁ + r₂) := by rw [hdiff]
        _ = r₁ ^ 2 - r₂ ^ 2 := by ring
        _ = ((u + c) ^ 2 + v ^ 2) - ((u - c) ^ 2 + v ^ 2) := by rw [hr₁_sq, hr₂_sq]
        _ = 4 * c * u := by ring
    set q_ua := u / a
    have hu_eq : u = a * q_ua := by dsimp only [q_ua]; rw [mul_div_cancel₀ _ ha_ne]
    have hsum_eq : r₁ + r₂ = 2 * c * q_ua := by
      have h1 : 2 * a * (r₁ + r₂) = 2 * a * (2 * c * q_ua) := by
        calc 2 * a * (r₁ + r₂) = 4 * c * u := hprod
          _ = 4 * c * (a * q_ua) := by rw [hu_eq]
          _ = 2 * a * (2 * c * q_ua) := by ring
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha_ne) h1
    have hua_nonneg : 0 ≤ q_ua := by nlinarith
    have hsum_sq : (r₁ + r₂) ^ 2 + (r₁ - r₂) ^ 2 = 2 * (r₁ ^ 2 + r₂ ^ 2) := by ring
    rw [hsum_eq, hdiff, hr₁_sq, hr₂_sq, hu_eq] at hsum_sq
    have hclear : b ^ 2 * q_ua ^ 2 = b ^ 2 + v ^ 2 := by
      rw [hb_sq]
      linarith
    have hua_sq : q_ua ^ 2 = 1 + v ^ 2 / b ^ 2 := by
      have hb_sq_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_ne
      apply mul_right_cancel₀ hb_sq_ne
      rw [add_mul, one_mul, div_mul_cancel₀ _ hb_sq_ne]
      linarith [hclear]
    have hua : q_ua = √(1 + v ^ 2 / b ^ 2) := by
      rw [← hua_sq, Real.sqrt_sq hua_nonneg]
    rw [hu_eq, hua]
  have hbwd : ∀ v : ℝ,
      dist p (m + (a * √(1 + v ^ 2 / b ^ 2)) • e₁ + v • e₂) -
        dist q (m + (a * √(1 + v ^ 2 / b ^ 2)) • e₁ + v • e₂) = t := by
    intro v
    set s := √(1 + v ^ 2 / b ^ 2)
    have hs_ge : 1 ≤ s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hs_sq : s ^ 2 = 1 + v ^ 2 / b ^ 2 := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = (c ^ 2 - a ^ 2) * (s ^ 2 - 1) := by
      rw [← hb_sq]
      have h1 : s ^ 2 - 1 = v ^ 2 / b ^ 2 := by linarith
      rw [h1, mul_div_cancel₀ _ (pow_ne_zero 2 hb_ne)]
    obtain ⟨hr₁, hr₂⟩ := hdist_pt (a * s) v
    have h1_nonneg : 0 ≤ c * s + a := by
      have hcs : c ≤ c * s := le_mul_of_one_le_right hc_pos.le hs_ge
      linarith [(abs_lt.mp ha_abs_lt).1]
    have h2_nonneg : 0 ≤ c * s - a := by
      have hcs : c ≤ c * s := le_mul_of_one_le_right hc_pos.le hs_ge
      linarith [(abs_lt.mp ha_abs_lt).2]
    have hr₁_eq : (a * s + c) ^ 2 + v ^ 2 = (c * s + a) ^ 2 := by
      rw [hv_sq]; ring
    have hr₂_eq : (a * s - c) ^ 2 + v ^ 2 = (c * s - a) ^ 2 := by
      rw [hv_sq]; ring
    rw [hr₁, hr₂, hr₁_eq, hr₂_eq, Real.sqrt_sq h1_nonneg, Real.sqrt_sq h2_nonneg]
    have ht_a : 2 * a = t := by dsimp only [a]; ring
    linarith
  set vx := ⟪x - m, e₂⟫
  set vy := ⟪y - m, e₂⟫
  have hux : ⟪x - m, e₁⟫ = a * √(1 + vx ^ 2 / b ^ 2) := hfwd x hx
  have huy : ⟪y - m, e₁⟫ = a * √(1 + vy ^ 2 / b ^ 2) := hfwd y hy
  let γfun : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    m + (a * √(1 + ((1 - s) * vx + s * vy) ^ 2 / b ^ 2)) • e₁ + ((1 - s) * vx + s * vy) • e₂
  have hγ_cont : Continuous γfun := by
    have hv_cont : Continuous (fun s : ℝ ↦ (1 - s) * vx + s * vy) := by fun_prop
    have hu_cont : Continuous (fun s : ℝ ↦ a * √(1 + ((1 - s) * vx + s * vy) ^ 2 / b ^ 2)) :=
      continuous_const.mul (Continuous.sqrt (by fun_prop))
    exact (continuous_const.add (hu_cont.smul continuous_const)).add (hv_cont.smul continuous_const)
  refine ⟨⟨⟨γfun ∘ Subtype.val, hγ_cont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
  · simp only [Function.comp_apply, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_mul, γfun]
    rw [← hux, add_assoc, ← hdecomp (x - m)]
    abel
  · simp only [Function.comp_apply, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, γfun]
    rw [← huy, add_assoc, ← hdecomp (y - m)]
    abel
  · intro s
    exact hbwd ((1 - (s : ℝ)) * vx + (s : ℝ) * vy)

/-- Distance-difference level sets for Euclidean distance are path-connected. -/
theorem hasPathConnectedLevelSets_dist :
    HasPathConnectedLevelSets (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) := by
  rw [hasPathConnectedLevelSets_def]
  intro p q hpq t x hx y hy
  simp only [Set.mem_ofPred_eq] at hx hy
  have hle : |t| ≤ dist p q := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [dist_triangle q p x, dist_comm p q]
    · linarith [dist_triangle p q x]
  by_cases ht0 : t = 0
  · subst ht0
    exact joinedIn_dist_diff_zero p q x y hx hy
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact joinedIn_dist_diff_strict_branch hpq (abs_pos.mpr ht0) hlt hx hy
    · rcases abs_eq (dist_nonneg (x := p) (y := q)) |>.mp heq with htp | htn
      · subst htp
        exact joinedIn_dist_diff_pos_endpoint hpq hx hy
      · have hset :
            {z : EuclideanSpace ℝ (Fin 2) | dist p z - dist q z = t} =
              {z : EuclideanSpace ℝ (Fin 2) | dist q z - dist p z = dist q p} := by
          ext z
          simp only [Set.mem_ofPred_eq, dist_comm q p]
          constructor <;> intro h <;> linarith
        rw [hset]
        have hx' : dist q x - dist p x = dist q p := by rw [dist_comm q p]; linarith
        have hy' : dist q y - dist p y = dist q p := by rw [dist_comm q p]; linarith
        exact joinedIn_dist_diff_pos_endpoint hpq.symm hx' hy'

/-- Euclidean distance is an admissible planar semimetric. -/
theorem isAdmissiblePlaneSemimetric_dist :
    IsAdmissiblePlaneSemimetric
      (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) := by
  exact isAdmissiblePlaneSemimetric_iff.mpr
    ⟨continuous_dist_uncurry, isPlaneSemimetric_dist, hasPathConnectedLevelSets_dist⟩

/-! ### Technical Lemmas on Euclidean Distance-Difference Level Sets -/

private lemma quadratic_eq_zero_of_three_roots {A B C : ℝ} {t : Fin 3 → ℝ}
    (ht : Function.Injective t) (hroot : ∀ i : Fin 3, A * t i ^ 2 + B * t i + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h01 : t 0 - t 1 ≠ 0 := sub_ne_zero.mpr (ht.ne (by decide))
  have h02 : t 0 - t 2 ≠ 0 := sub_ne_zero.mpr (ht.ne (by decide))
  have h12 : t 1 - t 2 ≠ 0 := sub_ne_zero.mpr (ht.ne (by decide))
  have e0 := hroot 0
  have e1 := hroot 1
  have e2 := hroot 2
  have eq01 : A * (t 0 + t 1) + B = 0 :=
    mul_left_cancel₀ h01 (by linear_combination e0 - e1)
  have eq02 : A * (t 0 + t 2) + B = 0 :=
    mul_left_cancel₀ h02 (by linear_combination e0 - e2)
  have hA : A = 0 := mul_left_cancel₀ h12 (by linear_combination eq01 - eq02)
  have hB : B = 0 := by linear_combination eq01 - hA * (t 0 + t 1)
  have hC : C = 0 := by linear_combination e0 - hA * t 0 ^ 2 - hB * t 0
  exact ⟨hA, hB, hC⟩

private lemma det_sub_ne_zero_of_not_collinear {p q r : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (q - p) 0 * (r - p) 1 - (q - p) 1 * (r - p) 0 ≠ 0 := by
  intro hdet
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  set u := q - p
  set v := r - p
  by_cases hu : u = 0
  · refine ⟨p, v, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · exact ⟨0, by simp [hz]⟩
    · have hqp : q = p := sub_eq_zero.mp hu
      exact ⟨0, by simp [hz, hqp]⟩
    · exact ⟨1, by simp [hz, v]⟩
  · have hu_sq_ne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      have h : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
      exact h
    set k := (u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2)
    have hv_eq : v = k • u := by
      ext i
      rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · change v 0 = k * u 0
        symm
        rw [div_mul_eq_mul_div, div_eq_iff hu_sq_ne]
        linear_combination u 1 * hdet
      · change v 1 = k * u 1
        symm
        rw [div_mul_eq_mul_div, div_eq_iff hu_sq_ne]
        linear_combination -u 0 * hdet
    refine ⟨p, u, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · exact ⟨0, by simp [hz]⟩
    · exact ⟨1, by simp [hz, u]⟩
    · exact ⟨k, by simp [hz, ← hv_eq, v]⟩

/-- Two Euclidean distance-difference level sets with noncollinear foci intersect in at most two
points (`encard` version). -/
theorem encard_inter_dist_diff_levelSet_le_two {p q r : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) (lam mu : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) |
      dist p x - dist q x = lam ∧ dist p x - dist r x = mu}.encard ≤ 2 := by
  set S := {x : EuclideanSpace ℝ (Fin 2) | dist p x - dist q x = lam ∧ dist p x - dist r x = mu}
  set u := q - p
  set v := r - p
  set Δ := u 0 * v 1 - u 1 * v 0
  have hΔ : Δ ≠ 0 := det_sub_ne_zero_of_not_collinear hnc
  set c₁ := (u 0 ^ 2 + u 1 ^ 2 - lam ^ 2) / 2
  set c₂ := (v 0 ^ 2 + v 1 ^ 2 - mu ^ 2) / 2
  set a₀ := (v 1 * c₁ - u 1 * c₂) / Δ
  set b₀ := (v 1 * lam - u 1 * mu) / Δ
  set a₁ := (-v 0 * c₁ + u 0 * c₂) / Δ
  set b₁ := (-v 0 * lam + u 0 * mu) / Δ
  have hcoord : ∀ x ∈ S,
      (x - p) 0 = a₀ + b₀ * dist p x ∧ (x - p) 1 = a₁ + b₁ * dist p x := by
    intro x hx
    rcases hx with ⟨hxq, hxr⟩
    set y := x - p
    set ρ := dist p x
    have hy_norm : ‖y‖ = ρ := by
      dsimp only [y, ρ]
      rw [← dist_eq_norm, dist_comm]
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 = ρ ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq y
      rw [Fin.sum_univ_two, hy_norm] at h
      exact h.symm
    have hyu_sq : (y 0 - u 0) ^ 2 + (y 1 - u 1) ^ 2 = (ρ - lam) ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq (x - q)
      rw [Fin.sum_univ_two] at h
      have hnq : ‖x - q‖ = ρ - lam := by
        rw [← dist_eq_norm, dist_comm]
        linarith
      have h0 : (x - q) 0 = y 0 - u 0 := by simp [y, u]
      have h1 : (x - q) 1 = y 1 - u 1 := by simp [y, u]
      rw [hnq, h0, h1] at h
      exact h.symm
    have hyv_sq : (y 0 - v 0) ^ 2 + (y 1 - v 1) ^ 2 = (ρ - mu) ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq (x - r)
      rw [Fin.sum_univ_two] at h
      have hnr : ‖x - r‖ = ρ - mu := by
        rw [← dist_eq_norm, dist_comm]
        linarith
      have h0 : (x - r) 0 = y 0 - v 0 := by simp [y, v]
      have h1 : (x - r) 1 = y 1 - v 1 := by simp [y, v]
      rw [hnr, h0, h1] at h
      exact h.symm
    have hlin1 : u 0 * y 0 + u 1 * y 1 = c₁ + lam * ρ := by
      dsimp only [c₁]
      linarith [hy_sq, hyu_sq]
    have hlin2 : v 0 * y 0 + v 1 * y 1 = c₂ + mu * ρ := by
      dsimp only [c₂]
      linarith [hy_sq, hyv_sq]
    constructor
    · have hnum : y 0 = ((v 1 * c₁ - u 1 * c₂) + (v 1 * lam - u 1 * mu) * ρ) / Δ :=
        eq_div_of_mul_eq hΔ (by dsimp only [Δ]; linear_combination v 1 * hlin1 - u 1 * hlin2)
      rw [hnum, add_div, mul_div_right_comm]
    · have hnum : y 1 = ((-v 0 * c₁ + u 0 * c₂) + (-v 0 * lam + u 0 * mu) * ρ) / Δ :=
        eq_div_of_mul_eq hΔ (by dsimp only [Δ]; linear_combination -v 0 * hlin1 + u 0 * hlin2)
      rw [hnum, add_div, mul_div_right_comm]
  by_contra hgt
  have hthree : (3 : ℕ∞) ≤ S.encard := Order.add_one_le_of_lt (not_le.mp hgt)
  obtain ⟨f, hfS, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective S 3).mp hthree
  let t : Fin 3 → ℝ := fun i ↦ dist p (f i)
  have ht_inj : Function.Injective t := by
    intro i j hij
    apply hfinj
    obtain ⟨hi0, hi1⟩ := hcoord (f i) (hfS i)
    obtain ⟨hj0, hj1⟩ := hcoord (f j) (hfS j)
    have hsub : f i - p = f j - p := by
      ext k
      fin_cases k
      · change (f i - p) 0 = (f j - p) 0
        rw [hi0, hj0]; exact congrArg (fun z ↦ a₀ + b₀ * z) hij
      · change (f i - p) 1 = (f j - p) 1
        rw [hi1, hj1]; exact congrArg (fun z ↦ a₁ + b₁ * z) hij
    exact sub_left_inj.mp hsub
  have hroot : ∀ i : Fin 3,
      (b₀ ^ 2 + b₁ ^ 2 - 1) * t i ^ 2 + (2 * (a₀ * b₀ + a₁ * b₁)) * t i +
        (a₀ ^ 2 + a₁ ^ 2) = 0 := by
    intro i
    obtain ⟨hi0, hi1⟩ := hcoord (f i) (hfS i)
    have hnorm_fi : ‖f i - p‖ = t i := by
      dsimp only [t]
      rw [← dist_eq_norm, dist_comm]
    have hy_sq : (f i - p) 0 ^ 2 + (f i - p) 1 ^ 2 = t i ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq (f i - p)
      rw [Fin.sum_univ_two, hnorm_fi] at h
      exact h.symm
    rw [hi0, hi1] at hy_sq
    linarith
  obtain ⟨hA, _, hC⟩ := quadratic_eq_zero_of_three_roots ht_inj hroot
  have ha0 : a₀ = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a₀, sq_nonneg a₁, hC])
  have ha1 : a₁ = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a₀, sq_nonneg a₁, hC])
  have hc₁ : c₁ = 0 := by
    have hmul : (u 0 * a₀ + u 1 * a₁) * Δ = c₁ * Δ := by
      dsimp only [a₀, a₁, Δ]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hΔ, mul_assoc, div_mul_cancel₀ _ hΔ]
      ring
    have hid : u 0 * a₀ + u 1 * a₁ = c₁ := mul_right_cancel₀ hΔ hmul
    rw [ha0, ha1, mul_zero, mul_zero, add_zero] at hid
    exact hid.symm
  have hc₂ : c₂ = 0 := by
    have hmul : (v 0 * a₀ + v 1 * a₁) * Δ = c₂ * Δ := by
      dsimp only [a₀, a₁, Δ]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hΔ, mul_assoc, div_mul_cancel₀ _ hΔ]
      ring
    have hid : v 0 * a₀ + v 1 * a₁ = c₂ := mul_right_cancel₀ hΔ hmul
    rw [ha0, ha1, mul_zero, mul_zero, add_zero] at hid
    exact hid.symm
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = lam ^ 2 := by
    dsimp only [c₁] at hc₁
    linarith
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = mu ^ 2 := by
    dsimp only [c₂] at hc₂
    linarith
  have hub : u 0 * b₀ + u 1 * b₁ = lam := by
    have hmul : (u 0 * b₀ + u 1 * b₁) * Δ = lam * Δ := by
      dsimp only [b₀, b₁, Δ]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hΔ, mul_assoc, div_mul_cancel₀ _ hΔ]
      ring
    exact mul_right_cancel₀ hΔ hmul
  have hvb : v 0 * b₀ + v 1 * b₁ = mu := by
    have hmul : (v 0 * b₀ + v 1 * b₁) * Δ = mu * Δ := by
      dsimp only [b₀, b₁, Δ]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hΔ, mul_assoc, div_mul_cancel₀ _ hΔ]
      ring
    exact mul_right_cancel₀ hΔ hmul
  have hb_sq : b₀ ^ 2 + b₁ ^ 2 = 1 := by linarith
  have hu_err : (u 0 - lam * b₀) ^ 2 + (u 1 - lam * b₁) ^ 2 = 0 := by
    calc (u 0 - lam * b₀) ^ 2 + (u 1 - lam * b₁) ^ 2
        = (u 0 ^ 2 + u 1 ^ 2) - 2 * lam * (u 0 * b₀ + u 1 * b₁) +
            lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) := by ring
      _ = lam ^ 2 - 2 * lam * lam + lam ^ 2 * 1 := by rw [hu_sq, hub, hb_sq]
      _ = 0 := by ring
  have hv_err : (v 0 - mu * b₀) ^ 2 + (v 1 - mu * b₁) ^ 2 = 0 := by
    calc (v 0 - mu * b₀) ^ 2 + (v 1 - mu * b₁) ^ 2
        = (v 0 ^ 2 + v 1 ^ 2) - 2 * mu * (v 0 * b₀ + v 1 * b₁) +
            mu ^ 2 * (b₀ ^ 2 + b₁ ^ 2) := by ring
      _ = mu ^ 2 - 2 * mu * mu + mu ^ 2 * 1 := by rw [hv_sq, hvb, hb_sq]
      _ = 0 := by ring
  have hu0 : u 0 = lam * b₀ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (u 0 - lam * b₀), sq_nonneg (u 1 - lam * b₁), hu_err]))
  have hu1 : u 1 = lam * b₁ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (u 0 - lam * b₀), sq_nonneg (u 1 - lam * b₁), hu_err]))
  have hv0 : v 0 = mu * b₀ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (v 0 - mu * b₀), sq_nonneg (v 1 - mu * b₁), hv_err]))
  have hv1 : v 1 = mu * b₁ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (v 0 - mu * b₀), sq_nonneg (v 1 - mu * b₁), hv_err]))
  apply hΔ
  dsimp only [Δ]
  rw [hu0, hu1, hv0, hv1]
  ring

/-- The intersection of two Euclidean distance-difference level sets with noncollinear foci is
finite. -/
theorem finite_inter_dist_diff_levelSet {p q r : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) (lam mu : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) |
      dist p x - dist q x = lam ∧ dist p x - dist r x = mu}.Finite :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (encard_inter_dist_diff_levelSet_le_two hnc lam mu)).1

/-- Two Euclidean distance-difference level sets with noncollinear foci intersect in at most two
points (`ncard` version). -/
theorem ncard_inter_dist_diff_levelSet_le_two {p q r : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) (lam mu : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) |
      dist p x - dist q x = lam ∧ dist p x - dist r x = mu}.ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (encard_inter_dist_diff_levelSet_le_two hnc lam mu)).2

/-- If a line `L` meets a Euclidean distance-difference level set `{x | dist x u - dist x v = lam}`
for distinct foci `u ≠ v` in at least three points `S`, then either `lam = 0` and `L` is the
perpendicular bisector of `u` and `v`, or `|lam| = dist u v`, `L` is the line through `u` and `v`,
and all points of `S` lie on a single exterior ray determined by `u` and `v`. -/
theorem line_inter_dist_diff_levelSet_trichotomy {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L.direction = 1)
    {lam : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hSL : S ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))))
    (hSlev : S ⊆ {x | dist x u - dist x v = lam}) (hScard : 3 ≤ S.ncard) :
    (lam = 0 ∧ L = AffineSubspace.perpBisector u v) ∨
      (|lam| = dist u v ∧ L = affineSpan ℝ {u, v} ∧
        ((∀ x ∈ S, Wbtw ℝ u v x) ∨ (∀ x ∈ S, Wbtw ℝ v u x))) := by
  have hSfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hSenc : (3 : ℕ∞) ≤ S.encard := by
    rw [← hSfin.cast_ncard_eq]
    exact_mod_cast hScard
  obtain ⟨f, hfS, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective S 3).mp hSenc
  by_cases hlam : lam = 0
  · refine Or.inl ⟨hlam, ?_⟩
    have hf_pb : ∀ i : Fin 3, f i ∈ AffineSubspace.perpBisector u v := by
      intro i
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
      have h := hSlev (hfS i)
      simp only [Set.mem_ofPred_eq, hlam] at h
      linarith
    have hf_L : ∀ i : Fin 3, f i ∈ L := fun i ↦ hSL (hfS i)
    set w := f 1 - f 0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (hfinj.ne (by decide))
    have hw_dirL : w ∈ L.direction := AffineSubspace.vsub_mem_direction (hf_L 1) (hf_L 0)
    have hw_dirPB : w ∈ (AffineSubspace.perpBisector u v).direction :=
      AffineSubspace.vsub_mem_direction (hf_pb 1) (hf_pb 0)
    have hL_span : L.direction = ℝ ∙ w :=
      eq_span_singleton_of_mem_of_finrank_eq_one hL hw_dirL hw_ne
    have hdim_plane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
    have hPB_finrank : Module.finrank ℝ (AffineSubspace.perpBisector u v).direction = 1 := by
      rw [AffineSubspace.direction_perpBisector]
      exact Submodule.finrank_orthogonal_span_singleton (sub_ne_zero.mpr huv.symm)
    have hPB_span : (AffineSubspace.perpBisector u v).direction = ℝ ∙ w :=
      eq_span_singleton_of_mem_of_finrank_eq_one hPB_finrank hw_dirPB hw_ne
    exact (AffineSubspace.eq_iff_direction_eq_of_mem (hf_L 0) (hf_pb 0)).mpr
      (hL_span.trans hPB_span.symm)
  · refine Or.inr ?_
    have hdir_ne : L.direction ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hL
      omega
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    set w := ‖w₀‖⁻¹ • w₀
    have hw_mem : w ∈ L.direction := L.direction.smul_mem _ hw₀_mem
    have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hw₀_ne
    have hw_inner : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    have hw_ne : w ≠ 0 := by
      intro h0
      simp [h0] at hw_norm
    have hL_span : L.direction = ℝ ∙ w :=
      eq_span_singleton_of_mem_of_finrank_eq_one hL hw_mem hw_ne
    set m := midpoint ℝ u v
    set h := (1 / 2 : ℝ) • (v - u)
    have hm_sub_u : m - u = h := by
      change midpoint ℝ u v -ᵥ u = h
      rw [midpoint_vsub_left, invOf_eq_inv, vsub_eq_sub]
      dsimp only [h]
      rw [one_div]
    have hm_sub_v : m - v = -h := by
      change midpoint ℝ u v -ᵥ v = -h
      rw [midpoint_vsub_right, invOf_eq_inv, vsub_eq_sub]
      dsimp only [h]
      rw [one_div, ← smul_neg, neg_sub]
    set p₀ := f 0
    have hp₀_L : p₀ ∈ L := hSL (hfS 0)
    set p₁ := (-⟪p₀ - m, w⟫) • w +ᵥ p₀
    have hp₁_L : p₁ ∈ L := AffineSubspace.vadd_mem_of_mem_direction
      (L.direction.smul_mem _ hw_mem) hp₀_L
    set q := p₁ - m
    have hqw : ⟪q, w⟫ = 0 := by
      have hq_eq : q = (p₀ - m) - ⟪p₀ - m, w⟫ • w := by
        simp only [q, p₁, vadd_eq_add, neg_smul]
        abel
      rw [hq_eq, inner_sub_left, real_inner_smul_left, hw_inner, mul_one, sub_self]
    have hparam : ∀ x ∈ L, ∃ t : ℝ, x = p₁ + t • w := by
      intro x hx
      have hsub : x - p₁ ∈ L.direction := AffineSubspace.vsub_mem_direction hx hp₁_L
      rw [hL_span, Submodule.mem_span_singleton] at hsub
      rcases hsub with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; abel⟩
    choose t ht using fun i : Fin 3 ↦ hparam (f i) (hSL (hfS i))
    have ht_inj : Function.Injective t := by
      intro i j hij
      apply hfinj
      rw [ht i, ht j, hij]
    set a := lam / 2
    have ha_ne : a ≠ 0 := div_ne_zero hlam two_ne_zero
    set α := ⟪h, w⟫
    set β := ⟪q, h⟫
    have hquad : ∀ s : ℝ, p₁ + s • w ∈ S →
        (a ^ 2 - α ^ 2) * s ^ 2 + (-2 * α * β) * s +
          (a ^ 2 * (‖q‖ ^ 2 + ‖h‖ ^ 2 - a ^ 2) - β ^ 2) = 0 := by
      intro s hs
      set x := p₁ + s • w
      have hxu : x - u = q + h + s • w := by
        dsimp only [x, q]
        rw [← hm_sub_u]
        abel
      have hxv : x - v = q + (-h) + s • w := by
        dsimp only [x, q]
        rw [← hm_sub_v]
        abel
      have hXu_sq : dist x u ^ 2 = ‖q‖ ^ 2 + ‖h‖ ^ 2 + s ^ 2 + 2 * β + 2 * α * s := by
        rw [dist_eq_norm, hxu, norm_sq_add_add_smul q h w hqw hw_inner s]
      have hXv_sq : dist x v ^ 2 = ‖q‖ ^ 2 + ‖h‖ ^ 2 + s ^ 2 - 2 * β - 2 * α * s := by
        rw [dist_eq_norm, hxv, norm_sq_add_add_smul q (-h) w hqw hw_inner s]
        simp only [norm_neg, inner_neg_right, inner_neg_left]
        dsimp only [α, β]
        ring
      have hdiff : dist x u - dist x v = 2 * a := by
        have hlev := hSlev hs
        simp only [Set.mem_ofPred_eq] at hlev
        dsimp only [a]
        linarith
      have hsum : a * (dist x u + dist x v) = 2 * (β + α * s) := by
        have h1 : 2 * a * (dist x u + dist x v) = dist x u ^ 2 - dist x v ^ 2 := by
          rw [← hdiff]; ring
        rw [hXu_sq, hXv_sq] at h1
        linarith
      have hid : (a * (dist x u + dist x v)) ^ 2 + (a * (dist x u - dist x v)) ^ 2 =
          2 * a ^ 2 * (dist x u ^ 2 + dist x v ^ 2) := by ring
      rw [hsum, hdiff, hXu_sq, hXv_sq] at hid
      linarith
    have hroot : ∀ i : Fin 3,
        (a ^ 2 - α ^ 2) * t i ^ 2 + (-2 * α * β) * t i +
          (a ^ 2 * (‖q‖ ^ 2 + ‖h‖ ^ 2 - a ^ 2) - β ^ 2) = 0 := by
      intro i
      apply hquad (t i)
      rw [← ht i]
      exact hfS i
    obtain ⟨hA, hB, hC⟩ := quadratic_eq_zero_of_three_roots ht_inj hroot
    have hα_sq : α ^ 2 = a ^ 2 := by linarith
    have hα_ne : α ≠ 0 := by
      intro h0
      apply ha_ne
      have hα0 : α ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
      exact sq_eq_zero_iff.mp (by linarith [hα_sq, hα0])
    have hβ : β = 0 := by
      have : α * β = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hα_ne
    have hqh : ‖q‖ ^ 2 + ‖h‖ ^ 2 = a ^ 2 := by
      rw [hβ, zero_pow two_ne_zero, sub_zero, mul_eq_zero] at hC
      have h0 : ‖q‖ ^ 2 + ‖h‖ ^ 2 - a ^ 2 = 0 := hC.resolve_left (pow_ne_zero 2 ha_ne)
      linarith
    have horth : ‖h - α • w‖ ^ 2 + ‖q‖ ^ 2 = 0 := by
      rw [norm_sq_sub_unit_smul h w hw_inner α]
      dsimp only [α] at hα_sq
      linarith [hα_sq, hqh]
    have hq_zero : q = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by linarith [sq_nonneg ‖h - α • w‖, sq_nonneg ‖q‖, horth]))
    have hh_eq : h = α • w :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by linarith [sq_nonneg ‖h - α • w‖, sq_nonneg ‖q‖, horth])))
    have hm_L : m ∈ L := by
      have : p₁ = m := sub_eq_zero.mp hq_zero
      rwa [← this]
    have hvu_eq : v - u = (2 * α) • w := by
      have h2h : (2 : ℝ) • h = v - u := by
        dsimp only [h]
        rw [smul_smul]
        norm_num
      calc v - u = (2 : ℝ) • h := h2h.symm
        _ = (2 : ℝ) • (α • w) := by rw [hh_eq]
        _ = (2 * α) • w := by rw [smul_smul]
    have hw_span_vu : w ∈ ℝ ∙ (v - u) := by
      rw [Submodule.mem_span_singleton]
      refine ⟨(2 * α)⁻¹, ?_⟩
      rw [hvu_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hα_ne), one_smul]
    have hspan_dir :
        L.direction = (affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      rw [direction_affineSpan, vectorSpan_pair_rev, hL_span]
      exact (eq_span_singleton_of_mem_of_finrank_eq_one
        (finrank_span_singleton (sub_ne_zero.mpr huv.symm)) hw_span_vu hw_ne).symm
    have hL_eq : L = affineSpan ℝ {u, v} :=
      (AffineSubspace.eq_iff_direction_eq_of_mem hm_L (wbtw_midpoint ℝ u v).mem_affineSpan).mpr
        hspan_dir
    have hnorm_h : ‖h‖ = dist u v / 2 := by
      dsimp only [h]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
      ring
    have hlam_abs : |lam| = dist u v := by
      have ha_sq : a ^ 2 = (dist u v / 2) ^ 2 := by
        have hq0 : ‖q‖ = 0 := by rw [hq_zero, norm_zero]
        rw [hq0, zero_pow two_ne_zero, zero_add, hnorm_h] at hqh
        exact hqh.symm
      have habs_a : |a| = dist u v / 2 := by
        rw [← abs_of_nonneg (div_nonneg dist_nonneg zero_le_two), ← sq_eq_sq_iff_abs_eq_abs]
        exact ha_sq
      have hlam_a : |lam| = 2 * |a| := by
        dsimp only [a]
        rw [abs_div, abs_two]
        ring
      linarith
    refine ⟨hlam_abs, hL_eq, ?_⟩
    rcases abs_eq (dist_nonneg (x := u) (y := v)) |>.mp hlam_abs with hpos | hneg
    · refine Or.inl fun x hx ↦ ?_
      have hx' := hSlev hx
      simp only [Set.mem_ofPred_eq, hpos] at hx'
      rw [← dist_add_dist_eq_iff, dist_comm v x, dist_comm u x]
      linarith
    · refine Or.inr fun x hx ↦ ?_
      have hx' := hSlev hx
      simp only [Set.mem_ofPred_eq, hneg] at hx'
      rw [← dist_add_dist_eq_iff, dist_comm v u, dist_comm u x, dist_comm v x]
      linarith

end Papers.arxiv_2607_10070
