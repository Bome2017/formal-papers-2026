module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.NephroidCurve
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Convexity and Strict Supporting Tangents of the Upper-Half Nephroid Region

Formalizes the convexification of the upper half of the nephroid with the inserted horizontal
segment `[-2/3, 2/3] × {0}` in Grigoriy Yakovlev, *"Mathematical Billiards"*
(`arXiv:2608.07603`, lines 126–155):

- Closed region `nephroidHalfRegion` bounded by the upper nephroid arc and `y = 0`.
- Tangent residual identity `nephroid_tangent_residual_identity` and exact half-space
  intersection characterization `mem_nephroidHalfRegion_iff_halfspaces`.
- Closedness `isClosed_nephroidHalfRegion`, compactness `isCompact_nephroidHalfRegion`,
  convexity `convex_nephroidHalfRegion`, nonempty interior
  `interior_nephroidHalfRegion_nonempty`, boundary inclusion
  `nephroidHalfClosedCurve_mem_region`, and the strict tangent supporting property
  `nephroidHalfRegion_tangent_strict`.

## Main declarations

- `Papers.arxiv_2608_07603.nephroidHalfRegion`,
  `Papers.arxiv_2608_07603.mem_nephroidHalfRegion_iff`,
  `Papers.arxiv_2608_07603.nephroid_tangent_residual_identity`,
  `Papers.arxiv_2608_07603.mem_nephroidHalfRegion_iff_halfspaces`.
- `Papers.arxiv_2608_07603.isClosed_nephroidHalfRegion`,
  `Papers.arxiv_2608_07603.isCompact_nephroidHalfRegion`,
  `Papers.arxiv_2608_07603.convex_nephroidHalfRegion`,
  `Papers.arxiv_2608_07603.interior_nephroidHalfRegion_nonempty`,
  `Papers.arxiv_2608_07603.nephroidHalfClosedCurve_mem_region`,
  `Papers.arxiv_2608_07603.nephroidHalfRegion_tangent_strict`.

## Source correspondence

Formalizes `main.tex` lines 126–155.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07603

open Filter Set
open scoped Topology

section NephroidConvexity

/-- The closed region bounded by the upper half of the nephroid and $[-2/3, 2/3] \times \{0\}$. -/
@[expose] def nephroidHalfRegion : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 ≤ (4 / 3) * p.2 ^ 2}

/-- Membership characterization for `nephroidHalfRegion`. -/
@[simp, grind =] lemma mem_nephroidHalfRegion_iff {p : ℝ × ℝ} :
    p ∈ nephroidHalfRegion ↔
      0 ≤ p.2 ∧ (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 ≤ (4 / 3) * p.2 ^ 2 := Iff.rfl

/-- Exact nonnegative decomposition of the tangent-line residual for `nephroidParam u` against
the supporting tangent at `t`. -/
theorem nephroid_tangent_residual_identity (t u : ℝ) :
    (4 / 3) * Real.cos t -
        ((nephroidParam u).1 * Real.sin (2 * t) + (nephroidParam u).2 * Real.cos (2 * t)) =
      (4 / 3) * (Real.cos t * (1 - Real.cos (u - t)) + Real.sin (u - t) ^ 2 * Real.cos u) := by
  have h1 : (nephroidParam u).1 * Real.sin (2 * t) + (nephroidParam u).2 * Real.cos (2 * t) =
      Real.cos (2 * t - u) + (1 / 3) * Real.cos (3 * u - 2 * t) := by
    simp only [nephroidParam_fst, nephroidParam_snd]; rw [Real.cos_sub, Real.cos_sub]; ring
  have hcos_a : Real.cos (2 * t - u) =
      Real.cos t * Real.cos (u - t) + Real.sin t * Real.sin (u - t) := by
    rw [show 2 * t - u = t - (u - t) by ring, Real.cos_sub]
  have hcos_b : Real.cos (3 * u - 2 * t) =
      Real.cos t * Real.cos (3 * (u - t)) - Real.sin t * Real.sin (3 * (u - t)) := by
    rw [show 3 * u - 2 * t = t + 3 * (u - t) by ring, Real.cos_add]
  have hcos_u : Real.cos u = Real.cos t * Real.cos (u - t) - Real.sin t * Real.sin (u - t) := by
    conv_lhs => rw [show u = t + (u - t) by ring]
    exact Real.cos_add t (u - t)
  rw [h1, hcos_a, hcos_b, Real.cos_three_mul, Real.sin_three_mul, hcos_u]
  linear_combination -(4 / 3) * Real.cos t * Real.cos (u - t) * Real.cos_sq_add_sin_sq (u - t)

private lemma nephroid_tangent_supporting_on_param {t u : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hu : u ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    (nephroidParam u).1 * Real.sin (2 * t) + (nephroidParam u).2 * Real.cos (2 * t) ≤
      (4 / 3) * Real.cos t := by
  have hct : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
  have hdiff : 0 ≤ (4 / 3) * Real.cos t -
      ((nephroidParam u).1 * Real.sin (2 * t) + (nephroidParam u).2 * Real.cos (2 * t)) := by
    rw [nephroid_tangent_residual_identity]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg hct (sub_nonneg.mpr (Real.cos_le_one _)))
        (mul_nonneg (sq_nonneg _) hcu))
  linarith

private lemma nephroid_tangent_supporting_strict_on_param {t u : ℝ}
    (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hu : u ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    (nephroidParam u).1 * Real.sin (2 * t) + (nephroidParam u).2 * Real.cos (2 * t) ≤
        (4 / 3) * Real.cos t ∧
      ((nephroidParam u).1 * Real.sin (2 * t) + (nephroidParam u).2 * Real.cos (2 * t) =
        (4 / 3) * Real.cos t ↔ u = t) := by
  refine ⟨nephroid_tangent_supporting_on_param ⟨ht.1.le, ht.2.le⟩ hu, ?_⟩
  constructor
  · intro heq
    have hres : (4 / 3) * (Real.cos t * (1 - Real.cos (u - t)) +
        Real.sin (u - t) ^ 2 * Real.cos u) = 0 := by
      rw [← nephroid_tangent_residual_identity, heq, sub_self]
    have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
    have h1c : 0 ≤ 1 - Real.cos (u - t) := sub_nonneg.mpr (Real.cos_le_one _)
    have hterm1 : Real.cos t * (1 - Real.cos (u - t)) = 0 := by
      nlinarith [mul_nonneg hct.le h1c, mul_nonneg (sq_nonneg (Real.sin (u - t))) hcu]
    have hcos1 : Real.cos (u - t) = 1 := by rcases mul_eq_zero.mp hterm1 with h | h <;> linarith
    rcases lt_trichotomy (u - t) 0 with hlt | heq0 | hgt
    · have hlt1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨(neg_pos.mpr hlt).le, by linarith [hu.1, ht.2]⟩ (neg_pos.mpr hlt)
      rw [Real.cos_neg, Real.cos_zero, hcos1] at hlt1; linarith
    · linarith
    · have hlt1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hgt.le, by linarith [hu.2, ht.1]⟩ hgt
      rw [Real.cos_zero, hcos1] at hlt1; linarith
  · rintro rfl
    have hres := nephroid_tangent_residual_identity u u
    simp only [sub_self, Real.cos_zero, mul_zero, Real.sin_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hres; linarith

private lemma exists_cube_root_mem_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy_le : y ≤ 4 / 3) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, (4 / 3) * c ^ 3 = y :=
  intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_const.mul (continuous_pow 3)).continuousOn
    ⟨by norm_num; exact hy0, by norm_num; exact hy_le⟩

private lemma mem_nephroidHalfRegion_horizontal_slice {p : ℝ × ℝ} (hp : p ∈ nephroidHalfRegion) :
    ∃ u₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      p = (1 - lam) • nephroidParam (-u₀) + lam • nephroidParam u₀ := by
  rcases hp with ⟨hy0, hpoly⟩
  have hy_sq_le : p.2 ^ 2 ≤ 16 / 9 := by
    have hfact : (p.2 ^ 2 - 4 / 9) ^ 3 - (4 / 3) * p.2 ^ 2 =
        (p.2 ^ 2 - 16 / 9) * (p.2 ^ 4 + (4 / 9) * p.2 ^ 2 + 4 / 81) := by ring
    have hmono : (p.2 ^ 2 - 4 / 9) ^ 3 ≤ (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 := by
      have ha : p.2 ^ 2 - 4 / 9 ≤ p.1 ^ 2 + p.2 ^ 2 - 4 / 9 := by linarith [sq_nonneg p.1]
      nlinarith [sq_nonneg ((p.1 ^ 2 + p.2 ^ 2 - 4 / 9) + (p.2 ^ 2 - 4 / 9) / 2),
        sq_nonneg (p.2 ^ 2 - 4 / 9)]
    have hpos : 0 < p.2 ^ 4 + (4 / 9) * p.2 ^ 2 + 4 / 81 := by positivity
    nlinarith [hfact, hmono, hpoly]
  obtain ⟨c, hc, hc_eq⟩ := exists_cube_root_mem_Icc hy0 (by nlinarith : p.2 ≤ 4 / 3)
  let u₀ := Real.arccos c
  have hu₀_ge : 0 ≤ u₀ := Real.arccos_nonneg c
  have hu₀_le : u₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hc.1
  have hcos : Real.cos u₀ = c := Real.cos_arccos (by linarith [hc.1]) hc.2
  have hsin : Real.sin u₀ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hy_u : (nephroidParam u₀).2 = p.2 := by rw [nephroidParam_snd_eq_cos_poly, hcos, hc_eq]
  have hx_bound : |p.1| ≤ (nephroidParam u₀).1 := by
    have h1 : (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 ≤ ((4 / 3) * c ^ 2) ^ 3 :=
      hpoly.trans_eq (by rw [← hc_eq]; ring)
    have hle_c : p.1 ^ 2 + p.2 ^ 2 - 4 / 9 ≤ (4 / 3) * c ^ 2 := by
      by_contra hgt; push Not at hgt
      set a := (4 / 3) * c ^ 2; set b := p.1 ^ 2 + p.2 ^ 2 - 4 / 9
      have hfactor : b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + (3 / 4) * a ^ 2) := by ring
      have hpos2 : 0 < (b + a / 2) ^ 2 + (3 / 4) * a ^ 2 := by
        by_contra hle; push Not at hle
        have : a = 0 := by nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
        have : b = 0 := by nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
        linarith
      nlinarith [mul_pos (sub_pos.mpr hgt) hpos2]
    have hsum_u : (nephroidParam u₀).1 ^ 2 + p.2 ^ 2 - 4 / 9 = (4 / 3) * c ^ 2 := by
      have hsin_sq : Real.sin u₀ ^ 2 = 1 - c ^ 2 := by
        rw [hsin, Real.sq_sqrt (by nlinarith [hc.1, hc.2])]
      rw [← hy_u, nephroidParam_fst_eq_sin_poly, nephroidParam_snd_eq_cos_poly, hcos]
      rw [show (2 * Real.sin u₀ - (4 / 3) * Real.sin u₀ ^ 3) ^ 2 =
          4 * Real.sin u₀ ^ 2 - (16 / 3) * (Real.sin u₀ ^ 2) ^ 2 +
            (16 / 9) * (Real.sin u₀ ^ 2) ^ 3 by ring, hsin_sq]; ring
    have hx_sq : p.1 ^ 2 ≤ ((nephroidParam u₀).1) ^ 2 := by linarith [hsum_u, hle_c]
    have hx0_nonneg : 0 ≤ (nephroidParam u₀).1 := by
      rw [nephroidParam_fst_eq_sin_poly]
      have : 0 ≤ Real.sin u₀ := by rw [hsin]; positivity
      nlinarith [Real.sin_le_one u₀, sq_nonneg (Real.sin u₀)]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hx0_nonneg]; exact Real.sqrt_le_sqrt hx_sq
  rcases eq_or_lt_of_le (le_trans (abs_nonneg p.1) hx_bound) with hr0 | hr_pos
  · have hx0 : p.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg p.1, hr0])
    refine ⟨u₀, ⟨hu₀_ge, hu₀_le⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, nephroidParam_neg, hx0, ← hr0]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, nephroidParam_neg, hy_u]; ring
  · let r := (nephroidParam u₀).1; let lam := (p.1 + r) / (2 * r)
    have hr_ne : r ≠ 0 := hr_pos.ne'
    refine ⟨u₀, ⟨hu₀_ge, hu₀_le⟩, lam,
      ⟨div_nonneg (by linarith [(abs_le.mp hx_bound).1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hx_bound).2])⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, nephroidParam_neg]
      have hlam : (1 - lam) * (-r) + lam * r = p.1 := by
        dsimp only [lam]; field_simp [hr_ne]; ring
      exact hlam.symm
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, nephroidParam_neg, hy_u]; ring

/-- Half-space intersection characterization of `nephroidHalfRegion`. -/
theorem mem_nephroidHalfRegion_iff_halfspaces (p : ℝ × ℝ) :
    p ∈ nephroidHalfRegion ↔
      ∀ t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
        p.1 * Real.sin (2 * t) + p.2 * Real.cos (2 * t) ≤ (4 / 3) * Real.cos t := by
  constructor
  · intro hp t ht
    obtain ⟨u₀, hu₀, lam, hlam, rfl⟩ := mem_nephroidHalfRegion_horizontal_slice hp
    have h1 := nephroid_tangent_supporting_on_param ht (u := -u₀)
      ⟨by linarith [hu₀.2], by linarith [hu₀.1, Real.pi_pos]⟩
    have h2 := nephroid_tangent_supporting_on_param ht (u := u₀)
      ⟨by linarith [hu₀.1, Real.pi_pos], hu₀.2⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hlam.1, show 0 ≤ 1 - lam by linarith [hlam.2]]
  · intro hall
    have hy0 : 0 ≤ p.2 := by
      have h := hall (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
      simp only [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero,
        Real.cos_pi, mul_neg, mul_one, zero_add, Real.cos_pi_div_two] at h; linarith
    have hy_le : p.2 ≤ 4 / 3 := by
      simpa using hall 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨c, hc, hc_eq⟩ := exists_cube_root_mem_Icc hy0 hy_le
    have hxy_poly : p.1 ^ 2 ≤ (4 / 9) * (1 - c ^ 2) * (1 + 2 * c ^ 2) ^ 2 := by
      rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
      · have hyz : p.2 = 0 := by linarith
        have hsin_le : ∀ t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
            p.1 * Real.sin t ≤ 2 / 3 := fun t ht ↦ by
          have h := hall t ⟨ht.1.le, ht.2.le⟩
          have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
          rw [hyz, zero_mul, add_zero, Real.sin_two_mul] at h; nlinarith
        have hne_pi : (-Real.pi / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
        have hpos_x : p.1 ≤ 2 / 3 := by
          have htend : Filter.Tendsto (fun t : ℝ ↦ p.1 * Real.sin t)
              (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (𝓝 p.1) := by
            simpa [Real.sin_pi_div_two] using
              ((Real.continuous_sin.const_mul p.1).continuousAt
                (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto htend (by
            filter_upwards [Ioo_mem_nhdsLT hne_pi] with t ht
            exact hsin_le t ht)
        have hneg_x : -p.1 ≤ 2 / 3 := by
          have hsin0 : Real.sin (-Real.pi / 2) = -1 := by
            rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
              Real.sin_pi_div_two]
          have htend : Filter.Tendsto (fun t : ℝ ↦ p.1 * Real.sin t)
              (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (𝓝 (-p.1)) := by
            simpa [hsin0] using
              ((Real.continuous_sin.const_mul p.1).continuousAt
                (x := -Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto htend (by
            filter_upwards [Ioo_mem_nhdsGT hne_pi] with t ht
            exact hsin_le t ht)
        nlinarith [abs_le.mpr ⟨by linarith, hpos_x⟩]
      · rcases eq_or_lt_of_le hc.2 with rfl | hc_lt
        · have hy43 : p.2 = 4 / 3 := by linarith
          have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
              |p.1| ≤ (4 / 3) * Real.sin t / Real.cos t := fun t ht ↦ by
            have hsin : 0 < Real.sin t :=
              Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 (by linarith [Real.pi_pos]))
            have hcos : 0 < Real.cos t :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
            have hcos2 := Real.cos_two_mul_eq_one_sub t
            have h1 := hall t ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
            have h2 := hall (-t) ⟨by linarith [ht.2], by linarith [ht.1, Real.pi_pos]⟩
            rw [hy43, Real.sin_two_mul] at h1
            rw [hy43, mul_neg, Real.sin_neg, Real.cos_neg, Real.cos_neg, Real.sin_two_mul] at h2
            exact abs_le.mpr
              ⟨by linarith [(le_div_iff₀ hcos).mpr (by nlinarith [Real.cos_le_one t, hcos2] :
                  -p.1 * Real.cos t ≤ (4 / 3) * Real.sin t)],
                (le_div_iff₀ hcos).mpr (by nlinarith [Real.cos_le_one t, hcos2])⟩
          have ht0 : Filter.Tendsto (fun t : ℝ ↦ (4 / 3) * Real.sin t / Real.cos t)
              (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
            have hc1 : ContinuousAt (fun t : ℝ ↦ (4 / 3) * Real.sin t / Real.cos t) 0 := by
              fun_prop (disch := simp)
            simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
          have habs0 : |p.1| ≤ 0 := ge_of_tendsto ht0 (by
            filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with t ht
            exact hbound t ht)
          rw [abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))]; norm_num
        · let t₀ := Real.arccos c
          have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
            ⟨Real.arccos_nonneg c, Real.arccos_le_pi_div_two.mpr hc.1⟩
          have hcos : Real.cos t₀ = c := Real.cos_arccos (by linarith [hc.1]) hc.2
          have hsin : Real.sin t₀ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
          have hsin_sq : Real.sin t₀ ^ 2 = 1 - c ^ 2 := by
            rw [hsin, Real.sq_sqrt (by nlinarith [hc.1, hc.2])]
          have h1 := hall t₀ ⟨by linarith [ht₀_Icc.1, Real.pi_pos], ht₀_Icc.2⟩
          have h2 := hall (-t₀) ⟨by linarith [ht₀_Icc.2], by linarith [ht₀_Icc.1, Real.pi_pos]⟩
          rw [mul_neg, Real.sin_neg, Real.cos_neg, Real.cos_neg] at h2
          have hrhs : (4 / 3) * Real.cos t₀ - p.2 * Real.cos (2 * t₀) =
              ((2 / 3) * Real.sin t₀ * (1 + 2 * c ^ 2)) * (2 * Real.sin t₀ * c) := by
            rw [hcos, ← hc_eq, Real.cos_two_mul, hcos]
            have h1c : (1 - c ^ 2) = Real.sin t₀ ^ 2 := hsin_sq.symm
            linear_combination (4 / 3) * c * (1 + 2 * c ^ 2) * h1c
          have hsin2 : Real.sin (2 * t₀) = 2 * Real.sin t₀ * c := by rw [Real.sin_two_mul, hcos]
          have hsin_pos : 0 < Real.sin t₀ := by
            rw [hsin]; exact Real.sqrt_pos.mpr (by nlinarith [hc.1, hc_lt])
          have hpos_den : 0 < 2 * Real.sin t₀ * c := by positivity
          rw [hsin2] at h1 h2
          have ha1 : p.1 * (2 * Real.sin t₀ * c) ≤
              ((2 / 3) * Real.sin t₀ * (1 + 2 * c ^ 2)) * (2 * Real.sin t₀ * c) := by
            linarith [h1, hrhs]
          have ha2 : -p.1 * (2 * Real.sin t₀ * c) ≤
              ((2 / 3) * Real.sin t₀ * (1 + 2 * c ^ 2)) * (2 * Real.sin t₀ * c) := by
            linarith [h2, hrhs]
          have hbound : |p.1| ≤ (2 / 3) * Real.sin t₀ * (1 + 2 * c ^ 2) :=
            abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hsq := sq_le_sq' (by nlinarith [abs_nonneg p.1, hbound]) hbound
          rw [sq_abs] at hsq; nlinarith [hsq, hsin_sq]
    have hrad_le : p.1 ^ 2 + p.2 ^ 2 - 4 / 9 ≤ (4 / 3) * c ^ 2 := by
      have : p.2 ^ 2 = (16 / 9) * c ^ 6 := by rw [← hc_eq]; ring
      linarith
    have hcube : (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 ≤ ((4 / 3) * c ^ 2) ^ 3 := by
      nlinarith [hrad_le, sq_nonneg ((4 / 3) * c ^ 2 + (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) / 2),
        sq_nonneg (p.1 ^ 2 + p.2 ^ 2 - 4 / 9)]
    exact ⟨hy0, hcube.trans_eq (by rw [← hc_eq]; ring)⟩

/-- `nephroidHalfRegion` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_nephroidHalfRegion : IsClosed nephroidHalfRegion := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_Ici.preimage continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 - (4 / 3) * p.2 ^ 2 ≤ 0} :=
    isClosed_Iic.preimage (((((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub
      continuous_const).pow 3).sub (continuous_const.mul (continuous_snd.pow 2)))
  convert h1.inter h2 using 1; ext p; simp

/-- `nephroidHalfRegion` is a compact subset of $\mathbb{R}^2$. -/
theorem isCompact_nephroidHalfRegion : IsCompact nephroidHalfRegion := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) (4 / 3))
    isClosed_nephroidHalfRegion fun p hp ↦ ?_
  rw [mem_nephroidHalfRegion_iff_halfspaces] at hp
  have hy0 : 0 ≤ p.2 := by
    have h := hp (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
    simp only [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero,
      Real.cos_pi, mul_neg, mul_one, zero_add, Real.cos_pi_div_two] at h; linarith
  have hy_le : p.2 ≤ 4 / 3 := by
    simpa using hp 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_le : p.1 ≤ 4 / 3 := by
    have h := hp (Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simp only [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
      Real.cos_pi_div_two, mul_zero, add_zero] at h; linarith [Real.cos_le_one (Real.pi / 4)]
  have hx_ge : -4 / 3 ≤ p.1 := by
    have h := hp (-Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simp only [show 2 * (-Real.pi / 4) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero] at h
    linarith [Real.cos_le_one (-Real.pi / 4)]
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (abs_le.mpr ⟨by linarith, hx_le⟩) (abs_le.mpr ⟨by linarith, hy_le⟩)

/-- `nephroidHalfRegion` is a convex subset of $\mathbb{R}^2$. -/
theorem convex_nephroidHalfRegion : Convex ℝ nephroidHalfRegion := by
  have heq : nephroidHalfRegion = ⋂ t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      {p : ℝ × ℝ | p.1 * Real.sin (2 * t) + p.2 * Real.cos (2 * t) ≤ (4 / 3) * Real.cos t} := by
    ext p; simp only [mem_iInter, mem_ofPred_eq]; exact mem_nephroidHalfRegion_iff_halfspaces p
  rw [heq]; refine convex_iInter fun t ↦ convex_iInter fun _ ↦ convex_halfSpace_le ?_ _
  exact { map_add := fun u v ↦ by simp; ring, map_smul := fun c u ↦ by simp; ring }

/-- `nephroidHalfRegion` has nonempty interior (witnessed by `(0, 1 / 2)`). -/
theorem interior_nephroidHalfRegion_nonempty : (interior nephroidHalfRegion).Nonempty := by
  let U : Set (ℝ × ℝ) :=
    {p | 0 < p.2 ∧ (p.1 ^ 2 + p.2 ^ 2 - 4 / 9) ^ 3 - (4 / 3) * p.2 ^ 2 < 0}
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage continuous_snd).inter
      (isOpen_Iio.preimage (((((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub
        continuous_const).pow 3).sub (continuous_const.mul (continuous_snd.pow 2))))
  have hsub : U ⊆ nephroidHalfRegion := fun p hp ↦ ⟨hp.1.le, sub_nonpos.mp hp.2.le⟩
  exact ⟨(0, 1 / 2), interior_maximal hsub hU_open ⟨by norm_num, by norm_num⟩⟩

/-- Every point of `nephroidHalfClosedCurve` lies in `nephroidHalfRegion`. -/
theorem nephroidHalfClosedCurve_mem_region (t : ℝ) :
    nephroidHalfClosedCurve t ∈ nephroidHalfRegion := by
  have hmem : nephroidHalfClosedCurve t ∈ Set.range nephroidHalfClosedCurve := Set.mem_range_self t
  rw [range_nephroidHalfClosedCurve] at hmem
  rcases hmem with ⟨u, hu, hu_eq⟩ | ⟨⟨hx1, hx2⟩, hy0⟩
  · rw [← hu_eq, mem_nephroidHalfRegion_iff]; refine ⟨?_, (nephroidParam_satisfies_eq u).le⟩
    rw [nephroidParam_snd_eq_cos_poly]
    have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
    positivity
  · rw [Set.mem_singleton_iff] at hy0; rw [mem_nephroidHalfRegion_iff, hy0]; refine ⟨le_rfl, ?_⟩
    have hle : (nephroidHalfClosedCurve t).1 ^ 2 + 0 ^ 2 - 4 / 9 ≤ 0 := by
      nlinarith [abs_le.mpr ⟨by linarith [hx1], hx2⟩]
    nlinarith [sq_nonneg ((nephroidHalfClosedCurve t).1 ^ 2 + 0 ^ 2 - 4 / 9)]

/-- **Strict tangent supporting property** on `nephroidHalfRegion` for $t \in (-\pi/2, \pi/2)$. -/
theorem nephroidHalfRegion_tangent_strict {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    {p : ℝ × ℝ} (hp : p ∈ nephroidHalfRegion) :
    p.1 * Real.sin (2 * t) + p.2 * Real.cos (2 * t) ≤ (4 / 3) * Real.cos t ∧
      (p.1 * Real.sin (2 * t) + p.2 * Real.cos (2 * t) = (4 / 3) * Real.cos t ↔
        p = nephroidParam t) := by
  refine ⟨(mem_nephroidHalfRegion_iff_halfspaces p).mp hp t ⟨ht.1.le, ht.2.le⟩, ?_⟩
  constructor
  · intro heq
    obtain ⟨u₀, hu₀, lam, hlam, rfl⟩ := mem_nephroidHalfRegion_horizontal_slice hp
    obtain ⟨h1_le, h1_eq⟩ := nephroid_tangent_supporting_strict_on_param ht (u := -u₀)
      ⟨by linarith [hu₀.2], by linarith [hu₀.1, Real.pi_pos]⟩
    obtain ⟨h2_le, h2_eq⟩ := nephroid_tangent_supporting_strict_on_param ht (u := u₀)
      ⟨by linarith [hu₀.1, Real.pi_pos], hu₀.2⟩
    set L₁ := (nephroidParam (-u₀)).1 * Real.sin (2 * t) +
      (nephroidParam (-u₀)).2 * Real.cos (2 * t)
    set L₂ := (nephroidParam u₀).1 * Real.sin (2 * t) + (nephroidParam u₀).2 * Real.cos (2 * t)
    have hcomb : (1 - lam) * L₁ + lam * L₂ = (4 / 3) * Real.cos t := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at heq
      dsimp only [L₁, L₂]; linarith
    have h1_nonneg : 0 ≤ (1 - lam) * ((4 / 3) * Real.cos t - L₁) :=
      mul_nonneg (by linarith [hlam.2]) (by linarith [h1_le])
    have h2_nonneg : 0 ≤ lam * ((4 / 3) * Real.cos t - L₂) :=
      mul_nonneg hlam.1 (by linarith [h2_le])
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · simp [h1_eq.mp (by linarith)]
    · rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
      · simp [h2_eq.mp (by linarith)]
      · have h1m_pos : 0 < 1 - lam := by linarith
        have ht1 : -u₀ = t := h1_eq.mp (by nlinarith)
        have ht2 : u₀ = t := h2_eq.mp (by nlinarith)
        have hu0 : u₀ = 0 := by linarith
        have ht0 : t = 0 := by linarith
        simp only [hu0, ht0, neg_zero, nephroidParam_zero, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul, mul_zero, add_zero]
        ext <;> simp; ring
  · rintro rfl
    exact (nephroid_tangent_supporting_strict_on_param ht ⟨ht.1.le, ht.2.le⟩).2.mpr rfl

end NephroidConvexity

end Papers.arxiv_2608_07603
