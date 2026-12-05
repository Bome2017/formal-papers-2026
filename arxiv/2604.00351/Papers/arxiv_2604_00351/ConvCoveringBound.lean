module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2604_00351.Defs
import Papers.arxiv_2604_00351.ConvexHullDiscs

/-!
# Convex Covering Bound for Diameter Discs Meeting the Unit Disc

Formalizes Lemma 5.6 (`lemNotInConvIfIntersects`) from
`Kukumber_4.tex` (`arXiv:2604.00351`, lines 773–951) via
`lemConvexCovering_complex` and `lemConvexHullDescription_ii_of_im_eq_zero`, plus witnesses for
the proof-step discrepancies at lines 877 and 912.

## Main declarations

- `Papers.arxiv_2604_00351.lemNotInConvIfIntersects`
- `Papers.arxiv_2604_00351.lemNotInConvIfIntersects_line877_witness`
- `Papers.arxiv_2604_00351.lemNotInConvIfIntersects_line912_witness`

## Formalization Notes

Two intermediate inequalities in the proof of Lemma 5.6 fail on the full parameter region `P`
(`1 ≤ r < √2`, `0 < c ≤ r + 1`, `2 < c ^ 2 - (√3 - r) ^ 2`):
- Line 877 asserts `c ≥ 3 - r ^ 2`, which fails at `(c, r) = (8 / 5, 1) ∈ P`
  (`lemNotInConvIfIntersects_line877_witness`).
- Line 912 asserts `(√3 - r) / c ≥ (3 + c ^ 2 - r ^ 2) / (2 * √3 * c)`, which fails at
  `(c, r) = (2, 1) ∈ P` (`lemNotInConvIfIntersects_line912_witness`).
The conclusion of Lemma 5.6 holds across all of `P` and is proved without either step.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem norm_eq_one_of_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ 2 = 1 := by rw [complex_norm_sq_eq, h]
  nlinarith only [h1, norm_nonneg z]

private theorem parallelogram_sum_sq (z₁ z₂ w : ℂ) {c : ℝ} (hc : (z₁ + z₂) / 2 = (c : ℂ))
    {r : ℝ} (hr : r = ‖z₁ - z₂‖ / 2) :
    ‖w - z₁‖ ^ 2 + ‖w - z₂‖ ^ 2 = 2 * ‖w - (c : ℂ)‖ ^ 2 + 2 * r ^ 2 := by
  let d : ℂ := (z₁ - z₂) / 2
  have hz1 : z₁ = (c : ℂ) + d := by dsimp [d]; rw [← hc]; ring
  have hz2 : z₂ = (c : ℂ) - d := by dsimp [d]; rw [← hc]; ring
  have hdr : ‖d‖ ^ 2 = r ^ 2 := by dsimp [d]; rw [hr, norm_div, Complex.norm_ofNat]
  rw [hz1, hz2, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, ← hdr,
    complex_norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring

private theorem isCompact_convexHull_two_balls (c₁ c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    IsCompact (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) := by
  let Φ : ℝ × ℂ → ℂ := fun p ↦ (p.1 • c₁ + (1 - p.1) • c₂) + (p.1 * r₁ + (1 - p.1) * r₂) • p.2
  have himg : convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂) =
      Φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
    rw [lemConvexHullDescription_i hr₁ hr₂]; ext z
    simp only [Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop,
      Set.mem_image, Set.mem_prod, sub_zero, Prod.exists, Φ]
    constructor
    · rintro ⟨t, ht, hz⟩
      have hrt : 0 < t * r₁ + (1 - t) * r₂ := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;>
          [linarith only [hr₂]; nlinarith only [ht0, ht.2, hr₁, hr₂]]
      refine ⟨t, (t * r₁ + (1 - t) * r₂)⁻¹ • (z - (t • c₁ + (1 - t) • c₂)), ⟨ht, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt.le), inv_mul_le_one₀ hrt]; exact hz
      · rw [smul_smul, mul_inv_cancel₀ hrt.ne', one_smul, add_sub_cancel]
    · rintro ⟨t, w, ⟨ht, hw⟩, rfl⟩
      have hrt : 0 ≤ t * r₁ + (1 - t) * r₂ := by nlinarith only [ht.1, ht.2, hr₁, hr₂]
      refine ⟨t, ht, ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrt]
      exact mul_le_of_le_one_right hrt hw
  rw [himg]; exact (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).image (by fun_prop)

private theorem arc_max_sq_le (c r h : ℝ) (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (q u : ℂ) (hq : 0 ≤ q.im) (hu_norm : ‖u‖ = 1) (hu_im : 0 ≤ u.im) (hu_re : |u.re| ≤ h) :
    let wm : ℂ := ⟨-h, √(1 - h ^ 2)⟩
    let wp : ℂ := ⟨h, √(1 - h ^ 2)⟩
    ‖q - ((c : ℂ) + r • u)‖ ^ 2 ≤
      max (‖q - ((c : ℂ) + r • wm)‖ ^ 2) (‖q - ((c : ℂ) + r • wp)‖ ^ 2) := by
  intro wm wp
  have hw_sq : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith only [hh0, hh1])
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu_norm; simpa [complex_norm_sq_eq] using this
  have hure_sq : u.re ^ 2 ≤ h ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hh0] using hu_re)
  have him_le : √(1 - h ^ 2) ≤ u.im := by
    calc √(1 - h ^ 2) ≤ √(u.im ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [hw_sq, hu_sq, hure_sq])
      _ = u.im := Real.sqrt_sq hu_im
  have hre_bounds : -h ≤ u.re ∧ u.re ≤ h := abs_le.mp hu_re
  let lam : ℝ := (u.re + h) / (2 * h)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith only [hre_bounds.1]) (by linarith only [hh0])
  have hlam1 : lam ≤ 1 :=
    (div_le_one (by linarith only [hh0])).mpr (by linarith only [hre_bounds.2])
  have hu_comb : u.re = (1 - lam) * (-h) + lam * h := by dsimp [lam]; field_simp [hh0.ne']; ring
  have hexp : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = 1 → ‖q - ((c : ℂ) + r • w)‖ ^ 2 =
      ‖q - (c : ℂ)‖ ^ 2 + r ^ 2 - 2 * r * (q.re - c) * w.re - 2 * r * q.im * w.im := by
    intro w hw
    rw [show q - ((c : ℂ) + r • w) = (q - (c : ℂ)) - r • w by ring, complex_norm_sq_eq,
      complex_norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, Complex.real_smul, Complex.mul_re, Complex.mul_im, zero_mul]
    linear_combination r ^ 2 * hw
  have h1 : ‖q - ((c : ℂ) + r • u)‖ ^ 2 ≤ ‖q - (c : ℂ)‖ ^ 2 + r ^ 2 -
      2 * r * (q.re - c) * u.re - 2 * r * q.im * √(1 - h ^ 2) := by
    rw [hexp u hu_sq]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 2 * r * q.im) (sub_nonneg.mpr him_le)]
  have h2 : ‖q - (c : ℂ)‖ ^ 2 + r ^ 2 - 2 * r * (q.re - c) * u.re -
        2 * r * q.im * √(1 - h ^ 2) =
      (1 - lam) * ‖q - ((c : ℂ) + r • wm)‖ ^ 2 + lam * ‖q - ((c : ℂ) + r • wp)‖ ^ 2 := by
    rw [hexp wm (by dsimp [wm]; linarith only [hw_sq]),
      hexp wp (by dsimp [wp]; linarith only [hw_sq])]
    dsimp [wm, wp]; rw [hu_comb]; ring
  have hm1 := le_max_left (‖q - ((c : ℂ) + r • wm)‖ ^ 2) (‖q - ((c : ℂ) + r • wp)‖ ^ 2)
  have hm2 := le_max_right (‖q - ((c : ℂ) + r • wm)‖ ^ 2) (‖q - ((c : ℂ) + r • wp)‖ ^ 2)
  nlinarith only [h1, h2, hm1, hm2, hlam0, hlam1]

private theorem p_norm_sq_eq {c r : ℝ} (hc : 0 < c) (a : ℂ) (ha_norm : ‖a‖ = 1)
    (ha_re : a.re = (√3 - r) / c) (t : ℝ) :
    ‖((t * c : ℝ) : ℂ) + (t * r + (1 - t) * √3) • a‖ ^ 2 =
      3 + t ^ 2 * (c ^ 2 - (√3 - r) ^ 2) := by
  have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) ha_norm; simpa [complex_norm_sq_eq] using this
  have hcre : c * a.re = √3 - r := by rw [ha_re]; exact mul_div_cancel₀ _ hc.ne'
  rw [complex_norm_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero]
  linear_combination (t * r + (1 - t) * √3) ^ 2 * ha_sq +
    (2 * t * (t * r + (1 - t) * √3)) * hcre + Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem p_dir_sq_eq {c r : ℝ} (hc : 0 < c) (a : ℂ) (ha_sq : a.re ^ 2 + a.im ^ 2 = 1)
    (ha_re : a.re = (√3 - r) / c) :
    ‖(c : ℂ) - (√3 - r) • a‖ ^ 2 = c ^ 2 - (√3 - r) ^ 2 := by
  have hcre : c * a.re = √3 - r := by rw [ha_re]; exact mul_div_cancel₀ _ hc.ne'
  rw [complex_norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_sub]
  linear_combination (√3 - r) ^ 2 * ha_sq - 2 * (√3 - r) * hcre

private theorem normalized_P_case {c r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < √2) (hc0 : 0 < c)
    (hcr : c ≤ r + 1) (hP : 2 < c ^ 2 - (√3 - r) ^ 2) :
    let a : ℂ := ⟨(√3 - r) / c, √(1 - ((√3 - r) / c) ^ 2)⟩
    let h : ℝ := (r ^ 2 + c ^ 2 - 3) / (2 * c * r)
    let p : ℝ → ℂ := fun t ↦ ((t * c : ℝ) : ℂ) + (t * r + (1 - t) * √3) • a
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, p t ∈ Metric.ball (0 : ℂ) √5 ∨
      ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ u.im → |u.re| ≤ h → p t ∈ Metric.ball ((c : ℂ) + r • u) 2 := by
  intro a h p
  have hr0 : 0 < r := by linarith only [hr1]
  have hsqrt2_pos : 0 < √2 := by positivity
  have hsqrt3_pos : 0 < √3 := by positivity
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnum_pos : 0 < √3 - r := by nlinarith only [hr2, hsq2, hsq3, hsqrt3_pos]
  have hD_pos : 0 < c ^ 2 - (√3 - r) ^ 2 := by linarith only [hP]
  have hc_gt_sqrt2 : √2 < c := by nlinarith only [hP, sq_nonneg (√3 - r), hsq2, hc0, hsqrt2_pos]
  have hare_lt : a.re < 1 / √2 := by
    have h1 : 2 * (√3 - r) ^ 2 < c ^ 2 := by nlinarith only [hP, hnum_pos, hsq3, hr1, hr2, hsq2]
    have h2 : √2 * (√3 - r) < c := by nlinarith only [h1, hsq2, hc0, hsqrt2_pos, hnum_pos]
    exact (div_lt_div_iff₀ hc0 hsqrt2_pos).mpr (by linarith only [h2])
  have hare_gt : 1 / 8 < a.re := by
    have h3 : 1 / 8 < (√3 - √2) / (√2 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hsqrt2_pos])]
      have h29 : 18 * √2 < 29 := by nlinarith only [hsq2]
      linarith only [show 9 * √2 + 1 < 8 * √3 by nlinarith only [h29, hsq2, hsq3, hsqrt3_pos]]
    exact h3.trans ((div_lt_div_of_pos_right (by linarith only [hr2])
      (by linarith only [hsqrt2_pos])).trans
      (div_lt_div_of_pos_left hnum_pos hc0 (by linarith only [hcr, hr2])))
  have hare_pos : 0 < a.re := by linarith only [hare_gt]
  have hare_sq_lt : a.re ^ 2 < 1 / 2 := by
    have h1 : a.re ^ 2 < (1 / √2) ^ 2 := sq_lt_sq' (by linarith only [hare_pos, hare_lt]) hare_lt
    rwa [show (1 / √2) ^ 2 = 1 / 2 by rw [div_pow, one_pow, hsq2]] at h1
  have h1mare_pos : 0 < 1 - a.re ^ 2 := by linarith only [hare_sq_lt]
  have haim_pos : 0 < a.im := Real.sqrt_pos.mpr h1mare_pos
  have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by dsimp [a]; rw [Real.sq_sqrt h1mare_pos.le]; ring
  have ha_norm : ‖a‖ = 1 := norm_eq_one_of_sq ha_sq
  have haim_gt : 1 / √2 < a.im := by
    have h1 : (1 / √2) ^ 2 < a.im ^ 2 := by
      rw [div_pow, one_pow, hsq2]; linarith only [ha_sq, hare_sq_lt]
    nlinarith only [h1, haim_pos, hsqrt2_pos]
  have hcr_pos : 0 < 2 * c * r := by positivity
  have hh_lt : h < 1 / √2 := by
    have hle_step : h ≤ 1 - 1 / (r * (r + 1)) := by
      have hid : (r ^ 2 + c ^ 2 - 3) * (r * (r + 1)) - (2 * c * r) * (r * (r + 1) - 1) =
          -(r * (r + 1 - c) * ((r + 1) * c + (3 - r ^ 2))) := by ring
      have h3mr2 : 0 < 3 - r ^ 2 := by nlinarith only [hr2, hsq2, hr0]
      have hfact : 0 ≤ r * (r + 1 - c) * ((r + 1) * c + (3 - r ^ 2)) := mul_nonneg
        (mul_nonneg hr0.le (by linarith only [hcr])) (by nlinarith only [hr0, hc0, h3mr2])
      have hrr1 : 0 < r * (r + 1) := by positivity
      have hle' : h ≤ (r * (r + 1) - 1) / (r * (r + 1)) :=
        (div_le_div_iff₀ hcr_pos hrr1).mpr (by linarith only [hid, hfact])
      rwa [show (r * (r + 1) - 1) / (r * (r + 1)) = 1 - 1 / (r * (r + 1)) by
        field_simp [hrr1.ne']] at hle'
    have hinv_lt : 1 / (2 + √2) < 1 / (r * (r + 1)) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith only [hr2, hsq2, hr0])
    have hid2 : 1 - 1 / (2 + √2) = 1 / √2 := by
      field_simp [show (2 : ℝ) + √2 ≠ 0 by linarith only [hsqrt2_pos], hsqrt2_pos.ne']
      nlinarith only [hsq2]
    linarith only [hle_step, hinv_lt, hid2]
  have hh_gt : 1 / 8 < h := by
    let c₀ : ℝ := √(2 + (√3 - r) ^ 2)
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
    have hc₀_sq : c₀ ^ 2 = 2 + (√3 - r) ^ 2 := Real.sq_sqrt (by positivity)
    have hc₀_lt_c : c₀ < c := by nlinarith only [hc₀_sq, hP, hc₀_pos, hc0]
    have hc_mono : (r ^ 2 + c₀ ^ 2 - 3) / (2 * c₀ * r) < h := by
      have h1 : c₀ - (3 - r ^ 2) / c₀ < c - (3 - r ^ 2) / c :=
        sub_lt_sub hc₀_lt_c (div_lt_div_of_pos_left (by nlinarith only [hr2, hsq2, hr0])
          hc₀_pos hc₀_lt_c)
      rw [show (r ^ 2 + c₀ ^ 2 - 3) / (2 * c₀ * r) = (c₀ - (3 - r ^ 2) / c₀) / (2 * r) by
          field_simp [hc₀_pos.ne', hr0.ne']; ring,
        show h = (c - (3 - r ^ 2) / c) / (2 * r) by
          dsimp [h]; field_simp [hc0.ne', hr0.ne']; ring]
      exact div_lt_div_of_pos_right h1 (by linarith only [hr0])
    have hnum_ge : 2 * r * (2 - √3) ≤ r ^ 2 + c₀ ^ 2 - 3 := by
      have hid : r ^ 2 + c₀ ^ 2 - 3 - 2 * r * (2 - √3) = 2 * (r - 1) ^ 2 := by
        rw [hc₀_sq]; linear_combination hsq3
      linarith only [hid, sq_nonneg (r - 1)]
    have hc₀_le : c₀ ≤ √(6 - 2 * √3) := Real.sqrt_le_sqrt (by
      have h1 : (√3 - r) ^ 2 ≤ (√3 - 1) ^ 2 := by nlinarith only [hr1, hnum_pos]
      nlinarith only [h1, hsq3])
    have h2m3_pos : 0 < 2 - √3 := by nlinarith only [hsq3]
    have h6m_pos : 0 < 6 - 2 * √3 := by nlinarith only [hsq3]
    have hlow1 : (2 - √3) / √(6 - 2 * √3) ≤ (r ^ 2 + c₀ ^ 2 - 3) / (2 * c₀ * r) := by
      calc (2 - √3) / √(6 - 2 * √3)
          ≤ (2 - √3) / c₀ := div_le_div_of_nonneg_left h2m3_pos.le hc₀_pos hc₀_le
        _ = (2 * r * (2 - √3)) / (2 * c₀ * r) := by field_simp [hc₀_pos.ne', hr0.ne']
        _ ≤ (r ^ 2 + c₀ ^ 2 - 3) / (2 * c₀ * r) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hlow2 : 1 / 8 < (2 - √3) / √(6 - 2 * √3) := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr h6m_pos)]
      have h127 : 127 * √3 < 221 := by nlinarith only [hsq3]
      have hsq_lt : √(6 - 2 * √3) ^ 2 < (8 * (2 - √3)) ^ 2 := by
        rw [Real.sq_sqrt h6m_pos.le]; nlinarith only [h127, hsq3]
      nlinarith only [hsq_lt, Real.sqrt_nonneg (6 - 2 * √3), h2m3_pos]
    linarith only [hc_mono, hlow1, hlow2]
  have hh_pos : 0 < h := by linarith only [hh_gt]
  have hh_le1 : h ≤ 1 := by
    have : 1 / √2 < 1 := (div_lt_one hsqrt2_pos).mpr (by nlinarith only [hsq2, hsqrt2_pos])
    linarith only [hh_lt, this]
  have hh_sq_lt : h ^ 2 < 1 / 2 := by
    have h1 : h ^ 2 < (1 / √2) ^ 2 := sq_lt_sq' (by linarith only [hh_pos, hh_lt]) hh_lt
    rwa [show (1 / √2) ^ 2 = 1 / 2 by rw [div_pow, one_pow, hsq2]] at h1
  have h1mh_pos : 0 < 1 - h ^ 2 := by linarith only [hh_sq_lt]
  let wm : ℂ := ⟨-h, √(1 - h ^ 2)⟩; let wp : ℂ := ⟨h, √(1 - h ^ 2)⟩
  let ym : ℂ := (c : ℂ) + r • wm; let yp : ℂ := (c : ℂ) + r • wp
  have hwim_gt : 1 / √2 < √(1 - h ^ 2) := by
    have h1 : (1 / √2) ^ 2 < √(1 - h ^ 2) ^ 2 := by
      rw [div_pow, one_pow, hsq2, Real.sq_sqrt h1mh_pos.le]; linarith only [hh_sq_lt]
    nlinarith only [h1, Real.sqrt_nonneg (1 - h ^ 2), hsqrt2_pos]
  have hwim_le : √(1 - h ^ 2) ≤ 1 := by
    nlinarith only [Real.sq_sqrt h1mh_pos.le, sq_nonneg h, Real.sqrt_nonneg (1 - h ^ 2)]
  have hp1_yp : ‖p 1 - yp‖ < 1 := by
    have hre_diff : |a.re - wp.re| < 1 / √2 - 1 / 8 := by
      dsimp [wp]; rw [abs_lt]; constructor <;> linarith only [hare_lt, hare_gt, hh_lt, hh_gt]
    have him_diff : |a.im - wp.im| < 1 - 1 / √2 := by
      have haim_le : a.im ≤ 1 := by nlinarith only [ha_sq, sq_nonneg a.re, haim_pos]
      dsimp [wp]; rw [abs_lt]; constructor <;> linarith only [haim_gt, haim_le, hwim_gt, hwim_le]
    have hhalf : (1 / √2 - 1 / 8) ^ 2 + (1 - 1 / √2) ^ 2 < 1 / 2 := by
      have hid : (1 / √2 - 1 / 8) ^ 2 + (1 - 1 / √2) ^ 2 = 129 / 64 - 9 * √2 / 8 := by
        field_simp [hsqrt2_pos.ne']; nlinarith only [hsq2]
      linarith only [hid, show (97 : ℝ) < 72 * √2 by nlinarith only [hsq2, hsqrt2_pos]]
    have haw_sq : ‖a - wp‖ ^ 2 < 1 / 2 := by
      rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
      nlinarith only [abs_lt.mp hre_diff, abs_lt.mp him_diff, hhalf]
    have hsq_lt : ‖p 1 - yp‖ ^ 2 < 1 := by
      rw [show p 1 - yp = r • (a - wp) by dsimp [p, yp]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg hr0.le, mul_pow]
      nlinarith only [haw_sq, sq_nonneg ‖a - wp‖, hr2, hsq2, hr0]
    nlinarith only [hsq_lt, norm_nonneg (p 1 - yp)]
  have hp1_ym : ‖p 1 - ym‖ < 2 := by
    have hw_sq : wm.re ^ 2 + wm.im ^ 2 = 1 := by dsimp [wm]; rw [Real.sq_sqrt h1mh_pos.le]; ring
    have haw_sq : ‖a - wm‖ ^ 2 = 2 + 2 * a.re * h - 2 * a.im * √(1 - h ^ 2) := by
      rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; dsimp [wm]
      linear_combination ha_sq + hw_sq
    have hsq12 : (1 / √2) * (1 / √2) = 1 / 2 := by
      field_simp [hsqrt2_pos.ne']; linarith only [hsq2]
    have hmul1 : a.re * h < 1 / 2 := by nlinarith only [hare_lt, hh_lt, hare_pos, hh_pos, hsq12]
    have hmul2 : 1 / 2 < a.im * √(1 - h ^ 2) := by
      nlinarith only [haim_gt, hwim_gt, show 0 < 1 / √2 by positivity, hsq12]
    have hsq_lt : ‖p 1 - ym‖ ^ 2 < 4 := by
      rw [show p 1 - ym = r • (a - wm) by dsimp [p, ym]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg hr0.le, mul_pow]
      nlinarith only [haw_sq, hmul1, hmul2, sq_nonneg ‖a - wm‖, hr2, hsq2, hr0]
    nlinarith only [hsq_lt, norm_nonneg (p 1 - ym)]
  let D : ℝ := c ^ 2 - (√3 - r) ^ 2; let t₀ : ℝ := √(2 / D)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (div_pos two_pos hD_pos)
  have ht₀_lt1 : t₀ < 1 := by
    nlinarith only [Real.sq_sqrt (div_pos two_pos hD_pos).le,
      (div_lt_one hD_pos).mpr hP, ht₀_pos]
  have hp0_ym : ‖p 0 - ym‖ < 2 := by
    have hy_sq : ‖ym‖ ^ 2 = 3 := by
      have hcre : 2 * c * r * h = r ^ 2 + c ^ 2 - 3 := by dsimp [h]; field_simp [hc0.ne', hr0.ne']
      have hym_re : ym.re = c - r * h := by simp [ym, wm]; ring
      have hym_im : ym.im = r * √(1 - h ^ 2) := by simp [ym, wm]
      rw [complex_norm_sq_eq, hym_re, hym_im]
      linear_combination -hcre + r ^ 2 * Real.sq_sqrt h1mh_pos.le
    let b : ℂ := (1 / √3) • ym
    have hb_sq : b.re ^ 2 + b.im ^ 2 = 1 := by
      rw [← complex_norm_sq_eq]; dsimp [b]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hy_sq]
      field_simp [hsqrt3_pos.ne']; linarith only [hsq3]
    have hbre_eq : b.re = (3 + c ^ 2 - r ^ 2) / (2 * √3 * c) := by
      dsimp [b, ym, wm, h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re]
      field_simp [hc0.ne', hr0.ne', hsqrt3_pos.ne']; ring
    have hbre_pos : 0 < b.re :=
      hbre_eq ▸ div_pos (by nlinarith only [hr0, hr2, hsq2, hc0]) (by positivity)
    have hbre_le : b.re ≤ √3 / 2 := by
      have hrp1 : 0 < r + 1 - √2 := by
        linarith only [hr1, show √2 < 2 by nlinarith only [hsq2, hsqrt2_pos]]
      have hid : (r + 1 - √2) * (c ^ 2 - 3 * c + 3 - r ^ 2) =
          (r + 1 - c) * (5 - 3 * √2 - r ^ 2) + (c - √2) * (1 - r) -
            (r + 1 - √2) * (c - √2) * (r + 1 - c) := by
        rw [show (5 : ℝ) - 3 * √2 - r ^ 2 = 3 + √2 ^ 2 - 3 * √2 - r ^ 2 by
          linarith only [hsq2]]; ring
      have hq1 : 5 - 3 * √2 - r ^ 2 ≤ 0 := by
        nlinarith only [hr1, show 4 < 3 * √2 by nlinarith only [hsq2, hsqrt2_pos]]
      have h23 : 0 ≤ (c - √2) * (r + 1 - c) := by nlinarith only [hc_gt_sqrt2, hcr]
      have hquad : c ^ 2 - 3 * c + 3 - r ^ 2 ≤ 0 := by
        nlinarith only [hid, hrp1, hcr, hc_gt_sqrt2, hr1, hq1, h23]
      rw [hbre_eq, div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hquad, hsq3]
    have hbim_ge : 1 / 2 ≤ b.im := by
      have hbim_eq : b.im = (√3 / 3) * (r * √(1 - h ^ 2)) := by simp [b, ym, wm]
      have hbim_pos : 0 < b.im := by rw [hbim_eq]; positivity
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ b.im ^ 2 := by
        nlinarith only [hb_sq, sq_le_sq' (by linarith only [hbre_pos, hbre_le]) hbre_le, hsq3]
      nlinarith only [h1, hbim_pos]
    have hp0_eq : p 0 = √3 • a := by
      dsimp [p]; simp only [zero_mul, Complex.ofReal_zero, zero_add, sub_zero, one_mul]
    have hym_eq : ym = √3 • b := by dsimp [b]; push_cast; field_simp [hsqrt3_pos.ne']
    have hp0_sq : ‖p 0 - ym‖ ^ 2 = 6 - 6 * (a.re * b.re + a.im * b.im) := by
      rw [hp0_eq, hym_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hsqrt3_pos.le, mul_pow,
        hsq3, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
      linear_combination 3 * ha_sq + 3 * hb_sq
    have h13 : 1 / 3 < 1 / (2 * √2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hsq2, hsqrt2_pos]
    have hprod_gt : 1 / 3 < a.re * b.re + a.im * b.im := by
      have haim_bim : (1 / √2) * (1 / 2) < a.im * b.im := by
        nlinarith only [haim_gt, hbim_ge, show 0 < 1 / √2 by positivity]
      linarith only [haim_bim, show (1 / √2) * (1 / 2) = 1 / (2 * √2) by ring, h13,
        mul_pos hare_pos hbre_pos]
    nlinarith only [hp0_sq, hprod_gt, norm_nonneg (p 0 - ym)]
  have hpt₀_ym : ‖p t₀ - ym‖ < 2 := by
    have hcomb : p t₀ = (1 - t₀) • p 0 + t₀ • p 1 := by dsimp [p]; push_cast; ring
    rw [← dist_eq_norm, ← Metric.mem_ball] at hp0_ym hp1_ym ⊢
    exact hcomb ▸ (convex_ball ym 2) hp0_ym hp1_ym
      (sub_nonneg.mpr ht₀_lt1.le) ht₀_pos.le (by ring)
  have hpt₀_yp : ‖p t₀ - yp‖ < 2 := by
    have hdiff : p 1 - p t₀ = (1 - t₀) • ((c : ℂ) - (√3 - r) • a) := by
      dsimp [p]; push_cast; ring
    have hdir_norm : ‖(c : ℂ) - (√3 - r) • a‖ = √D := by
      rw [← Real.sqrt_sq (norm_nonneg _), p_dir_sq_eq hc0 a ha_sq rfl]
    have htD : t₀ * √D = √2 := by
      dsimp [t₀]; rw [← Real.sqrt_mul (div_pos two_pos hD_pos).le, div_mul_cancel₀ _ hD_pos.ne']
    have hseg : ‖p t₀ - p 1‖ = √D - √2 := by
      rw [norm_sub_rev, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_lt1.le),
        hdir_norm]; linarith only [htD]
    have hsqrtD_lt : √D < 1 + √2 := by
      have hc2 : c ^ 2 < (1 + √2) ^ 2 :=
        sq_lt_sq' (by linarith only [hc0, hsqrt2_pos]) (by linarith only [hcr, hr2])
      have hD_lt : D < (1 + √2) ^ 2 := by dsimp [D]; linarith only [hc2, sq_nonneg (√3 - r)]
      nlinarith only [hD_lt, Real.sq_sqrt hD_pos.le, Real.sqrt_nonneg D, hsqrt2_pos]
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      (by linarith only [hseg, hsqrtD_lt, hp1_yp])
  intro t ht
  by_cases hlt : t < t₀
  · left; rw [Metric.mem_ball, dist_zero_right]
    have ht_sq : t ^ 2 < t₀ ^ 2 := sq_lt_sq' (by linarith only [ht.1, ht₀_pos]) hlt
    have h5 : ‖p t‖ ^ 2 < √5 ^ 2 := by
      rw [p_norm_sq_eq hc0 a ha_norm rfl t, Real.sq_sqrt (by norm_num)]
      have ht0_sq : t₀ ^ 2 * D = 2 := by
        rw [Real.sq_sqrt (div_pos two_pos hD_pos).le, div_mul_cancel₀ _ hD_pos.ne']
      nlinarith only [mul_lt_mul_of_pos_right ht_sq hD_pos, ht0_sq]
    nlinarith only [h5, norm_nonneg (p t), Real.sqrt_nonneg 5]
  · right; intro u hu_norm hu_im hu_re
    have hball_of : ∀ q : ℂ, 0 ≤ q.im → ‖q - ym‖ < 2 → ‖q - yp‖ < 2 →
        q ∈ Metric.ball ((c : ℂ) + r • u) 2 := fun q hq hqm hqp ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hmax := arc_max_sq_le c r h hr0 hh_pos hh_le1 q u hq hu_norm hu_im hu_re
      have h4 : max (‖q - ym‖ ^ 2) (‖q - yp‖ ^ 2) < 4 :=
        max_lt_iff.mpr ⟨by nlinarith only [hqm, norm_nonneg (q - ym)],
          by nlinarith only [hqp, norm_nonneg (q - yp)]⟩
      nlinarith only [lt_of_le_of_lt hmax h4, norm_nonneg (q - ((c : ℂ) + r • u))]
    have hpim_t₀ : 0 ≤ (p t₀).im := by
      rw [show (p t₀).im = (t₀ * r + (1 - t₀) * √3) * a.im by simp [p]]
      exact mul_nonneg (by nlinarith only [ht₀_pos, ht₀_lt1, hr0, hsqrt3_pos]) haim_pos.le
    have hpim_1 : 0 ≤ (p 1).im := by
      rw [show (p 1).im = r * a.im by simp [p]]; exact mul_nonneg hr0.le haim_pos.le
    let lam : ℝ := (t - t₀) / (1 - t₀)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr (not_lt.mp hlt)) (sub_pos.mpr ht₀_lt1).le
    have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr ht₀_lt1)).mpr (by linarith only [ht.2])
    have hcomb : (1 - lam) • p t₀ + lam • p 1 = p t := by
      have h1mtC : (1 - (t₀ : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht₀_lt1).ne'
      dsimp [lam, p]; push_cast; field_simp [h1mtC]; ring
    rw [← hcomb]
    exact (convex_ball ((c : ℂ) + r • u) 2) (hball_of (p t₀) hpim_t₀ hpt₀_ym hpt₀_yp)
      (hball_of (p 1) hpim_1 hp1_ym (lt_trans hp1_yp one_lt_two)) (sub_nonneg.mpr hlam1) hlam0
      (by ring)

private theorem u_of_circle_point {c r : ℝ} (hc_pos : 0 < c) (hr0 : 0 < r) {z : ℂ}
    (hz_dist : ‖z - (c : ℂ)‖ = r) (hz_im : 0 ≤ z.im) (hz_sq : 3 ≤ ‖z‖ ^ 2)
    (hother_sq : 3 ≤ ‖(2 * c : ℂ) - z‖ ^ 2) :
    let u : ℂ := r⁻¹ • (z - (c : ℂ))
    ‖u‖ = 1 ∧ 0 ≤ u.im ∧ |u.re| ≤ (r ^ 2 + c ^ 2 - 3) / (2 * c * r) ∧ z = (c : ℂ) + r • u := by
  intro u
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • (z - (c : ℂ)) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hz_dist, inv_mul_cancel₀ hr0.ne']
  have hu_im : 0 ≤ u.im := by
    rw [show u.im = r⁻¹ * z.im by simp [u]]
    exact mul_nonneg (inv_nonneg.mpr hr0.le) hz_im
  have hz_eq : z = (c : ℂ) + r • u := by
    rw [show u = r⁻¹ • (z - (c : ℂ)) from rfl, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
      add_sub_cancel]
  have hother_eq : (2 * c : ℂ) - z = (c : ℂ) - r • u := by rw [hz_eq]; ring
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu_norm; simpa [complex_norm_sq_eq] using this
  have hre : |u.re| ≤ (r ^ 2 + c ^ 2 - 3) / (2 * c * r) := by
    have hn1 : ‖z‖ ^ 2 = c ^ 2 + r ^ 2 + 2 * c * r * u.re := by
      rw [hz_eq, complex_norm_sq_eq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, zero_add]
      linear_combination r ^ 2 * hu_sq
    have hn2 : ‖(2 * c : ℂ) - z‖ ^ 2 = c ^ 2 + r ^ 2 - 2 * c * r * u.re := by
      rw [hother_eq, complex_norm_sq_eq]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, zero_sub]
      linear_combination r ^ 2 * hu_sq
    rw [abs_le]; constructor <;>
      [rw [neg_le, le_div_iff₀ (by positivity)]; rw [le_div_iff₀ (by positivity)]] <;>
      linarith only [hz_sq, hother_sq, hn1, hn2]
  exact ⟨hu_norm, hu_im, hre, hz_eq⟩

private theorem lemNotInConvIfIntersects_normalized {z₁ z₂ : ℂ} {c : ℝ}
    (hc_pos : 0 < c) (hc_eq : (z₁ + z₂) / 2 = (c : ℂ)) (hz₁_im : 0 ≤ z₁.im)
    (h₁ : √3 ≤ ‖z₁‖) (h₂ : √3 ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖) (hLt : ‖z₁ - z₂‖ < 2 * √2)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty) :
    convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall (0 : ℂ) √3) ⊆
      Metric.ball (0 : ℂ) √5 ∪ Metric.ball z₁ 2 ∪ Metric.ball z₂ 2 := by
  let r : ℝ := ‖z₁ - z₂‖ / 2
  have hr1 : 1 ≤ r := by dsimp [r]; linarith only [hSep]
  have hr0 : 0 < r := by linarith only [hr1]
  have hr2 : r < √2 := by dsimp [r]; linarith only [hLt]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hdiam : diamDisc z₁ z₂ = Metric.closedBall (c : ℂ) r := by rw [diamDisc_def, hc_eq]
  have hcr : c ≤ r + 1 := by
    rcases hInter with ⟨w, hw1, hw2⟩
    rw [hdiam, Metric.mem_closedBall, dist_eq_norm] at hw1
    rw [Metric.mem_closedBall, dist_zero_right] at hw2
    have hnormc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have htri : ‖(c : ℂ)‖ ≤ ‖(c : ℂ) - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
    rw [norm_sub_rev] at htri; linarith only [hnormc, htri, hw1, hw2]
  let s : ℂ := ((min c 2 : ℝ) : ℂ)
  have hs_ball0 : s ∈ Metric.ball (0 : ℂ) √5 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (le_min hc_pos.le (by norm_num))]
    have h25 : (2 : ℝ) < √5 := by nlinarith only [hsq5, Real.sqrt_nonneg 5]
    linarith only [min_le_right c 2, h25]
  have hs_mem_ball : ∀ z : ℂ, ‖(c : ℂ) - z‖ = r → s ∈ Metric.ball z 2 := fun z hzc ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖s - z‖ ≤ ‖s - (c : ℂ)‖ + ‖(c : ℂ) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    by_cases hcle : c ≤ 2
    · rw [show s = (c : ℂ) from by dsimp [s]; rw [min_eq_left hcle]]
      linarith only [hzc, hr2, show √2 < 2 by nlinarith only [hsq2, Real.sqrt_nonneg 2]]
    · have h2lt : 2 < c := not_le.mp hcle
      have hsc : ‖s - (c : ℂ)‖ = c - 2 := by
        dsimp [s]; rw [min_eq_right h2lt.le, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonpos (by linarith only [h2lt])]; ring
      linarith only [htri, hsc, hzc, hcr, hr2,
        show 2 * √2 < 3 by nlinarith only [hsq2, Real.sqrt_nonneg 2]]
  have hs_ball1 : s ∈ Metric.ball z₁ 2 := hs_mem_ball z₁ (by
    rw [show (c : ℂ) - z₁ = (z₂ - z₁) / 2 by rw [← hc_eq]; ring, norm_div, Complex.norm_ofNat,
      norm_sub_rev])
  have hs_ball2 : s ∈ Metric.ball z₂ 2 := hs_mem_ball z₂ (by
    rw [show (c : ℂ) - z₂ = (z₁ - z₂) / 2 by rw [← hc_eq]; ring, norm_div, Complex.norm_ofNat])
  let K : Set ℂ := convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall (0 : ℂ) √3)
  have hK_compact : IsCompact K := by
    dsimp [K]; rw [hdiam]
    exact isCompact_convexHull_two_balls (c : ℂ) 0 hr0 (Real.sqrt_pos.mpr (by norm_num))
  let C : Fin 3 → Set ℂ := ![Metric.ball (0 : ℂ) √5, Metric.ball z₁ 2, Metric.ball z₂ 2]
  have hC_conv : ∀ j, Convex ℝ (C j) := fun j ↦ by fin_cases j <;> exact convex_ball _ _
  have hC_inter : (⋂ j, C j).Nonempty :=
    ⟨s, Set.mem_iInter.mpr fun j ↦ by fin_cases j <;> assumption⟩
  have hC_union : (⋃ j, C j) = Metric.ball (0 : ℂ) √5 ∪ Metric.ball z₁ 2 ∪ Metric.ball z₂ 2 := by
    ext x; simp [C, Fin.exists_fin_succ, or_assoc]
  rw [← hC_union]
  refine lemConvexCovering_complex hK_compact hC_conv ?_ hC_inter
  rw [hC_union]; intro w hw
  have hw' : w ∈ frontier (convexHull ℝ (Metric.closedBall (c : ℂ) r ∪
      Metric.closedBall (0 : ℂ) √3)) := by simpa [K, hdiam] using hw
  rcases lemConvexHullDescription_ii_of_im_eq_zero hr0 (Real.sqrt_pos.mpr (by norm_num))
      (by simp : ((c : ℂ) - 0).im = 0) hw' with
      (hw_disc | hw_sqrt3) | ⟨t, ht, b, hb_norm, hb_re, hwb⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hw_disc
    have hpar := parallelogram_sum_sq z₁ z₂ w hc_eq (r := r) rfl
    have hr2_lt : r ^ 2 < 2 := by nlinarith only [hr0, hr2, hsq2]
    have hw_sq : ‖w - (c : ℂ)‖ ^ 2 ≤ r ^ 2 := by
      nlinarith only [hw_disc, norm_nonneg (w - (c : ℂ))]
    have hsum_lt : ‖w - z₁‖ ^ 2 + ‖w - z₂‖ ^ 2 < 8 := by linarith only [hpar, hw_sq, hr2_lt]
    by_cases hlt1 : ‖w - z₁‖ ^ 2 < 4
    · left; right; rw [Metric.mem_ball, dist_eq_norm]; nlinarith only [hlt1, norm_nonneg (w - z₁)]
    · right; rw [Metric.mem_ball, dist_eq_norm]
      nlinarith only [hlt1, hsum_lt, norm_nonneg (w - z₂)]
  · left; left; rw [Metric.mem_closedBall, dist_zero_right] at hw_sqrt3
    have h35 : √3 < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hw_sqrt3, h35]
  · have hpar_z := parallelogram_sum_sq z₁ z₂ 0 hc_eq (r := r) rfl
    have hc_norm_sq : ‖(0 : ℂ) - (c : ℂ)‖ ^ 2 = c ^ 2 := by
      rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    rw [zero_sub, norm_neg, zero_sub, norm_neg, hc_norm_sq] at hpar_z
    have hz1_sq : 3 ≤ ‖z₁‖ ^ 2 := by nlinarith only [h₁, hsq3, Real.sqrt_nonneg 3]
    have hz2_sq : 3 ≤ ‖z₂‖ ^ 2 := by nlinarith only [h₂, hsq3, Real.sqrt_nonneg 3]
    have hcr3 : 3 ≤ c ^ 2 + r ^ 2 := by linarith only [hpar_z, hz1_sq, hz2_sq]
    have hD_pos : 0 < c ^ 2 - (√3 - r) ^ 2 := by
      have h3r : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h1 : 0 < r * (√3 - r) := mul_pos hr0 (sub_pos.mpr (lt_trans hr2 h3r))
      nlinarith only [hcr3, hsq3, h1]
    have hb_re' : b.re = (√3 - r) / c :=
      eq_div_of_mul_eq hc_pos.ne' (by simpa [Complex.mul_re] using hb_re)
    have hb_sq : b.re ^ 2 + b.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hb_norm; simpa [complex_norm_sq_eq] using this
    have h1m_pos : 0 < 1 - ((√3 - r) / c) ^ 2 := by
      rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos hc_pos)]; linarith only [hD_pos]
    let a : ℂ := ⟨(√3 - r) / c, √(1 - ((√3 - r) / c) ^ 2)⟩
    have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by dsimp [a]; rw [Real.sq_sqrt h1m_pos.le]; ring
    have ha_norm : ‖a‖ = 1 := norm_eq_one_of_sq ha_sq
    have hb_cases : b = a ∨ b = conj a := by
      have ha1 : a.re ^ 2 = b.re ^ 2 := congrArg (· ^ 2) hb_re'.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [ha_sq, hb_sq, ha1] :
          b.im ^ 2 = a.im ^ 2) with him | him
      · left; exact Complex.ext hb_re' him
      · right; exact Complex.ext hb_re' (by simpa [Complex.conj_im] using him)
    let p : ℝ → ℂ := fun t ↦ ((t * c : ℝ) : ℂ) + (t * r + (1 - t) * √3) • a
    have hw_cases : w = p t ∨ w = conj (p t) := by
      have hwb' : w = ((t * c : ℝ) : ℂ) + (t * r + (1 - t) * √3) • b := by
        simpa [Complex.real_smul, Complex.ofReal_mul] using hwb
      rcases hb_cases with rfl | rfl
      · exact Or.inl hwb'
      · exact Or.inr (by rw [hwb']; apply Complex.ext <;> simp [p])
    have hp_covered : p t ∈ Metric.ball (0 : ℂ) √5 ∨
        (p t ∈ Metric.ball z₁ 2 ∧ p t ∈ Metric.ball (conj z₂) 2) := by
      by_cases hP : c ^ 2 - (√3 - r) ^ 2 ≤ 2
      · left; rw [Metric.mem_ball, dist_zero_right]
        have hlt5 : ‖p t‖ ^ 2 < √5 ^ 2 := by
          rw [p_norm_sq_eq hc_pos a ha_norm rfl t, hsq5]
          nlinarith only [mul_lt_mul_of_pos_right (by nlinarith only [ht.1, ht.2] : t ^ 2 < 1)
            hD_pos, hP]
        nlinarith only [hlt5, norm_nonneg (p t), Real.sqrt_nonneg 5]
      · rcases normalized_P_case hr1 hr2 hc_pos hcr (not_le.mp hP) t ht with h5 | hball
        · exact Or.inl h5
        · right
          have hz_sum : z₁ + z₂ = (2 * c : ℂ) := by
            rw [show z₁ + z₂ = 2 * ((z₁ + z₂) / 2) by ring, hc_eq]
          have hz2_eq_sum : (2 * c : ℂ) - z₁ = z₂ := by rw [← hz_sum]; ring
          have hz1_c : ‖z₁ - (c : ℂ)‖ = r := by
            rw [show z₁ - (c : ℂ) = (z₁ - z₂) / 2 by rw [← hc_eq]; ring, norm_div,
              Complex.norm_ofNat]
          have hz2_c : ‖conj z₂ - (c : ℂ)‖ = r := by
            rw [show conj z₂ - (c : ℂ) = conj (z₂ - (c : ℂ)) by simp, Complex.norm_conj,
              show z₂ - (c : ℂ) = -(z₁ - z₂) / 2 by rw [← hc_eq]; ring, norm_div, norm_neg,
              Complex.norm_ofNat]
          have hcz2_im : 0 ≤ (conj z₂).im := by
            have h0 : (z₁ + z₂).im = 0 := by simpa using congrArg Complex.im hc_eq
            simp only [Complex.conj_im, Complex.add_im] at h0 ⊢; linarith only [h0, hz₁_im]
          have hcz1_other : (2 * c : ℂ) - conj z₂ = conj z₁ := by
            have : (2 * c : ℂ) = conj (z₁ + z₂) := by
              rw [hz_sum]; simp [map_mul, map_ofNat, Complex.conj_ofReal]
            rw [this, map_add]; ring
          obtain ⟨hu1_n, hu1_i, hu1_r, hu1_e⟩ := u_of_circle_point hc_pos hr0 hz1_c hz₁_im hz1_sq
            (hz2_eq_sum.symm ▸ hz2_sq)
          obtain ⟨hu2_n, hu2_i, hu2_r, hu2_e⟩ := u_of_circle_point hc_pos hr0 hz2_c hcz2_im
            (by simpa [Complex.norm_conj] using hz2_sq)
            (by rw [hcz1_other, Complex.norm_conj]; exact hz1_sq)
          exact ⟨hu1_e ▸ hball _ hu1_n hu1_i hu1_r, hu2_e ▸ hball _ hu2_n hu2_i hu2_r⟩
    rcases hw_cases with rfl | rfl <;> rcases hp_covered with h5 | ⟨hz1, hz2⟩
    · exact Or.inl (Or.inl h5)
    · exact Or.inl (Or.inr hz1)
    · left; left; simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using h5
    · right; rw [Metric.mem_ball, dist_eq_norm] at hz2 ⊢
      rwa [show conj (p t) - z₂ = conj (p t - conj z₂) by simp, Complex.norm_conj]

private theorem convexHull_map_mem (f : ℂ → ℂ)
    (hf : ∀ u v : ℂ, ∀ p q : ℝ, f (p • u + q • v) = p • f u + q • f v)
    {S T : Set ℂ} (himg : f '' S = T) {z : ℂ} (hz : z ∈ convexHull ℝ S) :
    f z ∈ convexHull ℝ T :=
  convexHull_min (t := {u : ℂ | f u ∈ convexHull ℝ T})
    (fun u hu ↦ subset_convexHull ℝ T (himg ▸ Set.mem_image_of_mem f hu))
    (fun u hu v hv p q hp hq _ ↦ by
      change f (p • u + q • v) ∈ convexHull ℝ T
      rw [hf]; exact (convex_convexHull ℝ T) hu hv hp hq ‹_›) hz

private theorem closedBall_zero_image_eq (f g : ℂ → ℂ) (hgf : ∀ x, f (g x) = x)
    (hfn : ∀ x, ‖f x‖ = ‖x‖) (hgn : ∀ x, ‖g x‖ = ‖x‖) (R : ℝ) :
    f '' Metric.closedBall (0 : ℂ) R = Metric.closedBall (0 : ℂ) R := by
  ext u; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]; constructor
  · rintro ⟨v, hv, rfl⟩; simpa [hfn] using hv
  · intro hu; exact ⟨g u, by simpa [hgn] using hu, hgf u⟩

private theorem cover_pullback (f : ℂ → ℂ)
    (hf_lin : ∀ u v : ℂ, ∀ p q : ℝ, f (p • u + q • v) = p • f u + q • f v)
    (hf_norm : ∀ x, ‖f x‖ = ‖x‖) (hf_dist : ∀ x y, ‖f x - f y‖ = ‖x - y‖)
    {u₁ u₂ : ℂ} (hdiam : f '' diamDisc u₁ u₂ = diamDisc (f u₁) (f u₂))
    (hball : ∀ R : ℝ, f '' Metric.closedBall (0 : ℂ) R = Metric.closedBall (0 : ℂ) R)
    (hcov : convexHull ℝ (diamDisc (f u₁) (f u₂) ∪ Metric.closedBall (0 : ℂ) √3) ⊆
      Metric.ball (0 : ℂ) √5 ∪ Metric.ball (f u₁) 2 ∪ Metric.ball (f u₂) 2) :
    convexHull ℝ (diamDisc u₁ u₂ ∪ Metric.closedBall (0 : ℂ) √3) ⊆
      Metric.ball (0 : ℂ) √5 ∪ Metric.ball u₁ 2 ∪ Metric.ball u₂ 2 := by
  intro z hz
  rcases hcov (convexHull_map_mem f hf_lin (by rw [Set.image_union, hdiam, hball]) hz)
      with (h5 | hz1) | hz2
  · left; left; simpa [Metric.mem_ball, dist_zero_right, hf_norm] using h5
  · left; right; simpa [Metric.mem_ball, dist_eq_norm, hf_dist] using hz1
  · right; simpa [Metric.mem_ball, dist_eq_norm, hf_dist] using hz2

/-- Lemma 5.6: if `√3 ≤ ‖z₁‖, ‖z₂‖`, `2 ≤ ‖z₁ - z₂‖ < 2 * √2`, and the diameter disc
`diamDisc z₁ z₂` intersects the closed unit disc, then `convexHull ℝ (diamDisc z₁ z₂ ∪
closedBall 0 √3)` is contained in `ball 0 √5 ∪ ball z₁ 2 ∪ ball z₂ 2`. -/
theorem lemNotInConvIfIntersects {z₁ z₂ : ℂ} (h₁ : √3 ≤ ‖z₁‖) (h₂ : √3 ≤ ‖z₂‖)
    (hSep : 2 ≤ ‖z₁ - z₂‖) (hLt : ‖z₁ - z₂‖ < 2 * √2)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty) :
    convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall (0 : ℂ) √3) ⊆
      Metric.ball (0 : ℂ) √5 ∪ Metric.ball z₁ 2 ∪ Metric.ball z₂ 2 := by
  by_cases hsum : z₁ + z₂ = 0
  · have hdiam_sub : diamDisc z₁ z₂ ⊆ Metric.ball (0 : ℂ) √5 := fun w hw ↦ by
      rw [mem_diamDisc, hsum, zero_div, sub_zero] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hw, hLt, Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 5)]
    have hsqrt3_sub : Metric.closedBall (0 : ℂ) √3 ⊆ Metric.ball (0 : ℂ) √5 := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hw, Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 5)]
    exact fun w hw ↦ Or.inl (Or.inl (convexHull_min (Set.union_subset hdiam_sub hsqrt3_sub)
      (convex_ball (0 : ℂ) √5) hw))
  · have hn_pos : 0 < ‖z₁ + z₂‖ := norm_pos_iff.mpr hsum
    let a₀ : Circle := ⟨(z₁ + z₂) / ‖z₁ + z₂‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_self hn_pos.ne'])⟩
    let w₁ : ℂ := z₁ / (a₀ : ℂ); let w₂ : ℂ := z₂ / (a₀ : ℂ); let c : ℝ := ‖z₁ + z₂‖ / 2
    have hc_pos : 0 < c := half_pos hn_pos
    have hc_eq : (w₁ + w₂) / 2 = (c : ℂ) := by
      dsimp [w₁, w₂, c, a₀]; field_simp [hsum, hn_pos.ne']; push_cast; ring
    have hw1_norm : √3 ≤ ‖w₁‖ := by simpa [w₁, norm_div, Circle.norm_coe] using h₁
    have hw2_norm : √3 ≤ ‖w₂‖ := by simpa [w₂, norm_div, Circle.norm_coe] using h₂
    have hw_diff : ‖w₁ - w₂‖ = ‖z₁ - z₂‖ := by rw [← sub_div, norm_div, Circle.norm_coe, div_one]
    have hdiam_img : (fun u ↦ u / (a₀ : ℂ)) '' diamDisc z₁ z₂ = diamDisc w₁ w₂ :=
      (diamDisc_div_circle z₁ z₂ a₀).symm
    have hball_img : ∀ R : ℝ, (fun u ↦ u / (a₀ : ℂ)) '' Metric.closedBall (0 : ℂ) R =
        Metric.closedBall (0 : ℂ) R := closedBall_zero_image_eq (· / (a₀ : ℂ)) (· * (a₀ : ℂ))
      (fun u ↦ mul_div_cancel_right₀ u a₀.coe_ne_zero)
      (fun x ↦ by rw [norm_div, Circle.norm_coe, div_one])
      (fun x ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
    have hw_inter : (diamDisc w₁ w₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
      rcases hInter with ⟨u, hu1, hu2⟩
      exact ⟨u / (a₀ : ℂ), hdiam_img ▸ Set.mem_image_of_mem _ hu1,
        hball_img 1 ▸ Set.mem_image_of_mem _ hu2⟩
    have hw_cover : convexHull ℝ (diamDisc w₁ w₂ ∪ Metric.closedBall (0 : ℂ) √3) ⊆
        Metric.ball (0 : ℂ) √5 ∪ Metric.ball w₁ 2 ∪ Metric.ball w₂ 2 := by
      by_cases hwim : 0 ≤ w₁.im
      · exact lemNotInConvIfIntersects_normalized hc_pos hc_eq hwim hw1_norm hw2_norm
          (hw_diff ▸ hSep) (hw_diff ▸ hLt) hw_inter
      · have hcim : 0 ≤ (conj w₁).im := by simp [Complex.conj_im]; linarith only [hwim]
        have hcc_eq : (conj w₁ + conj w₂) / 2 = (c : ℂ) := by
          rw [show (conj w₁ + conj w₂) / 2 = conj ((w₁ + w₂) / 2) by
            simp [map_add, map_div₀, map_ofNat], hc_eq, Complex.conj_ofReal]
        have hc_diff : ‖conj w₁ - conj w₂‖ = ‖w₁ - w₂‖ := by rw [← map_sub, Complex.norm_conj]
        have hcdiam_img : conj '' diamDisc w₁ w₂ = diamDisc (conj w₁) (conj w₂) := by
          ext u; simp only [Set.mem_image, mem_diamDisc]; constructor
          · rintro ⟨v, hv, rfl⟩
            rwa [show conj v - (conj w₁ + conj w₂) / 2 = conj (v - (w₁ + w₂) / 2) by
              simp [map_sub, map_div₀, map_add, map_ofNat], Complex.norm_conj, hc_diff]
          · intro hu; refine ⟨conj u, ?_, Complex.conj_conj u⟩
            rwa [show conj u - (w₁ + w₂) / 2 = conj (u - (conj w₁ + conj w₂) / 2) by
              simp [map_sub, map_div₀, map_add, map_ofNat], Complex.norm_conj, ← hc_diff]
        have hcball_img : ∀ R : ℝ, conj '' Metric.closedBall (0 : ℂ) R =
            Metric.closedBall (0 : ℂ) R := closedBall_zero_image_eq conj conj Complex.conj_conj
          Complex.norm_conj Complex.norm_conj
        have hcw_inter :
            (diamDisc (conj w₁) (conj w₂) ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
          rcases hw_inter with ⟨u, hu1, hu2⟩
          exact ⟨conj u, hcdiam_img ▸ Set.mem_image_of_mem _ hu1,
            hcball_img 1 ▸ Set.mem_image_of_mem _ hu2⟩
        exact cover_pullback conj (fun x y p q ↦ by
            simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal])
          Complex.norm_conj (fun x y ↦ by rw [← map_sub, Complex.norm_conj])
          hcdiam_img hcball_img (lemNotInConvIfIntersects_normalized hc_pos hcc_eq hcim
            (by simpa [Complex.norm_conj] using hw1_norm)
            (by simpa [Complex.norm_conj] using hw2_norm)
            (hc_diff ▸ hw_diff ▸ hSep) (hc_diff ▸ hw_diff ▸ hLt) hcw_inter)
    exact cover_pullback (fun u ↦ u / (a₀ : ℂ))
      (fun x y p q ↦ by simp only [Complex.real_smul]; ring)
      (fun x ↦ by rw [norm_div, Circle.norm_coe, div_one])
      (fun x y ↦ by rw [← sub_div, norm_div, Circle.norm_coe, div_one])
      hdiam_img hball_img hw_cover

/-- Witness showing that the intermediate inequality `c ≥ 3 - r ^ 2` stated at line 877 of
`Kukumber_4.tex` fails at `(c, r) = (8 / 5, 1) ∈ P`. -/
theorem lemNotInConvIfIntersects_line877_witness :
    let c : ℝ := 8 / 5; let r : ℝ := 1
    1 ≤ r ∧ r < √2 ∧ 0 < c ∧ c ≤ r + 1 ∧ 2 < c ^ 2 - (√3 - r) ^ 2 ∧ c < 3 - r ^ 2 := by
  intro c r
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num [r], by nlinarith only [hsq2, Real.sqrt_nonneg 2], by norm_num [c],
    by norm_num [c, r], ?_, by norm_num [c, r]⟩
  have hlt : 43 / 25 < √3 := by nlinarith only [hsq3, Real.sqrt_nonneg 3]
  dsimp [c, r]; nlinarith only [hlt, hsq3]

/-- Witness showing that the intermediate inequality `(√3 - r) / c ≥ (3 + c ^ 2 - r ^ 2) /
(2 * √3 * c)` stated at line 912 of `Kukumber_4.tex` fails at `(c, r) = (2, 1) ∈ P`. -/
theorem lemNotInConvIfIntersects_line912_witness :
    let c : ℝ := 2; let r : ℝ := 1
    1 ≤ r ∧ r < √2 ∧ 0 < c ∧ c ≤ r + 1 ∧
      2 < c ^ 2 - (√3 - r) ^ 2 ∧ (√3 - r) / c < (3 + c ^ 2 - r ^ 2) / (2 * √3 * c) := by
  intro c r
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num [r], by nlinarith only [hsq2, Real.sqrt_nonneg 2], by norm_num [c],
    by norm_num [c, r], ?_, ?_⟩
  · dsimp [c, r]
    nlinarith only [show 1 < √3 by nlinarith only [hsq3, Real.sqrt_nonneg 3], hsq3]
  · dsimp [c, r]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hsq3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end

end Papers.arxiv_2604_00351

end
