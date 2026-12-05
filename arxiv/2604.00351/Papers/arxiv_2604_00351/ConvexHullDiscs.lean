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

/-!
# Convex Hulls of Closed Discs and Convex Covering Principle

Formalizes the convex hull description of two closed Euclidean discs (`lemConvexHullDescription`),
its compiling counterexample and conjugated repair, the biggest-point exclusion lemma
(`lemBiggestDoesNotBelongToConvexHull`), and the convex covering principle (`lemConvexCovering`).

## Main declarations

- `Papers.arxiv_2604_00351.lemConvexHullDescription_i`
- `Papers.arxiv_2604_00351.erratum1_lemConvexHullDescription_counterexample`
- `Papers.arxiv_2604_00351.lemConvexHullDescription_ii`
- `Papers.arxiv_2604_00351.lemConvexHullDescription_ii_of_im_eq_zero`
- `Papers.arxiv_2604_00351.lemBiggestDoesNotBelongToConvexHull`
- `Papers.arxiv_2604_00351.lemConvexCovering`
- `Papers.arxiv_2604_00351.lemConvexCovering_complex`

## Source correspondence

Formalizes Section 4 Lemma 4.3, Lemma 4.4, and Section 5 Lemma 5.5 of
`Kukumber_4.tex` (`arXiv:2604.00351`):
- `\label{lemConvexHullDescription}` (lines 376–401): `lemConvexHullDescription_i`,
  `lemConvexHullDescription_ii`, `lemConvexHullDescription_ii_of_im_eq_zero`.
- `\label{lemBiggestDoesNotBelongToConvexHull}` (lines 406–419):
  `lemBiggestDoesNotBelongToConvexHull`.
- `\label{lemConvexCovering}` (lines 766–771): `lemConvexCovering`, `lemConvexCovering_complex`.

## Formalization Notes

In Lemma 4.3 (`\label{lemConvexHullDescription}`, part `(ii)`, lines 381 and 394–396), the
derivative of `t ↦ ‖z - c(t)‖ ^ 2 - r(t) ^ 2` omits complex conjugation on `a` (or `c₁ - c₂`),
stating `(a * (c₁ - c₂)).re = r₂ - r₁`. Witnessed by
`erratum1_lemConvexHullDescription_counterexample` and repaired in `lemConvexHullDescription_ii`
with `(conj a * (c₁ - c₂)).re = r₂ - r₁` (while `lemConvexHullDescription_ii_of_im_eq_zero` recovers
the unconjugated formula whenever `(c₁ - c₂).im = 0`).
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem convex_comb_pos {t r₁ r₂ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : 0 < t * r₁ + (1 - t) * r₂ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · have h1 : 0 < t * r₁ := mul_pos ht0 hr₁
    have h2 : 0 ≤ (1 - t) * r₂ := mul_nonneg (sub_nonneg.mpr ht.2) hr₂.le
    linarith

/-! ### Convex Hull of Two Closed Discs -/

/-- Part `(i)` of Lemma 4.3: the convex hull of two closed Euclidean discs of positive radii in `ℂ`
is the union of the linearly interpolated closed discs `closedBall (t • c₁ + (1 - t) • c₂)
(t * r₁ + (1 - t) * r₂)` for `t ∈ [0, 1]`. -/
theorem lemConvexHullDescription_i {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂) =
      ⋃ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.closedBall (t • c₁ + (1 - t) • c₂) (t * r₁ + (1 - t) * r₂) := by
  let c : ℝ → ℂ := fun t ↦ t • c₁ + (1 - t) • c₂
  let r : ℝ → ℝ := fun t ↦ t * r₁ + (1 - t) * r₂
  let S : Set ℂ := ⋃ t ∈ Set.Icc (0 : ℝ) 1, Metric.closedBall (c t) (r t)
  have hS_conv : Convex ℝ S := by
    rintro x hx y hy a b ha hb hab
    simp only [S, Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop]
      at hx hy ⊢
    rcases hx with ⟨t₁, ht₁, hx⟩
    rcases hy with ⟨t₂, ht₂, hy⟩
    let t := a * t₁ + b * t₂
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
    have ht1 : t ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have h1mt : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by
      dsimp [t]; linear_combination -hab
    have hc_eq : c t = a • c t₁ + b • c t₂ := by
      dsimp [c]
      rw [h1mt]
      dsimp [t]
      push_cast
      ring
    have hsub : (a • x + b • y) - c t = a • (x - c t₁) + b • (y - c t₂) := by
      rw [hc_eq, smul_sub, smul_sub]; abel
    have hr_eq : r t = a * r t₁ + b * r t₂ := by
      dsimp [r, t]; rw [h1mt]; ring
    calc ‖(a • x + b • y) - c t‖
        = ‖a • (x - c t₁) + b • (y - c t₂)‖ := by rw [hsub]
      _ ≤ ‖a • (x - c t₁)‖ + ‖b • (y - c t₂)‖ := norm_add_le _ _
      _ = a * ‖x - c t₁‖ + b * ‖y - c t₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r t₁ + b * r t₂ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = r t := hr_eq.symm
  refine Set.Subset.antisymm (convexHull_min ?_ hS_conv) ?_
  · rintro z (hz | hz)
    · refine Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simpa [c, r] using hz
    · refine Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa [c, r] using hz
  · intro z hz
    simp only [Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop] at hz
    rcases hz with ⟨t, ht, hz⟩
    have hrt : 0 < r t := convex_comb_pos ht hr₁ hr₂
    let w : ℂ := (r t)⁻¹ • (z - c t)
    have hw : ‖w‖ ≤ 1 := by
      rw [show w = (r t)⁻¹ • (z - c t) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hrt.le), inv_mul_le_one₀ hrt]
      exact hz
    let c_comb : ℂ := t • (c₁ + r₁ • w) + (1 - t) • (c₂ + r₂ • w)
    have hz1 : c₁ + r₁ • w ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁.le]
      exact mul_le_of_le_one_right hr₁.le hw
    have hz2 : c₂ + r₂ • w ∈ Metric.closedBall c₂ r₂ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₂.le]
      exact mul_le_of_le_one_right hr₂.le hw
    have hz_comb : c_comb = z := by
      have hlin : c_comb = c t + r t • w := by
        dsimp [c_comb, c, r]
        push_cast
        ring
      rw [hlin]
      dsimp [w]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrt.ne', Complex.ofReal_one, one_mul,
        add_sub_cancel]
    rw [← hz_comb]
    exact (convex_convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂))
      (subset_convexHull ℝ _ (Or.inl hz1)) (subset_convexHull ℝ _ (Or.inr hz2))
      ht.1 (sub_nonneg.mpr ht.2) (by ring)

private theorem isClosed_convexHull_two_balls (c₁ c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    IsClosed (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) := by
  let Φ : ℝ × ℂ → ℂ := fun p ↦ (p.1 • c₁ + (1 - p.1) • c₂) + (p.1 * r₁ + (1 - p.1) * r₂) • p.2
  have himg : convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂) =
      Φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
    rw [lemConvexHullDescription_i hr₁ hr₂]
    ext z
    simp only [Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop,
      Set.mem_image, Set.mem_prod, sub_zero, Prod.exists, Φ]
    constructor
    · rintro ⟨t, ht, hz⟩
      have hrt : 0 < t * r₁ + (1 - t) * r₂ := convex_comb_pos ht hr₁ hr₂
      refine ⟨t, (t * r₁ + (1 - t) * r₂)⁻¹ • (z - (t • c₁ + (1 - t) • c₂)), ⟨ht, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt.le), inv_mul_le_one₀ hrt]
        exact hz
      · rw [smul_smul, mul_inv_cancel₀ hrt.ne', one_smul, add_sub_cancel]
    · rintro ⟨t, w, ⟨ht, hw⟩, rfl⟩
      have hrt : 0 ≤ t * r₁ + (1 - t) * r₂ := (convex_comb_pos ht hr₁ hr₂).le
      refine ⟨t, ht, ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrt]
      exact mul_le_of_le_one_right hrt hw
  rw [himg]
  exact ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).image (by fun_prop)).isClosed

/-- Counterexample to the literal unconjugated boundary equation in Lemma 4.3 `(ii)`:
for `c₁ = 0`, `r₁ = 1`, `c₂ = 3 * I`, `r₂ = 2`, the frontier point `z = √2 + I` lies outside
both discs, yet no `t ∈ (0, 1)` and unit `a` satisfy `(a * (c₁ - c₂)).re = r₂ - r₁` with
`z = (t • c₁ + (1 - t) • c₂) + (t * r₁ + (1 - t) * r₂) • a`. -/
theorem erratum1_lemConvexHullDescription_counterexample :
    let c₁ : ℂ := 0
    let r₁ : ℝ := 1
    let c₂ : ℂ := 3 * Complex.I
    let r₂ : ℝ := 2
    let z : ℂ := √2 + Complex.I
    0 < r₁ ∧ 0 < r₂ ∧
      z ∈ frontier (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) ∧
      z ∉ Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂ ∧
      ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a : ℂ, ‖a‖ = 1 ∧
        (a * (c₁ - c₂)).re = r₂ - r₁ ∧
        z = (t • c₁ + (1 - t) • c₂) + (t * r₁ + (1 - t) * r₂) • a := by
  intro c₁ r₁ c₂ r₂ z
  have hr₁ : (0 : ℝ) < r₁ := by dsimp [r₁]; norm_num
  have hr₂ : (0 : ℝ) < r₂ := by dsimp [r₂]; norm_num
  have hK_closed := isClosed_convexHull_two_balls c₁ c₂ hr₁ hr₂
  have hz_mem : z ∈ convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂) := by
    rw [lemConvexHullDescription_i hr₁ hr₂]
    refine Set.mem_iUnion₂.mpr ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    have hnorm : ‖z - ((1 / 2 : ℝ) • c₁ + (1 - 1 / 2 : ℝ) • c₂)‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [complex_norm_sq_eq]
      simp [z, c₁, c₂, Complex.real_smul]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hnorm]; norm_num [r₁, r₂]
  have hz_not_int :
      z ∉ interior (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) := by
    intro hz_int
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    let w : ℂ := z + ((ε / 2 : ℝ) : ℂ)
    have hw_mem : w ∈ convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show w - z = ((ε / 2 : ℝ) : ℂ) by simp [w],
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    rw [lemConvexHullDescription_i hr₁ hr₂] at hw_mem
    simp only [Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop]
      at hw_mem
    rcases hw_mem with ⟨t, ht, hwt⟩
    have hsq := (sq_le_sq₀ (norm_nonneg _) (convex_comb_pos ht hr₁ hr₂).le).mpr hwt
    rw [complex_norm_sq_eq] at hsq
    have hre : (w - (t • c₁ + (1 - t) • c₂)).re = √2 + ε / 2 := by
      simp [w, z, c₁, c₂, Complex.real_smul]
    have him : (w - (t • c₁ + (1 - t) • c₂)).im = 3 * t - 2 := by
      simp [w, z, c₁, c₂, Complex.real_smul]; ring
    rw [hre, him] at hsq
    have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff : (√2 + ε / 2) ^ 2 + (3 * t - 2) ^ 2 - (t * r₁ + (1 - t) * r₂) ^ 2 =
        √2 * ε + (ε / 2) ^ 2 + 2 * (2 * t - 1) ^ 2 := by
      dsimp [r₁, r₂]; nlinarith [hsq2]
    have hpos : 0 < √2 * ε + (ε / 2) ^ 2 + 2 * (2 * t - 1) ^ 2 := by positivity
    linarith
  have hz_frontier :
      z ∈ frontier (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) := by
    rw [hK_closed.frontier_eq]
    exact ⟨hz_mem, hz_not_int⟩
  have hz_not_union : z ∉ Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂ := by
    rintro (hz1 | hz2)
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz1
      have hsq := (sq_le_sq₀ (norm_nonneg _) hr₁.le).mpr hz1
      rw [complex_norm_sq_eq] at hsq
      simp only [z, c₁, r₁, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, one_pow] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz2
      have hsq := (sq_le_sq₀ (norm_nonneg _) hr₂.le).mpr hz2
      rw [complex_norm_sq_eq] at hsq
      simp only [z, c₂, r₂, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
        add_zero, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add,
        Complex.mul_im, mul_one] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hno : ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a : ℂ, ‖a‖ = 1 ∧
      (a * (c₁ - c₂)).re = r₂ - r₁ ∧
      z = (t • c₁ + (1 - t) • c₂) + (t * r₁ + (1 - t) * r₂) • a := by
    rintro ⟨t, ht, a, ha_norm, ha_re, hza⟩
    have hrt : 0 < t * r₁ + (1 - t) * r₂ := convex_comb_pos ⟨ht.1.le, ht.2.le⟩ hr₁ hr₂
    have hsub : z - (t • c₁ + (1 - t) • c₂) = (t * r₁ + (1 - t) * r₂) • a := by
      rw [hza, add_sub_cancel_left]
    have hns : ‖z - (t • c₁ + (1 - t) • c₂)‖ ^ 2 = (t * r₁ + (1 - t) * r₂) ^ 2 := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hrt.le, ha_norm, mul_one]
    rw [complex_norm_sq_eq] at hns
    have hre_sub : (z - (t • c₁ + (1 - t) • c₂)).re = √2 := by
      simp [z, c₁, c₂, Complex.real_smul]
    have him_sub : (z - (t • c₁ + (1 - t) • c₂)).im = 3 * t - 2 := by
      simp [z, c₁, c₂, Complex.real_smul]; ring
    rw [hre_sub, him_sub] at hns
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have ht_eq : t = 1 / 2 := by
      have hquad : 2 * (2 * t - 1) ^ 2 = 0 := by
        dsimp [r₁, r₂] at hns; nlinarith [hsq2]
      nlinarith
    subst ht_eq
    have him_eq : (1 / 2 * r₁ + (1 - 1 / 2) * r₂) * a.im = -1 / 2 := by
      have h := congrArg Complex.im hsub
      simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
      simp only [z, c₁, c₂, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add,
        Complex.zero_im, mul_zero, Complex.mul_im, Complex.re_ofNat, mul_one,
        Complex.im_ofNat] at h
      linarith
    have him_a : a.im = -1 / 3 := by
      dsimp [r₁, r₂] at him_eq; linarith
    have hre_calc : (a * (c₁ - c₂)).re = 3 * a.im := by
      simp [c₁, c₂, Complex.mul_re]; ring
    rw [hre_calc, him_a] at ha_re
    dsimp [r₁, r₂] at ha_re
    norm_num at ha_re
  exact ⟨hr₁, hr₂, hz_frontier, hz_not_union, hno⟩

/-- Repaired Part `(ii)` of Lemma 4.3: every frontier point of `convexHull ℝ (closedBall c₁ r₁ ∪
closedBall c₂ r₂)` not in either disc has the form `(t • c₁ + (1 - t) • c₂) + (t * r₁ + (1 - t)
* r₂) • a` with `t ∈ (0, 1)`, `‖a‖ = 1`, and `(conj a * (c₁ - c₂)).re = r₂ - r₁`. -/
theorem lemConvexHullDescription_ii {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    frontier (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) ⊆
      Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂ ∪
        {z : ℂ | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a : ℂ, ‖a‖ = 1 ∧
          (conj a * (c₁ - c₂)).re = r₂ - r₁ ∧
          z = (t • c₁ + (1 - t) • c₂) + (t * r₁ + (1 - t) * r₂) • a} := by
  let K := convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)
  let c : ℝ → ℂ := fun t ↦ t • c₁ + (1 - t) • c₂
  let r : ℝ → ℝ := fun t ↦ t * r₁ + (1 - t) * r₂
  have hK_closed : IsClosed K := isClosed_convexHull_two_balls c₁ c₂ hr₁ hr₂
  intro z hz
  rw [hK_closed.frontier_eq] at hz
  rcases hz with ⟨hzK, hz_not_int⟩
  by_cases hz_union : z ∈ Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂
  · exact Or.inl hz_union
  · refine Or.inr ?_
    dsimp [K] at hzK
    rw [lemConvexHullDescription_i hr₁ hr₂] at hzK
    simp only [Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop]
      at hzK
    rcases hzK with ⟨t₀, ht₀, hz₀⟩
    have ht₀_ne0 : t₀ ≠ 0 := by
      rintro rfl; apply hz_union; right; rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [c, r] using hz₀
    have ht₀_ne1 : t₀ ≠ 1 := by
      rintro rfl; apply hz_union; left; rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [c, r] using hz₀
    have ht₀_ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht₀.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀.2 ht₀_ne1⟩
    have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t ≤ ‖z - c t‖ := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hsub : Metric.ball (c t) (r t) ⊆ K := by
        intro w hw
        have hw' : w ∈ Metric.closedBall (c t) (r t) := Metric.ball_subset_closedBall hw
        dsimp [K]
        rw [lemConvexHullDescription_i hr₁ hr₂]
        exact Set.mem_iUnion₂.mpr ⟨t, ht, hw'⟩
      have hz_ball : z ∈ Metric.ball (c t) (r t) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hlt
      exact hz_not_int (interior_maximal hsub Metric.isOpen_ball hz_ball)
    have hrt₀ : 0 < r t₀ := convex_comb_pos ht₀ hr₁ hr₂
    have heq₀ : ‖z - c t₀‖ = r t₀ := le_antisymm hz₀ (hge t₀ ht₀)
    let a : ℂ := (r t₀)⁻¹ • (z - c t₀)
    have ha_norm : ‖a‖ = 1 := by
      rw [show a = (r t₀)⁻¹ • (z - c t₀) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hrt₀.le), heq₀, inv_mul_cancel₀ hrt₀.ne']
    have hza : z = c t₀ + r t₀ • a := by
      dsimp [a]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrt₀.ne', Complex.ofReal_one,
        one_mul, add_sub_cancel]
    have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by
      have h1 : ‖a‖ ^ 2 = 1 := by rw [ha_norm, one_pow]
      rwa [complex_norm_sq_eq] at h1
    let d : ℝ := (conj a * (c₁ - c₂)).re + (r₁ - r₂)
    let C₂ : ℝ := ‖c₁ - c₂‖ ^ 2 - (r₁ - r₂) ^ 2
    have hquad : ∀ u : ℝ, t₀ + u ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ -2 * r t₀ * d * u + C₂ * u ^ 2 := by
      intro u hu
      have hle := hge (t₀ + u) hu
      have hr_pos_u : 0 ≤ r (t₀ + u) := (convex_comb_pos hu hr₁ hr₂).le
      have hsq := (sq_le_sq₀ hr_pos_u (norm_nonneg _)).mpr hle
      have hcs : z - c (t₀ + u) = r t₀ • a - u • (c₁ - c₂) := by
        rw [hza]
        dsimp [c]
        push_cast
        ring
      have hrs : r (t₀ + u) = r t₀ + u * (r₁ - r₂) := by dsimp [r]; ring
      rw [hcs, hrs, complex_norm_sq_eq] at hsq
      have hre_d : (conj a * (c₁ - c₂)).re =
          a.re * (c₁.re - c₂.re) + a.im * (c₁.im - c₂.im) := by
        simp [Complex.mul_re]
      have hC₂_eq : C₂ = (c₁.re - c₂.re) ^ 2 + (c₁.im - c₂.im) ^ 2 - (r₁ - r₂) ^ 2 := by
        dsimp [C₂]; rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
      have hsub_id : (r t₀ • a - u • (c₁ - c₂)).re ^ 2 + (r t₀ • a - u • (c₁ - c₂)).im ^ 2 -
          (r t₀ + u * (r₁ - r₂)) ^ 2 = -2 * r t₀ * d * u + C₂ * u ^ 2 := by
        simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im]
        rw [hC₂_eq]; dsimp [d]; rw [hre_d]
        linear_combination r t₀ ^ 2 * ha_sq
      linarith
    have hd_zero : d = 0 := by
      by_contra hd
      have hd_abs : 0 < |d| := abs_pos.mpr hd
      let δ : ℝ := min t₀ (1 - t₀)
      have hδ : 0 < δ := lt_min ht₀_ioo.1 (sub_pos.mpr ht₀_ioo.2)
      let ε : ℝ := min (δ / 2) (r t₀ * |d| / (|C₂| + 1))
      have hε : 0 < ε := lt_min (half_pos hδ) (div_pos (mul_pos hrt₀ hd_abs) (by positivity))
      let u : ℝ := if 0 < d then ε else -ε
      have hu_abs : |u| = ε := by
        dsimp [u]; split_ifs <;> simp [abs_of_pos hε]
      have hu_mem : t₀ + u ∈ Set.Icc (0 : ℝ) 1 := by
        have hlt : |u| < δ := hu_abs.symm ▸ lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        have h1 : -δ < u := (abs_lt.mp hlt).1
        have h2 : u < δ := (abs_lt.mp hlt).2
        have hδ1 : δ ≤ t₀ := min_le_left _ _
        have hδ2 : δ ≤ 1 - t₀ := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have hdu : d * u = |d| * ε := by
        dsimp [u]; split_ifs with h
        · rw [abs_of_pos h]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hd)]; ring
      have hu2 : u ^ 2 = ε ^ 2 := by
        dsimp [u]; split_ifs <;> ring
      have hC₂_bound : C₂ * ε < 2 * r t₀ * |d| := by
        have h1 : C₂ ≤ |C₂| := le_abs_self C₂
        have h2 : ε ≤ r t₀ * |d| / (|C₂| + 1) := min_le_right _ _
        have h3 : ε * (|C₂| + 1) ≤ r t₀ * |d| := (le_div_iff₀ (by positivity)).mp h2
        have h4 : |C₂| * ε < (|C₂| + 1) * ε := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hε.le, mul_pos hrt₀ hd_abs]
      have hneg : -2 * r t₀ * d * u + C₂ * u ^ 2 < 0 := by
        rw [show -2 * r t₀ * d * u + C₂ * u ^ 2 = ε * (C₂ * ε - 2 * r t₀ * |d|) by
          rw [mul_assoc (-2 * r t₀) d u, hdu, hu2]; ring]
        exact mul_neg_of_pos_of_neg hε (sub_neg.mpr hC₂_bound)
      linarith [hquad u hu_mem]
    refine ⟨t₀, ht₀_ioo, a, ha_norm, ?_, hza⟩
    dsimp [d] at hd_zero
    linarith

/-- When `(c₁ - c₂).im = 0`, the unconjugated formula `(a * (c₁ - c₂)).re = r₂ - r₁` holds on
the non-disc frontier of `convexHull ℝ (closedBall c₁ r₁ ∪ closedBall c₂ r₂)`. -/
theorem lemConvexHullDescription_ii_of_im_eq_zero {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (him : (c₁ - c₂).im = 0) :
    frontier (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) ⊆
      Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂ ∪
        {z : ℂ | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a : ℂ, ‖a‖ = 1 ∧
          (a * (c₁ - c₂)).re = r₂ - r₁ ∧
          z = (t • c₁ + (1 - t) • c₂) + (t * r₁ + (1 - t) * r₂) • a} := by
  intro z hz
  rcases lemConvexHullDescription_ii hr₁ hr₂ hz with hz_in | ⟨t, ht, a, ha, hre, hza⟩
  · exact Or.inl hz_in
  · refine Or.inr ⟨t, ht, a, ha, ?_, hza⟩
    rwa [show (a * (c₁ - c₂)).re = (conj a * (c₁ - c₂)).re by
      simp [Complex.mul_re, him]]

/-- Lemma 4.4: if `2 ≤ dist z₁ z₂`, `max ‖z₁‖ ‖z₂‖ ≤ ‖z₃‖`, and `z₃ ∉ diamDisc z₁ z₂`, then
`z₃ ∉ convexHull ℝ (diamDisc z₁ z₂ ∪ closedBall 0 1)`. -/
theorem lemBiggestDoesNotBelongToConvexHull {z₁ z₂ z₃ : ℂ} (hSep : 2 ≤ dist z₁ z₂)
    (hMax : max ‖z₁‖ ‖z₂‖ ≤ ‖z₃‖) (hNot : z₃ ∉ diamDisc z₁ z₂) :
    z₃ ∉ convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall 0 1) := by
  let c : ℂ := (z₁ + z₂) / 2
  let d : ℂ := (z₁ - z₂) / 2
  let r : ℝ := ‖z₁ - z₂‖ / 2
  have hr : 1 ≤ r := by
    have hd : 2 ≤ ‖z₁ - z₂‖ := by rwa [← dist_eq_norm]
    dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_eq : r = ‖d‖ := by
    dsimp [r, d]; rw [norm_div, Complex.norm_ofNat]
  have hsub : convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall 0 1) ⊆
      convexHull ℝ (Metric.closedBall c r ∪ Metric.closedBall 0 r) := by
    apply convexHull_mono
    rw [diamDisc_def]
    exact Set.union_subset_union_right _ (Metric.closedBall_subset_closedBall hr)
  intro hz_mem
  have hz_mem' := hsub hz_mem
  rw [lemConvexHullDescription_i hr_pos hr_pos] at hz_mem'
  simp only [Set.mem_iUnion, Set.mem_Icc, Metric.mem_closedBall, dist_eq_norm, exists_prop]
    at hz_mem'
  rcases hz_mem' with ⟨t, ht, hzt⟩
  have htr : t * r + (1 - t) * r = r := by ring
  have htc : t • c + (1 - t) • (0 : ℂ) = t • c := by simp
  rw [htr, htc] at hzt
  by_cases hc : c = 0
  · apply hNot
    rw [mem_diamDisc]
    simpa [c, r, hc] using hzt
  · have hpar : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * r ^ 2 := by
      have hz1 : z₁ = c + d := by dsimp [c, d]; ring
      have hz2 : z₂ = c - d := by dsimp [c, d]; ring
      rw [hz1, hz2, hr_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq,
        complex_norm_sq_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have hz3_sq : ‖c‖ ^ 2 + r ^ 2 ≤ ‖z₃‖ ^ 2 := by
      have h1 : ‖z₁‖ ^ 2 ≤ ‖z₃‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((le_max_left _ _).trans hMax)
      have h2 : ‖z₂‖ ^ 2 ≤ ‖z₃‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((le_max_right _ _).trans hMax)
      linarith
    have hzt_sq := (sq_le_sq₀ (norm_nonneg _) hr_pos.le).mpr hzt
    let p : ℝ := z₃.re * c.re + z₃.im * c.im
    have hexp_t : ‖z₃ - t • c‖ ^ 2 = ‖z₃‖ ^ 2 - 2 * t * p + t ^ 2 * ‖c‖ ^ 2 := by
      rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im]
      dsimp [p]; ring
    have hexp_1 : ‖z₃ - c‖ ^ 2 = ‖z₃‖ ^ 2 - 2 * p + ‖c‖ ^ 2 := by
      rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im]
      dsimp [p]; ring
    have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    have htp : (1 + t ^ 2) * ‖c‖ ^ 2 ≤ 2 * t * p := by linarith
    have ht_pos : 0 < t := by
      by_contra hle
      have ht0 : t = 0 := le_antisymm (not_lt.mp hle) ht.1
      rw [ht0] at htp; linarith
    have h1tp : (1 + t) * ‖c‖ ^ 2 ≤ 2 * p := by
      have hle : t * ((1 + t) * ‖c‖ ^ 2) ≤ (1 + t ^ 2) * ‖c‖ ^ 2 := by
        nlinarith [ht.2, hc_pos]
      have hmul : t * ((1 + t) * ‖c‖ ^ 2) ≤ t * (2 * p) := by linarith
      exact le_of_mul_le_mul_left hmul ht_pos
    have hzc_sq : ‖z₃ - c‖ ^ 2 ≤ r ^ 2 := by
      have hdiff : ‖z₃ - c‖ ^ 2 - ‖z₃ - t • c‖ ^ 2 =
          (1 - t) * ((1 + t) * ‖c‖ ^ 2 - 2 * p) := by
        rw [hexp_1, hexp_t]; ring
      have hnonpos : (1 - t) * ((1 + t) * ‖c‖ ^ 2 - 2 * p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (sub_nonpos.mpr h1tp)
      linarith
    apply hNot
    rw [mem_diamDisc]
    exact (sq_le_sq₀ (norm_nonneg _) hr_pos.le).mp (by simpa [c, r] using hzc_sq)

/-! ### Convex Covering Principle -/

private theorem exists_frontier_on_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (a v : E) {t₁ T : ℝ} (ht₁ : t₁ < T)
    (hmem : a + t₁ • v ∈ K) (hnot : a + T • v ∉ K) :
    ∃ t₀ ∈ Set.Ico t₁ T, a + t₀ • v ∈ frontier K := by
  let γ : ℝ → E := fun t ↦ a + t • v
  let S : Set ℝ := {t ∈ Set.Icc t₁ T | γ t ∈ K}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht₁.le⟩, hmem⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hS_closed : IsClosed S := isClosed_Icc.inter (hK.isClosed.preimage hγ_cont)
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ne : t₀ ≠ T := by
    intro heq
    apply hnot
    simpa [γ, ← heq] using ht₀_mem.2
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne
  refine ⟨t₀, ⟨ht₀_mem.1.1, ht₀_lt⟩, ?_⟩
  rw [hK.isClosed.frontier_eq]
  refine ⟨ht₀_mem.2, ?_⟩
  intro hint
  have hnhds : K ∈ nhds (γ t₀) := mem_interior_iff_mem_nhds.mp hint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hev : ∀ᶠ t : ℝ in nhds t₀, γ t ∈ K :=
    hγ_cont.continuousAt.tendsto.eventually hnhds
  obtain ⟨ε, hε, hIoo⟩ := Metric.mem_nhds_iff.mp hev
  let t : ℝ := t₀ + min (ε / 2) ((T - t₀) / 2)
  have ht_gt : t₀ < t := by
    have : 0 < min (ε / 2) ((T - t₀) / 2) := lt_min (half_pos hε) (half_pos (sub_pos.mpr ht₀_lt))
    linarith
  have ht_le : t ≤ T := by
    have : min (ε / 2) ((T - t₀) / 2) ≤ (T - t₀) / 2 := min_le_right _ _
    linarith
  have ht_mem_ball : t ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
    have : min (ε / 2) ((T - t₀) / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  have ht_in_S : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht_gt.le, ht_le⟩, hIoo ht_mem_ball⟩
  exact absurd (le_csSup hS_bdd ht_in_S) (not_le.mpr ht_gt)

private theorem convexCovering_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {ι : Type*} {K : Set E} (hK : IsCompact K) {C : ι → Set E}
    (hConv : ∀ α, Convex ℝ (C α)) (hBdy : frontier K ⊆ ⋃ α, C α)
    (hInter : (⋂ α, C α).Nonempty) : K ⊆ ⋃ α, C α := by
  obtain ⟨a, ha⟩ := hInter
  rw [Set.mem_iInter] at ha
  intro z hz
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall a).mp hK.isBounded
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  by_cases hza : z = a
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let T : ℝ := (R' + 1) / ‖v‖
    have hT : 0 < T := div_pos (by linarith) hv_pos
    have hnot : a + T • v ∉ K := by
      intro hmem
      have hdist : dist (a + T • v) a ≤ R := Metric.mem_closedBall.mp (hR hmem)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT.le] at hdist
      have heq : T * ‖v‖ = R' + 1 := div_mul_cancel₀ _ hv_pos.ne'
      linarith [le_max_left R 0]
    obtain ⟨t₀, -, hfront⟩ := exists_frontier_on_ray hK a v hT (by simpa [hza] using hz) hnot
    obtain ⟨α, -⟩ := Set.mem_iUnion.mp (hBdy hfront)
    exact Set.mem_iUnion.mpr ⟨α, hza ▸ ha α⟩
  · let v : E := z - a
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hza
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let T : ℝ := max 2 ((R' + 1) / ‖v‖)
    have hT : 1 < T := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have h1 : a + (1 : ℝ) • v ∈ K := by simpa [v] using hz
    have hnot : a + T • v ∉ K := by
      intro hmem
      have hdist : dist (a + T • v) a ≤ R := Metric.mem_closedBall.mp (hR hmem)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith)] at hdist
      have hle : R' + 1 ≤ T * ‖v‖ := by
        calc R' + 1 = ((R' + 1) / ‖v‖) * ‖v‖ := (div_mul_cancel₀ _ hv_pos.ne').symm
          _ ≤ T * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le
      linarith [le_max_left R 0]
    obtain ⟨t₀, ht₀, hfront⟩ := exists_frontier_on_ray hK a v hT h1 hnot
    obtain ⟨α, hCα⟩ := Set.mem_iUnion.mp (hBdy hfront)
    have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
    let θ : ℝ := t₀⁻¹
    have hθ0 : 0 ≤ θ := inv_nonneg.mpr ht₀_pos.le
    have h1mθ0 : 0 ≤ 1 - θ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht₀.1)
    have hcomb : (1 - θ) • a + θ • (a + t₀ • v) = z := by
      calc (1 - θ) • a + θ • (a + t₀ • v)
          = (1 - θ + θ) • a + (θ * t₀) • v := by
            rw [smul_add, add_smul, smul_smul]; abel
        _ = a + (1 : ℝ) • v := by
            rw [sub_add_cancel, one_smul, inv_mul_cancel₀ ht₀_pos.ne']
        _ = z := by simp [v]
    exact Set.mem_iUnion.mpr ⟨α, hcomb ▸ hConv α (ha α) hCα h1mθ0 hθ0 (by ring)⟩

/-- Lemma 5.5: if a compact subset `K` of `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) has its frontier
covered by a family of convex sets `C α` with nonempty common intersection, then `K` itself is
covered by `⋃ α, C α`. -/
theorem lemConvexCovering {n : ℕ} [NeZero n] {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {C : ι → Set (EuclideanSpace ℝ (Fin n))} (hConv : ∀ α, Convex ℝ (C α))
    (hBdy : frontier K ⊆ ⋃ α, C α) (hInter : (⋂ α, C α).Nonempty) :
    K ⊆ ⋃ α, C α := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    refine ⟨⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0, fun h ↦ ?_⟩⟩
    have := congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f i₀) h
    simp at this
  exact convexCovering_of_nontrivial hK hConv hBdy hInter

/-- Specialization of Lemma 5.5 (`lemConvexCovering`) to `ℂ`. -/
theorem lemConvexCovering_complex {ι : Type*} {K : Set ℂ} (hK : IsCompact K)
    {C : ι → Set ℂ} (hConv : ∀ α, Convex ℝ (C α)) (hBdy : frontier K ⊆ ⋃ α, C α)
    (hInter : (⋂ α, C α).Nonempty) :
    K ⊆ ⋃ α, C α :=
  convexCovering_of_nontrivial hK hConv hBdy hInter

end

end Papers.arxiv_2604_00351

end
