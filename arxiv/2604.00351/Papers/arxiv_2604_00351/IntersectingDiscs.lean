module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Defs
import Papers.arxiv_2604_00351.DiameterDiscs
import Papers.arxiv_2604_00351.StripSplitting

/-!
# Intersecting Diameter Discs Outside `omegaSet`

Formalizes the geometric and trigonometric bounds for pairs of approximately collinear points
outside `omegaSet` whose diameter disc intersects the closed unit disc.

## Main declarations

- `Papers.arxiv_2604_00351.qAngle`, `Papers.arxiv_2604_00351.qAngle_def`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesBasic_i`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesBasic_ii`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesBasic_iii`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesBasic_iv`
- `Papers.arxiv_2604_00351.lemAnglesOfSmallAbsoluteValuesOutsideOmega`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesInvolved_i`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesInvolved_re_bound`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesInvolved_ii`
- `Papers.arxiv_2604_00351.lemPropertiesOfIntersectingCirclesInvolved_printed_f_witness`

## Source correspondence

Formalizes Section 5 Lemmas 5.1–5.3 of `Kukumber_4.tex`
(`arXiv:2604.00351`, lines 595–700):
- Lemma `\label{lemPropertiesOfIntersectingCirclesBasic}` (lines 596–633):
  `lemPropertiesOfIntersectingCirclesBasic_i` through `_iv`.
- Lemma `\label{lemAnglesOfSmallAbsoluteValuesOutsideOmega}` (lines 636–642):
  `qAngle` and `lemAnglesOfSmallAbsoluteValuesOutsideOmega`.
- Lemma `\label{lemPropertiesOfIntersectingCirclesInvolved}` (lines 646–699):
  `lemPropertiesOfIntersectingCirclesInvolved_i`, `_re_bound`, and `_ii`.

## Formalization Notes

In the proof of Lemma 5.3 (i) (`\label{lemPropertiesOfIntersectingCirclesInvolved}`, lines
659–671), the inequality `\cos(\alpha - \beta) \ge \cos(q(r) + q(\rho))` omits a minus sign
(the correct lower bound is `-\cos(q(r) + q(\rho))`), leading to a printed function `f(t)` in
line 669 whose value at `t = 10 - r^2` for `r = 2` is `16` rather than `4` (witnessed by
`lemPropertiesOfIntersectingCirclesInvolved_printed_f_witness`). The statement of Lemma 5.3 (i)
itself holds as printed.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

/-! ### Boundary Angle Definition -/

/-- Boundary angle `arccos ((r ^ 2 - 3) / (2 * r))` describing points of norm `r` outside
`omegaSet` in the upper half-plane. -/
def qAngle (r : ℝ) : ℝ := Real.arccos ((r ^ 2 - 3) / (2 * r))

theorem qAngle_def (r : ℝ) : qAngle r = Real.arccos ((r ^ 2 - 3) / (2 * r)) := (rfl)

/-! ### Elementary Complex and Symmetry Helpers -/

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem one_lt_norm_of_notMem_omegaSet {z : ℂ} (hz : z ∉ omegaSet) : 1 < ‖z‖ :=
  lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (by norm_num)) (sqrt_three_le_norm_of_notMem_omegaSet hz)

private theorem three_le_norm_sq_of_notMem_omegaSet {z : ℂ} (hz : z ∉ omegaSet) :
    3 ≤ ‖z‖ ^ 2 := by
  calc (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    _ ≤ ‖z‖ ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg 3) (norm_nonneg z)).mpr
        (sqrt_three_le_norm_of_notMem_omegaSet hz)

private theorem notMem_omegaSet_re_bounds {z : ℂ} (hz : z ∉ omegaSet) :
    2 * z.re ≤ ‖z‖ ^ 2 - 3 ∧ -(‖z‖ ^ 2 - 3) ≤ 2 * z.re := by
  rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hz
  have h41 : 4 ≤ ‖z - 1‖ ^ 2 := by nlinarith [hz.1]
  have h42 : 4 ≤ ‖z - (-1)‖ ^ 2 := by nlinarith [hz.2]
  have hid1 : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
    rw [complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp; ring
  have hid2 : ‖z - (-1)‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re + 1 := by
    rw [complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp; ring
  exact ⟨by linarith, by linarith⟩

private theorem notMem_omegaSet_conj {z : ℂ} (hz : z ∉ omegaSet) : conj z ∉ omegaSet := by
  intro hOm; apply hz; rw [mem_omegaSet] at hOm ⊢
  rcases hOm with h1 | hm1
  · left; have heq : conj z - 1 = conj (z - 1) := by simp
    rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at h1
  · right; have heq : conj z - (-1) = conj (z - (-1)) := by simp
    rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at hm1

private theorem notMem_omegaSet_neg_conj {z : ℂ} (hz : z ∉ omegaSet) : -conj z ∉ omegaSet := by
  intro hOm; apply hz; rw [mem_omegaSet] at hOm ⊢
  rcases hOm with h1 | hm1
  · right; have heq : -conj z - 1 = -conj (z - (-1)) := by simp; ring
    rwa [dist_eq_norm, heq, norm_neg, Complex.norm_conj, ← dist_eq_norm] at h1
  · left; have heq : -conj z - (-1) = -conj (z - 1) := by simp; ring
    rwa [dist_eq_norm, heq, norm_neg, Complex.norm_conj, ← dist_eq_norm] at hm1

private theorem approxCollinear_conj {p q : ℂ} (h : ApproxCollinear p q) :
    ApproxCollinear (conj p) (conj q) := by
  rw [approxCollinear_def] at h ⊢; obtain ⟨b, hp, hq⟩ := h; rw [mem_halfStrip] at hp hq
  have hb' : conj (b : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  let b' : Circle := ⟨conj (b : ℂ), hb'⟩
  have hdiv : ∀ w : ℂ, conj w / (b' : ℂ) = conj (w / (b : ℂ)) := fun w ↦ by
    change conj w / conj (b : ℂ) = conj (w / (b : ℂ)); rw [← map_div₀]
  exact ⟨b', by rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]; exact hp,
    by rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]; exact hq⟩

private theorem approxCollinear_neg_conj {p q : ℂ} (h : ApproxCollinear p q) :
    ApproxCollinear (-conj p) (-conj q) := by
  rw [approxCollinear_def] at h ⊢; obtain ⟨b, hp, hq⟩ := h; rw [mem_halfStrip] at hp hq
  have hb' : -conj (b : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  let b' : Circle := ⟨-conj (b : ℂ), hb'⟩
  have hdiv : ∀ w : ℂ, (-conj w) / (b' : ℂ) = conj (w / (b : ℂ)) := fun w ↦ by
    change (-conj w) / (-conj (b : ℂ)) = conj (w / (b : ℂ)); rw [neg_div_neg_eq, ← map_div₀]
  exact ⟨b', by rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]; exact hp,
    by rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]; exact hq⟩

private theorem diamDisc_conj_inter_nonempty {z₁ z₂ : ℂ}
    (h : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty) :
    (diamDisc (conj z₁) (conj z₂) ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
  obtain ⟨w, hwD, hwB⟩ := h; refine ⟨conj w, ?_, ?_⟩
  · rw [mem_diamDisc] at hwD ⊢
    have h1 : conj w - (conj z₁ + conj z₂) / 2 = conj (w - (z₁ + z₂) / 2) := by
      rw [map_sub, map_div₀, map_add, map_ofNat]
    have h2 : conj z₁ - conj z₂ = conj (z₁ - z₂) := by simp
    rwa [h1, h2, Complex.norm_conj, Complex.norm_conj]
  · simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hwB

/-! ### Real-Part Lower Bound on Diameter Discs and Lemma 5.1 -/

private theorem re_ge_of_mem_diamDisc_opp_im {u v w : ℂ} (hIm : u.im = -v.im)
    (hw : w ∈ diamDisc u v) :
    (u.re + v.re) / 2 - √(((v.re - u.re) / 2) ^ 2 + u.im ^ 2) ≤ w.re := by
  rw [mem_diamDisc] at hw
  have hrad_sq : (‖u - v‖ / 2) ^ 2 = ((v.re - u.re) / 2) ^ 2 + u.im ^ 2 := by
    have h4 : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (2 * u.im) ^ 2 := by
      rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, hIm]; ring
    linarith
  have hrad : ‖u - v‖ / 2 = √(((v.re - u.re) / 2) ^ 2 + u.im ^ 2) := by
    rw [← hrad_sq, Real.sqrt_sq (by positivity)]
  have hre : ((u + v) / 2 - w).re ≤ ‖u - v‖ / 2 := calc
    ((u + v) / 2 - w).re ≤ ‖(u + v) / 2 - w‖ := Complex.re_le_norm _
    _ = ‖w - (u + v) / 2‖ := norm_sub_rev _ _
    _ ≤ ‖u - v‖ / 2 := hw
  have hcre : ((u + v) / 2 - w).re = (u.re + v.re) / 2 - w.re := by
    simp [Complex.sub_re, Complex.add_re]
  linarith

private theorem intersecting_strip_params {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty) (hNorm : ‖z₁‖ ≤ ‖z₂‖) :
    ∃ b : Circle,
      let α := (z₁ / (b : ℂ)).re
      let β := (z₂ / (b : ℂ)).re
      let δ := (z₁ / (b : ℂ)).im
      let m := (β - α) / 2
      0 ≤ α ∧ α ≤ β ∧ 0 ≤ m ∧ δ ^ 2 ≤ 1 ∧ 3 ≤ α ^ 2 + δ ^ 2 ∧ √2 ≤ α ∧
      ‖z₁‖ ^ 2 = α ^ 2 + δ ^ 2 ∧ ‖z₁ - z₂‖ ^ 2 = 4 * (m ^ 2 + δ ^ 2) ∧
      2 * m * (α - 1) ≤ δ ^ 2 - (α - 1) ^ 2 := by
  obtain ⟨b, hw₁, hw₂, hIm⟩ := lemEqualImagPartsInStrip hApprox
    (one_lt_norm_of_notMem_omegaSet hz₁) (one_lt_norm_of_notMem_omegaSet hz₂)
  let w₁ : ℂ := z₁ / (b : ℂ); let w₂ : ℂ := z₂ / (b : ℂ)
  let α : ℝ := w₁.re; let β : ℝ := w₂.re; let δ : ℝ := w₁.im; let m : ℝ := (β - α) / 2
  have hα0 : 0 ≤ α := (mem_halfStrip.mp hw₁).1
  have hβ0 : 0 ≤ β := (mem_halfStrip.mp hw₂).1
  have hδsq : δ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (mem_halfStrip.mp hw₁).2
  have hnw₁ : ‖w₁‖ = ‖z₁‖ := by simp [w₁]
  have hnw₂ : ‖w₂‖ = ‖z₂‖ := by simp [w₂]
  have h2im : w₂.im = -δ := by dsimp [w₂, δ]; linarith [hIm]
  have h1sq : ‖z₁‖ ^ 2 = α ^ 2 + δ ^ 2 := by rw [← hnw₁, complex_norm_sq_eq]
  have h2sq : ‖z₂‖ ^ 2 = β ^ 2 + δ ^ 2 := by rw [← hnw₂, complex_norm_sq_eq, h2im]; ring
  have h3le : 3 ≤ α ^ 2 + δ ^ 2 := by linarith [three_le_norm_sq_of_notMem_omegaSet hz₁]
  have hαβ : α ≤ β := by
    have hsq : ‖z₁‖ ^ 2 ≤ ‖z₂‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hNorm
    exact (sq_le_sq₀ hα0 hβ0).mp (by linarith)
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hα_sqrt2 : √2 ≤ α := by
    calc √2 ≤ √(α ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = α := Real.sqrt_sq hα0
  have hdiff_sq : ‖z₁ - z₂‖ ^ 2 = 4 * (m ^ 2 + δ ^ 2) := by
    have hnw : ‖w₁ - w₂‖ = ‖z₁ - z₂‖ := by
      dsimp [w₁, w₂]; rw [← sub_div, norm_div, Circle.norm_coe, div_one]
    rw [← hnw, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, h2im]
    change (α - β) ^ 2 + (δ - -δ) ^ 2 = 4 * (((β - α) / 2) ^ 2 + δ ^ 2); ring
  obtain ⟨w, hwD, hwB⟩ := hInter
  have hwb_mem : w / (b : ℂ) ∈ diamDisc w₁ w₂ := by
    rw [show diamDisc w₁ w₂ = (fun u ↦ u / (b : ℂ)) '' diamDisc z₁ z₂ from
      diamDisc_div_circle z₁ z₂ b]
    exact ⟨w, hwD, rfl⟩
  have hwb_re_le : (w / (b : ℂ)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hwB)
  have hre_ge := re_ge_of_mem_diamDisc_opp_im hIm hwb_mem
  have hlin : m + (α - 1) ≤ √(m ^ 2 + δ ^ 2) := by
    have hhalf : (α + β) / 2 = α + m := by dsimp [m]; ring
    linarith
  have h1_lt_sqrt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq_in : (m + (α - 1)) ^ 2 ≤ m ^ 2 + δ ^ 2 := by
    calc (m + (α - 1)) ^ 2 ≤ (√(m ^ 2 + δ ^ 2)) ^ 2 :=
          sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _) |>.mpr hlin
      _ = m ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hmain : 2 * m * (α - 1) ≤ δ ^ 2 - (α - 1) ^ 2 := by linarith
  exact ⟨b, hα0, hαβ, hm0, hδsq, h3le, hα_sqrt2, h1sq, hdiff_sq, hmain⟩

/-- If two points outside `omegaSet` are approximately collinear and their diameter disc meets the
closed unit disc, then the smaller norm is at most `√5`. -/
theorem lemPropertiesOfIntersectingCirclesBasic_i {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) : ‖z₁‖ ≤ √5 := by
  obtain ⟨b, -, -, hm0, hδsq, -, hα_sqrt2, h1sq, -, hmain⟩ :=
    intersecting_strip_params hz₁ hz₂ hApprox hInter hNorm
  have h1_lt_sqrt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hα_gt1 : 0 < (z₁ / (b : ℂ)).re - 1 := by linarith
  have hmul_nonneg : 0 ≤ 2 * (((z₂ / (b : ℂ)).re - (z₁ / (b : ℂ)).re) / 2) *
      ((z₁ / (b : ℂ)).re - 1) := by positivity
  have hsq1 : ((z₁ / (b : ℂ)).re - 1) ^ 2 ≤ 1 := by linarith
  have hle1 : (z₁ / (b : ℂ)).re - 1 ≤ 1 := by nlinarith
  have hnorm_sq : ‖z₁‖ ^ 2 ≤ 5 := by nlinarith
  calc ‖z₁‖ = √(‖z₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √5 := Real.sqrt_le_sqrt hnorm_sq

/-- If two points outside `omegaSet` are approximately collinear and their diameter disc meets the
closed unit disc, then their distance is at most `2 * √2`. -/
theorem lemPropertiesOfIntersectingCirclesBasic_ii {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) : ‖z₁ - z₂‖ ≤ 2 * √2 := by
  obtain ⟨b, -, -, hm0, hδsq, -, hα_sqrt2, -, hdiff_sq, hmain⟩ :=
    intersecting_strip_params hz₁ hz₂ hApprox hInter hNorm
  set α := (z₁ / (b : ℂ)).re; set m := ((z₂ / (b : ℂ)).re - α) / 2
  have h1_lt_sqrt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hleft : 2 * m * (√2 - 1) ≤ 2 * m * (α - 1) := by nlinarith
  have hright : (z₁ / (b : ℂ)).im ^ 2 - (α - 1) ^ 2 ≤ 2 * (√2 - 1) := by
    have hsq_mono : (√2 - 1) ^ 2 ≤ (α - 1) ^ 2 := by nlinarith
    nlinarith
  have hm_le : m ≤ 1 :=
    le_of_mul_le_mul_left (by linarith : 2 * (√2 - 1) * m ≤ 2 * (√2 - 1) * 1) (by linarith)
  have hnsq : ‖z₁ - z₂‖ ^ 2 ≤ (2 * √2) ^ 2 := by
    have h8 : (2 * √2) ^ 2 = 8 := by nlinarith
    have hm2 : m ^ 2 ≤ 1 := by nlinarith
    linarith
  calc ‖z₁ - z₂‖ = √(‖z₁ - z₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((2 * √2) ^ 2) := Real.sqrt_le_sqrt hnsq
    _ = 2 * √2 := Real.sqrt_sq (by positivity)

/-- Equality `‖z₁ - z₂‖ = 2 * √2` in the intersecting-diameter-disc configuration forces
`z₁ = ±(√3 * I)`. -/
theorem lemPropertiesOfIntersectingCirclesBasic_iii {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hEq : ‖z₁ - z₂‖ = 2 * √2) :
    z₁ = (√3 : ℂ) * Complex.I ∨ z₁ = -((√3 : ℂ) * Complex.I) := by
  obtain ⟨b, -, -, hm0, hδsq, h3le, hα_sqrt2, h1sq, hdiff_sq, hmain⟩ :=
    intersecting_strip_params hz₁ hz₂ hApprox hInter hNorm
  set α := (z₁ / (b : ℂ)).re; set δ := (z₁ / (b : ℂ)).im; set m := ((z₂ / (b : ℂ)).re - α) / 2
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_lt_sqrt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm_le : m ≤ 1 := by
    have hleft : 2 * m * (√2 - 1) ≤ 2 * m * (α - 1) := by nlinarith
    have hright : δ ^ 2 - (α - 1) ^ 2 ≤ 2 * (√2 - 1) := by
      have hsq_mono : (√2 - 1) ^ 2 ≤ (α - 1) ^ 2 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left (by linarith : 2 * (√2 - 1) * m ≤ 2 * (√2 - 1) * 1) (by linarith)
  have hmd : m ^ 2 + δ ^ 2 = 2 := by
    have h8 : ‖z₁ - z₂‖ ^ 2 = 8 := by rw [hEq]; nlinarith
    linarith
  have hm2 : m ^ 2 ≤ 1 := by nlinarith
  have hm_eq1 : m = 1 := by nlinarith
  have hδ_eq1 : δ ^ 2 = 1 := by linarith
  have hα_eq2 : α ^ 2 = 2 := by
    have hα_le2 : α ^ 2 ≤ 2 := by rw [hm_eq1, hδ_eq1] at hmain; linarith
    linarith
  have hz1_sq : ‖z₁‖ ^ 2 = 3 := by linarith
  have hre_bd := notMem_omegaSet_re_bounds hz₁
  have hre0 : z₁.re = 0 := by linarith
  have him_sq : z₁.im ^ 2 = 3 := by rw [complex_norm_sq_eq, hre0] at hz1_sq; linarith
  rcases eq_or_eq_neg_of_sq_eq_sq z₁.im √3 (by rw [him_sq, Real.sq_sqrt (by norm_num)]) with
      hpos | hneg
  · left; apply Complex.ext <;> simp [hre0, hpos]
  · right; apply Complex.ext <;> simp [hre0, hneg]

private theorem not_approxCollinear_of_ge_sqrt3_im_of_le_one_re {z₁ z₂ : ℂ}
    (h1im : √3 ≤ z₁.im) (h1re : z₁.re ≤ 1) (hz₂ : z₂ ∉ omegaSet)
    (h2re : 0 ≤ z₂.re) (h2im_lo : -1 ≤ z₂.im) (h2im_hi : z₂.im ≤ 0) :
    ¬ ApproxCollinear z₁ z₂ := by
  let s : ℝ := √3
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2_dist1 : 2 ≤ ‖z₂ - 1‖ := by
    rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm] at hz₂; exact hz₂.1
  have h2_sq : 4 ≤ (z₂.re - 1) ^ 2 + z₂.im ^ 2 := by
    have h4 : 4 ≤ ‖z₂ - 1‖ ^ 2 := by nlinarith [norm_nonneg (z₂ - 1)]
    rwa [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero] at h4
  have h2im_sq : z₂.im ^ 2 ≤ 1 := by nlinarith
  have h2re_ge : 1 + s ≤ z₂.re := by
    by_contra hlt; push Not at hlt
    have hneg : z₂.re - 1 < s := by linarith
    rcases le_or_gt 0 (z₂.re - 1) with hpos | hneg0
    · have : (z₂.re - 1) ^ 2 < 3 := by
        calc (z₂.re - 1) ^ 2 < s ^ 2 := sq_lt_sq' (by linarith) hneg
          _ = 3 := hs2
      linarith
    · have : (z₂.re - 1) ^ 2 ≤ 1 := by nlinarith
      linarith
  let x : ℝ := √(s * (2 + s)); have hx0 : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx2 : x ^ 2 = s * (2 + s) := Real.sq_sqrt (by positivity)
  let den : ℝ := 1 + s; have hden0 : 0 < den := by positivity
  let aVal : ℂ := ⟨x / den, 1 / den⟩
  have haNorm : aVal ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hnum : x ^ 2 + 1 = den ^ 2 := by dsimp [den]; linear_combination hx2
    have hsq : ‖aVal‖ ^ 2 = 1 := by
      rw [complex_norm_sq_eq]; dsimp [aVal]; field_simp [hden0.ne']; linarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> [exact h; linarith [norm_nonneg aVal]]
  let a : Circle := ⟨aVal, haNorm⟩
  have him2 : (z₂ / (a : ℂ)).im = (z₂.im * x - z₂.re) / den := by
    rw [Complex.div_im, Circle.normSq_coe, div_one, div_one]
    change z₂.im * (x / den) - z₂.re * (1 / den) = (z₂.im * x - z₂.re) / den; ring
  have him2_le : (z₂ / (a : ℂ)).im ≤ -1 := by
    rw [him2, div_le_iff₀ hden0]
    have hmul : z₂.im * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2im_hi hx0.le
    dsimp [den]; linarith
  have him1 : (z₁ / (a : ℂ)).im = (z₁.im * x - z₁.re) / den := by
    rw [Complex.div_im, Circle.normSq_coe, div_one, div_one]
    change z₁.im * (x / den) - z₁.re * (1 / den) = (z₁.im * x - z₁.re) / den; ring
  have him1_gt : 1 < (z₁ / (a : ℂ)).im := by
    rw [him1, one_lt_div hden0]
    have hsx_gt : 2 + s < s * x := by
      have hsq_lt : (2 + s) ^ 2 < (s * x) ^ 2 := by
        have hid : (s * x) ^ 2 - (2 + s) ^ 2 = 2 + 2 * s := by
          calc (s * x) ^ 2 - (2 + s) ^ 2 = s ^ 2 * x ^ 2 - (4 + 4 * s + s ^ 2) := by ring
            _ = 3 * (s * (2 + s)) - (4 + 4 * s + 3) := by rw [hs2, hx2]
            _ = 2 * s + 3 * s ^ 2 - 7 := by ring
            _ = 2 + 2 * s := by linear_combination 3 * hs2
        linarith
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq_lt
    have hmul : s * x ≤ z₁.im * x := mul_le_mul_of_nonneg_right h1im hx0.le
    dsimp [den]; linarith
  intro hApprox
  have hMax : 1 < max |(z₁ / (a : ℂ)).im| |(z₂ / (a : ℂ)).im| :=
    lt_max_of_lt_left (him1_gt.trans_le (le_abs_self _))
  exact lemIfLargeImaginaryOppositeSignsThenNotApprox him1_gt.le him2_le hMax
    (hApprox.div_circle a)

private theorem intersecting_im_pos_of_im_nonneg {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (him1 : 0 ≤ z₁.im) : 0 < z₁.im ∧ 0 < z₂.im := by
  have hnorm_le : ‖z₁‖ ^ 2 ≤ 5 := by
    have h := lemPropertiesOfIntersectingCirclesBasic_i hz₁ hz₂ hApprox hInter hNorm
    calc ‖z₁‖ ^ 2 ≤ (√5) ^ 2 := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr h
      _ = 5 := Real.sq_sqrt (by norm_num)
  have hre_bd := notMem_omegaSet_re_bounds hz₁
  have hre_le1 : z₁.re ≤ 1 := by linarith
  have hre_ge_m1 : -1 ≤ z₁.re := by linarith
  rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hz₁
  have h41 : 4 ≤ ‖z₁ - 1‖ ^ 2 := by nlinarith [hz₁.1]
  have h42 : 4 ≤ ‖z₁ - (-1)‖ ^ 2 := by nlinarith [hz₁.2]
  have hid1 : ‖z₁ - 1‖ ^ 2 = (z₁.re - 1) ^ 2 + z₁.im ^ 2 := by
    rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp
  have hid2 : ‖z₁ - (-1)‖ ^ 2 = (z₁.re + 1) ^ 2 + z₁.im ^ 2 := by
    rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp
  have him_sq : 3 ≤ z₁.im ^ 2 := by
    rcases le_or_gt 0 z₁.re with hpos | hneg
    · have h1sq : (z₁.re - 1) ^ 2 ≤ 1 := by nlinarith
      linarith
    · have h1sq : (z₁.re + 1) ^ 2 ≤ 1 := by nlinarith
      linarith
  have h1_sqrt3 : √3 ≤ z₁.im := by
    calc √3 ≤ √(z₁.im ^ 2) := Real.sqrt_le_sqrt him_sq
      _ = z₁.im := Real.sqrt_sq him1
  refine ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) h1_sqrt3, ?_⟩
  by_contra hle; push Not at hle
  have hs1 : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rcases le_or_gt z₂.im (-1) with hneg1 | hgt1
  · have hMax : 1 < max |z₁.im| |z₂.im| := lt_max_of_lt_left (by linarith [le_abs_self z₁.im])
    exact lemIfLargeImaginaryOppositeSignsThenNotApprox (by linarith) hneg1 hMax hApprox
  · rcases le_or_gt 0 z₂.re with h2re | h2re_neg
    · exact not_approxCollinear_of_ge_sqrt3_im_of_le_one_re h1_sqrt3 hre_le1 hz₂ h2re hgt1.le
        hle hApprox
    · exact not_approxCollinear_of_ge_sqrt3_im_of_le_one_re (by simp [h1_sqrt3])
        (by simp; linarith) (notMem_omegaSet_neg_conj hz₂) (by simp; linarith)
        (by simp [hgt1.le]) (by simp [hle]) (approxCollinear_neg_conj hApprox)

/-- Any two approximately collinear points outside `omegaSet` whose diameter disc meets the
closed unit disc lie on the same side of the real axis. -/
theorem lemPropertiesOfIntersectingCirclesBasic_iv {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) : (0 < z₁.im ∧ 0 < z₂.im) ∨ (z₁.im < 0 ∧ z₂.im < 0) := by
  rcases le_or_gt 0 z₁.im with him | him
  · exact Or.inl (intersecting_im_pos_of_im_nonneg hz₁ hz₂ hApprox hInter hNorm him)
  · right
    have hconj := intersecting_im_pos_of_im_nonneg (notMem_omegaSet_conj hz₁)
      (notMem_omegaSet_conj hz₂) (approxCollinear_conj hApprox)
      (diamDisc_conj_inter_nonempty hInter) (by simpa [Complex.norm_conj] using hNorm)
      (by simp [him.le])
    simpa [Complex.conj_im] using hconj

/-! ### Lemma 5.2: Angular Representation Outside `omegaSet` -/

/-- Any upper-half-plane point `z ∉ omegaSet` of norm at most `3` has polar angle in
`[qAngle ‖z‖, π - qAngle ‖z‖]`. -/
theorem lemAnglesOfSmallAbsoluteValuesOutsideOmega {z : ℂ} (hz : z ∉ omegaSet)
    (hNorm : ‖z‖ ≤ 3) (him : 0 ≤ z.im) :
    ∃ α ∈ Set.Icc (qAngle ‖z‖) (Real.pi - qAngle ‖z‖),
      z = (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  set r : ℝ := ‖z‖
  have hr_sqrt3 : √3 ≤ r := sqrt_three_le_norm_of_notMem_omegaSet hz
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr_sqrt3
  have hr_sq_ge : 3 ≤ r ^ 2 := three_le_norm_sq_of_notMem_omegaSet hz
  let x : ℝ := z.re / r; let y : ℝ := (r ^ 2 - 3) / (2 * r)
  have hre_bd := notMem_omegaSet_re_bounds hz
  have hx_le_y : x ≤ y := by
    rw [show x = (2 * z.re) / (2 * r) by dsimp [x]; ring]
    exact div_le_div_of_nonneg_right hre_bd.1 (by positivity)
  have hny_le_x : -y ≤ x := by
    rw [show -y = (-(r ^ 2 - 3)) / (2 * r) by dsimp [y]; ring,
      show x = (2 * z.re) / (2 * r) by dsimp [x]; ring]
    exact div_le_div_of_nonneg_right hre_bd.2 (by positivity)
  have hy_le1 : y ≤ 1 := by
    dsimp [y]; rw [div_le_one (by positivity)]; nlinarith [hNorm]
  have hx_lo : -1 ≤ x := by linarith
  have hx_hi : x ≤ 1 := by linarith
  refine ⟨Real.arccos x, ⟨?_, ?_⟩, ?_⟩
  · rw [qAngle_def]; exact Real.arccos_le_arccos hx_le_y
  · rw [qAngle_def, ← Real.arccos_neg]; exact Real.arccos_le_arccos hny_le_x
  · have hcos : Real.cos (Real.arccos x) = z.re / r := Real.cos_arccos hx_lo hx_hi
    have hsin : Real.sin (Real.arccos x) = z.im / r := by
      rw [Real.sin_arccos]
      have hid : 1 - x ^ 2 = (z.im / r) ^ 2 := by
        have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq_eq z
        dsimp [x]; field_simp [hr_pos.ne']; linarith
      rw [hid, Real.sqrt_sq (div_nonneg him hr_pos.le)]
    rw [Complex.exp_ofReal_mul_I]
    apply Complex.ext
    · simp [hcos]; field_simp [hr_pos.ne']
    · simp [hsin]; field_simp [hr_pos.ne']

/-! ### Lemma 5.3: Quantitative Norm and Real-Part Lower Bounds -/

private theorem qAngle_trig {r : ℝ} (hr1 : √3 ≤ r) (hr3 : r ≤ 3) :
    Real.cos (qAngle r) = (r ^ 2 - 3) / (2 * r) ∧
      Real.sin (qAngle r) = √((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) ∧
      qAngle r ∈ Set.Icc 0 (Real.pi / 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr1
  have hr_sq : 3 ≤ r ^ 2 := by
    calc (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ r ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg 3]) hr1
  have hr_sq9 : r ^ 2 ≤ 9 := by nlinarith
  let y : ℝ := (r ^ 2 - 3) / (2 * r)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have hy1 : y ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hcos : Real.cos (qAngle r) = y := Real.cos_arccos (by linarith) hy1
  have hsin : Real.sin (qAngle r) = √((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) := by
    rw [qAngle_def, Real.sin_arccos]
    have hid : 1 - y ^ 2 = ((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) ^ 2 := by
      dsimp [y]; field_simp [hr_pos.ne']; ring
    rw [hid, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by positivity)]
  have hq0 : 0 ≤ qAngle r := Real.arccos_nonneg _
  have hqpi : qAngle r ≤ Real.pi / 2 := by
    rw [qAngle_def, ← Real.arccos_zero]; exact Real.arccos_le_arccos hy0
  exact ⟨hcos, hsin, hq0, hqpi⟩

private theorem involved_i_aux {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet) (hz₂ : z₂ ∉ omegaSet)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖)
    (h1_lt : ‖z₁‖ ≤ √5) (him1 : 0 ≤ z₁.im) (him2 : 0 ≤ z₂.im) :
    √(10 - ‖z₁‖ ^ 2) ≤ ‖z₂‖ := by
  by_contra hlt; push Not at hlt
  set r : ℝ := ‖z₁‖; set ρ : ℝ := ‖z₂‖
  have hr_sqrt3 : √3 ≤ r := sqrt_three_le_norm_of_notMem_omegaSet hz₁
  have hρ_sqrt3 : √3 ≤ ρ := sqrt_three_le_norm_of_notMem_omegaSet hz₂
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr_sqrt3
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hρ_sqrt3
  have hu_ge : 3 ≤ r ^ 2 := three_le_norm_sq_of_notMem_omegaSet hz₁
  have hu_le : r ^ 2 ≤ 5 := by
    calc r ^ 2 ≤ (√5) ^ 2 := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr h1_lt
      _ = 5 := Real.sq_sqrt (by norm_num)
  have hsum_lt : r ^ 2 + ρ ^ 2 < 10 := by
    have hρ2 : ρ ^ 2 < (√(10 - r ^ 2)) ^ 2 := by
      nlinarith [norm_nonneg z₂, Real.sqrt_nonneg (10 - r ^ 2)]
    rw [Real.sq_sqrt (by linarith)] at hρ2; linarith
  have hρ_lt3 : ρ < 3 := by
    calc ρ = √(ρ ^ 2) := (Real.sqrt_sq hρ_pos.le).symm
      _ < √(3 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hr_lt3 : r ≤ 3 := hNorm.trans hρ_lt3.le
  obtain ⟨α, hαIcc, hz₁_eq⟩ := lemAnglesOfSmallAbsoluteValuesOutsideOmega hz₁ hr_lt3 him1
  obtain ⟨β, hβIcc, hz₂_eq⟩ := lemAnglesOfSmallAbsoluteValuesOutsideOmega hz₂ hρ_lt3.le him2
  obtain ⟨hcos_r, hsin_r, hqr_0, hqr_pi⟩ := qAngle_trig hr_sqrt3 hr_lt3
  obtain ⟨hcos_ρ, hsin_ρ, hqρ_0, hqρ_pi⟩ := qAngle_trig hρ_sqrt3 hρ_lt3.le
  have hdiff_id : ‖z₁ - z₂‖ ^ 2 = r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos (α - β) := by
    rw [hz₁_eq, hz₂_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rw [Real.cos_sub]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α + ρ ^ 2 * Real.sin_sq_add_cos_sq β
  have habs_le : |α - β| ≤ Real.pi - (qAngle r + qAngle ρ) :=
    abs_le.mpr ⟨by linarith [hαIcc.1, hβIcc.2], by linarith [hαIcc.2, hβIcc.1]⟩
  have hcos_ge : -Real.cos (qAngle r + qAngle ρ) ≤ Real.cos (α - β) := by
    calc -Real.cos (qAngle r + qAngle ρ) = Real.cos (Real.pi - (qAngle r + qAngle ρ)) :=
          (Real.cos_pi_sub _).symm
      _ ≤ Real.cos |α - β| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs_le
      _ = Real.cos (α - β) := Real.cos_abs _
  have hcos_sum : Real.cos (qAngle r + qAngle ρ) =
      ((r ^ 2 - 3) * (ρ ^ 2 - 3) -
        √((r ^ 2 - 1) * (9 - r ^ 2)) * √((ρ ^ 2 - 1) * (9 - ρ ^ 2))) / (4 * r * ρ) := by
    rw [Real.cos_add, hcos_r, hcos_ρ, hsin_r, hsin_ρ]
    have hnz : 4 * r * ρ ≠ 0 := by positivity
    field_simp [hnz]; ring
  have h4_le : 4 ≤ ‖z₁ - z₂‖ ^ 2 := by nlinarith
  have h4_bd : 4 ≤ r ^ 2 + ρ ^ 2 + 2 * r * ρ * Real.cos (qAngle r + qAngle ρ) := by
    have hmul : 2 * r * ρ * (-Real.cos (qAngle r + qAngle ρ)) ≤
        2 * r * ρ * Real.cos (α - β) := mul_le_mul_of_nonneg_left hcos_ge (by positivity)
    linarith
  have h2rρ : 2 * r * ρ * Real.cos (qAngle r + qAngle ρ) =
      ((r ^ 2 - 3) * (ρ ^ 2 - 3) -
        √((r ^ 2 - 1) * (9 - r ^ 2)) * √((ρ ^ 2 - 1) * (9 - ρ ^ 2))) / 2 := by
    rw [hcos_sum]; field_simp [hr_pos.ne', hρ_pos.ne']; ring
  set u : ℝ := r ^ 2; set t : ℝ := ρ ^ 2
  set S : ℝ := √((u - 1) * (9 - u)) * √((t - 1) * (9 - t))
  have hS_le : S ≤ (u - 1) * (t - 1) := by linarith
  have ht_ge : u ≤ t := sq_le_sq₀ hr_pos.le hρ_pos.le |>.mpr hNorm
  have hu1 : 0 < u - 1 := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hS_sq : S ^ 2 = (u - 1) * (9 - u) * ((t - 1) * (9 - t)) := by
    dsimp [S]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hu1.le (by linarith)),
      Real.sq_sqrt (mul_nonneg ht1.le (by linarith))]
  have hsq_le : S ^ 2 ≤ ((u - 1) * (t - 1)) ^ 2 :=
    sq_le_sq₀ (by positivity) (by positivity) |>.mpr hS_le
  rw [hS_sq] at hsq_le
  have hdiff_pos : 0 < (u - 1) * (t - 1) * ((9 - u) * (9 - t) - (u - 1) * (t - 1)) :=
    mul_pos (mul_pos hu1 ht1) (by linarith)
  linarith

/-- If two points outside `omegaSet` at distance at least `2` are approximately collinear and
their diameter disc meets the closed unit disc, then `√(10 - ‖z₁‖ ^ 2) ≤ ‖z₂‖`. -/
theorem lemPropertiesOfIntersectingCirclesInvolved_i {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖) : √(10 - ‖z₁‖ ^ 2) ≤ ‖z₂‖ := by
  have h1_lt : ‖z₁‖ ≤ √5 :=
    lemPropertiesOfIntersectingCirclesBasic_i hz₁ hz₂ hApprox hInter hNorm
  rcases lemPropertiesOfIntersectingCirclesBasic_iv hz₁ hz₂ hApprox hInter hNorm with
      ⟨him1, him2⟩ | ⟨him1, him2⟩
  · exact involved_i_aux hz₁ hz₂ hNorm hSep h1_lt him1.le him2.le
  · have hconj_sep : 2 ≤ ‖conj z₁ - conj z₂‖ := by rwa [← map_sub, Complex.norm_conj]
    have hres := involved_i_aux (notMem_omegaSet_conj hz₁) (notMem_omegaSet_conj hz₂)
      (by simpa [Complex.norm_conj] using hNorm) hconj_sep
      (by simpa [Complex.norm_conj] using h1_lt) (by simp [him1.le]) (by simp [him2.le])
    simpa [Complex.norm_conj] using hres

private theorem sqrt_sub_add_le {A B d : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hd : 0 ≤ d) :
    √(B ^ 2 + d) - √(A ^ 2 + d) ≤ B - A := by
  rw [sub_le_iff_le_add']
  have hA_le : A ≤ √(A ^ 2 + d) := by
    calc A = √(A ^ 2) := (Real.sqrt_sq hA).symm
      _ ≤ √(A ^ 2 + d) := Real.sqrt_le_sqrt (by linarith)
  have hsq : B ^ 2 + d ≤ (√(A ^ 2 + d) + (B - A)) ^ 2 := by
    have hmul : 2 * (B - A) * A ≤ 2 * (B - A) * √(A ^ 2 + d) :=
      mul_le_mul_of_nonneg_left hA_le (by linarith)
    have hsqA : (√(A ^ 2 + d)) ^ 2 = A ^ 2 + d := Real.sq_sqrt (by positivity)
    linarith [show (√(A ^ 2 + d) + (B - A)) ^ 2 =
      (√(A ^ 2 + d)) ^ 2 + 2 * (B - A) * √(A ^ 2 + d) + (B - A) ^ 2 by ring,
      show B ^ 2 = A ^ 2 + 2 * (B - A) * A + (B - A) ^ 2 by ring]
  calc √(B ^ 2 + d) ≤ √((√(A ^ 2 + d) + (B - A)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(A ^ 2 + d) + (B - A) := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (A ^ 2 + d)])

/-- Real-part lower bound on the rotated diameter disc `(diamDisc z₁ z₂) / a` when `z₁ / a` and
`z₂ / a` lie in `halfStrip` with opposite imaginary parts. -/
theorem lemPropertiesOfIntersectingCirclesInvolved_re_bound {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖) {a : Circle}
    (ha₁ : z₁ / (a : ℂ) ∈ halfStrip) (ha₂ : z₂ / (a : ℂ) ∈ halfStrip)
    (hIm : (z₁ / (a : ℂ)).im = -(z₂ / (a : ℂ)).im) :
    ∀ w ∈ diamDisc z₁ z₂,
      (√(‖z₁‖ ^ 2 - 1) + √(9 - ‖z₁‖ ^ 2) -
          √(12 - 2 * √((‖z₁‖ ^ 2 - 1) * (9 - ‖z₁‖ ^ 2)))) / 2 ≤
        (w / (a : ℂ)).re := by
  let w₁ : ℂ := z₁ / (a : ℂ); let w₂ : ℂ := z₂ / (a : ℂ)
  let α : ℝ := w₁.re; let β : ℝ := w₂.re; let δ : ℝ := w₁.im
  let u : ℝ := δ ^ 2; let r : ℝ := ‖z₁‖
  have hα0 : 0 ≤ α := (mem_halfStrip.mp ha₁).1
  have hβ0 : 0 ≤ β := (mem_halfStrip.mp ha₂).1
  have hu0 : 0 ≤ u := sq_nonneg δ
  have hu1 : u ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (mem_halfStrip.mp ha₁).2
  have hnw₁ : ‖w₁‖ = r := by simp [w₁, r]
  have hnw₂ : ‖w₂‖ = ‖z₂‖ := by simp [w₂]
  have h2im : w₂.im = -δ := by dsimp [w₂, δ]; linarith [hIm]
  have hdist : 2 ≤ dist w₁ w₂ := by
    rw [dist_eq_norm]; simpa [w₁, w₂, ← sub_div, norm_div] using hSep
  have hαβ : α ≤ β := (lemComparisonInStrip ha₁ ha₂ hdist).mpr (by rwa [hnw₁, hnw₂])
  have hr_ge : 3 ≤ r ^ 2 := three_le_norm_sq_of_notMem_omegaSet hz₁
  have hr_le : r ^ 2 ≤ 5 := by
    have hs := lemPropertiesOfIntersectingCirclesBasic_i hz₁ hz₂ hApprox hInter hNorm
    calc r ^ 2 ≤ (√5) ^ 2 := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr hs
      _ = 5 := Real.sq_sqrt (by norm_num)
  have h1sq : r ^ 2 = α ^ 2 + u := by rw [← hnw₁, complex_norm_sq_eq]
  have h2sq : ‖z₂‖ ^ 2 = β ^ 2 + u := by rw [← hnw₂, complex_norm_sq_eq, h2im]; ring
  have hinv_i := lemPropertiesOfIntersectingCirclesInvolved_i hz₁ hz₂ hApprox hInter hNorm hSep
  have hβ_sq : 10 - r ^ 2 - u ≤ β ^ 2 := by
    have hsq : (√(10 - r ^ 2)) ^ 2 ≤ ‖z₂‖ ^ 2 :=
      sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _) |>.mpr hinv_i
    rw [Real.sq_sqrt (by linarith)] at hsq; linarith
  let β₀ : ℝ := √(10 - r ^ 2 - u)
  have hβ₀_pos : 0 < β₀ := Real.sqrt_pos.mpr (by linarith)
  have hβ₀_sq : β₀ ^ 2 = 10 - r ^ 2 - u := Real.sq_sqrt (by linarith)
  have hβ₀_le_β : β₀ ≤ β := (sq_le_sq₀ hβ₀_pos.le hβ0).mp (by linarith)
  have hα_le_β₀ : α ≤ β₀ := (sq_le_sq₀ hα0 hβ₀_pos.le).mp (by linarith)
  have hα_eq : α = √(r ^ 2 - u) := by
    rw [show r ^ 2 - u = α ^ 2 by linarith, Real.sqrt_sq hα0]
  have hg_mono : α + β₀ - √((β₀ - α) ^ 2 + 4 * u) ≤ α + β - √((β - α) ^ 2 + 4 * u) := by
    have hsub := sqrt_sub_add_le (sub_nonneg.mpr hα_le_β₀) (sub_le_sub_right hβ₀_le_β α)
      (by positivity : 0 ≤ 4 * u)
    linarith
  have hrad_id : (β₀ - α) ^ 2 + 4 * u = 10 + 2 * u - 2 * √((r ^ 2 - u) * (10 - r ^ 2 - u)) := by
    have hmul : α * β₀ = √((r ^ 2 - u) * (10 - r ^ 2 - u)) := by
      rw [hα_eq, ← Real.sqrt_mul (by linarith)]
    rw [← hmul]; linarith [show (β₀ - α) ^ 2 = β₀ ^ 2 + α ^ 2 - 2 * (α * β₀) by ring]
  have hα_lo : √(r ^ 2 - 1) ≤ α := by rw [hα_eq]; exact Real.sqrt_le_sqrt (by linarith)
  have hβ₀_lo : √(9 - r ^ 2) ≤ β₀ := Real.sqrt_le_sqrt (by linarith)
  have hprod_le : (r ^ 2 - 1) * (9 - r ^ 2) ≤ (r ^ 2 - u) * (10 - r ^ 2 - u) := by
    have hdiff : (r ^ 2 - u) * (10 - r ^ 2 - u) - (r ^ 2 - 1) * (9 - r ^ 2) =
        (1 - u) * (9 - u) := by ring
    have hnonneg : 0 ≤ (1 - u) * (9 - u) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hrad_le : √((β₀ - α) ^ 2 + 4 * u) ≤ √(12 - 2 * √((r ^ 2 - 1) * (9 - r ^ 2))) := by
    rw [hrad_id]; refine Real.sqrt_le_sqrt ?_
    have hsq_le : √((r ^ 2 - 1) * (9 - r ^ 2)) ≤ √((r ^ 2 - u) * (10 - r ^ 2 - u)) :=
      Real.sqrt_le_sqrt hprod_le
    linarith
  intro w hw
  have hwb : w / (a : ℂ) ∈ diamDisc w₁ w₂ := by
    rw [show diamDisc w₁ w₂ = (fun q ↦ q / (a : ℂ)) '' diamDisc z₁ z₂ from
      diamDisc_div_circle z₁ z₂ a]
    exact ⟨w, hw, rfl⟩
  have hre := re_ge_of_mem_diamDisc_opp_im hIm hwb
  have hsqrt_half : √(((β - α) / 2) ^ 2 + u) = √((β - α) ^ 2 + 4 * u) / 2 := by
    have hid : ((β - α) / 2) ^ 2 + u = ((β - α) ^ 2 + 4 * u) / 2 ^ 2 := by ring
    rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  have hcombine : (α + β₀ - √((β₀ - α) ^ 2 + 4 * u)) / 2 ≤
      (α + β) / 2 - √(((β - α) / 2) ^ 2 + u) := by rw [hsqrt_half]; linarith
  have hfinal : (√(r ^ 2 - 1) + √(9 - r ^ 2) - √(12 - 2 * √((r ^ 2 - 1) * (9 - r ^ 2)))) / 2 ≤
      (α + β₀ - √((β₀ - α) ^ 2 + 4 * u)) / 2 := by linarith
  exact hfinal.trans (hcombine.trans hre)

/-- Lower bound on `‖z‖` for every `z ∈ diamDisc z₁ z₂` when `z₁, z₂ ∉ omegaSet` are
approximately collinear with `2 ≤ ‖z₁ - z₂‖` and `diamDisc z₁ z₂` meets the closed unit disc. -/
theorem lemPropertiesOfIntersectingCirclesInvolved_ii {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖) :
    ∀ z ∈ diamDisc z₁ z₂,
      (√(‖z₁‖ ^ 2 - 1) + √(9 - ‖z₁‖ ^ 2) -
          √(12 - 2 * √((‖z₁‖ ^ 2 - 1) * (9 - ‖z₁‖ ^ 2)))) / 2 ≤
        ‖z‖ := by
  obtain ⟨a, ha₁, ha₂, hIm⟩ := lemEqualImagPartsInStrip hApprox
    (one_lt_norm_of_notMem_omegaSet hz₁) (one_lt_norm_of_notMem_omegaSet hz₂)
  intro z hz
  have hre := lemPropertiesOfIntersectingCirclesInvolved_re_bound hz₁ hz₂ hApprox hInter hNorm
    hSep ha₁ ha₂ hIm z hz
  have hnorm : (z / (a : ℂ)).re ≤ ‖z‖ := by
    calc (z / (a : ℂ)).re ≤ ‖z / (a : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖ := by rw [norm_div, Circle.norm_coe, div_one]
  exact hre.trans hnorm

/-- Witness verifying that the printed auxiliary expression `f(t)` evaluates to `16` at `r = 2`
and `t = 10 - r ^ 2` rather than `4`. -/
theorem lemPropertiesOfIntersectingCirclesInvolved_printed_f_witness :
    let r : ℝ := 2
    let t : ℝ := 10 - r ^ 2
    t + r ^ 2 - (r ^ 2 - 3) * (t - 3) / 2 +
      √((r ^ 2 - 1) * (9 - r ^ 2)) * √((t - 1) * (9 - t)) / 2 = 16 := by
  intro r t
  have hr : r = 2 := rfl
  have ht : t = 6 := by dsimp [t, r]; norm_num
  rw [hr, ht]
  have hs : √15 * √15 = 15 := Real.mul_self_sqrt (by norm_num)
  norm_num

end

end Papers.arxiv_2604_00351

end
