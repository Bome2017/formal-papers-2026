module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.Defs
public import Papers.arxiv_2608_10612.PolarBetaBase

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Full-Space `Space3` and Two-Dimensional Disk Polar-Beta Integrals

Three-dimensional full-space `Space3` polar-Beta integrals and two-dimensional open-disk `-1/2`
integrals derived from `setIntegral_sub_sq_norm_eq_euclidean` (`PolarBetaBase.lean`), supporting
Section 5.3 `(5.14)`–`(5.16)` of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics:
A Modern Exposition* (`arXiv:2608.10612`).

## Main declarations

* `Papers.«arxiv-2608.10612».integral_pos_sub_sq_norm_eq_euclidean`,
  `Papers.«arxiv-2608.10612».integral_pos_sub_sq_norm_eq`:
  full-space polar-Beta integrals of `(posPart (R - α ‖v - a‖²))^p` for `0 < p`.
* `Papers.«arxiv-2608.10612».integral_disk_neg_half_general`,
  `Papers.«arxiv-2608.10612».integral_disk_neg_half`:
  open-disk integrals `∫_{R - α (w₁² + w₂²) > 0} (R - α (w₁² + w₂²))^(-1/2) dw`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 5.3 `(5.14)`–`(5.16)`,
  lines 1246–1301).
-/

public section

noncomputable section

open MeasureTheory Metric Real Set

namespace Papers.arxiv_2608_10612

/-- Full-space polar-Beta integral of `(posPart (R - α ‖v - a‖²))^p` in dimension `d ≥ 1` for
`0 < p`. -/
theorem integral_pos_sub_sq_norm_eq_euclidean {d : ℕ} [NeZero d] {p R α : ℝ}
    (hp : 0 < p) (hR : 0 ≤ R) (hα : 0 < α) (a : EuclideanSpace ℝ (Fin d)) :
    ∫ v : EuclideanSpace ℝ (Fin d), (posPart (R - α * ‖v - a‖ ^ 2)) ^ p =
      (Real.pi / α) ^ ((d : ℝ) / 2) *
        (Real.Gamma (p + 1) / Real.Gamma (p + (d : ℝ) / 2 + 1)) * R ^ (p + (d : ℝ) / 2) := by
  have hp1 : -1 < p := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hpd : 0 < p + (d : ℝ) / 2 := by positivity
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero (v : EuclideanSpace ℝ (Fin d)) : (posPart (0 - α * ‖v - a‖ ^ 2)) ^ p = 0 := by
      rw [posPart_of_nonpos (by nlinarith [sq_nonneg ‖v - a‖]), Real.zero_rpow hp0]
    simp only [zero_sub] at hzero; simp [hzero, Real.zero_rpow hpd.ne']
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (posPart (R - α * ‖v - a‖ ^ 2)) ^ p) =
      (Metric.ball a (Real.sqrt (R / α))).indicator (fun v ↦ (R - α * ‖v - a‖ ^ 2) ^ p) := by
    ext v; by_cases hv : v ∈ Metric.ball a (Real.sqrt (R / α))
    · have hv_lt : ‖v - a‖ ^ 2 < R / α := by
        rw [Metric.mem_ball, dist_eq_norm] at hv
        simpa [Real.sq_sqrt (div_pos hR_pos hα).le] using
          sq_lt_sq' (by linarith [norm_nonneg (v - a)]) hv
      rw [Set.indicator_of_mem hv, posPart_of_nonneg (by linarith [(lt_div_iff₀' hα).mp hv_lt])]
    · have hv_le : R / α ≤ ‖v - a‖ ^ 2 := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hv
        simpa [Real.sq_sqrt (div_pos hR_pos hα).le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
      rw [Set.indicator_of_notMem hv,
        posPart_of_nonpos (by linarith [(div_le_iff₀' hα).mp hv_le]), Real.zero_rpow hp0]
  rw [heq, integral_indicator measurableSet_ball]
  exact setIntegral_sub_sq_norm_eq_euclidean hp1 hpd hR hα a

/-- Three-dimensional polar-Beta integral `(posPart (R - α ‖v - a‖²))^p` on `Space3` for
`0 < p`. -/
theorem integral_pos_sub_sq_norm_eq {p R α : ℝ} (hp : 0 < p)
    (hR : 0 ≤ R) (hα : 0 < α) (a : Space3) :
    ∫ v : Space3, (posPart (R - α * ‖v - a‖ ^ 2)) ^ p =
      (Real.pi / α) ^ (3 / 2 : ℝ) *
        (Real.Gamma (p + 1) / Real.Gamma (p + 5 / 2 : ℝ)) * R ^ (p + 3 / 2 : ℝ) := by
  have h := integral_pos_sub_sq_norm_eq_euclidean (d := 3) hp hR hα a
  push_cast at h; rwa [show p + (3 : ℝ) / 2 + 1 = p + 5 / 2 by ring] at h

/-- Two-dimensional disk integral
`∫_{R - α (w₁² + w₂²) > 0} (R - α (w₁² + w₂²))^(-1/2) dw = (2π / α) R^(1/2)`. -/
theorem integral_disk_neg_half_general {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∫ w in {w : ℝ × ℝ | 0 < R - α * (w.1 ^ 2 + w.2 ^ 2)},
      (R - α * (w.1 ^ 2 + w.2 ^ 2)) ^ (-1 / 2 : ℝ) =
      (2 * Real.pi / α) * R ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hemp : {w : ℝ × ℝ | 0 < 0 - α * (w.1 ^ 2 + w.2 ^ 2)} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, zero_sub,
        neg_nonpos]
      positivity
    rw [hemp, setIntegral_empty, Real.zero_rpow (by norm_num), mul_zero]
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hnorm (w : ℝ × ℝ) : ‖e w‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e, Real.norm_eq_abs, sq_abs]
  have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R / α)) =
      {w : ℝ × ℝ | 0 < R - α * (w.1 ^ 2 + w.2 ^ 2)} := by
    ext w
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    rw [← hnorm w]
    constructor
    · intro hw
      have hw_sq : ‖e w‖ ^ 2 < R / α := by
        simpa [Real.sq_sqrt (div_pos hR_pos hα).le] using
          sq_lt_sq' (by linarith [norm_nonneg (e w)]) hw
      linarith [(lt_div_iff₀' hα).mp hw_sq]
    · intro hw
      have hw_sq : ‖e w‖ ^ 2 < R / α := (lt_div_iff₀' hα).mpr (by linarith)
      rw [← Real.sqrt_sq (norm_nonneg (e w))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hw_sq
  have hint := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin 2) ↦ (R - α * ‖v‖ ^ 2) ^ (-1 / 2 : ℝ))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R / α)))
  rw [hpre] at hint
  have hcongr : ∫ w in {w : ℝ × ℝ | 0 < R - α * (w.1 ^ 2 + w.2 ^ 2)},
        (R - α * (w.1 ^ 2 + w.2 ^ 2)) ^ (-1 / 2 : ℝ) =
      ∫ w in {w : ℝ × ℝ | 0 < R - α * (w.1 ^ 2 + w.2 ^ 2)},
        (R - α * ‖e w‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    refine setIntegral_congr_fun ?_ fun w _ ↦ by rw [hnorm w]
    rw [← hpre]; exact e.measurable measurableSet_ball
  rw [hcongr, hint]
  have h2 := setIntegral_sub_sq_norm_eq_euclidean (d := 2) (p := -1 / 2)
    (by norm_num) (by norm_num) hR_pos.le hα 0
  have hgam : Real.Gamma (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ) = 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  simp only [sub_zero] at h2
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show (-1 / 2 : ℝ) + 2 / 2 = 1 / 2 by norm_num,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h2
  rw [h2, hgam]; ring

/-- Canonical two-dimensional base integral
`∫_{R - 2 (w₁² + w₂²) > 0} (R - 2 (w₁² + w₂²))^(-1/2) dw = π R^(1/2)`. -/
theorem integral_disk_neg_half {R : ℝ} (hR : 0 ≤ R) :
    ∫ w in {w : ℝ × ℝ | 0 < R - 2 * (w.1 ^ 2 + w.2 ^ 2)},
      (R - 2 * (w.1 ^ 2 + w.2 ^ 2)) ^ (-1 / 2 : ℝ) =
      Real.pi * R ^ (1 / 2 : ℝ) := by
  simpa using integral_disk_neg_half_general hR (by norm_num : (0 : ℝ) < 2)

end Papers.arxiv_2608_10612
