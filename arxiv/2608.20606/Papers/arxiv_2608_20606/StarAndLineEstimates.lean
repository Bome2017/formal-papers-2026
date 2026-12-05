module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.EndpointPrinciple
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Leaf Star, Four-Point Line Estimates, and Constant Comparisons

This module formalizes the three-leaf star partial-correlation bound (`prop:star-elementary`),
the four-point collinear partial-correlation bounds (`prop:line-bound`), and the endpoint constant
comparisons (`\eqref{eq:endpoint-constant-comparison}`) from Eren Ercan, "Ptolemaic negative type
and the values q(6) and q(7)" (`arXiv:2608.20606`).

## Main declarations
- `convexityDefect`, `star_pencilChi_bounds`, `starCenter_partialCorr_bounds`: three-leaf star
  partial-correlation bounds (`prop:star-elementary`).
- `line_mixedDiff_eq_integral`, `line_mixedDiff_bounds`, `line_pencilChi_bounds`,
  `line_partialCorr_bounds`, `line_partialCorr_bounds_APOB`, `line_partialCorr_bounds_OAPB`,
  `line_partialCorr_bounds_APBO`: four-point collinear bounds (`prop:line-bound`).
- `endpoint_constant_comparisons`, `star_const_qstar_gt_neg_half`, `line_const_qstar_gt_neg_half`:
  constant comparisons (`\eqref{eq:endpoint-constant-comparison}`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Three-leaf star estimate (`prop:star-elementary`) -/

/-- Normalized convexity defect `δ_q(r, s) = ((r + s)^q - r^q - s^q) / (2 (r s)^{q/2})`. -/
noncomputable def convexityDefect (q r s : ℝ) : ℝ :=
  ((r + s) ^ q - r ^ q - s ^ q) / (2 * (r * s) ^ (q / 2))

theorem convexityDefect_def (q r s : ℝ) :
    convexityDefect q r s = ((r + s) ^ q - r ^ q - s ^ q) / (2 * (r * s) ^ (q / 2)) := by rfl

theorem convexityDefect_one (r s : ℝ) : convexityDefect 1 r s = 0 := by
  rw [convexityDefect_def, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  ring

theorem convexityDefect_eq_etaQ_half {q r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    convexityDefect q r s = etaQ q (s / r) / 2 := by
  rw [convexityDefect_def, etaQ_def]
  have hrq : r ^ (q / 2) * r ^ (q / 2) = r ^ q := by
    rw [← Real.rpow_add hr, add_halves]
  have h1 : 1 + s / r = (r + s) / r := by field_simp [hr.ne']
  rw [h1, Real.div_rpow (by positivity) hr.le, Real.div_rpow hs.le hr.le,
    Real.div_rpow hs.le hr.le, Real.mul_rpow hr.le hs.le, ← hrq]
  have hr2 : r ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos hr (q / 2)).ne'
  have hs2 : s ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos hs (q / 2)).ne'
  field_simp [hr2, hs2]

theorem convexityDefect_nonneg {q r s : ℝ} (hq1 : 1 ≤ q) (hr : 0 < r) (hs : 0 < s) :
    0 ≤ convexityDefect q r s := by
  rw [convexityDefect_eq_etaQ_half hr hs]
  exact div_nonneg (etaQ_nonneg hq1 (div_pos hs hr)) (by norm_num)

theorem convexityDefect_pos {q r s : ℝ} (hq1 : 1 < q) (hr : 0 < r) (hs : 0 < s) :
    0 < convexityDefect q r s := by
  rw [convexityDefect_eq_etaQ_half hr hs]
  exact div_pos (etaQ_pos hq1 (div_pos hs hr)) (by norm_num)

theorem convexityDefect_le {q r s : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hr : 0 < r) (hs : 0 < s) :
    convexityDefect q r s ≤ hq q / 2 := by
  rw [convexityDefect_eq_etaQ_half hr hs]
  exact div_le_div_of_nonneg_right (etaQ_le_hq hq1 hq2 (div_pos hs hr)) (by norm_num)

theorem convexityDefect_eq_iff {q r s : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hr : 0 < r)
    (hs : 0 < s) : convexityDefect q r s = hq q / 2 ↔ r = s := by
  rw [convexityDefect_eq_etaQ_half hr hs, div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0),
    etaQ_eq_hq_iff hq1 hq2 (div_pos hs hr), div_eq_one_iff_eq hr.ne', eq_comm]

private lemma sqrt_rpow_mul_rpow {r s q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt (r ^ q * s ^ q) = (r * s) ^ (q / 2) := by
  rw [← Real.mul_rpow hr hs, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hr hs),
    mul_one_div]

private lemma pencilU_eq_corrRatio {Y A R : ℝ} (hY : 0 < Y) (hR : 0 < R) :
    let ρ := (R + Y - A) / (2 * Real.sqrt (R * Y))
    pencilU Y A R = 4 * R * Y * (1 - ρ ^ 2) := by
  intro ρ; rw [pencilU_def]; simp only [ρ]
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hR hY).le]
  field_simp [hR.ne', hY.ne']; ring

private lemma pencil_eq_corrRatio (Y Z A B S R : ℝ) (hY : 0 < Y) (hZ : 0 < Z) (hR : 0 < R) :
    let ρA := (R + Y - A) / (2 * Real.sqrt (R * Y))
    let ρB := (R + Z - B) / (2 * Real.sqrt (R * Z))
    let ρ0 := (Y + Z - S) / (2 * Real.sqrt (Y * Z))
    pencilU Y A R = 4 * R * Y * (1 - ρA ^ 2) ∧
      pencilV Z B R = 4 * R * Z * (1 - ρB ^ 2) ∧
      pencilW Y Z A B S R = 4 * R * Real.sqrt (Y * Z) * (ρ0 - ρA * ρB) ∧
      (0 ≤ 1 - ρA ^ 2 → 0 ≤ 1 - ρB ^ 2 →
        pencilChi Y Z A B S R = (ρ0 - ρA * ρB) / Real.sqrt ((1 - ρA ^ 2) * (1 - ρB ^ 2))) := by
  intro ρA ρB ρ0
  have hU := pencilU_eq_corrRatio (A := A) hY hR
  have hV : pencilV Z B R = 4 * R * Z * (1 - ρB ^ 2) := by
    rw [pencilV_def, ← pencilU_def]; exact pencilU_eq_corrRatio hZ hR
  have hsRY : Real.sqrt (R * Y) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hR hY)).ne'
  have hsRZ : Real.sqrt (R * Z) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hR hZ)).ne'
  have hsYZ : Real.sqrt (Y * Z) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hY hZ)).ne'
  have hprod_rt : Real.sqrt (R * Y) * Real.sqrt (R * Z) = R * Real.sqrt (Y * Z) := by
    rw [← Real.sqrt_mul (mul_pos hR hY).le,
      show R * Y * (R * Z) = R ^ 2 * (Y * Z) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have hW : pencilW Y Z A B S R = 4 * R * Real.sqrt (Y * Z) * (ρ0 - ρA * ρB) := by
    rw [pencilW_def]
    have h1 : Y + Z - S = 2 * Real.sqrt (Y * Z) * ρ0 := by simp only [ρ0]; field_simp [hsYZ]
    have h2 : R + Y - A = 2 * Real.sqrt (R * Y) * ρA := by simp only [ρA]; field_simp [hsRY]
    have h3 : R + Z - B = 2 * Real.sqrt (R * Z) * ρB := by simp only [ρB]; field_simp [hsRZ]
    rw [h1, h2, h3]
    calc 2 * R * (2 * Real.sqrt (Y * Z) * ρ0) -
          (2 * Real.sqrt (R * Y) * ρA) * (2 * Real.sqrt (R * Z) * ρB)
        = 4 * R * Real.sqrt (Y * Z) * ρ0 -
            4 * (Real.sqrt (R * Y) * Real.sqrt (R * Z)) * (ρA * ρB) := by ring
      _ = 4 * R * Real.sqrt (Y * Z) * (ρ0 - ρA * ρB) := by rw [hprod_rt]; ring
  refine ⟨hU, hV, hW, fun hA hB ↦ ?_⟩
  rw [pencilChi_def, hU, hV, hW]
  have hUV : (4 * R * Y * (1 - ρA ^ 2)) * (4 * R * Z * (1 - ρB ^ 2)) =
      (4 * R * Real.sqrt (Y * Z)) ^ 2 * ((1 - ρA ^ 2) * (1 - ρB ^ 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hY hZ).le]; ring
  rw [hUV, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [mul_div_mul_left _ _ (by positivity)]

private lemma sum_corrRatio_eq_neg_defect {q r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (r ^ q + s ^ q - (r + s) ^ q) / (2 * Real.sqrt (r ^ q * s ^ q)) =
      -convexityDefect q r s := by
  rw [sqrt_rpow_mul_rpow hr.le hs.le, convexityDefect_def]
  ring

private lemma star_pencilU_pos {q r t : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hr : 0 < r) (ht : 0 < t) : 0 < pencilU (r ^ q) ((r + t) ^ q) (t ^ q) := by
  have hq2 : q ≤ 2 := le_trans hq3 log2_three_lt_two.le
  rw [pencilU_eq_corrRatio (Real.rpow_pos_of_pos hr q) (Real.rpow_pos_of_pos ht q)]
  rw [show (t ^ q + r ^ q - (r + t) ^ q) / (2 * Real.sqrt (t ^ q * r ^ q)) =
      -convexityDefect q r t by
    rw [mul_comm (t ^ q), add_comm (t ^ q)]; exact sum_corrRatio_eq_neg_defect hr ht, neg_sq]
  have hα0 : 0 ≤ convexityDefect q r t := convexityDefect_nonneg hq1 hr ht
  have hα_le : convexityDefect q r t ≤ hq q / 2 := convexityDefect_le hq1 hq2 hr ht
  have hh1 : hq q ≤ 1 := hq_le_one hq3
  have h1α : 0 < 1 - convexityDefect q r t ^ 2 := by nlinarith
  positivity

private lemma star_corr_algebra {h α β γ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hα : α ≤ h / 2) (hβ : β ≤ h / 2) (hγ : γ ≤ h / 2) :
    -h / (2 - h) ≤ (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) ∧
      (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) ≤ 0 ∧
      (0 < h → α = h / 2 → β = h / 2 → γ = h / 2 →
        (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) = -h / (2 - h)) ∧
      (0 < h → (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) = -h / (2 - h) →
        α = h / 2 ∧ β = h / 2 ∧ γ = h / 2) := by
  set χ := (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have h1β : 0 < 1 - β ^ 2 := by nlinarith
  have hden_pos : 0 < Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos h1α h1β)
  have hden_ge : 1 - h ^ 2 / 4 ≤ Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) := by
    have hsq : (1 - h ^ 2 / 4) ^ 2 ≤ (1 - α ^ 2) * (1 - β ^ 2) := by
      have ha2 : α ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' (by linarith) hα
      have hb2 : β ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' (by linarith) hβ
      nlinarith [show 0 ≤ 1 - (h / 2) ^ 2 by nlinarith]
    simpa [Real.sqrt_sq (by nlinarith : 0 ≤ 1 - h ^ 2 / 4)] using Real.sqrt_le_sqrt hsq
  have hconst_id : h / 2 + h ^ 2 / 4 = h / (2 - h) * (1 - h ^ 2 / 4) := by
    have h2 : 2 - h ≠ 0 := by linarith
    field_simp [h2]; ring
  have hlo : -h / (2 - h) ≤ χ := by
    rw [show -h / (2 - h) = -(h / (2 - h)) by ring, neg_le_iff_add_nonneg]
    simp only [χ]
    rw [show (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) =
        -((γ + α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) by ring]
    have hmul : γ + α * β ≤ h / (2 - h) * Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) := by
      have hnum : γ + α * β ≤ h / 2 + h ^ 2 / 4 := by
        nlinarith [mul_le_mul hα hβ hβ0 (by positivity)]
      calc γ + α * β ≤ h / (2 - h) * (1 - h ^ 2 / 4) := by linarith
        _ ≤ h / (2 - h) * Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) :=
            mul_le_mul_of_nonneg_left hden_ge (div_nonneg hh0 (by linarith))
    linarith [(div_le_iff₀ hden_pos).mpr hmul]
  have hhi : χ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le
  refine ⟨hlo, hhi, fun _ ha hb hg ↦ ?_, fun hpos heq ↦ ?_⟩
  · simp only [χ]
    rw [ha, hb, hg, ← sq (1 - (h / 2) ^ 2), Real.sqrt_sq (by nlinarith)]
    have h2 : 2 - h ≠ 0 := by linarith
    rw [div_eq_div_iff (by nlinarith) h2]; ring
  · have h1 : (γ + α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) = h / (2 - h) := by
      have hneg : (-γ - α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) =
          -((γ + α * β) / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) := by ring
      simp only [χ] at heq
      rw [hneg, show -h / (2 - h) = -(h / (2 - h)) by ring] at heq
      exact neg_inj.mp heq
    have heq_pos := (div_eq_iff hden_pos.ne').mp h1
    have hm1 : h / (2 - h) * (1 - h ^ 2 / 4) ≤
        h / (2 - h) * Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) :=
      mul_le_mul_of_nonneg_left hden_ge (div_nonneg hh0 (by linarith))
    have hab_le : α * β ≤ h ^ 2 / 4 := by nlinarith [mul_le_mul hα hβ hβ0 (by positivity)]
    have hsum_eq : γ + α * β = h / 2 + h ^ 2 / 4 := by linarith
    have hg_eq : γ = h / 2 := by linarith
    have hab_eq : α * β = h ^ 2 / 4 := by linarith
    have hm2 : (h / 2) * (h / 2 - α) + α * (h / 2 - β) = 0 := by linarith
    have hm3 : 0 ≤ (h / 2) * (h / 2 - α) := mul_nonneg (by linarith) (by linarith)
    have hm4 : 0 ≤ α * (h / 2 - β) := mul_nonneg hα0 (by linarith)
    have hm5 : (h / 2) * (h / 2 - α) = 0 := by linarith
    have ha_eq : α = h / 2 := by rcases mul_eq_zero.mp hm5 with hz | hz <;> linarith
    have hb_eq : β = h / 2 := by
      have hm6 : α * (h / 2 - β) = 0 := by linarith
      rcases mul_eq_zero.mp hm6 with hz | hz <;> linarith
    exact ⟨ha_eq, hb_eq, hg_eq⟩

/-- Three-leaf star estimate (`prop:star-elementary`) in pencil coordinates. -/
theorem star_pencilChi_bounds {q r s t : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    -hq q / (2 - hq q) ≤
        pencilChi (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q) ((r + s) ^ q) (t ^ q) ∧
      pencilChi (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q) ((r + s) ^ q) (t ^ q) ≤ 0 ∧
      (q = 1 →
        pencilChi (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q) ((r + s) ^ q) (t ^ q) = 0) ∧
      (1 < q →
        pencilChi (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q) ((r + s) ^ q) (t ^ q) < 0) ∧
      (1 < q →
        (pencilChi (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q) ((r + s) ^ q) (t ^ q) =
          -hq q / (2 - hq q) ↔ r = s ∧ s = t)) := by
  have hq2 : q ≤ 2 := le_trans hq3 log2_three_lt_two.le
  have hq2_lt : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  obtain ⟨_, _, _, hchi⟩ := pencil_eq_corrRatio (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q)
    ((r + s) ^ q) (t ^ q) (Real.rpow_pos_of_pos hr q) (Real.rpow_pos_of_pos hs q)
    (Real.rpow_pos_of_pos ht q)
  have hrA : (t ^ q + r ^ q - (r + t) ^ q) / (2 * Real.sqrt (t ^ q * r ^ q)) =
      -convexityDefect q r t := by
    rw [mul_comm (t ^ q), add_comm (t ^ q)]; exact sum_corrRatio_eq_neg_defect hr ht
  have hrB : (t ^ q + s ^ q - (s + t) ^ q) / (2 * Real.sqrt (t ^ q * s ^ q)) =
      -convexityDefect q s t := by
    rw [mul_comm (t ^ q), add_comm (t ^ q)]; exact sum_corrRatio_eq_neg_defect hs ht
  have hr0 : (r ^ q + s ^ q - (r + s) ^ q) / (2 * Real.sqrt (r ^ q * s ^ q)) =
      -convexityDefect q r s := sum_corrRatio_eq_neg_defect hr hs
  have hα0 := convexityDefect_nonneg hq1 hr ht
  have hβ0 := convexityDefect_nonneg hq1 hs ht
  have hγ0 := convexityDefect_nonneg hq1 hr hs
  have hα := convexityDefect_le hq1 hq2 hr ht
  have hβ := convexityDefect_le hq1 hq2 hs ht
  have hγ := convexityDefect_le hq1 hq2 hr hs
  have hh0 := hq_nonneg hq1
  have hh1 := hq_le_one hq3
  have h1α : 0 ≤ 1 - convexityDefect q r t ^ 2 := by nlinarith
  have h1β : 0 ≤ 1 - convexityDefect q s t ^ 2 := by nlinarith
  have hchi_eq : pencilChi (r ^ q) (s ^ q) ((r + t) ^ q) ((s + t) ^ q) ((r + s) ^ q) (t ^ q) =
      (-convexityDefect q r s - convexityDefect q r t * convexityDefect q s t) /
        Real.sqrt ((1 - convexityDefect q r t ^ 2) * (1 - convexityDefect q s t ^ 2)) := by
    rw [hrA, hrB, hr0] at hchi
    have hc := hchi (by simpa using h1α) (by simpa using h1β)
    simpa only [neg_sq, neg_mul, mul_neg, neg_neg, sub_eq_add_neg, ← neg_add'] using hc
  obtain ⟨hlo, hhi, hEq, hEqInv⟩ :=
    star_corr_algebra hh0 hh1 hα0 hβ0 hγ0 hα hβ hγ
  rw [← hchi_eq] at hlo hhi hEq hEqInv
  refine ⟨hlo, hhi, fun hqeq ↦ ?_, fun hqgt ↦ ?_, fun hqgt ↦ ?_⟩
  · subst hqeq
    simp only [convexityDefect_one, mul_zero, sub_zero, neg_zero, zero_div] at hchi_eq
    exact hchi_eq
  · have hαp := convexityDefect_pos hqgt hr ht
    have hβp := convexityDefect_pos hqgt hs ht
    have hγp := convexityDefect_pos hqgt hr hs
    have h1αp : 0 < 1 - convexityDefect q r t ^ 2 := by nlinarith
    have h1βp : 0 < 1 - convexityDefect q s t ^ 2 := by nlinarith
    rw [hchi_eq]
    exact div_neg_of_neg_of_pos (by nlinarith) (Real.sqrt_pos.mpr (mul_pos h1αp h1βp))
  · exact ⟨fun h ↦ let ⟨_, hb, hg⟩ := hEqInv (hq_pos hqgt) h
        ⟨(convexityDefect_eq_iff hqgt hq2_lt hr hs).mp hg,
          (convexityDefect_eq_iff hqgt hq2_lt hs ht).mp hb⟩,
      fun ⟨hrs, hst⟩ ↦ by
        subst hrs; subst hst
        have hd := (convexityDefect_eq_iff hqgt hq2_lt hr hr).mpr rfl
        exact hEq (hq_pos hqgt) hd hd hd⟩

/-- Three-leaf star estimate (`prop:star-elementary`) for `partialCorr` centered at `P`. -/
theorem starCenter_partialCorr_bounds {X : Type*} [PseudoMetricSpace X] {A B P O : X} {q : ℝ}
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hPA : 0 < dist P A) (hPB : 0 < dist P B) (hPO : 0 < dist P O)
    (hAB : dist A B = dist P A + dist P B)
    (hAO : dist A O = dist P A + dist P O)
    (hBO : dist B O = dist P B + dist P O) :
    -hq q / (2 - hq q) ≤ partialCorr dist q A B P O ∧ partialCorr dist q A B P O ≤ 0 ∧
      (q = 1 → partialCorr dist q A B P O = 0) ∧
      (1 < q → partialCorr dist q A B P O < 0) ∧
      (1 < q → (partialCorr dist q A B P O = -hq q / (2 - hq q) ↔
        dist P A = dist P B ∧ dist P B = dist P O)) := by
  have hU : 0 ≤ pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) := by
    rw [dist_comm O A, hAO]; exact (star_pencilU_pos hq1 hq3 hPA hPO).le
  have hV : 0 ≤ pencilV (dist P B ^ q) (dist O B ^ q) (dist P O ^ q) := by
    rw [dist_comm O B, hBO, pencilV_def, ← pencilU_def]
    exact (star_pencilU_pos hq1 hq3 hPB hPO).le
  rw [partialCorr_eq_pencilChi (by linarith) hPO hU hV, dist_comm O A, dist_comm O B,
    hAO, hBO, hAB]
  exact star_pencilChi_bounds hq1 hq3 hPA hPB hPO

/-! ### Four points on a line (`prop:line-bound`, `\eqref{eq:endpoint-constant-comparison}`) -/

private lemma inner_line_integral_eq {u s n q : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hn : 0 < n)
    (hq : q ≠ 1) :
    ∫ t in (0 : ℝ)..n, (u + s + t) ^ (q - 2) =
      ((u + s + n) ^ (q - 1) - (u + s) ^ (q - 1)) / (q - 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) n,
      HasDerivAt (fun x ↦ (u + s + x) ^ (q - 1)) ((q - 1) * (u + s + t) ^ (q - 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hn.le] at ht
    have hpos : 0 < u + s + t := by linarith [ht.1]
    have h1 := ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hpos.ne')).comp t
      ((hasDerivAt_const t (u + s)).add (hasDerivAt_id t)))
    refine h1.congr_deriv ?_
    rw [zero_add, mul_one, show q - 1 - 1 = q - 2 by ring]
  have hcont : ContinuousOn (fun t ↦ (q - 1) * (u + s + t) ^ (q - 2)) (Set.uIcc 0 n) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hn.le] at ht
    exact Or.inl (by linarith [ht.1])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, add_zero] at hint
  exact (eq_div_iff (sub_ne_zero.mpr hq)).mpr (by rw [mul_comm]; exact hint)

/-- Integral representation of the mixed second difference on a line (`prop:line-bound`). -/
theorem line_mixedDiff_eq_integral {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    (ℓ + m + n) ^ q - (ℓ + m) ^ q - (m + n) ^ q + m ^ q =
      q * (q - 1) * ∫ s in (0 : ℝ)..ℓ, ∫ t in (0 : ℝ)..n, (m + s + t) ^ (q - 2) := by
  by_cases hq1 : q = 1
  · subst hq1; simp only [Real.rpow_one]; ring
  have hinner : ∀ s ∈ Set.uIcc (0 : ℝ) ℓ,
      ∫ t in (0 : ℝ)..n, (m + s + t) ^ (q - 2) =
        ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1)) / (q - 1) := fun s hs ↦
    inner_line_integral_eq hm (by rw [Set.uIcc_of_le hℓ.le] at hs; exact hs.1) hn hq1
  rw [intervalIntegral.integral_congr hinner]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) ℓ,
      HasDerivAt (fun x ↦ (m + x + n) ^ q - (m + x) ^ q)
        (q * ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1))) s := by
    intro s hs
    rw [Set.uIcc_of_le hℓ.le] at hs
    have h1 := (Real.hasDerivAt_rpow_const (p := q)
      (Or.inl (by linarith [hs.1] : m + s + n ≠ 0))).comp s
      (((hasDerivAt_const s m).add (hasDerivAt_id s)).add (hasDerivAt_const s n))
    have h2 := (Real.hasDerivAt_rpow_const (p := q)
      (Or.inl (by linarith [hs.1] : m + s ≠ 0))).comp s
      ((hasDerivAt_const s m).add (hasDerivAt_id s))
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hcont : ContinuousOn (fun s ↦ q * ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1)))
      (Set.uIcc 0 ℓ) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
    · exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
        Or.inl (by rw [Set.uIcc_of_le hℓ.le] at hs; linarith [hs.1])
    · exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
        Or.inl (by rw [Set.uIcc_of_le hℓ.le] at hs; linarith [hs.1])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hint
  have hdiv : ∫ s in (0 : ℝ)..ℓ, ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1)) / (q - 1) =
      (∫ s in (0 : ℝ)..ℓ, ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1))) / (q - 1) := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [hdiv, show q * (q - 1) * ((∫ s in (0 : ℝ)..ℓ, ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1))) /
      (q - 1)) = q * ∫ s in (0 : ℝ)..ℓ, ((m + s + n) ^ (q - 1) - (m + s) ^ (q - 1)) by
    field_simp [sub_ne_zero.mpr hq1]]
  rw [hint, add_zero]
  have e1 : m + ℓ + n = ℓ + m + n := by ring
  have e2 : m + ℓ = ℓ + m := by ring
  rw [e1, e2]; ring

/-- Bounds `0 ≤ k ≤ (ℓ + n)^q - ℓ^q - n^q` for the line mixed difference (`1 ≤ q ≤ 2`). -/
theorem line_mixedDiff_bounds {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    0 ≤ (ℓ + m + n) ^ q - (ℓ + m) ^ q - (m + n) ^ q + m ^ q ∧
      (ℓ + m + n) ^ q - (ℓ + m) ^ q - (m + n) ^ q + m ^ q ≤ (ℓ + n) ^ q - ℓ ^ q - n ^ q := by
  rcases eq_or_lt_of_le hq1 with hqeq | hqgt
  · subst hqeq; simp only [Real.rpow_one]; constructor <;> linarith
  have hq0 : q ≠ 0 := by linarith
  let k : ℝ → ℝ := fun u ↦ (ℓ + u + n) ^ q - (ℓ + u) ^ q - (u + n) ^ q + u ^ q
  have hnn : 0 ≤ k m := by
    simp only [k]
    rw [line_mixedDiff_eq_integral hℓ hm hn]
    have hI : 0 ≤ ∫ s in (0 : ℝ)..ℓ, ∫ t in (0 : ℝ)..n, (m + s + t) ^ (q - 2) :=
      intervalIntegral.integral_nonneg hℓ.le fun s hs ↦
        intervalIntegral.integral_nonneg hn.le fun t ht ↦
          Real.rpow_nonneg (by linarith [hs.1, ht.1]) _
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hI
  have hmono : ∀ m' ∈ Set.Ioo 0 m, k m ≤ k m' := fun m' ⟨hm'0, hm'm⟩ ↦ by
    simp only [k]
    rw [line_mixedDiff_eq_integral hℓ hm hn, line_mixedDiff_eq_integral hℓ hm'0 hn]
    have hi : ∀ u : ℝ, 0 < u → IntervalIntegrable
        (fun s ↦ ∫ t in (0 : ℝ)..n, (u + s + t) ^ (q - 2)) MeasureTheory.volume 0 ℓ := by
      intro u hu
      have hcongr : Set.EqOn (fun s ↦ ∫ t in (0 : ℝ)..n, (u + s + t) ^ (q - 2))
          (fun s ↦ ((u + s + n) ^ (q - 1) - (u + s) ^ (q - 1)) / (q - 1)) (Set.uIcc 0 ℓ) :=
        fun s hs ↦ inner_line_integral_eq hu (by rw [Set.uIcc_of_le hℓ.le] at hs; exact hs.1) hn
          hqgt.ne'
      have hcont : ContinuousOn
          (fun s ↦ ((u + s + n) ^ (q - 1) - (u + s) ^ (q - 1)) / (q - 1)) (Set.uIcc 0 ℓ) := by
        refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) (q - 1)
        · exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
            Or.inl (by rw [Set.uIcc_of_le hℓ.le] at hs; linarith [hs.1])
        · exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
            Or.inl (by rw [Set.uIcc_of_le hℓ.le] at hs; linarith [hs.1])
      exact hcont.intervalIntegrable.congr (hcongr.symm.mono Set.uIoc_subset_uIcc)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))
    refine intervalIntegral.integral_mono_on hℓ.le (hi m hm) (hi m' hm'0) fun s hs ↦ ?_
    have hit : ∀ u : ℝ, 0 < u → IntervalIntegrable
        (fun t ↦ (u + s + t) ^ (q - 2)) MeasureTheory.volume 0 n := fun u hu ↦
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by rw [Set.uIcc_of_le hn.le] at ht; linarith [hs.1, ht.1])).intervalIntegrable
    refine intervalIntegral.integral_mono_on hn.le (hit m hm) (hit m' hm'0) fun t ht ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.1, ht.1]) (by linarith) (by linarith)
  have hcont : Continuous k := by
    have hq_nn : 0 ≤ q := by linarith
    have hr := Real.continuous_rpow_const hq_nn
    exact (((hr.comp (by fun_prop)).sub (hr.comp (by fun_prop))).sub
      (hr.comp (by fun_prop))).add hr
  have htend : Filter.Tendsto k (nhdsWithin 0 (Set.Ioi 0)) (nhds (k 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt
  have hup : k m ≤ k 0 := ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hm) hmono)
  have hk0 : k 0 = (ℓ + n) ^ q - ℓ ^ q - n ^ q := by
    simp only [k, add_zero, zero_add, Real.zero_rpow hq0]
  exact ⟨hnn, hk0 ▸ hup⟩

private lemma line_corr_algebra {X M Z e f k h : ℝ} (hX : 0 < X) (hM : 0 < M) (hZ : 0 < Z)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (hk0 : 0 ≤ k)
    (he : e ≤ h * Real.sqrt (X * M)) (hf : f ≤ h * Real.sqrt (M * Z))
    (hk : k ≤ h * Real.sqrt (X * Z)) :
    let U := 4 * X * M - e ^ 2
    let V := 4 * M * Z - f ^ 2
    let W := e * f - 2 * M * k
    0 < U ∧ 0 < V ∧
      -2 * h / (4 - h ^ 2) ≤ W / Real.sqrt (U * V) ∧
      W / Real.sqrt (U * V) ≤ h ^ 2 / (4 - h ^ 2) := by
  intro U V W
  have hXM : 0 ≤ X * M := (mul_pos hX hM).le
  have hMZ : 0 ≤ M * Z := (mul_pos hM hZ).le
  have hXZ : 0 ≤ X * Z := (mul_pos hX hZ).le
  have he2 : e ^ 2 ≤ h ^ 2 * (X * M) := by
    have hneg : -(h * Real.sqrt (X * M)) ≤ e := by
      linarith [mul_nonneg hh0 (Real.sqrt_nonneg (X * M))]
    calc e ^ 2 ≤ (h * Real.sqrt (X * M)) ^ 2 := sq_le_sq' hneg he
      _ = h ^ 2 * (X * M) := by rw [mul_pow, Real.sq_sqrt hXM]
  have hf2 : f ^ 2 ≤ h ^ 2 * (M * Z) := by
    have hneg : -(h * Real.sqrt (M * Z)) ≤ f := by
      linarith [mul_nonneg hh0 (Real.sqrt_nonneg (M * Z))]
    calc f ^ 2 ≤ (h * Real.sqrt (M * Z)) ^ 2 := sq_le_sq' hneg hf
      _ = h ^ 2 * (M * Z) := by rw [mul_pow, Real.sq_sqrt hMZ]
  have h4h : 0 < 4 - h ^ 2 := by nlinarith
  have hU_lo : (4 - h ^ 2) * (X * M) ≤ U := by dsimp [U]; linarith
  have hV_lo : (4 - h ^ 2) * (M * Z) ≤ V := by dsimp [V]; linarith
  have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_lo
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hden_ge : (4 - h ^ 2) * M * Real.sqrt (X * Z) ≤ Real.sqrt (U * V) := by
    have hsq : ((4 - h ^ 2) * M * Real.sqrt (X * Z)) ^ 2 ≤ U * V := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hXZ]
      have hprod : ((4 - h ^ 2) * (X * M)) * ((4 - h ^ 2) * (M * Z)) ≤ U * V :=
        mul_le_mul hU_lo hV_lo (by positivity) (by positivity)
      linarith [show ((4 - h ^ 2) ^ 2 * M ^ 2 * (X * Z)) =
        ((4 - h ^ 2) * (X * M)) * ((4 - h ^ 2) * (M * Z)) by ring]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ (4 - h ^ 2) * M * Real.sqrt (X * Z))] using
      Real.sqrt_le_sqrt hsq
  have hden_pos : 0 < Real.sqrt (U * V) := Real.sqrt_pos.mpr (mul_pos hU_pos hV_pos)
  have hef_le : e * f ≤ h ^ 2 * M * Real.sqrt (X * Z) := by
    have hmul : e * f ≤ (h * Real.sqrt (X * M)) * (h * Real.sqrt (M * Z)) :=
      mul_le_mul he hf hf0 (by positivity)
    have hrt : Real.sqrt (X * M) * Real.sqrt (M * Z) = M * Real.sqrt (X * Z) := by
      rw [← Real.sqrt_mul hXM, show X * M * (M * Z) = M ^ 2 * (X * Z) by ring,
        Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
    nlinarith
  have hW_lo : -2 * h * M * Real.sqrt (X * Z) ≤ W := by
    have h2mk : 2 * M * k ≤ 2 * h * M * Real.sqrt (X * Z) := by nlinarith
    have hef0 : 0 ≤ e * f := mul_nonneg he0 hf0
    dsimp [W]; linarith
  have hW_hi : W ≤ h ^ 2 * M * Real.sqrt (X * Z) := by
    have : 0 ≤ 2 * M * k := by positivity
    dsimp [W]; linarith
  refine ⟨hU_pos, hV_pos, ?_, ?_⟩
  · rw [show -2 * h / (4 - h ^ 2) = -(2 * h / (4 - h ^ 2)) by ring, le_div_iff₀ hden_pos]
    have hmul : -(2 * h / (4 - h ^ 2)) * Real.sqrt (U * V) ≤
        -(2 * h / (4 - h ^ 2)) * ((4 - h ^ 2) * M * Real.sqrt (X * Z)) := by
      nlinarith [div_nonneg (by linarith : 0 ≤ 2 * h) h4h.le]
    have hid : -(2 * h / (4 - h ^ 2)) * ((4 - h ^ 2) * M * Real.sqrt (X * Z)) =
        -2 * h * M * Real.sqrt (X * Z) := by field_simp [h4h.ne']
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hmul : h ^ 2 / (4 - h ^ 2) * ((4 - h ^ 2) * M * Real.sqrt (X * Z)) ≤
        h ^ 2 / (4 - h ^ 2) * Real.sqrt (U * V) :=
      mul_le_mul_of_nonneg_left hden_ge (div_nonneg (sq_nonneg h) h4h.le)
    have hid : h ^ 2 / (4 - h ^ 2) * ((4 - h ^ 2) * M * Real.sqrt (X * Z)) =
        h ^ 2 * M * Real.sqrt (X * Z) := by field_simp [h4h.ne']
    linarith

/-- Line partial-correlation estimate (`prop:line-bound`) in pencil coordinates for `A, O, P, B`. -/
theorem line_pencilChi_bounds {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    0 < pencilU ((ℓ + m) ^ q) (ℓ ^ q) (m ^ q) ∧
      0 < pencilV (n ^ q) ((m + n) ^ q) (m ^ q) ∧
      -2 * hq q / (4 - hq q ^ 2) ≤
        pencilChi ((ℓ + m) ^ q) (n ^ q) (ℓ ^ q) ((m + n) ^ q) ((ℓ + m + n) ^ q) (m ^ q) ∧
      pencilChi ((ℓ + m) ^ q) (n ^ q) (ℓ ^ q) ((m + n) ^ q) ((ℓ + m + n) ^ q) (m ^ q) ≤
        lambdaQ q := by
  have hq2 : q ≤ 2 := le_trans hq3 log2_three_lt_two.le
  set e := (ℓ + m) ^ q - ℓ ^ q - m ^ q
  set f := (m + n) ^ q - m ^ q - n ^ q
  set k := (ℓ + m + n) ^ q - (ℓ + m) ^ q - (m + n) ^ q + m ^ q
  have hU_eq : pencilU ((ℓ + m) ^ q) (ℓ ^ q) (m ^ q) = 4 * ℓ ^ q * m ^ q - e ^ 2 := by
    rw [pencilU_def]; simp only [e]; ring
  have hV_eq : pencilV (n ^ q) ((m + n) ^ q) (m ^ q) = 4 * m ^ q * n ^ q - f ^ 2 := by
    rw [pencilV_def]; simp only [f]; ring
  have hW_eq : pencilW ((ℓ + m) ^ q) (n ^ q) (ℓ ^ q) ((m + n) ^ q) ((ℓ + m + n) ^ q) (m ^ q) =
      e * f - 2 * m ^ q * k := by
    rw [pencilW_def]; simp only [e, f, k]; ring
  have he0 : 0 ≤ e := by linarith [Real.add_rpow_le_rpow_add hℓ.le hm.le hq1]
  have hf0 : 0 ≤ f := by linarith [Real.add_rpow_le_rpow_add hm.le hn.le hq1]
  obtain ⟨hk0, hk_up⟩ := line_mixedDiff_bounds hℓ hm hn hq1 hq2
  have he_le : e ≤ hq q * Real.sqrt (ℓ ^ q * m ^ q) := by
    rw [sqrt_rpow_mul_rpow hℓ.le hm.le]
    linarith [two_summand_ineq hℓ.le hm.le hq1 hq2]
  have hf_le : f ≤ hq q * Real.sqrt (m ^ q * n ^ q) := by
    rw [sqrt_rpow_mul_rpow hm.le hn.le]
    linarith [two_summand_ineq hm.le hn.le hq1 hq2]
  have hk_le : k ≤ hq q * Real.sqrt (ℓ ^ q * n ^ q) := by
    rw [sqrt_rpow_mul_rpow hℓ.le hn.le]
    linarith [two_summand_ineq hℓ.le hn.le hq1 hq2]
  obtain ⟨hU, hV, hlo, hhi⟩ := line_corr_algebra (Real.rpow_pos_of_pos hℓ q)
    (Real.rpow_pos_of_pos hm q) (Real.rpow_pos_of_pos hn q) (hq_nonneg hq1) (hq_le_one hq3)
    he0 hf0 hk0 he_le hf_le hk_le
  rw [← hU_eq] at hU; rw [← hV_eq] at hV
  refine ⟨hU, hV, ?_, ?_⟩
  · rw [pencilChi_def, hU_eq, hV_eq, hW_eq]; exact hlo
  · rw [pencilChi_def, hU_eq, hV_eq, hW_eq, lambdaQ_def]; exact hhi

/-- Line partial-correlation estimate (`prop:line-bound`) for `A, O, P, B` in order. -/
theorem line_partialCorr_bounds {X : Type*} [PseudoMetricSpace X] {A B P O : X}
    {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hAO : dist A O = ℓ) (hOP : dist O P = m) (hPB : dist P B = n)
    (hAP : dist A P = ℓ + m) (hOB : dist O B = m + n) (hAB : dist A B = ℓ + m + n) :
    -2 * hq q / (4 - hq q ^ 2) ≤ partialCorr dist q A B P O ∧
      partialCorr dist q A B P O ≤ lambdaQ q := by
  obtain ⟨hU, hV, hlo, hhi⟩ := line_pencilChi_bounds hℓ hm hn hq1 hq3
  have hPO : 0 < dist P O := by rw [dist_comm, hOP]; exact hm
  have hU' : 0 ≤ pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) := by
    rw [dist_comm P A, dist_comm O A, dist_comm P O, hAP, hAO, hOP]; exact hU.le
  have hV' : 0 ≤ pencilV (dist P B ^ q) (dist O B ^ q) (dist P O ^ q) := by
    rw [dist_comm P O, hPB, hOB, hOP]; exact hV.le
  rw [partialCorr_eq_pencilChi (by linarith) hPO hU' hV', dist_comm P A, dist_comm O A,
    dist_comm P O, hAP, hAO, hOP, hPB, hOB, hAB]
  exact ⟨hlo, hhi⟩

/-- Line partial-correlation estimate (`prop:line-bound`) for `A, P, O, B` in order. -/
theorem line_partialCorr_bounds_APOB {X : Type*} [PseudoMetricSpace X] {A B P O : X}
    {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hAP : dist A P = ℓ) (hPO : dist P O = m) (hOB : dist O B = n)
    (hAO : dist A O = ℓ + m) (hPB : dist P B = m + n) (hAB : dist A B = ℓ + m + n) :
    -2 * hq q / (4 - hq q ^ 2) ≤ partialCorr dist q A B P O ∧
      partialCorr dist q A B P O ≤ lambdaQ q := by
  rw [partialCorr_symm]
  exact line_partialCorr_bounds hn hm hℓ hq1 hq3 (by rw [dist_comm, hOB]) (by rw [dist_comm, hPO])
    (by rw [dist_comm, hAP]) (by rw [dist_comm, hPB]; ring) (by rw [dist_comm, hAO]; ring)
    (by rw [dist_comm, hAB]; ring)

/-- Line partial-correlation estimate (`prop:line-bound`) in pencil coordinates for `O, A, P, B`. -/
theorem line_pencilChi_bounds_OAPB {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    0 < pencilU (m ^ q) (ℓ ^ q) ((ℓ + m) ^ q) ∧
      0 < pencilV (n ^ q) ((ℓ + m + n) ^ q) ((ℓ + m) ^ q) ∧
      -2 * hq q / (4 - hq q ^ 2) ≤
        pencilChi (m ^ q) (n ^ q) (ℓ ^ q) ((ℓ + m + n) ^ q) ((m + n) ^ q) ((ℓ + m) ^ q) ∧
      pencilChi (m ^ q) (n ^ q) (ℓ ^ q) ((ℓ + m + n) ^ q) ((m + n) ^ q) ((ℓ + m) ^ q) ≤
        lambdaQ q := by
  set ℓ' := ℓ / (m * (ℓ + m))
  set m' := 1 / (ℓ + m)
  set n' := 1 / n
  have hℓ' : 0 < ℓ' := by positivity
  have hm' : 0 < m' := by positivity
  have hn' : 0 < n' := by positivity
  have hm0 : m ≠ 0 := hm.ne'
  have hℓm0 : ℓ + m ≠ 0 := by linarith
  have hn0 : n ≠ 0 := hn.ne'
  have h1 : ℓ' + m' = m⁻¹ := by simp only [ℓ', m']; field_simp [hm0, hℓm0]
  have h2 : m' + n' = (ℓ + m + n) / (n * (ℓ + m)) := by
    simp only [m', n']; field_simp [hℓm0, hn0]; ring
  have h3 : ℓ' + m' + n' = (m + n) / (m * n) := by
    rw [h1]; simp only [n']; field_simp [hm0, hn0]; ring
  have hinv := pencilChi_inversion (Real.rpow_pos_of_pos hm q) (Real.rpow_pos_of_pos hn q)
    (Real.rpow_pos_of_pos (by linarith : 0 < ℓ + m) q)
    (A := ℓ ^ q) (B := (ℓ + m + n) ^ q) (S := (m + n) ^ q)
  have hA' : ℓ ^ q / (m ^ q * (ℓ + m) ^ q) = ℓ' ^ q := by
    simp only [ℓ']; rw [Real.div_rpow hℓ.le (by positivity), Real.mul_rpow hm.le (by positivity)]
  have hB' : (ℓ + m + n) ^ q / (n ^ q * (ℓ + m) ^ q) = (m' + n') ^ q := by
    rw [h2, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hn.le (by positivity)]
  have hS' : (m + n) ^ q / (m ^ q * n ^ q) = (ℓ' + m' + n') ^ q := by
    rw [h3, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hm.le hn.le]
  have hY' : (m ^ q)⁻¹ = (ℓ' + m') ^ q := by
    rw [h1, Real.inv_rpow hm.le]
  have hZ' : (n ^ q)⁻¹ = n' ^ q := by simp only [n', one_div, Real.inv_rpow hn.le]
  have hlm_nn : 0 ≤ ℓ + m := by linarith
  have hR' : ((ℓ + m) ^ q)⁻¹ = m' ^ q := by simp only [m', one_div, Real.inv_rpow hlm_nn]
  obtain ⟨hU', hV', hlo', hhi'⟩ := line_pencilChi_bounds hℓ' hm' hn' hq1 hq3
  rw [← hY', ← hZ', ← hA', ← hB', ← hS', ← hR', hinv] at hlo' hhi'
  have hU_eq : pencilU (m ^ q) (ℓ ^ q) ((ℓ + m) ^ q) =
      ((ℓ + m) ^ q * m ^ q) ^ 2 * pencilU ((ℓ' + m') ^ q) (ℓ' ^ q) (m' ^ q) := by
    rw [← hY', ← hA', ← hR', pencilU_def, pencilU_def]
    have hm_ne : m ^ q ≠ 0 := (Real.rpow_pos_of_pos hm q).ne'
    have hlm_ne : (ℓ + m) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by linarith) q).ne'
    field_simp [hm_ne, hlm_ne]; ring
  have hV_eq : pencilV (n ^ q) ((ℓ + m + n) ^ q) ((ℓ + m) ^ q) =
      ((ℓ + m) ^ q * n ^ q) ^ 2 * pencilV (n' ^ q) ((m' + n') ^ q) (m' ^ q) := by
    rw [← hZ', ← hB', ← hR', pencilV_def, pencilV_def]
    have hn_ne : n ^ q ≠ 0 := (Real.rpow_pos_of_pos hn q).ne'
    have hlm_ne : (ℓ + m) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by linarith) q).ne'
    field_simp [hn_ne, hlm_ne]; ring
  refine ⟨by rw [hU_eq]; positivity, by rw [hV_eq]; positivity, hlo', hhi'⟩

/-- Line partial-correlation estimate (`prop:line-bound`) for `O, A, P, B` in order. -/
theorem line_partialCorr_bounds_OAPB {X : Type*} [PseudoMetricSpace X] {A B P O : X}
    {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hOA : dist O A = ℓ) (hAP : dist A P = m) (hPB : dist P B = n)
    (hOP : dist O P = ℓ + m) (hAB : dist A B = m + n) (hOB : dist O B = ℓ + m + n) :
    -2 * hq q / (4 - hq q ^ 2) ≤ partialCorr dist q A B P O ∧
      partialCorr dist q A B P O ≤ lambdaQ q := by
  obtain ⟨hU, hV, hlo, hhi⟩ := line_pencilChi_bounds_OAPB hℓ hm hn hq1 hq3
  have hPO : 0 < dist P O := by rw [dist_comm, hOP]; linarith
  have hU' : 0 ≤ pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) := by
    rw [dist_comm P A, dist_comm P O, hAP, hOA, hOP]; exact hU.le
  have hV' : 0 ≤ pencilV (dist P B ^ q) (dist O B ^ q) (dist P O ^ q) := by
    rw [dist_comm P O, hPB, hOB, hOP]; exact hV.le
  rw [partialCorr_eq_pencilChi (by linarith) hPO hU' hV', dist_comm P A, dist_comm P O,
    hAP, hOA, hOP, hPB, hOB, hAB]
  exact ⟨hlo, hhi⟩

/-- Line partial-correlation estimate (`prop:line-bound`) for `A, P, B, O` in order. -/
theorem line_partialCorr_bounds_APBO {X : Type*} [PseudoMetricSpace X] {A B P O : X}
    {ℓ m n q : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hAP : dist A P = ℓ) (hPB : dist P B = m) (hBO : dist B O = n)
    (hAB : dist A B = ℓ + m) (hPO : dist P O = m + n) (hAO : dist A O = ℓ + m + n) :
    -2 * hq q / (4 - hq q ^ 2) ≤ partialCorr dist q A B P O ∧
      partialCorr dist q A B P O ≤ lambdaQ q := by
  rw [partialCorr_symm]
  exact line_partialCorr_bounds_OAPB hn hm hℓ hq1 hq3 (by rw [dist_comm, hBO])
    (by rw [dist_comm, hPB]) (by rw [dist_comm, hAP]) (by rw [dist_comm, hPO]; ring)
    (by rw [dist_comm, hAB]; ring) (by rw [dist_comm, hAO]; ring)

/-- Endpoint constant comparisons `\eqref{eq:endpoint-constant-comparison}` for `0 ≤ h ≤ 1`. -/
theorem endpoint_constant_comparisons {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    h / (2 - h) ≤ (1 + 2 * h) / 3 ∧
      2 * h / (4 - h ^ 2) < (1 + 2 * h) / 3 ∧
      h ^ 2 / (4 - h ^ 2) ≤ 1 / 3 ∧
      (1 / 3 : ℝ) ≤ (1 + 2 * h) / 3 ∧
      (h < 1 → h / (2 - h) < (1 + 2 * h) / 3) := by
  have h2 : 0 < 2 - h := by linarith
  have h4 : 0 < 4 - h ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, by linarith, fun hh_lt ↦ ?_⟩
  · rw [div_le_div_iff₀ h2 (by norm_num)]; nlinarith
  · rw [div_lt_div_iff₀ h4 (by norm_num)]
    have hdiff : (1 + 2 * h) * (4 - h ^ 2) - 2 * h * 3 = 2 * (1 - h ^ 2) * h + (4 - h ^ 2) := by
      ring
    have h1h : 0 ≤ 1 - h ^ 2 := by nlinarith
    have hp : 0 ≤ 2 * (1 - h ^ 2) * h := mul_nonneg (by positivity) hh0
    linarith
  · rw [div_le_div_iff₀ h4 (by norm_num)]; nlinarith
  · rw [div_lt_div_iff₀ h2 (by norm_num)]; nlinarith

theorem star_const_qstar_gt_neg_half : -(1 / 2 : ℝ) < -hq qstar / (2 - hq qstar) := by
  rw [hq_qstar]; norm_num

theorem line_const_qstar_gt_neg_half :
    -(1 / 2 : ℝ) < -2 * hq qstar / (4 - hq qstar ^ 2) := by
  rw [hq_qstar]; norm_num

end Papers.arxiv_2608_20606
