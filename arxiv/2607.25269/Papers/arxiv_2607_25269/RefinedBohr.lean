module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nabadwip Sarkar and Pradip Das, "Improved Bohr inequalities involving Fréchet derivatives
associated with Holomorphic mappings in Banach spaces", arXiv:2607.25269,
https://arxiv.org/abs/2607.25269. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2607_25269.Auxiliary
public import Papers.arxiv_2607_25269.Radii

import PaperLib.Analysis.Complex.BoundarySchwarz.HigherOrder
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Refined Bohr Inequalities Involving First and Second Fréchet Derivatives

Proves the refined Banach-space Bohr inequalities involving first and second Fréchet derivatives
and weighted homogeneous Taylor polynomial tails from Sarkar--Das (`arXiv:2607.25269`), the
radial limit of the second Bohr operator along `Papers.arxiv_2607_25269.extremalMapTwo` as
`b → 1⁻`, explicit extension bounds strictly beyond `Papers.arxiv_2607_25269.bohrRadiusOne 1 1`
(`289 / 1000`) and `Papers.arxiv_2607_25269.bohrRadiusTwo 1 1` (`398 / 1000`) via
Dieudonné--Schwarz quotients, and unit-disc specializations (`E = ℂ`, `m = k = 1`, `μ = id`).

## Main declarations

* `Papers.arxiv_2607_25269.refinedBohrSumOne_le_one`: first refined Banach-space Bohr inequality
  on `‖z‖ ≤ bohrRadiusOne m k`.
* `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one`,
  `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one_of_le_bohrRadiusOne`,
  `Papers.arxiv_2607_25269.tendsto_refinedBohrSumTwo_extremalMapTwo_one`: second refined
  Banach-space Bohr inequality on `‖z‖ ≤ bohrRadiusTwo m k`, corollary on `bohrRadiusOne m k`,
  and left-hand radial limit `1` as `b → 1⁻`.
* `Papers.arxiv_2607_25269.refinedBohrSumOne_le_one_at_289_div_1000`,
  `Papers.arxiv_2607_25269.not_sharp_bohrRadiusOne_one_one`,
  `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one_at_398_div_1000`,
  `Papers.arxiv_2607_25269.not_sharp_bohrRadiusTwo_one_one`: persistence strictly beyond
  `bohrRadiusOne 1 1` and `bohrRadiusTwo 1 1`.
* `Papers.arxiv_2607_25269.refinedBohrSumOne_id_apply_complex`,
  `Papers.arxiv_2607_25269.refinedBohrSumTwo_id_apply_complex`,
  `Papers.arxiv_2607_25269.refinedBohrSumOne_id_le_one_complex`,
  `Papers.arxiv_2607_25269.refinedBohrSumOne_id_le_one_complex_at_289_div_1000`,
  `Papers.arxiv_2607_25269.refinedBohrSumTwo_id_le_one_complex`,
  `Papers.arxiv_2607_25269.refinedBohrSumTwo_id_le_one_complex_at_398_div_1000`: unit-disc
  specializations.

## Source correspondence

* `Banach_4_S_file_.tex` (v2):
  - Theorem 3.1: `refinedBohrSumOne_le_one`, `refinedBohrSumOne_le_one_at_289_div_1000`,
    `not_sharp_bohrRadiusOne_one_one`.
  - Theorem 3.2: `refinedBohrSumTwo_le_one`, `refinedBohrSumTwo_le_one_of_le_bohrRadiusOne`,
    `tendsto_refinedBohrSumTwo_extremalMapTwo_one`, `refinedBohrSumTwo_le_one_at_398_div_1000`,
    `not_sharp_bohrRadiusTwo_one_one`.
  - Remarks following Theorems 3.1 and 3.2: `refinedBohrSumOne_id_apply_complex`,
    `refinedBohrSumTwo_id_apply_complex`, `refinedBohrSumOne_id_le_one_complex`,
    `refinedBohrSumOne_id_le_one_complex_at_289_div_1000`, `refinedBohrSumTwo_id_le_one_complex`,
    `refinedBohrSumTwo_id_le_one_complex_at_398_div_1000`.
-/

public section

namespace Papers.arxiv_2607_25269

open Complex Filter Metric Set
open scoped BigOperators ContDiff Topology

/-! ### 1. First refined Banach-space Bohr inequality -/

section FirstRefinedBohr

private noncomputable def phiOne (m k : ℕ) (x r : ℝ) : ℝ :=
  -(1 - r ^ k) * (1 - r ^ m) ^ 2 * (1 + x * r ^ m) + (1 + x) * r ^ m * (1 - r ^ k) +
    (1 + x) * r ^ (3 * k) * (1 - r ^ m) * (1 + x * r ^ m) ^ 2

private lemma phiOne_le_bohrPolyOne {m k : ℕ} {x r : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    phiOne m k x r ≤ bohrPolyOne m k r := by
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hdiff : bohrPolyOne m k r - phiOne m k x r =
      (1 - x) * ((1 - r ^ k) * (r ^ m) ^ 2 * (2 - r ^ m) + r ^ (3 * k) * (1 - r ^ m) *
        ((1 + r ^ m) ^ 2 + (1 + x) * (2 + (1 + x) * r ^ m) * r ^ m)) := by
    rw [bohrPolyOne_apply, phiOne, show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm, pow_mul],
      show r ^ (3 * m) = (r ^ m) ^ 3 by rw [mul_comm, pow_mul]]
    ring
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1rk : 0 ≤ 1 - r ^ k := sub_nonneg.mpr hrk1.le
  have h2rm : 0 ≤ 2 - r ^ m := by linarith
  have h1rm : 0 ≤ 1 - r ^ m := sub_nonneg.mpr hrm1.le
  have hnn : 0 ≤ bohrPolyOne m k r - phiOne m k x r := by rw [hdiff]; positivity
  linarith

/-- **First refined Banach-space Bohr inequality**: for a holomorphic mapping `F : E → ℂ` on the
open unit ball `Metric.ball (0 : E) 1` of a complex Banach space `E` taking values in
`Metric.closedBall (0 : ℂ) 1`, and Banach Schwarz mappings `μ_m, μ_k : E → E` with zeros at `0` of
orders `m ≥ 1` and `k ≥ 1`, `Papers.arxiv_2607_25269.refinedBohrSumOne F μ_m μ_k k z ≤ 1` whenever
`‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusOne m k`. -/
theorem refinedBohrSumOne_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ_m μ_k : E → E} (hμ_m : IsBanachSchwarzMap μ_m) (hμ_k : IsBanachSchwarzMap μ_k)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hord_m : HasZeroOrderAt μ_m m)
    (hord_k : HasZeroOrderAt μ_k k) {z : E} (hz : ‖z‖ ≤ bohrRadiusOne m k) :
    refinedBohrSumOne F μ_m μ_k k z ≤ 1 := by
  let r : ℝ := ‖z‖; let x : ℝ := ‖F 0‖; let t : ℝ := ‖F (μ_m z)‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_aux : r < bohrRadiusOneAux m := hz.trans_lt (bohrRadiusOne_lt_bohrRadiusOneAux hm hk)
  have hr1 : r < 1 := hz.trans_lt (bohrRadiusOne_lt_one hm hk)
  have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr hr1
  have hx0 : 0 ≤ x := norm_nonneg (F 0)
  have hx1 : x ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps (Metric.mem_ball_self zero_lt_one))
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht : t ≤ (x + r ^ m) / (1 + x * r ^ m) :=
    norm_apply_schwarz_le hF_diff hF_maps hμ_m hord_m hz_ball
  have hderiv := deriv_one_two_diag_le_of_mapsTo_ball hF_diff hF_maps hμ_m hm hord_m hz_ball
  have htail := refinedBohrTail_le hF_diff hF_maps hμ_k hk hord_k hz_ball
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have haux : 0 ≤ bohrAuxPolyOne m r := bohrAuxPolyOne_nonneg_of_le hm hr0 hr_aux.le
  let lam : ℝ := r ^ m / ((1 - r ^ m) ^ 2 * (1 + r ^ m))
  have hden_lam : 0 < (1 - r ^ m) ^ 2 * (1 + r ^ m) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hrm1)) (by linarith)
  have hlam_le : lam ≤ 1 / 2 := by
    dsimp only [lam]; rw [div_le_div_iff₀ hden_lam two_pos]
    have hid : 1 * ((1 - r ^ m) ^ 2 * (1 + r ^ m)) - r ^ m * 2 = bohrAuxPolyOne m r := by
      rw [bohrAuxPolyOne_apply, show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm, pow_mul],
        show r ^ (3 * m) = (r ^ m) ^ 3 by rw [mul_comm, pow_mul]]; ring
    linarith
  let t₀ : ℝ := (x + r ^ m) / (1 + x * r ^ m)
  have h1xrm : 0 < 1 + x * r ^ m := by positivity
  have ht₀_le_one : t₀ ≤ 1 := (div_le_one h1xrm).mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hrm1.le)])
  have hmono : t + (1 - t ^ 2) * lam ≤ t₀ + (1 - t₀ ^ 2) * lam := by
    have hdiff : (t₀ + (1 - t₀ ^ 2) * lam) - (t + (1 - t ^ 2) * lam) =
        (t₀ - t) * (1 - lam * (t + t₀)) := by ring
    have htt₀_nn : 0 ≤ t + t₀ := add_nonneg ht0 (ht0.trans ht)
    have hlam_nn : 0 ≤ lam := div_nonneg hrm0 hden_lam.le
    linarith [mul_nonneg (sub_nonneg.mpr ht) (by nlinarith : 0 ≤ 1 - lam * (t + t₀))]
  have h1rk_pos : 0 < 1 - r ^ k := sub_pos.mpr hrk1
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr hrm1
  have halg : t₀ + (1 - t₀ ^ 2) * lam + (1 - x ^ 2) * r ^ (3 * k) / (1 - r ^ k) - 1 =
      (1 - x) * phiOne m k x r / ((1 - r ^ k) * (1 - r ^ m) * (1 + x * r ^ m) ^ 2) := by
    dsimp only [t₀, lam, phiOne]
    field_simp [h1xrm.ne', h1rm_pos.ne', (by linarith : 1 + r ^ m ≠ 0), h1rk_pos.ne']; ring
  have hphi_le : phiOne m k x r ≤ 0 :=
    (phiOne_le_bohrPolyOne hx0 hx1 hr0 hr1 hm hk).trans (bohrPolyOne_nonpos_of_le hm hk hr0 hz)
  have hrhs_le := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) hphi_le)
    (by positivity : 0 ≤ (1 - r ^ k) * (1 - r ^ m) * (1 + x * r ^ m) ^ 2)
  rw [refinedBohrSumOne_apply]
  dsimp only [r, x, t, lam] at hmono halg hrhs_le
  linarith

end FirstRefinedBohr

/-! ### 2. Second refined Banach-space Bohr inequality and extremal radial limit -/

section SecondRefinedBohr

/-- **Second refined Banach-space Bohr inequality**: for a holomorphic mapping `F : E → ℂ` on
`Metric.ball (0 : E) 1` of a complex Banach space `E` taking values in
`Metric.closedBall (0 : ℂ) 1`, and Banach Schwarz mappings `μ_m, μ_k : E → E` with zeros at `0` of
orders `m ≥ 1` and `k ≥ 1`, `Papers.arxiv_2607_25269.refinedBohrSumTwo F μ_m μ_k k z ≤ 1` whenever
`‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusTwo m k`. -/
theorem refinedBohrSumTwo_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ_m μ_k : E → E} (hμ_m : IsBanachSchwarzMap μ_m) (hμ_k : IsBanachSchwarzMap μ_k)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hord_m : HasZeroOrderAt μ_m m)
    (hord_k : HasZeroOrderAt μ_k k) {z : E} (hz : ‖z‖ ≤ bohrRadiusTwo m k) :
    refinedBohrSumTwo F μ_m μ_k k z ≤ 1 := by
  let r : ℝ := ‖z‖; let x : ℝ := ‖F 0‖; let t : ℝ := ‖F (μ_m z)‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_aux : r < bohrRadiusTwoAux m := hz.trans_lt (bohrRadiusTwo_lt_bohrRadiusTwoAux hm hk)
  have hr1 : r < 1 := hz.trans_lt (bohrRadiusTwo_lt_one hm hk)
  have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr hr1
  have hx0 : 0 ≤ x := norm_nonneg (F 0)
  have hx1 : x ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps (Metric.mem_ball_self zero_lt_one))
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht : t ≤ (x + r ^ m) / (1 + x * r ^ m) :=
    norm_apply_schwarz_le hF_diff hF_maps hμ_m hord_m hz_ball
  have hderiv := deriv_one_two_diag_le_of_mapsTo_ball hF_diff hF_maps hμ_m hm hord_m hz_ball
  have htail := refinedBohrTail_le hF_diff hF_maps hμ_k hk hord_k hz_ball
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have haux : 0 ≤ bohrAuxPolyTwo m r := bohrAuxPolyTwo_nonneg_of_le hm hr0 hr_aux.le
  let lam : ℝ := r ^ m / ((1 - r ^ m) ^ 2 * (1 + r ^ m))
  have hden_lam : 0 < (1 - r ^ m) ^ 2 * (1 + r ^ m) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hrm1)) (by linarith)
  have hlam_le : lam ≤ 1 := by
    dsimp only [lam]; rw [div_le_one hden_lam]
    have hid : (1 - r ^ m) ^ 2 * (1 + r ^ m) - r ^ m = bohrAuxPolyTwo m r := by
      rw [bohrAuxPolyTwo_apply, show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm, pow_mul],
        show r ^ (3 * m) = (r ^ m) ^ 3 by rw [mul_comm, pow_mul]]; ring
    linarith
  let t₀ : ℝ := (x + r ^ m) / (1 + x * r ^ m)
  have h1xrm : 0 < 1 + x * r ^ m := by positivity
  have hmono : t ^ 2 + (1 - t ^ 2) * lam ≤ t₀ ^ 2 + (1 - t₀ ^ 2) * lam := by
    have hdiff : (t₀ ^ 2 + (1 - t₀ ^ 2) * lam) - (t ^ 2 + (1 - t ^ 2) * lam) =
        (1 - lam) * (t₀ - t) * (t₀ + t) := by ring
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam_le) (sub_nonneg.mpr ht))
      (add_nonneg (ht0.trans ht) ht0)]
  let G₂ : ℝ := -(1 - r ^ (2 * m)) * (1 - r ^ m) * (1 - r ^ k) + r ^ m * (1 - r ^ k) +
    r ^ (3 * k) * (1 + x * r ^ m) ^ 2 * (1 - r ^ m)
  have h1rk_pos : 0 < 1 - r ^ k := sub_pos.mpr hrk1
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr hrm1
  have halg : t₀ ^ 2 + (1 - t₀ ^ 2) * lam + (1 - x ^ 2) * r ^ (3 * k) / (1 - r ^ k) - 1 =
      (1 - x ^ 2) * G₂ / ((1 - r ^ k) * (1 - r ^ m) * (1 + x * r ^ m) ^ 2) := by
    dsimp only [t₀, lam, G₂]; rw [show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp [h1xrm.ne', h1rm_pos.ne', (by linarith : 1 + r ^ m ≠ 0), h1rk_pos.ne']; ring
  have hG₂_le : G₂ ≤ bohrPolyTwo m k r := by
    dsimp only [G₂]; rw [bohrPolyTwo_apply]
    have hsq : (1 + x * r ^ m) ^ 2 ≤ (1 + r ^ m) ^ 2 := pow_le_pow_left₀ h1xrm.le (by nlinarith) 2
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (pow_nonneg hr0 (3 * k))) h1rm_pos.le]
  have hG₂_nonpos : G₂ ≤ 0 := hG₂_le.trans (bohrPolyTwo_nonpos_of_le hm hk hr0 hz)
  have hrhs_le := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by nlinarith : 0 ≤ 1 - x ^ 2) hG₂_nonpos)
    (by positivity : 0 ≤ (1 - r ^ k) * (1 - r ^ m) * (1 + x * r ^ m) ^ 2)
  rw [refinedBohrSumTwo_apply]
  dsimp only [r, x, t, lam] at hmono halg hrhs_le
  linarith

/-- Corollary on the smaller first Bohr radius:
`Papers.arxiv_2607_25269.refinedBohrSumTwo F μ_m μ_k k z ≤ 1` whenever
`‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusOne m k`. -/
theorem refinedBohrSumTwo_le_one_of_le_bohrRadiusOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ_m μ_k : E → E} (hμ_m : IsBanachSchwarzMap μ_m) (hμ_k : IsBanachSchwarzMap μ_k)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hord_m : HasZeroOrderAt μ_m m)
    (hord_k : HasZeroOrderAt μ_k k) {z : E} (hz : ‖z‖ ≤ bohrRadiusOne m k) :
    refinedBohrSumTwo F μ_m μ_k k z ≤ 1 :=
  refinedBohrSumTwo_le_one hF_diff hF_maps hμ_m hμ_k hm hk hord_m hord_k
    (hz.trans (bohrRadiusOne_lt_bohrRadiusTwo hm hk).le)

/-- Radial limit `lim_{b → 1⁻} refinedBohrSumTwo (extremalMapTwo b ℓ) ... = 1` for every
`r ∈ (0, 1)` along a unit vector `z₀` and norm-attaining functional `ℓ` with `ℓ z₀ = 1` and
`‖ℓ‖ ≤ 1`. -/
theorem tendsto_refinedBohrSumTwo_extremalMapTwo_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z₀ : E} (hz₀ : ‖z₀‖ = 1) {ℓ : E →L[ℂ] ℂ} (hℓz : ℓ z₀ = 1) (hℓ : ‖ℓ‖ ≤ 1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (fun b : ℝ ↦
      refinedBohrSumTwo (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m)
        (extremalSchwarzMap ℓ k) k ((r : ℂ) • z₀)) (𝓝[<] 1) (𝓝 1) := by
  let g : ℝ → ℝ := fun b ↦
    ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 + (1 - b ^ 2) * r ^ m / (1 - b * r ^ m) ^ 2 +
      b * (1 - b ^ 2) * r ^ (2 * m) / (1 - b * r ^ m) ^ 3 +
      (1 - b ^ 2) * b ^ 2 * r ^ (3 * k) / (1 - b * r ^ k) +
      (1 - b ^ 2) ^ 2 * r ^ (3 * k) / (1 - r ^ k) +
      (1 / (1 + b) + r ^ k / (1 - r ^ k)) *
        ((1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k) / (1 - b ^ 2 * r ^ (2 * k)))
  have hrm1 : 0 < 1 - (1 : ℝ) * r ^ m := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : m ≠ 0)]
  have hrk1 : 0 < 1 - (1 : ℝ) * r ^ k := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : k ≠ 0)]
  have hr2k1 : 0 < 1 - (1 : ℝ) ^ 2 * r ^ (2 * k) := by
    linarith [pow_lt_one₀ hr0.le hr1 (by omega : 2 * k ≠ 0)]
  have hcont : ContinuousAt g 1 := by dsimp only [g]; fun_prop (disch := positivity)
  have hg1 : g 1 = 1 := by dsimp only [g]; simp [div_self (by linarith : 1 - r ^ m ≠ 0)]
  have hlim_g : Filter.Tendsto g (𝓝[<] 1) (𝓝 1) := by
    have h := (hcont.continuousWithinAt (s := Set.Iio 1)).tendsto
    rwa [hg1] at h
  have hioo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hb ↦ ⟨hb.1, hb.2⟩⟩
  refine hlim_g.congr' ?_
  filter_upwards [hioo] with b hb
  exact (refinedBohrSumTwo_extremalMapTwo hb.1.le hb.2 hr0.le hr1 hm hk hz₀ hℓz hℓ).symm

end SecondRefinedBohr

/-! ### 3. Extension bounds strictly beyond `bohrRadiusOne 1 1` and `bohrRadiusTwo 1 1` -/

section Counterproofs

private lemma cubic_sub_sq_le_max_endpoints {K M y₁ y y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (h₁ : y₁ ≤ y) (h₂ : y ≤ y₂) (hK : 0 ≤ K) :
    K * y ^ 3 - M * y ^ 2 ≤ max (K * y₁ ^ 3 - M * y₁ ^ 2) (K * y₂ ^ 3 - M * y₂ ^ 2) := by
  rcases eq_or_lt_of_le h₁ with rfl | hlt₁
  · exact le_max_left _ _
  rcases eq_or_lt_of_le h₂ with rfl | hlt₂
  · exact le_max_right _ _
  by_contra! h
  obtain ⟨hl, hr⟩ := max_lt_iff.mp h
  have hf₁ : K * y ^ 3 - M * y ^ 2 - (K * y₁ ^ 3 - M * y₁ ^ 2) =
      (y - y₁) * (K * (y ^ 2 + y * y₁ + y₁ ^ 2) - M * (y + y₁)) := by ring
  have hf₂ : K * y₂ ^ 3 - M * y₂ ^ 2 - (K * y ^ 3 - M * y ^ 2) =
      (y₂ - y) * (K * (y₂ ^ 2 + y₂ * y + y ^ 2) - M * (y₂ + y)) := by ring
  have hs₁ : 0 < K * (y ^ 2 + y * y₁ + y₁ ^ 2) - M * (y + y₁) :=
    (mul_pos_iff_of_pos_left (sub_pos.mpr hlt₁)).mp (by linarith)
  have hs₂ : K * (y₂ ^ 2 + y₂ * y + y ^ 2) - M * (y₂ + y) < 0 := by nlinarith [sub_pos.mpr hlt₂]
  have hid : ((y₂ ^ 2 + y₂ * y + y ^ 2) * (y + y₁) - (y ^ 2 + y * y₁ + y₁ ^ 2) * (y₂ + y)) =
      (y₂ - y₁) * (y₂ * y + y₁ * y + y₂ * y₁) := by ring
  have hcross : 0 ≤ K * ((y₂ ^ 2 + y₂ * y + y ^ 2) * (y + y₁) -
      (y ^ 2 + y * y₁ + y₁ ^ 2) * (y₂ + y)) := by
    rw [hid]
    have hy_pos : 0 < y := hy₁.trans_lt hlt₁
    have hy₂_pos : 0 < y₂ := hy_pos.trans hlt₂
    exact mul_nonneg hK (mul_nonneg (by linarith) (by positivity))
  nlinarith [mul_pos hs₁ (by linarith : 0 < y₂ + y),
    mul_neg_of_neg_of_pos hs₂ (by linarith : 0 < y + y₁)]

private lemma deg4_nonpos_of_bernstein {a₀ a₁ a₂ a₃ a₄ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb₀ : a₀ ≤ 0) (hb₁ : 4 * a₀ + a₁ ≤ 0) (hb₂ : 6 * a₀ + 3 * a₁ + a₂ ≤ 0)
    (hb₃ : 4 * a₀ + 3 * a₁ + 2 * a₂ + a₃ ≤ 0) (hb₄ : a₀ + a₁ + a₂ + a₃ + a₄ ≤ 0) :
    a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4 ≤ 0 := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hid : a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4 =
      a₀ * (1 - s) ^ 4 + (4 * a₀ + a₁) * (s * (1 - s) ^ 3) +
        (6 * a₀ + 3 * a₁ + a₂) * (s ^ 2 * (1 - s) ^ 2) +
        (4 * a₀ + 3 * a₁ + 2 * a₂ + a₃) * (s ^ 3 * (1 - s)) +
        (a₀ + a₁ + a₂ + a₃ + a₄) * s ^ 4 := by ring
  rw [hid]
  linarith [mul_nonpos_of_nonpos_of_nonneg hb₀ (by positivity : 0 ≤ (1 - s) ^ 4),
    mul_nonpos_of_nonpos_of_nonneg hb₁ (by positivity : 0 ≤ s * (1 - s) ^ 3),
    mul_nonpos_of_nonpos_of_nonneg hb₂ (by positivity : 0 ≤ s ^ 2 * (1 - s) ^ 2),
    mul_nonpos_of_nonpos_of_nonneg hb₃ (by positivity : 0 ≤ s ^ 3 * (1 - s)),
    mul_nonpos_of_nonpos_of_nonneg hb₄ (by positivity : 0 ≤ s ^ 4)]

private noncomputable def dieudonneA (r s : ℝ) : ℝ := s + r * (1 - s ^ 2) / (1 - r ^ 2)
private noncomputable def dieudonneB (r s : ℝ) : ℝ := 2 * (1 - s ^ 2) / ((1 - r) ^ 2 * (1 + r))
private noncomputable def dieudonneM (c r s : ℝ) : ℝ :=
  c * (1 - r ^ 2 * s ^ 2) - r * dieudonneA r s - (1 / 2) * r ^ 2 * dieudonneB r s
private noncomputable def dieudonneK (r s : ℝ) : ℝ := r ^ 2 * (dieudonneA r s) ^ 2

private lemma dieudonne_mono {c ρ r s : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r)
    (hr1 : r < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dieudonneK ρ s ≤ dieudonneK r s ∧ dieudonneM c r s ≤ dieudonneM c ρ s := by
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hρ2_le : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ0 hρr 2
  have hA_nn : 0 ≤ dieudonneA ρ s := by
    have : 0 < 1 - ρ ^ 2 := by linarith
    dsimp only [dieudonneA]; positivity
  have hA_le : dieudonneA ρ s ≤ dieudonneA r s := by
    dsimp only [dieudonneA]
    have hfrac : ρ * (1 - s ^ 2) / (1 - ρ ^ 2) ≤ r * (1 - s ^ 2) / (1 - r ^ 2) :=
      div_le_div₀ (mul_nonneg (hρ0.trans hρr) hs2) (mul_le_mul_of_nonneg_right hρr hs2)
        hr2_pos (by linarith)
    linarith
  have hK_le : dieudonneK ρ s ≤ dieudonneK r s :=
    mul_le_mul hρ2_le (pow_le_pow_left₀ hA_nn hA_le 2) (sq_nonneg _) (sq_nonneg r)
  have hB_le : dieudonneB ρ s ≤ dieudonneB r s := by
    dsimp only [dieudonneB]
    have hden_r : 0 < (1 - r) ^ 2 * (1 + r) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have hden_le : (1 - r) ^ 2 * (1 + r) ≤ (1 - ρ) ^ 2 * (1 + ρ) := by
      have hmul : (1 - r) * (1 - r ^ 2) ≤ (1 - ρ) * (1 - ρ ^ 2) :=
        mul_le_mul (by linarith) (by linarith) hr2_pos.le (by linarith)
      linarith [show (1 - r) * (1 - r ^ 2) = (1 - r) ^ 2 * (1 + r) by ring,
        show (1 - ρ) * (1 - ρ ^ 2) = (1 - ρ) ^ 2 * (1 + ρ) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden_r hden_le
  have hM_le : dieudonneM c r s ≤ dieudonneM c ρ s := by
    dsimp only [dieudonneM]
    have h1 : c * (1 - r ^ 2 * s ^ 2) ≤ c * (1 - ρ ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hc
    have h2 : ρ * dieudonneA ρ s ≤ r * dieudonneA r s :=
      mul_le_mul hρr hA_le hA_nn (hρ0.trans hρr)
    have hB_nn : 0 ≤ dieudonneB ρ s :=
      div_nonneg (by positivity) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)).le
    linarith [mul_le_mul hρ2_le hB_le hB_nn (sq_nonneg r)]
  exact ⟨hK_le, hM_le⟩

private def endCoeff0 (c r : ℝ) : ℝ :=
  (1 - r) * (r ^ 4 - (c * (1 - r ^ 2) ^ 2 - r ^ 2 * (1 - r ^ 2) - r ^ 2 * (1 + r))) +
    r ^ 3 * (1 - r ^ 2) ^ 2
private def endCoeff1 (c r δ : ℝ) : ℝ :=
  let w := 1 - r ^ 2
  (1 - r) * (2 * r ^ 3 * w - (-r * w ^ 2 + (c * w ^ 2 - r ^ 2 * w - r ^ 2 * (1 + r)) * δ)) +
    3 * r ^ 3 * w ^ 2 * δ
private def endCoeff2 (c r δ : ℝ) : ℝ :=
  let w := 1 - r ^ 2
  (1 - r) * (r ^ 2 * (w ^ 2 - 2 * r ^ 2) - (-c * r ^ 2 * w ^ 2 + r ^ 2 * w + r ^ 2 * (1 + r) -
    r * w ^ 2 * δ)) + 3 * r ^ 3 * w ^ 2 * δ ^ 2
private def endCoeff3 (c r δ : ℝ) : ℝ :=
  let w := 1 - r ^ 2
  (1 - r) * (-2 * r ^ 3 * w - (-c * r ^ 2 * w ^ 2 + r ^ 2 * w + r ^ 2 * (1 + r)) * δ) +
    r ^ 3 * w ^ 2 * δ ^ 3
private def endCoeff4 (r : ℝ) : ℝ := (1 - r) * r ^ 4

private def endBernsteinCond (c r δ : ℝ) : Prop :=
  let a₀ := endCoeff0 c r; let a₁ := endCoeff1 c r δ; let a₂ := endCoeff2 c r δ
  let a₃ := endCoeff3 c r δ; let a₄ := endCoeff4 r
  a₀ ≤ 0 ∧ 4 * a₀ + a₁ ≤ 0 ∧ 6 * a₀ + 3 * a₁ + a₂ ≤ 0 ∧
    4 * a₀ + 3 * a₁ + 2 * a₂ + a₃ ≤ 0 ∧ a₀ + a₁ + a₂ + a₃ + a₄ ≤ 0

private lemma dieudonne_endpoint_cleared_eq (c r δ s d : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hd : d ≠ 0) (hd_eq : d = 1 + δ * s) :
    (dieudonneK r s * d⁻¹ ^ 3 - dieudonneM c r s * d⁻¹ ^ 2 + r ^ 3 / (1 - r)) *
        (((1 - r) * (1 + r)) ^ 2 * (1 - r) * d ^ 3) =
      endCoeff0 c r + endCoeff1 c r δ * s + endCoeff2 c r δ * s ^ 2 +
        endCoeff3 c r δ * s ^ 3 + endCoeff4 r * s ^ 4 := by
  dsimp only [dieudonneK, dieudonneM, dieudonneA, dieudonneB]
  rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, inv_eq_one_div d]
  field_simp [(sub_pos.mpr hr1).ne', (by linarith : 1 + r ≠ 0), hd]; rw [hd_eq]
  dsimp only [endCoeff0, endCoeff1, endCoeff2, endCoeff3, endCoeff4]; ring

private lemma dieudonne_cubic_nonpos {c r s y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb_pos : endBernsteinCond c r r) (hb_neg : endBernsteinCond c r (-r))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy₁ : (1 + r * s)⁻¹ ≤ y) (hy₂ : y ≤ (1 - r * s)⁻¹) :
    dieudonneK r s * y ^ 3 - dieudonneM c r s * y ^ 2 + r ^ 3 / (1 - r) ≤ 0 := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_add : 0 < 1 + r := by linarith
  have hd_pos : 0 < 1 + r * s := by positivity
  have hd_neg : 0 < 1 + (-r) * s := by nlinarith
  have hend : ∀ δ : ℝ, 0 < 1 + δ * s → endBernsteinCond c r δ →
      dieudonneK r s * (1 + δ * s)⁻¹ ^ 3 - dieudonneM c r s * (1 + δ * s)⁻¹ ^ 2 +
        r ^ 3 / (1 - r) ≤ 0 := fun δ hd hb ↦ by
    obtain ⟨hb₀, hb₁, hb₂, hb₃, hb₄⟩ := hb
    have hpoly := deg4_nonpos_of_bernstein hs0 hs1 hb₀ hb₁ hb₂ hb₃ hb₄
    have hid := dieudonne_endpoint_cleared_eq c r δ s (1 + δ * s) hr0 hr1 hd.ne' rfl
    have hden : 0 < ((1 - r) * (1 + r)) ^ 2 * (1 - r) * (1 + δ * s) ^ 3 := by positivity
    nlinarith
  have he₁ := hend r hd_pos hb_pos
  have he₂ : dieudonneK r s * (1 - r * s)⁻¹ ^ 3 - dieudonneM c r s * (1 - r * s)⁻¹ ^ 2 +
      r ^ 3 / (1 - r) ≤ 0 := by simpa [sub_eq_add_neg] using hend (-r) hd_neg hb_neg
  have hK_nn : 0 ≤ dieudonneK r s := by unfold dieudonneK; positivity
  have hmax := cubic_sub_sq_le_max_endpoints (M := dieudonneM c r s)
    (inv_nonneg.mpr hd_pos.le) hy₁ hy₂ hK_nn
  have hmax_le : max (dieudonneK r s * (1 + r * s)⁻¹ ^ 3 - dieudonneM c r s * (1 + r * s)⁻¹ ^ 2)
      (dieudonneK r s * (1 - r * s)⁻¹ ^ 3 - dieudonneM c r s * (1 - r * s)⁻¹ ^ 2) ≤
      -(r ^ 3 / (1 - r)) := max_le (by linarith [he₁]) (by linarith [he₂])
  linarith

private lemma mapsTo_ball_of_mapsTo_closedBall_of_norm_zero_lt_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    (h0 : ‖f 0‖ < 1) :
    Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hmaps hζ)) fun heq ↦ h0.ne ?_
  have hmax : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) ζ := fun w hw ↦ by
    change ‖f w‖ ≤ ‖f ζ‖
    rw [heq]
    exact mem_closedBall_zero_iff.mp (hmaps hw)
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hf hζ hmax
    (Metric.mem_ball_self zero_lt_one)
  simpa [heq] using hconst

private lemma exists_dieudonne_quotient {g : ℂ → ℂ} {x : ℝ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hg0 : g 0 = (x : ℂ)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        g ζ = ((x : ℂ) + ζ * h ζ) / (1 + (x : ℂ) * (ζ * h ζ)) := by
  have ha_lt : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx0]
  let φ : ℂ → ℂ := fun v ↦ (v - (x : ℂ)) / (1 - starRingEnd ℂ (x : ℂ) * v)
  let ψ : ℂ → ℂ := fun v ↦ (v - -(x : ℂ)) / (1 - starRingEnd ℂ (-(x : ℂ)) * v)
  let Φ : ℂ → ℂ := φ ∘ g
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).comp hg_diff hg_maps
  have hΦ_maps : Set.MapsTo Φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).comp hg_maps
  have hΦ0 : Φ 0 = 0 := by simp [Φ, φ, hg0]
  let h : ℂ → ℂ := dslope Φ 0
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr
      hΦ_diff
  have hfac : ∀ ζ : ℂ, Φ ζ = ζ * h ζ := fun ζ ↦ by
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp [hΦ0]
    · simp only [h, dslope_of_ne _ hζ0, slope_def_field, hΦ0, sub_zero, mul_div_cancel₀ _ hζ0]
  have hh_maps : Set.MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    by_contra! hgt
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hinv_lt : ‖h ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    obtain ⟨r, hr_gt, hr1⟩ := exists_between (max_lt hζ_lt hinv_lt)
    have hr_ζ : ‖ζ‖ < r := (le_max_left _ _).trans_lt hr_gt
    have hr_inv : ‖h ζ‖⁻¹ < r := (le_max_right _ _).trans_lt hr_gt
    have hr0 : 0 < r := (norm_nonneg ζ).trans_lt hr_ζ
    have hh_cont : ContinuousOn (norm ∘ h) (Metric.closedBall (0 : ℂ) r) :=
      (hh_diff.continuousOn.mono (Metric.closedBall_subset_ball hr1)).norm
    obtain ⟨w, hw_mem, hw_max⟩ :=
      (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn (Metric.nonempty_closedBall.mpr hr0.le)
        hh_cont
    have hw_le_div : ‖h w‖ ≤ 1 / r := by
      rcases (mem_closedBall_zero_iff.mp hw_mem).lt_or_eq with hw_lt | hw_eq
      · have hw_ball : w ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hw_lt
        have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
          (convex_ball (0 : ℂ) r).isPreconnected Metric.isOpen_ball
          (hh_diff.mono (Metric.ball_subset_ball hr1.le)) hw_ball
          (fun u hu ↦ hw_max (Metric.ball_subset_closedBall hu))
        have hclosure : (r : ℂ) ∈ closure (Metric.ball (0 : ℂ) r) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let δ : ℝ := min (r / 2) (ε / 2)
          have hδ0 : 0 < δ := lt_min (half_pos hr0) (half_pos hε)
          have hδr : δ ≤ r / 2 := min_le_left _ _
          have hδε : δ ≤ ε / 2 := min_le_right _ _
          refine ⟨((r - δ : ℝ) : ℂ), ?_, ?_⟩
          · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            linarith
          · rw [dist_eq_norm, show (r : ℂ) - ((r - δ : ℝ) : ℂ) = (δ : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg hδ0.le]
            linarith
        have heq_r : ‖h (r : ℂ)‖ = ‖h w‖ := by
          have hlim : Filter.Tendsto (norm ∘ h) (𝓝[Metric.ball (0 : ℂ) r] (r : ℂ))
              (𝓝 ‖h (r : ℂ)‖) :=
            (hh_cont (r : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg hr0.le])).mono_left
              (nhdsWithin_mono _ Metric.ball_subset_closedBall)
          have hlim' : Filter.Tendsto (norm ∘ h) (𝓝[Metric.ball (0 : ℂ) r] (r : ℂ)) (𝓝 ‖h w‖) :=
            tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦
              (hconst hu).symm)
          have : (𝓝[Metric.ball (0 : ℂ) r] (r : ℂ)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp hclosure
          exact tendsto_nhds_unique hlim hlim'
        rw [← heq_r]
        have hr_mem_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hΦr : ‖Φ (r : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hΦ_maps hr_mem_ball)
        have hfac_r := congr_arg norm (hfac (r : ℂ))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hfac_r
        rw [le_div_iff₀ hr0, mul_comm, ← hfac_r]
        exact hΦr.le
      · have hw_ball1 : w ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hw_eq]; exact hr1
        have hΦw : ‖Φ w‖ < 1 := mem_ball_zero_iff.mp (hΦ_maps hw_ball1)
        have hfac_w := congr_arg norm (hfac w)
        rw [norm_mul, hw_eq] at hfac_w
        rw [le_div_iff₀ hr0, mul_comm, ← hfac_w]
        exact hΦw.le
    have hζ_cl : ζ ∈ Metric.closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr hr_ζ.le
    have hζ_le : ‖h ζ‖ ≤ 1 / r := (hw_max hζ_cl).trans hw_le_div
    have h1r_lt : 1 / r < ‖h ζ‖ := by
      rw [one_div, inv_lt_comm₀ hr0 (zero_lt_one.trans hgt)]
      exact hr_inv
    exact (hζ_le.not_gt h1r_lt).elim
  refine ⟨h, hh_diff, hh_maps, fun ζ hζ ↦ ?_⟩
  have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt (hg_maps hζ)
  change ψ (Φ ζ) = g ζ at hinv
  rw [hfac ζ] at hinv
  rw [← hinv]
  simp only [ψ, map_neg, Complex.conj_ofReal]
  ring

private lemma moebius_quotient_deriv_and_iteratedDeriv_two {g h : ℂ → ℂ} {x : ℝ}
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hh_maps : Set.MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (heq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      g ζ = ((x : ℂ) + ζ * h ζ) / (1 + (x : ℂ) * (ζ * h ζ)))
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    let q : ℂ → ℂ := fun t ↦ t * h t
    deriv q ζ = h ζ + ζ * deriv h ζ ∧
      iteratedDeriv 2 q ζ = 2 * deriv h ζ + ζ * iteratedDeriv 2 h ζ ∧
      deriv g ζ = (1 - (x : ℂ) ^ 2) * deriv q ζ / (1 + (x : ℂ) * q ζ) ^ 2 ∧
      iteratedDeriv 2 g ζ = (1 - (x : ℂ) ^ 2) *
        (iteratedDeriv 2 q ζ / (1 + (x : ℂ) * q ζ) ^ 2 -
          2 * (x : ℂ) * (deriv q ζ) ^ 2 / (1 + (x : ℂ) * q ζ) ^ 3) := by
  intro q
  have hden_ne : ∀ t ∈ Metric.ball (0 : ℂ) 1, 1 + (x : ℂ) * q t ≠ 0 := fun t ht ↦ by
    have hqt : ‖q t‖ < 1 := by
      dsimp only [q]; rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg t)
        (mem_closedBall_zero_iff.mp (hh_maps ht))).trans_lt (mem_ball_zero_iff.mp ht)
    have hmul_lt : ‖(x : ℂ) * q t‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]; nlinarith [norm_nonneg (q t)]
    intro h0
    have h1 : (x : ℂ) * q t = -1 := by linear_combination h0
    exact hmul_lt.ne (by rw [h1, norm_neg, norm_one])
  have hq_hasDeriv : ∀ t ∈ Metric.ball (0 : ℂ) 1, HasDerivAt q (h t + t * deriv h t) t :=
    fun t ht ↦ by
      simpa only [one_mul] using (hasDerivAt_id' t).fun_mul
        (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
  have hq_deriv_on : Set.EqOn (deriv q) (fun t ↦ h t + t * deriv h t) (Metric.ball 0 1) :=
    fun t ht ↦ (hq_hasDeriv t ht).deriv
  have hdh_diff : DifferentiableOn ℂ (deriv h) (Metric.ball (0 : ℂ) 1) :=
    hh_diff.deriv Metric.isOpen_ball
  have hq2 : iteratedDeriv 2 q ζ = 2 * deriv h ζ + ζ * iteratedDeriv 2 h ζ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
      (hq_deriv_on.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hζ)).deriv_eq]
    have hd1 := (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hd2 := (hdh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    rw [(hd1.fun_add ((hasDerivAt_id' ζ).fun_mul hd2)).deriv, iteratedDeriv_succ',
      iteratedDeriv_one]; ring
  let g₀ : ℂ → ℂ := fun t ↦ ((x : ℂ) + q t) / (1 + (x : ℂ) * q t)
  have hg₀_hasDeriv : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g₀ ((1 - (x : ℂ) ^ 2) * deriv q t / (1 + (x : ℂ) * q t) ^ 2) t := fun t ht ↦ by
    have hqt : HasDerivAt q (deriv q t) t := hq_deriv_on ht ▸ hq_hasDeriv t ht
    exact ((hqt.const_add (x : ℂ)).div ((hqt.const_mul (x : ℂ)).const_add 1)
      (hden_ne t ht)).congr_deriv (by ring)
  have hg_ev : g =ᶠ[𝓝 ζ] g₀ := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ) heq
  have hdg_ev : deriv g =ᶠ[𝓝 ζ]
      fun t ↦ (1 - (x : ℂ) ^ 2) * (deriv q t / (1 + (x : ℂ) * q t) ^ 2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with t ht
    have hevt : g =ᶠ[𝓝 t] g₀ := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) heq
    rw [hevt.deriv_eq, (hg₀_hasDeriv t ht).deriv, mul_div_assoc]
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) 1) := differentiableOn_id.mul hh_diff
  have hdq_diff : DifferentiableOn ℂ (deriv q) (Metric.ball (0 : ℂ) 1) :=
    hq_diff.deriv Metric.isOpen_ball
  have hg2 : iteratedDeriv 2 g ζ = (1 - (x : ℂ) ^ 2) *
      (iteratedDeriv 2 q ζ / (1 + (x : ℂ) * q ζ) ^ 2 -
        2 * (x : ℂ) * (deriv q ζ) ^ 2 / (1 + (x : ℂ) * q ζ) ^ 3) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hdg_ev.deriv_eq]
    have hdq_ζ := (hdq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hq_ζ := (hq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hden2 : HasDerivAt (fun t ↦ (1 + (x : ℂ) * q t) ^ 2)
        (((2 : ℕ) : ℂ) * (1 + (x : ℂ) * q ζ) ^ 1 * ((x : ℂ) * deriv q ζ)) ζ :=
      ((hq_ζ.const_mul (x : ℂ)).const_add 1).pow 2
    have hquot := (hdq_ζ.fun_div hden2 (pow_ne_zero 2 (hden_ne ζ hζ))).const_mul (1 - (x : ℂ) ^ 2)
    rw [hquot.deriv, iteratedDeriv_succ', iteratedDeriv_one]
    field_simp [hden_ne ζ hζ]; ring
  exact ⟨hq_deriv_on hζ, hq2, by rw [hg_ev.deriv_eq, (hg₀_hasDeriv ζ hζ).deriv], hg2⟩

private lemma one_sub_norm_moebius_sq {x : ℝ} {z₁ : ℂ} (hden : 1 + (x : ℂ) * z₁ ≠ 0) :
    1 - ‖((x : ℂ) + z₁) / (1 + (x : ℂ) * z₁)‖ ^ 2 =
      (1 - x ^ 2) * (1 - ‖z₁‖ ^ 2) / ‖1 + (x : ℂ) * z₁‖ ^ 2 := by
  have hd_pos : 0 < ‖1 + (x : ℂ) * z₁‖ := norm_pos_iff.mpr hden
  have hsq : ‖1 + (x : ℂ) * z₁‖ ^ 2 - ‖(x : ℂ) + z₁‖ ^ 2 = (1 - x ^ 2) * (1 - ‖z₁‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_im, one_im, mul_im, zero_add]
    ring
  rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 hd_pos.ne'), hsq]

private lemma rotated_slice_setup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (hx_lt : ‖F 0‖ < 1) {w : E} (hw_ne : w ≠ 0) (hw_ball : w ∈ Metric.ball (0 : E) 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      g 0 = (‖F 0‖ : ℂ) ∧ ‖g (‖w‖ : ℂ)‖ = ‖F w‖ ∧
      ‖fderiv ℂ F w w‖ = ‖w‖ * ‖deriv g (‖w‖ : ℂ)‖ ∧
      ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖ = ‖w‖ ^ 2 * ‖iteratedDeriv 2 g (‖w‖ : ℂ)‖ := by
  let x : ℝ := ‖F 0‖; let ρ : ℝ := ‖w‖; let w₀ : E := (ρ : ℂ)⁻¹ • w
  have hx0 : 0 ≤ x := norm_nonneg (F 0)
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hw_ne
  have hρ_lt : ρ < 1 := mem_ball_zero_iff.mp hw_ball
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      inv_mul_cancel₀ hρ_pos.ne']
  have hρw₀ : (ρ : ℂ) • w₀ = w := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne'), one_smul]
  let u₀ : ℂ := if F 0 = 0 then 1 else (x : ℂ) / F 0
  have hu₀_norm : ‖u₀‖ = 1 := by
    by_cases h0 : F 0 = 0
    · simp [u₀, h0]
    · simp only [u₀, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0]
      exact div_self (norm_pos_iff.mpr h0).ne'
  have hu₀_mul : u₀ * F 0 = (x : ℂ) := by
    by_cases h0 : F 0 = 0 <;> simp [u₀, x, h0]
  let f : ℂ → ℂ := fun ζ ↦ F (ζ • w₀); let g : ℂ → ℂ := fun ζ ↦ u₀ * f ζ
  have hslice_maps : Set.MapsTo (fun ζ : ℂ ↦ ζ • w₀) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun ζ hζ ↦ by
      rw [mem_ball_zero_iff, norm_smul, hw₀_norm, mul_one]; exact mem_ball_zero_iff.mp hζ
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    hF_diff.comp (differentiable_id.smul_const w₀).differentiableOn hslice_maps
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hf_diff.const_mul u₀
  have hg_maps_cl : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun ζ hζ ↦ mem_closedBall_zero_iff.mpr (by
      simpa only [g, norm_mul, hu₀_norm, one_mul] using
        mem_closedBall_zero_iff.mp (hF_maps (hslice_maps hζ)))
  have hg0 : g 0 = (x : ℂ) := by simp [g, f, hu₀_mul]
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    mapsTo_ball_of_mapsTo_closedBall_of_norm_zero_lt_one hg_diff hg_maps_cl
      (by rwa [hg0, Complex.norm_real, Real.norm_of_nonneg hx0])
  have hnorm_ρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hnorm_lt_slice : ‖(ρ : ℂ)‖ * ‖w₀‖ < 1 := by rwa [hnorm_ρ, hw₀_norm, mul_one]
  refine ⟨g, hg_diff, hg_maps, hg0, ?_, ?_, ?_⟩
  · dsimp only [g, f]; change ‖u₀ * F ((ρ : ℂ) • w₀)‖ = ‖F w‖
    rw [hρw₀, norm_mul, hu₀_norm, one_mul]
  · have hs1_eq := hF_diff.iteratedDeriv_smul_eq_iteratedFDeriv w₀ hnorm_lt_slice 1
    rw [hρw₀, iteratedDeriv_one, iteratedFDeriv_one_apply] at hs1_eq
    have hscale := (fderiv ℂ F w).map_smul (ρ : ℂ) w₀
    have hgd : deriv g (ρ : ℂ) = u₀ * deriv f (ρ : ℂ) := deriv_const_mul_field u₀
    rw [hρw₀] at hscale
    rw [hscale, norm_smul, hnorm_ρ, ← hs1_eq, hgd, norm_mul, hu₀_norm, one_mul]
  · have hs2_eq := hF_diff.iteratedDeriv_smul_eq_iteratedFDeriv w₀ hnorm_lt_slice 2
    rw [hρw₀] at hs2_eq
    have hscale := (iteratedFDeriv ℂ 2 F w).map_smul_univ (fun _ : Fin 2 ↦ (ρ : ℂ)) (fun _ ↦ w₀)
    simp only [hρw₀, Finset.prod_const, Finset.card_fin] at hscale
    rw [hscale, norm_smul, norm_pow, hnorm_ρ, ← hs2_eq, iteratedDeriv_const_mul_field u₀ f,
      norm_mul, hu₀_norm, one_mul]

private lemma slice_dieudonne_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (c : ℝ) (hx_lt : ‖F 0‖ < 1) {w : E} (hw_ne : w ≠ 0) (hw_ball : w ∈ Metric.ball (0 : E) 1) :
    ∃ s y : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 + ‖w‖ * s)⁻¹ ≤ y ∧ y ≤ (1 - ‖w‖ * s)⁻¹ ∧
      -c * (1 - ‖F w‖ ^ 2) + ‖fderiv ℂ F w w‖ +
          (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖ ≤
        (1 - ‖F 0‖ ^ 2) * (dieudonneK ‖w‖ s * y ^ 3 - dieudonneM c ‖w‖ s * y ^ 2) := by
  let x : ℝ := ‖F 0‖; let ρ : ℝ := ‖w‖
  have hx0 : 0 ≤ x := norm_nonneg (F 0)
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hw_ne
  have hρ_lt : ρ < 1 := mem_ball_zero_iff.mp hw_ball
  obtain ⟨g, hg_diff, hg_maps, hg0, hg_val_norm, hf_d1, hf_d2⟩ :=
    rotated_slice_setup hF_diff hF_maps hx_lt hw_ne hw_ball
  obtain ⟨h, hh_diff, hh_maps, hg_eq⟩ := exists_dieudonne_quotient hg_diff hg_maps hx0 hx_lt hg0
  have hnorm_ρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hnorm_ρ]
  obtain ⟨hq1, hq2, hgd1, hgd2⟩ :=
    moebius_quotient_deriv_and_iteratedDeriv_two hh_diff hh_maps hx0 hx_lt hg_eq hρ_mem
  let u : ℂ := h (ρ : ℂ); let s : ℝ := ‖u‖
  have hs0 : 0 ≤ s := norm_nonneg u
  have hs1 : s ≤ 1 := mem_closedBall_zero_iff.mp (hh_maps hρ_mem)
  let d : ℝ := ‖1 + (x : ℂ) * ((ρ : ℂ) * u)‖
  have hprod_norm : ‖(x : ℂ) * ((ρ : ℂ) * u)‖ = x * (ρ * s) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0, hnorm_ρ]
  have hxρs_le : x * (ρ * s) ≤ ρ * s := mul_le_of_le_one_left (mul_nonneg hρ_pos.le hs0) hx_lt.le
  have hd_lo : 1 - ρ * s ≤ d := by
    have hrev : ‖(1 : ℂ)‖ - ‖(x : ℂ) * ((ρ : ℂ) * u)‖ ≤ d := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-((x : ℂ) * ((ρ : ℂ) * u)))
    rw [norm_one, hprod_norm] at hrev; linarith
  have hd_hi : d ≤ 1 + ρ * s := by
    have htri : d ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) * ((ρ : ℂ) * u)‖ := norm_add_le _ _
    rw [norm_one, hprod_norm] at htri; linarith
  have h1ρs_pos : 0 < 1 - ρ * s := by nlinarith
  have hd_pos : 0 < d := h1ρs_pos.trans_le hd_lo
  let y : ℝ := d⁻¹
  refine ⟨s, y, hs0, hs1, inv_anti₀ hd_pos hd_hi, inv_anti₀ h1ρs_pos hd_lo, ?_⟩
  have h1_sub_Fw : 1 - ‖F w‖ ^ 2 = (1 - x ^ 2) * (1 - ρ ^ 2 * s ^ 2) * y ^ 2 := by
    rw [← hg_val_norm, hg_eq (ρ : ℂ) hρ_mem,
      one_sub_norm_moebius_sq (norm_ne_zero_iff.mp hd_pos.ne')]
    dsimp only [y, d, s, u]; rw [norm_mul, hnorm_ρ, mul_pow, div_eq_mul_inv, inv_pow]
  have hrusch1 := norm_iteratedDeriv_le_of_mapsTo_ball hh_diff hh_maps (k := 1) le_rfl hρ_mem
  rw [iteratedDeriv_one, hnorm_ρ] at hrusch1
  have hh1_le : ‖deriv h (ρ : ℂ)‖ ≤ (1 - s ^ 2) / (1 - ρ ^ 2) := by simpa [s, u] using hrusch1
  have hrusch2 := norm_iteratedDeriv_le_of_mapsTo_ball hh_diff hh_maps (k := 2) (by decide) hρ_mem
  rw [hnorm_ρ] at hrusch2
  have hh2_le : ‖iteratedDeriv 2 h (ρ : ℂ)‖ ≤ 2 * (1 - s ^ 2) / ((1 - ρ) ^ 2 * (1 + ρ)) := by
    have hrusch2' : ‖iteratedDeriv 2 h (ρ : ℂ)‖ ≤
        (2 : ℝ) * (1 - s ^ 2) / (1 - ρ ^ 2) ^ 2 * (1 + ρ) := by simpa [s, u] using hrusch2
    refine hrusch2'.trans_eq ?_; rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
    field_simp [(by linarith : 1 - ρ ≠ 0), (by linarith : 1 + ρ ≠ 0)]
  let q : ℂ → ℂ := fun t ↦ t * h t
  have hdq_le : ‖deriv q (ρ : ℂ)‖ ≤ dieudonneA ρ s := by
    rw [hq1]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnorm_ρ, dieudonneA, mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh1_le hρ_pos.le)
  have hd2q_le : ‖iteratedDeriv 2 q (ρ : ℂ)‖ ≤ dieudonneB ρ s := by
    rw [hq2]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat, hnorm_ρ]
    refine (add_le_add (mul_le_mul_of_nonneg_left hh1_le two_pos.le)
      (mul_le_mul_of_nonneg_left hh2_le hρ_pos.le)).trans_eq ?_
    dsimp only [dieudonneB]; rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
    field_simp [(by linarith : 1 - ρ ≠ 0), (by linarith : 1 + ρ ≠ 0)]; ring
  have hx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hnorm_1x2 : ‖1 - (x : ℂ) ^ 2‖ = 1 - x ^ 2 := by
    rw [show 1 - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hx2_nn]
  have hgd1_le : ‖deriv g (ρ : ℂ)‖ ≤ (1 - x ^ 2) * dieudonneA ρ s * y ^ 2 := by
    rw [hgd1, norm_div, norm_mul, hnorm_1x2, norm_pow]
    change (1 - x ^ 2) * ‖deriv q (ρ : ℂ)‖ / d ^ 2 ≤ _
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdq_le hx2_nn) (sq_nonneg y)
  have hgd2_le : ‖iteratedDeriv 2 g (ρ : ℂ)‖ ≤
      (1 - x ^ 2) * (dieudonneB ρ s * y ^ 2 + 2 * (dieudonneA ρ s) ^ 2 * y ^ 3) := by
    rw [hgd2, norm_mul, hnorm_1x2]; refine mul_le_mul_of_nonneg_left ?_ hx2_nn
    have htri : ‖iteratedDeriv 2 q (ρ : ℂ) / (1 + (x : ℂ) * q (ρ : ℂ)) ^ 2 -
          2 * (x : ℂ) * deriv q (ρ : ℂ) ^ 2 / (1 + (x : ℂ) * q (ρ : ℂ)) ^ 3‖ ≤
        ‖iteratedDeriv 2 q (ρ : ℂ)‖ * y ^ 2 + 2 * x * ‖deriv q (ρ : ℂ)‖ ^ 2 * y ^ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg hx0, norm_pow]
      change ‖iteratedDeriv 2 q (ρ : ℂ)‖ / d ^ 2 + 2 * x * ‖deriv q (ρ : ℂ)‖ ^ 2 / d ^ 3 ≤ _
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
    have hA_sq := pow_le_pow_left₀ (norm_nonneg _) hdq_le 2
    have hx_A : 2 * x * ‖deriv q (ρ : ℂ)‖ ^ 2 ≤ 2 * (dieudonneA ρ s) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * x ≤ 2) (sq_nonneg _)).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_right hd2q_le (sq_nonneg y),
      mul_le_mul_of_nonneg_right hx_A (pow_nonneg (inv_nonneg.mpr hd_pos.le) 3)]
  have hd1_bound : ‖fderiv ℂ F w w‖ ≤ (1 - x ^ 2) * (ρ * dieudonneA ρ s) * y ^ 2 :=
    hf_d1 ▸ (mul_le_mul_of_nonneg_left hgd1_le hρ_pos.le).trans_eq (by ring)
  have hd2_bound : (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖ ≤
      (1 - x ^ 2) * ((1 / 2) * ρ ^ 2 * dieudonneB ρ s * y ^ 2 + dieudonneK ρ s * y ^ 3) := by
    rw [hf_d2]; exact (le_trans (by linarith) (mul_le_mul_of_nonneg_left hgd2_le
      (by positivity : 0 ≤ (2 : ℝ)⁻¹ * ρ ^ 2))).trans_eq (by dsimp only [dieudonneK]; ring)
  rw [h1_sub_Fw]
  change -c * ((1 - x ^ 2) * (1 - ρ ^ 2 * s ^ 2) * y ^ 2) + ‖fderiv ℂ F w w‖ +
      (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖ ≤
    (1 - x ^ 2) * (dieudonneK ρ s * y ^ 3 - dieudonneM c ρ s * y ^ 2)
  dsimp only [dieudonneM]; linarith

private lemma weighted_refinedBohr_sub_one_le_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ₁ μ₂ : E → E} (hμ₁ : IsBanachSchwarzMap μ₁) (hμ₂ : IsBanachSchwarzMap μ₂)
    (hord₁ : HasZeroOrderAt μ₁ 1) (hord₂ : HasZeroOrderAt μ₂ 1)
    {c r₀ : ℝ} (hc : 0 ≤ c) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hzero_branch : r₀ ^ 3 / (1 - r₀) ≤ c)
    (hb_pos : endBernsteinCond c r₀ r₀) (hb_neg : endBernsteinCond c r₀ (-r₀))
    {z : E} (hz : ‖z‖ ≤ r₀) :
    -c * (1 - ‖F (μ₁ z)‖ ^ 2) + ‖fderiv ℂ F (μ₁ z) (μ₁ z)‖ +
        (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ₁ z) (fun _ ↦ μ₁ z)‖ +
        (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ₂ z)‖) +
        ‖taylorHomogPoly F 1 (μ₂ z)‖ ^ 2 * ‖z‖ ^ 1 / (1 - ‖z‖ ^ 1) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ 1 / (1 - ‖z‖ ^ 1)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ₂ z)‖ ^ 2) ≤ 0 := by
  have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr₀_lt)
  have hF0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps (Metric.mem_ball_self zero_lt_one))
  have hx2_nn : 0 ≤ 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  have htail_raw := refinedBohrTail_le hF_diff hF_maps hμ₂ le_rfl hord₂ hz_ball
  have hr_tail_mono : ‖z‖ ^ 3 / (1 - ‖z‖) ≤ r₀ ^ 3 / (1 - r₀) :=
    div_le_div₀ (pow_nonneg hr₀_pos.le 3) (pow_le_pow_left₀ (norm_nonneg z) hz 3)
      (sub_pos.mpr hr₀_lt) (by linarith)
  rw [pow_one]; rw [mul_one, pow_one, mul_div_assoc (1 - ‖F 0‖ ^ 2)] at htail_raw
  have htail := htail_raw.trans (mul_le_mul_of_nonneg_left hr_tail_mono hx2_nn)
  rcases eq_or_lt_of_le hF0_le with hx_eq | hx_lt
  · have hbound : ∀ u ∈ Metric.ball (0 : E) 1, ‖F u‖ ≤ 1 := fun u hu ↦
      mem_closedBall_zero_iff.mp (hF_maps hu)
    have hconst := eq_const_of_norm_eq_one_on_ball hF_diff hbound hx_eq (hμ₁.mapsTo hz_ball)
    have hFw1 : ‖F (μ₁ z)‖ = 1 := by rw [hconst, Function.const_apply, hx_eq]
    have hd := deriv_one_two_diag_le_of_mapsTo_ball hF_diff hF_maps hμ₁ le_rfl hord₁ hz_ball
    rw [hx_eq] at htail ⊢; rw [hFw1] at hd ⊢; norm_num at hd htail ⊢; linarith
  · by_cases hw0 : μ₁ z = 0
    · have hd2_zero : iteratedFDeriv ℂ 2 F 0 (fun _ ↦ (0 : E)) = 0 :=
        (iteratedFDeriv ℂ 2 F 0).map_coord_zero ⟨0, by decide⟩ rfl
      rw [hw0, map_zero, norm_zero, hd2_zero, norm_zero, mul_zero]
      linarith [mul_nonpos_of_nonneg_of_nonpos hx2_nn (by linarith : -c + r₀ ^ 3 / (1 - r₀) ≤ 0)]
    · have hw_le : ‖μ₁ z‖ ≤ r₀ :=
        (pow_one ‖z‖ ▸ hμ₁.norm_le_pow_of_hasZeroOrderAt hord₁ hz_ball).trans hz
      obtain ⟨s, y, hs0, hs1, hy₁_ρ, hy₂_ρ, hslice⟩ :=
        slice_dieudonne_bound hF_diff hF_maps c hx_lt hw0 (hμ₁.mapsTo hz_ball)
      obtain ⟨hK_mono, hM_mono⟩ := dieudonne_mono hc (norm_nonneg (μ₁ z)) hw_le hr₀_lt hs0 hs1
      have hy₁ : (1 + r₀ * s)⁻¹ ≤ y :=
        (inv_anti₀ (by positivity : 0 < 1 + ‖μ₁ z‖ * s) (by nlinarith)).trans hy₁_ρ
      have hy₂ : y ≤ (1 - r₀ * s)⁻¹ :=
        hy₂_ρ.trans (inv_anti₀ (by nlinarith : 0 < 1 - r₀ * s) (by nlinarith))
      have hy_nn : 0 ≤ y := (inv_nonneg.mpr (by positivity)).trans hy₁
      have hKM_le : dieudonneK ‖μ₁ z‖ s * y ^ 3 - dieudonneM c ‖μ₁ z‖ s * y ^ 2 ≤
          dieudonneK r₀ s * y ^ 3 - dieudonneM c r₀ s * y ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hK_mono (pow_nonneg hy_nn 3),
          mul_le_mul_of_nonneg_right hM_mono (sq_nonneg y)]
      have hcub := dieudonne_cubic_nonpos hr₀_pos.le hr₀_lt hb_pos hb_neg hs0 hs1 hy₁ hy₂
      linarith [mul_nonpos_of_nonneg_of_nonpos hx2_nn (by linarith :
        dieudonneK ‖μ₁ z‖ s * y ^ 3 - dieudonneM c ‖μ₁ z‖ s * y ^ 2 + r₀ ^ 3 / (1 - r₀) ≤ 0)]

/-- **Extension of `Papers.arxiv_2607_25269.refinedBohrSumOne` strictly beyond
`bohrRadiusOne 1 1`**: for any holomorphic mapping `F : E → ℂ` on `Metric.ball (0 : E) 1` of a
complex Banach space `E` taking values in `Metric.closedBall (0 : ℂ) 1` and Banach Schwarz mappings
`μ₁, μ₂ : E → E` with zeros of order `1` at `0`,
`Papers.arxiv_2607_25269.refinedBohrSumOne F μ₁ μ₂ 1 z ≤ 1` whenever `‖z‖ ≤ 289 / 1000`. -/
theorem refinedBohrSumOne_le_one_at_289_div_1000
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ₁ μ₂ : E → E} (hμ₁ : IsBanachSchwarzMap μ₁) (hμ₂ : IsBanachSchwarzMap μ₂)
    (hord₁ : HasZeroOrderAt μ₁ 1) (hord₂ : HasZeroOrderAt μ₂ 1)
    {z : E} (hz : ‖z‖ ≤ 289 / 1000) : refinedBohrSumOne F μ₁ μ₂ 1 z ≤ 1 := by
  have hw := weighted_refinedBohr_sub_one_le_zero hF_diff hF_maps hμ₁ hμ₂ hord₁ hord₂
    (c := 1 / 2) (r₀ := 289 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [endBernsteinCond, endCoeff0, endCoeff1, endCoeff2, endCoeff3, endCoeff4])
    (by norm_num [endBernsteinCond, endCoeff0, endCoeff1, endCoeff2, endCoeff3, endCoeff4]) hz
  have hlead : ‖F (μ₁ z)‖ - 1 ≤ -(1 / 2 : ℝ) * (1 - ‖F (μ₁ z)‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - ‖F (μ₁ z)‖)]
  rw [refinedBohrSumOne_apply]; linarith

/-- Disproof of optimality of `Papers.arxiv_2607_25269.bohrRadiusOne 1 1`: there exists
`r ∈ (bohrRadiusOne 1 1, 1)` (namely `r = 289 / 1000`) on which
`Papers.arxiv_2607_25269.refinedBohrSumOne F μ₁ μ₂ 1 z ≤ 1` holds across all complex Banach spaces
`E`, all holomorphic unit-ball maps `F : E → ℂ` into `Metric.closedBall 0 1`, and all first-order
Banach Schwarz mappings `μ₁, μ₂ : E → E`. -/
theorem not_sharp_bohrRadiusOne_one_one :
    ∃ r : ℝ, bohrRadiusOne 1 1 < r ∧ r < 1 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {F : E → ℂ} {μ₁ μ₂ : E → E}, DifferentiableOn ℂ F (Metric.ball 0 1) →
        Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) →
        IsBanachSchwarzMap μ₁ → IsBanachSchwarzMap μ₂ →
        HasZeroOrderAt μ₁ 1 → HasZeroOrderAt μ₂ 1 →
        ∀ {z : E}, ‖z‖ ≤ r → refinedBohrSumOne F μ₁ μ₂ 1 z ≤ 1 :=
  ⟨289 / 1000, bohrRadiusOne_one_one_lt, by norm_num,
    fun hF_diff hF_maps hμ₁ hμ₂ hord₁ hord₂ ↦
      refinedBohrSumOne_le_one_at_289_div_1000 hF_diff hF_maps hμ₁ hμ₂ hord₁ hord₂⟩

/-- **Extension of `Papers.arxiv_2607_25269.refinedBohrSumTwo` strictly beyond
`bohrRadiusTwo 1 1`**: for any holomorphic mapping `F : E → ℂ` on `Metric.ball (0 : E) 1` of a
complex Banach space `E` taking values in `Metric.closedBall (0 : ℂ) 1` and Banach Schwarz mappings
`μ₁, μ₂ : E → E` with zeros of order `1` at `0`,
`Papers.arxiv_2607_25269.refinedBohrSumTwo F μ₁ μ₂ 1 z ≤ 1` whenever `‖z‖ ≤ 398 / 1000`. -/
theorem refinedBohrSumTwo_le_one_at_398_div_1000
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ₁ μ₂ : E → E} (hμ₁ : IsBanachSchwarzMap μ₁) (hμ₂ : IsBanachSchwarzMap μ₂)
    (hord₁ : HasZeroOrderAt μ₁ 1) (hord₂ : HasZeroOrderAt μ₂ 1)
    {z : E} (hz : ‖z‖ ≤ 398 / 1000) : refinedBohrSumTwo F μ₁ μ₂ 1 z ≤ 1 := by
  have hw := weighted_refinedBohr_sub_one_le_zero hF_diff hF_maps hμ₁ hμ₂ hord₁ hord₂
    (c := 1) (r₀ := 398 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [endBernsteinCond, endCoeff0, endCoeff1, endCoeff2, endCoeff3, endCoeff4])
    (by norm_num [endBernsteinCond, endCoeff0, endCoeff1, endCoeff2, endCoeff3, endCoeff4]) hz
  rw [refinedBohrSumTwo_apply]; linarith

/-- Disproof of optimality of `Papers.arxiv_2607_25269.bohrRadiusTwo 1 1`: there exists
`r ∈ (bohrRadiusTwo 1 1, 1)` (namely `r = 398 / 1000`) on which
`Papers.arxiv_2607_25269.refinedBohrSumTwo F μ₁ μ₂ 1 z ≤ 1` holds across all complex Banach spaces
`E`, all holomorphic unit-ball maps `F : E → ℂ` into `Metric.closedBall 0 1`, and all first-order
Banach Schwarz mappings `μ₁, μ₂ : E → E`. -/
theorem not_sharp_bohrRadiusTwo_one_one :
    ∃ r : ℝ, bohrRadiusTwo 1 1 < r ∧ r < 1 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {F : E → ℂ} {μ₁ μ₂ : E → E}, DifferentiableOn ℂ F (Metric.ball 0 1) →
        Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) →
        IsBanachSchwarzMap μ₁ → IsBanachSchwarzMap μ₂ →
        HasZeroOrderAt μ₁ 1 → HasZeroOrderAt μ₂ 1 →
        ∀ {z : E}, ‖z‖ ≤ r → refinedBohrSumTwo F μ₁ μ₂ 1 z ≤ 1 :=
  ⟨398 / 1000, bohrRadiusTwo_one_one_lt, by norm_num,
    fun hF_diff hF_maps hμ₁ hμ₂ hord₁ hord₂ ↦
      refinedBohrSumTwo_le_one_at_398_div_1000 hF_diff hF_maps hμ₁ hμ₂ hord₁ hord₂⟩

end Counterproofs

/-! ### 4. One-dimensional specializations (`E = ℂ`, `m = k = 1`, `μ = id`) -/

section ComplexSpecializations

private lemma norm_taylorHomogPoly_complex (f : ℂ → ℂ) (s : ℕ) (z : ℂ) :
    ‖taylorHomogPoly f s z‖ = ‖iteratedDeriv s f 0 / (s.factorial : ℂ)‖ * ‖z‖ ^ s := by
  rw [taylorHomogPoly_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul, div_eq_inv_mul]
  rw [← mul_assoc, mul_comm _ (z ^ s), mul_assoc, norm_mul, norm_pow, mul_comm]

private lemma norm_iteratedFDeriv_diag_complex (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℂ k f z (fun _ ↦ z)‖ = ‖iteratedDeriv k f z‖ * ‖z‖ ^ k := by
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul, norm_mul, norm_pow, mul_comm]

/-- Scalar unit-disc formula for `Papers.arxiv_2607_25269.refinedBohrSumOne f id id 1 z` on `ℂ`
in terms of `deriv`, `iteratedDeriv 2`, and origin Taylor coefficients. -/
theorem refinedBohrSumOne_id_apply_complex (f : ℂ → ℂ) (z : ℂ) :
    refinedBohrSumOne f id id 1 z =
      ‖f z‖ + ‖deriv f z‖ * ‖z‖ + (2 : ℝ)⁻¹ * ‖iteratedDeriv 2 f z‖ * ‖z‖ ^ 2 +
        (∑' j : ℕ, ‖iteratedDeriv (j + 3) f 0 / ((j + 3).factorial : ℂ)‖ * ‖z‖ ^ (j + 3)) +
        ‖deriv f 0‖ ^ 2 * ‖z‖ ^ 3 / (1 - ‖z‖) + (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' j : ℕ, ‖iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)‖ ^ 2 *
            ‖z‖ ^ (2 * (j + 2))) := by
  have hd1 : ‖fderiv ℂ f z z‖ = ‖deriv f z‖ * ‖z‖ := by
    rw [show fderiv ℂ f z z = iteratedFDeriv ℂ 1 f z (fun _ ↦ z) from
        (iteratedFDeriv_one_apply (fun _ ↦ z)).symm,
      norm_iteratedFDeriv_diag_complex, iteratedDeriv_one, pow_one]
  rw [refinedBohrSumOne_apply]
  simp only [id_eq, pow_one, hd1, norm_iteratedFDeriv_diag_complex, norm_taylorHomogPoly_complex]
  have htsum2 : (fun j : ℕ ↦ (‖iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)‖ *
        ‖z‖ ^ (j + 2)) ^ 2) =
      fun j : ℕ ↦ ‖iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)‖ ^ 2 *
        ‖z‖ ^ (2 * (j + 2)) := funext fun j ↦ by rw [mul_pow, ← pow_mul, mul_comm (j + 2) 2]
  rw [htsum2, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]; ring

/-- Scalar unit-disc formula for `Papers.arxiv_2607_25269.refinedBohrSumTwo f id id 1 z` on `ℂ`
in terms of `deriv`, `iteratedDeriv 2`, and origin Taylor coefficients. -/
theorem refinedBohrSumTwo_id_apply_complex (f : ℂ → ℂ) (z : ℂ) :
    refinedBohrSumTwo f id id 1 z =
      ‖f z‖ ^ 2 + ‖deriv f z‖ * ‖z‖ + (2 : ℝ)⁻¹ * ‖iteratedDeriv 2 f z‖ * ‖z‖ ^ 2 +
        (∑' j : ℕ, ‖iteratedDeriv (j + 3) f 0 / ((j + 3).factorial : ℂ)‖ * ‖z‖ ^ (j + 3)) +
        ‖deriv f 0‖ ^ 2 * ‖z‖ ^ 3 / (1 - ‖z‖) + (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' j : ℕ, ‖iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)‖ ^ 2 *
            ‖z‖ ^ (2 * (j + 2))) := by
  have hdiff : refinedBohrSumTwo f id id 1 z - refinedBohrSumOne f id id 1 z =
      ‖f z‖ ^ 2 - ‖f z‖ := by rw [refinedBohrSumTwo_apply, refinedBohrSumOne_apply, id_eq]; ring
  linarith [refinedBohrSumOne_id_apply_complex f z]

/-- **One-dimensional first refined Bohr inequality**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball 0 1` into `Metric.closedBall 0 1`, `refinedBohrSumOne f id id 1 z ≤ 1` whenever
`‖z‖ ≤ bohrRadiusOne 1 1`. -/
theorem refinedBohrSumOne_id_le_one_complex
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadiusOne 1 1) : refinedBohrSumOne f id id 1 z ≤ 1 :=
  refinedBohrSumOne_le_one hf_diff hf_maps isBanachSchwarzMap_id isBanachSchwarzMap_id
    le_rfl le_rfl hasZeroOrderAt_id_one hasZeroOrderAt_id_one hz

/-- **Extended one-dimensional first refined Bohr inequality**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball 0 1` into `Metric.closedBall 0 1`, `refinedBohrSumOne f id id 1 z ≤ 1` whenever
`‖z‖ ≤ 289 / 1000`. -/
theorem refinedBohrSumOne_id_le_one_complex_at_289_div_1000
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ 289 / 1000) : refinedBohrSumOne f id id 1 z ≤ 1 :=
  refinedBohrSumOne_le_one_at_289_div_1000 hf_diff hf_maps isBanachSchwarzMap_id
    isBanachSchwarzMap_id hasZeroOrderAt_id_one hasZeroOrderAt_id_one hz

/-- **One-dimensional second refined Bohr inequality**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball 0 1` into `Metric.closedBall 0 1`, `refinedBohrSumTwo f id id 1 z ≤ 1` whenever
`‖z‖ ≤ bohrRadiusTwo 1 1`. -/
theorem refinedBohrSumTwo_id_le_one_complex
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadiusTwo 1 1) : refinedBohrSumTwo f id id 1 z ≤ 1 :=
  refinedBohrSumTwo_le_one hf_diff hf_maps isBanachSchwarzMap_id isBanachSchwarzMap_id
    le_rfl le_rfl hasZeroOrderAt_id_one hasZeroOrderAt_id_one hz

/-- **Extended one-dimensional second refined Bohr inequality**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball 0 1` into `Metric.closedBall 0 1`, `refinedBohrSumTwo f id id 1 z ≤ 1` whenever
`‖z‖ ≤ 398 / 1000`. -/
theorem refinedBohrSumTwo_id_le_one_complex_at_398_div_1000
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ 398 / 1000) : refinedBohrSumTwo f id id 1 z ≤ 1 :=
  refinedBohrSumTwo_le_one_at_398_div_1000 hf_diff hf_maps isBanachSchwarzMap_id
    isBanachSchwarzMap_id hasZeroOrderAt_id_one hasZeroOrderAt_id_one hz

end ComplexSpecializations

end Papers.arxiv_2607_25269
