module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15962.LebesgueBounds
public import Papers.arxiv_2603_15962.LinearEndpoint
public import Papers.arxiv_2603_15962.RieszEndpoint
public import Papers.arxiv_2603_15962.SubcriticalInterp
public import Papers.arxiv_2603_15962.ThreePointInterp

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Fractional-Surface Lorentz Estimates and Supercritical Open-Strip Interpolation

Section 5.2 (Lemma 5.4) and supercritical strip interpolation
of Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`):

1. **Three-endpoint geometric witness** (`exists_threePoint_fractional_witness`):
   for `0 < s < dim E`, `1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, and
   `1 / r = 1 / p + 1 / q - s / dim E`, constructs `p₀ ∈ (1, dim E / s)` with
   `max (1 / p) (max (1 / q) (s / dim E)) < 1 / p₀ < min 1 (1 / p + 1 / q)` and barycentric weights
   `θ₀, θ₁, θ₂ ∈ (0, 1)` summing to `1` expressing `(1 / p, 1 / q, 1 / r)` inside the open convex
   hull of `P₀ = (1, 1, d / (2d - s))`, `P₁ = (p₀, ∞, r_*)`, `P₂ = (∞, p₀, r_*)`
   (`1 / r_* = 1 / p₀ - s / d`), verifies non-collinearity of all three 2D reciprocal coordinate
   projections, and establishes bilinear restricted weak-type bounds at all three endpoints.
2. **Full Lorentz estimate on the fractional index surface**:
   applies `bilinearBesselPotential_three_point_lorentz` to obtain
   `𝒥_s : L^{p, α₁}(E) × L^{q, α₂}(E) → L^{r, α}(E)` for all `0 < α₁, α₂, α ≤ ∞` with
   `1 / α = 1 / α₁ + 1 / α₂` (`exists_eLorentzNorm_bilinearBesselPotential_fractional_interior`,
   `memLorentz_bilinearBesselPotential_fractional_interior`), together with the sharp `L^p × L^q`
   specialization at `1 / α = 1 / p + 1 / q` and strong `L^r`
   boundedness (`exists_eLpNorm_bilinearBesselPotential_fractional_interior`).
3. **Unified supercritical fractional weak type & complete open-strip interpolation**:
   combines the five boundary and interior cases (`1 < p, q < ∞`, `p = ∞`, `q = ∞`, `p = 1`,
   `q = 1`) into a single weak-type estimate on the supercritical fractional surface
   (`exists_eLorentzNorm_bilinearBesselPotential_fractional_weak`), and interpolates against
   `LebesgueBounds` via Lemma 6.4 (`SubcriticalInterp`) to establish `𝒥_s : L^p × L^q → L^{r, α}`
   and `L^r` on the entire supercritical open strip `1 / p + 1 / q - s / dim E < 1 / r < 1 / p +
   1 / q` for all `1 ≤ p, q ≤ ∞` with `s / dim E < 1 / p + 1 / q` and all `0 < α ≤ ∞`.

## Main declarations

* `Papers.arxiv_2603_15962.exists_threePoint_fractional_witness`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_fractional_interior`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_fractional_interior`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_fractional_sharp`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_fractional_sharp`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBesselPotential_fractional_interior`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_fractional_interior`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_fractional_weak`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_supercritical_openStrip`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_supercritical_openStrip`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBesselPotential_supercritical_openStrip`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_supercritical_openStrip`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 5.2, Lemma 5.4 (`\label{lem:three-point-geometry}`, lines 595–661):
    `exists_threePoint_fractional_witness`,
    `exists_eLorentzNorm_bilinearBesselPotential_fractional_interior`,
    `memLorentz_bilinearBesselPotential_fractional_interior`,
    `exists_eLorentzNorm_bilinearBesselPotential_fractional_sharp`.

## Formalization Notes

None (inherits the 2D projection non-collinearity condition of `\label{lem:convex-hull-surface}` via
`ThreePointInterp`, which holds explicitly for the three endpoints constructed in Lemma 5.4).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real

/-! ### Section 5.2, Lemma 5.4: Three-Point Fractional Surface Geometry and Estimates -/

section FractionalSurface

private lemma exists_threePoint_fractional_geom {d s a b c : ℝ} (hs : 0 < s) (hsd : s < d)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hsd_lt : s / d < a + b) (hc : c = a + b - s / d) :
    ∃ (x₀ : ℝ) (a_k b_k c_k θ : Fin 3 → ℝ),
      max a (max b (s / d)) < x₀ ∧ x₀ < min 1 (a + b) ∧
      a_k 0 = 1 ∧ b_k 0 = 1 ∧ c_k 0 = 2 - s / d ∧
      a_k 1 = x₀ ∧ b_k 1 = 0 ∧ c_k 1 = x₀ - s / d ∧
      a_k 2 = 0 ∧ b_k 2 = x₀ ∧ c_k 2 = x₀ - s / d ∧
      (∀ k, 0 < θ k ∧ θ k < 1) ∧ θ 0 + θ 1 + θ 2 = 1 ∧
      a = ∑ k : Fin 3, θ k * a_k k ∧
      b = ∑ k : Fin 3, θ k * b_k k ∧
      c = ∑ k : Fin 3, θ k * c_k k ∧
      AreThreePointsNoncollinear2D (a_k 0, b_k 0) (a_k 1, b_k 1) (a_k 2, b_k 2) ∧
      AreThreePointsNoncollinear2D (a_k 0, c_k 0) (a_k 1, c_k 1) (a_k 2, c_k 2) ∧
      AreThreePointsNoncollinear2D (b_k 0, c_k 0) (b_k 1, c_k 1) (b_k 2, c_k 2) := by
  have hd : 0 < d := hs.trans hsd
  have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
  set L : ℝ := max a (max b (s / d))
  set U : ℝ := min 1 (a + b)
  have hLU : L < U := by
    simp only [L, U, max_lt_iff, lt_min_iff]
    exact ⟨⟨ha1, hb1, hsd_lt1⟩, ⟨by linarith, by linarith, hsd_lt⟩⟩
  set x₀ : ℝ := (L + U) / 2
  have hLx₀ : L < x₀ := by simp only [x₀]; linarith
  have hx₀U : x₀ < U := by simp only [x₀]; linarith
  have ha_x₀ : a < x₀ := (le_max_left _ _).trans_lt hLx₀
  have hb_x₀ : b < x₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hLx₀
  have hsd_x₀ : s / d < x₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hLx₀
  have hx₀_lt1 : x₀ < 1 := hx₀U.trans_le (min_le_left _ _)
  have hx₀_lt_ab : x₀ < a + b := hx₀U.trans_le (min_le_right _ _)
  have hx₀_pos : 0 < x₀ := ha0.trans ha_x₀
  have hden_pos : 0 < 2 - x₀ := by linarith
  set θ₀ : ℝ := (a + b - x₀) / (2 - x₀)
  set θ₁ : ℝ := (a - θ₀) / x₀
  set θ₂ : ℝ := (b - θ₀) / x₀
  have hθ₀_pos : 0 < θ₀ := div_pos (by linarith) hden_pos
  have ha_sub_θ₀ : 0 < a - θ₀ := by
    have hnum : 0 < a * (2 - x₀) - (a + b - x₀) := by
      have h1 : a * (2 - x₀) - (a + b - x₀) = a * (1 - x₀) + (x₀ - b) := by ring
      nlinarith
    calc 0 < (a * (2 - x₀) - (a + b - x₀)) / (2 - x₀) := div_pos hnum hden_pos
      _ = a - θ₀ := by simp only [θ₀]; field_simp [hden_pos.ne']
  have hb_sub_θ₀ : 0 < b - θ₀ := by
    have hnum : 0 < b * (2 - x₀) - (a + b - x₀) := by
      have h1 : b * (2 - x₀) - (a + b - x₀) = b * (1 - x₀) + (x₀ - a) := by ring
      nlinarith
    calc 0 < (b * (2 - x₀) - (a + b - x₀)) / (2 - x₀) := div_pos hnum hden_pos
      _ = b - θ₀ := by simp only [θ₀]; field_simp [hden_pos.ne']
  have hθ₁_pos : 0 < θ₁ := div_pos ha_sub_θ₀ hx₀_pos
  have hθ₂_pos : 0 < θ₂ := div_pos hb_sub_θ₀ hx₀_pos
  have hθ_sum : θ₀ + θ₁ + θ₂ = 1 := by
    simp only [θ₀, θ₁, θ₂]
    field_simp [hden_pos.ne', hx₀_pos.ne']
    ring
  have hθ₀_lt1 : θ₀ < 1 := by linarith
  have hθ₁_lt1 : θ₁ < 1 := by linarith
  have hθ₂_lt1 : θ₂ < 1 := by linarith
  let a_k : Fin 3 → ℝ := ![1, x₀, 0]
  let b_k : Fin 3 → ℝ := ![1, 0, x₀]
  let c_k : Fin 3 → ℝ := ![2 - s / d, x₀ - s / d, x₀ - s / d]
  let θ : Fin 3 → ℝ := ![θ₀, θ₁, θ₂]
  have hθ_bounds : ∀ k : Fin 3, 0 < θ k ∧ θ k < 1 :=
    fin3_forall ⟨hθ₀_pos, hθ₀_lt1⟩ ⟨hθ₁_pos, hθ₁_lt1⟩ ⟨hθ₂_pos, hθ₂_lt1⟩
  have hdet_ne : x₀ * (x₀ - 2) ≠ 0 := mul_ne_zero hx₀_pos.ne' (by linarith)
  refine ⟨x₀, a_k, b_k, c_k, θ, hLx₀, hx₀U, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hθ_bounds, hθ_sum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    change a = θ₀ * 1 + θ₁ * x₀ + θ₂ * 0
    simp only [θ₁]; field_simp [hx₀_pos.ne']; ring
  · rw [Fin.sum_univ_three]
    change b = θ₀ * 1 + θ₁ * 0 + θ₂ * x₀
    simp only [θ₂]; field_simp [hx₀_pos.ne']; ring
  · rw [Fin.sum_univ_three]
    change c = θ₀ * (2 - s / d) + θ₁ * (x₀ - s / d) + θ₂ * (x₀ - s / d)
    have ha' : θ₀ + θ₁ * x₀ = a := by simp only [θ₁]; field_simp [hx₀_pos.ne']; ring
    have hb' : θ₀ + θ₂ * x₀ = b := by simp only [θ₂]; field_simp [hx₀_pos.ne']; ring
    calc c = a + b - s / d := hc
      _ = (θ₀ + θ₁ * x₀) + (θ₀ + θ₂ * x₀) - (θ₀ + θ₁ + θ₂) * (s / d) := by
          rw [ha', hb', hθ_sum, one_mul]
      _ = θ₀ * (2 - s / d) + θ₁ * (x₀ - s / d) + θ₂ * (x₀ - s / d) := by ring
  · rw [areThreePointsNoncollinear2D_iff]
    change (x₀ - 1) * (x₀ - 1) - (0 - 1) * (0 - 1) ≠ 0
    exact fun h ↦ hdet_ne (by
      calc x₀ * (x₀ - 2) = (x₀ - 1) * (x₀ - 1) - (0 - 1) * (0 - 1) := by ring
        _ = 0 := h)
  · rw [areThreePointsNoncollinear2D_iff]
    change (x₀ - 1) * ((x₀ - s / d) - (2 - s / d)) -
      (0 - 1) * ((x₀ - s / d) - (2 - s / d)) ≠ 0
    exact fun h ↦ hdet_ne (by
      calc x₀ * (x₀ - 2) = (x₀ - 1) * ((x₀ - s / d) - (2 - s / d)) -
          (0 - 1) * ((x₀ - s / d) - (2 - s / d)) := by ring
        _ = 0 := h)
  · rw [areThreePointsNoncollinear2D_iff]
    change (0 - 1) * ((x₀ - s / d) - (2 - s / d)) -
      (x₀ - 1) * ((x₀ - s / d) - (2 - s / d)) ≠ 0
    exact fun h ↦ hdet_ne (by
      calc x₀ * (x₀ - 2) = -((0 - 1) * ((x₀ - s / d) - (2 - s / d)) -
          (x₀ - 1) * ((x₀ - s / d) - (2 - s / d))) := by ring
        _ = 0 := by rw [h, neg_zero])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_indicator_one_le_rpow (A : Set E) (hA : MeasurableSet A) (p : ℝ≥0∞) :
    eLpNorm (A.indicator (1 : E → ℝ)) p volume ≤ volume A ^ (p⁻¹).toReal := by
  have h := eLpNorm_indicator_const_le (μ := (volume : Measure E)) (s := A) (1 : ℝ) p
    hA.nullMeasurableSet
  simpa only [Pi.one_def, eNorm_one, one_mul, one_div, ENNReal.toReal_inv] using h

private lemma inv_toReal_lt_one_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) : (p⁻¹).toReal < 1 := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp1).ne')
    ENNReal.one_ne_top).mpr (ENNReal.inv_lt_one.mpr hp1)

private lemma inv_toReal_pos_of_ne_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    0 < (p⁻¹).toReal := by
  rw [ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos hp0 hptop)

private lemma ne_zero_and_ne_top_of_inv_toReal_pos {r : ℝ≥0∞} (hr : 0 < (r⁻¹).toReal) :
    r ≠ 0 ∧ r ≠ ∞ :=
  ⟨fun h ↦ by simp [h] at hr, fun h ↦ by simp [h] at hr⟩

/-- **Three-endpoint geometric witness on the fractional surface:** for `0 < s < dim E`,
`1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, and `IsFractionalExponent (dim E) s p q r`,
constructs `p₀ ∈ (1, dim E / s)` satisfying
`max (1 / p) (max (1 / q) (s / dim E)) < 1 / p₀ < min 1 (1 / p + 1 / q)`, endpoint triples
`P₀ = (1, 1, d / (2d - s))`, `P₁ = (p₀, ∞, r_*)`, `P₂ = (∞, p₀, r_*)` (`1 / r_* = 1 / p₀ - s / d`),
barycentric weights `θ₀, θ₁, θ₂ ∈ (0, 1)` summing to `1`, non-collinearity of all three 2D
reciprocal coordinate projections, and bilinear restricted weak-type bounds of `𝒥_s` at all three
endpoints. -/
theorem exists_threePoint_fractional_witness {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r) :
    ∃ (p₀ : ℝ≥0∞) (p_k q_k r_k : Fin 3 → ℝ≥0∞) (θ : Fin 3 → ℝ) (C_k : Fin 3 → ℝ),
      1 < p₀ ∧ p₀ ≠ ∞ ∧ p₀ < ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / s) ∧
      max ((p⁻¹).toReal) (max ((q⁻¹).toReal) (s / (Module.finrank ℝ E : ℝ))) < (p₀⁻¹).toReal ∧
      (p₀⁻¹).toReal < min 1 ((p⁻¹).toReal + (q⁻¹).toReal) ∧
      p_k 0 = 1 ∧ q_k 0 = 1 ∧
      r_k 0 = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)) ∧
      p_k 1 = p₀ ∧ q_k 1 = ∞ ∧
      r_k 1 = ENNReal.ofReal ((p₀⁻¹).toReal - s / (Module.finrank ℝ E : ℝ))⁻¹ ∧
      p_k 2 = ∞ ∧ q_k 2 = p₀ ∧ r_k 2 = r_k 1 ∧
      (∀ k, 1 ≤ p_k k ∧ 1 ≤ q_k k ∧ r_k k ≠ 0 ∧ r_k k ≠ ∞) ∧
      (∀ k, 0 < θ k ∧ θ k < 1) ∧ θ 0 + θ 1 + θ 2 = 1 ∧
      (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal ∧
      (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal ∧
      (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal ∧
      AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
        (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal) ∧
      AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
        (((p_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal) ∧
      AreThreePointsNoncollinear2D (((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
        (((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal) ∧
      (∀ k, IsBilinearRestrictedWeakType (volume : Measure E) volume volume
        (bilinearBesselPotential s) (p_k k) (q_k k) (r_k k) (C_k k)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have ha0 : 0 < (p⁻¹).toReal := inv_toReal_pos_of_ne_top hp0 hptop
  have ha1 : (p⁻¹).toReal < 1 := inv_toReal_lt_one_of_one_lt hp1
  have hb0 : 0 < (q⁻¹).toReal := inv_toReal_pos_of_ne_top hq0 hqtop
  have hb1 : (q⁻¹).toReal < 1 := inv_toReal_lt_one_of_one_lt hq1
  rw [isFractionalExponent_iff] at hfrac
  obtain ⟨x₀, a_k, b_k, c_k, θ, hLx₀, hx₀U, ha_k0, hb_k0, hc_k0, ha_k1, hb_k1, hc_k1,
      ha_k2, hb_k2, hc_k2, hθ_bds, hθ_sum, hp_bary, hq_bary, hr_bary, hnc_pq, hnc_pr, hnc_qr⟩ :=
    exists_threePoint_fractional_geom hs hsd ha0 ha1 hb0 hb1 hpq_gt hfrac
  have hsd_lt_x₀ : s / d < x₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hLx₀
  have hx₀_lt1 : x₀ < 1 := hx₀U.trans_le (min_le_left _ _)
  have hx₀_pos : 0 < x₀ := (div_pos hs hd).trans hsd_lt_x₀
  set p₀ : ℝ≥0∞ := ENNReal.ofReal x₀⁻¹
  have hp₀1 : 1 < p₀ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hx₀_pos)]
    exact (one_lt_inv₀ hx₀_pos).mpr hx₀_lt1
  have hp₀_top : p₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hp₀_inv : (p₀⁻¹).toReal = x₀ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_pos.mpr hx₀_pos).le, inv_inv]
  have hp₀_lt_ds : p₀ < ENNReal.ofReal (d / s) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hd hs)]
    calc x₀⁻¹ < (s / d)⁻¹ := inv_strictAnti₀ (div_pos hs hd) hsd_lt_x₀
      _ = d / s := inv_div s d
  set r_star : ℝ≥0∞ := ENNReal.ofReal (x₀ - s / d)⁻¹
  have hr_star_pos : 0 < x₀ - s / d := sub_pos.mpr hsd_lt_x₀
  have hr_star0 : r_star ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr_star_pos)).ne'
  have hr_star_top : r_star ≠ ∞ := ENNReal.ofReal_ne_top
  have hr_star_inv : (r_star⁻¹).toReal = x₀ - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_pos.mpr hr_star_pos).le, inv_inv]
  set r_dbl : ℝ≥0∞ := ENNReal.ofReal (d / (2 * d - s))
  have h2ds_pos : 0 < 2 * d - s := by linarith
  have hr_dbl_pos : 0 < d / (2 * d - s) := div_pos hd h2ds_pos
  have hr_dbl0 : r_dbl ≠ 0 := (ENNReal.ofReal_pos.mpr hr_dbl_pos).ne'
  have hr_dbl_top : r_dbl ≠ ∞ := ENNReal.ofReal_ne_top
  have hr_dbl_inv : (r_dbl⁻¹).toReal = 2 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr_dbl_pos.le, inv_div]
    field_simp [hd.ne']
  let p_k : Fin 3 → ℝ≥0∞ := ![1, p₀, ∞]
  let q_k : Fin 3 → ℝ≥0∞ := ![1, ∞, p₀]
  let r_k : Fin 3 → ℝ≥0∞ := ![r_dbl, r_star, r_star]
  have hp_k_eq : ∀ k : Fin 3, ((p_k k)⁻¹).toReal = a_k k := fin3_forall
    (by simp [p_k, ha_k0]) (by simp [p_k, hp₀_inv, ha_k1]) (by simp [p_k, ha_k2])
  have hq_k_eq : ∀ k : Fin 3, ((q_k k)⁻¹).toReal = b_k k := fin3_forall
    (by simp [q_k, hb_k0]) (by simp [q_k, hb_k1]) (by simp [q_k, hp₀_inv, hb_k2])
  have hr_k_eq : ∀ k : Fin 3, ((r_k k)⁻¹).toReal = c_k k := fin3_forall
    (by simp [r_k, hr_dbl_inv, hc_k0]) (by simp [r_k, hr_star_inv, hc_k1])
    (by simp [r_k, hr_star_inv, hc_k2])
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_eLorentzNorm_bilinearBesselPotential_one_one_top_le (E := E)
    hs hsd
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le (E := E)
    hs hsd hp₀1.le (by rw [hp₀_inv]; exact hsd_lt_x₀) (by rw [hr_star_inv, hp₀_inv])
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_left_top_le (E := E)
    hs hsd hp₀1.le (by rw [hp₀_inv]; exact hsd_lt_x₀) (by rw [hr_star_inv, hp₀_inv])
  let C_k : Fin 3 → ℝ := ![C₀, C₁, C₂]
  have hrwk : ∀ k : Fin 3, IsBilinearRestrictedWeakType (volume : Measure E) volume volume
      (bilinearBesselPotential s) (p_k k) (q_k k) (r_k k) (C_k k) := by
    refine fin3_forall ?_ ?_ ?_
    · change IsBilinearRestrictedWeakType volume volume volume
        (bilinearBesselPotential s) 1 1 r_dbl C₀
      rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right _ _ _ _ hr_dbl0 hr_dbl_top]
      refine ⟨hC₀, fun A B hA _ hB _ ↦ ?_⟩
      have hindA := eLpNorm_indicator_one_le_rpow A hA (1 : ℝ≥0∞)
      have hindB := eLpNorm_indicator_one_le_rpow B hB (1 : ℝ≥0∞)
      refine (hbd₀ _ _ (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable).trans ?_
      simpa only [inv_one, ENNReal.toReal_one] using
        mul_le_mul' (mul_le_mul' le_rfl hindA) hindB
    · change IsBilinearRestrictedWeakType volume volume volume
        (bilinearBesselPotential s) p₀ ∞ r_star C₁
      rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right _ _ _ _ hr_star0 hr_star_top]
      refine ⟨hC₁, fun A B hA _ hB _ ↦ ?_⟩
      have hindA := eLpNorm_indicator_one_le_rpow A hA p₀
      have hindB := eLpNorm_indicator_one_le_rpow B hB ∞
      refine (hbd₁ _ _ (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable).trans ?_
      exact mul_le_mul' (mul_le_mul' le_rfl hindA) hindB
    · change IsBilinearRestrictedWeakType volume volume volume
        (bilinearBesselPotential s) ∞ p₀ r_star C₂
      rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right _ _ _ _ hr_star0 hr_star_top]
      refine ⟨hC₂, fun A B hA _ hB _ ↦ ?_⟩
      have hindA := eLpNorm_indicator_one_le_rpow A hA ∞
      have hindB := eLpNorm_indicator_one_le_rpow B hB p₀
      refine (hbd₂ _ _ (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable).trans ?_
      exact mul_le_mul' (mul_le_mul' le_rfl hindA) hindB
  refine ⟨p₀, p_k, q_k, r_k, θ, C_k, hp₀1, hp₀_top, hp₀_lt_ds, hp₀_inv ▸ hLx₀,
    hp₀_inv ▸ hx₀U, rfl, rfl, rfl, rfl, rfl,
    by change r_star = ENNReal.ofReal ((p₀⁻¹).toReal - s / d)⁻¹; rw [hp₀_inv],
    rfl, rfl, rfl,
    fin3_forall ⟨le_rfl, le_rfl, hr_dbl0, hr_dbl_top⟩ ⟨hp₀1.le, le_top, hr_star0, hr_star_top⟩
      ⟨le_top, hp₀1.le, hr_star0, hr_star_top⟩,
    hθ_bds, hθ_sum, ?_, ?_, ?_, ?_, ?_, ?_, hrwk⟩
  · simpa only [hp_k_eq] using hp_bary
  · simpa only [hq_k_eq] using hq_bary
  · simpa only [hr_k_eq] using hr_bary
  · simpa only [hp_k_eq, hq_k_eq] using hnc_pq
  · simpa only [hp_k_eq, hr_k_eq] using hnc_pr
  · simpa only [hq_k_eq, hr_k_eq] using hnc_qr

/-- **Full Lorentz estimate on the fractional index surface:** for `0 < s < dim E`,
`1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, `1 / r = 1 / p + 1 / q - s / dim E`, and
`0 < α₁, α₂, α ≤ ∞` satisfying `1 / α = 1 / α₁ + 1 / α₂`, there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^{r, α}} ≤ C ‖f‖_{L^{p, α₁}} ‖g‖_{L^{q, α₂}}` for all a.e. strongly measurable
`f, g : E → ℝ`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_fractional_interior {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α₁ α₂ α : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLorentzNorm f p α₁ volume * eLorentzNorm g q α₂ volume := by
  have hr_inv_pos : 0 < (r⁻¹).toReal := by
    rw [(isFractionalExponent_iff _ _ _ _ _).mp hfrac]; linarith
  obtain ⟨hr0, _⟩ := ne_zero_and_ne_top_of_inv_toReal_pos hr_inv_pos
  obtain ⟨_, p_k, q_k, r_k, θ, C_k, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hp_k_bds, hθ_bds, hθ_sum, hp_bary, hq_bary, hr_bary, hnc_pq, hnc_pr, hnc_qr, hrwk⟩ :=
    exists_threePoint_fractional_witness (E := E) hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac
  obtain ⟨C₀, hC₀_pos, hinterp⟩ := bilinearBesselPotential_three_point_lorentz (E := E) hs
    (fun k ↦ (hp_k_bds k).1) (fun k ↦ (hp_k_bds k).2.1) (fun k ↦ (hp_k_bds k).2.2.1)
    (fun k ↦ (hp_k_bds k).2.2.2) hp1.le hq1.le hr0 (fun k ↦ (hθ_bds k).1) hθ_sum
    hp_bary hq_bary hr_bary hnc_pq hnc_pr hnc_qr hα₁0 hα₂0 hα0 hα
  have hCk_pos : ∀ k, 0 < C_k k := fun k ↦
    ((isBilinearRestrictedWeakType_iff _ _ _ _ _ _ _ _).mp (hrwk k)).1
  have h0 := hCk_pos 0; have h1 := hCk_pos 1; have h2 := hCk_pos 2
  exact ⟨C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2, by positivity,
    fun f g hf hg ↦ hinterp C_k hrwk f g hf hg⟩

/-- **Lorentz membership on the fractional index surface:** for `0 < s < dim E`,
`1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, `1 / r = 1 / p + 1 / q - s / dim E`, and
`0 < α₁, α₂, α ≤ ∞` with `1 / α = 1 / α₁ + 1 / α₂`, `f ∈ L^{p, α₁}(E)` and `g ∈ L^{q, α₂}(E)`
imply `𝒥_s(f, g) ∈ L^{r, α}(E)`. -/
theorem memLorentz_bilinearBesselPotential_fractional_interior {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α₁ α₂ α : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹)
    {f g : E → ℝ} (hf : MemLorentz f p α₁ volume) (hg : MemLorentz g q α₂ volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_interior (E := E)
    hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac hα₁0 hα₂0 hα0 hα
  have hfm := (memLorentz_iff.mp hf).1
  have hgm := (memLorentz_iff.mp hg).1
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs hfm hgm, ?_⟩
  exact (hbound f g hfm hgm).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLorentz_iff.mp hf).2)
      (memLorentz_iff.mp hg).2)

/-- **Sharp `L^p × L^q → L^{r, α}` bound on the fractional surface:** for `0 < s < dim E`,
`1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, `1 / r = 1 / p + 1 / q - s / dim E`, and
`(p⁻¹ + q⁻¹)⁻¹ ≤ α`, there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^{r, α}} ≤ C ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_fractional_sharp {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα : (p⁻¹ + q⁻¹)⁻¹ ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hr_inv_pos : 0 < (r⁻¹).toReal := by
    rw [(isFractionalExponent_iff _ _ _ _ _).mp hfrac]; linarith
  obtain ⟨hr0, hrtop⟩ := ne_zero_and_ne_top_of_inv_toReal_pos hr_inv_pos
  set α₀ : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹
  have hpq_top : p⁻¹ + q⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hp0, ENNReal.inv_ne_top.mpr hq0⟩
  have hpq_ne0 : p⁻¹ + q⁻¹ ≠ 0 := add_ne_zero.mpr (.inl (ENNReal.inv_ne_zero.mpr hptop))
  have hα₀0 : α₀ ≠ 0 := ENNReal.inv_ne_zero.mpr hpq_top
  have hα₀_top : α₀ ≠ ∞ := ENNReal.inv_ne_top.mpr hpq_ne0
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hα₀_pos : 0 < α₀.toReal := ENNReal.toReal_pos hα₀0 hα₀_top
  obtain ⟨C₀, hC₀, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_interior
    (E := E) hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac hp0 hq0 hα₀0 (inv_inv _)
  set K : ℝ := (α₀.toReal / r.toReal) ^ ((α₀⁻¹).toReal - (α⁻¹).toReal)
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hα₀_pos hr_pos) _
  refine ⟨K * C₀, mul_pos hK hC₀, fun f g hf hg ↦ ?_⟩
  have hstair := eLorentzNorm_le_of_exponent_le (bilinearBesselPotential s f g)
    hr0 hrtop hα₀0 hα volume
  refine hstair.trans ?_
  calc ENNReal.ofReal K * eLorentzNorm (bilinearBesselPotential s f g) r α₀ volume
      ≤ ENNReal.ofReal K * (ENNReal.ofReal C₀ * eLorentzNorm f p p volume *
          eLorentzNorm g q q volume) := mul_le_mul' le_rfl (hbound f g hf hg)
    _ = ENNReal.ofReal (K * C₀) * eLpNorm f p volume * eLpNorm g q volume := by
        rw [eLorentzNorm_same_eq_eLpNorm hf p, eLorentzNorm_same_eq_eLpNorm hg q,
          ENNReal.ofReal_mul hK.le]
        ring

/-- **Sharp `L^p × L^q → L^{r, α}` membership on the fractional surface:** for `0 < s < dim E`,
`1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, `1 / r = 1 / p + 1 / q - s / dim E`, and
`(p⁻¹ + q⁻¹)⁻¹ ≤ α`, `f ∈ L^p(E)` and `g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^{r, α}(E)`. -/
theorem memLorentz_bilinearBesselPotential_fractional_sharp {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα : (p⁻¹ + q⁻¹)⁻¹ ≤ α) {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_sharp (E := E)
    hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac hα
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
  exact (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top)

/-- **Strong-type `L^p × L^q → L^r` bound on the interior fractional surface:**
for `0 < s < dim E`, `1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, and
`1 / r = 1 / p + 1 / q - s / dim E`, `𝒥_s` maps `L^p(E) × L^q(E) → L^r(E)` boundedly. -/
theorem exists_eLpNorm_bilinearBesselPotential_fractional_interior {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hr_inv_pos : 0 < (r⁻¹).toReal := by
    rw [(isFractionalExponent_iff _ _ _ _ _).mp hfrac]; linarith
  obtain ⟨hr0, hrtop⟩ := ne_zero_and_ne_top_of_inv_toReal_pos hr_inv_pos
  have hpq_inv_lt : (r⁻¹).toReal < (p⁻¹ + q⁻¹).toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      (isFractionalExponent_iff _ _ _ _ _).mp hfrac]
    linarith [div_pos hs (hs.trans hsd)]
  have hα_le_r : (p⁻¹ + q⁻¹)⁻¹ ≤ r := by
    rw [← inv_inv r]
    refine ENNReal.inv_le_inv.mpr ?_
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0),
      ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
        ⟨ENNReal.inv_ne_top.mpr hp0, ENNReal.inv_ne_top.mpr hq0⟩)]
    exact ENNReal.ofReal_le_ofReal hpq_inv_lt.le
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_sharp (E := E)
    hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac hα_le_r
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [← eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r]
  exact hbound f g hf hg

/-- **Strong-type `MemLp` on the interior fractional surface:** for `0 < s < dim E`,
`1 < p, q < ∞` with `s / dim E < 1 / p + 1 / q`, and `1 / r = 1 / p + 1 / q - s / dim E`,
`f ∈ L^p(E)` and `g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^r(E)`. -/
theorem memLp_bilinearBesselPotential_fractional_interior {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_bilinearBesselPotential_fractional_interior (E := E)
    hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac
  exact memLp_iff.mpr <| (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top

end FractionalSurface

/-! ### Supercritical Fractional Weak Type and Complete Open-Strip Interpolation -/

section SupercriticalOpenStrip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unified weak-type `L^{r, ∞}` estimate across the entire supercritical fractional surface:**
for `0 < s < dim E`, all `1 ≤ p, q ≤ ∞` with `s / dim E < 1 / p + 1 / q`, and
`IsFractionalExponent (dim E) s p q r`, `𝒥_s` maps `L^p(E) × L^q(E) → L^{r, ∞}(E)` boundedly. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_fractional_weak {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hr_inv_pos : 0 < (r⁻¹).toReal := by
    rw [(isFractionalExponent_iff _ _ _ _ _).mp hfrac]; linarith
  obtain ⟨hr0, hrtop⟩ := ne_zero_and_ne_top_of_inv_toReal_pos hr_inv_pos
  rcases eq_or_ne p ∞ with rfl | hptop
  · have hqtop : q ≠ ∞ := fun h ↦ by
      simp only [h, ENNReal.inv_top, ENNReal.toReal_zero, add_zero] at hpq_gt
      exact (div_pos hs (hs.trans hsd)).not_ge hpq_gt.le
    have hqsd : s / d < (q⁻¹).toReal := by simpa using hpq_gt
    have hqr : (r⁻¹).toReal = (q⁻¹).toReal - s / d := by
      simpa using (isFractionalExponent_iff d s ∞ q r).mp hfrac
    exact exists_eLorentzNorm_bilinearBesselPotential_top_left_top_le (E := E) hs hsd hq1 hqsd hqr
  rcases eq_or_ne q ∞ with rfl | hqtop
  · have hpsd : s / d < (p⁻¹).toReal := by simpa using hpq_gt
    have hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / d := by
      simpa using (isFractionalExponent_iff d s p ∞ r).mp hfrac
    exact exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le (E := E) hs hsd hp1 hpsd hpr
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
    · have hr_eq : r = ENNReal.ofReal (d / (2 * d - s)) := by
        have h2ds : 0 < 2 * d - s := by linarith
        have hrinv_eq : r⁻¹ = (ENNReal.ofReal (d / (2 * d - s)))⁻¹ := by
          have h1 : r⁻¹ = ENNReal.ofReal ((r⁻¹).toReal) :=
            (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0)).symm
          have h2 : (r⁻¹).toReal = (2 * d - s) / d := by
            rw [(isFractionalExponent_iff d s 1 1 r).mp hfrac, inv_one, ENNReal.toReal_one]
            field_simp [(hs.trans hsd).ne']
            ring
          rw [h1, h2, ← inv_div d (2 * d - s),
            ENNReal.ofReal_inv_of_pos (div_pos (hs.trans hsd) h2ds)]
        exact (inv_inv r).symm.trans (congr_arg Inv.inv hrinv_eq |>.trans (inv_inv _))
      rw [hr_eq]
      exact exists_eLorentzNorm_bilinearBesselPotential_one_one_top_le (E := E) hs hsd
    · have hqr : 1 + (q⁻¹).toReal = (r⁻¹).toReal + s / d := by
        have := (isFractionalExponent_iff d s 1 q r).mp hfrac
        simp only [inv_one, ENNReal.toReal_one] at this
        linarith
      exact exists_eLorentzNorm_bilinearBesselPotential_one_left_le (E := E) hs hsd hq1_lt hqtop
        hqr le_top
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have hpr : (p⁻¹).toReal + 1 = (r⁻¹).toReal + s / d := by
      have := (isFractionalExponent_iff d s p 1 r).mp hfrac
      simp only [inv_one, ENNReal.toReal_one] at this
      linarith
    exact exists_eLorentzNorm_bilinearBesselPotential_one_right_le (E := E) hs hsd hp1_lt hptop
      hpr le_top
  · obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_interior
      (E := E) hs hsd hp1_lt hptop hq1_lt hqtop hpq_gt hfrac
      ENNReal.top_ne_zero ENNReal.top_ne_zero ENNReal.top_ne_zero (by simp)
    refine ⟨C, hC, fun f g hf hg ↦ (hbound f g hf hg).trans ?_⟩
    rw [← eLorentzNorm_same_eq_eLpNorm hf p, ← eLorentzNorm_same_eq_eLpNorm hg q]
    exact mul_le_mul' (mul_le_mul' le_rfl (eLorentzNorm_top_right_le_same f p volume))
      (eLorentzNorm_top_right_le_same g q volume)

/-- **Complete supercritical open-strip Lorentz estimate:** for `0 < s < dim E`, all
`1 ≤ p, q ≤ ∞` with `s / dim E < 1 / p + 1 / q`, all `r` satisfying
`1 / p + 1 / q - s / dim E < 1 / r < 1 / p + 1 / q`, and every `0 < α ≤ ∞`,
`𝒥_s` maps `L^p(E) × L^q(E) → L^{r, α}(E)` boundedly. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_supercritical_openStrip {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hr_gt : (p⁻¹).toReal + (q⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) < (r⁻¹).toReal)
    (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal) (hα0 : α ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hsd_pos : 0 < s / d := div_pos hs hd
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'
  set r₁ : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹
  have hpq_top : p⁻¹ + q⁻¹ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hp_inv_top, hq_inv_top⟩
  have hpq_pos : 0 < (p⁻¹).toReal + (q⁻¹).toReal := hsd_pos.trans hpq_gt
  have hpq_ne0 : p⁻¹ + q⁻¹ ≠ 0 := fun h0 ↦ by
    have hto := ENNReal.toReal_add hp_inv_top hq_inv_top
    rw [h0, ENNReal.toReal_zero] at hto
    linarith
  have hr₁0 : r₁ ≠ 0 := ENNReal.inv_ne_zero.mpr hpq_top
  have hr₁top : r₁ ≠ ∞ := ENNReal.inv_ne_top.mpr hpq_ne0
  have hr₁_leb : IsLebesgueExponent p q r₁ := by
    rw [isLebesgueExponent_iff, inv_inv, ENNReal.toReal_add hp_inv_top hq_inv_top]
  set c₂ : ℝ := (p⁻¹).toReal + (q⁻¹).toReal - s / d
  have hc₂_pos : 0 < c₂ := sub_pos.mpr hpq_gt
  set r₂ : ℝ≥0∞ := ENNReal.ofReal c₂⁻¹
  have hr₂0 : r₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc₂_pos)).ne'
  have hr₂top : r₂ ≠ ∞ := ENNReal.ofReal_ne_top
  have hr₂_inv : (r₂⁻¹).toReal = c₂ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_pos.mpr hc₂_pos).le, inv_inv]
  have hr₂_frac : IsFractionalExponent d s p q r₂ := by
    rw [isFractionalExponent_iff, hr₂_inv]
  have hr₁_inv : (r₁⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal := by
    rw [inv_inv, ENNReal.toReal_add hp_inv_top hq_inv_top]
  have hr₁₂ : r₁ < r₂ := by
    rw [← inv_inv r₁, ← inv_inv r₂, ENNReal.inv_lt_inv]
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₂0),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₁0)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by rw [hr₁_inv]; exact hpq_pos)).mpr ?_
    rw [hr₂_inv, hr₁_inv]; exact sub_lt_self _ hsd_pos
  obtain ⟨A, hA, hbd₁⟩ := exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent (E := E)
    hs hsd hp1 hq1 hr₁0 hr₁_leb
  obtain ⟨B, hB, hbd₂⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_weak (E := E)
    hs hsd hp1 hq1 hpq_gt hr₂_frac
  set θ : ℝ := ((r₁⁻¹).toReal - (r⁻¹).toReal) / (s / d)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr (hr₁_inv ▸ hr_lt)) hsd_pos
  have hθ1 : θ < 1 := (div_lt_one hsd_pos).mpr (by rw [hr₁_inv]; linarith)
  have hrθ : (r⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * (r₂⁻¹).toReal := by
    rw [hr₁_inv, hr₂_inv]
    have h12 : (p⁻¹).toReal + (q⁻¹).toReal - ((p⁻¹).toReal + (q⁻¹).toReal - s / d) = s / d := by
      ring
    calc (r⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal - θ * (s / d) := by
          simp only [θ, hr₁_inv]; field_simp [hsd_pos.ne']; ring
      _ = (1 - θ) * ((p⁻¹).toReal + (q⁻¹).toReal) + θ * ((p⁻¹).toReal + (q⁻¹).toReal - s / d) :=
          by ring
  obtain ⟨C, hC, hinterp⟩ := exists_eLorentzNorm_bilinearBesselPotential_interp_le (E := E)
    hs (p := p) (q := q) hr₁0 hr₁₂ hθ0 hθ1 hα0 hrθ
  exact ⟨C * A ^ (1 - θ) * B ^ θ, by positivity,
    fun f g hf hg ↦ hinterp hA hB f g hf hg (hbd₁ f g hf hg) (hbd₂ f g hf hg)⟩

/-- **Complete supercritical open-strip `MemLorentz` membership:** for `0 < s < dim E`, all
`1 ≤ p, q ≤ ∞` with `s / dim E < 1 / p + 1 / q`, all `r` with
`1 / p + 1 / q - s / dim E < 1 / r < 1 / p + 1 / q`, and every `0 < α ≤ ∞`, `f ∈ L^p(E)` and
`g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^{r, α}(E)`. -/
theorem memLorentz_bilinearBesselPotential_supercritical_openStrip {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hr_gt : (p⁻¹).toReal + (q⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) < (r⁻¹).toReal)
    (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal) (hα0 : α ≠ 0)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_supercritical_openStrip
    (E := E) hs hsd hp1 hq1 hpq_gt hr_gt hr_lt hα0
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
  exact (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top)

/-- **Complete supercritical open-strip strong `L^r` bound (`α = r`):** for `0 < s < dim E`, all
`1 ≤ p, q ≤ ∞` with `s / dim E < 1 / p + 1 / q`, and `1 / p + 1 / q - s / dim E < 1 / r < 1 / p
+ 1 / q`, `𝒥_s` maps `L^p(E) × L^q(E) → L^r(E)` boundedly. -/
theorem exists_eLpNorm_bilinearBesselPotential_supercritical_openStrip {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hr_gt : (p⁻¹).toReal + (q⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) < (r⁻¹).toReal)
    (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  have hr0 : r ≠ 0 := (ne_zero_and_ne_top_of_inv_toReal_pos
    ((sub_pos.mpr hpq_gt).trans hr_gt)).1
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_supercritical_openStrip
    (E := E) hs hsd hp1 hq1 hpq_gt hr_gt hr_lt hr0
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [← eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r]
  exact hbound f g hf hg

/-- **Complete supercritical open-strip strong `MemLp` (`α = r`):** for `0 < s < dim E`, all
`1 ≤ p, q ≤ ∞` with `s / dim E < 1 / p + 1 / q`, and `1 / p + 1 / q - s / dim E < 1 / r < 1 / p
+ 1 / q`, `f ∈ L^p(E)` and `g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^r(E)`. -/
theorem memLp_bilinearBesselPotential_supercritical_openStrip {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hr_gt : (p⁻¹).toReal + (q⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) < (r⁻¹).toReal)
    (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume := by
  have hr0 : r ≠ 0 := (ne_zero_and_ne_top_of_inv_toReal_pos
    ((sub_pos.mpr hpq_gt).trans hr_gt)).1
  exact (memLorentz_same_iff_memLp (bilinearBesselPotential s f g) r volume).mp
    (memLorentz_bilinearBesselPotential_supercritical_openStrip hs hsd hp1 hq1 hpq_gt hr_gt hr_lt
      hr0 hf hg)

end SupercriticalOpenStrip

end Papers.arxiv_2603_15962
