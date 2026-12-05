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

public import Papers.arxiv_2603_15962.FractionalSharpness
public import Papers.arxiv_2603_15962.LebesgueBounds
public import Papers.arxiv_2603_15962.LinearEndpoint
public import Papers.arxiv_2603_15962.SubcriticalInterp
public import Papers.arxiv_2603_15962.ThreePointInterp

import PaperLib.Analysis.Interpolation.RestrictedWeakType
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Critical-Fiber Positive Bounds and Endpoint Sharpness Extensions

Complements Sections 3, 6, and 7 of Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel
Potentials* (`arXiv:2603.15962v1`), closing the remaining boundary fibers and sharpness extensions
under standard Lean axioms:

1. **Critical vertical fiber (`1 / p + 1 / q = s / dim E`, `0 < 1 / r < s / dim E`)**:
   * **Interior critical fiber (`1 < p, q < ∞`)**: a symmetric three-point perturbation connecting
     `(p₀, q₀, r₀)` on the Lebesgue plane (`1 / r₀ = 1 / p₀ + 1 / q₀`) with two points
     `(p₁, q₁, r_*)`, `(p₂, q₂, r_*)` strictly inside the subcritical prism yields weak-type
     `L^{r₂, ∞}` estimates via `ThreePointInterp`, which interpolate with `LebesgueBounds`
     (`L^{d/s}`) via `SubcriticalInterp` to give `𝒥_s : L^p(E) × L^q(E) → L^{r, α}(E)` and
     `L^r(E)` for every `0 < 1 / r < s / dim E` and `0 < α ≤ ∞`.
   * **Boundary critical fiber (`(d / s, ∞)` and `(∞, d / s)`)**: applying Stein–Weiss / Hunt
     off-diagonal restricted weak-type interpolation (`RestrictedWeakType`) to a measurable-envelope
     operator of `J_s^+` between an Aronszajn–Smith endpoint `p₀ < d / s` and a subcritical `L^∞`
     endpoint `p₁ > d / s`, then interpolating against `LebesgueBounds`, yields
     `𝒥_s : L^{d/s} × L^∞ → L^{r, α}` and `L^∞ × L^{d/s} → L^{r, α}` for all
     `0 < 1 / r < s / dim E` and `0 < α ≤ ∞`.
2. **Supercritical `L^∞` failure (`1 / p + 1 / q > s / dim E`, `r = ∞`)**:
   testing small-ball indicators `(ball 0 R).indicator 1` as `R → 0⁺` shows that `𝒥_s` fails to
   map `L^p(E) × L^q(E) → L^∞(E)` whenever `s / dim E < 1 / p + 1 / q`
   (`not_exists_bilinearBesselPotential_top_bound_of_supercritical`).
3. **Full `L^p × L^1` and `L^1 × L^q` red-boundary Lorentz sharpness (`1 ≤ p < ∞`, `0 < α < p`)**:
   pairing `radialLogProfile (dim E / p) b 1` with approximate-identity ball averages and passing
   to the limit via `eLorentzNorm_le_of_tendsto_ae` establishes failure of `L^p × L^1 → L^{r, α}`
   and `L^1 × L^q → L^{r, α}` across the entire `q = 1` and `p = 1` fractional edges including
   `p = q = 1` (`not_exists_bilinearBesselPotential_lorentz_bound_one_right_all`,
   `not_exists_bilinearBesselPotential_lorentz_bound_one_left_all`).

## Main declarations

* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_criticalFiber`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_criticalFiber`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBesselPotential_criticalFiber`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_criticalFiber`.
* `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_top_bound_of_supercritical`.
* `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_lorentz_bound_one_right_all`,
  `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_lorentz_bound_one_left_all`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  Sections 3, 6.2–6.3, 7.2, and 8 (`\label{lem:interp-LPLQ}`,
  and the vertical interpolation fibers above `(Q₁, Q₂)` in the Section 8 polytope).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma inv_toReal_pos_ne {r : ℝ≥0∞} (hr : 0 < (r⁻¹).toReal) : r ≠ 0 ∧ r ≠ ∞ :=
  ⟨fun h ↦ by simp [h] at hr, fun h ↦ by simp [h] at hr⟩

private lemma ofReal_inv_inv_toReal {x : ℝ} (hx : 0 < x) :
    ((ENNReal.ofReal x⁻¹)⁻¹).toReal = x := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_pos.mpr hx).le, inv_inv]

private lemma eLpNorm_indicator_one_le_of_set (A : Set E) (hA : MeasurableSet A) (p : ℝ≥0∞) :
    eLpNorm (A.indicator (1 : E → ℝ)) p volume ≤ volume A ^ (p⁻¹).toReal := by
  simpa only [Pi.one_def, eNorm_one, one_mul, one_div, ENNReal.toReal_inv] using
    eLpNorm_indicator_const_le (μ := (volume : Measure E)) (s := A) (1 : ℝ) p hA.nullMeasurableSet

/-! ### Section 1: Interior Critical Fiber (`1 < p, q < ∞`, `1 / p + 1 / q = s / dim E`) -/

section InteriorCriticalFiber

private lemma exists_threePoint_critical_geom {sd a b c : ℝ} (hsd0 : 0 < sd) (hsd1 : sd < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b = sd) (hc0 : 0 < c) (hcsd : c < sd) :
    ∃ (a_k b_k c_k θ : Fin 3 → ℝ),
      (∀ k, 0 < a_k k ∧ a_k k < 1) ∧ (∀ k, 0 < b_k k ∧ b_k k < 1) ∧
      (∀ k, 0 < c_k k ∧ c_k k < 1) ∧
      c_k 0 = a_k 0 + b_k 0 ∧
      a_k 1 + b_k 1 < sd ∧ c_k 1 < a_k 1 + b_k 1 ∧
      a_k 2 + b_k 2 < sd ∧ c_k 2 < a_k 2 + b_k 2 ∧
      (∀ k, 0 < θ k ∧ θ k < 1) ∧ θ 0 + θ 1 + θ 2 = 1 ∧
      a = ∑ k : Fin 3, θ k * a_k k ∧
      b = ∑ k : Fin 3, θ k * b_k k ∧
      c = ∑ k : Fin 3, θ k * c_k k ∧
      AreThreePointsNoncollinear2D (a_k 0, b_k 0) (a_k 1, b_k 1) (a_k 2, b_k 2) ∧
      AreThreePointsNoncollinear2D (a_k 0, c_k 0) (a_k 1, c_k 1) (a_k 2, c_k 2) ∧
      AreThreePointsNoncollinear2D (b_k 0, c_k 0) (b_k 1, c_k 1) (b_k 2, c_k 2) := by
  set θ₀ : ℝ := c / (2 * sd)
  have hθ₀0 : 0 < θ₀ := div_pos hc0 (by positivity)
  have hθ₀_half : θ₀ < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hθ₀1 : θ₀ < 1 := hθ₀_half.trans (by norm_num)
  set θ₁ : ℝ := (1 - θ₀) / 2
  have hθ₁0 : 0 < θ₁ := by dsimp only [θ₁]; linarith
  have hθ₁1 : θ₁ < 1 := by dsimp only [θ₁]; linarith
  set u₀ : ℝ := (c / 2) / (1 - θ₀)
  have hu₀_pos : 0 < u₀ := div_pos (half_pos hc0) (sub_pos.mpr hθ₀1)
  have hθ₀_sd : θ₀ * sd = c / 2 := by simp only [θ₀]; field_simp [hsd0.ne']
  have hu₀_lt_sd : u₀ < sd := by
    rw [div_lt_iff₀ (sub_pos.mpr hθ₀1)]
    have hmul : sd * (1 - θ₀) = sd - θ₀ * sd := by ring
    linarith
  set S_gap : ℝ := sd - u₀
  have hS_gap : 0 < S_gap := sub_pos.mpr hu₀_lt_sd
  set δ : ℝ := min (min a b) (min (1 - sd) (min u₀ S_gap)) / 4
  have hδ0 : 0 < δ := by positivity
  set ε : ℝ := δ / 2
  have hε0 : 0 < ε := half_pos hδ0
  have hδ_ab : δ ≤ min a b / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ_1sd : δ ≤ (1 - sd) / 4 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_u₀ : δ ≤ u₀ / 4 :=
    div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
  have hmin_a : min a b ≤ a := min_le_left a b
  have hmin_b : min a b ≤ b := min_le_right a b
  have hθδ_pos : 0 < θ₀ * δ := mul_pos hθ₀0 hδ0
  have h1θδ_pos : 0 < (1 - θ₀) * δ := mul_pos (sub_pos.mpr hθ₀1) hδ0
  have hθδ_le : θ₀ * δ ≤ δ := mul_le_of_le_one_left hδ0.le hθ₀1.le
  have h1θδ_le : (1 - θ₀) * δ ≤ δ := mul_le_of_le_one_left hδ0.le (by linarith)
  have hδ_a : 4 * δ ≤ a := by linarith
  have hδ_b : 4 * δ ≤ b := by linarith
  have hδ_1sd' : 4 * δ ≤ 1 - sd := by linarith
  have hδ_u₀' : 4 * δ ≤ u₀ := by linarith
  have hε_eq : ε = δ / 2 := rfl
  set c₀ : ℝ := sd + 2 * (1 - θ₀) * δ
  set u : ℝ := u₀ - 2 * θ₀ * δ
  let a_k : Fin 3 → ℝ := ![a + (1 - θ₀) * δ, a - θ₀ * δ - ε, a - θ₀ * δ + ε]
  let b_k : Fin 3 → ℝ := ![b + (1 - θ₀) * δ, b - θ₀ * δ + ε, b - θ₀ * δ - ε]
  let c_k : Fin 3 → ℝ := ![c₀, u, u]
  let θ : Fin 3 → ℝ := ![θ₀, θ₁, θ₁]
  have ha₀_bds : 0 < a + (1 - θ₀) * δ ∧ a + (1 - θ₀) * δ < 1 :=
    ⟨by linarith, by linarith⟩
  have hb₀_bds : 0 < b + (1 - θ₀) * δ ∧ b + (1 - θ₀) * δ < 1 :=
    ⟨by linarith, by linarith⟩
  have ha₁_bds : 0 < a - θ₀ * δ - ε ∧ a - θ₀ * δ - ε < 1 :=
    ⟨by linarith, by linarith⟩
  have ha₂_bds : 0 < a - θ₀ * δ + ε ∧ a - θ₀ * δ + ε < 1 :=
    ⟨by linarith, by linarith⟩
  have hb₁_bds : 0 < b - θ₀ * δ + ε ∧ b - θ₀ * δ + ε < 1 :=
    ⟨by linarith, by linarith⟩
  have hb₂_bds : 0 < b - θ₀ * δ - ε ∧ b - θ₀ * δ - ε < 1 :=
    ⟨by linarith, by linarith⟩
  have hc₀_bds : 0 < c₀ ∧ c₀ < 1 :=
    ⟨by dsimp only [c₀]; linarith, by dsimp only [c₀]; linarith⟩
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_lt1 : u < 1 := by dsimp only [u]; linarith
  have hsub1 : a - θ₀ * δ - ε + (b - θ₀ * δ + ε) < sd := by linarith
  have hsub1_u : u < a - θ₀ * δ - ε + (b - θ₀ * δ + ε) := by
    dsimp only [u]; linarith [hu₀_lt_sd]
  have hsub2 : a - θ₀ * δ + ε + (b - θ₀ * δ - ε) < sd := by linarith
  have hsub2_u : u < a - θ₀ * δ + ε + (b - θ₀ * δ - ε) := by
    dsimp only [u]; linarith [hu₀_lt_sd]
  have huc₀_ne : u - c₀ ≠ 0 := by
    dsimp only [u, c₀]
    intro h
    linarith [hu₀_lt_sd, hθδ_pos, h1θδ_pos]
  have hdet1 : 4 * δ * ε ≠ 0 := by positivity
  have hdet2 : (-2 * ε) * (u - c₀) ≠ 0 := mul_ne_zero (by linarith) huc₀_ne
  have hdet3 : (2 * ε) * (u - c₀) ≠ 0 := mul_ne_zero (by linarith) huc₀_ne
  refine ⟨a_k, b_k, c_k, θ, fin3_forall ha₀_bds ha₁_bds ha₂_bds,
    fin3_forall hb₀_bds hb₁_bds hb₂_bds, fin3_forall hc₀_bds ⟨hu_pos, hu_lt1⟩ ⟨hu_pos, hu_lt1⟩,
    ?_, hsub1, hsub1_u, hsub2, hsub2_u, fin3_forall ⟨hθ₀0, hθ₀1⟩ ⟨hθ₁0, hθ₁1⟩ ⟨hθ₁0, hθ₁1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c₀ = a + (1 - θ₀) * δ + (b + (1 - θ₀) * δ); dsimp only [c₀]; linarith
  · change θ₀ + θ₁ + θ₁ = 1; dsimp only [θ₁]; ring
  · rw [Fin.sum_univ_three]
    change a = θ₀ * (a + (1 - θ₀) * δ) + θ₁ * (a - θ₀ * δ - ε) + θ₁ * (a - θ₀ * δ + ε)
    dsimp only [θ₁]; ring
  · rw [Fin.sum_univ_three]
    change b = θ₀ * (b + (1 - θ₀) * δ) + θ₁ * (b - θ₀ * δ + ε) + θ₁ * (b - θ₀ * δ - ε)
    dsimp only [θ₁]; ring
  · rw [Fin.sum_univ_three]
    change c = θ₀ * c₀ + θ₁ * u + θ₁ * u
    have h1u : (1 - θ₀) * u₀ = c / 2 := by
      simp only [u₀]; field_simp [(sub_pos.mpr hθ₀1).ne']
    calc c = c / 2 + c / 2 := by ring
      _ = θ₀ * sd + (1 - θ₀) * u₀ := by rw [hθ₀_sd, h1u]
      _ = θ₀ * c₀ + θ₁ * u + θ₁ * u := by dsimp only [c₀, u, θ₁]; ring
  · rw [areThreePointsNoncollinear2D_iff]
    change (a - θ₀ * δ - ε - (a + (1 - θ₀) * δ)) * (b - θ₀ * δ - ε - (b + (1 - θ₀) * δ)) -
      (a - θ₀ * δ + ε - (a + (1 - θ₀) * δ)) * (b - θ₀ * δ + ε - (b + (1 - θ₀) * δ)) ≠ 0
    exact fun h ↦ hdet1 (by linarith [show (a - θ₀ * δ - ε - (a + (1 - θ₀) * δ)) *
      (b - θ₀ * δ - ε - (b + (1 - θ₀) * δ)) - (a - θ₀ * δ + ε - (a + (1 - θ₀) * δ)) *
      (b - θ₀ * δ + ε - (b + (1 - θ₀) * δ)) = 4 * δ * ε by ring])
  · rw [areThreePointsNoncollinear2D_iff]
    change (a - θ₀ * δ - ε - (a + (1 - θ₀) * δ)) * (u - c₀) -
      (a - θ₀ * δ + ε - (a + (1 - θ₀) * δ)) * (u - c₀) ≠ 0
    exact fun h ↦ hdet2 (by
      calc (-2 * ε) * (u - c₀) = (a - θ₀ * δ - ε - (a + (1 - θ₀) * δ)) * (u - c₀) -
          (a - θ₀ * δ + ε - (a + (1 - θ₀) * δ)) * (u - c₀) := by ring
        _ = 0 := h)
  · rw [areThreePointsNoncollinear2D_iff]
    change (b - θ₀ * δ + ε - (b + (1 - θ₀) * δ)) * (u - c₀) -
      (b - θ₀ * δ - ε - (b + (1 - θ₀) * δ)) * (u - c₀) ≠ 0
    exact fun h ↦ hdet3 (by
      calc (2 * ε) * (u - c₀) = (b - θ₀ * δ + ε - (b + (1 - θ₀) * δ)) * (u - c₀) -
          (b - θ₀ * δ - ε - (b + (1 - θ₀) * δ)) * (u - c₀) := by ring
        _ = 0 := h)

private lemma exists_eLorentzNorm_criticalFiber_interior_weak {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr_pos_inv : 0 < (r⁻¹).toReal) (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hsd0 : 0 < s / d := div_pos hs hd
  have hsd1 : s / d < 1 := (div_lt_one hd).mpr hsd
  rw [isCriticalLinftyExponent_iff] at hcrit
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have ha0 : 0 < (p⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hp0 hptop)
  have hb0 : 0 < (q⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hq0 hqtop)
  obtain ⟨hr0, _⟩ := inv_toReal_pos_ne hr_pos_inv
  obtain ⟨a_k, b_k, c_k, θ, ha_bds, hb_bds, hc_bds, hc0_eq, hsub1, hsub1_u, hsub2, hsub2_u,
      hθ_bds, hθ_sum, hp_bary, hq_bary, hr_bary, hnc_pq, hnc_pr, hnc_qr⟩ :=
    exists_threePoint_critical_geom hsd0 hsd1 ha0 hb0 hcrit hr_pos_inv hr_lt
  let p_k : Fin 3 → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (a_k k)⁻¹
  let q_k : Fin 3 → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (b_k k)⁻¹
  let r_k : Fin 3 → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (c_k k)⁻¹
  have hp_k_eq : ∀ k, ((p_k k)⁻¹).toReal = a_k k := fun k ↦
    ofReal_inv_inv_toReal (ha_bds k).1
  have hq_k_eq : ∀ k, ((q_k k)⁻¹).toReal = b_k k := fun k ↦
    ofReal_inv_inv_toReal (hb_bds k).1
  have hr_k_eq : ∀ k, ((r_k k)⁻¹).toReal = c_k k := fun k ↦
    ofReal_inv_inv_toReal (hc_bds k).1
  have hp_k1 : ∀ k, 1 ≤ p_k k := fun k ↦ by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← one_div]
    exact (one_le_div (ha_bds k).1).mpr (ha_bds k).2.le
  have hq_k1 : ∀ k, 1 ≤ q_k k := fun k ↦ by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← one_div]
    exact (one_le_div (hb_bds k).1).mpr (hb_bds k).2.le
  have hr_k0 : ∀ k, r_k k ≠ 0 := fun k ↦
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hc_bds k).1)).ne'
  have hr_ktop : ∀ k, r_k k ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent (E := E)
    hs hsd (hp_k1 0) (hq_k1 0) (hr_k0 0) (by
      rw [isLebesgueExponent_iff, hr_k_eq 0, hp_k_eq 0, hq_k_eq 0, hc0_eq])
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_eLorentzNorm_bilinearBesselPotential_le_of_subcritical (E := E)
    hs hsd (hp_k1 1) (hq_k1 1)
    (by rw [isSubcriticalLinftyExponent_iff, hp_k_eq 1, hq_k_eq 1]; exact hsub1)
    (hr_k0 1) (hr_ktop 1)
    (by rw [hr_k_eq 1, hp_k_eq 1, hq_k_eq 1]; exact hsub1_u) ENNReal.top_ne_zero
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_eLorentzNorm_bilinearBesselPotential_le_of_subcritical (E := E)
    hs hsd (hp_k1 2) (hq_k1 2)
    (by rw [isSubcriticalLinftyExponent_iff, hp_k_eq 2, hq_k_eq 2]; exact hsub2)
    (hr_k0 2) (hr_ktop 2)
    (by rw [hr_k_eq 2, hp_k_eq 2, hq_k_eq 2]; exact hsub2_u) ENNReal.top_ne_zero
  let C_k : Fin 3 → ℝ := ![C₀, C₁, C₂]
  have hrwk : ∀ k : Fin 3, IsBilinearRestrictedWeakType (volume : Measure E) volume volume
      (bilinearBesselPotential s) (p_k k) (q_k k) (r_k k) (C_k k) := by
    refine fin3_forall ?_ ?_ ?_
    · change IsBilinearRestrictedWeakType volume volume volume
        (bilinearBesselPotential s) (p_k 0) (q_k 0) (r_k 0) C₀
      rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right _ _ _ _ (hr_k0 0) (hr_ktop 0)]
      refine ⟨hC₀, fun A B hA _ hB _ ↦ ?_⟩
      have hindA := eLpNorm_indicator_one_le_of_set A hA (p_k 0)
      have hindB := eLpNorm_indicator_one_le_of_set B hB (q_k 0)
      have hm := aestronglyMeasurable_bilinearBesselPotential hs
        (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable
      refine (eLorentzNorm_top_right_le_same _ (r_k 0) volume).trans ?_
      rw [eLorentzNorm_same_eq_eLpNorm hm (r_k 0)]
      exact (hbd₀ _ _ (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable).trans
        (mul_le_mul' (mul_le_mul' le_rfl hindA) hindB)
    · change IsBilinearRestrictedWeakType volume volume volume
        (bilinearBesselPotential s) (p_k 1) (q_k 1) (r_k 1) C₁
      rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right _ _ _ _ (hr_k0 1) (hr_ktop 1)]
      refine ⟨hC₁, fun A B hA _ hB _ ↦ ?_⟩
      have hindA := eLpNorm_indicator_one_le_of_set A hA (p_k 1)
      have hindB := eLpNorm_indicator_one_le_of_set B hB (q_k 1)
      exact (hbd₁ _ _ (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable).trans
        (mul_le_mul' (mul_le_mul' le_rfl hindA) hindB)
    · change IsBilinearRestrictedWeakType volume volume volume
        (bilinearBesselPotential s) (p_k 2) (q_k 2) (r_k 2) C₂
      rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right _ _ _ _ (hr_k0 2) (hr_ktop 2)]
      refine ⟨hC₂, fun A B hA _ hB _ ↦ ?_⟩
      have hindA := eLpNorm_indicator_one_le_of_set A hA (p_k 2)
      have hindB := eLpNorm_indicator_one_le_of_set B hB (q_k 2)
      exact (hbd₂ _ _ (measurable_one.indicator hA).aestronglyMeasurable
        (measurable_one.indicator hB).aestronglyMeasurable).trans
        (mul_le_mul' (mul_le_mul' le_rfl hindA) hindB)
  obtain ⟨K, hK, hinterp⟩ := bilinearBesselPotential_three_point_lorentz (E := E) hs
    hp_k1 hq_k1 hr_k0 hr_ktop hp1.le hq1.le hr0 (fun k ↦ (hθ_bds k).1) hθ_sum
    (by simpa only [hp_k_eq] using hp_bary) (by simpa only [hq_k_eq] using hq_bary)
    (by simpa only [hr_k_eq] using hr_bary)
    (by simpa only [hp_k_eq, hq_k_eq] using hnc_pq)
    (by simpa only [hp_k_eq, hr_k_eq] using hnc_pr)
    (by simpa only [hq_k_eq, hr_k_eq] using hnc_qr)
    ENNReal.top_ne_zero ENNReal.top_ne_zero ENNReal.top_ne_zero (by simp)
  refine ⟨K * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2, by
    change 0 < K * C₀ ^ θ 0 * C₁ ^ θ 1 * C₂ ^ θ 2; positivity,
    fun f g hf hg ↦ (hinterp C_k hrwk f g hf hg).trans ?_⟩
  rw [← eLorentzNorm_same_eq_eLpNorm hf p, ← eLorentzNorm_same_eq_eLpNorm hg q]
  exact mul_le_mul' (mul_le_mul' le_rfl (eLorentzNorm_top_right_le_same f p volume))
    (eLorentzNorm_top_right_le_same g q volume)

end InteriorCriticalFiber

/-! ### Section 2: Boundary Critical Fiber (`(d / s, ∞)` and `(∞, d / s)`) -/

section BoundaryCriticalFiber

private noncomputable def besselEnvelope (s : ℝ) (g : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨅ (h : E → ℝ≥0∞) (_ : Measurable h) (_ : g ≤ h), eLinearBesselPotential s h x

private lemma besselEnvelope_eq_of_measurable {s : ℝ} {g : E → ℝ≥0∞} (hg : Measurable g) :
    besselEnvelope s g = eLinearBesselPotential s g := by
  ext x
  refine le_antisymm (iInf₂_le g hg |>.trans (iInf_le _ le_rfl)) ?_
  refine le_iInf fun h ↦ le_iInf fun _ ↦ le_iInf fun hgh ↦ ?_
  rw [eLinearBesselPotential_def, eLinearBesselPotential_def]
  exact lintegral_mono fun y ↦ mul_le_mul' le_rfl (hgh y)

private lemma besselEnvelope_mono (s : ℝ) : Monotone (besselEnvelope s : (E → ℝ≥0∞) → E → ℝ≥0∞) :=
  fun _ _ hfg _ ↦ le_iInf fun h ↦ le_iInf fun hm ↦ le_iInf fun hgh ↦
    iInf₂_le h hm |>.trans (iInf_le _ (hfg.trans hgh))

private lemma besselEnvelope_smul_le [Nontrivial E] {s : ℝ} (hs : 0 < s) (c : ℝ≥0∞) (g : E → ℝ≥0∞)
    (x : E) :
    besselEnvelope s (fun z ↦ c * g z) x ≤ c * besselEnvelope s g x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have hzero : besselEnvelope s (fun z ↦ (0 : ℝ≥0∞) * g z) x ≤
        eLinearBesselPotential s (0 : E → ℝ≥0∞) x :=
      iInf₂_le (0 : E → ℝ≥0∞) measurable_const |>.trans (iInf_le _ (fun z ↦ by simp))
    have hez : eLinearBesselPotential s (0 : E → ℝ≥0∞) x = 0 := by
      rw [eLinearBesselPotential_def]
      simp only [Pi.zero_apply, mul_zero, lintegral_zero]
    rw [hez] at hzero
    exact hzero.trans bot_le
  rcases eq_or_ne c ∞ with rfl | hctop
  · by_cases hpos : besselEnvelope s g x = 0
    · have hex : ∀ n : ℕ, ∃ h : E → ℝ≥0∞, Measurable h ∧ g ≤ h ∧
          eLinearBesselPotential s h x < ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
        have hlt : besselEnvelope s g x < ((n : ℝ≥0∞) + 1)⁻¹ := by
          rw [hpos]
          exact ENNReal.inv_pos.mpr
            (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        obtain ⟨h, hh⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hm, hh'⟩ := iInf_lt_iff.mp hh
        obtain ⟨hle, hh''⟩ := iInf_lt_iff.mp hh'
        exact ⟨h, hm, hle, hh''⟩
      choose h hm hle hbd using hex
      let h_inf : E → ℝ≥0∞ := fun z ↦ ⨅ n : ℕ, h n z
      have hm_inf : Measurable h_inf := Measurable.iInf hm
      have hle_inf : g ≤ h_inf := fun z ↦ le_iInf fun n ↦ hle n z
      have he_zero : eLinearBesselPotential s h_inf x = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
        rw [zero_add]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
        have h1 : eLinearBesselPotential s h_inf x ≤ eLinearBesselPotential s (h n) x := by
          rw [eLinearBesselPotential_def, eLinearBesselPotential_def]
          exact lintegral_mono fun y ↦ mul_le_mul' le_rfl (iInf_le _ n)
        have h2 : ((n : ℝ≥0∞) + 1)⁻¹ < (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal,
            show ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) from by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]]
          exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hε)).mpr hn
        exact (h1.trans (hbd n).le).trans h2.le
      have hmp : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
        simpa [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hk0 : AEMeasurable (fun y : E ↦ ENNReal.ofReal (besselKernel s y)) volume :=
        (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
      have hk_ae : AEMeasurable (fun y : E ↦ ENNReal.ofReal (besselKernel s (x - y))) volume :=
        hk0.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      have hae0 : ∀ᵐ y ∂volume, ENNReal.ofReal (besselKernel s (x - y)) * h_inf y = 0 := by
        rw [eLinearBesselPotential_def] at he_zero
        exact (lintegral_eq_zero_iff' (hk_ae.mul hm_inf.aemeasurable)).mp he_zero
      have hker_pos : ∀ᵐ y ∂volume, 0 < ENNReal.ofReal (besselKernel s (x - y)) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
        exact ENNReal.ofReal_pos.mpr (besselKernel_pos hs (sub_ne_zero.mpr (Ne.symm hy)))
      have hh0 : ∀ᵐ y ∂volume, h_inf y = 0 := by
        filter_upwards [hae0, hker_pos] with y hy0 hypos
        exact (mul_eq_zero.mp hy0).resolve_left hypos.ne'
      have he_top0 : eLinearBesselPotential s (fun z ↦ ∞ * h_inf z) x = 0 := by
        rw [eLinearBesselPotential_def]
        refine (lintegral_eq_zero_iff'
          (hk_ae.mul (measurable_const.mul hm_inf).aemeasurable)).mpr ?_
        filter_upwards [hh0] with y hy
        simp [hy]
      have hle_top_inf : (fun z ↦ ∞ * g z) ≤ (fun z ↦ ∞ * h_inf z) := fun z ↦
        mul_le_mul' le_rfl (hle_inf z)
      calc besselEnvelope s (fun z ↦ ∞ * g z) x
          ≤ eLinearBesselPotential s (fun z ↦ ∞ * h_inf z) x :=
            iInf₂_le (fun z ↦ ∞ * h_inf z) (measurable_const.mul hm_inf) |>.trans
              (iInf_le _ hle_top_inf)
        _ = 0 := he_top0
        _ ≤ ∞ * besselEnvelope s g x := bot_le
    · rw [ENNReal.top_mul hpos]
      exact le_top
  · suffices hdiv : c⁻¹ * besselEnvelope s (fun z ↦ c * g z) x ≤ besselEnvelope s g x by
      calc besselEnvelope s (fun z ↦ c * g z) x
          = c * (c⁻¹ * besselEnvelope s (fun z ↦ c * g z) x) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
        _ ≤ c * besselEnvelope s g x := mul_le_mul' le_rfl hdiv
    refine le_iInf fun h ↦ le_iInf fun hm ↦ le_iInf fun hgh ↦ ?_
    have hstep : besselEnvelope s (fun z ↦ c * g z) x ≤ c * eLinearBesselPotential s h x := by
      have hle_ch : (fun z ↦ c * g z) ≤ (fun z ↦ c * h z) := fun z ↦ mul_le_mul' le_rfl (hgh z)
      have heq : eLinearBesselPotential s (fun z ↦ c * h z) x =
          c * eLinearBesselPotential s h x := by
        rw [eLinearBesselPotential_def, eLinearBesselPotential_def,
          ← lintegral_const_mul' _ _ hctop]
        exact lintegral_congr fun y ↦ by ring
      exact (iInf₂_le (fun z ↦ c * h z) (measurable_const.mul hm) |>.trans
        (iInf_le _ hle_ch)).trans_eq heq
    calc c⁻¹ * besselEnvelope s (fun z ↦ c * g z) x
        ≤ c⁻¹ * (c * eLinearBesselPotential s h x) := mul_le_mul' le_rfl hstep
      _ = eLinearBesselPotential s h x := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

private lemma besselEnvelope_tsum_le {s : ℝ} (hs : 0 < s) (g : ℕ → E → ℝ≥0∞) (x : E) :
    besselEnvelope s (fun z ↦ ∑' n, g n z) x ≤ ∑' n, besselEnvelope s (g n) x := by
  rcases eq_or_ne (∑' n, besselEnvelope s (g n) x) ∞ with htop | hfin
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : ∀ n : ℕ, besselEnvelope s (g n) x <
      besselEnvelope s (g n) x + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    have hgn : besselEnvelope s (g n) x < ∞ :=
      (Summable.le_tsum CompleteLattice.summable n (fun _ _ ↦ bot_le)).trans_lt
        (lt_top_iff_ne_top.mpr hfin)
    exact ENNReal.lt_add_right hgn.ne (mul_ne_zero (ENNReal.coe_pos.mpr hε).ne'
      (pow_ne_zero _ (by simp)))
  have hex : ∀ n : ℕ, ∃ h : E → ℝ≥0∞, Measurable h ∧ g n ≤ h ∧
      eLinearBesselPotential s h x <
        besselEnvelope s (g n) x + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    obtain ⟨h, hh⟩ := iInf_lt_iff.mp (hlt n)
    obtain ⟨hm, hh'⟩ := iInf_lt_iff.mp hh
    obtain ⟨hle, hh''⟩ := iInf_lt_iff.mp hh'
    exact ⟨h, hm, hle, hh''⟩
  choose h hm hle hbd using hex
  let H : E → ℝ≥0∞ := fun z ↦ ∑' n, h n z
  have hHm : Measurable H := Measurable.tsum hm
  have hHle : (fun z ↦ ∑' n, g n z) ≤ H := fun z ↦
    Summable.tsum_le_tsum (fun n ↦ hle n z) CompleteLattice.summable CompleteLattice.summable
  have hmp : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hk_ae : AEMeasurable (fun y : E ↦ ENNReal.ofReal (besselKernel s (x - y))) volume :=
    (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  have hsum_eq : eLinearBesselPotential s H x = ∑' n, eLinearBesselPotential s (h n) x := by
    simp_rw [eLinearBesselPotential_def, H, ← ENNReal.tsum_mul_left]
    exact lintegral_tsum (f := fun n y ↦ ENNReal.ofReal (besselKernel s (x - y)) * h n y)
      fun n ↦ hk_ae.mul (hm n).aemeasurable
  have hgeo : ∑' n : ℕ, (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) = (ε : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
    rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  calc besselEnvelope s (fun z ↦ ∑' n, g n z) x
      ≤ eLinearBesselPotential s H x :=
        iInf₂_le H hHm |>.trans (iInf_le _ hHle)
    _ = ∑' n, eLinearBesselPotential s (h n) x := hsum_eq
    _ ≤ ∑' n, (besselEnvelope s (g n) x + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :=
        Summable.tsum_le_tsum (fun n ↦ (hbd n).le)
          CompleteLattice.summable CompleteLattice.summable
    _ = (∑' n, besselEnvelope s (g n) x) + (ε : ℝ≥0∞) := by
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, hgeo]

private lemma exists_eLorentzNorm_eLinearBesselPotential_critical_weak {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {r : ℝ≥0∞} (hr_pos : 0 < (r⁻¹).toReal)
    (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ≥0∞, AEMeasurable f volume →
      eLorentzNorm (eLinearBesselPotential s f) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / s)) volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  have hsd0 : 0 < s / d := div_pos hs hd
  have hsd1 : s / d < 1 := (div_lt_one hd).mpr hsd
  set p : ℝ≥0∞ := ENNReal.ofReal (d / s)
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hd hs)).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_inv : (p⁻¹).toReal = s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hs).le, inv_div]
  obtain ⟨hr0, hrtop⟩ := inv_toReal_pos_ne hr_pos
  set u : ℝ := min ((1 - s / d) / 2) ((r⁻¹).toReal / 2)
  set v : ℝ := (r⁻¹).toReal / 2
  have hu0 : 0 < u := lt_min (half_pos (sub_pos.mpr hsd1)) (half_pos hr_pos)
  have hv0 : 0 < v := half_pos hr_pos
  have hu1 : u < 1 - s / d :=
    (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hsd1))
  have hv_sd : v < s / d := (half_lt_self hr_pos).trans hr_lt
  set p₀ : ℝ≥0∞ := ENNReal.ofReal (s / d + u)⁻¹
  set q₀ : ℝ≥0∞ := ENNReal.ofReal u⁻¹
  set p₁ : ℝ≥0∞ := ENNReal.ofReal (s / d - v)⁻¹
  have hp₀_inv : (p₀⁻¹).toReal = s / d + u := ofReal_inv_inv_toReal (by positivity)
  have hq₀_inv : (q₀⁻¹).toReal = u := ofReal_inv_inv_toReal hu0
  have hp₁_inv : (p₁⁻¹).toReal = s / d - v := ofReal_inv_inv_toReal (sub_pos.mpr hv_sd)
  have hp₀1 : 1 ≤ p₀ := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← one_div]
    exact (one_le_div (by positivity)).mpr (by linarith)
  have hp₁1 : 1 ≤ p₁ := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← one_div]
    exact (one_le_div (sub_pos.mpr hv_sd)).mpr (by linarith)
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀1).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁1).ne'
  have hp_neq : p₀ ≠ p₁ := fun h ↦ by
    have h1 : (p₀⁻¹).toReal = (p₁⁻¹).toReal := by rw [h]
    rw [hp₀_inv, hp₁_inv] at h1; linarith
  have hq₀0 : q₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu0)).ne'
  have hq₀top : q₀ ≠ ∞ := ENNReal.ofReal_ne_top
  set θ : ℝ := u / (u + v)
  have hθ0 : 0 < θ := div_pos hu0 (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1θ : 1 - θ = v / (u + v) := by dsimp only [θ]; field_simp [(add_pos hu0 hv0).ne']; ring
  set qc_inv : ℝ := u * v / (u + v)
  have hqc_inv0 : 0 < qc_inv := div_pos (mul_pos hu0 hv0) (by positivity)
  have hqc_inv_lt : qc_inv < (r⁻¹).toReal := by
    have hdiv : u / (u + v) < 1 := hθ1
    calc qc_inv = (u / (u + v)) * v := by dsimp only [qc_inv]; ring
      _ < 1 * v := mul_lt_mul_of_pos_right hdiv hv0
      _ = (r⁻¹).toReal / 2 := by simp [v]
      _ < (r⁻¹).toReal := half_lt_self hr_pos
  set q_c : ℝ≥0∞ := ENNReal.ofReal qc_inv⁻¹
  have hqc0 : q_c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hqc_inv0)).ne'
  have hqc_top : q_c ≠ ∞ := ENNReal.ofReal_ne_top
  have hqc_inv_eq : (q_c⁻¹).toReal = qc_inv := ofReal_inv_inv_toReal hqc_inv0
  have hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp0
    have hp₀_inv_top : p₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp₀0
    have hp₁_inv_top : p₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp₁0
    have hrhs_top : ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₀_inv_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₁_inv_top⟩
    rw [← ENNReal.ofReal_toReal hp_inv_top, ← ENNReal.ofReal_toReal hrhs_top]
    congr 1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₀_inv_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₁_inv_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_pos.mpr hθ1).le, ENNReal.toReal_ofReal hθ0.le,
      hp_inv, hp₀_inv, hp₁_inv, h1θ]
    dsimp only [θ]; field_simp [(add_pos hu0 hv0).ne']; ring
  have hq_eq : q_c⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero]
    have hqc_inv_top : q_c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hqc0
    have hq₀_inv_top : q₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq₀0
    rw [← ENNReal.ofReal_toReal hqc_inv_top,
      ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq₀_inv_top)]
    congr 1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hθ1).le, hqc_inv_eq, hq₀_inv, h1θ]
    dsimp only [qc_inv]; ring
  obtain ⟨C₀, hC₀, hlin₀⟩ := exists_eLorentzNorm_eLinearBesselPotential_top_le (E := E) hs hsd
    hp₀1 (by rw [hp₀_inv]; linarith) (by rw [hq₀_inv, hp₀_inv]; ring)
  have hT₀ : HasRestrictedWeakType (besselEnvelope s) (volume : Measure E) (volume : Measure E)
      p₀ q₀ (ENNReal.ofReal C₀) := by
    rw [hasRestrictedWeakType_iff_eLorentzNorm_le hq₀0 hq₀top]
    intro A hA _
    rw [besselEnvelope_eq_of_measurable (measurable_one.indicator hA)]
    refine (hlin₀ _ (measurable_one.indicator hA).aemeasurable).trans ?_
    have hind : eLpNorm (A.indicator (1 : E → ℝ≥0∞)) p₀ volume ≤ volume A ^ (1 / p₀.toReal) := by
      simpa only [Pi.one_def, eNorm_eq_self, one_mul] using
        eLpNorm_indicator_const_le (μ := (volume : Measure E)) (s := A) (1 : ℝ≥0∞) p₀
          hA.nullMeasurableSet
    exact mul_le_mul' le_rfl hind
  have hp₁_sub : IsSubcriticalLinftyExponent d s p₁ ∞ := by
    rw [isSubcriticalLinftyExponent_iff, hp₁_inv, ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
    linarith
  obtain ⟨B₁, hB₁, hsub_lin⟩ :=
    exists_eLpNorm_bilinearBesselPotential_top_le_of_isSubcriticalLinftyExponent (E := E) hs hsd
      hp₁1 le_top hp₁_sub
  have hT₁ : HasRestrictedWeakType (besselEnvelope s) (volume : Measure E) (volume : Measure E)
      p₁ ∞ (ENNReal.ofReal B₁) := by
    rw [hasRestrictedWeakType_top_right_iff]
    intro A hA _
    rw [besselEnvelope_eq_of_measurable (measurable_one.indicator hA)]
    have heq_bi : eLinearBesselPotential s (A.indicator (1 : E → ℝ≥0∞)) =
        fun x ↦ ENNReal.ofReal (bilinearBesselPotential s (A.indicator 1) 1 x) := by
      ext x
      have hmp : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
        simpa [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hint_x : Integrable (fun y : E ↦ besselKernel s y *
          (A.indicator (1 : E → ℝ) (x - y)) * (1 : E → ℝ) (x + y)) volume := by
        refine (integrable_besselKernel (E := E) hs).mono'
          (((integrable_besselKernel (E := E) hs).aestronglyMeasurable.mul
            ((measurable_one.indicator hA).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
            aestronglyMeasurable_const) (ae_of_all _ fun y ↦ ?_)
        have hind_le : ‖A.indicator (1 : E → ℝ) (x - y)‖ ≤ 1 := by
          by_cases h : x - y ∈ A <;> simp [h]
        rw [norm_mul, norm_mul, Pi.one_apply, norm_one, mul_one,
          Real.norm_of_nonneg (besselKernel_nonneg hs y)]
        exact mul_le_of_le_one_right (besselKernel_nonneg hs y) hind_le
      have hnonnegA : ∀ z, 0 ≤ A.indicator (1 : E → ℝ) z :=
        fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
      change eLinearBesselPotential s (A.indicator 1) x =
        ENNReal.ofReal (bilinearBesselPotential s (A.indicator 1) (fun _ ↦ (1 : ℝ)) x)
      rw [ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs hnonnegA
        (fun _ ↦ zero_le_one) x hint_x, eBilinearBesselPotential_def,
        ← hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding,
        eLinearBesselPotential_def]
      refine lintegral_congr fun y ↦ ?_
      have h1 : ENNReal.ofReal (A.indicator (1 : E → ℝ) y) = A.indicator (1 : E → ℝ≥0∞) y := by
        by_cases hy : y ∈ A <;> simp [hy]
      simp [sub_sub_cancel, h1]
    rw [heq_bi]
    have hnorm_ofReal : eLpNorm (fun x ↦ ENNReal.ofReal
        (bilinearBesselPotential s (A.indicator (1 : E → ℝ)) 1 x)) ∞ volume ≤
        eLpNorm (bilinearBesselPotential s (A.indicator (1 : E → ℝ)) 1) ∞ volume := by
      have hm_bi : AEStronglyMeasurable
          (bilinearBesselPotential s (A.indicator (1 : E → ℝ)) 1) volume :=
        aestronglyMeasurable_bilinearBesselPotential hs
          (measurable_one.indicator hA).aestronglyMeasurable
          (aestronglyMeasurable_const (b := (1 : ℝ)))
      refine eLpNorm_mono_eNorm hm_bi.aemeasurable.ennreal_ofReal.aestronglyMeasurable fun x ↦ ?_
      have hnonneg_bi : 0 ≤ bilinearBesselPotential s (A.indicator (1 : E → ℝ)) 1 x :=
        bilinearBesselPotential_nonneg hs
          (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) (fun _ ↦ zero_le_one) x
      rw [eNorm_eq_self, Real.eNorm_eq_ofReal hnonneg_bi]
    have h1norm : eLpNorm (1 : E → ℝ) ∞ volume ≤ 1 := by
      change eLpNorm (fun _ : E ↦ (1 : ℝ)) ∞ volume ≤ 1
      rw [eLpNorm_exponent_top aestronglyMeasurable_const]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun _ ↦ by simp)
    refine hnorm_ofReal.trans ((hsub_lin _ _ (measurable_one.indicator hA).aestronglyMeasurable
      aestronglyMeasurable_const).trans ?_)
    have hind := eLpNorm_indicator_one_le_of_set A hA p₁
    rw [ENNReal.toReal_inv] at hind
    exact (mul_le_mul' (mul_le_mul' le_rfl hind) h1norm).trans_eq (by simp [one_div])
  have hmeas_env : ∀ A : Set E, MeasurableSet A → volume A < ∞ →
      AEMeasurable (besselEnvelope s (A.indicator 1)) volume := fun A hA _ ↦ by
    rw [besselEnvelope_eq_of_measurable (measurable_one.indicator hA)]
    exact aemeasurable_eLinearBesselPotential hs (measurable_one.indicator hA).aemeasurable
  obtain ⟨M, hM_top, hM_bd⟩ := exists_eLorentzNorm_le_of_hasRestrictedWeakType
    hp₀0 hp₁0 hp_neq hq₀0 ENNReal.top_ne_zero hq₀top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top ⟨hθ0, hθ1⟩ ENNReal.top_ne_zero hp_eq hq_eq (besselEnvelope_mono s)
    (besselEnvelope_smul_le hs) (besselEnvelope_tsum_le hs) hmeas_env hT₀ hT₁
  have hq_c_bd : ∀ f : E → ℝ≥0∞, AEMeasurable f volume →
      eLorentzNorm (eLinearBesselPotential s f) q_c ∞ volume ≤
        ENNReal.ofReal (M.toReal + 1) * eLpNorm f p volume := fun f hf ↦ by
    let f' : E → ℝ≥0∞ := hf.mk f
    have hfeq : ∀ x, eLinearBesselPotential s f x = eLinearBesselPotential s f' x := fun x ↦ by
      rw [eLinearBesselPotential_def, eLinearBesselPotential_def]
      exact lintegral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only [f']; rw [hy])
    have hM_le : M ≤ ENNReal.ofReal (M.toReal + 1) := by
      calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_top).symm
        _ ≤ ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    calc eLorentzNorm (eLinearBesselPotential s f) q_c ∞ volume
        = eLorentzNorm (besselEnvelope s f') q_c ∞ volume := by
          rw [funext hfeq, ← besselEnvelope_eq_of_measurable hf.measurable_mk]
      _ ≤ M * eLorentzNorm f' p ∞ volume := hM_bd f' hf.measurable_mk.aemeasurable
      _ ≤ ENNReal.ofReal (M.toReal + 1) * eLpNorm f' p volume := by
          rw [← eLorentzNorm_same_eq_eLpNorm hf.measurable_mk.aestronglyMeasurable p]
          exact mul_le_mul' hM_le (eLorentzNorm_top_right_le_same f' p volume)
      _ = ENNReal.ofReal (M.toReal + 1) * eLpNorm f p volume := by
          rw [eLpNorm_congr_ae hf.ae_eq_mk.symm]
  have hp_lt_qc : p < q_c := by
    rw [← inv_inv p, ← inv_inv q_c, ENNReal.inv_lt_inv,
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hqc0),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0),
      ENNReal.ofReal_lt_ofReal_iff (by rw [hp_inv]; exact hsd0), hqc_inv_eq, hp_inv]
    exact hqc_inv_lt.trans hr_lt
  have hp_one : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hs).mpr hsd.le)
  set α_i : ℝ := (s / d - (r⁻¹).toReal) / (s / d - qc_inv)
  have hden_pos : 0 < s / d - qc_inv := sub_pos.mpr (hqc_inv_lt.trans hr_lt)
  have hα_i0 : 0 < α_i := div_pos (sub_pos.mpr hr_lt) hden_pos
  have hα_i1 : α_i < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hr_interp : (r⁻¹).toReal = (1 - α_i) * (p⁻¹).toReal + α_i * (q_c⁻¹).toReal := by
    rw [hp_inv, hqc_inv_eq]
    have hmul : α_i * (s / d - qc_inv) = s / d - (r⁻¹).toReal := div_mul_cancel₀ _ hden_pos.ne'
    linarith
  obtain ⟨K_i, hK_i, hinterp⟩ := exists_eLorentzNorm_le_const_mul_rpow_of_bounds
    (volume : Measure E) (F := ℝ≥0∞) (α := ∞) hp0 hp_lt_qc hα_i0 hα_i1 ENNReal.top_ne_zero
    hr_interp
  refine ⟨K_i * (1 : ℝ) ^ (1 - α_i) * (M.toReal + 1) ^ α_i, by positivity, fun f hf ↦ ?_⟩
  have h1 : eLpNorm (eLinearBesselPotential s f) p volume ≤
      ENNReal.ofReal 1 * eLpNorm f p volume := by
    have h := eLpNorm_eLinearBesselPotential_le hs hp_one hf
    rwa [eLpNorm_one_besselKernel hs, ← ENNReal.ofReal_one] at h
  exact hinterp zero_lt_one (by positivity) (eLinearBesselPotential s f) (eLpNorm f p volume)
    (aemeasurable_eLinearBesselPotential hs hf).aestronglyMeasurable h1 (hq_c_bd f hf)

private lemma exists_eLorentzNorm_bilinearBesselPotential_critical_boundary_weak {s : ℝ}
    (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) {r : ℝ≥0∞} (hr_pos : 0 < (r⁻¹).toReal)
    (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / s)) volume *
          eLpNorm g ∞ volume := by
  obtain ⟨C, hC, hlin⟩ := exists_eLorentzNorm_eLinearBesselPotential_critical_weak (E := E) hs hsd
    hr_pos hr_lt
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  have hpt : ∀ x, ‖bilinearBesselPotential s f g x‖ₑ ≤
      eLpNorm (fun z ↦ ‖g z‖ₑ) ∞ volume * eLinearBesselPotential s (fun z ↦ ‖f z‖ₑ) x := fun x ↦
    (enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g x).trans
      (eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential hs hf.eNorm hg.eNorm x)
  have hr0 : r ≠ 0 := (inv_toReal_pos_ne hr_pos).1
  have hle_const : eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
      eLpNorm (fun z ↦ ‖g z‖ₑ) ∞ volume *
        eLorentzNorm (eLinearBesselPotential s (fun z ↦ ‖f z‖ₑ)) r ∞ volume := by
    rw [eLorentzNorm_top_right _ hr0 volume, eLorentzNorm_top_right _ hr0 volume]
    simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun t ht ↦ ?_
    have hrearr : volume.decreasingRearrangement (fun x ↦ ‖bilinearBesselPotential s f g x‖ₑ) t ≤
        eLpNorm (fun z ↦ ‖g z‖ₑ) ∞ volume *
          volume.decreasingRearrangement
            (fun x ↦ ‖eLinearBesselPotential s (fun z ↦ ‖f z‖ₑ) x‖ₑ) t := by
      have h1 := volume.decreasingRearrangement_mono (fun x ↦ by simpa using hpt x) t
      have h2 := volume.decreasingRearrangement_const_mul
        (eLinearBesselPotential s (fun z ↦ ‖f z‖ₑ)) (eLpNorm (fun z ↦ ‖g z‖ₑ) ∞ volume) t
      simpa only [eNorm_eq_self] using h1.trans_eq h2
    refine (mul_le_mul' le_rfl hrearr).trans ?_
    rw [mul_left_comm]
    exact le_iSup₂_of_le t ht le_rfl
  refine (hle_const.trans (mul_le_mul' le_rfl (hlin _ hf.eNorm))).trans_eq ?_
  rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]
  ring

end BoundaryCriticalFiber

/-! ### Section 3: Unified Critical-Fiber Bounds (`1 / p + 1 / q = s / dim E`) -/

section UnifiedCriticalFiber

/-- **Unified Lorentz estimate on the critical vertical fiber:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `1 / p + 1 / q = s / dim E`, `0 < 1 / r < s / dim E`, and every `0 < α ≤ ∞`,
`𝒥_s` maps `L^p(E) × L^q(E) → L^{r, α}(E)` boundedly. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_criticalFiber {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr_pos : 0 < (r⁻¹).toReal) (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ))
    (hα0 : α ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hsd0 : 0 < s / d := div_pos hs hd
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'
  set r₁ : ℝ≥0∞ := ENNReal.ofReal (d / s)
  have hr₁0 : r₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hd hs)).ne'
  have hr₁_inv : (r₁⁻¹).toReal = s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hs).le, inv_div]
  have hr₁_leb : IsLebesgueExponent p q r₁ := by
    rw [isLebesgueExponent_iff, hr₁_inv, (isCriticalLinftyExponent_iff d s p q).mp hcrit]
  obtain ⟨A, hA, hbd₁⟩ := exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent (E := E)
    hs hsd hp1 hq1 hr₁0 hr₁_leb
  set r₂ : ℝ≥0∞ := ENNReal.ofReal ((r⁻¹).toReal / 2)⁻¹
  have hr₂_inv : (r₂⁻¹).toReal = (r⁻¹).toReal / 2 := ofReal_inv_inv_toReal (half_pos hr_pos)
  have hr₂0 : r₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (half_pos hr_pos))).ne'
  have hr₂_pos_inv : 0 < (r₂⁻¹).toReal := by rw [hr₂_inv]; exact half_pos hr_pos
  have hr₂_lt : (r₂⁻¹).toReal < s / d := by rw [hr₂_inv]; linarith
  have hB_weak : ∃ B : ℝ, 0 < B ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r₂ ∞ volume ≤
        ENNReal.ofReal B * eLpNorm f p volume * eLpNorm g q volume := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · have hq_eq : q = ENNReal.ofReal (d / s) := by
        have hq_inv_eq : q⁻¹ = (ENNReal.ofReal (d / s))⁻¹ := by
          have hqcrit := (isCriticalLinftyExponent_iff d s ∞ q).mp hcrit
          simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_add] at hqcrit
          rw [← ENNReal.ofReal_toReal hq_inv_top,
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₁0), hqcrit, hr₁_inv]
        exact (inv_inv q).symm.trans (congr_arg Inv.inv hq_inv_eq |>.trans (inv_inv _))
      rw [hq_eq]
      obtain ⟨B, hB, hbd⟩ := exists_eLorentzNorm_bilinearBesselPotential_critical_boundary_weak
        (E := E) hs hsd hr₂_pos_inv hr₂_lt
      refine ⟨B, hB, fun f g hf hg ↦ ?_⟩
      rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
        funext (bilinearBesselPotential_swap s f g)]
      exact (hbd g f hg hf).trans_eq (mul_right_comm _ _ _)
    rcases eq_or_ne q ∞ with rfl | hqtop
    · have hp_eq : p = ENNReal.ofReal (d / s) := by
        have hp_inv_eq : p⁻¹ = (ENNReal.ofReal (d / s))⁻¹ := by
          have hpcrit := (isCriticalLinftyExponent_iff d s p ∞).mp hcrit
          simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero] at hpcrit
          rw [← ENNReal.ofReal_toReal hp_inv_top,
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₁0), hpcrit, hr₁_inv]
        exact (inv_inv p).symm.trans (congr_arg Inv.inv hp_inv_eq |>.trans (inv_inv _))
      rw [hp_eq]
      exact exists_eLorentzNorm_bilinearBesselPotential_critical_boundary_weak
        (E := E) hs hsd hr₂_pos_inv hr₂_lt
    have hp1_lt : 1 < p := by
      refine lt_of_le_of_ne hp1 fun h1 ↦ ?_
      have hcrit1 := (isCriticalLinftyExponent_iff d s p q).mp hcrit
      rw [← h1, inv_one, ENNReal.toReal_one] at hcrit1
      have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
      linarith [ENNReal.toReal_nonneg (a := q⁻¹)]
    have hq1_lt : 1 < q := by
      refine lt_of_le_of_ne hq1 fun h1 ↦ ?_
      have hcrit1 := (isCriticalLinftyExponent_iff d s p q).mp hcrit
      rw [← h1, inv_one, ENNReal.toReal_one] at hcrit1
      have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
      linarith [ENNReal.toReal_nonneg (a := p⁻¹)]
    exact exists_eLorentzNorm_criticalFiber_interior_weak (E := E) hs hsd
      hp1_lt hptop hq1_lt hqtop hcrit hr₂_pos_inv hr₂_lt
  obtain ⟨B, hB, hbd₂⟩ := hB_weak
  have hr₁₂ : r₁ < r₂ := by
    rw [← inv_inv r₁, ← inv_inv r₂, ENNReal.inv_lt_inv,
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₂0),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₁0),
      ENNReal.ofReal_lt_ofReal_iff (by rw [hr₁_inv]; exact hsd0), hr₂_inv, hr₁_inv]
    linarith
  set θ : ℝ := (s / d - (r⁻¹).toReal) / (s / d - (r⁻¹).toReal / 2)
  have hden : 0 < s / d - (r⁻¹).toReal / 2 := by linarith
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hr_lt) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hrθ : (r⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * (r₂⁻¹).toReal := by
    rw [hr₁_inv, hr₂_inv]
    have hmul : θ * (s / d - (r⁻¹).toReal / 2) = s / d - (r⁻¹).toReal := div_mul_cancel₀ _ hden.ne'
    linarith
  obtain ⟨C, hC, hinterp⟩ := exists_eLorentzNorm_bilinearBesselPotential_interp_le (E := E)
    hs (p := p) (q := q) hr₁0 hr₁₂ hθ0 hθ1 hα0 hrθ
  exact ⟨C * A ^ (1 - θ) * B ^ θ, by positivity,
    fun f g hf hg ↦ hinterp hA hB f g hf hg (hbd₁ f g hf hg) (hbd₂ f g hf hg)⟩

/-- **`MemLorentz` membership on the critical vertical fiber:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `1 / p + 1 / q = s / dim E`, `0 < 1 / r < s / dim E`, and `0 < α ≤ ∞`,
`f ∈ L^p(E)` and `g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^{r, α}(E)`. -/
theorem memLorentz_bilinearBesselPotential_criticalFiber {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr_pos : 0 < (r⁻¹).toReal) (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ))
    (hα0 : α ≠ 0) {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_criticalFiber (E := E)
    hs hsd hp1 hq1 hcrit hr_pos hr_lt hα0
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
  exact (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top)

/-- **Strong `L^r` estimate on the critical vertical fiber:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `1 / p + 1 / q = s / dim E`, and `0 < 1 / r < s / dim E`,
`𝒥_s` maps `L^p(E) × L^q(E) → L^r(E)` boundedly. -/
theorem exists_eLpNorm_bilinearBesselPotential_criticalFiber {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr_pos : 0 < (r⁻¹).toReal) (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  have hr0 : r ≠ 0 := (inv_toReal_pos_ne hr_pos).1
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_criticalFiber (E := E)
    hs hsd hp1 hq1 hcrit hr_pos hr_lt hr0
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [← eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r]
  exact hbound f g hf hg

/-- **Strong `MemLp` on the critical vertical fiber:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `1 / p + 1 / q = s / dim E`, and `0 < 1 / r < s / dim E`,
`f ∈ L^p(E)` and `g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^r(E)`. -/
theorem memLp_bilinearBesselPotential_criticalFiber {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr_pos : 0 < (r⁻¹).toReal) (hr_lt : (r⁻¹).toReal < s / (Module.finrank ℝ E : ℝ))
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume :=
  (memLorentz_same_iff_memLp (bilinearBesselPotential s f g) r volume).mp
    (memLorentz_bilinearBesselPotential_criticalFiber hs hsd hp1 hq1 hcrit hr_pos hr_lt
      (inv_toReal_pos_ne hr_pos).1 hf hg)

end UnifiedCriticalFiber

/-! ### Section 4: Supercritical `L^∞` Failure and Full `L^p × L^1` / `L^1 × L^q` Sharpness -/

section SupercriticalTopAndRedSharpness

/-- **Supercritical `L^∞` failure:** for `0 < s < dim E` and `1 ≤ p, q ≤ ∞` with
`s / dim E < 1 / p + 1 / q`, `𝒥_s` does not satisfy an `L^p × L^q → L^∞` operator norm bound.
Proved by testing small-ball indicators `(ball 0 R).indicator 1` as `R → 0⁺`. -/
theorem not_exists_bilinearBesselPotential_top_bound_of_supercritical {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞}
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLpNorm (bilinearBesselPotential s f g) ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  rintro ⟨C, hC, hbound⟩
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  obtain ⟨cK, hcK, hriesz_lb⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  set V₁ : ℝ := volume.real (ball (0 : E) 1)
  have hV₁ : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set δ : ℝ := d * ((p⁻¹).toReal + (q⁻¹).toReal) - s
  have hδ : 0 < δ := by
    have := mul_lt_mul_of_pos_left hpq_gt hd
    rw [mul_div_cancel₀ s hd.ne'] at this
    linarith
  set K₀ : ℝ := cK * (d * V₁ / s) * (4⁻¹ : ℝ) ^ s
  have hK₀ : 0 < K₀ := by positivity
  set K₁ : ℝ := C * V₁ ^ ((p⁻¹).toReal + (q⁻¹).toReal)
  have hK₁ : 0 ≤ K₁ := by positivity
  set R : ℝ := min 1 ((K₀ / (2 * (K₁ + 1))) ^ δ⁻¹)
  have hR0 : 0 < R := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hK₀ (by linarith)) _)
  have hR1 : R ≤ 1 := min_le_left _ _
  have hR_pow : R ^ δ ≤ K₀ / (2 * (K₁ + 1)) := by
    calc R ^ δ ≤ ((K₀ / (2 * (K₁ + 1))) ^ δ⁻¹) ^ δ :=
          Real.rpow_le_rpow hR0.le (min_le_right _ _) hδ.le
      _ = K₀ / (2 * (K₁ + 1)) := Real.rpow_inv_rpow (div_pos hK₀ (by linarith)).le hδ.ne'
  have hK_lt : K₁ * R ^ δ < K₀ := calc
    K₁ * R ^ δ ≤ K₁ * (K₀ / (2 * (K₁ + 1))) := mul_le_mul_of_nonneg_left hR_pow hK₁
    _ < (K₁ + 1) * (K₀ / (2 * (K₁ + 1))) :=
        mul_lt_mul_of_pos_right (lt_add_one K₁) (div_pos hK₀ (by linarith))
    _ = K₀ / 2 := by field_simp [(by linarith : K₁ + 1 ≠ 0)]
    _ < K₀ := half_lt_self hK₀
  let f : E → ℝ := (ball (0 : E) R).indicator 1
  have hf_meas : Measurable f := measurable_one.indicator measurableSet_ball
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hvol_R : volume (ball (0 : E) R) = ENNReal.ofReal (R ^ d * V₁) := by
    rw [volume.addHaar_ball_of_pos (0 : E) hR0, ← Real.rpow_natCast,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def,
      ← ENNReal.ofReal_mul (by positivity)]
  have hfp : eLpNorm f p volume ≤ ENNReal.ofReal ((R ^ d * V₁) ^ (p⁻¹).toReal) := by
    refine (eLpNorm_indicator_one_le_of_set (ball (0 : E) R) measurableSet_ball p).trans_eq ?_
    rw [hvol_R, ENNReal.ofReal_rpow_of_pos (by positivity)]
  have hfq : eLpNorm f q volume ≤ ENNReal.ofReal ((R ^ d * V₁) ^ (q⁻¹).toReal) := by
    refine (eLpNorm_indicator_one_le_of_set (ball (0 : E) R) measurableSet_ball q).trans_eq ?_
    rw [hvol_R, ENNReal.ofReal_rpow_of_pos (by positivity)]
  have hmem_p : MemLp f p volume :=
    memLp_iff.mpr (hfp.trans_lt ENNReal.ofReal_lt_top)
  have hmem_q : MemLp f q volume :=
    memLp_iff.mpr (hfq.trans_lt ENNReal.ofReal_lt_top)
  have hpt_ball : ∀ x ∈ ball (0 : E) (R / 4),
      K₀ * R ^ s ≤ bilinearBesselPotential s f f x := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    have hint_x : Integrable (fun y : E ↦ besselKernel s y * f (x - y) * f (x + y)) volume := by
      refine (integrable_besselKernel (E := E) hs).mono'
        (((integrable_besselKernel (E := E) hs).aestronglyMeasurable.mul
          ((hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)).mul
          ((hf_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable))
        (ae_of_all _ fun y ↦ ?_)
      have hfle : ∀ z, ‖f z‖ ≤ 1 := fun z ↦ by by_cases hz : z ∈ ball 0 R <;> simp [f, hz]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (besselKernel_nonneg hs y)]
      exact mul_le_of_le_one_right (mul_nonneg (besselKernel_nonneg hs y) (norm_nonneg _))
        ((hfle _).trans' le_rfl) |>.trans (mul_le_of_le_one_right (besselKernel_nonneg hs y)
          (hfle _))
    have hnonneg : ∀ y : E, 0 ≤ besselKernel s y * f (x - y) * f (x + y) := fun y ↦
      mul_nonneg (mul_nonneg (besselKernel_nonneg hs y) (hf_nonneg _)) (hf_nonneg _)
    have hset_eq : ∫ y in ball (0 : E) (R / 4), besselKernel s y * f (x - y) * f (x + y) =
        ∫ y in ball (0 : E) (R / 4), besselKernel s y := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      rw [mem_ball_zero_iff] at hy
      have h1 : x - y ∈ ball (0 : E) R :=
        mem_ball_zero_iff.mpr ((norm_sub_le x y).trans_lt (by linarith))
      have h2 : x + y ∈ ball (0 : E) R :=
        mem_ball_zero_iff.mpr ((norm_add_le x y).trans_lt (by linarith))
      simp [f, h1, h2]
    have hriesz_int : cK * ∫ y in ball (0 : E) (R / 4), ‖y‖ ^ (s - d) ≤
        ∫ y in ball (0 : E) (R / 4), besselKernel s y := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := s - d) (by linarith)
          (R := R / 4)).const_mul cK)
        (integrable_besselKernel (E := E) hs).integrableOn ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E))),
        self_mem_ae_restrict measurableSet_ball] with y hy0 hy_mem
      exact hriesz_lb y hy0 ((mem_ball_zero_iff.mp hy_mem).le.trans (by linarith))
    have heval : cK * ∫ y in ball (0 : E) (R / 4), ‖y‖ ^ (s - d) = K₀ * R ^ s := by
      rw [TauCeti.integral_norm_rpow_ball (mu := volume) (s := s - d) (by linarith) (by positivity),
        show d + (s - d) = s by ring, show R / 4 = 4⁻¹ * R by ring,
        Real.mul_rpow (by positivity) hR0.le]
      dsimp only [K₀, V₁]; ring
    rw [bilinearBesselPotential_def]
    exact heval ▸ hriesz_int.trans (hset_eq ▸ setIntegral_le_integral hint_x (ae_of_all _ hnonneg))
  have hup := hbound f f hmem_p hmem_q
  have hupp_le : eLpNorm (bilinearBesselPotential s f f) ∞ volume ≤
      ENNReal.ofReal (K₁ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal))) := by
    refine hup.trans ((mul_le_mul' (mul_le_mul' le_rfl hfp) hfq).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hV₁.le, Real.mul_rpow (by positivity) hV₁.le,
      ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le]
    have hpowR : R ^ (d * (p⁻¹).toReal) * R ^ (d * (q⁻¹).toReal) =
        R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal)) := by
      rw [← Real.rpow_add hR0, mul_add]
    have hpowV : V₁ ^ (p⁻¹).toReal * V₁ ^ (q⁻¹).toReal = V₁ ^ ((p⁻¹).toReal + (q⁻¹).toReal) :=
      (Real.rpow_add hV₁ _ _).symm
    dsimp only [K₁]
    calc C * (R ^ (d * (p⁻¹).toReal) * V₁ ^ (p⁻¹).toReal) *
          (R ^ (d * (q⁻¹).toReal) * V₁ ^ (q⁻¹).toReal)
        = C * (V₁ ^ (p⁻¹).toReal * V₁ ^ (q⁻¹).toReal) *
            (R ^ (d * (p⁻¹).toReal) * R ^ (d * (q⁻¹).toReal)) := by ring
      _ = C * V₁ ^ ((p⁻¹).toReal + (q⁻¹).toReal) * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal)) := by
          rw [hpowV, hpowR]
  have hae_le : ∀ᵐ x ∂volume, ‖bilinearBesselPotential s f f x‖ₑ ≤
      ENNReal.ofReal (K₁ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal))) := by
    have hae0 := ae_le_eLpNormEssSup (f := bilinearBesselPotential s f f) (μ := volume)
    rw [← eLpNorm_exponent_top (aestronglyMeasurable_bilinearBesselPotential hs
      hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable)] at hae0
    exact hae0.mono fun x hx ↦ hx.trans hupp_le
  have hpos_ball : 0 < volume (ball (0 : E) (R / 4)) := measure_ball_pos volume 0 (by positivity)
  have hex : ∃ x ∈ ball (0 : E) (R / 4), ‖bilinearBesselPotential s f f x‖ₑ ≤
      ENNReal.ofReal (K₁ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal))) := by
    by_contra hno; push Not at hno
    exact hpos_ball.ne' (measure_mono_null (fun x hx ↦ by simpa using hno x hx) (ae_iff.mp hae_le))
  obtain ⟨x, hx_ball, hx_ub⟩ := hex
  have hreal_le : K₀ * R ^ s ≤ K₁ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal)) := by
    have hlow := (Real.le_norm_self (bilinearBesselPotential s f f x)).trans' (hpt_ball x hx_ball)
    rw [← ofReal_norm] at hx_ub
    exact hlow.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx_ub)
  have hsplit : R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal)) = R ^ s * R ^ δ := by
    rw [← Real.rpow_add hR0]; congr 1; dsimp only [δ]; ring
  rw [hsplit, show K₁ * (R ^ s * R ^ δ) = (K₁ * R ^ δ) * R ^ s by ring] at hreal_le
  exact hK_lt.not_ge (le_of_mul_le_mul_right hreal_le (Real.rpow_pos_of_pos hR0 s))

/-- **Full red-boundary `L^p × L^1` Lorentz sharpness (`1 ≤ p < ∞`, `0 < α < p`):**
for `0 < s < dim E`, `1 ≤ p < ∞`, `1 / r = 1 / p + 1 - s / dim E`, and `0 < α < p`, no constant
`C > 0` bounds `‖𝒥_s(f, g)‖_{L^{r, α}} ≤ C ‖f‖_{L^p} ‖g‖_{L^1}` (covering the entire `(Q₃, Q₅)`
boundary segment including `p = q = 1`). -/
theorem not_exists_bilinearBesselPotential_lorentz_bound_one_right_all {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p 1 r) (hα0 : α ≠ 0) (hαp : α < p) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g 1 volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  rintro ⟨C, hC, hbound⟩
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hαtop : α ≠ ∞ := (hαp.trans (lt_top_iff_ne_top.mpr hptop)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  have hr_inv_eq : (r⁻¹).toReal = (p⁻¹).toReal + 1 - s / d := by
    simpa only [inv_one, ENNReal.toReal_one] using (isFractionalExponent_iff d s p 1 r).mp hfrac
  have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
  have hr_inv_pos : 0 < (r⁻¹).toReal := by
    rw [hr_inv_eq]
    linarith [ENNReal.toReal_nonneg (a := p⁻¹)]
  obtain ⟨hr0, hrtop⟩ := inv_toReal_pos_ne hr_inv_pos
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hdr_eq : d / p.toReal + d - s = d / r.toReal := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv, hr_inv_eq]
    have hs_eq : s = d * (s / d) := (mul_div_cancel₀ s hd.ne').symm
    linarith
  have hinv_lt : 1 / p.toReal < 1 / α.toReal :=
    one_div_lt_one_div_of_lt hα_pos ((ENNReal.toReal_lt_toReal hαtop hptop).mpr hαp)
  set b : ℝ := (1 / p.toReal + 1 / α.toReal) / 2
  have hb0 : 0 ≤ b := by positivity
  have hbp : 1 < b * p.toReal := by
    have h1 : 1 / p.toReal < b := by dsimp only [b]; linarith
    calc 1 = (1 / p.toReal) * p.toReal := (one_div_mul_cancel hp_pos.ne').symm
      _ < b * p.toReal := mul_lt_mul_of_pos_right h1 hp_pos
  have hbα : b * α.toReal ≤ 1 := by
    have h1 : b ≤ 1 / α.toReal := by dsimp only [b]; linarith
    exact (mul_le_mul_of_nonneg_right h1 hα_pos.le).trans_eq (one_div_mul_cancel hα_pos.ne')
  set f : E → ℝ := radialLogProfile (d / p.toReal) b 1
  have hf_mem : MemLp f p volume := memLp_radialLogProfile one_pos le_rfl hp0 hptop hbp
  have hf_nonneg : ∀ z, 0 ≤ f z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  obtain ⟨cK, hcK, hriesz_lb⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  set c₀ : ℝ := cK * (5 / 4 : ℝ) ^ (s - d) * ((9 / 4 : ℝ) ^ (-(d / p.toReal)) * (2 : ℝ) ^ (-b))
  have hc₀ : 0 < c₀ := by positivity
  let ε : ℕ → ℝ := fun N ↦ (1 / 32 : ℝ) / (2 : ℝ) ^ N
  let V : ℕ → ℝ := fun N ↦ (volume (ball (0 : E) (ε N))).toReal
  let g : ℕ → E → ℝ := fun N ↦ (ball (0 : E) (ε N)).indicator (fun _ ↦ (V N)⁻¹)
  have hε_pos : ∀ N, 0 < ε N := fun _ ↦ by positivity
  have hε_le32 : ∀ N, ε N ≤ 1 / 32 := fun N ↦
    div_le_self (by norm_num) (one_le_pow₀ one_le_two)
  have hV_pos : ∀ N, 0 < V N := fun N ↦
    ENNReal.toReal_pos (measure_ball_pos volume 0 (hε_pos N)).ne' measure_ball_lt_top.ne
  have hg_mem_norm : ∀ N, MemLp (g N) 1 volume ∧ eLpNorm (g N) 1 volume = 1 := fun N ↦ by
    have hm : Measurable (g N) := measurable_const.indicator measurableSet_ball
    have hnorm : eLpNorm (g N) 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
      have hcongr : (fun z : E ↦ ‖g N z‖ₑ) =
          (ball (0 : E) (ε N)).indicator (fun _ ↦ ENNReal.ofReal (V N)⁻¹) := funext fun z ↦ by
        by_cases hz : z ∈ ball (0 : E) (ε N)
        · simp [g, hz, Real.eNorm_eq_ofReal (inv_nonneg.mpr (hV_pos N).le)]
        · simp [g, hz]
      rw [hcongr, lintegral_indicator measurableSet_ball, setLIntegral_const,
        ← ENNReal.ofReal_toReal (a := volume (ball (0 : E) (ε N))) measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (hV_pos N).ne', ENNReal.ofReal_one]
    exact ⟨memLp_iff.mpr (by rw [hnorm]; exact ENNReal.one_lt_top), hnorm⟩
  let H_seq : ℕ → E → ℝ := fun N x ↦
    if 4 * ε N ≤ ‖x‖ ∧ ‖x‖ < 1 / 8 then c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x else 0
  have hpt_seq : ∀ N x, ‖H_seq N x‖ₑ ≤ ‖bilinearBesselPotential s f (g N) x‖ₑ := fun N x ↦ by
    by_cases hx : 4 * ε N ≤ ‖x‖ ∧ ‖x‖ < 1 / 8
    · have hx0 : 0 < ‖x‖ := (by positivity : 0 < 4 * ε N).trans_le hx.1
      have hx1 : ‖x‖ ≤ 1 := hx.2.le.trans (by norm_num)
      have hgN_nonneg : ∀ z, 0 ≤ g N z := fun z ↦
        Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (hV_pos N).le) z
      have hint_x : Integrable (fun y : E ↦ besselKernel s y * f (x - y) * g N (x + y)) volume := by
        refine ((integrable_besselKernel (E := E) hs).mul_const
            ((7 * ε N) ^ (-(d / p.toReal)) * (V N)⁻¹)).mono'
          ((((integrable_besselKernel (E := E) hs).aestronglyMeasurable.mul
            ((measurable_radialLogProfile (d / p.toReal) b 1).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
            ((measurable_const.indicator measurableSet_ball).comp
              (measurable_const.add measurable_id)).aestronglyMeasurable))
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (besselKernel_nonneg hs y),
          Real.norm_of_nonneg (hf_nonneg _), Real.norm_of_nonneg (hgN_nonneg _)]
        by_cases hy : x + y ∈ ball (0 : E) (ε N)
        · rw [mem_ball_zero_iff] at hy
          have hxy_lb : 7 * ε N ≤ ‖x - y‖ := by
            have heq : x - y = (2 : ℝ) • x - (x + y) := by rw [two_smul]; abel
            have h1 := norm_sub_norm_le ((2 : ℝ) • x) (x + y)
            rw [← heq, norm_smul, Real.norm_of_nonneg zero_le_two] at h1
            linarith
          have hf_ub := radialLogProfile_le_of_norm_ge (E := E) (a := d / p.toReal) (b := b)
            (R := 1) (δ := 7 * ε N) (by positivity) hb0 le_rfl (by positivity) hxy_lb
          have hg_eq : g N (x + y) = (V N)⁻¹ := indicator_of_mem (mem_ball_zero_iff.mpr hy) _
          rw [hg_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hf_ub (inv_nonneg.mpr (hV_pos N).le))
            (besselKernel_nonneg hs y)
        · have hg0 : g N (x + y) = 0 := indicator_of_notMem hy _
          rw [hg0, mul_zero]
          exact mul_nonneg (besselKernel_nonneg hs y) (by positivity)
      have hge_x : c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x ≤
          bilinearBesselPotential s f (g N) x := by
        rw [← ENNReal.ofReal_le_ofReal_iff
            (bilinearBesselPotential_nonneg hs hf_nonneg hgN_nonneg x),
          ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs
            hf_nonneg hgN_nonneg x hint_x,
          eBilinearBesselPotential_def]
        have hmp : MeasurePreserving (fun z : E ↦ z - x) volume volume :=
          measurePreserving_sub_right volume x
        rw [← hmp.lintegral_comp_emb (Homeomorph.subRight x).measurableEmbedding]
        have hpt_z : ∀ z ∈ ball (0 : E) (ε N),
            ENNReal.ofReal (c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x * (V N)⁻¹) ≤
              ENNReal.ofReal (besselKernel s (z - x)) *
                ENNReal.ofReal (f (x - (z - x))) * ENNReal.ofReal (g N (x + (z - x))) :=
          fun z hz ↦ by
            rw [mem_ball_zero_iff] at hz
            have hz_add : x + (z - x) = z := by abel
            have hz_sub : x - (z - x) = (2 : ℝ) • x - z := by rw [two_smul]; abel
            rw [hz_add, show g N z = (V N)⁻¹ from indicator_of_mem (mem_ball_zero_iff.mpr hz) _,
              hz_sub, ← ENNReal.ofReal_mul (besselKernel_nonneg hs _),
              ← ENNReal.ofReal_mul (mul_nonneg (besselKernel_nonneg hs _) (hf_nonneg _))]
            refine ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (hV_pos N).le))
            have hzx_pos : 0 < ‖z - x‖ := by
              have := norm_sub_norm_le x z; rw [norm_sub_rev] at this; linarith
            have hzx_ub : ‖z - x‖ ≤ (5 / 4 : ℝ) * ‖x‖ := by
              rw [norm_sub_rev]; exact (norm_sub_le x z).trans (by linarith)
            have hk : cK * (5 / 4 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d) ≤ besselKernel s (z - x) := by
              have h1 := hriesz_lb (z - x) (norm_pos_iff.mp hzx_pos) (hzx_ub.trans (by linarith))
              have h2 := Real.rpow_le_rpow_of_nonpos hzx_pos hzx_ub (sub_nonpos.mpr hsd.le)
              rw [Real.mul_rpow (by norm_num) hx0.le] at h2
              exact (by ring : _ = cK * ((5 / 4 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d))).trans_le
                ((mul_le_mul_of_nonneg_left h2 hcK.le).trans h1)
            have h2xz_lb : ‖x‖ / 2 ≤ ‖(2 : ℝ) • x - z‖ := by
              have h1 := norm_sub_norm_le ((2 : ℝ) • x) z
              rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h1; linarith
            have h2xz_ub : ‖(2 : ℝ) • x - z‖ ≤ (9 / 4 : ℝ) * ‖x‖ := by
              refine (norm_sub_le ((2 : ℝ) • x) z).trans ?_
              rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
            have hf_lb := radialLogProfile_ge_of_norm_bounds (a := d / p.toReal) (b := b)
              (c := 9 / 4) (by positivity) hb0 hx0 hx1 (by norm_num) h2xz_lb h2xz_ub (by linarith)
            have hx_pow : ‖x‖ ^ (s - d) * ‖x‖ ^ (-(d / p.toReal)) = ‖x‖ ^ (-(d / r.toReal)) := by
              rw [← Real.rpow_add hx0]; congr 1; linarith [hdr_eq]
            have hlog_x_pos : 0 < Real.log (Real.exp 1 / ‖x‖) :=
              zero_lt_one.trans_le (one_le_log_exp_one_div hx0 hx1)
            rw [radialLogProfile_of_mem hx0 hx.2]
            calc c₀ * (‖x‖ ^ (-(d / r.toReal)) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b))
                = (cK * (5 / 4 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d)) *
                    ((9 / 4 : ℝ) ^ (-(d / p.toReal)) * (2 : ℝ) ^ (-b) *
                      (‖x‖ ^ (-(d / p.toReal)) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b))) := by
                  dsimp only [c₀]; rw [← hx_pow]; ring
              _ ≤ besselKernel s (z - x) * f ((2 : ℝ) • x - z) :=
                  mul_le_mul hk hf_lb (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                    (mul_nonneg (by positivity) (Real.rpow_nonneg hlog_x_pos.le _)))
                    (besselKernel_nonneg hs _)
        have hprof_nonneg : 0 ≤ radialLogProfile (d / r.toReal) b (1 / 8) x :=
          radialLogProfile_nonneg
            ((by norm_num : (1 / 8 : ℝ) ≤ 1).trans (Real.one_le_exp zero_le_one)) x
        calc ENNReal.ofReal (c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x)
            = ENNReal.ofReal (c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x * (V N)⁻¹) *
                ENNReal.ofReal (V N) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc₀.le hprof_nonneg)
                (inv_nonneg.mpr (hV_pos N).le))]
              congr 1; field_simp [(hV_pos N).ne']
          _ = ∫⁻ _ in ball (0 : E) (ε N),
                ENNReal.ofReal (c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x * (V N)⁻¹) := by
              rw [setLIntegral_const, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
          _ ≤ _ :=
              (setLIntegral_mono' measurableSet_ball hpt_z).trans (setLIntegral_le_lintegral _ _)
      have hH_nonneg : 0 ≤ H_seq N x := by
        dsimp only [H_seq]
        split_ifs
        exact mul_nonneg hc₀.le
          (radialLogProfile_nonneg ((by norm_num : (1 / 8 : ℝ) ≤ 1).trans
            (Real.one_le_exp zero_le_one)) x)
      rw [Real.eNorm_eq_ofReal hH_nonneg,
        Real.eNorm_eq_ofReal (bilinearBesselPotential_nonneg hs hf_nonneg hgN_nonneg x)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [H_seq]; split_ifs; exact hge_x)
    · dsimp only [H_seq]; split_ifs; simp
  have hlim : ∀ x : E, Tendsto (fun N ↦ H_seq N x) atTop
      (𝓝 (c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x)) := fun x ↦ by
    by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < 1 / 8
    · obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt ((1 / 8 : ℝ) / ‖x‖) one_lt_two
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have h2_le : (1 / 8 : ℝ) / ‖x‖ ≤ (2 : ℝ) ^ N :=
        hN₀.le.trans (pow_le_pow_right₀ one_le_two hN)
      have h4ε : 4 * ε N ≤ ‖x‖ := by
        dsimp only [ε]
        rw [show 4 * ((1 / 32 : ℝ) / (2 : ℝ) ^ N) = (1 / 8 : ℝ) / (2 : ℝ) ^ N by ring,
          div_le_iff₀ (by positivity)]
        nlinarith [(div_le_iff₀ hx.1).mp h2_le]
      dsimp only [H_seq]
      split_ifs with h
      · rfl
      · exact absurd ⟨h4ε, hx.2⟩ h
    · have hr0_val : radialLogProfile (d / r.toReal) b (1 / 8) x = 0 :=
        radialLogProfile_of_notMem hx
      have hconst : ∀ N, H_seq N x = 0 := fun N ↦ by
        have hnot : ¬ (4 * ε N ≤ ‖x‖ ∧ ‖x‖ < 1 / 8) := fun ⟨h1, h2⟩ ↦
          hx ⟨(by positivity : 0 < 4 * ε N).trans_le h1, h2⟩
        dsimp only [H_seq]
        split_ifs
        rfl
      rw [hr0_val, mul_zero]
      simp only [hconst]
      exact tendsto_const_nhds
  set M : ℝ≥0∞ := ENNReal.ofReal C * eLpNorm f p volume
  have hbdd : ∀ N, eLorentzNorm (H_seq N) r α volume ≤ M := fun N ↦ by
    refine (eLorentzNorm_mono_enorm volume (hpt_seq N) r α).trans ?_
    refine (hbound f (g N) hf_mem (hg_mem_norm N).1).trans_eq ?_
    rw [(hg_mem_norm N).2, mul_one]
  have hlim_le : eLorentzNorm (fun x ↦ c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x) r α
      volume ≤ M := eLorentzNorm_le_of_tendsto_ae volume hr0 hα0 (ae_of_all _ hlim) hbdd
  have hlim_top : eLorentzNorm (fun x ↦ c₀ * radialLogProfile (d / r.toReal) b (1 / 8) x) r α
      volume = ∞ :=
    eLorentzNorm_eq_top_of_const_mul_radialLogProfile_le (E := E) (b := b) (R := 1 / 8)
      (by norm_num) (by norm_num) hr0 hrtop hα0 hαtop hb0 hbα hc₀ fun x hx0 hx8 ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hc₀.le (radialLogProfile_nonneg
          ((by norm_num : (1 / 8 : ℝ) ≤ 1).trans (Real.one_le_exp zero_le_one)) x))]
  rw [hlim_top] at hlim_le
  exact not_top_lt
    (hlim_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem.eLpNorm_lt_top))

/-- **Full red-boundary `L^1 × L^q` Lorentz sharpness (`1 ≤ q < ∞`, `0 < α < q`):**
for `0 < s < dim E`, `1 ≤ q < ∞`, `1 / r = 1 + 1 / q - s / dim E`, and `0 < α < q`, no constant
`C > 0` bounds `‖𝒥_s(f, g)‖_{L^{r, α}} ≤ C ‖f‖_{L^1} ‖g‖_{L^q}` (covering the entire `(Q₄, Q₅)`
boundary segment including `p = q = 1`). -/
theorem not_exists_bilinearBesselPotential_lorentz_bound_one_left_all {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r α : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s 1 q r) (hα0 : α ≠ 0) (hαq : α < q) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f 1 volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g q volume := by
  have hfrac' : IsFractionalExponent (Module.finrank ℝ E : ℝ) s q 1 r := by
    rw [isFractionalExponent_iff] at hfrac ⊢
    linarith
  rintro ⟨C, hC, hbound⟩
  refine not_exists_bilinearBesselPotential_lorentz_bound_one_right_all (E := E) hs hsd hq1 hqtop
    hfrac' hα0 hαq ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

end SupercriticalTopAndRedSharpness

end Papers.arxiv_2603_15962
