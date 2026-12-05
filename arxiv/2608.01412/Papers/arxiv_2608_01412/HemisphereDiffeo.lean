module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Papers.arxiv_2608_01412.HelmertGram

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Determinant

/-!
# Hemisphere Diffeomorphism `(n_∥, n_⊥) ↔ (θ, φ)` and Inverse Jacobian

This module formalizes the smooth coordinate bijection between the local noise half-plane
$(n_\parallel, n_\perp)$ (with $n_\perp > 0$ minus the branch-cut half-line) and the open
hemisphere coordinate rectangle $(\theta, \phi) \in (0, 2\pi) \times (0, \pi/2)$, together with
its Fréchet derivative, inverse Jacobian determinant, and normalized noise energy factor
$\Phi(\theta, \phi)$.

## Main declarations

- `hemisphereRect`, `noiseHemisphereDomain`, `hemisphereToNoise`, `noiseToHemisphere`:
  open hemisphere rectangle $(0, 2\pi) \times (0, \pi/2)$, branch-cut noise half-plane, and the
  inverse and forward coordinate maps.
- `noiseToHemisphere_trig_formulas`, `rowGramNorm_hemisphere_coords`: trigonometric relations
  connecting $(n_\parallel, n_\perp)$ to the row-space normalized Gram matrix `rowGramNorm`.
- `hemisphereToNoise_mem_domain`, `noiseToHemisphere_mem_rect`, `hemisphereToNoise_left_inv`,
  `hemisphereToNoise_right_inv`: mutual bijection on open domains.
- `hemisphereToNoiseFDeriv`, `hasFDerivAt_hemisphereToNoise`, `det_hemisphereToNoiseFDeriv`:
  explicit Fréchet derivative and Jacobian determinant
  $\frac{3\Delta^2}{4}\frac{\cos\phi(1-\cos\phi\cos\theta)}{\sin^3\phi}$.
- `hemispherePhi`, `noiseEnergy_eq_hemispherePhi`: energy identity
  $n_\parallel(\theta, \phi)^2 + n_\perp(\theta, \phi)^2 = \frac{\Delta^2}{4}\Phi(\theta, \phi)$.

## Source correspondence

From `arXiv:2608.01412v1`:

- Proposition `\label{prop:diffeomorphism}` & Eq. `\label{eq:diffeomorphism}`
  (`sections/spheretool.tex`, Appendix `\label{app:diffeomorphism}` in `sections/appendix.tex`):
  `hemisphereRect`, `noiseHemisphereDomain`, `hemisphereToNoise`, `noiseToHemisphere`,
  `noiseToHemisphere_trig_formulas`, `rowGramNorm_hemisphere_coords`, `hemisphereToNoise_left_inv`,
  `hemisphereToNoise_right_inv`, `hemisphereToNoiseFDeriv`, `hasFDerivAt_hemisphereToNoise`,
  `det_hemisphereToNoiseFDeriv`.
- Theorem `\label{thm:spherepdf}` (`sections/spheretool.tex`, Appendix `\label{app:proof-spherepdf}`
  in `sections/appendix.tex`): `hemispherePhi`, `noiseEnergy_eq_hemispherePhi`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for sign discrepancies in the paper's
PLRV reconstructions and Gram matrix conventions.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2608_01412

section HemisphereDiffeomorphism

/-- Open coordinate rectangle $(0, 2\pi) \times (0, \pi/2)$ parametrizing the open hemisphere. -/
noncomputable def hemisphereRect : Set (ℝ × ℝ) :=
  Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 (Real.pi / 2)

/-- Unfolding formula for `hemisphereRect`. -/
lemma hemisphereRect_def :
    hemisphereRect = Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 (Real.pi / 2) := by rfl

/-- `hemisphereRect` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_hemisphereRect : IsOpen hemisphereRect :=
  isOpen_Ioo.prod isOpen_Ioo

/-- `hemisphereRect` is Borel measurable. -/
theorem measurableSet_hemisphereRect : MeasurableSet hemisphereRect :=
  isOpen_hemisphereRect.measurableSet

/-- Inverse coordinate map $(\theta, \phi) \mapsto (n_\parallel, n_\perp)$ from the hemisphere
to orthogonal noise coordinates. -/
noncomputable def hemisphereToNoise (Δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.sqrt 3 * Δ / 2) * (Real.cos p.2 / Real.sin p.2) * Real.sin p.1 - Δ / 2,
    (Real.sqrt 3 * Δ / 2) * ((1 - Real.cos p.2 * Real.cos p.1) / Real.sin p.2))

/-- Unfolding formula for `hemisphereToNoise`. -/
lemma hemisphereToNoise_def (Δ : ℝ) (p : ℝ × ℝ) :
    hemisphereToNoise Δ p =
      ((Real.sqrt 3 * Δ / 2) * (Real.cos p.2 / Real.sin p.2) * Real.sin p.1 - Δ / 2,
        (Real.sqrt 3 * Δ / 2) * ((1 - Real.cos p.2 * Real.cos p.1) / Real.sin p.2)) := by rfl

/-- Forward coordinate map $(n_\parallel, n_\perp) \mapsto (\theta, \phi)$ from orthogonal noise
coordinates to longitude and latitude in $[0, 2\pi) \times [-\pi/2, \pi/2]$. -/
noncomputable def noiseToHemisphere (Δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let xC := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 - z.2 ^ 2
  let yC := Δ * z.2 + 2 * z.1 * z.2
  let raw := Real.arctan2 yC xC
  let θ := if 0 ≤ raw then raw else raw + 2 * Real.pi
  let φ := Real.arcsin (Real.sqrt 3 * Δ * z.2 / (Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2))
  (θ, φ)

/-- Unfolding formula for `noiseToHemisphere`. -/
lemma noiseToHemisphere_def (Δ : ℝ) (z : ℝ × ℝ) :
    noiseToHemisphere Δ z =
      let xC := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 - z.2 ^ 2
      let yC := Δ * z.2 + 2 * z.1 * z.2
      let raw := Real.arctan2 yC xC
      let θ := if 0 ≤ raw then raw else raw + 2 * Real.pi
      let φ := Real.arcsin (Real.sqrt 3 * Δ * z.2 / (Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2))
      (θ, φ) := by rfl

/-- Open half-plane $n_\perp > 0$ minus the branch-cut half-line $\{-\Delta/2\} \times
(0, \sqrt{3}\Delta/2]$ corresponding to $\theta = 0$. -/
noncomputable def noiseHemisphereDomain (Δ : ℝ) : Set (ℝ × ℝ) :=
  (Set.univ ×ˢ Set.Ioi 0) \ ({-Δ / 2} ×ˢ Set.Ioc 0 (Real.sqrt 3 * Δ / 2))

/-- Unfolding formula for `noiseHemisphereDomain`. -/
lemma noiseHemisphereDomain_def (Δ : ℝ) :
    noiseHemisphereDomain Δ =
      (Set.univ ×ˢ Set.Ioi 0) \ ({-Δ / 2} ×ˢ Set.Ioc 0 (Real.sqrt 3 * Δ / 2)) := by rfl

/-- Positivity of the hemisphere coordinate denominator $\Delta^2 + \Delta a + a^2 + b^2$ when
$\Delta > 0$ and $b > 0$. -/
theorem noiseDenom_pos_of_pos {Δ a b : ℝ} (hΔ : 0 < Δ) (hb : 0 < b) :
    0 < Δ ^ 2 + Δ * a + a ^ 2 + b ^ 2 := by
  have h1 : 0 ≤ (a + Δ / 2) ^ 2 := sq_nonneg _
  have h2 : 0 < 3 / 4 * Δ ^ 2 := by positivity
  have h3 : 0 < b ^ 2 := sq_pos_of_pos hb
  linarith

/-- Sum-of-squares identity $(\Delta^2 + \Delta a + a^2 + b^2) - \sqrt{3}\Delta b =
(a + \Delta/2)^2 + (b - \sqrt{3}\Delta/2)^2$. -/
theorem noiseDenom_sub_num_eq {Δ a b : ℝ} :
    (Δ ^ 2 + Δ * a + a ^ 2 + b ^ 2) - Real.sqrt 3 * Δ * b =
      (a + Δ / 2) ^ 2 + (b - Real.sqrt 3 * Δ / 2) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (a + Δ / 2), sq_nonneg (b - Real.sqrt 3 * Δ / 2)]

/-- Spherical normalization identity in $(a, b)$ coordinates. -/
theorem noiseRadius_sq_identity {Δ a b : ℝ} :
    (Δ ^ 2 + Δ * a + a ^ 2 - b ^ 2) ^ 2 + (Δ * b + 2 * a * b) ^ 2 +
        (Real.sqrt 3 * Δ * b) ^ 2 =
      (Δ ^ 2 + Δ * a + a ^ 2 + b ^ 2) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (Δ ^ 2 + Δ * a + a ^ 2 - b ^ 2) ^ 2 + (Δ * b + 2 * a * b) ^ 2 +
        (Real.sqrt 3 * Δ * b) ^ 2
      = (Δ ^ 2 + Δ * a + a ^ 2 - b ^ 2) ^ 2 + (Δ * b + 2 * a * b) ^ 2 +
          Real.sqrt 3 ^ 2 * Δ ^ 2 * b ^ 2 := by ring
    _ = (Δ ^ 2 + Δ * a + a ^ 2 + b ^ 2) ^ 2 := by rw [h3]; ring

private lemma num_lt_denom_of_mem_domain {Δ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ noiseHemisphereDomain Δ) :
    Real.sqrt 3 * Δ * z.2 < Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2 := by
  have hb : 0 < z.2 := hz.1.2
  have hdiff : 0 < (Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2) - Real.sqrt 3 * Δ * z.2 := by
    rw [noiseDenom_sub_num_eq]
    by_contra hle
    push Not at hle
    have ha_eq : z.1 = -Δ / 2 := by
      nlinarith [sq_nonneg (z.1 + Δ / 2), sq_nonneg (z.2 - Real.sqrt 3 * Δ / 2)]
    have hb_eq : z.2 = Real.sqrt 3 * Δ / 2 := by
      nlinarith [sq_nonneg (z.1 + Δ / 2), sq_nonneg (z.2 - Real.sqrt 3 * Δ / 2)]
    exact hz.2 ⟨ha_eq, hb, hb_eq.le⟩
  linarith

/-- Forward trigonometric identities for `noiseToHemisphere Δ z` on `noiseHemisphereDomain Δ`. -/
theorem noiseToHemisphere_trig_formulas {Δ : ℝ} (hΔ : 0 < Δ) {z : ℝ × ℝ}
    (hz : z ∈ noiseHemisphereDomain Δ) :
    let D := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2
    let xC := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 - z.2 ^ 2
    let yC := Δ * z.2 + 2 * z.1 * z.2
    let p := noiseToHemisphere Δ z
    Real.sin p.2 = Real.sqrt 3 * Δ * z.2 / D ∧
    Real.cos p.2 * Real.cos p.1 = xC / D ∧
    Real.cos p.2 * Real.sin p.1 = yC / D ∧
    (xC ≠ 0 → Real.tan p.1 = yC / xC) := by
  intro D xC yC p
  have hb : 0 < z.2 := hz.1.2
  have hD : 0 < D := noiseDenom_pos_of_pos hΔ hb
  have hnum_pos : 0 < Real.sqrt 3 * Δ * z.2 := by positivity
  have hnum_lt_D : Real.sqrt 3 * Δ * z.2 < D := num_lt_denom_of_mem_domain hz
  have hratio_pos : 0 < Real.sqrt 3 * Δ * z.2 / D := div_pos hnum_pos hD
  have hratio_lt_one : Real.sqrt 3 * Δ * z.2 / D < 1 := (div_lt_one hD).mpr hnum_lt_D
  have hsin_φ : Real.sin p.2 = Real.sqrt 3 * Δ * z.2 / D :=
    Real.sin_arcsin (by linarith) hratio_lt_one.le
  have hcos_φ : Real.cos p.2 = Real.sqrt (xC ^ 2 + yC ^ 2) / D := by
    change Real.cos (Real.arcsin (Real.sqrt 3 * Δ * z.2 / D)) = _
    rw [Real.cos_arcsin]
    have hsq : 1 - (Real.sqrt 3 * Δ * z.2 / D) ^ 2 = (xC ^ 2 + yC ^ 2) / D ^ 2 := by
      rw [div_pow, one_sub_div (by positivity : D ^ 2 ≠ 0)]
      congr 1
      linarith [noiseRadius_sq_identity (Δ := Δ) (a := z.1) (b := z.2)]
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hD.le]
  set raw := Real.arctan2 yC xC
  have hcos_θ : Real.cos p.1 = Real.cos raw := by
    change Real.cos (if 0 ≤ raw then raw else raw + 2 * Real.pi) = Real.cos raw
    split_ifs <;> simp
  have hsin_θ : Real.sin p.1 = Real.sin raw := by
    change Real.sin (if 0 ≤ raw then raw else raw + 2 * Real.pi) = Real.sin raw
    split_ifs <;> simp
  have hcos_prod : Real.cos p.2 * Real.cos p.1 = xC / D := by
    rw [hcos_φ, hcos_θ, div_mul_eq_mul_div, Real.norm_mul_cos_arctan2]
  have hsin_prod : Real.cos p.2 * Real.sin p.1 = yC / D := by
    rw [hcos_φ, hsin_θ, div_mul_eq_mul_div, Real.norm_mul_sin_arctan2]
  refine ⟨hsin_φ, hcos_prod, hsin_prod, fun hxC ↦ ?_⟩
  have hcos_φ_ne : Real.cos p.2 ≠ 0 := by
    rw [hcos_φ]
    exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)) hD.ne'
  have hsin_div : Real.sin p.1 = (yC / D) / Real.cos p.2 :=
    eq_div_of_mul_eq hcos_φ_ne (by linarith [hsin_prod, mul_comm (Real.cos p.2) (Real.sin p.1)])
  have hcos_div : Real.cos p.1 = (xC / D) / Real.cos p.2 :=
    eq_div_of_mul_eq hcos_φ_ne (by linarith [hcos_prod, mul_comm (Real.cos p.2) (Real.cos p.1)])
  rw [Real.tan_eq_sin_div_cos, hsin_div, hcos_div]
  field_simp [hD.ne', hcos_φ_ne, hxC]

/-- The row-space normalized Gram matrix `rowGramNorm Δ nPar nPerp` satisfies the hemisphere
coordinate equations with `(θ, φ) = noiseToHemisphere Δ (nPar, nPerp)`. -/
theorem rowGramNorm_hemisphere_coords {Δ nPar nPerp : ℝ} (hΔ : 0 < Δ)
    (hz : (nPar, nPerp) ∈ noiseHemisphereDomain Δ) :
    let p := noiseToHemisphere Δ (nPar, nPerp)
    rowGramNorm Δ nPar nPerp 0 0 - rowGramNorm Δ nPar nPerp 1 1 = Real.cos p.2 * Real.cos p.1 ∧
    2 * rowGramNorm Δ nPar nPerp 0 1 = Real.cos p.2 * Real.sin p.1 ∧
    2 * Real.sqrt (rowGramNorm Δ nPar nPerp).det = Real.sin p.2 := by
  intro p
  obtain ⟨hsin, hcosc, hcoss, _⟩ := noiseToHemisphere_trig_formulas hΔ hz
  have hb : 0 < nPerp := hz.1.2
  set D := Δ ^ 2 + Δ * nPar + nPar ^ 2 + nPerp ^ 2
  have hD : 0 < D := noiseDenom_pos_of_pos hΔ hb
  have htr : Matrix.trace (rowGramUnnorm Δ nPar nPerp) = 2 * D := rowGramUnnorm_trace Δ nPar nPerp
  refine ⟨?_, ?_, ?_⟩
  · rw [hcosc, rowGramNorm_def]
    simp only [Matrix.smul_apply, smul_eq_mul, htr,
      rowGramUnnorm_apply_00, rowGramUnnorm_apply_11]
    field_simp [hD.ne']
  · rw [hcoss, rowGramNorm_def]
    simp only [Matrix.smul_apply, smul_eq_mul, htr, rowGramUnnorm_apply_01]
    field_simp [hD.ne']
  · rw [hsin, rowGramNorm_def, Matrix.det_smul, Fintype.card_fin, rowGramUnnorm_det, htr]
    have hsq : ((2 * D)⁻¹ ^ 2 * (3 * Δ ^ 2 * nPerp ^ 2)) =
        (Real.sqrt 3 * Δ * nPerp / (2 * D)) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        (2 * D)⁻¹ ^ 2 * (3 * Δ ^ 2 * nPerp ^ 2)
          = (2 * D)⁻¹ ^ 2 * (Real.sqrt 3 ^ 2 * Δ ^ 2 * nPerp ^ 2) := by rw [h3]
        _ = (Real.sqrt 3 * Δ * nPerp / (2 * D)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    field_simp [hD.ne']

/-- Trigonometric positivity bounds on `hemisphereRect`. -/
theorem hemisphereRect_trig_pos {p : ℝ × ℝ} (hp : p ∈ hemisphereRect) :
    0 < Real.sin p.2 ∧ 0 < Real.cos p.2 ∧ Real.cos p.2 < 1 ∧
      0 < 1 - Real.cos p.2 * Real.cos p.1 := by
  rcases hp with ⟨_, ⟨hφ0, hφ2⟩⟩
  have hsin_φ : 0 < Real.sin p.2 :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcos_φ_pos : 0 < Real.cos p.2 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos_φ_lt_one : Real.cos p.2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq p.2, sq_pos_of_pos hsin_φ]
  have h1m_pos : 0 < 1 - Real.cos p.2 * Real.cos p.1 := by
    have hle : Real.cos p.2 * Real.cos p.1 ≤ Real.cos p.2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one p.1) hcos_φ_pos.le
    linarith
  exact ⟨hsin_φ, hcos_φ_pos, hcos_φ_lt_one, h1m_pos⟩

/-- `hemisphereToNoise Δ` maps `hemisphereRect` into `noiseHemisphereDomain Δ`. -/
theorem hemisphereToNoise_mem_domain {Δ : ℝ} (hΔ : 0 < Δ) {p : ℝ × ℝ}
    (hp : p ∈ hemisphereRect) :
    hemisphereToNoise Δ p ∈ noiseHemisphereDomain Δ := by
  obtain ⟨hsin_φ, hcos_φ_pos, _, hnum_pos⟩ := hemisphereRect_trig_pos hp
  rcases hp with ⟨⟨hθ0, hθ2⟩, _⟩
  have hy_pos : 0 < (hemisphereToNoise Δ p).2 := by
    dsimp only [hemisphereToNoise]; positivity
  refine ⟨⟨Set.mem_univ _, hy_pos⟩, ?_⟩
  rintro ⟨hx_eq, _, hy_le⟩
  dsimp only [hemisphereToNoise] at hx_eq hy_le
  rw [Set.mem_singleton_iff] at hx_eq
  have hprod_zero :
      (Real.sqrt 3 * Δ / 2) * (Real.cos p.2 / Real.sin p.2) * Real.sin p.1 = 0 := by
    linarith
  have hsin_θ_zero : Real.sin p.1 = 0 := by
    have hc_ne : (Real.sqrt 3 * Δ / 2) * (Real.cos p.2 / Real.sin p.2) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hprod_zero).resolve_left hc_ne
  have hθ_eq_pi : p.1 = Real.pi := by
    rcases lt_trichotomy p.1 Real.pi with hlt | heq | hgt
    · exact absurd hsin_θ_zero (Real.sin_pos_of_pos_of_lt_pi hθ0 hlt).ne'
    · exact heq
    · have h1 : 0 < Real.sin (p.1 - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      exact absurd hsin_θ_zero (by linarith : Real.sin p.1 ≠ 0)
  rw [hθ_eq_pi, Real.cos_pi, mul_neg_one, sub_neg_eq_add] at hy_le
  have hsin_lt_one : Real.sin p.2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq p.2, sq_pos_of_pos hcos_φ_pos]
  have hgt_one : 1 < (1 + Real.cos p.2) / Real.sin p.2 :=
    (one_lt_div hsin_φ).mpr (by linarith)
  have hc_pos : 0 < Real.sqrt 3 * Δ / 2 := by positivity
  nlinarith

/-- `noiseToHemisphere Δ` maps `noiseHemisphereDomain Δ` into `hemisphereRect`. -/
theorem noiseToHemisphere_mem_rect {Δ : ℝ} (hΔ : 0 < Δ) {z : ℝ × ℝ}
    (hz : z ∈ noiseHemisphereDomain Δ) :
    noiseToHemisphere Δ z ∈ hemisphereRect := by
  have hb : 0 < z.2 := hz.1.2
  set D := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2
  set xC := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 - z.2 ^ 2
  set yC := Δ * z.2 + 2 * z.1 * z.2
  have hD : 0 < D := noiseDenom_pos_of_pos hΔ hb
  have hratio_pos : 0 < Real.sqrt 3 * Δ * z.2 / D := div_pos (by positivity) hD
  have hratio_lt_one : Real.sqrt 3 * Δ * z.2 / D < 1 :=
    (div_lt_one hD).mpr (num_lt_denom_of_mem_domain hz)
  refine ⟨?_, ⟨Real.arcsin_pos.mpr hratio_pos, Real.arcsin_lt_pi_div_two.mpr hratio_lt_one⟩⟩
  set raw := Real.arctan2 yC xC
  have hraw_ioc : raw ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc yC xC
  change (if 0 ≤ raw then raw else raw + 2 * Real.pi) ∈ Set.Ioo 0 (2 * Real.pi)
  split_ifs with hraw_nn
  · refine ⟨lt_of_le_of_ne hraw_nn fun hzero ↦ ?_, by linarith [hraw_ioc.2, Real.pi_pos]⟩
    obtain ⟨hxC_nn, hyC_zero⟩ := Real.arctan2_eq_zero_iff.mp hzero.symm
    have hfac : z.2 * (Δ + 2 * z.1) = 0 := by dsimp only [yC] at hyC_zero; linarith
    have ha_eq : z.1 = -Δ / 2 := by
      have hlin := (mul_eq_zero.mp hfac).resolve_left hb.ne'
      linarith
    have hb_le : z.2 ≤ Real.sqrt 3 * Δ / 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hxC_pos : 0 ≤ Δ ^ 2 + Δ * z.1 + z.1 ^ 2 - z.2 ^ 2 := hxC_nn
      rw [ha_eq] at hxC_pos
      have hsq : z.2 ^ 2 ≤ (Real.sqrt 3 * Δ / 2) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ Real.sqrt 3 * Δ / 2 by positivity]
    exact hz.2 ⟨ha_eq, hb, hb_le⟩
  · push Not at hraw_nn
    exact ⟨by linarith [hraw_ioc.1, Real.pi_pos], by linarith⟩

/-- Left inverse property: `hemisphereToNoise Δ (noiseToHemisphere Δ z) = z` on
`noiseHemisphereDomain Δ`. -/
theorem hemisphereToNoise_left_inv {Δ : ℝ} (hΔ : 0 < Δ) {z : ℝ × ℝ}
    (hz : z ∈ noiseHemisphereDomain Δ) :
    hemisphereToNoise Δ (noiseToHemisphere Δ z) = z := by
  obtain ⟨hsin, hcosc, hcoss, _⟩ := noiseToHemisphere_trig_formulas hΔ hz
  have hb : 0 < z.2 := hz.1.2
  set D := Δ ^ 2 + Δ * z.1 + z.1 ^ 2 + z.2 ^ 2
  have hD : 0 < D := noiseDenom_pos_of_pos hΔ hb
  have hsin_ne : Real.sin (noiseToHemisphere Δ z).2 ≠ 0 := by rw [hsin]; positivity
  ext
  · dsimp only [hemisphereToNoise]
    have hrearr :
        (Real.sqrt 3 * Δ / 2) * (Real.cos (noiseToHemisphere Δ z).2 /
          Real.sin (noiseToHemisphere Δ z).2) * Real.sin (noiseToHemisphere Δ z).1 - Δ / 2 =
        (Real.sqrt 3 * Δ / 2) *
          ((Real.cos (noiseToHemisphere Δ z).2 * Real.sin (noiseToHemisphere Δ z).1) /
            Real.sin (noiseToHemisphere Δ z).2) - Δ / 2 := by ring
    rw [hrearr, hcoss, hsin]
    field_simp [hD.ne', hΔ.ne', hb.ne']
    ring
  · dsimp only [hemisphereToNoise]
    rw [hcosc, hsin]
    field_simp [hD.ne', hΔ.ne', hb.ne']
    ring

/-- Right inverse property: `noiseToHemisphere Δ (hemisphereToNoise Δ p) = p` on
`hemisphereRect`. -/
theorem hemisphereToNoise_right_inv {Δ : ℝ} (hΔ : 0 < Δ) {p : ℝ × ℝ}
    (hp : p ∈ hemisphereRect) :
    noiseToHemisphere Δ (hemisphereToNoise Δ p) = p := by
  obtain ⟨hsin_φ, hcos_φ_pos, _, h1m_pos⟩ := hemisphereRect_trig_pos hp
  rcases hp with ⟨⟨hθ0, _⟩, ⟨_, hφ2⟩⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hidθ : Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.1
  have hidφ : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
  set a := (hemisphereToNoise Δ p).1
  set b := (hemisphereToNoise Δ p).2
  set D := Δ ^ 2 + Δ * a + a ^ 2 + b ^ 2
  have hD_eq : D = (3 * Δ ^ 2 / 2) * ((1 - Real.cos p.2 * Real.cos p.1) / Real.sin p.2 ^ 2) := by
    dsimp only [D, a, b, hemisphereToNoise]
    field_simp [hsin_φ.ne']
    nlinarith [h3, hidφ,
      show Real.cos p.2 ^ 2 * (Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2) = Real.cos p.2 ^ 2 by
        rw [hidθ, mul_one]]
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hsin_ratio : Real.sqrt 3 * Δ * b / D = Real.sin p.2 := by
    rw [hD_eq]
    dsimp only [b, hemisphereToNoise]
    field_simp [hsin_φ.ne', hΔ.ne', h1m_pos.ne']
    nlinarith [h3, h3m]
  have hxC_eq : Δ ^ 2 + Δ * a + a ^ 2 - b ^ 2 = (D * Real.cos p.2) * Real.cos p.1 := by
    have hsub : Δ ^ 2 + Δ * a + a ^ 2 - b ^ 2 = D - 2 * b ^ 2 := by dsimp only [D]; ring
    rw [hsub, hD_eq]
    dsimp only [b, hemisphereToNoise]
    field_simp [hsin_φ.ne']
    nlinarith [h3]
  have hyC_eq : Δ * b + 2 * a * b = (D * Real.cos p.2) * Real.sin p.1 := by
    rw [hD_eq]
    dsimp only [a, b, hemisphereToNoise]
    field_simp [hsin_φ.ne']
    linear_combination (Real.cos p.2 * Real.sin p.1) * h3m
  have hr_pos : 0 < D * Real.cos p.2 := mul_pos hD_pos hcos_φ_pos
  ext
  · dsimp only [noiseToHemisphere]
    rw [hxC_eq, hyC_eq]
    by_cases hθ_le : p.1 ≤ Real.pi
    · have hθ_ioc : p.1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], hθ_le⟩
      rw [Real.arctan2_mul_sin_cos hr_pos hθ_ioc, ite_eq_left_iff.mpr fun h ↦ absurd hθ0.le h]
    · push Not at hθ_le
      set θ' := p.1 - 2 * Real.pi
      have hθ'_ioc : θ' ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hsin_eq : Real.sin p.1 = Real.sin θ' := by dsimp only [θ']; rw [Real.sin_sub_two_pi]
      have hcos_eq : Real.cos p.1 = Real.cos θ' := by dsimp only [θ']; rw [Real.cos_sub_two_pi]
      rw [hsin_eq, hcos_eq, Real.arctan2_mul_sin_cos hr_pos hθ'_ioc,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp only [θ']; linarith)]
      dsimp only [θ']; ring
  · dsimp only [noiseToHemisphere]
    rw [hsin_ratio, Real.arcsin_sin (by linarith [Real.pi_pos]) hφ2.le]

/-- Explicit Fréchet derivative $\mathbf{J}_{\Psi^{-1}}(\theta, \phi)$ of `hemisphereToNoise Δ`. -/
noncomputable def hemisphereToNoiseFDeriv (Δ θ φ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let c := Real.sqrt 3 * Δ / 2
  let j11 := c * (Real.cos φ / Real.sin φ) * Real.cos θ
  let j12 := -c * (Real.sin θ / Real.sin φ ^ 2)
  let j21 := c * (Real.cos φ * Real.sin θ / Real.sin φ)
  let j22 := c * ((Real.cos θ - Real.cos φ) / Real.sin φ ^ 2)
  (j11 • ContinuousLinearMap.fst ℝ ℝ ℝ + j12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (j21 • ContinuousLinearMap.fst ℝ ℝ ℝ + j22 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Unfolding formula for `hemisphereToNoiseFDeriv`. -/
lemma hemisphereToNoiseFDeriv_def (Δ θ φ : ℝ) :
    hemisphereToNoiseFDeriv Δ θ φ =
      let c := Real.sqrt 3 * Δ / 2
      let j11 := c * (Real.cos φ / Real.sin φ) * Real.cos θ
      let j12 := -c * (Real.sin θ / Real.sin φ ^ 2)
      let j21 := c * (Real.cos φ * Real.sin θ / Real.sin φ)
      let j22 := c * ((Real.cos θ - Real.cos φ) / Real.sin φ ^ 2)
      (j11 • ContinuousLinearMap.fst ℝ ℝ ℝ + j12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (j21 • ContinuousLinearMap.fst ℝ ℝ ℝ + j22 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

/-- `hemisphereToNoise Δ` has Fréchet derivative `hemisphereToNoiseFDeriv Δ p.1 p.2` at every
point `p ∈ hemisphereRect`. -/
theorem hasFDerivAt_hemisphereToNoise (Δ : ℝ) {p : ℝ × ℝ} (hp : p ∈ hemisphereRect) :
    HasFDerivAt (hemisphereToNoise Δ) (hemisphereToNoiseFDeriv Δ p.1 p.2) p := by
  rcases hp with ⟨_, ⟨hφ0, hφ2⟩⟩
  have hsin_ne : Real.sin p.2 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])).ne'
  set c := Real.sqrt 3 * Δ / 2
  have hθ : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hφ : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsinθ : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hθ
  have hcosθ : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hθ
  have hsinφ : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hφ
  have hcosφ : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.2)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hφ
  have hinvφ : HasFDerivAt (fun q : ℝ × ℝ ↦ (Real.sin q.2)⁻¹)
      ((-(Real.sin p.2 ^ 2)⁻¹ * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine HasFDerivAt.congr_fderiv ((hasDerivAt_inv hsin_ne).comp_hasFDerivAt p hsinφ)
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_smul]
  have hcotφ : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.2 / Real.sin q.2)
      ((((-Real.sin p.2) * Real.sin p.2 - Real.cos p.2 * Real.cos p.2) / Real.sin p.2 ^ 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simp_rw [div_eq_mul_inv]
    refine HasFDerivAt.congr_fderiv (HasFDerivAt.mul hcosφ hinvφ)
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hsin_ne]
    ring
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (hemisphereToNoise Δ q).1)
      ((c * (Real.cos p.2 / Real.sin p.2) * Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-c * (Real.sin p.1 / Real.sin p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine HasFDerivAt.congr_fderiv
      ((HasFDerivAt.mul (HasFDerivAt.const_mul hcotφ c) hsinθ).sub (hasFDerivAt_const (Δ / 2) p))
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hid : -Real.sin p.2 * Real.sin p.2 - Real.cos p.2 * Real.cos p.2 = -1 := by
      linarith [Real.cos_sq_add_sin_sq p.2]
    rw [hid]
    ring
  have hnum2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - Real.cos q.2 * Real.cos q.1)
      ((Real.cos p.2 * Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sin p.2 * Real.cos p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine HasFDerivAt.congr_fderiv
      ((hasFDerivAt_const (1 : ℝ) p).sub (HasFDerivAt.mul hcosφ hcosθ))
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (hemisphereToNoise Δ q).2)
      ((c * (Real.cos p.2 * Real.sin p.1 / Real.sin p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (c * ((Real.cos p.1 - Real.cos p.2) / Real.sin p.2 ^ 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hdiv2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - Real.cos q.2 * Real.cos q.1) / Real.sin q.2)
        (((Real.cos p.2 * Real.sin p.1) / Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((Real.cos p.1 - Real.cos p.2) / Real.sin p.2 ^ 2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simp_rw [div_eq_mul_inv]
      refine HasFDerivAt.congr_fderiv (HasFDerivAt.mul hnum2 hinvφ)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hsin_ne]
      linear_combination (Real.cos p.1 * v.2) * Real.sin_sq_add_cos_sq p.2
    refine HasFDerivAt.congr_fderiv (HasFDerivAt.const_mul hdiv2 c)
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  exact hf1.prodMk hf2

/-- Jacobian determinant of `hemisphereToNoiseFDeriv Δ θ φ`:
$\det \mathbf{J}_{\Psi^{-1}}(\theta, \phi) = \frac{3\Delta^2}{4}
\frac{\cos\phi (1 - \cos\phi \cos\theta)}{\sin^3\phi}$. -/
theorem det_hemisphereToNoiseFDeriv (Δ θ φ : ℝ) :
    (hemisphereToNoiseFDeriv Δ θ φ).det =
      (3 * Δ ^ 2 / 4) * (Real.cos φ * (1 - Real.cos φ * Real.cos θ) / Real.sin φ ^ 3) := by
  let b := Module.Basis.finTwoProd ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, hemisphereToNoiseFDeriv]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  by_cases hsin : Real.sin φ = 0
  · simp [hsin]
  · field_simp [hsin]
    linear_combination
      (4 * Δ ^ 2 * Real.cos φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2 - Real.cos φ * Real.cos θ)) * h3 +
      (12 * Δ ^ 2 * Real.cos φ) * hid

/-- Angular-latitudinal energy factor $\Phi(\theta, \phi)$ appearing in the exponential of the
hemisphere joint density. -/
noncomputable def hemispherePhi (θ φ : ℝ) : ℝ :=
  (3 * (1 + Real.cos φ ^ 2 - 2 * Real.cos φ * Real.cos θ) -
    2 * Real.sqrt 3 * Real.cos φ * Real.sin φ * Real.sin θ) / Real.sin φ ^ 2 + 1

/-- Unfolding formula for `hemispherePhi`. -/
lemma hemispherePhi_def (θ φ : ℝ) :
    hemispherePhi θ φ =
      (3 * (1 + Real.cos φ ^ 2 - 2 * Real.cos φ * Real.cos θ) -
        2 * Real.sqrt 3 * Real.cos φ * Real.sin φ * Real.sin θ) / Real.sin φ ^ 2 + 1 := by rfl

/-- Normalized noise energy identity:
$n_\parallel(\theta, \phi)^2 + n_\perp(\theta, \phi)^2 = \frac{\Delta^2}{4} \Phi(\theta, \phi)$. -/
theorem noiseEnergy_eq_hemispherePhi {Δ θ φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    (hemisphereToNoise Δ (θ, φ)).1 ^ 2 + (hemisphereToNoise Δ (θ, φ)).2 ^ 2 =
      (Δ ^ 2 / 4) * hemispherePhi θ φ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  dsimp only [hemisphereToNoise, hemispherePhi]
  field_simp [hsin]
  linear_combination
    (4 * Δ ^ 2 * (Real.cos φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
      1 - 2 * Real.cos φ * Real.cos θ)) * h3 +
    (12 * Δ ^ 2 * Real.cos φ ^ 2) * hid

end HemisphereDiffeomorphism

end Papers.arxiv_2608_01412
