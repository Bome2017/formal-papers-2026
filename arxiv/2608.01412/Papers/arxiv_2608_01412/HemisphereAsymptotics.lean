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

public import Papers.arxiv_2608_01412.HemisphereDiffeo
public import Papers.arxiv_2608_01412.NoiseConcentration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hemisphere Equatorial Drift and Band Concentration (Proposition 4)

This module formalizes the hemisphere spectral latitude $\phi$, sine latitude
$\sin\phi = 2\sigma_1\sigma_2$, and height $h = \sigma_1\sigma_2 = \frac{1}{2}\sin\phi$, proves
their exact identifications with `noiseToHemisphere`, `rowGramNorm`, and `colGramNorm`, and
establishes the high-dimensional equatorial drift at polynomial rate $M^{-1/2}$ with $O_p(1/M)$
band concentration around $\sqrt{3}\Delta / (\sigma\sqrt{M})$.

## Main declarations

- `triangleLatSin`, `triangleLat`, `triangleHeight`, `triangleLatSin_nonneg`,
  `triangleLatSin_le_one`: hemisphere latitude and height functions and global bounds.
- `triangleLat_eq_noiseToHemisphere`, `triangleLatSin_eq_sin_noiseToHemisphere`,
  `triangleHeight_eq_sqrt_det_rowGramNorm`, `triangleHeight_eq_sqrt_det_colGramNorm`,
  `triangleHeight_eq_hemisphereHeight_singularValues`, `triangleLatSin_eq_two_mul_singularValues`,
  `triangleLat_eq_hemisphereLatitude_singularValues`: exact bridges connecting hemisphere
  coordinates to `noiseToHemisphere`, `rowGramNorm`, `colGramNorm`, and the actual ordered
  singular values of `normalizedTriangle` and `normalizedTriangle * helmertMatrix`.
- `hemisphere_asymptotic_bounds`, `hemisphere_equatorial_drift_and_band_concentration`,
  `singularValues_equatorial_drift`: deterministic $O(1/M)$ band bounds and probabilistic
  equatorial drift at rate $M^{-1/2}$, both in coordinate and singular-value form.

## Source correspondence

From `arXiv:2608.01412v1`:

- Proposition `\label{prop:hemisphere-force}` (`sections/insights.tex`) and Appendix
  `\label{app:hemisphere-force}` (`sections/appendix.tex`): `triangleLatSin`, `triangleLat`,
  `triangleHeight`, `triangleLat_eq_noiseToHemisphere`,
  `triangleLatSin_eq_sin_noiseToHemisphere`, `triangleHeight_eq_sqrt_det_rowGramNorm`,
  `triangleHeight_eq_sqrt_det_colGramNorm`, `triangleHeight_eq_hemisphereHeight_singularValues`,
  `triangleLatSin_eq_two_mul_singularValues`, `triangleLat_eq_hemisphereLatitude_singularValues`,
  `hemisphere_asymptotic_bounds`, `hemisphere_equatorial_drift_and_band_concentration`,
  `singularValues_equatorial_drift`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_01412

section HemisphereAsymptotics

private lemma measure_le_of_subset_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E G : Set Ω} (hGm : MeasurableSet G) {η : ℝ} (hη : 0 < η)
    (hG : ENNReal.ofReal (1 - η) ≤ μ G) (hsub : G ⊆ Eᶜ) :
    μ E ≤ ENNReal.ofReal η := by
  have hcompl : μ Gᶜ ≤ ENNReal.ofReal η := by
    have h1 : μ G + μ Gᶜ = 1 := (measure_add_measure_compl hGm).trans measure_univ
    have hadd : ENNReal.ofReal (1 - η) + μ Gᶜ ≤ ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
      by_cases hη1 : 1 ≤ η
      · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, zero_add]
        exact ((measure_mono (Set.subset_univ _)).trans measure_univ.le).trans
          (ENNReal.one_le_ofReal.mpr hη1)
      · push Not at hη1
        rw [← ENNReal.ofReal_add (by linarith) hη.le, sub_add_cancel, ENNReal.ofReal_one, ← h1]
        exact add_le_add_left hG (μ Gᶜ)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hadd
  have hE : E ⊆ Gᶜ := fun x hx hGx ↦ hsub hGx hx
  exact (measure_mono hE).trans hcompl

private lemma tendsto_zero_of_eventually_le_ofReal {p : ℕ → ℝ≥0∞}
    (h : ∀ {η : ℝ}, 0 < η → ∀ᶠ M in Filter.atTop, p M ≤ ENNReal.ofReal η) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases htop : δ = ⊤
  · subst htop
    exact Filter.Eventually.of_forall fun _ ↦ le_top
  · have hη : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
    filter_upwards [h hη] with M hM
    rwa [ENNReal.ofReal_toReal htop] at hM

private lemma div_sqrt_mul_self {x : ℝ} (hx : 0 < x) (C : ℝ) :
    C / Real.sqrt x * x = C * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc
    C / Real.sqrt x * x = C / Real.sqrt x * (Real.sqrt x * Real.sqrt x) := by
      rw [Real.mul_self_sqrt hx.le]
    _ = C * Real.sqrt x := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']

private lemma sqrt_mul_div_self {x : ℝ} (hx : 0 < x) (K : ℝ) :
    Real.sqrt x * (K / x) = K / Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc
    Real.sqrt x * (K / x) = Real.sqrt x * (K / (Real.sqrt x * Real.sqrt x)) := by
      rw [Real.mul_self_sqrt hx.le]
    _ = K / Real.sqrt x := by field_simp [hs.ne']

private lemma eventually_noise_dom_bound {σ Δ B C : ℝ} (hσ : 0 < σ) :
    ∀ᶠ M : ℕ in Filter.atTop,
      2 ≤ M ∧ (σ ^ 2 / 2) * (M : ℝ) ≤ σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ σ ^ 2 - σ ^ 2 / (M : ℝ) - C / Real.sqrt M - Δ * B / (M : ℝ))
      Filter.atTop (nhds (σ ^ 2 - 0 - 0 - 0)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero, sub_zero, sub_zero] at hlim
  filter_upwards [Filter.eventually_ge_atTop 2, hlim.eventually (Ioi_mem_nhds (half_lt_self hσ2))]
    with M hM2 hgt
  refine ⟨hM2, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
    linarith
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hgt.le hM_pos.le
  calc
    (σ ^ 2 / 2) * (M : ℝ)
        ≤ (σ ^ 2 - σ ^ 2 / (M : ℝ) - C / Real.sqrt M - Δ * B / (M : ℝ)) * (M : ℝ) := hmul
    _ = σ ^ 2 * (M : ℝ) - σ ^ 2 / (M : ℝ) * (M : ℝ) -
          C / Real.sqrt M * (M : ℝ) - Δ * B / (M : ℝ) * (M : ℝ) := by ring
    _ = σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B := by
          rw [div_mul_cancel₀ _ hM_ne, div_sqrt_mul_self hM_pos C, div_mul_cancel₀ _ hM_ne]
          ring

private lemma arcsin_bounds_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ≤ Real.arcsin u ∧ Real.arcsin u ≤ u + u ^ 3 := by
  refine ⟨?_, ?_⟩
  · have hpi : u ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    calc
      u = Real.arcsin (Real.sin u) := (Real.arcsin_sin (by linarith) hpi).symm
      _ ≤ Real.arcsin u := Real.arcsin_le_arcsin (Real.sin_le hu0)
  · rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp
    · let t := u + u ^ 3
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have ht_le : t ≤ Real.pi / 2 := by
        dsimp only [t]
        have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg u]
        linarith [Real.two_le_pi]
      have hsin := Real.sin_gt_sub_cube ht_pos
      have hpoly : u ≤ t - t ^ 3 / 6 := by
        dsimp only [t]
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
        have hu3 : 0 ≤ u ^ 3 := by positivity
        have hexp : (u + u ^ 3) ^ 3 = u ^ 3 * (1 + u ^ 2) ^ 3 := by ring
        have hfac : (1 + u ^ 2) ^ 3 ≤ 6 := by nlinarith [sq_nonneg (1 + u ^ 2)]
        nlinarith
      exact (Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, ht_le⟩).mpr
        (hpoly.trans hsin.le)

variable {M : ℕ}

/-- Sine of the hemisphere latitude $\sin\phi = 2\sigma_1\sigma_2 =
\frac{\sqrt{3}\,\|\bm{v}\|_2 \|\mathbf{n}_\perp\|_2}
{\|\bm{v}\|_2^2 + \|\bm{v}\|_2 n_\parallel + n_\parallel^2 + \|\mathbf{n}_\perp\|_2^2}$. -/
noncomputable def triangleLatSin (v n : EuclideanSpace ℝ (Fin M)) : ℝ :=
  Real.sqrt 3 * ‖v‖ * Real.sqrt (noiseOrthNormSq v n) /
    (‖v‖ ^ 2 + ‖v‖ * noiseParallel v n + noiseParallel v n ^ 2 + noiseOrthNormSq v n)

/-- Unfolding formula for `triangleLatSin`. -/
lemma triangleLatSin_def (v n : EuclideanSpace ℝ (Fin M)) :
    triangleLatSin v n =
      Real.sqrt 3 * ‖v‖ * Real.sqrt (noiseOrthNormSq v n) /
        (‖v‖ ^ 2 + ‖v‖ * noiseParallel v n + noiseParallel v n ^ 2 + noiseOrthNormSq v n) := by
  rfl

/-- Hemisphere latitude $\phi = \arcsin(\sin\phi) \in [0, \pi/2]$ induced by
$(\bm{v}, \mathbf{n})$. -/
noncomputable def triangleLat (v n : EuclideanSpace ℝ (Fin M)) : ℝ :=
  Real.arcsin (triangleLatSin v n)

/-- Unfolding formula for `triangleLat`. -/
lemma triangleLat_def (v n : EuclideanSpace ℝ (Fin M)) :
    triangleLat v n = Real.arcsin (triangleLatSin v n) := by rfl

/-- Hemisphere height $h = \sigma_1 \sigma_2 = \frac{1}{2}\sin\phi$ above the equatorial plane. -/
noncomputable def triangleHeight (v n : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * triangleLatSin v n

/-- Unfolding formula for `triangleHeight`. -/
lemma triangleHeight_def (v n : EuclideanSpace ℝ (Fin M)) :
    triangleHeight v n = (1 / 2 : ℝ) * triangleLatSin v n := by rfl

/-- The sine latitude `triangleLatSin v n` is always nonnegative. -/
theorem triangleLatSin_nonneg (v n : EuclideanSpace ℝ (Fin M)) :
    0 ≤ triangleLatSin v n := by
  rw [triangleLatSin_def]
  refine div_nonneg (by positivity) ?_
  nlinarith [sq_nonneg (noiseParallel v n + ‖v‖ / 2), sq_nonneg ‖v‖,
    sq_nonneg ‖noiseOrth v n‖, noiseOrthNormSq_def v n]

/-- The sine latitude `triangleLatSin v n` never exceeds $1$. -/
theorem triangleLatSin_le_one (v n : EuclideanSpace ℝ (Fin M)) :
    triangleLatSin v n ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    simp [triangleLatSin_def]
  · rw [triangleLatSin_def]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hr_sq : Real.sqrt (noiseOrthNormSq v n) = ‖noiseOrth v n‖ := by
      rw [noiseOrthNormSq_def, Real.sqrt_sq (norm_nonneg _)]
    rw [hr_sq]
    have hden_pos :
        0 < ‖v‖ ^ 2 + ‖v‖ * noiseParallel v n + noiseParallel v n ^ 2 + noiseOrthNormSq v n := by
      rw [noiseOrthNormSq_def]
      nlinarith [sq_nonneg (noiseParallel v n + ‖v‖ / 2), sq_pos_of_pos hv_pos,
        sq_nonneg ‖noiseOrth v n‖]
    rw [div_le_one hden_pos, noiseOrthNormSq_def]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (‖noiseOrth v n‖ - Real.sqrt 3 / 2 * ‖v‖),
      sq_nonneg (noiseParallel v n + ‖v‖ / 2), h3]

/-- Exact equality between `triangleLat v n` and the second coordinate $\phi$ of
`noiseToHemisphere ‖v‖ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))`. -/
theorem triangleLat_eq_noiseToHemisphere (v n : EuclideanSpace ℝ (Fin M)) :
    triangleLat v n =
      (noiseToHemisphere ‖v‖ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))).2 := by
  rw [triangleLat_def, triangleLatSin_def, noiseToHemisphere_def]
  dsimp only
  have hr2_nn : 0 ≤ noiseOrthNormSq v n := by
    rw [noiseOrthNormSq_def]
    exact sq_nonneg _
  rw [Real.sq_sqrt hr2_nn]

/-- Exact equality between `triangleLatSin v n` and $\sin\phi$ for the latitude coordinate of
`noiseToHemisphere`. -/
theorem triangleLatSin_eq_sin_noiseToHemisphere (v n : EuclideanSpace ℝ (Fin M)) :
    triangleLatSin v n =
      Real.sin (noiseToHemisphere ‖v‖ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))).2 := by
  rw [← triangleLat_eq_noiseToHemisphere v n, triangleLat_def,
    Real.sin_arcsin (by linarith [triangleLatSin_nonneg v n]) (triangleLatSin_le_one v n)]

/-- Bridge equating `triangleHeight v n` with $\sqrt{\det \mathbf{G}_{\mathrm{row}}}$ whenever
$\bm{v} \ne \mathbf{0}$. -/
theorem triangleHeight_eq_sqrt_det_rowGramNorm {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    triangleHeight v n =
      Real.sqrt (rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n))).det := by
  have hr2_nn : 0 ≤ noiseOrthNormSq v n := by
    rw [noiseOrthNormSq_def]
    exact sq_nonneg _
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set a := noiseParallel v n
  set D := ‖v‖ ^ 2 + ‖v‖ * a + a ^ 2 + noiseOrthNormSq v n
  have hD_pos : 0 < D := by
    dsimp only [D]
    nlinarith [sq_nonneg (a + ‖v‖ / 2), hr2_nn]
  rw [triangleHeight_def, triangleLatSin_def, rowGramNorm_def, Matrix.det_smul, Fintype.card_fin,
    rowGramUnnorm_det, rowGramUnnorm_trace, Real.sq_sqrt hr2_nn]
  have hsq :
      (2 * D)⁻¹ ^ 2 * (3 * ‖v‖ ^ 2 * noiseOrthNormSq v n) =
        ((1 / 2 : ℝ) * (Real.sqrt 3 * ‖v‖ * Real.sqrt (noiseOrthNormSq v n) / D)) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_sq : Real.sqrt (noiseOrthNormSq v n) ^ 2 = noiseOrthNormSq v n :=
      Real.sq_sqrt hr2_nn
    have hnum : 3 * ‖v‖ ^ 2 * noiseOrthNormSq v n =
        (Real.sqrt 3 * ‖v‖ * Real.sqrt (noiseOrthNormSq v n)) ^ 2 := by
      rw [mul_pow, mul_pow, h3, hsqrt_sq]
    rw [hnum]
    field_simp [hD_pos.ne']
  change (1 / 2 : ℝ) * (Real.sqrt 3 * ‖v‖ * Real.sqrt (noiseOrthNormSq v n) / D) =
    Real.sqrt ((2 * D)⁻¹ ^ 2 * (3 * ‖v‖ ^ 2 * noiseOrthNormSq v n))
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Bridge equating `triangleHeight v n` with $\sqrt{\det \mathbf{G}_{\mathrm{col}}}$ for
`colGramNorm v n` whenever $\bm{v} \ne \mathbf{0}$. -/
theorem triangleHeight_eq_sqrt_det_colGramNorm {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    triangleHeight v n = Real.sqrt (colGramNorm v n).det := by
  rw [colGramNorm_det hv n, triangleHeight_eq_sqrt_det_rowGramNorm hv n]

/-- Bridge equating `triangleHeight v n` with `hemisphereHeight σ₁ σ₂ = σ₁ * σ₂` for the
actual leading singular values `(σ₁, σ₂)` of `normalizedTriangle v n` (and of
`normalizedTriangle v n * helmertMatrix`) whenever $\bm{v} \ne \mathbf{0}$. -/
theorem triangleHeight_eq_hemisphereHeight_singularValues {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    triangleHeight v n = hemisphereHeight σ₁ σ₂ := by
  intro σ₁ σ₂
  rw [triangleHeight_eq_sqrt_det_colGramNorm hv n, hemisphereHeight_singularValues_eq hv n]

/-- Bridge equating `triangleLatSin v n` with $2\sigma_1\sigma_2$ for the actual leading
singular values `(σ₁, σ₂)` of `normalizedTriangle v n` (and of `normalizedTriangle v n *
helmertMatrix`) whenever $\bm{v} \ne \mathbf{0}$. -/
theorem triangleLatSin_eq_two_mul_singularValues {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    triangleLatSin v n = 2 * σ₁ * σ₂ := by
  intro σ₁ σ₂
  have hh := triangleHeight_eq_hemisphereHeight_singularValues hv n
  dsimp only at hh
  rw [triangleHeight_def, hemisphereHeight_def] at hh
  linarith

/-- Bridge equating `triangleLat v n` with `hemisphereLatitude σ₁ σ₂` for the actual leading
singular values `(σ₁, σ₂)` of `normalizedTriangle v n` (and of `normalizedTriangle v n *
helmertMatrix`) whenever $\bm{v} \ne \mathbf{0}$. -/
theorem triangleLat_eq_hemisphereLatitude_singularValues {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    triangleLat v n = hemisphereLatitude σ₁ σ₂ := by
  intro σ₁ σ₂
  rw [triangleLat_def, hemisphereLatitude_def,
    triangleLatSin_eq_two_mul_singularValues hv n, mul_assoc]

/-- Deterministic $M^{-1/2}$ envelope and $O(1/M)$ band concentration around
$\sqrt{3}\Delta / (\sigma\sqrt{M})$ for `triangleLatSin v n`. -/
theorem hemisphere_asymptotic_bounds {M : ℕ} (hM : 2 ≤ M)
    {v n : EuclideanSpace ℝ (Fin M)} {Δ σ B C : ℝ}
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hv_norm : ‖v‖ = Δ)
    (ha : |noiseParallel v n| ≤ B)
    (hr : |noiseOrthNormSq v n - σ ^ 2 * ((M : ℝ) - 1)| ≤ C * Real.sqrt M)
    (hdom : (σ ^ 2 / 2) * (M : ℝ) ≤ σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B) :
    let K := 2 * Real.sqrt 3 * Δ * (Δ ^ 2 + Δ * B + B ^ 2 + 2 * σ ^ 2 + 2 * C) / σ ^ 3
    |triangleLatSin v n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)| ≤ K / (M : ℝ) := by
  intro K
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqrtM_ge_one : 1 ≤ Real.sqrt M := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  set a := noiseParallel v n
  set r2 := noiseOrthNormSq v n
  set D := Δ ^ 2 + Δ * a + a ^ 2 + r2
  have ha_bounds : -B ≤ a ∧ a ≤ B := abs_le.mp ha
  have hr_bounds : -C * Real.sqrt M ≤ r2 - σ ^ 2 * ((M : ℝ) - 1) ∧
      r2 - σ ^ 2 * ((M : ℝ) - 1) ≤ C * Real.sqrt M := by
    simpa [neg_mul] using abs_le.mp hr
  have ha2 : a ^ 2 ≤ B ^ 2 := by nlinarith [ha_bounds.1, ha_bounds.2, hB]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hD_low : (σ ^ 2 / 2) * (M : ℝ) ≤ D := by
    dsimp only [D]
    nlinarith [sq_nonneg a, ha_bounds.1, hr_bounds.1]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
  have hr2_nonneg : 0 ≤ r2 := by
    dsimp only [r2]
    rw [noiseOrthNormSq_def]
    exact sq_nonneg _
  have hlat_eq : triangleLatSin v n = Real.sqrt 3 * Δ * Real.sqrt r2 / D := by
    simp [triangleLatSin_def, hv_norm, a, r2, D]
  have hdiff : triangleLatSin v n - Real.sqrt 3 * Δ / (σ * Real.sqrt M) =
      Real.sqrt 3 * Δ * (σ * Real.sqrt M * Real.sqrt r2 - D) / (D * (σ * Real.sqrt M)) := by
    rw [hlat_eq]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hsM_ne : Real.sqrt M ≠ 0 := hsqrtM_pos.ne'
    field_simp [hD_ne, hσ_ne, hsM_ne]
  have hnum1 : |σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (M : ℝ)| ≤ (C + σ ^ 2) * Real.sqrt M := by
    have hsqM : Real.sqrt M * Real.sqrt M = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hfac : σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (M : ℝ) =
        σ * Real.sqrt M * (Real.sqrt r2 - σ * Real.sqrt M) := by
      calc
        σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (M : ℝ)
            = σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (Real.sqrt M * Real.sqrt M) := by rw [hsqM]
        _ = σ * Real.sqrt M * (Real.sqrt r2 - σ * Real.sqrt M) := by ring
    have hsum_pos : 0 < Real.sqrt r2 + σ * Real.sqrt M := by positivity
    have hdiff_sq : (Real.sqrt r2 - σ * Real.sqrt M) * (Real.sqrt r2 + σ * Real.sqrt M) =
        r2 - σ ^ 2 * (M : ℝ) := by
      calc
        (Real.sqrt r2 - σ * Real.sqrt M) * (Real.sqrt r2 + σ * Real.sqrt M)
            = Real.sqrt r2 ^ 2 - σ ^ 2 * (Real.sqrt M * Real.sqrt M) := by ring
        _ = r2 - σ ^ 2 * (M : ℝ) := by rw [Real.sq_sqrt hr2_nonneg, hsqM]
    have hsqrt_diff :
        |Real.sqrt r2 - σ * Real.sqrt M| ≤ |r2 - σ ^ 2 * (M : ℝ)| / (σ * Real.sqrt M) := by
      rw [← eq_div_iff hsum_pos.ne'] at hdiff_sq
      rw [hdiff_sq, abs_div, abs_of_pos hsum_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by linarith [Real.sqrt_nonneg r2])
    have hr2M : |r2 - σ ^ 2 * (M : ℝ)| ≤ (C + σ ^ 2) * Real.sqrt M := by
      have hsplit : r2 - σ ^ 2 * (M : ℝ) = (r2 - σ ^ 2 * ((M : ℝ) - 1)) - σ ^ 2 := by ring
      rw [hsplit]
      calc
        |(r2 - σ ^ 2 * ((M : ℝ) - 1)) - σ ^ 2|
            ≤ |r2 - σ ^ 2 * ((M : ℝ) - 1)| + |σ ^ 2| := abs_sub _ _
        _ ≤ C * Real.sqrt M + σ ^ 2 := by rw [abs_of_pos hσ2]; linarith
        _ ≤ C * Real.sqrt M + σ ^ 2 * Real.sqrt M := by nlinarith
        _ = (C + σ ^ 2) * Real.sqrt M := by ring
    rw [hfac, abs_mul, abs_of_pos (mul_pos hσ hsqrtM_pos)]
    calc
      σ * Real.sqrt M * |Real.sqrt r2 - σ * Real.sqrt M|
          ≤ σ * Real.sqrt M * (|r2 - σ ^ 2 * (M : ℝ)| / (σ * Real.sqrt M)) :=
        mul_le_mul_of_nonneg_left hsqrt_diff (by positivity)
      _ = |r2 - σ ^ 2 * (M : ℝ)| := mul_div_cancel₀ _ (by positivity)
      _ ≤ (C + σ ^ 2) * Real.sqrt M := hr2M
  have hnum2 : |σ ^ 2 * (M : ℝ) - D| ≤ (Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2 + C) * Real.sqrt M := by
    have hsplit : σ ^ 2 * (M : ℝ) - D =
        σ ^ 2 - (Δ ^ 2 + Δ * a + a ^ 2) - (r2 - σ ^ 2 * ((M : ℝ) - 1)) := by
      dsimp only [D]
      ring
    have hquad : |σ ^ 2 - (Δ ^ 2 + Δ * a + a ^ 2)| ≤ Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg a, ha_bounds.1, ha_bounds.2, ha2]
    have hmul_sqrt : Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2 ≤
        (Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2) * Real.sqrt M := by
      simpa using mul_le_mul_of_nonneg_left hsqrtM_ge_one
        (by positivity : 0 ≤ Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2)
    rw [hsplit]
    calc
      |σ ^ 2 - (Δ ^ 2 + Δ * a + a ^ 2) - (r2 - σ ^ 2 * ((M : ℝ) - 1))|
          ≤ |σ ^ 2 - (Δ ^ 2 + Δ * a + a ^ 2)| + |r2 - σ ^ 2 * ((M : ℝ) - 1)| := abs_sub _ _
      _ ≤ (Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2) + C * Real.sqrt M := add_le_add hquad hr
      _ ≤ (Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2) * Real.sqrt M + C * Real.sqrt M := by linarith
      _ = (Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2 + C) * Real.sqrt M := by ring
  have hnum : |σ * Real.sqrt M * Real.sqrt r2 - D| ≤
      (Δ ^ 2 + Δ * B + B ^ 2 + 2 * σ ^ 2 + 2 * C) * Real.sqrt M := by
    have hsplit : σ * Real.sqrt M * Real.sqrt r2 - D =
        (σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (M : ℝ)) + (σ ^ 2 * (M : ℝ) - D) := by ring
    rw [hsplit]
    calc
      |(σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (M : ℝ)) + (σ ^ 2 * (M : ℝ) - D)|
          ≤ |σ * Real.sqrt M * Real.sqrt r2 - σ ^ 2 * (M : ℝ)| + |σ ^ 2 * (M : ℝ) - D| :=
        abs_add_le _ _
      _ ≤ (C + σ ^ 2) * Real.sqrt M + (Δ ^ 2 + Δ * B + B ^ 2 + σ ^ 2 + C) * Real.sqrt M :=
        add_le_add hnum1 hnum2
      _ = (Δ ^ 2 + Δ * B + B ^ 2 + 2 * σ ^ 2 + 2 * C) * Real.sqrt M := by ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hD_pos (mul_pos hσ hsqrtM_pos)),
    abs_of_pos (by positivity : 0 < Real.sqrt 3 * Δ)]
  calc
    Real.sqrt 3 * Δ * |σ * Real.sqrt M * Real.sqrt r2 - D| / (D * (σ * Real.sqrt M))
        ≤ Real.sqrt 3 * Δ * ((Δ ^ 2 + Δ * B + B ^ 2 + 2 * σ ^ 2 + 2 * C) * Real.sqrt M) /
            (((σ ^ 2 / 2) * (M : ℝ)) * (σ * Real.sqrt M)) := by
          gcongr
    _ = K / (M : ℝ) := by
          dsimp only [K]
          have hσ_ne : σ ≠ 0 := hσ.ne'
          have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
          have hsM_ne : Real.sqrt M ≠ 0 := hsqrtM_pos.ne'
          field_simp [hσ_ne, hM_ne, hsM_ne]

/-- **Proposition 4 (Equatorial drift and band concentration on the hemisphere)**: for fixed
sensitivity $\Delta > 0$, noise scale $\sigma > 0$, and sensitivity vectors
$\bm{v}_M \in \mathbb{R}^M$ with $\|\bm{v}_M\|_2 = \Delta$, as $M \to \infty$:
1. **Band concentration**: $\sin\phi_M = \frac{\sqrt{3}\Delta}{\sigma\sqrt{M}} + O_p(1/M)$, i.e.,
   the hemisphere point cloud concentrates inside an $O_p(1/M)$ latitude band around the
   $M^{-1/2}$ drift curve;
2. **Equatorial drift at rate $M^{-1/2}$**:
   $\sqrt{M}\sin\phi_M \xrightarrow{p} \sqrt{3}\Delta / \sigma$,
   $\sqrt{M}\phi_M \xrightarrow{p} \sqrt{3}\Delta / \sigma$, and
   $\sqrt{M} h_M = \sqrt{M}\sigma_1\sigma_2 \xrightarrow{p} \sqrt{3}\Delta / (2\sigma)$,
   with $\phi_M \xrightarrow{p} 0$ and $h_M \xrightarrow{p} 0$. -/
theorem hemisphere_equatorial_drift_and_band_concentration {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ)
    (v : (M : ℕ) → EuclideanSpace ℝ (Fin M)) (hv : ∀ M : ℕ, 2 ≤ M → ‖v M‖ = Δ) :
    let P := fun M : ℕ ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
    (∀ {η : ℝ}, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)| ≤ K / (M : ℝ)}) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ|})
        Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |Real.sqrt M * triangleLat (v M) n - Real.sqrt 3 * Δ / σ|})
        Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |Real.sqrt M * triangleHeight (v M) n - Real.sqrt 3 * Δ / (2 * σ)|})
        Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |triangleLat (v M) n|})
        Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |triangleHeight (v M) n|})
        Filter.atTop (nhds 0)) := by
  intro P
  have h_band : ∀ {η : ℝ}, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)| ≤ K / (M : ℝ)} := by
    intro η hη
    obtain ⟨B, C, hB, hC, hgood⟩ := exists_highProb_noise_bounds hσ hη
    refine ⟨2 * Real.sqrt 3 * Δ * (Δ ^ 2 + Δ * B + B ^ 2 + 2 * σ ^ 2 + 2 * C) / σ ^ 3,
      by positivity, ?_⟩
    filter_upwards [eventually_noise_dom_bound (C := C) (Δ := Δ) (B := B) hσ]
      with M ⟨hM2, hdomM⟩
    have hv_norm : ‖v M‖ = Δ := hv M hM2
    have hv_ne : v M ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ hΔ.ne')
    refine (hgood hM2 hv_ne).trans (measure_mono ?_)
    intro n ⟨ha, hr⟩
    exact hemisphere_asymptotic_bounds hM2 hΔ hσ hB.le hC.le hv_norm ha hr hdomM
  have h_sin_drift : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    obtain ⟨K, hK, hev⟩ := h_band hη
    have hK_lim : Filter.Tendsto (fun M : ℕ ↦ K / Real.sqrt M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hev, Filter.eventually_ge_atTop 1, hK_lim.eventually (Iio_mem_nhds hε)]
      with M hprob hM1 hlt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hGm : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
        |triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)| ≤ K / (M : ℝ)} := by
      have hm_sin : Measurable (triangleLatSin (v M)) := by
        simp only [funext (triangleLatSin_def (v M))]
        fun_prop
      exact measurableSet_le
        (continuous_abs.measurable.comp (hm_sin.sub measurable_const)) measurable_const
    refine measure_le_of_subset_compl hGm hη hprob fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn ⊢
    have hscaled : Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ =
        Real.sqrt M * (triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)) := by
      have hsM_ne : Real.sqrt M ≠ 0 := hsqrt_pos.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp [hsM_ne, hσ_ne]
    rw [hscaled, abs_mul, abs_of_pos hsqrt_pos]
    calc
      Real.sqrt M * |triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)|
          ≤ Real.sqrt M * (K / (M : ℝ)) := mul_le_mul_of_nonneg_left hn hsqrt_pos.le
      _ = K / Real.sqrt M := sqrt_mul_div_self hM_pos K
      _ < ε := hlt
  have h_lat_drift : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |Real.sqrt M * triangleLat (v M) n - Real.sqrt 3 * Δ / σ|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    obtain ⟨K, hK, hev⟩ := h_band hη
    let A := Real.sqrt 3 * Δ / σ + 1
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hsmall : Filter.Tendsto (fun M : ℕ ↦ A / Real.sqrt M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hK_lim : Filter.Tendsto (fun M : ℕ ↦ K / Real.sqrt M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have herr : Filter.Tendsto
        (fun M : ℕ ↦ K / Real.sqrt M + A ^ 3 / (M : ℝ)) Filter.atTop (nhds (0 + 0)) :=
      hK_lim.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at herr
    filter_upwards [hev, Filter.eventually_ge_atTop 1,
      hK_lim.eventually (Iio_mem_nhds zero_lt_one),
      hsmall.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      herr.eventually (Iio_mem_nhds hε)] with M hprob hM1 hK1 hAhalf herr_lt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hGm : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
        |triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)| ≤ K / (M : ℝ)} := by
      have hm_sin : Measurable (triangleLatSin (v M)) := by
        simp only [funext (triangleLatSin_def (v M))]
        fun_prop
      exact measurableSet_le
        (continuous_abs.measurable.comp (hm_sin.sub measurable_const)) measurable_const
    refine measure_le_of_subset_compl hGm hη hprob fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn ⊢
    have hsM_ne : Real.sqrt M ≠ 0 := hsqrt_pos.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hscaled : Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ =
        Real.sqrt M * (triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)) := by
      field_simp [hsM_ne, hσ_ne]
    have hsin_err : |Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ| ≤
        K / Real.sqrt M := by
      rw [hscaled, abs_mul, abs_of_pos hsqrt_pos]
      calc
        Real.sqrt M * |triangleLatSin (v M) n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)|
            ≤ Real.sqrt M * (K / (M : ℝ)) := mul_le_mul_of_nonneg_left hn hsqrt_pos.le
        _ = K / Real.sqrt M := sqrt_mul_div_self hM_pos K
    have hsin_le_A : triangleLatSin (v M) n ≤ A / Real.sqrt M := by
      have hbound := (abs_le.mp hsin_err).2
      have hmul : Real.sqrt M * triangleLatSin (v M) n ≤ A := by
        dsimp only [A]; linarith
      rw [le_div_iff₀' hsqrt_pos]
      exact hmul
    have harc :=
      arcsin_bounds_of_mem_Icc (triangleLatSin_nonneg (v M) n) (hsin_le_A.trans hAhalf.le)
    have hlat_diff : |Real.sqrt M * triangleLat (v M) n - Real.sqrt M * triangleLatSin (v M) n| ≤
        A ^ 3 / (M : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos hsqrt_pos, abs_of_nonneg (by
        rw [triangleLat_def]; linarith [harc.1])]
      have hcube : triangleLat (v M) n - triangleLatSin (v M) n ≤ (A / Real.sqrt M) ^ 3 := by
        rw [triangleLat_def]
        calc
          Real.arcsin (triangleLatSin (v M) n) - triangleLatSin (v M) n
              ≤ triangleLatSin (v M) n ^ 3 := by linarith [harc.2]
          _ ≤ (A / Real.sqrt M) ^ 3 :=
            pow_le_pow_left₀ (triangleLatSin_nonneg _ _) hsin_le_A 3
      calc
        Real.sqrt M * (triangleLat (v M) n - triangleLatSin (v M) n)
            ≤ Real.sqrt M * (A / Real.sqrt M) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube hsqrt_pos.le
        _ = A ^ 3 / (M : ℝ) := by
          have hsq : Real.sqrt M * Real.sqrt M = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
          calc
            Real.sqrt M * (A / Real.sqrt M) ^ 3
                = A ^ 3 / (Real.sqrt M * Real.sqrt M) := by field_simp [hsM_ne]
            _ = A ^ 3 / (M : ℝ) := by rw [hsq]
    have htri : Real.sqrt M * triangleLat (v M) n - Real.sqrt 3 * Δ / σ =
        (Real.sqrt M * triangleLat (v M) n - Real.sqrt M * triangleLatSin (v M) n) +
        (Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ) := by ring
    rw [htri]
    calc
      |(Real.sqrt M * triangleLat (v M) n - Real.sqrt M * triangleLatSin (v M) n) +
          (Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ)|
          ≤ |Real.sqrt M * triangleLat (v M) n - Real.sqrt M * triangleLatSin (v M) n| +
            |Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ| := abs_add_le _ _
      _ ≤ A ^ 3 / (M : ℝ) + K / Real.sqrt M := add_le_add hlat_diff hsin_err
      _ < ε := by linarith
  have h_height_drift : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |Real.sqrt M * triangleHeight (v M) n - Real.sqrt 3 * Δ / (2 * σ)|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine (h_sin_drift (by positivity : 0 < 2 * ε)).congr fun M ↦ ?_
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, triangleHeight_def]
    have hrew : Real.sqrt M * ((1 / 2 : ℝ) * triangleLatSin (v M) n) - Real.sqrt 3 * Δ / (2 * σ) =
        (1 / 2 : ℝ) * (Real.sqrt M * triangleLatSin (v M) n - Real.sqrt 3 * Δ / σ) := by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> intro h <;> linarith
  have h_lat_zero : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto (fun M ↦ P M {n | ε ≤ |triangleLat (v M) n|}) Filter.atTop (nhds 0) := by
    intro ε hε
    let L := Real.sqrt 3 * Δ / σ + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hL_lim : Filter.Tendsto (fun M : ℕ ↦ L / Real.sqrt M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    filter_upwards [(h_lat_drift zero_lt_one).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη)),
      Filter.eventually_ge_atTop 1, hL_lim.eventually (Iio_mem_nhds hε)] with M hprob hM1 hlt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hsub : {n | ε ≤ |triangleLat (v M) n|} ⊆
        {n | 1 ≤ |Real.sqrt M * triangleLat (v M) n - Real.sqrt 3 * Δ / σ|} := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn ⊢
      have hlat_nonneg : 0 ≤ triangleLat (v M) n :=
        Real.arcsin_nonneg.mpr (triangleLatSin_nonneg (v M) n)
      rw [abs_of_nonneg hlat_nonneg] at hn
      by_contra hnot
      push Not at hnot
      have hbound := (abs_lt.mp hnot).2
      have hle : triangleLat (v M) n ≤ L / Real.sqrt M := by
        rw [le_div_iff₀' hsqrt_pos]
        dsimp only [L]
        linarith
      linarith
    exact (measure_mono hsub).trans hprob.le
  have h_height_zero : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto (fun M ↦ P M {n | ε ≤ |triangleHeight (v M) n|}) Filter.atTop (nhds 0) := by
    intro ε hε
    let L := Real.sqrt 3 * Δ / (2 * σ) + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hL_lim : Filter.Tendsto (fun M : ℕ ↦ L / Real.sqrt M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    filter_upwards [(h_height_drift zero_lt_one).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη)),
      Filter.eventually_ge_atTop 1, hL_lim.eventually (Iio_mem_nhds hε)] with M hprob hM1 hlt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hsub : {n | ε ≤ |triangleHeight (v M) n|} ⊆
        {n | 1 ≤ |Real.sqrt M * triangleHeight (v M) n - Real.sqrt 3 * Δ / (2 * σ)|} := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn ⊢
      have hh_nonneg : 0 ≤ triangleHeight (v M) n := by
        rw [triangleHeight_def]
        exact mul_nonneg (by norm_num) (triangleLatSin_nonneg (v M) n)
      rw [abs_of_nonneg hh_nonneg] at hn
      by_contra hnot
      push Not at hnot
      have hbound := (abs_lt.mp hnot).2
      have hle : triangleHeight (v M) n ≤ L / Real.sqrt M := by
        rw [le_div_iff₀' hsqrt_pos]
        dsimp only [L]
        linarith
      linarith
    exact (measure_mono hsub).trans hprob.le
  exact ⟨h_band, h_sin_drift, h_lat_drift, h_height_drift, h_lat_zero, h_height_zero⟩

/-- Spectral formulation of Proposition 4: equatorial drift and $O_p(1/M)$ band concentration
stated directly in terms of the actual ordered leading singular values $\sigma_1 \ge \sigma_2 \ge
0$ of `normalizedTriangle (v M) n` (and `normalizedTriangle (v M) n * helmertMatrix`). -/
theorem singularValues_equatorial_drift {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ)
    (v : (M : ℕ) → EuclideanSpace ℝ (Fin M)) (hv : ∀ M : ℕ, 2 ≤ M → ‖v M‖ = Δ) :
    let P := fun M : ℕ ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
    let σ₁ := fun (M : ℕ) (n : EuclideanSpace ℝ (Fin M)) ↦
      (Matrix.toEuclideanLin (normalizedTriangle (v M) n)).singularValues 0
    let σ₂ := fun (M : ℕ) (n : EuclideanSpace ℝ (Fin M)) ↦
      (Matrix.toEuclideanLin (normalizedTriangle (v M) n)).singularValues 1
    (∀ {η : ℝ}, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤ P M
        {n | |2 * σ₁ M n * σ₂ M n - Real.sqrt 3 * Δ / (σ * Real.sqrt M)| ≤ K / (M : ℝ)}) ∧
    (∀ {ε : ℝ}, 0 < ε → Filter.Tendsto
      (fun M ↦ P M {n | ε ≤ |Real.sqrt M * (σ₁ M n * σ₂ M n) - Real.sqrt 3 * Δ / (2 * σ)|})
      Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε → Filter.Tendsto
      (fun M ↦ P M {n | ε ≤ |Real.sqrt M * hemisphereLatitude (σ₁ M n) (σ₂ M n) -
        Real.sqrt 3 * Δ / σ|}) Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε → Filter.Tendsto
      (fun M ↦ P M {n | ε ≤ |σ₁ M n * σ₂ M n|}) Filter.atTop (nhds 0)) := by
  intro P σ₁ σ₂
  obtain ⟨h_band, _, h_lat_drift, h_height_drift, _, h_height_zero⟩ :=
    hemisphere_equatorial_drift_and_band_concentration hΔ hσ v hv
  have hv_ne : ∀ {M : ℕ}, 2 ≤ M → v M ≠ 0 := fun {M} hM ↦
    norm_ne_zero_iff.mp ((hv M hM) ▸ hΔ.ne')
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨K, hK, hev⟩ := h_band hη
    refine ⟨K, hK, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with M hprob hM
    refine hprob.trans_eq (congrArg (P M) ?_)
    ext n
    simp only [Set.mem_ofPred_eq, triangleLatSin_eq_two_mul_singularValues (hv_ne hM) n]
    rfl
  · intro ε hε
    refine (h_height_drift hε).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    refine congrArg (P M) ?_
    ext n
    simp only [Set.mem_ofPred_eq, triangleHeight_eq_hemisphereHeight_singularValues (hv_ne hM) n,
      hemisphereHeight_def]
    rfl
  · intro ε hε
    refine (h_lat_drift hε).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    refine congrArg (P M) ?_
    ext n
    simp only [Set.mem_ofPred_eq, triangleLat_eq_hemisphereLatitude_singularValues (hv_ne hM) n]
    rfl
  · intro ε hε
    refine (h_height_zero hε).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    refine congrArg (P M) ?_
    ext n
    simp only [Set.mem_ofPred_eq, triangleHeight_eq_hemisphereHeight_singularValues (hv_ne hM) n,
      hemisphereHeight_def]
    rfl

end HemisphereAsymptotics

end Papers.arxiv_2608_01412
