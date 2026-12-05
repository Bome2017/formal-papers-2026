module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahar D Viniche, Sheng Liu, Nooshin Salari,
   "Let AEDs Move: Urban Mobility Enhanced Defibrillator Deployment", arXiv:2608.23810,
   https://arxiv.org/abs/2608.23810. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23810.HybridPolicy
public import Papers.arxiv_2608_23810.SpatialModel

/-!
# Spatial-Dispatch Bridge for Stationary, Mobile, and Hybrid AED Deployment

This module formalizes under standard Lean axioms the analytical bridge unifying the planar
spatial Poisson demand-alignment model with the fixed-budget hybrid stationary-mobile dispatch and
threshold-reliability framework on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Two-mechanism expected response-time factorization**:
  `expectedStationaryResponseTime`, `expectedStationaryResponseTime_eq_two_mul_div`,
  `expectedStationaryResponseTime_eq`, `expectedProportionalResponseTime`,
  `expectedProportionalResponseTime_eq_div`, `expectedProportionalResponseTime_eq`,
  `expectedProportionalResponseTime_div_expectedStationaryResponseTime`,
  `expectedProportionalResponseTime_le_speedRatio`,
  `expectedProportionalResponseTime_lt_speedRatio_iff`,
  `expectedProportionalResponseTime_le_half_expectedStationaryResponseTime`,
  `expectedProportionalResponseTime_lt_half_iff_of_eq_speed`,
  `expectedProportionalResponseTime_lt_half_of_nonuniform`.
- **Hybrid-ratio mobile allocation and threshold disk reliability**:
  `proportionalScale_mobileCapacity`, `proportionalIntensity_mobileCapacity`,
  `setIntegral_hybridIntensity_add`, `mobileOnly_hybridResponseTime_le_iff_closedBall`,
  `sampleReliability_mobileOnly_eq_closedBall_share`, `hybridMobileDiskReliability`,
  `hybridMobileDiskReliability_zero_ratio`, `hybridMobileDiskReliability_zero_time`,
  `hybridMobileDiskReliability_mono_ratio`, `hybridMobileDiskReliability_mono_time`,
  `hybridMobileDiskReliability_le_jensen`, `hybridMobileDiskReliability_lt_jensen_iff`.
- **Joint planar two-zone hybrid benchmark**:
  `twoZoneIntensity_hybrid_bridge_benchmark`.

## Source correspondence

- Two-way bystander retrieval vs. one-way vehicle dispatch combined with spatial demand alignment:
  `main.tex` (`arXiv:2608.23810`), Section 2 (lines 143–147),
  Subsection 2.1 (lines 158–210), and Subsection 3.1 (`\label{sec:policy-eval}`, line 284).
- Fixed-budget hybrid capacity allocation, mobile reach disk $r_m = v_m \tau$, ordered reliability
  windows, and Jensen upper bound: Subsection 2.1 (lines 215–227), Subsection 3.1 (line 284), and
  Subsection 3.4 (`\label{sec:cross-city}`, lines 551–555) of `arXiv:2608.23810`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2608_23810

/-! ### 1. Two-Mechanism Expected Response-Time Factorization -/

/-- Event-weighted expected two-way bystander retrieval time
$\int (2 R_1(x) / v_s)\,d\mu_g(x)$ under uniform stationary AED placement at walking speed `v_s`.
-/
def expectedStationaryResponseTime (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N v_s : ℝ) : ℝ :=
  ∫ _x, 2 * localNearestDist (uniformIntensity Ω N) / v_s ∂incidentMeasure Ω g

/-- Definitional equation for `expectedStationaryResponseTime`. -/
theorem expectedStationaryResponseTime_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N v_s : ℝ) :
    expectedStationaryResponseTime Ω g N v_s =
      ∫ _x, 2 * localNearestDist (uniformIntensity Ω N) / v_s ∂incidentMeasure Ω g := by rfl

/-- Integral factorization separating two-way stationary retrieval speed `v_s > 0` from the
event-weighted mean nearest distance `uniformMeanNearestDist Ω g N` for `0 < regionArea Ω`,
almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, and `0 < N`. -/
theorem expectedStationaryResponseTime_eq_two_mul_div {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N v_s : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) :
    expectedStationaryResponseTime Ω g N v_s = 2 * uniformMeanNearestDist Ω g N / v_s := by
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  rw [eq_div_iff hv_s.ne', mul_comm, expectedStationaryResponseTime_def,
    ← integral_const_mul_of_integrable
      (integrable_const (2 * localNearestDist (uniformIntensity Ω N) / v_s))]
  simp only [mul_div_cancel₀ _ hv_s.ne']
  rw [integral_const, probReal_univ, one_smul,
    uniformMeanNearestDist_eq_localNearestDist hA hg_nn hg_int hG hN, localNearestDist_def]

/-- Closed-form identity $\mathbb{E}[T_{\mathrm{stat}}] = \sqrt{|\Omega| / N} / v_s$ under uniform
stationary AED placement for `0 < regionArea Ω`, almost-everywhere nonnegative integrable `g` on
`Ω` with `0 < totalEventRate Ω g`, `0 < N`, and `0 < v_s`. -/
theorem expectedStationaryResponseTime_eq {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N v_s : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) :
    expectedStationaryResponseTime Ω g N v_s = Real.sqrt (regionArea Ω / N) / v_s := by
  rw [expectedStationaryResponseTime_eq_two_mul_div hA hg_nn hg_int hG hN hv_s,
    uniformMeanNearestDist_eq hA hg_nn hg_int hG hN]
  field_simp [hv_s.ne']

/-- Strict positivity of `expectedStationaryResponseTime Ω g N v_s` for `0 < regionArea Ω`,
almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, `0 < N`, and
`0 < v_s`. -/
theorem expectedStationaryResponseTime_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N v_s : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) :
    0 < expectedStationaryResponseTime Ω g N v_s := by
  rw [expectedStationaryResponseTime_eq_two_mul_div hA hg_nn hg_int hG hN hv_s]
  exact div_pos (mul_pos zero_lt_two (uniformMeanNearestDist_pos hA hg_nn hg_int hG hN)) hv_s

/-- Event-weighted expected one-way vehicle dispatch time $\int (R_2(x) / v_m)\,d\mu_g(x)$ under
event-proportional mobile AED placement at travel speed `v_m`. -/
def expectedProportionalResponseTime (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N v_m : ℝ) : ℝ :=
  ∫ x, localNearestDist (proportionalIntensity Ω g N x) / v_m ∂incidentMeasure Ω g

/-- Definitional equation for `expectedProportionalResponseTime`. -/
theorem expectedProportionalResponseTime_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N v_m : ℝ) :
    expectedProportionalResponseTime Ω g N v_m =
      ∫ x, localNearestDist (proportionalIntensity Ω g N x) / v_m ∂incidentMeasure Ω g := by rfl

private lemma integrable_localNearestDist_proportionalIntensity
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : volume Ω ≠ ∞) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N : ℝ} (hN : 0 < N) :
    Integrable (fun x ↦ localNearestDist (proportionalIntensity Ω g N x))
      (incidentMeasure Ω g) := by
  have hα : 0 < proportionalScale Ω g N := proportionalScale_pos hG hN
  have hsα : 0 < Real.sqrt (proportionalScale Ω g N) := Real.sqrt_pos.mpr hα
  rw [integrable_incidentMeasure_iff hg_nn hg_int hG]
  refine ((integrableOn_sqrt hΩ hg_int).const_mul
    ((1 / (2 * Real.sqrt (proportionalScale Ω g N))) * (1 / totalEventRate Ω g))).congr
    (hg_nn.mono fun x hx ↦ ?_)
  dsimp only
  change 0 ≤ g x at hx
  rcases hx.eq_or_lt with h0 | hpos
  · rw [proportionalIntensity_apply, ← h0, Real.sqrt_zero, mul_zero, zero_div, zero_mul]
  · have hsx : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hpos
    rw [proportionalIntensity_apply, localNearestDist_mul hα hpos, localNearestDist_def]
    have hsq : g x = Real.sqrt (g x) * Real.sqrt (g x) := (Real.mul_self_sqrt hpos.le).symm
    conv_rhs => lhs; lhs; rw [hsq]
    field_simp [hG.ne', hsα.ne', hsx.ne']

/-- Integral factorization separating one-way mobile travel speed `v_m > 0` from the
event-weighted mean nearest distance `proportionalMeanNearestDist Ω g N` on finite-measure `Ω`
for almost-everywhere nonnegative integrable `g` with `0 < totalEventRate Ω g` and `0 < N`. -/
theorem expectedProportionalResponseTime_eq_div {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : volume Ω ≠ ∞)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N v_m : ℝ} (hN : 0 < N) (hv_m : 0 < v_m) :
    expectedProportionalResponseTime Ω g N v_m = proportionalMeanNearestDist Ω g N / v_m := by
  have hint :=
    (integrable_localNearestDist_proportionalIntensity hΩ hg_nn hg_int hG hN).div_const v_m
  rw [eq_div_iff hv_m.ne', mul_comm, expectedProportionalResponseTime_def,
    ← integral_const_mul_of_integrable hint, proportionalMeanNearestDist_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_div_cancel₀ _ hv_m.ne')

/-- Closed-form identity
$\mathbb{E}[T_{\mathrm{mob}}] = \left(\int_\Omega \sqrt{g(x)}\,dx\right) / (2 v_m \sqrt{G N})$
under event-proportional mobile AED placement on finite-measure `Ω` for almost-everywhere
nonnegative integrable `g` with `0 < totalEventRate Ω g`, `0 < N`, and `0 < v_m`. -/
theorem expectedProportionalResponseTime_eq {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : volume Ω ≠ ∞)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N v_m : ℝ} (hN : 0 < N) (hv_m : 0 < v_m) :
    expectedProportionalResponseTime Ω g N v_m =
      (∫ x in Ω, Real.sqrt (g x)) / (2 * v_m * Real.sqrt (totalEventRate Ω g * N)) := by
  have hsGN : 0 < Real.sqrt (totalEventRate Ω g * N) := Real.sqrt_pos.mpr (mul_pos hG hN)
  rw [expectedProportionalResponseTime_eq_div hΩ hg_nn hg_int hG hN hv_m,
    proportionalMeanNearestDist_eq hΩ hg_nn hg_int hG hN]
  field_simp [hv_m.ne', hsGN.ne']

/-- Strict positivity of `expectedProportionalResponseTime Ω g N v_m` on finite-measure `Ω` for
almost-everywhere nonnegative integrable `g` with `0 < totalEventRate Ω g`, `0 < N`, and
`0 < v_m`. -/
theorem expectedProportionalResponseTime_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : volume Ω ≠ ∞)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N v_m : ℝ} (hN : 0 < N) (hv_m : 0 < v_m) :
    0 < expectedProportionalResponseTime Ω g N v_m := by
  rw [expectedProportionalResponseTime_eq_div hΩ hg_nn hg_int hG hN hv_m]
  exact div_pos (proportionalMeanNearestDist_pos hΩ hg_nn hg_int hG hN) hv_m

/-- **Exact two-mechanism response-time ratio identity.** For `0 < regionArea Ω`,
almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, `0 < N`,
`0 < v_s`, and `0 < v_m`, the ratio of expected event-proportional mobile response time to
expected uniform stationary response time factors into `(v_s / (2 * v_m))` times
`spatialConcentrationFactor Ω g`, independent of total AED supply `N`. -/
theorem expectedProportionalResponseTime_div_expectedStationaryResponseTime
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N v_s v_m : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    expectedProportionalResponseTime Ω g N v_m /
        expectedStationaryResponseTime Ω g N v_s =
      (v_s / (2 * v_m)) * spatialConcentrationFactor Ω g := by
  have hu := uniformMeanNearestDist_pos hA hg_nn hg_int hG hN
  rw [expectedProportionalResponseTime_eq_div (volume_ne_top_of_regionArea_pos hA)
      hg_nn hg_int hG hN hv_m,
    expectedStationaryResponseTime_eq_two_mul_div hA hg_nn hg_int hG hN hv_s,
    ← proportionalMeanNearestDist_div_uniformMeanNearestDist hA hg_nn hg_int hG hN]
  field_simp [hu.ne', hv_s.ne', hv_m.ne']

/-- General speed-ratio upper bound: for `0 < regionArea Ω`, almost-everywhere nonnegative
integrable `g` on `Ω` with `0 < totalEventRate Ω g`, `0 < N`, `0 < v_s`, and `0 < v_m`, expected
proportional mobile response time is at most `(v_s / (2 * v_m))` times expected uniform stationary
response time. -/
theorem expectedProportionalResponseTime_le_speedRatio
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N v_s v_m : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    expectedProportionalResponseTime Ω g N v_m ≤
      (v_s / (2 * v_m)) * expectedStationaryResponseTime Ω g N v_s := by
  have hstat := expectedStationaryResponseTime_pos hA hg_nn hg_int hG hN hv_s
  rw [← div_le_iff₀ hstat,
    expectedProportionalResponseTime_div_expectedStationaryResponseTime
      hA hg_nn hg_int hG hN hv_s hv_m]
  have hspeed : 0 ≤ v_s / (2 * v_m) := by positivity
  exact mul_le_of_le_one_right hspeed (spatialConcentrationFactor_le_one hA hg_nn hg_int hG)

/-- For `0 < regionArea Ω`, almost-everywhere nonnegative integrable `g` on `Ω` with
`0 < totalEventRate Ω g`, `0 < N`, `0 < v_s`, and `0 < v_m`, strict improvement beyond the
kinematic speed factor `v_s / (2 * v_m)` holds if and only if the spatial event intensity `g` is
not almost everywhere constant on `Ω`. -/
theorem expectedProportionalResponseTime_lt_speedRatio_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N v_s v_m : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    expectedProportionalResponseTime Ω g N v_m <
        (v_s / (2 * v_m)) * expectedStationaryResponseTime Ω g N v_s ↔
      ¬ (g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω) := by
  have hstat := expectedStationaryResponseTime_pos hA hg_nn hg_int hG hN hv_s
  have hspeed : 0 < v_s / (2 * v_m) := by positivity
  rw [← div_lt_iff₀ hstat,
    expectedProportionalResponseTime_div_expectedStationaryResponseTime
      hA hg_nn hg_int hG hN hv_s hv_m,
    mul_lt_iff_lt_one_right hspeed, lt_iff_le_and_ne,
    and_iff_right (spatialConcentrationFactor_le_one hA hg_nn hg_int hG), ne_eq,
    spatialConcentrationFactor_eq_one_iff hA hg_nn hg_int hG]

/-- For `0 < regionArea Ω`, almost-everywhere nonnegative integrable `g` on `Ω` with
`0 < totalEventRate Ω g`, `0 < N`, `0 < v_s`, and `v_s ≤ v_m`, expected proportional mobile
response time is at most half of expected uniform stationary response time. -/
theorem expectedProportionalResponseTime_le_half_expectedStationaryResponseTime
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N v_s v_m : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) (hspeed : v_s ≤ v_m) :
    expectedProportionalResponseTime Ω g N v_m ≤
      (1 / 2) * expectedStationaryResponseTime Ω g N v_s := by
  have hv_m : 0 < v_m := hv_s.trans_le hspeed
  have hstat := expectedStationaryResponseTime_pos hA hg_nn hg_int hG hN hv_s
  have hratio : v_s / (2 * v_m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  exact (expectedProportionalResponseTime_le_speedRatio hA hg_nn hg_int hG hN hv_s hv_m).trans
    (mul_le_mul_of_nonneg_right hratio hstat.le)

/-- For `0 < regionArea Ω`, almost-everywhere nonnegative integrable `g` on `Ω` with
`0 < totalEventRate Ω g`, `0 < N`, and equal travel speeds `v_m = v_s = v > 0`, expected
proportional mobile response time is strictly less than half of expected uniform stationary
response time iff `g` is not almost everywhere constant on `Ω`. -/
theorem expectedProportionalResponseTime_lt_half_iff_of_eq_speed
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N v : ℝ} (hN : 0 < N) (hv : 0 < v) :
    expectedProportionalResponseTime Ω g N v <
        (1 / 2) * expectedStationaryResponseTime Ω g N v ↔
      ¬ (g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω) := by
  have hhalf : v / (2 * v) = 1 / 2 := by field_simp [hv.ne']
  simpa [hhalf] using
    expectedProportionalResponseTime_lt_speedRatio_iff hA hg_nn hg_int hG hN hv hv

/-- For `0 < regionArea Ω`, almost-everywhere nonnegative integrable `g` on `Ω` with
`0 < totalEventRate Ω g`, `0 < N`, `0 < v_s`, and `v_s ≤ v_m`, when `g` is not almost everywhere
constant on `Ω`, expected proportional mobile response time is strictly less than half of expected
uniform stationary response time. -/
theorem expectedProportionalResponseTime_lt_half_of_nonuniform
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N v_s v_m : ℝ} (hN : 0 < N) (hv_s : 0 < v_s) (hspeed : v_s ≤ v_m)
    (hnonunif : ¬ (g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω)) :
    expectedProportionalResponseTime Ω g N v_m <
      (1 / 2) * expectedStationaryResponseTime Ω g N v_s := by
  have hv_m : 0 < v_m := hv_s.trans_le hspeed
  have hstat := expectedStationaryResponseTime_pos hA hg_nn hg_int hG hN hv_s
  have hratio : v_s / (2 * v_m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  exact ((expectedProportionalResponseTime_lt_speedRatio_iff hA hg_nn hg_int hG hN hv_s hv_m).mpr
    hnonunif).trans_le (mul_le_mul_of_nonneg_right hratio hstat.le)

/-! ### 2. Hybrid-Ratio Mobile Allocation and Threshold Disk Reliability -/

/-- When `totalEventRate Ω g ≠ 0`, allocating `mobileCapacity N ρ = ρ * N` to the
event-proportional mobile fleet scales `proportionalScale` linearly by the hybrid ratio `ρ`. -/
theorem proportionalScale_mobileCapacity {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : totalEventRate Ω g ≠ 0) (N ρ : ℝ) :
    proportionalScale Ω g (mobileCapacity N ρ) = ρ * proportionalScale Ω g N := by
  rw [proportionalScale_def, proportionalScale_def, mobileCapacity_def, div_eq_iff hG,
    mul_assoc, div_mul_cancel₀ _ hG]

/-- When `totalEventRate Ω g ≠ 0`, event-proportional mobile density at hybrid ratio `ρ` equals
`ρ` times the full-fleet proportional density. -/
theorem proportionalIntensity_mobileCapacity {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : totalEventRate Ω g ≠ 0) (N ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    proportionalIntensity Ω g (mobileCapacity N ρ) x = ρ * proportionalIntensity Ω g N x := by
  rw [proportionalIntensity_apply, proportionalIntensity_apply,
    proportionalScale_mobileCapacity hG, mul_assoc]

/-- Spatial fixed-budget conservation: for `0 < regionArea Ω` and `totalEventRate Ω g ≠ 0`, the
integrals over `Ω` of the uniform stationary density at capacity `stationaryCapacity N ρ` and the
event-proportional mobile density at capacity `mobileCapacity N ρ` sum to `N`. -/
theorem setIntegral_hybridIntensity_add {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : 0 < regionArea Ω) (hG : totalEventRate Ω g ≠ 0)
    (N ρ : ℝ) :
    (∫ _x in Ω, uniformIntensity Ω (stationaryCapacity N ρ)) +
        (∫ x in Ω, proportionalIntensity Ω g (mobileCapacity N ρ) x) = N := by
  rw [setIntegral_uniformIntensity hA, setIntegral_proportionalIntensity hG,
    stationaryCapacity_add_mobileCapacity]

/-- Closed-disk reachability for a mobile-only policy on `EuclideanSpace ℝ (Fin 2)`: for closed
nonempty `M` and `0 < v_m`, `hybridResponseTime ∅ M v_s v_m x ≤ τ` iff `M` intersects the closed
disk `Metric.closedBall x (v_m * τ)` of mobile reach radius `r_m = v_m * τ`. -/
theorem mobileOnly_hybridResponseTime_le_iff_closedBall
    {M : Set (EuclideanSpace ℝ (Fin 2))} (v_s : ℝ) {v_m τ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hM : M.Nonempty) (hMc : IsClosed M) (hv_m : 0 < v_m) :
    hybridResponseTime ∅ M v_s v_m x ≤ τ ↔
      (M ∩ Metric.closedBall x (v_m * τ)).Nonempty := by
  rw [hybridResponseTime_empty_left v_s hM hv_m x, mobileResponseTime_def,
    div_le_iff₀ hv_m, mul_comm τ v_m]
  constructor
  · intro hle
    rcases Metric.exists_mem_closure_infDist_eq_dist hM x with ⟨y, hy, hdist⟩
    rw [hMc.closure_eq] at hy
    exact ⟨y, hy, by rw [Metric.mem_closedBall, dist_comm, ← hdist]; exact hle⟩
  · rintro ⟨y, hyM, hyB⟩
    rw [Metric.mem_closedBall, dist_comm] at hyB
    exact (Metric.infDist_le_dist_of_mem hyM).trans hyB

/-- Under a pure mobile deployment `(∅, M)` on `EuclideanSpace ℝ (Fin 2)` with nonempty incident
set `E`, closed nonempty `M`, and `0 < v_m`, `sampleReliability` within threshold `τ` equals the
empirical fraction of incidents whose closed disk of radius `v_m * τ` meets `M`. -/
theorem sampleReliability_mobileOnly_eq_closedBall_share {ι : Type*} {E : Finset ι}
    (hE : E.Nonempty) (loc : ι → EuclideanSpace ℝ (Fin 2))
    {M : Set (EuclideanSpace ℝ (Fin 2))} (v_s : ℝ) {v_m τ : ℝ}
    (hM : M.Nonempty) (hMc : IsClosed M) (hv_m : 0 < v_m) :
    sampleReliability E loc ∅ M v_s v_m τ =
      ((@Finset.filter ι (fun i ↦ (M ∩ Metric.closedBall (loc i) (v_m * τ)).Nonempty)
        (fun i ↦ Classical.propDecidable
          ((M ∩ Metric.closedBall (loc i) (v_m * τ)).Nonempty)) E).card : ℝ) / E.card := by
  have hcard : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_ne_zero
  rw [sampleReliability_def, div_eq_iff hcard, div_mul_cancel₀ _ hcard, Nat.cast_inj]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter,
    mobileOnly_hybridResponseTime_le_iff_closedBall v_s hM hMc hv_m]

/-- Event-weighted planar Poisson mobile disk reliability within target response window `τ` under
fixed AED supply `N`, hybrid ratio `ρ`, and mobile speed `v_m` (reach radius `r_m = v_m * τ`). -/
def hybridMobileDiskReliability (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N ρ v_m τ : ℝ) : ℝ :=
  mobileDiskReliability Ω g (proportionalScale Ω g (mobileCapacity N ρ)) (v_m * τ)

/-- Definitional equation for `hybridMobileDiskReliability`. -/
theorem hybridMobileDiskReliability_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N ρ v_m τ : ℝ) :
    hybridMobileDiskReliability Ω g N ρ v_m τ =
      mobileDiskReliability Ω g (proportionalScale Ω g (mobileCapacity N ρ)) (v_m * τ) := by rfl

/-- For almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, at zero
hybrid ratio `ρ = 0`, `hybridMobileDiskReliability` vanishes. -/
@[simp, grind =]
theorem hybridMobileDiskReliability_zero_ratio {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) (N v_m τ : ℝ) :
    hybridMobileDiskReliability Ω g N 0 v_m τ = 0 := by
  rw [hybridMobileDiskReliability_def, mobileCapacity_zero_right, proportionalScale_def,
    zero_div, mobileDiskReliability_zero_scale hg_nn hg_int hG]

/-- For almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, at zero
target response window `τ = 0`, `hybridMobileDiskReliability` vanishes. -/
@[simp, grind =]
theorem hybridMobileDiskReliability_zero_time {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) (N ρ v_m : ℝ) :
    hybridMobileDiskReliability Ω g N ρ v_m 0 = 0 := by
  rw [hybridMobileDiskReliability_def, mul_zero,
    mobileDiskReliability_zero_radius hg_nn hg_int hG]

/-- For almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, `0 ≤ N`,
and `0 ≤ ρ`, `hybridMobileDiskReliability` lies in `[0, 1]`. -/
theorem hybridMobileDiskReliability_mem_Icc {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 ≤ ρ) (v_m τ : ℝ) :
    hybridMobileDiskReliability Ω g N ρ v_m τ ∈ Icc 0 1 := by
  rw [hybridMobileDiskReliability_def]
  have hscale : 0 ≤ proportionalScale Ω g (mobileCapacity N ρ) := by
    rw [proportionalScale_def]
    exact div_nonneg (mobileCapacity_nonneg hN hρ) hG.le
  exact ⟨mobileDiskReliability_nonneg hg_nn hg_int hG hscale (v_m * τ),
    mobileDiskReliability_le_one hg_nn hg_int hG hscale (v_m * τ)⟩

/-- Monotonicity of `hybridMobileDiskReliability` in the hybrid ratio `0 ≤ ρ₁ ≤ ρ₂` for
almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g` and `0 ≤ N`. -/
theorem hybridMobileDiskReliability_mono_ratio {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N ρ₁ ρ₂ : ℝ} (hN : 0 ≤ N) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (v_m τ : ℝ) :
    hybridMobileDiskReliability Ω g N ρ₁ v_m τ ≤
      hybridMobileDiskReliability Ω g N ρ₂ v_m τ := by
  rw [hybridMobileDiskReliability_def, hybridMobileDiskReliability_def]
  have hscale_nn : 0 ≤ proportionalScale Ω g (mobileCapacity N ρ₁) := by
    rw [proportionalScale_def]
    exact div_nonneg (mobileCapacity_nonneg hN hρ₁) hG.le
  have hscale_le : proportionalScale Ω g (mobileCapacity N ρ₁) ≤
      proportionalScale Ω g (mobileCapacity N ρ₂) := by
    rw [proportionalScale_def, proportionalScale_def]
    exact div_le_div_of_nonneg_right (monotone_mobileCapacity hN hρ) hG.le
  exact mobileDiskReliability_mono_scale hg_nn hg_int hG hscale_nn hscale_le (v_m * τ)

/-- Monotonicity of `hybridMobileDiskReliability` in the target response window `0 ≤ τ₁ ≤ τ₂` for
almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, `0 ≤ N`,
`0 ≤ ρ`, and `0 ≤ v_m`. -/
theorem hybridMobileDiskReliability_mono_time {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {N ρ v_m τ₁ τ₂ : ℝ} (hN : 0 ≤ N) (hρ : 0 ≤ ρ) (hv_m : 0 ≤ v_m)
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    hybridMobileDiskReliability Ω g N ρ v_m τ₁ ≤
      hybridMobileDiskReliability Ω g N ρ v_m τ₂ := by
  rw [hybridMobileDiskReliability_def, hybridMobileDiskReliability_def]
  have hscale_nn : 0 ≤ proportionalScale Ω g (mobileCapacity N ρ) := by
    rw [proportionalScale_def]
    exact div_nonneg (mobileCapacity_nonneg hN hρ) hG.le
  exact mobileDiskReliability_mono_radius hg_nn hg_int hG hscale_nn
    (mul_nonneg hv_m hτ₁) (mul_le_mul_of_nonneg_left hτ hv_m)

/-- **Closed-form Jensen upper bound on hybrid mobile disk reliability**: for almost-everywhere
nonnegative integrable and square-integrable `g` on `Ω` with `0 < totalEventRate Ω g`, `0 ≤ N`,
and `0 ≤ ρ`,
$R_{\mathrm{hyb\text{-}mob}} \le 1 - \exp(-\pi (v_m \tau)^2 \rho \alpha \overline{g}_*)$. -/
theorem hybridMobileDiskReliability_le_jensen {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {N ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 ≤ ρ) (v_m τ : ℝ) :
    hybridMobileDiskReliability Ω g N ρ v_m τ ≤
      1 - Real.exp (-Real.pi * (v_m * τ) ^ 2 * ρ * proportionalScale Ω g N *
        sizeBiasedMeanIntensity Ω g) := by
  rw [hybridMobileDiskReliability_def]
  have hscale_nn : 0 ≤ proportionalScale Ω g (mobileCapacity N ρ) := by
    rw [proportionalScale_def]
    exact div_nonneg (mobileCapacity_nonneg hN hρ) hG.le
  refine (mobileDiskReliability_le_jensen hg_nn hg_int hg_sq hG hscale_nn (v_m * τ)).trans_eq ?_
  rw [proportionalScale_mobileCapacity hG.ne']
  congr 2; ring

/-- For almost-everywhere nonnegative integrable and square-integrable `g` on `Ω` with
`0 < totalEventRate Ω g`, `0 < N`, `0 < ρ`, `0 < v_m`, and `0 < τ`, the Jensen upper bound on
`hybridMobileDiskReliability` is strict iff `g` is not almost surely constant under
`incidentMeasure Ω g`. -/
theorem hybridMobileDiskReliability_lt_jensen_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {N ρ v_m τ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hv_m : 0 < v_m) (hτ : 0 < τ) :
    hybridMobileDiskReliability Ω g N ρ v_m τ <
        1 - Real.exp (-Real.pi * (v_m * τ) ^ 2 * ρ * proportionalScale Ω g N *
          sizeBiasedMeanIntensity Ω g) ↔
      ¬ (g =ᵐ[incidentMeasure Ω g] fun _ ↦ sizeBiasedMeanIntensity Ω g) := by
  have hscale_pos : 0 < proportionalScale Ω g (mobileCapacity N ρ) :=
    proportionalScale_pos hG (mobileCapacity_pos hN hρ)
  have hexp_eq :
      -Real.pi * (v_m * τ) ^ 2 * proportionalScale Ω g (mobileCapacity N ρ) *
          sizeBiasedMeanIntensity Ω g =
        -Real.pi * (v_m * τ) ^ 2 * ρ * proportionalScale Ω g N *
          sizeBiasedMeanIntensity Ω g := by
    rw [proportionalScale_mobileCapacity hG.ne']; ring
  rw [hybridMobileDiskReliability_def, ← hexp_eq]
  exact mobileDiskReliability_lt_jensen_iff hg_nn hg_int hg_sq hG hscale_pos (mul_pos hv_m hτ)

/-! ### 3. Joint Planar Benchmark on $[0, 1]^2$ -/

/-- **Joint spatial-dispatch benchmark on `EuclideanSpace.unitCube 2` (`N = 2`, `ρ = 1 / 2`,
`v_s = 1`, `v_m = 2`, `τ = 3`).** Under `twoZoneIntensity`, the expected response-time ratio
evaluates to `(1 / 4) * (3 / √10) < 1 / 4`, hybrid stationary and mobile spatial densities
integrate to `N = 2`, ordered `3`-, `5`-, and `10`-minute reliability bounds hold, and the Jensen
reliability bound is strict simultaneously. -/
theorem twoZoneIntensity_hybrid_bridge_benchmark :
    let Ω := EuclideanSpace.unitCube 2
    expectedProportionalResponseTime Ω twoZoneIntensity 2 2 /
        expectedStationaryResponseTime Ω twoZoneIntensity 2 1 =
      (1 / 4) * (3 / Real.sqrt 10) ∧
    expectedProportionalResponseTime Ω twoZoneIntensity 2 2 /
        expectedStationaryResponseTime Ω twoZoneIntensity 2 1 < 1 / 4 ∧
    (∫ _x in Ω, uniformIntensity Ω (stationaryCapacity 2 (1 / 2))) +
        (∫ x in Ω, proportionalIntensity Ω twoZoneIntensity (mobileCapacity 2 (1 / 2)) x) = 2 ∧
    hybridMobileDiskReliability Ω twoZoneIntensity 2 (1 / 2) 2 3 ≤
        hybridMobileDiskReliability Ω twoZoneIntensity 2 (1 / 2) 2 5 ∧
    hybridMobileDiskReliability Ω twoZoneIntensity 2 (1 / 2) 2 5 ≤
        hybridMobileDiskReliability Ω twoZoneIntensity 2 (1 / 2) 2 10 ∧
    hybridMobileDiskReliability Ω twoZoneIntensity 2 (1 / 2) 2 3 <
      1 - Real.exp (-Real.pi * (2 * 3) ^ 2 * (1 / 2) *
        proportionalScale Ω twoZoneIntensity 2 *
          sizeBiasedMeanIntensity Ω twoZoneIntensity) := by
  dsimp only
  let Ω := EuclideanSpace.unitCube 2
  rcases twoZoneIntensity_benchmark with
    ⟨_, hA, hpos, hg_int, _, hG_eq, hscf_eq, hscf_lt, _, _, hstrict⟩
  have hg_nn : 0 ≤ᵐ[volume.restrict Ω] twoZoneIntensity :=
    Filter.Eventually.of_forall fun x ↦ (hpos x).le
  have hG : 0 < totalEventRate Ω twoZoneIntensity := by rw [hG_eq]; norm_num
  have hratio : expectedProportionalResponseTime Ω twoZoneIntensity 2 2 /
      expectedStationaryResponseTime Ω twoZoneIntensity 2 1 =
        (1 / 4) * (3 / Real.sqrt 10) := by
    rw [expectedProportionalResponseTime_div_expectedStationaryResponseTime
      hA hg_nn hg_int hG zero_lt_two zero_lt_one zero_lt_two, hscf_eq]
    norm_num
  refine ⟨hratio, ?_, setIntegral_hybridIntensity_add hA hG.ne' 2 (1 / 2),
    hybridMobileDiskReliability_mono_time hg_nn hg_int hG (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    hybridMobileDiskReliability_mono_time hg_nn hg_int hG (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · rw [hratio]; linarith
  · have hm_pos : 0 < mobileCapacity 2 (1 / 2) :=
      mobileCapacity_pos zero_lt_two (by norm_num)
    have hj := (hstrict hm_pos (by norm_num : (0 : ℝ) < 2 * 3)).2
    rw [hybridMobileDiskReliability_def]
    refine hj.trans_eq ?_
    rw [proportionalScale_mobileCapacity hG.ne']
    congr 2; ring

end Papers.arxiv_2608_23810
