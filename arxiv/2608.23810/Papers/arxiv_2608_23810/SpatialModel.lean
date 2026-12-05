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

public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spatial Poisson Analytical Benchmarks for Stationary vs. Mobile AED Deployment

This module formalizes under standard Lean axioms the planar spatial Poisson theory comparing
uniform stationary automated external defibrillator (AED) deployment against event-proportional
mobile AED deployment on a planar service region $\Omega \subset \mathbb{R}^2$.

## Main declarations

- **Planar spatial Poisson foundation**: `localNearestDist`, `volume_closedBall_plane`,
  `volumeReal_closedBall_plane`, `sphericalContact_planar_poisson`,
  `measureReal_disk_available_planar_poisson`, `measureReal_void_closedBall_planar_poisson`,
  `integral_void_closedBall_planar_poisson`.
- **Service region and incident location law**: `regionArea`, `totalEventRate`, `incidentMeasure`,
  `isProbabilityMeasure_incidentMeasure`, `integral_incidentMeasure`, `ae_pos_of_incidentMeasure`.
- **Uniform vs. event-proportional nearest-AED distance**: `uniformIntensity`,
  `uniformMeanNearestDist`, `uniformMeanNearestDist_eq_localNearestDist`,
  `uniformMeanNearestDist_eq`, `proportionalScale`, `proportionalIntensity`,
  `proportionalMeanNearestDist`, `integrableOn_sqrt`, `proportionalMeanNearestDist_eq_scale`,
  `proportionalMeanNearestDist_eq`.
- **Comparison ratio, Cauchy–Schwarz deficit, and nonuniform strict gain**:
  `spatialConcentrationFactor`, `sqrt_area_mul_rate_sub_integral_sqrt`, `setIntegral_sqrt_le`,
  `proportionalMeanNearestDist_div_uniformMeanNearestDist`,
  `proportionalMeanNearestDist_le_uniformMeanNearestDist`,
  `proportionalMeanNearestDist_eq_uniformMeanNearestDist_iff`,
  `proportionalMeanNearestDist_lt_uniformMeanNearestDist_iff`.
- **Spatial Poisson disk reliability and Jensen's inequality**: `mobileDiskReliability`,
  `sizeBiasedMeanIntensity`, `integral_incidentMeasure_self`, `mobileDiskReliability_le_jensen`,
  `mobileDiskReliability_lt_jensen_iff`, `sizeBiasedMeanIntensity_sub_mean`,
  `mean_le_sizeBiasedMeanIntensity`, `tendsto_jensenUpperBound_atTop`,
  `tendsto_mobileDiskReliability_atTop`.
- **Concrete two-zone planar benchmark on $[0, 1]^2$**: `twoZoneIntensity`,
  `twoZoneIntensity_benchmark`.

## Source correspondence

- `main.tex` (`arXiv:2608.23810`), Subsection 2.1
  ("Why AED-on-Wheels May Help?", lines 149–227).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_23810

/-! ### 1. Planar spatial Poisson foundation -/

/-- Local expected distance $1 / (2\sqrt{\lambda})$ from a reference point in $\mathbb{R}^2$ to the
nearest point of a homogeneous planar Poisson process of intensity $\lambda$. For $\lambda \le 0$,
`Real.sqrt` and division default to `0`; positive-distance theorems assume `0 < lam`. -/
def localNearestDist (lam : ℝ) : ℝ :=
  1 / (2 * Real.sqrt lam)

/-- Definitional equation for `localNearestDist`. -/
theorem localNearestDist_def (lam : ℝ) :
    localNearestDist lam = 1 / (2 * Real.sqrt lam) := by rfl

/-- At zero intensity, `localNearestDist` evaluates to `0`. -/
@[simp, grind =]
theorem localNearestDist_zero : localNearestDist 0 = 0 := by simp [localNearestDist_def]

/-- For nonpositive `lam ≤ 0`, `localNearestDist lam` vanishes. -/
theorem localNearestDist_of_nonpos {lam : ℝ} (h : lam ≤ 0) : localNearestDist lam = 0 := by
  rw [localNearestDist_def, Real.sqrt_eq_zero_of_nonpos h, mul_zero, div_zero]

/-- `localNearestDist` is nonnegative for all real inputs. -/
theorem localNearestDist_nonneg (lam : ℝ) : 0 ≤ localNearestDist lam := by
  rw [localNearestDist_def]; positivity

/-- For strictly positive intensity `0 < lam`, `localNearestDist lam` is strictly positive. -/
theorem localNearestDist_pos {lam : ℝ} (h : 0 < lam) : 0 < localNearestDist lam := by
  rw [localNearestDist_def]
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr h
  positivity

/-- Higher positive spatial intensity strictly reduces `localNearestDist`. -/
theorem localNearestDist_strictAntiOn : StrictAntiOn localNearestDist (Ioi (0 : ℝ)) := by
  intro a ha b _ hab
  rw [localNearestDist_def, localNearestDist_def]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha.le hab) two_pos)

/-- `localNearestDist` is antitone on `(0, ∞)`. -/
theorem localNearestDist_antiOn : AntitoneOn localNearestDist (Ioi (0 : ℝ)) :=
  localNearestDist_strictAntiOn.antitoneOn

/-- Multiplicative scaling identity `localNearestDist (a * b) = (1 / √a) * localNearestDist b` for
`0 < a` and `0 < b`. -/
theorem localNearestDist_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    localNearestDist (a * b) = (1 / Real.sqrt a) * localNearestDist b := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [localNearestDist_def, localNearestDist_def, Real.sqrt_mul ha.le b]
  field_simp [hsa.ne', hsb.ne']

/-- Ratio identity `localNearestDist (a / b) = (1 / 2) * √(b / a)` for `0 < a` and `0 < b`. -/
theorem localNearestDist_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    localNearestDist (a / b) = (1 / 2) * Real.sqrt (b / a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [localNearestDist_def, Real.sqrt_div ha.le, Real.sqrt_div hb.le]
  field_simp [hsa.ne', hsb.ne']

/-- Planar Lebesgue measure of a closed disk of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_closedBall_plane (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.closedBall x r) =
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_two x r, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm]

/-- Real-valued Lebesgue area `π * r ^ 2` of a closed disk of radius `r ≥ 0` in $\mathbb{R}^2$. -/
theorem volumeReal_closedBall_plane (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.closedBall x r) =
      Real.pi * r ^ 2 := by
  rw [measureReal_def, volume_closedBall_plane x hr, ENNReal.toReal_ofReal (by positivity)]

section PlanarPoisson

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {Φ : Ω₀ → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}

/-- **Planar Poisson spherical contact law (`ℝ≥0∞` form).** For a homogeneous Poisson random
measure `Φ` on `EuclideanSpace ℝ (Fin 2)` with intensity `rate • volume` and `r ≥ 0`,
`P.sphericalContact Φ x r = ENNReal.ofReal (1 - exp(-π * r ^ 2 * rate))`. -/
theorem sphericalContact_planar_poisson
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    P.sphericalContact Φ x r =
      ENNReal.ofReal (1 - Real.exp (-Real.pi * r ^ 2 * (rate : ℝ))) := by
  let := hΦ.isProbabilityMeasure
  have hfin : P.sphericalContact Φ x r ≠ ∞ :=
    ((P.sphericalContact_le_one Φ x r).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin, hΦ.toReal_sphericalContact_smul_volume x hr,
    volumeReal_closedBall_plane 0 zero_le_one]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hdim]
  have hexp : -(rate : ℝ) * (Real.pi * 1 ^ 2) * r ^ 2 = -Real.pi * r ^ 2 * (rate : ℝ) := by ring
  rw [hexp]

/-- **Planar Poisson disk availability law.** For a homogeneous planar Poisson random measure `Φ`
with intensity `rate • volume` and `r ≥ 0`, the real probability that at least one point of `Φ`
lies in `Metric.closedBall x r` equals `1 - exp(-π * r ^ 2 * rate)`. -/
theorem measureReal_disk_available_planar_poisson
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | Φ ω (Metric.closedBall x r) ≠ 0} =
      1 - Real.exp (-Real.pi * r ^ 2 * (rate : ℝ)) := by
  rw [measureReal_def, ← Measure.sphericalContact_def, hΦ.toReal_sphericalContact_smul_volume x hr,
    volumeReal_closedBall_plane 0 zero_le_one]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hdim]
  congr 2; ring

/-- **Planar Poisson closed-disk void probability (`ℝ≥0∞` form).** -/
theorem voidProb_closedBall_planar_poisson
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    P.voidProb Φ (Metric.closedBall x r) =
      ENNReal.ofReal (Real.exp (-Real.pi * (rate : ℝ) * r ^ 2)) := by
  rw [hΦ.voidProb_eq measurableSet_closedBall, smul_apply, smul_eq_mul,
    volume_closedBall_plane x hr]
  let a : ℝ≥0 := Real.toNNReal (Real.pi * r ^ 2)
  have hprod : (rate : ℝ≥0∞) * ENNReal.ofReal (Real.pi * r ^ 2) = ((rate * a : ℝ≥0) : ℝ≥0∞) := by
    change (rate : ℝ≥0∞) * (a : ℝ≥0∞) = _; rw [ENNReal.coe_mul]
  rw [hprod, ENNReal.expNeg_coe, ENNReal.ofReal]
  congr 3
  change -((rate : ℝ) * (Real.toNNReal (Real.pi * r ^ 2) : ℝ)) = _
  rw [Real.coe_toNNReal _ (by positivity)]; ring

/-- **Planar Poisson closed-disk void tail.** For `r ≥ 0`, the real probability that no point of
`Φ` falls inside `Metric.closedBall x r` equals `exp(-π * rate * r ^ 2)`. -/
theorem measureReal_void_closedBall_planar_poisson
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | Φ ω (Metric.closedBall x r) = 0} =
      Real.exp (-Real.pi * (rate : ℝ) * r ^ 2) := by
  rw [measureReal_def, ← Measure.voidProb_def, voidProb_closedBall_planar_poisson hΦ x hr,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Planar Poisson expected nearest-neighbor distance.** Integrating the closed-disk void tail
over `r ∈ (0, ∞)` for `0 < rate` recovers `localNearestDist rate = 1 / (2 √rate)`. -/
theorem integral_void_closedBall_planar_poisson
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) (hrate : 0 < rate) :
    (∫ r in Ioi (0 : ℝ), P.real {ω | Φ ω (Metric.closedBall x r) = 0}) =
      localNearestDist (rate : ℝ) := by
  have hcongr : EqOn (fun r ↦ P.real {ω | Φ ω (Metric.closedBall x r) = 0})
      (fun r ↦ Real.exp (-(Real.pi * (rate : ℝ)) * r ^ 2)) (Ioi (0 : ℝ)) := fun r hr ↦ by
    dsimp only
    rw [measureReal_void_closedBall_planar_poisson hΦ x (le_of_lt hr)]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_gaussian_Ioi (Real.pi * (rate : ℝ)),
    localNearestDist_def]
  have hr_pos : (0 : ℝ) < (rate : ℝ) := hrate
  have hdiv : Real.pi / (Real.pi * (rate : ℝ)) = 1 / (rate : ℝ) := by
    field_simp [Real.pi_ne_zero, hr_pos.ne']
  rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring

end PlanarPoisson

/-! ### 2. Service region, event intensity, and size-biased incident law -/

/-- Planar Lebesgue area $|\Omega|$ of a service region $\Omega \subset \mathbb{R}^2$. -/
def regionArea (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  volume.real Ω

/-- Definitional equation for `regionArea`. -/
theorem regionArea_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) : regionArea Ω = volume.real Ω := by
  rfl

/-- The empty service region has zero area. -/
@[simp, grind =]
theorem regionArea_empty : regionArea ∅ = 0 := by simp [regionArea_def]

/-- `regionArea Ω` is always nonnegative. -/
theorem regionArea_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ regionArea Ω :=
  measureReal_nonneg

/-- The planar unit square `EuclideanSpace.unitCube 2` has area `1`. -/
@[simp, grind =]
theorem regionArea_unitCube : regionArea (EuclideanSpace.unitCube 2) = 1 := by
  simp [regionArea_def, measureReal_def]

/-- Any planar region with strictly positive real area has finite Lebesgue measure. -/
theorem volume_ne_top_of_regionArea_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : 0 < regionArea Ω) : volume Ω ≠ ∞ := fun htop ↦ by
  simp [regionArea_def, measureReal_def, htop] at hA

/-- Total emergency event rate $G = \int_\Omega g(x)\,dx$ on a planar service region $\Omega$. -/
def totalEventRate (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, g x

/-- Definitional equation for `totalEventRate`. -/
theorem totalEventRate_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : totalEventRate Ω g = ∫ x in Ω, g x := by rfl

/-- The total event rate over the empty region vanishes. -/
@[simp, grind =]
theorem totalEventRate_empty (g : EuclideanSpace ℝ (Fin 2) → ℝ) : totalEventRate ∅ g = 0 := by
  simp [totalEventRate_def]

/-- The identically zero spatial intensity has zero total event rate. -/
@[simp, grind =]
theorem totalEventRate_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) : totalEventRate Ω 0 = 0 := by
  simp [totalEventRate_def]

/-- On a finite-measure planar region `Ω` (`volume Ω ≠ ∞`), constant spatial intensity `c`
integrates over `Ω` to `c * regionArea Ω`. -/
theorem totalEventRate_const {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ∞) (c : ℝ) :
    totalEventRate Ω (fun _ ↦ c) = c * regionArea Ω := by
  let := isFiniteMeasure_restrict.mpr hΩ
  calc
    totalEventRate Ω (fun _ ↦ c)
        = ∫ _x in Ω, c * (1 : ℝ) := by simp [totalEventRate_def]
    _ = c * ∫ _x in Ω, (1 : ℝ) := integral_const_mul_of_integrable (integrable_const 1)
    _ = c * regionArea Ω := by rw [setIntegral_const, smul_eq_mul, mul_one, regionArea_def]

/-- Almost-everywhere nonnegative spatial intensity has nonnegative total event rate. -/
theorem totalEventRate_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) :
    0 ≤ totalEventRate Ω g :=
  integral_nonneg_of_ae hg_nn

/-- On a finite-measure planar region `Ω`, `0 < totalEventRate Ω g` forces `0 < regionArea Ω`. -/
theorem regionArea_pos_of_totalEventRate_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : volume Ω ≠ ∞) (hG : 0 < totalEventRate Ω g) :
    0 < regionArea Ω := by
  by_contra! hle
  have hvol : volume Ω = 0 :=
    (measureReal_eq_zero_iff hΩ).mp (le_antisymm hle (regionArea_nonneg Ω))
  have hG0 : totalEventRate Ω g = 0 := by
    simp [totalEventRate_def, Measure.restrict_eq_zero.mpr hvol]
  linarith

/-- Incident location probability measure on `Ω` with density $g(x) / G$ relative to planar
Lebesgue measure restricted to `Ω`. -/
def incidentMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (g x / totalEventRate Ω g)

/-- Definitional equation for `incidentMeasure`. -/
theorem incidentMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    incidentMeasure Ω g =
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (g x / totalEventRate Ω g) := by rfl

section IncidentLaw

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

private lemma aemeasurable_incidentDensity (hg_int : IntegrableOn g Ω volume) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (g x / totalEventRate Ω g)) (volume.restrict Ω) :=
  (hg_int.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal

/-- Whenever `g` is almost everywhere nonnegative and integrable on `Ω` with
`0 < totalEventRate Ω g`, `incidentMeasure Ω g` is a Borel probability measure. -/
theorem isProbabilityMeasure_incidentMeasure (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) :
    IsProbabilityMeasure (incidentMeasure Ω g) := by
  refine ⟨?_⟩
  rw [incidentMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hf_int : Integrable (fun x ↦ g x / totalEventRate Ω g) (volume.restrict Ω) :=
    hg_int.div_const _
  have hf_nn : 0 ≤ᵐ[volume.restrict Ω] fun x ↦ g x / totalEventRate Ω g :=
    hg_nn.mono fun _ hx ↦ div_nonneg hx hG.le
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, integral_div, ← totalEventRate_def,
    div_self hG.ne', ENNReal.ofReal_one]

/-- For almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`,
integrability of `φ` under `incidentMeasure Ω g` is equivalent to integrability of
`x ↦ (g x / totalEventRate Ω g) * φ x` on `Ω`. -/
theorem integrable_incidentMeasure_iff (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    Integrable φ (incidentMeasure Ω g) ↔
      IntegrableOn (fun x ↦ (g x / totalEventRate Ω g) * φ x) Ω volume := by
  rw [incidentMeasure_def, IntegrableOn,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_incidentDensity hg_int)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (hg_nn.mono fun x hx ↦ ?_)
  simp [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hx hG.le)]

/-- For almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g`, the
expectation of `φ` with respect to `incidentMeasure Ω g` equals the event-weighted integral
$\int_\Omega (g(x) / G)\,\varphi(x)\,dx$. -/
theorem integral_incidentMeasure (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, φ x ∂incidentMeasure Ω g = ∫ x in Ω, (g x / totalEventRate Ω g) * φ x := by
  rw [incidentMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_incidentDensity hg_int)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
  simp [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hx hG.le)]

/-- Under `incidentMeasure Ω g` with `0 < totalEventRate Ω g`, `0 < g x` almost surely. -/
theorem ae_pos_of_incidentMeasure (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) : ∀ᵐ x ∂incidentMeasure Ω g, 0 < g x := by
  rw [incidentMeasure_def, ae_withDensity_iff' (aemeasurable_incidentDensity hg_int)]
  refine ae_of_all _ fun x hne ↦ ?_
  by_contra! hle
  exact hne (ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle hG.le))

end IncidentLaw

/-! ### 3. Uniform stationary AED deployment -/

/-- Uniform stationary AED spatial intensity $\lambda_K^{(1)} = N / A$ on `Ω`. -/
def uniformIntensity (Ω : Set (EuclideanSpace ℝ (Fin 2))) (N : ℝ) : ℝ :=
  N / regionArea Ω

/-- Definitional equation for `uniformIntensity`. -/
theorem uniformIntensity_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (N : ℝ) :
    uniformIntensity Ω N = N / regionArea Ω := by rfl

/-- Positivity of `uniformIntensity Ω N` for `0 < regionArea Ω` and `0 < N`. -/
theorem uniformIntensity_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℝ}
    (hA : 0 < regionArea Ω) (hN : 0 < N) : 0 < uniformIntensity Ω N :=
  div_pos hN hA

/-- **Capacity conservation under uniform stationary deployment.** Integrating
`uniformIntensity Ω N` over `Ω` recovers `N` whenever `0 < regionArea Ω`. -/
theorem setIntegral_uniformIntensity {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : 0 < regionArea Ω) (N : ℝ) : (∫ _x in Ω, uniformIntensity Ω N) = N := by
  rw [setIntegral_const, smul_eq_mul, ← regionArea_def, uniformIntensity_def,
    mul_div_cancel₀ _ hA.ne']

/-- Event-weighted mean nearest-AED distance $\mathbb{E}[R]_1$ under uniform stationary placement,
defined by averaging `localNearestDist (uniformIntensity Ω N)` over `incidentMeasure Ω g`. -/
def uniformMeanNearestDist (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) : ℝ :=
  ∫ _x, localNearestDist (uniformIntensity Ω N) ∂incidentMeasure Ω g

/-- Definitional equation for `uniformMeanNearestDist`. -/
theorem uniformMeanNearestDist_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) :
    uniformMeanNearestDist Ω g N =
      ∫ _x, localNearestDist (uniformIntensity Ω N) ∂incidentMeasure Ω g := by rfl

section UniformScenario

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- For `0 < regionArea Ω`, `0 < totalEventRate Ω g`, and `0 < N`, because `uniformIntensity Ω N`
is a strictly positive constant and `incidentMeasure Ω g` has unit total mass,
`uniformMeanNearestDist Ω g N = 1 / (2 * √(uniformIntensity Ω N))`. -/
theorem uniformMeanNearestDist_eq_localNearestDist (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    uniformMeanNearestDist Ω g N = 1 / (2 * Real.sqrt (uniformIntensity Ω N)) := by
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  have hd : 0 < 2 * Real.sqrt (uniformIntensity Ω N) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (uniformIntensity_pos hA hN))
  rw [eq_div_iff hd.ne', uniformMeanNearestDist_def, ← integral_mul_const,
    localNearestDist_def, div_mul_cancel₀ _ hd.ne', integral_const, probReal_univ, one_smul]

/-- Closed-form identity $\mathbb{E}[R]_1 = \frac{1}{2}\sqrt{A / N}$ under uniform placement. -/
theorem uniformMeanNearestDist_eq (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    uniformMeanNearestDist Ω g N = (1 / 2) * Real.sqrt (regionArea Ω / N) := by
  rw [uniformMeanNearestDist_eq_localNearestDist hA hg_nn hg_int hG hN, ← localNearestDist_def,
    uniformIntensity_def, localNearestDist_div hN hA]

/-- Positivity of `uniformMeanNearestDist Ω g N` for `0 < regionArea Ω` and `0 < N`. -/
theorem uniformMeanNearestDist_pos (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    0 < uniformMeanNearestDist Ω g N := by
  rw [uniformMeanNearestDist_eq hA hg_nn hg_int hG hN]
  have hsqrt : 0 < Real.sqrt (regionArea Ω / N) := Real.sqrt_pos.mpr (div_pos hA hN)
  positivity

end UniformScenario

/-! ### 4. Event-proportional mobile AED deployment -/

/-- Proportionality constant $\alpha = N / G$ scaling event intensity to mobile AED density. -/
def proportionalScale (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) : ℝ :=
  N / totalEventRate Ω g

/-- Definitional equation for `proportionalScale`. -/
theorem proportionalScale_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) :
    proportionalScale Ω g N = N / totalEventRate Ω g := by rfl

/-- Positivity of `proportionalScale Ω g N` when `0 < totalEventRate Ω g` and `0 < N`. -/
theorem proportionalScale_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    0 < proportionalScale Ω g N :=
  div_pos hN hG

/-- Event-proportional mobile AED density $\lambda_K^{(2)}(x) = \alpha\,g(x)$ with
$\alpha = N / G$. -/
def proportionalIntensity (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  proportionalScale Ω g N * g x

/-- Definitional equation for `proportionalIntensity`. -/
theorem proportionalIntensity_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) :
    proportionalIntensity Ω g N = fun x ↦ proportionalScale Ω g N * g x := by rfl

/-- Pointwise evaluation of `proportionalIntensity`. -/
@[simp, grind =]
theorem proportionalIntensity_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    proportionalIntensity Ω g N x = proportionalScale Ω g N * g x := by rfl

/-- **Capacity conservation under event-proportional deployment.** Integrating
`proportionalIntensity Ω g N` over `Ω` recovers `N` whenever `totalEventRate Ω g ≠ 0`. -/
theorem setIntegral_proportionalIntensity {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : totalEventRate Ω g ≠ 0) (N : ℝ) :
    (∫ x in Ω, proportionalIntensity Ω g N x) = N := by
  rw [proportionalIntensity_def, integral_const_mul, ← totalEventRate_def, proportionalScale_def,
    div_mul_cancel₀ _ hG]

/-- Event-weighted mean nearest-AED distance $\mathbb{E}[R]_2$ under event-proportional mobile
deployment, defined by averaging `localNearestDist (proportionalIntensity Ω g N x)` over
`incidentMeasure Ω g`. -/
def proportionalMeanNearestDist (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) : ℝ :=
  ∫ x, localNearestDist (proportionalIntensity Ω g N x) ∂incidentMeasure Ω g

/-- Definitional equation for `proportionalMeanNearestDist`. -/
theorem proportionalMeanNearestDist_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℝ) :
    proportionalMeanNearestDist Ω g N =
      ∫ x, localNearestDist (proportionalIntensity Ω g N x) ∂incidentMeasure Ω g := by rfl

section ProportionalScenario

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- On any finite-measure planar region `Ω`, integrability of `g` implies integrability of
`x ↦ √(g x)`. -/
theorem integrableOn_sqrt (hΩ : volume Ω ≠ ∞) (hg_int : IntegrableOn g Ω volume) :
    IntegrableOn (fun x ↦ Real.sqrt (g x)) Ω volume := by
  let := isFiniteMeasure_restrict.mpr hΩ
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (g x)) (volume.restrict Ω) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hg_int.norm).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  change ‖Real.sqrt (g x)‖ ≤ 1 + ‖g x‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg (g x)), Real.norm_eq_abs]
  by_cases hx : 0 ≤ g x
  · nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (g x) - 1), le_abs_self (g x)]
  · push Not at hx
    rw [Real.sqrt_eq_zero_of_nonpos hx.le]
    linarith [abs_nonneg (g x)]

/-- On a finite-measure planar region `Ω`, almost-everywhere nonnegativity and
`0 < totalEventRate Ω g` imply `0 < ∫ x in Ω, √(g x)`. -/
theorem setIntegral_sqrt_pos (hΩ : volume Ω ≠ ∞) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) :
    0 < ∫ x in Ω, Real.sqrt (g x) := by
  have hnn : 0 ≤ ∫ x in Ω, Real.sqrt (g x) := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hae_sqrt : (fun x ↦ Real.sqrt (g x)) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
      (integrableOn_sqrt hΩ hg_int)).mp hzero.symm
  have hae_g : g =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hg_nn, hae_sqrt] with x hxg hxs
    change 0 ≤ g x at hxg
    change Real.sqrt (g x) = 0 at hxs
    exact (Real.sqrt_eq_zero hxg).mp hxs
  have hG0 : totalEventRate Ω g = 0 := by
    rw [totalEventRate_def, integral_congr_ae hae_g]; simp
  linarith

/-- Scale-factored identity
$\mathbb{E}[R]_2 = \frac{1}{2\sqrt{\alpha}} \cdot \frac{1}{G} \int_\Omega \sqrt{g(x)}\,dx$
under event-proportional deployment. -/
theorem proportionalMeanNearestDist_eq_scale (hΩ : volume Ω ≠ ∞)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N =
      (1 / (2 * Real.sqrt (proportionalScale Ω g N))) * (1 / totalEventRate Ω g) *
        ∫ x in Ω, Real.sqrt (g x) := by
  have hα : 0 < proportionalScale Ω g N := proportionalScale_pos hG hN
  have hsα : 0 < Real.sqrt (proportionalScale Ω g N) := Real.sqrt_pos.mpr hα
  rw [proportionalMeanNearestDist_def, integral_incidentMeasure hg_nn hg_int hG,
    ← integral_const_mul_of_integrable (integrableOn_sqrt hΩ hg_int)]
  refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
  dsimp only
  change 0 ≤ g x at hx
  rcases hx.eq_or_lt with h0 | hpos
  · simp [← h0, localNearestDist_def]
  · have hsx : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hpos
    rw [proportionalIntensity_apply, localNearestDist_def, Real.sqrt_mul hα.le]
    have hsq : g x = Real.sqrt (g x) * Real.sqrt (g x) := (Real.mul_self_sqrt hpos.le).symm
    conv_lhs => lhs; lhs; rw [hsq]
    field_simp [hG.ne', hsα.ne', hsx.ne']

/-- Closed-form identity
$\mathbb{E}[R]_2 = \frac{1}{2}\,\frac{\int_\Omega \sqrt{g(x)}\,dx}{\sqrt{G\,N}}$
under event-proportional mobile deployment. -/
theorem proportionalMeanNearestDist_eq (hΩ : volume Ω ≠ ∞) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N =
      (1 / 2) * ((∫ x in Ω, Real.sqrt (g x)) / Real.sqrt (totalEventRate Ω g * N)) := by
  rw [proportionalMeanNearestDist_eq_scale hΩ hg_nn hg_int hG hN, proportionalScale_def,
    Real.sqrt_div hN.le, Real.sqrt_mul hG.le N]
  have hsG : 0 < Real.sqrt (totalEventRate Ω g) := Real.sqrt_pos.mpr hG
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hGsq : totalEventRate Ω g =
      Real.sqrt (totalEventRate Ω g) * Real.sqrt (totalEventRate Ω g) :=
    (Real.mul_self_sqrt hG.le).symm
  conv_lhs => lhs; rhs; rw [hGsq]
  field_simp [hsG.ne', hsN.ne']

/-- Positivity of `proportionalMeanNearestDist Ω g N` for `volume Ω ≠ ∞`, `0 < totalEventRate Ω g`,
and `0 < N`. -/
theorem proportionalMeanNearestDist_pos (hΩ : volume Ω ≠ ∞) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    0 < proportionalMeanNearestDist Ω g N := by
  rw [proportionalMeanNearestDist_eq hΩ hg_nn hg_int hG hN]
  have hint_pos : 0 < ∫ x in Ω, Real.sqrt (g x) := setIntegral_sqrt_pos hΩ hg_nn hg_int hG
  have hden : 0 < Real.sqrt (totalEventRate Ω g * N) := Real.sqrt_pos.mpr (mul_pos hG hN)
  positivity

end ProportionalScenario

/-! ### 5. Comparison ratio, Cauchy–Schwarz deficit identity, and nonuniform strict gain -/

/-- Dimensionless spatial concentration factor
$\left(\int_\Omega \sqrt{g(x)}\,dx\right) / \sqrt{G\,A}$ governing the relative nearest-AED
distance improvement of event-proportional deployment over uniform deployment. -/
def spatialConcentrationFactor (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∫ x in Ω, Real.sqrt (g x)) / Real.sqrt (totalEventRate Ω g * regionArea Ω)

/-- Definitional equation for `spatialConcentrationFactor`. -/
theorem spatialConcentrationFactor_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    spatialConcentrationFactor Ω g =
      (∫ x in Ω, Real.sqrt (g x)) / Real.sqrt (totalEventRate Ω g * regionArea Ω) := by rfl

section Comparison

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Integrability of $(\sqrt{g(x)} - \sqrt{G / A})^2$ on `Ω`. -/
theorem integrableOn_sq_sqrt_sub (hA : 0 < regionArea Ω) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) :
    IntegrableOn
      (fun x ↦ (Real.sqrt (g x) - Real.sqrt (totalEventRate Ω g / regionArea Ω)) ^ 2)
      Ω volume := by
  have hΩ : volume Ω ≠ ∞ := volume_ne_top_of_regionArea_pos hA
  let := isFiniteMeasure_restrict.mpr hΩ
  let c : ℝ := totalEventRate Ω g / regionArea Ω
  have hc : 0 ≤ c := div_nonneg hG.le hA.le
  have hsub : Integrable (fun x ↦ g x - 2 * Real.sqrt c * Real.sqrt (g x)) (volume.restrict Ω) :=
    hg_int.sub ((integrableOn_sqrt hΩ hg_int).const_mul _)
  have hlin : IntegrableOn (fun x ↦ g x - 2 * Real.sqrt c * Real.sqrt (g x) + c) Ω volume :=
    hsub.add (integrable_const c)
  refine hlin.congr (hg_nn.mono fun x hx ↦ ?_)
  dsimp only
  change 0 ≤ g x at hx
  calc
    g x - 2 * Real.sqrt c * Real.sqrt (g x) + c
        = Real.sqrt (g x) ^ 2 - 2 * Real.sqrt c * Real.sqrt (g x) + Real.sqrt c ^ 2 := by
          rw [Real.sq_sqrt hx, Real.sq_sqrt hc]
    _ = (Real.sqrt (g x) - Real.sqrt c) ^ 2 := by ring

/-- **Exact $L^2$ square-deficit identity.** The Cauchy–Schwarz gap
$\sqrt{A\,G} - \int_\Omega \sqrt{g(x)}\,dx$ equals
$\frac{\sqrt{A}}{2\sqrt{G}} \int_\Omega (\sqrt{g(x)} - \sqrt{G / A})^2\,dx$. -/
theorem sqrt_area_mul_rate_sub_integral_sqrt (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) :
    Real.sqrt (regionArea Ω * totalEventRate Ω g) - ∫ x in Ω, Real.sqrt (g x) =
      (Real.sqrt (regionArea Ω) / (2 * Real.sqrt (totalEventRate Ω g))) *
        ∫ x in Ω, (Real.sqrt (g x) - Real.sqrt (totalEventRate Ω g / regionArea Ω)) ^ 2 := by
  have hΩ : volume Ω ≠ ∞ := volume_ne_top_of_regionArea_pos hA
  let := isFiniteMeasure_restrict.mpr hΩ
  let c : ℝ := totalEventRate Ω g / regionArea Ω
  have hc : 0 ≤ c := div_nonneg hG.le hA.le
  have hsqrt_int : Integrable (fun x ↦ Real.sqrt (g x)) (volume.restrict Ω) :=
    integrableOn_sqrt hΩ hg_int
  have hsub_int : Integrable (fun x ↦ g x - 2 * Real.sqrt c * Real.sqrt (g x))
      (volume.restrict Ω) := hg_int.sub (hsqrt_int.const_mul _)
  have hae : (fun x ↦ (Real.sqrt (g x) - Real.sqrt c) ^ 2) =ᵐ[volume.restrict Ω]
      fun x ↦ g x - 2 * Real.sqrt c * Real.sqrt (g x) + c := by
    filter_upwards [hg_nn] with x hx
    change 0 ≤ g x at hx
    calc
      (Real.sqrt (g x) - Real.sqrt c) ^ 2
          = Real.sqrt (g x) ^ 2 - 2 * Real.sqrt c * Real.sqrt (g x) + Real.sqrt c ^ 2 := by ring
      _ = g x - 2 * Real.sqrt c * Real.sqrt (g x) + c := by
          rw [Real.sq_sqrt hx, Real.sq_sqrt hc]
  have hint_sq : (∫ x in Ω, (Real.sqrt (g x) - Real.sqrt c) ^ 2) =
      2 * totalEventRate Ω g - 2 * Real.sqrt c * ∫ x in Ω, Real.sqrt (g x) := by
    rw [integral_congr_ae hae, integral_add hsub_int (integrable_const c),
      integral_sub hg_int (hsqrt_int.const_mul _), integral_const_mul, setIntegral_const,
      smul_eq_mul, ← totalEventRate_def, ← regionArea_def]
    dsimp [c]
    linarith [mul_div_cancel₀ (totalEventRate Ω g) hA.ne']
  rw [hint_sq]
  have hsA : 0 < Real.sqrt (regionArea Ω) := Real.sqrt_pos.mpr hA
  have hsG : 0 < Real.sqrt (totalEventRate Ω g) := Real.sqrt_pos.mpr hG
  have hsc : Real.sqrt c = Real.sqrt (totalEventRate Ω g) / Real.sqrt (regionArea Ω) :=
    Real.sqrt_div hG.le _
  rw [hsc, Real.sqrt_mul hA.le]
  have hGsq : totalEventRate Ω g =
      Real.sqrt (totalEventRate Ω g) * Real.sqrt (totalEventRate Ω g) :=
    (Real.mul_self_sqrt hG.le).symm
  conv_rhs => rhs; lhs; rhs; rw [hGsq]
  field_simp [hsA.ne', hsG.ne']

/-- **Cauchy–Schwarz bound** $\int_\Omega \sqrt{g(x)}\,dx \le \sqrt{A\,G}$ on any finite-measure
planar region `Ω`. -/
theorem setIntegral_sqrt_le (hΩ : volume Ω ≠ ∞) (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) :
    (∫ x in Ω, Real.sqrt (g x)) ≤ Real.sqrt (regionArea Ω * totalEventRate Ω g) := by
  rcases (totalEventRate_nonneg hg_nn).eq_or_lt with hG0 | hGpos
  · have hae_g : g =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hG0.symm
    have hae_s : (fun x ↦ Real.sqrt (g x)) =ᵐ[volume.restrict Ω] 0 :=
      hae_g.mono fun _ hx ↦ by simp [hx]
    rw [integral_congr_ae hae_s, ← hG0]; simp
  · have hA : 0 < regionArea Ω := regionArea_pos_of_totalEventRate_pos hΩ hGpos
    have hdef := sqrt_area_mul_rate_sub_integral_sqrt hA hg_nn hg_int hGpos
    have hnn : 0 ≤ (Real.sqrt (regionArea Ω) / (2 * Real.sqrt (totalEventRate Ω g))) *
        ∫ x in Ω, (Real.sqrt (g x) - Real.sqrt (totalEventRate Ω g / regionArea Ω)) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith

/-- **Comparison ratio identity**
$\mathbb{E}[R]_2 / \mathbb{E}[R]_1 = \left(\int_\Omega \sqrt{g(x)}\,dx\right) / \sqrt{G\,A}$,
independent of the total AED supply `N > 0`. -/
theorem proportionalMeanNearestDist_div_uniformMeanNearestDist (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N / uniformMeanNearestDist Ω g N =
      spatialConcentrationFactor Ω g := by
  have hΩ : volume Ω ≠ ∞ := volume_ne_top_of_regionArea_pos hA
  rw [proportionalMeanNearestDist_eq hΩ hg_nn hg_int hG hN,
    uniformMeanNearestDist_eq hA hg_nn hg_int hG hN, spatialConcentrationFactor_def,
    Real.sqrt_mul hG.le N, Real.sqrt_div hA.le N, Real.sqrt_mul hG.le (regionArea Ω)]
  have hsA : 0 < Real.sqrt (regionArea Ω) := Real.sqrt_pos.mpr hA
  have hsG : 0 < Real.sqrt (totalEventRate Ω g) := Real.sqrt_pos.mpr hG
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  field_simp [hsA.ne', hsG.ne', hsN.ne']

/-- Strict positivity `0 < spatialConcentrationFactor Ω g`. -/
theorem spatialConcentrationFactor_pos (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) : 0 < spatialConcentrationFactor Ω g :=
  div_pos (setIntegral_sqrt_pos (volume_ne_top_of_regionArea_pos hA) hg_nn hg_int hG)
    (Real.sqrt_pos.mpr (mul_pos hG hA))

/-- Upper bound `spatialConcentrationFactor Ω g ≤ 1`. -/
theorem spatialConcentrationFactor_le_one (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) : spatialConcentrationFactor Ω g ≤ 1 := by
  rw [spatialConcentrationFactor_def, div_le_one (Real.sqrt_pos.mpr (mul_pos hG hA)), mul_comm]
  exact setIntegral_sqrt_le (volume_ne_top_of_regionArea_pos hA) hg_nn hg_int

/-- `spatialConcentrationFactor Ω g = 1` iff `g` is a.e. constant on `Ω`. -/
theorem spatialConcentrationFactor_eq_one_iff (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) :
    spatialConcentrationFactor Ω g = 1 ↔
      g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω := by
  have hden : 0 < Real.sqrt (totalEventRate Ω g * regionArea Ω) :=
    Real.sqrt_pos.mpr (mul_pos hG hA)
  have hcoef : 0 < Real.sqrt (regionArea Ω) / (2 * Real.sqrt (totalEventRate Ω g)) := by
    have hsA : 0 < Real.sqrt (regionArea Ω) := Real.sqrt_pos.mpr hA
    have hsG : 0 < Real.sqrt (totalEventRate Ω g) := Real.sqrt_pos.mpr hG
    positivity
  have hdef := sqrt_area_mul_rate_sub_integral_sqrt hA hg_nn hg_int hG
  rw [spatialConcentrationFactor_def, div_eq_one_iff_eq hden.ne', mul_comm (totalEventRate Ω g)]
  have hiff_int : (∫ x in Ω, Real.sqrt (g x)) = Real.sqrt (regionArea Ω * totalEventRate Ω g) ↔
      (∫ x in Ω, (Real.sqrt (g x) - Real.sqrt (totalEventRate Ω g / regionArea Ω)) ^ 2) = 0 := by
    constructor
    · intro heq
      have hmul0 : (Real.sqrt (regionArea Ω) / (2 * Real.sqrt (totalEventRate Ω g))) *
          ∫ x in Ω, (Real.sqrt (g x) - Real.sqrt (totalEventRate Ω g / regionArea Ω)) ^ 2 = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hcoef.ne'
    · intro h0
      have hmul0 : (Real.sqrt (regionArea Ω) / (2 * Real.sqrt (totalEventRate Ω g))) *
          ∫ x in Ω, (Real.sqrt (g x) - Real.sqrt (totalEventRate Ω g / regionArea Ω)) ^ 2 = 0 := by
        rw [h0, mul_zero]
      linarith
  rw [hiff_int, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrableOn_sq_sqrt_sub hA hg_nn hg_int hG)]
  have hc : 0 ≤ totalEventRate Ω g / regionArea Ω := div_nonneg hG.le hA.le
  constructor
  · intro hae
    filter_upwards [hg_nn, hae] with x hx hsq
    change 0 ≤ g x at hx
    exact (Real.sqrt_inj hx hc).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hae
    filter_upwards [hae] with x hx; simp [hx]

/-- **Main mean-distance comparison inequality** $\mathbb{E}[R]_2 \le \mathbb{E}[R]_1$. -/
theorem proportionalMeanNearestDist_le_uniformMeanNearestDist (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N ≤ uniformMeanNearestDist Ω g N := by
  have hu := uniformMeanNearestDist_pos hA hg_nn hg_int hG hN
  rw [← div_le_one hu, proportionalMeanNearestDist_div_uniformMeanNearestDist hA hg_nn hg_int hG hN]
  exact spatialConcentrationFactor_le_one hA hg_nn hg_int hG

/-- **Uniform-equality characterization.** Event-proportional and uniform placements have equal
event-weighted mean nearest distance if and only if `g` is almost everywhere constant on `Ω`. -/
theorem proportionalMeanNearestDist_eq_uniformMeanNearestDist_iff (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N = uniformMeanNearestDist Ω g N ↔
      g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω := by
  have hu := uniformMeanNearestDist_pos hA hg_nn hg_int hG hN
  rw [← div_eq_one_iff_eq hu.ne',
    proportionalMeanNearestDist_div_uniformMeanNearestDist hA hg_nn hg_int hG hN,
    spatialConcentrationFactor_eq_one_iff hA hg_nn hg_int hG]

/-- Constant-intensity corollary: if `g x = c` (`c > 0`) for every `x ∈ Ω` on a measurable region
`Ω` of positive area, then proportional and uniform deployments coincide. -/
theorem proportionalMeanNearestDist_eq_uniformMeanNearestDist_of_const (hΩm : MeasurableSet Ω)
    (hA : 0 < regionArea Ω) {c : ℝ} (hc : 0 < c) (hconst : ∀ x ∈ Ω, g x = c)
    {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N = uniformMeanNearestDist Ω g N := by
  let := isFiniteMeasure_restrict.mpr (volume_ne_top_of_regionArea_pos hA)
  have hae : g =ᵐ[volume.restrict Ω] fun _ ↦ c :=
    (ae_restrict_iff' hΩm).mpr (ae_of_all _ hconst)
  have hg_nn : 0 ≤ᵐ[volume.restrict Ω] g := hae.mono fun _ hx ↦ hx.symm ▸ hc.le
  have hg_int : IntegrableOn g Ω volume := (integrable_const c).congr hae.symm
  have hG_eq : totalEventRate Ω g = c * regionArea Ω := by
    rw [totalEventRate_def, integral_congr_ae hae, ← totalEventRate_def,
      totalEventRate_const (volume_ne_top_of_regionArea_pos hA)]
  have hG : 0 < totalEventRate Ω g := hG_eq ▸ mul_pos hc hA
  rw [proportionalMeanNearestDist_eq_uniformMeanNearestDist_iff hA hg_nn hg_int hG hN]
  exact hae.mono fun _ hx ↦ by rw [hx, hG_eq, mul_div_cancel_right₀ c hA.ne']

/-- **Nonuniform strict-gain characterization.** Event-proportional mobile AED placement strictly
reduces mean nearest distance relative to uniform placement iff `g` is not a.e. constant on `Ω`. -/
theorem proportionalMeanNearestDist_lt_uniformMeanNearestDist_iff (hA : 0 < regionArea Ω)
    (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g) (hg_int : IntegrableOn g Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 < N) :
    proportionalMeanNearestDist Ω g N < uniformMeanNearestDist Ω g N ↔
      ¬ (g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω) := by
  rw [lt_iff_le_and_ne,
    and_iff_right (proportionalMeanNearestDist_le_uniformMeanNearestDist hA hg_nn hg_int hG hN),
    ne_eq, proportionalMeanNearestDist_eq_uniformMeanNearestDist_iff hA hg_nn hg_int hG hN]

end Comparison

/-! ### 6. Spatial Poisson disk reliability, size-biased concentration, and Jensen's inequality -/

/-- Event-weighted mobile disk reliability
$R_{\mathrm{mob}} = 1 - \mathbb{E}_{X \sim g/G}[\exp(-\pi r_m^2 \alpha g(X))]$. -/
def mobileDiskReliability (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (α r_m : ℝ) : ℝ :=
  1 - ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α * g x) ∂incidentMeasure Ω g

/-- Definitional equation for `mobileDiskReliability`. -/
theorem mobileDiskReliability_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (α r_m : ℝ) :
    mobileDiskReliability Ω g α r_m =
      1 - ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α * g x) ∂incidentMeasure Ω g := by rfl

/-- Size-biased mean event intensity $\overline{g}_* = \frac{1}{G}\int_\Omega g(x)^2\,dx$. -/
def sizeBiasedMeanIntensity (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / totalEventRate Ω g) * ∫ x in Ω, g x ^ 2

/-- Definitional equation for `sizeBiasedMeanIntensity`. -/
theorem sizeBiasedMeanIntensity_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sizeBiasedMeanIntensity Ω g = (1 / totalEventRate Ω g) * ∫ x in Ω, g x ^ 2 := by rfl

/-- Pointwise bridge connecting the integrand of `mobileDiskReliability` to the planar Poisson disk
availability probability `P.real {ω | Φ ω (Metric.closedBall x r_m) ≠ 0}` at local rate `α * g x`.
-/
theorem measureReal_disk_available_eq_mobileIntegrand {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {Φ : Ω₀ → Measure (EuclideanSpace ℝ (Fin 2))}
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) {α r_m : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r_m)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ g x)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      ((Real.toNNReal (α * g x) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    P.real {ω | Φ ω (Metric.closedBall x r_m) ≠ 0} =
      1 - Real.exp (-Real.pi * r_m ^ 2 * α * g x) := by
  rw [measureReal_disk_available_planar_poisson hΦ x hr,
    Real.coe_toNNReal _ (mul_nonneg hα hx)]
  congr 2; ring

section Reliability

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- For `0 ≤ α`, `x ↦ exp(-π * r_m ^ 2 * α * g x)` is integrable under `incidentMeasure Ω g`
without any upper-boundedness assumption on `g`. -/
theorem integrable_exp_incidentMeasure (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {α : ℝ} (hα : 0 ≤ α) (r_m : ℝ) :
    Integrable (fun x ↦ Real.exp (-Real.pi * r_m ^ 2 * α * g x)) (incidentMeasure Ω g) := by
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  have hg_meas : AEStronglyMeasurable g (incidentMeasure Ω g) :=
    hg_int.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hexp_meas : AEStronglyMeasurable
      (fun x ↦ Real.exp (-Real.pi * r_m ^ 2 * α * g x)) (incidentMeasure Ω g) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hg_meas.const_mul (-Real.pi * r_m ^ 2 * α))
  refine (integrable_const (1 : ℝ)).mono' hexp_meas ?_
  filter_upwards [ae_pos_of_incidentMeasure hg_int hG] with x hx
  change ‖Real.exp (-Real.pi * r_m ^ 2 * α * g x)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hprod : 0 ≤ Real.pi * r_m ^ 2 * α * g x := by positivity
  linarith

/-- For almost-everywhere nonnegative integrable `g` on `Ω` with `0 < totalEventRate Ω g` and
`0 ≤ α`, `mobileDiskReliability` admits the set-integral representation
$R_{\mathrm{mob}} = 1 - \frac{1}{G}\int_\Omega g(x)\,\exp(-\pi r_m^2 \alpha g(x))\,dx$. -/
theorem mobileDiskReliability_eq_setIntegral (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {α : ℝ} (hα : 0 ≤ α) (r_m : ℝ) :
    mobileDiskReliability Ω g α r_m =
      1 - (1 / totalEventRate Ω g) *
        ∫ x in Ω, g x * Real.exp (-Real.pi * r_m ^ 2 * α * g x) := by
  have hexp := (integrable_incidentMeasure_iff hg_nn hg_int hG).mp
    (integrable_exp_incidentMeasure hg_nn hg_int hG hα r_m)
  have hint : IntegrableOn (fun x ↦ g x * Real.exp (-Real.pi * r_m ^ 2 * α * g x)) Ω volume :=
    (hexp.const_mul (totalEventRate Ω g)).congr
      (ae_of_all _ fun _ ↦ by dsimp only; field_simp [hG.ne'])
  rw [mobileDiskReliability_def, integral_incidentMeasure hg_nn hg_int hG,
    ← integral_const_mul_of_integrable hint]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Square-integrability of `g` on `Ω` implies integrability of `g` under `incidentMeasure Ω g`. -/
theorem integrable_incidentMeasure_self (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) : Integrable g (incidentMeasure Ω g) := by
  rw [integrable_incidentMeasure_iff hg_nn hg_int hG]
  exact (hg_sq.const_mul (1 / totalEventRate Ω g)).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- For almost-everywhere nonnegative integrable and square-integrable `g` on `Ω` with
`0 < totalEventRate Ω g`, the expectation of `g` under `incidentMeasure Ω g` equals
`sizeBiasedMeanIntensity Ω g`. -/
theorem integral_incidentMeasure_self (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) :
    ∫ x, g x ∂incidentMeasure Ω g = sizeBiasedMeanIntensity Ω g := by
  rw [integral_incidentMeasure hg_nn hg_int hG, sizeBiasedMeanIntensity_def,
    ← integral_const_mul_of_integrable hg_sq]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma jensen_reliability_deficit (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {α : ℝ} (hα : 0 ≤ α) (r_m : ℝ) :
    (1 - Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g)) -
        mobileDiskReliability Ω g α r_m =
      ∫ x, (Real.exp (-Real.pi * r_m ^ 2 * α * g x) -
        Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g) *
          (1 + Real.pi * r_m ^ 2 * α * (sizeBiasedMeanIntensity Ω g - g x)))
        ∂incidentMeasure Ω g := by
  let μ := incidentMeasure Ω g
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  let c : ℝ := Real.pi * r_m ^ 2 * α
  let m : ℝ := sizeBiasedMeanIntensity Ω g
  have hexp_int : Integrable (fun x ↦ Real.exp (-Real.pi * r_m ^ 2 * α * g x)) μ :=
    integrable_exp_incidentMeasure hg_nn hg_int hG hα r_m
  have hg_μ : Integrable g μ := integrable_incidentMeasure_self hg_nn hg_int hg_sq hG
  have hsub_μ : Integrable (fun x ↦ m - g x) μ := (integrable_const m).sub hg_μ
  have hlin_int : Integrable (fun x ↦ Real.exp (-Real.pi * r_m ^ 2 * α * m) *
      (1 + c * (m - g x))) μ :=
    ((integrable_const (1 : ℝ)).add (hsub_μ.const_mul c)).const_mul _
  rw [integral_sub hexp_int hlin_int, integral_const_mul,
    integral_add (integrable_const (1 : ℝ)) (hsub_μ.const_mul c),
    integral_const_mul, integral_sub (integrable_const m) hg_μ,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_incidentMeasure_self hg_nn hg_int hg_sq hG]
  dsimp only [μ, m, c]
  rw [mobileDiskReliability_def]; ring

private lemma jensen_pointwise_nonneg (α r_m m y : ℝ) :
    0 ≤ Real.exp (-Real.pi * r_m ^ 2 * α * y) -
      Real.exp (-Real.pi * r_m ^ 2 * α * m) *
        (1 + Real.pi * r_m ^ 2 * α * (m - y)) := by
  have h1 := Real.add_one_le_exp (Real.pi * r_m ^ 2 * α * (m - y))
  have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-Real.pi * r_m ^ 2 * α * m)).le
  rw [← Real.exp_add] at hm
  have harg : -Real.pi * r_m ^ 2 * α * m + Real.pi * r_m ^ 2 * α * (m - y) =
      -Real.pi * r_m ^ 2 * α * y := by ring
  rw [harg] at hm; linarith

/-- **Jensen's inequality upper bound on mobile disk reliability**:
$R_{\mathrm{mob}} \le 1 - \exp(-\pi r_m^2 \alpha \overline{g}_*)$. -/
theorem mobileDiskReliability_le_jensen (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {α : ℝ} (hα : 0 ≤ α) (r_m : ℝ) :
    mobileDiskReliability Ω g α r_m ≤
      1 - Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g) := by
  have hdef := jensen_reliability_deficit hg_nn hg_int hg_sq hG hα r_m
  have hnn : 0 ≤ ∫ x, (Real.exp (-Real.pi * r_m ^ 2 * α * g x) -
      Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g) *
        (1 + Real.pi * r_m ^ 2 * α * (sizeBiasedMeanIntensity Ω g - g x)))
      ∂incidentMeasure Ω g :=
    integral_nonneg fun x ↦ jensen_pointwise_nonneg α r_m (sizeBiasedMeanIntensity Ω g) (g x)
  linarith

/-- Specialization of Jensen's reliability upper bound to $\alpha = N / G$ (`0 ≤ N`). -/
theorem mobileDiskReliability_proportionalScale_le (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {N : ℝ} (hN : 0 ≤ N) (r_m : ℝ) :
    mobileDiskReliability Ω g (proportionalScale Ω g N) r_m ≤
      1 - Real.exp (-Real.pi * r_m ^ 2 * proportionalScale Ω g N * sizeBiasedMeanIntensity Ω g) :=
  mobileDiskReliability_le_jensen hg_nn hg_int hg_sq hG (div_nonneg hN hG.le) r_m

/-- For `0 < α` and `0 < r_m`, equality holds in Jensen's reliability bound iff `g` is a.s.
constant under `incidentMeasure Ω g`. -/
theorem mobileDiskReliability_eq_jensen_iff (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {α r_m : ℝ} (hα : 0 < α) (hr : 0 < r_m) :
    mobileDiskReliability Ω g α r_m =
        1 - Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g) ↔
      g =ᵐ[incidentMeasure Ω g] fun _ ↦ sizeBiasedMeanIntensity Ω g := by
  let μ := incidentMeasure Ω g
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  let c : ℝ := Real.pi * r_m ^ 2 * α
  have hc : 0 < c := by dsimp [c]; positivity
  let m : ℝ := sizeBiasedMeanIntensity Ω g
  let Δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    Real.exp (-Real.pi * r_m ^ 2 * α * g x) -
      Real.exp (-Real.pi * r_m ^ 2 * α * m) * (1 + c * (m - g x))
  have hΔ_int : Integrable Δ μ := by
    have hexp_int := integrable_exp_incidentMeasure hg_nn hg_int hG hα.le r_m
    have hsub_μ : Integrable (fun x ↦ m - g x) μ :=
      (integrable_const m).sub (integrable_incidentMeasure_self hg_nn hg_int hg_sq hG)
    exact hexp_int.sub (((integrable_const (1 : ℝ)).add (hsub_μ.const_mul c)).const_mul _)
  have hΔ_nn : 0 ≤ᵐ[μ] Δ := ae_of_all _ fun x ↦ jensen_pointwise_nonneg α r_m m (g x)
  have hdef := jensen_reliability_deficit hg_nn hg_int hg_sq hG hα.le r_m
  have hiff0 : mobileDiskReliability Ω g α r_m =
      1 - Real.exp (-Real.pi * r_m ^ 2 * α * m) ↔ ∫ x, Δ x ∂μ = 0 := by
    dsimp [Δ, μ, c, m] at hdef ⊢
    constructor <;> intro h <;> linarith
  rw [hiff0, integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int]
  constructor
  · intro hae
    filter_upwards [hae] with x hx
    change Real.exp (-Real.pi * r_m ^ 2 * α * g x) -
        Real.exp (-Real.pi * r_m ^ 2 * α * m) * (1 + c * (m - g x)) = 0 at hx
    by_contra hne
    have harg_ne : c * (m - g x) ≠ 0 := mul_ne_zero hc.ne' (sub_ne_zero.mpr (Ne.symm hne))
    have hmul_lt := mul_lt_mul_of_pos_left (Real.add_one_lt_exp harg_ne)
      (Real.exp_pos (-Real.pi * r_m ^ 2 * α * m))
    rw [← Real.exp_add] at hmul_lt
    have hsum : -Real.pi * r_m ^ 2 * α * m + c * (m - g x) = -Real.pi * r_m ^ 2 * α * g x := by
      dsimp [c]; ring
    rw [hsum] at hmul_lt; linarith
  · intro hae
    filter_upwards [hae] with x hx
    change Real.exp (-Real.pi * r_m ^ 2 * α * g x) -
        Real.exp (-Real.pi * r_m ^ 2 * α * m) * (1 + c * (m - g x)) = 0
    rw [hx]; ring

/-- **Strict Jensen inequality for mobile disk reliability.** For `0 < α` and `0 < r_m`, Jensen's
upper bound is strict iff `g` is not a.s. constant under `incidentMeasure Ω g`. -/
theorem mobileDiskReliability_lt_jensen_iff (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {α r_m : ℝ} (hα : 0 < α) (hr : 0 < r_m) :
    mobileDiskReliability Ω g α r_m <
        1 - Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g) ↔
      ¬ (g =ᵐ[incidentMeasure Ω g] fun _ ↦ sizeBiasedMeanIntensity Ω g) := by
  have hle := mobileDiskReliability_le_jensen hg_nn hg_int hg_sq hG hα.le r_m
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    mobileDiskReliability_eq_jensen_iff hg_nn hg_int hg_sq hG hα hr]

/-- **Variance decomposition of the size-biased mean event intensity**:
$\overline{g}_* - G / A = \frac{1}{G} \int_\Omega (g(x) - G / A)^2\,dx$. -/
theorem sizeBiasedMeanIntensity_sub_mean (hA : 0 < regionArea Ω)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) :
    sizeBiasedMeanIntensity Ω g - totalEventRate Ω g / regionArea Ω =
      (1 / totalEventRate Ω g) *
        ∫ x in Ω, (g x - totalEventRate Ω g / regionArea Ω) ^ 2 := by
  let := isFiniteMeasure_restrict.mpr (volume_ne_top_of_regionArea_pos hA)
  let μ₀ : ℝ := totalEventRate Ω g / regionArea Ω
  have hsub_int : Integrable (fun x ↦ g x ^ 2 - 2 * μ₀ * g x) (volume.restrict Ω) :=
    hg_sq.sub (hg_int.const_mul _)
  have hcongr : (fun x ↦ (g x - μ₀) ^ 2) = fun x ↦ g x ^ 2 - 2 * μ₀ * g x + μ₀ ^ 2 := by
    ext x; ring
  rw [hcongr, integral_add hsub_int (integrable_const (μ₀ ^ 2)),
    integral_sub hg_sq (hg_int.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul,
    show (∫ a in Ω, g a) = totalEventRate Ω g from rfl, ← regionArea_def,
    sizeBiasedMeanIntensity_def]
  dsimp [μ₀]
  field_simp [hA.ne', hG.ne']; ring

/-- Lower bound $G / A \le \overline{g}_*$ comparing the unweighted and size-biased means. -/
theorem mean_le_sizeBiasedMeanIntensity (hA : 0 < regionArea Ω)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) :
    totalEventRate Ω g / regionArea Ω ≤ sizeBiasedMeanIntensity Ω g := by
  have hdef := sizeBiasedMeanIntensity_sub_mean hA hg_int hg_sq hG
  have hnn : 0 ≤ (1 / totalEventRate Ω g) *
      ∫ x in Ω, (g x - totalEventRate Ω g / regionArea Ω) ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Strict size-biased concentration $\overline{g}_* > G / A$ holds iff `g` is not a.e. constant
on `Ω`. -/
theorem mean_lt_sizeBiasedMeanIntensity_iff (hA : 0 < regionArea Ω)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) :
    totalEventRate Ω g / regionArea Ω < sizeBiasedMeanIntensity Ω g ↔
      ¬ (g =ᵐ[volume.restrict Ω] fun _ ↦ totalEventRate Ω g / regionArea Ω) := by
  let := isFiniteMeasure_restrict.mpr (volume_ne_top_of_regionArea_pos hA)
  let μ₀ : ℝ := totalEventRate Ω g / regionArea Ω
  have hsub_int : Integrable (fun x ↦ g x ^ 2 - 2 * μ₀ * g x) (volume.restrict Ω) :=
    hg_sq.sub (hg_int.const_mul _)
  have hsq_int : IntegrableOn (fun x ↦ (g x - μ₀) ^ 2) Ω volume := by
    have hcongr : (fun x ↦ (g x - μ₀) ^ 2) = fun x ↦ g x ^ 2 - 2 * μ₀ * g x + μ₀ ^ 2 := by
      ext x; ring
    rw [hcongr]
    exact hsub_int.add (integrable_const _)
  have hdef := sizeBiasedMeanIntensity_sub_mean hA hg_int hg_sq hG
  have hiff_eq : sizeBiasedMeanIntensity Ω g = μ₀ ↔
      g =ᵐ[volume.restrict Ω] fun _ ↦ μ₀ := by
    have hcoef : 0 < 1 / totalEventRate Ω g := one_div_pos.mpr hG
    have hint0 : sizeBiasedMeanIntensity Ω g = μ₀ ↔ (∫ x in Ω, (g x - μ₀) ^ 2) = 0 := by
      dsimp [μ₀] at hdef ⊢
      constructor
      · intro heq
        have hmul0 : (1 / totalEventRate Ω g) *
            ∫ x in Ω, (g x - totalEventRate Ω g / regionArea Ω) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hcoef.ne'
      · intro h0
        have hmul0 : (1 / totalEventRate Ω g) *
            ∫ x in Ω, (g x - totalEventRate Ω g / regionArea Ω) ^ 2 = 0 := by rw [h0, mul_zero]
        linarith
    rw [hint0, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int]
    constructor <;> intro hae <;> filter_upwards [hae] with x hx
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · simp [hx]
  rw [lt_iff_le_and_ne, and_iff_right (mean_le_sizeBiasedMeanIntensity hA hg_int hg_sq hG),
    ne_eq, eq_comm, hiff_eq]

/-- Positivity of `sizeBiasedMeanIntensity Ω g` for `volume Ω ≠ ∞` and `0 < totalEventRate Ω g`. -/
theorem sizeBiasedMeanIntensity_pos (hΩ : volume Ω ≠ ∞)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) : 0 < sizeBiasedMeanIntensity Ω g := by
  have hA : 0 < regionArea Ω := regionArea_pos_of_totalEventRate_pos hΩ hG
  exact (div_pos hG hA).trans_le (mean_le_sizeBiasedMeanIntensity hA hg_int hg_sq hG)

/-- Nonnegativity `0 ≤ mobileDiskReliability Ω g α r_m` for `0 ≤ α`. -/
theorem mobileDiskReliability_nonneg (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {α : ℝ} (hα : 0 ≤ α) (r_m : ℝ) : 0 ≤ mobileDiskReliability Ω g α r_m := by
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  rw [mobileDiskReliability_def, sub_nonneg]
  have hle : ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α * g x) ∂incidentMeasure Ω g ≤
      ∫ _x, (1 : ℝ) ∂incidentMeasure Ω g := by
    refine integral_mono_ae (integrable_exp_incidentMeasure hg_nn hg_int hG hα r_m)
      (integrable_const (1 : ℝ)) ?_
    filter_upwards [ae_pos_of_incidentMeasure hg_int hG] with x hx
    change Real.exp (-Real.pi * r_m ^ 2 * α * g x) ≤ 1
    rw [Real.exp_le_one_iff]
    have hprod : 0 ≤ Real.pi * r_m ^ 2 * α * g x := by positivity
    linarith
  simpa using hle

/-- Upper bound `mobileDiskReliability Ω g α r_m ≤ 1` for almost-everywhere nonnegative integrable
`g` on `Ω` with `0 < totalEventRate Ω g` and `0 ≤ α`. -/
theorem mobileDiskReliability_le_one (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {α : ℝ} (hα : 0 ≤ α) (r_m : ℝ) : mobileDiskReliability Ω g α r_m ≤ 1 := by
  rw [mobileDiskReliability_def]
  have hle : (∫ _x, (0 : ℝ) ∂incidentMeasure Ω g) ≤
      ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α * g x) ∂incidentMeasure Ω g :=
    integral_mono (integrable_zero _ _ _)
      (integrable_exp_incidentMeasure hg_nn hg_int hG hα r_m)
      fun _ ↦ (Real.exp_pos _).le
  rw [integral_zero] at hle
  linarith

/-- At zero mobile fleet scale `α = 0`, `mobileDiskReliability` vanishes. -/
@[simp, grind =]
theorem mobileDiskReliability_zero_scale (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) (r_m : ℝ) :
    mobileDiskReliability Ω g 0 r_m = 0 := by
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  simp [mobileDiskReliability_def]

/-- At zero disk radius `r_m = 0`, `mobileDiskReliability` vanishes. -/
@[simp, grind =]
theorem mobileDiskReliability_zero_radius (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) (α : ℝ) :
    mobileDiskReliability Ω g α 0 = 0 := by
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  simp [mobileDiskReliability_def]

/-- Monotonicity of `mobileDiskReliability` in `α ≥ 0`. -/
theorem mobileDiskReliability_mono_scale (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (r_m : ℝ) :
    mobileDiskReliability Ω g α₁ r_m ≤ mobileDiskReliability Ω g α₂ r_m := by
  rw [mobileDiskReliability_def, mobileDiskReliability_def]
  have hle : ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α₂ * g x) ∂incidentMeasure Ω g ≤
      ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α₁ * g x) ∂incidentMeasure Ω g := by
    refine integral_mono_ae (integrable_exp_incidentMeasure hg_nn hg_int hG (hα₁.trans hα) r_m)
      (integrable_exp_incidentMeasure hg_nn hg_int hG hα₁ r_m) ?_
    filter_upwards [ae_pos_of_incidentMeasure hg_int hG] with x hx
    change Real.exp (-Real.pi * r_m ^ 2 * α₂ * g x) ≤ Real.exp (-Real.pi * r_m ^ 2 * α₁ * g x)
    rw [Real.exp_le_exp]
    have hc : 0 ≤ Real.pi * r_m ^ 2 * g x := by positivity
    nlinarith
  linarith

/-- Monotonicity of `mobileDiskReliability` in `r_m ≥ 0` for `α ≥ 0`. -/
theorem mobileDiskReliability_mono_radius (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g)
    {α : ℝ} (hα : 0 ≤ α) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    mobileDiskReliability Ω g α r₁ ≤ mobileDiskReliability Ω g α r₂ := by
  rw [mobileDiskReliability_def, mobileDiskReliability_def]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁ hr 2
  have hle : ∫ x, Real.exp (-Real.pi * r₂ ^ 2 * α * g x) ∂incidentMeasure Ω g ≤
      ∫ x, Real.exp (-Real.pi * r₁ ^ 2 * α * g x) ∂incidentMeasure Ω g := by
    refine integral_mono_ae (integrable_exp_incidentMeasure hg_nn hg_int hG hα r₂)
      (integrable_exp_incidentMeasure hg_nn hg_int hG hα r₁) ?_
    filter_upwards [ae_pos_of_incidentMeasure hg_int hG] with x hx
    change Real.exp (-Real.pi * r₂ ^ 2 * α * g x) ≤ Real.exp (-Real.pi * r₁ ^ 2 * α * g x)
    rw [Real.exp_le_exp]
    have hc : 0 ≤ Real.pi * α * g x := by positivity
    nlinarith
  linarith

/-- Exponential convergence of $1 - \exp(-\pi r_m^2 \alpha \overline{g}_*)$ to `1` as
$\alpha \to \infty$ (`Filter.atTop`). -/
theorem tendsto_jensenUpperBound_atTop (hΩ : volume Ω ≠ ∞)
    (hg_int : IntegrableOn g Ω volume) (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hG : 0 < totalEventRate Ω g) {r_m : ℝ} (hr : 0 < r_m) :
    Tendsto (fun α ↦ 1 - Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g))
      atTop (𝓝 1) := by
  have hsb : 0 < sizeBiasedMeanIntensity Ω g := sizeBiasedMeanIntensity_pos hΩ hg_int hg_sq hG
  have hc : -Real.pi * r_m ^ 2 * sizeBiasedMeanIntensity Ω g < 0 := by
    have hp : 0 < Real.pi * r_m ^ 2 * sizeBiasedMeanIntensity Ω g := by positivity
    linarith
  have hbot := tendsto_id.const_mul_atTop_of_neg hc
  have hexp : Tendsto (fun α ↦ Real.exp (-Real.pi * r_m ^ 2 * α * sizeBiasedMeanIntensity Ω g))
      atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hbot).congr fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]; congr 1; ring
  simpa using tendsto_const_nhds.sub hexp

/-- Convergence of `mobileDiskReliability Ω g α r_m` to `1` as `α → ∞` (`Filter.atTop`). -/
theorem tendsto_mobileDiskReliability_atTop (hg_nn : 0 ≤ᵐ[volume.restrict Ω] g)
    (hg_int : IntegrableOn g Ω volume) (hG : 0 < totalEventRate Ω g) {r_m : ℝ} (hr : 0 < r_m) :
    Tendsto (fun α ↦ mobileDiskReliability Ω g α r_m) atTop (𝓝 1) := by
  let μ := incidentMeasure Ω g
  let := isProbabilityMeasure_incidentMeasure hg_nn hg_int hG
  have hg_meas : AEStronglyMeasurable g μ :=
    hg_int.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hint_lim : Tendsto (fun α : ℝ ↦ ∫ x, Real.exp (-Real.pi * r_m ^ 2 * α * g x) ∂μ)
      atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · exact Eventually.of_forall fun α ↦
        Real.continuous_exp.comp_aestronglyMeasurable (hg_meas.const_mul (-Real.pi * r_m ^ 2 * α))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
      filter_upwards [ae_pos_of_incidentMeasure hg_int hG] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hprod : 0 ≤ Real.pi * r_m ^ 2 * α * g x := by positivity
      linarith
    · filter_upwards [ae_pos_of_incidentMeasure hg_int hG] with x hx
      have hc : -Real.pi * r_m ^ 2 * g x < 0 := by
        have hp : 0 < Real.pi * r_m ^ 2 * g x := by positivity
        linarith
      exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)).congr fun _ ↦ by
        dsimp only [Function.comp_apply, id_eq]; congr 1; ring
  rw [integral_zero] at hint_lim
  simpa [mobileDiskReliability_def, μ] using tendsto_const_nhds.sub hint_lim

end Reliability

/-! ### 7. Concrete non-degenerate two-zone planar benchmark on $[0, 1]^2$ -/

/-- Non-constant positive two-zone event intensity on `EuclideanSpace ℝ (Fin 2)` taking value `4`
on `x 0 ≤ 1 / 2` and `1` on `1 / 2 < x 0`. -/
def twoZoneIntensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 ≤ 1 / 2 then 4 else 1

/-- Definitional equation for `twoZoneIntensity`. -/
theorem twoZoneIntensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoZoneIntensity x = if x 0 ≤ 1 / 2 then 4 else 1 := by rfl

private def leftHalfUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) 1}

private def rightHalfUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

private lemma measurableSet_leftHalfUnitSquare : MeasurableSet leftHalfUnitSquare :=
  (measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)

private lemma measurableSet_rightHalfUnitSquare : MeasurableSet rightHalfUnitSquare :=
  (measurableSet_Ioc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)

private lemma disjoint_halves_unitSquare : Disjoint leftHalfUnitSquare rightHalfUnitSquare :=
  Set.disjoint_left.mpr fun _ hxL hxR ↦ not_lt_of_ge hxL.1.2 hxR.1.1

private lemma union_halves_eq_unitCube :
    leftHalfUnitSquare ∪ rightHalfUnitSquare = EuclideanSpace.unitCube 2 := by
  ext x
  simp only [mem_union, leftHalfUnitSquare, rightHalfUnitSquare, mem_ofPred_eq,
    EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two, Fin.isValue]
  constructor
  · rintro (⟨⟨h0a, h0b⟩, h1⟩ | ⟨⟨h0a, h0b⟩, h1⟩)
    · exact ⟨⟨h0a, h0b.trans (by norm_num)⟩, h1⟩
    · exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h0a.le, h0b⟩, h1⟩
  · rintro ⟨⟨h0a, h0b⟩, h1⟩
    by_cases hle : x 0 ≤ 1 / 2
    · exact Or.inl ⟨⟨h0a, hle⟩, h1⟩
    · push Not at hle; exact Or.inr ⟨⟨hle, h0b⟩, h1⟩

private lemma volume_rect_fin_two {s₀ s₁ : Set ℝ} (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 0 ∈ s₀ ∧ x 1 ∈ s₁} =
      volume s₀ * volume s₁ := by
  let rect : Set (Fin 2 → ℝ) := Set.univ.pi ![s₀, s₁]
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} := by
    ext x; simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨hs₀, hs₁⟩)
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi, Fin.prod_univ_two]; rfl

private lemma volume_leftHalfUnitSquare : volume leftHalfUnitSquare = ENNReal.ofReal (1 / 2) := by
  change volume {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) 1} = _
  rw [volume_rect_fin_two measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
  norm_num

private lemma volume_rightHalfUnitSquare :
    volume rightHalfUnitSquare = ENNReal.ofReal (1 / 2) := by
  change volume {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Ioc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} = _
  rw [volume_rect_fin_two measurableSet_Ioc measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc]
  norm_num

private lemma integrableOn_and_setIntegral_twoZone {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {c₁ c₂ : ℝ} (hL : ∀ x ∈ leftHalfUnitSquare, F x = c₁)
    (hR : ∀ x ∈ rightHalfUnitSquare, F x = c₂) :
    IntegrableOn F (EuclideanSpace.unitCube 2) volume ∧
      (∫ x in EuclideanSpace.unitCube 2, F x) = (c₁ + c₂) / 2 := by
  have hvolL : volume leftHalfUnitSquare < ∞ :=
    volume_leftHalfUnitSquare ▸ ENNReal.ofReal_lt_top
  have hvolR : volume rightHalfUnitSquare < ∞ :=
    volume_rightHalfUnitSquare ▸ ENNReal.ofReal_lt_top
  have haeL : F =ᵐ[volume.restrict leftHalfUnitSquare] fun _ ↦ c₁ :=
    (ae_restrict_iff' measurableSet_leftHalfUnitSquare).mpr (ae_of_all _ hL)
  have haeR : F =ᵐ[volume.restrict rightHalfUnitSquare] fun _ ↦ c₂ :=
    (ae_restrict_iff' measurableSet_rightHalfUnitSquare).mpr (ae_of_all _ hR)
  have hintL : IntegrableOn F leftHalfUnitSquare volume := by
    let := isFiniteMeasure_restrict.mpr hvolL.ne
    exact (integrable_const c₁).congr haeL.symm
  have hintR : IntegrableOn F rightHalfUnitSquare volume := by
    let := isFiniteMeasure_restrict.mpr hvolR.ne
    exact (integrable_const c₂).congr haeR.symm
  rw [← union_halves_eq_unitCube]
  refine ⟨hintL.union hintR, ?_⟩
  rw [setIntegral_union disjoint_halves_unitSquare measurableSet_rightHalfUnitSquare hintL hintR,
    integral_congr_ae haeL, integral_congr_ae haeR, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def, volume_leftHalfUnitSquare,
    volume_rightHalfUnitSquare, ENNReal.toReal_ofReal (by norm_num)]
  ring

private lemma twoZoneIntensity_of_left {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ leftHalfUnitSquare) : twoZoneIntensity x = 4 := by
  rw [twoZoneIntensity_def]
  split_ifs with hle
  · rfl
  · exact absurd hx.1.2 hle

private lemma twoZoneIntensity_of_right {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rightHalfUnitSquare) : twoZoneIntensity x = 1 := by
  rw [twoZoneIntensity_def]
  split_ifs with hle
  · linarith [hx.1.1]
  · rfl

/-- **Joint intended-domain benchmark witness on $[0, 1]^2$.** On `EuclideanSpace.unitCube 2`,
`twoZoneIntensity` simultaneously satisfies every standing hypothesis of the spatial AED model with
`totalEventRate = 5 / 2`, `spatialConcentrationFactor = 3 / √10 < 1`, and
`sizeBiasedMeanIntensity = 17 / 5 > 5 / 2`, and exhibits both strict nearest-distance reduction and
strict Jensen reliability gap for all `N > 0` and `r_m > 0`. -/
theorem twoZoneIntensity_benchmark :
    let Ω := EuclideanSpace.unitCube 2
    volume Ω ≠ ∞ ∧
      0 < regionArea Ω ∧
      (∀ x, 0 < twoZoneIntensity x) ∧
      IntegrableOn twoZoneIntensity Ω volume ∧
      IntegrableOn (fun x ↦ twoZoneIntensity x ^ 2) Ω volume ∧
      totalEventRate Ω twoZoneIntensity = 5 / 2 ∧
      spatialConcentrationFactor Ω twoZoneIntensity = 3 / Real.sqrt 10 ∧
      spatialConcentrationFactor Ω twoZoneIntensity < 1 ∧
      sizeBiasedMeanIntensity Ω twoZoneIntensity = 17 / 5 ∧
      totalEventRate Ω twoZoneIntensity / regionArea Ω <
        sizeBiasedMeanIntensity Ω twoZoneIntensity ∧
      ∀ {N r_m : ℝ}, 0 < N → 0 < r_m →
        proportionalMeanNearestDist Ω twoZoneIntensity N <
            uniformMeanNearestDist Ω twoZoneIntensity N ∧
          mobileDiskReliability Ω twoZoneIntensity
              (proportionalScale Ω twoZoneIntensity N) r_m <
            1 - Real.exp (-Real.pi * r_m ^ 2 *
              proportionalScale Ω twoZoneIntensity N *
                sizeBiasedMeanIntensity Ω twoZoneIntensity) := by
  dsimp only
  let Ω := EuclideanSpace.unitCube 2
  have hvol : volume Ω ≠ ∞ := by simp [Ω]
  have hA_eq : regionArea Ω = 1 := regionArea_unitCube
  have hA : 0 < regionArea Ω := by rw [hA_eq]; norm_num
  have hpos : ∀ x, 0 < twoZoneIntensity x := fun x ↦ by
    rw [twoZoneIntensity_def]; split_ifs <;> norm_num
  have hg_nn : 0 ≤ᵐ[volume.restrict Ω] twoZoneIntensity := ae_of_all _ fun x ↦ (hpos x).le
  have hg_eval := integrableOn_and_setIntegral_twoZone (F := twoZoneIntensity) (c₁ := 4) (c₂ := 1)
    (fun _ hx ↦ twoZoneIntensity_of_left hx) (fun _ hx ↦ twoZoneIntensity_of_right hx)
  have hg_int : IntegrableOn twoZoneIntensity Ω volume := hg_eval.1
  have hG_eq : totalEventRate Ω twoZoneIntensity = 5 / 2 := by
    rw [totalEventRate_def, hg_eval.2]; norm_num
  have hG : 0 < totalEventRate Ω twoZoneIntensity := by rw [hG_eq]; norm_num
  have hsqrt_eval := integrableOn_and_setIntegral_twoZone
    (F := fun x ↦ Real.sqrt (twoZoneIntensity x)) (c₁ := 2) (c₂ := 1)
    (fun _ hx ↦ by
      rw [twoZoneIntensity_of_left hx, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
    (fun _ hx ↦ by simp [twoZoneIntensity_of_right hx])
  have hscf_eq : spatialConcentrationFactor Ω twoZoneIntensity = 3 / Real.sqrt 10 := by
    rw [spatialConcentrationFactor_def, hsqrt_eval.2, hG_eq, hA_eq, mul_one,
      show (5 / 2 : ℝ) = 10 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    have hs10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs10]; ring
  have hscf_lt : spatialConcentrationFactor Ω twoZoneIntensity < 1 := by
    rw [hscf_eq, div_lt_one (Real.sqrt_pos.mpr (by norm_num)),
      show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_eval := integrableOn_and_setIntegral_twoZone
    (F := fun x ↦ twoZoneIntensity x ^ 2) (c₁ := 16) (c₂ := 1)
    (fun _ hx ↦ by rw [twoZoneIntensity_of_left hx]; norm_num)
    (fun _ hx ↦ by rw [twoZoneIntensity_of_right hx]; norm_num)
  have hg_sq : IntegrableOn (fun x ↦ twoZoneIntensity x ^ 2) Ω volume := hsq_eval.1
  have hsb_eq : sizeBiasedMeanIntensity Ω twoZoneIntensity = 17 / 5 := by
    rw [sizeBiasedMeanIntensity_def, hG_eq, hsq_eval.2]; norm_num
  have hsb_gt : totalEventRate Ω twoZoneIntensity / regionArea Ω <
      sizeBiasedMeanIntensity Ω twoZoneIntensity := by
    rw [hG_eq, hA_eq, hsb_eq]; norm_num
  have hnot_const : ¬ (twoZoneIntensity =ᵐ[volume.restrict Ω]
      fun _ ↦ totalEventRate Ω twoZoneIntensity / regionArea Ω) :=
    (mean_lt_sizeBiasedMeanIntensity_iff hA hg_int hg_sq hG).mp hsb_gt
  have hnot_inc_const : ¬ (twoZoneIntensity =ᵐ[incidentMeasure Ω twoZoneIntensity]
      fun _ ↦ sizeBiasedMeanIntensity Ω twoZoneIntensity) := by
    intro hae_inc
    change ∀ᵐ x ∂incidentMeasure Ω twoZoneIntensity,
      twoZoneIntensity x = sizeBiasedMeanIntensity Ω twoZoneIntensity at hae_inc
    rw [incidentMeasure_def, ae_withDensity_iff' (aemeasurable_incidentDensity hg_int)] at hae_inc
    have hae_vol : twoZoneIntensity =ᵐ[volume.restrict Ω]
        fun _ ↦ sizeBiasedMeanIntensity Ω twoZoneIntensity := by
      filter_upwards [hae_inc] with x hx
      exact hx (ENNReal.ofReal_pos.mpr (div_pos (hpos x) hG)).ne'
    have hint_eq : totalEventRate Ω twoZoneIntensity =
        sizeBiasedMeanIntensity Ω twoZoneIntensity * regionArea Ω := by
      rw [totalEventRate_def, integral_congr_ae hae_vol, ← totalEventRate_def,
        totalEventRate_const hvol]
    rw [hG_eq, hsb_eq, hA_eq] at hint_eq
    norm_num at hint_eq
  refine ⟨hvol, hA, hpos, hg_int, hg_sq, hG_eq, hscf_eq, hscf_lt, hsb_eq, hsb_gt, ?_⟩
  intro N r_m hN hr
  exact ⟨(proportionalMeanNearestDist_lt_uniformMeanNearestDist_iff hA hg_nn hg_int hG hN).mpr
    hnot_const, (mobileDiskReliability_lt_jensen_iff hg_nn hg_int hg_sq hG
      (proportionalScale_pos hG hN) hr).mpr hnot_inc_const⟩

end Papers.arxiv_2608_23810
