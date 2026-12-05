module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aanjaneya Kumar, James Holehouse,
   "Branching under First-Passage Resetting", arXiv:2605.16693 (v1),
   https://arxiv.org/abs/2605.16693v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_16693/README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_16693.RenewalAndLaplace
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

/-!
# Drift-Diffusion, Multi-State Erlang, and Gamma First-Passage Clocks

Formalization of the continuous-state drift-diffusion first-passage clock and the discrete-state
unidirectional Erlang / continuous Gamma clock models of Kumar and Holehouse, "Branching under
First-Passage Resetting" (`arXiv:2605.16693v1`, Main Text Fig. 2(b) and Supplemental Material
Sections S1.1--S1.2), using standard Lean axioms:

1. **Drift-diffusion clock**: scaling reduction (`levelPassageTime_driftDiffusion_eq`),
   deterministic `D = 0` hitting time (`levelPassageTime_driftedBrownian_zero_volatility`),
   almost-sure finiteness (`prob_levelPassageTime_driftDiffusion_lt_top`), Inverse Gaussian law
   (`hasLaw_levelPassageTime_driftDiffusion`) and density (`driftDiffusionFPTDensity_eq`), moments
   (`driftDiffusion_mean_eq`, `driftDiffusion_variance_eq`, `driftDiffusion_cvSq_eq`), Laplace
   transform (`driftDiffusion_laplaceTransform`), closed-form Euler–Lotka growth rate
   (`driftDiffusionFixedGrowth`, `driftDiffusion_fixedYield_eulerLotka_iff`,
   `driftDiffusion_fixedYield_unique_nonneg`), strict monotonicity in `D` and `CV²`
   (`driftDiffusion_fixedYield_strictMono_D`, `driftDiffusion_fixedYield_strictMono_cvSq`),
   deterministic `D → 0⁺` limit (`driftDiffusion_fixedYield_det_limit`), and concrete Wiener-space
   witness (`exists_gluedWiener_driftDiffusion_witness`).
2. **Multi-state Erlang and Gamma clocks**: exponential-Gamma bridge
   (`expMeasure_eq_gammaMeasure_one`), `L`-stage Erlang sum (`hasLaw_erlangSum`), densities
   (`erlangPDF_eq`, `gammaClockPDF_scale_eq`), Gamma moments and Laplace transform
   (`gammaClock_mean_eq`, `gammaClock_variance_eq`, `gammaClock_cvSq_eq`,
   `gammaClock_laplaceTransform`), Erlang specializations (`erlangClock_mean_eq`,
   `erlangClock_variance_eq`, `erlangClock_cvSq_eq`, `erlangClock_laplaceTransform`), closed-form
   growth rates (`gammaClockGrowthRate`, `gammaClock_fixedYield_eulerLotka_iff`,
   `erlang_fixedYield_eq_gammaClock`, `erlang_fixedYield_eulerLotka_iff`), strict monotonicity in
   `CV²` and anti-monotonicity in `L` (`gammaClock_strictMono_cvSq`, `erlang_strictAntiOn_L`),
   deterministic limits (`gammaClock_det_limit`, `erlang_det_limit`), matched `(μ, CV²)` hierarchy
   (`driftDiffusion_lt_gammaClock_of_one_lt_m`, `matchedUnitMean_clock_comparison`), and product
   witness (`exists_erlang_product_witness`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_16693

open Filter LaplaceTransform MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal NNReal

/-! ### 1. Drift-diffusion first-passage clock -/
section DriftDiffusionClock

/-- Positive-volatility scaling invariance of `levelPassageTime` for linearly drifted Brownian
motion: hitting `L` for `driftedBrownian μ σ W` (`σ > 0`) coincides pathwise with hitting `L / σ`
for unit-volatility `driftedBrownian (μ / σ) 1 W`. -/
theorem levelPassageTime_driftedBrownian_div {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (L : ℝ) : levelPassageTime (driftedBrownian μ σ W) L =
      levelPassageTime (driftedBrownian (μ / σ) 1 W) (L / σ) := by
  classical
  ext ω; have hset : {t : ℝ≥0 | 0 ≤ t ∧ driftedBrownian μ σ W t ω ∈ Ici L} =
      {t : ℝ≥0 | 0 ≤ t ∧ driftedBrownian (μ / σ) 1 W t ω ∈ Ici (L / σ)} := by
    ext t; simp only [mem_ofPred_eq, mem_Ici, zero_le, true_and, driftedBrownian_apply, one_mul]
    rw [div_le_iff₀ hσ, show (μ / σ * (t : ℝ) + W t ω) * σ = μ * (t : ℝ) + σ * W t ω from by
      field_simp [hσ.ne']]
  rw [levelPassageTime_def, levelPassageTime_def, hittingAfter_def, hittingAfter_def]; dsimp only
  have hex : (∃ t, 0 ≤ t ∧ driftedBrownian μ σ W t ω ∈ Ici L) ↔
      ∃ t, 0 ≤ t ∧ driftedBrownian (μ / σ) 1 W t ω ∈ Ici (L / σ) :=
    ⟨fun ⟨t, ht⟩ ↦ ⟨t, (Set.ext_iff.mp hset t).mp ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, (Set.ext_iff.mp hset t).mpr ht⟩⟩
  by_cases h : ∃ t, 0 ≤ t ∧ driftedBrownian (μ / σ) 1 W t ω ∈ Ici (L / σ)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hex.mpr h) hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h hc, hset]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd (hex.mp hc) h,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
/-- Scaling reduction of `dx(t) = v_d dt + √(2 D) dW_t` (`D > 0`) to unit-volatility drifted
Brownian motion with drift `v_d / √(2 D)` and threshold `L / √(2 D)`. -/
theorem levelPassageTime_driftDiffusion_eq {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (v_d : ℝ) {D : ℝ}
    (hD : 0 < D) (L : ℝ) : levelPassageTime (driftedBrownian v_d (√(2 * D)) W) L =
      levelPassageTime (driftedBrownian (v_d / √(2 * D)) 1 W) (L / √(2 * D)) :=
  levelPassageTime_driftedBrownian_div W v_d (Real.sqrt_pos.mpr (by positivity)) L
/-- Deterministic `D = 0` clock: for `v_d, L > 0`, `driftedBrownian v_d 0 W` hits `L` at
`L / v_d`. -/
theorem levelPassageTime_driftedBrownian_zero_volatility {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {L v_d : ℝ} (hL : 0 < L) (hv : 0 < v_d) (ω : Ω) :
    levelPassageTime (driftedBrownian v_d 0 W) L ω = ((L / v_d).toNNReal : WithTop ℝ≥0) ∧
      (((levelPassageTime (driftedBrownian v_d 0 W) L ω).untopD 0 : ℝ≥0) : ℝ) = L / v_d := by
  classical
  let u : ℝ≥0 := (L / v_d).toNNReal
  have hu_coe : (u : ℝ) = L / v_d := Real.coe_toNNReal _ (div_pos hL hv).le
  have hset : {t : ℝ≥0 | 0 ≤ t ∧ driftedBrownian v_d 0 W t ω ∈ Ici L} = Ici u := by
    ext t; simp only [mem_ofPred_eq, mem_Ici, zero_le, true_and, driftedBrownian_apply, zero_mul,
      add_zero, ← NNReal.coe_le_coe, hu_coe, div_le_iff₀ hv, mul_comm v_d]
  have hex : ∃ t : ℝ≥0, 0 ≤ t ∧ driftedBrownian v_d 0 W t ω ∈ Ici L :=
    ⟨u, (Set.ext_iff.mp hset u).mpr (mem_Ici.mpr le_rfl)⟩
  have hτ : levelPassageTime (driftedBrownian v_d 0 W) L ω = (u : WithTop ℝ≥0) := by
    rw [levelPassageTime_def, hittingAfter_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hex hc, hset, csInf_Ici]
  exact ⟨hτ, by rw [hτ]; exact hu_coe⟩
/-- Almost-sure finiteness of the drift-diffusion first-passage time (`v_d ≥ 0`, `D, L > 0`). -/
theorem prob_levelPassageTime_driftDiffusion_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {v_d : ℝ} (hv : 0 ≤ v_d) {D : ℝ} (hD : 0 < D) {L : ℝ} (hL : 0 < L) :
    P {ω | levelPassageTime (driftedBrownian v_d (√(2 * D)) W) L ω < ⊤} = 1 := by
  have hσ : 0 < √(2 * D) := Real.sqrt_pos.mpr (by positivity)
  rw [levelPassageTime_driftDiffusion_eq W v_d hD L]
  exact hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0
    (div_nonneg hv hσ.le) (div_pos hL hσ)
/-- **Inverse Gaussian first-passage law for the drift-diffusion clock** (`v_d, D, L > 0`). -/
theorem hasLaw_levelPassageTime_driftDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {v_d : ℝ} (hv : 0 < v_d) {D : ℝ} (hD : 0 < D) {L : ℝ} (hL : 0 < L) :
    HasLaw
      (fun ω ↦ (((levelPassageTime (driftedBrownian v_d (√(2 * D)) W) L ω).untopD 0 : ℝ≥0) : ℝ))
      (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) P := by
  have hσ : 0 < √(2 * D) := Real.sqrt_pos.mpr (by positivity)
  have hlaw := hW.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hcont h0
    (div_pos hv hσ) (div_pos hL hσ)
  have hshape : (L / √(2 * D)) ^ 2 = L ^ 2 / (2 * D) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  rw [show (L / √(2 * D)) / (v_d / √(2 * D)) = L / v_d by field_simp [hσ.ne'], hshape] at hlaw
  simpa only [levelPassageTime_driftDiffusion_eq W v_d hD L] using hlaw
/-- Explicit drift-diffusion first-passage density formula for `L, v_d, D, t > 0`. -/
theorem driftDiffusionFPTDensity_eq {L v_d D t : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D)
    (ht : 0 < t) : inverseGaussianPDFReal (L / v_d) (L ^ 2 / (2 * D)) t =
      (L / √(4 * Real.pi * D * t ^ 3)) * Real.exp (-((L - v_d * t) ^ 2) / (4 * D * t)) := by
  rw [inverseGaussianPDFReal_of_pos (div_pos hL hv)
    (div_pos (sq_pos_of_pos hL) (by positivity)) ht]
  have hpref : √((L ^ 2 / (2 * D)) / (2 * Real.pi * t ^ 3)) = L / √(4 * Real.pi * D * t ^ 3) := by
    rw [show (L ^ 2 / (2 * D)) / (2 * Real.pi * t ^ 3) = L ^ 2 / (4 * Real.pi * D * t ^ 3) from by
      field_simp [hD.ne', ht.ne']; ring, Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]
  rw [hpref, show -((L ^ 2 / (2 * D)) * (t - L / v_d) ^ 2) / (2 * (L / v_d) ^ 2 * t) =
    -((L - v_d * t) ^ 2) / (4 * D * t) from by field_simp [hL.ne', hv.ne', hD.ne', ht.ne']; ring]
/-- Mean first-passage time `⟨T_L⟩ = L / v_d` of the drift-diffusion clock. -/
theorem driftDiffusion_mean_eq {L v_d D : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) :
    ∫ t, t ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)) = L / v_d :=
  integral_id_inverseGaussianMeasure (div_pos hL hv) (div_pos (sq_pos_of_pos hL) (by positivity))
/-- Variance `Var(T_L) = 2 D L / v_d^3` of the drift-diffusion first-passage time. -/
theorem driftDiffusion_variance_eq {L v_d D : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) :
    variance id (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) = 2 * D * L / v_d ^ 3 := by
  rw [variance_id_inverseGaussianMeasure (div_pos hL hv)
    (div_pos (sq_pos_of_pos hL) (by positivity))]; field_simp [hL.ne', hv.ne', hD.ne']
/-- Squared coefficient of variation `CV² = 2 D / (L v_d)` of the drift-diffusion clock. -/
theorem driftDiffusion_cvSq_eq {L v_d D : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) :
    variance id (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) /
        (∫ t, t ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) ^ 2 = 2 * D / (L * v_d) := by
  rw [driftDiffusion_variance_eq hL hv hD, driftDiffusion_mean_eq hL hv hD]
  field_simp [hL.ne', hv.ne']
private lemma driftDiffusion_crit_eq {L v_d D : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) :
    (L ^ 2 / (2 * D)) / (2 * (L / v_d) ^ 2) = v_d ^ 2 / (4 * D) := by
  field_simp [hL.ne', hv.ne', hD.ne']; ring
/-- Exact integrability domain `s ≥ -(v_d^2 / (4 D))` of the drift-diffusion Laplace transform. -/
theorem integrable_exp_neg_driftDiffusion_iff {L v_d D s : ℝ} (hL : 0 < L) (hv : 0 < v_d)
    (hD : 0 < D) :
    Integrable (fun t ↦ Real.exp (-s * t)) (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) ↔
      -(v_d ^ 2 / (4 * D)) ≤ s := by
  rw [integrable_exp_mul_inverseGaussianMeasure_iff (div_pos hL hv)
    (div_pos (sq_pos_of_pos hL) (by positivity)), driftDiffusion_crit_eq hL hv hD]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- **Laplace transform of the drift-diffusion first-passage law** (`s ≥ -(v_d^2 / (4 D))`). -/
theorem driftDiffusion_laplaceTransform {L v_d D s : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D)
    (hs : -(v_d ^ 2 / (4 * D)) ≤ s) :
    Integrable (fun t ↦ Real.exp (-s * t)) (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) ∧
      ∫ t, Real.exp (-s * t) ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)) =
        Real.exp ((L / (2 * D)) * (v_d - √(v_d ^ 2 + 4 * D * s))) := by
  have ht : -s ≤ (L ^ 2 / (2 * D)) / (2 * (L / v_d) ^ 2) := by
    rw [driftDiffusion_crit_eq hL hv hD]; linarith
  refine ⟨(integrable_exp_neg_driftDiffusion_iff hL hv hD).mpr hs, ?_⟩
  have hmgf := mgf_id_inverseGaussianMeasure (div_pos hL hv)
    (div_pos (sq_pos_of_pos hL) (by positivity)) ht
  change (∫ t, Real.exp (-s * t) ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) = _ at hmgf
  rw [hmgf]; congr 1
  have hrad : 1 - 2 * (L / v_d) ^ 2 * (-s) / (L ^ 2 / (2 * D)) =
      (v_d ^ 2 + 4 * D * s) / v_d ^ 2 := by field_simp [hL.ne', hv.ne', hD.ne']; ring
  have h4D : 0 < 4 * D := by positivity
  have hnn : 0 ≤ v_d ^ 2 + 4 * D * s := by
    nlinarith [neg_le_iff_add_nonneg.mp hs, div_mul_cancel₀ (v_d ^ 2) h4D.ne']
  rw [hrad, Real.sqrt_div hnn, Real.sqrt_sq hv.le]; field_simp [hL.ne', hv.ne', hD.ne']
/-- Bridge from `realLaplaceTransform` of `inverseGaussianPDFReal` to `inverseGaussianMeasure`. -/
theorem realLaplaceTransform_driftDiffusionFPTDensity {L v_d D s : ℝ} (hL : 0 < L) (hv : 0 < v_d)
    (hD : 0 < D) (hs : -(v_d ^ 2 / (4 * D)) ≤ s) :
    realLaplaceTransform (inverseGaussianPDFReal (L / v_d) (L ^ 2 / (2 * D))) s =
      Real.exp ((L / (2 * D)) * (v_d - √(v_d ^ 2 + 4 * D * s))) := by
  rw [realLaplaceTransform_def, ← (driftDiffusion_laplaceTransform hL hv hD hs).2,
    integral_inverseGaussianMeasure_eq, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only; by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht), smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem (mem_Ioi.not.mpr ht),
      inverseGaussianPDFReal_of_nonpos (not_lt.mp ht), zero_smul]
/-- Closed-form fixed-yield Euler–Lotka growth rate `(v_d / L) * ln m + (D / L^2) * (ln m)^2`. -/
def driftDiffusionFixedGrowth (L v_d D m : ℝ) : ℝ :=
  (v_d / L) * Real.log m + (D / L ^ 2) * (Real.log m) ^ 2
/-- Unapplied definitional unfolding of `driftDiffusionFixedGrowth`. -/
theorem driftDiffusionFixedGrowth_def : driftDiffusionFixedGrowth =
    fun L v_d D m ↦ (v_d / L) * Real.log m + (D / L ^ 2) * (Real.log m) ^ 2 := by rfl
/-- Pointwise evaluation of `driftDiffusionFixedGrowth`. -/
@[simp, grind =]
theorem driftDiffusionFixedGrowth_apply (L v_d D m : ℝ) : driftDiffusionFixedGrowth L v_d D m =
    (v_d / L) * Real.log m + (D / L ^ 2) * (Real.log m) ^ 2 := by rfl
/-- `driftDiffusionFixedGrowth L v_d D m` lies in `[-(v_d^2 / (4 D)), ∞)` (`L ≠ 0`, `D > 0`). -/
theorem neg_critical_le_driftDiffusionFixedGrowth {L D : ℝ} (hL : L ≠ 0) (hD : 0 < D)
    (v_d m : ℝ) : -(v_d ^ 2 / (4 * D)) ≤ driftDiffusionFixedGrowth L v_d D m := by
  rw [driftDiffusionFixedGrowth_apply, neg_le_iff_add_nonneg]
  have h4D : 0 < 4 * D := by positivity
  have hsq : (v_d / L) * Real.log m + (D / L ^ 2) * (Real.log m) ^ 2 + v_d ^ 2 / (4 * D) =
      (v_d + (2 * D / L) * Real.log m) ^ 2 / (4 * D) := by field_simp [hL, h4D.ne']; ring
  exact hsq ▸ div_nonneg (sq_nonneg _) h4D.le
/-- **Closed-form Euler–Lotka equivalence for the drift-diffusion clock** (`L, v_d, D, m > 0`,
`lam ≥ -(v_d^2 / (4 D))`). -/
theorem driftDiffusion_fixedYield_eulerLotka_iff {L v_d D m lam : ℝ} (hL : 0 < L) (hv : 0 < v_d)
    (hD : 0 < D) (hm : 0 < m) (hlam : -(v_d ^ 2 / (4 * D)) ≤ lam) :
    m * ∫ t, Real.exp (-lam * t) ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)) = 1 ↔
      Real.exp (-(L * v_d) / (2 * D)) ≤ m ∧ lam = driftDiffusionFixedGrowth L v_d D m := by
  rw [(driftDiffusion_laplaceTransform hL hv hD hlam).2]
  have h4D : 0 < 4 * D := by positivity
  have hrad_nn : 0 ≤ v_d ^ 2 + 4 * D * lam := by
    nlinarith [neg_le_iff_add_nonneg.mp hlam, div_mul_cancel₀ (v_d ^ 2) h4D.ne']
  have hthresh_iff :
      Real.exp (-(L * v_d) / (2 * D)) ≤ m ↔ 0 ≤ v_d + (2 * D / L) * Real.log m := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) hm, Real.log_exp]
    have h2 : L * (v_d + (2 * D / L) * Real.log m) = L * v_d + 2 * D * Real.log m := by
      field_simp [hL.ne']
    constructor <;> intro h
    · have := (div_le_iff₀ (show (0 : ℝ) < 2 * D by positivity)).mp h
      exact nonneg_of_mul_nonneg_right (h2 ▸ by linarith) hL
    · rw [div_le_iff₀ (show (0 : ℝ) < 2 * D by positivity)]; linarith [mul_nonneg hL.le h]
  constructor
  · intro hel
    have hexp_eq : Real.exp ((L / (2 * D)) * (v_d - √(v_d ^ 2 + 4 * D * lam))) = m⁻¹ := by
      simpa [hm.ne'] using congrArg (m⁻¹ * ·) hel
    have hlog := congrArg Real.log hexp_eq; rw [Real.log_exp, Real.log_inv] at hlog
    have h2 : v_d - √(v_d ^ 2 + 4 * D * lam) = -(2 * D / L) * Real.log m := by
      apply mul_left_cancel₀ (div_pos hL (show (0 : ℝ) < 2 * D by positivity)).ne'
      rw [hlog]; field_simp [hL.ne', hD.ne']
    have hsqrt_eq : √(v_d ^ 2 + 4 * D * lam) = v_d + (2 * D / L) * Real.log m := by linarith
    refine ⟨hthresh_iff.mpr (hsqrt_eq ▸ Real.sqrt_nonneg _), ?_⟩
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rw [Real.sq_sqrt hrad_nn] at hsq; rw [driftDiffusionFixedGrowth_apply]
    apply mul_left_cancel₀ h4D.ne'
    have hpoly : (v_d + (2 * D / L) * Real.log m) ^ 2 - v_d ^ 2 =
        4 * D * ((v_d / L) * Real.log m + (D / L ^ 2) * (Real.log m) ^ 2) := by
      field_simp [hL.ne']; ring
    linarith
  · rintro ⟨hthresh, rfl⟩
    have hsq : v_d ^ 2 + 4 * D * driftDiffusionFixedGrowth L v_d D m =
        (v_d + (2 * D / L) * Real.log m) ^ 2 := by
      rw [driftDiffusionFixedGrowth_apply]; field_simp [hL.ne']; ring
    rw [hsq, Real.sqrt_sq (hthresh_iff.mp hthresh),
      show (L / (2 * D)) * (v_d - (v_d + (2 * D / L) * Real.log m)) = -Real.log m from by
        field_simp [hL.ne', hD.ne']; ring,
      Real.exp_neg, Real.exp_log hm, mul_inv_cancel₀ hm.ne']
/-- Connection to `existsUnique_fixedYieldEulerLotka` and `fixedYield_jensen_lower_bound` for
`1 ≤ m`: `driftDiffusionFixedGrowth L v_d D m` is the unique nonnegative Euler–Lotka root. -/
theorem driftDiffusion_fixedYield_unique_nonneg {L v_d D m : ℝ} (hL : 0 < L) (hv : 0 < v_d)
    (hD : 0 < D) (hm : 1 ≤ m) : 0 ≤ driftDiffusionFixedGrowth L v_d D m ∧
      (v_d / L) * Real.log m ≤ driftDiffusionFixedGrowth L v_d D m ∧
      (∀ lam : ℝ, 0 ≤ lam →
        (m * ∫ t, Real.exp (-lam * t) ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)) = 1 ↔
          lam = driftDiffusionFixedGrowth L v_d D m)) := by
  let ν := inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_inverseGaussianMeasure (div_pos hL hv)
    (div_pos (sq_pos_of_pos hL) (by positivity))
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hthresh : Real.exp (-(L * v_d) / (2 * D)) ≤ m :=
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos hL hv).le) (by positivity))).trans hm
  have hroot_crit := neg_critical_le_driftDiffusionFixedGrowth hL.ne' hD v_d m
  have hroot_sol : m * ∫ t, Real.exp (-driftDiffusionFixedGrowth L v_d D m * t) ∂ν = 1 :=
    (driftDiffusion_fixedYield_eulerLotka_iff hL hv hD hm_pos hroot_crit).mpr ⟨hthresh, rfl⟩
  have hT_int : Integrable id ν :=
    (memLp_id_inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)) 1).integrable le_rfl
  have hmean_pos : 0 < ∫ t, t ∂ν := by
    dsimp only [ν]; rw [driftDiffusion_mean_eq hL hv hD]; positivity
  have hjensen := fixedYield_jensen_lower_bound ν hm_pos hT_int
    ((integrable_exp_neg_driftDiffusion_iff hL hv hD).mpr hroot_crit) hmean_pos hroot_sol
  dsimp only [ν] at hjensen; rw [driftDiffusion_mean_eq hL hv hD, div_div_eq_mul_div,
    mul_comm (Real.log m), ← div_mul_eq_mul_div] at hjensen
  have hnn : 0 ≤ driftDiffusionFixedGrowth L v_d D m :=
    (mul_nonneg (div_nonneg hv.le hL.le) (Real.log_nonneg hm)).trans hjensen
  obtain ⟨lam₀, ⟨_, _⟩, hlam₀_uniq⟩ :=
    existsUnique_fixedYieldEulerLotka ν (inverseGaussianMeasure_Iic_zero _ _) hm
  have hlam₀_eq : driftDiffusionFixedGrowth L v_d D m = lam₀ := hlam₀_uniq _ ⟨hnn, hroot_sol⟩
  refine ⟨hnn, hjensen, fun lam hlam_nn ↦
    ⟨fun hsol ↦ (hlam₀_uniq lam ⟨hlam_nn, hsol⟩).trans hlam₀_eq.symm, fun h ↦ h ▸ hroot_sol⟩⟩
/-- Reparametrization of `driftDiffusionFixedGrowth` via `μ = L / v_d` and
`CV² = 2 D / (L v_d)`. -/
theorem driftDiffusionFixedGrowth_eq_of_cvSq {L v_d : ℝ} (hL : L ≠ 0) (hv : v_d ≠ 0) (D m : ℝ) :
    driftDiffusionFixedGrowth L v_d D m =
      Real.log m / (L / v_d) + ((2 * D / (L * v_d)) / (2 * (L / v_d))) * (Real.log m) ^ 2 := by
  rw [driftDiffusionFixedGrowth_apply]; field_simp [hL, hv]
/-- Strict monotonicity of the drift-diffusion growth rate in `D` for `L, m > 0`, `m ≠ 1`. -/
theorem driftDiffusion_fixedYield_strictMono_D {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (hm1 : m ≠ 1)
    (v_d : ℝ) : StrictMono (fun D : ℝ ↦ driftDiffusionFixedGrowth L v_d D m) := by
  intro D₁ D₂ hlt; dsimp only
  rw [driftDiffusionFixedGrowth_apply, driftDiffusionFixedGrowth_apply]
  have hlog_ne : Real.log m ≠ 0 := fun h ↦ hm1 ((Real.log_eq_zero.mp h).resolve_left hm.ne'
    |>.resolve_right (by linarith))
  have hmul := mul_lt_mul_of_pos_right hlt
    (div_pos (sq_pos_of_ne_zero hlog_ne) (sq_pos_of_pos hL))
  linarith [show (D₁ / L ^ 2) * (Real.log m) ^ 2 = D₁ * ((Real.log m) ^ 2 / L ^ 2) by ring,
    show (D₂ / L ^ 2) * (Real.log m) ^ 2 = D₂ * ((Real.log m) ^ 2 / L ^ 2) by ring]
/-- Strict monotonicity of the drift-diffusion growth rate in `CV²` (`μ, m > 0`, `m ≠ 1`). -/
theorem driftDiffusion_fixedYield_strictMono_cvSq {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hm1 : m ≠ 1) :
    StrictMono (fun cvSq : ℝ ↦ Real.log m / μ + (cvSq / (2 * μ)) * (Real.log m) ^ 2) := by
  intro c₁ c₂ hlt; dsimp only
  have hlog_ne : Real.log m ≠ 0 := fun h ↦ hm1 ((Real.log_eq_zero.mp h).resolve_left hm.ne'
    |>.resolve_right (by linarith))
  have hmul := mul_lt_mul_of_pos_right hlt
    (div_pos (sq_pos_of_ne_zero hlog_ne) (show (0 : ℝ) < 2 * μ by positivity))
  linarith [show (c₁ / (2 * μ)) * (Real.log m) ^ 2 = c₁ * ((Real.log m) ^ 2 / (2 * μ)) by ring,
    show (c₂ / (2 * μ)) * (Real.log m) ^ 2 = c₂ * ((Real.log m) ^ 2 / (2 * μ)) by ring]
/-- Strict enhancement over `(v_d / L) * ln m` whenever `D > 0` and `m > 0`, `m ≠ 1`. -/
theorem driftDiffusion_fixedYield_gt_det {L v_d D m : ℝ} (hL : 0 < L) (hD : 0 < D) (hm : 0 < m)
    (hm1 : m ≠ 1) : (v_d / L) * Real.log m < driftDiffusionFixedGrowth L v_d D m := by
  simpa [driftDiffusionFixedGrowth_apply] using
    driftDiffusion_fixedYield_strictMono_D hL hm hm1 v_d hD
/-- Deterministic `D → 0⁺` limit of `driftDiffusionFixedGrowth L v_d D m`. -/
theorem driftDiffusion_fixedYield_det_limit (L v_d m : ℝ) :
    Tendsto (fun D : ℝ ↦ driftDiffusionFixedGrowth L v_d D m) (𝓝[>] 0)
      (𝓝 ((v_d / L) * Real.log m)) := by
  have hcont : Continuous (fun D : ℝ ↦ driftDiffusionFixedGrowth L v_d D m) := by
    rw [driftDiffusionFixedGrowth_def]; fun_prop
  simpa [driftDiffusionFixedGrowth_apply] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
/-- Concrete path-space witness on `ℕ → C(unitInterval, ℝ)` under `stdWienerInfinitePi` with
`gluedWienerProcess`, `L = 1`, `v_d = 1`, `D = 1 / 2`, and `m = 2`. -/
theorem exists_gluedWiener_driftDiffusion_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      stdWienerInfinitePi
        {ω | levelPassageTime (driftedBrownian 1 (√(2 * (1 / 2 : ℝ))) gluedWienerProcess) 1 ω <
          ⊤} = 1 ∧
      HasLaw
        (fun ω ↦ (((levelPassageTime (driftedBrownian 1 (√(2 * (1 / 2 : ℝ))) gluedWienerProcess)
          1 ω).untopD 0 : ℝ≥0) : ℝ))
        (inverseGaussianMeasure 1 1) stdWienerInfinitePi ∧
      Real.log 2 < driftDiffusionFixedGrowth 1 1 (1 / 2) 2 := by
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hD : (0 : ℝ) < 1 / 2 := by norm_num
  have hgt : Real.log 2 < driftDiffusionFixedGrowth 1 1 (1 / 2) 2 := by
    simpa using driftDiffusion_fixedYield_gt_det one_pos hD two_pos (by norm_num) (v_d := 1)
  refine ⟨inferInstance, prob_levelPassageTime_driftDiffusion_lt_top hfilt
    continuous_gluedWienerProcess gluedWienerProcess_zero zero_le_one hD one_pos, ?_, hgt⟩
  simpa using hasLaw_levelPassageTime_driftDiffusion hfilt continuous_gluedWienerProcess
    gluedWienerProcess_zero one_pos hD one_pos

end DriftDiffusionClock

/-! ### 2. Multi-state Erlang and Gamma clocks -/
section ErlangAndGammaClocks

/-- Exponential law `expMeasure r` coincides with unit-shape Gamma law `gammaMeasure 1 r`. -/
theorem expMeasure_eq_gammaMeasure_one (r : ℝ) : expMeasure r = gammaMeasure 1 r := by
  rw [expMeasure_eq_withDensity_restrict_Ioi, gammaMeasure_eq_withDensity_restrict_Ioi]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [exponentialPDF_of_nonneg hx0, gammaPDF_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
  congr 1; rw [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
/-- **Erlang first-passage law of a unidirectional `L`-stage exponential chain** (`1 ≤ L`,
`r > 0`). -/
theorem hasLaw_erlangSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} (hL : 1 ≤ L)
    {r : ℝ} (hr : 0 < r) {E : Fin L → Ω → ℝ} (hindep : iIndepFun E P)
    (hE : ∀ i : Fin L, HasLaw (E i) (expMeasure r) P) :
    HasLaw (fun ω ↦ ∑ i : Fin L, E i ω) (gammaMeasure (L : ℝ) r) P := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlaw : ∀ i ∈ (Finset.univ : Finset (Fin L)), HasLaw (E i) (gammaMeasure 1 r) P :=
    fun i _ ↦ expMeasure_eq_gammaMeasure_one r ▸ hE i
  simpa using hindep.hasLaw_sum_gammaMeasure hr hne (fun _ _ ↦ one_pos) hlaw
/-- Erlang density `f_L(t) = r^L t^{L - 1} exp(-r t) / (L - 1)!` for `1 ≤ L` and `t ≥ 0`. -/
theorem erlangPDF_eq {L : ℕ} (hL : 1 ≤ L) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    gammaPDFReal (L : ℝ) r t =
      r ^ L * t ^ (L - 1) * Real.exp (-(r * t)) / ((L - 1).factorial : ℝ) := by
  rw [gammaPDFReal_nat_eq hL ht]; ring
/-- Shape-scale representation of `gammaPDFReal k (1 / θ) t` for `θ > 0` and `t ≥ 0`. -/
theorem gammaClockPDF_scale_eq (k : ℝ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    gammaPDFReal k (1 / θ) t = t ^ (k - 1) * Real.exp (-t / θ) / (Real.Gamma k * θ ^ k) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht, one_div, Real.inv_rpow hθ.le,
    show -(θ⁻¹ * t) = -t / θ by ring]; field_simp [(Real.rpow_pos_of_pos hθ k).ne']
/-- Mean `⟨T⟩ = μ` of the Gamma clock `gammaMeasure (1 / cvSq) (1 / (μ * cvSq))`. -/
theorem gammaClock_mean_eq {μ cvSq : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq) :
    ∫ t, t ∂gammaMeasure (1 / cvSq) (1 / (μ * cvSq)) = μ := by
  rw [integral_id_gammaMeasure (by positivity) (by positivity)]; field_simp [hμ.ne', hcv.ne']
/-- Variance `Var(T) = μ^2 * cvSq` of `gammaMeasure (1 / cvSq) (1 / (μ * cvSq))`. -/
theorem gammaClock_variance_eq {μ cvSq : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq) :
    variance id (gammaMeasure (1 / cvSq) (1 / (μ * cvSq))) = μ ^ 2 * cvSq := by
  rw [variance_id_gammaMeasure (by positivity) (by positivity)]; field_simp [hμ.ne', hcv.ne']
/-- Squared coefficient of variation `Var(T) / ⟨T⟩^2 = cvSq` of the Gamma clock. -/
theorem gammaClock_cvSq_eq {μ cvSq : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq) :
    variance id (gammaMeasure (1 / cvSq) (1 / (μ * cvSq))) /
        (∫ t, t ∂gammaMeasure (1 / cvSq) (1 / (μ * cvSq))) ^ 2 = cvSq := by
  rw [gammaClock_variance_eq hμ hcv, gammaClock_mean_eq hμ hcv]; field_simp [hμ.ne']
/-- **Laplace transform of the Gamma clock** for `s > -(1 / (μ * cvSq))`. -/
theorem gammaClock_laplaceTransform {μ cvSq s : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq)
    (hs : -(1 / (μ * cvSq)) < s) :
    Integrable (fun t ↦ Real.exp (-s * t)) (gammaMeasure (1 / cvSq) (1 / (μ * cvSq))) ∧
      ∫ t, Real.exp (-s * t) ∂gammaMeasure (1 / cvSq) (1 / (μ * cvSq)) =
        (1 + μ * cvSq * s) ^ (-(1 / cvSq)) := by
  have ha : 0 < 1 / cvSq := by positivity
  have hr : 0 < 1 / (μ * cvSq) := by positivity
  have ht : -s < 1 / (μ * cvSq) := by linarith
  refine ⟨integrable_exp_mul_id_gammaMeasure ha hr ht, ?_⟩
  have hmgf := mgf_id_gammaMeasure ha hr ht
  change (∫ t, Real.exp (-s * t) ∂gammaMeasure (1 / cvSq) (1 / (μ * cvSq))) = _ at hmgf
  rw [hmgf]; congr 1; field_simp [hμ.ne', hcv.ne']; ring
/-- Bridge from `realLaplaceTransform` of `gammaPDFReal` to the Gamma clock Laplace formula. -/
theorem realLaplaceTransform_gammaClockPDF {μ cvSq s : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq)
    (hs : -(1 / (μ * cvSq)) < s) :
    realLaplaceTransform (gammaPDFReal (1 / cvSq) (1 / (μ * cvSq))) s =
      (1 + μ * cvSq * s) ^ (-(1 / cvSq)) := by
  rw [realLaplaceTransform_def, ← (gammaClock_laplaceTransform hμ hcv hs).2,
    integral_gammaMeasure_eq_integral_Ioi (by positivity) (by positivity)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp ht).le, smul_eq_mul, mul_comm]
/-- Mean `⟨T_L⟩ = μ` of the `L`-stage Erlang clock `gammaMeasure L (L / μ)` (`1 ≤ L`, `μ > 0`). -/
theorem erlangClock_mean_eq {L : ℕ} (hL : 1 ≤ L) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t, t ∂gammaMeasure (L : ℝ) ((L : ℝ) / μ) = μ := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [integral_id_gammaMeasure hLp (div_pos hLp hμ)]; field_simp [hLp.ne', hμ.ne']
/-- Variance `Var(T_L) = μ^2 / L` of the `L`-stage Erlang clock `gammaMeasure L (L / μ)`. -/
theorem erlangClock_variance_eq {L : ℕ} (hL : 1 ≤ L) {μ : ℝ} (hμ : 0 < μ) :
    variance id (gammaMeasure (L : ℝ) ((L : ℝ) / μ)) = μ ^ 2 / (L : ℝ) := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [variance_id_gammaMeasure hLp (div_pos hLp hμ)]; field_simp [hLp.ne', hμ.ne']
/-- Squared coefficient of variation `CV² = 1 / L` of the `L`-stage Erlang clock. -/
theorem erlangClock_cvSq_eq {L : ℕ} (hL : 1 ≤ L) {μ : ℝ} (hμ : 0 < μ) :
    variance id (gammaMeasure (L : ℝ) ((L : ℝ) / μ)) /
        (∫ t, t ∂gammaMeasure (L : ℝ) ((L : ℝ) / μ)) ^ 2 = 1 / (L : ℝ) := by
  rw [erlangClock_variance_eq hL hμ, erlangClock_mean_eq hL hμ]
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL; field_simp [hLp.ne', hμ.ne']
/-- **Laplace transform of the `L`-stage Erlang clock** for `s > -(L / μ)`. -/
theorem erlangClock_laplaceTransform {L : ℕ} (hL : 1 ≤ L) {μ s : ℝ} (hμ : 0 < μ)
    (hs : -((L : ℝ) / μ) < s) :
    Integrable (fun t ↦ Real.exp (-s * t)) (gammaMeasure (L : ℝ) ((L : ℝ) / μ)) ∧
      ∫ t, Real.exp (-s * t) ∂gammaMeasure (L : ℝ) ((L : ℝ) / μ) =
        (1 + μ * s / (L : ℝ)) ^ (-(L : ℝ)) := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hmeas_eq : gammaMeasure (1 / (1 / (L : ℝ))) (1 / (μ * (1 / (L : ℝ)))) =
      gammaMeasure (L : ℝ) ((L : ℝ) / μ) := by congr 1 <;> field_simp [hLp.ne', hμ.ne']
  have hs' : -(1 / (μ * (1 / (L : ℝ)))) < s := by
    rwa [show 1 / (μ * (1 / (L : ℝ))) = (L : ℝ) / μ from by field_simp [hLp.ne', hμ.ne']]
  obtain ⟨hint, hval⟩ := gammaClock_laplaceTransform hμ (one_div_pos.mpr hLp) hs'
  rw [hmeas_eq] at hint hval; refine ⟨hint, hval.trans ?_⟩
  rw [show 1 + μ * (1 / (L : ℝ)) * s = 1 + μ * s / (L : ℝ) by ring,
    show -(1 / (1 / (L : ℝ))) = -(L : ℝ) by field_simp [hLp.ne']]
/-- Closed-form fixed-yield Euler–Lotka growth rate `(m^{CV^2} - 1) / (μ * CV^2)`. -/
def gammaClockGrowthRate (μ cvSq m : ℝ) : ℝ := (m ^ cvSq - 1) / (μ * cvSq)
/-- Unapplied definitional unfolding of `gammaClockGrowthRate`. -/
theorem gammaClockGrowthRate_def :
    gammaClockGrowthRate = fun μ cvSq m ↦ (m ^ cvSq - 1) / (μ * cvSq) := by rfl
/-- Pointwise evaluation of `gammaClockGrowthRate`. -/
@[simp, grind =]
theorem gammaClockGrowthRate_apply (μ cvSq m : ℝ) :
    gammaClockGrowthRate μ cvSq m = (m ^ cvSq - 1) / (μ * cvSq) := by rfl
/-- `gammaClockGrowthRate μ cvSq m > -(1 / (μ * cvSq))` whenever `μ, cvSq, m > 0`. -/
theorem neg_abscissa_lt_gammaClockGrowthRate {μ cvSq m : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq)
    (hm : 0 < m) : -(1 / (μ * cvSq)) < gammaClockGrowthRate μ cvSq m := by
  rw [gammaClockGrowthRate_apply]
  have hpos : 0 < m ^ cvSq / (μ * cvSq) := div_pos (Real.rpow_pos_of_pos hm cvSq) (by positivity)
  have hdiff : (m ^ cvSq - 1) / (μ * cvSq) - -(1 / (μ * cvSq)) = m ^ cvSq / (μ * cvSq) := by ring
  linarith
/-- **Closed-form Euler–Lotka equivalence for the Gamma clock** (`μ, cvSq, m > 0`,
`s > -(1 / (μ * cvSq))`). -/
theorem gammaClock_fixedYield_eulerLotka_iff {μ cvSq m s : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq)
    (hm : 0 < m) (hs : -(1 / (μ * cvSq)) < s) :
    m * ∫ t, Real.exp (-s * t) ∂gammaMeasure (1 / cvSq) (1 / (μ * cvSq)) = 1 ↔
      s = gammaClockGrowthRate μ cvSq m := by
  rw [(gammaClock_laplaceTransform hμ hcv hs).2]
  have hmc : 0 < μ * cvSq := mul_pos hμ hcv
  have hu : 0 < 1 + μ * cvSq * s := by
    have hmul := mul_lt_mul_of_pos_left hs hmc
    have h1 : μ * cvSq * -(1 / (μ * cvSq)) = -1 := by field_simp [hmc.ne']
    linarith
  constructor
  · intro hel
    have hrpow : (1 + μ * cvSq * s) ^ (-(1 / cvSq)) = m⁻¹ := by
      simpa [hm.ne'] using congrArg (m⁻¹ * ·) hel
    have hlog := congrArg Real.log hrpow; rw [Real.log_rpow hu, Real.log_inv] at hlog
    have hlog_eq : Real.log (1 + μ * cvSq * s) = Real.log (m ^ cvSq) := by
      rw [Real.log_rpow hm]
      apply mul_left_cancel₀ (neg_ne_zero.mpr (one_div_pos.mpr hcv).ne')
      rw [hlog]; field_simp [hcv.ne']
    have hueq := Real.log_injOn_pos (mem_Ioi.mpr hu)
      (mem_Ioi.mpr (Real.rpow_pos_of_pos hm cvSq)) hlog_eq
    rw [gammaClockGrowthRate_apply, eq_div_iff hmc.ne']; linarith
  · rintro rfl
    rw [show 1 + μ * cvSq * gammaClockGrowthRate μ cvSq m = m ^ cvSq from by
        rw [gammaClockGrowthRate_apply]; field_simp [hμ.ne', hcv.ne']; ring,
      ← Real.rpow_mul hm.le, show cvSq * -(1 / cvSq) = -1 by field_simp [hcv.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hm.ne']
/-- Connection to `existsUnique_fixedYieldEulerLotka` and `fixedYield_jensen_lower_bound` for the
Gamma clock when `1 ≤ m`. -/
theorem gammaClock_fixedYield_unique_nonneg {μ cvSq m : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq)
    (hm : 1 ≤ m) : 0 ≤ gammaClockGrowthRate μ cvSq m ∧
      Real.log m / μ ≤ gammaClockGrowthRate μ cvSq m ∧
      (∀ lam : ℝ, 0 ≤ lam →
        (m * ∫ t, Real.exp (-lam * t) ∂gammaMeasure (1 / cvSq) (1 / (μ * cvSq)) = 1 ↔
          lam = gammaClockGrowthRate μ cvSq m)) := by
  let ν := gammaMeasure (1 / cvSq) (1 / (μ * cvSq))
  have ha : 0 < 1 / cvSq := by positivity
  have hr : 0 < 1 / (μ * cvSq) := by positivity
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure ha hr
  have hν_Iic : ν (Iic 0) = 0 := measure_mono_null (fun _ hx ↦ not_lt.mpr hx)
    (ae_iff.mp (ae_pos_gammaMeasure (1 / cvSq) (1 / (μ * cvSq))))
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hs_root := neg_abscissa_lt_gammaClockGrowthRate hμ hcv hm_pos
  have hroot_sol : m * ∫ t, Real.exp (-gammaClockGrowthRate μ cvSq m * t) ∂ν = 1 :=
    (gammaClock_fixedYield_eulerLotka_iff hμ hcv hm_pos hs_root).mpr rfl
  have hT_int : Integrable id ν := (memLp_id_gammaMeasure ha hr).integrable one_le_two
  have hmean_pos : 0 < ∫ t, t ∂ν := by dsimp only [ν]; rw [gammaClock_mean_eq hμ hcv]; exact hμ
  have hjensen := fixedYield_jensen_lower_bound ν hm_pos hT_int
    (gammaClock_laplaceTransform hμ hcv hs_root).1 hmean_pos hroot_sol
  dsimp only [ν] at hjensen; rw [gammaClock_mean_eq hμ hcv] at hjensen
  have hnn : 0 ≤ gammaClockGrowthRate μ cvSq m :=
    (div_nonneg (Real.log_nonneg hm) hμ.le).trans hjensen
  obtain ⟨lam₀, ⟨_, _⟩, hlam₀_uniq⟩ := existsUnique_fixedYieldEulerLotka ν hν_Iic hm
  have hlam₀_eq : gammaClockGrowthRate μ cvSq m = lam₀ := hlam₀_uniq _ ⟨hnn, hroot_sol⟩
  refine ⟨hnn, hjensen, fun lam hlam_nn ↦
    ⟨fun hsol ↦ (hlam₀_uniq lam ⟨hlam_nn, hsol⟩).trans hlam₀_eq.symm, fun h ↦ h ▸ hroot_sol⟩⟩
/-- At integer stage count `L ≥ 1` (`CV² = 1 / L`), `gammaClockGrowthRate μ (1 / L) m` equals
`(L / μ) * (m^{1 / L} - 1)`. -/
theorem erlang_fixedYield_eq_gammaClock {L : ℕ} (hL : 1 ≤ L) (μ m : ℝ) :
    gammaClockGrowthRate μ (1 / (L : ℝ)) m = ((L : ℝ) / μ) * (m ^ (1 / (L : ℝ)) - 1) := by
  rw [gammaClockGrowthRate_apply]; field_simp [(Nat.cast_pos.mpr hL).ne']
/-- Closed-form Euler–Lotka equivalence for the `L`-stage Erlang clock (`1 ≤ L`, `μ, m > 0`). -/
theorem erlang_fixedYield_eulerLotka_iff {L : ℕ} (hL : 1 ≤ L) {μ m s : ℝ} (hμ : 0 < μ)
    (hm : 0 < m) (hs : -((L : ℝ) / μ) < s) :
    m * ∫ t, Real.exp (-s * t) ∂gammaMeasure (L : ℝ) ((L : ℝ) / μ) = 1 ↔
      s = ((L : ℝ) / μ) * (m ^ (1 / (L : ℝ)) - 1) := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hmeas_eq : gammaMeasure (1 / (1 / (L : ℝ))) (1 / (μ * (1 / (L : ℝ)))) =
      gammaMeasure (L : ℝ) ((L : ℝ) / μ) := by congr 1 <;> field_simp [hLp.ne', hμ.ne']
  have hs' : -(1 / (μ * (1 / (L : ℝ)))) < s := by
    rwa [show 1 / (μ * (1 / (L : ℝ))) = (L : ℝ) / μ from by field_simp [hLp.ne', hμ.ne']]
  rw [← hmeas_eq, gammaClock_fixedYield_eulerLotka_iff hμ (one_div_pos.mpr hLp) hm hs',
    erlang_fixedYield_eq_gammaClock hL μ m]
/-- Strict inequality `ln m / μ < gammaClockGrowthRate μ cvSq m` for `μ, cvSq, m > 0`, `m ≠ 1`. -/
theorem gammaClock_gt_det {μ cvSq m : ℝ} (hμ : 0 < μ) (hcv : 0 < cvSq) (hm : 0 < m)
    (hm1 : m ≠ 1) : Real.log m / μ < gammaClockGrowthRate μ cvSq m := by
  rw [gammaClockGrowthRate_apply, Real.rpow_def_of_pos hm]
  have hlog_ne : Real.log m ≠ 0 := fun h ↦ hm1 ((Real.log_eq_zero.mp h).resolve_left hm.ne'
    |>.resolve_right (by linarith))
  have hexp := Real.add_one_lt_exp (mul_ne_zero hlog_ne hcv.ne')
  rw [div_lt_div_iff₀ hμ (mul_pos hμ hcv)]; nlinarith
/-- **Strict monotonicity of the Gamma clock growth rate in `CV²`** on `(0, ∞)` (`μ, m > 0`,
`m ≠ 1`). -/
theorem gammaClock_strictMono_cvSq {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hm1 : m ≠ 1) :
    StrictMonoOn (fun cvSq : ℝ ↦ gammaClockGrowthRate μ cvSq m) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt; dsimp only
  have hx₁p : 0 < x₁ := mem_Ioi.mp hx₁; have hx₂p : 0 < x₂ := mem_Ioi.mp hx₂
  have ha_ne : Real.log m ≠ 0 := fun h ↦ hm1 ((Real.log_eq_zero.mp h).resolve_left hm.ne'
    |>.resolve_right (by linarith))
  let θ : ℝ := x₁ / x₂
  have hconv := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log m * x₂))
    (mul_ne_zero ha_ne hx₂p.ne').symm (sub_pos.mpr ((div_lt_one hx₂p).mpr hlt))
    (div_pos hx₁p hx₂p) (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show θ * (Real.log m * x₂) = Real.log m * x₁ from by
    dsimp only [θ]; field_simp [hx₂p.ne']] at hconv
  have hslope : (Real.exp (Real.log m * x₁) - 1) / x₁ <
      (Real.exp (Real.log m * x₂) - 1) / x₂ := by
    rw [div_lt_div_iff₀ hx₁p hx₂p]
    have h1 : (1 - θ + θ * Real.exp (Real.log m * x₂) - 1) * x₂ =
        x₁ * (Real.exp (Real.log m * x₂) - 1) := by dsimp only [θ]; field_simp [hx₂p.ne']; ring
    nlinarith
  rw [gammaClockGrowthRate_apply, gammaClockGrowthRate_apply, Real.rpow_def_of_pos hm,
    Real.rpow_def_of_pos hm,
    show (Real.exp (Real.log m * x₁) - 1) / (μ * x₁) =
      ((Real.exp (Real.log m * x₁) - 1) / x₁) / μ by ring,
    show (Real.exp (Real.log m * x₂) - 1) / (μ * x₂) =
      ((Real.exp (Real.log m * x₂) - 1) / x₂) / μ by ring]
  exact div_lt_div_of_pos_right hslope hμ
/-- **Strict anti-monotonicity of the Erlang growth rate in `L`** on `{L | 1 ≤ L}` (`μ, m > 0`,
`m ≠ 1`). -/
theorem erlang_strictAntiOn_L {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hm1 : m ≠ 1) :
    StrictAntiOn (fun L : ℕ ↦ ((L : ℝ) / μ) * (m ^ (1 / (L : ℝ)) - 1)) (Ici 1) := by
  intro L₁ hL₁ L₂ hL₂ hlt; dsimp only
  have hL₁p : (0 : ℝ) < L₁ := Nat.cast_pos.mpr (mem_Ici.mp hL₁)
  have hL₂p : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (mem_Ici.mp hL₂)
  rw [← erlang_fixedYield_eq_gammaClock (mem_Ici.mp hL₁) μ m,
    ← erlang_fixedYield_eq_gammaClock (mem_Ici.mp hL₂) μ m]
  exact gammaClock_strictMono_cvSq hμ hm hm1 (mem_Ioi.mpr (one_div_pos.mpr hL₂p))
    (mem_Ioi.mpr (one_div_pos.mpr hL₁p)) (one_div_lt_one_div_of_lt hL₁p (Nat.cast_lt.mpr hlt))
/-- Strict anti-monotonicity of the Erlang growth rate indexed by `L : ℕ+`. -/
theorem erlang_strictAnti_pnat {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hm1 : m ≠ 1) :
    StrictAnti (fun L : ℕ+ ↦ (((L : ℕ) : ℝ) / μ) * (m ^ (1 / ((L : ℕ) : ℝ)) - 1)) :=
  fun L₁ L₂ hlt ↦ erlang_strictAntiOn_L hμ hm hm1 (mem_Ici.mpr L₁.2) (mem_Ici.mpr L₂.2) hlt
/-- Deterministic `CV² → 0⁺` limit `gammaClockGrowthRate μ cvSq m → ln m / μ` (`μ ≠ 0`,
`m > 0`). -/
theorem gammaClock_det_limit {μ m : ℝ} (hμ : μ ≠ 0) (hm : 0 < m) :
    Tendsto (fun cvSq : ℝ ↦ gammaClockGrowthRate μ cvSq m) (𝓝[>] 0) (𝓝 (Real.log m / μ)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log m * x)) (Real.log m) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log m)).exp
  have hslope := hderiv.tendsto_slope_zero_right
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul] at hslope
  refine (hslope.div_const μ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [gammaClockGrowthRate_apply, Real.rpow_def_of_pos hm]; field_simp [hμ, (mem_Ioi.mp hx).ne']
/-- Deterministic `L → ∞` limit `(L / μ) * (m^{1 / L} - 1) → ln m / μ` of the multi-state Erlang
clock (`μ ≠ 0`, `m > 0`). -/
theorem erlang_det_limit {μ m : ℝ} (hμ : μ ≠ 0) (hm : 0 < m) :
    Tendsto (fun L : ℕ ↦ ((L : ℝ) / μ) * (m ^ (1 / (L : ℝ)) - 1)) atTop (𝓝 (Real.log m / μ)) := by
  have hinv : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
        fun L ↦ (one_div (L : ℝ)).symm) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact mem_Ioi.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hL))
  refine ((gammaClock_det_limit hμ hm).comp hinv).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact erlang_fixedYield_eq_gammaClock hL μ m

end ErlangAndGammaClocks

/-! ### 3. Matched-mean / matched-`CV²` comparison and Erlang product witness -/
section ClockComparisonAndWitnesses

/-- At matched positive mean `μ = L / v_d` and matched `CV² = 2 D / (L v_d)`, for any
supercritical yield `1 < m`, `ln m / μ < driftDiffusionFixedGrowth < gammaClockGrowthRate`. -/
theorem driftDiffusion_lt_gammaClock_of_one_lt_m {L v_d D m : ℝ} (hL : 0 < L) (hv : 0 < v_d)
    (hD : 0 < D) (hm : 1 < m) :
    Real.log m / (L / v_d) < driftDiffusionFixedGrowth L v_d D m ∧
      driftDiffusionFixedGrowth L v_d D m <
        gammaClockGrowthRate (L / v_d) (2 * D / (L * v_d)) m := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hμ : 0 < L / v_d := div_pos hL hv
  have hcv : 0 < 2 * D / (L * v_d) := div_pos (by positivity) (mul_pos hL hv)
  refine ⟨?_, ?_⟩
  · rw [div_div_eq_mul_div, mul_comm (Real.log m), ← div_mul_eq_mul_div]
    exact driftDiffusion_fixedYield_gt_det hL hD hm0 hm.ne'
  · rw [driftDiffusionFixedGrowth_apply, gammaClockGrowthRate_apply, Real.rpow_def_of_pos hm0]
    let u : ℝ := Real.log m * (2 * D / (L * v_d))
    have hu : 0 < u := mul_pos (Real.log_pos hm) hcv
    have hsum := Real.sum_le_exp_of_nonneg hu.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] at hsum
    have hlt_exp : 1 + u + u ^ 2 / 2 < Real.exp u := by
      linarith [div_pos (pow_pos hu 3) (by norm_num : (0 : ℝ) < 6)]
    have hrew : (v_d / L) * Real.log m + (D / L ^ 2) * (Real.log m) ^ 2 =
        (u + u ^ 2 / 2) / ((L / v_d) * (2 * D / (L * v_d))) := by
      dsimp only [u]; field_simp [hL.ne', hv.ne', hD.ne']
    rw [hrew]; exact div_lt_div_of_pos_right (by linarith) (mul_pos hμ hcv)
/-- Exact matched-parameter summary for `μ = 1`, `m = 2`, `L = 1`, `v_d = 1`, `D = cvSq / 2`
(`cvSq > 0`): both clocks have mean `1` and `CV² = cvSq`, and satisfy
`ln 2 < ln 2 + (cvSq / 2) * (ln 2)^2 < (2^{cvSq} - 1) / cvSq`. -/
theorem matchedUnitMean_clock_comparison {cvSq : ℝ} (hcv : 0 < cvSq) :
    let D : ℝ := cvSq / 2
    (∫ t, t ∂inverseGaussianMeasure (1 / 1) (1 ^ 2 / (2 * D))) = 1 ∧
      variance id (inverseGaussianMeasure (1 / 1) (1 ^ 2 / (2 * D))) /
          (∫ t, t ∂inverseGaussianMeasure (1 / 1) (1 ^ 2 / (2 * D))) ^ 2 = cvSq ∧
      (∫ t, t ∂gammaMeasure (1 / cvSq) (1 / (1 * cvSq))) = 1 ∧
      variance id (gammaMeasure (1 / cvSq) (1 / (1 * cvSq))) /
          (∫ t, t ∂gammaMeasure (1 / cvSq) (1 / (1 * cvSq))) ^ 2 = cvSq ∧
      driftDiffusionFixedGrowth 1 1 D 2 = Real.log 2 + (cvSq / 2) * (Real.log 2) ^ 2 ∧
      gammaClockGrowthRate 1 cvSq 2 = (2 ^ cvSq - 1) / cvSq ∧
      Real.log 2 < driftDiffusionFixedGrowth 1 1 D 2 ∧
      driftDiffusionFixedGrowth 1 1 D 2 < gammaClockGrowthRate 1 cvSq 2 := by
  intro D; have hD : 0 < D := half_pos hcv
  have hcomp := driftDiffusion_lt_gammaClock_of_one_lt_m one_pos one_pos hD one_lt_two
  have hcv_eq : 2 * D / (1 * 1) = cvSq := by dsimp only [D]; ring
  refine ⟨by simpa using driftDiffusion_mean_eq one_pos one_pos hD,
    by rw [driftDiffusion_cvSq_eq one_pos one_pos hD, hcv_eq],
    gammaClock_mean_eq one_pos hcv, gammaClock_cvSq_eq one_pos hcv,
    by rw [driftDiffusionFixedGrowth_apply]; dsimp only [D]; ring,
    by rw [gammaClockGrowthRate_apply, one_mul],
    by simpa using hcomp.1, by have h2 := hcomp.2; rw [div_one, hcv_eq] at h2; exact h2⟩
/-- Concrete product-space witness for `hasLaw_erlangSum` on `Fin L → ℝ` (`1 ≤ L`, `μ > 0`). -/
theorem exists_erlang_product_witness {L : ℕ} (hL : 1 ≤ L) {μ : ℝ} (hμ : 0 < μ) :
    let r : ℝ := (L : ℝ) / μ
    let P : Measure (Fin L → ℝ) := Measure.pi (fun _ : Fin L ↦ expMeasure r)
    IsProbabilityMeasure P ∧ iIndepFun (fun (i : Fin L) (ω : Fin L → ℝ) ↦ ω i) P ∧
      (∀ i : Fin L, HasLaw (fun ω : Fin L → ℝ ↦ ω i) (expMeasure r) P) ∧
      HasLaw (fun ω : Fin L → ℝ ↦ ∑ i : Fin L, ω i) (gammaMeasure (L : ℝ) r) P := by
  intro r P; have hr : 0 < r := div_pos (Nat.cast_pos.mpr hL) hμ
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hindep : iIndepFun (fun (i : Fin L) (ω : Fin L → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin L, HasLaw (fun ω : Fin L → ℝ ↦ ω i) (expMeasure r) P :=
    fun i ↦ (measurePreserving_eval (μ := fun _ : Fin L ↦ expMeasure r) i).hasLaw
  exact ⟨inferInstance, hindep, hlaw, hasLaw_erlangSum hL hr hindep hlaw⟩

end ClockComparisonAndWitnesses

end Papers.arxiv_2605_16693
