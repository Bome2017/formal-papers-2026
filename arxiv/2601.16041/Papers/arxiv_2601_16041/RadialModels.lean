module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2601_16041.Defs
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2601_16041.LargeNoise
import Papers.arxiv_2601_16041.PolytopeExamples
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Risk Reversal Beyond Gaussian Noise and Squared-Error Risk

Radially symmetric location models `Y = θ⋆ + σ W_q` and radial risk functions
`R_σ^{(q, η)}(θ⋆; Θ) = E[η⁻¹ ‖Π_Θ(θ⋆ + σ W_q) - θ⋆‖^η]`, formalized from Section 2.2.4 of
Omar Al-Ghattas, *Risk reversal for least squares estimators under nested convex constraints*
(`arXiv:2601.16041v2`), under standard Lean axioms.

## Main declarations

- `IsAdmissibleRadialProfile`, `radialNormConst`, `radialDensity`, `radialMeasure`,
  `isProbabilityMeasure_radialMeasure`, `radialMeasure_ae_ne_zero`,
  `radialMeasure_map_sphereDirection`: admissible radial profiles and induced laws.
- `isAdmissibleRadialProfile_gaussian`, `isAdmissibleRadialProfile_studentT`: non-vacuity
  witnesses (Gaussian and multivariate Student-t radial profiles).
- `metricProj_strictMin_norm`, `radialMLE_eq_metricProj`, `radialMLE_le_metricProj`,
  `radialMLE_unique`, `radialMLE_iff_lse`: equivalence of MLE, LSE, and Euclidean projection.
- `radialRisk`, `limitingRadialRisk`, `tendsto_radialRisk_atTop`,
  `tendsto_sSup_abs_radialRisk_sub_limitingRadialRisk`: radial risk and diverging-noise limits.
- `limitingRadialRisk_thetaS_v1`, `limitingRadialRisk_thetaL_v1`,
  `radial_beta_eta_pointwise_reversal`, `radial_beta_eta`: Theorem `\label{thm:radial-beta-eta}`.
- `radial_worst_case_reversal_all_eta`: Theorem `\label{thm:radial-worst-case-all-eta}`.

## Source correspondence

- `risk-reversal-combined.tex` Section 2.2.4:
  `IsAdmissibleRadialProfile`, `radialNormConst`, `radialDensity`, `radialMeasure`,
  `radialMeasure_map_sphereDirection`, `isAdmissibleRadialProfile_gaussian`,
  `isAdmissibleRadialProfile_studentT`, `radialMLE_eq_metricProj`, `radialRisk`,
  `limitingRadialRisk`, `tendsto_radialRisk_atTop`,
  `tendsto_sSup_abs_radialRisk_sub_limitingRadialRisk`.
- Theorem `\label{thm:radial-beta-eta}`: `limitingRadialRisk_thetaS_v1`,
  `limitingRadialRisk_thetaL_v1`, `radial_beta_eta_pointwise_reversal`, `radial_beta_eta`.
- Theorem `\label{thm:radial-worst-case-all-eta}`: `radial_worst_case_reversal_all_eta`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology RealInnerProductSpace ENNReal

namespace Papers.arxiv_2601_16041

/-! ### 1. Admissible radial profiles and induced radial probability measures -/

/-- A radial profile `q : ℝ → ℝ` is admissible in dimension `d` if it is strictly decreasing on
`[0, ∞)`, strictly positive on `[0, ∞)`, and `w ↦ q ‖w‖` is Lebesgue integrable on `ℝ^d`. -/
def IsAdmissibleRadialProfile (d : ℕ) (q : ℝ → ℝ) : Prop :=
  StrictAntiOn q (Set.Ici 0) ∧ (∀ r ≥ 0, 0 < q r) ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ q ‖w‖) volume

/-- Definitional unfolding of `IsAdmissibleRadialProfile`. -/
theorem isAdmissibleRadialProfile_iff (d : ℕ) (q : ℝ → ℝ) :
    IsAdmissibleRadialProfile d q ↔
      StrictAntiOn q (Set.Ici 0) ∧ (∀ r ≥ 0, 0 < q r) ∧
        Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ q ‖w‖) volume := by
  rw [IsAdmissibleRadialProfile]

/-- Normalizing constant `C_q = ∫_{ℝ^d} q(‖w‖) dw` of a radial profile `q`. -/
def radialNormConst (d : ℕ) (q : ℝ → ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d), q ‖w‖

/-- Definitional unfolding of `radialNormConst`. -/
theorem radialNormConst_def (d : ℕ) (q : ℝ → ℝ) :
    radialNormConst d q = ∫ w : EuclideanSpace ℝ (Fin d), q ‖w‖ := by
  rw [radialNormConst]

/-- For every admissible radial profile `q`, the normalizing constant `C_q` is strictly positive. -/
theorem radialNormConst_pos {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q) :
    0 < radialNormConst d q := by
  rw [isAdmissibleRadialProfile_iff] at hq
  rw [radialNormConst_def,
    integral_pos_iff_support_of_nonneg (fun w ↦ (hq.2.1 ‖w‖ (norm_nonneg w)).le) hq.2.2,
    show Function.support (fun w : EuclideanSpace ℝ (Fin d) ↦ q ‖w‖) = Set.univ from by
      ext w; simp [(hq.2.1 ‖w‖ (norm_nonneg w)).ne']]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Normalized radial density `f_q(w) = C_q⁻¹ q(‖w‖)` on `ℝ^d`. -/
def radialDensity (d : ℕ) (q : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (radialNormConst d q)⁻¹ * q ‖w‖

/-- Definitional unfolding of `radialDensity`. -/
theorem radialDensity_def (d : ℕ) (q : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    radialDensity d q w = (radialNormConst d q)⁻¹ * q ‖w‖ := by
  rw [radialDensity]

/-- For an admissible radial profile `q`, `radialDensity d q w > 0` everywhere. -/
theorem radialDensity_pos {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    (w : EuclideanSpace ℝ (Fin d)) : 0 < radialDensity d q w := by
  rw [radialDensity_def]
  exact mul_pos (inv_pos.mpr (radialNormConst_pos hq))
    ((isAdmissibleRadialProfile_iff d q).mp hq |>.2.1 ‖w‖ (norm_nonneg w))

/-- For an admissible radial profile `q`, `radialDensity d q` is Lebesgue integrable. -/
theorem integrable_radialDensity {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q) :
    Integrable (radialDensity d q) volume := by
  rw [show radialDensity d q = fun w ↦ (radialNormConst d q)⁻¹ * q ‖w‖ from
    funext (radialDensity_def d q)]
  exact ((isAdmissibleRadialProfile_iff d q).mp hq).2.2.const_mul (radialNormConst d q)⁻¹

/-- For an admissible radial profile `q`, the radial density integrates to `1`. -/
theorem integral_radialDensity {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q) :
    ∫ w : EuclideanSpace ℝ (Fin d), radialDensity d q w = 1 := by
  rw [show radialDensity d q = fun w ↦ (radialNormConst d q)⁻¹ * q ‖w‖ from
    funext (radialDensity_def d q), integral_const_mul, ← radialNormConst_def,
    inv_mul_cancel₀ (radialNormConst_pos hq).ne']

/-- The radial probability measure `μ_q = f_q(w) dw` on `ℝ^d`. -/
def radialMeasure (d : ℕ) (q : ℝ → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun w ↦ ENNReal.ofReal (radialDensity d q w))

/-- Definitional unfolding of `radialMeasure`. -/
theorem radialMeasure_def (d : ℕ) (q : ℝ → ℝ) :
    radialMeasure d q = volume.withDensity (fun w ↦ ENNReal.ofReal (radialDensity d q w)) := by
  rw [radialMeasure]

/-- For every admissible radial profile `q`, `radialMeasure d q` is a probability measure. -/
theorem isProbabilityMeasure_radialMeasure {d : ℕ} {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) :
    IsProbabilityMeasure (radialMeasure d q) := by
  refine ⟨?_⟩
  rw [radialMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_radialDensity hq)
      (ae_of_all _ fun w ↦ (radialDensity_pos hq w).le),
    integral_radialDensity hq, ENNReal.ofReal_one]

/-- For `d ≥ 1` and any radial profile `q`, a draw from `radialMeasure d q` is nonzero almost
surely. -/
theorem radialMeasure_ae_ne_zero {d : ℕ} (hd : 0 < d) (q : ℝ → ℝ) :
    ∀ᵐ w ∂(radialMeasure d q), w ≠ 0 := by
  rw [ae_iff]
  have hbot : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := fun h ↦ by
    have hcard := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) ↦ Module.finrank ℝ S) h
    simp at hcard; omega
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) ({0} : Set _) = 0 := by
    simpa using Measure.addHaar_submodule volume (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) hbot
  rw [show {w : EuclideanSpace ℝ (Fin d) | ¬ w ≠ 0} = ({0} : Set _) from by ext w; simp,
    radialMeasure_def]
  exact withDensity_absolutelyContinuous _ _ hvol

/-- For any admissible radial profile `q`, the normalized direction `W_q / ‖W_q‖` is uniformly
distributed on the unit sphere `S^{d-1}`. -/
theorem radialMeasure_map_sphereDirection {d : ℕ} {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) (e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (radialMeasure d q).map (TauCeti.sphereDirection e) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : IsProbabilityMeasure (radialMeasure d q) := isProbabilityMeasure_radialMeasure hq
  let qExt : ℝ → ℝ := fun r ↦ q (max r 0)
  have hqExt_anti : Antitone qExt := fun r₁ r₂ h12 ↦
    ((isAdmissibleRadialProfile_iff d q).mp hq).1.antitoneOn
      (le_max_right r₁ 0) (le_max_right r₂ 0) (max_le_max_right 0 h12)
  let φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((radialNormConst d q)⁻¹ * qExt r)
  have hφ : Measurable φ :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hqExt_anti.measurable)
  have hmeas_eq : radialMeasure d q = (volume : Measure _).withDensity (fun w ↦ φ ‖w‖) := by
    rw [radialMeasure_def]; congr 1; ext w
    simp only [φ, qExt, radialDensity_def, max_eq_left (norm_nonneg w)]
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      fun w ↦ φ ‖w‖) := hmeas_eq ▸ inferInstance
  have hfst := congrArg (Measure.map Prod.fst)
    (TauCeti.Probability.map_sphereDirection_prod_norm_withDensity e hφ)
  have hmap : Measure.map (TauCeti.sphereDirection e) (radialMeasure d q) =
      Measure.map (Prod.fst ∘ fun w ↦ (TauCeti.sphereDirection e w, ‖w‖))
        (radialMeasure d q) := rfl
  rw [Measure.map_map measurable_fst
      ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm),
    Measure.map_fst_prod, ← hmeas_eq, ← hmap] at hfst
  have hnorm_univ : ((radialMeasure d q).map (‖·‖)) Set.univ = 1 := by
    rw [Measure.map_apply measurable_norm MeasurableSet.univ, preimage_univ, measure_univ]
  rwa [hnorm_univ, one_smul] at hfst

/-! ### 2. Non-vacuity witnesses: Gaussian and Student-t radial profiles -/

/-- The Gaussian profile `q(r) = exp(-r² / 2)` is admissible in every dimension `d`. -/
theorem isAdmissibleRadialProfile_gaussian (d : ℕ) :
    IsAdmissibleRadialProfile d (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2))) := by
  rw [isAdmissibleRadialProfile_iff]
  refine ⟨fun r₁ hr₁ r₂ hr₂ hlt ↦ Real.exp_lt_exp.mpr (by
    simp only [mem_Ici] at hr₁ hr₂; nlinarith), fun _ _ ↦ Real.exp_pos _, ?_⟩
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hfin : ∫⁻ w : EuclideanSpace ℝ (Fin d), ‖c * Real.exp (-‖w‖ ^ 2 / 2)‖ₑ < ⊤ := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖c * Real.exp (-‖w‖ ^ 2 / 2)‖ₑ) =
        fun w ↦ ENNReal.ofReal (c * Real.exp (-‖w‖ ^ 2 / 2)) :=
      funext fun w ↦ Real.eNorm_eq_ofReal (mul_nonneg hc_pos.le (Real.exp_pos _).le)
    have h1 : (stdGaussian (EuclideanSpace ℝ (Fin d))) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d),
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [heq, h1]; exact ENNReal.one_lt_top
  have hint_c : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (-‖w‖ ^ 2 / 2))
      volume := ⟨(by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
        c * Real.exp (-‖w‖ ^ 2 / 2)).aestronglyMeasurable, hfin⟩
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖w‖ ^ 2 / 2))) =
      fun w ↦ c⁻¹ * (c * Real.exp (-‖w‖ ^ 2 / 2)) from funext fun w ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, neg_div]]
  exact hint_c.const_mul c⁻¹

/-- The multivariate Student-t profile `q_ν(r) = (1 + r² / ν)^(-(ν + d) / 2)` is admissible for
every `d ≥ 1` and `ν > 0`. -/
theorem isAdmissibleRadialProfile_studentT {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν) :
    IsAdmissibleRadialProfile d (fun r : ℝ ↦ (1 + r ^ 2 / ν) ^ (-((ν + (d : ℝ)) / 2))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  rw [isAdmissibleRadialProfile_iff]
  have hexp_pos : 0 < (ν + (d : ℝ)) / 2 := by positivity
  have hexp_neg : -((ν + (d : ℝ)) / 2) < 0 := by linarith
  refine ⟨fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, fun r _ ↦ Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  · simp only [mem_Ici] at hr₁ hr₂
    exact Real.rpow_lt_rpow_of_neg (by positivity)
      (by linarith [div_lt_div_of_pos_right (show r₁ ^ 2 < r₂ ^ 2 by nlinarith) hν]) hexp_neg
  · let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2 / ν) ^ (-((ν + (d : ℝ)) / 2))
    have hf_cont : Continuous f :=
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖f w‖ₑ) =
      fun w ↦ (ENNReal.ofReal ∘ f) w from
      funext fun w ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _),
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (ENNReal.measurable_ofReal.comp hf_cont.measurable)]
    have hconst_u : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) -
          1)) * (ENNReal.ofReal ∘ f) (r • (u : EuclideanSpace ℝ (Fin d)))) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * (1 + r ^ 2 / ν) ^ (-((ν + d) / 2))) :=
      fun u ↦ setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        have hr0 : 0 < r := mem_Ioi.mp hr
        have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = r := by
          simp [norm_smul, Real.norm_of_nonneg hr0.le]
        simp only [Function.comp_apply, f, hnorm, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    simp_rw [hconst_u, lintegral_const]
    refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hle1 : ∫⁻ r in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (d - 1) * (1 + r ^ 2 / ν) ^ (-((ν + d) / 2))) ≤
          ∫⁻ _r in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_one.mpr (by
          have h1 : r ^ (d - 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2
          have h2 : (1 + r ^ 2 / ν) ^ (-((ν + (d : ℝ)) / 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos
              (by linarith [div_nonneg (sq_nonneg r) hν.le]) hexp_neg.le
          nlinarith [pow_nonneg hr.1.le (d - 1),
            Real.rpow_nonneg (by positivity : 0 ≤ 1 + r ^ 2 / ν) (-((ν + (d : ℝ)) / 2))])
      exact lt_of_le_of_lt hle1 (by simp [Real.volume_Ioc])
    · have htail :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ν) < -1) zero_lt_one).const_mul
          (ν ^ ((ν + (d : ℝ)) / 2))
      have hdom : ∫⁻ r in Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (d - 1) * (1 + r ^ 2 / ν) ^ (-((ν + d) / 2))) ≤
          ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (ν ^ ((ν + (d : ℝ)) / 2) * r ^ (-(1 + ν))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
        have hr0 : 0 < r := zero_lt_one.trans (mem_Ioi.mp hr)
        have hpow_le : (1 + r ^ 2 / ν) ^ (-((ν + (d : ℝ)) / 2)) ≤
            (r ^ 2 / ν) ^ (-((ν + (d : ℝ)) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp_neg.le
        have hrew : r ^ (d - 1) * (r ^ 2 / ν) ^ (-((ν + (d : ℝ)) / 2)) =
            ν ^ ((ν + (d : ℝ)) / 2) * r ^ (-(1 + ν)) := by
          rw [Real.div_rpow (sq_nonneg r) hν.le, div_eq_mul_inv, ← Real.rpow_neg hν.le, neg_neg,
            ← Real.rpow_natCast r (d - 1), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le,
            Nat.cast_sub hd, Nat.cast_one]
          calc r ^ ((d : ℝ) - 1) * (r ^ ((2 : ℝ) * -((ν + (d : ℝ)) / 2)) *
                ν ^ ((ν + (d : ℝ)) / 2))
              = ν ^ ((ν + (d : ℝ)) / 2) *
                  (r ^ ((d : ℝ) - 1) * r ^ (2 * -((ν + (d : ℝ)) / 2))) := by ring
            _ = ν ^ ((ν + (d : ℝ)) / 2) * r ^ (-(1 + ν)) := by
                  rw [← Real.rpow_add hr0]; congr 2; ring
        exact (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hr0.le _)).trans_eq hrew
      refine lt_of_le_of_lt hdom ?_
      have hfin := htail.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ (Real.eNorm_eq_ofReal (mul_nonneg
        (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg (zero_lt_one.trans hr).le _))).symm]
      exact hfin

/-! ### 3. Constrained MLE coincides with constrained LSE and Euclidean projection -/

/-- Strict uniqueness of the constrained LSE: for any nonempty closed convex set `Θ` and
observation `y`, `Optimization.metricProj Θ y` strictly minimizes `θ ↦ ‖y - θ‖` over `Θ`. -/
theorem metricProj_strictMin_norm {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∀ θ ∈ Θ, θ ≠ Optimization.metricProj Θ y →
      ‖y - Optimization.metricProj Θ y‖ < ‖y - θ‖ := by
  intro θ hθ hne
  have hvi := Optimization.inner_sub_metricProj_le_zero hΘne hΘcl hΘconv y hθ
  have hsq : ‖y - θ‖ ^ 2 =
      ‖y - Optimization.metricProj Θ y‖ ^ 2 -
        2 * ⟪y - Optimization.metricProj Θ y, θ - Optimization.metricProj Θ y⟫ +
        ‖θ - Optimization.metricProj Θ y‖ ^ 2 := by
    rw [show y - θ = (y - Optimization.metricProj Θ y) - (θ - Optimization.metricProj Θ y) by abel,
      norm_sub_sq_real]
  have hpos : 0 < ‖θ - Optimization.metricProj Θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt_sq : ‖y - Optimization.metricProj Θ y‖ ^ 2 < ‖y - θ‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (y - θ), norm_nonneg (y - Optimization.metricProj Θ y)]

/-- Strict uniqueness of the constrained MLE under any admissible radial model: for any
nonempty closed convex set `Θ`, `σ > 0`, and observation `y`, `Optimization.metricProj Θ y`
strictly maximizes `θ ↦ q(‖y - θ‖ / σ)` over `Θ`. -/
theorem radialMLE_eq_metricProj {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    {σ : ℝ} (hσ : 0 < σ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∀ θ ∈ Θ, θ ≠ Optimization.metricProj Θ y →
      q (‖y - θ‖ / σ) < q (‖y - Optimization.metricProj Θ y‖ / σ) := fun θ hθ hne ↦
  (isAdmissibleRadialProfile_iff d q).mp hq |>.1
    (div_nonneg (norm_nonneg _) hσ.le) (div_nonneg (norm_nonneg _) hσ.le)
    (div_lt_div_of_pos_right (metricProj_strictMin_norm hΘne hΘcl hΘconv y θ hθ hne) hσ)

/-- The Euclidean projection `Π_Θ(y)` attains the maximum constrained radial likelihood over `Θ`. -/
theorem radialMLE_le_metricProj {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    {σ : ℝ} (hσ : 0 < σ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∀ θ ∈ Θ, q (‖y - θ‖ / σ) ≤ q (‖y - Optimization.metricProj Θ y‖ / σ) := fun θ hθ ↦ by
  by_cases heq : θ = Optimization.metricProj Θ y
  · rw [heq]
  · exact (radialMLE_eq_metricProj hq hσ hΘne hΘcl hΘconv y θ hθ heq).le

/-- Uniqueness of the constrained MLE: any maximizer of `θ ↦ q(‖y - θ‖ / σ)` over `Θ` equals the
Euclidean projection `Π_Θ(y)`. -/
theorem radialMLE_unique {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    {σ : ℝ} (hσ : 0 < σ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (y : EuclideanSpace ℝ (Fin d)) {θhat : EuclideanSpace ℝ (Fin d)}
    (hmem : θhat ∈ Θ) (hmax : ∀ θ ∈ Θ, q (‖y - θ‖ / σ) ≤ q (‖y - θhat‖ / σ)) :
    θhat = Optimization.metricProj Θ y := by
  by_contra hne
  linarith [radialMLE_eq_metricProj hq hσ hΘne hΘcl hΘconv y θhat hmem hne,
    hmax (Optimization.metricProj Θ y) (Optimization.metricProj_mem hΘne hΘcl hΘconv y)]

/-- Equivalence between maximizing the radial likelihood and minimizing the Euclidean distance
over any nonempty closed convex constraint set `Θ`. -/
theorem radialMLE_iff_lse {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    {σ : ℝ} (hσ : 0 < σ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (y θhat : EuclideanSpace ℝ (Fin d)) (hmem : θhat ∈ Θ) :
    (∀ θ ∈ Θ, q (‖y - θ‖ / σ) ≤ q (‖y - θhat‖ / σ)) ↔
      ∀ θ ∈ Θ, ‖y - θhat‖ ≤ ‖y - θ‖ := by
  constructor
  · intro hmax θ hθ
    rw [radialMLE_unique hq hσ hΘne hΘcl hΘconv y hmem hmax]
    by_cases heq : θ = Optimization.metricProj Θ y
    · rw [heq]
    · exact (metricProj_strictMin_norm hΘne hΘcl hΘconv y θ hθ heq).le
  · intro hmin θ hθ
    by_cases heq : θhat = Optimization.metricProj Θ y
    · rw [heq]; exact radialMLE_le_metricProj hq hσ hΘne hΘcl hΘconv y θ hθ
    · exact absurd (hmin (Optimization.metricProj Θ y)
        (Optimization.metricProj_mem hΘne hΘcl hΘconv y))
        (not_le_of_gt (metricProj_strictMin_norm hΘne hΘcl hΘconv y θhat hmem heq))

/-! ### 4. Radial risk, diverging-noise convergence, and uniform convergence -/

/-- Radial risk `R_σ^{(q, η)}(θ; Θ) = E[η⁻¹ ‖Π_Θ(θ + σ W_q) - θ‖^η]`
under `W_q ~ radialMeasure d q`. -/
def radialRisk {d : ℕ} (q : ℝ → ℝ) (η σ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ w, η⁻¹ * ‖Optimization.metricProj Θ (θ + σ • w) - θ‖ ^ η ∂(radialMeasure d q)

/-- Definitional unfolding of `radialRisk`. -/
theorem radialRisk_def {d : ℕ} (q : ℝ → ℝ) (η σ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    radialRisk q η σ θ Θ =
      ∫ w, η⁻¹ * ‖Optimization.metricProj Θ (θ + σ • w) - θ‖ ^ η ∂(radialMeasure d q) := by
  rw [radialRisk]

/-- Limiting diverging-noise radial risk
`R_∞^{(η)}(θ; Θ) = E[η⁻¹ ‖Π_{F_Θ(U)}(θ) - θ‖^η]` under `U ~ Unif(S^{d-1})`. -/
def limitingRadialRisk {d : ℕ} (η : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    η⁻¹ * ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ -
      θ‖ ^ η ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `limitingRadialRisk`. -/
theorem limitingRadialRisk_def {d : ℕ} (η : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    limitingRadialRisk η θ Θ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        η⁻¹ * ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ -
          θ‖ ^ η ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  rw [limitingRadialRisk]

/-- `radialRisk` is nonnegative whenever `η ≥ 0`. -/
theorem radialRisk_nonneg {d : ℕ} (q : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) (σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ radialRisk q η σ θ Θ := by
  rw [radialRisk_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr hη) (Real.rpow_nonneg (norm_nonneg _) _)

/-- `limitingRadialRisk` is nonnegative whenever `η ≥ 0`. -/
theorem limitingRadialRisk_nonneg {d : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (θ : EuclideanSpace ℝ (Fin d)) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ limitingRadialRisk η θ Θ := by
  rw [limitingRadialRisk_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr hη) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma exists_norm_sub_rpow_bound {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) {η : ℝ} (hη : 0 < η)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ B : ℝ, ∀ y ∈ Θ, η⁻¹ * ‖y - θ‖ ^ η ≤ B := by
  obtain ⟨y₀, hy₀⟩ := hΘne
  refine ⟨η⁻¹ * (Metric.diam Θ + ‖y₀ - θ‖) ^ η, fun y hy ↦ ?_⟩
  have h1 : ‖y - θ‖ ≤ ‖y - y₀‖ + ‖y₀ - θ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y - y₀) (y₀ - θ)
  have h2 : ‖y - y₀‖ ≤ Metric.diam Θ := by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hy hy₀
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hη.le) (inv_nonneg.mpr hη.le)

private lemma measurable_limitingRadialRisk_integrand {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {η : ℝ} (hη : 0 < η) (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      η⁻¹ * ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ -
        θ‖ ^ η := by
  have hproj_cont := Optimization.continuous_metricProj Θ
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      η⁻¹ * ‖Optimization.metricProj Θ (θ + (n : ℝ) • (u : EuclideanSpace ℝ (Fin d))) - θ‖ ^ η)
    (fun n ↦ (continuous_const.mul ((by fun_prop : Continuous fun u :
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖Optimization.metricProj Θ (θ + (n : ℝ) • (u : EuclideanSpace ℝ (Fin d))) -
          θ‖).rpow_const fun _ ↦ Or.inr hη.le)).measurable)
    (tendsto_pi_nhds.mpr fun u ↦ ?_)
  have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
  have hu_unit : ‖(u : EuclideanSpace ℝ (Fin d))‖⁻¹ • (u : EuclideanSpace ℝ (Fin d)) =
      (u : EuclideanSpace ℝ (Fin d)) := by
    have : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [this, inv_one, one_smul]
  have htend := (tendsto_convexProj_large_noise_of_ne_zero hΘne hΘcmp hΘconv (θ := θ) hu_ne).comp
    tendsto_natCast_atTop_atTop
  rw [hu_unit] at htend
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ η⁻¹ * ‖x - θ‖ ^ η :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hη.le)
  exact hcont.continuousAt.tendsto.comp htend

/-- Pointwise diverging-noise convergence of the radial risk: for `d ≥ 1`, any admissible radial
profile `q`, any `η > 0`, nonempty compact convex `Θ`, and any `θ ∈ ℝ^d`,
`R_σ^{(q, η)}(θ; Θ) → R_∞^{(η)}(θ; Θ)` as `σ → ∞`. -/
theorem tendsto_radialRisk_atTop {d : ℕ} (hd : 0 < d) {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) {η : ℝ} (hη : 0 < η)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun σ : ℝ ↦ radialRisk q η σ θ Θ) atTop (𝓝 (limitingRadialRisk η θ Θ)) := by
  have : IsProbabilityMeasure (radialMeasure d q) := isProbabilityMeasure_radialMeasure hq
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    η⁻¹ * ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ - θ‖ ^ η
  have hg_meas : Measurable g := measurable_limitingRadialRisk_integrand hΘne hΘcmp hΘconv hη θ
  have hlim_eq : limitingRadialRisk η θ Θ =
      ∫ w, g (TauCeti.sphereDirection e w) ∂(radialMeasure d q) := by
    rw [limitingRadialRisk_def, ← radialMeasure_map_sphereDirection hq e,
      integral_map (TauCeti.measurable_sphereDirection e).aemeasurable hg_meas.aestronglyMeasurable]
  rw [hlim_eq]
  simp_rw [radialRisk_def]
  obtain ⟨B, hB⟩ := exists_norm_sub_rpow_bound hΘne hΘcmp hη θ
  have hproj_cont := Optimization.continuous_metricProj Θ
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
  · refine Eventually.of_forall fun σ ↦ (continuous_const.mul ((by fun_prop : Continuous fun
      w : EuclideanSpace ℝ (Fin d) ↦
        ‖Optimization.metricProj Θ (θ + σ • w) - θ‖).rpow_const fun _ ↦
          Or.inr hη.le)).aestronglyMeasurable
  · refine Eventually.of_forall fun σ ↦ ae_of_all _ fun w ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hη.le)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hB _ (Optimization.metricProj_mem hΘne hΘcmp.isClosed hΘconv _)
  · filter_upwards [radialMeasure_ae_ne_zero hd q] with w hw
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ η⁻¹ * ‖x - θ‖ ^ η :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ ↦ Or.inr hη.le)
    have htend := hcont.continuousAt.tendsto.comp
      (tendsto_convexProj_large_noise_of_ne_zero hΘne hΘcmp hΘconv (θ := θ) hw)
    dsimp only [g]
    rw [TauCeti.coe_sphereDirection_of_ne_zero e hw, NormedSpace.normalize]
    exact htend

private lemma norm_metricProj_sub_le_diam {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Optimization.metricProj Θ x - θ‖ ≤ Metric.diam Θ := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hΘcmp.isBounded
    (Optimization.metricProj_mem ⟨θ, hθ⟩ hΘcmp.isClosed hΘconv x) hθ

private lemma integrable_radialRisk_integrand {d : ℕ} {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) {η : ℝ} (hη : 0 < η) (σ : ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) (hθ : θ ∈ Θ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      η⁻¹ * ‖Optimization.metricProj Θ (θ + σ • w) - θ‖ ^ η) (radialMeasure d q) := by
  have : IsProbabilityMeasure (radialMeasure d q) := isProbabilityMeasure_radialMeasure hq
  have hproj_cont := Optimization.continuous_metricProj Θ
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      η⁻¹ * ‖Optimization.metricProj Θ (θ + σ • w) - θ‖ ^ η :=
    continuous_const.mul ((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • w) - θ‖).rpow_const fun _ ↦ Or.inr hη.le)
  refine Integrable.mono' (integrable_const (η⁻¹ * Metric.diam Θ ^ η))
    hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (norm_metricProj_sub_le_diam hΘcmp hΘconv hθ _) hη.le) (inv_nonneg.mpr hη.le)

/-- Diameter bound on `radialRisk`: for `θ ∈ Θ`, `radialRisk q η σ θ Θ ≤ η⁻¹ * (diam Θ)^η`. -/
theorem radialRisk_le_diam_rpow {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    {η : ℝ} (hη : 0 < η) (σ : ℝ) {θ : EuclideanSpace ℝ (Fin d)}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) (hθ : θ ∈ Θ) :
    radialRisk q η σ θ Θ ≤ η⁻¹ * Metric.diam Θ ^ η := by
  have : IsProbabilityMeasure (radialMeasure d q) := isProbabilityMeasure_radialMeasure hq
  rw [radialRisk_def]
  calc ∫ w, η⁻¹ * ‖Optimization.metricProj Θ (θ + σ • w) - θ‖ ^ η ∂(radialMeasure d q)
      ≤ ∫ _w, η⁻¹ * Metric.diam Θ ^ η ∂(radialMeasure d q) :=
        integral_mono (integrable_radialRisk_integrand hq hη σ hΘcmp hΘconv hθ)
          (integrable_const _) fun w ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (norm_nonneg _) (norm_metricProj_sub_le_diam hΘcmp hΘconv hθ _) hη.le)
            (inv_nonneg.mpr hη.le)
    _ = η⁻¹ * Metric.diam Θ ^ η := by simp

/-- Diameter bound on `limitingRadialRisk`: for `d ≥ 1` and `θ ∈ Θ`,
`limitingRadialRisk η θ Θ ≤ η⁻¹ * (diam Θ)^η`. -/
theorem limitingRadialRisk_le_diam_rpow {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 0 < η)
    {θ : EuclideanSpace ℝ (Fin d)} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) (hθ : θ ∈ Θ) :
    limitingRadialRisk η θ Θ ≤ η⁻¹ * Metric.diam Θ ^ η :=
  le_of_tendsto
    (tendsto_radialRisk_atTop hd (isAdmissibleRadialProfile_gaussian d) hη ⟨θ, hθ⟩ hΘcmp hΘconv θ)
    (Eventually.of_forall fun σ ↦
      radialRisk_le_diam_rpow (isAdmissibleRadialProfile_gaussian d) hη σ hΘcmp hΘconv hθ)

private lemma abs_inv_mul_rpow_sub_le {η D a b : ℝ} (hη : 1 < η)
    (ha0 : 0 ≤ a) (haD : a ≤ D) (hb0 : 0 ≤ b) (hbD : b ≤ D) :
    |η⁻¹ * a ^ η - η⁻¹ * b ^ η| ≤ D ^ (η - 1) * |a - b| := by
  have hη_pos : 0 < η := by linarith
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) D,
      HasDerivWithinAt (fun t : ℝ ↦ η⁻¹ * t ^ η) (x ^ (η - 1)) (Set.Icc 0 D) x := fun x _ ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := η) (x := x) (Or.inr hη.le)).const_mul η⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul] at h1
    exact h1.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) D, ‖x ^ (η - 1)‖ ≤ D ^ (η - 1) := fun x hx ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_rpow hx.1 hx.2 (by linarith)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc 0 D) ⟨hb0, hbD⟩ ⟨ha0, haD⟩

/-- Uniform Lipschitz bound for `θ ↦ radialRisk q η σ θ Θ` on a compact convex set `Θ` when `η > 1`,
with constant `2 * (diam Θ)^(η - 1)` independent of `σ`. -/
theorem radialRisk_lipschitz {d : ℕ} {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile d q)
    {η : ℝ} (hη : 1 < η) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) (σ : ℝ)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    |radialRisk q η σ θ Θ - radialRisk q η σ θ' Θ| ≤
      2 * Metric.diam Θ ^ (η - 1) * ‖θ - θ'‖ := by
  have : IsProbabilityMeasure (radialMeasure d q) := isProbabilityMeasure_radialMeasure hq
  have hη_pos : 0 < η := by linarith
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    η⁻¹ * ‖Optimization.metricProj Θ (θ + σ • w) - θ‖ ^ η
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    η⁻¹ * ‖Optimization.metricProj Θ (θ' + σ • w) - θ'‖ ^ η
  have hf_int := integrable_radialRisk_integrand hq hη_pos σ hΘcmp hΘconv hθ
  have hg_int := integrable_radialRisk_integrand hq hη_pos σ hΘcmp hΘconv hθ'
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
      |f w - g w| ≤ 2 * Metric.diam Θ ^ (η - 1) * ‖θ - θ'‖ := fun w ↦ by
    set a := Optimization.metricProj Θ (θ + σ • w) - θ
    set b := Optimization.metricProj Θ (θ' + σ • w) - θ'
    have hproj_dist : ‖Optimization.metricProj Θ (θ + σ • w) -
        Optimization.metricProj Θ (θ' + σ • w)‖ ≤ ‖θ - θ'‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_right_eq_sub] using
        (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul (θ + σ • w) (θ' + σ • w)
    have hab : ‖a - b‖ ≤ 2 * ‖θ - θ'‖ := by
      rw [show a - b = (Optimization.metricProj Θ (θ + σ • w) -
          Optimization.metricProj Θ (θ' + σ • w)) - (θ - θ') by simp only [a, b]; abel]
      linarith [norm_sub_le (Optimization.metricProj Θ (θ + σ • w) -
        Optimization.metricProj Θ (θ' + σ • w)) (θ - θ')]
    calc |f w - g w|
        ≤ Metric.diam Θ ^ (η - 1) * |‖a‖ - ‖b‖| := abs_inv_mul_rpow_sub_le hη (norm_nonneg _)
          (norm_metricProj_sub_le_diam hΘcmp hΘconv hθ _) (norm_nonneg _)
          (norm_metricProj_sub_le_diam hΘcmp hΘconv hθ' _)
      _ ≤ Metric.diam Θ ^ (η - 1) * ‖a - b‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b)
            (Real.rpow_nonneg Metric.diam_nonneg _)
      _ ≤ Metric.diam Θ ^ (η - 1) * (2 * ‖θ - θ'‖) :=
          mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg Metric.diam_nonneg _)
      _ = 2 * Metric.diam Θ ^ (η - 1) * ‖θ - θ'‖ := by ring
  rw [radialRisk_def, radialRisk_def, ← integral_sub hf_int hg_int]
  calc |∫ w, (f w - g w) ∂(radialMeasure d q)|
      ≤ ∫ w, |f w - g w| ∂(radialMeasure d q) := abs_integral_le_integral_abs
    _ ≤ ∫ _w, 2 * Metric.diam Θ ^ (η - 1) * ‖θ - θ'‖ ∂(radialMeasure d q) :=
        integral_mono (hf_int.sub hg_int).abs (integrable_const _) hpt
    _ = 2 * Metric.diam Θ ^ (η - 1) * ‖θ - θ'‖ := by simp

/-- Lipschitz regularity of `θ ↦ limitingRadialRisk η θ Θ` on compact convex `Θ` for `η > 1`. -/
theorem limitingRadialRisk_lipschitz {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 1 < η)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    |limitingRadialRisk η θ Θ - limitingRadialRisk η θ' Θ| ≤
      2 * Metric.diam Θ ^ (η - 1) * ‖θ - θ'‖ := by
  have hη_pos : 0 < η := by linarith
  have hq := isAdmissibleRadialProfile_gaussian d
  have htend : Tendsto (fun σ : ℝ ↦ |radialRisk _ η σ θ Θ - radialRisk _ η σ θ' Θ|) atTop
      (𝓝 |limitingRadialRisk η θ Θ - limitingRadialRisk η θ' Θ|) :=
    ((tendsto_radialRisk_atTop hd hq hη_pos ⟨θ, hθ⟩ hΘcmp hΘconv θ).sub
      (tendsto_radialRisk_atTop hd hq hη_pos ⟨θ', hθ'⟩ hΘcmp hΘconv θ')).abs
  exact le_of_tendsto htend
    (Eventually.of_forall fun σ ↦ radialRisk_lipschitz hq hη hΘcmp hΘconv σ hθ hθ')

private lemma bddAbove_abs_radialRisk_sub {d : ℕ} (hd : 0 < d) {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) {η : ℝ} (hη : 0 < η) (σ : ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) :
    BddAbove ((fun θ ↦ |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|) '' Θ) :=
  ⟨η⁻¹ * Metric.diam Θ ^ η, by
    rintro _ ⟨θ, hθ, rfl⟩; rw [abs_le]
    exact ⟨by linarith [radialRisk_nonneg q hη.le σ θ Θ,
        limitingRadialRisk_le_diam_rpow hd hη hΘcmp hΘconv hθ],
      by linarith [radialRisk_le_diam_rpow hq hη σ hΘcmp hΘconv hθ,
        limitingRadialRisk_nonneg hη.le θ Θ]⟩⟩

/-- Uniform convergence of `radialRisk q η σ · Θ` to `limitingRadialRisk η · Θ` over any nonempty
compact convex set `Θ` as `σ → ∞`, whenever `η > 1`. -/
theorem tendsto_sSup_abs_radialRisk_sub_limitingRadialRisk {d : ℕ} (hd : 0 < d) {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) {η : ℝ} (hη : 1 < η)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) :
    Tendsto (fun σ : ℝ ↦ sSup ((fun θ ↦ |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|) '' Θ))
      atTop (𝓝 0) := by
  have hη_pos : 0 < η := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := 4 * Metric.diam Θ ^ (η - 1) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ Metric.diam Θ ^ (η - 1) := Real.rpow_nonneg Metric.diam_nonneg _
    dsimp [L]; linarith
  let δ : ℝ := ε / (3 * L)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨F, hFΘ, hFfin, hcover⟩ := hΘcmp.elim_finite_subcover_image
    (fun (y : EuclideanSpace ℝ (Fin d)) _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hδ_pos))
  have hpt : ∀ y ∈ hFfin.toFinset,
      ∀ᶠ σ : ℝ in atTop, |radialRisk q η σ y Θ - limitingRadialRisk η y Θ| < ε / 3 := fun y _ ↦ by
    obtain ⟨σ₀, hσ₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_radialRisk_atTop hd hq hη_pos hΘne hΘcmp hΘconv y) (ε / 3) (by positivity)
    exact eventually_atTop.mpr ⟨σ₀, fun σ hσ ↦ by simpa [Real.dist_eq] using hσ₀ σ hσ⟩
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp ((Filter.eventually_all_finset hFfin.toFinset).mpr hpt)
  refine ⟨σ₀, fun σ hσ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hbdd := bddAbove_abs_radialRisk_sub hd hq hη_pos σ hΘcmp hΘconv
  have hnonneg : 0 ≤ sSup ((fun θ ↦ |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|) '' Θ) :=
    let ⟨θ₀, hθ₀⟩ := hΘne; le_trans (abs_nonneg _) (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
  have hle : sSup ((fun θ ↦ |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|) '' Θ) ≤
      2 * ε / 3 := by
    refine csSup_le (hΘne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨y, hyF, hθball⟩ := mem_iUnion₂.mp (hcover hθ)
    have hyΘ : y ∈ Θ := hFΘ hyF
    have hdist : ‖θ - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hθball
    have h1 := radialRisk_lipschitz hq hη hΘcmp hΘconv σ hθ hyΘ
    have h2 := hσ₀ σ hσ y ((Set.Finite.mem_toFinset hFfin).mpr hyF)
    have h3 := limitingRadialRisk_lipschitz hd hη hΘcmp hΘconv hyΘ hθ
    rw [norm_sub_rev] at h3
    have h4 : 4 * Metric.diam Θ ^ (η - 1) * ‖θ - y‖ ≤ ε / 3 :=
      (mul_le_mul (by dsimp [L]; linarith) hdist.le (norm_nonneg _) hL_pos.le).trans_eq
        (by dsimp [δ]; field_simp [hL_pos.ne'])
    calc |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|
        ≤ |radialRisk q η σ θ Θ - radialRisk q η σ y Θ| +
          (|radialRisk q η σ y Θ - limitingRadialRisk η y Θ| +
            |limitingRadialRisk η y Θ - limitingRadialRisk η θ Θ|) :=
          (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
      _ ≤ 2 * Metric.diam Θ ^ (η - 1) * ‖θ - y‖ +
          (ε / 3 + 2 * Metric.diam Θ ^ (η - 1) * ‖θ - y‖) :=
          add_le_add h1 (add_le_add h2.le h3)
      _ = 4 * Metric.diam Θ ^ (η - 1) * ‖θ - y‖ + ε / 3 := by ring
      _ ≤ ε / 3 + ε / 3 := add_le_add_left h4 (ε / 3)
      _ = 2 * ε / 3 := by ring
  rw [abs_of_nonneg hnonneg]; linarith

/-- Convergence of the worst-case radial risk `sup_{θ ∈ Θ} R_σ^{(q, η)}(θ; Θ)` to the worst-case
limiting radial risk as `σ → ∞` whenever `η > 1`. -/
theorem tendsto_sSup_radialRisk_atTop {d : ℕ} (hd : 0 < d) {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile d q) {η : ℝ} (hη : 1 < η)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) :
    Tendsto (fun σ : ℝ ↦ sSup ((fun θ ↦ radialRisk q η σ θ Θ) '' Θ)) atTop
      (𝓝 (sSup ((fun θ ↦ limitingRadialRisk η θ Θ) '' Θ))) := by
  have hη_pos : 0 < η := by linarith
  have hbdd_inf : BddAbove ((fun θ ↦ limitingRadialRisk η θ Θ) '' Θ) := ⟨η⁻¹ * Metric.diam Θ ^ η,
    by rintro _ ⟨θ, hθ, rfl⟩; exact limitingRadialRisk_le_diam_rpow hd hη_pos hΘcmp hΘconv hθ⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun σ ↦ ?_)
    (tendsto_sSup_abs_radialRisk_sub_limitingRadialRisk hd hq hη hΘne hΘcmp hΘconv))
  have hbdd_σ : BddAbove ((fun θ ↦ radialRisk q η σ θ Θ) '' Θ) := ⟨η⁻¹ * Metric.diam Θ ^ η,
    by rintro _ ⟨θ, hθ, rfl⟩; exact radialRisk_le_diam_rpow hq hη_pos σ hΘcmp hΘconv hθ⟩
  have hbdd_diff := bddAbove_abs_radialRisk_sub hd hq hη_pos σ hΘcmp hΘconv
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hsub : sSup ((fun θ ↦ limitingRadialRisk η θ Θ) '' Θ) ≤
        sSup ((fun θ ↦ radialRisk q η σ θ Θ) '' Θ) +
          sSup ((fun θ ↦ |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|) '' Θ) := by
      refine csSup_le (hΘne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      linarith [le_csSup hbdd_σ ⟨θ, hθ, rfl⟩, le_csSup hbdd_diff ⟨θ, hθ, rfl⟩,
        neg_abs_le (radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ)]
    linarith
  · have hsub : sSup ((fun θ ↦ radialRisk q η σ θ Θ) '' Θ) ≤
        sSup ((fun θ ↦ limitingRadialRisk η θ Θ) '' Θ) +
          sSup ((fun θ ↦ |radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ|) '' Θ) := by
      refine csSup_le (hΘne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      linarith [le_csSup hbdd_inf ⟨θ, hθ, rfl⟩, le_csSup hbdd_diff ⟨θ, hθ, rfl⟩,
        le_abs_self (radialRisk q η σ θ Θ - limitingRadialRisk η θ Θ)]
    linarith

/-! ### 5. Polytope vertex-sum representation of `limitingRadialRisk` -/

/-- Explicit vertex-sum representation of `limitingRadialRisk` for any convex polytope
`Θ = conv {v₁, ..., v_K}` with distinct vertices (`d ≥ 1`, `K ≥ 1`), any `η > 0`, and any `θ`. -/
theorem polytope_limitingRadialRisk_eq_sum {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {η : ℝ} (hη : 0 < η) (θ : EuclideanSpace ℝ (Fin d)) :
    limitingRadialRisk η θ (convexHull ℝ (Set.range v)) =
      η⁻¹ * ∑ i : Fin K,
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            (u : EuclideanSpace ℝ (Fin d)) ∈
              Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)} *
          ‖v i - θ‖ ^ η := by
  have hΘne : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v ⟨0, hK⟩, subset_convexHull ℝ _ ⟨⟨0, hK⟩, rfl⟩⟩
  have hΘcmp : IsCompact (convexHull ℝ (Set.range v)) :=
    (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hΘconv : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ γ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hg_meas := measurable_limitingRadialRisk_integrand hΘne hΘcmp hΘconv hη θ
  conv_lhs =>
    rw [limitingRadialRisk_def, ← TauCeti.Probability.stdGaussian_map_sphereDirection e,
      integral_map (TauCeti.measurable_sphereDirection e).aemeasurable hg_meas.aestronglyMeasurable]
  let A : Fin K → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ {z | polytopeArgmax hK v z = i}
  have hA_meas : ∀ i : Fin K, MeasurableSet (A i) := fun i ↦
    measurable_polytopeArgmax hK v (measurableSet_singleton i)
  have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
        η⁻¹ * ‖Optimization.metricProj
          (exposedFace (convexHull ℝ (Set.range v))
            (TauCeti.sphereDirection e z : EuclideanSpace ℝ (Fin d))) θ - θ‖ ^ η) =ᵐ[γ]
      fun z ↦ ∑ i : Fin K, (A i).indicator (fun _ ↦ η⁻¹ * ‖v i - θ‖ ^ η) z := by
    filter_upwards [stdGaussian_ae_ne_zero hd,
      polytope_supportFaceSet_ae_singleton hd hK hv hZ] with z hz hface
    simp only [id_eq] at hface
    rw [TauCeti.coe_sphereDirection_of_ne_zero e hz, NormedSpace.normalize, hface,
      mem_singleton_iff.mp (Optimization.metricProj_mem (singleton_nonempty _) isClosed_singleton
        (convex_singleton _) θ)]
    symm
    rw [Finset.sum_eq_single (polytopeArgmax hK v z)]
    · exact indicator_of_mem (s := A (polytopeArgmax hK v z)) rfl _
    · exact fun i _ hi ↦ indicator_of_notMem (s := A i) (fun hmem ↦ hi hmem.symm) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_const _).indicator (hA_meas i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hA_meas i), smul_eq_mul]
  have hprob := polytope_argmax_prob_eq_normalCone hd hK hv hZ i
  simp only [id_eq] at hprob
  rw [show γ.real (A i) = γ.real {z | polytopeArgmax hK v z = i} from rfl, hprob]
  ring

/-! ### 6. Pointwise risk reversal in the running example (Theorem `thm:radial-beta-eta`) -/

private def radialThetaSVerts (c : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => v1
  | 1 => v2 c

private lemma radialThetaS_eq_convexHull_range (c : ℝ) :
    thetaS c = convexHull ℝ (Set.range (radialThetaSVerts c)) := by
  rw [thetaS_def]; congr 1; ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, radialThetaSVerts,
    IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff]
  tauto

private lemma injective_radialThetaSVerts (c : ℝ) : Function.Injective (radialThetaSVerts c) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [radialThetaSVerts] at hij ⊢ <;>
    exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)

private def radialThetaLVerts (c : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => v1
  | 1 => v2 c
  | 2 => v3

private lemma radialThetaL_eq_convexHull_range (c : ℝ) :
    thetaL c = convexHull ℝ (Set.range (radialThetaLVerts c)) := by
  rw [thetaL_def]; congr 1; ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, radialThetaLVerts,
    IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff]
  tauto

private lemma injective_radialThetaLVerts {c : ℝ} (hc : 0 < c) :
    Function.Injective (radialThetaLVerts c) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp only [radialThetaLVerts] at hij ⊢
  all_goals first
    | (have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij; simp at h; done)
    | (have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij
       simp only [v2_apply_zero, v3_apply_zero] at h
       first | exact absurd h (inv_pos.mpr hc).ne' | exact absurd h (inv_pos.mpr hc).ne)

private lemma norm_v2_rpow (c η : ℝ) : ‖v2 c‖ ^ η = (alphaC c) ^ (η / 2) := by
  rw [show ‖v2 c‖ = (alphaC c) ^ ((1 : ℝ) / 2) by
    rw [← Real.sqrt_eq_rpow, ← norm_v2_sq c, Real.sqrt_sq (norm_nonneg _)],
    ← Real.rpow_mul (alphaC_pos c).le]
  ring_nf

/-- Limiting radial risk on `Θ_S = conv {v₁, v₂(c)}` at `θ⋆ = v₁`:
`R_∞^{(η)}(v₁; Θ_S) = η⁻¹ * ((1 / 2) * α_c^(η / 2))`. -/
theorem limitingRadialRisk_thetaS_v1 (c : ℝ) {η : ℝ} (hη : 0 < η) :
    limitingRadialRisk η v1 (thetaS c) = η⁻¹ * ((1 / 2) * (alphaC c) ^ (η / 2)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let v := radialThetaSVerts c
  have hv2_ne : v2 c ≠ 0 :=
    fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  have hprob1 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v 1)} =
      1 / 2 := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
          Optimization.normalCone (convexHull ℝ (Set.range v)) (v 1)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 ≤ ⟪v2 c, (u : EuclideanSpace ℝ (Fin 2))⟫} := by
      ext u; simp only [mem_ofPred_eq]
      rw [mem_normalCone_polytope_vertex_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
        IsEmpty.forall_iff]
      simp [v, radialThetaSVerts, v1_def]
    rw [hset]
    exact uniformSphereMeasure_halfSpace_eq_half (by decide) hv2_ne
  rw [radialThetaS_eq_convexHull_range,
    polytope_limitingRadialRisk_eq_sum (by decide) (by decide)
      (injective_radialThetaSVerts c) hη v1, Fin.sum_univ_two, hprob1]
  simp only [radialThetaSVerts, v1_def, sub_self, norm_zero, Real.zero_rpow hη.ne',
    mul_zero, sub_zero, zero_add, norm_v2_rpow]

/-- Limiting radial risk on `Θ_L = conv {v₁, v₂(c), v₃}` at `θ⋆ = v₁` for `c > 0`, `η > 0`:
`R_∞^{(η)}(v₁; Θ_L) = η⁻¹ * ((1 / 4 + arctan(c⁻¹) / (2 π)) * α_c^(η / 2) + 1 / 4)`. -/
theorem limitingRadialRisk_thetaL_v1 {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    limitingRadialRisk η v1 (thetaL c) =
      η⁻¹ * ((1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) * (alphaC c) ^ (η / 2) + 1 / 4) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let v := radialThetaLVerts c
  let C := convexHull ℝ (Set.range v)
  have hprob1 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (v 1)} =
      1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi) := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (v 1)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 ∧
          0 ≤ c⁻¹ * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} := by
      ext u; simp only [mem_ofPred_eq]; rw [mem_normalCone_polytope_vertex_iff]
      refine ⟨fun h ↦ ?_, fun ⟨hu0, hlin⟩ j ↦ ?_⟩
      · have h0 := h 0; have h2 := h 2
        simp only [v, radialThetaLVerts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, v3_apply_zero, v3_apply_one,
          mul_zero, add_zero, mul_one, mul_comm ((u : EuclideanSpace ℝ (Fin 2)) 0)] at h0 h2
        exact ⟨nonneg_of_mul_nonneg_right (by linarith) (inv_pos.mpr hc), h0⟩
      · fin_cases j <;> simp only [v, radialThetaLVerts, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, v3_apply_zero,
          v3_apply_one, mul_zero, add_zero, mul_one, mul_comm ((u : EuclideanSpace ℝ (Fin 2)) 0),
          le_refl]
        · exact hlin
        · linarith [mul_nonneg (inv_pos.mpr hc).le hu0]
    rw [hset, uniformSphere_fin2_real_nonneg_fst_and_linear_nonneg c⁻¹]
  have hprob2 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (v 2)} = 1 / 4 := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (v 2)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 ∧
          0 ≤ (0 : ℝ) * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} := by
      ext u; simp only [mem_ofPred_eq, zero_mul, zero_add]; rw [mem_normalCone_polytope_vertex_iff]
      refine ⟨fun h ↦ ?_, fun ⟨hu0, hu1⟩ j ↦ ?_⟩
      · have h0 := h 0; have h1 := h 1
        simp only [v, radialThetaLVerts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, v3_apply_zero, v3_apply_one,
          mul_zero, add_zero, mul_one, mul_comm ((u : EuclideanSpace ℝ (Fin 2)) 0)] at h0 h1
        have hneg := nonneg_of_mul_nonneg_right
          (show 0 ≤ c⁻¹ * (-((u : EuclideanSpace ℝ (Fin 2)) 0)) by linarith) (inv_pos.mpr hc)
        exact ⟨by linarith, by linarith⟩
      · fin_cases j <;> simp only [v, radialThetaLVerts, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, v3_apply_zero,
          v3_apply_one, mul_zero, add_zero, mul_one, mul_comm ((u : EuclideanSpace ℝ (Fin 2)) 0),
          le_refl]
        · linarith
        · linarith [mul_nonneg (inv_pos.mpr hc).le (neg_nonneg.mpr hu0)]
    rw [hset, uniformSphere_fin2_real_nonpos_fst_and_linear_nonneg 0]; simp
  have hv3_norm : ‖v3‖ = 1 := by nlinarith [norm_v3_sq, norm_nonneg v3]
  rw [radialThetaL_eq_convexHull_range, polytope_limitingRadialRisk_eq_sum (by decide) (by decide)
      (injective_radialThetaLVerts hc) hη v1, Fin.sum_univ_three, hprob1, hprob2]
  simp only [radialThetaLVerts, v1_def, sub_self, norm_zero, Real.zero_rpow hη.ne',
    mul_zero, sub_zero, zero_add, norm_v2_rpow, hv3_norm, Real.one_rpow, mul_one]

private lemma half_mul_le_arctan {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  let g : ℝ → ℝ := fun s ↦ Real.arctan s - s / 2
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun s : ℝ ↦ (1 + s ^ 2)⁻¹ - 1 / 2) (by fun_prop) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · have h2 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      convert ((Real.hasDerivAt_arctan s).sub h2).hasDerivWithinAt using 1
      simp only [one_div]
    · rw [interior_Icc, mem_Ioo] at hs
      have hden : 1 + s ^ 2 ≤ 2 := by nlinarith [hs.1, hs.2]
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < 1 + s ^ 2) hden, show (1 / 2 : ℝ) =
        2⁻¹ by norm_num]
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [g] at h0
  simpa only [Real.arctan_zero, zero_div, sub_self, sub_nonneg] using h0

private lemma eventually_radialRisk_thetaL_lt_thetaS {q : ℝ → ℝ}
    (hq : IsAdmissibleRadialProfile 2 q) {η c : ℝ} (hη : 0 < η)
    (hlim : limitingRadialRisk η v1 (thetaL c) < limitingRadialRisk η v1 (thetaS c)) :
    ∃ σ₁ : ℝ, ∀ σ ≥ σ₁,
      radialRisk q η σ v1 (thetaL c) < radialRisk q η σ v1 (thetaS c) := by
  have hd : (0 : ℕ) < 2 := by decide
  have htend := (tendsto_radialRisk_atTop hd hq hη (nonempty_thetaS c) (isCompact_thetaS c)
    (convex_thetaS c) v1).sub (tendsto_radialRisk_atTop hd hq hη (nonempty_thetaL c)
    (isCompact_thetaL c) (convex_thetaL c) v1)
  obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (sub_pos.mpr hlim)))
  exact ⟨σ₁, fun σ hσ ↦ sub_pos.mp (hσ₁ σ hσ)⟩

/-- Pointwise risk reversal in the running example for every radial exponent `η > 1` (and for all
`c ∈ (0, 1)` when `η ≥ 2`). -/
theorem radial_beta_eta_pointwise_reversal :
    (∀ η : ℝ, 1 < η → ∃ c_η : ℝ, 0 < c_η ∧
      ∀ q : ℝ → ℝ, IsAdmissibleRadialProfile 2 q → ∀ c ∈ Set.Ioo (0 : ℝ) c_η,
        ∃ σ₁ : ℝ, ∀ σ ≥ σ₁,
          radialRisk q η σ v1 (thetaL c) < radialRisk q η σ v1 (thetaS c)) ∧
    (∀ η : ℝ, 2 ≤ η → ∀ q : ℝ → ℝ, IsAdmissibleRadialProfile 2 q →
      ∀ c ∈ Set.Ioo (0 : ℝ) 1,
        ∃ σ₁ : ℝ, ∀ σ ≥ σ₁,
          radialRisk q η σ v1 (thetaL c) < radialRisk q η σ v1 (thetaS c)) := by
  constructor
  · intro η hη
    have hη_pos : 0 < η := by linarith
    have hη1_pos : 0 < η - 1 := sub_pos.mpr hη
    let c_η : ℝ := Real.pi ^ (-(η - 1)⁻¹)
    have hc_η_lt_one : c_η < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by linarith [Real.pi_gt_three]) (neg_lt_zero.mpr (inv_pos.mpr hη1_pos))
    refine ⟨c_η, Real.rpow_pos_of_pos Real.pi_pos _, fun q hq c hc ↦
      eventually_radialRisk_thetaL_lt_thetaS hq hη_pos ?_⟩
    have hc_pos : 0 < c := hc.1
    rw [limitingRadialRisk_thetaS_v1 c hη_pos, limitingRadialRisk_thetaL_v1 hc_pos hη_pos]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hη_pos)
    have hatan_id : 1 / 4 - Real.arctan c⁻¹ / (2 * Real.pi) = Real.arctan c / (2 * Real.pi) := by
      rw [Real.arctan_inv_of_pos hc_pos]; field_simp [Real.two_pi_pos.ne']; ring
    rw [← sub_pos, show (1 / 2) * (alphaC c) ^ (η / 2) -
        ((1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) * (alphaC c) ^ (η / 2) + 1 / 4) =
        (Real.arctan c / (2 * Real.pi)) * (alphaC c) ^ (η / 2) - 1 / 4 by rw [← hatan_id]; ring]
    have hα_ge : (c⁻¹) ^ η ≤ (alphaC c) ^ (η / 2) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _)
        (by rw [alphaC_def]; linarith : c⁻¹ ^ 2 ≤ alphaC c) (by positivity : 0 ≤ η / 2)
      rwa [show (c⁻¹ ^ 2) ^ (η / 2) = (c⁻¹) ^ η by
        rw [← Real.rpow_natCast c⁻¹ 2, ← Real.rpow_mul (inv_pos.mpr hc_pos).le]; ring_nf] at h1
    have hatan_ge : c / (4 * Real.pi) ≤ Real.arctan c / (2 * Real.pi) := by
      have h2 := div_le_div_of_nonneg_right
        (half_mul_le_arctan hc_pos.le (hc.2.trans hc_η_lt_one).le) Real.two_pi_pos.le
      linarith [show (c / 2) / (2 * Real.pi) = c / (4 * Real.pi) by ring]
    have hpi_lt : Real.pi < (c⁻¹) ^ (η - 1) := by
      have hinv := (lt_inv_comm₀ (Real.rpow_pos_of_pos Real.pi_pos _) hc_pos).mpr
        (by simpa only [c_η, Real.rpow_neg Real.pi_pos.le] using hc.2 :
          c < (Real.pi ^ ((η - 1)⁻¹))⁻¹)
      have h2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos Real.pi_pos _).le hinv hη1_pos
      rwa [← Real.rpow_mul Real.pi_pos.le, inv_mul_cancel₀ hη1_pos.ne', Real.rpow_one] at h2
    have hprod : c * (c⁻¹) ^ η = (c⁻¹) ^ (η - 1) := by
      rw [show (c⁻¹) ^ η = (c⁻¹) ^ (1 : ℝ) * (c⁻¹) ^ (η - 1) by
        rw [← Real.rpow_add (inv_pos.mpr hc_pos)]; ring_nf, Real.rpow_one,
        ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    have hlow : 1 / 4 < (c / (4 * Real.pi)) * (c⁻¹) ^ η := by
      rw [div_mul_eq_mul_div, hprod, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)
        (by positivity : 0 < 4 * Real.pi)]
      linarith
    have hmid := mul_le_mul hatan_ge hα_ge (Real.rpow_nonneg (inv_pos.mpr hc_pos).le _)
      (div_nonneg (Real.arctan_nonneg.mpr hc_pos.le) Real.two_pi_pos.le)
    linarith
  · intro η hη q hq c hc
    have hη_pos : 0 < η := by linarith
    refine eventually_radialRisk_thetaL_lt_thetaS hq hη_pos ?_
    rw [limitingRadialRisk_thetaS_v1 c hη_pos, limitingRadialRisk_thetaL_v1 hc.1 hη_pos]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hη_pos)
    have hcoef : 0 < 1 / 4 - Real.arctan c⁻¹ / (2 * Real.pi) := by
      have h2 : Real.arctan c⁻¹ / (2 * Real.pi) < 1 / 4 := by
        rw [div_lt_div_iff₀ Real.two_pi_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [Real.arctan_lt_pi_div_two c⁻¹]
      linarith
    have hpow : alphaC c ≤ (alphaC c) ^ (η / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_alphaC c) (by linarith : (1 : ℝ) ≤ η / 2)
    have h2 := limitingRisk_thetaL_lt_thetaS_of_lt_one hc.1 hc.2
    rw [limitingRisk_thetaS_v1 c, limitingRisk_thetaL_v1 hc.1] at h2
    nlinarith

/-- Headline formalization of Theorem `\label{thm:radial-beta-eta}`: under any admissible radial
location model, the constrained MLE coincides with the constrained LSE and Euclidean projection on
both `Θ_S` and `Θ_L`, and pointwise risk reversal `R_σ^{(q, η)}(v₁; Θ_L) < R_σ^{(q, η)}(v₁; Θ_S)`
holds for all sufficiently large `σ` whenever `η > 1` and `0 < c < c_η` (and for all `0 < c < 1`
whenever `η ≥ 2`). -/
theorem radial_beta_eta :
    (∀ q : ℝ → ℝ, IsAdmissibleRadialProfile 2 q → ∀ σ : ℝ, 0 < σ → ∀ c : ℝ,
      ∀ Θ ∈ ({thetaS c, thetaL c} : Set (Set (EuclideanSpace ℝ (Fin 2)))),
        ∀ y : EuclideanSpace ℝ (Fin 2), ∀ θ ∈ Θ, θ ≠ Optimization.metricProj Θ y →
          ‖y - Optimization.metricProj Θ y‖ < ‖y - θ‖ ∧
          q (‖y - θ‖ / σ) < q (‖y - Optimization.metricProj Θ y‖ / σ)) ∧
    (∀ η : ℝ, 1 < η → ∃ c_η : ℝ, 0 < c_η ∧
      ∀ q : ℝ → ℝ, IsAdmissibleRadialProfile 2 q → ∀ c ∈ Set.Ioo (0 : ℝ) c_η,
        ∃ σ₁ : ℝ, ∀ σ ≥ σ₁,
          radialRisk q η σ v1 (thetaL c) < radialRisk q η σ v1 (thetaS c)) ∧
    (∀ η : ℝ, 2 ≤ η → ∀ q : ℝ → ℝ, IsAdmissibleRadialProfile 2 q →
      ∀ c ∈ Set.Ioo (0 : ℝ) 1,
        ∃ σ₁ : ℝ, ∀ σ ≥ σ₁,
          radialRisk q η σ v1 (thetaL c) < radialRisk q η σ v1 (thetaS c)) := by
  refine ⟨?_, radial_beta_eta_pointwise_reversal.1, radial_beta_eta_pointwise_reversal.2⟩
  intro q hq σ hσ c Θ hΘ y θ hθ hne
  simp only [mem_insert_iff, mem_singleton_iff] at hΘ
  rcases hΘ with rfl | rfl
  · exact ⟨metricProj_strictMin_norm (nonempty_thetaS c) (isClosed_thetaS c) (convex_thetaS c)
        y θ hθ hne,
      radialMLE_eq_metricProj hq hσ (nonempty_thetaS c) (isClosed_thetaS c) (convex_thetaS c)
        y θ hθ hne⟩
  · exact ⟨metricProj_strictMin_norm (nonempty_thetaL c) (isClosed_thetaL c) (convex_thetaL c)
        y θ hθ hne,
      radialMLE_eq_metricProj hq hσ (nonempty_thetaL c) (isClosed_thetaL c) (convex_thetaL c)
        y θ hθ hne⟩

/-! ### 7. Worst-case risk reversal for all `η > 1` (Theorem `thm:radial-worst-case-all-eta`) -/

private def wcVMinus : EuclideanSpace ℝ (Fin 2) := fin2OfProd (-1, 0)
private def wcVPlus : EuclideanSpace ℝ (Fin 2) := fin2OfProd (1, 0)
private def wcVTop (h : ℝ) : EuclideanSpace ℝ (Fin 2) := fin2OfProd (0, h)

private def wcSegVerts : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => wcVMinus
  | 1 => wcVPlus

private lemma injective_wcSegVerts : Function.Injective wcSegVerts := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [wcSegVerts, wcVMinus, wcVPlus] at hij ⊢ <;>
    exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij) (by norm_num)

private def wcTriVerts (h : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => wcVMinus
  | 1 => wcVPlus
  | 2 => wcVTop h

private lemma injective_wcTriVerts (h : ℝ) : Function.Injective (wcTriVerts h) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp only [wcTriVerts, wcVMinus, wcVPlus, wcVTop] at hij ⊢ <;>
    exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij) (by norm_num)

private lemma convexOn_norm_sub_rpow {η : ℝ} (hη : 1 ≤ η) (a : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ‖a - θ‖ ^ η) := by
  refine ⟨convex_univ, fun u _ w _ s t hs ht hst ↦ ?_⟩
  have htri : ‖a - (s • u + t • w)‖ ≤ s * ‖a - u‖ + t * ‖a - w‖ := by
    rw [show a - (s • u + t • w) = s • (a - u) + t • (a - w) by
      calc a - (s • u + t • w) = (s + t) • a - (s • u + t • w) := by rw [hst, one_smul]
        _ = s • (a - u) + t • (a - w) := by rw [add_smul, smul_sub, smul_sub]; abel]
    simpa only [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] using
      norm_add_le (s • (a - u)) (t • (a - w))
  calc ‖a - (s • u + t • w)‖ ^ η ≤ (s * ‖a - u‖ + t * ‖a - w‖) ^ η :=
        Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)
    _ ≤ s * ‖a - u‖ ^ η + t * ‖a - w‖ ^ η := by
        simpa only [smul_eq_mul] using
          (convexOn_rpow hη).2 (norm_nonneg (a - u)) (norm_nonneg (a - w)) hs ht hst

private lemma wcSeg_normalCone_prob :
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range wcSegVerts)) (wcSegVerts 0)} = 1 / 2 ∧
    μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range wcSegVerts)) (wcSegVerts 1)} = 1 / 2 := by
  have hcone : ∀ (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)),
      (∀ u : EuclideanSpace ℝ (Fin 2), u ∈ Optimization.normalCone
          (convexHull ℝ (Set.range wcSegVerts)) (wcSegVerts i) ↔ 0 ≤ ⟪w, u⟫) →
      w ≠ 0 → (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
          Optimization.normalCone (convexHull ℝ (Set.range wcSegVerts)) (wcSegVerts i)} =
        1 / 2 := fun i w heq hw ↦ by
    rw [show {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
        Optimization.normalCone (convexHull ℝ (Set.range wcSegVerts)) (wcSegVerts i)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 ≤ ⟪w, (u : EuclideanSpace ℝ (Fin 2))⟫}
      from by ext u; exact heq u]
    exact uniformSphereMeasure_halfSpace_eq_half (by decide) hw
  refine ⟨hcone 0 (-EuclideanSpace.single 0 1) (fun u ↦ ?_) (by simp),
    hcone 1 (EuclideanSpace.single 0 1) (fun u ↦ ?_) (by simp)⟩ <;>
  · rw [mem_normalCone_polytope_vertex_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
      IsEmpty.forall_iff]
    simp [wcSegVerts, wcVMinus, wcVPlus, PiLp.inner_apply, Fin.sum_univ_two]

private def reflectY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := fin2OfProd (z 0, -z 1)
  invFun z := fin2OfProd (z 0, -z 1)
  map_add' x y := by
    ext i; fin_cases i <;> simp [fin2OfProd_def]
    ring
  map_smul' c x := by ext i; fin_cases i <;> simp [fin2OfProd_def]
  left_inv z := by ext i; fin_cases i <;> simp [fin2OfProd_def]
  right_inv z := by ext i; fin_cases i <;> simp [fin2OfProd_def]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [fin2OfProd_def]

private lemma wcTri_normalCone_probs {h : ℝ} (hh : 0 < h) :
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    let p_h := 1 / 4 + Real.arctan h⁻¹ / (2 * Real.pi)
    let p_0 := Real.arctan h / Real.pi
    μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range (wcTriVerts h))) (wcTriVerts h 0)} = p_h ∧
    μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range (wcTriVerts h))) (wcTriVerts h 1)} = p_h ∧
    μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (u : EuclideanSpace ℝ (Fin 2)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range (wcTriVerts h))) (wcTriVerts h 2)} =
        p_0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let C := convexHull ℝ (Set.range (wcTriVerts h))
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | 0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 ∧
      0 ≤ h⁻¹ * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1}
  have hA_meas : MeasurableSet A :=
    ((isClosed_le continuous_const
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).inter
      (isClosed_le continuous_const ((continuous_const.mul ((PiLp.continuous_apply 2
        (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).add ((PiLp.continuous_apply 2
        (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)))).measurableSet
  have hscale : ∀ a b : ℝ, 0 ≤ h⁻¹ * a + b ↔ 0 ≤ a + h * b := fun a b ↦ ⟨fun h1 ↦ by
    have hm := mul_le_mul_of_nonneg_left h1 hh.le
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hm; exact hm,
      fun h1 ↦ by
    have hm := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hh).le
    rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hm; exact hm⟩
  have hprob_of_equiv : ∀ (f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (i : Fin 3), (∀ u : EuclideanSpace ℝ (Fin 2),
        u ∈ Optimization.normalCone C (wcTriVerts h i) ↔
          0 ≤ (f u) 0 ∧ 0 ≤ (f u) 0 + h * (f u) 1) →
      μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (wcTriVerts h i)} =
        1 / 4 + Real.arctan h⁻¹ / (2 * Real.pi) := fun f i heq ↦ by
    have hpre : (Subtype.map f (fun x hx ↦ by simpa using hx) ⁻¹' A) =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (wcTriVerts h i)} := by
      ext u; simp only [mem_preimage, mem_ofPred_eq, A, Subtype.map, hscale, heq u]
    have hmap : μ (Subtype.map f (fun x hx ↦ by simpa using hx) ⁻¹' A) = μ A := by
      rw [← Measure.map_apply (f.continuous.measurable.subtype_map _) hA_meas,
        f.map_uniformSphereMeasure]
    rw [Measure.real, ← hpre, hmap]; exact uniformSphere_fin2_real_nonneg_fst_and_linear_nonneg h⁻¹
  have hinner : ∀ (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      ⟪fin2OfProd (a, b), u⟫ = a * u 0 + b * u 1 := fun a b u ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hfa : ∀ P : Fin 3 → Prop, (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩
  have hp1 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (wcTriVerts h 1)} =
      1 / 4 + Real.arctan h⁻¹ / (2 * Real.pi) := by
    refine hprob_of_equiv reflectY 1 fun u ↦ ?_
    have hr0 : (reflectY u) 0 = u 0 := by simp [reflectY, fin2OfProd_apply_zero]
    have hr1 : (reflectY u) 1 = -u 1 := by simp [reflectY, fin2OfProd_apply_one]
    rw [mem_normalCone_polytope_vertex_iff, hr0, hr1, hfa]
    simp only [wcTriVerts, wcVMinus, wcVPlus, wcVTop, hinner]
    exact ⟨fun H ↦ ⟨by linarith [H.1], by linarith [H.2.2]⟩,
      fun H ↦ ⟨by linarith [H.1], le_rfl, by linarith [H.2]⟩⟩
  have hp0 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone C (wcTriVerts h 0)} =
      1 / 4 + Real.arctan h⁻¹ / (2 * Real.pi) := by
    refine hprob_of_equiv (LinearIsometryEquiv.neg ℝ) 0 fun u ↦ ?_
    have hn0 : (LinearIsometryEquiv.neg ℝ u) 0 = -u 0 := rfl
    have hn1 : (LinearIsometryEquiv.neg ℝ u) 1 = -u 1 := rfl
    rw [mem_normalCone_polytope_vertex_iff, hn0, hn1, hfa]
    simp only [wcTriVerts, wcVMinus, wcVPlus, wcVTop, hinner]
    exact ⟨fun H ↦ ⟨by linarith [H.2.1], by linarith [H.2.2]⟩,
      fun H ↦ ⟨le_rfl, by linarith [H.1], by linarith [H.2]⟩⟩
  have hsum := polytope_sum_normalCone_prob_eq_one (by decide) (by decide) (injective_wcTriVerts h)
  rw [Fin.sum_univ_three] at hsum
  have h1 : 1 - 2 * (1 / 4 + Real.arctan h⁻¹ / (2 * Real.pi)) = Real.arctan h / Real.pi := by
    rw [Real.arctan_inv_of_pos hh]; field_simp [Real.pi_pos.ne']; ring
  exact ⟨hp0, hp1, by linarith [hp0, hp1, hsum, h1]⟩

/-- Theorem `\label{thm:radial-worst-case-all-eta}`: under the radial location model
`Y = θ⋆ + σ W_q` with any admissible radial profile `q` on `ℝ²` and any radial exponent `η > 1`,
there exist nonempty compact convex sets `Θ_S ⊂ Θ_L ⊆ ℝ²` and `σ₁ : ℝ` such that strict worst-case
risk reversal holds for all `σ ≥ σ₁`. -/
theorem radial_worst_case_reversal_all_eta {q : ℝ → ℝ} (hq : IsAdmissibleRadialProfile 2 q)
    {η : ℝ} (hη : 1 < η) :
    ∃ Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin 2)),
      Θ_S.Nonempty ∧ IsCompact Θ_S ∧ Convex ℝ Θ_S ∧
      Θ_L.Nonempty ∧ IsCompact Θ_L ∧ Convex ℝ Θ_L ∧
      Θ_S ⊂ Θ_L ∧
      ∃ σ₁ : ℝ, ∀ σ ≥ σ₁,
        sSup ((fun θ ↦ radialRisk q η σ θ Θ_L) '' Θ_L) <
          sSup ((fun θ ↦ radialRisk q η σ θ Θ_S) '' Θ_S) := by
  have hd : (0 : ℕ) < 2 := by decide
  have hη_pos : 0 < η := by linarith
  have h2pow_gt_one : (1 : ℝ) < (2 : ℝ) ^ (2 * (η - 1) / η) :=
    Real.one_lt_rpow one_lt_two (by positivity)
  let h : ℝ := Real.sqrt (((2 : ℝ) ^ (2 * (η - 1) / η) - 1) / 2)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have hh_sq : h ^ 2 = ((2 : ℝ) ^ (2 * (η - 1) / η) - 1) / 2 := Real.sq_sqrt (by linarith)
  have hrh_lt : (1 + h ^ 2) ^ (η / 2) < (2 : ℝ) ^ (η - 1) := by
    have h2 := Real.rpow_lt_rpow (by positivity)
      (by linarith : 1 + h ^ 2 < (2 : ℝ) ^ (2 * (η - 1) / η)) (by positivity : 0 < η / 2)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2
    rwa [show 2 * (η - 1) / η * (η / 2) = η - 1 by field_simp [hη_pos.ne']] at h2
  let Θ_S : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range wcSegVerts)
  let Θ_L : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range (wcTriVerts h))
  have hSne : Θ_S.Nonempty := ⟨wcVMinus, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  have hScmp : IsCompact Θ_S := (Set.finite_range wcSegVerts).isCompact_convexHull (𝕜 := ℝ)
  have hSconv : Convex ℝ Θ_S := convex_convexHull ℝ _
  have hLne : Θ_L.Nonempty := ⟨wcVMinus, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  have hLcmp : IsCompact Θ_L := (Set.finite_range (wcTriVerts h)).isCompact_convexHull (𝕜 := ℝ)
  have hLconv : Convex ℝ Θ_L := convex_convexHull ℝ _
  have hsub : Θ_S ⊆ Θ_L := convexHull_mono (by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  have hssub : Θ_S ⊂ Θ_L := ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
    have htop : wcVTop h ∈ Θ_S := by rw [heq]; exact subset_convexHull ℝ _ ⟨2, rfl⟩
    have hzero : Θ_S ⊆ {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} := convexHull_min
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [wcSegVerts, wcVMinus, wcVPlus])
      (fun x hx y hy a b _ _ _ ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rw [hx, hy]; ring)
    have h1 := hzero htop
    simp only [mem_ofPred_eq, wcVTop, fin2OfProd_apply_one] at h1; exact hh_pos.ne' h1⟩
  have hnorm_pm : ‖wcVPlus - wcVMinus‖ = 2 := by
    have hsq : ‖wcVPlus - wcVMinus‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [wcVPlus, wcVMinus]; norm_num
    nlinarith [norm_nonneg (wcVPlus - wcVMinus)]
  have hS_formula : ∀ θ : EuclideanSpace ℝ (Fin 2), limitingRadialRisk η θ Θ_S =
      η⁻¹ * ((1 / 2) * ‖wcVMinus - θ‖ ^ η + (1 / 2) * ‖wcVPlus - θ‖ ^ η) := fun θ ↦ by
    rw [polytope_limitingRadialRisk_eq_sum hd (by decide : 0 < 2) injective_wcSegVerts hη_pos θ,
      Fin.sum_univ_two, wcSeg_normalCone_prob.1, wcSeg_normalCone_prob.2]; rfl
  have hhalf_pow : (1 / 2 : ℝ) * (2 : ℝ) ^ η = (2 : ℝ) ^ (η - 1) := by
    rw [show (2 : ℝ) ^ η = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (η - 1) by
      rw [← Real.rpow_add two_pos]; ring_nf, Real.rpow_one]; ring
  have hS_sSup : η⁻¹ * (2 : ℝ) ^ (η - 1) ≤ sSup ((fun θ ↦ limitingRadialRisk η θ Θ_S) '' Θ_S) := by
    have hS_at_minus : limitingRadialRisk η wcVMinus Θ_S = η⁻¹ * (2 : ℝ) ^ (η - 1) := by
      rw [hS_formula, sub_self, norm_zero, Real.zero_rpow hη_pos.ne', mul_zero, zero_add,
        hnorm_pm, hhalf_pow]
    rw [← hS_at_minus]
    exact le_csSup ⟨η⁻¹ * Metric.diam Θ_S ^ η, by
      rintro _ ⟨θ, hθ, rfl⟩; exact limitingRadialRisk_le_diam_rpow hd hη_pos hScmp hSconv hθ⟩
      ⟨wcVMinus, subset_convexHull ℝ _ ⟨0, rfl⟩, rfl⟩
  set p_h : ℝ := 1 / 4 + Real.arctan h⁻¹ / (2 * Real.pi)
  set p_0 : ℝ := Real.arctan h / Real.pi
  have hprobs := wcTri_normalCone_probs hh_pos
  have hp0_pos : 0 < p_0 := div_pos (Real.arctan_pos.mpr hh_pos) Real.pi_pos
  have hp_h_pos : 0 < p_h := add_pos (by norm_num)
    (div_pos (Real.arctan_pos.mpr (inv_pos.mpr hh_pos)) Real.two_pi_pos)
  have h2ph : 2 * p_h = 1 - p_0 := by
    dsimp [p_h, p_0]; rw [Real.arctan_inv_of_pos hh_pos]; field_simp [Real.pi_pos.ne']; ring
  have hL_formula : ∀ θ : EuclideanSpace ℝ (Fin 2), limitingRadialRisk η θ Θ_L =
      η⁻¹ * (p_h * ‖wcVMinus - θ‖ ^ η + p_h * ‖wcVPlus - θ‖ ^ η +
        p_0 * ‖wcVTop h - θ‖ ^ η) := fun θ ↦ by
    rw [polytope_limitingRadialRisk_eq_sum hd (by decide : 0 < 3) (injective_wcTriVerts h)
      hη_pos θ, Fin.sum_univ_three, hprobs.1, hprobs.2.1, hprobs.2.2]; rfl
  have hL_conv : ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      limitingRadialRisk η θ Θ_L) := by
    rw [show (fun θ ↦ limitingRadialRisk η θ Θ_L) = fun θ ↦ η⁻¹ • ((p_h • (fun θ ↦
        ‖wcVMinus - θ‖ ^ η) θ + p_h • (fun θ ↦ ‖wcVPlus - θ‖ ^ η) θ) +
        p_0 • (fun θ ↦ ‖wcVTop h - θ‖ ^ η) θ) from
      funext fun θ ↦ by rw [hL_formula]; simp only [smul_eq_mul]]
    exact (((convexOn_norm_sub_rpow hη.le wcVMinus).smul hp_h_pos.le).add
      ((convexOn_norm_sub_rpow hη.le wcVPlus).smul hp_h_pos.le)).add
      ((convexOn_norm_sub_rpow hη.le (wcVTop h)).smul hp0_pos.le) |>.smul
      (inv_nonneg.mpr hη_pos.le)
  have hnorm_top : ∀ s : ℝ, s ^ 2 = 1 →
      ‖wcVTop h - fin2OfProd (s, 0)‖ ^ η = (1 + h ^ 2) ^ (η / 2) := fun s hs ↦ by
    have hsq : ‖wcVTop h - fin2OfProd (s, 0)‖ ^ 2 = 1 + h ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [wcVTop, PiLp.sub_apply, fin2OfProd_apply_zero, fin2OfProd_apply_one,
        zero_sub, sub_zero, norm_neg, Real.norm_eq_abs, sq_abs]; linarith
    rw [show ‖wcVTop h - fin2OfProd (s, 0)‖ = (1 + h ^ 2) ^ ((1 : ℝ) / 2) by
      rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)],
      ← Real.rpow_mul (by positivity)]; ring_nf
  have hnorm_tm : ‖wcVTop h - wcVMinus‖ ^ η = (1 + h ^ 2) ^ (η / 2) := hnorm_top (-1) (by norm_num)
  have hnorm_tp : ‖wcVTop h - wcVPlus‖ ^ η = (1 + h ^ 2) ^ (η / 2) := hnorm_top 1 (by norm_num)
  have hph_2pow : p_h * (2 : ℝ) ^ η = (1 - p_0) * (2 : ℝ) ^ (η - 1) := by
    calc p_h * (2 : ℝ) ^ η = (2 * p_h) * ((1 / 2) * (2 : ℝ) ^ η) := by ring
      _ = (1 - p_0) * (2 : ℝ) ^ (η - 1) := by rw [h2ph, hhalf_pow]
  have hval_minus : limitingRadialRisk η wcVMinus Θ_L < η⁻¹ * (2 : ℝ) ^ (η - 1) := by
    rw [hL_formula, sub_self, norm_zero, Real.zero_rpow hη_pos.ne', mul_zero, zero_add,
      hnorm_pm, hnorm_tm, hph_2pow]
    exact mul_lt_mul_of_pos_left (by nlinarith) (inv_pos.mpr hη_pos)
  have hval_plus : limitingRadialRisk η wcVPlus Θ_L < η⁻¹ * (2 : ℝ) ^ (η - 1) := by
    rw [hL_formula, sub_self, norm_zero, Real.zero_rpow hη_pos.ne', mul_zero, add_zero,
      norm_sub_rev wcVMinus wcVPlus, hnorm_pm, hnorm_tp, hph_2pow]
    exact mul_lt_mul_of_pos_left (by nlinarith) (inv_pos.mpr hη_pos)
  have hval_top : limitingRadialRisk η (wcVTop h) Θ_L < η⁻¹ * (2 : ℝ) ^ (η - 1) := by
    rw [hL_formula, sub_self, norm_zero, Real.zero_rpow hη_pos.ne', mul_zero, add_zero,
      norm_sub_rev wcVMinus (wcVTop h), norm_sub_rev wcVPlus (wcVTop h), hnorm_tm, hnorm_tp,
      show p_h * (1 + h ^ 2) ^ (η / 2) + p_h * (1 + h ^ 2) ^ (η / 2) =
        (1 - p_0) * (1 + h ^ 2) ^ (η / 2) by rw [← two_mul, ← mul_assoc, h2ph]]
    exact mul_lt_mul_of_pos_left
      (by nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 1 + h ^ 2) (η / 2)])
      (inv_pos.mpr hη_pos)
  let M : ℝ := max (limitingRadialRisk η wcVMinus Θ_L)
    (max (limitingRadialRisk η wcVPlus Θ_L) (limitingRadialRisk η (wcVTop h) Θ_L))
  have hM_lt : M < η⁻¹ * (2 : ℝ) ^ (η - 1) := max_lt hval_minus (max_lt hval_plus hval_top)
  have hL_sSup_le : sSup ((fun θ ↦ limitingRadialRisk η θ Θ_L) '' Θ_L) ≤ M := by
    refine csSup_le (hLne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩
    exact (convexHull_min (by rintro _ ⟨i, rfl⟩; fin_cases i <;>
      exact ⟨trivial, by simp [M, wcTriVerts, le_max_iff]⟩) (hL_conv.convex_le M) hθ).2
  have hsep : sSup ((fun θ ↦ limitingRadialRisk η θ Θ_L) '' Θ_L) <
      sSup ((fun θ ↦ limitingRadialRisk η θ Θ_S) '' Θ_S) :=
    lt_of_le_of_lt hL_sSup_le (lt_of_lt_of_le hM_lt hS_sSup)
  have htend := (tendsto_sSup_radialRisk_atTop hd hq hη hSne hScmp hSconv).sub
    (tendsto_sSup_radialRisk_atTop hd hq hη hLne hLcmp hLconv)
  obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (sub_pos.mpr hsep)))
  exact ⟨Θ_S, Θ_L, hSne, hScmp, hSconv, hLne, hLcmp, hLconv, hssub,
    ⟨σ₁, fun σ hσ ↦ sub_pos.mp (hσ₁ σ hσ)⟩⟩

end Papers.arxiv_2601_16041
