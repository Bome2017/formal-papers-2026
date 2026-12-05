module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.RadialCutoffJacobian

import PaperLib.Analysis.Quasiregular.SphericalMorrey
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Almost-Everywhere Nonnegativity of the Weak Jacobian Determinant

This module establishes the non-asymptotic spherical Morrey cofactor step estimate and proves that
any weakly orientation-preserving mapping
$f \in W^{1,p}_{\mathrm{loc}}(\Omega; E) \cap L^\infty_{\mathrm{loc}}(\Omega; E)$
($p > n - 1$) satisfies $\det Df(x) \ge 0$ almost everywhere on $\Omega$, forming the first main
step of Proposition 1.4 (`\label{positive part}`, lines 295–338) of Stanislav Hencl and
Yi Ru-Ya Zhang, *Bounded Continuous weak quasiregular mappings that fail to be quasiregular*
(`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`).

## Main declarations

* `Papers.«arxiv-2605.01535».exists_good_sphere_step`,
  `Papers.«arxiv-2605.01535».ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 322–330 (`\label{positive part}`, Proposition 1.4):
    $(\mathcal{J}_f)^{ac} = \det Df\,\mathcal{L}^n$
    and $\det Df \ge 0$ a.e.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace MeasureTheory NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section DistributionalRegularityAndQuasiregularity

/-- Smooth `p`-Morrey oscillation inequality on every sphere `sphere x₀ r ⊆ E` with constant
`C_M`. -/
def SphericalMorreyOnSpheres (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (C_M p : ℝ) : Prop :=
  ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (u : E → E), ContDiff ℝ 1 u →
    ∀ x ∈ sphere x₀ r, ∀ y ∈ sphere x₀ r, ‖u x - u y‖ ≤
      C_M * r ^ (1 - ((finrank ℝ E : ℝ) - 1) / p) *
        (∫ z in sphere x₀ r, ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem setIntegral_radialCutoff_half_bounds (h1 : 1 ≤ finrank ℝ E) (x₀ : E)
    {R : ℝ} (hR : 0 < R) :
    (volume.real (ball (0 : E) 1) / (2 : ℝ) ^ finrank ℝ E) * R ^ finrank ℝ E ≤
        ∫ z : E, radialCutoff x₀ (R / 2) R z ∧
      ∫ z : E, radialCutoff x₀ (R / 2) R z ≤
        volume.real (ball (0 : E) 1) * R ^ finrank ℝ E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  let η : E → ℝ := radialCutoff x₀ (R / 2) R
  have hη_int : Integrable η :=
    (radialCutoff_contDiff x₀ (half_pos hR)
      (half_lt_self hR)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialCutoff x₀ (half_lt_self hR))
  have hcb_int : Integrable ((closedBall x₀ (R / 2)).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hb_int : Integrable ((ball x₀ R).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hcb_val : ∫ z : E, (closedBall x₀ (R / 2)).indicator (fun _ ↦ (1 : ℝ)) z =
      (volume.real (ball (0 : E) 1) / (2 : ℝ) ^ finrank ℝ E) * R ^ finrank ℝ E := by
    rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, Measure.addHaar_closedBall volume x₀ (half_pos hR).le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (half_pos hR).le _), div_pow,
      ← measureReal_def]
    ring
  have hb_val : ∫ z : E, (ball x₀ R).indicator (fun _ ↦ (1 : ℝ)) z =
      volume.real (ball (0 : E) 1) * R ^ finrank ℝ E := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.addHaar_ball volume x₀ hR.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _), ← measureReal_def]
    ring
  refine ⟨hcb_val.symm.trans_le (integral_mono hcb_int hη_int fun z ↦ ?_),
    (integral_mono hη_int hb_int fun z ↦ ?_).trans_eq hb_val⟩
  · by_cases hz : z ∈ closedBall x₀ (R / 2)
    · rw [indicator_of_mem hz]
      exact (radialCutoff_eq_one_of_mem_closedBall (half_lt_self hR) hz).ge
    · rw [indicator_of_notMem hz]
      exact radialCutoff_nonneg x₀ (R / 2) R z
  · by_cases hz : z ∈ ball x₀ R
    · rw [indicator_of_mem hz]
      exact radialCutoff_le_one x₀ (R / 2) R z
    · rw [indicator_of_notMem hz]
      exact (radialCutoff_eq_zero_of_notMem_ball (half_lt_self hR) hz).le

theorem exists_good_smoothTransition_interval :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ t ∈ Icc a b, (1 / 2 : ℝ) ≤ deriv Real.smoothTransition t := by
  have hst_cd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope Real.smoothTransition
    (deriv Real.smoothTransition) zero_lt_one hst_cd.continuous.continuousOn
    (fun x _ ↦ (hst_cd.differentiable one_ne_zero x).hasDerivAt)
  rw [Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.zero_of_nonpos le_rfl]
    at hslope
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    hst_cd.continuous_deriv le_rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1
    ((isOpen_Ioo.preimage continuous_id).inter
      (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hd_cont)) t₀
    ⟨ht₀, by simp only [mem_ofPred_eq, hslope]; norm_num⟩
  refine ⟨t₀ - δ / 2, t₀ + δ / 2, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · exact (hδ_ball (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)).1.1
  · linarith
  · exact (hδ_ball (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)).1.2
  · exact (hδ_ball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.le

/-- Explicit error constant bounding the spherical cofactor deviation in the good-sphere step. -/
def sphereStepErrConst (n : ℕ) (volUnit C_M p normL0 normAdjL0 : ℝ) : ℝ :=
  let C_0 : ℝ := (2 : ℝ) ^ (p + 1) * volUnit
  let K_osc := C_M * C_0 ^ (1 / p) + normL0
  let K_adj := (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) *
    (((n : ℝ) * volUnit) ^ (1 - ((n - 1 : ℕ) : ℝ) / p) * C_0 ^ (((n - 1 : ℕ) : ℝ) / p) +
      (2 * normL0) ^ (n - 2) * ((n : ℝ) * volUnit) ^ (1 - (1 : ℝ) / p) * C_0 ^ ((1 : ℝ) / p))
  normAdjL0 * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) + K_adj * K_osc

private lemma sphereStepErrConst_eq (n : ℕ) (volUnit C_M p normL0 normAdjL0 : ℝ) :
    sphereStepErrConst n volUnit C_M p normL0 normAdjL0 =
      let C_0 : ℝ := (2 : ℝ) ^ (p + 1) * volUnit
      normAdjL0 * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) +
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) *
          (((n : ℝ) * volUnit) ^ (1 - ((n - 1 : ℕ) : ℝ) / p) * C_0 ^ (((n - 1 : ℕ) : ℝ) / p) +
            (2 * normL0) ^ (n - 2) * ((n : ℝ) * volUnit) ^ (1 - (1 : ℝ) / p) *
              C_0 ^ ((1 : ℝ) / p))) *
          (C_M * C_0 ^ (1 / p) + normL0) := rfl

attribute [local irreducible] sphereStepErrConst

private lemma sphere_step_bound_of_tendsto_sphere (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (x₀ : E) (L₀ : E →L[ℝ] E) {C_M : ℝ} (hCM_pos : 0 < C_M)
    (hmorrey : ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (u : E → E), ContDiff ℝ 1 u →
      ∀ x ∈ sphere x₀ r, ∀ y ∈ sphere x₀ r, ‖u x - u y‖ ≤
        C_M * r ^ (1 - ((finrank ℝ E : ℝ) - 1) / p) *
          (∫ z in sphere x₀ r, ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p))
    {R ε ρ : ℝ} (hR_pos : 0 < R) (hρ_pos : 0 < ρ) (hρ_lt : ρ < R)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    {v' : ℕ → E → E} (hv'_cd : ∀ j, ContDiff ℝ 2 (v' j))
    (hDf_s : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y - L₀‖ ^ p) (sphere x₀ ρ) μHE[finrank ℝ E - 1])
    (hdv_s : ∀ j, IntegrableOn (fun y ↦ ‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ ^ p)
      (sphere x₀ ρ) μHE[finrank ℝ E - 1])
    (hr_lim_adj : Tendsto (fun j ↦ ∫ y in sphere x₀ ρ,
        ⟪(fderiv ℝ (v' j) y).adjugate (v' j y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[finrank ℝ E - 1])
      atTop (𝓝 (∫ y in sphere x₀ ρ,
        ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[finrank ℝ E - 1])))
    (hr_lim_dv : Tendsto (fun j ↦ ∫ y in sphere x₀ ρ,
        ‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ ^ p ∂μHE[finrank ℝ E - 1]) atTop (𝓝 0))
    (hSf_ρ : ∫ z in sphere x₀ ρ, ‖weakFDeriv Ω f z - L₀‖ ^ p ∂μHE[finrank ℝ E - 1] ≤
      volume.real (ball (0 : E) 1) * R ^ (finrank ℝ E - 1) * ε ^ p) :
    |(1 / (finrank ℝ E : ℝ)) *
        ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[finrank ℝ E - 1] -
      L₀.det * volume.real (ball x₀ ρ)| ≤
      (sphereStepErrConst (finrank ℝ E) (volume.real (ball (0 : E) 1)) C_M p
        ‖L₀‖ ‖L₀.adjugate‖ / (finrank ℝ E : ℝ)) *
        R ^ finrank ℝ E * (ε + ε ^ (finrank ℝ E - 1)) := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
    linarith only [this]
  let volUnit := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < volUnit :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  let C_0 : ℝ := (2 : ℝ) ^ (p + 1) * volUnit
  have hC0_pos : 0 < C_0 := by positivity
  let thresh : ℝ := volUnit * R ^ (n - 1) * ε ^ p
  have hthresh_pos : 0 < thresh := by positivity
  have hev_j : ∀ᶠ j in atTop,
      ∫ y in sphere x₀ ρ, ‖fderiv ℝ (v' j) y - L₀‖ ^ p ∂μHE[n - 1] ≤
        C_0 * R ^ (n - 1) * ε ^ p := by
    filter_upwards [hr_lim_dv.eventually (gt_mem_nhds hthresh_pos)] with j hj
    have hcont_j := continuous_integrableOn_sphere x₀ hρ_pos
      ((((hv'_cd j).continuous_fderiv (by norm_num)).sub
        (continuous_const (y := L₀))).norm.rpow_const fun _ ↦ Or.inr hp_pos.le)
    calc ∫ y in sphere x₀ ρ, ‖fderiv ℝ (v' j) y - L₀‖ ^ p ∂μHE[n - 1]
        ≤ ∫ y in sphere x₀ ρ, (2 : ℝ) ^ p *
            (‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ ^ p + ‖weakFDeriv Ω f y - L₀‖ ^ p)
            ∂μHE[n - 1] :=
          setIntegral_mono_on hcont_j (((hdv_s j).add hDf_s).const_mul _)
            isClosed_sphere.measurableSet fun y _ ↦ by
              have htri : ‖fderiv ℝ (v' j) y - L₀‖ ≤
                  ‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ + ‖weakFDeriv Ω f y - L₀‖ := by
                simpa [sub_add_sub_cancel] using
                  norm_add_le (fderiv ℝ (v' j) y - weakFDeriv Ω f y) (weakFDeriv Ω f y - L₀)
              exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
                (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      _ = (2 : ℝ) ^ p * ((∫ y in sphere x₀ ρ, ‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ ^ p
            ∂μHE[n - 1]) + ∫ z in sphere x₀ ρ, ‖weakFDeriv Ω f z - L₀‖ ^ p ∂μHE[n - 1]) := by
          rw [integral_const_mul, integral_add (hdv_s j) hDf_s]
      _ ≤ (2 : ℝ) ^ p * (thresh + thresh) :=
          mul_le_mul_of_nonneg_left (add_le_add hj.le hSf_ρ) (by positivity)
      _ = C_0 * R ^ (n - 1) * ε ^ p := by
          dsimp [C_0, thresh]; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have hstep_lim : |∫ y in sphere x₀ ρ,
      ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1] -
      L₀.det * ((n : ℝ) * volume.real (ball x₀ ρ))| ≤
      sphereStepErrConst n volUnit C_M p ‖L₀‖ ‖L₀.adjugate‖ * R ^ n * (ε + ε ^ (n - 1)) := by
    refine le_of_tendsto (hr_lim_adj.sub_const _).abs ?_
    filter_upwards [hev_j] with j hj
    have hSu_j : (∫ y in sphere x₀ ρ, ‖fderiv ℝ (v' j) y - L₀‖ ^ p ∂μHE[n - 1]) ^ (1 / p) ≤
        C_0 ^ (1 / p) * R ^ (((n - 1 : ℕ) : ℝ) / p) * ε :=
      (Real.rpow_le_rpow (setIntegral_nonneg isClosed_sphere.measurableSet
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hj (by positivity)).trans_eq (by
        rw [Real.mul_rpow (x := C_0 * R ^ (n - 1)) (y := ε ^ p)
            (mul_nonneg hC0_pos.le (pow_nonneg hR_pos.le _)) (Real.rpow_nonneg hε_pos.le _),
          Real.mul_rpow (x := C_0) (y := R ^ (n - 1)) hC0_pos.le (pow_nonneg hR_pos.le _),
          ← Real.rpow_natCast R, ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hε_pos.le,
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]; ring_nf)
    have hsb := sphere_step_bound_of_contDiff hdim hp x₀ hρ_pos hρ_lt hC0_pos hε_pos.le hε_le1
      hmorrey hCM_pos L₀ (hv'_cd j) hSu_j
    dsimp only at hsb
    rwa [← sphereStepErrConst_eq] at hsb
  have h0 := mul_le_mul_of_nonneg_left hstep_lim (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)), ← abs_mul, mul_sub,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))] at h0
  have heq1 : (1 / (n : ℝ)) * (L₀.det * ((n : ℝ) * volume.real (ball x₀ ρ))) =
      L₀.det * volume.real (ball x₀ ρ) := by field_simp [hn_pos.ne']
  have heq2 : (1 / (n : ℝ)) *
      (sphereStepErrConst n volUnit C_M p ‖L₀‖ ‖L₀.adjugate‖ * R ^ n * (ε + ε ^ (n - 1))) =
      (sphereStepErrConst n volUnit C_M p ‖L₀‖ ‖L₀.adjugate‖ / (n : ℝ)) *
        R ^ n * (ε + ε ^ (n - 1)) := by ring
  rwa [heq1, heq2] at h0

private lemma measureReal_setOf_lt_le_of_setIntegral_le {J : Set ℝ} (hJ_meas : MeasurableSet J)
    (hJ_fin : volume J ≠ ⊤) {S : ℝ → ℝ} (hS_int : IntegrableOn S J) (hS_nn : ∀ ρ, 0 ≤ S ρ)
    {thresh M : ℝ} (hthresh_pos : 0 < thresh) (hS_le : ∫ ρ in J, S ρ ≤ thresh * M) :
    volume.real {ρ ∈ J | thresh < S ρ} ≤ M := by
  have hS_aem := hS_int.aemeasurable
  let S' : ℝ → ℝ := hS_aem.mk S
  let B : Set ℝ := {ρ ∈ J | thresh < S' ρ}
  have hB_meas : MeasurableSet B :=
    hJ_meas.inter (measurableSet_lt measurable_const hS_aem.measurable_mk)
  have hB_ae : {ρ ∈ J | thresh < S ρ} =ᵐ[volume] B := by
    have h1' : ∀ᵐ ρ ∂volume.restrict J, S ρ = S' ρ := hS_aem.ae_eq_mk
    rw [ae_restrict_iff' hJ_meas] at h1'
    filter_upwards [h1'] with ρ hρ
    change ρ ∈ J ∧ thresh < S ρ ↔ ρ ∈ J ∧ thresh < S' ρ
    exact ⟨fun h ↦ ⟨h.1, hρ h.1 ▸ h.2⟩, fun h ↦ ⟨h.1, (hρ h.1).symm ▸ h.2⟩⟩
  have h1' : thresh * volume.real B ≤ thresh * M := by
    calc thresh * volume.real B
        = ∫ _ in B, thresh := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ρ in B, S' ρ :=
          setIntegral_mono_on
            (integrableOn_const
              (hs := ((measure_mono (fun _ (h : _ ∈ B) ↦ h.1)).trans_lt hJ_fin.lt_top).ne))
            ((hS_int.congr hS_aem.ae_eq_mk).mono_measure
              (Measure.restrict_mono (fun _ (h : _ ∈ B) ↦ h.1) le_rfl))
            hB_meas fun _ hρ ↦ hρ.2.le
      _ = ∫ ρ in B, S ρ := by
          refine setIntegral_congr_ae hB_meas ?_
          have haeJ : ∀ᵐ ρ ∂volume, ρ ∈ J → S ρ = S' ρ :=
            (ae_restrict_iff' hJ_meas).1 hS_aem.ae_eq_mk
          exact haeJ.mono fun _ h hB ↦ (h hB.1).symm
      _ ≤ ∫ ρ in J, S ρ :=
          setIntegral_mono_set hS_int (ae_of_all _ hS_nn) (Eventually.of_forall fun _ h ↦ h.1)
      _ ≤ thresh * M := hS_le
  rw [measureReal_def, measure_congr hB_ae, ← measureReal_def]
  exact le_of_mul_le_mul_left h1' hthresh_pos

private lemma exists_measurable_subset_of_ae {S : Set ℝ} (hS_meas : MeasurableSet S)
    {P : ℝ → Prop} (hP : ∀ᵐ ρ ∂volume.restrict S, P ρ) :
    ∃ G : Set ℝ, G ⊆ S ∧ MeasurableSet G ∧ volume.real S ≤ volume.real G ∧ ∀ ρ ∈ G, P ρ := by
  let N_null : Set ℝ := toMeasurable (volume.restrict S) {ρ | ¬P ρ}
  let G : Set ℝ := S \ N_null
  have hG_meas : MeasurableSet G :=
    (hS_meas.diff (measurableSet_toMeasurable _ _)).congr
      (by ext ρ; simp only [G, Set.mem_sdiff]; tauto)
  have hN_zero : volume (N_null ∩ S) = 0 := by
    have h1' : volume.restrict S N_null = 0 := by
      rw [measure_toMeasurable, ae_iff.1 hP]
    rwa [Measure.restrict_apply (measurableSet_toMeasurable _ _)] at h1'
  have hG_eq : volume G = volume S := by
    have hunion : S = G ∪ (N_null ∩ S) := by
      ext ρ; simp only [G, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    refine le_antisymm (measure_mono sdiff_subset) ?_
    calc volume S = volume (G ∪ (N_null ∩ S)) := by rw [← hunion]
      _ ≤ volume G + volume (N_null ∩ S) := measure_union_le G (N_null ∩ S)
      _ = volume G := by rw [hN_zero, add_zero]
  refine ⟨G, sdiff_subset, hG_meas, ?_, fun ρ hρ ↦ ?_⟩
  · rw [measureReal_def, measureReal_def, hG_eq]
  · by_contra hnot
    exact hρ.2 (subset_toMeasurable _ _ hnot)

/-- Good-radius spherical boundary cofactor positivity and linearization error predicate at radius
`ρ` around `x₀`. -/
def GoodSphereStepAt (Ω : Opens E) (f : E → E) (x₀ : E) (L₀ : E →L[ℝ] E)
    (C_M p R ε ρ : ℝ) : Prop :=
  0 ≤ (1 / (finrank ℝ E : ℝ)) *
    ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
      ∂μHE[finrank ℝ E - 1] ∧
  |(1 / (finrank ℝ E : ℝ)) *
      ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1] -
    L₀.det * volume.real (ball x₀ ρ)| ≤
    (sphereStepErrConst (finrank ℝ E) (volume.real (ball (0 : E) 1)) C_M p
      ‖L₀‖ ‖L₀.adjugate‖ / (finrank ℝ E : ℝ)) *
      R ^ finrank ℝ E * (ε + ε ^ (finrank ℝ E - 1))

omit [FiniteDimensional ℝ E] in
/-- Construct `SphericalMorreyOnSpheres` from a universal spherical Morrey bound. -/
theorem sphericalMorreyOnSpheres_of_forall {C_M p : ℝ}
    (h : ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (u : E → E), ContDiff ℝ 1 u →
      ∀ x ∈ sphere x₀ r, ∀ y ∈ sphere x₀ r, ‖u x - u y‖ ≤
        C_M * r ^ (1 - ((finrank ℝ E : ℝ) - 1) / p) *
          (∫ z in sphere x₀ r, ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p)) :
    SphericalMorreyOnSpheres E C_M p := h

theorem GoodSphereStepAt.abs_sub_le {Ω : Opens E} {f : E → E} {x₀ : E} {L₀ : E →L[ℝ] E}
    {C_M p R ε ρ : ℝ} (h : GoodSphereStepAt Ω f x₀ L₀ C_M p R ε ρ) :
    |(1 / (finrank ℝ E : ℝ)) *
        ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[finrank ℝ E - 1] -
      L₀.det * volume.real (ball x₀ ρ)| ≤
      (sphereStepErrConst (finrank ℝ E) (volume.real (ball (0 : E) 1)) C_M p
        ‖L₀‖ ‖L₀.adjugate‖ / (finrank ℝ E : ℝ)) *
        R ^ finrank ℝ E * (ε + ε ^ (finrank ℝ E - 1)) := h.2

private lemma exists_good_sphere_step_ae (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f)
    {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) (L₀ : E →L[ℝ] E) {C_M : ℝ} (hCM_pos : 0 < C_M)
    (hmorrey : SphericalMorreyOnSpheres E C_M p)
    {R ε : ℝ} (hR_pos : 0 < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E))
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    {J : Set ℝ} (hJ_sub : J ⊆ Ioo (R / 2) R) (S_f : ℝ → ℝ)
    (hSf_ae : ∀ᵐ ρ ∂volume.restrict J,
      S_f ρ = ∫ z in sphere x₀ ρ, ‖weakFDeriv Ω f z - L₀‖ ^ p ∂μHE[finrank ℝ E - 1])
    (hJB_meas : MeasurableSet
      (J \ {ρ ∈ J | volume.real (ball (0 : E) 1) * R ^ (finrank ℝ E - 1) * ε ^ p < S_f ρ})) :
    ∀ᵐ ρ ∂volume.restrict
      (J \ {ρ ∈ J | volume.real (ball (0 : E) 1) * R ^ (finrank ℝ E - 1) * ε ^ p < S_f ρ}),
      GoodSphereStepAt Ω f x₀ L₀ C_M p R ε ρ := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
    linarith only [this]
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  have hDf_Lp := (memW1pLoc_memLp_weakFDeriv_on_compact hf hballΩ
    (isCompact_closedBall x₀ R)).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hDf_L0_int : IntegrableOn (fun x ↦ ‖weakFDeriv Ω f x - L₀‖ ^ p) (ball x₀ R) :=
    (integrableOn_diff_rpow_ball hp_pos hDf_Lp continuous_const).congr_fun
      (fun _ _ ↦ by rw [norm_sub_rev]) measurableSet_ball
  obtain ⟨C', v', hC', hfC', hv'_cd, hv'C, _, _, _, hv'_s_ae, hDv'_s_ae⟩ :=
    exists_smooth_seq_radialCutoff_half hdim hp hf hf_bdd hR_pos hballΩ
  have hae_sph' := ae_sphere_tendsto_adjugate_apply hdim hp hf hR_pos hballΩ hC' hfC'
    hv'_cd hv'C hv'_s_ae hDv'_s_ae
  have hDf_sph_ae := TauCeti.ae_integrableOn_sphere x₀
    (hDf_L0_int.integrable_indicator measurableSet_ball)
  have hdv_sph_ae : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), ∀ j : ℕ,
      IntegrableOn ((ball x₀ R).indicator
        (fun y ↦ ‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ ^ p)) (sphere x₀ ρ) μHE[n - 1] := by
    rw [ae_all_iff (ι := ℕ)]
    intro j
    exact TauCeti.ae_integrableOn_sphere x₀
      ((integrableOn_diff_rpow_ball hp_pos hDf_Lp
        ((hv'_cd j).continuous_fderiv (by norm_num))).integrable_indicator measurableSet_ball)
  have hsub_wop : volume.restrict (Ioo (R / 2) R) ≤
      volume.restrict {r : ℝ | 0 < r ∧ closedBall x₀ r ⊆ (Ω : Set E)} :=
    Measure.restrict_mono (show Ioo (R / 2) R ⊆ {r : ℝ | 0 < r ∧ closedBall x₀ r ⊆ (Ω : Set E)} from
      fun r hr ↦ ⟨(half_pos hR_pos).trans hr.1,
        (closedBall_subset_closedBall hr.2.le).trans hballΩ⟩) le_rfl
  have hres_sub : volume.restrict (Ioo (R / 2) R) ≤ volume.restrict (Ioo (0 : ℝ) R) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left (half_pos hR_pos).le) le_rfl
  have hres_ioi : volume.restrict (Ioo (R / 2) R) ≤ volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_mono (fun _ (hx : _ ∈ Ioo (R / 2) R) ↦ (half_pos hR_pos).trans hx.1) le_rfl
  have hres_JB_J : volume.restrict
      (J \ {ρ ∈ J | volume.real (ball (0 : E) 1) * R ^ (finrank ℝ E - 1) * ε ^ p < S_f ρ}) ≤
      volume.restrict J :=
    Measure.restrict_mono sdiff_subset le_rfl
  have hres_JB : volume.restrict
      (J \ {ρ ∈ J | volume.real (ball (0 : E) 1) * R ^ (finrank ℝ E - 1) * ε ^ p < S_f ρ}) ≤
      volume.restrict (Ioo (R / 2) R) :=
    Measure.restrict_mono (sdiff_subset.trans hJ_sub) le_rfl
  filter_upwards [ae_restrict_mem hJB_meas,
    ae_mono hres_JB_J hSf_ae,
    ae_mono hres_JB (ae_restrict_mem measurableSet_Ioo),
    ae_mono hres_JB (ae_mono hsub_wop (hwop x₀ hx₀)),
    ae_mono hres_JB hae_sph',
    ae_mono hres_JB (ae_mono hres_sub hDv'_s_ae),
    ae_mono hres_JB (ae_mono hres_ioi hDf_sph_ae),
    ae_mono hres_JB (ae_mono hres_ioi hdv_sph_ae)]
    with ρ hρ_JB hρ_Sf hρ ⟨d, hd_deg, hd_nn⟩ hr_lim_adj hr_lim_dv hDf_ind hdv_ind
  have hρ_pos : 0 < ρ := (half_pos hR_pos).trans hρ.1
  have hsph_sub : sphere x₀ ρ ⊆ ball x₀ R := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, mem_sphere_iff_norm.1 hy]; exact hρ.2
  have hDf_s : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y - L₀‖ ^ p) (sphere x₀ ρ) μHE[n - 1] :=
    hDf_ind.congr_fun (fun _ hy ↦ indicator_of_mem (hsph_sub hy) _) isClosed_sphere.measurableSet
  have hdv_s : ∀ j, IntegrableOn (fun y ↦ ‖fderiv ℝ (v' j) y - weakFDeriv Ω f y‖ ^ p)
      (sphere x₀ ρ) μHE[n - 1] := fun j ↦
    (hdv_ind j).congr_fun (fun _ hy ↦ indicator_of_mem (hsph_sub hy) _)
      isClosed_sphere.measurableSet
  have hSf_ρ : ∫ z in sphere x₀ ρ, ‖weakFDeriv Ω f z - L₀‖ ^ p ∂μHE[n - 1] ≤
      volume.real (ball (0 : E) 1) * R ^ (n - 1) * ε ^ p := by
    have hnot_lt := not_lt.1 fun hlt ↦ hρ_JB.2 ⟨hρ_JB.1, hlt⟩
    rwa [hρ_Sf] at hnot_lt
  have hIsph_nn : 0 ≤ (1 / (finrank ℝ E : ℝ)) *
      ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1] := by
    have htr_id : ∀ y : E, LinearMap.trace ℝ E (fderiv ℝ id y : E →ₗ[ℝ] E) = (finrank ℝ E : ℝ) :=
      fun _ ↦ by simp [fderiv_id, LinearMap.trace_id]
    have h1' := hd_deg.2 id contDiff_id
    simp_rw [htr_id] at h1'
    have h2' : ∫ y : E, d y * (finrank ℝ E : ℝ) =
        ∫ z in sphere x₀ ρ, ⟪(weakFDeriv Ω f z).adjugate (f z), ρ⁻¹ • (z - x₀)⟫_ℝ
          ∂μHE[finrank ℝ E - 1] := h1'
    rw [← h2']
    exact mul_nonneg (by positivity)
      (integral_nonneg_of_ae (hd_nn.mono fun y hy ↦ mul_nonneg hy hn_pos.le))
  dsimp only [n] at hDf_s hdv_s hSf_ρ
  exact ⟨hIsph_nn, sphere_step_bound_of_tendsto_sphere hdim hp x₀ L₀ hCM_pos hmorrey
    hR_pos hρ_pos hρ.2 hε_pos hε_le1 hv'_cd hDf_s hdv_s hr_lim_adj hr_lim_dv hSf_ρ⟩

theorem exists_good_sphere_step (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f)
    {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) (L₀ : E →L[ℝ] E) {C_M : ℝ} (hCM_pos : 0 < C_M)
    (hmorrey : SphericalMorreyOnSpheres E C_M p)
    {R c_m ε : ℝ} (hR_pos : 0 < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E))
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (havg_R : ⨍ x in ball x₀ R, ‖weakFDeriv Ω f x - L₀‖ ^ p ≤ c_m * ε ^ p)
    {J : Set ℝ} (hJ_sub : J ⊆ Ioo (R / 2) R) (hJ_meas : MeasurableSet J)
    (hJ_vol : volume.real J = 2 * c_m * R) :
    ∃ G : Set ℝ, G ⊆ J ∧ MeasurableSet G ∧ c_m * R ≤ volume.real G ∧
      ∀ ρ ∈ G, GoodSphereStepAt Ω f x₀ L₀ C_M p R ε ρ := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
    linarith only [this]
  let volUnit := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < volUnit :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  have hDf_Lp := (memW1pLoc_memLp_weakFDeriv_on_compact hf hballΩ
    (isCompact_closedBall x₀ R)).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hDf_L0_int : IntegrableOn (fun x ↦ ‖weakFDeriv Ω f x - L₀‖ ^ p) (ball x₀ R) :=
    (integrableOn_diff_rpow_ball hp_pos hDf_Lp continuous_const).congr_fun
      (fun _ _ ↦ by rw [norm_sub_rev]) measurableSet_ball
  have hvol_ball_R : volume.real (ball x₀ R) = volUnit * R ^ n := by
    have h1' := congrArg ENNReal.toReal (Measure.addHaar_ball volume x₀ hR_pos.le)
    simpa [volUnit, measureReal_def, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _), mul_comm]
      using h1'
  have hint_ball_R : ∫ x in ball x₀ R, ‖weakFDeriv Ω f x - L₀‖ ^ p ≤
      c_m * volUnit * R ^ n * ε ^ p := by
    have h1' := mul_le_mul_of_nonneg_left havg_R (ENNReal.toReal_nonneg (a := volume (ball x₀ R)))
    rw [setAverage_eq, smul_eq_mul, ← measureReal_def, ← mul_assoc, hvol_ball_R,
      mul_inv_cancel₀ (mul_pos hω_pos (pow_pos hR_pos n)).ne', one_mul] at h1'
    linarith only [h1']
  let S_f : ℝ → ℝ := fun ρ ↦ ∫ z in sphere x₀ ρ, ‖weakFDeriv Ω f z - L₀‖ ^ p ∂μHE[n - 1]
  have hSf_int0 : IntegrableOn S_f J :=
    (integrableOn_Ioo_setIntegral_sphere_of_ball x₀ hDf_L0_int).mono_set
      (hJ_sub.trans (Ioo_subset_Ioo_left (half_pos hR_pos).le))
  have hSf_int_le0 : ∫ ρ in J, S_f ρ ≤ c_m * volUnit * R ^ n * ε ^ p := by
    calc ∫ ρ in J, S_f ρ
        ≤ ∫ ρ in Ioo (0 : ℝ) R, S_f ρ :=
          setIntegral_mono_set (integrableOn_Ioo_setIntegral_sphere_of_ball x₀ hDf_L0_int)
            (ae_of_all _ fun _ ↦ setIntegral_nonneg isClosed_sphere.measurableSet
              fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            (Eventually.of_forall (hJ_sub.trans (Ioo_subset_Ioo_left (half_pos hR_pos).le)))
      _ = ∫ x in ball x₀ R, ‖weakFDeriv Ω f x - L₀‖ ^ p :=
          (TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R hDf_L0_int).symm
      _ ≤ c_m * volUnit * R ^ n * ε ^ p := hint_ball_R
  have hSf_nn0 : ∀ ρ, 0 ≤ S_f ρ :=
    fun _ ↦ setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p
  let thresh : ℝ := volUnit * R ^ (n - 1) * ε ^ p
  have hthresh_pos : 0 < thresh := by positivity
  have hSf_thresh : ∫ ρ in J, S_f ρ ≤ thresh * (c_m * R) := by
    have hpow_n : R ^ n = R * R ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    refine hSf_int_le0.trans_eq ?_
    dsimp [thresh]; rw [hpow_n]; ring
  let B_bad : Set ℝ := {ρ ∈ J | thresh < S_f ρ}
  have hB_le : volume.real B_bad ≤ c_m * R := measureReal_setOf_lt_le_of_setIntegral_le hJ_meas
    ((measure_mono hJ_sub).trans_lt measure_Ioo_lt_top).ne hSf_int0 hSf_nn0 hthresh_pos hSf_thresh
  let S_f' : ℝ → ℝ := hSf_int0.aemeasurable.mk S_f
  let B_bad' : Set ℝ := {ρ ∈ J | thresh < S_f' ρ}
  have hB'_meas : MeasurableSet B_bad' :=
    hJ_meas.inter (measurableSet_lt measurable_const hSf_int0.aemeasurable.measurable_mk)
  have hB'_ae : B_bad =ᵐ[volume] B_bad' := by
    have h1' : ∀ᵐ ρ ∂volume, ρ ∈ J → S_f ρ = S_f' ρ :=
      (ae_restrict_iff' hJ_meas).1 hSf_int0.aemeasurable.ae_eq_mk
    filter_upwards [h1'] with ρ hρ
    change ρ ∈ J ∧ thresh < S_f ρ ↔ ρ ∈ J ∧ thresh < S_f' ρ
    exact ⟨fun h ↦ ⟨h.1, hρ h.1 ▸ h.2⟩, fun h ↦ ⟨h.1, (hρ h.1).symm ▸ h.2⟩⟩
  have hP'_ae : ∀ᵐ ρ ∂volume.restrict (J \ B_bad'),
      GoodSphereStepAt Ω f x₀ L₀ C_M p R ε ρ :=
    exists_good_sphere_step_ae hdim hp hf hf_bdd hwop hx₀ L₀ hCM_pos hmorrey
      hR_pos hballΩ hε_pos hε_le1 hJ_sub S_f'
      (hSf_int0.aemeasurable.ae_eq_mk.symm.mono fun ρ hρ ↦ by dsimp [S_f, n] at hρ; exact hρ)
      (hJ_meas.diff hB'_meas)
  have hJ_lt : volume J < ⊤ := (measure_mono hJ_sub).trans_lt measure_Ioo_lt_top
  obtain ⟨G, hG_sub, hG_meas, hG_vol_ge, hG_P⟩ :=
    exists_measurable_subset_of_ae (hJ_meas.diff hB'_meas) hP'_ae
  have hJB'_vol : c_m * R ≤ volume.real (J \ B_bad') := by
    have hunion : J = B_bad' ∪ (J \ B_bad') :=
      (union_sdiff_cancel (fun _ (h : _ ∈ B_bad') ↦ h.1)).symm
    have hle := measure_union_le (μ := volume) B_bad' (J \ B_bad')
    rw [← hunion] at hle
    have hB'_fin : volume B_bad' ≠ ⊤ :=
      ((measure_mono fun _ (h : _ ∈ B_bad') ↦ h.1).trans_lt hJ_lt).ne
    have hJB'_fin : volume (J \ B_bad') ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hJ_lt).ne
    have hreal_le := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB'_fin, hJB'_fin⟩) hle
    rw [ENNReal.toReal_add hB'_fin hJB'_fin,
      ← measureReal_def, ← measureReal_def, ← measureReal_def, hJ_vol] at hreal_le
    have hB'_eq : volume.real B_bad' = volume.real B_bad := by
      rw [measureReal_def, measure_congr (μ := volume) hB'_ae.symm, ← measureReal_def]
    linarith only [hreal_le, hJ_vol, hB_le, hB'_eq]
  exact ⟨G, hG_sub.trans sdiff_subset, hG_meas, hJB'_vol.trans hG_vol_ge, hG_P⟩

/-- **Almost-everywhere nonnegativity of the weak Jacobian determinant** (`arXiv:2605.01535`,
Proposition 1.4): if `2 ≤ finrank ℝ E`, `finrank ℝ E - 1 < p`, and
`f ∈ W^{1, p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` weakly preserves orientation on balls
(`IsWeaklyOrientationPreservingOnBalls`), then `(weakFDeriv Ω f x).det ≥ 0` for almost every
`x ∈ Ω`. -/
theorem ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp1 : 1 ≤ p := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hdim]
  let volUnit := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < volUnit :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨C_M, hCM_pos, hmorrey⟩ := Metric.spherical_morrey_oscillation_of_contDiff (F := E) hdim hp
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_tendsto_setAverage_rpow_sub hp1 fun K hKΩ hK ↦
      memW1pLoc_memLp_weakFDeriv_on_compact hf hKΩ hK]
    with x₀ hx₀ havg
  let L₀ := weakFDeriv Ω f x₀
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let C_err := sphereStepErrConst n volUnit C_M p ‖L₀‖ ‖L₀.adjugate‖
  let C_tot : ℝ := (2 : ℝ) ^ n * (|C_err| + 1) / ((n : ℝ) * volUnit)
  have hCtot_pos : 0 < C_tot := by positivity
  let ε : ℝ := min 1 (η / (2 * C_tot + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨R₀, hR₀_pos, hball₀⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 havg _ (by positivity : (0 : ℝ) < (1 / 4) * ε ^ p)
  let R : ℝ := min (R₀ / 2) (δ₁ / 2)
  have hR_pos : 0 < R := lt_min (half_pos hR₀_pos) (half_pos hδ₁_pos)
  have hballΩ : closedBall x₀ R ⊆ (Ω : Set E) := fun z hz ↦ hball₀ (by
    rw [mem_ball]
    exact (mem_closedBall.1 hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR₀_pos)))
  have havg_R : ⨍ x in ball x₀ R, ‖weakFDeriv Ω f x - L₀‖ ^ p ≤ (1 / 4) * ε ^ p := by
    have hdist : dist R 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hR_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hnn : 0 ≤ ⨍ x in ball x₀ R, ‖weakFDeriv Ω f x - L₀‖ ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hle := (hδ₁_spec hR_pos hdist).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hle
    exact hle
  have hvol_ioo : volume.real (Ioo (R / 2) R) = 2 * (1 / 4) * R := by
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)]; ring
  obtain ⟨G, hG_sub, _, hG_vol, hG_spec⟩ := exists_good_sphere_step hdim hp hf hf_bdd hwop hx₀
    L₀ hCM_pos hmorrey hR_pos hballΩ hε_pos hε_le1 havg_R
    Subset.rfl measurableSet_Ioo hvol_ioo
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp, measureReal_empty] at hG_vol
    linarith [show (0 : ℝ) < (1 / 4) * R by positivity]
  obtain ⟨ρ, hρG⟩ := hG_ne
  obtain ⟨hIsph_nn, habs_step⟩ := hG_spec ρ hρG
  have hρ_pos : 0 < ρ := (half_pos hR_pos).trans (hG_sub hρG).1
  have hvol_r_lb : (volUnit / (2 : ℝ) ^ n) * R ^ n ≤ volume.real (ball x₀ ρ) := by
    have h1' := congrArg ENNReal.toReal (Measure.addHaar_ball volume x₀ hρ_pos.le)
    rw [← measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le _), mul_comm] at h1'
    rw [h1', show (volUnit / (2 : ℝ) ^ n) * R ^ n = volUnit * (R / 2) ^ n by rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hR_pos).le (hG_sub hρG).1.le _)
      ENNReal.toReal_nonneg
  have hvol_r_pos : 0 < volume.real (ball x₀ ρ) := lt_of_lt_of_le (by positivity) hvol_r_lb
  have hdiv : 0 ≤ L₀.det + C_tot * (ε + ε ^ (n - 1)) := by
    have hub : 0 ≤ L₀.det * volume.real (ball x₀ ρ) +
        (C_err / (n : ℝ)) * R ^ n * (ε + ε ^ (n - 1)) := by
      have h2 := (abs_le.1 habs_step).2
      linarith
    have h0 := div_nonneg hub hvol_r_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hvol_r_pos.ne', mul_div_right_comm] at h0
    have hfrac : (C_err / (n : ℝ)) * R ^ n / volume.real (ball x₀ ρ) ≤ C_tot := by
      calc (C_err / (n : ℝ)) * R ^ n / volume.real (ball x₀ ρ)
          ≤ (|C_err| / (n : ℝ)) * R ^ n / ((volUnit / (2 : ℝ) ^ n) * R ^ n) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hn_pos.le)
                (by positivity))
              (by positivity) hvol_r_lb
        _ = (2 : ℝ) ^ n * |C_err| / ((n : ℝ) * volUnit) := by
            field_simp [hR_pos.ne', hn_pos.ne', hω_pos.ne']
        _ ≤ C_tot := by dsimp [C_tot]; gcongr; linarith
    nlinarith [show 0 ≤ ε + ε ^ (n - 1) by positivity]
  have heps_sum : ε + ε ^ (n - 1) ≤ 2 * ε := by
    have : ε ^ (n - 1) ≤ ε := by
      conv_rhs => rw [← pow_one ε]
      exact pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ n - 1)
    linarith
  have hctot_η : C_tot * (ε + ε ^ (n - 1)) ≤ η := by
    calc C_tot * (ε + ε ^ (n - 1)) ≤ C_tot * (2 * ε) :=
          mul_le_mul_of_nonneg_left heps_sum hCtot_pos.le
      _ ≤ C_tot * (2 * (η / (2 * C_tot + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
            hCtot_pos.le
      _ = η * (2 * C_tot / (2 * C_tot + 1)) := by ring
      _ ≤ η := mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))
  linarith

end DistributionalRegularityAndQuasiregularity

end Papers.arxiv_2605_01535
