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

public import Papers.arxiv_2605_01535.DistributionalDeterminantSign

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
# Critical Sobolev Regularity and Quasiregularity from Weak Orientation Preservation

This module completes Proposition 1.4 (`\label{positive part}`, lines 295–338) of Stanislav Hencl
and Yi Ru-Ya Zhang, *Bounded Continuous weak quasiregular mappings that fail to be quasiregular*
(`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`):

1. **Almost-everywhere nonnegativity of the weak Jacobian determinant**
   (`Papers.«arxiv-2605.01535».ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls`):
   at every $L^p$-Lebesgue point of $Df$ in $\Omega$, spherical Morrey oscillation bounds on
   concentric spheres combined with nonnegative ball distributional degree yield
   $\det Df(x_0) \ge 0$.
2. **Higher integrability into $W^{1,n}_{\mathrm{loc}}(\Omega; E)$**
   (`Papers.«arxiv-2605.01535».memW1pLoc_finrank_of_isWeaklyOrientationPreservingOnBalls`):
   when $\|Df(x)\|^n \le K |\det Df(x)|$ a.e., Vitali ball packings on dyadic level sets of
   $\det Df$ bounded against a smooth cutoff $\chi \in C^1_c(\Omega)$ prove
   $\det Df \in L^1_{\mathrm{loc}}(\Omega)$ and hence $f \in W^{1,n}_{\mathrm{loc}}(\Omega; E)$.
3. **Orientation-preserving and orientation-reversing quasiregularity**
   (`Papers.«arxiv-2605.01535».proposition_positive_part`,
   `Papers.«arxiv-2605.01535».proposition_positive_part_nonpos`).

## Main declarations

* `Papers.«arxiv-2605.01535».ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls`.
* `Papers.«arxiv-2605.01535».memW1pLoc_finrank_of_isWeaklyOrientationPreservingOnBalls`.
* `Papers.«arxiv-2605.01535».proposition_positive_part`.
* `Papers.«arxiv-2605.01535».proposition_positive_part_nonpos`.
* `Papers.«arxiv-2605.01535».proposition_positive_part_nonvacuous`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 295–338 (`\label{positive part}`, Proposition 1.4):
    `ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls`,
    `memW1pLoc_finrank_of_isWeaklyOrientationPreservingOnBalls`,
    `proposition_positive_part`,
    `proposition_positive_part_nonpos`.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace MeasureTheory NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section DistributionalRegularityAndQuasiregularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma liminf_distributionalJacobian_radialCutoff_half_div
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f)
    {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) (hdet_nn : 0 ≤ (weakFDeriv Ω f x₀).det)
    (havg : Tendsto (fun R : ℝ ↦ ⨍ x in ball x₀ R, ‖weakFDeriv Ω f x - weakFDeriv Ω f x₀‖ ^ p)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    {R : ℕ → ℝ} (hR_pos : ∀ k, 0 < R k) (hR_lim : Tendsto R atTop (𝓝 0)) :
    let a := (exists_good_smoothTransition_interval).choose
    let b := (exists_good_smoothTransition_interval).choose_spec.choose
    ENNReal.ofReal ((((b - a) / 4) / (2 : ℝ) ^ finrank ℝ E) * (weakFDeriv Ω f x₀).det) ≤
      Filter.liminf (fun k ↦ ENNReal.ofReal
        ((∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z)⁻¹ *
          distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)))) atTop := by
  intro a b
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨ha_pos, hab, hb_lt1, hderiv_lb⟩ :=
    (exists_good_smoothTransition_interval).choose_spec.choose_spec
  let δ_t : ℝ := b - a
  have hδt_pos : 0 < δ_t := sub_pos.2 hab
  let c_star : ℝ := (δ_t / 4) / (2 : ℝ) ^ n
  have hcstar_pos : 0 < c_star := by positivity
  let volUnit := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < volUnit :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨C_M, hCM_pos, hmorrey⟩ := Metric.spherical_morrey_oscillation_of_contDiff (F := E) hdim hp
  let L₀ := weakFDeriv Ω f x₀
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  let η' : ℝ := (η : ℝ)
  have hη'_pos : 0 < η' := NNReal.coe_pos.2 hη
  let C_err := sphereStepErrConst n volUnit C_M p ‖L₀‖ ‖L₀.adjugate‖
  let C_tot : ℝ := (|C_err| + 1) / ((n : ℝ) * volUnit)
  have hCtot_pos : 0 < C_tot := by positivity
  let ε : ℝ := min 1 (η' / (2 * C_tot + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨R₀, hR₀_pos, hball₀⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 havg _ (by positivity : (0 : ℝ) < (δ_t / 4) * ε ^ p)
  refine tsub_le_iff_right.1 (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hR_lim.eventually (gt_mem_nhds (lt_min hR₀_pos hδ₁_pos))] with k hkR
  refine tsub_le_iff_right.2 ?_
  have hRk_pos : 0 < R k := hR_pos k
  have hballΩ : closedBall x₀ (R k) ⊆ (Ω : Set E) := fun z hz ↦ hball₀ (by
    rw [mem_ball]; exact (mem_closedBall.1 hz).trans_lt (lt_of_lt_of_le hkR (min_le_left _ _)))
  have havg_Rk : ⨍ x in ball x₀ (R k), ‖weakFDeriv Ω f x - L₀‖ ^ p ≤ (δ_t / 4) * ε ^ p := by
    have hdist : dist (R k) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hRk_pos]
      exact lt_of_lt_of_le hkR (min_le_right _ _)
    have hnn : 0 ≤ ⨍ x in ball x₀ (R k), ‖weakFDeriv Ω f x - L₀‖ ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hle := (hδ₁_spec hRk_pos hdist).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hle
    exact hle
  let J_R : Set ℝ := Ioo (R k - (R k / 2) * b) (R k - (R k / 2) * a)
  have hJR_sub : J_R ⊆ Ioo (R k / 2) (R k) := fun ρ hρ ↦ by
    dsimp [J_R] at hρ
    have h1' : (R k / 2) * b < (R k / 2) * 1 := mul_lt_mul_of_pos_left hb_lt1 (half_pos hRk_pos)
    have h2' : 0 < (R k / 2) * a := mul_pos (half_pos hRk_pos) ha_pos
    exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hvol_JR : volume.real J_R = 2 * (δ_t / 4) * R k := by
    dsimp [J_R, δ_t]; rw [Real.volume_real_Ioo, max_eq_left (by nlinarith)]; ring
  obtain ⟨G_R, hGR_sub, hGR_meas, hGR_vol, hGR_spec⟩ := exists_good_sphere_step hdim hp hf hf_bdd
    hwop hx₀ L₀ hCM_pos (sphericalMorreyOnSpheres_of_forall hmorrey) hRk_pos hballΩ
    hε_pos hε_le1 havg_Rk hJR_sub measurableSet_Ioo hvol_JR
  have hd_JR : ∀ ρ ∈ J_R, (R k)⁻¹ ≤ -deriv (radialProfile (R k / 2) (R k)) ρ := fun ρ hρ ↦ by
    dsimp [J_R] at hρ
    rw [deriv_radialProfile_eq, show R k - R k / 2 = R k / 2 by ring,
      show (R k / 2)⁻¹ = 2 * (R k)⁻¹ by field_simp [hRk_pos.ne'], neg_mul, neg_neg]
    have ht_mem : (R k - ρ) / (R k / 2) ∈ Icc a b := by
      rw [mem_Icc, le_div_iff₀ (half_pos hRk_pos), div_le_iff₀ (half_pos hRk_pos)]
      exact ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    nlinarith [hderiv_lb _ ht_mem, inv_nonneg.2 hRk_pos.le]
  let I_sph : ℝ → ℝ := fun ρ ↦ (1 / (n : ℝ)) *
    ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1]
  have hsub_wop : volume.restrict (Ioo (R k / 2) (R k)) ≤
      volume.restrict {r : ℝ | 0 < r ∧ closedBall x₀ r ⊆ (Ω : Set E)} :=
    Measure.restrict_mono
      (show Ioo (R k / 2) (R k) ⊆ {r : ℝ | 0 < r ∧ closedBall x₀ r ⊆ (Ω : Set E)} from
      fun r hr ↦ ⟨(half_pos hRk_pos).trans hr.1,
        (closedBall_subset_closedBall hr.2.le).trans hballΩ⟩) le_rfl
  have hIsph_nn : ∀ᵐ ρ ∂volume.restrict (Ioo (R k / 2) (R k)), 0 ≤ I_sph ρ := by
    filter_upwards [ae_mono hsub_wop (hwop x₀ hx₀)] with ρ ⟨d, hd_deg, hd_nn⟩
    dsimp [I_sph]
    have htr_id : ∀ y : E, LinearMap.trace ℝ E (fderiv ℝ id y : E →ₗ[ℝ] E) = (finrank ℝ E : ℝ) :=
      fun _ ↦ by simp [fderiv_id, LinearMap.trace_id]
    have h1' := hd_deg.2 id contDiff_id
    simp_rw [htr_id] at h1'
    have h2' : ∫ y : E, d y * (n : ℝ) =
        ∫ z in sphere x₀ ρ, ⟪(weakFDeriv Ω f z).adjugate (f z), ρ⁻¹ • (z - x₀)⟫_ℝ
          ∂μHE[n - 1] := h1'
    rw [← h2']
    exact mul_nonneg (by positivity)
      (integral_nonneg_of_ae (hd_nn.mono fun y hy ↦ mul_nonneg hy hn_pos.le))
  obtain ⟨hIsph_int, hdj_raw⟩ :=
    distributionalJacobian_radialCutoff_half_eq hdim hp hf hf_bdd hRk_pos hballΩ
  have hdj_eq : distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) =
      ∫ ρ in Ioo (R k / 2) (R k), (-deriv (radialProfile (R k / 2) (R k)) ρ) * I_sph ρ := by
    rw [hdj_raw, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by dsimp [I_sph]; ring
  let const_err : ℝ := (C_err / (n : ℝ)) * R k ^ n * (ε + ε ^ (n - 1))
  have hd_cont : Continuous (deriv (radialProfile (R k / 2) (R k))) :=
    (radialProfile_contDiff (R k / 2) (R k)).continuous_deriv (by simp)
  have hGR_ic : G_R ⊆ Icc (R k / 2) (R k) :=
    hGR_sub.trans (hJR_sub.trans Ioo_subset_Icc_self)
  have hd_int_GR : IntegrableOn (fun ρ ↦ -deriv (radialProfile (R k / 2) (R k)) ρ) G_R :=
    hd_cont.neg.continuousOn.integrableOn_Icc.mono_set hGR_ic
  have hv_int_GR : IntegrableOn (fun ρ ↦ (-deriv (radialProfile (R k / 2) (R k)) ρ) *
      (L₀.det * volume.real (ball x₀ ρ))) G_R :=
    ((hd_cont.neg.mul
      ((continuous_const (y := L₀.det)).mul
        ((continuous_const (y := volUnit)).mul
          (continuous_pow n)))).continuousOn.integrableOn_Icc.mono_set
      hGR_ic).congr_fun
      (fun ρ hρ ↦ by
        have hρ_pos : 0 < ρ := (half_pos hRk_pos).trans (hJR_sub (hGR_sub hρ)).1
        have h1'' := congrArg ENNReal.toReal (Measure.addHaar_ball volume x₀ hρ_pos.le)
        rw [← measureReal_def, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le _), mul_comm] at h1''
        simp only [Pi.mul_apply, h1'']; rfl) hGR_meas
  have hsplit : (fun ρ ↦ (-deriv (radialProfile (R k / 2) (R k)) ρ) *
      (L₀.det * volume.real (ball x₀ ρ) - const_err)) =
      (fun ρ ↦ (-deriv (radialProfile (R k / 2) (R k)) ρ) *
        (L₀.det * volume.real (ball x₀ ρ)) -
      (-deriv (radialProfile (R k / 2) (R k)) ρ) * const_err) := by
    ext ρ; ring
  have h1' : ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) * I_sph ρ ≤
      distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) := by
    rw [hdj_eq]
    exact setIntegral_mono_set hIsph_int
      (hIsph_nn.mono fun ρ hρ ↦ mul_nonneg
        (neg_nonneg.2 (deriv_radialProfile_nonpos (half_lt_self hRk_pos) ρ)) hρ)
      (Eventually.of_forall (hGR_sub.trans hJR_sub))
  have h2' : ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) *
      (L₀.det * volume.real (ball x₀ ρ) - const_err) ≤
      ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) * I_sph ρ := by
    rw [hsplit]
    exact setIntegral_mono_on (hv_int_GR.sub (hd_int_GR.mul_const const_err))
      (hIsph_int.mono_set (hGR_sub.trans hJR_sub)) hGR_meas fun ρ hρ ↦ by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left
          (by have h1'' := (abs_le.1 (hGR_spec ρ hρ).abs_sub_le).1; linarith)
          (neg_nonneg.2 (deriv_radialProfile_nonpos (half_lt_self hRk_pos) ρ))
  have h3' : c_star * L₀.det * (volUnit * R k ^ n) - |const_err| ≤
      ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) *
        (L₀.det * volume.real (ball x₀ ρ) - const_err) := by
    rw [hsplit, integral_sub hv_int_GR (hd_int_GR.mul_const const_err), integral_mul_const]
    have hterm_a : c_star * L₀.det * (volUnit * R k ^ n) ≤
        ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) *
          (L₀.det * volume.real (ball x₀ ρ)) := by
      let M_a : ℝ := (R k)⁻¹ * (L₀.det * ((volUnit / (2 : ℝ) ^ n) * R k ^ n))
      calc c_star * L₀.det * (volUnit * R k ^ n)
          = M_a * ((δ_t / 4) * R k) := by
            dsimp [c_star, M_a]
            have : (R k)⁻¹ * (L₀.det * ((volUnit / (2 : ℝ) ^ n) * R k ^ n)) *
                ((δ_t / 4) * R k) =
                ((δ_t / 4) / (2 : ℝ) ^ n) * L₀.det * (volUnit * R k ^ n) *
                  ((R k)⁻¹ * R k) := by ring
            rw [this, inv_mul_cancel₀ hRk_pos.ne', mul_one]
        _ ≤ M_a * volume.real G_R := mul_le_mul_of_nonneg_left hGR_vol (by dsimp [M_a]; positivity)
        _ = ∫ _ in G_R, M_a := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) *
              (L₀.det * volume.real (ball x₀ ρ)) := by
            refine setIntegral_mono_on (integrableOn_const
              (hs := ((measure_mono hGR_ic).trans_lt measure_Icc_lt_top).ne))
              hv_int_GR hGR_meas fun ρ hρ ↦ ?_
            have hρ_pos : 0 < ρ := (half_pos hRk_pos).trans (hJR_sub (hGR_sub hρ)).1
            have hvol_lb : (volUnit / (2 : ℝ) ^ n) * R k ^ n ≤ volume.real (ball x₀ ρ) := by
              have h1'' := congrArg ENNReal.toReal (Measure.addHaar_ball volume x₀ hρ_pos.le)
              rw [← measureReal_def, ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le _), mul_comm] at h1''
              rw [h1'', show (volUnit / (2 : ℝ) ^ n) * R k ^ n = volUnit * (R k / 2) ^ n by
                rw [div_pow]; ring]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (half_pos hRk_pos).le (hJR_sub (hGR_sub hρ)).1.le _)
                ENNReal.toReal_nonneg
            dsimp [M_a]
            exact mul_le_mul (hd_JR ρ (hGR_sub hρ))
              (mul_le_mul_of_nonneg_left hvol_lb hdet_nn) (by positivity)
              (neg_nonneg.2 (deriv_radialProfile_nonpos (half_lt_self hRk_pos) ρ))
    have hterm_b : (∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ)) * const_err ≤
        |const_err| := by
      have hd_le1 : ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ) ≤ 1 := by
        calc ∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ)
            ≤ ∫ ρ in Ioo (R k / 2) (R k), (-deriv (radialProfile (R k / 2) (R k)) ρ) :=
              setIntegral_mono_set
                (hd_cont.neg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                (ae_of_all _ fun ρ ↦
                  neg_nonneg.2 (deriv_radialProfile_nonpos (half_lt_self hRk_pos) ρ))
                (Eventually.of_forall (hGR_sub.trans hJR_sub))
          _ = 1 := setIntegral_neg_deriv_radialProfile_half hRk_pos
      calc (∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ)) * const_err
          ≤ (∫ ρ in G_R, (-deriv (radialProfile (R k / 2) (R k)) ρ)) * |const_err| :=
            mul_le_mul_of_nonneg_left (le_abs_self _)
              (setIntegral_nonneg hGR_meas fun ρ _ ↦
                neg_nonneg.2 (deriv_radialProfile_nonpos (half_lt_self hRk_pos) ρ))
        _ ≤ |const_err| := mul_le_of_le_one_left (abs_nonneg _) hd_le1
    linarith
  obtain ⟨hc_lb, hc_ub⟩ := setIntegral_radialCutoff_half_bounds h1 (0 : E) hRk_pos
  have hc_pos : 0 < ∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z :=
    lt_of_lt_of_le (by positivity) hc_lb
  have hdj_nn : 0 ≤ distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) :=
    distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls hdim hp hf hf_bdd hwop
      ((radialCutoff_contDiff x₀ (half_pos hRk_pos) (half_lt_self hRk_pos)).of_le (by simp))
      (fun z ↦ radialCutoff_nonneg x₀ (R k / 2) (R k) z)
      (hasCompactSupport_radialCutoff x₀ (half_lt_self hRk_pos))
      ((tsupport_radialCutoff_subset x₀ (half_lt_self hRk_pos)).trans hballΩ)
  have hvol_pos : 0 < volUnit * R k ^ n := by positivity
  have hdj_lb : c_star * L₀.det - |const_err| / (volUnit * R k ^ n) ≤
      (∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z)⁻¹ *
        distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) := by
    calc c_star * L₀.det - |const_err| / (volUnit * R k ^ n)
        = (c_star * L₀.det * (volUnit * R k ^ n) - |const_err|) / (volUnit * R k ^ n) := by
          field_simp [hvol_pos.ne']
      _ ≤ distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) / (volUnit * R k ^ n) :=
          div_le_div_of_nonneg_right (h3'.trans (h2'.trans h1')) hvol_pos.le
      _ ≤ distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) /
            (∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z) :=
          div_le_div_of_nonneg_left hdj_nn hc_pos hc_ub
      _ = (∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z)⁻¹ *
            distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) := by rw [div_eq_inv_mul]
  have herr_lt : |const_err| / (volUnit * R k ^ n) ≤ η' := by
    have habs : |const_err| = (|C_err| / (n : ℝ)) * R k ^ n * (ε + ε ^ (n - 1)) := by
      dsimp [const_err]
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hn_pos, abs_of_pos (pow_pos hRk_pos n),
        abs_of_pos (by positivity : 0 < ε + ε ^ (n - 1))]
    rw [habs, show (|C_err| / (n : ℝ)) * R k ^ n * (ε + ε ^ (n - 1)) / (volUnit * R k ^ n) =
        (|C_err| / ((n : ℝ) * volUnit)) * (ε + ε ^ (n - 1)) by
      field_simp [hRk_pos.ne', hn_pos.ne', hω_pos.ne']]
    have heps_sum : ε + ε ^ (n - 1) ≤ 2 * ε := by
      have : ε ^ (n - 1) ≤ ε := by
        conv_rhs => rw [← pow_one ε]
        exact pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ n - 1)
      linarith
    have hct : |C_err| / ((n : ℝ) * volUnit) ≤ C_tot := by dsimp [C_tot]; gcongr; linarith
    calc (|C_err| / ((n : ℝ) * volUnit)) * (ε + ε ^ (n - 1))
        ≤ C_tot * (2 * ε) := mul_le_mul hct heps_sum (by positivity) hCtot_pos.le
      _ ≤ C_tot * (2 * (η' / (2 * C_tot + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
            hCtot_pos.le
      _ = η' * (2 * C_tot / (2 * C_tot + 1)) := by ring
      _ ≤ η' := mul_le_of_le_one_right hη'_pos.le ((div_le_one (by positivity)).2 (by linarith))
  have hfinal : c_star * (weakFDeriv Ω f x₀).det ≤
      (∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z)⁻¹ *
        distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) + η' := by
    dsimp [L₀] at hdj_lb; linarith
  calc ENNReal.ofReal (c_star * (weakFDeriv Ω f x₀).det)
      ≤ ENNReal.ofReal ((∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z)⁻¹ *
          distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k)) + η') :=
        ENNReal.ofReal_le_ofReal hfinal
    _ = ENNReal.ofReal ((∫ z : E, radialCutoff (0 : E) (R k / 2) (R k) z)⁻¹ *
          distributionalJacobian Ω f (radialCutoff x₀ (R k / 2) (R k))) + η := by
        rw [ENNReal.ofReal_add (by positivity) hη'_pos.le, ENNReal.ofReal_coe_nnreal]

/-- **Higher Sobolev integrability into `W^{1, n}_loc(Ω; E)`** (`arXiv:2605.01535`,
Proposition 1.4): if `2 ≤ finrank ℝ E`, `finrank ℝ E - 1 < p`,
`f ∈ W^{1, p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` weakly preserves orientation on balls
(`IsWeaklyOrientationPreservingOnBalls`), and `‖Df(x)‖^n ≤ K |det Df(x)|` a.e. on `Ω` for some
`K ≥ 0`, then `f ∈ W^{1, n}_loc(Ω; E)`. -/
theorem memW1pLoc_finrank_of_isWeaklyOrientationPreservingOnBalls
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f)
    {K : ℝ} (_hK : 0 ≤ K)
    (hdist : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖weakFDeriv Ω f x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f x).det|) :
    MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
    linarith
  have hp1 : 1 ≤ p := by
    have hn2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hn0 : ENNReal.ofReal (n : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hn_pos).ne'
  have hdet_ae := ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls
    hdim hp hf hf_bdd hwop
  rw [TauCeti.memW1pLoc_iff]
  refine ⟨weakFDeriv Ω f, memW1pLoc_hasWeakFDerivOn_weakFDeriv hf, fun K₀ hK₀ hK₀Ω ↦ ⟨?_, ?_⟩⟩
  · have : IsFiniteMeasure (volume.restrict K₀) := ⟨by simp [hK₀.measure_lt_top]⟩
    exact (hf_bdd K₀ hK₀Ω hK₀).mono_exponent le_top
  have hDf_Lp_K₀ := memW1pLoc_memLp_weakFDeriv_on_compact hf hK₀Ω hK₀
  obtain ⟨χ, hχ_cd, hχ_rng, hK₀_int, hχ_cpt, hχ_supp⟩ :=
    hK₀.exists_contDiff_cutoff Ω.isOpen hK₀Ω
  have hS_cpt : IsCompact (tsupport χ) := hχ_cpt.isCompact
  obtain ⟨δ, hδ_pos, hthick⟩ := hS_cpt.exists_thickening_subset_open Ω.isOpen hχ_supp
  let K₁ : Set E := cthickening (δ / 2) (tsupport χ)
  have hK₁_cpt : IsCompact K₁ := hS_cpt.cthickening
  have hK₁_sub : K₁ ⊆ (Ω : Set E) :=
    (cthickening_subset_thickening' hδ_pos (by linarith) _).trans hthick
  have : IsFiniteMeasure (volume.restrict K₁) := ⟨by simp [hK₁_cpt.measure_lt_top]⟩
  have : IsFiniteMeasure (volume.restrict (tsupport χ)) := ⟨by simp [hS_cpt.measure_lt_top]⟩
  have hf_Lp_K₁ := memW1pLoc_memLp_on_compact hf hK₁_sub hK₁_cpt
  have hDf_Lp_K₁ := memW1pLoc_memLp_weakFDeriv_on_compact hf hK₁_sub hK₁_cpt
  have hadj_f_K₁ : IntegrableOn (fun x ↦ (weakFDeriv Ω f x).adjugate (f x)) K₁ := by
    have hq_ge : ((n - 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_sub h1, Nat.cast_one]
      exact ENNReal.ofReal_le_ofReal hp.le
    have hadj_f := (memW1pLoc_adjugate_weakFDeriv_memLpLoc hf hq_ge hK₁_sub hK₁_cpt).2
    have hadj_int : IntegrableOn (fun x ↦ (weakFDeriv Ω f x).adjugate) K₁ :=
      hadj_f.integrable le_rfl
    let C₀ : ℝ := (eLpNormEssSup f (volume.restrict K₁)).toReal
    have hfC₀ : ∀ᵐ x ∂volume.restrict K₁, ‖f x‖ ≤ C₀ :=
      ae_le_eLpNormEssSup.mono fun _ hx ↦ ENNReal.toReal_mono
        (eLpNormEssSup_le_eLpNorm_top.trans_lt (hf_bdd K₁ hK₁_sub hK₁_cpt).eLpNorm_lt_top).ne hx
    refine (hadj_int.norm.const_mul C₀).mono'
      ((ContinuousLinearMap.apply ℝ E
        (E' := E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hf_Lp_K₁.aestronglyMeasurable.prodMk hadj_f.aestronglyMeasurable)) ?_
    filter_upwards [hfC₀] with x hx
    rw [mul_comm C₀]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  let R : ℕ → ℝ := fun k ↦ δ / (2 * ((k : ℝ) + 2))
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by dsimp [R]; positivity
  have hR_le : ∀ k, R k ≤ δ / 4 := fun k ↦ by
    dsimp [R]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    simpa [R] using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
  let φ : ℕ → E → ℝ := fun k ↦ radialCutoff (0 : E) (R k / 2) (R k)
  let c_norm : ℕ → ℝ := fun k ↦ ∫ z : E, φ k z
  have hc_pos : ∀ k, 0 < c_norm k := fun k ↦ by
    obtain ⟨hc_lb, _⟩ := setIntegral_radialCutoff_half_bounds h1 (0 : E) (hR_pos k)
    have hvol_pos : 0 < volume.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
    have : 0 < (volume.real (ball (0 : E) 1) / (2 : ℝ) ^ n) * R k ^ n := by positivity
    linarith
  let ρ_ker : ℕ → E → ℝ := fun k z ↦ (c_norm k)⁻¹ * φ k z
  have hρ_cd : ∀ k, ContDiff ℝ ∞ (ρ_ker k) := fun k ↦
    contDiff_const.mul (radialCutoff_contDiff 0 (half_pos (hR_pos k)) (half_lt_self (hR_pos k)))
  have hρ_nn : ∀ k z, 0 ≤ ρ_ker k z := fun k z ↦
    mul_nonneg (inv_nonneg.2 (hc_pos k).le) (radialCutoff_nonneg 0 (R k / 2) (R k) z)
  have hρ_cpt : ∀ k, HasCompactSupport (ρ_ker k) := fun k ↦
    (hasCompactSupport_radialCutoff (0 : E) (half_lt_self (hR_pos k))).mul_left
  have hρ_int1 : ∀ k, ∫ z : E, ρ_ker k z = 1 := fun k ↦ by
    dsimp [ρ_ker, c_norm]
    rw [integral_const_mul, inv_mul_cancel₀ (hc_pos k).ne']
  have hρ_supp : ∀ k, tsupport (ρ_ker k) ⊆ closedBall (0 : E) (R k) := fun k ↦
    (tsupport_mul_subset_right (f := fun _ ↦ (c_norm k)⁻¹) (g := φ k)).trans
      (tsupport_radialCutoff_subset (0 : E) (half_lt_self (hR_pos k)))
  let ψ : ℕ → E → ℝ := fun k ↦ χ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ_ker k
  have hψ_cd : ∀ k, ContDiff ℝ 1 (ψ k) := fun k ↦
    ((hρ_cpt k).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hχ_cd.continuous.locallyIntegrable ((hρ_cd k).of_le (by simp)))
  have hψ_nn : ∀ k x, 0 ≤ ψ k x := fun k x ↦
    integral_nonneg fun y ↦ mul_nonneg (hχ_rng (mem_range_self y)).1 (hρ_nn k (x - y))
  have hψ_cpt : ∀ k, HasCompactSupport (ψ k) := fun k ↦
    hχ_cpt.convolution (ContinuousLinearMap.mul ℝ ℝ) (hρ_cpt k)
  have hψ_supp : ∀ k, tsupport (ψ k) ⊆ K₁ := fun k ↦ by
    refine (closure_minimal ((support_convolution_subset _).trans
      (add_subset_add subset_closure subset_closure))
      (hS_cpt.add (hρ_cpt k).isCompact).isClosed).trans ?_
    rintro z ⟨y, hy, w, hw, rfl⟩
    have hw_norm : ‖w‖ ≤ δ / 2 := by
      have hw1 : ‖w‖ ≤ R k := by simpa [mem_closedBall] using hρ_supp k hw
      linarith [hR_le k]
    exact mem_cthickening_of_dist_le (y + w) y (δ / 2) (tsupport χ) hy
      (by simpa [dist_eq_norm] using hw_norm)
  have hψ_dj_nn : ∀ k, 0 ≤ distributionalJacobian Ω f (ψ k) := fun k ↦
    distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls hdim hp hf hf_bdd hwop
      (hψ_cd k) (hψ_nn k) (hψ_cpt k) ((hψ_supp k).trans hK₁_sub)
  have hdj_on_K₁ : ∀ (φ₀ : E → ℝ), tsupport φ₀ ⊆ K₁ →
      distributionalJacobian Ω f φ₀ = -(1 / (n : ℝ)) *
        ∫ x in K₁, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient φ₀ x⟫_ℝ := fun φ₀ hsupp ↦ by
    rw [distributionalJacobian_def]; congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator hK₁_cpt.isClosed.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K₁
    · simp [indicator_of_mem hx, indicator_of_mem (hK₁_sub hx)]
    · have hev : φ₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun ht ↦ hx (hsupp ht)
      simp [indicator_of_notMem hx, hev.fderiv_eq, gradient]
  have hrc_supp_K₁ : ∀ (m : ℕ) (y : E), y ∈ tsupport χ →
      tsupport (radialCutoff y (R m / 2) (R m)) ⊆ K₁ := fun m y hy ↦
    (tsupport_radialCutoff_subset y (half_lt_self (hR_pos m))).trans fun x hx ↦
      mem_cthickening_of_dist_le x y (δ / 2) (tsupport χ) hy
        (by
          have h1' : dist x y ≤ R m := by simpa [mem_closedBall] using hx
          linarith [hR_le m])
  have hgrad_rc_cont : ∀ m : ℕ, Continuous fun q : E × E ↦
      gradient (radialCutoff q.2 (R m / 2) (R m)) q.1 := fun m ↦ by
    have hrew : (fun q : E × E ↦ gradient (radialCutoff q.2 (R m / 2) (R m)) q.1) =
        fun q : E × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (φ m) (q.1 - q.2)) := by
      ext q
      have hrc_eq : radialCutoff q.2 (R m / 2) (R m) = fun z ↦ φ m (z - q.2) := by
        ext z; simp [φ, radialCutoff_def]
      have hfd_rc : fderiv ℝ (radialCutoff q.2 (R m / 2) (R m)) q.1 =
          fderiv ℝ (φ m) (q.1 - q.2) := by
        rw [hrc_eq]
        exact ((hasFDerivAt_id q.1).sub_const q.2 |> fun h ↦
          (((radialCutoff_contDiff 0 (half_pos (hR_pos m))
            (half_lt_self (hR_pos m))).differentiable
            (by simp : (∞ : WithTop ℕ∞) ≠ 0) (q.1 - q.2)).hasFDerivAt.comp q.1 h)).fderiv
      rw [gradient, hfd_rc]
    rw [hrew]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((radialCutoff_contDiff 0 (half_pos (hR_pos m))
        (half_lt_self (hR_pos m))).continuous_fderiv (by simp)).comp
        (continuous_fst.sub continuous_snd))
  have hdj_y_cont : ∀ m : ℕ, ContinuousOn
      (fun y : E ↦ distributionalJacobian Ω f (radialCutoff y (R m / 2) (R m))) (tsupport χ) := by
    intro m
    obtain ⟨M_g, hMg⟩ := (hK₁_cpt.prod hS_cpt).exists_bound_of_continuousOn
      (hgrad_rc_cont m).norm.continuousOn
    have hint_cont : ContinuousOn (fun y : E ↦
        ∫ x in K₁, ⟪(weakFDeriv Ω f x).adjugate (f x),
          gradient (radialCutoff y (R m / 2) (R m)) x⟫_ℝ) (tsupport χ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine MeasureTheory.continuous_of_dominated
        (bound := fun x ↦ ‖(weakFDeriv Ω f x).adjugate (f x)‖ * max M_g 0)
        (fun y ↦ continuous_inner.comp_aestronglyMeasurable
          (hadj_f_K₁.aestronglyMeasurable.prodMk
            (((hgrad_rc_cont m).comp
              (continuous_id.prodMk continuous_const)).aestronglyMeasurable)))
        (fun y ↦ ?_) (hadj_f_K₁.norm.mul_const _) (ae_of_all _ fun x ↦
          continuous_inner.comp (continuous_const.prodMk
            ((hgrad_rc_cont m).comp (continuous_const.prodMk
              (continuous_subtype_val : Continuous fun z : tsupport χ ↦ (z : E))))))
      filter_upwards [ae_restrict_mem hK₁_cpt.isClosed.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (show ‖gradient (radialCutoff (y : E) (R m / 2) (R m)) x‖ ≤ M_g by
        simpa only [norm_norm] using hMg (x, (y : E)) ⟨hx, y.2⟩).trans (le_max_left M_g 0)
    exact (continuousOn_const.mul hint_cont).congr fun y hy ↦ hdj_on_K₁ _ (hrc_supp_K₁ m y hy)
  have hfubini : ∀ k, distributionalJacobian Ω f (ψ k) =
      ∫ y in tsupport χ, χ y *
        ((c_norm k)⁻¹ * distributionalJacobian Ω f (radialCutoff y (R k / 2) (R k))) := by
    intro k
    have hfd_ψ : ∀ x : E, fderiv ℝ (ψ k) x =
        ((χ ⋆[ContinuousLinearMap.precompR E (ContinuousLinearMap.mul ℝ ℝ), volume]
          fderiv ℝ (ρ_ker k)) x) := fun x ↦
      (hρ_cpt k).hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        hχ_cd.continuous.locallyIntegrable ((hρ_cd k).of_le (by simp)) x |>.fderiv
    have hinner_ψ : ∀ x : E,
        ⟪(weakFDeriv Ω f x).adjugate (f x), gradient (ψ k) x⟫_ℝ =
          ∫ y in tsupport χ, χ y * ((c_norm k)⁻¹ *
            ⟪(weakFDeriv Ω f x).adjugate (f x),
              gradient (radialCutoff y (R k / 2) (R k)) x⟫_ℝ) := fun x ↦ by
      rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply, hfd_ψ x,
        convolution_def]
      have hsub_eq : ∫ t : E,
          (ContinuousLinearMap.precompR E (ContinuousLinearMap.mul ℝ ℝ)) (χ t)
            (fderiv ℝ (ρ_ker k) (x - t)) =
          ∫ y in tsupport χ,
            (ContinuousLinearMap.precompR E (ContinuousLinearMap.mul ℝ ℝ)) (χ y)
              (fderiv ℝ (ρ_ker k) (x - y)) := by
        rw [← integral_indicator (isClosed_tsupport χ).measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ tsupport χ
        · simp [indicator_of_mem hy]
        · simp [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
      have hint_tsupp : IntegrableOn (fun y : E ↦
          (ContinuousLinearMap.precompR E (ContinuousLinearMap.mul ℝ ℝ)) (χ y)
            (fderiv ℝ (ρ_ker k) (x - y))) (tsupport χ) :=
        (((ContinuousLinearMap.precompR E (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp
          hχ_cd.continuous).clm_apply
          (((hρ_cd k).continuous_fderiv (by simp)).comp
            (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact hS_cpt
      rw [hsub_eq, ContinuousLinearMap.integral_apply hint_tsupp]
      refine setIntegral_congr_fun (isClosed_tsupport χ).measurableSet fun y _ ↦ ?_
      have hrc_eq : radialCutoff y (R k / 2) (R k) = fun z ↦ φ k (z - y) := by
        ext z; simp [φ, radialCutoff_def]
      have hfd_rc : fderiv ℝ (radialCutoff y (R k / 2) (R k)) x = fderiv ℝ (φ k) (x - y) := by
        rw [hrc_eq]
        exact ((hasFDerivAt_id x).sub_const y |> fun h ↦
          (((radialCutoff_contDiff 0 (half_pos (hR_pos k))
            (half_lt_self (hR_pos k))).differentiable
            (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x - y)).hasFDerivAt.comp x h)).fderiv
      have hfd_ρ : fderiv ℝ (ρ_ker k) (x - y) = (c_norm k)⁻¹ • fderiv ℝ (φ k) (x - y) :=
        fderiv_const_mul (((radialCutoff_contDiff 0 (half_pos (hR_pos k))
          (half_lt_self (hR_pos k))).differentiable
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x - y))) (c_norm k)⁻¹
      simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        smul_apply, smul_eq_mul, hfd_ρ, gradient, hfd_rc]
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [hdj_on_K₁ (ψ k) (hψ_supp k),
      setIntegral_congr_fun hK₁_cpt.isClosed.measurableSet fun x _ ↦ hinner_ψ x]
    let G_prod : E → E → ℝ := fun x y ↦ χ y * ((c_norm k)⁻¹ *
      ⟪(weakFDeriv Ω f x).adjugate (f x),
        gradient (radialCutoff y (R k / 2) (R k)) x⟫_ℝ)
    have hG_int : Integrable (Function.uncurry G_prod)
        ((volume.restrict K₁).prod (volume.restrict (tsupport χ))) := by
      obtain ⟨M_g, hMg⟩ := (hK₁_cpt.prod hS_cpt).exists_bound_of_continuousOn
        (hgrad_rc_cont k).norm.continuousOn
      have hdom_prod : Integrable (fun q : E × E ↦
          ((c_norm k)⁻¹ * max M_g 0) * ‖(weakFDeriv Ω f q.1).adjugate (f q.1)‖)
          ((volume.restrict K₁).prod (volume.restrict (tsupport χ))) := by
        have h1' := (hadj_f_K₁.norm.mul_prod
          (integrableOn_const (μ := volume) (C := (1 : ℝ))
            (hs := hS_cpt.measure_lt_top.ne))).const_mul
          ((c_norm k)⁻¹ * max M_g 0)
        simpa only [mul_one] using h1'
      refine hdom_prod.mono'
        ((hχ_cd.continuous.comp continuous_snd).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul
            (continuous_inner.comp_aestronglyMeasurable
              ((hadj_f_K₁.aestronglyMeasurable.comp_fst).prodMk
                (hgrad_rc_cont k).aestronglyMeasurable)))) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem
        ((hK₁_cpt.isClosed.measurableSet).prod (isClosed_tsupport χ).measurableSet)] with q hq
      dsimp only [Function.uncurry, G_prod, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_nonneg (hχ_rng (mem_range_self q.2)).1,
        abs_of_nonneg (inv_nonneg.2 (hc_pos k).le)]
      have hgr1 : ‖gradient (radialCutoff q.2 (R k / 2) (R k)) q.1‖ ≤ max M_g 0 :=
        (by simpa only [norm_norm] using hMg q hq :
          ‖gradient (radialCutoff q.2 (R k / 2) (R k)) q.1‖ ≤ M_g).trans (le_max_left M_g 0)
      calc χ q.2 * ((c_norm k)⁻¹ *
            |⟪(weakFDeriv Ω f q.1).adjugate (f q.1),
              gradient (radialCutoff q.2 (R k / 2) (R k)) q.1⟫_ℝ|)
          ≤ 1 * ((c_norm k)⁻¹ * (‖(weakFDeriv Ω f q.1).adjugate (f q.1)‖ * max M_g 0)) :=
            mul_le_mul (hχ_rng (mem_range_self q.2)).2
              (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hgr1 (norm_nonneg _))) (inv_nonneg.2 (hc_pos k).le))
              (mul_nonneg (inv_nonneg.2 (hc_pos k).le) (abs_nonneg _))
              zero_le_one
        _ = (c_norm k)⁻¹ * max M_g 0 * ‖(weakFDeriv Ω f q.1).adjugate (f q.1)‖ := by ring
    change -(1 / (n : ℝ)) * ∫ x in K₁, ∫ y in tsupport χ, G_prod x y = _
    rw [MeasureTheory.integral_integral_swap hG_int, ← integral_const_mul]
    refine setIntegral_congr_fun (isClosed_tsupport χ).measurableSet fun y hy ↦ ?_
    dsimp only [G_prod]
    rw [integral_const_mul, integral_const_mul, hdj_on_K₁ _ (hrc_supp_K₁ k y hy)]
    ring
  have hdj_ψ_lim : Tendsto (fun k ↦ distributionalJacobian Ω f (ψ k)) atTop
      (𝓝 (distributionalJacobian Ω f χ)) := by
    have hgrad_left : ∀ k x, gradient (ψ k) x = ∫ z : E, ρ_ker k z • gradient χ (x - z) := by
      intro k x
      have hfd_left := (hχ_cpt.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
        (hχ_cd.of_le (by simp)) ((hρ_cd k).continuous.locallyIntegrable (μ := volume)) x).fderiv
      have hcomm2 : (InnerProductSpace.toDual ℝ E).symm
          (∫ t : E, ((ContinuousLinearMap.mul ℝ ℝ).precompL E) (fderiv ℝ χ t)
            (ρ_ker k (x - t))) =
          ∫ t : E, (InnerProductSpace.toDual ℝ E).symm
            (((ContinuousLinearMap.mul ℝ ℝ).precompL E) (fderiv ℝ χ t) (ρ_ker k (x - t))) :=
        ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.integral_comp_comm _).symm
      have hmp : ∫ z : E, (ρ_ker k z • gradient χ (x - z)) =
          ∫ t : E, (ρ_ker k (x - t) • gradient χ (x - (x - t))) := by
        calc ∫ z : E, (ρ_ker k z • gradient χ (x - z))
            = ∫ z : E, (ρ_ker k z • gradient χ (x - z))
                ∂(volume.map (MeasurableEquiv.subLeft x)) := by
                change ∫ z : E, (ρ_ker k z • gradient χ (x - z)) =
                  ∫ z : E, (ρ_ker k z • gradient χ (x - z)) ∂(volume.map (fun t ↦ x - t))
                rw [(volume.measurePreserving_sub_left x).map_eq]
          _ = ∫ t : E, (ρ_ker k (x - t) • gradient χ (x - (x - t))) :=
                (MeasurableEquiv.subLeft x).measurableEmbedding.integral_map _
      rw [show gradient (ψ k) x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ k) x) from rfl,
        hfd_left, convolution_def, hcomm2, hmp]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [sub_sub_cancel]
      apply (InnerProductSpace.toDual ℝ E).injective
      ext w
      simp [ContinuousLinearMap.precompL_apply, gradient, mul_comm]
    let K₂ : Set E := cthickening δ (tsupport χ)
    have hK₂_cpt : IsCompact K₂ := hS_cpt.cthickening
    obtain ⟨M_χg, hMχg⟩ := hK₂_cpt.exists_bound_of_continuousOn
      (hχ_cd.continuous_gradient (by simp)).norm.continuousOn
    simp_rw [fun k ↦ hdj_on_K₁ (ψ k) (hψ_supp k)]
    rw [hdj_on_K₁ χ (Metric.self_subset_cthickening (tsupport χ))]
    refine tendsto_const_nhds.mul (MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ ‖(weakFDeriv Ω f x).adjugate (f x)‖ * max M_χg 0)
      (fun k ↦ continuous_inner.comp_aestronglyMeasurable
        (hadj_f_K₁.aestronglyMeasurable.prodMk
          (((hψ_cd k).continuous_gradient one_ne_zero).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self)))
      (hadj_f_K₁.norm.mul_const _) (fun k ↦ ?_) ?_)
    · filter_upwards [ae_restrict_mem hK₁_cpt.isClosed.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hgrad_left k x]
      have hint_bd : Integrable (fun z : E ↦ ρ_ker k z * max M_χg 0) :=
        ((hρ_cd k).continuous.integrable_of_hasCompactSupport (hρ_cpt k)).mul_const _
      calc ‖∫ z : E, ρ_ker k z • gradient χ (x - z)‖
          ≤ ∫ z : E, ρ_ker k z * max M_χg 0 := norm_integral_le_of_norm_le hint_bd
            (ae_of_all _ fun z ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hρ_nn k z)]
              by_cases hz : z ∈ closedBall (0 : E) (R k)
              · have hzR : ‖z‖ ≤ R k := by simpa [mem_closedBall, dist_eq_norm] using hz
                have hxzK₂ : x - z ∈ K₂ := by
                  have hx' := hx; rw [mem_cthickening_iff] at hx' ⊢
                  calc infEDist (x - z) (tsupport χ) ≤ edist (x - z) x + infEDist x (tsupport χ) :=
                        infEDist_le_edist_add_infEDist
                    _ = ENNReal.ofReal ‖z‖ + infEDist x (tsupport χ) := by simp [edist_dist]
                    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
                        add_le_add (ENNReal.ofReal_le_ofReal
                          ((hzR.trans (hR_le k)).trans (by linarith [hδ_pos]))) hx'
                    _ = ENNReal.ofReal δ := by
                        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
                have h1' : ‖gradient χ (x - z)‖ ≤ max M_χg 0 :=
                  (show ‖gradient χ (x - z)‖ ≤ M_χg by
                    simpa only [norm_norm] using hMχg (x - z) hxzK₂).trans
                    (le_max_left M_χg 0)
                exact mul_le_mul_of_nonneg_left h1' (hρ_nn k z)
              · have hρ0 : ρ_ker k z = 0 := notMem_tsupport_iff_eventuallyEq.1
                  (fun ht ↦ hz (hρ_supp k ht)) |>.eq_of_nhds
                simp [hρ0])
        _ = max M_χg 0 := by rw [integral_mul_const, hρ_int1 k, one_mul]
    · filter_upwards [ae_restrict_mem hK₁_cpt.isClosed.measurableSet] with x _
      refine tendsto_const_nhds.inner ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨ηu, hηu_pos, hηu⟩ := Metric.continuousAt_iff.1
        ((hχ_cd.continuous_gradient (by simp)).continuousAt (x := x)) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hR_lim.eventually (gt_mem_nhds hηu_pos))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, hgrad_left k x]
      have hint1 : Integrable (fun z ↦ ρ_ker k z • gradient χ (x - z)) :=
        ((hρ_cd k).continuous.smul ((hχ_cd.continuous_gradient (by simp)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (hρ_cpt k).smul_right
      have hint2 : Integrable (fun z ↦ ρ_ker k z • gradient χ x) :=
        ((hρ_cd k).continuous.integrable_of_hasCompactSupport (hρ_cpt k)).smul_const _
      have hsub_eq : (∫ z : E, ρ_ker k z • gradient χ (x - z)) - gradient χ x =
          ∫ z : E, ρ_ker k z • (gradient χ (x - z) - gradient χ x) := by
        have hconst : ∫ z : E, ρ_ker k z • gradient χ x = gradient χ x := by
          rw [integral_smul_const, hρ_int1 k, one_smul]
        conv_lhs => rw [← hconst]
        rw [← integral_sub hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun z ↦ (smul_sub _ _ _).symm)
      rw [hsub_eq]
      have hint_bd : Integrable (fun z : E ↦ ρ_ker k z * (ε / 2)) :=
        ((hρ_cd k).continuous.integrable_of_hasCompactSupport (hρ_cpt k)).mul_const _
      calc ‖∫ z : E, ρ_ker k z • (gradient χ (x - z) - gradient χ x)‖
          ≤ ∫ z : E, ρ_ker k z * (ε / 2) := norm_integral_le_of_norm_le hint_bd
            (ae_of_all _ fun z ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hρ_nn k z)]
              by_cases hz : z ∈ closedBall (0 : E) (R k)
              · have hzR : ‖z‖ ≤ R k := by simpa [mem_closedBall, dist_eq_norm] using hz
                have hdist : dist (x - z) x < ηu := by
                  simpa [dist_eq_norm] using hzR.trans_lt (hN k hk)
                exact mul_le_mul_of_nonneg_left
                  (dist_eq_norm (gradient χ (x - z)) (gradient χ x) ▸ (hηu hdist).le) (hρ_nn k z)
              · have hρ0 : ρ_ker k z = 0 := notMem_tsupport_iff_eventuallyEq.1
                  (fun ht ↦ hz (hρ_supp k ht)) |>.eq_of_nhds
                simp [hρ0])
        _ = ε / 2 := by rw [integral_mul_const, hρ_int1 k, one_mul]
        _ < ε := half_lt_self hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hdj_ψ_lim.eventually (gt_mem_nhds (lt_add_one (distributionalJacobian Ω f χ))))
  let B : ℝ := max (distributionalJacobian Ω f χ + 1) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB_bd : ∀ k, distributionalJacobian Ω f (ψ (k + N₀)) ≤ B := fun k ↦
    (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le.trans (le_max_left _ _)
  let a := (exists_good_smoothTransition_interval).choose
  let b := (exists_good_smoothTransition_interval).choose_spec.choose
  obtain ⟨_, hab, _, _⟩ := (exists_good_smoothTransition_interval).choose_spec.choose_spec
  let c_star : ℝ := ((b - a) / 4) / (2 : ℝ) ^ n
  have hcstar_pos : 0 < c_star := by have : 0 < b - a := sub_pos.2 hab; positivity
  let g_seq : ℕ → E → ℝ := fun k y ↦ χ y *
    ((c_norm (k + N₀))⁻¹ *
      distributionalJacobian Ω f (radialCutoff y (R (k + N₀) / 2) (R (k + N₀))))
  have hg_nn : ∀ k y, y ∈ tsupport χ → 0 ≤ g_seq k y := fun k y hy ↦
    mul_nonneg (hχ_rng (mem_range_self y)).1 (mul_nonneg (inv_nonneg.2 (hc_pos (k + N₀)).le)
      (distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls hdim hp hf hf_bdd
        hwop ((radialCutoff_contDiff y (half_pos (hR_pos (k + N₀)))
          (half_lt_self (hR_pos (k + N₀)))).of_le (by simp))
        (fun z ↦ radialCutoff_nonneg y (R (k + N₀) / 2) (R (k + N₀)) z)
        (hasCompactSupport_radialCutoff y (half_lt_self (hR_pos (k + N₀))))
        ((hrc_supp_K₁ (k + N₀) y hy).trans hK₁_sub)))
  have hg_int : ∀ k, IntegrableOn (g_seq k) (tsupport χ) := fun k ↦
    ((hχ_cd.continuous.continuousOn.mul
      (continuousOn_const.mul (hdj_y_cont (k + N₀)))).integrableOn_compact hS_cpt)
  have hfatou : ∫⁻ y in tsupport χ, Filter.liminf (fun k ↦ ENNReal.ofReal (g_seq k y)) atTop ≤
      ENNReal.ofReal B := by
    calc ∫⁻ y in tsupport χ, Filter.liminf (fun k ↦ ENNReal.ofReal (g_seq k y)) atTop
        ≤ Filter.liminf (fun k ↦ ∫⁻ y in tsupport χ, ENNReal.ofReal (g_seq k y)) atTop :=
          MeasureTheory.lintegral_liminf_le' fun k ↦
            (hg_int k).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine Filter.liminf_le_of_le (by isBoundedDefault) fun b_lim hb ↦ ?_
          obtain ⟨k, hk⟩ := hb.exists
          have hlin_eq : ∫⁻ y in tsupport χ, ENNReal.ofReal (g_seq k y) =
              ENNReal.ofReal (∫ y in tsupport χ, g_seq k y) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hg_int k)]
            filter_upwards [ae_restrict_mem (isClosed_tsupport χ).measurableSet] with y hy
            exact hg_nn k y hy
          rw [hlin_eq, ← hfubini (k + N₀)] at hk
          exact hk.trans (ENNReal.ofReal_le_ofReal (hB_bd k))
  have hliminf_ae : ∀ᵐ y ∂volume.restrict (tsupport χ),
      ENNReal.ofReal (χ y * (c_star * (weakFDeriv Ω f y).det)) ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal (g_seq k y)) atTop := by
    have hdet_S : ∀ᵐ y ∂volume.restrict (tsupport χ), 0 ≤ (weakFDeriv Ω f y).det :=
      ae_mono (Measure.restrict_mono hχ_supp le_rfl) hdet_ae
    have havg_S : ∀ᵐ y ∂volume.restrict (tsupport χ),
        Tendsto (fun r : ℝ ↦ ⨍ x in ball y r, ‖weakFDeriv Ω f x - weakFDeriv Ω f y‖ ^ p)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
      ae_mono (Measure.restrict_mono hχ_supp le_rfl)
        (ae_tendsto_setAverage_rpow_sub hp1 fun K hKΩ hK ↦
          memW1pLoc_memLp_weakFDeriv_on_compact hf hKΩ hK)
    filter_upwards [ae_restrict_mem (isClosed_tsupport χ).measurableSet, hdet_S, havg_S]
      with y hy hdet_y havg_y
    have hlim_y := liminf_distributionalJacobian_radialCutoff_half_div hdim hp hf hf_bdd hwop
      (hχ_supp hy) hdet_y havg_y (fun k ↦ hR_pos (k + N₀))
      (hR_lim.comp (tendsto_add_atTop_nat N₀))
    change ENNReal.ofReal (c_star * (weakFDeriv Ω f y).det) ≤
      Filter.liminf (fun k ↦ ENNReal.ofReal
        ((c_norm (k + N₀))⁻¹ *
          distributionalJacobian Ω f (radialCutoff y (R (k + N₀) / 2) (R (k + N₀)))))
        atTop at hlim_y
    rw [ENNReal.ofReal_mul (hχ_rng (mem_range_self y)).1]
    set c : ℝ≥0∞ := ENNReal.ofReal (χ y)
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
      refine le_of_forall_lt fun r hr_lt ↦ ?_
      obtain ⟨r', hr_lt', hr'_lt⟩ := exists_between hr_lt
      have hdiv_lt : r' / c < ENNReal.ofReal (c_star * (weakFDeriv Ω f y).det) :=
        (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).2 (by rwa [mul_comm])
      have hev_k : ∀ᶠ k in atTop, r' / c < ENNReal.ofReal
          ((c_norm (k + N₀))⁻¹ *
            distributionalJacobian Ω f (radialCutoff y (R (k + N₀) / 2) (R (k + N₀)))) :=
        Filter.eventually_lt_of_lt_liminf
          (u := fun k ↦ ENNReal.ofReal ((c_norm (k + N₀))⁻¹ *
            distributionalJacobian Ω f (radialCutoff y (R (k + N₀) / 2) (R (k + N₀)))))
          (hdiv_lt.trans_le hlim_y) ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
      refine hr_lt'.trans_le
        (Filter.le_liminf_of_le (by isBoundedDefault) (hev_k.mono fun k hk ↦ ?_))
      have h1' : r' ≤ c * ENNReal.ofReal
          ((c_norm (k + N₀))⁻¹ *
            distributionalJacobian Ω f (radialCutoff y (R (k + N₀) / 2) (R (k + N₀)))) := by
        calc r' = c * (r' / c) :=
              (ENNReal.mul_div_cancel' (fun h ↦ absurd h hc0) (fun h ↦ absurd h hctop)).symm
          _ ≤ c * _ := mul_le_mul_of_nonneg_left hk.le bot_le
      have h2' : ENNReal.ofReal (g_seq k y) = c * ENNReal.ofReal
          ((c_norm (k + N₀))⁻¹ *
            distributionalJacobian Ω f (radialCutoff y (R (k + N₀) / 2) (R (k + N₀)))) := by
        dsimp [g_seq, c]; exact ENNReal.ofReal_mul (hχ_rng (mem_range_self y)).1
      rwa [h2']
  have hχ_one : ∀ y ∈ K₀, χ y = 1 := fun y hy ↦ interior_subset (hK₀_int hy)
  have hK₀_sub_S : K₀ ⊆ tsupport χ := fun y hy ↦
    subset_closure (by simp [hχ_one y hy])
  have hdet_lint_lt : ∫⁻ y in K₀, ENNReal.ofReal ((weakFDeriv Ω f y).det) < ⊤ := by
    have h1' : ENNReal.ofReal c_star * ∫⁻ y in K₀, ENNReal.ofReal ((weakFDeriv Ω f y).det) ≤
        ENNReal.ofReal B := by
      calc ENNReal.ofReal c_star * ∫⁻ y in K₀, ENNReal.ofReal ((weakFDeriv Ω f y).det)
          = ∫⁻ y in K₀, ENNReal.ofReal c_star * ENNReal.ofReal ((weakFDeriv Ω f y).det) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ y in K₀, ENNReal.ofReal (χ y * (c_star * (weakFDeriv Ω f y).det)) := by
            refine setLIntegral_congr_fun hK₀.isClosed.measurableSet fun y hy ↦ ?_
            rw [hχ_one y hy, one_mul, ENNReal.ofReal_mul hcstar_pos.le]
        _ ≤ ∫⁻ y in tsupport χ, ENNReal.ofReal (χ y * (c_star * (weakFDeriv Ω f y).det)) :=
            lintegral_mono_set hK₀_sub_S
        _ ≤ ∫⁻ y in tsupport χ, Filter.liminf (fun k ↦ ENNReal.ofReal (g_seq k y)) atTop :=
            lintegral_mono_ae hliminf_ae
        _ ≤ ENNReal.ofReal B := hfatou
    have h2' : ENNReal.ofReal c_star * ∫⁻ y in K₀, ENNReal.ofReal ((weakFDeriv Ω f y).det) <
        ENNReal.ofReal c_star * ⊤ := by
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hcstar_pos).ne']
      exact h1'.trans_lt ENNReal.ofReal_lt_top
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hcstar_pos).ne'
      ENNReal.ofReal_ne_top).1 h2'
  have hDf_meas_K₀ : AEStronglyMeasurable (weakFDeriv Ω f) (volume.restrict K₀) :=
    hDf_Lp_K₀.aestronglyMeasurable
  have hdet_int_K₀ : IntegrableOn (fun y ↦ (weakFDeriv Ω f y).det) K₀ := by
    have hdet_K₀_ae : ∀ᵐ y ∂volume.restrict K₀, 0 ≤ (weakFDeriv Ω f y).det :=
      ae_mono (Measure.restrict_mono hK₀Ω le_rfl) hdet_ae
    refine ⟨ContinuousLinearMap.continuous_det.comp_aestronglyMeasurable hDf_meas_K₀, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun y ↦ (‖(weakFDeriv Ω f y).det‖ₑ : ℝ≥0∞)) =ᵐ[volume.restrict K₀]
        fun y ↦ ENNReal.ofReal ((weakFDeriv Ω f y).det) := by
      filter_upwards [hdet_K₀_ae] with y hy
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
    rwa [lintegral_congr_ae hcongr]
  have hnorm_pow_int : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y‖ ^ n) K₀ := by
    have hdet_K₀_ae : ∀ᵐ y ∂volume.restrict K₀, 0 ≤ (weakFDeriv Ω f y).det :=
      ae_mono (Measure.restrict_mono hK₀Ω le_rfl) hdet_ae
    have hdist_K₀ : ∀ᵐ y ∂volume.restrict K₀,
        ‖weakFDeriv Ω f y‖ ^ n ≤ K * |(weakFDeriv Ω f y).det| :=
      ae_mono (Measure.restrict_mono hK₀Ω le_rfl) hdist
    refine (hdet_int_K₀.const_mul K).mono' (hDf_meas_K₀.norm.pow n) ?_
    filter_upwards [hdet_K₀_ae, hdist_K₀] with y hy hd
    rw [abs_of_nonneg hy] at hd
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hn0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hn_pos.le]
  · have hcongr : (fun y ↦ (‖weakFDeriv Ω f y‖ₑ : ℝ≥0∞) ^ (n : ℝ)) =
        fun y ↦ ENNReal.ofReal (‖weakFDeriv Ω f y‖ ^ n) := by
      ext y
      rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) n]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hnorm_pow_int
      (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) n)]
    exact ENNReal.ofReal_lt_top
  · exact hDf_meas_K₀

/-- **Positive orientation-preserving case of Proposition 1.4** (`arXiv:2605.01535`,
Proposition 1.4): if `2 ≤ finrank ℝ E`, `finrank ℝ E - 1 < p`, `1 ≤ K`,
`f ∈ W^{1, p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` weakly preserves orientation on balls
(`IsWeaklyOrientationPreservingOnBalls`), and `‖Df(x)‖^n ≤ K |det Df(x)|` a.e. on `Ω`, then `f`
belongs to `W^{1, n}_loc(Ω; E)` (`det Df ≥ 0` a.e.) and is `K`-quasiregular. -/
theorem proposition_positive_part
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {K : ℝ} (hK : 1 ≤ K)
    {Ω : Opens E} {f : E → E} (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ s ⊆ (Ω : Set E), IsCompact s → MemLp f ⊤ (volume.restrict s))
    (hwop : IsWeaklyOrientationPreservingOnBalls Ω f)
    (hdist : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖weakFDeriv Ω f x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f x).det|) :
    IsQuasiregular K Ω f := by
  have hdet_ae : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det :=
    ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls hdim hp hf hf_bdd hwop
  have hmem : MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f :=
    memW1pLoc_finrank_of_isWeaklyOrientationPreservingOnBalls hdim hp hf hf_bdd hwop
      (zero_le_one.trans hK) hdist
  have hn_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (finrank ℝ E : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : 1 ≤ finrank ℝ E))
  have hdist_qr : IsDistortionQuasiregular K Ω f :=
    ⟨hK, hmem.mono_exponent hn_ge1, Or.inl hdet_ae, hdist⟩
  exact isQuasiregular_iff.2 ⟨hmem, hdist_qr.isWeaklyQuasiregular (by omega : 1 ≤ finrank ℝ E)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_orientation_reversing_linearIsometryEquiv (h1 : 1 ≤ finrank ℝ E) :
    ∃ R : E ≃ₗᵢ[ℝ] E,
      (∀ x : E, R (R x) = x) ∧
      (∀ x : E, R.symm x = R x) ∧
      (R : E →L[ℝ] E).det = -1 ∧
      (R : E →L[ℝ] E).adjugate = (-1 : ℝ) • (R : E →L[ℝ] E) := by
  let b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let i₀ : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let K_orth : Submodule ℝ E := (Submodule.span ℝ {b i₀})ᗮ
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection K_orth
  have hR_inv : ∀ x : E, R (R x) = x := Submodule.reflection_reflection K_orth
  have hR_symm : ∀ x : E, R.symm x = R x := DFunLike.congr_fun Submodule.reflection_symm
  have hR_bi0 : R (b i₀) = -b i₀ := by
    have hmem_orth : b i₀ ∈ K_orthᗮ :=
      Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (mem_singleton _))
    have hproj0 : K_orth.starProjection (b i₀) = 0 := by
      have h1' : K_orth.starProjection (b i₀) ∈ K_orth := Submodule.starProjection_apply_mem _ _
      have h2' : b i₀ - K_orth.starProjection (b i₀) ∈ K_orthᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      have h3' : K_orth.starProjection (b i₀) ∈ K_orthᗮ := by
        simpa using K_orthᗮ.sub_mem hmem_orth h2'
      exact (Submodule.mem_bot ℝ).1
        ((Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint K_orth)) _ h1' h3')
    rw [show R (b i₀) = K_orth.reflection (b i₀) from rfl, Submodule.reflection_apply, hproj0,
      smul_zero, zero_sub]
  have hR_bi : ∀ j : Fin (finrank ℝ E), j ≠ i₀ → R (b j) = b j := fun j hj ↦ by
    refine (Submodule.reflection_eq_self_iff (b j)).2
      ((Submodule.mem_orthogonal (Submodule.span ℝ {b i₀}) (b j)).2 fun u hu ↦ ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [inner_smul_left, RCLike.conj_to_real, b.orthonormal.2 hj.symm, mul_zero]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (R : E →ₗ[ℝ] E) =
      Matrix.diagonal (fun i : Fin (finrank ℝ E) ↦ if i = i₀ then (-1 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hR_coe0 : ((R : E →ₗ[ℝ] E) (b.toBasis i₀)) = -b.toBasis i₀ := hR_bi0
    by_cases hj : j = i₀
    · subst hj
      rw [hR_coe0, map_neg, Finsupp.coe_neg, Pi.neg_apply, b.toBasis.repr_self,
        Finsupp.single_apply]
      by_cases hi : i = i₀
      · subst hi; simp
      · have hi' : i₀ ≠ i := Ne.symm hi
        simp [hi, hi']
    · have hR_coej : ((R : E →ₗ[ℝ] E) (b.toBasis j)) = b.toBasis j := hR_bi j hj
      rw [hR_coej, b.toBasis.repr_self, Finsupp.single_apply]
      by_cases hi : i = i₀
      · subst hi; simp [hj, Ne.symm hj]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hij, Ne.symm hij]
  have hdet : (R : E →L[ℝ] E).det = -1 := by
    change LinearMap.det (R : E →ₗ[ℝ] E) = -1
    rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  have hadj : (R : E →L[ℝ] E).adjugate = (-1 : ℝ) • (R : E →L[ℝ] E) := by
    rw [ContinuousLinearMap.adjugate_linearIsometryEquiv, hdet, Submodule.reflection_symm]
  exact ⟨R, hR_inv, hR_symm, hdet, hadj⟩

/-- **Orientation-reversing case of Proposition 1.4** (`arXiv:2605.01535`,
Proposition 1.4): if `2 ≤ finrank ℝ E`, `finrank ℝ E - 1 < p`, `1 ≤ K`,
`f ∈ W^{1, p}_loc(Ω; E) ∩ L^∞_loc(Ω; E)` satisfies `‖Df(x)‖^n ≤ K |det Df(x)|` a.e. on `Ω`, and
has nonpositive ball distributional degree for almost every subball, then `f` belongs to
`W^{1, n}_loc(Ω; E)` (`det Df ≤ 0` a.e.) and is `K`-quasiregular. -/
theorem proposition_positive_part_nonpos
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) {K : ℝ} (hK : 1 ≤ K)
    {Ω : Opens E} {f : E → E} (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ s ⊆ (Ω : Set E), IsCompact s → MemLp f ⊤ (volume.restrict s))
    (hwop_neg : ∀ x ∈ (Ω : Set E),
      ∀ᵐ r ∂volume.restrict {r : ℝ | 0 < r ∧ closedBall x r ⊆ (Ω : Set E)},
        ∃ d : E → ℝ, HasDistributionalDegreeOnBall Ω f x r d ∧ ∀ᵐ y : E, d y ≤ 0)
    (hdist : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖weakFDeriv Ω f x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f x).det|) :
    IsQuasiregular K Ω f := by
  let n := finrank ℝ E
  have h1 : 1 ≤ n := by omega
  obtain ⟨R, hR_inv, hR_symm, hR_det, hR_adj⟩ :=
    exists_orientation_reversing_linearIsometryEquiv (E := E) h1
  let RL : E →L[ℝ] E := (R : E →L[ℝ] E)
  let f' : E → E := fun x ↦ R (f x)
  have hf'_w1p : MemW1pLoc volume Ω (ENNReal.ofReal p) f' := memW1pLoc_clm_comp hf RL
  have hf'_bdd : ∀ s ⊆ (Ω : Set E), IsCompact s → MemLp f' ⊤ (volume.restrict s) :=
    fun s hsΩ hs ↦ RL.comp_memLp' (hf_bdd s hsΩ hs)
  have hDf'_ae : weakFDeriv Ω f' =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ RL.comp (weakFDeriv Ω f x) :=
    (Sobolev.ae_eq_weakFDeriv_of_hasWeakFDerivOn
      ((memW1pLoc_hasWeakFDerivOn_weakFDeriv hf).clm_comp RL)).symm
  have hdist' : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖weakFDeriv Ω f' x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f' x).det| := by
    filter_upwards [hDf'_ae, hdist] with x hDx hx
    have hnorm_le : ‖weakFDeriv Ω f' x‖ ≤ ‖weakFDeriv Ω f x‖ := by
      rw [hDx]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change ‖R (weakFDeriv Ω f x v)‖ ≤ ‖weakFDeriv Ω f x‖ * ‖v‖
      rw [R.norm_map]
      exact (weakFDeriv Ω f x).le_opNorm v
    have hdet_eq : (weakFDeriv Ω f' x).det = -((weakFDeriv Ω f x).det) := by
      rw [hDx]
      change LinearMap.det ((RL : E →ₗ[ℝ] E).comp (weakFDeriv Ω f x : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_comp]
      change RL.det * (weakFDeriv Ω f x).det = _
      rw [hR_det]; ring
    calc ‖weakFDeriv Ω f' x‖ ^ finrank ℝ E
        ≤ ‖weakFDeriv Ω f x‖ ^ finrank ℝ E := pow_le_pow_left₀ (norm_nonneg _) hnorm_le _
      _ ≤ K * |(weakFDeriv Ω f x).det| := hx
      _ = K * |(weakFDeriv Ω f' x).det| := by rw [hdet_eq, abs_neg]
  have hwop' : IsWeaklyOrientationPreservingOnBalls Ω f' := by
    intro x hx
    let S_r : Set ℝ := {r : ℝ | 0 < r ∧ closedBall x r ⊆ (Ω : Set E)}
    have hSr_ord : S_r.OrdConnected := ⟨fun _ hr₁ _ hr₂ _ hr ↦
      ⟨hr₁.1.trans_le hr.1, (closedBall_subset_closedBall hr.2).trans hr₂.2⟩⟩
    have hDf'_ae_r : ∀ᵐ r ∂volume.restrict S_r,
        ∀ᵐ z ∂(Measure.euclideanHausdorffMeasure (n - 1)).restrict (sphere x r),
          weakFDeriv Ω f' z = RL.comp (weakFDeriv Ω f z) := by
      let U_q : Set ℝ := ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ closedBall x (q : ℝ) ⊆ (Ω : Set E)),
        Ioo (0 : ℝ) (q : ℝ)
      have hSr_sub_Uq : S_r ⊆ U_q := fun r hr ↦ by
        obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall x r).exists_thickening_subset_open
          Ω.isOpen hr.2
        obtain ⟨q, hrq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right r hε)
        refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨hr.1.trans hrq, fun z hz ↦ hthick ?_⟩, hr.1, hrq⟩⟩
        rw [mem_thickening_iff]
        by_cases hzr : ‖z - x‖ ≤ r
        · refine ⟨z, ?_, ?_⟩
          · rwa [mem_closedBall, dist_eq_norm]
          · simpa using hε
        · push Not at hzr
          have hznorm_pos : 0 < ‖z - x‖ := hr.1.trans hzr
          refine ⟨x + (r / ‖z - x‖) • (z - x), ?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hr.1 hznorm_pos), div_mul_cancel₀ _ hznorm_pos.ne']
          · have hznorm_q : ‖z - x‖ ≤ (q : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hz
            have h1' : z - (x + (r / ‖z - x‖) • (z - x)) =
                (1 - r / ‖z - x‖) • (z - x) := by module
            have hnonneg : 0 ≤ 1 - r / ‖z - x‖ := by
              rw [sub_nonneg, div_le_one hznorm_pos]; exact hzr.le
            rw [dist_eq_norm, h1', norm_smul, Real.norm_of_nonneg hnonneg, sub_mul, one_mul,
              div_mul_cancel₀ _ hznorm_pos.ne']
            linarith
      have hUq_ae : ∀ᵐ r ∂volume.restrict U_q,
          ∀ᵐ z ∂(Measure.euclideanHausdorffMeasure (n - 1)).restrict (sphere x r),
            weakFDeriv Ω f' z = RL.comp (weakFDeriv Ω f z) := by
        rw [ae_restrict_iff' (MeasurableSet.iUnion fun q ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)]
        have hq_all : ∀ q : ℚ, ∀ᵐ r ∂volume,
            r ∈ ⋃ (_ : 0 < (q : ℝ) ∧ closedBall x (q : ℝ) ⊆ (Ω : Set E)),
              Ioo (0 : ℝ) (q : ℝ) →
            ∀ᵐ z ∂(Measure.euclideanHausdorffMeasure (n - 1)).restrict (sphere x r),
              weakFDeriv Ω f' z = RL.comp (weakFDeriv Ω f z) := fun q ↦ by
          by_cases hq : 0 < (q : ℝ) ∧ closedBall x (q : ℝ) ⊆ (Ω : Set E)
          · have hsub_meas : volume.restrict (ball x (q : ℝ)) ≤ volume.restrict (Ω : Set E) :=
              Measure.restrict_mono (ball_subset_closedBall.trans hq.2) le_rfl
            have hball_ae : ∀ᵐ z ∂volume.restrict (ball x (q : ℝ)),
                ‖weakFDeriv Ω f' z - RL.comp (weakFDeriv Ω f z)‖ ≤ 0 := by
              filter_upwards [ae_mono hsub_meas hDf'_ae] with z hz
              simp [hz]
            have hint_ball : IntegrableOn
                (fun z ↦ ‖weakFDeriv Ω f' z - RL.comp (weakFDeriv Ω f z)‖)
                (ball x (q : ℝ)) := by
              refine (integrableOn_const (C := (0 : ℝ))
                (hs := measure_ball_lt_top.ne)).congr_fun_ae ?_
              filter_upwards [hball_ae] with z hz
              exact (le_antisymm hz (norm_nonneg _)).symm
            have hsp := ae_sphere_nonpos_of_ae_ball_nonpos hdim x hint_ball hball_ae
            rw [ae_restrict_iff' measurableSet_Ioo] at hsp
            filter_upwards [hsp] with r hr hmem
            simp only [hq, and_self, iUnion_true] at hmem
            exact (hr hmem).mono fun z hz ↦ by
              have h0 : ‖weakFDeriv Ω f' z - RL.comp (weakFDeriv Ω f z)‖ = 0 :=
                le_antisymm hz (norm_nonneg _)
              exact sub_eq_zero.1 (norm_eq_zero.1 h0)
          · filter_upwards with r hmem
            simp only [hq, iUnion_of_empty, mem_empty_iff_false] at hmem
        filter_upwards [ae_all_iff.2 hq_all] with r hr hmem
        obtain ⟨q, hq_mem⟩ := mem_iUnion.1 hmem
        exact hr q hq_mem
      exact ae_mono (Measure.restrict_mono hSr_sub_Uq le_rfl) hUq_ae
    filter_upwards [ae_restrict_mem hSr_ord.measurableSet, hDf'_ae_r, hwop_neg x hx]
      with r hr_set hDf'_ball ⟨d, hd_deg, hd_nonpos⟩
    refine ⟨fun y ↦ -d (R y), ⟨?_, ?_⟩, ?_⟩
    · exact (R.measurePreserving.integrable_comp_emb
        R.toHomeomorph.measurableEmbedding).2 hd_deg.1 |>.neg
    · intro g hg
      let gtilde : E → E := fun w ↦ R (g (R w))
      have hgtilde : ContDiff ℝ 1 gtilde :=
        RL.contDiff.comp (hg.comp RL.contDiff)
      have htr_eq : ∀ y : E,
          LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E) =
            LinearMap.trace ℝ E (fderiv ℝ gtilde (R y) : E →ₗ[ℝ] E) := fun y ↦ by
        have hfd_gt : fderiv ℝ gtilde (R y) = RL.comp ((fderiv ℝ g y).comp RL) := by
          have h1' : HasFDerivAt (fun w ↦ R (g (R w)))
              (RL.comp ((fderiv ℝ g (R (R y))).comp RL)) (R y) :=
            RL.hasFDerivAt.comp (R y)
              (((hg.differentiable one_ne_zero (R (R y))).hasFDerivAt).comp (R y) RL.hasFDerivAt)
          rw [hR_inv y] at h1'
          exact h1'.fderiv
        have hconj : (fderiv ℝ gtilde (R y) : E →ₗ[ℝ] E) =
            R.toLinearEquiv.conj (fderiv ℝ g y : E →ₗ[ℝ] E) := by
          ext v
          rw [hfd_gt]
          change RL ((fderiv ℝ g y) (RL v)) = R ((fderiv ℝ g y) (R.symm v))
          rw [hR_symm v]; rfl
        rw [hconj, LinearMap.trace_conj']
      have hlhs_eq : (∫ y : E, (-d (R y)) * LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E)) =
          -(∫ w : E, d w * LinearMap.trace ℝ E (fderiv ℝ gtilde w : E →ₗ[ℝ] E)) := by
        have h1' : (∫ y : E, (-d (R y)) * LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E)) =
            -(∫ y : E, d (R y) * LinearMap.trace ℝ E (fderiv ℝ gtilde (R y) : E →ₗ[ℝ] E)) := by
          rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [htr_eq y]; ring
        rw [h1', R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
          (fun w ↦ d w * LinearMap.trace ℝ E (fderiv ℝ gtilde w : E →ₗ[ℝ] E))]
      rw [hlhs_eq, hd_deg.2 gtilde hgtilde, ← integral_neg]
      refine setIntegral_congr_ae isClosed_sphere.measurableSet ?_
      rw [ae_restrict_iff' isClosed_sphere.measurableSet] at hDf'_ball
      filter_upwards [hDf'_ball] with z hDz hz_sp
      have hadj_z : (weakFDeriv Ω f' z).adjugate (g (f' z)) =
          -((weakFDeriv Ω f z).adjugate (gtilde (f z))) := by
        rw [hDz hz_sp, ContinuousLinearMap.adjugate_comp, ContinuousLinearMap.comp_apply, hR_adj]
        simp [f', gtilde]
      rw [hadj_z, inner_neg_left]
    · exact (R.measurePreserving.quasiMeasurePreserving.ae hd_nonpos).mono
        fun y hy ↦ neg_nonneg.2 hy
  have hqr' : IsQuasiregular K Ω f' :=
    proposition_positive_part hdim hp hK hf'_w1p hf'_bdd hwop' hdist'
  have hmem : MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f := by
    have hcomp := memW1pLoc_clm_comp hqr'.1 RL
    have heq : (fun x ↦ RL (f' x)) = f := funext fun x ↦ hR_inv (f x)
    rwa [heq] at hcomp
  have hdet_nonneg' : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f' x).det :=
    ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls
      hdim hp hf'_w1p hf'_bdd hwop'
  have hdet_nonpos : ∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0 := by
    filter_upwards [hDf'_ae, hdet_nonneg'] with x hDx hx
    have hdet_eq : (weakFDeriv Ω f' x).det = -((weakFDeriv Ω f x).det) := by
      rw [hDx]
      change LinearMap.det ((RL : E →ₗ[ℝ] E).comp (weakFDeriv Ω f x : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_comp]
      change RL.det * (weakFDeriv Ω f x).det = _
      rw [hR_det]; ring
    linarith
  have hn_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (finrank ℝ E : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : 1 ≤ finrank ℝ E))
  have hdist_qr : IsDistortionQuasiregular K Ω f :=
    ⟨hK, hmem.mono_exponent hn_ge1, Or.inr hdet_nonpos, hdist⟩
  exact isQuasiregular_iff.2 ⟨hmem, hdist_qr.isWeaklyQuasiregular (by omega : 1 ≤ finrank ℝ E)⟩

/-- **Non-vacuity witness for Proposition 1.4 (`proposition_positive_part`)**:
on `E3 := EuclideanSpace ℝ (Fin 3)` and `Ω := ⟨ball 0 1, isOpen_ball⟩`, `id : E3 → E3`
satisfies all hypotheses of `proposition_positive_part` (`p = 5 / 2`, `K = 1`), weakly
preserves orientation on balls (`IsWeaklyOrientationPreservingOnBalls`), and is `1`-quasiregular. -/
theorem proposition_positive_part_nonvacuous :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let Ω : Opens E3 := ⟨ball (0 : E3) 1, isOpen_ball⟩
    2 ≤ finrank ℝ E3 ∧
      (finrank ℝ E3 : ℝ) - 1 < (5 / 2 : ℝ) ∧
      (1 : ℝ) ≤ 1 ∧
      MemW1pLoc volume Ω (ENNReal.ofReal (5 / 2 : ℝ)) (id : E3 → E3) ∧
      (∀ s ⊆ (Ω : Set E3), IsCompact s → MemLp (id : E3 → E3) ⊤ (volume.restrict s)) ∧
      IsWeaklyOrientationPreservingOnBalls Ω (id : E3 → E3) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E3),
        ‖weakFDeriv Ω (id : E3 → E3) x‖ ^ finrank ℝ E3 ≤
          (1 : ℝ) * |(weakFDeriv Ω (id : E3 → E3) x).det|) ∧
      IsQuasiregular 1 Ω (id : E3 → E3) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω : Opens E3 := ⟨ball (0 : E3) 1, isOpen_ball⟩
  have hfin3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hdim : 2 ≤ finrank ℝ E3 := by omega
  have h1 : 1 ≤ finrank ℝ E3 := by omega
  have hp : (finrank ℝ E3 : ℝ) - 1 < (5 / 2 : ℝ) := by rw [hfin3]; norm_num
  have hloc : LocallyLipschitzOn (Ω : Set E3) (id : E3 → E3) :=
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  obtain ⟨hf_w1p, hDf_ae⟩ := hloc.memW1pLoc (q := ENNReal.ofReal (5 / 2 : ℝ))
  have hf_bdd : ∀ s ⊆ (Ω : Set E3), IsCompact s →
      MemLp (id : E3 → E3) ⊤ (volume.restrict s) := fun _ hsΩ hs ↦
    memLp_top_of_bound continuous_id.aestronglyMeasurable 1
      ((ae_restrict_mem hs.isClosed.measurableSet).mono fun y hy ↦
        (show ‖y‖ < 1 by simpa [Ω, mem_ball_zero_iff] using hsΩ hy).le)
  have hDf_id : weakFDeriv Ω (id : E3 → E3) =ᵐ[volume.restrict (Ω : Set E3)]
      fun _ ↦ ContinuousLinearMap.id ℝ E3 :=
    hDf_ae.mono fun x hx ↦ by simpa [fderiv_id] using hx
  have hwop : IsWeaklyOrientationPreservingOnBalls Ω (id : E3 → E3) := by
    intro x _
    let S_r : Set ℝ := {r : ℝ | 0 < r ∧ closedBall x r ⊆ (Ω : Set E3)}
    have hSr_ord : S_r.OrdConnected := ⟨fun _ hr₁ _ hr₂ _ hr ↦
      ⟨hr₁.1.trans_le hr.1, (closedBall_subset_closedBall hr.2).trans hr₂.2⟩⟩
    have hDf_ae_r : ∀ᵐ r ∂volume.restrict S_r,
        ∀ᵐ z ∂(Measure.euclideanHausdorffMeasure (finrank ℝ E3 - 1)).restrict (sphere x r),
          weakFDeriv Ω (id : E3 → E3) z = ContinuousLinearMap.id ℝ E3 := by
      let U_q : Set ℝ := ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ closedBall x (q : ℝ) ⊆ (Ω : Set E3)),
        Ioo (0 : ℝ) (q : ℝ)
      have hSr_sub_Uq : S_r ⊆ U_q := fun r hr ↦ by
        obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall x r).exists_thickening_subset_open
          Ω.isOpen hr.2
        obtain ⟨q, hrq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right r hε)
        refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨hr.1.trans hrq, fun z hz ↦ hthick ?_⟩, hr.1, hrq⟩⟩
        rw [mem_thickening_iff]
        by_cases hzr : ‖z - x‖ ≤ r
        · exact ⟨z, by rwa [mem_closedBall, dist_eq_norm], by simpa using hε⟩
        · push Not at hzr
          have hznorm_pos : 0 < ‖z - x‖ := hr.1.trans hzr
          refine ⟨x + (r / ‖z - x‖) • (z - x), ?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hr.1 hznorm_pos), div_mul_cancel₀ _ hznorm_pos.ne']
          · have hznorm_q : ‖z - x‖ ≤ (q : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hz
            have h1' : z - (x + (r / ‖z - x‖) • (z - x)) =
                (1 - r / ‖z - x‖) • (z - x) := by module
            have hnonneg : 0 ≤ 1 - r / ‖z - x‖ := by
              rw [sub_nonneg, div_le_one hznorm_pos]; exact hzr.le
            rw [dist_eq_norm, h1', norm_smul, Real.norm_of_nonneg hnonneg, sub_mul, one_mul,
              div_mul_cancel₀ _ hznorm_pos.ne']
            linarith
      have hUq_ae : ∀ᵐ r ∂volume.restrict U_q,
          ∀ᵐ z ∂(Measure.euclideanHausdorffMeasure (finrank ℝ E3 - 1)).restrict (sphere x r),
            weakFDeriv Ω (id : E3 → E3) z = ContinuousLinearMap.id ℝ E3 := by
        rw [ae_restrict_iff' (MeasurableSet.iUnion fun q ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)]
        have hq_all : ∀ q : ℚ, ∀ᵐ r ∂volume,
            r ∈ ⋃ (_ : 0 < (q : ℝ) ∧ closedBall x (q : ℝ) ⊆ (Ω : Set E3)),
              Ioo (0 : ℝ) (q : ℝ) →
            ∀ᵐ z ∂(Measure.euclideanHausdorffMeasure (finrank ℝ E3 - 1)).restrict (sphere x r),
              weakFDeriv Ω (id : E3 → E3) z = ContinuousLinearMap.id ℝ E3 := fun q ↦ by
          by_cases hq : 0 < (q : ℝ) ∧ closedBall x (q : ℝ) ⊆ (Ω : Set E3)
          · have hsub_meas : volume.restrict (ball x (q : ℝ)) ≤ volume.restrict (Ω : Set E3) :=
              Measure.restrict_mono (ball_subset_closedBall.trans hq.2) le_rfl
            have hball_ae : ∀ᵐ z ∂volume.restrict (ball x (q : ℝ)),
                ‖weakFDeriv Ω (id : E3 → E3) z - ContinuousLinearMap.id ℝ E3‖ ≤ 0 := by
              filter_upwards [ae_mono hsub_meas hDf_id] with z hz
              simp [hz]
            have hint_ball : IntegrableOn
                (fun z ↦ ‖weakFDeriv Ω (id : E3 → E3) z - ContinuousLinearMap.id ℝ E3‖)
                (ball x (q : ℝ)) := by
              refine (integrableOn_const (C := (0 : ℝ))
                (hs := measure_ball_lt_top.ne)).congr_fun_ae ?_
              filter_upwards [hball_ae] with z hz
              exact (le_antisymm hz (norm_nonneg _)).symm
            have hsp := ae_sphere_nonpos_of_ae_ball_nonpos hdim x hint_ball hball_ae
            rw [ae_restrict_iff' measurableSet_Ioo] at hsp
            filter_upwards [hsp] with r hr hmem
            simp only [hq, and_self, iUnion_true] at hmem
            exact (hr hmem).mono fun z hz ↦ by
              have h0 : ‖weakFDeriv Ω (id : E3 → E3) z - ContinuousLinearMap.id ℝ E3‖ = 0 :=
                le_antisymm hz (norm_nonneg _)
              exact sub_eq_zero.1 (norm_eq_zero.1 h0)
          · filter_upwards with r hmem
            simp only [hq, iUnion_of_empty, mem_empty_iff_false] at hmem
        filter_upwards [ae_all_iff.2 hq_all] with r hr hmem
        obtain ⟨q, hq_mem⟩ := mem_iUnion.1 hmem
        exact hr q hq_mem
      exact ae_mono (Measure.restrict_mono hSr_sub_Uq le_rfl) hUq_ae
    filter_upwards [ae_restrict_mem hSr_ord.measurableSet, hDf_ae_r] with r hr_set hDf_ball
    refine ⟨(ball x r).indicator (fun _ ↦ (1 : ℝ)), ⟨?_, ?_⟩, ?_⟩
    · exact (integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)
    · intro g hg
      have hlhs : ∫ y : E3, (ball x r).indicator (fun _ ↦ (1 : ℝ)) y *
          LinearMap.trace ℝ E3 (fderiv ℝ g y : E3 →ₗ[ℝ] E3) =
          ∫ y in ball x r,
            LinearMap.trace ℝ E3 (fderiv ℝ g (id y) : E3 →ₗ[ℝ] E3) * (fderiv ℝ id y).det := by
        have heq : (fun y : E3 ↦ (ball x r).indicator (fun _ ↦ (1 : ℝ)) y *
            LinearMap.trace ℝ E3 (fderiv ℝ g y : E3 →ₗ[ℝ] E3)) =
            (ball x r).indicator (fun y : E3 ↦
              LinearMap.trace ℝ E3 (fderiv ℝ g (id y) : E3 →ₗ[ℝ] E3) *
                (fderiv ℝ (id : E3 → E3) y).det) := by
          ext y
          by_cases hy : y ∈ ball x r
          · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul, fderiv_id, id_eq]
            change LinearMap.trace ℝ E3 (fderiv ℝ g y : E3 →ₗ[ℝ] E3) =
              LinearMap.trace ℝ E3 (fderiv ℝ g y : E3 →ₗ[ℝ] E3) *
                LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
            rw [LinearMap.det_id, mul_one]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
        rw [heq, integral_indicator measurableSet_ball]
      rw [hlhs, ← Sobolev.setIntegral_sphere_adjugate_eq_ball_det h1 x hr_set.1 isOpen_univ
        (subset_univ _) contDiff_id.contDiffOn hg]
      refine setIntegral_congr_ae isClosed_sphere.measurableSet ?_
      rw [ae_restrict_iff' isClosed_sphere.measurableSet] at hDf_ball
      filter_upwards [hDf_ball] with z hz_df hz_sp
      rw [hz_df hz_sp, fderiv_id]
    · exact Eventually.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hdist : ∀ᵐ x ∂volume.restrict (Ω : Set E3),
      ‖weakFDeriv Ω (id : E3 → E3) x‖ ^ finrank ℝ E3 ≤
        (1 : ℝ) * |(weakFDeriv Ω (id : E3 → E3) x).det| := by
    filter_upwards [hDf_id] with x hx
    rw [hx, ContinuousLinearMap.norm_id, one_pow]
    change 1 ≤ 1 * |LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)|
    simp
  exact ⟨hdim, hp, le_rfl, hf_w1p, hf_bdd, hwop, hdist,
    proposition_positive_part hdim hp le_rfl hf_w1p hf_bdd hwop hdist⟩

end DistributionalRegularityAndQuasiregularity

end Papers.arxiv_2605_01535
