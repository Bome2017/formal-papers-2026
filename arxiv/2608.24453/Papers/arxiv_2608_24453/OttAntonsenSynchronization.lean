module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2608_24453.OttAntonsenManifolds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Ott–Antonsen Synchronization Rates and Linearized Mean-Field Operator

Formalizes exponential convergence to synchronization on the Ott–Antonsen manifold
(`\label{conv_rate_synchro}` Part (i), including the sign erratum $\delta_{-\alpha(0)}$ vs.
$\delta_{\alpha(0)}$) and the linearized mean-field operator on $L^1(\mathbb{T})$ (`\label{App_C}`)
for the Kuramoto mean-field limit (`arXiv:2608.24453`).

Main declarations: `wassersteinEDist_oaMeasure_dirac_neg_eq`, `oaMeasure_dirac_rpow_le_of_gt_one`,
`oaMeasure_dirac_le_one`, `conv_rate_synchro_oa_gt_one`, `conv_rate_synchro_oa_one`,
`counterexample_conv_rate_synchro_i_sign`, `mflLinearOpReal`, `mflLinearOp`,
`mflLinearOp_range_le_span`, `mflLinearOp_eigenvalues`, `tendsto_oaDensity_atBot`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24453

/-- Positivity of `2 * π` for the circle `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosSync : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Convergence Rate to Synchronization and Sign Erratum -/

section ConvRateSynchro

theorem wassersteinEDist_oaMeasure_dirac_neg_eq (p : ℝ≥0∞) (α β : ℝ) :
    TauCeti.wassersteinEDist p (oaMeasure α β)
        (Measure.dirac (-α : AddCircle (2 * Real.pi))) =
      TauCeti.wassersteinEDist p (oaMeasure 0 β) (Measure.dirac 0) := by
  let f : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    fun θ ↦ θ - (α : AddCircle (2 * Real.pi))
  have hf_emb : MeasurableEmbedding f :=
    (MeasurableEquiv.subRight (α : AddCircle (2 * Real.pi))).measurableEmbedding
  have hf_iso : Isometry f :=
    Isometry.of_dist_eq fun x y ↦ dist_sub_right x y (α : AddCircle (2 * Real.pi))
  have hdir : (Measure.dirac (0 : AddCircle (2 * Real.pi))).map f =
      Measure.dirac (-α : AddCircle (2 * Real.pi)) := by
    rw [Measure.map_dirac' hf_emb.measurable 0]; simp [f]
  rw [← oaMeasure_map_sub_const α β, ← hdir]
  exact TauCeti.wassersteinEDist_map_eq hf_emb hf_iso _ _

theorem wassersteinEDist_oaMeasure_zero_dirac_rpow_le {β p : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (oaMeasure 0 β) (Measure.dirac 0)).toReal ^ p ≤
      2 * ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have : IsProbabilityMeasure (oaMeasure 0 β) := isProbabilityMeasure_oaMeasure 0 hβ0 hβ1
  have hW := wassersteinEDist_dirac_rpow_le_integral (oaMeasure 0 β) 0 hp
  let g : ℝ → ℝ := fun θ ↦ oaDensityReal 0 β θ * dist (θ : AddCircle (2 * Real.pi)) 0 ^ p
  have hg_cont : Continuous g := (continuous_oaDensityReal 0 hβ0 hβ1).mul
    ((QuotientAddGroup.continuous_mk.dist continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le)
  have hpre : ∫ θ : AddCircle (2 * Real.pi), dist θ 0 ^ p ∂(oaMeasure 0 β) =
      ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [oaMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (continuous_oaDensity 0 hβ0 hβ1).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul]
    have hcoe : (fun θ : AddCircle (2 * Real.pi) ↦
        (ENNReal.ofReal (oaDensity 0 β θ)).toReal * dist θ 0 ^ p) =
        fun θ ↦ oaDensity 0 β θ * dist θ 0 ^ p :=
      funext fun θ ↦ by rw [ENNReal.toReal_ofReal (oaDensity_nonneg 0 hβ0 hβ1 θ)]
    rw [hcoe, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
      (fun θ : AddCircle (2 * Real.pi) ↦ oaDensity 0 β θ * dist θ 0 ^ p)]
    simp only [show -Real.pi + 2 * Real.pi = Real.pi by ring, oaDensity_mk, g]
  have hdist_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, dist (θ : AddCircle (2 * Real.pi)) 0 = θ :=
    fun θ hθ ↦ by
      rw [dist_zero_right, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
        (by rw [abs_of_nonneg hθ.1, abs_of_pos Real.two_pi_pos]; linarith [hθ.2]),
        abs_of_nonneg hθ.1]
  have heq_int : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; dsimp [g]; rw [hdist_pos θ hθ, mul_comm]
  have heq_neg : ∫ θ in (0 : ℝ)..Real.pi, g (-θ) =
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hd : dist (-(θ : AddCircle (2 * Real.pi))) 0 = θ := by
        rw [dist_zero_right, norm_neg, ← dist_zero_right, hdist_pos θ hθ]
      dsimp [g]; rw [hd, oaDensityReal_neg, mul_comm]
  refine hW.trans_eq ?_
  rw [hpre, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
  have hneg := (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) g).symm
  rw [neg_zero] at hneg; rw [hneg, heq_int, heq_neg]; ring

private lemma two_mul_integral_zero_pi_oaDensityReal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    2 * ∫ θ in (0 : ℝ)..Real.pi, oaDensityReal 0 β θ = 1 := by
  have hc := continuous_oaDensityReal 0 hβ0 hβ1
  have hsp := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hc.intervalIntegrable (μ := volume) 0 Real.pi)).symm
  have hng : ∫ θ in (-Real.pi)..0, oaDensityReal 0 β θ =
      ∫ θ in (0 : ℝ)..Real.pi, oaDensityReal 0 β θ := by
    simpa only [neg_zero, oaDensityReal_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (oaDensityReal 0 β)).symm
  linarith [integral_oaDensityReal_neg_pi_pi 0 hβ0 hβ1, hsp, hng]

private lemma oa_zero_pi_integral_le_pi_rpow {β p : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : 1 ≤ p) :
    2 * ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ ≤ Real.pi ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi1 : IntervalIntegrable (fun θ ↦ θ ^ p * oaDensityReal 0 β θ) volume 0 Real.pi :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le).mul
      (continuous_oaDensityReal 0 hβ0 hβ1).continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
  have hi2 := ((continuous_oaDensityReal 0 hβ0 hβ1).const_mul (Real.pi ^ p)).intervalIntegrable
    (μ := volume) 0 Real.pi
  calc 2 * ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ
      ≤ 2 * ∫ θ in (0 : ℝ)..Real.pi, Real.pi ^ p * oaDensityReal 0 β θ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.pi_pos.le hi1 hi2
          fun _ hθ ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ.1 hθ.2 hp_pos.le)
            (oaDensityReal_nonneg 0 hβ0 hβ1 _)) zero_le_two
    _ = Real.pi ^ p := by
        rw [intervalIntegral.integral_const_mul, mul_left_comm,
          two_mul_integral_zero_pi_oaDensityReal hβ0 hβ1, mul_one]

private lemma oa_two_mul_density_le {β p : ℝ} (hβ_half : 1 / 2 ≤ β) (hβ1 : β < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    2 * (θ ^ p * oaDensityReal 0 β θ) ≤
      Real.pi * (1 - β) * (θ ^ p / ((1 - β) ^ 2 + θ ^ 2)) := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨by linarith, hθπ⟩)
  have h2pi : 2 / Real.pi ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith [Real.two_le_pi])
  have h1c : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hden_ge : (2 / Real.pi ^ 2) * ((1 - β) ^ 2 + θ ^ 2) ≤ 1 - 2 * β * Real.cos θ + β ^ 2 := by
    have h1 := mul_le_of_le_one_left (sq_nonneg (1 - β)) h2pi
    nlinarith [show 1 - 2 * β * Real.cos θ + β ^ 2 = (1 - β) ^ 2 + 2 * β * (1 - Real.cos θ)
      by ring]
  have hden_pos1 : 0 < (2 / Real.pi ^ 2) * ((1 - β) ^ 2 + θ ^ 2) :=
    mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hβ1)) (sq_nonneg θ))
  have hθp_nn : 0 ≤ θ ^ p := Real.rpow_nonneg hθ0 p
  rw [oaDensityReal_def, zero_add,
    show 2 * (θ ^ p * ((1 / (2 * Real.pi)) * ((1 - β ^ 2) / (1 - 2 * β * Real.cos θ + β ^ 2)))) =
      (1 / Real.pi) * θ ^ p * ((1 - β ^ 2) / (1 - 2 * β * Real.cos θ + β ^ 2)) by ring,
    show Real.pi * (1 - β) * (θ ^ p / ((1 - β) ^ 2 + θ ^ 2)) =
      (1 / Real.pi) * θ ^ p * ((2 * (1 - β)) / ((2 / Real.pi ^ 2) * ((1 - β) ^ 2 + θ ^ 2))) by
        field_simp [Real.pi_pos.ne']]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by nlinarith) (by nlinarith) hden_pos1 hden_ge) (by positivity)

private lemma oa_zero_pi_integral_split {β p : ℝ} (hβ_half : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hp : 1 ≤ p) :
    2 * ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ ≤
      Real.pi * (1 - β) * ((1 - β) ^ (p - 1) / (p + 1) +
        ∫ θ in (1 - β)..Real.pi, θ ^ (p - 2)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hβ0 : 0 ≤ β := by linarith
  have hβm_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hβm_lt : 1 - β < Real.pi := by linarith [Real.two_le_pi]
  let g : ℝ → ℝ := fun θ ↦ θ ^ p / ((1 - β) ^ 2 + θ ^ 2)
  have hg_cont : Continuous g :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).div (by fun_prop) fun _ ↦ by positivity
  have h2 : 2 * ∫ θ in (0 : ℝ)..Real.pi, θ ^ p * oaDensityReal 0 β θ ≤
      Real.pi * (1 - β) * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le).mul
        (continuous_oaDensityReal 0 hβ0 hβ1).continuousOn).const_mul 2).intervalIntegrable_of_Icc
        Real.pi_pos.le)
      ((hg_cont.const_mul _).intervalIntegrable _ _)
      fun _ hθ ↦ oa_two_mul_density_le hβ_half hβ1 hθ.1 hθ.2
  have hI1 : ∫ θ in (0 : ℝ)..(1 - β), g θ ≤ (1 - β) ^ (p - 1) / (p + 1) := by
    calc ∫ θ in (0 : ℝ)..(1 - β), g θ
        ≤ ∫ θ in (0 : ℝ)..(1 - β), θ ^ p / (1 - β) ^ 2 :=
          intervalIntegral.integral_mono_on hβm_pos.le (hg_cont.intervalIntegrable _ _)
            (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le).div_const
              _).intervalIntegrable_of_Icc hβm_pos.le)
            fun θ hθ ↦ div_le_div_of_nonneg_left (Real.rpow_nonneg hθ.1 p)
              (sq_pos_of_pos hβm_pos) (le_add_of_nonneg_right (sq_nonneg θ))
      _ = ((1 - β) ^ (p + 1) / (p + 1)) / (1 - β) ^ 2 := by
          rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
            Real.zero_rpow (by linarith), sub_zero]
      _ = (1 - β) ^ (p - 1) / (p + 1) := by
          rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add hβm_pos, Real.rpow_two]
          field_simp [hβm_pos.ne']
  have hI2 : ∫ θ in (1 - β)..Real.pi, g θ ≤ ∫ θ in (1 - β)..Real.pi, θ ^ (p - 2) := by
    refine intervalIntegral.integral_mono_on hβm_lt.le (hg_cont.intervalIntegrable _ _)
      ((ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦
        Or.inl (by change θ ≠ 0; linarith [hθ.1])).intervalIntegrable_of_Icc hβm_lt.le)
      fun θ hθ ↦ ?_
    have hθp : 0 < θ := lt_of_lt_of_le hβm_pos hθ.1
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hθp.le p) (sq_pos_of_pos hθp)
      (le_add_of_nonneg_left (sq_nonneg _))).trans_eq (by rw [← Real.rpow_two, ← Real.rpow_sub hθp])
  refine h2.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 (1 - β)) (hg_cont.intervalIntegrable (1 - β) Real.pi)]
  exact mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (mul_nonneg Real.pi_pos.le hβm_pos.le)

theorem oaMeasure_dirac_rpow_le_of_gt_one {p : ℝ} (hp : 1 < p) :
    ∃ C_p > 0, ∀ (α : ℝ) {β : ℝ}, 0 ≤ β → β < 1 →
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (oaMeasure α β)
        (Measure.dirac (-α : AddCircle (2 * Real.pi)))).toReal ^ p ≤ C_p * (1 - β) := by
  let C_hat := Real.pi * (1 / (p + 1) + Real.pi ^ (p - 1) / (p - 1))
  refine ⟨max (2 * Real.pi ^ p) C_hat, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro α β hβ0 hβ1; rw [wassersteinEDist_oaMeasure_dirac_neg_eq _ α β]
  have hbase := wassersteinEDist_oaMeasure_zero_dirac_rpow_le hβ0 hβ1 hp.le
  rcases le_or_gt β (1 / 2) with hβ_le | hβ_gt
  · have h1 : Real.pi ^ p ≤ 2 * Real.pi ^ p * (1 - β) := by
      nlinarith [Real.rpow_pos_of_pos Real.pi_pos p]
    exact hbase.trans ((oa_zero_pi_integral_le_pi_rpow hβ0 hβ1 hp.le).trans (h1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hβ1.le))))
  · have hβm_pos : 0 < 1 - β := sub_pos.mpr hβ1
    have h1 : (1 - β) ^ (p - 1) / (p + 1) ≤ 1 / (p + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_one hβm_pos.le (by linarith) (by linarith))
        (by linarith)
    have h2 : ∫ θ in (1 - β)..Real.pi, θ ^ (p - 2) ≤ Real.pi ^ (p - 1) / (p - 1) := by
      rw [integral_rpow (Or.inl (by linarith)), show p - 2 + 1 = p - 1 by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hβm_pos.le (p - 1)])
        (by linarith)
    have hsum := (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (mul_nonneg Real.pi_pos.le hβm_pos.le)).trans_eq (show Real.pi * (1 - β) *
        (1 / (p + 1) + Real.pi ^ (p - 1) / (p - 1)) = C_hat * (1 - β) by dsimp [C_hat]; ring)
    exact hbase.trans ((oa_zero_pi_integral_split hβ_gt.le hβ1 hp.le).trans
      (hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hβm_pos.le)))

theorem oaMeasure_dirac_le_one :
    ∃ C_1 > 0, ∀ (α : ℝ) {β : ℝ}, 0 ≤ β → β < 1 →
      (TauCeti.wassersteinEDist 1 (oaMeasure α β)
        (Measure.dirac (-α : AddCircle (2 * Real.pi)))).toReal ≤
        C_1 * (1 - β) * (1 + |Real.log (1 - β)|) := by
  refine ⟨max (2 * Real.pi) (Real.pi * (1 + Real.log Real.pi)),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro α β hβ0 hβ1; rw [wassersteinEDist_oaMeasure_dirac_neg_eq 1 α β]
  have hbase := wassersteinEDist_oaMeasure_zero_dirac_rpow_le hβ0 hβ1 le_rfl
  simp only [ENNReal.ofReal_one, Real.rpow_one] at hbase
  have hβm_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hlog_pi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
  rcases le_or_gt β (1 / 2) with hβ_le | hβ_gt
  · have hbd : 2 * ∫ θ in (0 : ℝ)..Real.pi, θ * oaDensityReal 0 β θ ≤ Real.pi := by
      simpa only [Real.rpow_one] using oa_zero_pi_integral_le_pi_rpow hβ0 hβ1 le_rfl
    have h1 : Real.pi ≤ 2 * Real.pi * (1 - β) := by nlinarith [Real.pi_pos]
    have h2 := le_mul_of_one_le_right
      (mul_nonneg (by positivity) hβm_pos.le : 0 ≤ 2 * Real.pi * (1 - β))
      (le_add_of_nonneg_right (abs_nonneg (Real.log (1 - β))))
    exact hbase.trans (hbd.trans (h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hβm_pos.le) (by positivity)))))
  · have hsp : 2 * ∫ θ in (0 : ℝ)..Real.pi, θ * oaDensityReal 0 β θ ≤
        Real.pi * (1 - β) * (1 / 2 + ∫ θ in (1 - β)..Real.pi, θ ^ (-1 : ℝ)) := by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_div, show (1 : ℝ) + 1 = 2 by ring,
        show (1 : ℝ) - 2 = -1 by ring] using oa_zero_pi_integral_split hβ_gt.le hβ1 le_rfl
    have h0not : (0 : ℝ) ∉ Set.uIcc (1 - β) Real.pi := by
      rw [Set.uIcc_of_le (by linarith [Real.two_le_pi])]; exact fun h0 ↦ by linarith [h0.1]
    have hI2 : ∫ θ in (1 - β)..Real.pi, θ ^ (-1 : ℝ) ≤ Real.log Real.pi + |Real.log (1 - β)| := by
      simp_rw [Real.rpow_neg_one]; rw [integral_inv h0not, Real.log_div Real.pi_pos.ne' hβm_pos.ne']
      linarith [neg_le_abs (Real.log (1 - β))]
    have hsum : 1 / 2 + ∫ θ in (1 - β)..Real.pi, θ ^ (-1 : ℝ) ≤
        (1 + Real.log Real.pi) * (1 + |Real.log (1 - β)|) := by
      have := abs_nonneg (Real.log (1 - β)); nlinarith
    have hfin := (mul_le_mul_of_nonneg_left hsum (mul_nonneg Real.pi_pos.le hβm_pos.le)).trans_eq
      (show Real.pi * (1 - β) * ((1 + Real.log Real.pi) * (1 + |Real.log (1 - β)|)) =
        Real.pi * (1 + Real.log Real.pi) * (1 - β) * (1 + |Real.log (1 - β)|) by ring)
    exact hbase.trans (hsp.trans (hfin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hβm_pos.le) (by positivity))))

theorem monotoneOn_mul_one_add_abs_log :
    MonotoneOn (fun x : ℝ ↦ x * (1 + |Real.log x|)) (Set.Ioi 0) := by
  let f₁ : ℝ → ℝ := fun x ↦ x * (1 - Real.log x)
  let f₂ : ℝ → ℝ := fun x ↦ x * (1 + Real.log x)
  have hf₁ : MonotoneOn f₁ (Set.Ioc 0 1) := monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (continuousOn_id.mul (continuousOn_const.sub (Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne')))
    (by rw [interior_Ioc]; exact fun x hx ↦ (differentiableAt_id.mul ((differentiableAt_const 1).sub
      (Real.differentiableAt_log hx.1.ne'))).differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx
      have hd : HasDerivAt f₁ (-Real.log x) x :=
        ((hasDerivAt_id' x).fun_mul ((Real.hasDerivAt_log hx.1.ne').const_sub 1)).congr_deriv
          (by field_simp [hx.1.ne']; ring)
      rw [hd.deriv]; exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
  have hf₂ : MonotoneOn f₂ (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (continuousOn_id.mul (continuousOn_const.add (Real.continuousOn_log.mono
      fun _ hx ↦ (zero_lt_one.trans_le hx).ne')))
    (by rw [interior_Ici]; exact fun x hx ↦ (differentiableAt_id.mul ((differentiableAt_const 1).add
      (Real.differentiableAt_log (zero_lt_one.trans hx).ne'))).differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      have hd : HasDerivAt f₂ (2 + Real.log x) x :=
        ((hasDerivAt_id' x).fun_mul
          ((Real.hasDerivAt_log (zero_lt_one.trans hx).ne').const_add 1)).congr_deriv
          (by field_simp [(zero_lt_one.trans hx).ne']; ring)
      rw [hd.deriv]; linarith [Real.log_nonneg (le_of_lt hx)])
  have heq₁ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, x * (1 + |Real.log x|) = f₁ x := fun x hx ↦ by
    rw [abs_of_nonpos (Real.log_nonpos hx.1.le hx.2)]; dsimp [f₁]; ring
  have heq₂ : ∀ x ∈ Set.Ici (1 : ℝ), x * (1 + |Real.log x|) = f₂ x := fun x hx ↦ by
    rw [abs_of_nonneg (Real.log_nonneg hx)]
  intro x hx y hy hxy; dsimp only
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [heq₁ x ⟨hx, hxy.trans hy1⟩, heq₁ y ⟨hy, hy1⟩]; exact hf₁ ⟨hx, hxy.trans hy1⟩ ⟨hy, hy1⟩ hxy
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h1 := hf₁ ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1; have h2 := hf₂ le_rfl hy1.le hy1.le
      rw [heq₁ x ⟨hx, hx1⟩, heq₂ y hy1.le]
      dsimp [f₁, f₂] at h1 h2; simp only [Real.log_one, sub_zero, add_zero] at h1 h2
      exact h1.trans h2
    · rw [heq₂ x hx1.le, heq₂ y hy1.le]; exact hf₂ hx1.le hy1.le hxy

theorem conv_rate_synchro_oa_gt_one {K p : ℝ} (hp : 1 < p) :
    ∃ C_p > 0, ∀ (α₀ : ℝ) {β₀ : ℝ}, 0 < β₀ → β₀ < 1 → ∀ (t : ℝ),
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (oaMeasure α₀ (oaBeta K β₀ t))
        (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))).toReal ^ p ≤
        C_p * ((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t) := by
  obtain ⟨C_p, hCp, hstat⟩ := oaMeasure_dirac_rpow_le_of_gt_one hp
  exact ⟨C_p, hCp, fun α₀ {β₀} hβ0 hβ1 t ↦
    (hstat α₀ (oaBeta_nonneg (K := K) hβ0.le t) (oaBeta_lt_one (K := K) hβ0.le hβ1 t)).trans
      ((mul_le_mul_of_nonneg_left (one_sub_oaBeta_le (K := K) hβ0 hβ1 t) hCp.le).trans_eq
        (by ring))⟩

theorem conv_rate_synchro_oa_one {K : ℝ} (hK : 0 < K) :
    ∃ C_1 > 0, ∀ (α₀ : ℝ) {β₀ : ℝ}, 0 < β₀ → β₀ < 1 → ∀ {t : ℝ}, 0 ≤ t →
      (TauCeti.wassersteinEDist 1 (oaMeasure α₀ (oaBeta K β₀ t))
        (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))).toReal ≤
        C_1 * ((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t) *
          (1 + |Real.log ((1 - β₀ ^ 2) / β₀ ^ 2)| + K * t) := by
  obtain ⟨C_1, hC1, hstat⟩ := oaMeasure_dirac_le_one
  refine ⟨C_1, hC1, fun α₀ {β₀} hβ0 hβ1 {t} ht ↦ ?_⟩
  have h1 := hstat α₀ (oaBeta_nonneg (K := K) hβ0.le t) (oaBeta_lt_one (K := K) hβ0.le hβ1 t)
  rw [mul_assoc] at h1
  have hbt_pos : 0 < 1 - oaBeta K β₀ t := sub_pos.mpr (oaBeta_lt_one (K := K) hβ0.le hβ1 t)
  have hratio_pos : 0 < (1 - β₀ ^ 2) / β₀ ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hβ0)
  have hy_pos : 0 < ((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t) :=
    mul_pos hratio_pos (Real.exp_pos _)
  have hmono := monotoneOn_mul_one_add_abs_log hbt_pos hy_pos (one_sub_oaBeta_le (K := K) hβ0 hβ1 t)
  dsimp only at hmono
  have hlog : |Real.log (((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t))| ≤
      |Real.log ((1 - β₀ ^ 2) / β₀ ^ 2)| + K * t := by
    rw [Real.log_mul hratio_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    exact (abs_add_le _ _).trans_eq (by rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hK.le ht)])
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : 1 + |Real.log (((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t))| ≤
      1 + |Real.log ((1 - β₀ ^ 2) / β₀ ^ 2)| + K * t) hy_pos.le
  exact h1.trans ((mul_le_mul_of_nonneg_left (hmono.trans h2) hC1.le).trans_eq (by ring))

theorem counterexample_conv_rate_synchro_i_sign {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun t ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t))
      (Measure.dirac ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))).toReal)
      atTop (𝓝 Real.pi) := by
  let q₂ : AddCircle (2 * Real.pi) := ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
  let q₁ : AddCircle (2 * Real.pi) := -q₂
  have hdist_q : dist q₁ q₂ = Real.pi := by
    rw [dist_eq_norm, show q₁ - q₂ = -((Real.pi : ℝ) : AddCircle (2 * Real.pi)) by
      dsimp [q₁, q₂]; rw [← neg_add', ← QuotientAddGroup.mk_add, add_halves], norm_neg]
    simpa [abs_of_pos Real.two_pi_pos] using AddCircle.norm_half_period_eq (2 * Real.pi)
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have htri : ∀ t : ℝ,
      |(TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) (Measure.dirac q₂)).toReal - Real.pi| ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) (Measure.dirac q₁)).toReal := fun t ↦ by
    set μ := oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)
    have hβ0 : 0 ≤ oaBeta 1 (1 / 2) t := oaBeta_nonneg (K := 1) (by norm_num) t
    have hβ1 : oaBeta 1 (1 / 2) t < 1 := oaBeta_lt_one (K := 1) (by norm_num) (by norm_num) t
    have : IsProbabilityMeasure μ := isProbabilityMeasure_oaMeasure _ hβ0 hβ1
    have hfin : ∀ q : AddCircle (2 * Real.pi),
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac q) ≠ ⊤ := fun q ↦
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        (hasFiniteMoment_oaMeasure _ _ _ hβ0 hβ1)).mp (TauCeti.hasFiniteMoment_dirac _ q)
    have h1 := TauCeti.wassersteinEDist_triangle measurable_edist hp_ge μ (Measure.dirac q₁)
      (Measure.dirac q₂)
    have h2 := TauCeti.wassersteinEDist_triangle measurable_edist hp_ge (Measure.dirac q₁) μ
      (Measure.dirac q₂)
    rw [TauCeti.wassersteinEDist_dirac_dirac (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)),
      edist_dist, hdist_q] at h1 h2
    rw [TauCeti.wassersteinEDist_comm measurable_edist _ (Measure.dirac q₁) μ] at h2
    have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin q₁, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin q₁) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal Real.pi_pos.le] at hr1
    have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin q₁, hfin q₂⟩) h2
    rw [ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_add (hfin q₁) (hfin q₂)] at hr2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨C₁, _, hbound⟩ := conv_rate_synchro_oa_one zero_lt_one
  have htend_w1 : Tendsto (fun t ↦ (TauCeti.wassersteinEDist 1
      (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) (Measure.dirac q₁)).toReal) atTop (𝓝 0) := by
    have hsum := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (C₁ * 3 * (1 + |Real.log 3|))).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (C₁ * 3))
    simp only [mul_zero, add_zero] at hsum
    have htend_rhs : Tendsto
        (fun t : ℝ ↦ C₁ * 3 * Real.exp (-1 * t) * (1 + |Real.log 3| + 1 * t)) atTop (𝓝 0) :=
      hsum.congr fun t ↦ by simp only [pow_one, Function.comp_apply, neg_mul, one_mul]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    have h := hbound (Real.pi / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ht
    rw [show (1 - (1 / 2 : ℝ) ^ 2) / (1 / 2 : ℝ) ^ 2 = 3 by norm_num] at h
    exact h
  have htend_wp : Tendsto (fun t ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) (Measure.dirac q₁)).toReal) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ Real.pi ^ (1 - 1 / p) * (TauCeti.wassersteinEDist 1
        (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) (Measure.dirac q₁)).toReal ^ (1 / p))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (div_ne_zero one_ne_zero (by linarith))
      simpa only [h0, mul_zero] using
        (tendsto_const_nhds (x := Real.pi ^ (1 - 1 / p))).mul
          (htend_w1.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) (.of_forall fun t ↦ ?_)
    have : IsProbabilityMeasure (oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) :=
      isProbabilityMeasure_oaMeasure _ (oaBeta_nonneg (K := 1) (by norm_num) t)
        (oaBeta_lt_one (K := 1) (by norm_num) (by norm_num) t)
    simpa only [ENNReal.ofReal_one] using wassersteinEDist_le_pi_mul_rpow_of_le le_rfl hp
      (μ := oaMeasure (Real.pi / 2) (oaBeta 1 (1 / 2) t)) (ν := Measure.dirac q₁)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_wp
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using htri t)

end ConvRateSynchro

/-! ### 2. Linearized Mean-Field Operator on `L¹(𝕋)` (Appendix C) -/

section AppendixC

/-- `cos` descended to the circle `AddCircle (2 * Real.pi)`. -/
noncomputable def cosAddCircle : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift
theorem cosAddCircle_def : cosAddCircle = Real.cos_periodic.lift := by rfl
@[simp] theorem cosAddCircle_mk (θ : ℝ) :
    cosAddCircle (θ : AddCircle (2 * Real.pi)) = Real.cos θ := by
  rw [cosAddCircle_def, Function.Periodic.lift_coe]

@[continuity, fun_prop] theorem continuous_cosAddCircle : Continuous cosAddCircle := by
  rw [continuous_coinduced_dom]
  change Continuous fun θ : ℝ ↦ cosAddCircle (θ : AddCircle (2 * Real.pi))
  simp_rw [cosAddCircle_mk]; exact Real.continuous_cos

theorem abs_cosAddCircle_le_one (θ : AddCircle (2 * Real.pi)) : |cosAddCircle θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => simpa [cosAddCircle_mk] using Real.abs_cos_le_one x

/-- `sin` descended to the circle `AddCircle (2 * Real.pi)`. -/
noncomputable def sinAddCircle : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
theorem sinAddCircle_def : sinAddCircle = Real.sin_periodic.lift := by rfl
@[simp] theorem sinAddCircle_mk (θ : ℝ) :
    sinAddCircle (θ : AddCircle (2 * Real.pi)) = Real.sin θ := by
  rw [sinAddCircle_def, Function.Periodic.lift_coe]

@[continuity, fun_prop] theorem continuous_sinAddCircle : Continuous sinAddCircle := by
  rw [continuous_coinduced_dom]
  change Continuous fun θ : ℝ ↦ sinAddCircle (θ : AddCircle (2 * Real.pi))
  simp_rw [sinAddCircle_mk]; exact Real.continuous_sin

theorem abs_sinAddCircle_le_one (θ : AddCircle (2 * Real.pi)) : |sinAddCircle θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => simpa [sinAddCircle_mk] using Real.abs_sin_le_one x

theorem cosAddCircle_sub (θ φ : AddCircle (2 * Real.pi)) :
    cosAddCircle (θ - φ) = cosAddCircle θ * cosAddCircle φ + sinAddCircle θ * sinAddCircle φ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => induction φ using QuotientAddGroup.induction_on with
    | H y =>
      rw [← QuotientAddGroup.mk_sub]; simp only [cosAddCircle_mk, sinAddCircle_mk, Real.cos_sub]

/-- `cos` as an element of `L¹(AddCircle (2 * Real.pi))`. -/
noncomputable def cosLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
  ContinuousMap.toLp 1 volume ℝ ⟨cosAddCircle, continuous_cosAddCircle⟩
theorem cosLp_def :
    cosLp = ContinuousMap.toLp 1 volume ℝ ⟨cosAddCircle, continuous_cosAddCircle⟩ := by rfl
theorem cosLp_ae_eq : (cosLp : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] cosAddCircle := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [cosLp_def]; exact ContinuousMap.coeFn_toLp volume ⟨cosAddCircle, continuous_cosAddCircle⟩

/-- `sin` as an element of `L¹(AddCircle (2 * Real.pi))`. -/
noncomputable def sinLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
  ContinuousMap.toLp 1 volume ℝ ⟨sinAddCircle, continuous_sinAddCircle⟩
theorem sinLp_def :
    sinLp = ContinuousMap.toLp 1 volume ℝ ⟨sinAddCircle, continuous_sinAddCircle⟩ := by rfl
theorem sinLp_ae_eq : (sinLp : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] sinAddCircle := by
  rw [sinLp_def]; exact ContinuousMap.coeFn_toLp volume ⟨sinAddCircle, continuous_sinAddCircle⟩

/-- Constant function `c` as an element of `L¹(AddCircle (2 * Real.pi))`. -/
noncomputable def constLp (c : ℝ) : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
  ContinuousMap.toLp 1 volume ℝ ⟨fun _ ↦ c, continuous_const⟩
theorem constLp_def (c : ℝ) :
    constLp c = ContinuousMap.toLp 1 volume ℝ ⟨fun _ ↦ c, continuous_const⟩ := by rfl
theorem constLp_ae_eq (c : ℝ) :
    (constLp c : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] fun _ ↦ c := by
  rw [constLp_def]; exact ContinuousMap.coeFn_toLp volume ⟨fun _ ↦ c, continuous_const⟩

private lemma sin_four_pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
  simpa [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring] using
    Real.sin_nat_mul_pi 4

private lemma integral_cosAddCircle_sq :
    ∫ φ : AddCircle (2 * Real.pi), cosAddCircle φ * cosAddCircle φ ∂volume = Real.pi := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun φ ↦ cosAddCircle φ * cosAddCircle φ), zero_add]
  simp_rw [cosAddCircle_mk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ (((hasDerivAt_id' θ).div_const 2).fun_add
      (by simpa using (((hasDerivAt_id' θ).const_mul 2).sin).div_const 4)).congr_deriv
      (by rw [Real.cos_two_mul]; ring))
    ((by fun_prop : Continuous fun x ↦ Real.cos x * Real.cos x).intervalIntegrable _ _)]
  simp [sin_four_pi]

private lemma integral_sinAddCircle_sq :
    ∫ φ : AddCircle (2 * Real.pi), sinAddCircle φ * sinAddCircle φ ∂volume = Real.pi := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun φ ↦ sinAddCircle φ * sinAddCircle φ), zero_add]
  simp_rw [sinAddCircle_mk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ (((hasDerivAt_id' θ).div_const 2).fun_sub
      (by simpa using (((hasDerivAt_id' θ).const_mul 2).sin).div_const 4)).congr_deriv
      (by linarith [Real.cos_two_mul θ, Real.cos_sq_add_sin_sq θ]))
    ((by fun_prop : Continuous fun x ↦ Real.sin x * Real.sin x).intervalIntegrable _ _)]
  simp [sin_four_pi]

private lemma integral_cosAddCircle_mul_sinAddCircle :
    ∫ φ : AddCircle (2 * Real.pi), cosAddCircle φ * sinAddCircle φ ∂volume = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun φ ↦ cosAddCircle φ * sinAddCircle φ), zero_add]
  simp_rw [cosAddCircle_mk, sinAddCircle_mk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ (((Real.hasDerivAt_cos θ).pow 2).neg.div_const 2).congr_deriv (by ring))
    ((by fun_prop : Continuous fun x ↦ Real.cos x * Real.sin x).intervalIntegrable _ _)]; simp

private lemma integral_cosAddCircle :
    ∫ φ : AddCircle (2 * Real.pi), cosAddCircle φ ∂volume = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 cosAddCircle, zero_add]
  simp_rw [cosAddCircle_mk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
    (Real.continuous_cos.intervalIntegrable _ _)]; simp

private lemma integral_sinAddCircle :
    ∫ φ : AddCircle (2 * Real.pi), sinAddCircle φ ∂volume = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 sinAddCircle, zero_add]
  simp_rw [sinAddCircle_mk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).neg.congr_deriv (neg_neg _))
    (Real.continuous_sin.intervalIntegrable _ _)]; simp

theorem cosLp_ne_zero : cosLp ≠ 0 := fun h ↦ by
  have hz : ∫ φ : AddCircle (2 * Real.pi), cosAddCircle φ * cosAddCircle φ ∂volume = 0 :=
    (integral_congr_ae ((cosLp_ae_eq.symm.trans (h ▸ Lp.coeFn_zero ℝ 1 volume)).mono
      fun φ (hφ : cosAddCircle φ = 0) ↦
        show cosAddCircle φ * cosAddCircle φ = 0 by simp [hφ])).trans (integral_zero _ ℝ)
  linarith [integral_cosAddCircle_sq, Real.pi_pos]

theorem sinLp_ne_zero : sinLp ≠ 0 := fun h ↦ by
  have hz : ∫ φ : AddCircle (2 * Real.pi), sinAddCircle φ * sinAddCircle φ ∂volume = 0 :=
    (integral_congr_ae ((sinLp_ae_eq.symm.trans (h ▸ Lp.coeFn_zero ℝ 1 volume)).mono
      fun φ (hφ : sinAddCircle φ = 0) ↦
        show sinAddCircle φ * sinAddCircle φ = 0 by simp [hφ])).trans (integral_zero _ ℝ)
  linarith [integral_sinAddCircle_sq, Real.pi_pos]

theorem constLp_one_ne_zero : constLp 1 ≠ 0 := fun h ↦ by
  have hz : ∫ _ : AddCircle (2 * Real.pi), (1 : ℝ) ∂volume = 0 := by
    rw [integral_congr_ae ((constLp_ae_eq 1).symm.trans (h ▸ Lp.coeFn_zero ℝ 1 volume))]; simp
  linarith [integral_const_one_addCircle, Real.two_pi_pos]

/-- Pointwise linearized mean-field operator `L_{1/(2π)} f (θ)` on `AddCircle (2 * Real.pi)`. -/
noncomputable def mflLinearOpReal (K : ℝ) (f : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  (K / (2 * Real.pi)) * ∫ φ : AddCircle (2 * Real.pi), cosAddCircle (θ - φ) * f φ ∂volume

theorem mflLinearOpReal_def (K : ℝ) (f : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : mflLinearOpReal K f θ =
    (K / (2 * Real.pi)) * ∫ φ : AddCircle (2 * Real.pi), cosAddCircle (θ - φ) * f φ ∂volume := by
  rfl

theorem mflLinearOpReal_eq (K : ℝ) {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (volume : Measure (AddCircle (2 * Real.pi))))
    (θ : AddCircle (2 * Real.pi)) :
    mflLinearOpReal K f θ =
      cosAddCircle θ * ((K / (2 * Real.pi)) * ∫ φ, cosAddCircle φ * f φ ∂volume) +
        sinAddCircle θ * ((K / (2 * Real.pi)) * ∫ φ, sinAddCircle φ * f φ ∂volume) := by
  rw [mflLinearOpReal_def, show (fun φ ↦ cosAddCircle (θ - φ) * f φ) = fun φ ↦
      cosAddCircle θ * (cosAddCircle φ * f φ) + sinAddCircle θ * (sinAddCircle φ * f φ) by
        ext φ; rw [cosAddCircle_sub]; ring,
    integral_add
      ((hf.bdd_mul continuous_cosAddCircle.aestronglyMeasurable
        (.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using abs_cosAddCircle_le_one φ)).const_mul
        _)
      ((hf.bdd_mul continuous_sinAddCircle.aestronglyMeasurable
        (.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using abs_sinAddCircle_le_one φ)).const_mul
        _),
    integral_const_mul, integral_const_mul]; ring

theorem trigFunctional_integrable (g : AddCircle (2 * Real.pi) → ℝ) (hg_cont : Continuous g)
    (hg_bdd : ∀ θ, |g θ| ≤ 1) (f : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    Integrable (fun φ ↦ g φ * f φ) volume :=
  ((Lp.memLp f).integrable le_rfl).bdd_mul hg_cont.aestronglyMeasurable
    (.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using hg_bdd φ)

theorem trigFunctional_map_add (g : AddCircle (2 * Real.pi) → ℝ) (hg_cont : Continuous g)
    (hg_bdd : ∀ θ, |g θ| ≤ 1) (f₁ f₂ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ∫ φ, g φ * (f₁ + f₂ : Lp ℝ 1 volume) φ ∂volume =
      ∫ φ, g φ * f₁ φ ∂volume + ∫ φ, g φ * f₂ φ ∂volume := by
  have hae : (fun φ ↦ g φ * (f₁ + f₂ : Lp ℝ 1 volume) φ) =ᵐ[volume]
      fun φ ↦ g φ * f₁ φ + g φ * f₂ φ :=
    (Lp.coeFn_add f₁ f₂).mono fun φ hφ ↦ by simp only [hφ, Pi.add_apply, mul_add]
  rw [integral_congr_ae hae, integral_add (trigFunctional_integrable g hg_cont hg_bdd f₁)
    (trigFunctional_integrable g hg_cont hg_bdd f₂)]

theorem trigFunctional_map_smul (g : AddCircle (2 * Real.pi) → ℝ)
    (c : ℝ) (f : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ∫ φ, g φ * (c • f : Lp ℝ 1 volume) φ ∂volume = (RingHom.id ℝ) c • ∫ φ, g φ * f φ ∂volume := by
  have hae : (fun φ ↦ g φ * (c • f : Lp ℝ 1 volume) φ) =ᵐ[volume] fun φ ↦ c * (g φ * f φ) :=
    (Lp.coeFn_smul c f).mono fun φ hφ ↦ by simp only [hφ, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]

theorem trigFunctional_norm_le (g : AddCircle (2 * Real.pi) → ℝ) (hg_cont : Continuous g)
    (hg_bdd : ∀ θ, |g θ| ≤ 1) (f : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ‖∫ φ, g φ * f φ ∂volume‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Real.norm_eq_abs]
  have hint : Integrable (fun φ ↦ ‖(f : AddCircle (2 * Real.pi) → ℝ) φ‖) volume :=
    ((Lp.memLp f).integrable le_rfl).norm
  have hnorm : ∫ φ, ‖(f : AddCircle (2 * Real.pi) → ℝ) φ‖ ∂volume = ‖f‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    simp_rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (trigFunctional_integrable g hg_cont hg_bdd f).abs hint fun φ ↦ ?_).trans_eq hnorm)
  rw [abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) (hg_bdd φ)

/-- Continuous linear functional `f ↦ ∫ φ, g φ * f φ` on `L¹(AddCircle (2 * π))` for bounded
continuous `g`. -/
noncomputable def trigFunctional (g : AddCircle (2 * Real.pi) → ℝ)
    (hg_cont : Continuous g) (hg_bdd : ∀ θ, |g θ| ≤ 1) :
    Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ φ, g φ * f φ ∂volume
      map_add' := trigFunctional_map_add g hg_cont hg_bdd
      map_smul' := trigFunctional_map_smul g }
    1 (trigFunctional_norm_le g hg_cont hg_bdd)

theorem trigFunctional_def (g : AddCircle (2 * Real.pi) → ℝ)
    (hg_cont : Continuous g) (hg_bdd : ∀ θ, |g θ| ≤ 1) :
    trigFunctional g hg_cont hg_bdd =
      LinearMap.mkContinuous
        { toFun := fun f ↦ ∫ φ, g φ * f φ ∂volume
          map_add' := trigFunctional_map_add g hg_cont hg_bdd
          map_smul' := trigFunctional_map_smul g }
        1 (trigFunctional_norm_le g hg_cont hg_bdd) := by rfl

@[simp] theorem trigFunctional_apply (g : AddCircle (2 * Real.pi) → ℝ)
    (hg_cont : Continuous g) (hg_bdd : ∀ θ, |g θ| ≤ 1) (f : Lp ℝ 1 volume) :
    trigFunctional g hg_cont hg_bdd f = ∫ φ, g φ * f φ ∂volume := by rfl

/-- The linearized mean-field operator `L_{1/(2π)}` as a continuous linear operator on `L¹(𝕋)`. -/
noncomputable def mflLinearOp (K : ℝ) :
    Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) →L[ℝ]
      Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
  ((K / (2 * Real.pi)) •
      trigFunctional cosAddCircle continuous_cosAddCircle abs_cosAddCircle_le_one).smulRight cosLp +
    ((K / (2 * Real.pi)) •
      trigFunctional sinAddCircle continuous_sinAddCircle abs_sinAddCircle_le_one).smulRight sinLp

theorem mflLinearOp_def (K : ℝ) : mflLinearOp K =
    ((K / (2 * Real.pi)) •
        trigFunctional cosAddCircle continuous_cosAddCircle abs_cosAddCircle_le_one).smulRight
        cosLp +
      ((K / (2 * Real.pi)) •
        trigFunctional sinAddCircle continuous_sinAddCircle abs_sinAddCircle_le_one).smulRight
        sinLp := by rfl

theorem mflLinearOp_apply (K : ℝ) (f : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    mflLinearOp K f =
      ((K / (2 * Real.pi)) * ∫ φ, cosAddCircle φ * f φ ∂volume) • cosLp +
        ((K / (2 * Real.pi)) * ∫ φ, sinAddCircle φ * f φ ∂volume) • sinLp := by
  rw [mflLinearOp_def]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    trigFunctional_apply]

theorem mflLinearOp_ae_eq (K : ℝ) (f : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (mflLinearOp K f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] mflLinearOpReal K f := by
  rw [mflLinearOp_apply]
  filter_upwards [Lp.coeFn_add
      (((K / (2 * Real.pi)) * ∫ φ, cosAddCircle φ * f φ ∂volume) • cosLp)
      (((K / (2 * Real.pi)) * ∫ φ, sinAddCircle φ * f φ ∂volume) • sinLp),
    Lp.coeFn_smul ((K / (2 * Real.pi)) * ∫ φ, cosAddCircle φ * f φ ∂volume) cosLp,
    Lp.coeFn_smul ((K / (2 * Real.pi)) * ∫ φ, sinAddCircle φ * f φ ∂volume) sinLp,
    cosLp_ae_eq, sinLp_ae_eq] with θ hθ1 hθ2 hθ3 hθc hθs
  rw [hθ1, Pi.add_apply, hθ2, hθ3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hθc, hθs, mflLinearOpReal_eq K ((Lp.memLp f).integrable le_rfl) θ]; ring

theorem mflLinearOp_range_le_span (K : ℝ) :
    LinearMap.range (mflLinearOp K).toLinearMap ≤ Submodule.span ℝ ({cosLp, sinLp} : Set _) := by
  rintro _ ⟨f, rfl⟩; change mflLinearOp K f ∈ Submodule.span ℝ ({cosLp, sinLp} : Set _)
  rw [mflLinearOp_apply]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

@[simp] theorem mflLinearOp_cos (K : ℝ) : mflLinearOp K cosLp = (K / 2) • cosLp := by
  rw [mflLinearOp_apply]
  have hc := (integral_congr_ae (cosLp_ae_eq.mono fun φ hφ ↦
    congrArg (cosAddCircle φ * ·) hφ)).trans integral_cosAddCircle_sq
  have hs := (integral_congr_ae (cosLp_ae_eq.mono fun φ hφ ↦
    show sinAddCircle φ * (cosLp : AddCircle (2 * Real.pi) → ℝ) φ =
      cosAddCircle φ * sinAddCircle φ by rw [hφ, mul_comm])).trans
    integral_cosAddCircle_mul_sinAddCircle
  rw [hc, hs, mul_zero, zero_smul, add_zero]; congr 1; field_simp [Real.pi_pos.ne']

@[simp] theorem mflLinearOp_sin (K : ℝ) : mflLinearOp K sinLp = (K / 2) • sinLp := by
  rw [mflLinearOp_apply]
  have hc := (integral_congr_ae (sinLp_ae_eq.mono fun φ hφ ↦
    congrArg (cosAddCircle φ * ·) hφ)).trans integral_cosAddCircle_mul_sinAddCircle
  have hs := (integral_congr_ae (sinLp_ae_eq.mono fun φ hφ ↦
    congrArg (sinAddCircle φ * ·) hφ)).trans integral_sinAddCircle_sq
  rw [hc, hs, mul_zero, zero_smul, zero_add]; congr 1; field_simp [Real.pi_pos.ne']

@[simp] theorem mflLinearOp_const (K c : ℝ) : mflLinearOp K (constLp c) = 0 := by
  rw [mflLinearOp_apply]
  have hc : ∫ φ, cosAddCircle φ * (constLp c : AddCircle (2 * Real.pi) → ℝ) φ ∂volume = 0 := by
    rw [integral_congr_ae ((constLp_ae_eq c).mono fun φ hφ ↦
      show cosAddCircle φ * (constLp c : AddCircle (2 * Real.pi) → ℝ) φ = c * cosAddCircle φ by
        rw [hφ, mul_comm]), integral_const_mul, integral_cosAddCircle, mul_zero]
  have hs : ∫ φ, sinAddCircle φ * (constLp c : AddCircle (2 * Real.pi) → ℝ) φ ∂volume = 0 := by
    rw [integral_congr_ae ((constLp_ae_eq c).mono fun φ hφ ↦
      show sinAddCircle φ * (constLp c : AddCircle (2 * Real.pi) → ℝ) φ = c * sinAddCircle φ by
        rw [hφ, mul_comm]), integral_const_mul, integral_sinAddCircle, mul_zero]
  simp [hc, hs]

theorem mflLinearOp_eigenvalues (K μ : ℝ) :
    Module.End.HasEigenvalue (mflLinearOp K).toLinearMap μ ↔ μ = 0 ∨ μ = K / 2 := by
  constructor
  · intro h; obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hf
    rcases hf with ⟨hf_eq, hf_ne⟩; change mflLinearOp K f = μ • f at hf_eq
    by_cases hμ : μ = 0
    · exact Or.inl hμ
    · right
      have hmem : f ∈ Submodule.span ℝ ({cosLp, sinLp} : Set _) := by
        rw [show f = μ⁻¹ • mflLinearOp K f by rw [hf_eq, smul_smul, inv_mul_cancel₀ hμ, one_smul]]
        exact Submodule.smul_mem _ _ (mflLinearOp_range_le_span K ⟨f, rfl⟩)
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
      have hL : mflLinearOp K f = (K / 2) • f := by
        rw [← hab, map_add, map_smul, map_smul, mflLinearOp_cos, mflLinearOp_sin, smul_comm a,
          smul_comm b, ← smul_add]
      exact (smul_eq_zero.mp (by rw [sub_smul, ← hf_eq, ← hL, sub_self] :
        (μ - K / 2) • f = 0)).elim sub_eq_zero.mp (fun h0 ↦ False.elim (hf_ne h0))
  · rintro (rfl | rfl)
    · refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, constLp_one_ne_zero⟩
      rw [Module.End.mem_eigenspace_iff]; change mflLinearOp K (constLp 1) = (0 : ℝ) • constLp 1
      rw [mflLinearOp_const, zero_smul]
    · refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, cosLp_ne_zero⟩
      rw [Module.End.mem_eigenspace_iff]; exact mflLinearOp_cos K

theorem tendsto_oaDensity_atBot {K : ℝ} (hK : 0 < K) (α₀ : ℝ) {β₀ : ℝ} (hβ0 : 0 ≤ β₀)
    (hβ1 : β₀ < 1) :
    Tendsto (fun t ↦ ∫ θ : AddCircle (2 * Real.pi),
      |oaDensity α₀ (oaBeta K β₀ t) θ - (2 * Real.pi)⁻¹| ∂volume) atBot (𝓝 0) := by
  have hβ_lim := tendsto_oaBeta_atBot hK hβ0 hβ1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hβ_lim.const_mul 16)
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (Eventually.mono (hβ_lim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) fun t ht ↦ ?_)
  have hb0 := oaBeta_nonneg (K := K) hβ0 t; have hb1 := oaBeta_lt_one (K := K) hβ0 hβ1 t
  have hpt : ∀ θ : AddCircle (2 * Real.pi),
      |oaDensity α₀ (oaBeta K β₀ t) θ - (2 * Real.pi)⁻¹| ≤ (8 / Real.pi) * oaBeta K β₀ t := by
    intro θ; induction θ using QuotientAddGroup.induction_on with
    | H x =>
      rw [oaDensity_mk, oaDensityReal_def]; set b := oaBeta K β₀ t
      have hden_ge : (1 / 4 : ℝ) ≤ 1 - 2 * b * Real.cos (α₀ + x) + b ^ 2 := by
        have : b ≤ 1 / 2 := ht
        nlinarith [Real.cos_le_one (α₀ + x)]
      have hden_pos : 0 < 1 - 2 * b * Real.cos (α₀ + x) + b ^ 2 := by linarith
      rw [show (1 / (2 * Real.pi)) * ((1 - b ^ 2) / (1 - 2 * b * Real.cos (α₀ + x) + b ^ 2)) -
          (2 * Real.pi)⁻¹ = (2 * b * (Real.cos (α₀ + x) - b)) /
            (2 * Real.pi * (1 - 2 * b * Real.cos (α₀ + x) + b ^ 2)) by
          field_simp [Real.two_pi_pos.ne', hden_pos.ne']; ring,
        abs_div, abs_of_pos (mul_pos Real.two_pi_pos hden_pos)]
      have hnum : |2 * b * (Real.cos (α₀ + x) - b)| ≤ 4 * b := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hb0]
        have := abs_sub (Real.cos (α₀ + x)) b; have := Real.abs_cos_le_one (α₀ + x)
        have : |b| = b := abs_of_nonneg hb0; nlinarith
      exact (div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul_of_nonneg_left hden_ge Real.two_pi_pos.le)).trans_eq
        (by field_simp [Real.pi_pos.ne']; ring)
  refine (integral_mono ((integrable_oaDensity α₀ hb0 hb1).sub (integrable_const _)).abs
    (integrable_const _) hpt).trans_eq ?_
  rw [show (fun _ : AddCircle (2 * Real.pi) ↦ (8 / Real.pi) * oaBeta K β₀ t) =
      fun _ ↦ ((8 / Real.pi) * oaBeta K β₀ t) * 1 by ext; ring,
    integral_const_mul, integral_const_one_addCircle]
  field_simp [Real.pi_pos.ne']; ring

end AppendixC

end Papers.arxiv_2608_24453
