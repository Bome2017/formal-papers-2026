module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_34613.AnisotropicFlow
public import Papers.arxiv_2609_34613.LocationScaleFlow
public import Papers.arxiv_2609_34613.VarianceBound

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2609_34613.PoincareGeodesicFlow
import TauCeti.Probability.Density

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

Counterexamples and repaired non-vacuity witnesses for the five mathematical errata in Zeyuan Yu,
Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale Families*
(`arXiv:2609.34613v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
covering `prop:minengy`, `lem:frmetric`, the `σ_min → 0⁺` sinusoidal limit (`pgFM_arXiv.tex`),
`anisotropic_geodesic.tex`, and `thm:CFMbound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Interval

/-! ### Erratum 1: Missing Variance Scale Factor in `prop:minengy` -/

section ErratumMinEnergy

private lemma ot_energy_witness {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℝ}
    (hq : 0 < q) (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    euclideanFlowEnergy
        (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t) q)
        (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) =
      ‖μ₁ - μ₀‖ ^ 2 +
        (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * |σ₁ - σ₀| ^ 2 :=
  (isoExpPower_minEnergy (μ := otInterpolantLoc μ₀ μ₁) (σ := otInterpolantScale σ₀ σ₁)
    (μ₀ := μ₀) (μ₁ := μ₁) (σ₀ := σ₀) (σ₁ := σ₁) hq
    (by rw [otInterpolantLoc_def]; fun_prop) (by rw [otInterpolantScale_def]; fun_prop)
    (fun t ht ↦ by
      rw [otInterpolantScale_apply]
      rcases eq_or_lt_of_le ht.1 with rfl | _ <;> nlinarith [ht.2, hσ₀, hσ₁])
    (by simp) (by simp) (by simp) (by simp)).2.1

/-- Counterexample to the unscaled energy claim in `prop:minengy` (`d = 1, q = 1, μ₀ = μ₁ = 0`,
`σ₀ = 1, σ₁ = 1 / 2`): minimal kinetic energy is `2 ≠ 1 / 4`. -/
theorem erratum_prop_minengy_unscaled_false :
    let μ₀ : EuclideanSpace ℝ (Fin 1) := 0; let μ₁ : EuclideanSpace ℝ (Fin 1) := 0
    let σ₀ : ℝ := 1; let σ₁ : ℝ := 1 / 2
    ContDiffOn ℝ 1 (otInterpolantLoc μ₀ μ₁) (Icc 0 1) ∧
      ContDiffOn ℝ 1 (otInterpolantScale σ₀ σ₁) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < otInterpolantScale σ₀ σ₁ t) ∧
      otInterpolantLoc μ₀ μ₁ 0 = μ₀ ∧ otInterpolantLoc μ₀ μ₁ 1 = μ₁ ∧
      otInterpolantScale σ₀ σ₁ 0 = σ₀ ∧ otInterpolantScale σ₀ σ₁ 1 = σ₁ ∧
      (∀ (μ : ℝ → EuclideanSpace ℝ (Fin 1)) (σ : ℝ → ℝ),
        ContDiffOn ℝ 1 μ (Icc 0 1) → ContDiffOn ℝ 1 σ (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t) → μ 0 = μ₀ → μ 1 = μ₁ → σ 0 = σ₀ → σ 1 = σ₁ →
        euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t)
            (otInterpolantScale σ₀ σ₁ t) 1)
          (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) ≤
          euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (μ t) (σ t) 1)
            (locationScaleVectorField μ σ)) ∧
      euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t)
          (otInterpolantScale σ₀ σ₁ t) 1)
        (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) = 2 ∧
      ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card (Fin 1) : ℝ) * |σ₁ - σ₀| ^ 2 = 1 / 4 ∧
      euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t)
          (otInterpolantScale σ₀ σ₁ t) 1)
        (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) ≠
        ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card (Fin 1) : ℝ) * |σ₁ - σ₀| ^ 2 := by
  intro μ₀ μ₁ σ₀ σ₁
  have hc := isoExpPower_minEnergy_counterexample_q_one
  refine ⟨by rw [otInterpolantLoc_def]; fun_prop, by rw [otInterpolantScale_def]; fun_prop,
    fun t ht ↦ by rw [otInterpolantScale_apply]; dsimp only [σ₀, σ₁]; nlinarith [ht.1, ht.2],
    by simp, by simp, by simp, by simp, fun μ σ hμ hσ hpos h0 h1 hs0 hs1 ↦ ?_,
    hc.1, hc.2.1, hc.2.2⟩
  have hmin := isoExpPower_minEnergy (ι := Fin 1) (q := 1) zero_lt_one hμ hσ hpos h0 h1 hs0 hs1
  exact hmin.2.1.le.trans hmin.1

/-- Non-vacuity witness for the repaired `prop:minengy` at `(1, 1)` (`expPowerVarScale 1 1 = 8`)
and `(2, 2)`. -/
theorem erratum_prop_minengy_repair_witness :
    let μ₀₁ : EuclideanSpace ℝ (Fin 1) := 0
    let μ₁₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let σ₀₁ : ℝ := 1; let σ₁₁ : ℝ := 1 / 2
    let μ₀₂ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₁₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let σ₀₂ : ℝ := 1; let σ₁₂ : ℝ := 2
    (expPowerVarScale 1 1 = 8 ∧
      euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀₁ μ₁₁ t)
          (otInterpolantScale σ₀₁ σ₁₁ t) 1)
        (locationScaleVectorField (otInterpolantLoc μ₀₁ μ₁₁) (otInterpolantScale σ₀₁ σ₁₁)) =
        ‖μ₁₁ - μ₀₁‖ ^ 2 +
          (Fintype.card (Fin 1) : ℝ) * expPowerVarScale (Fintype.card (Fin 1)) 1 *
            |σ₁₁ - σ₀₁| ^ 2) ∧
      euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀₂ μ₁₂ t)
          (otInterpolantScale σ₀₂ σ₁₂ t) 2)
        (locationScaleVectorField (otInterpolantLoc μ₀₂ μ₁₂) (otInterpolantScale σ₀₂ σ₁₂)) =
        ‖μ₁₂ - μ₀₂‖ ^ 2 + (Fintype.card (Fin 2) : ℝ) * |σ₁₂ - σ₀₂| ^ 2 := by
  intro μ₀₁ μ₁₁ σ₀₁ σ₁₁ μ₀₂ μ₁₂ σ₀₂ σ₁₂
  have h1 := ot_energy_witness zero_lt_one μ₀₁ μ₁₁ zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := ot_energy_witness zero_lt_two μ₀₂ μ₁₂ zero_lt_one zero_lt_two
  rw [expPowerVarScale_two Fintype.card_pos, mul_one] at h2
  exact ⟨⟨expPowerVarScale_one_one, h1⟩, h2⟩

end ErratumMinEnergy

/-! ### Erratum 2: Missing Dimension-Shape Condition `((d - 2) / q + 2) > 0` in `lem:frmetric` -/

section ErratumFisherMetric

private def finOneIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  norm_map' _ := by simp [PiLp.norm_single]

/-- Counterexample to `lem:frmetric` at `(d, q) = (1, 1 / 2)`: squared location score is not
integrable under `isoExpPowerMeasure 0 1 (1 / 2)` and `expPowerFisherLocConst 1 (1 / 2) = 0`. -/
theorem erratum_lem_frmetric_score_not_integrable
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ¬ Integrable (fun x ↦ ‖expPowerScoreLoc e 0 1 (1 / 2) x‖ ^ 2)
        (isoExpPowerMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 (1 / 2)) ∧
      expPowerFisherLocConst 1 (1 / 2) = 0 := by
  refine ⟨fun hint ↦ ?_, expPowerFisherLocConst_fin_one_threshold_witness.2⟩
  rw [isoExpPowerMeasure_def, one_pow, one_smul, integrable_expPowerMeasure_iff] at hint
  have hcomp : Integrable (fun t : ℝ ↦ expPowerPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)
      (finOneIso t) * ‖expPowerScoreLoc e 0 1 (1 / 2) (finOneIso t)‖ ^ 2) volume := by
    simpa [Function.comp_def, smul_eq_mul] using (finOneIso.measurePreserving.integrable_comp_emb
      finOneIso.toHomeomorph.measurableEmbedding (g := fun x ↦
        expPowerPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) x •
          ‖expPowerScoreLoc e 0 1 (1 / 2) x‖ ^ 2)).mpr hint
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  set c₀ : ℝ := expPowerNormConst (Fintype.card (Fin 1)) (1 / 2) * Real.exp (-(1 / 2))
  have hc₀_pos : 0 < c₀ := mul_pos (expPowerNormConst_pos Fintype.card_pos hq) (Real.exp_pos _)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, (c₀ / 16) * t⁻¹ ≤
      expPowerPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (finOneIso t) *
        ‖expPowerScoreLoc e 0 1 (1 / 2) (finOneIso t)‖ ^ 2 := fun t ht ↦ by
    have hnorm : ‖finOneIso t‖ = t := by
      rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos ht.1]
    have hpdf : c₀ ≤ expPowerPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (finOneIso t) := by
      rw [expPowerPDFReal_zero_one hq, hnorm]
      have hrp : t ^ (1 / 2 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (expPowerNormConst_pos Fintype.card_pos hq).le
    have hscore : ‖expPowerScoreLoc e 0 1 (1 / 2) (finOneIso t)‖ ^ 2 = (1 / 16 : ℝ) * t⁻¹ := by
      have hrpow : (t ^ (1 / 2 - 1 : ℝ)) ^ 2 = t⁻¹ := by
        rw [sq, ← Real.rpow_add ht.1, show (1 / 2 - 1 : ℝ) + (1 / 2 - 1) = -1 by norm_num,
          Real.rpow_neg_one]
      rw [expPowerScoreLoc_def, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp (TauCeti.sphereDirection e (finOneIso t - 0)).2, mul_one,
        sq_abs, sub_zero, hnorm, div_one, mul_pow, hrpow]; ring
    rw [hscore, show c₀ / 16 * t⁻¹ = c₀ * ((1 / 16 : ℝ) * t⁻¹) by ring]
    exact mul_le_mul_of_nonneg_right hpdf (mul_nonneg (by norm_num) (inv_pos.mpr ht.1).le)
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo 0 1) volume := by
    refine (hcomp.integrableOn.const_mul (16 / c₀)).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.1.le)]
    exact (le_of_eq (by field_simp [hc₀_pos.ne'])).trans
      (mul_le_mul_of_nonneg_left (hbound t ht) (by positivity))
  have hII := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hII; exact hII.elim zero_ne_one (fun h ↦ h Set.left_mem_uIcc)

/-- Negative location Fisher constant witness in `d = 1` at `q = 2 / 5 < 1 / 2`. -/
theorem erratum_lem_frmetric_neg_const_witness : expPowerFisherLocConst 1 (2 / 5) < 0 := by
  rw [expPowerFisherLocConst_one, show (2 : ℝ) - 1 / (2 / 5) = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h := Real.Gamma_add_one (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (by norm_num))
    (div_neg_of_neg_of_pos (by linarith) (Real.Gamma_pos_of_pos (by norm_num)))

/-- Non-vacuity witness for the repaired Lemma `lem:frmetric` at `(1, 1)` and `(2, 1)`. -/
theorem erratum_lem_frmetric_repair_witness
    (e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (e₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (∀ u v : EuclideanSpace ℝ (Fin 1) × ℝ,
      ∫ x, (⟪u.1, expPowerScoreLoc e₁ 0 1 1 x⟫ +
            u.2 * expPowerScoreScale (Fintype.card (Fin 1)) 0 1 1 x) *
          (⟪v.1, expPowerScoreLoc e₁ 0 1 1 x⟫ +
            v.2 * expPowerScoreScale (Fintype.card (Fin 1)) 0 1 1 x)
          ∂(isoExpPowerMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 1) =
        (expPowerFisherLocConst (Fintype.card (Fin 1)) 1 * ⟪u.1, v.1⟫ +
          expPowerFisherScaleConst (Fintype.card (Fin 1)) 1 * (u.2 * v.2)) / 1 ^ 2) ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2) × ℝ,
        ∫ x, (⟪u.1, expPowerScoreLoc e₂ 0 1 1 x⟫ +
              u.2 * expPowerScoreScale (Fintype.card (Fin 2)) 0 1 1 x) *
            (⟪v.1, expPowerScoreLoc e₂ 0 1 1 x⟫ +
              v.2 * expPowerScoreScale (Fintype.card (Fin 2)) 0 1 1 x)
            ∂(isoExpPowerMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1 1) =
          (expPowerFisherLocConst (Fintype.card (Fin 2)) 1 * ⟪u.1, v.1⟫ +
            expPowerFisherScaleConst (Fintype.card (Fin 2)) 1 * (u.2 * v.2)) / 1 ^ 2) :=
  ⟨(isoExpPower_fisherRao_metric e₁ 0 zero_lt_one zero_lt_one (by simp)).2.1,
    (isoExpPower_fisherRao_metric_of_two_le (by simp) e₂ 0 zero_lt_one zero_lt_one).2.1⟩

end ErratumFisherMetric

/-! ### Erratum 3: Pointwise-in-`t` Collapse of the Sinusoidal Limit (`σ_min → 0⁺`) -/

section ErratumSinusoidalCollapse

/-- Pointwise-in-`t` collapse of the Poincaré semicircle geodesic as `σ_min → 0⁺` when
`‖x₁‖ = geodesicAspectRatio d q`: for every fixed `t ∈ Set.Ioc 0 1`, `semicircleLogSpeed → -∞`,
`θ(t) → 0`, `μ_t → x₁`, `σ_t → 0`, and `ψ_t(x) → x₁`, disagreeing strictly with the sinusoidal
interpolant on all `t ∈ Set.Ioo 0 1`. -/
theorem erratum_sinusoidal_limit_collapse_false {ι : Type*} [Fintype ι] {d : ℕ} {q : ℝ}
    {x₁ : EuclideanSpace ℝ ι} (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) (hx₁ : ‖x₁‖ = geodesicAspectRatio d q) :
    Tendsto (fun σ_min ↦ semicircleLogSpeed d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) atBot ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ ι,
        Tendsto (fun σ_min ↦ semicircleAngle d q ‖x₁‖ 1 σ_min t) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun σ_min ↦ poincareGeodesicLoc d q 0 x₁ 1 σ_min t) (𝓝[>] 0) (𝓝 x₁) ∧
        Tendsto (fun σ_min ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min t) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun σ_min ↦
          affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
            (poincareGeodesicScale d q 0 x₁ 1 σ_min) t x) (𝓝[>] 0) (𝓝 x₁)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        x₁ ≠ sinusoidalLoc x₁ t ∧ (0 : ℝ) ≠ sinusoidalScale t ∧
          x₁ ≠ affineFlow (sinusoidalLoc x₁) sinusoidalScale t 0) := by
  have hlam : 0 < geodesicAspectRatio d q := geodesicAspectRatio_pos hμc hσc
  have hΔ : 0 < ‖x₁‖ := hx₁ ▸ hlam
  have hx₁_ne : x₁ ≠ 0 := norm_pos_iff.mp hΔ
  have h_abs := tendsto_abs_semicircleLogSpeed_nhdsWithin_zero hμc hσc hΔ.ne' zero_lt_one
  have h_negL_top :
      Tendsto (fun σ_min ↦ -semicircleLogSpeed d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) atTop := by
    refine h_abs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ_min hσm
    rw [abs_of_neg (semicircleLogSpeed_neg_of_pos hμc hσc hΔ zero_lt_one hσm)]
  have hL_bot :
      Tendsto (fun σ_min ↦ semicircleLogSpeed d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp h_negL_top).congr fun _ ↦ neg_neg _
  obtain ⟨hc_lim, hR_lim, hθ0_lim, _⟩ := tendsto_semicircle_sinusoidal_limit hμc hσc hx₁
  refine ⟨hL_bot, fun t ht x ↦ ?_, fun t ht ↦ ?_⟩
  · have h_exp_lim : Tendsto (fun σ_min ↦
        Real.exp (semicircleLogSpeed d q ‖x₁‖ 1 σ_min * t)) (𝓝[>] 0) (𝓝 0) := by
      have h_mul_bot :
          Tendsto (fun σ_min ↦ semicircleLogSpeed d q ‖x₁‖ 1 σ_min * t) (𝓝[>] 0) atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (h_negL_top.const_mul_atTop ht.1)).congr fun _ ↦ by
          dsimp only [Function.comp_apply]; rw [mul_neg, neg_neg, mul_comm]
      exact Real.tendsto_exp_atBot.comp h_mul_bot
    have h_tan0_lim : Tendsto (fun σ_min ↦
        Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) (𝓝[>] 0) (𝓝 1) := by
      have hdiv : Tendsto (fun σ_min ↦ semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)
          (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
        have h := hθ0_lim.div_const (2 : ℝ)
        rwa [show (Real.pi / 2) / 2 = Real.pi / 4 by ring] at h
      have hct : ContinuousAt Real.tan (Real.pi / 4) := Real.continuousAt_tan.mpr (by
        rw [Real.cos_pi_div_four]
        exact div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero)
      simpa only [Function.comp_def, Real.tan_pi_div_four] using hct.tendsto.comp hdiv
    have hθ_lim :
        Tendsto (fun σ_min ↦ semicircleAngle d q ‖x₁‖ 1 σ_min t) (𝓝[>] 0) (𝓝 0) := by
      have hprod : Tendsto (fun σ_min ↦
          Real.exp (semicircleLogSpeed d q ‖x₁‖ 1 σ_min * t) *
            Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using h_exp_lim.mul h_tan0_lim
      simp_rw [semicircleAngle_apply]
      simpa only [Function.comp_def, Real.arctan_zero, mul_zero] using
        (Real.continuous_arctan.continuousAt.tendsto.comp hprod).const_mul 2
    have hcos_lim :
        Tendsto (fun σ_min ↦ Real.cos (semicircleAngle d q ‖x₁‖ 1 σ_min t)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, Real.cos_zero] using
        Real.continuous_cos.continuousAt.tendsto.comp hθ_lim
    have hsin_lim :
        Tendsto (fun σ_min ↦ Real.sin (semicircleAngle d q ‖x₁‖ 1 σ_min t)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sin_zero] using
        Real.continuous_sin.continuousAt.tendsto.comp hθ_lim
    have hloc_lim :
        Tendsto (fun σ_min ↦ poincareGeodesicLoc d q 0 x₁ 1 σ_min t) (𝓝[>] 0) (𝓝 x₁) := by
      have htarget : (0 + geodesicAspectRatio d q * 1) • (‖x₁‖⁻¹ • x₁) = x₁ := by
        rw [mul_one, zero_add, ← hx₁, smul_smul, mul_inv_cancel₀ hΔ.ne', one_smul]
      have h_aux : Tendsto (fun σ_min ↦
          (semicircleCenter d q ‖x₁‖ 1 σ_min +
            semicircleRadius d q ‖x₁‖ 1 σ_min *
              Real.cos (semicircleAngle d q ‖x₁‖ 1 σ_min t)) • (‖x₁‖⁻¹ • x₁))
          (𝓝[>] 0) (𝓝 ((0 + geodesicAspectRatio d q * 1) • (‖x₁‖⁻¹ • x₁))) :=
        (hc_lim.add (hR_lim.mul hcos_lim)).smul_const (‖x₁‖⁻¹ • x₁)
      rw [htarget] at h_aux
      refine h_aux.congr fun σ_min ↦ ?_
      rw [poincareGeodesicLoc_of_ne d q hx₁_ne 1 σ_min, poincareSemicircleLoc_apply,
        semicircleProj_apply, sub_zero, zero_add]
    have hsc_lim :
        Tendsto (fun σ_min ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min t) (𝓝[>] 0) (𝓝 0) := by
      have h_aux : Tendsto (fun σ_min ↦
          (semicircleRadius d q ‖x₁‖ 1 σ_min / geodesicAspectRatio d q) *
            Real.sin (semicircleAngle d q ‖x₁‖ 1 σ_min t)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (hR_lim.div_const (geodesicAspectRatio d q)).mul hsin_lim
      refine h_aux.congr fun σ_min ↦ ?_
      rw [poincareGeodesicScale_of_ne d q hx₁_ne 1 σ_min, poincareSemicircleScale_apply, sub_zero]
    refine ⟨hθ_lim, hloc_lim, hsc_lim, ?_⟩
    have hflow_lim : Tendsto (fun σ_min ↦
        affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
          (poincareGeodesicScale d q 0 x₁ 1 σ_min) t x) (𝓝[>] 0) (𝓝 (x₁ + (0 : ℝ) • x)) := by
      simp_rw [affineFlow_apply]
      exact hloc_lim.add (hsc_lim.smul_const x)
    simpa only [zero_smul, add_zero] using hflow_lim
  · have hsin_pos : 0 ≤ Real.sin (Real.pi * t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg Real.pi_pos.le ht.1.le) zero_le_two)
        (by nlinarith [Real.pi_pos, ht.2])
    have hsin_lt : Real.sin (Real.pi * t / 2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩
        (by nlinarith [Real.pi_pos, ht.2])
    have hloc_ne : x₁ ≠ sinusoidalLoc x₁ t := fun h ↦ by
      have hnorm := congrArg norm h
      rw [sinusoidalLoc_apply, norm_smul, Real.norm_of_nonneg hsin_pos] at hnorm
      nlinarith [hΔ]
    have hsc_ne : (0 : ℝ) ≠ sinusoidalScale t :=
      (sinusoidalScale_pos_of_mem_Ico ⟨ht.1.le, ht.2⟩).ne
    refine ⟨hloc_ne, hsc_ne, ?_⟩
    simpa only [affineFlow_apply, smul_zero, add_zero] using hloc_ne

/-- Concrete `Fin 2, q = 2` witness for the pointwise collapse vs reparametrized sinusoidal limit
at `t = 1 / 2` and `x = 0`. -/
theorem erratum_sinusoidal_limit_collapse_witness :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (geodesicAspectRatio 2 2)
    ‖x₁‖ = geodesicAspectRatio 2 2 ∧
      Tendsto (fun σ_min ↦ semicircleAngle 2 2 ‖x₁‖ 1 σ_min (1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
      (0 : ℝ) ≠ Real.pi * (1 - (1 / 2 : ℝ)) / 2 ∧
      Tendsto (fun σ_min ↦ poincareGeodesicScale 2 2 0 x₁ 1 σ_min (1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
      (0 : ℝ) ≠ sinusoidalScale (1 / 2) ∧
      Tendsto (fun σ_min ↦
        affineFlow (poincareGeodesicLoc 2 2 0 x₁ 1 σ_min)
          (poincareGeodesicScale 2 2 0 x₁ 1 σ_min) (1 / 2) 0) (𝓝[>] 0) (𝓝 x₁) ∧
      x₁ ≠ affineFlow (sinusoidalLoc x₁) sinusoidalScale (1 / 2) 0 := by
  intro x₁
  have hμc : 0 < expPowerFisherLocConst 2 2 := expPowerFisherLocConst_two two_pos ▸ zero_lt_one
  have hσc := expPowerFisherScaleConst_pos (d := 2) two_pos zero_lt_two
  have hlam : 0 < geodesicAspectRatio 2 2 := geodesicAspectRatio_pos hμc hσc
  have hx₁ : ‖x₁‖ = geodesicAspectRatio 2 2 := by
    simp only [x₁, PiLp.norm_single, Real.norm_of_nonneg hlam.le]
  have hcol := erratum_sinusoidal_limit_collapse_false hμc hσc hx₁
  have h12_oc : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have h12_oo : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hθ, _, hsc, hflow⟩ := hcol.2.1 (1 / 2) h12_oc 0
  obtain ⟨_, hsc_ne, hflow_ne⟩ := hcol.2.2 (1 / 2) h12_oo
  exact ⟨hx₁, hθ, (by positivity : (0 : ℝ) < Real.pi * (1 - (1 / 2 : ℝ)) / 2).ne,
    hsc, hsc_ne, hflow, hflow_ne⟩

/-- Non-vacuity witness for the repaired reparametrized sinusoidal limit
`tendsto_semicircle_sinusoidal_limit` at `Fin 2, q = 2, t = 1 / 2`. -/
theorem erratum_sinusoidal_limit_repair_witness :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (geodesicAspectRatio 2 2)
    let reparam : ℝ → ℝ → ℝ := fun σ_min t ↦
      Real.log (Real.tan (Real.pi * (1 - t) / 4) /
        Real.tan (semicircleTheta0 2 2 ‖x₁‖ 1 σ_min / 2)) /
        semicircleLogSpeed 2 2 ‖x₁‖ 1 σ_min
    (∀ᶠ σ_min in 𝓝[>] 0, reparam σ_min (1 / 2) ∈ Ioo 0 1 ∧
        semicircleAngle 2 2 ‖x₁‖ 1 σ_min (reparam σ_min (1 / 2)) =
          Real.pi * (1 - (1 / 2 : ℝ)) / 2) ∧
      Tendsto (fun σ_min ↦ poincareGeodesicLoc 2 2 0 x₁ 1 σ_min (reparam σ_min (1 / 2)))
        (𝓝[>] 0) (𝓝 (sinusoidalLoc x₁ (1 / 2))) ∧
      Tendsto (fun σ_min ↦ poincareGeodesicScale 2 2 0 x₁ 1 σ_min (reparam σ_min (1 / 2)))
        (𝓝[>] 0) (𝓝 (sinusoidalScale (1 / 2))) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun σ_min ↦
          affineFlow (poincareGeodesicLoc 2 2 0 x₁ 1 σ_min)
            (poincareGeodesicScale 2 2 0 x₁ 1 σ_min) (reparam σ_min (1 / 2)) x)
          (𝓝[>] 0) (𝓝 (affineFlow (sinusoidalLoc x₁) sinusoidalScale (1 / 2) x)) := by
  intro x₁ reparam
  have hμc : 0 < expPowerFisherLocConst 2 2 := expPowerFisherLocConst_two two_pos ▸ zero_lt_one
  have hσc := expPowerFisherScaleConst_pos (d := 2) two_pos zero_lt_two
  have hlam : 0 < geodesicAspectRatio 2 2 := geodesicAspectRatio_pos hμc hσc
  have hx₁ : ‖x₁‖ = geodesicAspectRatio 2 2 := by
    simp only [x₁, PiLp.norm_single, Real.norm_of_nonneg hlam.le]
  exact (tendsto_semicircle_sinusoidal_limit hμc hσc hx₁).2.2.2.2.2.2.1 (1 / 2)
    ⟨by norm_num, by norm_num⟩

end ErratumSinusoidalCollapse

/-! ### Erratum 4: Signed Speed, `sgn(x₁)` Sign Flip, and Omitted `x₁ = 0` Branch -/

section ErratumAnisotropic

/-- Literal anisotropic conditional vector field (`eq:aniso-uvi-clean`, `eq:aniso-u`), retaining
the spurious `Real.sign (x₁ i)` factor and omitting `x₁ i = 0`. -/
def paperAnisoCondVectorField {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ anisoCoordSignedSpeed q 0 1 (x₁ i) σ_min *
    (Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i -
      (anisoCoordRadius q 0 1 (x₁ i) σ_min + anisoCoordCenter q 0 1 (x₁ i) σ_min *
        Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) * Real.sign (x₁ i))

/-- Unapplied definitional expansion of `paperAnisoCondVectorField`. -/
theorem paperAnisoCondVectorField_def {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    paperAnisoCondVectorField q σ_min x₁ = fun t x ↦ WithLp.toLp 2 fun i ↦
      anisoCoordSignedSpeed q 0 1 (x₁ i) σ_min *
        (Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i -
          (anisoCoordRadius q 0 1 (x₁ i) σ_min + anisoCoordCenter q 0 1 (x₁ i) σ_min *
            Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) * Real.sign (x₁ i)) := by rfl

/-- Coordinate evaluation of `paperAnisoCondVectorField`. -/
@[simp] theorem paperAnisoCondVectorField_apply {ι : Type*} (q σ_min : ℝ)
    (x₁ : EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    paperAnisoCondVectorField q σ_min x₁ t x i = anisoCoordSignedSpeed q 0 1 (x₁ i) σ_min *
      (Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i -
        (anisoCoordRadius q 0 1 (x₁ i) σ_min + anisoCoordCenter q 0 1 (x₁ i) σ_min *
          Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) * Real.sign (x₁ i)) := by rfl

/-- Literal anisotropic conditional flow (`eq:aniso-flow`), retaining `Real.sign (x₁ i)` and
omitting `x₁ i = 0`. -/
def paperAnisoCondFlow {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    (anisoCoordCenter q 0 1 (x₁ i) σ_min + anisoCoordRadius q 0 1 (x₁ i) σ_min *
        Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) * Real.sign (x₁ i) +
      (anisoCoordRadius q 0 1 (x₁ i) σ_min / anisoScaleFactor q) *
        Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i

/-- Unapplied definitional expansion of `paperAnisoCondFlow`. -/
theorem paperAnisoCondFlow_def {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    paperAnisoCondFlow q σ_min x₁ = fun t x ↦ WithLp.toLp 2 fun i ↦
      (anisoCoordCenter q 0 1 (x₁ i) σ_min + anisoCoordRadius q 0 1 (x₁ i) σ_min *
          Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) * Real.sign (x₁ i) +
        (anisoCoordRadius q 0 1 (x₁ i) σ_min / anisoScaleFactor q) *
          Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i := by rfl

/-- Coordinate evaluation of `paperAnisoCondFlow`. -/
@[simp] theorem paperAnisoCondFlow_apply {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    paperAnisoCondFlow q σ_min x₁ t x i =
      (anisoCoordCenter q 0 1 (x₁ i) σ_min + anisoCoordRadius q 0 1 (x₁ i) σ_min *
          Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) * Real.sign (x₁ i) +
        (anisoCoordRadius q 0 1 (x₁ i) σ_min / anisoScaleFactor q) *
          Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i := by rfl

private lemma tan_half_lt_of_cos_lt {θa θb : ℝ} (ha : θa ∈ Ioo 0 Real.pi)
    (hb : θb ∈ Ioo 0 Real.pi) (hcos : Real.cos θb < Real.cos θa) :
    0 < Real.tan (θa / 2) ∧ 0 < Real.tan (θb / 2) ∧ Real.tan (θa / 2) < Real.tan (θb / 2) := by
  have hθ : θa < θb := by
    by_contra hge
    linarith [Real.antitoneOn_cos ⟨hb.1.le, hb.2.le⟩ ⟨ha.1.le, ha.2.le⟩ (le_of_not_gt hge)]
  have hlt : Real.tan (θa / 2) < Real.tan (θb / 2) :=
    Real.strictMonoOn_tan ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩
      ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩ (by linarith)
  exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]),
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2]), hlt⟩

/-- Refutation of the missing absolute value in the symmetric Fisher–Rao speed formula. -/
theorem erratum_aniso_speed_missing_abs_false :
    anisoCoordSignedSpeed 2 0 1 1 (1 / 2) < 0 ∧
      0 < anisoCoordLogLength 2 0 1 1 (1 / 2) := by
  have hq : (1 / 2 : ℝ) < 2 := by norm_num
  have hσ₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have hΔ : (1 - 0 : ℝ) ≠ 0 := by norm_num
  obtain ⟨hθ0, hθ1, hc0, _, hc1, _⟩ := anisoCoord_polar_endpoints hq zero_lt_one hσ₁ hΔ
  have hR := anisoCoordRadius_pos hq zero_lt_one 0 1 (1 / 2)
  obtain ⟨ht1, ht0, htan_lt⟩ :=
    tan_half_lt_of_cos_lt hθ1 hθ0 (lt_of_mul_lt_mul_left (by linarith [hc0, hc1]) hR.le)
  have hL_neg : anisoCoordSignedSpeed 2 0 1 1 (1 / 2) < 0 := by
    rw [anisoCoordSignedSpeed_apply]
    exact Real.log_neg (div_pos ht1 ht0) ((div_lt_one ht0).mpr htan_lt)
  have hlog_eq := abs_anisoCoordSignedSpeed_eq_logLength hq zero_lt_one hσ₁ hΔ
  exact ⟨hL_neg, by linarith [abs_pos.mpr hL_neg.ne]⟩

/-- Refutation of the spurious `Real.sign (x₁ i)` factor in `eq:aniso-uvi-clean` and
`eq:aniso-flow` at `ι = Fin 1, q = 2, σ_min = 1 / 2, x₁ = -1`. -/
theorem erratum_aniso_cond_sign_false :
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let σ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let σ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let μ_g := anisoGeodesicLoc 2 (0 : EuclideanSpace ℝ (Fin 1)) σ₀ x₁ σ₁
    let σ_g := anisoGeodesicScale 2 (0 : EuclideanSpace ℝ (Fin 1)) σ₀ x₁ σ₁
    (paperAnisoCondFlow 2 (1 / 2) x₁ 1 0 0 = 1 ∧
      paperAnisoCondFlow 2 (1 / 2) x₁ 1 0 0 ≠ x₁ 0) ∧
      paperAnisoCondVectorField 2 (1 / 2) x₁ 0 0 0 ≠ anisoVectorField μ_g σ_g 0 0 0 ∧
      ¬ HasDerivAt (fun s ↦ paperAnisoCondFlow 2 (1 / 2) x₁ s 0)
        (anisoVectorField μ_g σ_g 1 (paperAnisoCondFlow 2 (1 / 2) x₁ 1 0)) 1 := by
  intro x₁ σ₀ σ₁ μ_g σ_g
  have hq : (1 / 2 : ℝ) < 2 := by norm_num
  have hσm : (0 : ℝ) < 1 / 2 := by norm_num
  have hσ_pos : ∀ j, 0 < σ₀ j ∧ 0 < σ₁ j := fun _ ↦ ⟨zero_lt_one, hσm⟩
  have ⟨hx₁0, hσ₀0, hσ₁0, h00⟩ : x₁ 0 = -1 ∧ σ₀ 0 = 1 ∧ σ₁ 0 = 1 / 2 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by simp [x₁, σ₀, σ₁]
  have hΔ : x₁ 0 - (0 : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := by simp [hx₁0]
  have hΔ' : (-1 - 0 : ℝ) ≠ 0 := by norm_num
  have hsgn : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  obtain ⟨hθ0, hθ1, hc0, _, hc1, _⟩ := anisoCoord_polar_endpoints hq zero_lt_one hσm hΔ'
  set R := anisoCoordRadius 2 0 1 (-1) (1 / 2)
  set μc := anisoCoordCenter 2 0 1 (-1) (1 / 2)
  set θ₀ := anisoCoordTheta0 2 0 1 (-1) (1 / 2)
  set θ₁ := anisoCoordTheta1 2 0 1 (-1) (1 / 2)
  set L := anisoCoordSignedSpeed 2 0 1 (-1) (1 / 2)
  have hR_pos : 0 < R := anisoCoordRadius_pos hq zero_lt_one 0 (-1 : ℝ) (1 / 2)
  have hlam2 : anisoScaleFactor 2 ^ 2 = 2 := by
    rw [anisoScaleFactor_sq hq, anisoFisherScaleConst_apply,
      anisoFisherLocConst_eq_expPowerFisherLocConst_one, expPowerFisherLocConst_two one_pos]
    norm_num
  have hμc_val : μc = 1 / 4 := by dsimp only [μc]; rw [anisoCoordCenter_apply, hlam2]; norm_num
  obtain ⟨ht0, ht1, htan_lt⟩ :=
    tan_half_lt_of_cos_lt hθ0 hθ1 (lt_of_mul_lt_mul_left (by linarith [hc0, hc1]) hR_pos.le)
  have hL_ne : L ≠ 0 := by
    dsimp only [L]; rw [anisoCoordSignedSpeed_apply]
    exact (Real.log_pos ((one_lt_div ht0).mpr htan_lt)).ne'
  have hflow_neg : ∀ s, paperAnisoCondFlow 2 (1 / 2) x₁ s 0 0 =
      -anisoCoordLoc 2 0 1 (-1) (1 / 2) s := fun s ↦ by
    rw [paperAnisoCondFlow_apply, hx₁0, hsgn, anisoCoordLoc_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hΔ']; simp
  have hμ_ep := anisoGeodesic_endpoints_and_pos hq hσ_pos 0 x₁
  have hpt1 : paperAnisoCondFlow 2 (1 / 2) x₁ 1 0 0 = 1 := by
    have h1 : μ_g 1 0 = -1 := by dsimp only [μ_g]; rw [hμ_ep.2.1, hx₁0]
    rw [hflow_neg 1, ← show μ_g 1 0 = anisoCoordLoc 2 0 1 (-1) (1 / 2) 1 by
      dsimp only [μ_g]; rw [anisoGeodesicLoc_apply, hx₁0, hσ₀0, hσ₁0, h00], h1]; norm_num
  have hang0 : anisoCoordAngle 2 0 1 (-1) (1 / 2) 0 = θ₀ := by
    rw [anisoCoordAngle_apply, mul_zero, Real.exp_zero, one_mul,
      Real.arctan_tan (by linarith [hθ0.1, Real.pi_pos]) (by linarith [hθ0.2])]; ring
  have hang1 : anisoCoordAngle 2 0 1 (-1) (1 / 2) 1 = θ₁ := by
    rw [anisoCoordAngle_apply, mul_one, anisoCoordSignedSpeed_apply, Real.exp_log (div_pos ht1 ht0),
      div_mul_cancel₀ _ ht0.ne',
      Real.arctan_tan (by linarith [hθ1.1, Real.pi_pos]) (by linarith [hθ1.2])]; ring
  refine ⟨⟨hpt1, by rw [hpt1, hx₁0]; norm_num⟩, ?_, ?_⟩
  · intro heq
    have hvf := (anisoGeodesic_vectorField_of_ne hq hσ_pos 0 x₁ hΔ 0 0).2.2
    have hμg0 : μ_g 0 0 = 0 := by dsimp only [μ_g]; rw [hμ_ep.1, h00]
    change anisoVectorField μ_g σ_g 0 0 0 = _ at hvf
    rw [hx₁0, hσ₀0, hσ₁0, h00, hμg0, hang0] at hvf
    have hid : R + μc * Real.cos θ₀ = R * Real.sin θ₀ ^ 2 := by
      have hcos0 : μc = -(R * Real.cos θ₀) := by linarith [hc0]
      dsimp only [R, μc] at hcos0 ⊢; rw [hcos0]; nlinarith [Real.sin_sq_add_cos_sq θ₀]
    simp only [paperAnisoCondVectorField_apply, hx₁0, hsgn, hang0, PiLp.zero_apply,
      mul_zero, zero_sub, mul_neg, hvf] at heq
    have hheq : L * (R + μc * Real.cos θ₀) = -(L * (R * Real.sin θ₀ ^ 2)) := by
      dsimp only [L, R, μc] at *; linarith
    rw [hid] at hheq
    have hprod : 2 * L * R * Real.sin θ₀ ^ 2 = 0 := by linarith
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hL_ne) hR_pos.ne')
      (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2).ne')) hprod
  · intro hode
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt 1 hode
    have hd_flow : HasDerivAt (fun s ↦ paperAnisoCondFlow 2 (1 / 2) x₁ s 0 0)
        (R * L * Real.sin (anisoCoordAngle 2 0 1 (-1) (1 / 2) 1) ^ 2) 1 := by
      rw [show (fun s ↦ paperAnisoCondFlow 2 (1 / 2) x₁ s 0 0) =
        fun s ↦ -anisoCoordLoc 2 0 1 (-1) (1 / 2) s from funext hflow_neg]
      exact (hasDerivAt_anisoCoord_of_ne hΔ' 1).1.neg.congr_deriv (by ring)
    have huniq := hd_flow.unique hcoord
    have hvf := (anisoGeodesic_vectorField_of_ne hq hσ_pos 0 x₁ hΔ 1
      (paperAnisoCondFlow 2 (1 / 2) x₁ 1 0)).2.2
    have hμg1 : μ_g 1 0 = -1 := by dsimp only [μ_g]; rw [hμ_ep.2.1, hx₁0]
    change anisoVectorField μ_g σ_g 1 (paperAnisoCondFlow 2 (1 / 2) x₁ 1 0) 0 = _ at hvf
    rw [hx₁0, hσ₀0, hσ₁0, h00, hpt1, hμg1] at hvf
    change R * L * Real.sin (anisoCoordAngle 2 0 1 (-1) (1 / 2) 1) ^ 2 =
      anisoVectorField μ_g σ_g 1 (paperAnisoCondFlow 2 (1 / 2) x₁ 1 0) 0 at huniq
    rw [hvf, hang1] at huniq
    have heq_s : R * Real.sin θ₁ ^ 2 = Real.cos θ₁ := by
      have hsub : L * (R * Real.sin θ₁ ^ 2 - Real.cos θ₁) = 0 := by dsimp only [L, R] at *; linarith
      linarith [(mul_eq_zero.mp hsub).resolve_left hL_ne]
    have hcos_neg : Real.cos θ₁ < 0 := neg_of_mul_neg_right
      (by dsimp only [R, μc] at hc1 hμc_val; rw [hc1, hμc_val]; norm_num) hR_pos.le
    linarith [mul_pos hR_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2))]

/-- Witness for the vertical branch omitted by `eq:aniso-u` and `eq:aniso-flow` at `x₁ = 0`. -/
theorem erratum_aniso_cond_zero_vertical_witness :
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    anisoCondFlow 2 (1 / 2) 0 1 e₁ 0 = 1 / 2 ∧
      anisoCondVectorField 2 (1 / 2) 0 0 e₁ 0 = Real.log (1 / 2) ∧
      anisoCondVectorField 2 (1 / 2) 0 0 e₁ 0 ≠ 0 := by
  intro e₁
  refine ⟨by simp [e₁], by simp [e₁], ?_⟩
  rw [anisoCondVectorField_apply]; simp only [PiLp.zero_apply, ↓reduceIte, e₁, mul_one]
  exact (Real.log_neg (by norm_num) (by norm_num)).ne

/-- Non-vacuity witness for the repaired anisotropic conditional geodesic results at
`x₁ = -1, 0, 1`. -/
theorem erratum_aniso_repair_witness :
    let xNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let xZero : EuclideanSpace ℝ (Fin 1) := 0
    let xPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    |anisoCoordSignedSpeed 2 0 1 (-1) (1 / 2)| = anisoCoordLogLength 2 0 1 (-1) (1 / 2) ∧
      |anisoCoordSignedSpeed 2 0 1 1 (1 / 2)| = anisoCoordLogLength 2 0 1 1 (1 / 2) ∧
      (anisoCondFlow 2 (1 / 2) xNeg 1 x = xNeg + (1 / 2 : ℝ) • x ∧
        ∀ t, HasDerivAt (fun s ↦ anisoCondFlow 2 (1 / 2) xNeg s x)
          (anisoCondVectorField 2 (1 / 2) xNeg t (anisoCondFlow 2 (1 / 2) xNeg t x)) t) ∧
      (anisoCondFlow 2 (1 / 2) xZero 1 x = xZero + (1 / 2 : ℝ) • x ∧
        ∀ t, HasDerivAt (fun s ↦ anisoCondFlow 2 (1 / 2) xZero s x)
          (anisoCondVectorField 2 (1 / 2) xZero t (anisoCondFlow 2 (1 / 2) xZero t x)) t) ∧
      (anisoCondFlow 2 (1 / 2) xPos 1 x = xPos + (1 / 2 : ℝ) • x ∧
        ∀ t, HasDerivAt (fun s ↦ anisoCondFlow 2 (1 / 2) xPos s x)
          (anisoCondVectorField 2 (1 / 2) xPos t (anisoCondFlow 2 (1 / 2) xPos t x)) t) := by
  intro xNeg xZero xPos x
  have hq : (1 / 2 : ℝ) < 2 := by norm_num
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨abs_anisoCoordSignedSpeed_eq_logLength hq zero_lt_one hσ (by norm_num),
    abs_anisoCoordSignedSpeed_eq_logLength hq zero_lt_one hσ (by norm_num),
    (anisoCondFlow_eq_affineFlow_and_hasDerivAt hq hσ xNeg x).2.2,
    (anisoCondFlow_eq_affineFlow_and_hasDerivAt hq hσ xZero x).2.2,
    (anisoCondFlow_eq_affineFlow_and_hasDerivAt hq hσ xPos x).2.2⟩

end ErratumAnisotropic

/-! ### Erratum 5: Infimum Equality and Unbounded Support in `thm:CFMbound` -/

section ErratumCFMBound

private lemma poincareGeodesicScale_midpoint_sq (x₁ : EuclideanSpace ℝ (Fin 1)) :
    poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2) (1 / 2) ^ 2 = ‖x₁‖ ^ 2 / 9 + 1 / 2 := by
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · rw [poincareGeodesicScale_self, norm_zero, zero_pow two_ne_zero, zero_div, zero_add,
      Real.one_rpow, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  · have hμc : 0 < expPowerFisherLocConst 1 2 := expPowerFisherLocConst_two one_pos ▸ zero_lt_one
    have hσc := expPowerFisherScaleConst_pos (d := 1) one_pos zero_lt_two
    have hlam2 : geodesicAspectRatio 1 2 ^ 2 = 2 := by
      rw [geodesicAspectRatio_sq hμc.le hσc.le, expPowerFisherLocConst_two one_pos,
        expPowerFisherScaleConst_two 1]; norm_num
    have hlam_pos : 0 < geodesicAspectRatio 1 2 := geodesicAspectRatio_pos hμc hσc
    have hΔ : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
    rw [poincareGeodesicScale_of_ne 1 2 hx₁, poincareSemicircleScale_apply, sub_zero]
    set Δ := ‖x₁‖; set R := semicircleRadius 1 2 Δ 1 (1 / 2)
    set θ₀ := semicircleTheta0 1 2 Δ 1 (1 / 2); set θ₁ := semicircleTheta1 1 2 Δ 1 (1 / 2)
    set t₀ := Real.tan (θ₀ / 2); set t₁ := Real.tan (θ₁ / 2)
    have hθ0 := semicircleTheta0_mem_Ioo (d := 1) (q := 2) Δ (1 / 2) hμc hσc zero_lt_one
    have hθ1 := semicircleTheta1_mem_Ioo (d := 1) (q := 2) Δ 1 hμc hσc (by norm_num : (0 : ℝ) < 1/2)
    have ht0 : 0 < t₀ := tan_half_semicircleTheta0_pos Δ (1 / 2) hμc hσc zero_lt_one
    have ht1 : 0 < t₁ := tan_half_semicircleTheta1_pos Δ 1 hμc hσc (by norm_num)
    have hR_pos : 0 < R := semicircleRadius_pos Δ (1 / 2) hμc hσc zero_lt_one
    obtain ⟨hc0, hs0⟩ := semicircleRadius_mul_cos_sin_theta0 1 2 Δ 1 (1 / 2)
    obtain ⟨hc1, hs1⟩ := semicircleRadius_mul_cos_sin_theta1 1 2 hΔ.ne' 1 (1 / 2)
    have hhalf : ∀ {θ : ℝ}, θ ∈ Ioo 0 Real.pi →
        Real.tan (θ / 2) = (1 - Real.cos θ) / Real.sin θ ∧
        (Real.tan (θ / 2))⁻¹ = (1 + Real.cos θ) / Real.sin θ := fun {θ} hθ ↦ by
      have hs : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
      have hc : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
      rw [Real.tan_eq_sin_div_cos, inv_div, show θ = 2 * (θ / 2) by ring, Real.sin_two_mul,
        Real.cos_two_mul']
      exact ⟨by field_simp [hs.ne', hc.ne']; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)],
        by field_simp [hs.ne', hc.ne']; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]⟩
    have hu_eq : Real.exp (semicircleLogSpeed 1 2 Δ 1 (1 / 2) * (1 / 2)) * t₀ = √(t₀ * t₁) := by
      rw [semicircleLogSpeed_apply, Real.exp_mul, Real.exp_log (div_pos ht1 ht0),
        ← Real.sqrt_eq_rpow, Real.sqrt_div ht1.le]
      calc (√t₁ / √t₀) * t₀ = √t₁ * (√t₀ ^ 2 / √t₀) := by rw [Real.sq_sqrt ht0.le]; ring
        _ = √(t₀ * t₁) := by rw [pow_two, mul_div_cancel_right₀ _
            (Real.sqrt_ne_zero'.mpr ht0), ← Real.sqrt_mul ht1.le, mul_comm]
    rw [semicircleAngle_apply, hu_eq, (sin_cos_two_mul_arctan √(t₀ * t₁)).1, mul_pow, div_pow,
      div_pow, mul_pow, Real.sq_sqrt (mul_pos ht0 ht1).le, hlam2, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hsin0_ne : Real.sin θ₀ ≠ 0 :=
      fun h0 ↦ (mul_pos hlam_pos one_pos).ne' (by rw [h0, mul_zero] at hs0; exact hs0.symm)
    have hsin1_ne : Real.sin θ₁ ≠ 0 := fun h0 ↦ (mul_pos hlam_pos
      (by norm_num : (0 : ℝ) < 1 / 2)).ne' (by rw [h0, mul_zero] at hs1; exact hs1.symm)
    have hden_pos : (1 + t₀ * t₁) ≠ 0 := by positivity
    rw [show 4 * (t₀ * t₁) / (1 + t₀ * t₁) ^ 2 = 4 / (t₀ * t₁ + t₀⁻¹ * t₁⁻¹ + 2) by
      field_simp [ht0.ne', ht1.ne', hden_pos]; ring]
    have ht_sum : t₀ * t₁ + t₀⁻¹ * t₁⁻¹ + 2 = (9 / 2 : ℝ) * (Δ ^ 2 + 1 / 2) / Δ ^ 2 := by
      dsimp only [t₀, t₁]
      rw [(hhalf hθ0).2, (hhalf hθ1).2, (hhalf hθ0).1, (hhalf hθ1).1,
        show ((1 - Real.cos θ₀) / Real.sin θ₀ * ((1 - Real.cos θ₁) / Real.sin θ₁) +
            (1 + Real.cos θ₀) / Real.sin θ₀ * ((1 + Real.cos θ₁) / Real.sin θ₁) + 2) =
          (2 * R ^ 2 + 2 * (R * Real.cos θ₀) * (R * Real.cos θ₁) +
            2 * (R * Real.sin θ₀) * (R * Real.sin θ₁)) / ((R * Real.sin θ₀) * (R * Real.sin θ₁))
          by field_simp [hsin0_ne, hsin1_ne, hR_pos.ne']; ring,
        hc0, hc1, hs0, hs1, semicircleRadius_sq, semicircleCenter_apply]
      field_simp [hΔ.ne']; rw [hlam2]; ring
    rw [ht_sum, show (R ^ 2 / 2) * (4 / ((9 / 2 : ℝ) * (Δ ^ 2 + 1 / 2) / Δ ^ 2)) =
        2 * R ^ 2 / ((9 / 2 : ℝ) * (Δ ^ 2 + 1 / 2) / Δ ^ 2) by ring,
      semicircleRadius_sq, semicircleCenter_apply, hlam2]
    have hpos_d : Δ ^ 2 + 1 / 2 ≠ 0 := by positivity
    field_simp [hΔ.ne', hpos_d]; ring

private lemma cfm_dirac_zero_witness_core
    (q_data : Measure (EuclideanSpace ℝ (Fin 1))) (hq_eq : q_data = Measure.dirac 0)
    (μ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (hμ_eq : μ = fun x₁ ↦ poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2))
    (σ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (hσ_eq : σ = fun x₁ ↦ poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2))
    (p_cond : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (hp_eq : p_cond = fun t x₁ x ↦
      expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x)
    (u_cond : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hu_eq : u_cond = fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x) :
    let v_opt : Unit → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ x ↦ Real.log (1 / 2) • x
    (∀ᵐ x₁ ∂q_data, ‖x₁‖ ≤ 0) ∧
      (∀ t, ∫ x, ‖u_cond t 0 x‖ ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t 0 x)) =
        Real.log (1 / 2) ^ 2 * (σ 0 t) ^ 2) ∧
      (∀ θ : Unit, AEStronglyMeasurable (Function.uncurry (v_opt θ))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) ∧
      (∀ θ : Unit, Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v_opt θ z.1 z.2‖ ^ 2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) ∧
      cfmLoss q_data (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))
        u_cond (v_opt ()) = 0 ∧ posteriorVecFieldVar q_data p_cond u_cond = 0 := by
  subst hq_eq hμ_eq hσ_eq hp_eq hu_eq
  intro v_opt
  have hμc : 0 < expPowerFisherLocConst 1 2 := expPowerFisherLocConst_two one_pos ▸ zero_lt_one
  have hσc := expPowerFisherScaleConst_pos (d := 1) one_pos zero_lt_two
  have hσm : (0 : ℝ) < 1 / 2 := by norm_num
  have hbd : ∀ᵐ x₁ ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))), ‖x₁‖ ≤ 0 := by
    rw [ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)]; simp
  obtain ⟨_, _, _, _, _, _, hu_L2, _, _⟩ :=
    poincareGeodesic_cfm_regularity (ι := Fin 1) (Measure.dirac 0) zero_lt_two hμc hσc hσm
      (by norm_num) hbd
  have hμ0 : poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp
  have hσ0 : poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) =
      fun s ↦ (1 : ℝ) ^ (1 - s) * (1 / 2 : ℝ) ^ s := funext fun _ ↦ by simp
  have hσ_pos : ∀ t, 0 < poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t :=
    fun t ↦ poincareGeodesicScale_pos 0 0 hμc hσc zero_lt_one hσm t
  have hdμ0 : ∀ t,
      deriv (poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2)) t = 0 :=
    fun t ↦ by rw [hμ0]; simp
  have hdσ0 : ∀ t,
      deriv (poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2)) t =
        Real.log (1 / 2) *
          poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t := fun t ↦ by
    simpa only [div_one, hσ0] using (hasDerivAt_verticalScale zero_lt_one hσm t).deriv
  have hu0 : ∀ t x, locationScaleVectorField
      (poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2))
      (poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2)) t x =
      Real.log (1 / 2) • x := fun t x ↦ by
    rw [locationScaleVectorField_apply, hdμ0, hdσ0, hμ0, zero_add, sub_zero,
      mul_div_cancel_right₀ _ (hσ_pos t).ne']
  have hmom : ∀ t, ∫ x, ‖locationScaleVectorField
      (poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2))
      (poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2)) t x‖ ^ 2
      ∂(volume.withDensity fun x ↦ ENNReal.ofReal (expPowerPDFReal
        (poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t)
        (((poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t) ^ 2) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x)) =
      Real.log (1 / 2) ^ 2 *
        (poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t) ^ 2 :=
    fun t ↦ by
      let P₀ := expPowerMeasure (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 2
      have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_expPowerMeasure zero_lt_two
        Matrix.PosDef.one 0
      have hwd : volume.withDensity (fun x ↦ ENNReal.ofReal (expPowerPDFReal
          (poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t)
          (((poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t) ^ 2) •
            (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x)) =
          locationScaleMeasure P₀
            (poincareGeodesicLoc 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t)
            (poincareGeodesicScale 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 0 1 (1 / 2) t) := by
        rw [hμ0, isoExpPowerMeasure_eq_locationScaleMeasure zero_lt_two (hσ_pos t),
          isoExpPowerMeasure_def, expPowerMeasure_def]; rfl
      have hm2 : ∫ z, ‖z‖ ^ 2 ∂P₀ = 1 := by
        simpa only [P₀, Fintype.card_fin, Nat.cast_one, one_mul, sub_zero, one_pow, mul_one,
          one_smul, expPowerVarScale_two one_pos] using integral_norm_sub_sq_isoExpPowerMeasure
          zero_lt_two zero_lt_one (0 : EuclideanSpace ℝ (Fin 1))
      rw [hwd, integral_norm_locationScaleVectorField_sq P₀ (integral_id_expPowerMeasure_zero_one 2)
        (memLp_id_expPowerMeasure_zero_one zero_lt_two) _ (hσ_pos t), hdμ0, hdσ0, hm2]
      simp [mul_pow]
  have hv_meas : ∀ θ : Unit, AEStronglyMeasurable (Function.uncurry (v_opt θ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := fun _ ↦
    (by fun_prop : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      Real.log (1 / 2) • z.2).aestronglyMeasurable
  have hv_L2 : ∀ θ : Unit, Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      marginalDensity (Measure.dirac 0) (fun t x₁ x ↦ expPowerPDFReal
        (poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2) t)
        (((poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2) t) ^ 2) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x) z.1 z.2 * ‖v_opt θ z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := fun ⟨⟩ ↦ by
    simp only [Fintype.card_fin] at hu_L2
    have mp : MeasurePreserving
        (Prod.map (id : ℝ → ℝ) fun x : EuclideanSpace ℝ (Fin 1) ↦
          ((0 : EuclideanSpace ℝ (Fin 1)), x))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod
          ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).prod volume)) :=
      (MeasurePreserving.id _).prod
        ⟨measurable_const.prodMk measurable_id,
          (Measure.dirac_prod (0 : EuclideanSpace ℝ (Fin 1))).symm⟩
    refine (mp.integrable_comp_of_integrable hu_L2).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply, Prod.map, id]
    simp only [marginalDensity_apply, integral_dirac, v_opt, hu0]
  have hcfm0 : cfmLoss (Measure.dirac 0)
      (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (expPowerPDFReal
        (poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2) t)
        (((poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2) t) ^ 2) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x))
      (fun t x₁ x ↦ locationScaleVectorField (poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2))
        (poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2)) t x) (v_opt ()) = 0 := by
    rw [cfmLoss_apply]; refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    rw [integral_dirac]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by dsimp only [v_opt]; rw [hu0 t x]; simp)
  have hbound := poincareGeodesic_cfmBound (ι := Fin 1) (Measure.dirac 0) zero_lt_two hμc hσc
    hσm (by norm_num) hbd v_opt hv_meas hv_L2
  have hvar_nn : 0 ≤ posteriorVecFieldVar (Measure.dirac 0)
      (fun t x₁ x ↦ expPowerPDFReal (poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2) t)
        (((poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2) t) ^ 2) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x)
      (fun t x₁ x ↦ locationScaleVectorField (poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2))
        (poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2)) t x) := by
    rw [posteriorVecFieldVar_apply]; exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      integral_nonneg fun _ ↦ vectorVariance_nonneg _ _
  exact ⟨hbd, hmom, hv_meas, hv_L2, hcfm0, le_antisymm
    (by have h1 := hbound.2.1; rw [ciInf_unique] at h1; exact h1.trans_eq hcfm0) hvar_nn⟩

/-- Counterexample to unconditional `C = ⨅ θ, L_CFM(θ)` in `thm:CFMbound` at `q_data = dirac 0`
and `v _ _ _ = 0`. -/
theorem erratum_thm_CFMbound_inf_equality_false :
    let q_data : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let μ := fun x₁ : EuclideanSpace ℝ (Fin 1) ↦ poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2)
    let σ := fun x₁ : EuclideanSpace ℝ (Fin 1) ↦ poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2)
    let p_cond := fun t (x₁ x : EuclideanSpace ℝ (Fin 1)) ↦
      expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x
    let u_cond := fun t (x₁ x : EuclideanSpace ℝ (Fin 1)) ↦
      locationScaleVectorField (μ x₁) (σ x₁) t x
    let v : Unit → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    (IsProbabilityMeasure q_data ∧ (0 : ℝ) < 2 ∧
      0 < expPowerFisherLocConst (Fintype.card (Fin 1)) 2 ∧
      0 < expPowerFisherScaleConst (Fintype.card (Fin 1)) 2 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (∀ᵐ x₁ ∂q_data, ‖x₁‖ ≤ 0) ∧
      (∀ θ : Unit, AEStronglyMeasurable (Function.uncurry (v θ))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) ∧
      (∀ θ : Unit, Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v θ z.1 z.2‖ ^ 2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))) ∧
      posteriorVecFieldVar q_data p_cond u_cond <
        ⨅ θ : Unit, cfmLoss q_data
          (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) := by
  intro q_data μ σ p_cond u_cond v
  obtain ⟨hbd, hmom, _, _, _, hvar0⟩ :=
    cfm_dirac_zero_witness_core q_data rfl μ rfl σ rfl p_cond rfl u_cond rfl
  have hμc : 0 < expPowerFisherLocConst 1 2 := expPowerFisherLocConst_two one_pos ▸ zero_lt_one
  have hσc := expPowerFisherScaleConst_pos (d := 1) one_pos zero_lt_two
  refine ⟨⟨inferInstance, zero_lt_two, hμc, hσc, by norm_num, by norm_num, hbd,
    fun _ ↦ aestronglyMeasurable_const, fun _ ↦ by dsimp only [v]; simp⟩, ?_⟩
  rw [ciInf_unique, hvar0, cfmLoss_apply]
  have hlog_pos : 0 < Real.log (1 / 2) ^ 2 / 4 :=
    div_pos (sq_pos_iff.mpr (Real.log_neg (by norm_num) (by norm_num)).ne) (by norm_num)
  have heq : (fun t ↦ ∫ x₁, ∫ x, ‖v default t x - u_cond t x₁ x‖ ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) ∂q_data) =
      fun t ↦ Real.log (1 / 2) ^ 2 * (σ 0 t) ^ 2 := funext fun t ↦ by
    dsimp only [q_data, v]; rw [integral_dirac]; simpa only [zero_sub, norm_neg] using hmom t
  have hσ0_eq : σ 0 = fun t ↦ (1 / 2 : ℝ) ^ t := funext fun t ↦ by simp [σ]
  have hconst : ∫ _t in Icc (0 : ℝ) 1, (Real.log (1 / 2) ^ 2 / 4) = Real.log (1 / 2) ^ 2 / 4 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
  have hmono : Real.log (1 / 2) ^ 2 / 4 ≤
      ∫ t in Icc (0 : ℝ) 1, Real.log (1 / 2) ^ 2 * (σ 0 t) ^ 2 := by
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      ((continuous_const.mul ((by rw [hσ0_eq]; exact Real.continuous_const_rpow (by norm_num) :
        Continuous (σ 0)).pow 2)).continuousOn.integrableOn_Icc)
      measurableSet_Icc fun t ht ↦ ?_
    have hge : (1 / 2 : ℝ) ≤ σ 0 t := by
      rw [hσ0_eq]
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) ht.2
    have hge_sq : (1 / 4 : ℝ) ≤ (σ 0 t) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hge_sq (sq_nonneg (Real.log (1 / 2)))]
  rw [heq]; linarith

/-- Unbounded scale witness under 1D Gaussian data `q_data = isoExpPowerMeasure 0 1 2`. -/
theorem erratum_thm_CFMbound_unbounded_scale_for_gaussian :
    let q_data : Measure (EuclideanSpace ℝ (Fin 1)) :=
      isoExpPowerMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 2
    ∀ B : ℝ, 0 < q_data {x₁ | B < poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2) (1 / 2)} := by
  intro q_data B
  have hμc : 0 < expPowerFisherLocConst 1 2 := expPowerFisherLocConst_two one_pos ▸ zero_lt_one
  have hσc := expPowerFisherScaleConst_pos (d := 1) one_pos zero_lt_two
  set R : ℝ := 3 * max B 0
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x₁ | R < ‖x₁‖}
  have hS_open : IsOpen S := isOpen_lt continuous_const continuous_norm
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 (R + 1), by
    change R < ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (R + 1)‖
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ R + 1)]; linarith⟩
  have hvol : 0 < volume S := hS_open.measure_pos volume hS_ne
  have hqS : 0 < q_data S := by
    dsimp only [q_data]
    rw [isoExpPowerMeasure_def, one_pow, one_smul, expPowerMeasure_def,
      MeasureTheory.withDensity_apply _ hS_open.measurableSet,
      MeasureTheory.setLIntegral_pos_iff (measurable_expPowerPDF _ _ _)]
    have hsupp : Function.support (expPowerPDF (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 2) = univ := by
      ext x; simp [(expPowerPDF_pos zero_lt_two Matrix.PosDef.one 0 x).ne']
    rwa [hsupp, univ_inter]
  refine hqS.trans_le (measure_mono fun x₁ hx₁ ↦ ?_)
  have hmax_sq : (max B 0) ^ 2 < ‖x₁‖ ^ 2 / 9 + 1 / 2 := by
    have h1 : (3 * max B 0) ^ 2 < ‖x₁‖ ^ 2 := pow_lt_pow_left₀ hx₁ (by positivity) two_ne_zero
    nlinarith
  rw [← poincareGeodesicScale_midpoint_sq x₁] at hmax_sq
  have hpos :=
    poincareGeodesicScale_pos 0 x₁ hμc hσc zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)
  exact lt_of_le_of_lt (le_max_left B 0) (by nlinarith)

/-- Non-vacuity witness for `poincareGeodesic_cfmBound` on `q_data = dirac 0` (`M = 0`). -/
theorem erratum_thm_CFMbound_repair_witness :
    let q_data : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let μ := fun x₁ : EuclideanSpace ℝ (Fin 1) ↦ poincareGeodesicLoc 1 2 0 x₁ 1 (1 / 2)
    let σ := fun x₁ : EuclideanSpace ℝ (Fin 1) ↦ poincareGeodesicScale 1 2 0 x₁ 1 (1 / 2)
    let p_cond := fun t (x₁ x : EuclideanSpace ℝ (Fin 1)) ↦
      expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 x
    let u_cond := fun t (x₁ x : EuclideanSpace ℝ (Fin 1)) ↦
      locationScaleVectorField (μ x₁) (σ x₁) t x
    let v : Unit → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ x ↦ Real.log (1 / 2) • x
    let σ_bound : ℝ := √(1 + expPowerFisherLocConst (Fintype.card (Fin 1)) 2 * (0 : ℝ) ^ 2 /
      (4 * expPowerFisherScaleConst (Fintype.card (Fin 1)) 2))
    (∀ θ : Unit, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) =
      fmLoss (marginalPathMeasure q_data p_cond) (marginalVectorField q_data p_cond u_cond) (v θ) +
        posteriorVecFieldVar q_data p_cond u_cond) ∧
      posteriorVecFieldVar q_data p_cond u_cond ≤ ⨅ θ : Unit, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) ∧
      ((⨅ θ : Unit, cfmLoss q_data
          (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ)) =
          posteriorVecFieldVar q_data p_cond u_cond ↔
        (⨅ θ : Unit, fmLoss (marginalPathMeasure q_data p_cond)
          (marginalVectorField q_data p_cond u_cond) (v θ)) = 0) ∧
      cfmLoss q_data (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))
          u_cond (marginalVectorField q_data p_cond u_cond) =
        posteriorVecFieldVar q_data p_cond u_cond ∧
      posteriorVecFieldVar q_data p_cond u_cond ≤
        σ_bound ^ 2 * fisherScaleKappa (Fintype.card (Fin 1)) 2 *
          ∫ x₁, expPowerFisherRaoDist (Fintype.card (Fin 1)) 2 0 1 x₁ (1 / 2) ^ 2 ∂q_data ∧
      ∫ x₁, fisherRaoFlowEnergy (Fintype.card (Fin 1)) 2 (μ x₁) (σ x₁) ∂q_data =
        ∫ x₁, expPowerFisherRaoDist (Fintype.card (Fin 1)) 2 0 1 x₁ (1 / 2) ^ 2 ∂q_data ∧
      (⨅ θ : Unit, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ)) =
        posteriorVecFieldVar q_data p_cond u_cond := by
  intro q_data μ σ p_cond u_cond v σ_bound
  obtain ⟨hbd, _, hv_meas, hv_L2, hcfm0, hvar0⟩ :=
    cfm_dirac_zero_witness_core q_data rfl μ rfl σ rfl p_cond rfl u_cond rfl
  have hμc : 0 < expPowerFisherLocConst 1 2 := expPowerFisherLocConst_two one_pos ▸ zero_lt_one
  have hσc := expPowerFisherScaleConst_pos (d := 1) one_pos zero_lt_two
  have h6 := poincareGeodesic_cfmBound q_data zero_lt_two hμc hσc (by norm_num) (by norm_num) hbd
    v hv_meas hv_L2
  exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2,
    by rw [ciInf_unique, hcfm0, hvar0]⟩

end ErratumCFMBound

end Papers.arxiv_2609_34613

end
end
