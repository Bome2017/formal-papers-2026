module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Fast Convergence for
   Weighted Least Squares Estimates", arXiv:2605.00198, https://arxiv.org/abs/2605.00198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00198.MainTheorems
public import Papers.arxiv_2605_00198.RatesAndErrata
public import Papers.arxiv_2605_00198.RateRealizability
public import TauCeti.Probability.Distributions.Weibull.Basic

import Papers.arxiv_2605_00198.RegularVariationAux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Errata Counterexamples for Compiled Source Discrepancies (`arXiv:2605.00198`)

Formalizes compiling counterexamples under standard Lean axioms for all seven mathematical
discrepancies recorded in `README.md#formalization-notes` relative to
`sts-review.tex`:

- `counterexample_scoreGaussian_sign`: Gaussian score sign (`sts-review.tex:146`).
- `counterexample_scoreGeneral_sq`: general score square (`sts-review.tex:401`, `eq:score-square`).
- `counterexample_marginal_density_unbounded`: unbounded/singular marginal density of `X` at
  `x = μ` for `W ~ Weibull(1/2)` (`sts-review.tex:72, 132`).
- `counterexample_beta_one_log_gamma_gt_one`: `β = 1`, `γ = 2 > 1` yields `E[1/W] = ∞`
  (`sts-review.tex:238`, Lemma 2(A)).
- `counterexample_thm_main_partA_wrong_factor`,
  `counterexample_thm_main_partA_wrong_factor_tendsto`: refutation of `U_β * V` at `β = 1/2` both
  at the level of limiting distributions and of `TendstoInDistribution` on an i.i.d. Weibull(1/2)
  Gaussian variance-mixture sample (`sts-review.tex:286`, `eq:beta<1`).
- `counterexample_sec5_lemma_rate_vs_B`: three obstructions to the un-squared Section 5 Lemma
  with globally positive, strictly increasing `C` (`sts-review.tex:445-448`).
- `counterexample_gamma_lt_neg_one_finite_exp`: `β = 1`, `γ = -2 < -1` yields `E[1/W] < ∞`
  (`sts-review.tex:480, 496`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2605_00198

/-- Erratum (`sts-review.tex:146`): `∂/∂μ log g(x, w; μ) = +(x - μ)/w`, not `-(x - μ)/w`.
At `x = 1, w = 1, μ = 0`, `scoreGaussian 1 1 0 = 1 ≠ -(1 - 0)/1 = -1`. -/
theorem counterexample_scoreGaussian_sign :
    HasDerivAt
      (fun μ' ↦ Real.log (jointDensity (TauCeti.Probability.weibullPDFReal 1 1)
        (gaussianPDFReal 0 1) μ' 1 1))
      (scoreGaussian 1 1 0) 0 ∧
    scoreGaussian 1 1 0 = 1 ∧
    scoreGaussian 1 1 0 ≠ -((1 - 0 : ℝ) / 1) := by
  refine ⟨hasDerivAt_log_jointDensity_gaussian _ (fun _ hw ↦
    (TauCeti.Probability.weibullPDFReal_pos_iff one_pos one_pos).mpr hw) one_pos,
    ?_, ?_⟩ <;> norm_num [scoreGaussian_def]

/-- Erratum (`sts-review.tex:401`): `eq:score-square` miswrites `s^2(X, W, μ)` as
`-(√W)⁻¹ (log g_Z)'(Z)` instead of `W⁻¹ ((log g_Z)'(Z))^2`. For `g_Z = gaussianPDFReal 0 1`,
at `Z = -1, W = 1, μ = 0, X = -1`, the LHS equals `1` whereas the RHS equals `-1` (at
`Z = 1, W = 1`, both expressions accidentally equal `1`). -/
theorem counterexample_scoreGeneral_sq :
    let gZ := gaussianPDFReal 0 1
    HasDerivAt
      (fun μ' ↦ Real.log (jointDensity (TauCeti.Probability.weibullPDFReal 1 1) gZ μ' (-1) 1))
      (scoreGeneral gZ (-1) 1 0) 0 ∧
    (scoreGeneral gZ (-1) 1 0) ^ 2 = 1 ∧
    -(√(1 : ℝ))⁻¹ * deriv (Real.log ∘ gZ) (-1) = -1 ∧
    (scoreGeneral gZ (-1) 1 0) ^ 2 ≠ -(√(1 : ℝ))⁻¹ * deriv (Real.log ∘ gZ) (-1) := by
  dsimp only
  have hgZ_diff : Differentiable ℝ (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hd := hasDerivAt_log_jointDensity_general
    (fun _ hw ↦ (TauCeti.Probability.weibullPDFReal_pos_iff one_pos one_pos).mpr hw)
    (fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero) hgZ_diff (x := (-1 : ℝ)) (μ := (0 : ℝ))
    one_pos
  have hlog : deriv (Real.log ∘ gaussianPDFReal 0 1) (-1) = 1 := by
    simpa using deriv_log_gaussianPDFReal (-1)
  have hscore : scoreGeneral (gaussianPDFReal 0 1) (-1) 1 0 = -1 := by
    rw [scoreGeneral_def]; simp [Real.sqrt_one, hlog]
  refine ⟨hd, by simp [hscore], by simp [hlog], by simp [hscore, hlog]; norm_num⟩

/-- Erratum (`sts-review.tex:72, 132`): the marginal density of `X` need not be continuous or
bounded at `x = μ`. Under `TauCeti.Probability.weibullPDFReal (1 / 2) 1` and
`gaussianPDFReal 0 1`, the marginal integral at `x = μ` diverges to `+∞`, and in
`exists_weibull_iid_witness (1 / 2) μ` no function continuous at `μ` can serve as a Lebesgue
density of `X 0`. -/
theorem counterexample_marginal_density_unbounded (μ : ℝ) :
    (∫⁻ w in Ioi 0, ENNReal.ofReal
      (jointDensity (TauCeti.Probability.weibullPDFReal (1 / 2) 1)
        (gaussianPDFReal 0 1) μ μ w) = ⊤) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      gW = TauCeti.Probability.weibullPDFReal (1 / 2) 1 ∧
      (∀ u ≥ 0, cdfW gW u = 1 - Real.exp (-(u ^ (1 / 2 : ℝ)))) ∧
      ¬ ∃ gX : ℝ → ℝ, ContinuousAt gX μ ∧
        HasLaw (X 0) (volume.withDensity (fun x ↦ ENNReal.ofReal (gX x))) P := by
  constructor
  · let c₀ : ℝ := (2 * √(2 * π))⁻¹ * Real.exp (-1)
    let I : ℝ≥0∞ := ∫⁻ w in Ioi 0, ENNReal.ofReal
      (jointDensity (TauCeti.Probability.weibullPDFReal (1 / 2) 1)
        (gaussianPDFReal 0 1) μ μ w)
    have hc₀_pos : 0 < c₀ := by positivity
    have hlow : ∀ n : ℕ, ENNReal.ofReal (c₀ * Real.log ((n : ℝ) + 1)) ≤ I := fun n ↦ by
      let a : ℝ := ((n : ℝ) + 1)⁻¹; have ha_pos : 0 < a := by positivity
      have hint : IntegrableOn (fun w : ℝ ↦ c₀ * w⁻¹) (Ioc a 1) volume :=
        (continuousOn_const.mul ((continuousOn_id : ContinuousOn (fun w : ℝ ↦ w)
          (Icc a 1)).inv₀ fun _ hw ↦ (ha_pos.trans_le hw.1).ne')).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      rw [← (by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos one_pos,
          one_div, inv_inv] : ∫ w in a..1, c₀ * w⁻¹ = c₀ * Real.log ((n : ℝ) + 1)),
        intervalIntegral.integral_of_le (inv_le_one_of_one_le₀ (by linarith)),
        ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
          fun w hw ↦ mul_nonneg hc₀_pos.le (inv_pos.mpr (ha_pos.trans hw.1)).le)]
      refine (setLIntegral_mono' measurableSet_Ioc fun w hw ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (lintegral_mono_set (Ioc_subset_Ioc_left ha_pos.le |>.trans Ioc_subset_Ioi_self))
      have hw_pos : 0 < w := ha_pos.trans hw.1
      rw [jointDensity_of_pos hw_pos,
        TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) one_pos hw_pos,
        gaussianPDFReal_def]
      simp only [div_one, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, Real.exp_zero, mul_one, NNReal.coe_one, ← Real.sqrt_eq_rpow]
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hw_pos.le,
        ← Real.sqrt_eq_rpow, show (1 / 2 : ℝ) * (√w)⁻¹ * Real.exp (-√w) / √w * (√(2 * π))⁻¹ =
          (2 * √(2 * π))⁻¹ * Real.exp (-√w) * w⁻¹ by
        field_simp [(Real.sqrt_pos.mpr hw_pos).ne',
          (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']
        rw [Real.sq_sqrt hw_pos.le]]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [Real.sqrt_le_one.mpr hw.2])) (by positivity))
        (inv_pos.mpr hw_pos).le
    rw [eq_top_iff]; refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ((I.toReal + 1) / c₀))
    have hc_lt : I.toReal + 1 < c₀ * Real.log ((n : ℝ) + 1) := mul_comm c₀ _ ▸
      (div_lt_iff₀ hc₀_pos).mp ((Real.log_exp _).symm.trans_lt
        (Real.log_lt_log (Real.exp_pos _) (by linarith)))
    linarith [(ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp (hlow n)]
  · obtain ⟨Ω, hΩ, P, hP_prob, X, W, Z, gZ, gW, hZ0_gauss, hbasic, hiid, hgW_eq, hcdf⟩ :=
      exists_weibull_iid_witness (1 / 2) μ (by norm_num)
    refine ⟨Ω, hΩ, P, hP_prob, X, W, Z, gZ, gW, hZ0_gauss, hbasic, hiid, hgW_eq, hcdf, ?_⟩
    rintro ⟨gX, hgX_cont, hgX_law⟩
    let M : ℝ := max (gX μ) 0 + 1; have hM_pos : 0 < M := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hgX_cont 1 one_pos
    let cZ : ℝ := gZ 0 / 2; have hcZ_pos : 0 < cZ := half_pos (hbasic.pos_gZ 0)
    obtain ⟨η₀, hη₀, hη₀_bd⟩ :=
      Metric.continuousAt_iff.mp (hbasic.continuous_gZ.continuousAt (x := (0 : ℝ))) cZ hcZ_pos
    let η : ℝ := min 1 (η₀ / 2); have hη_pos : 0 < η := lt_min one_pos (half_pos hη₀)
    let δ : ℝ := min (δ₁ / 2) (min (η / 2) (η * Real.exp (-(4 * M / cZ + 1))))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hδ₁) (lt_min (half_pos hη_pos) (mul_pos hη_pos (Real.exp_pos _)))
    have hδ_lt_η : δ < η :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη_pos)
    let S : Set ℝ := Icc (μ - δ) (μ + δ)
    have hupper : P {ω | X 0 ω ∈ S} ≤ ENNReal.ofReal (M * (2 * δ)) := by
      have hP_eq : P {ω | X 0 ω ∈ S} = ∫⁻ x in S, ENNReal.ofReal (gX x) := by
        rw [← withDensity_apply _ measurableSet_Icc, ← hgX_law.map_eq,
          Measure.map_apply (hiid.measurable_X 0) measurableSet_Icc]; rfl
      have hle : ∀ x ∈ S, ENNReal.ofReal (gX x) ≤ ENNReal.ofReal M := fun x hx ↦ by
        have hδ1 : δ < δ₁ := (min_le_left (δ₁ / 2) _).trans_lt (half_lt_self hδ₁)
        have hd : dist x μ < δ₁ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ₁_bd hd)).2,
            le_max_left (gX μ) 0])
      rw [hP_eq]
      refine (setLIntegral_mono' measurableSet_Icc hle).trans_eq ?_
      rw [setLIntegral_const, show volume S = ENNReal.ofReal (2 * δ) by
        dsimp only [S]; rw [Real.volume_Icc]; congr 1; ring, ENNReal.ofReal_mul hM_pos.le]
    let μZ : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))
    let μW : Measure ℝ := volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)
    have hμW_prob : IsProbabilityMeasure μW := ⟨by
      dsimp only [μW]; rw [← hbasic.hasLaw_W.map_eq,
        Measure.map_apply hbasic.measurable_W MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let E : Set (ℝ × ℝ) := {p | p.1 ∈ Icc δ η ∧ 0 < p.2 ∧ p.2 ≤ δ ^ 2 / p.1 ^ 2}
    have hE_meas : MeasurableSet E := (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.div (measurable_fst.pow_const 2))))
    have hZW : HasLaw (fun ω ↦ (Z 0 ω, W 0 ω)) (μZ.prod μW) P :=
      (indepFun_iff_hasLaw_prodMk_prod hbasic.hasLaw_Z hbasic.hasLaw_W).mp hbasic.indepFun
    have hP_ge : (μZ.prod μW) E ≤ P {ω | X 0 ω ∈ S} := by
      rw [← hZW.map_eq,
        Measure.map_apply (hbasic.measurable_Z.prodMk hbasic.measurable_W) hE_meas]
      refine measure_mono fun ω ⟨hz, _, hw_le⟩ ↦ ?_
      have hz_pos : 0 < Z 0 ω := hδ_pos.trans_le hz.1
      have hsw_le : √(W 0 ω) ≤ δ / Z 0 ω :=
        Real.sqrt_sq (div_pos hδ_pos hz_pos).le ▸ div_pow δ (Z 0 ω) 2 ▸ Real.sqrt_le_sqrt hw_le
      have hmul_le : √(W 0 ω) * Z 0 ω ≤ δ :=
        (mul_le_mul_of_nonneg_right hsw_le hz_pos.le).trans_eq (div_mul_cancel₀ _ hz_pos.ne')
      have hmul_nn : 0 ≤ √(W 0 ω) * Z 0 ω := mul_nonneg (Real.sqrt_nonneg _) hz_pos.le
      rw [mem_ofPred_eq, hiid.repr 0 ω]; exact ⟨by linarith, by linarith⟩
    have hlower : ENNReal.ofReal (cZ * (δ / 2) * Real.log (η / δ)) ≤ (μZ.prod μW) E := by
      rw [Measure.prod_apply hE_meas]
      have hint_inv : IntegrableOn (fun z : ℝ ↦ cZ * (δ / 2) * z⁻¹) (Ioc δ η) volume :=
        (continuousOn_const.mul ((continuousOn_id : ContinuousOn (fun z : ℝ ↦ z) (Icc δ η)).inv₀
          fun _ hz ↦ (hδ_pos.trans_le hz.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← (by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos hη_pos] :
          ∫ z in δ..η, cZ * (δ / 2) * z⁻¹ = cZ * (δ / 2) * Real.log (η / δ)),
        intervalIntegral.integral_of_le hδ_lt_η.le,
        ofReal_integral_eq_lintegral_ofReal hint_inv (ae_restrict_of_forall_mem measurableSet_Ioc
          fun z hz ↦ mul_nonneg (mul_nonneg hcZ_pos.le (half_pos hδ_pos).le)
            (inv_pos.mpr (hδ_pos.trans hz.1)).le)]
      have h_z_bd : ∀ z ∈ Ioc δ η, ENNReal.ofReal (cZ * (δ / 2) * z⁻¹) ≤
          ENNReal.ofReal (gZ z) * μW (Prod.mk z ⁻¹' E) := fun z hz ↦ by
        have hz_pos : 0 < z := hδ_pos.trans hz.1
        have hpre : Prod.mk z ⁻¹' E = Ioc 0 (δ ^ 2 / z ^ 2) := by ext w; simp [E, hz.1.le, hz.2]
        have hW_eq : μW (Ioc 0 (δ ^ 2 / z ^ 2)) = ENNReal.ofReal (1 - Real.exp (-(δ / z))) := by
          rw [show μW (Ioc 0 (δ ^ 2 / z ^ 2)) = P {ω | W 0 ω ≤ δ ^ 2 / z ^ 2} by
              rw [show {ω | W 0 ω ≤ δ ^ 2 / z ^ 2} = W 0 ⁻¹' Ioc 0 (δ ^ 2 / z ^ 2) by
                  ext ω; simp [hbasic.pos_W ω],
                ← Measure.map_apply hbasic.measurable_W measurableSet_Ioc,
                hbasic.hasLaw_W.map_eq],
            ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def,
            ← cdfW_eq_measureReal (weightMeasure_def gW ▸ hbasic.hasLaw_W) (δ ^ 2 / z ^ 2),
            hcdf _ (div_pos (sq_pos_of_pos hδ_pos) (sq_pos_of_pos hz_pos)).le,
            show (δ ^ 2 / z ^ 2) ^ (1 / 2 : ℝ) = δ / z by
              rw [← div_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_pos hδ_pos hz_pos).le]]
        have h1exp : (δ / 2) * z⁻¹ ≤ 1 - Real.exp (-(δ / z)) := by
          have hdz_pos : 0 < δ / z := div_pos hδ_pos hz_pos
          have hdiv := div_le_div_of_nonneg_left hdz_pos.le (by positivity)
            (by linarith [(div_le_one hz_pos).mpr hz.1.le] : 1 + δ / z ≤ 2)
          rw [show (δ / z) / (1 + δ / z) = 1 - (1 + δ / z)⁻¹ by
            field_simp [(by linarith : 1 + δ / z ≠ 0)]; ring] at hdiv
          have hexp_le : Real.exp (-(δ / z)) ≤ (1 + δ / z)⁻¹ := Real.exp_neg (δ / z) ▸
            inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (δ / z)])
          linarith [show (δ / z) / 2 = (δ / 2) * z⁻¹ by ring]
        have hgZ_ge : cZ ≤ gZ z := by
          have hdz : dist z 0 < η₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
            exact hz.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₀))
          linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hη₀_bd hdz)).1,
            show gZ 0 - cZ = cZ by dsimp only [cZ]; ring]
        rw [hpre, hW_eq, ← ENNReal.ofReal_mul (hbasic.pos_gZ z).le]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_assoc]
          exact mul_le_mul hgZ_ge h1exp
            (mul_nonneg (half_pos hδ_pos).le (inv_pos.mpr hz_pos).le) (hbasic.pos_gZ z).le)
      calc ∫⁻ z in Ioc δ η, ENNReal.ofReal (cZ * (δ / 2) * z⁻¹)
          ≤ ∫⁻ z in Ioc δ η, ENNReal.ofReal (gZ z) * μW (Prod.mk z ⁻¹' E) :=
            setLIntegral_mono' measurableSet_Ioc h_z_bd
        _ = ∫⁻ z, ENNReal.ofReal (gZ z) *
              (Ioc δ η).indicator (fun w ↦ μW (Prod.mk w ⁻¹' E)) z := by
            rw [← lintegral_indicator measurableSet_Ioc]
            exact lintegral_congr fun z ↦ by by_cases hz : z ∈ Ioc δ η <;> simp [hz]
        _ = ∫⁻ z, (Ioc δ η).indicator (fun w ↦ μW (Prod.mk w ⁻¹' E)) z ∂μZ :=
            (lintegral_withDensity_eq_lintegral_mul _
              hbasic.continuous_gZ.measurable.ennreal_ofReal
              ((measurable_measure_prodMk_left hE_meas).indicator measurableSet_Ioc)).symm
        _ ≤ ∫⁻ z, μW (Prod.mk z ⁻¹' E) ∂μZ := lintegral_mono fun z ↦ Set.indicator_le_self _ _ z
    have hcmp := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_pos.le
      (by linarith : 0 ≤ 2 * δ))).mp (hlower.trans (hP_ge.trans hupper))
    have hlog_ge : 4 * M / cZ + 1 ≤ Real.log (η / δ) :=
      (Real.log_exp _).symm.trans_le <| Real.log_le_log (Real.exp_pos _)
        ((le_div_iff₀ hδ_pos).mpr <| (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_right _ _)) (Real.exp_pos _).le).trans_eq (by
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]))
    have hlog_le : Real.log (η / δ) ≤ 4 * M / cZ :=
      (le_div_iff₀ hcZ_pos).mpr ((mul_le_mul_iff_right₀ hδ_pos).mp (by linarith))
    linarith

/-- Erratum (`sts-review.tex:238`): for `β = 1` and `γ = 2 > 1`, a smooth positive density `g_W`
satisfying `HasLaw (Z 0) (gaussianReal 0 1) P`, `IsBasicAssumption`, and `IsIidSample` with
`cdfW gW u ~ u * |log u|^2` as `u → 0⁺` has `E[1 / W] = +∞`, refuting `sts-review.tex:238`'s
claim that `E[1 / W] < ∞` for `γ > 1`. -/
theorem counterexample_beta_one_log_gamma_gt_one (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      cdfW gW ~[𝓝[>] 0] (fun u ↦ u * |Real.log u| ^ (2 : ℝ)) ∧
      expInvWENN P (W 0) = ⊤ := by
  obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
    exists_cdfW_asymp_rpow_mul_log 1 2 1 μ one_pos one_pos
  have hcdf1 : cdfW gW ~[𝓝[>] 0] (fun u ↦ 1 * u * |Real.log u| ^ (2 : ℝ)) := by
    simpa only [Real.rpow_one, one_mul] using hcdf
  refine ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid,
    by simpa only [one_mul] using hcdf1,
    (expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp hbasic one_pos 2 hcdf1).mpr (by norm_num)⟩

/-- Erratum (`sts-review.tex:286`): Theorem 1(A) limit is `V / √U_β`, not `U_β * V`. At `β = 1/2`,
under `(gaussianReal 0 1).prod (stableSubLaw (1/2))`, `(V / √U_{1/2})^2` is integrable while
`(U_{1/2} * V)^2` is not, so `U_{1/2} * V` and `V / √U_{1/2}` are not identically distributed. -/
theorem counterexample_thm_main_partA_wrong_factor :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (stableSubLaw (1 / 2))
    ¬ IdentDistrib (fun p : ℝ × ℝ ↦ p.1 * p.2) (fun p : ℝ × ℝ ↦ p.1 / √p.2) P P := by
  intro P hid
  have hprob : IsProbabilityMeasure (stableSubLaw (1 / 2)) :=
    isProbabilityMeasure_stableSubLaw (by norm_num) (by norm_num)
  have h_rhs : Integrable (fun p : ℝ × ℝ ↦ (p.1 / √p.2) ^ 2) P := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2⁻¹) P :=
      (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.mul_prod
        (integrable_inv_stableSubLaw (by norm_num) (by norm_num))
    have hnull : P ((univ : Set ℝ) ×ˢ Iic 0) = 0 := by
      dsimp only [P]
      rw [Measure.prod_prod, stableSubLaw_Iic_zero (by norm_num) (by norm_num), mul_zero]
    refine hprod.congr (by
      rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hnull
      simp only [mem_ofPred_eq, mem_prod, mem_univ, mem_Iic, true_and] at hp ⊢
      by_contra hpos
      exact hp (by rw [div_pow, Real.sq_sqrt (lt_of_not_ge hpos).le, div_eq_mul_inv]))
  have h_lhs' : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) P :=
    (((hid.comp (continuous_pow 2).measurable).integrable_iff).mpr h_rhs).congr
      (Eventually.of_forall fun p ↦ by dsimp only [Function.comp_apply]; ring)
  have h_ne0 : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 := by
    rw [ae_iff, show {z : ℝ | ¬ z ≠ 0} = {0} by ext; simp, gaussianReal_apply 0 one_ne_zero {0},
      setLIntegral_measure_zero {0} (fun x ↦ gaussianPDF 0 1 x) (by simp)]
  obtain ⟨z, hz_int, hz_ne⟩ :=
    (((integrable_prod_iff h_lhs'.aestronglyMeasurable).mp h_lhs').1.and h_ne0).exists
  have hsq : Integrable (fun u : ℝ ↦ u ^ 2) (stableSubLaw (1 / 2)) :=
    (hz_int.const_mul (z ^ 2)⁻¹).congr
      (Eventually.of_forall fun u ↦ by field_simp [pow_ne_zero 2 hz_ne])
  exact not_integrable_id_stableSubLaw (by norm_num) (by norm_num)
    (Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
        nlinarith [sq_nonneg (|u| - 1), sq_abs u]))

/-- Erratum (`sts-review.tex:286`): full `TendstoInDistribution` refutation of Theorem 1(A)'s
stated limit `U_β * V` on an explicit i.i.d. Weibull(1/2) Gaussian variance-mixture model
for any independent `V ~ N(0, 1)` and `U ~ stableSubLaw (1 / 2)`. -/
theorem counterexample_thm_main_partA_wrong_factor_tendsto (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) (1 / 2) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {V U : Ω' → ℝ},
        HasLaw V (gaussianReal 0 1) P' → HasLaw U (stableSubLaw (1 / 2)) P' → IndepFun V U P' →
        ¬ TendstoInDistribution
            (fun (n : ℕ) ω ↦ √(scaleB gW n) * (wlsEstimate X W n ω - μ)) atTop
            (fun ω' ↦ U ω' * V ω') (fun _ ↦ P) P' := by
  obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, _, hcdf⟩ :=
    exists_weibull_iid_witness (1 / 2) μ (by norm_num)
  have hcdf_eq : cdfW gW ~[𝓝[>] 0] (fun u ↦ u ^ (1 / 2 : ℝ)) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ (mem_Ioi.mp hx).ne')
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.sqrt_eq_rpow, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact tendsto_nhdsWithin_iff.mpr ⟨h0,
        eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ Real.rpow_pos_of_pos hu _⟩
    refine Asymptotics.isEquivalent_of_tendsto_one ((hslope.comp hrpow).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Function.comp_apply, Pi.div_apply]
    rw [slope_def_field, sub_zero, neg_zero, Real.exp_zero, sub_self, sub_zero, hcdf u hu.le]
  have hrv0 : Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ u ^ (1 / 2 : ℝ)) (1 / 2) := by
    simpa only [one_mul, Real.rpow_zero, mul_one] using
      isRegularlyVaryingAtZero_rpow_mul_abs_log_log (β := (1 / 2 : ℝ)) (γ := 0) (δ := 0) one_pos
  have hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) (1 / 2) :=
    Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
      ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0).of_isEquivalent
        (hcdf_eq.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
  refine ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hrv, ?_⟩
  intro Ω' _ P' _ V U hV hU hVU hwrong
  have htrue := tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub hbasic hiid hZ0
    (by norm_num) (by norm_num) hrv hV hU hVU
  have hprob_U : IsProbabilityMeasure (stableSubLaw (1 / 2)) :=
    isProbabilityMeasure_stableSubLaw (by norm_num) (by norm_num)
  have hjoint := (indepFun_iff_hasLaw_prodMk_prod hV hU).mp hVU
  have hmap_eq : P'.map (fun ω' ↦ U ω' * V ω') = P'.map (fun ω' ↦ V ω' / √(U ω')) :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hwrong.tendsto htrue.tendsto)
  let Q : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (stableSubLaw (1 / 2))
  have hid_eq : Q.map (fun p : ℝ × ℝ ↦ p.1 * p.2) = Q.map (fun p : ℝ × ℝ ↦ p.1 / √p.2) := by
    have hm_mul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
    have hm_div : Measurable (fun p : ℝ × ℝ ↦ p.1 / √p.2) :=
      measurable_fst.div measurable_snd.sqrt
    have hm_pair : AEMeasurable (fun ω' ↦ (V ω', U ω')) P' :=
      hV.aemeasurable.prodMk hU.aemeasurable
    have hL : Q.map (fun p : ℝ × ℝ ↦ p.1 * p.2) = P'.map (fun ω' ↦ U ω' * V ω') := by
      dsimp only [Q]
      rw [← hjoint.map_eq, AEMeasurable.map_map_of_aemeasurable hm_mul.aemeasurable hm_pair]
      congr 1; ext ω'; dsimp only [Function.comp_apply]; ring
    have hR : Q.map (fun p : ℝ × ℝ ↦ p.1 / √p.2) = P'.map (fun ω' ↦ V ω' / √(U ω')) := by
      dsimp only [Q]
      rw [← hjoint.map_eq, AEMeasurable.map_map_of_aemeasurable hm_div.aemeasurable hm_pair]
      rfl
    exact hL.trans (hmap_eq.trans hR.symm)
  exact counterexample_thm_main_partA_wrong_factor
    ⟨(measurable_fst.mul measurable_snd).aemeasurable,
      (measurable_fst.div measurable_snd.sqrt).aemeasurable, hid_eq⟩

/-- Erratum (`sts-review.tex:445-448`): three obstructions to the un-squared Section 5 Lemma
claiming `B(t) = C(t)` with `β = 1 / (2 * α) ∈ (1 / 2, 1)`, using the everywhere-positive
and everywhere-strictly-increasing smooth function `f(t) = √(t^2 + 1) + t ~ 2t`:
(1) `C(t) = (f t) ^ (3 / 4)` has index `3 / 4 > 1 / 2` and `∀ t : ℝ, 0 < C t ∧ 0 < C' t`, yet
`scaleB gW` cannot satisfy `∀ᶠ t in atTop, scaleB gW t = C t` for any `β ∈ (0, 1)`;
(2) `C(t) = f t` has index `1 > 1 / 2` and `∀ t : ℝ, 0 < C t ∧ 0 < C' t`, yet
`¬ (∀ t > 1, √(scaleB gW t) = C t)` and `¬ (∀ t > 1, scaleB gW t = C t)`;
(3) `C(t) = (f t) ^ 2` has index `α = 2 > 1 / 2` and `∀ t : ℝ, 0 < C t ∧ 0 < C' t`, yet
`1 / (2 * α) = 1 / 4 ∉ (1 / 2, 1)`. -/
theorem counterexample_sec5_lemma_rate_vs_B :
    let f : ℝ → ℝ := fun t ↦ √(t ^ 2 + 1) + t
    let f' : ℝ → ℝ := fun t ↦ f t / √(t ^ 2 + 1)
    let C₁ : ℝ → ℝ := fun t ↦ (f t) ^ (3 / 4 : ℝ)
    let C₁' : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * (f t) ^ (-1 / 4 : ℝ) * f' t
    let C₃ : ℝ → ℝ := fun t ↦ (f t) ^ (2 : ℝ)
    let C₃' : ℝ → ℝ := fun t ↦ 2 * (f t) ^ (1 : ℝ) * f' t
    (Asymptotics.IsRegularlyVarying C₁ (3 / 4) ∧
      (1 / 2 : ℝ) < 3 / 4 ∧
      (∀ t : ℝ, 0 < C₁ t ∧ HasDerivAt C₁ (C₁' t) t ∧ 0 < C₁' t) ∧
      ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Z W : Ω → ℝ) (gZ gW : ℝ → ℝ) (β : ℝ),
          IsBasicAssumption P Z W gZ gW ∧ 0 < β ∧ β < 1 ∧
          Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β ∧
          ∀ᶠ t in atTop, scaleB gW t = C₁ t) ∧
    (Asymptotics.IsRegularlyVarying f 1 ∧
      (1 / 2 : ℝ) < 1 ∧
      (∀ t : ℝ, 0 < f t ∧ HasDerivAt f (f' t) t ∧ 0 < f' t) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ},
        IsBasicAssumption P Z W gZ gW →
          ¬ (∀ t > 1, √(scaleB gW t) = f t) ∧ ¬ (∀ t > 1, scaleB gW t = f t)) ∧
    (Asymptotics.IsRegularlyVarying C₃ 2 ∧
      (1 / 2 : ℝ) < 2 ∧
      (∀ t : ℝ, 0 < C₃ t ∧ HasDerivAt C₃ (C₃' t) t ∧ 0 < C₃' t) ∧
      1 / (2 * (2 : ℝ)) ∉ Ioo (1 / 2 : ℝ) 1) := by
  intro f f' C₁ C₁' C₃ C₃'
  have hf_pos : ∀ t : ℝ, 0 < f t := fun t ↦ by
    have hlt : √(t ^ 2) < √(t ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    rw [Real.sqrt_sq_eq_abs] at hlt
    linarith [neg_le_abs t]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const 1).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + 1)) (t / √(t ^ 2 + 1)) t := by
      have hr : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) ^ (1 / 2 : ℝ)) (t / √(t ^ 2 + 1)) t := by
        refine ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
          (Or.inl (by positivity : t ^ 2 + 1 ≠ 0))).comp t hsq).congr_deriv ?_
        rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow]
        ring
      simpa only [Function.comp_apply, Real.sqrt_eq_rpow] using hr
    refine (hsqrt.add (hasDerivAt_id t)).congr_deriv ?_
    dsimp only [f', f]
    have hsp : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hsp.ne']
    ring
  have hf'_pos : ∀ t : ℝ, 0 < f' t :=
    fun t ↦ div_pos (hf_pos t) (Real.sqrt_pos.mpr (by positivity))
  have hf_eq : f ~[atTop] (fun t : ℝ ↦ 2 * t) := by
    have hinv2 : Tendsto (fun t : ℝ ↦ (√(1 + (t⁻¹) ^ 2) + 1) / 2) atTop (𝓝 1) := by
      have hsq : Tendsto (fun t : ℝ ↦ 1 + (t⁻¹) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)
      rw [zero_pow (by norm_num), add_zero] at hsq
      have h1 : Tendsto (fun t : ℝ ↦ (√(1 + (t⁻¹) ^ 2) + 1) / 2) atTop (𝓝 ((√1 + 1) / 2)) :=
        ((Real.continuous_sqrt.continuousAt.tendsto.comp hsq).add tendsto_const_nhds).div_const 2
      simpa [Real.sqrt_one, show (1 + 1 : ℝ) / 2 = 1 by norm_num] using h1
    refine Asymptotics.isEquivalent_of_tendsto_one (hinv2.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply, f]
    have hsq_div : √(t ^ 2 + 1) / t = √(1 + (t⁻¹) ^ 2) := by
      conv_lhs => rhs; rw [← Real.sqrt_sq ht.le]
      rw [← Real.sqrt_div (by positivity : 0 ≤ t ^ 2 + 1), add_div,
        div_self (sq_pos_of_pos ht).ne', one_div, inv_pow]
    rw [show (√(t ^ 2 + 1) + t) / (2 * t) = (√(t ^ 2 + 1) / t + 1) / 2 by
      field_simp [ht.ne'], hsq_div]
  have hf_rv : Asymptotics.IsRegularlyVarying f 1 := by
    have h2t : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ 2 * t) 1 := by
      have h0 := (Asymptotics.isSlowlyVarying_const two_pos).isRegularlyVarying.mul
        ((Asymptotics.isRegularlyVarying_rpow 1).congr
          (Eventually.of_forall fun _ ↦ Real.rpow_one _))
      simpa only [zero_add] using h0
    exact h2t.of_isEquivalent hf_eq
  refine ⟨⟨by simpa only [mul_one] using hf_rv.rpow_const (3 / 4), by norm_num, fun t ↦ ?_, ?_⟩,
    ⟨hf_rv, by norm_num, fun t ↦ ⟨hf_pos t, hf_deriv t, hf'_pos t⟩, ?_⟩,
    ⟨by simpa only [mul_one] using hf_rv.rpow_const 2, by norm_num, fun t ↦ ?_, ?_⟩⟩
  · refine ⟨Real.rpow_pos_of_pos (hf_pos t) _, ?_,
      mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hf_pos t) _)) (hf'_pos t)⟩
    have hd := ((Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ))
      (Or.inl (hf_pos t).ne')).comp t (hf_deriv t))
    refine hd.congr_deriv ?_
    dsimp only [C₁']; norm_num
  · rintro ⟨Ω, _, P, _, Z, W, gZ, gW, β, hbasic, hβ0, hβ1, hG_rv, hev⟩
    have hB_rv : Asymptotics.IsRegularlyVarying (scaleB gW) β⁻¹ :=
      isRegularlyVarying_scaleB (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW
        hbasic.integral_gW hβ0 hG_rv
    have hC₁_rv : Asymptotics.IsRegularlyVarying C₁ (3 / 4) := by
      simpa only [mul_one] using hf_rv.rpow_const (3 / 4)
    have hidx := hB_rv.index_unique (hC₁_rv.congr (hev.mono fun _ h ↦ h.symm))
    linarith [(by rw [← inv_inv β, hidx]; norm_num : β = 4 / 3)]
  · intro Ω _ P _ Z W gZ gW hbasic
    have hB_lim := tendsto_scaleB_nhdsGT_one (fun _ hw ↦ hbasic.pos_gW hw)
      hbasic.integrableOn_gW hbasic.integral_gW
    have hf_lim : Tendsto f (𝓝[>] 1) (𝓝 (√2 + 1)) := by
      have hc : Continuous f := (Real.continuous_sqrt.comp
        ((continuous_pow 2).add continuous_const)).add continuous_id
      exact ((hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))).trans_eq (by dsimp only [f]; norm_num)
    have hpos : 0 < √2 + 1 := by positivity
    refine ⟨fun hsqrt ↦ ?_, fun hB ↦ ?_⟩
    · have h0 : Tendsto (fun t ↦ √(scaleB gW t)) (𝓝[>] 1) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hB_lim
      linarith [tendsto_nhds_unique (h0.congr' (eventually_mem_nhdsWithin.mono hsqrt)) hf_lim]
    · linarith [tendsto_nhds_unique (hB_lim.congr' (eventually_mem_nhdsWithin.mono hB)) hf_lim]
  · refine ⟨Real.rpow_pos_of_pos (hf_pos t) _, ?_,
      mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hf_pos t) _)) (hf'_pos t)⟩
    have hd := ((Real.hasDerivAt_rpow_const (p := (2 : ℝ))
      (Or.inl (hf_pos t).ne')).comp t (hf_deriv t))
    refine hd.congr_deriv ?_
    dsimp only [C₃']; norm_num
  · simp only [mem_Ioo, not_and, not_lt]; norm_num

/-- Erratum (`sts-review.tex:480, 496`): for `β = 1, γ = -2 < -1`, a smooth positive `g_W`
satisfying `HasLaw (Z 0) (gaussianReal 0 1) P`, `IsBasicAssumption`, and `IsIidSample` with
`cdfW gW u ~ u * |log u| ^ (-2)` has `expInvWENN P (W 0) ≠ ⊤`, refuting `γ ≤ -1 ↔ E[1/W] = ∞`
(`sts-review.tex:480`) and `γ < -1` (`sts-review.tex:496`). -/
theorem counterexample_gamma_lt_neg_one_finite_exp (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      cdfW gW ~[𝓝[>] 0] (fun u ↦ u * |Real.log u| ^ (-2 : ℝ)) ∧
      expInvWENN P (W 0) ≠ ⊤ := by
  obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
    exists_cdfW_asymp_rpow_mul_log 1 (-2) 1 μ one_pos one_pos
  have hcdf1 : cdfW gW ~[𝓝[>] 0] (fun u ↦ 1 * u * |Real.log u| ^ (-2 : ℝ)) := by
    simpa only [Real.rpow_one, one_mul] using hcdf
  refine ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid,
    by simpa only [one_mul] using hcdf1, fun htop ↦ ?_⟩
  have hge := (expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp hbasic one_pos (-2) hcdf1).mp htop
  linarith

end Papers.arxiv_2605_00198
