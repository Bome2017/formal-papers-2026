module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.ConstraintsAndPrior
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Proximal Geometry, TV Convergence, Projections, and Calibration

Formalizes Section 3 (`sec:comp`, `sec:projections`, `para:two_var_example`, `fig:proximal-disk`,
Calibration of `R_max` and `H_int`) and Appendix A.1 (`sec:sampling`) of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`):

- Moreau--Yosida envelope, Hilbert projection, gradient, and restoring force of `\delta_E`;
- Softly constrained posterior propriety and TV convergence to `μ[|E]` as `λ ↓ 0`;
- Ball, box, and half-space projections, disk level sets (`fig:proximal-disk`), QP equivalence
  (`eq:quadratic_program`), and heredity constraint vectors;
- Closed-form `p = 2` heredity projection (`eq:projection-p2`), penalty, and HMC gradient;
- MH ratio cancellation, HMC force decomposition, `R_max`, and exchangeable `H_int` expectation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2610_38879

private lemma proxWeight_eq {H : Type*} [PseudoMetricSpace H] (E : Set H) (lam : ℝ) (η : H) :
    proxWeight E lam η = Real.exp (-(Metric.infDist η E) ^ 2 / (2 * lam)) := (rfl)

private lemma proxNormConst_eq {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) :
    proxNormConst μ E lam = ∫ η, proxWeight E lam η ∂μ := (rfl)

private lemma proxConstrainedMeasure_eq {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) :
    proxConstrainedMeasure μ E lam = ((ENNReal.ofReal (proxNormConst μ E lam))⁻¹ •
      μ.withDensity (fun η ↦ ENNReal.ofReal (proxWeight E lam η))) := (rfl)

private lemma mem_heredityConstraintSet_eq {p : ℕ} {η : EuclideanSpace ℝ (MainOrInter p)} :
    η ∈ heredityConstraintSet p ↔ ∀ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
      η (Sum.inr jk) ≤ (1 / 2 : ℝ) * (η (Sum.inl jk.1.1) + η (Sum.inl jk.1.2)) := Iff.rfl

section MoreauYosidaIndicatorAndProjection

/-- Properness, epigraph convexity, and lower semicontinuity of `\delta_E` (`sec:comp`). -/
theorem charIndicator_isProper_convex_lsc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {E : Set H} (hne : E.Nonempty) (hclosed : IsClosed E)
    (hconv : Convex ℝ E) :
    TauCeti.IsProper (VariationalAnalysis.charIndicator E) ∧
      Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator E p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (VariationalAnalysis.charIndicator E) :=
  ⟨TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot E,
      let ⟨x₀, hx₀⟩ := hne; ⟨x₀, by simp [hx₀]⟩⟩,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed⟩

/-- Distance from `t` to `GameTheory.hilbertProjection E ... t` equals `Metric.infDist t E`. -/
theorem norm_sub_hilbertProjection_eq_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {E : Set H} (hne : E.Nonempty) (hcomp : IsComplete E)
    (hconv : Convex ℝ E) (t : H) :
    ‖t - GameTheory.hilbertProjection E hne hcomp hconv t‖ = Metric.infDist t E := by
  rw [GameTheory.norm_sub_hilbertProjection_eq_iInf, Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {E : Set H} (hne : E.Nonempty) (hclosed : IsClosed E) (hconv : Convex ℝ E)
  {lam : ℝ≥0} (hlam : 0 < lam)
include hne hclosed hconv hlam

/-- Proximal map of `\delta_E` equals the Hilbert metric projection (`eq:projection-operator`). -/
theorem proximalMap_charIndicator_eq_hilbertProjection (t : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator E) lam t =
      GameTheory.hilbertProjection E hne hclosed.isComplete hconv t := by
  symm; have hreg := charIndicator_isProper_convex_lsc hne hclosed hconv
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hreg.1 hreg.2.1 hreg.2.2 hlam,
    TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top t _, fun z _hz ↦ ?_⟩
  by_cases hzm : z ∈ E
  · have hp := GameTheory.hilbertProjection_mem E hne hclosed.isComplete hconv t
    rw [VariationalAnalysis.charIndicator_of_mem hp, VariationalAnalysis.charIndicator_of_mem hzm,
      zero_add, zero_add, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine ENNReal.div_le_div_right (pow_le_pow_left' ?_ 2) _
    rw [edist_dist, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, GameTheory.norm_sub_hilbertProjection_eq_iInf]
    have hbdd : BddBelow (Set.range fun w : ↥E ↦ ‖t - w.1‖) :=
      ⟨0, Set.forall_mem_range.2 fun _w ↦ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨z, hzm⟩
  · rw [VariationalAnalysis.charIndicator_of_notMem hzm,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]; exact le_top

/-- Moreau--Yosida envelope of `\delta_E` equals `(2λ)⁻¹ ‖t - P_E(t)‖² = (2λ)⁻¹ dist(t, E)²`
(`eq:my-envelope-indicator`). -/
theorem moreauEnvelope_charIndicator_eq_half_norm_sq (t : H) :
    TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam t =
        (2 * (lam : ℝ))⁻¹ *
          ‖t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t‖ ^ 2 ∧
      TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam t =
        (2 * (lam : ℝ))⁻¹ * Metric.infDist t E ^ 2 := by
  have hreg := charIndicator_isProper_convex_lsc hne hclosed hconv
  have h1 : TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam t =
      (2 * (lam : ℝ))⁻¹ *
        ‖t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t‖ ^ 2 := by
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hreg.1 hreg.2.1 hreg.2.2 hlam t,
      proximalMap_charIndicator_eq_hilbertProjection hne hclosed hconv hlam t,
      VariationalAnalysis.charIndicator_of_mem
        (GameTheory.hilbertProjection_mem E hne hclosed.isComplete hconv t)]
    simp [div_eq_inv_mul, mul_comm]
  exact ⟨h1, by rw [h1, norm_sub_hilbertProjection_eq_infDist]⟩

/-- `proxWeight E λ η = exp (-δ_E^λ(η))`. -/
theorem proxWeight_eq_exp_neg_moreauEnvelope (η : H) :
    proxWeight E (lam : ℝ) η =
      Real.exp (-TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam η) := by
  rw [proxWeight_eq, (moreauEnvelope_charIndicator_eq_half_norm_sq hne hclosed hconv hlam η).2]
  congr 1; ring

/-- Fréchet differentiability of `\delta_E^\lambda` with gradient `\lambda^{-1}(t - P_E(t))`
(`sec:sampling`). -/
theorem hasGradientAt_moreauEnvelope_charIndicator (t : H) :
    HasGradientAt (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam)
      ((lam : ℝ)⁻¹ • (t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t)) t := by
  have hreg := charIndicator_isProper_convex_lsc hne hclosed hconv
  simpa only [proximalMap_charIndicator_eq_hilbertProjection hne hclosed hconv hlam t] using
    TauCeti.hasGradientAt_moreauEnvelope hreg.1 hreg.2.1 hreg.2.2 hlam t

/-- Gradient formula `\nabla \delta_E^\lambda(t) = \lambda^{-1}(t - P_E(t))` (`sec:sampling`). -/
theorem gradient_moreauEnvelope_charIndicator (t : H) :
    ∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam) t =
      (lam : ℝ)⁻¹ • (t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t) :=
  (hasGradientAt_moreauEnvelope_charIndicator hne hclosed hconv hlam t).gradient

/-- `\lambda^{-1}`-Lipschitz continuity of `\nabla \delta_E^\lambda` (`sec:sampling`). -/
theorem lipschitzWith_gradient_moreauEnvelope_charIndicator :
    LipschitzWith lam⁻¹ (∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam)) :=
  have hreg := charIndicator_isProper_convex_lsc hne hclosed hconv
  TauCeti.lipschitzWith_gradient_moreauEnvelope hreg.1 hreg.2.1 hreg.2.2 hlam

/-- Vanishing on `E` and HMC restoring force `-\nabla \delta_E^\lambda(t)` (`sec:sampling`). -/
theorem moreauEnvelope_charIndicator_zero_and_restoringForce (t : H) :
    (t ∈ E → TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam t = 0 ∧
        ∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam) t = 0) ∧
      ⟪-∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam) t,
          GameTheory.hilbertProjection E hne hclosed.isComplete hconv t - t⟫ =
        (lam : ℝ)⁻¹ * ‖t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t‖ ^ 2 ∧
      0 ≤ ⟪-∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam) t,
          GameTheory.hilbertProjection E hne hclosed.isComplete hconv t - t⟫ ∧
      (t ∉ E → 0 < ⟪-∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam) t,
        GameTheory.hilbertProjection E hne hclosed.isComplete hconv t - t⟫) := by
  have hgrad := gradient_moreauEnvelope_charIndicator hne hclosed hconv hlam t
  have hforce : ⟪-∇ (TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam) t,
      GameTheory.hilbertProjection E hne hclosed.isComplete hconv t - t⟫ =
      (lam : ℝ)⁻¹ * ‖t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t‖ ^ 2 := by
    rw [hgrad, show GameTheory.hilbertProjection E hne hclosed.isComplete hconv t - t =
      -(t - GameTheory.hilbertProjection E hne hclosed.isComplete hconv t) by abel,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine ⟨fun ht ↦ ?_, hforce, by rw [hforce]; positivity, fun ht ↦ ?_⟩
  · rw [(moreauEnvelope_charIndicator_eq_half_norm_sq hne hclosed hconv hlam t).1, hgrad,
      GameTheory.hilbertProjection_eq_self hne hclosed.isComplete hconv ht, sub_self, norm_zero,
      smul_zero]; simp
  · rw [hforce]
    exact mul_pos (inv_pos.2 (NNReal.coe_pos.2 hlam)) (sq_pos_of_pos (norm_pos_iff.2
      (sub_ne_zero.2 fun h ↦ ht (h ▸ GameTheory.hilbertProjection_mem E _ _ _ t))))
end
end MoreauYosidaIndicatorAndProjection

section PosteriorProprietyAndTVConvergence

/-- Propriety of softly constrained posteriors (`sec:comp`, `eq:smoothed-posterior`). -/
theorem proxPosterior_propriety
    {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (E : Set H) {L : H → ℝ} (hLnn : ∀ η, 0 ≤ L η) (hLint : Integrable L μ)
    (hLpos : 0 < ∫ η, L η ∂μ) {lam : ℝ} (hlam : 0 < lam) :
    let ν := (ENNReal.ofReal (∫ η, L η ∂μ))⁻¹ • μ.withDensity (fun η ↦ ENNReal.ofReal (L η))
    let πLam := (ENNReal.ofReal (∫ η, proxWeight E lam η * L η ∂μ))⁻¹ •
      μ.withDensity (fun η ↦ ENNReal.ofReal (proxWeight E lam η * L η))
    Integrable (fun η ↦ proxWeight E lam η * L η) μ ∧ 0 < ∫ η, proxWeight E lam η * L η ∂μ ∧
      IsProbabilityMeasure πLam ∧ πLam = proxConstrainedMeasure ν E lam := by
  intro ν πLam
  have hwnn : ∀ η, 0 ≤ proxWeight E lam η * L η := fun η ↦
    mul_nonneg (proxWeight_pos_and_le_one E hlam η).1.le (hLnn η)
  have hint : Integrable (fun η ↦ proxWeight E lam η * L η) μ := hLint.mono'
    ((continuous_proxWeight E lam).measurable.aestronglyMeasurable.mul hLint.aestronglyMeasurable)
    (ae_of_all _ fun η ↦ by
      rw [Real.norm_of_nonneg (hwnn η)]
      exact mul_le_of_le_one_left (hLnn η) (proxWeight_pos_and_le_one E hlam η).2)
  have hpos : 0 < ∫ η, proxWeight E lam η * L η ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg hwnn) fun heq ↦ ?_
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hwnn) hint).1 heq.symm
    linarith [show ∫ η, L η ∂μ = 0 by simpa using integral_congr_ae (hae.mono fun η hη ↦
      (mul_eq_zero.1 hη).resolve_left (proxWeight_pos_and_le_one E hlam η).1.ne')]
  have hπ_univ : πLam Set.univ = 1 := by
    dsimp [πLam]; rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hwnn),
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
  refine ⟨hint, hpos, ⟨hπ_univ⟩, ?_⟩
  have hLae : AEMeasurable (fun η ↦ ENNReal.ofReal (L η)) μ :=
    hLint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hwae : AEMeasurable (fun η ↦ ENNReal.ofReal (proxWeight E lam η)) μ :=
    (continuous_proxWeight E lam).measurable.aemeasurable.ennreal_ofReal
  have hZν : proxNormConst ν E lam = (∫ η, L η ∂μ)⁻¹ * ∫ η, proxWeight E lam η * L η ∂μ := by
    rw [proxNormConst_eq]; dsimp [ν]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hLpos.le, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul₀ hLae
        (ae_of_all _ fun _x ↦ ENNReal.ofReal_lt_top)]
    congr 1; exact integral_congr_ae (ae_of_all _ fun η ↦ by
      simp [ENNReal.toReal_ofReal (hLnn η), mul_comm])
  rw [proxConstrainedMeasure_eq, hZν]; dsimp [πLam, ν]
  rw [withDensity_smul_measure, ← withDensity_mul₀ hLae hwae,
    show (fun η ↦ ENNReal.ofReal (L η)) * (fun η ↦ ENNReal.ofReal (proxWeight E lam η)) =
      fun η ↦ ENNReal.ofReal (proxWeight E lam η * L η) by
        funext η; simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hLnn η), mul_comm],
    smul_smul, ← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.2 hLpos) hpos),
    ← ENNReal.ofReal_inv_of_pos hLpos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos (inv_pos.2 hLpos) hpos).le),
    ← ENNReal.ofReal_inv_of_pos hpos,
    show ((∫ η, L η ∂μ)⁻¹ * ∫ η, proxWeight E lam η * L η ∂μ)⁻¹ * (∫ η, L η ∂μ)⁻¹ =
      (∫ η, proxWeight E lam η * L η ∂μ)⁻¹ by field_simp [hLpos.ne', hpos.ne']]

/-- Pointwise convergence of `proxWeight E λ η` to `E.indicator 1 η` as `λ ↓ 0` for closed `E`.
-/
theorem tendsto_proxWeight_nhdsWithin_zero {H : Type*} [PseudoMetricSpace H] {E : Set H}
    (hne : E.Nonempty) (hclosed : IsClosed E) (η : H) :
    Tendsto (fun lam ↦ proxWeight E lam η) (nhdsWithin 0 (Ioi 0))
      (𝓝 (E.indicator (fun _x ↦ (1 : ℝ)) η)) := by
  by_cases hη : η ∈ E
  · simp only [Set.indicator_of_mem hη]
    exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun lam _hlam ↦ by
      simp [proxWeight_eq, (hclosed.mem_iff_infDist_zero hne).1 hη])
  · have hinf : 0 < Metric.infDist η E := (hclosed.notMem_iff_infDist_pos hne).1 hη
    simp only [Set.indicator_of_notMem hη]
    have hinv : Tendsto (fun lam : ℝ ↦ -((Metric.infDist η E) ^ 2 / 2) * lam⁻¹)
        (nhdsWithin 0 (Ioi 0)) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity)) tendsto_inv_nhdsGT_zero
    refine (Real.tendsto_exp_atBot.comp hinv).congr fun lam ↦ ?_
    simp only [Function.comp_apply, proxWeight_eq]; ring_nf

/-- Convergence of `Z_λ = proxNormConst μ E λ` to `μ.real E` as `λ ↓ 0` (`sec:comp`). -/
theorem tendsto_proxNormConst_nhdsWithin_zero
    {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] {E : Set H} (hclosed : IsClosed E)
    (hEpos : 0 < μ E) :
    Tendsto (fun lam ↦ proxNormConst μ E lam) (nhdsWithin 0 (Ioi 0)) (𝓝 (μ.real E)) := by
  have hEne : E.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hEpos
  simp_rw [proxNormConst_eq]
  rw [show μ.real E = ∫ η, E.indicator (fun _x ↦ (1 : ℝ)) η ∂μ by
    rw [integral_indicator hclosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]]
  exact tendsto_integral_filter_of_dominated_convergence (fun _x ↦ (1 : ℝ))
    (eventually_of_mem self_mem_nhdsWithin fun lam _hlam ↦
      (continuous_proxWeight E lam).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦ ae_of_all _ fun η ↦ by
      rw [Real.norm_of_nonneg (proxWeight_pos_and_le_one E hlam η).1.le]
      exact (proxWeight_pos_and_le_one E hlam η).2)
    (integrable_const 1) (ae_of_all _ fun η ↦ tendsto_proxWeight_nhdsWithin_zero hEne hclosed η)

/-- Quantitative TV bound and convergence of `proxConstrainedMeasure μ E λ` to `μ[|E]` as `λ ↓ 0`
(`sec:comp`, Zhou et al. 2024). -/
theorem tvDist_proxConstrainedMeasure_cond_le_and_tendsto
    {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] {E : Set H} (hclosed : IsClosed E)
    (hEpos : 0 < μ E) :
    (∀ {lam : ℝ}, 0 < lam → tvDist (proxConstrainedMeasure μ E lam) (μ[|E]) ≤
        2 * ((proxNormConst μ E lam - μ.real E) / μ.real E)) ∧
      Tendsto (fun lam ↦ tvDist (proxConstrainedMeasure μ E lam) (μ[|E]))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hEm : MeasurableSet E := hclosed.measurableSet
  have : IsProbabilityMeasure (μ[|E]) := ProbabilityTheory.cond_isProbabilityMeasure hEpos.ne'
  have hZ0pos : 0 < μ.real E := ENNReal.toReal_pos hEpos.ne' (measure_ne_top μ E)
  have hle : ∀ {lam : ℝ}, 0 < lam → tvDist (proxConstrainedMeasure μ E lam) (μ[|E]) ≤
      2 * ((proxNormConst μ E lam - μ.real E) / μ.real E) := by
    intro lam hlam
    have : IsProbabilityMeasure (proxConstrainedMeasure μ E lam) :=
      isProbabilityMeasure_proxConstrainedMeasure μ E hlam
    have hZ := proxNormConst_pos_and_le_one μ E hlam
    have hw_int : Integrable (proxWeight E lam) μ := Integrable.of_bound
      (continuous_proxWeight E lam).aestronglyMeasurable 1 (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (proxWeight_pos_and_le_one E hlam η).1.le]
        exact (proxWeight_pos_and_le_one E hlam η).2)
    have hwE : ∀ η ∈ E, proxWeight E lam η = 1 := fun η hη ↦ by
      simp [proxWeight_eq, Metric.infDist_zero_of_mem hη]
    have hEint : ∫ η, E.indicator (fun _x ↦ (1 : ℝ)) η ∂μ = μ.real E := by
      rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hZ0_le : μ.real E ≤ proxNormConst μ E lam := by
      rw [← hEint, proxNormConst_eq]
      exact integral_mono ((integrable_const 1).indicator hEm) hw_int fun η ↦ by
        by_cases hη : η ∈ E <;> simp [hη, hwE, (proxWeight_pos_and_le_one E hlam η).1.le]
    have hCompl : ∫ η, Eᶜ.indicator (proxWeight E lam) η ∂μ = proxNormConst μ E lam - μ.real E := by
      have hadd := integral_add ((integrable_const 1).indicator hEm) (hw_int.indicator hEm.compl)
      rw [show (fun η ↦ E.indicator (fun _x ↦ (1 : ℝ)) η + Eᶜ.indicator (proxWeight E lam) η) =
          proxWeight E lam by ext η; by_cases hη : η ∈ E <;> simp [hη, hwE],
        ← proxNormConst_eq] at hadd
      linarith [hadd, hEint]
    have hevent : ∀ A : Set H, MeasurableSet A → (proxConstrainedMeasure μ E lam) A ≤
        (μ[|E]) A + ENNReal.ofReal ((proxNormConst μ E lam - μ.real E) / μ.real E) := by
      intro A hAm
      rw [proxConstrainedMeasure_eq, smul_apply, smul_eq_mul, withDensity_apply _ hAm,
        ← ofReal_integral_eq_lintegral_ofReal hw_int.restrict
          (ae_of_all _ fun η ↦ (proxWeight_pos_and_le_one E hlam η).1.le),
        ← ENNReal.ofReal_inv_of_pos hZ.1, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.1.le),
        show (μ[|E]) A = ENNReal.ofReal ((μ.real E)⁻¹ * μ.real (A ∩ E)) by
          rw [ProbabilityTheory.cond_apply hEm μ A, Set.inter_comm,
            ← ENNReal.ofReal_toReal (measure_ne_top μ E),
            ← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ E)),
            ← Measure.real_def, ← Measure.real_def, ← ENNReal.ofReal_inv_of_pos hZ0pos,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hZ0pos.le)],
        ← ENNReal.ofReal_add (by positivity) (div_nonneg (sub_nonneg.2 hZ0_le) hZ0pos.le)]
      have hint_le : ∫ η in A, proxWeight E lam η ∂μ ≤
          μ.real (A ∩ E) + (proxNormConst μ E lam - μ.real E) := by
        rw [← integral_indicator hAm]
        calc ∫ η, A.indicator (proxWeight E lam) η ∂μ
            ≤ ∫ η, ((A ∩ E).indicator (fun _x ↦ (1 : ℝ)) η +
                Eᶜ.indicator (proxWeight E lam) η) ∂μ :=
              integral_mono (hw_int.indicator hAm)
                (((integrable_const 1).indicator (hAm.inter hEm)).add (hw_int.indicator hEm.compl))
                fun η ↦ by by_cases hηA : η ∈ A <;> by_cases hηE : η ∈ E <;>
                  simp [hηA, hηE, hwE, (proxWeight_pos_and_le_one E hlam η).1.le]
          _ = μ.real (A ∩ E) + (proxNormConst μ E lam - μ.real E) := by
              rw [integral_add ((integrable_const 1).indicator (hAm.inter hEm))
                (hw_int.indicator hEm.compl), integral_indicator (hAm.inter hEm), setIntegral_const,
                smul_eq_mul, mul_one, hCompl, Measure.real_def]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (proxNormConst μ E lam)⁻¹ * ∫ η in A, proxWeight E lam η ∂μ
          ≤ (proxNormConst μ E lam)⁻¹ * (μ.real (A ∩ E) + (proxNormConst μ E lam - μ.real E)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hZ.1.le)
        _ ≤ (μ.real E)⁻¹ * (μ.real (A ∩ E) + (proxNormConst μ E lam - μ.real E)) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hZ0pos hZ0_le)
              (add_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hZ0_le))
        _ = (μ.real E)⁻¹ * μ.real (A ∩ E) + (proxNormConst μ E lam - μ.real E) / μ.real E := by
            ring
    simpa [tvDist, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 hZ0_le) hZ0pos.le)] using
      ENNReal.toReal_mono (by finiteness) ((etvDist_le_two_mul_iff (by simp)).2 hevent)
  have htend : Tendsto (fun lam ↦ 2 * ((proxNormConst μ E lam - μ.real E) / μ.real E))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa [sub_self, zero_div, mul_zero] using
      (((tendsto_proxNormConst_nhdsWithin_zero μ hclosed hEpos).sub_const (μ.real E)).div_const
        (μ.real E)).const_mul 2
  exact ⟨hle, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (eventually_of_mem self_mem_nhdsWithin fun lam _hlam ↦ ENNReal.toReal_nonneg)
    (eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦ hle hlam)⟩

end PosteriorProprietyAndTVConvergence

section ClosedFormProjectionsAndQP

/-- Closed-form Euclidean ball projection `\mathcal{P}_{B(0,r)}(t) = (r / \max(r, \|t\|)) t`
(`sec:projections`). -/
theorem hilbertProjection_closedBall_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r : ℝ} (hr : 0 ≤ r) (hne : (Metric.closedBall (0 : H) r).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : H) r))
    (hconv : Convex ℝ (Metric.closedBall (0 : H) r)) (t : H) :
    GameTheory.hilbertProjection (Metric.closedBall (0 : H) r) hne hcomp hconv t =
      (r / max r ‖t‖) • t := by
  symm; refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).2 ⟨?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases ht : ‖t‖ ≤ r
    · rw [max_eq_left ht]; rcases eq_or_lt_of_le hr with rfl | hpos
      · simp [le_antisymm ht (norm_nonneg t)]
      · rw [div_self hpos.ne', one_mul]; exact ht
    · have hlt : r < ‖t‖ := lt_of_not_ge ht
      rw [max_eq_right hlt.le, div_mul_cancel₀ _ (hr.trans_lt hlt).ne']
  · rw [Metric.mem_closedBall, dist_zero_right] at hy
    by_cases ht : ‖t‖ ≤ r
    · rw [max_eq_left ht]; rcases eq_or_lt_of_le hr with rfl | hpos
      · simp [norm_eq_zero.1 (le_antisymm ht (norm_nonneg t))]
      · simp [div_self hpos.ne']
    · have hlt : r < ‖t‖ := lt_of_not_ge ht; have htpos : 0 < ‖t‖ := hr.trans_lt hlt
      rw [max_eq_right hlt.le,
        show t - (r / ‖t‖) • t = (1 - r / ‖t‖) • t by rw [sub_smul, one_smul],
        real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs : ⟪t, y⟫ ≤ (r / ‖t‖) * ‖t‖ ^ 2 :=
        calc ⟪t, y⟫ ≤ ‖t‖ * ‖y‖ := real_inner_le_norm t y
          _ ≤ ‖t‖ * r := mul_le_mul_of_nonneg_left hy (norm_nonneg t)
          _ = (r / ‖t‖) * ‖t‖ ^ 2 := by field_simp [htpos.ne']
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ((div_le_one htpos).2 hlt.le))
        (sub_nonpos.2 hcs)

/-- Projecting onto `closedBall 0 0` returns `0`. -/
theorem hilbertProjection_closedBall_zero_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hne : (Metric.closedBall (0 : H) 0).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : H) 0))
    (hconv : Convex ℝ (Metric.closedBall (0 : H) 0)) (t : H) :
    GameTheory.hilbertProjection (Metric.closedBall (0 : H) 0) hne hcomp hconv t = 0 := by
  simpa using hilbertProjection_closedBall_zero le_rfl hne hcomp hconv t

/-- Level sets, sublevel sets, and radially inward negative gradient for `\delta_{B(0,r)}^\lambda`
(`fig:proximal-disk`). -/
theorem moreauEnvelope_closedBall_disk_geometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {r : ℝ} (hr : 0 ≤ r) {lam : ℝ≥0} (hlam : 0 < lam) :
    {t : H | TauCeti.moreauEnvelope
          (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) r)) lam t = 0} =
        Metric.closedBall (0 : H) r ∧
      (∀ {c : ℝ}, 0 ≤ c →
        {t : H | TauCeti.moreauEnvelope
            (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) r)) lam t ≤ c} =
          Metric.closedBall (0 : H) (r + Real.sqrt (2 * (lam : ℝ) * c))) ∧
      (∀ {c : ℝ}, 0 < c →
        {t : H | TauCeti.moreauEnvelope
            (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) r)) lam t = c} =
          Metric.sphere (0 : H) (r + Real.sqrt (2 * (lam : ℝ) * c))) ∧
      (∀ t : H, r < ‖t‖ → -∇ (TauCeti.moreauEnvelope
        (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) r)) lam) t =
          -((lam : ℝ)⁻¹ * (1 - r / ‖t‖)) • t) := by
  have hne : (Metric.closedBall (0 : H) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr⟩
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have henv : ∀ t : H, TauCeti.moreauEnvelope
      (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) r)) lam t =
      (2 * (lam : ℝ))⁻¹ * (if ‖t‖ ≤ r then 0 else ‖t‖ - r) ^ 2 := fun t ↦ by
    rw [(moreauEnvelope_charIndicator_eq_half_norm_sq hne Metric.isClosed_closedBall
      (convex_closedBall 0 r) hlam t).1, hilbertProjection_closedBall_zero hr]
    congr 2; split_ifs with ht
    · rcases eq_or_lt_of_le hr with rfl | hpos
      · simp [norm_eq_zero.1 (le_antisymm ht (norm_nonneg t))]
      · simp [max_eq_left ht, div_self hpos.ne']
    · have hlt : r < ‖t‖ := lt_of_not_ge ht; have htpos : 0 < ‖t‖ := hr.trans_lt hlt
      rw [max_eq_right hlt.le,
        show t - (r / ‖t‖) • t = (1 - r / ‖t‖) • t by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one htpos).2 hlt.le))]
      field_simp [htpos.ne']
  refine ⟨Set.ext fun t ↦ ?_, fun {c} hc ↦ Set.ext fun t ↦ ?_, fun {c} hc ↦ Set.ext fun t ↦ ?_,
      fun t ht ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, henv t, Metric.mem_closedBall, dist_zero_right]
    by_cases ht : ‖t‖ ≤ r
    · simp [ht]
    · simp [ht, hlam'.ne', sub_ne_zero.2 (lt_of_not_ge ht).ne']
  · rw [Set.mem_ofPred_eq, henv t, Metric.mem_closedBall, dist_zero_right]
    by_cases ht : ‖t‖ ≤ r
    · simp only [ht, ↓reduceIte, sq, mul_zero, hc, true_iff]
      exact ht.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · have hlt : r < ‖t‖ := lt_of_not_ge ht
      simp only [ht, ↓reduceIte, inv_mul_le_iff₀ (show 0 < 2 * (lam : ℝ) by positivity)]
      rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (sub_nonneg.2 hlt.le),
        sub_le_iff_le_add']
  · rw [Set.mem_ofPred_eq, henv t, Metric.mem_sphere, dist_zero_right]
    by_cases ht : ‖t‖ ≤ r
    · simp only [ht, ↓reduceIte, sq, mul_zero]
      have hspos : 0 < Real.sqrt (2 * (lam : ℝ) * c) := Real.sqrt_pos.2 (by positivity)
      exact ⟨fun h ↦ absurd h hc.ne, fun heq ↦ by linarith⟩
    · have hlt : r < ‖t‖ := lt_of_not_ge ht
      simp only [ht, ↓reduceIte, inv_mul_eq_iff_eq_mul₀ (show 2 * (lam : ℝ) ≠ 0 by positivity)]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hs := congrArg Real.sqrt h; rw [Real.sqrt_sq (sub_nonneg.2 hlt.le)] at hs; linarith
      · rw [show ‖t‖ - r = Real.sqrt (2 * (lam : ℝ) * c) by linarith, Real.sq_sqrt (by positivity)]
  · rw [gradient_moreauEnvelope_charIndicator hne Metric.isClosed_closedBall
        (convex_closedBall 0 r) hlam t,
      hilbertProjection_closedBall_zero hr, max_eq_right ht.le,
      show t - (r / ‖t‖) • t = (1 - r / ‖t‖) • t by rw [sub_smul, one_smul], smul_smul, neg_smul]

/-- Box constraint set `\{\bs \in \mathbb{R}^\iota \mid \ell_i \le s_i \le u_i\}`
(`sec:projections`). -/
def boxSet {ι : Type*} (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {s | ∀ i, l i ≤ s i ∧ s i ≤ u i}

/-- `boxSet l u` is convex, closed, and nonempty whenever `∀ i, l i ≤ u i`. -/
theorem boxSet_geometry {ι : Type*} (l u : ι → ℝ) :
    Convex ℝ (boxSet l u) ∧ IsClosed (boxSet l u) ∧
      ((∀ i, l i ≤ u i) → (boxSet l u).Nonempty) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ ?_, ?_, fun hlu ↦ ⟨WithLp.toLp 2 l, fun i ↦
      ⟨le_rfl, hlu i⟩⟩⟩
  · simp only [boxSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hxi := hx i; have hyi := hy i
    constructor <;> nlinarith [show a * l i + b * l i = l i by rw [← add_mul, hab, one_mul],
      show a * u i + b * u i = u i by rw [← add_mul, hab, one_mul]]
  · rw [show boxSet l u = ⋂ i : ι, {s : EuclideanSpace ℝ ι | l i ≤ s i ∧ s i ≤ u i} by
      ext s; simp [boxSet]]
    exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

/-- Closed-form coordinatewise box projection (`sec:projections`). -/
theorem hilbertProjection_boxSet {ι : Type*} [Fintype ι] {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (hne : (boxSet l u).Nonempty) (hcomp : IsComplete (boxSet l u)) (hconv : Convex ℝ (boxSet l u))
    (t : EuclideanSpace ℝ ι) :
    GameTheory.hilbertProjection (boxSet l u) hne hcomp hconv t =
      WithLp.toLp 2 (fun i ↦ max (l i) (min (u i) (t i))) := by
  symm; refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).2 ⟨fun i ↦
    ⟨le_max_left _ _, max_le (hlu i) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _hi ↦ ?_; have hyi := hy i
  rcases le_or_gt (t i) (l i) with htl | hlt
  · simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, min_eq_right (htl.trans (hlu i)),
      max_eq_left htl]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hyi.1) (sub_nonpos.2 htl)
  · rcases le_or_gt (u i) (t i) with hut | htu
    · simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, min_eq_left hut,
        max_eq_right (hlu i)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hyi.2) (sub_nonneg.2 hut)
    · simp [PiLp.sub_apply, min_eq_right htu.le, max_eq_right hlt.le]

/-- Closed half-space `\{\bs \in H \mid \langle g, \bs \rangle \le h\}` (`eq:halfspace-projection`).
-/
def halfspaceSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : H) (h : ℝ) :
    Set H := {s | ⟪g, s⟫ ≤ h}

/-- Explicit half-space projection formula (`eq:halfspace-projection`). -/
def halfspaceProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) (h : ℝ) (t : H) : H := t - (max 0 (⟪g, t⟫ - h) / ‖g‖ ^ 2) • g

/-- `halfspaceSet g h` is convex, closed, and nonempty whenever `g ≠ 0 ∨ 0 ≤ h`. -/
theorem halfspaceSet_geometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) (h : ℝ) :
    Convex ℝ (halfspaceSet g h) ∧ IsClosed (halfspaceSet g h) ∧
      ((g ≠ 0 ∨ 0 ≤ h) → (halfspaceSet g h).Nonempty) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, isClosed_le (continuous_const.inner continuous_id)
      continuous_const, fun hne ↦ ?_⟩
  · simp only [halfspaceSet, Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
    nlinarith [show a * h + b * h = h by rw [← add_mul, hab, one_mul]]
  · rcases hne with hg | hh
    · refine ⟨(h / ‖g‖ ^ 2) • g, ?_⟩
      simp only [halfspaceSet, Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hg))]
    · exact ⟨0, by simp [halfspaceSet, hh]⟩

/-- `halfspaceProjection` equals `GameTheory.hilbertProjection` onto `halfspaceSet`
(`eq:halfspace-projection`). -/
theorem hilbertProjection_halfspaceSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H} {h : ℝ} (hne : (halfspaceSet g h).Nonempty)
    (hcomp : IsComplete (halfspaceSet g h)) (hconv : Convex ℝ (halfspaceSet g h)) (t : H) :
    GameTheory.hilbertProjection (halfspaceSet g h) hne hcomp hconv t =
      halfspaceProjection g h t := by
  symm; refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).2 ⟨?_, fun y hy ↦ ?_⟩
  · rcases eq_or_ne g 0 with rfl | hg0
    · obtain ⟨y₀, hy₀⟩ := hne; simp only [halfspaceSet, Set.mem_ofPred_eq, inner_zero_left] at hy₀
      simp [halfspaceProjection, halfspaceSet, hy₀]
    · by_cases ht : ⟪g, t⟫ ≤ h
      · simp [halfspaceProjection, halfspaceSet, ht]
      · have hgt : h < ⟪g, t⟫ := lt_of_not_ge ht
        simp only [halfspaceProjection, halfspaceSet, Set.mem_ofPred_eq,
          max_eq_right (sub_pos.2 hgt).le, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))]; linarith
  · rcases eq_or_ne g 0 with rfl | hg0
    · simp [halfspaceProjection]
    · by_cases ht : ⟪g, t⟫ ≤ h
      · simp [halfspaceProjection, max_eq_left (sub_nonpos.2 ht)]
      · have hgt : h < ⟪g, t⟫ := lt_of_not_ge ht
        have hgp : ⟪g, halfspaceProjection g h t⟫ = h := by
          simp only [halfspaceProjection, max_eq_right (sub_pos.2 hgt).le, inner_sub_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq]
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))]; ring
        rw [show t - halfspaceProjection g h t = ((⟪g, t⟫ - h) / ‖g‖ ^ 2) • g by
            simp [halfspaceProjection, max_eq_right (sub_pos.2 hgt).le],
          real_inner_smul_left, inner_sub_right, hgp]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_pos.2 hgt).le (sq_nonneg _))
          (sub_nonpos.2 hy)

private lemma half_norm_sub_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s t : H) :
    (1 / 2 : ℝ) * ‖s - t‖ ^ 2 = (1 / 2 : ℝ) * ⟪s, s⟫ + ⟪-t, s⟫ + (1 / 2 : ℝ) * ‖t‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, inner_neg_left, real_inner_comm t s]; ring

/-- Quadratic objective identity and equivalence between `GameTheory.hilbertProjection` and
minimizing `(1/2)⟨s, s⟩ + ⟨-t, s⟩` over `E` (`eq:quadratic_program`). -/
theorem hilbertProjection_iff_isMinOn_qp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {E : Set H} (hne : E.Nonempty) (hcomp : IsComplete E)
    (hconv : Convex ℝ E) (t s : H) :
    (1 / 2 : ℝ) * ‖s - t‖ ^ 2 = (1 / 2 : ℝ) * ⟪s, s⟫ + ⟪-t, s⟫ + (1 / 2 : ℝ) * ‖t‖ ^ 2 ∧
      (s = GameTheory.hilbertProjection E hne hcomp hconv t ↔
        s ∈ E ∧ IsMinOn (fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫ + ⟪-t, x⟫) E s) := by
  refine ⟨half_norm_sub_sq_eq s t, ?_⟩
  have hmin_iff : IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - t‖ ^ 2) E s ↔
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫ + ⟪-t, x⟫) E s := by
    simp only [isMinOn_iff, half_norm_sub_sq_eq]
    exact forall₂_congr fun x _hx ↦ by constructor <;> intro h <;> linarith
  rw [← hmin_iff]; constructor
  · rintro rfl
    refine ⟨GameTheory.hilbertProjection_mem E hne hcomp hconv t, isMinOn_iff.2 fun x hx ↦ ?_⟩
    have hle : ‖GameTheory.hilbertProjection E hne hcomp hconv t - t‖ ≤ ‖x - t‖ := by
      rw [norm_sub_rev, norm_sub_rev x t, GameTheory.norm_sub_hilbertProjection_eq_iInf]
      have hbdd : BddBelow (Set.range fun w : ↥E ↦ ‖t - w.1‖) :=
        ⟨0, Set.forall_mem_range.2 fun _w ↦ norm_nonneg _⟩
      exact ciInf_le hbdd ⟨x, hx⟩
    nlinarith [norm_nonneg (x - t),
      norm_nonneg (GameTheory.hilbertProjection E hne hcomp hconv t - t)]
  · rintro ⟨hsE, hmin⟩
    refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).2 ⟨hsE, fun y hy ↦ ?_⟩
    by_contra! hgt; set d := ⟪t - s, y - s⟫
    rcases eq_or_ne (y - s) 0 with hy0 | hy0
    · have hd : 0 < ⟪t - s, y - s⟫ := hgt; rw [hy0, inner_zero_right] at hd; exact lt_irrefl 0 hd
    have hyn : 0 < ‖y - s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy0)
    set α := min (1 : ℝ) (d / ‖y - s‖ ^ 2); have hα0 : 0 < α := lt_min one_pos (div_pos hgt hyn)
    set z := (1 - α) • s + α • y
    have hle := hmin (hconv hsE hy (sub_nonneg.2 (min_le_left (1 : ℝ) _)) hα0.le (by ring))
    change (1 / 2 : ℝ) * ‖s - t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z - t‖ ^ 2 at hle
    have hnorm : ‖z - t‖ ^ 2 = ‖s - t‖ ^ 2 - 2 * α * d + α ^ 2 * ‖y - s‖ ^ 2 := by
      rw [show z - t = (s - t) + α • (y - s) by simp [z]; module, norm_add_sq_real,
        real_inner_smul_right, show ⟪s - t, y - s⟫ = -d by simp [d, ← inner_neg_left],
        norm_smul, mul_pow, Real.norm_of_nonneg hα0.le]; ring
    have hαd : α * ‖y - s‖ ^ 2 ≤ d := (le_div_iff₀ hyn).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hαd hα0.le]

/-- General quadratic program objective `(1/2)⟨s, Q s⟩ + ⟨c, s⟩` (`eq:quadratic_program`). -/
def qpObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (c s : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪s, Q.toEuclideanLin s⟫ + ⟪c, s⟫

/-- Uniqueness of minimizers for positive-definite quadratic programs over convex sets
(`eq:quadratic_program`). -/
theorem eq_of_isMinOn_qpObjective_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (c : EuclideanSpace ℝ ι) {E : Set (EuclideanSpace ℝ ι)}
    (hconv : Convex ℝ E) {s₁ s₂ : EuclideanSpace ℝ ι} (hs₁ : s₁ ∈ E) (hs₂ : s₂ ∈ E)
    (hmin₁ : IsMinOn (qpObjective Q c) E s₁) (hmin₂ : IsMinOn (qpObjective Q c) E s₂) :
    s₁ = s₂ := by
  by_contra hne; set m : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂
  have hmE : m ∈ E := hconv hs₁ hs₂ (by norm_num) (by norm_num) (by norm_num)
  have hsym : ⟪s₁, Q.toEuclideanLin s₂⟫ = ⟪s₂, Q.toEuclideanLin s₁⟫ := by
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q; rw [hQ.1.eq] at hadj
    conv_lhs => rw [hadj, LinearMap.adjoint_inner_right, real_inner_comm]
  have hpos : 0 < ⟪s₁ - s₂, Q.toEuclideanLin (s₁ - s₂)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial, dotProduct_comm]
    exact hQ.dotProduct_mulVec_pos fun h ↦ hne (sub_eq_zero.1 (by ext i; exact congr_fun h i))
  have hmid : qpObjective Q c m = (1 / 2 : ℝ) * qpObjective Q c s₁ +
      (1 / 2 : ℝ) * qpObjective Q c s₂ - (1 / 8 : ℝ) * ⟪s₁ - s₂, Q.toEuclideanLin (s₁ - s₂)⟫ := by
    simp only [qpObjective, m, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left, map_sub, inner_sub_right, hsym]
    ring
  have h1 := hmin₁ hmE; have h2 := hmin₂ hmE
  change qpObjective Q c s₁ ≤ qpObjective Q c m at h1
  change qpObjective Q c s₂ ≤ qpObjective Q c m at h2; linarith

/-- Constraint normal vector `g_{jk}` for strong heredity (`-\eta_j - \eta_k + 2\eta_{jk} \le 0`,
`sec:projections`). -/
def heredityConstraintVec {p : ℕ} (jk : {jk : Fin p × Fin p // jk.1 < jk.2}) :
    EuclideanSpace ℝ (MainOrInter p) :=
  WithLp.toLp 2 fun t ↦ match t with
    | Sum.inl j => if j = jk.1.1 then -1 else if j = jk.1.2 then -1 else 0
    | Sum.inr jk' => if jk' = jk then 2 else 0

/-- Inner product with `heredityConstraintVec jk`, equivalence for `heredityConstraintSet p`,
and `‖g_{jk}‖² = 6` (`sec:projections`). -/
theorem heredityConstraintVec_properties {p : ℕ} (jk : {jk : Fin p × Fin p // jk.1 < jk.2})
    (η : EuclideanSpace ℝ (MainOrInter p)) :
    ⟪heredityConstraintVec jk, η⟫ = -η (Sum.inl jk.1.1) - η (Sum.inl jk.1.2) + 2 * η (Sum.inr jk) ∧
      (η ∈ heredityConstraintSet p ↔
        ∀ jk' : {jk' : Fin p × Fin p // jk'.1 < jk'.2}, ⟪heredityConstraintVec jk', η⟫ ≤ 0) ∧
      ‖heredityConstraintVec jk‖ ^ 2 = 6 := by
  have hinner : ∀ (jk₀ : {jk₀ : Fin p × Fin p // jk₀.1 < jk₀.2})
      (x : EuclideanSpace ℝ (MainOrInter p)), ⟪heredityConstraintVec jk₀, x⟫ =
        -x (Sum.inl jk₀.1.1) - x (Sum.inl jk₀.1.2) + 2 * x (Sum.inr jk₀) := fun jk₀ x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      heredityConstraintVec]
    rw [show (∑ j : Fin p, x (Sum.inl j) *
          (if j = jk₀.1.1 then (-1 : ℝ) else if j = jk₀.1.2 then -1 else 0)) =
          -x (Sum.inl jk₀.1.1) - x (Sum.inl jk₀.1.2) by
        simp [Finset.sum_ite, Finset.filter_eq', jk₀.2.ne.symm]; ring,
      show (∑ jk' : {jk : Fin p × Fin p // jk.1 < jk.2},
          x (Sum.inr jk') * if jk' = jk₀ then (2 : ℝ) else 0) = 2 * x (Sum.inr jk₀) by
        simp [mul_comm]]
  refine ⟨hinner jk η, ?_, ?_⟩
  · rw [mem_heredityConstraintSet_eq]
    exact forall_congr' fun jk' ↦ by rw [hinner jk' η]; constructor <;> intro h <;> linarith
  · rw [← real_inner_self_eq_norm_sq, hinner jk]; simp [heredityConstraintVec, jk.2.ne.symm]
    norm_num

end ClosedFormProjectionsAndQP

section TwoVariableHeredityExample

/-- Unique interaction index `(0, 1)` for `p = 2` (`para:two_var_example`). -/
def pair01 : {jk : Fin 2 × Fin 2 // jk.1 < jk.2} := ⟨(0, 1), by decide⟩

private lemma sqrt_softmax_mul {p : ℕ} (η : EuclideanSpace ℝ (MainOrInter p)) (j k : Fin p) :
    Real.sqrt (softmax η (Sum.inl j) * softmax η (Sum.inl k)) =
      Real.exp ((1 / 2 : ℝ) * (η (Sum.inl j) + η (Sum.inl k))) / ∑ r, Real.exp (η r) := by
  have hden : 0 < ∑ r : MainOrInter p, Real.exp (η r) :=
    Finset.sum_pos (fun r _hr ↦ Real.exp_pos _) ⟨Sum.inl j, Finset.mem_univ _⟩
  rw [softmax_apply, softmax_apply, div_mul_div_comm, ← sq, Real.sqrt_div (by positivity),
    Real.sqrt_sq hden.le, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 2; ring

/-- For `p = 2`, `heredityConstraintSet 2` reduces to the single half-space
`⟪heredityConstraintVec pair01, η⟫ ≤ 0`. -/
theorem heredityConstraintSet_two_eq_halfspaceSet :
    heredityConstraintSet 2 = halfspaceSet (heredityConstraintVec pair01) 0 := by
  ext η; rw [(heredityConstraintVec_properties pair01 η).2.1]
  refine ⟨fun h ↦ h pair01, fun h jk ↦ ?_⟩
  have huniq : jk = pair01 := by
    rcases jk with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  rw [huniq]; exact h

/-- Closed-form projection coordinates (`eq:projection-p2`), boundary equality, Moreau--Yosida
penalty, and negative gradient coordinates for `p = 2` (`para:two_var_example`). -/
theorem twoVarHeredity_projection_and_envelope
    (hne : (heredityConstraintSet 2).Nonempty) (hcomp : IsComplete (heredityConstraintSet 2))
    (hconv : Convex ℝ (heredityConstraintSet 2)) (η : EuclideanSpace ℝ (MainOrInter 2))
    (hv : 0 < -η (Sum.inl 0) - η (Sum.inl 1) + 2 * η (Sum.inr pair01))
    {lam : ℝ≥0} (hlam : 0 < lam) :
    let p := GameTheory.hilbertProjection (heredityConstraintSet 2) hne hcomp hconv η
    let v := -η (Sum.inl 0) - η (Sum.inl 1) + 2 * η (Sum.inr pair01)
    let env := TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator (heredityConstraintSet 2))
      lam
    p (Sum.inl 0) = (5 * η (Sum.inl 0) - η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6 ∧
      p (Sum.inl 1) = (-η (Sum.inl 0) + 5 * η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6 ∧
      p (Sum.inr pair01) = (2 * η (Sum.inl 0) + 2 * η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6 ∧
      softmax p (Sum.inr pair01) = Real.sqrt (softmax p (Sum.inl 0) * softmax p (Sum.inl 1)) ∧
      ‖η - p‖ = v / Real.sqrt 6 ∧ env η = v ^ 2 / (12 * (lam : ℝ)) ∧
      env η = (3 * (lam : ℝ))⁻¹ * (Real.log (softmax η (Sum.inr pair01) /
        Real.sqrt (softmax η (Sum.inl 0) * softmax η (Sum.inl 1)))) ^ 2 ∧
      (-∇ env η) (Sum.inl 0) = v / (6 * (lam : ℝ)) ∧
      (-∇ env η) (Sum.inl 1) = v / (6 * (lam : ℝ)) ∧
      (-∇ env η) (Sum.inr pair01) = -v / (3 * (lam : ℝ)) := by
  have hprop := heredityConstraintVec_properties pair01 η
  have hhalf := hilbertProjection_halfspaceSet
    (by simpa [heredityConstraintSet_two_eq_halfspaceSet] using hne)
    (by simpa [heredityConstraintSet_two_eq_halfspaceSet] using hcomp)
    (by simpa [heredityConstraintSet_two_eq_halfspaceSet] using hconv) η
  have hp_eq : GameTheory.hilbertProjection (heredityConstraintSet 2) hne hcomp hconv η =
      η - ((-η (Sum.inl 0) - η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6) •
        heredityConstraintVec pair01 := by
    have h1 : GameTheory.hilbertProjection (heredityConstraintSet 2) hne hcomp hconv η =
        halfspaceProjection (heredityConstraintVec pair01) 0 η := by
      simpa [heredityConstraintSet_two_eq_halfspaceSet] using hhalf
    have hv' :
        0 < -η (Sum.inl pair01.1.1) - η (Sum.inl pair01.1.2) + 2 * η (Sum.inr pair01) := hv
    rw [h1, halfspaceProjection, hprop.1, sub_zero, max_eq_right hv'.le, hprop.2.2]; rfl
  intro p v env
  have hc0 : p (Sum.inl 0) =
      (5 * η (Sum.inl 0) - η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6 := by
    dsimp [p]; rw [hp_eq]; simp [heredityConstraintVec, pair01]; ring
  have hc1 : p (Sum.inl 1) =
      (-η (Sum.inl 0) + 5 * η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6 := by
    dsimp [p]; rw [hp_eq]; simp [heredityConstraintVec, pair01]; ring
  have hc2 : p (Sum.inr pair01) =
      (2 * η (Sum.inl 0) + 2 * η (Sum.inl 1) + 2 * η (Sum.inr pair01)) / 6 := by
    dsimp [p]; rw [hp_eq]; simp [heredityConstraintVec, pair01]; ring
  have hbd : softmax p (Sum.inr pair01) =
      Real.sqrt (softmax p (Sum.inl 0) * softmax p (Sum.inl 1)) := by
    rw [sqrt_softmax_mul p 0 1, softmax_apply]; congr 2; rw [hc0, hc1, hc2]; ring
  have hdist : ‖η - p‖ = v / Real.sqrt 6 := by
    have hsq : ‖heredityConstraintVec pair01‖ = Real.sqrt 6 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hprop.2.2]
    rw [show η - p = (v / 6) • heredityConstraintVec pair01 by
          dsimp [p, v]; rw [hp_eq, sub_sub_cancel],
      norm_smul, Real.norm_of_nonneg (div_nonneg hv.le (by norm_num)), hsq,
      div_mul_eq_mul_div, eq_div_iff (Real.sqrt_ne_zero'.2 (by norm_num)), div_mul_eq_mul_div,
      mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  have hcl := (heredityConstraintSet_geometry 2).2.1
  have henv1 : env η = v ^ 2 / (12 * (lam : ℝ)) := by
    dsimp only [env]
    rw [(moreauEnvelope_charIndicator_eq_half_norm_sq hne hcl hconv hlam η).1,
      show ‖η - GameTheory.hilbertProjection (heredityConstraintSet 2) hne hcl.isComplete
        hconv η‖ = v / Real.sqrt 6 from hdist, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hlog : Real.log (softmax η (Sum.inr pair01) /
      Real.sqrt (softmax η (Sum.inl 0) * softmax η (Sum.inl 1))) = v / 2 := by
    have hden : 0 < ∑ r : MainOrInter 2, Real.exp (η r) :=
      Finset.sum_pos (fun r _hr ↦ Real.exp_pos _) ⟨Sum.inr pair01, Finset.mem_univ _⟩
    rw [sqrt_softmax_mul η 0 1, softmax_apply, div_div_div_cancel_right₀ hden.ne', ← Real.exp_sub,
      Real.log_exp]; dsimp [v]; ring
  have hneg : (-∇ env η) = (-(lam : ℝ)⁻¹) • (η - p) := by
    dsimp only [env, p]
    rw [gradient_moreauEnvelope_charIndicator hne hcl hconv hlam η, neg_smul]
  refine ⟨hc0, hc1, hc2, hbd, hdist, henv1, by rw [henv1, hlog]; ring, ?_, ?_, ?_⟩
  · rw [hneg]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc0]; dsimp [v]; ring
  · rw [hneg]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc1]; dsimp [v]; ring
  · rw [hneg]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc2]; dsimp [v]; ring

end TwoVariableHeredityExample

section SamplingAndCalibration

/-- Metropolis--Hastings ratio and log-ratio cancel `Z_\lambda` (`sec:sampling`). -/
theorem mhRatio_proxPosterior_and_log
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Set H} (hne : E.Nonempty) (hclosed : IsClosed E) (hconv : Convex ℝ E)
    {lam : ℝ≥0} (hlam : 0 < lam) {p₀ : H → ℝ} {Z : ℝ} {q : H → H → ℝ} {τ τ' : H}
    (hp : 0 < p₀ τ) (hp' : 0 < p₀ τ') (hZ : 0 < Z) (hq : 0 < q τ τ') (hq' : 0 < q τ' τ) :
    let δ := TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam
    let πLam := fun x ↦ p₀ x * Real.exp (-δ x) / Z
    (πLam τ' * q τ' τ) / (πLam τ * q τ τ') =
        (p₀ τ' / p₀ τ) * Real.exp (-(δ τ' - δ τ)) * (q τ' τ / q τ τ') ∧
      Real.log ((πLam τ' * q τ' τ) / (πLam τ * q τ τ')) =
        (Real.log (p₀ τ') - Real.log (p₀ τ)) - (δ τ' - δ τ) +
          (Real.log (q τ' τ) - Real.log (q τ τ')) ∧
      δ τ' - δ τ = (2 * (lam : ℝ))⁻¹ *
        (‖τ' - GameTheory.hilbertProjection E hne hclosed.isComplete hconv τ'‖ ^ 2 -
          ‖τ - GameTheory.hilbertProjection E hne hclosed.isComplete hconv τ‖ ^ 2) := by
  intro δ πLam
  have hrat : (πLam τ' * q τ' τ) / (πLam τ * q τ τ') =
      (p₀ τ' / p₀ τ) * Real.exp (-(δ τ' - δ τ)) * (q τ' τ / q τ τ') := by
    dsimp [πLam]; rw [show -(δ τ' - δ τ) = -δ τ' - -δ τ by ring, Real.exp_sub]
    field_simp [hZ.ne', hp.ne', hq.ne', Real.exp_ne_zero (δ τ)]
  refine ⟨hrat, ?_, ?_⟩
  · rw [hrat, Real.log_mul (mul_ne_zero (div_ne_zero hp'.ne' hp.ne') (Real.exp_ne_zero _))
      (div_ne_zero hq'.ne' hq.ne'), Real.log_mul (div_ne_zero hp'.ne' hp.ne') (Real.exp_ne_zero _),
      Real.log_div hp'.ne' hp.ne', Real.log_exp, Real.log_div hq'.ne' hq.ne']; ring
  · dsimp only [δ]; rw [(moreauEnvelope_charIndicator_eq_half_norm_sq hne hclosed hconv hlam τ').1,
      (moreauEnvelope_charIndicator_eq_half_norm_sq hne hclosed hconv hlam τ).1]; ring

/-- HMC potential energy gradient and negative force decomposition (`sec:sampling`). -/
theorem hmcPotential_hasGradientAt_and_neg_gradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Set H} (hne : E.Nonempty) (hclosed : IsClosed E) (hconv : Convex ℝ E)
    {lam : ℝ≥0} (hlam : 0 < lam) {U₀ : H → ℝ} {g₀ τ : H} (hU₀ : HasGradientAt U₀ g₀ τ) :
    HasGradientAt
        (fun x ↦ U₀ x + TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam x)
        (g₀ + (lam : ℝ)⁻¹ •
          (τ - GameTheory.hilbertProjection E hne hclosed.isComplete hconv τ)) τ ∧
      -∇ (fun x ↦ U₀ x + TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam x) τ =
        -g₀ - (lam : ℝ)⁻¹ •
          (τ - GameTheory.hilbertProjection E hne hclosed.isComplete hconv τ) := by
  have hsum : HasGradientAt
      (fun x ↦ U₀ x + TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator E) lam x)
      (g₀ + (lam : ℝ)⁻¹ •
        (τ - GameTheory.hilbertProjection E hne hclosed.isComplete hconv τ)) τ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hU₀.hasFDerivAt.add
      (hasGradientAt_moreauEnvelope_charIndicator hne hclosed hconv hlam τ).hasFDerivAt
  exact ⟨hsum, by rw [hsum.gradient]; abel⟩

/-- Largest local heredity violation ratio
`R_{\max} = \max_{j < k} \phi_{jk} / \sqrt{\phi_j \phi_k}` (`sec:comp`, Calibration). -/
def heredityMaxRatio {p : ℕ} (φ : EuclideanSpace ℝ (MainOrInter p)) : ℝ :=
  if hp : 2 ≤ p then
    Finset.univ.sup'
      (⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset {jk : Fin p × Fin p // jk.1 < jk.2}).Nonempty)
      fun jk ↦ φ (Sum.inr jk) / Real.sqrt (φ (Sum.inl jk.1.1) * φ (Sum.inl jk.1.2))
  else 0

/-- Equivalence `R_{\max}(\mathrm{softmax}(\eta)) \le 1 ↔ η ∈ heredityConstraintSet p` and
exceedance characterization for `2 ≤ p`. -/
theorem heredityMaxRatio_properties {p : ℕ} (η : EuclideanSpace ℝ (MainOrInter p)) :
    (heredityMaxRatio (softmax η) ≤ 1 ↔ η ∈ heredityConstraintSet p) ∧
      (2 ≤ p → ∀ (φ : EuclideanSpace ℝ (MainOrInter p)) (r : ℝ), r < heredityMaxRatio φ ↔
        ∃ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
          r < φ (Sum.inr jk) / Real.sqrt (φ (Sum.inl jk.1.1) * φ (Sum.inl jk.1.2))) := by
  refine ⟨?_, fun hp φ r ↦ ?_⟩
  · rw [mem_heredityConstraintSet_iff_softmax]; by_cases hp : 2 ≤ p
    · have hne : (Finset.univ : Finset {jk : Fin p × Fin p // jk.1 < jk.2}).Nonempty :=
        ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩
      have hhs : ∀ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
          0 < Real.sqrt (softmax η (Sum.inl jk.1.1) * softmax η (Sum.inl jk.1.2)) := fun jk ↦
        Real.sqrt_pos.2 (mul_pos (softmax_pos η _) (softmax_pos η _))
      rw [show heredityMaxRatio (softmax η) = Finset.univ.sup' hne fun jk ↦ softmax η (Sum.inr jk) /
          Real.sqrt (softmax η (Sum.inl jk.1.1) * softmax η (Sum.inl jk.1.2)) by
          simp only [heredityMaxRatio, hp, ↓reduceDIte], Finset.sup'_le_iff]
      exact ⟨fun hle jk ↦ (div_le_one (hhs jk)).1 (hle jk (Finset.mem_univ _)),
        fun hle jk _hmem ↦ (div_le_one (hhs jk)).2 (hle jk)⟩
    · simp only [heredityMaxRatio, hp, ↓reduceDIte, zero_le_one, true_iff]
      intro ⟨⟨a, b⟩, hab⟩; exact absurd (Fin.lt_def.1 hab) (by omega)
  · have hne : (Finset.univ : Finset {jk : Fin p × Fin p // jk.1 < jk.2}).Nonempty :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩
    rw [show heredityMaxRatio φ = Finset.univ.sup' hne fun jk ↦ φ (Sum.inr jk) /
        Real.sqrt (φ (Sum.inl jk.1.1) * φ (Sum.inl jk.1.2)) by
        simp only [heredityMaxRatio, hp, ↓reduceDIte], Finset.lt_sup'_iff]; simp

/-- Measurability of `heredityMaxRatio`. -/
@[fun_prop]
theorem measurable_heredityMaxRatio {p : ℕ} : Measurable (heredityMaxRatio (p := p)) := by
  by_cases hp : 2 ≤ p
  · have hne : (Finset.univ : Finset {jk : Fin p × Fin p // jk.1 < jk.2}).Nonempty :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩
    rw [show heredityMaxRatio (p := p) = Finset.univ.sup' hne
        fun jk (φ : EuclideanSpace ℝ (MainOrInter p)) ↦
          φ (Sum.inr jk) / Real.sqrt (φ (Sum.inl jk.1.1) * φ (Sum.inl jk.1.2)) by
        funext φ; simp only [heredityMaxRatio, hp, ↓reduceDIte, Finset.sup'_apply]]
    exact Finset.measurable_sup' hne fun jk _hmem ↦
      (PiLp.continuous_apply 2 _ (Sum.inr jk)).measurable.div (Real.continuous_sqrt.measurable.comp
        ((PiLp.continuous_apply 2 _ (Sum.inl jk.1.1)).measurable.mul
          (PiLp.continuous_apply 2 _ (Sum.inl jk.1.2)).measurable))
  · rw [show heredityMaxRatio (p := p) = fun _φ ↦ 0 by
        funext φ; simp only [heredityMaxRatio, hp, ↓reduceDIte]]
    exact measurable_const

/-- Total interaction variance share `H_{\mathrm{int}} = \sum_{j < k} \phi_{jk}`
(`sec:comp`, Calibration). -/
def totalInteractionShare {p : ℕ} (φ : EuclideanSpace ℝ (MainOrInter p)) : ℝ :=
  ∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2}, φ (Sum.inr jk)

/-- Exchangeable prior expectation `\mathbb{E}(H_{\mathrm{int}}) = (p - 1) / (p + 1)` for `1 ≤ p`
(`sec:comp`, Calibration). -/
theorem integral_totalInteractionShare_of_exchangeable {p : ℕ} (hp : 1 ≤ p)
    (P : Measure (EuclideanSpace ℝ (MainOrInter p))) [IsProbabilityMeasure P]
    (hsum : ∀ᵐ φ ∂P, ∑ i, φ i = 1) (hint : ∀ i : MainOrInter p, Integrable (fun φ ↦ φ i) P)
    (hexch : ∀ i j : MainOrInter p, ∫ φ, φ i ∂P = ∫ φ, φ j ∂P) :
    ∫ φ, totalInteractionShare φ ∂P = ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  set c : ℝ := ∫ φ, φ (Sum.inl ⟨0, hp⟩) ∂P
  have hc : ∀ i, ∫ φ, φ i ∂P = c := fun i ↦ hexch i (Sum.inl ⟨0, hp⟩)
  have hsum_int : (Fintype.card (MainOrInter p) : ℝ) * c = 1 :=
    calc (Fintype.card (MainOrInter p) : ℝ) * c = ∑ i : MainOrInter p, ∫ φ, φ i ∂P := by simp [hc]
      _ = ∫ φ, ∑ i : MainOrInter p, φ i ∂P :=
          (integral_finsetSum Finset.univ fun i _hi ↦ hint i).symm
      _ = 1 := by rw [integral_congr_ae hsum]; simp
  have hHint : ∫ φ, totalInteractionShare φ ∂P =
      (Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2} : ℝ) * c := by
    simp only [totalInteractionShare]
    rw [integral_finsetSum Finset.univ fun jk _hjk ↦ hint (Sum.inr jk)]; simp [hc]
  have hcard : Fintype.card (MainOrInter p) =
      p + Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2} := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hinter_card : Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2} = p * (p - 1) / 2 := by
    have h := card_mainOrInter p; rw [hcard] at h; omega
  have hinterR : (Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2} : ℝ) =
      (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    rw [hinter_card, Nat.cast_div (Nat.even_mul_pred_self p).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub hp]; norm_num
  have htotR : (Fintype.card (MainOrInter p) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
    rw [hcard, Nat.cast_add, hinterR]; ring
  rw [hHint, eq_inv_of_mul_eq_one_right hsum_int, hinterR, htotR]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp0, hp1]

/-- Any compound-symmetric covariance `\sigma_1 I + \sigma_2 \mathbf{1}\mathbf{1}^\top`
with `\sigma_1, \sigma_2 \ge 0` is positive semidefinite. -/
theorem posSemidef_exchangeableCov {ι : Type*} [Finite ι] [DecidableEq ι]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    (σ₁ • (1 : Matrix ι ι ℝ) + σ₂ • Matrix.of (fun _i _j : ι ↦ (1 : ℝ))).PosSemidef := by
  cases nonempty_fintype ι
  refine (Matrix.PosSemidef.one.smul hσ₁).add (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_)
  · ext i j; simp
  · intro x
    calc star x ⬝ᵥ Matrix.mulVec (σ₂ • Matrix.of fun _i _j : ι ↦ (1 : ℝ)) x
        = ∑ i : ι, x i * (σ₂ * ∑ j : ι, x j) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = σ₂ * (∑ i : ι, x i) ^ 2 := by rw [← Finset.sum_mul, sq]; ring
      _ ≥ 0 := mul_nonneg hσ₂ (sq_nonneg _)

private lemma integrable_eval_map_softmax {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun φ : EuclideanSpace ℝ ι ↦ φ i) ((multivariateGaussian μ S).map softmax) := by
  refine Integrable.of_bound (PiLp.continuous_apply 2 _ i).aestronglyMeasurable 1
    ((ae_map_iff measurable_softmax.aemeasurable (measurableSet_le
      (PiLp.continuous_apply 2 _ i).measurable.norm measurable_const)).2 (ae_of_all _ fun x ↦ ?_))
  have : Nonempty ι := ⟨i⟩
  have hle : softmax x i ≤ 1 := by
    simpa [sum_softmax] using Finset.single_le_sum (f := fun k ↦ softmax x k)
      (fun k _hk ↦ (softmax_pos x k).le) (Finset.mem_univ i)
  simpa [Real.norm_of_nonneg (softmax_pos x i).le] using hle

/-- An exchangeable Gaussian pushed forward by `softmax` has equal coordinate means, and for `1 ≤ p`
has `E[H_int] = (p - 1) / (p + 1)`. -/
theorem exchangeableGaussian_softmax_calibration
    {p : ℕ} (hp : 1 ≤ p) (c : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    let μ := WithLp.toLp 2 (fun _k : MainOrInter p ↦ c)
    let S := σ₁ • (1 : Matrix (MainOrInter p) (MainOrInter p) ℝ) +
      σ₂ • Matrix.of (fun _a _b : MainOrInter p ↦ (1 : ℝ))
    (∀ i j, ∫ φ, φ i ∂((multivariateGaussian μ S).map softmax) =
        ∫ φ, φ j ∂((multivariateGaussian μ S).map softmax)) ∧
      ∫ φ, totalInteractionShare φ ∂((multivariateGaussian μ S).map softmax) =
        ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  intro μ S
  have hexch : ∀ i j : MainOrInter p,
      ∫ φ, φ i ∂((multivariateGaussian μ S).map softmax) =
        ∫ φ, φ j ∂((multivariateGaussian μ S).map softmax) := fun i j ↦ by
    let e := Equiv.swap i j
    let perm : EuclideanSpace ℝ (MainOrInter p) → EuclideanSpace ℝ (MainOrInter p) :=
      fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
    have hS : S.PosSemidef := posSemidef_exchangeableCov hσ₁ hσ₂
    have hmap : (multivariateGaussian μ S).map perm = multivariateGaussian μ S := by
      simpa [perm, show WithLp.toLp 2 (fun k ↦ μ (e k)) = μ from rfl, show S.submatrix e e = S by
        ext a b; simp [S, Matrix.one_apply, e.injective.eq_iff]] using
        TauCeti.Probability.map_comp_multivariateGaussian μ hS e
    have hsoft : ∀ x : EuclideanSpace ℝ (MainOrInter p), softmax (perm x) i = softmax x j :=
      fun x ↦ by simp only [softmax_apply, perm, Equiv.sum_comp e fun k ↦ Real.exp (x k), e,
        Equiv.swap_apply_left]
    have hmeas_perm : Measurable perm :=
      (PiLp.continuous_toLp 2 (fun _k : MainOrInter p ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun k ↦ (PiLp.continuous_apply 2 _ (e k)).measurable)
    have hmi : AEStronglyMeasurable (fun x ↦ (softmax x) i) ((multivariateGaussian μ S).map perm) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_softmax).aestronglyMeasurable
    rw [integral_map measurable_softmax.aemeasurable
        (PiLp.continuous_apply 2 _ i).aestronglyMeasurable,
      integral_map measurable_softmax.aemeasurable
        (PiLp.continuous_apply 2 _ j).aestronglyMeasurable]
    conv_lhs => rw [← hmap, integral_map hmeas_perm.aemeasurable hmi]
    simp_rw [hsoft]
  refine ⟨hexch, ?_⟩
  have : Nonempty (MainOrInter p) := ⟨Sum.inl ⟨0, hp⟩⟩
  have : IsProbabilityMeasure ((multivariateGaussian μ S).map softmax) :=
    ⟨by rw [Measure.map_apply measurable_softmax MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine integral_totalInteractionShare_of_exchangeable hp _ ?_ (integrable_eval_map_softmax μ S)
    hexch
  rw [ae_map_iff measurable_softmax.aemeasurable]
  · exact ae_of_all _ fun η ↦ sum_softmax η
  · exact measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _hi ↦ (PiLp.continuous_apply 2 _ i).measurable)
      measurable_const

end SamplingAndCalibration

end Papers.arxiv_2610_38879
