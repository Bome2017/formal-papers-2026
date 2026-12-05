module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.EmpiricalPointProcess

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Giant-Component Functional Convergence via Billingsley Approximation

This module establishes the uniform $L^1$ and probability truncation error bounds between
$F(\Pi_n)$ and $F_\eta(\Pi_n)$ as $n \to \infty$ and $\eta \to 0^+$, states Billingsley's
approximation theorem on $\mathbb{R}$, and deduces convergence in distribution
$F(\Pi_n) \xrightarrow{d} F(\Pi) = \Xi$ under standard Lean axioms.

## Main declarations

- **Uniform truncation error between $F(\Pi_n)$ and $F_\eta(\Pi_n)$**:
  `Papers.arxiv_2610_29564.eventually_l1_giantComp_sub_approx_le_of_tendsto`,
  `Papers.arxiv_2610_29564.eventually_prob_giantComp_sub_approx_lt_of_tendsto`,
  `Papers.arxiv_2610_29564.eventually_prob_giantComp_sub_approx_lt`,
  `Papers.arxiv_2610_29564.isCoboundedUnder_measureReal_giantComp_sub_approx`,
  `Papers.arxiv_2610_29564.isBoundedUnder_measureReal_giantComp_sub_approx`,
  `Papers.arxiv_2610_29564.tendsto_limsup_measureReal_giantComp_sub_approx_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_limsup_measureReal_giantComp_sub_approx`,
  `Papers.arxiv_2610_29564.tendsto_limsup_prob_giantComp_sub_approx_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_limsup_prob_giantComp_sub_approx`.
- **Billingsley approximation and $F(\Pi_n) \xrightarrow{d} \Xi$**:
  `Papers.arxiv_2610_29564.tendstoInDistribution_of_approx`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_giantCompFunctional_weightLaw_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_giantCompFunctional_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_giantCompFunctional_weightLaw`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_giantCompFunctional`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 3.3, Lemma 3.11 (`\label{B2}`, lines 1428–1497):
  `eventually_prob_giantComp_sub_approx_lt_of_tendsto`,
  `eventually_prob_giantComp_sub_approx_lt`,
  `tendsto_limsup_measureReal_giantComp_sub_approx_of_tendsto`,
  `tendsto_limsup_measureReal_giantComp_sub_approx`,
  `tendsto_limsup_prob_giantComp_sub_approx_of_tendsto`,
  `tendsto_limsup_prob_giantComp_sub_approx`.
- Section 3.3, Lemma 3.12 (`\label{continuitàdiF}`, lines 1501–1519):
  `tendstoInDistribution_giantCompFunctional_of_tendsto`,
  `tendstoInDistribution_giantCompFunctional`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Uniform truncation error between $F(\Pi_n)$ and $F_\eta(\Pi_n)$ -/

private lemma setIntegral_Ioi_comp_mul_left {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    ∫ y in Ioi ε, f y = ε * ∫ x in Ioi (1 : ℝ), f (ε * x) := by
  let φ : ℝ → ℝ := fun x ↦ ε * x
  have himg : φ '' Ioi (1 : ℝ) = Ioi ε := by
    ext y; simp only [φ, mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by nlinarith,
      fun hy ↦ ⟨y / ε, (one_lt_div hε).mpr hy, mul_div_cancel₀ y hε.ne'⟩⟩
  have hinj : InjOn φ (Ioi 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ hε.ne' h
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt φ ε (Ioi 1) x := fun x _ ↦ by
    simpa [φ] using ((hasDerivAt_id x).const_mul ε).hasDerivWithinAt
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj f
  rw [himg] at hsub
  simpa only [abs_of_pos hε, smul_eq_mul, φ, integral_const_mul] using hsub

private lemma tendsto_nat_mul_canonicalEps_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1 b a hb hba

private lemma measurable_truncLogTest_uncurried (η : ℝ) :
    Measurable (fun p : ℝ × PosENNReal ↦ truncLogTest p.1 η p.2) := by
  have hm_real : Measurable (fun p : ℝ × ℝ ↦ truncLogReal p.1 η p.2) := by
    rw [funext fun p : ℝ × ℝ ↦ truncLogReal_def p.1 η p.2]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le (measurable_const (a := (1 : ℝ))) measurable_fst).inter
        ((measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_const (a := η))).inter
          (measurableSet_lt (measurable_const (a := 2 * η)) measurable_fst.inv))
    · refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const ?_
      refine Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) ?_
      refine Measurable.ite (measurableSet_le measurable_snd
        (measurable_fst.inv.sub measurable_const)) (by fun_prop) ?_
      exact Measurable.ite (measurableSet_le measurable_snd
        (measurable_fst.inv.sub measurable_const)) (by fun_prop) measurable_const
  simp_rw [truncLogTest_apply]
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  exact hm_real.comp (measurable_fst.prodMk
    (ENNReal.measurable_toReal.comp (measurable_subtype_coe.comp measurable_snd)))

private lemma abs_psiFunctional_sub_psiApprox_empirical_le (n : ℕ) (α δ ε : ℝ)
    {w : ℝ} (hw : 0 < w) (η : ℝ) (ω : SampleSpace n) :
    |psiFunctional w (empiricalHubMeasure n α δ ε ω) -
        psiApprox w η (empiricalHubMeasure n α δ ε ω)| ≤
      ∑ j : Fin n,
        (logIntegrand w (posENNRealOfRealOrTop (ε * ω.1 j)) -
          truncLogTest w η (posENNRealOfRealOrTop (ε * ω.1 j))) := by
  let μ := empiricalHubMeasure n α δ ε ω
  have hμ_int : (μ : Measure PosENNReal).IsIntegerValued :=
    isIntegerValued_empiricalHubMeasure n α δ ε ω
  have hdiff_nn (z : PosENNReal) : 0 ≤ logIntegrand w z - truncLogTest w η z :=
    sub_nonneg.mpr (truncLogTest_bounds w η z).2
  have hg_meas : Measurable (logIntegrand w) :=
    measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)
  have hμ_g : Integrable (logIntegrand w) (μ : Measure PosENNReal) := by
    have hμ_sum : (μ : Measure PosENNReal) =
        ∑ j ∈ weakHubs n α δ ω, Measure.dirac (posENNRealOfRealOrTop (ε * ω.1 j)) := by
      dsimp only [μ]; rw [empiricalHubMeasure_def, LocallyFiniteMeasure.toMeasure_sum]
      exact Finset.sum_congr rfl fun j _ ↦ LocallyFiniteMeasure.toMeasure_dirac _
    rw [hμ_sum]
    refine integrable_finsetSum_measure.mpr fun j _ ↦ ?_
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac' _ hg_meas.eNorm]
    exact eNorm_lt_top
  rw [psiFunctional_of_pos_of_integrable hw hμ_g, psiApprox_of_isIntegerValued hw hμ_int]
  split_ifs with h0
  · have h_ind : (Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))).indicator
        (fun z : PosENNReal ↦ -Real.log (1 - z.1.toReal * w)) = logIntegrand w :=
      (logIntegrand_of_pos hw).symm
    rw [← integral_indicator measurableSet_Iio, h_ind]
    have ha_nn : 0 ≤ ∫ z, logIntegrand w z ∂(μ : Measure PosENNReal) :=
      integral_nonneg (logIntegrand_nonneg w)
    have hb_nn : 0 ≤ ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal) :=
      integral_nonneg fun z ↦ (truncLogTest_bounds w η z).1
    have hexp := abs_exp_neg_sub_le ha_nn hb_nn
    rw [integral_empiricalHubMeasure n α δ ε ω hg_meas,
      integral_empiricalHubMeasure n α δ ε ω (g := fun z ↦ truncLogTest w η z)
        (truncLogTest w η).continuous.measurable] at hexp ⊢
    rw [← Finset.sum_sub_distrib,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hdiff_nn _)] at hexp
    exact hexp.trans (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hdiff_nn _)
  · rw [sub_zero, abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ hdiff_nn _

private lemma l1_psiFunctional_sub_psiApprox_empirical_le {n : ℕ} {α lam δ ε w : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hε : 0 < ε) (hw : 0 < w) (η : ℝ) :
    ∫ ω : SampleSpace n,
        |psiFunctional w (empiricalHubMeasure n α δ ε ω) -
          psiApprox w η (empiricalHubMeasure n α δ ε ω)| ∂modelLaw n α ε ≤
      min 1 (((n : ℝ) * ε ^ α / lam) *
        ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) := by
  let U : SampleSpace n → ℝ := fun ω ↦
    |psiFunctional w (empiricalHubMeasure n α δ ε ω) -
      psiApprox w η (empiricalHubMeasure n α δ ε ω)|
  have hU_meas : Measurable U :=
    (((measurable_psiFunctional w).sub
      ((measurable_psiApprox_uncurried η).comp
        (measurable_const.prodMk measurable_id))).comp
      (measurable_empiricalHubMeasure n α δ ε)).norm
  have hU_le1 (ω : SampleSpace n) : U ω ≤ 1 := by
    have b1 := psiFunctional_bounds w (empiricalHubMeasure n α δ ε ω)
    have b2 := psiApprox_bounds w η (empiricalHubMeasure n α δ ε ω)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hU_int : Integrable U (modelLaw n α ε) :=
    Integrable.of_bound hU_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hU_le1 ω)
  refine le_min ((integral_mono hU_int (integrable_const 1) hU_le1).trans_eq (by simp)) ?_
  let Δ : PosENNReal → ℝ := fun z ↦ logIntegrand w z - truncLogTest w η z
  have hΔ_meas : Measurable Δ :=
    (measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)).sub
      (truncLogTest w η).continuous.measurable
  have hΔ_nn (z : PosENNReal) : 0 ≤ Δ z := sub_nonneg.mpr (truncLogTest_bounds w η z).2
  have hΔ_int : Integrable Δ (pppIntensity α lam) := by
    refine Integrable.mono' (integrable_logIntegrand_pppIntensity hα0 hα1 hlam hw)
      hΔ_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΔ_nn z)]
    exact sub_le_self _ (truncLogTest_bounds w η z).1
  let K : ℝ → ℝ := fun y ↦ Δ (posENNRealOfRealOrTop y) * (lam * α * y ^ (-(α + 1)))
  have hK_int : IntegrableOn K (Ioi (0 : ℝ)) :=
    (integrable_pppIntensity_iff hα0 hlam hΔ_meas).mp hΔ_int
  have hK_eps : IntegrableOn K (Ioi ε) := hK_int.mono_set (Ioi_subset_Ioi hε.le)
  let φ : ℝ → ℝ := fun x ↦ ε * x
  have himg : φ '' Ioi (1 : ℝ) = Ioi ε := by
    ext y; simp only [φ, mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by nlinarith,
      fun hy ↦ ⟨y / ε, (one_lt_div hε).mpr hy, mul_div_cancel₀ y hε.ne'⟩⟩
  have hinj : InjOn φ (Ioi 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ hε.ne' h
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt φ ε (Ioi 1) x := fun x _ ↦ by
    simpa [φ] using ((hasDerivAt_id x).const_mul ε).hasDerivWithinAt
  have hφK_int : IntegrableOn (fun x : ℝ ↦ |ε| • K (ε * x)) (Ioi (1 : ℝ)) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj K).mp
      (himg.symm ▸ hK_eps)
  have hpar_int : Integrable (fun x : ℝ ↦ Δ (posENNRealOfRealOrTop (ε * x))) (paretoLaw α) := by
    rw [paretoLaw_of_pos hα0, TauCeti.Probability.integrable_paretoMeasure_iff zero_le_one hα0.le]
    have hion : IntegrableOn
        (fun x : ℝ ↦ paretoPDFReal 1 α x • Δ (posENNRealOfRealOrTop (ε * x))) (Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun (Integrable.const_mul hφK_int (ε ^ α / lam)) (fun x hx ↦ by
        have hx0 : 0 < x := zero_lt_one.trans hx
        have hx1 : 1 ≤ x := hx.le
        simp only [paretoPDFReal, hx1, ite_true, one_rpow, mul_one, smul_eq_mul, abs_of_pos hε, K]
        rw [Real.mul_rpow hε.le hx0.le,
          show (ε ^ α / lam) * (ε * (Δ (posENNRealOfRealOrTop (ε * x)) *
            (lam * α * (ε ^ (-(α + 1)) * x ^ (-(α + 1)))))) =
            ((ε ^ α * ε ^ (1 : ℝ) * ε ^ (-(α + 1))) * (lam / lam)) *
              (α * x ^ (-(α + 1)) * Δ (posENNRealOfRealOrTop (ε * x))) by
            rw [Real.rpow_one]; ring,
          ← Real.rpow_add hε, ← Real.rpow_add hε, show α + 1 + -(α + 1) = 0 by ring,
          Real.rpow_zero, div_self hlam.ne', one_mul, one_mul]) measurableSet_Ioi
    have hind : (fun x : ℝ ↦ paretoPDFReal 1 α x • Δ (posENNRealOfRealOrTop (ε * x))) =ᵐ[volume]
        (Ioi (1 : ℝ)).indicator
          (fun x ↦ paretoPDFReal 1 α x • Δ (posENNRealOfRealOrTop (ε * x))) := by
      have hae_ne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
        rw [ae_iff]; simp
      filter_upwards [hae_ne1] with x hxne
      by_cases hx : 1 < x
      · rw [indicator_of_mem hx]
      · have hlt : x < 1 := lt_of_le_of_ne (not_lt.mp hx) hxne
        simp [paretoPDFReal, not_le.mpr hlt, indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from hx)]
    exact (hion.integrable_indicator measurableSet_Ioi).congr hind.symm
  have hωj_int (j : Fin n) :
      Integrable (fun ω : SampleSpace n ↦ Δ (posENNRealOfRealOrTop (ε * ω.1 j)))
        (modelLaw n α ε) :=
    (hasLaw_weight_modelLaw n α ε j).integrable_comp hpar_int
  have hsum_le : ∫ ω, U ω ∂modelLaw n α ε ≤
      ∑ j : Fin n, ∫ ω, Δ (posENNRealOfRealOrTop (ε * ω.1 j)) ∂modelLaw n α ε := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hωj_int j]
    exact integral_mono hU_int (integrable_finsetSum Finset.univ fun j _ ↦ hωj_int j)
      (abs_psiFunctional_sub_psiApprox_empirical_le n α δ ε hw η)
  have hj_eq (j : Fin n) :
      ∫ ω, Δ (posENNRealOfRealOrTop (ε * ω.1 j)) ∂modelLaw n α ε =
        ∫ x, Δ (posENNRealOfRealOrTop (ε * x)) ∂paretoLaw α :=
    (hasLaw_weight_modelLaw n α ε j).integral_comp
      (hΔ_meas.comp (measurable_posENNRealOfRealOrTop.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hpar_le : ∫ x, Δ (posENNRealOfRealOrTop (ε * x)) ∂paretoLaw α ≤
      (ε ^ α / lam) * ∫ z, Δ z ∂pppIntensity α lam := by
    rw [integral_paretoLaw_eq_setIntegral_Ioi hα0]
    have hcongr : EqOn
        (fun x : ℝ ↦ (α * x ^ (-(α + 1))) • Δ (posENNRealOfRealOrTop (ε * x)))
        (fun x : ℝ ↦ (ε ^ (α + 1) / lam) * K (ε * x)) (Ioi (1 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      simp only [smul_eq_mul, K, Real.mul_rpow hε.le hx0.le]
      rw [show (ε ^ (α + 1) / lam) *
          (Δ (posENNRealOfRealOrTop (ε * x)) * (lam * α * (ε ^ (-(α + 1)) * x ^ (-(α + 1))))) =
          ((ε ^ (α + 1) * ε ^ (-(α + 1))) * (lam / lam)) *
            (α * x ^ (-(α + 1)) * Δ (posENNRealOfRealOrTop (ε * x))) by ring,
        ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, div_self hlam.ne', one_mul, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hsub := setIntegral_Ioi_comp_mul_left hε K
    have hdiv : ∫ x in Ioi (1 : ℝ), K (ε * x) = ε⁻¹ * ∫ y in Ioi ε, K y := by
      rw [hsub, inv_mul_cancel_left₀ hε.ne']
    rw [hdiv, ← mul_assoc,
      show (ε ^ (α + 1) / lam) * ε⁻¹ = ε ^ α / lam by
        rw [div_mul_eq_mul_div, ← Real.rpow_neg_one, ← Real.rpow_add hε]
        congr 2; ring]
    have hmono : ∫ y in Ioi ε, K y ≤ ∫ y in Ioi (0 : ℝ), K y :=
      setIntegral_mono_set hK_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦
          mul_nonneg (hΔ_nn _) (by positivity))
        (Eventually.of_forall (Ioi_subset_Ioi hε.le))
    rw [integral_pppIntensity hα0 hlam hΔ_meas]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  calc ∫ ω, U ω ∂modelLaw n α ε
      ≤ ∑ j : Fin n, ∫ ω, Δ (posENNRealOfRealOrTop (ε * ω.1 j)) ∂modelLaw n α ε := hsum_le
    _ = (n : ℝ) * ∫ x, Δ (posENNRealOfRealOrTop (ε * x)) ∂paretoLaw α := by
        simp_rw [hj_eq]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((ε ^ α / lam) * ∫ z, Δ z ∂pppIntensity α lam) :=
        mul_le_mul_of_nonneg_left hpar_le (Nat.cast_nonneg n)
    _ = ((n : ℝ) * ε ^ α / lam) * ∫ z, Δ z ∂pppIntensity α lam := by ring

private def truncErrorEnvelope (α lam η : ℝ) : ℝ :=
  ∫ w, min 1 (2 * ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam)
    ∂ProbabilityTheory.paretoMeasure 1 α

private lemma tendsto_truncErrorEnvelope {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    Tendsto (truncErrorEnvelope α lam) (𝓝[>] 0) (𝓝 0) := by
  let Q := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  have hpt_lim : ∀ w ≥ (1 : ℝ),
      Tendsto (fun η : ℝ ↦
        min 1 (2 * ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam))
        (𝓝[>] 0) (𝓝 0) := by
    intro w hw1
    have hw0 : 0 < w := zero_lt_one.trans_le hw1
    have hg_meas : Measurable (logIntegrand w) :=
      measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)
    have hg_int : Integrable (logIntegrand w) (pppIntensity α lam) :=
      integrable_logIntegrand_pppIntensity hα0 hα1 hlam hw0
    have hae_pt : ∀ᵐ z ∂pppIntensity α lam,
        Tendsto (fun η : ℝ ↦ logIntegrand w z - truncLogTest w η z) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_iff.mpr (show (pppIntensity α lam) {z : PosENNReal |
          ¬ z ≠ ⟨⊤, ENNReal.zero_lt_top⟩} = 0 by
        simp [pppIntensity_singleton_top α lam])] with z htop
      by_cases hz_lt : z ∈ Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0))
      · have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
        have hzx_pos : 0 < z.1.toReal := ENNReal.toReal_pos z.2.ne' hzt
        have hzx_lt : z.1.toReal < w⁻¹ :=
          ((ENNReal.toReal_lt_toReal hzt ENNReal.ofReal_ne_top).mpr hz_lt).trans_eq
            (ENNReal.toReal_ofReal (inv_nonneg.mpr hw0.le))
        refine tendsto_const_nhds.congr' ?_
        have hη_small : ∀ᶠ η in 𝓝[>] (0 : ℝ),
            0 < η ∧ η ≤ z.1.toReal ∧ z.1.toReal ≤ w⁻¹ - η ∧ 2 * η < w⁻¹ := by
          let η_max := min (z.1.toReal / 2) (min ((w⁻¹ - z.1.toReal) / 2) (w⁻¹ / 4))
          have hη_max_pos : 0 < η_max :=
            lt_min (half_pos hzx_pos)
              (lt_min (half_pos (sub_pos.mpr hzx_lt)) (by positivity))
          filter_upwards [Ioo_mem_nhdsGT hη_max_pos] with η ⟨hη0, hη_lt⟩
          have h1 : η < z.1.toReal / 2 := hη_lt.trans_le (min_le_left _ _)
          have h2 : η < (w⁻¹ - z.1.toReal) / 2 :=
            hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have h3 : η < w⁻¹ / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          exact ⟨hη0, by linarith, by linarith, by linarith⟩
        filter_upwards [hη_small] with η ⟨hη0, hx1, hx2, h2η⟩
        have hzeq : z = posENNRealOfReal z.1.toReal hzx_pos :=
          Subtype.ext (ENNReal.ofReal_toReal hzt).symm
        rw [hzeq, truncLogTest_eq_on_mid hw1 hη0 h2η hx1 hx2,
          congrFun (logIntegrand_of_pos hw0) _, indicator_of_mem (hzeq ▸ hz_lt),
          toReal_posENNRealOfReal, mul_comm z.1.toReal w, sub_self]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < w⁻¹ / 4 by positivity)] with η ⟨hη0, hη_lt⟩
        have h2η : 2 * η < w⁻¹ := by linarith
        have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
        have hge : w⁻¹ ≤ z.1.toReal := by
          by_contra hlt
          exact hz_lt <| by
            change z.1 < ENNReal.ofReal w⁻¹
            rw [← ENNReal.ofReal_toReal hzt]
            exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hw0)).mpr (not_le.mp hlt)
        rw [truncLogTest_apply, ite_eq_right htop, truncLogReal_def,
          ite_eq_left ⟨hw1, hη0, h2η⟩, congrFun (logIntegrand_of_pos hw0) z,
          indicator_of_notMem hz_lt]
        have hn1 : ¬ z.1.toReal ≤ η / 2 := by linarith
        have hn2 : ¬ z.1.toReal ≤ η := by linarith
        have hn3 : ¬ z.1.toReal ≤ w⁻¹ - η := by linarith
        have hn4 : ¬ z.1.toReal ≤ w⁻¹ - η / 2 := by linarith
        simp [hn1, hn2, hn3, hn4]
    have hint_lim : Tendsto (fun η : ℝ ↦
        ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) (𝓝[>] 0) (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
        (F := fun η z ↦ logIntegrand w z - truncLogTest w η z)
        (logIntegrand w)
        (Eventually.of_forall fun η ↦ (hg_meas.sub
          (truncLogTest w η).continuous.measurable).aestronglyMeasurable)
        (Eventually.of_forall fun η ↦ ae_of_all _ fun z ↦ by
          change ‖logIntegrand w z - truncLogTest w η z‖ ≤ logIntegrand w z
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (truncLogTest_bounds w η z).2)]
          exact sub_le_self _ (truncLogTest_bounds w η z).1)
        hg_int hae_pt
    have hcont : Continuous (fun t : ℝ ↦ min (1 : ℝ) (2 * t)) :=
      continuous_const.min (continuous_const.mul continuous_id)
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (min (1 : ℝ) (2 * 0)) by norm_num]
    exact (hcont.tendsto 0).comp hint_lim
  change Tendsto (fun η : ℝ ↦
      ∫ w, min 1 (2 * ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) ∂Q)
      (𝓝[>] 0) (𝓝 0)
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _, (0 : ℝ) ∂Q) by rw [integral_zero]]
  exact tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun η ↦ by
        have hm_int : Measurable (fun w : ℝ ↦
            ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) :=
          ((measurable_logIntegrand_uncurried.sub
            (measurable_truncLogTest_uncurried η)).stronglyMeasurable.integral_prod_right
            (ν := pppIntensity α lam)).measurable
        exact (measurable_const.min (measurable_const.mul hm_int)).aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ ae_of_all _ fun w ↦ by
        have hnn : 0 ≤ min (1 : ℝ)
            (2 * ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) :=
          le_min zero_le_one (mul_nonneg zero_le_two
            (integral_nonneg fun z ↦ sub_nonneg.mpr (truncLogTest_bounds w η z).2))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact min_le_left _ _)
      (integrable_const 1)
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun w hw ↦ hpt_lim w hw)

/-- Uniform $L^1$ bound between $F(\Pi_n)$ and $F_\eta(\Pi_n)$: for `0 < α < 1`, `0 < lam`, any
`δ : ℝ`, and any scaling $n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
there exists an $n$-independent envelope $G(\eta) \to 0$ ($\eta \to 0^+$) bounding
$\mathbb{E}[|F(\Pi_n) - F_\eta(\Pi_n)|]$ eventually in $n$ uniformly over $\eta \in \mathbb{R}$. -/
theorem eventually_l1_giantComp_sub_approx_le_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    ∃ G : ℝ → ℝ, Tendsto G (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ η : ℝ,
        ∫ ω : SampleSpace n,
            |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
              giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|
            ∂modelLaw n α (ε n) ≤ G η := by
  refine ⟨truncErrorEnvelope α lam, tendsto_truncErrorEnvelope hα0 hα1 hlam, ?_⟩
  have h2lam : lam < 2 * lam := by linarith
  filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds h2lam)] with n hpos hn_lt η
  let P : Measure (SampleSpace n) := modelLaw n α (ε n)
  let Q : Measure ℝ := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  have hratio_le : (n : ℝ) * (ε n) ^ α / lam ≤ 2 := (div_le_iff₀ hlam).mpr hn_lt.le
  have hprod_meas : Measurable (fun p : ℝ × SampleSpace n ↦
      |psiFunctional p.1 (empiricalHubMeasure n α δ (ε n) p.2) -
        psiApprox p.1 η (empiricalHubMeasure n α δ (ε n) p.2)|) :=
    ((measurable_psiFunctional_uncurried.sub (measurable_psiApprox_uncurried η)).comp
      (measurable_fst.prodMk
        ((measurable_empiricalHubMeasure n α δ (ε n)).comp measurable_snd))).norm
  have hprod_int : Integrable (fun p : ℝ × SampleSpace n ↦
      |psiFunctional p.1 (empiricalHubMeasure n α δ (ε n) p.2) -
        psiApprox p.1 η (empiricalHubMeasure n α δ (ε n) p.2)|) (Q.prod P) :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨w, ω⟩ ↦ by
      have b1 := psiFunctional_bounds w (empiricalHubMeasure n α δ (ε n) ω)
      have b2 := psiApprox_bounds w η (empiricalHubMeasure n α δ (ε n) ω)
      rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hpt_ω (ω : SampleSpace n) :
      |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
          giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)| ≤
        ∫ w, |psiFunctional w (empiricalHubMeasure n α δ (ε n) ω) -
          psiApprox w η (empiricalHubMeasure n α δ (ε n) ω)| ∂Q := by
    let μ := empiricalHubMeasure n α δ (ε n) ω
    rw [giantCompFunctional_of_pos hα0, giantCompApprox_def, ite_eq_left hα0]
    have hi1 : Integrable (fun w ↦ psiFunctional w μ) Q :=
      Integrable.of_bound (measurable_psiFunctional_uncurried.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
          exact (psiFunctional_bounds w μ).2)
    have hi2 : Integrable (fun w ↦ psiApprox w η μ) Q :=
      Integrable.of_bound ((measurable_psiApprox_uncurried η).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (psiApprox_bounds w η μ).1]
          exact (psiApprox_bounds w η μ).2)
    rw [← integral_sub hi1 hi2]
    exact abs_integral_le_integral_abs
  have hlhs_int : Integrable (fun ω : SampleSpace n ↦
      |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
        giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|) P :=
    Integrable.of_bound
      ((((measurable_giantCompFunctional α).sub
        (continuous_giantCompApprox hα0 η).measurable).comp
        (measurable_empiricalHubMeasure n α δ (ε n))).norm).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        have b1 := giantCompFunctional_bounds α (empiricalHubMeasure n α δ (ε n) ω)
        have b2 := giantCompApprox_bounds α η (empiricalHubMeasure n α δ (ε n) ω)
        rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have henv_int : Integrable
      (fun w : ℝ ↦
        min 1 (2 * ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam)) Q := by
    have hm_int : Measurable (fun w : ℝ ↦
        ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) :=
      ((measurable_logIntegrand_uncurried.sub
        (measurable_truncLogTest_uncurried η)).stronglyMeasurable.integral_prod_right
        (ν := pppIntensity α lam)).measurable
    refine Integrable.of_bound
      (measurable_const.min (measurable_const.mul hm_int)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ ?_)
    have hnn : 0 ≤ min (1 : ℝ)
        (2 * ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) :=
      le_min zero_le_one (mul_nonneg zero_le_two
        (integral_nonneg fun z ↦ sub_nonneg.mpr (truncLogTest_bounds w η z).2))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_left _ _
  calc ∫ ω : SampleSpace n,
        |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
          giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)| ∂P
      ≤ ∫ ω : SampleSpace n,
          (∫ w, |psiFunctional w (empiricalHubMeasure n α δ (ε n) ω) -
            psiApprox w η (empiricalHubMeasure n α δ (ε n) ω)| ∂Q) ∂P :=
        integral_mono hlhs_int hprod_int.integral_prod_right hpt_ω
    _ = ∫ w, (∫ ω : SampleSpace n,
          |psiFunctional w (empiricalHubMeasure n α δ (ε n) ω) -
            psiApprox w η (empiricalHubMeasure n α δ (ε n) ω)| ∂P) ∂Q :=
        (integral_integral_swap hprod_int).symm
    _ ≤ truncErrorEnvelope α lam η := by
        dsimp only [truncErrorEnvelope]
        refine integral_mono_ae hprod_int.integral_prod_left henv_int ?_
        filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw1
        have hw0 : 0 < w := zero_lt_one.trans_le hw1
        refine (l1_psiFunctional_sub_psiApprox_empirical_le
          (δ := δ) hα0 hα1 hlam hpos hw0 η).trans (min_le_min_left 1 ?_)
        exact mul_le_mul_of_nonneg_right hratio_le
          (integral_nonneg fun z ↦ sub_nonneg.mpr (truncLogTest_bounds w η z).2)

private lemma markov_giantCompFunctional_sub_approx (n : ℕ) {α δ ε η θ : ℝ}
    (hα0 : 0 < α) (hθ : 0 < θ) :
    (modelLaw n α ε).real
        {ω : SampleSpace n | θ ≤
          |giantCompFunctional α (empiricalHubMeasure n α δ ε ω) -
            giantCompApprox α η (empiricalHubMeasure n α δ ε ω)|} ≤
      θ⁻¹ * ∫ ω : SampleSpace n,
        |giantCompFunctional α (empiricalHubMeasure n α δ ε ω) -
          giantCompApprox α η (empiricalHubMeasure n α δ ε ω)| ∂modelLaw n α ε := by
  let P := modelLaw n α ε
  let g : SampleSpace n → ℝ := fun ω ↦
    |giantCompFunctional α (empiricalHubMeasure n α δ ε ω) -
      giantCompApprox α η (empiricalHubMeasure n α δ ε ω)|
  have hg_meas : Measurable g :=
    (((measurable_giantCompFunctional α).sub
      (continuous_giantCompApprox hα0 η).measurable).comp
      (measurable_empiricalHubMeasure n α δ ε)).norm
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have b1 := giantCompFunctional_bounds α (empiricalHubMeasure n α δ ε ω)
      have b2 := giantCompApprox_bounds α η (empiricalHubMeasure n α δ ε ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  let E := {ω : SampleSpace n | θ ≤ g ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hg_meas
  have h1 : θ * P.real E ≤ ∫ ω, g ω ∂P := by
    rw [show θ * P.real E = ∫ ω, E.indicator (fun _ ↦ θ) ω ∂P by
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]]
    exact integral_mono ((integrable_const θ).indicator hE_meas) hg_int fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [hω, indicator_of_mem]; exact hω
      · simp only [hω, not_false_eq_true, indicator_of_notMem]; exact abs_nonneg _
  exact (le_inv_mul_iff₀ hθ).mpr h1

/-- Eventual-in-$\eta$ and eventual-in-$n$ probability bound for $|F(\Pi_n) - F_\eta(\Pi_n)|$ under
general scaling $n \varepsilon_n^\alpha \to \lambda$. -/
theorem eventually_prob_giantComp_sub_approx_lt_of_tendsto {α lam θ ε₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) (hθ : 0 < θ) (hε₀ : 0 < ε₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | θ ≤
          |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
            giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|} < ε₀ := by
  obtain ⟨G, hG_lim, hG_ev⟩ :=
    eventually_l1_giantComp_sub_approx_le_of_tendsto hα0 hα1 hlam δ hε_pos hε_lim
  have hθG : Tendsto (fun η : ℝ ↦ θ⁻¹ * G η) (𝓝[>] 0) (𝓝 0) := by
    simpa using hG_lim.const_mul θ⁻¹
  filter_upwards [hθG.eventually (gt_mem_nhds hε₀)] with η hη
  filter_upwards [hG_ev] with n hn
  exact (markov_giantCompFunctional_sub_approx n hα0 hθ).trans_lt
    ((mul_le_mul_of_nonneg_left (hn η) (inv_nonneg.mpr hθ.le)).trans_lt hη)

/-- Eventual-in-$\eta$ and eventual-in-$n$ probability bound for $|F(\Pi_n) - F_\eta(\Pi_n)|$ under
canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem eventually_prob_giantComp_sub_approx_lt {α lam θ ε₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) (hθ : 0 < θ) (hε₀ : 0 < ε₀) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      (modelLaw n α (canonicalEps α lam n)).real
        {ω : SampleSpace n | θ ≤
          |giantCompFunctional α (empiricalHubMeasure n α δ (canonicalEps α lam n) ω) -
            giantCompApprox α η (empiricalHubMeasure n α δ (canonicalEps α lam n) ω)|} < ε₀ :=
  eventually_prob_giantComp_sub_approx_lt_of_tendsto hα0 hα1 hlam δ hθ hε₀
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

/-- Lower coboundedness guard ensuring that the real `limsup` of
`P_n(|F(Π_n) - F_η(Π_n)| ≥ θ)` never evaluates to a ConditionallyCompleteLinearOrder junk value. -/
theorem isCoboundedUnder_measureReal_giantComp_sub_approx
    (α δ : ℝ) (ε : ℕ → ℝ) (η θ : ℝ) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | θ ≤
          |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
            giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|}) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ measureReal_nonneg)

/-- Upper boundedness guard ensuring that the real `limsup` of
`P_n(|F(Π_n) - F_η(Π_n)| ≥ θ)` never evaluates to a ConditionallyCompleteLinearOrder junk value. -/
theorem isBoundedUnder_measureReal_giantComp_sub_approx
    (α δ : ℝ) (ε : ℕ → ℝ) (η θ : ℝ) :
    atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | θ ≤
          |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
            giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|}) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩

/-- Real-valued iterated limit
$\lim_{\eta \to 0^+} \limsup_{n \to \infty} \mathbb{P}(|F(\Pi_n) - F_\eta(\Pi_n)| \ge \theta) = 0$
under general scaling $n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendsto_limsup_measureReal_giantComp_sub_approx_of_tendsto
    {α lam θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) (hθ : 0 < θ)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun η : ℝ ↦ limsup (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | θ ≤
            |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
              giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, hG_lim, hG_ev⟩ :=
    eventually_l1_giantComp_sub_approx_le_of_tendsto hα0 hα1 hlam δ hε_pos hε_lim
  refine squeeze_zero ?_ ?_ (by simpa using hG_lim.const_mul θ⁻¹)
  · intro η
    refine le_limsup_of_le
      (isBoundedUnder_measureReal_giantComp_sub_approx α δ ε η θ)
      fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    exact measureReal_nonneg.trans hn
  · intro η
    refine limsup_le_of_le
      (isCoboundedUnder_measureReal_giantComp_sub_approx α δ ε η θ) ?_
    filter_upwards [hG_ev] with n hn
    exact (markov_giantCompFunctional_sub_approx n hα0 hθ).trans
      (mul_le_mul_of_nonneg_left (hn η) (inv_nonneg.mpr hθ.le))

/-- Real-valued iterated limit
$\lim_{\eta \to 0^+} \limsup_{n \to \infty} \mathbb{P}(|F(\Pi_n) - F_\eta(\Pi_n)| \ge \theta) = 0$
under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_limsup_measureReal_giantComp_sub_approx
    {α lam θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun η : ℝ ↦ limsup (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n | θ ≤
            |giantCompFunctional α (empiricalHubMeasure n α δ (canonicalEps α lam n) ω) -
              giantCompApprox α η (empiricalHubMeasure n α δ (canonicalEps α lam n) ω)|}) atTop)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_measureReal_giantComp_sub_approx_of_tendsto hα0 hα1 hlam δ hθ
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

/-- `ℝ≥0∞`-valued iterated limit
$\lim_{\eta \to 0^+} \limsup_{n \to \infty} \mathbb{P}(|F(\Pi_n) - F_\eta(\Pi_n)| \ge \theta) = 0$
under general scaling $n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendsto_limsup_prob_giantComp_sub_approx_of_tendsto
    {α lam θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) (hθ : 0 < θ)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun η : ℝ ↦ limsup (fun n : ℕ ↦
        (modelLaw n α (ε n))
          {ω : SampleSpace n | θ ≤
            |giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω) -
              giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω)|}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, hG_lim, hG_ev⟩ :=
    eventually_l1_giantComp_sub_approx_le_of_tendsto hα0 hα1 hlam δ hε_pos hε_lim
  have h_enn : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (θ⁻¹ * G η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hG_lim.const_mul θ⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_enn
    (fun _ ↦ bot_le) fun η ↦ limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hG_ev] with n hn
  rw [← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    ((markov_giantCompFunctional_sub_approx n hα0 hθ).trans
      (mul_le_mul_of_nonneg_left (hn η) (inv_nonneg.mpr hθ.le)))

/-- `ℝ≥0∞`-valued iterated limit
$\lim_{\eta \to 0^+} \limsup_{n \to \infty} \mathbb{P}(|F(\Pi_n) - F_\eta(\Pi_n)| \ge \theta) = 0$
under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_limsup_prob_giantComp_sub_approx
    {α lam θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (δ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun η : ℝ ↦ limsup (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n))
          {ω : SampleSpace n | θ ≤
            |giantCompFunctional α (empiricalHubMeasure n α δ (canonicalEps α lam n) ω) -
              giantCompApprox α η (empiricalHubMeasure n α δ (canonicalEps α lam n) ω)|}) atTop)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_prob_giantComp_sub_approx_of_tendsto hα0 hα1 hlam δ hθ
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

/-! ### 5. Billingsley approximation and $F(\Pi_n) \xrightarrow{d} F(\Pi) = \Xi$ -/

private lemma abs_integral_lipschitz_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {F : ℝ → ℝ} {M : ℝ} (hF_bdd : ∀ x y, dist (F x) (F y) ≤ M)
    {L : ℝ≥0} (hF_lip : LipschitzWith L F) {θ : ℝ} (hθ : 0 < θ) :
    |∫ ω, F (U ω) ∂P - ∫ ω, F (V ω) ∂P| ≤
      (L : ℝ) * θ + M * P.real {ω | θ < |U ω - V ω|} := by
  have hF_cont : Continuous F := hF_lip.continuous
  have h_int {W : Ω → ℝ} (hW : AEMeasurable W P) : Integrable (fun ω ↦ F (W ω)) P :=
    Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (‖F 0‖ + M) (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs]
        linarith [Real.dist_eq (F (W ω)) (F 0) ▸ hF_bdd (W ω) 0,
          abs_sub_abs_le_abs_sub (F (W ω)) (F 0)])
  have hdiff_int : Integrable (fun ω ↦ |F (U ω) - F (V ω)|) P :=
    ((h_int hU).sub (h_int hV)).norm
  have hS_meas : NullMeasurableSet {ω | |U ω - V ω| ≤ θ} P :=
    nullMeasurableSet_le
      (continuous_abs.measurable.comp_aemeasurable (hU.sub hV)) aemeasurable_const
  rw [← integral_sub (h_int hU) (h_int hV)]
  calc |∫ ω, (F (U ω) - F (V ω)) ∂P|
      ≤ ∫ ω, |F (U ω) - F (V ω)| ∂P := abs_integral_le_integral_abs
    _ = (∫ ω in {ω | |U ω - V ω| ≤ θ}, |F (U ω) - F (V ω)| ∂P) +
          ∫ ω in {ω | θ < |U ω - V ω|}, |F (U ω) - F (V ω)| ∂P := by
        rw [show {ω | θ < |U ω - V ω|} = {ω | |U ω - V ω| ≤ θ}ᶜ by ext ω; simp [not_le]]
        exact (integral_add_compl₀ hS_meas hdiff_int).symm
    _ ≤ (∫ _ in {ω | |U ω - V ω| ≤ θ}, ((L : ℝ) * θ) ∂P) +
          ∫ _ in {ω | θ < |U ω - V ω|}, M ∂P :=
        add_le_add
          (setIntegral_mono_on₀ hdiff_int.integrableOn integrableOn_const hS_meas fun ω hω ↦
            (Real.dist_eq (F (U ω)) (F (V ω)) ▸ hF_lip.dist_le_mul (U ω) (V ω)).trans
              (mul_le_mul_of_nonneg_left (Real.dist_eq (U ω) (V ω) ▸ hω) L.coe_nonneg))
          (setIntegral_mono hdiff_int.integrableOn integrableOn_const fun ω ↦ by
            simpa only [Real.dist_eq] using hF_bdd (U ω) (V ω))
    _ = ((L : ℝ) * θ) * P.real {ω | |U ω - V ω| ≤ θ} + M * P.real {ω | θ < |U ω - V ω|} := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, smul_eq_mul]; ring
    _ ≤ (L : ℝ) * θ + M * P.real {ω | θ < |U ω - V ω|} := by
        have hnn : 0 ≤ (L : ℝ) * θ := mul_nonneg L.coe_nonneg hθ.le
        nlinarith [measureReal_le_one (μ := P) (s := {ω | |U ω - V ω| ≤ θ})]

/-- Billingsley's approximation theorem on $\mathbb{R}$ across varying probability spaces: if
$X_{\eta, n} \xrightarrow{d} Z_\eta$ as $n \to \infty$ for every $\eta > 0$,
$Z_\eta \xrightarrow{\mathbb{P}} Z$ as $\eta \to 0^+$, and
$\mathbb{P}_n(|X_n - X_{\eta, n}| \ge \theta)$ is eventually arbitrarily small as $\eta \to 0^+$
and $n \to \infty$, then $X_n \xrightarrow{d} Z$. -/
theorem tendstoInDistribution_of_approx {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {X_approx : ℝ → (n : ℕ) → Ω n → ℝ}
    {Z_approx : ℝ → Ω' → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P')
    (hconv_approx : ∀ η > (0 : ℝ),
      TendstoInDistribution (X_approx η) atTop (Z_approx η) P P')
    (hZ_lim : ∀ θ > (0 : ℝ),
      Tendsto (fun η : ℝ ↦ P'.real {ω' | θ < |Z_approx η ω' - Z ω'|}) (𝓝[>] 0) (𝓝 0))
    (hX_err : ∀ θ > (0 : ℝ), ∀ ε₀ > (0 : ℝ),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
        (P n).real {ω | θ ≤ |X n ω - X_approx η n ω|} < ε₀) :
    TendstoInDistribution X atTop Z P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := hZ
  tendsto := MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun F
      ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩ ↦ by
    have hF_cont : Continuous F := hF_lip.continuous
    have hM_nn : 0 ≤ M := by simpa using hF_bdd 0 0
    rcases eq_zero_or_pos L with rfl | hL_pos
    · have hconst : F = fun _ ↦ F 0 := funext fun x ↦
        dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x 0)
      rw [hconst]
      simp [ProbabilityMeasure.coe_mk]
    · have hL : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
      rw [Metric.tendsto_nhds]
      intro ε hε
      let θ : ℝ := ε / (6 * (L : ℝ))
      have hθ : 0 < θ := by positivity
      let M₁ : ℝ := M + 1
      have hM₁ : 0 < M₁ := by positivity
      have hev_Z := (hZ_lim θ hθ).eventually (gt_mem_nhds (show 0 < ε / (6 * M₁) by positivity))
      have hev_X := hX_err θ hθ (ε / (6 * M₁)) (by positivity)
      obtain ⟨η, ⟨hZ_η, hX_η⟩, hη_pos⟩ :=
        ((hev_Z.and hev_X).and self_mem_nhdsWithin).exists
      have hη_dist := (hconv_approx η hη_pos).tendsto
      have hη_int : Tendsto (fun n ↦ ∫ x, F x ∂((P n).map (X_approx η n))) atTop
          (𝓝 (∫ x, F x ∂(P'.map (Z_approx η)))) := by
        simpa only [ProbabilityMeasure.coe_mk] using
          (MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mp hη_dist)
            F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      filter_upwards [hX_η, (Metric.tendsto_nhds.mp hη_int) (ε / 3) (by positivity)] with
        n hn_err hn_mid
      simp only [ProbabilityMeasure.coe_mk, Real.dist_eq] at hn_mid ⊢
      have hXη_aem : AEMeasurable (X_approx η n) (P n) :=
        (hconv_approx η hη_pos).forall_aemeasurable n
      have hZη_aem : AEMeasurable (Z_approx η) P' :=
        (hconv_approx η hη_pos).aemeasurable_limit
      rw [integral_map (hX n) hF_cont.aestronglyMeasurable,
        integral_map hZ hF_cont.aestronglyMeasurable]
      rw [integral_map hXη_aem hF_cont.aestronglyMeasurable,
        integral_map hZη_aem hF_cont.aestronglyMeasurable] at hn_mid
      have hLθ : (L : ℝ) * θ = ε / 6 := by dsimp only [θ]; field_simp [hL.ne']
      have h1 : |∫ ω, F (X n ω) ∂(P n) - ∫ ω, F (X_approx η n ω) ∂(P n)| < ε / 3 := by
        have hb := abs_integral_lipschitz_sub_le (hX n) hXη_aem hF_bdd hF_lip hθ
        have hm_sub : (P n).real {ω | θ < |X n ω - X_approx η n ω|} ≤
            (P n).real {ω | θ ≤ |X n ω - X_approx η n ω|} :=
          measureReal_mono fun ω (hlt : θ < |X n ω - X_approx η n ω|) ↦
            show θ ≤ |X n ω - X_approx η n ω| from hlt.le
        have hM_lt : M * (P n).real {ω | θ < |X n ω - X_approx η n ω|} < ε / 6 := by
          calc M * (P n).real {ω | θ < |X n ω - X_approx η n ω|}
              ≤ M₁ * (P n).real {ω | θ ≤ |X n ω - X_approx η n ω|} :=
                mul_le_mul (by dsimp [M₁]; linarith) hm_sub measureReal_nonneg hM₁.le
            _ < M₁ * (ε / (6 * M₁)) := mul_lt_mul_of_pos_left hn_err hM₁
            _ = ε / 6 := by field_simp [hM₁.ne']
        linarith
      have h3 : |∫ ω', F (Z_approx η ω') ∂P' - ∫ ω', F (Z ω') ∂P'| < ε / 3 := by
        have hb := abs_integral_lipschitz_sub_le hZη_aem hZ hF_bdd hF_lip hθ
        have hM_lt : M * P'.real {ω' | θ < |Z_approx η ω' - Z ω'|} < ε / 6 := by
          calc M * P'.real {ω' | θ < |Z_approx η ω' - Z ω'|}
              ≤ M₁ * P'.real {ω' | θ < |Z_approx η ω' - Z ω'|} :=
                mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) measureReal_nonneg
            _ < M₁ * (ε / (6 * M₁)) := mul_lt_mul_of_pos_left hZ_η hM₁
            _ = ε / 6 := by field_simp [hM₁.ne']
        linarith
      calc |∫ ω, F (X n ω) ∂(P n) - ∫ ω', F (Z ω') ∂P'|
          ≤ |∫ ω, F (X n ω) ∂(P n) - ∫ ω, F (X_approx η n ω) ∂(P n)| +
            (|∫ ω, F (X_approx η n ω) ∂(P n) - ∫ ω', F (Z_approx η ω') ∂P'| +
              |∫ ω', F (Z_approx η ω') ∂P' - ∫ ω', F (Z ω') ∂P'|) := by
            refine (abs_sub_le _ (∫ ω, F (X_approx η n ω) ∂(P n)) _).trans ?_
            gcongr; exact abs_sub_le _ _ _
        _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
        _ = ε := by ring

/-- Convergence in distribution $F(\Pi_n) \xrightarrow{d} \Xi = F(\Pi)$ under `modelLaw n α (ε n)`
for `0 < α < 1`, `0 < lam`, `0 < δ`, and general scaling $n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendstoInDistribution_giantCompFunctional_of_tendsto {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω))
      atTop (xiRV α) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_of_approx
    (X_approx := fun η n ω ↦ giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω))
    (Z_approx := fun η ↦ giantCompApprox α η)
    (fun n ↦ ((measurable_giantCompFunctional α).comp
      (measurable_empiricalHubMeasure n α δ (ε n))).aemeasurable)
    (measurable_giantCompFunctional α).aemeasurable
    (fun η _ ↦ tendstoInDistribution_giantCompApprox_of_tendsto hα0 hlam hδ η hε_pos hε_lim)
    (fun _ hθ ↦ tendsto_prob_giantCompApprox hα0 hα1 hlam hθ)
    (fun _ hθ _ hε₀ ↦
      eventually_prob_giantComp_sub_approx_lt_of_tendsto
        hα0 hα1 hlam δ hθ hε₀ hε_pos hε_lim)

/-- Convergence in distribution $F(\Pi_n) \xrightarrow{d} \Xi = F(\Pi)$ on the weight space
`weightLaw n α` under general scaling $n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendstoInDistribution_giantCompFunctional_weightLaw_of_tendsto {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun w : Fin n → ℝ ↦
        giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w))
      atTop (xiRV α) (fun n ↦ weightLaw n α)
      (pppLaw α lam : Measure PPPSpace) where
  forall_aemeasurable n := ((measurable_giantCompFunctional α).comp
    (measurable_empiricalHubWeightMeasure n α δ (ε n))).aemeasurable
  aemeasurable_limit := (measurable_giantCompFunctional α).aemeasurable
  tendsto := by
    refine (tendstoInDistribution_giantCompFunctional_of_tendsto
      hα0 hα1 hlam hδ hε_pos hε_lim).tendsto.congr fun n ↦
      ProbabilityMeasure.toMeasure_injective ?_
    have hcomp :
        (fun ω : SampleSpace n ↦
          giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω)) =
          (fun w : Fin n → ℝ ↦
            giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w)) ∘ Prod.fst := by
      ext ω; simp
    change (modelLaw n α (ε n)).map
        (fun ω : SampleSpace n ↦ giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω)) =
      (weightLaw n α).map
        (fun w : Fin n → ℝ ↦ giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w))
    rw [hcomp, ← Measure.map_map (f := Prod.fst)
      (g := fun w : Fin n → ℝ ↦
        giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w))
      ((measurable_giantCompFunctional α).comp
        (measurable_empiricalHubWeightMeasure n α δ (ε n))) measurable_fst,
      map_fst_modelLaw]

/-- Convergence in distribution $F(\Pi_n) \xrightarrow{d} \Xi = F(\Pi)$ under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_giantCompFunctional {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ : 0 < δ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        giantCompFunctional α (empiricalHubMeasure n α δ (canonicalEps α lam n) ω))
      atTop (xiRV α) (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_giantCompFunctional_of_tendsto hα0 hα1 hlam hδ
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

/-- Convergence in distribution $F(\Pi_n) \xrightarrow{d} \Xi = F(\Pi)$ on `weightLaw n α` under
canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_giantCompFunctional_weightLaw {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ : 0 < δ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun w : Fin n → ℝ ↦
        giantCompFunctional α (empiricalHubWeightMeasure n α δ (canonicalEps α lam n) w))
      atTop (xiRV α) (fun n ↦ weightLaw n α)
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_giantCompFunctional_weightLaw_of_tendsto hα0 hα1 hlam hδ
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

end Papers.arxiv_2610_29564
