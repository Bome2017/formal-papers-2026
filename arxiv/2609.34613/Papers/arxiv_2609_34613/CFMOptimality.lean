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

public import Papers.arxiv_2609_34613.VarianceDecomposition

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Orthogonal CFM-to-FM Variance Decomposition and Optimality

This module formalizes parts 1–2 of Theorem `thm:CFMbound` in Zeyuan Yu, Zhi Chang, and Shiwei
Lan, *Probabilistic Geodesic Flow Matching on Location-Scale Families* (`arXiv:2609.34613v1`),
under standard Lean axioms.

## Main declarations

* `cfmTimeLoss_eq_fmTimeLoss_add_posteriorVar`, `cfmLoss_eq_fmLoss_add_posteriorVecFieldVar`:
  single-time and integrated orthogonal decomposition `L_CFM(v) = L_FM(v) + C`.
* `posteriorVecFieldVar_le_cfmLoss`, `cfmLoss_eq_posteriorVecFieldVar_iff`: sharp lower bound
  `C ≤ L_CFM(v)` and almost-everywhere equality characterization `v = u_marg`.
* `cfmLoss_marginalVectorField_eq_posteriorVecFieldVar`: attainment of the lower bound `C` at
  `marginalVectorField`.
* `posteriorVecFieldVar_le_iInf_cfmLoss`, `iInf_cfmLoss_eq_posteriorVecFieldVar_iff`: infimum
  bound `C ≤ ⨅ θ, L_CFM(v θ)` and exactness criterion `⨅ θ, L_FM(v θ) = 0` for parameterized
  families.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 4 and Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace

/-! ### Orthogonal CFM-to-FM Variance Decomposition (`thm:CFMbound` Parts 1–2) -/

section CFMDecomposition

private lemma marginalDensity_tx_integrable {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦ marginalDensity q_data p_cond z.1 z.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
  set μI := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hp_triple := integrable_condDensity_triple q_data hp_meas hp_nonneg hp_prob
  have hmp := measurePreserving_triple μI q_data (volume : Measure (EuclideanSpace ℝ ι))
  simp_rw [marginalDensity_apply]
  exact (hmp.integrable_comp_of_integrable hp_triple).integral_prod_left

private lemma integral_marginalPathMeasure_eq {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [SFinite q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    (hp_nonneg : ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hpt : Integrable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, f x ∂(marginalPathMeasure q_data p_cond t) =
      ∫ x, marginalDensity q_data p_cond t x * f x := by
  have hmarg_meas : AEMeasurable (marginalDensity q_data p_cond t) volume := by
    rw [marginalDensity_def]
    exact hpt.integral_prod_right.aestronglyMeasurable.aemeasurable
  have hmarg_nn : 0 ≤ᵐ[volume] marginalDensity q_data p_cond t := ae_of_all _ fun x ↦ by
    rw [marginalDensity_apply]
    exact integral_nonneg fun x₁ ↦ hp_nonneg x₁ x
  rw [marginalPathMeasure_apply, TauCeti.Probability.integral_withDensity_ofReal
    hmarg_meas hmarg_nn]
  simp only [smul_eq_mul]

private lemma cfm_slice_regularity {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        Integrable (Function.uncurry (p_cond t)) (q_data.prod volume)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        AEStronglyMeasurable (Function.uncurry (u_cond t)) (q_data.prod volume)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2) (q_data.prod volume)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), AEStronglyMeasurable (v t) volume) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        Integrable (fun x ↦ ‖v t x‖ ^ 2) (marginalPathMeasure q_data p_cond t)) := by
  set μI := volume.restrict (Icc (0 : ℝ) 1)
  have hp_triple := integrable_condDensity_triple q_data hp_meas hp_nonneg hp_prob
  have hp_tx_int := marginalDensity_tx_integrable q_data hp_meas hp_nonneg hp_prob
  have hae_hp_int : ∀ᵐ t ∂μI, Integrable (Function.uncurry (p_cond t)) (q_data.prod volume) :=
    ((integrable_prod_iff hp_meas).mp hp_triple).1
  refine ⟨hp_meas.prodMk_left, hae_hp_int, hu_meas.prodMk_left,
    ((integrable_prod_iff (hp_meas.mul (hu_meas.norm.pow 2))).mp hu_L2).1,
    hv_meas.prodMk_left, ?_⟩
  have h1 := ((integrable_prod_iff
    (hp_tx_int.aestronglyMeasurable.mul (hv_meas.norm.pow 2))).mp hv_L2).1
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_int, h1] with t ht hpt hvt
  have hmarg_meas : AEMeasurable (marginalDensity q_data p_cond t) volume := by
    rw [marginalDensity_def]
    exact hpt.integral_prod_right.aestronglyMeasurable.aemeasurable
  have hmarg_nn : 0 ≤ᵐ[volume] marginalDensity q_data p_cond t := ae_of_all _ fun x ↦ by
    rw [marginalDensity_apply]
    exact integral_nonneg fun x₁ ↦ hp_nonneg t ht x₁ x
  rw [marginalPathMeasure_apply, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hmarg_meas hmarg_nn]
  simpa [smul_eq_mul] using hvt

/-- Single-time orthogonal CFM-to-FM decomposition and integrability of both pieces. -/
theorem cfmTimeLoss_eq_fmTimeLoss_add_posteriorVar {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t : ℝ} {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hp_nonneg : ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_int : Integrable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hu_meas : AEStronglyMeasurable (Function.uncurry (u_cond t)) (q_data.prod volume))
    (hu_L2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2) (q_data.prod volume))
    (hw_meas : AEStronglyMeasurable w volume)
    (hw_L2 : Integrable (fun x ↦ ‖w x‖ ^ 2) (marginalPathMeasure q_data p_cond t)) :
    (∫ x₁, (∫ x, ‖w x - u_cond t x₁ x‖ ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data =
      (∫ x, ‖w x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
        ∂(marginalPathMeasure q_data p_cond t)) +
      (∫ x, vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
        ∂(marginalPathMeasure q_data p_cond t))) ∧
    Integrable (fun x ↦ ‖w x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2)
      (marginalPathMeasure q_data p_cond t) ∧
    Integrable (fun x ↦ vectorVariance (posteriorMeasure q_data p_cond t x)
      (fun x₁ ↦ u_cond t x₁ x)) (marginalPathMeasure q_data p_cond t) := by
  have hmarg_int : Integrable (marginalDensity q_data p_cond t) volume := by
    rw [marginalDensity_def]
    exact hp_int.integral_prod_right
  have hmarg_nn : ∀ x, 0 ≤ marginalDensity q_data p_cond t x := fun x ↦ by
    rw [marginalDensity_apply]
    exact integral_nonneg fun x₁ ↦ hp_nonneg x₁ x
  have hw_prod := integrable_mul_sq_of_marginal_L2 q_data hp_meas hp_nonneg hp_int hw_meas hw_L2
  have hdiff_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p_cond t z.1 z.2 * ‖w z.2 - u_cond t z.1 z.2‖ ^ 2) (q_data.prod volume) := by
    refine ((hw_prod.const_mul 2).fun_add (hu_L2.const_mul 2)).mono'
      (hp_meas.mul (((hw_meas.comp_snd.sub hu_meas).norm).pow 2)) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_nonneg z.1 z.2) (sq_nonneg _))]
    have htri : ‖w z.2 - u_cond t z.1 z.2‖ ^ 2 ≤ 2 * ‖w z.2‖ ^ 2 + 2 * ‖u_cond t z.1 z.2‖ ^ 2 := by
      have h1 : ‖w z.2 - u_cond t z.1 z.2‖ ≤ ‖w z.2‖ + ‖u_cond t z.1 z.2‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (w z.2), norm_nonneg (u_cond t z.1 z.2),
        norm_nonneg (w z.2 - u_cond t z.1 z.2), sq_nonneg (‖w z.2‖ - ‖u_cond t z.1 z.2‖)]
    change p_cond t z.1 z.2 * ‖w z.2 - u_cond t z.1 z.2‖ ^ 2 ≤
      2 * (p_cond t z.1 z.2 * ‖w z.2‖ ^ 2) + 2 * (p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2)
    nlinarith [hp_nonneg z.1 z.2]
  have hdis := bayes_disintegration_integral q_data hp_meas hp_nonneg hp_int
    (F := fun x₁ x ↦ ‖w x - u_cond t x₁ x‖ ^ 2) hdiff_int
  have hpu_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p_cond t z.1 z.2 • u_cond t z.1 z.2) (q_data.prod volume) := by
    refine (hp_int.fun_add hu_L2).mono' (hp_meas.smul hu_meas) (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nonneg z.1 z.2)]
    nlinarith [hp_nonneg z.1 z.2, sq_nonneg (‖u_cond t z.1 z.2‖ - 1)]
  have hu_marg_meas : AEStronglyMeasurable (marginalVectorField q_data p_cond u_cond t) volume := by
    rw [marginalVectorField_def]
    dsimp only
    exact (hmarg_int.aestronglyMeasurable.inv₀).smul
      hpu_int.integral_prod_right.aestronglyMeasurable
  have hp_int_x₁ : ∀ᵐ x ∂volume, Integrable (fun x₁ ↦ p_cond t x₁ x) q_data :=
    ((integrable_prod_iff' hp_meas).mp hp_int).1
  have hu_L2_x₁ : ∀ᵐ x ∂volume, Integrable (fun x₁ ↦ p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2) q_data :=
    ((integrable_prod_iff' (hp_meas.mul (hu_meas.norm.pow 2))).mp hu_L2).1
  have hu_meas_x₁ : ∀ᵐ x ∂volume, AEStronglyMeasurable (fun x₁ ↦ u_cond t x₁ x) q_data :=
    hu_meas.prodMk_right
  have hae_pos : ∀ᵐ x ∂(marginalPathMeasure q_data p_cond t),
      0 < marginalDensity q_data p_cond t x := by
    have hf_meas : AEMeasurable
        (fun x ↦ ENNReal.ofReal (marginalDensity q_data p_cond t x)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hmarg_int.aestronglyMeasurable.aemeasurable
    rw [marginalPathMeasure_apply, ae_withDensity_iff' hf_meas]
    exact ae_of_all _ fun x hx ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hll : marginalPathMeasure q_data p_cond t ≪ volume := by
    rw [marginalPathMeasure_apply]
    exact withDensity_absolutelyContinuous _ _
  have hae_decomp : ∀ᵐ x ∂(marginalPathMeasure q_data p_cond t),
      ∫ x₁, ‖w x - u_cond t x₁ x‖ ^ 2 ∂(posteriorMeasure q_data p_cond t x) =
        ‖w x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2 +
          vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x) := by
    filter_upwards [hae_pos, hll hp_int_x₁, hll hu_L2_x₁, hll hu_meas_x₁] with
      x hpos hpx hux humx
    have : IsProbabilityMeasure (posteriorMeasure q_data p_cond t x) :=
      isProbabilityMeasure_posteriorMeasure q_data (fun x₁ ↦ hp_nonneg x₁ x) hpx hpos
    have hpost_ll : posteriorMeasure q_data p_cond t x ≪ q_data := by
      rw [posteriorMeasure_apply]
      exact withDensity_absolutelyContinuous _ _
    have hu_memLp : MemLp (fun x₁ ↦ u_cond t x₁ x) 2 (posteriorMeasure q_data p_cond t x) := by
      rw [memLp_two_iff_integrable_sq_norm (humx.mono_ac hpost_ll), posteriorMeasure_apply,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (hpx.aestronglyMeasurable.aemeasurable.div_const _)
          (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg x₁ x) hpos.le)]
      have heq : (fun x₁ ↦ (p_cond t x₁ x / marginalDensity q_data p_cond t x) •
          ‖u_cond t x₁ x‖ ^ 2) = fun x₁ ↦ (marginalDensity q_data p_cond t x)⁻¹ *
            (p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2) := by
        funext x₁; simp only [smul_eq_mul]; ring
      rw [heq]; exact hux.const_mul _
    rw [vectorVariance_orthogonal_decomp (posteriorMeasure q_data p_cond t x) hu_memLp (w x),
      marginalVectorField_eq_posterior_integral q_data u_cond
        hpx.aestronglyMeasurable.aemeasurable (fun x₁ ↦ hp_nonneg x₁ x)]
  have htot_int : Integrable
      (fun x ↦ ∫ x₁, ‖w x - u_cond t x₁ x‖ ^ 2 ∂(posteriorMeasure q_data p_cond t x))
      (marginalPathMeasure q_data p_cond t) := by
    rw [marginalPathMeasure_apply, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hmarg_int.aestronglyMeasurable.aemeasurable (ae_of_all _ hmarg_nn)]
    refine hdiff_int.integral_prod_right.congr ?_
    filter_upwards [hp_int_x₁] with x hpx
    simp only [smul_eq_mul]
    rw [posteriorMeasure_apply, TauCeti.Probability.integral_withDensity_ofReal
      (hpx.aestronglyMeasurable.aemeasurable.div_const _)
      (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg x₁ x) (hmarg_nn x))]
    simp_rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
    rw [integral_const_mul]
    by_cases h0 : marginalDensity q_data p_cond t x = 0
    · rw [h0, zero_mul]
      rw [marginalDensity_apply] at h0
      have hae0 : ∀ᵐ x₁ ∂q_data, p_cond t x₁ x = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x₁ ↦ hp_nonneg x₁ x) hpx).mp h0
      exact integral_eq_zero_of_ae (hae0.mono fun x₁ hx₁ ↦ by simp [hx₁])
    · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  have hfm_int : Integrable (fun x ↦ ‖w x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2)
      (marginalPathMeasure q_data p_cond t) := by
    refine htot_int.mono' ((((hw_meas.sub hu_marg_meas).norm).pow 2).mono_ac hll) ?_
    filter_upwards [hae_decomp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx]
    linarith [vectorVariance_nonneg (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)]
  have hvar_int : Integrable
      (fun x ↦ vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x))
      (marginalPathMeasure q_data p_cond t) := by
    refine (htot_int.sub hfm_int).congr ?_
    filter_upwards [hae_decomp] with x hx
    rw [Pi.sub_apply]
    linarith
  refine ⟨?_, hfm_int, hvar_int⟩
  rw [hdis, integral_congr_ae hae_decomp, integral_add hfm_int hvar_int]

/-- Orthogonal CFM-to-FM variance decomposition (`thm:CFMbound`, part 1):
`cfmLoss v = fmLoss v + posteriorVecFieldVar` for any candidate vector field `v` in `L²(P_t)`. -/
theorem cfmLoss_eq_fmLoss_add_posteriorVecFieldVar {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond v =
      fmLoss (marginalPathMeasure q_data p_cond) (marginalVectorField q_data p_cond u_cond) v +
        posteriorVecFieldVar q_data p_cond u_cond := by
  set μI := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hp_tx_int := marginalDensity_tx_integrable q_data hp_meas hp_nonneg hp_prob
  obtain ⟨hu_marg_meas, hu_marg_L2⟩ :=
    marginalVectorField_aestronglyMeasurable_and_L2 q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
  have hfm_tx_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      marginalDensity q_data p_cond z.1 z.2 *
        ‖v z.1 z.2 - marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2) (μI.prod volume) := by
    refine ((hv_L2.const_mul 2).fun_add (hu_marg_L2.const_mul 2)).mono'
      (hp_tx_int.aestronglyMeasurable.mul (((hv_meas.sub hu_marg_meas).norm).pow 2)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with z hz
    have hpt_nn : 0 ≤ marginalDensity q_data p_cond z.1 z.2 := by
      rw [marginalDensity_apply]
      exact integral_nonneg fun x₁ ↦ hp_nonneg z.1 hz x₁ z.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpt_nn (sq_nonneg _))]
    have htri : ‖v z.1 z.2 - marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2 ≤
        2 * ‖v z.1 z.2‖ ^ 2 + 2 * ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2 := by
      have h1 := norm_sub_le (v z.1 z.2) (marginalVectorField q_data p_cond u_cond z.1 z.2)
      nlinarith [norm_nonneg (v z.1 z.2),
        norm_nonneg (marginalVectorField q_data p_cond u_cond z.1 z.2),
        norm_nonneg (v z.1 z.2 - marginalVectorField q_data p_cond u_cond z.1 z.2),
        sq_nonneg (‖v z.1 z.2‖ - ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖)]
    change marginalDensity q_data p_cond z.1 z.2 *
        ‖v z.1 z.2 - marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2 ≤
      2 * (marginalDensity q_data p_cond z.1 z.2 * ‖v z.1 z.2‖ ^ 2) +
        2 * (marginalDensity q_data p_cond z.1 z.2 *
          ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2)
    nlinarith [hpt_nn]
  obtain ⟨hae_hp_meas, hae_hp_int, hae_hu_meas, hae_hu_L2, hae_hv_meas, hae_hv_L2⟩ :=
    cfm_slice_regularity q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2 hv_meas hv_L2
  have hae_slice : ∀ᵐ t ∂μI,
      (∫ x₁, (∫ x, ‖v t x - u_cond t x₁ x‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data) =
        (∫ x, ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
          ∂(marginalPathMeasure q_data p_cond t)) +
        (∫ x, vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
          ∂(marginalPathMeasure q_data p_cond t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_meas, hae_hp_int, hae_hu_meas,
      hae_hu_L2, hae_hv_meas, hae_hv_L2] with t ht hpm hpi hum hu2 hvm hv2
    exact (cfmTimeLoss_eq_fmTimeLoss_add_posteriorVar q_data hpm (hp_nonneg t ht) hpi hum hu2
      hvm hv2).1
  have hfm_t_int : Integrable (fun t ↦ ∫ x,
      ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
        ∂(marginalPathMeasure q_data p_cond t)) μI := by
    refine hfm_tx_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_int] with t ht hpt
    exact (integral_marginalPathMeasure_eq q_data (hp_nonneg t ht) hpt _).symm
  have hvar_t_int : Integrable (fun t ↦ ∫ x,
      vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
        ∂(marginalPathMeasure q_data p_cond t)) μI := by
    have h0_fm_tx : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 *
          ‖(0 : EuclideanSpace ℝ ι) - marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2)
        (μI.prod volume) := by
      simpa only [zero_sub, norm_neg] using hu_marg_L2
    have hu2_t : Integrable (fun t ↦ ∫ x₁, (∫ x, ‖u_cond t x₁ x‖ ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data) μI := by
      refine hu_L2.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_meas, hae_hp_int, hae_hu_L2] with
        t ht hpm hpi hu2
      rw [integral_prod (fun z ↦ p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2) hu2]
      refine integral_congr_ae ?_
      have hp_meas_x : ∀ᵐ x₁ ∂q_data, AEMeasurable (p_cond t x₁) volume :=
        ((integrable_prod_iff hpm).mp hpi).1.mono fun _ h ↦ h.aestronglyMeasurable.aemeasurable
      filter_upwards [hp_meas_x] with x₁ hx₁
      rw [TauCeti.Probability.integral_withDensity_ofReal hx₁ (ae_of_all _ (hp_nonneg t ht x₁))]
      simp only [smul_eq_mul]
    have h0_fm_t : Integrable (fun t ↦ ∫ x,
        ‖(0 : EuclideanSpace ℝ ι) - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
          ∂(marginalPathMeasure q_data p_cond t)) μI := by
      refine h0_fm_tx.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_int] with t ht hpt
      exact (integral_marginalPathMeasure_eq q_data (hp_nonneg t ht) hpt _).symm
    refine (hu2_t.sub h0_fm_t).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_meas, hae_hp_int, hae_hu_meas,
      hae_hu_L2] with t ht hpm hpi hum hu2
    have h0 := (cfmTimeLoss_eq_fmTimeLoss_add_posteriorVar q_data hpm (hp_nonneg t ht) hpi hum hu2
      (w := 0) aestronglyMeasurable_const (by simp)).1
    simp only [Pi.zero_apply, zero_sub, norm_neg] at h0
    rw [Pi.sub_apply]; simp only [zero_sub, norm_neg]; linarith
  rw [cfmLoss_apply, fmLoss_apply, posteriorVecFieldVar_apply, integral_congr_ae hae_slice,
    integral_add hfm_t_int hvar_t_int]

/-- Sharp lower bound (`thm:CFMbound`, part 2): `posteriorVecFieldVar ≤ cfmLoss v` for every
`L²` vector field `v`. -/
theorem posteriorVecFieldVar_le_cfmLoss {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    posteriorVecFieldVar q_data p_cond u_cond ≤
      cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond v := by
  rw [cfmLoss_eq_fmLoss_add_posteriorVecFieldVar q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
    hv_meas hv_L2]
  have hfm_nn : 0 ≤ fmLoss (marginalPathMeasure q_data p_cond)
      (marginalVectorField q_data p_cond u_cond) v := by
    rw [fmLoss_apply]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Equality characterization in `thm:CFMbound`: `cfmLoss v = posteriorVecFieldVar` if and only
if `v t x = marginalVectorField q_data p_cond u_cond t x` for a.e. `t ∈ [0, 1]` and
`marginalPathMeasure t`-a.e. `x`. -/
theorem cfmLoss_eq_posteriorVecFieldVar_iff {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond v =
      posteriorVecFieldVar q_data p_cond u_cond ↔
      ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ∀ᵐ x ∂(marginalPathMeasure q_data p_cond t),
          v t x = marginalVectorField q_data p_cond u_cond t x := by
  set μI := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  rw [cfmLoss_eq_fmLoss_add_posteriorVecFieldVar q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
    hv_meas hv_L2, add_eq_right, fmLoss_apply]
  have hmp := measurePreserving_triple μI q_data (volume : Measure (EuclideanSpace ℝ ι))
  have hp_tx_int := marginalDensity_tx_integrable q_data hp_meas hp_nonneg hp_prob
  have hu2_tx_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      ∫ x₁, p_cond z.1 x₁ z.2 * ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂q_data) (μI.prod volume) :=
    (hmp.integrable_comp_of_integrable hu_L2).integral_prod_left
  obtain ⟨hu_marg_meas, _⟩ :=
    marginalVectorField_aestronglyMeasurable_and_L2 q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
  obtain ⟨hae_hp_meas, hae_hp_int, hae_hu_meas, hae_hu_L2, hae_hv_meas, hae_hv_L2⟩ :=
    cfm_slice_regularity q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2 hv_meas hv_L2
  have hfm_slice_int : ∀ᵐ t ∂μI, Integrable
      (fun x ↦ ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2)
      (marginalPathMeasure q_data p_cond t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_meas, hae_hp_int, hae_hu_meas,
      hae_hu_L2, hae_hv_meas, hae_hv_L2] with t ht hpm hpi hum hu2 hvm hv2
    exact (cfmTimeLoss_eq_fmTimeLoss_add_posteriorVar q_data hpm (hp_nonneg t ht) hpi hum hu2
      hvm hv2).2.1
  have hfm_t_int : Integrable (fun t ↦ ∫ x,
      ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
        ∂(marginalPathMeasure q_data p_cond t)) μI := by
    have hfm_tx_meas : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 *
          ‖v z.1 z.2 - marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2)
        (μI.prod volume) :=
      hp_tx_int.aestronglyMeasurable.mul (((hv_meas.sub hu_marg_meas).norm).pow 2)
    have hfm_t_meas : AEStronglyMeasurable (fun t ↦ ∫ x,
        ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
          ∂(marginalPathMeasure q_data p_cond t)) μI := by
      refine hfm_tx_meas.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_int] with t ht hpt
      exact (integral_marginalPathMeasure_eq q_data (hp_nonneg t ht) hpt _).symm
    refine ((hv_L2.integral_prod_left.const_mul 2).fun_add
        (hu2_tx_int.integral_prod_left.const_mul 2)).mono' hfm_t_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_hp_meas, hae_hp_int, hae_hu_meas,
      hae_hu_L2, hae_hv_meas, hae_hv_L2] with t ht hpm hpi hum hu2 hvm hv2
    have hdec := (cfmTimeLoss_eq_fmTimeLoss_add_posteriorVar q_data hpm (hp_nonneg t ht) hpi hum
      hu2 hvm hv2).1
    have hvar_nn : 0 ≤ ∫ x,
        vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
          ∂(marginalPathMeasure q_data p_cond t) :=
      integral_nonneg fun x ↦ vectorVariance_nonneg _ _
    have hfm_nn : 0 ≤ ∫ x, ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
        ∂(marginalPathMeasure q_data p_cond t) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hfm_nn]
    have hle_cfm : ∫ x, ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
        ∂(marginalPathMeasure q_data p_cond t) ≤
        ∫ x₁, (∫ x, ‖v t x - u_cond t x₁ x‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data := by linarith
    have hw_prod := integrable_mul_sq_of_marginal_L2 q_data hpm (hp_nonneg t ht) hpi hvm hv2
    have hdiff_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond t z.1 z.2 * ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2) (q_data.prod volume) := by
      refine ((hw_prod.const_mul 2).fun_add (hu2.const_mul 2)).mono'
        (hpm.mul (((hvm.comp_snd.sub hum).norm).pow 2)) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_nonneg t ht z.1 z.2) (sq_nonneg _))]
      have hsq : ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2 ≤
          2 * ‖v t z.2‖ ^ 2 + 2 * ‖u_cond t z.1 z.2‖ ^ 2 := by
        have h1 := norm_sub_le (v t z.2) (u_cond t z.1 z.2)
        nlinarith [norm_nonneg (v t z.2), norm_nonneg (u_cond t z.1 z.2),
          norm_nonneg (v t z.2 - u_cond t z.1 z.2),
          sq_nonneg (‖v t z.2‖ - ‖u_cond t z.1 z.2‖)]
      change p_cond t z.1 z.2 * ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2 ≤
        2 * (p_cond t z.1 z.2 * ‖v t z.2‖ ^ 2) +
          2 * (p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2)
      nlinarith [hp_nonneg t ht z.1 z.2]
    have hp_meas_x : ∀ᵐ x₁ ∂q_data, AEMeasurable (p_cond t x₁) volume :=
      ((integrable_prod_iff hpm).mp hpi).1.mono fun _ h ↦ h.aestronglyMeasurable.aemeasurable
    have hcfm_eq : ∫ x₁, (∫ x, ‖v t x - u_cond t x₁ x‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data =
        ∫ z, p_cond t z.1 z.2 * ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2 ∂(q_data.prod volume) := by
      rw [integral_prod (fun z ↦ p_cond t z.1 z.2 * ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2) hdiff_int]
      refine integral_congr_ae (hp_meas_x.mono fun x₁ hx₁ ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.integral_withDensity_ofReal hx₁ (ae_of_all _ (hp_nonneg t ht x₁))]
      simp only [smul_eq_mul]
    have hbound : ∫ z, p_cond t z.1 z.2 * ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2 ∂(q_data.prod volume) ≤
        2 * ∫ z, p_cond t z.1 z.2 * ‖v t z.2‖ ^ 2 ∂(q_data.prod volume) +
          2 * ∫ z, p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2 ∂(q_data.prod volume) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hw_prod.const_mul 2) (hu2.const_mul 2)]
      refine integral_mono hdiff_int ((hw_prod.const_mul 2).add (hu2.const_mul 2)) fun z ↦ ?_
      have hsq : ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2 ≤
          2 * ‖v t z.2‖ ^ 2 + 2 * ‖u_cond t z.1 z.2‖ ^ 2 := by
        have h1 := norm_sub_le (v t z.2) (u_cond t z.1 z.2)
        nlinarith [norm_nonneg (v t z.2), norm_nonneg (u_cond t z.1 z.2),
          norm_nonneg (v t z.2 - u_cond t z.1 z.2),
          sq_nonneg (‖v t z.2‖ - ‖u_cond t z.1 z.2‖)]
      change p_cond t z.1 z.2 * ‖v t z.2 - u_cond t z.1 z.2‖ ^ 2 ≤
        2 * (p_cond t z.1 z.2 * ‖v t z.2‖ ^ 2) +
          2 * (p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2)
      nlinarith [hp_nonneg t ht z.1 z.2]
    have hw_eq : ∫ z, p_cond t z.1 z.2 * ‖v t z.2‖ ^ 2 ∂(q_data.prod volume) =
        ∫ x, marginalDensity q_data p_cond t x * ‖v t x‖ ^ 2 := by
      rw [integral_prod_symm (fun z ↦ p_cond t z.1 z.2 * ‖v t z.2‖ ^ 2) hw_prod]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_mul_const, marginalDensity_apply]
    have hu_eq : ∫ z, p_cond t z.1 z.2 * ‖u_cond t z.1 z.2‖ ^ 2 ∂(q_data.prod volume) =
        ∫ x, (∫ x₁, p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2 ∂q_data) :=
      integral_prod_symm _ hu2
    linarith
  constructor
  · intro h0
    have hae_t : ∀ᵐ t ∂μI, ∫ x,
        ‖v t x - marginalVectorField q_data p_cond u_cond t x‖ ^ 2
          ∂(marginalPathMeasure q_data p_cond t) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hfm_t_int).mp h0
    filter_upwards [hae_t, hfm_slice_int] with t ht hint_t
    have hae_x := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_t).mp ht
    exact hae_x.mono fun x hx ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  · intro hae
    refine integral_eq_zero_of_ae (hae.mono fun t ht ↦ ?_)
    exact integral_eq_zero_of_ae (ht.mono fun x hx ↦ by simp [hx])

/-- The marginal vector field `marginalVectorField q_data p_cond u_cond` attains the exact lower
bound `posteriorVecFieldVar` unconditionally under the standing `L²` assumptions. -/
theorem cfmLoss_marginalVectorField_eq_posteriorVecFieldVar {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume))) :
    cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond
        (marginalVectorField q_data p_cond u_cond) =
      posteriorVecFieldVar q_data p_cond u_cond := by
  obtain ⟨hu_marg_meas, hu_marg_L2⟩ :=
    marginalVectorField_aestronglyMeasurable_and_L2 q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
  exact (cfmLoss_eq_posteriorVecFieldVar_iff q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
    hu_marg_meas hu_marg_L2).mpr (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)

/-- For any nonempty parameterized network family `v : Θ → ...` in `L²(P_t)`,
`posteriorVecFieldVar ≤ ⨅ θ, cfmLoss (v θ)`. -/
theorem posteriorVecFieldVar_le_iInf_cfmLoss {ι Θ : Type*} [Fintype ι] [Nonempty Θ]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (v : Θ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hv_meas : ∀ θ : Θ, AEStronglyMeasurable (Function.uncurry (v θ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : ∀ θ : Θ, Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v θ z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    posteriorVecFieldVar q_data p_cond u_cond ≤
      ⨅ θ : Θ, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) := by
  refine le_ciInf fun θ ↦ posteriorVecFieldVar_le_cfmLoss q_data hp_meas hp_nonneg hp_prob
    hu_meas hu_L2 (hv_meas θ) (hv_L2 θ)

/-- Exact infimum characterization for a parameterized family `v : Θ → ...`:
`⨅ θ, cfmLoss (v θ) = posteriorVecFieldVar` if and only if `⨅ θ, fmLoss (v θ) = 0`. -/
theorem iInf_cfmLoss_eq_posteriorVecFieldVar_iff {ι Θ : Type*} [Fintype ι] [Nonempty Θ]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (v : Θ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hv_meas : ∀ θ : Θ, AEStronglyMeasurable (Function.uncurry (v θ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : ∀ θ : Θ, Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data p_cond z.1 z.2 * ‖v θ z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    (⨅ θ : Θ, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ)) =
      posteriorVecFieldVar q_data p_cond u_cond ↔
      (⨅ θ : Θ, fmLoss (marginalPathMeasure q_data p_cond)
        (marginalVectorField q_data p_cond u_cond) (v θ)) = 0 := by
  set f : Θ → ℝ := fun θ ↦
    fmLoss (marginalPathMeasure q_data p_cond) (marginalVectorField q_data p_cond u_cond) (v θ)
  set c : ℝ := posteriorVecFieldVar q_data p_cond u_cond
  have hdecomp : ∀ θ : Θ,
      cfmLoss q_data
          (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) =
        f θ + c := fun θ ↦
    cfmLoss_eq_fmLoss_add_posteriorVecFieldVar q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
      (hv_meas θ) (hv_L2 θ)
  have hf_nn : ∀ θ : Θ, 0 ≤ f θ := fun θ ↦ by
    dsimp only [f]
    rw [fmLoss_apply]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf_nn θ⟩
  have hbdd_add : BddBelow (range fun θ ↦ f θ + c) :=
    ⟨0 + c, by rintro _ ⟨θ, rfl⟩; exact add_le_add_left (hf_nn θ) c⟩
  have hinf_add : (⨅ θ : Θ, f θ + c) = (⨅ θ : Θ, f θ) + c :=
    le_antisymm
      (sub_le_iff_le_add.mp (le_ciInf fun θ ↦ sub_le_iff_le_add.mpr (ciInf_le hbdd_add θ)))
      (le_ciInf fun θ ↦ add_le_add_left (ciInf_le hbdd θ) c)
  simp_rw [hdecomp]
  rw [hinf_add, add_eq_right]

end CFMDecomposition

end Papers.arxiv_2609_34613

end
end
