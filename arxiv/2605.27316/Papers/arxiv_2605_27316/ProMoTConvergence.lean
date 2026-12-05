module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.BatchKernel
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Papers.arxiv_2605_27316.InvarianceExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Iteration Complexity of ProMoT

This module formalizes `scaleSumSq_pos`, the generic one-step smoothness stochastic ascent
telescoping inequality (`onestep_stochastic_ascent_traj`, `onestep_stochastic_ascent`), the
specialized ProMoT bound (`thm:onestep-promot`), polynomial step-size harmonic estimates, the
shared complexity reduction `polyStep_rate_of_traj_bound`, the anisotropic and isotropic ProMoT
iteration complexity rates (`cor:dimwise-rate`, `cor:pgs-epgs-conv`), and the scale-sum separation
remark (`sum_inv_sq_lt_scaleSumSq_example`) for `arXiv:2605.27316v1`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».scaleSumSq_pos`: positivity of `scaleSumSq d σ` for `1 ≤ d` and
  `0 < σ i`.
- `Papers.«arxiv-2605.27316».onestep_stochastic_ascent_traj`,
  `Papers.«arxiv-2605.27316».onestep_stochastic_ascent`,
  `Papers.«arxiv-2605.27316».thm_onestep_promot`: one-step smoothness ascent inequalities and
  ProMoT telescoping bound (`\label{thm:onestep-promot}`).
- `Papers.«arxiv-2605.27316».polyStepConst`, `Papers.«arxiv-2605.27316».sum_inv_rpow_sq_le`,
  `Papers.«arxiv-2605.27316».sum_inv_rpow_ge`,
  `Papers.«arxiv-2605.27316».exists_lt_of_polyStep_telescope`,
  `Papers.«arxiv-2605.27316».polyStep_rate_of_traj_bound`: polynomial step-size integral bounds
  and complexity inversion helpers.
- `Papers.«arxiv-2605.27316».cor_dimwise_rate`, `Papers.«arxiv-2605.27316».cor_pgs_epgs_conv`,
  `Papers.«arxiv-2605.27316».sum_inv_sq_lt_scaleSumSq_example`: anisotropic and isotropic
  complexity/confinement corollaries (`\label{cor:dimwise-rate}`, `\label{cor:pgs-epgs-conv}`,
  repaired to `∃ t < T`, explicit `(1 / 2) * (1 + 1 / (2 * γ))` factor, and `thm:invariance`
  hypotheses) and scale-sum separation remark.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{thm:onestep-promot}`, `\label{cor:pgs-epgs-conv}`,
  `\label{cor:dimwise-rate}`) and Appendix B.3–B.4 (`\label{app:onestep-promot}`,
  `\label{app:pgs-epgs-conv}`, `\label{app:dimwise-rate}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology Interval

section OneStepAndConvergence

/-- Positivity of `scaleSumSq d σ` when `1 ≤ d` and every `σ i > 0`. -/
lemma scaleSumSq_pos {d : ℕ} (hd : 1 ≤ d) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    0 < scaleSumSq d σ := by
  have i0 : Fin d := ⟨0, hd⟩
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hd) (sq_pos_of_pos (inv_pos.mpr (hσ i0))))
    (by
      have hle := inv_sq_le_scaleSumSq_div σ i0
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rwa [le_div_iff₀ hd_pos, mul_comm] at hle)

/-- Generic one-step stochastic ascent telescoping inequality with a trajectory-averaged
second-moment bound `Q_traj` along `t < T` and uniform integrability bound `Q_unif`. -/
theorem onestep_stochastic_ascent_traj {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) (hσ : ∀ i : Fin d, 0 < σ i)
    {L Q_unif Q_traj : ℝ}
    (hLip : TauCeti.HasLipschitzGrad L (smoothedObj d S f p g θ σ)
      (smoothedGrad d S f p g θ σ))
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2))
    (hest_unbiased : ∀ μ,
      ∫ X, est μ X ∂(batchMeasure d B p μ σ) = smoothedGrad d S f p g θ σ μ)
    (hest_sq : ∀ μ, Integrable (fun X ↦ ‖est μ X‖ ^ 2) (batchMeasure d B p μ σ) ∧
      ∫ X, ‖est μ X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤ Q_unif)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d)))
    (hμ_meas : ∀ t : ℕ, Measurable (μSeq t)) (hX_meas : ∀ t : ℕ, Measurable (XSeq t))
    (η : ℕ → ℝ) (hη : ∀ t : ℕ, 0 ≤ η t)
    (hupd : ∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω + η t • est (μSeq t ω) (XSeq t ω))
    (hcond : ∀ t : ℕ,
      P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) = (P.map (μSeq t)) ⊗ₘ batchKernel d B p σ)
    (T : ℕ)
    (hsq_traj : ∀ t < T,
      ∫ ω, ∫ X, ‖est (μSeq t ω) X‖ ^ 2 ∂(batchMeasure d B p (μSeq t ω) σ) ∂P ≤ Q_traj) :
    ∑ t ∈ Finset.range T, η t * ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P ≤
      g θ (f xStar) - ∫ ω, smoothedObj d S f p g θ σ (μSeq 0 ω) ∂P +
        (L * Q_traj / 2) * ∑ t ∈ Finset.range T, η t ^ 2 := by
  have := isMarkovKernel_batchKernel (B := B) hreg hσ
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  set G := smoothedObj d S f p g θ σ
  set gradG := smoothedGrad d S f p g θ σ
  have hG_bound : ∀ μ, 0 ≤ G μ ∧ G μ ≤ g θ (f xStar) := fun μ ↦
    smoothedObj_bounds hS hf hreg ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
      hb.1 hb.2 hσ μ
  have hG_int : ∀ t : ℕ, Integrable (fun ω ↦ G (μSeq t ω)) P := fun t ↦
    ((integrable_const (g θ (f xStar))).mono'
      (hLip.continuous.measurable.comp (hμ_meas t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_bound (μSeq t ω)).1]
        exact (hG_bound (μSeq t ω)).2))
  have hgrad_bound : ∃ C_grad : ℝ, 0 ≤ C_grad ∧ ∀ μ, ‖gradG μ‖ ≤ C_grad := by
    refine ⟨g θ (f xStar) * Real.sqrt (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2), ?_, fun μ ↦ ?_⟩
    · exact mul_nonneg hb.1 (Real.sqrt_nonneg _)
    · have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
      have hsc_int : Integrable (fun x ↦ ‖scoreVec d p μ σ x‖) (prodKernelMeasure d p μ σ) :=
        ((integrable_const (1 / 2 : ℝ)).add
          ((integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ).const_mul (1 / 2))).mono'
          (measurable_scoreVec hreg μ σ).norm.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]
            nlinarith [sq_nonneg (1 - ‖scoreVec d p μ σ x‖)])
      have hn1 : ‖gradG μ‖ ≤ g θ (f xStar) *
          ∫ x, ‖scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ) := by
        dsimp only [gradG]
        rw [← integral_truncObj_smul_scoreVec_eq hS hreg hσ μ]
        calc ‖∫ x, truncObj S f g θ x • scoreVec d p μ σ x ∂(prodKernelMeasure d p μ σ)‖
            ≤ ∫ x, ‖truncObj S f g θ x • scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x, g θ (f xStar) * ‖scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ) := by
              refine integral_mono
                (integrable_truncObj_smul_scoreVec hS hf hreg
                  ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hb.1 hb.2 hσ μ).norm
                (hsc_int.const_mul _) fun x ↦ ?_
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (truncObj_nonneg (fun y hy ↦ (hb.2 y hy).1) x)]
              exact mul_le_mul_of_nonneg_right
                (truncObj_le hb.1 (fun y hy ↦ (hb.2 y hy).2) x) (norm_nonneg _)
          _ = g θ (f xStar) * ∫ x, ‖scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ) :=
              integral_const_mul _ _
      have hcs : (∫ x, ‖scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ)) ^ 2 ≤
          I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 := by
        set r := ∫ x, ‖scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ)
        have hle : ∫ x, 2 * r * ‖scoreVec d p μ σ x‖ ∂(prodKernelMeasure d p μ σ) ≤
            ∫ x, (r ^ 2 + ‖scoreVec d p μ σ x‖ ^ 2) ∂(prodKernelMeasure d p μ σ) := by
          refine integral_mono (hsc_int.const_mul (2 * r))
            ((integrable_const _).add (integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ))
            fun x ↦ ?_
          nlinarith [sq_nonneg (r - ‖scoreVec d p μ σ x‖)]
        rw [integral_const_mul,
          integral_add (integrable_const _)
            (integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ),
          integral_const, probReal_univ, smul_eq_mul,
          integral_norm_sq_scoreVec_eq hreg μ hσ] at hle
        nlinarith
      exact hn1.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs) hb.1)
  obtain ⟨C_grad, hCg_nn, hCg⟩ := hgrad_bound
  have hstep : ∀ t < T, η t * ∫ ω, ‖gradG (μSeq t ω)‖ ^ 2 ∂P ≤
      ∫ ω, G (μSeq (t + 1) ω) ∂P - ∫ ω, G (μSeq t ω) ∂P + (L * Q_traj / 2) * η t ^ 2 := by
    intro t ht
    have hmap_pair : Measurable (fun ω : Ω ↦ (μSeq t ω, XSeq t ω)) :=
      (hμ_meas t).prodMk (hX_meas t)
    have : IsProbabilityMeasure (P.map (μSeq t)) :=
      (Measure.isProbabilityMeasure_map_iff (hμ_meas t).aemeasurable).mpr inferInstance
    have hest_sq_cp : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
        (Fin B → EuclideanSpace ℝ (Fin d)) ↦ ‖est q.1 q.2‖ ^ 2)
        ((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by
      rw [Measure.integrable_compProd_iff (hest_meas.norm.pow_const 2).aestronglyMeasurable]
      refine ⟨ae_of_all _ fun μ ↦ ?_, ?_⟩
      · rw [batchKernel_apply_eq hreg μ hσ]; exact (hest_sq μ).1
      · have hmeas_int : AEStronglyMeasurable (fun μ ↦ ∫ X, ‖‖est μ X‖ ^ 2‖
            ∂(batchKernel d B p σ μ)) (P.map (μSeq t)) :=
          ((hest_meas.norm.pow_const 2).norm.stronglyMeasurable.integral_kernel_prod_right
            (κ := batchKernel d B p σ)).aestronglyMeasurable
        refine (integrable_const Q_unif).mono' hmeas_int (ae_of_all _ fun μ ↦ ?_)
        have hpos_int : 0 ≤ ∫ X, ‖‖est μ X‖ ^ 2‖ ∂(batchKernel d B p σ μ) :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hpos_int, batchKernel_apply_eq hreg μ hσ]
        calc ∫ X, ‖‖est μ X‖ ^ 2‖ ∂(batchMeasure d B p μ σ)
            = ∫ X, ‖est μ X‖ ^ 2 ∂(batchMeasure d B p μ σ) :=
              integral_congr_ae (ae_of_all _ fun X ↦ by
                dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
          _ ≤ Q_unif := (hest_sq μ).2
    have hest_sq_P : Integrable (fun ω ↦ ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2) P := by
      have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
          (Fin B → EuclideanSpace ℝ (Fin d)) ↦ ‖est q.1 q.2‖ ^ 2)
          (P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) := by rwa [hcond t]
      exact (integrable_map_measure h1.aestronglyMeasurable hmap_pair.aemeasurable).mp h1
    have hinner_cp : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
        (Fin B → EuclideanSpace ℝ (Fin d)) ↦ ⟪gradG q.1, est q.1 q.2⟫)
        ((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by
      have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
          (Fin B → EuclideanSpace ℝ (Fin d)) ↦ ⟪gradG q.1, est q.1 q.2⟫) :=
        continuous_inner.measurable.comp
          ((hLip.continuous_grad.measurable.comp measurable_fst).prodMk hest_meas)
      refine ((integrable_const (C_grad ^ 2 / 2)).add (hest_sq_cp.div_const 2)).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      have hcs : |⟪gradG q.1, est q.1 q.2⟫| ≤ (‖gradG q.1‖ ^ 2 + ‖est q.1 q.2‖ ^ 2) / 2 := by
        calc |⟪gradG q.1, est q.1 q.2⟫|
            ≤ ‖gradG q.1‖ * ‖est q.1 q.2‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖gradG q.1‖ ^ 2 + ‖est q.1 q.2‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖gradG q.1‖ - ‖est q.1 q.2‖)]
      have hCg2 : ‖gradG q.1‖ ^ 2 ≤ C_grad ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (gradG q.1)]) (hCg q.1)
      linarith
    have hinner_P : Integrable (fun ω ↦ ⟪gradG (μSeq t ω), est (μSeq t ω) (XSeq t ω)⟫) P := by
      have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
          (Fin B → EuclideanSpace ℝ (Fin d)) ↦ ⟪gradG q.1, est q.1 q.2⟫)
          (P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) := by rwa [hcond t]
      exact (integrable_map_measure h1.aestronglyMeasurable hmap_pair.aemeasurable).mp h1
    have hinner_eq : ∫ ω, ⟪gradG (μSeq t ω), est (μSeq t ω) (XSeq t ω)⟫ ∂P =
        ∫ ω, ‖gradG (μSeq t ω)‖ ^ 2 ∂P := by
      have hm_inner : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
          (Fin B → EuclideanSpace ℝ (Fin d)) ↦ ⟪gradG q.1, est q.1 q.2⟫) :=
        continuous_inner.measurable.comp
          ((hLip.continuous_grad.measurable.comp measurable_fst).prodMk hest_meas)
      calc ∫ ω, ⟪gradG (μSeq t ω), est (μSeq t ω) (XSeq t ω)⟫ ∂P
          = ∫ q, ⟪gradG q.1, est q.1 q.2⟫ ∂(P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) := by
              rw [integral_map hmap_pair.aemeasurable hm_inner.aestronglyMeasurable]
        _ = ∫ q, ⟪gradG q.1, est q.1 q.2⟫ ∂((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by
              rw [hcond t]
        _ = ∫ μ, ∫ X, ⟪gradG μ, est μ X⟫ ∂(batchKernel d B p σ μ) ∂(P.map (μSeq t)) :=
              Measure.integral_compProd hinner_cp
        _ = ∫ μ, ‖gradG μ‖ ^ 2 ∂(P.map (μSeq t)) := by
              refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
              dsimp only
              rw [batchKernel_apply_eq hreg μ hσ]
              have : IsProbabilityMeasure (batchMeasure d B p μ σ) := by
                rw [← batchKernel_apply_eq hreg μ hσ]; infer_instance
              have hest_int : Integrable (est μ) (batchMeasure d B p μ σ) := by
                have hmeas_b : Measurable (est μ) :=
                  hest_meas.comp (measurable_const.prodMk measurable_id)
                exact ((integrable_const (1 / 2 : ℝ)).add ((hest_sq μ).1.div_const 2)).mono'
                  hmeas_b.aestronglyMeasurable (ae_of_all _ fun X ↦ by
                    rw [Pi.add_apply]
                    nlinarith [sq_nonneg (1 - ‖est μ X‖)])
              rw [show (fun X ↦ ⟪gradG μ, est μ X⟫) = fun X ↦ (innerSL ℝ (gradG μ)) (est μ X) from
                  funext fun X ↦ by rw [innerSL_apply_apply],
                (innerSL ℝ (gradG μ)).integral_comp_comm hest_int, innerSL_apply_apply,
                hest_unbiased μ, real_inner_self_eq_norm_sq]
        _ = ∫ ω, ‖gradG (μSeq t ω)‖ ^ 2 ∂P := by
              rw [integral_map (hμ_meas t).aemeasurable
                (hLip.continuous_grad.measurable.norm.pow_const 2).aestronglyMeasurable]
    have hsq_exp : ∫ ω, ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2 ∂P ≤ Q_traj := by
      calc ∫ ω, ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2 ∂P
          = ∫ q, ‖est q.1 q.2‖ ^ 2 ∂(P.map (fun ω ↦ (μSeq t ω, XSeq t ω))) := by
              rw [integral_map hmap_pair.aemeasurable
                (hest_meas.norm.pow_const 2).aestronglyMeasurable]
        _ = ∫ q, ‖est q.1 q.2‖ ^ 2 ∂((P.map (μSeq t)) ⊗ₘ batchKernel d B p σ) := by rw [hcond t]
        _ = ∫ μ, ∫ X, ‖est μ X‖ ^ 2 ∂(batchKernel d B p σ μ) ∂(P.map (μSeq t)) :=
              Measure.integral_compProd hest_sq_cp
        _ = ∫ ω, ∫ X, ‖est (μSeq t ω) X‖ ^ 2 ∂(batchMeasure d B p (μSeq t ω) σ) ∂P := by
              rw [integral_map (hμ_meas t).aemeasurable
                ((hest_meas.norm.pow_const 2).stronglyMeasurable.integral_kernel_prod_right
                  (κ := batchKernel d B p σ)).aestronglyMeasurable]
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only
              rw [batchKernel_apply_eq hreg (μSeq t ω) hσ]
        _ ≤ Q_traj := hsq_traj t ht
    have hpt : ∀ ω, G (μSeq t ω) + η t * ⟪gradG (μSeq t ω), est (μSeq t ω) (XSeq t ω)⟫ -
        (L / 2) * η t ^ 2 * ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2 ≤ G (μSeq (t + 1) ω) := fun ω ↦ by
      have hdesc := hLip.neg.apply_le_add_inner_add_div_norm_sq (μSeq t ω) (μSeq (t + 1) ω)
      simp only [Pi.neg_apply, inner_neg_left, hupd t ω, add_sub_cancel_left, inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη t), mul_pow, mul_neg, ← mul_assoc] at hdesc
      rw [hupd t ω]
      linarith
    have hint_rhs : ∫ ω, (G (μSeq t ω) + η t * ⟪gradG (μSeq t ω), est (μSeq t ω) (XSeq t ω)⟫ -
        (L / 2) * η t ^ 2 * ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2) ∂P ≤
        ∫ ω, G (μSeq (t + 1) ω) ∂P :=
      integral_mono
        (((hG_int t).add (hinner_P.const_mul _)).sub (hest_sq_P.const_mul _))
        (hG_int (t + 1)) hpt
    have hlhs_eq : ∫ ω, (G (μSeq t ω) + η t * ⟪gradG (μSeq t ω), est (μSeq t ω) (XSeq t ω)⟫ -
        (L / 2) * η t ^ 2 * ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2) ∂P =
        ∫ ω, G (μSeq t ω) ∂P + η t * ∫ ω, ‖gradG (μSeq t ω)‖ ^ 2 ∂P -
          (L / 2) * η t ^ 2 * ∫ ω, ‖est (μSeq t ω) (XSeq t ω)‖ ^ 2 ∂P := by
      have hsub_eq := integral_sub ((hG_int t).add (hinner_P.const_mul (η t)))
        (hest_sq_P.const_mul ((L / 2) * η t ^ 2))
      have hadd_eq := integral_add (hG_int t) (hinner_P.const_mul (η t))
      simp only [Pi.add_apply, integral_const_mul] at hsub_eq hadd_eq
      rw [hsub_eq, hadd_eq, hinner_eq]
    rw [hlhs_eq] at hint_rhs
    have hL2 : 0 ≤ (L / 2) * η t ^ 2 :=
      mul_nonneg (div_nonneg hLip.nonneg zero_le_two) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hsq_exp hL2]
  have hsum := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun t ↦ ∫ ω, G (μSeq t ω) ∂P) T,
    ← Finset.mul_sum] at hsum
  have hGT : ∫ ω, G (μSeq T ω) ∂P ≤ g θ (f xStar) := by
    calc ∫ ω, G (μSeq T ω) ∂P
        ≤ ∫ _ω, g θ (f xStar) ∂P := integral_mono (hG_int T) (integrable_const _)
            fun ω ↦ (hG_bound (μSeq T ω)).2
      _ = g θ (f xStar) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- Generic one-step stochastic ascent telescoping inequality for any measurable gradient estimator
`est` that is unbiased and satisfies a uniform second-moment bound `Q` under `batchMeasure`. -/
theorem onestep_stochastic_ascent {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) (hσ : ∀ i : Fin d, 0 < σ i)
    {L Q : ℝ}
    (hLip : TauCeti.HasLipschitzGrad L (smoothedObj d S f p g θ σ)
      (smoothedGrad d S f p g θ σ))
    (est : EuclideanSpace ℝ (Fin d) → (Fin B → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hest_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ est q.1 q.2))
    (hest_unbiased : ∀ μ,
      ∫ X, est μ X ∂(batchMeasure d B p μ σ) = smoothedGrad d S f p g θ σ μ)
    (hest_sq : ∀ μ, Integrable (fun X ↦ ‖est μ X‖ ^ 2) (batchMeasure d B p μ σ) ∧
      ∫ X, ‖est μ X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤ Q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d)))
    (hμ_meas : ∀ t : ℕ, Measurable (μSeq t)) (hX_meas : ∀ t : ℕ, Measurable (XSeq t))
    (η : ℕ → ℝ) (hη : ∀ t : ℕ, 0 ≤ η t)
    (hupd : ∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω + η t • est (μSeq t ω) (XSeq t ω))
    (hcond : ∀ t : ℕ,
      P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) = (P.map (μSeq t)) ⊗ₘ batchKernel d B p σ)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, η t * ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P ≤
      g θ (f xStar) - ∫ ω, smoothedObj d S f p g θ σ (μSeq 0 ω) ∂P +
        (L * Q / 2) * ∑ t ∈ Finset.range T, η t ^ 2 := by
  refine onestep_stochastic_ascent_traj hS hf hmax hreg hg_mono hg_nn hθ hσ hLip est
    hest_meas hest_unbiased hest_sq P μSeq XSeq hμ_meas hX_meas η hη hupd hcond T fun t _ ↦ ?_
  have := isMarkovKernel_batchKernel (B := B) hreg hσ
  have hm0 : Measurable (fun μ ↦ ∫ X, ‖est μ X‖ ^ 2 ∂(batchKernel d B p σ μ)) :=
    (hest_meas.norm.pow_const 2).stronglyMeasurable.integral_kernel_prod_right.measurable
  have hmeas : Measurable (fun ω ↦
      ∫ X, ‖est (μSeq t ω) X‖ ^ 2 ∂(batchMeasure d B p (μSeq t ω) σ)) := by
    have heq : (fun ω ↦ ∫ X, ‖est (μSeq t ω) X‖ ^ 2 ∂(batchMeasure d B p (μSeq t ω) σ)) =
        (fun μ ↦ ∫ X, ‖est μ X‖ ^ 2 ∂(batchKernel d B p σ μ)) ∘ μSeq t :=
      funext fun ω ↦ by simp only [Function.comp_apply, batchKernel_apply_eq hreg (μSeq t ω) hσ]
    rw [heq]; exact hm0.comp (hμ_meas t)
  have hint : Integrable (fun ω ↦
      ∫ X, ‖est (μSeq t ω) X‖ ^ 2 ∂(batchMeasure d B p (μSeq t ω) σ)) P := by
    refine (integrable_const Q).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hest_sq (μSeq t ω)).2
  calc ∫ ω, ∫ X, ‖est (μSeq t ω) X‖ ^ 2 ∂(batchMeasure d B p (μSeq t ω) σ) ∂P
      ≤ ∫ _ω, Q ∂P := integral_mono hint (integrable_const Q) fun ω ↦ (hest_sq (μSeq t ω)).2
    _ = Q := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- One-step ProMoT telescoping inequality (`\label{thm:onestep-promot}`). -/
theorem thm_onestep_promot {d B : ℕ} (hB : 1 ≤ B) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ σ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hθ : 0 < θ) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d)))
    (hμ_meas : ∀ t : ℕ, Measurable (μSeq t)) (hX_meas : ∀ t : ℕ, Measurable (XSeq t))
    (η : ℕ → ℝ) (hη : ∀ t : ℕ, 0 ≤ η t)
    (hupd : ∀ t : ℕ, ∀ ω : Ω,
      μSeq (t + 1) ω = μSeq t ω +
        η t • mcScoreEstimator d B S f p g θ (fun _ ↦ σ) (μSeq t ω) (XSeq t ω))
    (hcond : ∀ t : ℕ,
      P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
        (P.map (μSeq t)) ⊗ₘ batchKernel d B p (fun _ ↦ σ))
    {T : ℕ} (_hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, η t * ∫ ω, ‖isoSmoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P ≤
      g θ (f xStar) - ∫ ω, isoSmoothedObj d S f p g θ σ (μSeq 0 ω) ∂P +
        ((g θ (f xStar) * (d : ℝ) * max K I / σ ^ 2) *
          ((d : ℝ) * I / (2 * σ ^ 2) * (g θ (f xStar)) ^ 2)) *
          ∑ t ∈ Finset.range T, η t ^ 2 := by
  have hLip : TauCeti.HasLipschitzGrad (g θ (f xStar) * (d : ℝ) * max K I / σ ^ 2)
      (smoothedObj d S f p g θ (fun _ ↦ σ)) (smoothedGrad d S f p g θ (fun _ ↦ σ)) := by
    have h0 := lem_lip_grad_GNs hS hf hmax hreg hg_mono hg_nn hθ hσ
    rwa [show isoSmoothedObj d S f p g θ σ = smoothedObj d S f p g θ (fun _ ↦ σ) from
        funext fun μ ↦ isoSmoothedObj_def ..,
      show isoSmoothedGrad d S f p g θ σ = smoothedGrad d S f p g θ (fun _ ↦ σ) from
        funext fun μ ↦ isoSmoothedGrad_def ..] at h0
  have hm := measurable_mcScoreEstimator (d := d) (B := B) (σ := fun _ ↦ σ) hS hf hreg
    ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  have hunb := fun μ ↦ integral_mcScoreEstimator (d := d) hB (σ := fun _ ↦ σ) hS hf hreg
    ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
    ((isNonnegTransform_iff.mp hg_nn) θ hθ (f xStar))
    (g_bounds_of_globalMax hmax hg_mono hg_nn hθ).2 (fun _ ↦ hσ) μ
  have hsq := fun μ ↦ lem_mc_second_moment hB hS hf hmax hreg hg_mono hg_nn hθ hσ μ
  have hasc := onestep_stochastic_ascent hS hf hmax hreg hg_mono hg_nn hθ (fun _ ↦ hσ)
    hLip (mcScoreEstimator d B S f p g θ (fun _ ↦ σ)) hm hunb hsq P μSeq XSeq
    hμ_meas hX_meas η hη hupd hcond T
  rw [show isoSmoothedObj d S f p g θ σ = smoothedObj d S f p g θ (fun _ ↦ σ) from
      funext fun μ ↦ isoSmoothedObj_def ..,
    show isoSmoothedGrad d S f p g θ σ = smoothedGrad d S f p g θ (fun _ ↦ σ) from
      funext fun μ ↦ isoSmoothedGrad_def ..]
  refine hasc.trans_eq ?_
  congr 2
  ring

/-- Polynomial step-size constant `C_γ = (1/2 - γ) / (2 ^ (1/2 - γ) - 1)`. -/
noncomputable def polyStepConst (γ : ℝ) : ℝ :=
  (1 / 2 - γ) / (2 ^ (1 / 2 - γ) - 1)

lemma polyStepConst_def (γ : ℝ) :
    polyStepConst γ = (1 / 2 - γ) / (2 ^ (1 / 2 - γ) - 1) := by rfl

/-- Positivity of `polyStepConst γ` for `γ < 1/2`. -/
lemma polyStepConst_pos {γ : ℝ} (hγ1 : γ < 1 / 2) : 0 < polyStepConst γ := by
  rw [polyStepConst_def]
  have hα : 0 < 1 / 2 - γ := by linarith
  exact div_pos hα (sub_pos.mpr (Real.one_lt_rpow one_lt_two hα))

/-- Upper bound `∑_{t=0}^{T-1} ((t + 1) ^ (-(1/2 + γ)))^2 ≤ 1 + 1 / (2 γ)`. -/
lemma sum_inv_rpow_sq_le {γ : ℝ} (hγ0 : 0 < γ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t + 1 : ℝ) ^ (-(1 / 2 + γ))) ^ 2 ≤ 1 + 1 / (2 * γ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
  have hr_eq : ∀ t : ℕ, ((t + 1 : ℝ) ^ (-(1 / 2 + γ))) ^ 2 =
      (t + 1 : ℝ) ^ (-(1 + 2 * γ)) := fun t ↦ by
    rw [← Real.rpow_natCast ((t + 1 : ℝ) ^ (-(1 / 2 + γ))) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  simp_rw [hr_eq]
  have hsplit : ∑ t ∈ Finset.range T, (t + 1 : ℝ) ^ (-(1 + 2 * γ)) =
      (1 : ℝ) + ∑ t ∈ Finset.Ico 1 T, (t + 1 : ℝ) ^ (-(1 + 2 * γ)) := by
    rw [← Finset.sum_range_add_sum_Ico (fun t ↦ (t + 1 : ℝ) ^ (-(1 + 2 * γ))) hT,
      Finset.range_one, Finset.sum_singleton]; simp
  have hterm : ∀ t ∈ Finset.Ico 1 T,
      (t + 1 : ℝ) ^ (-(1 + 2 * γ)) ≤
        ∫ x in (t : ℝ)..(t + 1 : ℝ), x ^ (-(1 + 2 * γ)) := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (Finset.mem_Ico.mp ht).1
    have hint_t : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 + 2 * γ))) volume (t : ℝ) (t + 1) :=
      (ContinuousOn.rpow_const (continuous_id.continuousOn) fun x hx ↦ Or.inl (by
        rw [Set.uIcc_of_le (by linarith : (t : ℝ) ≤ t + 1)] at hx
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (ht1.trans hx.1)))).intervalIntegrable
    calc (t + 1 : ℝ) ^ (-(1 + 2 * γ))
        = ∫ _x in (t : ℝ)..(t + 1 : ℝ), (t + 1 : ℝ) ^ (-(1 + 2 * γ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in (t : ℝ)..(t + 1 : ℝ), x ^ (-(1 + 2 * γ)) := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_t
              fun x hx ↦ Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
  have hsum_int : ∑ t ∈ Finset.Ico 1 T, (t + 1 : ℝ) ^ (-(1 + 2 * γ)) ≤
      ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-(1 + 2 * γ)) := by
    calc ∑ t ∈ Finset.Ico 1 T, (t + 1 : ℝ) ^ (-(1 + 2 * γ))
        ≤ ∑ t ∈ Finset.Ico 1 T, ∫ x in (t : ℝ)..(t + 1 : ℝ), x ^ (-(1 + 2 * γ)) :=
          Finset.sum_le_sum hterm
      _ = ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-(1 + 2 * γ)) := by
          have := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
            (m := 1) (n := T) hT (f := fun x : ℝ ↦ x ^ (-(1 + 2 * γ)))
            (a := fun k : ℕ ↦ (k : ℝ)) fun k hk ↦ by
              have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk.1
              have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact (ContinuousOn.rpow_const continuous_id.continuousOn fun x hx ↦ Or.inl (by
                rw [Set.uIcc_of_le hk_le] at hx
                exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hk1.trans hx.1)))).intervalIntegrable
          simpa only [Nat.cast_one, Nat.cast_add] using this
  have h0_not_mem : (0 : ℝ) ∉ [[(1 : ℝ), (T : ℝ)]] := by
    rw [Set.uIcc_of_le (Nat.one_le_cast.mpr hT)]; rintro ⟨h1, _⟩; linarith
  have hval : ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-(1 + 2 * γ)) =
      (1 - (T : ℝ) ^ (-2 * γ)) / (2 * γ) := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩), Real.one_rpow]
    have hpow : -(1 + 2 * γ) + 1 = -2 * γ := by ring
    rw [hpow]
    field_simp [(by linarith : 2 * γ ≠ 0)]
    ring
  have hbound : (1 - (T : ℝ) ^ (-2 * γ)) / (2 * γ) ≤ 1 / (2 * γ) :=
    div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg T) (-2 * γ)])
      (by linarith)
  linarith

/-- Lower bound `∑_{t=0}^{T-1} (t + 1) ^ (-(1/2 + γ)) ≥ (polyStepConst γ)⁻¹ * T ^ (1/2 - γ)`. -/
lemma sum_inv_rpow_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) {T : ℕ} (hT : 1 ≤ T) :
    (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ) ≤
      ∑ t ∈ Finset.range T, (t + 1 : ℝ) ^ (-(1 / 2 + γ)) := by
  set α : ℝ := 1 / 2 - γ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hterm : ∀ t : ℕ,
      ∫ x in ((t + 1 : ℕ) : ℝ)..((t + 2 : ℕ) : ℝ), x ^ (-(1 / 2 + γ)) ≤
        (t + 1 : ℝ) ^ (-(1 / 2 + γ)) := fun t ↦ by
    have ht1 : (1 : ℝ) ≤ (t + 1 : ℕ) := by push_cast; linarith
    have hle : ((t + 1 : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 + γ))) volume
        ((t + 1 : ℕ) : ℝ) ((t + 2 : ℕ) : ℝ) :=
      (ContinuousOn.rpow_const continuous_id.continuousOn fun x hx ↦ Or.inl (by
        rw [Set.uIcc_of_le hle] at hx
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (ht1.trans hx.1)))).intervalIntegrable
    calc ∫ x in ((t + 1 : ℕ) : ℝ)..((t + 2 : ℕ) : ℝ), x ^ (-(1 / 2 + γ))
        ≤ ∫ _x in ((t + 1 : ℕ) : ℝ)..((t + 2 : ℕ) : ℝ), ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 + γ)) :=
          intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun x hx ↦
            Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by linarith)
      _ = (t + 1 : ℝ) ^ (-(1 / 2 + γ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hsum_ge : ∫ x in (1 : ℝ)..(T + 1 : ℝ), x ^ (-(1 / 2 + γ)) ≤
      ∑ t ∈ Finset.range T, (t + 1 : ℝ) ^ (-(1 / 2 + γ)) := by
    have htele := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x : ℝ ↦ x ^ (-(1 / 2 + γ))) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ))
      (n := T) fun k _ ↦ by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact (ContinuousOn.rpow_const continuous_id.continuousOn fun x hx ↦ Or.inl (by
          rw [Set.uIcc_of_le hk_le] at hx
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hk1.trans hx.1)))).intervalIntegrable
    simp only [zero_add, Nat.cast_one, Nat.cast_add] at htele
    rw [← htele]
    exact Finset.sum_le_sum fun t _ ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
        using hterm t
  have hval : ∫ x in (1 : ℝ)..(T + 1 : ℝ), x ^ (-(1 / 2 + γ)) =
      ((T + 1 : ℝ) ^ α - 1) / α := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    have hpow : -(1 / 2 + γ) + 1 = α := by dsimp [α]; ring
    rw [hpow]
  have hanti : AntitoneOn (fun u : ℝ ↦ (1 + u) ^ α - u ^ α) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuousOn_id.const_add 1).rpow_const (fun u _ ↦ Or.inr hα0.le)).sub
        (continuousOn_id.rpow_const (fun u _ ↦ Or.inr hα0.le))
    · intro u hu
      rw [interior_Icc] at hu
      exact (((((hasDerivAt_id' u).const_add 1).rpow_const
        (Or.inl (by linarith [hu.1]))).fun_sub
        ((hasDerivAt_id' u).rpow_const (Or.inl hu.1.ne')))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ α - t ^ α)
          (α * (1 + u) ^ (α - 1) - α * u ^ (α - 1)) u := by
        simpa using ((((hasDerivAt_id' u).const_add 1).rpow_const
          (Or.inl (by linarith [hu.1]))).fun_sub
          ((hasDerivAt_id' u).rpow_const (Or.inl hu.1.ne')))
      rw [hd.deriv]
      have hα1 : α - 1 ≤ 0 := by dsimp [α]; linarith
      have hcmp : (1 + u) ^ (α - 1) ≤ u ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hu.1 (by linarith) hα1
      nlinarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hu_mem : (T : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hTpos.le, inv_le_one_of_one_le₀ hTge1⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hineq := hanti hu_mem h1_mem (inv_le_one_of_one_le₀ hTge1)
  have hid1 : (T : ℝ) ^ α * ((1 + (T : ℝ)⁻¹) ^ α - ((T : ℝ)⁻¹) ^ α) = (T + 1 : ℝ) ^ α - 1 := by
    rw [mul_sub, ← Real.mul_rpow hTpos.le (by positivity),
      ← Real.mul_rpow hTpos.le (inv_nonneg.mpr hTpos.le), mul_add, mul_one,
      mul_inv_cancel₀ hTpos.ne', Real.one_rpow, add_comm (T : ℝ) 1]
  have hineq' : (2 ^ α - 1) * (T : ℝ) ^ α ≤ (T + 1 : ℝ) ^ α - 1 := by
    rw [← hid1]
    have hmul := mul_le_mul_of_nonneg_left hineq (Real.rpow_nonneg hTpos.le α)
    norm_num at hmul
    linarith
  have hCinv : (polyStepConst γ)⁻¹ * (T : ℝ) ^ α ≤ ((T + 1 : ℝ) ^ α - 1) / α := by
    rw [polyStepConst_def, inv_div]
    calc ((2 ^ α - 1) / α) * (T : ℝ) ^ α
        = ((2 ^ α - 1) * (T : ℝ) ^ α) / α := by ring
      _ ≤ ((T + 1 : ℝ) ^ α - 1) / α := div_le_div_of_nonneg_right hineq' hα0.le
  exact (hCinv.trans_eq hval.symm).trans hsum_ge

/-- Helper turning a generic telescoping inequality with polynomial steps into a `∃ t < T` rate. -/
lemma exists_lt_of_polyStep_telescope {T : ℕ} (hT : 1 ≤ T) {γ scale numer ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hscale : 0 < scale) (hnumer : 0 ≤ numer) (hε : 0 < ε)
    {a : ℕ → ℝ} (ha : ∀ t : ℕ, 0 ≤ a t)
    (htele : ∑ t ∈ Finset.range T, (scale⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) * a t ≤ numer)
    (hT_bound : (polyStepConst γ * scale * numer / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ)) :
    ∃ t < T, a t < ε := by
  have hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image (Finset.range T) a hne
  refine ⟨t₀, Finset.mem_range.mp ht₀_mem, ?_⟩
  have hmin_le : a t₀ * ∑ t ∈ Finset.range T, scale⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ)) ≤ numer := by
    calc a t₀ * ∑ t ∈ Finset.range T, scale⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ))
        = ∑ t ∈ Finset.range T, (scale⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) * a t₀ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ ∑ t ∈ Finset.range T, (scale⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) * a t := by
            refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (ht₀_min t ht) ?_
            exact mul_nonneg (inv_nonneg.mpr hscale.le) (Real.rpow_nonneg (by positivity) _)
      _ ≤ numer := htele
  have hlow : scale⁻¹ * (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ) ≤
      ∑ t ∈ Finset.range T, scale⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ)) := by
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_inv_rpow_ge hγ0 hγ1 hT) (inv_nonneg.mpr hscale.le)
  have hlow_pos : 0 < scale⁻¹ * (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ) :=
    mul_pos (mul_pos (inv_pos.mpr hscale) (inv_pos.mpr (polyStepConst_pos hγ1)))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT) _)
  have ha_le : a t₀ ≤ numer / (scale⁻¹ * (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ)) :=
    (le_div_iff₀ hlow_pos).mpr ((mul_le_mul_of_nonneg_left hlow (ha t₀)).trans hmin_le)
  have hdiv_lt : numer / (scale⁻¹ * (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ)) < ε := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg
      (polyStepConst_pos hγ1).le hscale.le) hnumer) hε.le) _) hT_bound (by linarith : 0 < 1 / 2 - γ)
    rw [← Real.rpow_mul (div_nonneg (mul_nonneg (mul_nonneg (polyStepConst_pos hγ1).le
        hscale.le) hnumer) hε.le),
      show (2 / (1 - 2 * γ)) * (1 / 2 - γ) = 1 by
        field_simp [(by linarith : 1 - 2 * γ ≠ 0)],
      Real.rpow_one] at hpow
    rw [div_lt_iff₀ hlow_pos]
    have hcalc : numer < ε * (scale⁻¹ * (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ)) ↔
        polyStepConst γ * scale * numer / ε < (T : ℝ) ^ (1 / 2 - γ) := by
      rw [div_lt_iff₀ hε]
      constructor <;> intro h
      · have := mul_lt_mul_of_pos_left h (mul_pos (polyStepConst_pos hγ1) hscale)
        have hid : polyStepConst γ * scale *
            (ε * (scale⁻¹ * (polyStepConst γ)⁻¹ * (T : ℝ) ^ (1 / 2 - γ))) =
            ε * (T : ℝ) ^ (1 / 2 - γ) := by
          field_simp [hscale.ne', (polyStepConst_pos hγ1).ne']
        linarith
      · have := mul_lt_mul_of_pos_left h (mul_pos (inv_pos.mpr hscale)
            (inv_pos.mpr (polyStepConst_pos hγ1)))
        have hid : scale⁻¹ * (polyStepConst γ)⁻¹ * (polyStepConst γ * scale * numer) = numer := by
          field_simp [hscale.ne', (polyStepConst_pos hγ1).ne']
        linarith
    exact hcalc.mpr hpow
  exact ha_le.trans_lt hdiv_lt

/-- Converts a polynomial step-size telescoping bound with smoothness `g_* max(K, I) S₂(Σ)` and
trajectory second-moment factor `factor * g_*² I S₂(Σ)` into a `∃ t < T` complexity rate. -/
lemma polyStep_rate_of_traj_bound {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) {γ ε factor : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hε : 0 < ε)
    (hfactor : 0 ≤ factor) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T)
    (hasc : ∑ t ∈ Finset.range T,
        ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹) *
          ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P ≤
      g θ (f xStar) - ∫ ω, smoothedObj d S f p g θ σ (μSeq 0 ω) ∂P +
        ((g θ (f xStar) * max K I * scaleSumSq d σ) *
          (factor * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) / 2) *
          ∑ t ∈ Finset.range T, ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹) ^ 2)
    (hT_bound : (polyStepConst γ * scaleSumSq d σ *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) *
          I * max K I * (g θ (f xStar)) ^ 3 * factor) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ)) :
    ∃ t < T, ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P < ε := by
  let η : ℕ → ℝ := fun t ↦ (t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹
  have hS2_pos := scaleSumSq_pos hd hσ
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hr := isFisherRegularKernel_iff.mp hreg
  have hG0 : 0 ≤ ∫ ω, smoothedObj d S f p g θ σ (μSeq 0 ω) ∂P :=
    integral_nonneg fun ω ↦
      (smoothedObj_bounds hS hf hreg ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
        hb.1 hb.2 hσ (μSeq 0 ω)).1
  have hsum_sq : ∑ t ∈ Finset.range T, η t ^ 2 ≤
      (scaleSumSq d σ)⁻¹ ^ 2 * (1 + 1 / (2 * γ)) := by
    have heq : ∑ t ∈ Finset.range T, η t ^ 2 =
        (scaleSumSq d σ)⁻¹ ^ 2 * ∑ t ∈ Finset.range T, ((t + 1 : ℝ) ^ (-(1 / 2 + γ))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp [η]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sum_inv_rpow_sq_le hγ0 T) (sq_nonneg _)
  have hcoeff_nn : 0 ≤ (g θ (f xStar) * max K I * scaleSumSq d σ) *
      (factor * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb.1
      (le_trans hr.2.2.2.2.1 (le_max_right K I))) hS2_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hfactor (sq_nonneg _)) hr.2.2.2.2.1) hS2_pos.le))
      zero_le_two
  have hprod_eq : ((g θ (f xStar) * max K I * scaleSumSq d σ) *
      (factor * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) / 2) *
      ((scaleSumSq d σ)⁻¹ ^ 2 * (1 + 1 / (2 * γ))) =
      (1 / 2) * (1 + 1 / (2 * γ)) * I * max K I * (g θ (f xStar)) ^ 3 * factor := by
    field_simp [hS2_pos.ne']
  have htele : ∑ t ∈ Finset.range T,
      ((scaleSumSq d σ)⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) *
        ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P ≤
      g θ (f xStar) +
        (1 / 2) * (1 + 1 / (2 * γ)) * I * max K I * (g θ (f xStar)) ^ 3 * factor := by
    have hrew : ∑ t ∈ Finset.range T,
        ((scaleSumSq d σ)⁻¹ * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) *
          ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P =
        ∑ t ∈ Finset.range T, η t * ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P :=
      Finset.sum_congr rfl fun t _ ↦ by dsimp [η]; rw [mul_comm (scaleSumSq d σ)⁻¹]
    rw [hrew]
    calc ∑ t ∈ Finset.range T, η t * ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P
        ≤ g θ (f xStar) - ∫ ω, smoothedObj d S f p g θ σ (μSeq 0 ω) ∂P +
            ((g θ (f xStar) * max K I * scaleSumSq d σ) *
              (factor * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) / 2) *
              ∑ t ∈ Finset.range T, η t ^ 2 := hasc
      _ ≤ g θ (f xStar) + ((g θ (f xStar) * max K I * scaleSumSq d σ) *
              (factor * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) / 2) *
              ((scaleSumSq d σ)⁻¹ ^ 2 * (1 + 1 / (2 * γ))) := by
            linarith [mul_le_mul_of_nonneg_left hsum_sq hcoeff_nn]
      _ = g θ (f xStar) +
            (1 / 2) * (1 + 1 / (2 * γ)) * I * max K I * (g θ (f xStar)) ^ 3 * factor := by
            rw [hprod_eq]
  have hnumer_nn : 0 ≤ g θ (f xStar) +
      (1 / 2) * (1 + 1 / (2 * γ)) * I * max K I * (g θ (f xStar)) ^ 3 * factor :=
    add_nonneg hb.1 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (by linarith [div_pos one_pos (by linarith : 0 < 2 * γ)])) hr.2.2.2.2.1)
      (le_trans hr.2.2.2.2.1 (le_max_right K I))) (pow_nonneg hb.1 3)) hfactor)
  exact exists_lt_of_polyStep_telescope hT hγ0 hγ1 hS2_pos hnumer_nn hε
    (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) htele (by simpa [mul_assoc] using hT_bound)

/-- Dimension-wise anisotropic iteration complexity rate for ProMoT (`\label{cor:dimwise-rate}`,
repaired to `∃ t < T` and explicit `(1 / 2) * (1 + 1 / (2 * γ))` factor on `g_*^3`). -/
theorem cor_dimwise_rate {d B : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d)))
    (hμ_meas : ∀ t : ℕ, Measurable (μSeq t)) (hX_meas : ∀ t : ℕ, Measurable (XSeq t))
    (hupd : ∀ t : ℕ, ∀ ω : Ω,
      μSeq (t + 1) ω = μSeq t ω +
        ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹) •
          mcScoreEstimator d B S f p g θ σ (μSeq t ω) (XSeq t ω))
    (hcond : ∀ t : ℕ,
      P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) = (P.map (μSeq t)) ⊗ₘ batchKernel d B p σ)
    {T : ℕ} (hT : 1 ≤ T)
    (hT_bound : (polyStepConst γ * scaleSumSq d σ *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) *
          I * max K I * (g θ (f xStar)) ^ 3) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ)) :
    ∃ t < T, ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P < ε := by
  let η : ℕ → ℝ := fun t ↦ (t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹
  have hη : ∀ t : ℕ, 0 ≤ η t := fun t ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (inv_nonneg.mpr (scaleSumSq_nonneg d σ))
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hasc := onestep_stochastic_ascent hS hf hmax hreg hg_mono hg_nn hθ hσ
    (lem_lip_grad_aniso hS hf hmax hreg hg_mono hg_nn hθ hσ)
    (mcScoreEstimator d B S f p g θ σ)
    (measurable_mcScoreEstimator hS hf hreg ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone)
    (fun μ ↦ integral_mcScoreEstimator hB hS hf hreg
      ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hb.1 hb.2 hσ μ)
    (fun μ ↦ lem_mc_second_moment_aniso hB hS hf hmax hreg hg_mono hg_nn hθ hσ μ)
    P μSeq XSeq hμ_meas hX_meas η hη hupd hcond T
  refine polyStep_rate_of_traj_bound hd hS hf hmax hreg hg_mono hg_nn hθ hσ hγ0 hγ1 hε
    zero_le_one P μSeq hT ?_ ?_
  · simpa [η, one_mul] using hasc
  · simpa [mul_one] using hT_bound

/-- Isotropic ProMoT confinement and convergence rate (`\label{cor:pgs-epgs-conv}`, repaired with
`thm:invariance` hypotheses, `∃ t < T`, and explicit `(1 / 2) * (1 + 1 / (2 * γ))` factor). -/
theorem cor_pgs_epgs_conv {d B : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ}
    {σ M δ : ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsUniqueGlobalMaxOn S f xStar) (hf_pos : 0 < f xStar)
    (hreg : IsFisherRegularKernel p I K) (hsym : IsSymmUnimodalKernel p)
    (hstr : IsStrictPosDecreasingKernel p) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hg_amp : IsAmplifyingOn g (Ioi 0))
    (hσ : 0 < σ) (hM : 0 < M) (hδ : 0 < δ) (hcube : lInfCube xStar δ ⊆ S) :
    ∃ θ₀ > 0, ∀ θ ≥ θ₀,
      ((∀ μ : EuclideanSpace ℝ (Fin d), (∀ k : Fin d, |μ k| < M) →
          isoSmoothedGrad d S f p g θ σ μ = 0 → μ ∈ lInfCube xStar δ) ∧
        (∀ μ : EuclideanSpace ℝ (Fin d), (∀ k : Fin d, |μ k| < M) →
          IsLocalMax (isoSmoothedObj d S f p g θ σ) μ → μ ∈ lInfCube xStar δ)) ∧
      (∀ {γ ε : ℝ}, 0 < γ → γ < 1 / 2 → 0 < ε →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
          (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d))),
          (∀ t : ℕ, Measurable (μSeq t)) → (∀ t : ℕ, Measurable (XSeq t)) →
          (∀ t : ℕ, ∀ ω : Ω,
            μSeq (t + 1) ω = μSeq t ω +
              (σ ^ 2 / (d : ℝ) * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) •
                mcScoreEstimator d B S f p g θ (fun _ ↦ σ) (μSeq t ω) (XSeq t ω)) →
          (∀ t : ℕ,
            P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
              (P.map (μSeq t)) ⊗ₘ batchKernel d B p (fun _ ↦ σ)) →
          ∀ {T : ℕ}, 1 ≤ T →
          (polyStepConst γ * (d : ℝ) *
            (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) *
              I * max K I * (g θ (f xStar)) ^ 3) / (σ ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) →
          ∃ t < T, ∫ ω, ‖isoSmoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P < ε) := by
  obtain ⟨θ₁, hθ₁_pos, hinv⟩ := thm_invariance hS hf hmax hf_pos hreg hsym hstr hg_mono hg_nn
    hg_amp hσ hM hδ hcube
  refine ⟨θ₁ + 1, by linarith, fun θ hθ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro μ hμ hstat
    exact stationary_in_lInfCube_of_invariance hinv (by linarith) hμ hstat
  · intro μ hμ hloc
    have hθ_pos : 0 < θ := by linarith
    have hfd : HasFDerivAt (isoSmoothedObj d S f p g θ σ)
        (innerSL ℝ (isoSmoothedGrad d S f p g θ σ μ)) μ := by
      simpa only [show isoSmoothedObj d S f p g θ σ = smoothedObj d S f p g θ (fun _ ↦ σ) from
          funext fun _ ↦ isoSmoothedObj_def .., isoSmoothedGrad_def] using
        hasFDerivAt_smoothedObj hS hf hreg
          ((isMonotoneTransform_iff.mp hg_mono) θ hθ_pos).monotone (fun _ ↦ hσ) μ
    have hzero := hloc.hasFDerivAt_eq_zero hfd
    have hgrad0 : isoSmoothedGrad d S f p g θ σ μ = 0 := inner_self_eq_zero.mp <| by
      simpa only [innerSL_apply_apply, zero_apply] using
        DFunLike.congr_fun hzero (isoSmoothedGrad d S f p g θ σ μ)
    exact stationary_in_lInfCube_of_invariance hinv (by linarith) hμ hgrad0
  · intro γ ε hγ0 hγ1 hε Ω _ P _ μSeq XSeq hμ_meas hX_meas hupd hcond T hT hT_bound
    have hθ_pos : 0 < θ := by linarith
    have hS2 : scaleSumSq d (fun _ : Fin d ↦ σ) = (d : ℝ) / σ ^ 2 := by
      rw [scaleSumSq_const, inv_pow, div_eq_mul_inv]
    have hS2_inv : (scaleSumSq d (fun _ : Fin d ↦ σ))⁻¹ = σ ^ 2 / (d : ℝ) := by
      rw [hS2, inv_div]
    have hupd' : ∀ t : ℕ, ∀ ω : Ω,
        μSeq (t + 1) ω = μSeq t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d (fun _ ↦ σ))⁻¹) •
            mcScoreEstimator d B S f p g θ (fun _ ↦ σ) (μSeq t ω) (XSeq t ω) := by
      intro t ω; rw [hupd t ω, hS2_inv, mul_comm (σ ^ 2 / (d : ℝ))]
    have hT_bound' : (polyStepConst γ * scaleSumSq d (fun _ ↦ σ) *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) *
          I * max K I * (g θ (f xStar)) ^ 3) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) := by
      rwa [hS2, show polyStepConst γ * ((d : ℝ) / σ ^ 2) *
          (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) *
            I * max K I * (g θ (f xStar)) ^ 3) / ε =
          polyStepConst γ * (d : ℝ) *
            (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) *
              I * max K I * (g θ (f xStar)) ^ 3) / (σ ^ 2 * ε) by ring]
    simpa only [isoSmoothedGrad_def] using
      cor_dimwise_rate hd hB hS hf hmax.isGlobalMaxOn hreg hg_mono hg_nn hθ_pos (fun _ ↦ hσ)
        hγ0 hγ1 hε P μSeq XSeq hμ_meas hX_meas hupd' hcond hT hT_bound'

/-- Clarification of the prose remark after `\label{cor:dimwise-rate}`: for distinct positive
coordinate scales (e.g. `σ = ![1, 2]` in `d = 2`), `∑_i σ_i⁻² < scaleSumSq d σ = d * max_i σ_i⁻²`.
-/
theorem sum_inv_sq_lt_scaleSumSq_example :
    let σ : Fin 2 → ℝ := ![1, 2]
    ∑ i : Fin 2, (σ i)⁻¹ ^ 2 < scaleSumSq 2 σ := by
  intro σ
  have hs : scaleSumSq 2 σ = 2 := by
    rw [scaleSumSq_def]
    split_ifs with h
    · have hsup : Finset.univ.sup' h (fun i ↦ (σ i)⁻¹ ^ 2) = 1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · fin_cases i <;> simp [σ]; norm_num
        · exact le_trans (by simp [σ]) (Finset.le_sup' (fun i ↦ (σ i)⁻¹ ^ 2) (Finset.mem_univ 0))
      rw [hsup]; norm_num
    · exact absurd ⟨0, Finset.mem_univ 0⟩ h
  rw [hs, Fin.sum_univ_two]
  simp [σ]
  norm_num

end OneStepAndConvergence

end Papers.arxiv_2605_27316
