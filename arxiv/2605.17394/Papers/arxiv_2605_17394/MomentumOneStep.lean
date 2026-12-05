module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.MomentumConditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Momentum One-Step Estimator Bounds and Clipping-Bias Constant Counterexample

This module formalizes the localized one-step clipped-estimator bounds
(`lem:momentum-onestep-estimator`) with explicit `C_bias(p) = 2^(2p + 1) / (p - 1)` and
`C_var = 64`, together with the constructive counterexample
`not_exists_uniform_abs_const_clipping_bias` showing that no `p`-independent constant `C_bias > 0`
holds uniformly over `p ∈ (1, 2]`.

## Main declarations

* **One-step clipped estimator bounds**:
  `Papers.«arxiv-2605.17394».integral_norm_clipSample_sub_momZbar_sq_le`,
  `condExp_norm_sub_momZbar_sq_ae_eq`, `momentum_onestep_estimator_bounds`.
* **Clipping-bias constant counterexample**: `not_exists_uniform_abs_const_clipping_bias`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{lem:momentum-onestep-estimator}` (`main.tex:3229-3313`):
  `integral_norm_clipSample_sub_momZbar_sq_le`, `condExp_norm_sub_momZbar_sq_ae_eq`,
  `momentum_onestep_estimator_bounds` (with `p`-dependent `C_bias(p) = 2 ^ (2 * p + 1) / (p - 1)`;
  see `README.md` Formalization Notes).
* `\label{app:momentum}` Setup (`main.tex:3142-3143`),
  `\label{lem:momentum-onestep-estimator}` (`main.tex:3231`):
  `not_exists_uniform_abs_const_clipping_bias`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] : Nontrivial (MomVec d) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congr_arg (fun v : MomVec d ↦ v.ofLp 0) h; simp at this⟩⟩

/-! ### 1. One-Step Clipped Estimator Bounds (`lem:momentum-onestep-estimator`) and Sharpness -/

section OneStepEstimator

/-- Pointwise centered second-moment bound `∫ ‖ψ_τ(Y(x)) u - momZbar(x)‖^2 ∂ν ≤
`64 * S_μ^p * τ^(2 - p) * (1 + log(τ / S_μ))` under localized suboptimality and `τ ≥ 4 S_μ`. -/
theorem integral_norm_clipSample_sub_momZbar_sq_le {d : ℕ} [NeZero d] {Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ τ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    {x₀ x : MomVec d}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ τ) :
    ∫ q : MomSample d Ξ,
        ‖scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d) -
          momZbar ℙ μ τ F x‖ ^ 2 ∂momLaw d ℙ ≤
      64 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * τ ^ (2 - p) *
        (1 + Real.log (τ / dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ)) := by
  have : Nontrivial (MomVec d) := nontrivial_euclideanSpace_fin d
  let S_μ := dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ
  have hS_pos : 0 < S_μ := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have hτ0 : 0 ≤ τ := (mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).le.trans hτ
  let φ : MomSample d Ξ → MomVec d :=
    fun q ↦ scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d)
  let b := momZbar ℙ μ τ F x
  have hY_meas : Measurable (fun q : MomSample d Ξ ↦ twoPointSample μ F x q.1 q.2) :=
    (hF.measurable_twoPointSample μ).comp (measurable_const.prodMk measurable_id)
  have hφ_meas : Measurable φ :=
    ((measurable_scalarClip τ).comp hY_meas).smul (measurable_subtype_coe.comp measurable_fst)
  have hφ_int : Integrable φ (momLaw d ℙ) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable τ
      (ae_of_all _ fun q ↦ norm_clipSample_le hτ0 μ F x q)
  have h1_int : Integrable (fun q ↦ ‖φ q‖ ^ 2) (momLaw d ℙ) :=
    Integrable.of_bound (hφ_meas.norm.pow_const 2).aestronglyMeasurable (τ ^ 2)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipSample_le hτ0 μ F x q) 2)
  have hcent : ∫ q, ‖φ q - b‖ ^ 2 ∂momLaw d ℙ ≤ ∫ q, ‖φ q‖ ^ 2 ∂momLaw d ℙ := by
    have hm_int : Integrable (fun q ↦ ⟪b, φ q⟫_ℝ) (momLaw d ℙ) :=
      (innerSL ℝ b).integrable_comp hφ_int
    have h12 : Integrable (fun q ↦ ‖φ q‖ ^ 2 - 2 * ⟪b, φ q⟫_ℝ) (momLaw d ℙ) :=
      h1_int.sub (hm_int.const_mul 2)
    have hexp : (fun q ↦ ‖φ q - b‖ ^ 2) =
        fun q ↦ (‖φ q‖ ^ 2 - 2 * ⟪b, φ q⟫_ℝ) + ‖b‖ ^ 2 := funext fun q ↦ by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hexp, integral_add h12 (integrable_const _),
      integral_sub h1_int (hm_int.const_mul 2), integral_const_mul,
      integral_inner hφ_int b, integral_const,
      show ∫ q, φ q ∂momLaw d ℙ = b from (momZbar_def ℙ μ τ F x).symm,
      real_inner_self_eq_norm_sq, probReal_univ, one_smul]
    linarith [sq_nonneg ‖b‖]
  rw [show (fun q ↦ ‖φ q‖ ^ 2) = fun q ↦ scalarClip τ (twoPointSample μ F x q.1 q.2) ^ 2 from
    funext fun q ↦ by
      dsimp [φ]
      rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs, sq_abs]] at hcent
  exact hcent.trans (clipped_second_moment_le hY_meas.aemeasurable
    hN.p_le_two hS_pos hτ (fun t ht ↦ directional_total_tail_ge_le hF hbdd hN hμ hx ht))

/-- Conditional second moment of `scalarClip τ (Y(x)) u - momZbar(x)` given any sub-`σ`-algebra `H`
for which `x` is `H`-measurable and `(u, ξ)` is independent of `H` with law `ν`. -/
theorem condExp_norm_sub_momZbar_sq_ae_eq {d : ℕ} [NeZero d] {Ω Ξ : Type*}
    {H : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {L μ τ : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hτ : 0 ≤ τ)
    (hm : H ≤ mΩ) {x : Ω → MomVec d} (hx : Measurable[H] x)
    {uξ : Ω → MomSample d Ξ} (huξ : Measurable uξ)
    (hindep : ProbabilityTheory.Indep (MeasurableSpace.comap uξ inferInstance) H P)
    (hlaw : P.map uξ = momLaw d ℙ) :
    P[fun ω' ↦ ‖scalarClip τ (twoPointSample μ F (x ω') (uξ ω').1 (uξ ω').2) •
        ((uξ ω').1 : MomVec d) - momZbar ℙ μ τ F (x ω')‖ ^ 2 | H] =ᵐ[P]
      fun ω ↦ ∫ q : MomSample d Ξ,
        ‖scalarClip τ (twoPointSample μ F (x ω) q.1 q.2) • (q.1 : MomVec d) -
          momZbar ℙ μ τ F (x ω)‖ ^ 2 ∂momLaw d ℙ := by
  let ψ : MomVec d × MomSample d Ξ → ℝ := fun p ↦
    ‖scalarClip τ (twoPointSample μ F p.1 p.2.1 p.2.2) • (p.2.1 : MomVec d) -
      momZbar ℙ μ τ F p.1‖ ^ 2
  have hψ_meas : StronglyMeasurable ψ :=
    ((stronglyMeasurable_clipSample_prod hF μ τ).sub
      ((stronglyMeasurable_momZbar hF μ τ).comp_measurable measurable_fst)).norm.pow 2
  have hψ_bdd : ∃ C, ∀ p, ‖ψ p‖ ≤ C := ⟨(2 * τ) ^ 2, fun p ↦ by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := norm_clipSample_le hτ μ F p.1 p.2
    have h2 := norm_momZbar_le ℙ hτ μ F p.1
    have h3 := norm_sub_le (scalarClip τ (twoPointSample μ F p.1 p.2.1 p.2.2) • (p.2.1 : MomVec d))
      (momZbar ℙ μ τ F p.1)
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩
  filter_upwards [ProbabilityTheory.condExp_comp_prod_ae_eq_integral_map hm hx huξ hindep hψ_meas
    hψ_bdd] with ω hω
  rw [hω, hlaw]

/-- **Localized one-step clipped-estimator bounds (`lem:momentum-onestep-estimator`)** with
explicit constants `C_bias(p) = 2^(2p + 1) / (p - 1)` and `C_var = 64`. -/
theorem momentum_onestep_estimator_bounds {d M : ℕ} [NeZero d] {Ω Ξ : Type*}
    {H : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {L p σ μ τ : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hM : 0 < M) (hm : H ≤ mΩ) {x₀ : MomVec d} {x : Ω → MomVec d} (hx_m : Measurable[H] x)
    (hx_loc : ∀ ω, popObj ℙ F (x ω) - fStar (popObj ℙ F) ≤
      4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ : 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ τ)
    {uξ : Fin M → Ω → MomSample d Ξ} (huξ_m : ∀ ℓ : Fin M, Measurable (uξ ℓ))
    (huξ_indep : ∀ ℓ : Fin M,
      ProbabilityTheory.Indep (MeasurableSpace.comap (uξ ℓ) inferInstance) H P)
    (huξ_law : ∀ ℓ : Fin M, P.map (uξ ℓ) = momLaw d ℙ) :
    let Z : Fin M → Ω → MomVec d := fun ℓ ω ↦
      scalarClip τ (twoPointSample μ F (x ω) (uξ ℓ ω).1 (uξ ℓ ω).2) •
        ((uξ ℓ ω).1 : MomVec d)
    let g : Ω → MomVec d := fun ω ↦ rscZoEstimator μ τ F (x ω) (fun ℓ ↦ uξ ℓ ω)
    let W : Fin M → Ω → MomVec d := fun ℓ ω ↦ ((d : ℝ) / (M : ℝ)) • (Z ℓ ω - P[Z ℓ | H] ω)
    (∀ᵐ ω ∂P, ‖P[g | H] ω - gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) (x ω)‖ ≤
      2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) *
        dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * τ ^ (1 - p)) ∧
    (∀ ℓ : Fin M, ∀ᵐ ω ∂P, ‖W ℓ ω‖ ≤ 2 * (d : ℝ) * τ / (M : ℝ)) ∧
    (∀ᵐ ω ∂P, ∑ ℓ : Fin M, P[fun ω' ↦ ‖W ℓ ω'‖ ^ 2 | H] ω ≤
      64 * (d : ℝ) ^ 2 / (M : ℝ) *
        dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * τ ^ (2 - p) *
        (1 + Real.log (τ / dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ))) := by
  intro Z g W
  let S_μ := dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ
  have hS_pos : 0 < S_μ := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have hτ4 : 4 * S_μ ≤ τ := by linarith
  have hτ0 : 0 ≤ τ := (mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).le.trans hτ4
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [condExp_rscZoEstimator_ae_eq_momCondMean hF hM hτ0 hm hx_m huξ_m huξ_indep
      huξ_law] with ω hω
    dsimp only [g]
    rw [hω, momCondMean_def, momZbar_def]; exact clipping_bias_le hF hbdd hN hμ (hx_loc ω) hτ4
  · intro ℓ
    filter_upwards [condExp_clipSample_ae_eq_momZbar hF hτ0 hm hx_m (huξ_m ℓ) (huξ_indep ℓ)
      (huξ_law ℓ)] with ω hω
    dsimp only [W]
    rw [hω, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hM_pos.le)]
    calc (d : ℝ) / (M : ℝ) * ‖Z ℓ ω - momZbar ℙ μ τ F (x ω)‖
        ≤ (d : ℝ) / (M : ℝ) * (2 * τ) := mul_le_mul_of_nonneg_left
          (by linarith [norm_sub_le (Z ℓ ω) (momZbar ℙ μ τ F (x ω)),
            norm_clipSample_le hτ0 μ F (x ω) (uξ ℓ ω), norm_momZbar_le ℙ hτ0 μ F (x ω)])
          (div_nonneg (Nat.cast_nonneg d) hM_pos.le)
      _ = 2 * (d : ℝ) * τ / (M : ℝ) := by ring
  · have heach : ∀ ℓ : Fin M, ∀ᵐ ω ∂P, P[fun ω' ↦ ‖W ℓ ω'‖ ^ 2 | H] ω ≤
        ((d : ℝ) / (M : ℝ)) ^ 2 *
          (64 * S_μ ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S_μ))) := fun ℓ ↦ by
      have hW_eq : (fun ω' ↦ ‖W ℓ ω'‖ ^ 2) =ᵐ[P]
          ((d : ℝ) / (M : ℝ)) ^ 2 • fun ω' ↦ ‖Z ℓ ω' - momZbar ℙ μ τ F (x ω')‖ ^ 2 := by
        filter_upwards [condExp_clipSample_ae_eq_momZbar (μ := μ) hF hτ0 hm hx_m (huξ_m ℓ)
          (huξ_indep ℓ) (huξ_law ℓ)] with ω' hω'
        dsimp only [W, Pi.smul_apply, smul_eq_mul]
        rw [hω', norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hM_pos.le), mul_pow]
      filter_upwards [condExp_congr_ae hW_eq,
        condExp_smul (((d : ℝ) / (M : ℝ)) ^ 2)
          (fun ω' ↦ ‖Z ℓ ω' - momZbar ℙ μ τ F (x ω')‖ ^ 2) H,
        condExp_norm_sub_momZbar_sq_ae_eq (μ := μ) hF hτ0 hm hx_m (huξ_m ℓ) (huξ_indep ℓ)
          (huξ_law ℓ)] with ω h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      exact mul_le_mul_of_nonneg_left
        (integral_norm_clipSample_sub_momZbar_sq_le hF hbdd hN hμ (hx_loc ω) hτ4) (sq_nonneg _)
    filter_upwards [ae_all_iff.mpr heach] with ω hω
    calc ∑ ℓ : Fin M, P[fun ω' ↦ ‖W ℓ ω'‖ ^ 2 | H] ω
        ≤ ∑ _ℓ : Fin M, ((d : ℝ) / (M : ℝ)) ^ 2 *
            (64 * S_μ ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S_μ))) :=
          Finset.sum_le_sum fun ℓ _ ↦ hω ℓ
      _ = 64 * (d : ℝ) ^ 2 / (M : ℝ) * S_μ ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S_μ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_pos.ne']

/-! #### Sharpness Counterexample: No `p`-Independent Constant `C_bias` in
`lem:momentum-onestep-estimator` -/

private noncomputable def diracFinsetMeasure {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (z : ι → ℝ) : Measure ℝ :=
  Measure.sum fun a : S ↦ ENNReal.ofReal (w a.1) • Measure.dirac (z a.1)

private lemma isProbabilityMeasure_diracFinset {ι : Type*} (S : Finset ι)
    {w : ι → ℝ} (hw0 : ∀ a ∈ S, 0 ≤ w a) (hw1 : ∑ a ∈ S, w a = 1) (z : ι → ℝ) :
    IsProbabilityMeasure (diracFinsetMeasure S w z) where
  measure_univ := by
    rw [diracFinsetMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [Finset.sum_coe_sort S (fun a ↦ ENNReal.ofReal (w a)),
      ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]

private lemma integrable_diracFinset {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (w : ι → ℝ) (z : ι → ℝ) (g : ℝ → E) :
    Integrable g (diracFinsetMeasure S w z) :=
  integrable_sum_measure (fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hasSum_fintype _).summable

private lemma integral_diracFinset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : Finset ι) {w : ι → ℝ} (hw0 : ∀ a ∈ S, 0 ≤ w a) (z : ι → ℝ)
    (g : ℝ → E) :
    ∫ ξ, g ξ ∂diracFinsetMeasure S w z = ∑ a ∈ S, w a • g (z a) := by
  rw [diracFinsetMeasure, integral_sum_measure (integrable_diracFinset S w z g), tsum_fintype]
  simp only [integral_smul_measure]
  have h1 : ∀ a : S, (ENNReal.ofReal (w a.1)).toReal • ∫ x, g x ∂Measure.dirac (z a.1) =
      w a.1 • g (z a.1) := fun a ↦ by
    rw [integral_dirac g (z a.1), ENNReal.toReal_ofReal (hw0 a.1 a.2)]
  simp_rw [h1]
  exact Finset.sum_coe_sort S (fun a ↦ w a • g (z a))

private lemma measureReal_diracFinset {ι : Type*} (S : Finset ι)
    {w : ι → ℝ} (hw0 : ∀ a ∈ S, 0 ≤ w a) (z : ι → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (diracFinsetMeasure S w z).real A =
      ∑ a ∈ S, @ite _ (z a ∈ A) (Classical.propDecidable _) (w a) 0 := by
  classical
  rw [Measure.real, diracFinsetMeasure, Measure.sum_apply _ hA, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases hm : z a.1 ∈ A <;> simp [hm, ENNReal.ofReal_ne_top])]
  rw [Finset.sum_coe_sort S (fun a ↦ ((ENNReal.ofReal (w a) • Measure.dirac (z a)) A).toReal)]
  exact Finset.sum_congr rfl fun a ha ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    by_cases hmem : z a ∈ A <;> simp [hmem, ENNReal.toReal_ofReal (hw0 a ha)]

private lemma sum_rpow_diff_shift (p : ℝ) (a N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-(((a + k : ℕ) : ℝ) * p)) -
      (2 : ℝ) ^ (-(((a + k + 1 : ℕ) : ℝ) * p))) =
      (2 : ℝ) ^ (-((a : ℝ) * p)) * (1 - (2 : ℝ) ^ (-((N : ℝ) * p))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, mul_sub, mul_one, mul_sub, mul_one,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have h1 : -((a : ℝ) * p) + -((n : ℝ) * p) = -(((a + n : ℕ) : ℝ) * p) := by push_cast; ring
    have h2 : -((a : ℝ) * p) + -(((n + 1 : ℕ) : ℝ) * p) = -(((a + n + 1 : ℕ) : ℝ) * p) := by
      push_cast; ring
    rw [h1, h2]; ring

private lemma rpow_diff_mul_pow (p : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ (-((n : ℝ) * p)) - (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * p))) * (2 : ℝ) ^ n =
      (1 - (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
  have hdiff : (2 : ℝ) ^ (-((n : ℝ) * p)) - (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * p)) =
      (2 : ℝ) ^ (-((n : ℝ) * p)) * (1 - (2 : ℝ) ^ (-p)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num)]; push_cast; congr 2; ring
  rw [hdiff, ← Real.rpow_natCast (2 : ℝ) n]
  calc (2 : ℝ) ^ (-((n : ℝ) * p)) * (1 - (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ (n : ℝ)
      = (1 - (2 : ℝ) ^ (-p)) * ((2 : ℝ) ^ (-((n : ℝ) * p)) * (2 : ℝ) ^ (n : ℝ)) := by ring
    _ = (1 - (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 2; ring

private lemma sphere_fin1_sq_eq_one (u : Metric.sphere (0 : MomVec 1) 1) :
    ((u : MomVec 1).ofLp 0) ^ 2 = 1 := by
  have hsq : ‖(u : MomVec 1)‖ ^ 2 = ∑ i : Fin 1, ((u : MomVec 1).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [norm_eq_of_mem_sphere u, one_pow, Fin.sum_univ_one] at hsq; exact hsq.symm

private lemma exists_dirac_weakLp_witness (K : ℕ) (hK1 : 2048 ≤ K) :
    let p : ℝ := 1 + 1 / (K : ℝ)
    ∃ (ℙ : Measure ℝ) (_ : IsProbabilityMeasure ℙ)
      (F : MomVec 1 → ℝ → ℝ) (τ : ℝ),
      p ∈ Set.Ioc (1 : ℝ) 2 ∧ IsSampleSmooth ℙ 1 F ∧ BddBelow (Set.range (popObj ℙ F)) ∧
      HasWeakLpGradNoise ℙ F p 1 ∧
      popObj ℙ F 0 - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) 0 1 (1 / 2) ∧
      8 * dirScale 1 1 (smoothedGap (popObj ℙ F) 0 1 (1 / 2)) 1 (1 / 2) ≤ τ ∧
      (K : ℝ) / 4096 - 1 / 2 <
        ‖momCondMean ℙ (1 / 2) τ F 0 -
          gradient (Optimization.sphericalSmooth (1 / 2) (popObj ℙ F)) 0‖ ∧
      dirScale 1 1 (smoothedGap (popObj ℙ F) 0 1 (1 / 2)) 1 (1 / 2) ^ p * τ ^ (1 - p) ≤ 2 := by
  intro p
  have hK_ge_2048 : (2048 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith only [hK_ge_2048]
  have hp1 : 1 < p := by dsimp [p]; linarith [one_div_pos.mpr hK_pos]
  have hp2 : p ≤ 2 := by
    have : 1 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by linarith only [hK_ge_2048])
    dsimp [p]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h1_sub_p : 1 - p = -(1 / (K : ℝ)) := by dsimp [p]; ring
  let Idx := Option (Fin K ⊕ Fin (2 * K))
  let S : Finset Idx := Finset.univ
  let z : Idx → ℝ := fun a ↦ match a with
    | none => 0
    | some (Sum.inl j) => (2 : ℝ) ^ (j.1 + 1)
    | some (Sum.inr m) => -((2 : ℝ) ^ (K + 5 + m.1))
  let dGap : ℕ → ℝ := fun n ↦
    (2 : ℝ) ^ (-((n : ℝ) * p)) - (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * p))
  have hdGap_pos : ∀ n, 0 < dGap n := fun n ↦ by
    dsimp [dGap]; linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by push_cast; nlinarith : -(((n + 1 : ℕ) : ℝ) * p) < -((n : ℝ) * p))]
  let wPos : Fin K → ℝ := fun j ↦ (1 / 1024 : ℝ) * dGap (j.1 + 1)
  let uNeg : Fin (2 * K) → ℝ := fun m ↦ (1 / 2 : ℝ) * dGap (K + 5 + m.1)
  let EPos : ℝ := ∑ j : Fin K, wPos j * (2 : ℝ) ^ (j.1 + 1)
  let ENegBase : ℝ := ∑ m : Fin (2 * K), uNeg m * (2 : ℝ) ^ (K + 5 + m.1)
  have h2_neg_p_le : (2 : ℝ) ^ (-p) ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [hp1] : -p ≤ -1)).trans_eq (by norm_num)
  have h2_neg_p_nonneg : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) _
  have hEPos_ge : (K : ℝ) / 4096 ≤ EPos := by
    have hconst : (K : ℝ) / 4096 = ∑ _j : Fin K, (1 / 4096 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine hconst.trans_le (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcomb : wPos j * (2 : ℝ) ^ (j.1 + 1) =
        (1 / 1024) * (1 - (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) * (1 - p)) := by
      dsimp [wPos, dGap]; rw [mul_assoc, rpow_diff_mul_pow]; ring
    have hexp_ge : (-1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1_sub_p]; have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2
      calc (-1 : ℝ) = -((K : ℝ) * (1 / (K : ℝ))) := by field_simp [hK_pos.ne']
        _ ≤ -(((j.1 + 1 : ℕ) : ℝ) * (1 / (K : ℝ))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hj_le (by positivity))
        _ = ((j.1 + 1 : ℕ) : ℝ) * -(1 / (K : ℝ)) := by ring
    have hrpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) * (1 - p)) :=
      (by norm_num : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ)) ▸
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    rw [hcomb]; nlinarith
  have hEPos_le : EPos ≤ (K : ℝ) / 1024 := by
    have hconst : ∑ _j : Fin K, (1 / 1024 : ℝ) = (K : ℝ) / 1024 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hconst
    have hcomb : wPos j * (2 : ℝ) ^ (j.1 + 1) =
        (1 / 1024) * (1 - (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) * (1 - p)) := by
      dsimp [wPos, dGap]; rw [mul_assoc, rpow_diff_mul_pow]; ring
    have hrpow : (2 : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) * (1 - p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    rw [hcomb]; nlinarith
  have hENegBase_ge : (K : ℝ) / 512 ≤ ENegBase := by
    have hconst : (K : ℝ) / 512 = ∑ _m : Fin (2 * K), (1 / 1024 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    refine hconst.trans_le (Finset.sum_le_sum fun m _ ↦ ?_)
    have hcomb : uNeg m * (2 : ℝ) ^ (K + 5 + m.1) =
        (1 / 2) * (1 - (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ (((K + 5 + m.1 : ℕ) : ℝ) * (1 - p)) := by
      dsimp [uNeg, dGap]; rw [mul_assoc, rpow_diff_mul_pow]; ring
    have hexp_ge : (-8 : ℝ) ≤ ((K + 5 + m.1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1_sub_p]; have hm_le : ((K + 5 + m.1 : ℕ) : ℝ) ≤ 8 * (K : ℝ) := by
        exact_mod_cast (by omega : K + 5 + m.1 ≤ 8 * K)
      calc (-8 : ℝ) = -((8 * (K : ℝ)) * (1 / (K : ℝ))) := by field_simp [hK_pos.ne']
        _ ≤ -(((K + 5 + m.1 : ℕ) : ℝ) * (1 / (K : ℝ))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hm_le (by positivity))
        _ = ((K + 5 + m.1 : ℕ) : ℝ) * -(1 / (K : ℝ)) := by ring
    have hrpow : (1 / 256 : ℝ) ≤ (2 : ℝ) ^ (((K + 5 + m.1 : ℕ) : ℝ) * (1 - p)) :=
      (by norm_num : (1 / 256 : ℝ) = (2 : ℝ) ^ (-8 : ℝ)) ▸
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    rw [hcomb]; nlinarith
  have hEPos_pos : 0 < EPos := lt_of_lt_of_le (by positivity) hEPos_ge
  have hENegBase_pos : 0 < ENegBase := lt_of_lt_of_le (by positivity) hENegBase_ge
  let α : ℝ := EPos / ENegBase
  have hα_pos : 0 < α := div_pos hEPos_pos hENegBase_pos
  have hα_le : α ≤ 1 / 2 := by rw [div_le_iff₀ hENegBase_pos]; linarith
  let MPos : ℝ := ∑ j : Fin K, wPos j
  let UNeg : ℝ := ∑ m : Fin (2 * K), uNeg m
  have hMPos_le : MPos ≤ 1 / 1024 := by
    dsimp [MPos, wPos]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ dGap (k + 1))]
    have hsum : ∑ k ∈ Finset.range K, dGap (k + 1) =
        (2 : ℝ) ^ (-((1 : ℝ) * p)) * (1 - (2 : ℝ) ^ (-((K : ℝ) * p))) := by
      simpa [dGap, add_comm] using sum_rpow_diff_shift p 1 K
    rw [hsum]
    have h1 : (2 : ℝ) ^ (-((1 : ℝ) * p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h2 : 0 ≤ (2 : ℝ) ^ (-((1 : ℝ) * p)) := Real.rpow_nonneg (by norm_num) _
    have h3 : 0 ≤ (2 : ℝ) ^ (-((K : ℝ) * p)) := Real.rpow_nonneg (by norm_num) _
    have h4 : (2 : ℝ) ^ (-((K : ℝ) * p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    nlinarith
  have hUNeg_le : UNeg ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((K + 5 : ℝ) * p)) := by
    dsimp [UNeg, uNeg]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ dGap (K + 5 + k))]
    have hsum := sum_rpow_diff_shift p (K + 5) (2 * K)
    rw [show ∑ k ∈ Finset.range (2 * K), dGap (K + 5 + k) =
        (2 : ℝ) ^ (-(((K + 5 : ℕ) : ℝ) * p)) * (1 - (2 : ℝ) ^ (-(((2 * K : ℕ) : ℝ) * p))) from
      hsum]; push_cast
    have h1 : 0 ≤ (2 : ℝ) ^ (-(((K : ℝ) + 5) * p)) := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ (2 : ℝ) ^ (-((2 * (K : ℝ)) * p)) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hUNeg_le_half : UNeg ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-((K + 5 : ℝ) * p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    linarith
  let w : Idx → ℝ := fun a ↦ match a with
    | none => 1 - MPos - α * UNeg
    | some (Sum.inl j) => wPos j
    | some (Sum.inr m) => α * uNeg m
  have hw0 : ∀ a ∈ S, 0 ≤ w a := fun a _ ↦ by
    rcases a with _ | (j | m)
    · dsimp [w]; nlinarith
    · exact (mul_pos (by norm_num) (hdGap_pos _)).le
    · exact mul_nonneg hα_pos.le (mul_pos (by norm_num) (hdGap_pos _)).le
  have hw1 : ∑ a ∈ S, w a = 1 := by
    dsimp only [S]; rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [w, MPos, UNeg, Finset.mul_sum]; ring
  let ℙ : Measure ℝ := diracFinsetMeasure S w z
  have hprob : IsProbabilityMeasure ℙ := isProbabilityMeasure_diracFinset S hw0 hw1 z
  have hint_id : ∫ ξ, ξ ∂ℙ = 0 := by
    rw [integral_diracFinset S hw0 z (fun ξ ↦ ξ)]
    dsimp only [S]; rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [smul_eq_mul, w, z, mul_zero, zero_add]
    have hneg_sum : ∑ m : Fin (2 * K), α * uNeg m * -((2 : ℝ) ^ (K + 5 + m.1)) =
        -(α * ENegBase) := by
      dsimp only [ENegBase]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg_sum, div_mul_cancel₀ EPos hENegBase_pos.ne']; dsimp only [EPos]; ring
  let F : MomVec 1 → ℝ → ℝ := fun y ξ ↦ ‖y‖ ^ 2 / 2 - ξ * y.ofLp 0
  have hgrad_sq : ∀ y : MomVec 1, HasGradientAt (fun v : MomVec 1 ↦ ‖v‖ ^ 2 / 2) y y := fun y ↦ by
    have hsq : HasFDerivAt (fun v : MomVec 1 ↦ ‖v‖ ^ 2)
        (toDual ℝ (MomVec 1) ((2 : ℝ) • y)) y :=
      (hasFDerivAt_id y).norm_sq.congr_fderiv (by ext v; simp)
    have hhalf : HasFDerivAt (fun v : MomVec 1 ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
        ((1 / 2 : ℝ) • toDual ℝ (MomVec 1) ((2 : ℝ) • y)) y :=
      hsq.const_mul (1 / 2 : ℝ)
    rw [← map_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hhalf
    refine (hasGradientAt_iff_hasFDerivAt.mpr hhalf).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by ring)
  have hgrad_F : ∀ (ξ : ℝ) (y : MomVec 1),
      HasGradientAt (fun v : MomVec 1 ↦ F v ξ) (y - EuclideanSpace.single 0 ξ) y := fun ξ y ↦ by
    have h2 : HasGradientAt (fun v : MomVec 1 ↦ ξ * v.ofLp 0)
        (EuclideanSpace.single 0 ξ : MomVec 1) y := by
      rw [show (fun v : MomVec 1 ↦ ξ * v.ofLp 0) =
          fun v ↦ ⟪(EuclideanSpace.single 0 ξ : MomVec 1), v⟫_ℝ from
        funext fun v ↦ by simp [EuclideanSpace.inner_single_left]]
      exact hasGradientAt_iff_hasFDerivAt.2
        (innerSL ℝ (EuclideanSpace.single 0 ξ : MomVec 1)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    have hs := (hasGradientAt_iff_hasFDerivAt.1 (hgrad_sq y)).sub
      (hasGradientAt_iff_hasFDerivAt.1 h2)
    rw [← map_sub] at hs; exact hs
  have hF : IsSampleSmooth ℙ 1 F := isSampleSmooth_iff.mpr
    ⟨fun ξ y ↦ (hgrad_F ξ y).differentiableAt,
     fun y ↦ measurable_const.sub (measurable_id.mul measurable_const),
     ⟨0, integrable_diracFinset S w z _, integrable_diracFinset S w z _⟩,
     ae_of_all ℙ fun ξ ↦ Optimization.isGradSmooth_iff.mpr
       ⟨zero_le_one, fun y ↦ (hgrad_F ξ y).differentiableAt, fun y₁ y₂ ↦ by
         rw [(hgrad_F ξ y₁).gradient, (hgrad_F ξ y₂).gradient, sub_sub_sub_cancel_right, one_mul]⟩⟩
  have hpopObj : ∀ y : MomVec 1, popObj ℙ F y = ‖y‖ ^ 2 / 2 := fun y ↦ by
    rw [popObj_def]
    have hsub := integral_sub (integrable_const (μ := ℙ) (‖y‖ ^ 2 / 2))
      ((integrable_diracFinset S w z (fun ξ ↦ ξ)).mul_const (y.ofLp 0))
    dsimp only [F] at hsub ⊢
    rw [hsub, integral_const, probReal_univ, one_smul, integral_mul_const, hint_id, zero_mul,
      sub_zero]
  have hbdd : BddBelow (Set.range (popObj ℙ F)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; rw [hpopObj]; positivity⟩
  have hfStar : fStar (popObj ℙ F) = 0 :=
    le_antisymm ((fStar_le hbdd 0).trans_eq (by rw [hpopObj]; simp))
      (le_fStar fun y ↦ by rw [hpopObj]; positivity)
  have hΔbar₀ : smoothedGap (popObj ℙ F) 0 1 (1 / 2) = 1 / 8 := by
    rw [smoothedGap_def, initGap_def, hpopObj 0, hfStar]; norm_num
  let S_μ := dirScale 1 1 (smoothedGap (popObj ℙ F) 0 1 (1 / 2)) 1 (1 / 2)
  have hSμ_eq : S_μ = Real.sqrt (1 / 8) + 3 / 2 := by
    dsimp [S_μ]; rw [hΔbar₀, dirScale_def]; norm_num; ring
  have hSμ_ge : 1 ≤ S_μ := by rw [hSμ_eq]; linarith [Real.sqrt_nonneg (1 / 8)]
  have hSμ_le : S_μ ≤ 2 := by
    have hsq : Real.sqrt (1 / 8 : ℝ) ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (1 / 8 : ℝ) ≤ (1 / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [hSμ_eq]; linarith only [hsq]
  have hN : HasWeakLpGradNoise ℙ F p 1 := by
    refine hasWeakLpGradNoise_iff.mpr ⟨hp1, hp2, zero_lt_one, fun y {t} ht ↦ ?_⟩
    have hgrad_pop : gradient (popObj ℙ F) y = y := by
      rw [show popObj ℙ F = fun v ↦ ‖v‖ ^ 2 / 2 from funext hpopObj]; exact (hgrad_sq y).gradient
    have hset_eq : {ξ : ℝ | t < ‖gradient (fun v ↦ F v ξ) y - gradient (popObj ℙ F) y‖} =
        {ξ : ℝ | t < |ξ|} := by ext ξ; simp [(hgrad_F ξ y).gradient, hgrad_pop]
    rw [hset_eq, measureReal_diracFinset S hw0 z
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    by_cases ht1 : t < 1
    · exact ((Finset.sum_le_sum fun a ha ↦ by
        split_ifs <;> [exact le_rfl; exact hw0 a ha]).trans_eq hw1).trans
        (Real.one_le_rpow ((one_le_div ht).mpr ht1.le) hp_pos.le)
    · push Not at ht1
      by_cases ht_hi : (2 : ℝ) ^ (3 * K + 4) ≤ t
      · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim ?_]
        · positivity
        · have hlt' : t < |z a| := hlt
          have hza : |z a| ≤ (2 : ℝ) ^ (3 * K + 4) := by
            rcases a with _ | (j | m)
            · simp [z]
            · simp only [z, abs_pow, Nat.abs_ofNat]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            · simp only [z, abs_neg, abs_pow, Nat.abs_ofNat]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [ht_hi, hza, hlt']
      · push Not at ht_hi
        let N := Nat.floor t
        have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast ht1)
        let r := Nat.log 2 N
        have hr_le_t : (2 : ℝ) ^ r ≤ t :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ r ≤ (N : ℝ)).trans
            (Nat.floor_le ht.le)
        have ht_lt_r1 : t < (2 : ℝ) ^ (r + 1) := by
          have hlt_real : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
          push_cast at hlt_real; linarith [Nat.lt_floor_add_one t]
        have hr1_le : r + 1 ≤ 3 * K + 4 := by
          by_contra hgt
          have : (2 : ℝ) ^ (3 * K + 4) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [ht_hi, hr_le_t, this]
        let idxExp : Idx → ℕ := fun a ↦ match a with
          | none => 0
          | some (Sum.inl j) => j.1 + 1
          | some (Sum.inr m) => K + 5 + m.1
        let fTerm : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * dGap n
        have hsum_le : ∑ a ∈ S, (@ite _ (z a ∈ {ξ : ℝ | t < |ξ|}) (Classical.propDecidable _)
            (w a) 0) ≤ ∑ n ∈ Finset.Icc (r + 1) (3 * K + 4), fTerm n := by
          classical
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_injOn idxExp ?_ (Finset.image_subset_iff.mpr ?_) ?_
            (fun n _ _ ↦ mul_nonneg (by norm_num) (hdGap_pos n).le)
          · intro a _ b _ hab
            rcases a with _ | (j | m) <;> rcases b with _ | (j' | m') <;>
              dsimp [idxExp] at hab <;> first | rfl | omega | (congr 2; ext; omega)
          · intro a ha
            have hlt : t < |z a| := (Finset.mem_filter.mp ha).2
            rcases a with _ | (j | m)
            · simp [z, not_lt.mpr ht.le] at hlt
            · simp only [z, abs_pow, Nat.abs_ofNat] at hlt
              have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hr_le_t.trans_lt hlt)
              dsimp only [idxExp]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · simp only [z, abs_neg, abs_pow, Nat.abs_ofNat] at hlt
              have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hr_le_t.trans_lt hlt)
              dsimp only [idxExp]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a ha
            rcases a with _ | (j | m)
            · exfalso; have hlt : t < |z none| := (Finset.mem_filter.mp ha).2
              simp [z, not_lt.mpr ht.le] at hlt
            · dsimp [w, wPos, idxExp, fTerm]; have := hdGap_pos (j.1 + 1); linarith only [this]
            · dsimp [w, uNeg, idxExp, fTerm]; have := hdGap_pos (K + 5 + m.1)
              nlinarith only [hα_le, this]
        have htele : ∑ n ∈ Finset.Icc (r + 1) (3 * K + 4), fTerm n ≤
            (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) * p)) := by
          let dLen := 3 * K + 4 - r
          have hbij : ∑ n ∈ Finset.Icc (r + 1) (3 * K + 4), fTerm n =
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range dLen, dGap ((r + 1) + k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_bij (fun n _ ↦ n - (r + 1))
              (fun n hn ↦ Finset.mem_range.mpr (by
                have := (Finset.mem_Icc.mp hn).1; have := (Finset.mem_Icc.mp hn).2; omega))
              (fun n₁ h₁ n₂ h₂ h ↦ by
                have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega)
              (fun k hk ↦ ⟨r + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by
                have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
              (fun n hn ↦ by dsimp [fTerm]; congr 2; have := (Finset.mem_Icc.mp hn).1; omega)
          rw [hbij, show ∑ k ∈ Finset.range dLen, dGap ((r + 1) + k) =
              (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) * p)) * (1 - (2 : ℝ) ^ (-((dLen : ℝ) * p))) from
            sum_rpow_diff_shift p (r + 1) dLen]
          have h1 : 0 ≤ (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) * p)) := Real.rpow_nonneg (by norm_num) _
          have h2 : 0 ≤ (2 : ℝ) ^ (-((dLen : ℝ) * p)) := Real.rpow_nonneg (by norm_num) _
          nlinarith only [h1, h2]
        have hrpow_le_t : (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) * p)) ≤ (1 / t) ^ p := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_natCast, ← Real.inv_rpow (by positivity), one_div]
          exact Real.rpow_le_rpow (by positivity) (inv_anti₀ ht ht_lt_r1.le) hp_pos.le
        exact hsum_le.trans (htele.trans hrpow_le_t)
  let τ : ℝ := 8 * S_μ * (2 : ℝ) ^ K
  have hτ_ge : 8 * S_μ ≤ τ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    dsimp [τ]; nlinarith only [hSμ_ge, this]
  have hτ_le : τ ≤ 16 * (2 : ℝ) ^ K := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
    dsimp [τ]; nlinarith only [hSμ_le, this]
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hclip_eq : ∀ q : MomSample 1 ℝ,
      scalarClip τ (twoPointSample (1 / 2) F 0 q.1 q.2) • (q.1 : MomVec 1) =
        EuclideanSpace.single 0 (-scalarClip τ q.2) := fun q ↦ by
    have hy : twoPointSample (1 / 2) F 0 q.1 q.2 = -q.2 * (q.1 : MomVec 1).ofLp 0 := by
      rw [twoPointSample_eq]; dsimp [F]
      have hnorm_neg : ‖(0 : MomVec 1) - (1 / 2 : ℝ) • (q.1 : MomVec 1)‖ =
          ‖(0 : MomVec 1) + (1 / 2 : ℝ) • (q.1 : MomVec 1)‖ := by rw [zero_sub, zero_add, norm_neg]
      simp only [zero_add, zero_sub] at hnorm_neg ⊢; rw [hnorm_neg]; ring
    ext i; fin_cases i
    simp only [hy, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rcases sq_eq_one_iff.mp (sphere_fin1_sq_eq_one q.1) with hu | hu <;> simp [hu, scalarClip_neg]
  have hzbar : momZbar ℙ (1 / 2) τ F 0 = EuclideanSpace.single 0 (-∫ ξ, scalarClip τ ξ ∂ℙ) := by
    rw [momZbar_def, show (fun q : MomSample 1 ℝ ↦
        scalarClip τ (twoPointSample (1 / 2) F 0 q.1 q.2) • (q.1 : MomVec 1)) =
        fun q ↦ (-scalarClip τ q.2) • (EuclideanSpace.single 0 1 : MomVec 1) from
      funext fun q ↦ by rw [hclip_eq q]; ext i; fin_cases i; simp]
    have hint_prod : Integrable (fun q : MomSample 1 ℝ ↦
        (-scalarClip τ q.2) • (EuclideanSpace.single 0 1 : MomVec 1)) (momLaw 1 ℙ) :=
      Integrable.of_bound (((measurable_scalarClip τ).neg.comp measurable_snd).smul
        measurable_const).aestronglyMeasurable τ (ae_of_all _ fun q ↦ by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg]
          exact abs_scalarClip_le hτ_pos.le _)
    rw [integral_prod _ hint_prod]
    dsimp only
    rw [integral_const, probReal_univ, one_smul, integral_smul_const, integral_neg]
    ext i; fin_cases i; simp
  have hgrad_sm : gradient (Optimization.sphericalSmooth (1 / 2) (popObj ℙ F)) 0 = 0 := by
    have hsm := (hF.isGradSmooth_popObj).gradient_sphericalSmooth_eq_smul_integral_twoPointDiff
      (show (0 : ℝ) < 1 / 2 by norm_num) 0
    have hzero : ∀ u : Metric.sphere (0 : MomVec 1) 1,
        Optimization.twoPointDiff (1 / 2) (popObj ℙ F) 0 (u : MomVec 1) = 0 := fun u ↦ by
      rw [Optimization.twoPointDiff_def, hpopObj, hpopObj]; simp [norm_neg]
    simp_rw [hzero, zero_smul, integral_zero, smul_zero] at hsm; exact hsm
  have hclip_int_ge : (K : ℝ) / 4096 - 1 / 4 ≤ ∫ ξ, scalarClip τ ξ ∂ℙ := by
    rw [integral_diracFinset S hw0 z (scalarClip τ)]
    dsimp only [S]; rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [smul_eq_mul, w, z, scalarClip_zero, mul_zero, zero_add]
    have hpos_clip : ∑ j : Fin K, wPos j * scalarClip τ ((2 : ℝ) ^ (j.1 + 1)) = EPos := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle_τ : |(2 : ℝ) ^ (j.1 + 1)| ≤ τ := by
        rw [abs_of_nonneg (by positivity)]
        calc (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) j.2
          _ ≤ 8 * S_μ * (2 : ℝ) ^ K := by
              nlinarith only [hSμ_ge, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
      rw [scalarClip_of_abs_le hle_τ]
    have hneg_clip : ∑ m : Fin (2 * K), α * uNeg m * scalarClip τ (-((2 : ℝ) ^ (K + 5 + m.1))) =
        -(τ * (α * UNeg)) := by
      have heach : ∀ m : Fin (2 * K),
          α * uNeg m * scalarClip τ (-((2 : ℝ) ^ (K + 5 + m.1))) = α * uNeg m * (-τ) := fun m ↦ by
        have hbig : τ ≤ (2 : ℝ) ^ (K + 5 + m.1) := by
          have hp1' : (2 : ℝ) ^ (K + 5) ≤ (2 : ℝ) ^ (K + 5 + m.1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hp2' : (2 : ℝ) ^ (K + 5) = 32 * (2 : ℝ) ^ K := by rw [pow_add]; ring
          linarith only [hτ_le, hp1', hp2', pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
        rw [scalarClip_neg, scalarClip_eq_clamp hτ_pos.le,
          min_eq_left hbig, max_eq_right (by linarith only [hτ_pos])]
      simp_rw [heach]; dsimp only [UNeg]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hneg_bnd : τ * (α * UNeg) ≤ 1 / 4 := by
      have h2_neg : (2 : ℝ) ^ (-((K + 5 : ℝ) * p)) ≤ (2 : ℝ) ^ (-((K + 5 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hp1, hK_pos])
      have h2_split : (2 : ℝ) ^ (-((K + 5 : ℝ))) = (1 / 32 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by
        rw [show -((K + 5 : ℝ)) = (-5 : ℝ) + -((K : ℝ)) by ring,
          Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      have hUNeg_nonneg : 0 ≤ UNeg :=
        Finset.sum_nonneg fun m _ ↦ (mul_pos (by norm_num) (hdGap_pos _)).le
      have haU : α * UNeg ≤ (1 / 64 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by
        calc α * UNeg ≤ (1 / 2) * UNeg := mul_le_mul_of_nonneg_right hα_le hUNeg_nonneg
          _ ≤ (1 / 2) * ((1 / 2) * (2 : ℝ) ^ (-((K + 5 : ℝ) * p))) :=
              mul_le_mul_of_nonneg_left hUNeg_le (by norm_num)
          _ ≤ (1 / 2) * ((1 / 2) * ((1 / 32 : ℝ) * ((2 : ℝ) ^ K)⁻¹)) := by
              linarith only [h2_neg, h2_split]
          _ = (1 / 128 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by ring
          _ ≤ (1 / 64 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by
              have hinv : 0 ≤ ((2 : ℝ) ^ K)⁻¹ := by positivity
              linarith only [hinv]
      have h2K_ne : (2 : ℝ) ^ K ≠ 0 := by positivity
      calc τ * (α * UNeg) ≤ (16 * (2 : ℝ) ^ K) * ((1 / 64 : ℝ) * ((2 : ℝ) ^ K)⁻¹) :=
            mul_le_mul hτ_le haU (mul_nonneg hα_pos.le hUNeg_nonneg) (by positivity)
        _ = 1 / 4 := by field_simp [h2K_ne]; norm_num
    rw [hpos_clip, hneg_clip]; linarith only [hEPos_ge, hneg_bnd]
  refine ⟨ℙ, hprob, F, τ, ⟨hp1, hp2⟩, hF, hbdd, hN,
    by rw [hpopObj 0, hfStar, hΔbar₀]; norm_num, hτ_ge, ?_, ?_⟩
  · have hint_nonneg : 0 ≤ ∫ ξ, scalarClip τ ξ ∂ℙ := by linarith only [hK_ge_2048, hclip_int_ge]
    rw [momCondMean_def, hzbar, hgrad_sm, sub_zero, Nat.cast_one, one_smul,
      PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_nonneg hint_nonneg]
    linarith only [hclip_int_ge]
  · have hSp : S_μ ^ p ≤ 4 :=
      (Real.rpow_le_rpow (by linarith only [hSμ_ge]) hSμ_le hp_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2).trans_eq (by norm_num))
    have hτp : τ ^ (1 - p) ≤ 1 / 2 := by
      have hτ_ge_2K : (2 : ℝ) ^ K ≤ τ := by
        dsimp [τ]
        calc (2 : ℝ) ^ K = 1 * (2 : ℝ) ^ K := (one_mul _).symm
          _ ≤ 8 * S_μ * (2 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right (by linarith only [hSμ_ge]) (by positivity)
      have hpow_eq : ((2 : ℝ) ^ K) ^ (1 - p) = 1 / 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), h1_sub_p,
          mul_neg, mul_one_div_cancel hK_pos.ne']; norm_num
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hτ_ge_2K (by linarith only [hp1])).trans_eq
        hpow_eq
    calc S_μ ^ p * τ ^ (1 - p) ≤ 4 * (1 / 2) :=
          mul_le_mul hSp hτp (Real.rpow_nonneg hτ_pos.le _) (by norm_num)
      _ = 2 := by norm_num

/-- **Sharpness counterexample:** there is no `p`-independent absolute constant `C_bias > 0`
for which the one-step clipping bias bound of `lem:momentum-onestep-estimator` holds uniformly
over `p ∈ (1, 2]`. Constructed at `d = 1`, `L = 1`, `σ = 1`, `μ = 1/2`, `x₀ = x = 0`,
`F(w, ξ) = ‖w‖^2 / 2 - ξ w_0` via a finite-support asymmetric weak-`L_p` distribution with
`p = 1 + 1 / K` as `K → ∞`. -/
theorem not_exists_uniform_abs_const_clipping_bias :
    ¬ ∃ C_bias : ℝ, 0 < C_bias ∧
      ∀ (p : ℝ), p ∈ Set.Ioc (1 : ℝ) 2 →
      ∀ (ℙ : Measure ℝ) [IsProbabilityMeasure ℙ]
        (F : MomVec 1 → ℝ → ℝ),
        IsSampleSmooth ℙ 1 F →
        BddBelow (Set.range (popObj ℙ F)) →
        HasWeakLpGradNoise ℙ F p 1 →
        ∀ (x₀ x : MomVec 1) (τ : ℝ),
          popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ 1 (1 / 2) →
          8 * dirScale 1 1 (smoothedGap (popObj ℙ F) x₀ 1 (1 / 2)) 1 (1 / 2) ≤ τ →
          ‖momCondMean ℙ (1 / 2) τ F x -
              gradient (Optimization.sphericalSmooth (1 / 2) (popObj ℙ F)) x‖ ≤
            C_bias * (1 : ℝ) *
              dirScale 1 1 (smoothedGap (popObj ℙ F) x₀ 1 (1 / 2)) 1 (1 / 2) ^ p *
              τ ^ (1 - p) := by
  rintro ⟨C_bias, hC_pos, hbound⟩
  let K : ℕ := Nat.ceil (32768 * C_bias) + 4096
  have hK_gt : 32768 * C_bias + 2048 < (K : ℝ) := by
    have hc := Nat.le_ceil (32768 * C_bias)
    have hKc : (K : ℝ) = (Nat.ceil (32768 * C_bias) : ℝ) + 4096 := by simp [K]
    linarith
  obtain ⟨ℙ, hprob, F, τ, hp, hF, hbdd, hN, hloc, hτ, hgt, hle⟩ :=
    exists_dirac_weakLp_witness K (by omega)
  have hmain := hbound (1 + 1 / (K : ℝ)) hp ℙ F hF hbdd hN 0 0 τ hloc hτ
  nlinarith

end OneStepEstimator

end Papers.arxiv_2605_17394
