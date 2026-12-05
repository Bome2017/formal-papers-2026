module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.ProkhorovAndTightness

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2603_28853.ClassicalMoments
import Papers.arxiv_2603_28853.SelfDualMoments
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Alternate $\gamma$-Rescaled OPE Measures ($\gamma \ne 1$)

This module proves that the canonical rescaling exponent $\gamma = 1$ in Regularization II is
unique (Section 3.2.3 of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms):
for $\gamma > 1$, $\nu_n^{(\gamma)} = (\boldsymbol{h} \mapsto \Delta_n^{-\gamma}
\boldsymbol{h})_\sharp \mu_n$ collapses weakly to $\delta_{\boldsymbol{0}}$ for every heavying
sequence, whereas for $\gamma < 1$, $\nu_n^{(\gamma)}$ is never tight and fails to define a good
regularization.

## Main declarations

- `rescaledMeasureGamma`, `rescaledMeasureGammaReg`: alternate $\gamma$-rescaled OPE measures
  and regularizations.
- `HeavyingSequence.rescaledMeasureGamma_tendsto_dirac_of_gt_one`,
  `HeavyingSequence.isMaximallyHeavyObservable_rescaledMeasureGamma_iff_of_gt_one`: trivial Dirac
  collapse to $\delta_{\boldsymbol{0}}$ for $\gamma > 1$.
- `HeavyingSequence.rescaledMeasureGamma_not_isTightSequence_of_lt_one`,
  `HeavyingSequence.rescaledMeasureGamma_not_isTight_of_lt_one`,
  `HeavyingSequence.not_exists_isMaximallyHeavyObservable_rescaledMeasureGamma_of_lt_one`,
  `not_isGoodRegularization_rescaledMeasureGammaReg_of_lt_one`: failure of tightness, empty
  accumulation set, and failure of goodness for $\gamma < 1$.

## Source correspondence

- `\label{classicalmeasures}` (Sec. 3.2.3, "Coarse-graining ambiguity and its resolution"):
  `rescaledMeasureGamma`, `rescaledMeasureGammaReg`,
  `HeavyingSequence.rescaledMeasureGamma_tendsto_dirac_of_gt_one`,
  `HeavyingSequence.rescaledMeasureGamma_not_isTight_of_lt_one`,
  `not_isGoodRegularization_rescaledMeasureGammaReg_of_lt_one`.
-/

public section

namespace Papers.arxiv_2603_28853

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

private lemma norm_cexp_I_mul_sub_one_le' (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let F : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (τ : ℂ))
  have hF_d : ∀ τ ∈ Set.uIcc 0 θ, HasDerivWithinAt F (Complex.I * F τ) (Set.uIcc 0 θ) τ :=
    fun τ _ ↦ by
      have ha : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I τ := by
        simpa using (hasDerivAt_id' τ).ofReal_comp.const_mul Complex.I
      exact ((Complex.hasDerivAt_exp _).comp τ ha).hasDerivWithinAt.congr_deriv
        (by dsimp [F]; ring)
  have hF_bd : ∀ τ ∈ Set.uIcc 0 θ, ‖Complex.I * F τ‖ ≤ 1 := fun τ _ ↦ by
    dsimp only [F]
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  simpa [F] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_d hF_bd
    (convex_uIcc 0 θ) Set.left_mem_uIcc Set.right_mem_uIcc

/-- Alternate $\gamma$-rescaled OPE probability measure $\nu^{(\gamma)}(\boldsymbol{\eta}) =
\mu(\Delta^\gamma \boldsymbol{\eta})$, pushforward under $\boldsymbol{h} \mapsto
\Delta^{-\gamma} \boldsymbol{h}$. -/
noncomputable def rescaledMeasureGamma (γ : ℝ) {Δ : ℝ} (G : CrossingCorrelator Δ) :
    ProbabilityMeasure R2 :=
  G.baseMeasure.map (fun h : R2 ↦ (Δ ^ γ)⁻¹ • h)

theorem rescaledMeasureGamma_def (γ : ℝ) {Δ : ℝ} (G : CrossingCorrelator Δ) :
    rescaledMeasureGamma γ G = G.baseMeasure.map (fun h : R2 ↦ (Δ ^ γ)⁻¹ • h) := by rfl

theorem toMeasure_rescaledMeasureGamma (γ : ℝ) {Δ : ℝ} (G : CrossingCorrelator Δ) :
    (rescaledMeasureGamma γ G : Measure R2) =
      (G.baseMeasure : Measure R2).map (fun h : R2 ↦ (Δ ^ γ)⁻¹ • h) :=
  ProbabilityMeasure.toMeasure_map G.baseMeasure

@[simp] theorem rescaledMeasureGamma_one {Δ : ℝ} (G : CrossingCorrelator Δ) :
    rescaledMeasureGamma 1 G = G.rescaledMeasure := by
  simp only [rescaledMeasureGamma_def, Real.rpow_one, G.rescaledMeasure_def]

/-- Alternate $\gamma$-rescaled measure regularization into $\mathcal{P}(\mathbb{R}^2)$. -/
noncomputable def rescaledMeasureGammaReg (γ : ℝ) (Δ : ℕ → ℝ) :
    Regularization Δ (ProbabilityMeasure R2) where
  map _ G := rescaledMeasureGamma γ G

@[simp] theorem rescaledMeasureGammaReg_map (γ : ℝ) (Δ : ℕ → ℝ) (n : ℕ)
    (G : CrossingCorrelator (Δ n)) :
    (rescaledMeasureGammaReg γ Δ).map n G = rescaledMeasureGamma γ G := by rfl

/-- **Trivial Dirac collapse for $\gamma > 1$** (Section 3.2.3): for every heavying sequence,
$\nu_n^{(\gamma)} \Rightarrow \delta_{\boldsymbol{0}}$ weakly as $n \to \infty$. -/
theorem HeavyingSequence.rescaledMeasureGamma_tendsto_dirac_of_gt_one (H : HeavyingSequence)
    {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun n ↦ rescaledMeasureGamma γ (H.corr n)) atTop (𝓝 (diracProba (0 : R2))) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have hdirac : charFun (diracProba (0 : R2) : Measure R2) t = 1 := by
    rw [charFun_apply, show (diracProba (0 : R2) : Measure R2) = Measure.dirac 0 from by
      ext s hs; rw [diracProba_toMeasure_apply' _ hs, Measure.dirac_apply' _ hs],
      integral_dirac' _ _ (by fun_prop : Continuous _).stronglyMeasurable]
    simp
  rw [hdirac, tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun n ↦ Real.sqrt 2 * ‖t‖ * (H.dim n) ^ (1 - γ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ (H.dim n) ^ (-(γ - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp H.dim_tendsto
    simpa [sub_eq_add_neg, neg_sub] using (hpow.const_mul (Real.sqrt 2 * ‖t‖))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs
  set Δ := H.dim n; have hΔ_pos : 0 < Δ := H.dim_pos n
  rw [charFun_apply, toMeasure_rescaledMeasureGamma,
    integral_map (continuous_const_smul (Δ ^ γ)⁻¹).measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
  have hexp_int : Integrable (fun h : R2 ↦ Complex.exp (⟪(Δ ^ γ)⁻¹ • h, t⟫_ℝ * Complex.I))
      ((H.corr n).baseMeasure : Measure R2) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [show (∫ h : R2, Complex.exp (⟪(Δ ^ γ)⁻¹ • h, t⟫_ℝ * Complex.I)
        ∂((H.corr n).baseMeasure : Measure R2)) - 1 =
      ∫ h : R2, (Complex.exp (⟪(Δ ^ γ)⁻¹ • h, t⟫_ℝ * Complex.I) - 1)
        ∂((H.corr n).baseMeasure : Measure R2) by
    rw [integral_sub hexp_int (integrable_const (1 : ℂ))]; simp]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint0 : Integrable (fun h : R2 ↦ h 0) ((H.corr n).baseMeasure : Measure R2) := by
    simpa using (H.corr n).integrable_moment 1 0
  have hint1 : Integrable (fun h : R2 ↦ h 1) ((H.corr n).baseMeasure : Measure R2) := by
    have hm : Measurable (fun h : R2 ↦ h 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    conv_rhs => rw [← (H.corr n).chiral_symm]
    rw [integrable_map_measure hm.aestronglyMeasurable measurable_chiralSwap.aemeasurable]
    simpa [Function.comp_def] using hint0
  have hm0 : ∫ h : R2, h 0 ∂((H.corr n).baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
    simpa [(H.corr n).pureMoment_eq 1] using (H.corr n).pureMoment_one
  have hm1 : ∫ h : R2, h 1 ∂((H.corr n).baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
    have hm : Measurable (fun h : R2 ↦ h 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    conv_lhs => rw [← (H.corr n).chiral_symm]
    rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]; simpa using hm0
  have hpt : ∀ᵐ h : R2 ∂((H.corr n).baseMeasure : Measure R2),
      ‖Complex.exp (⟪(Δ ^ γ)⁻¹ • h, t⟫_ℝ * Complex.I) - 1‖ ≤
        (Δ ^ γ)⁻¹ * ‖t‖ * (h 0 + h 1) := by
    filter_upwards [(H.corr n).ae_nonneg] with h hh
    have hnorm_h : ‖h‖ ≤ h 0 + h 1 := by
      rw [r2_norm_eq]
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg hh.1 hh.2, by nlinarith [hh.1, hh.2]⟩
    calc ‖Complex.exp (⟪(Δ ^ γ)⁻¹ • h, t⟫_ℝ * Complex.I) - 1‖
        ≤ |⟪(Δ ^ γ)⁻¹ • h, t⟫_ℝ| := by
            rw [mul_comm _ Complex.I]; exact norm_cexp_I_mul_sub_one_le' _
      _ = (Δ ^ γ)⁻¹ * |⟪h, t⟫_ℝ| := by
          rw [inner_smul_left, conj_trivial, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hΔ_pos.le _))]
      _ ≤ (Δ ^ γ)⁻¹ * ((h 0 + h 1) * ‖t‖) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm h t).trans
            (mul_le_mul_of_nonneg_right hnorm_h (norm_nonneg _)))
            (inv_nonneg.mpr (Real.rpow_nonneg hΔ_pos.le _))
      _ = (Δ ^ γ)⁻¹ * ‖t‖ * (h 0 + h 1) := by ring
  have hsum : (∫ h : R2, (Δ ^ γ)⁻¹ * ‖t‖ * (h 0 + h 1)
      ∂((H.corr n).baseMeasure : Measure R2)) =
      (Δ ^ γ)⁻¹ * ‖t‖ * (Δ / Real.sqrt 2 + Δ / Real.sqrt 2) := by
    rw [integral_const_mul, show (∫ h : R2, h 0 + h 1 ∂((H.corr n).baseMeasure : Measure R2)) =
      (∫ h : R2, h 0 ∂((H.corr n).baseMeasure : Measure R2)) +
        (∫ h : R2, h 1 ∂((H.corr n).baseMeasure : Measure R2)) from integral_add hint0 hint1,
      hm0, hm1]
  refine (integral_mono_ae (hexp_int.sub (integrable_const (1 : ℂ))).norm
    ((hint0.add hint1).const_mul ((Δ ^ γ)⁻¹ * ‖t‖)) hpt).trans_eq ?_
  change (∫ h : R2, (Δ ^ γ)⁻¹ * ‖t‖ * (h 0 + h 1) ∂((H.corr n).baseMeasure : Measure R2)) = _
  rw [hsum]
  have hpow : (Δ ^ γ)⁻¹ * Δ = Δ ^ (1 - γ) := by
    rw [← Real.rpow_neg hΔ_pos.le]
    nth_rw 2 [← Real.rpow_one Δ]; rw [← Real.rpow_add hΔ_pos]; ring_nf
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  calc (Δ ^ γ)⁻¹ * ‖t‖ * (Δ / Real.sqrt 2 + Δ / Real.sqrt 2)
      = Real.sqrt 2 * ‖t‖ * ((Δ ^ γ)⁻¹ * Δ) := by field_simp [h2ne]; rw [hsq]; ring
    _ = Real.sqrt 2 * ‖t‖ * Δ ^ (1 - γ) := by rw [hpow]

/-- For $\gamma > 1$, $\delta_{\boldsymbol{0}}$ is the unique accumulation point of
`rescaledMeasureGammaReg γ`. -/
theorem HeavyingSequence.isMaximallyHeavyObservable_rescaledMeasureGamma_iff_of_gt_one
    (H : HeavyingSequence) {γ : ℝ} (hγ : 1 < γ) (ν : ProbabilityMeasure R2) :
    IsMaximallyHeavyObservable H (rescaledMeasureGammaReg γ H.dim) ν ↔
      ν = diracProba (0 : R2) := by
  rw [isMaximallyHeavyObservable_iff_subseq]
  constructor
  · rintro ⟨φ, hφ, htend⟩
    exact tendsto_nhds_unique (htend.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [Regularization.regulatedSeq_apply, rescaledMeasureGammaReg_map])
      ((H.rescaledMeasureGamma_tendsto_dirac_of_gt_one hγ).comp hφ.tendsto_atTop)
  · rintro rfl
    exact ⟨id, strictMono_id, (H.rescaledMeasureGamma_tendsto_dirac_of_gt_one hγ).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [Regularization.regulatedSeq_apply, rescaledMeasureGammaReg_map]; rfl⟩

/-- **Non-tightness for $\gamma < 1$** (Section 3.2.3): for every heavying sequence and every
$\gamma < 1$, the $\gamma$-rescaled sequence $\nu_n^{(\gamma)}$ is not tight. -/
theorem HeavyingSequence.rescaledMeasureGamma_not_isTightSequence_of_lt_one
    (H : HeavyingSequence) {γ : ℝ} (hγ : γ < 1) :
    ¬ IsTightSequence (fun n ↦ rescaledMeasureGamma γ (H.corr n)) := by
  intro htight
  rw [isTightSequence_iff] at htight
  obtain ⟨K, N₀, hKc, htail⟩ := htight (1 / 16) (by norm_num)
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  set R' : ℝ := max R 0
  have hpow_tend : Tendsto (fun n ↦ (H.dim n) ^ (1 - γ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp H.dim_tendsto
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((H.dim_tendsto.eventually_ge_atTop (1 : ℝ)).and
    (hpow_tend.eventually_gt_atTop (2 * Real.sqrt 2 * R')))
  set n := max N₀ N₁
  obtain ⟨hΔ1, hR_lt⟩ := hN₁ n (le_max_right N₀ N₁)
  set Δ := H.dim n; have hΔ_pos : 0 < Δ := H.dim_pos n
  let A : Set R2 := {η : R2 | (2 * Real.sqrt 2)⁻¹ ≤ η 0}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlow_int :
      (2 * Real.sqrt 2)⁻¹ ≤ ∫ η in A, η 0 ∂((H.corr n).rescaledMeasure : Measure R2) := by
    have hint := (H.corr n).integrable_fst_rescaledMeasure
    have hsplit := integral_add_compl hA_meas hint
    have hcompl_le :
        ∫ η in Aᶜ, η 0 ∂((H.corr n).rescaledMeasure : Measure R2) ≤ (2 * Real.sqrt 2)⁻¹ := by
      have hpt : ∀ η ∈ Aᶜ, η 0 ≤ (2 * Real.sqrt 2)⁻¹ := fun η hη ↦ by
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hη; exact hη.le
      refine (setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
        hA_meas.compl hpt).trans ?_
      rw [setIntegral_const, smul_eq_mul]
      have hm1 : ((H.corr n).rescaledMeasure : Measure R2).real Aᶜ ≤ 1 := by
        simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
          (prob_le_one : ((H.corr n).rescaledMeasure : Measure R2) Aᶜ ≤ 1)
      exact mul_le_of_le_one_left (by positivity) hm1
    have hmean := (H.corr n).rescaledMeasure_fst_integral
    have hid : (Real.sqrt 2)⁻¹ = (2 * Real.sqrt 2)⁻¹ + (2 * Real.sqrt 2)⁻¹ := by
      field_simp [h2pos.ne']; ring
    linarith
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := ((H.corr n).rescaledMeasure : Measure R2))
    (f := A.indicator (fun _ ↦ (1 : ℝ))) (g := fun η : R2 ↦ η 0)
    (memLp_indicator_const 2 hA_meas.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _)))
    ((memLp_two_iff_integrable_sq
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).aestronglyMeasurable).mpr
      (H.corr n).integrable_fst_sq_rescaledMeasure)
  have hf_int : (∫ η : R2, A.indicator (fun _ ↦ (1 : ℝ)) η * η 0
      ∂((H.corr n).rescaledMeasure : Measure R2)) =
      ∫ η in A, η 0 ∂((H.corr n).rescaledMeasure : Measure R2) := by
    rw [← integral_indicator hA_meas]; congr 1 with η; by_cases hη : η ∈ A <;> simp [hη]
  have hf_sq : (∫ η : R2, A.indicator (fun _ ↦ (1 : ℝ)) η ^ 2
      ∂((H.corr n).rescaledMeasure : Measure R2)) =
      ((H.corr n).rescaledMeasure : Measure R2).real A := by
    have heq : (fun η : R2 ↦ A.indicator (fun _ ↦ (1 : ℝ)) η ^ 2) = A.indicator 1 := by
      ext η; by_cases hη : η ∈ A <;> simp [hη]
    rw [heq, integral_indicator_one hA_meas]
  have hg_sq : (∫ η : R2, η 0 ^ 2 ∂((H.corr n).rescaledMeasure : Measure R2)) ≤ 2 := by
    have h1 := (H.corr n).rescaledMeasure_second_moment_le.1
    have h2 := (omega2Plus_sub_asymptotic_bounds hΔ_pos).2
    have h3 : 3 / (4 * Δ) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h4 : 1 / (8 * Δ ^ 2) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left one_pos.le (by norm_num) (by nlinarith)
    linarith
  rw [hf_int, hf_sq] at hcs
  have h16 : (1 / 16 : ℝ) ≤ ((H.corr n).rescaledMeasure : Measure R2).real A := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have h18 : ((2 * Real.sqrt 2)⁻¹) ^ 2 = 1 / 8 := by rw [inv_pow, mul_pow, hsq2]; norm_num
    have hle : 1 / 8 ≤ ((H.corr n).rescaledMeasure : Measure R2).real A * 2 := by
      calc 1 / 8 = ((2 * Real.sqrt 2)⁻¹) ^ 2 := h18.symm
        _ ≤ (∫ η in A, η 0 ∂((H.corr n).rescaledMeasure : Measure R2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlow_int 2
        _ ≤ ((H.corr n).rescaledMeasure : Measure R2).real A *
              (∫ η : R2, η 0 ^ 2 ∂((H.corr n).rescaledMeasure : Measure R2)) := hcs
        _ ≤ ((H.corr n).rescaledMeasure : Measure R2).real A * 2 :=
            mul_le_mul_of_nonneg_left hg_sq ENNReal.toReal_nonneg
    linarith
  have hsub : A ⊆ ((fun η : R2 ↦ Δ ^ (1 - γ) • η) ⁻¹' Kᶜ) := by
    intro η hη hmem
    have hnorm := (hR _ hmem).trans (le_max_left R 0)
    have habs : |(Δ ^ (1 - γ) • η) 0| ≤ R' := (PiLp.norm_apply_le (Δ ^ (1 - γ) • η) 0).trans hnorm
    have h0_le : Δ ^ (1 - γ) * η 0 ≤ R' := by
      have h0_nn : 0 ≤ Δ ^ (1 - γ) * η 0 :=
        mul_nonneg (Real.rpow_nonneg hΔ_pos.le _) (le_trans (by positivity) hη)
      simpa [PiLp.smul_apply, smul_eq_mul, abs_of_nonneg h0_nn] using habs
    have hlow_prod : R' < Δ ^ (1 - γ) * η 0 := by
      calc R' < Δ ^ (1 - γ) * (2 * Real.sqrt 2)⁻¹ := by
            rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; linarith
        _ ≤ Δ ^ (1 - γ) * η 0 :=
            mul_le_mul_of_nonneg_left hη (Real.rpow_nonneg hΔ_pos.le _)
    linarith
  have hmeas_map : (rescaledMeasureGamma γ (H.corr n) : Measure R2) =
      ((H.corr n).rescaledMeasure : Measure R2).map (fun η : R2 ↦ Δ ^ (1 - γ) • η) := by
    rw [toMeasure_rescaledMeasureGamma, (H.corr n).toMeasure_rescaledMeasure,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    congr 1; ext h i
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
    have hp : Δ ^ (1 - γ) * Δ⁻¹ = (Δ ^ γ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg hΔ_pos.le, ← Real.rpow_add hΔ_pos, sub_eq_add_neg]
      ring_nf
    rw [← mul_assoc, hp]
  have htail_n : (rescaledMeasureGamma γ (H.corr n) : Measure R2) Kᶜ < ENNReal.ofReal (1 / 16) :=
    htail n (le_max_left N₀ N₁)
  rw [hmeas_map, Measure.map_apply (continuous_const_smul _).measurable
    hKc.isClosed.measurableSet.compl] at htail_n
  have hA_real : ((H.corr n).rescaledMeasure : Measure R2).real A < 1 / 16 := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt htail_n)
    simpa [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 16)] using this
  linarith

/-- For every heavying sequence and $\gamma < 1$, the set of $\gamma$-rescaled measures is not
tight. -/
theorem HeavyingSequence.rescaledMeasureGamma_not_isTight_of_lt_one (H : HeavyingSequence)
    {γ : ℝ} (hγ : γ < 1) :
    ¬ IsTightMeasureSet (Set.range fun n ↦ (rescaledMeasureGamma γ (H.corr n) : Measure R2)) :=
  fun h ↦ H.rescaledMeasureGamma_not_isTightSequence_of_lt_one hγ
    (isTightSequence_of_isTightMeasureSet h)

/-- For every heavying sequence and $\gamma < 1$, `rescaledMeasureGamma γ` has no accumulation
points in $\mathcal{P}(\mathbb{R}^2)$. -/
theorem HeavyingSequence.not_exists_isMaximallyHeavyObservable_rescaledMeasureGamma_of_lt_one
    (H : HeavyingSequence) {γ : ℝ} (hγ : γ < 1) :
    ¬ ∃ ν : ProbabilityMeasure R2,
      IsMaximallyHeavyObservable H (rescaledMeasureGammaReg γ H.dim) ν := by
  rintro ⟨ν, hν⟩
  obtain ⟨φ, hφ, htend⟩ :=
    (isMaximallyHeavyObservable_iff_subseq H (rescaledMeasureGammaReg γ H.dim) ν).mp hν
  exact (H.subseq φ hφ).rescaledMeasureGamma_not_isTight_of_lt_one hγ
    (isTightMeasureSet_range_of_tendsto (htend.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [Regularization.regulatedSeq_apply, rescaledMeasureGammaReg_map]; rfl))

/-- **Non-goodness of $\gamma < 1$ regularizations** (Section 3.2.3): for any unbounded monotone
positive dimension sequence $\{\Delta_n\}$ and any $\gamma < 1$, `rescaledMeasureGamma γ Δ`
fails to be a good regularization. -/
theorem not_isGoodRegularization_rescaledMeasureGammaReg_of_lt_one {Δ : ℕ → ℝ}
    (hΔ_pos : ∀ n, 0 < Δ n) (hΔ_mono : Monotone Δ) (hΔ_tend : Tendsto Δ atTop atTop)
    {γ : ℝ} (hγ : γ < 1) :
    ¬ IsGoodRegularization Δ (ProbabilityMeasure R2) (rescaledMeasureGammaReg γ Δ) := by
  intro hgood
  let H : HeavyingSequence :=
    { dim := Δ
      dim_mono := hΔ_mono
      dim_tendsto := hΔ_tend
      corr := fun n ↦ nuPlusCorrelator (hΔ_pos n) }
  have hcpt := (isGoodRegularization_iff.mp hgood).2 hΔ_mono hΔ_tend H.corr
  have htight := (prokhorov_isCompact_closure_iff_isTight
    (Set.range ((rescaledMeasureGammaReg γ Δ).regulatedSeq H.corr))).mp hcpt
  have heq : {((ν : ProbabilityMeasure R2) : Measure R2) |
        ν ∈ Set.range ((rescaledMeasureGammaReg γ Δ).regulatedSeq H.corr)} =
      Set.range fun n ↦ (rescaledMeasureGamma γ (H.corr n) : Measure R2) := by
    ext m; simp [Regularization.regulatedSeq_apply, rescaledMeasureGammaReg_map]
  exact H.rescaledMeasureGamma_not_isTight_of_lt_one hγ (heq ▸ htight)

end Papers.arxiv_2603_28853
