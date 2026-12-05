module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17934.Coverage

import Mathlib.Probability.Moments.SubGaussian

/-!
# Sampled C-SymmPI: Concentration, Tilted TV Bound, and Sharp Coverage

This module formalizes Appendix E of Shen and Yu, *Conditional Predictive Inference for General
Structured Data with Group Symmetries* (`arXiv:2605.17934v1`), under standard Lean axioms.

## Main declarations

* `sampledCSymmpiObj`, `sampledCSymmpiSet`, `fullCoverageError`, `sampledCoverageError`,
  `fullResidual`, `sampledResidual`, `tiltedMeasure`, `tiltedTVDist`: Sampled C-SymmPI objective,
  prediction set, coverage errors, residuals, $f$-tilted measure $\mathbb{P}_f$, and tilted TV.
* `fullCoverageError_sub_sampledCoverageError_eq_tiltedMeasure`,
  `abs_fullCoverageError_sub_sampledCoverageError_le_tiltedTVDist`,
  `sampledCSymmpi_error_diff_bound`, `abs_group_expected_residual_le`,
  `hoeffding_sample_avg_one_sided_le`, `hoeffding_sample_avg_two_sided_le`,
  `hoeffding_group_sample_avg_le`, `hoeffding_group_sample_avg_high_prob`,
  `sampledCSymmpi_high_prob_error_diff_bound`,
  `sampledCSymmpi_empiricalAvg_high_prob_error_diff_bound`: Theorem E.1 and Hoeffding bounds.
* `exists_sampledCSymmpi_outOfSample_counterexample`: $S_2$ counterexample to the unmodified
  out-of-sample statement of Corollary E.1.
* `augSampledCSymmpiObj`, `augShiftSample`, `augSampledCSymmpiObj_shift_invariant`,
  `chooseMin_augSampledCSymmpiObj_shift_invariant`, `IsAugSampledCSymmpiThreshold`,
  `sampledCSymmpi_identityAugmented_coverage`, `exists_augSampledCSymmpi_s2_joint_witness`,
  `sampledCSymmpi_pointwise_inSample_error_le`, `sampledCSymmpi_inSample_coverage`,
  `sampledCSymmpi_coverage_of_identDistrib`: sharp Corollary E.1 repairs and non-vacuity witness.

## Source correspondence

* Appendix E (`\label{sec:sampled_adaptive_symmpi}`,
  `\label{eq:hat_t_sampled}`–`\label{eq:total_variation}`): definitions and tilted measure API.
* Theorem E.1 & Appendix E.1: tilted TV bound, Hoeffding concentration, error bounds.
* Corollary E.1 & Appendix E.2: $S_2$ counterexample, identity-augmented
  sharp repair, in-sample bounds, and `IdentDistrib` version.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-! ### Appendix E: Sampled C-SymmPI Objective, Prediction Set, and Tilted Measure -/

/-- The Sampled C-SymmPI empirical objective over $N$ sampled group elements:
$\frac{1}{N}\sum_{i=1}^N \ell_\alpha(t(\mathrm{obs}(\rho(G_i)z)),
\psi(\tilde{\rho}(G_i)V(z))) + \mathcal{R}(t)$. -/
noncomputable def sampledCSymmpiObj {G Z O Ztilde : Type*} {N : ℕ}
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (g_samp : Fin N → G) (z : Z)
    (t : O → ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    (∑ i : Fin N, pinballLoss α (t (obs (ρ (g_samp i) z))) (ψ (ρtilde (g_samp i) (V z)))) + R t

theorem sampledCSymmpiObj_def {G Z O Ztilde : Type*} {N : ℕ}
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (g_samp : Fin N → G) (z : Z) (t : O → ℝ) :
    sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z t =
      (1 / (N : ℝ)) * (∑ i : Fin N,
        pinballLoss α (t (obs (ρ (g_samp i) z))) (ψ (ρtilde (g_samp i) (V z)))) + R t := by
  rw [sampledCSymmpiObj]

/-- The Sampled C-SymmPI prediction set
$T^{\mathrm{C\text{-}SymmPI}}_s(z_{\mathrm{obs}}) = \{z \in \mathcal{Z} :
\psi(V(z)) \le \hat{t}_{\mathrm{samp}, z}(z_{\mathrm{obs}}) \wedge
\mathrm{obs}(z) = z_{\mathrm{obs}}\}$. -/
def sampledCSymmpiSet {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_samp : Z → O → ℝ) (z_obs : O) : Set Z :=
  cSymmpiSet obs V ψ t_samp z_obs

theorem sampledCSymmpiSet_eq_cSymmpiSet {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ) (z_obs : O) :
    sampledCSymmpiSet obs V ψ t_samp z_obs = cSymmpiSet obs V ψ t_samp z_obs := by
  rw [sampledCSymmpiSet]

theorem sampledCSymmpiSet_def {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ) (z_obs : O) :
    sampledCSymmpiSet obs V ψ t_samp z_obs =
      {z : Z | ψ (V z) ≤ t_samp z z_obs ∧ obs z = z_obs} := by
  rw [sampledCSymmpiSet, cSymmpiSet_def]

@[simp, grind =]
theorem mem_sampledCSymmpiSet_iff {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ) (z_obs : O) (z : Z) :
    z ∈ sampledCSymmpiSet obs V ψ t_samp z_obs ↔
      ψ (V z) ≤ t_samp z z_obs ∧ obs z = z_obs := by
  rw [sampledCSymmpiSet_def]; rfl

theorem mem_sampledCSymmpiSet_self_iff {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ) (z : Z) :
    z ∈ sampledCSymmpiSet obs V ψ t_samp (obs z) ↔ ψ (V z) ≤ t_samp z (obs z) := by
  simp only [mem_sampledCSymmpiSet_iff, and_true]

/-- The coverage error $\Delta = \mathbb{E}_Z[f(\mathrm{obs}(Z))
(\mathbf{1}\{Z \in T^{\mathrm{C\text{-}SymmPI}}(\mathrm{obs}(Z))\} - (1 - \alpha))]$. -/
noncomputable def fullCoverageError {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ)
    (α : ℝ) (f : O → ℝ) : ℝ :=
  ∫ z, f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P

theorem fullCoverageError_def {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → O → ℝ)
    (α : ℝ) (f : O → ℝ) :
    fullCoverageError P obs V ψ t_hat α f =
      ∫ z, f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P := by
  rw [fullCoverageError]

/-- The coverage error $\Delta_{\mathrm{samp}} = \mathbb{E}_Z[f(\mathrm{obs}(Z))
(\mathbf{1}\{Z \in T^{\mathrm{C\text{-}SymmPI}}_s(\mathrm{obs}(Z))\} - (1 - \alpha))]$. -/
noncomputable def sampledCoverageError {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ)
    (α : ℝ) (f : O → ℝ) : ℝ :=
  ∫ z, f (obs z) * (covIndicator obs (sampledCSymmpiSet obs V ψ t_samp) z - (1 - α)) ∂P

theorem sampledCoverageError_def {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ)
    (α : ℝ) (f : O → ℝ) :
    sampledCoverageError P obs V ψ t_samp α f =
      ∫ z, f (obs z) * (covIndicator obs (sampledCSymmpiSet obs V ψ t_samp) z - (1 - α)) ∂P := by
  rw [sampledCoverageError]

/-- The full C-SymmPI score residual $\nu(z) = \psi(V(z)) - \hat{t}_z(\mathrm{obs}(z))$. -/
def fullResidual {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (z : Z) : ℝ :=
  ψ (V z) - t_hat z (obs z)

theorem fullResidual_def {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (z : Z) :
    fullResidual obs V ψ t_hat z = ψ (V z) - t_hat z (obs z) := by
  rw [fullResidual]

/-- The Sampled C-SymmPI score residual
$\nu_{\mathrm{samp}}(z) = \psi(V(z)) - \hat{t}_{\mathrm{samp}, z}(\mathrm{obs}(z))$. -/
def sampledResidual {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_samp : Z → O → ℝ) (z : Z) : ℝ :=
  ψ (V z) - t_samp z (obs z)

theorem sampledResidual_def {Z O Ztilde : Type*} (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_samp : Z → O → ℝ) (z : Z) :
    sampledResidual obs V ψ t_samp z = ψ (V z) - t_samp z (obs z) := by
  rw [sampledResidual]

/-- The $f$-tilted probability measure $\mathbb{P}_f$ with density
$d\mathbb{P}_f(z) = \frac{f(\mathrm{obs}(z))}{\mathbb{E}_Z[f(\mathrm{obs}(Z))]} d\mathbb{P}(z)$. -/
noncomputable def tiltedMeasure {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (f : O → ℝ) : Measure Z :=
  (ENNReal.ofReal (∫ z, f (obs z) ∂P))⁻¹ •
    P.withDensity (fun z ↦ ENNReal.ofReal (f (obs z)))

theorem tiltedMeasure_def {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (f : O → ℝ) :
    tiltedMeasure P obs f =
      (ENNReal.ofReal (∫ z, f (obs z) ∂P))⁻¹ •
        P.withDensity (fun z ↦ ENNReal.ofReal (f (obs z))) := by
  rw [tiltedMeasure]

/-- Real-valued measure under $\mathbb{P}_f$:
$\mathbb{P}_f(S) = \frac{\int_S f(\mathrm{obs}(z))\,d\mathbb{P}(z)}
{\int_{\mathcal{Z}} f(\mathrm{obs}(z))\,d\mathbb{P}(z)}$. -/
theorem tiltedMeasure_real_apply {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) {f : O → ℝ} (hf_nonneg : ∀ o : O, 0 ≤ f o)
    (hf_int : Integrable (fun z ↦ f (obs z)) P) {S : Set Z} (hS : MeasurableSet S) :
    (tiltedMeasure P obs f).real S = (∫ z in S, f (obs z) ∂P) / (∫ z, f (obs z) ∂P) := by
  have hmean_nonneg : 0 ≤ ∫ z, f (obs z) ∂P := integral_nonneg fun z ↦ hf_nonneg (obs z)
  have hS_nonneg : 0 ≤ ∫ z in S, f (obs z) ∂P := integral_nonneg fun z ↦ hf_nonneg (obs z)
  have hae : 0 ≤ᵐ[P.restrict S] fun z ↦ f (obs z) :=
    Eventually.of_forall fun z ↦ hf_nonneg (obs z)
  rw [measureReal_def, tiltedMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn hae]
  by_cases hzero : ∫ z, f (obs z) ∂P = 0
  · have hS_le : ∫ z in S, f (obs z) ∂P ≤ ∫ z, f (obs z) ∂P :=
      setIntegral_le_integral hf_int (Eventually.of_forall fun z ↦ hf_nonneg (obs z))
    have hS_zero : ∫ z in S, f (obs z) ∂P = 0 := le_antisymm (hS_le.trans hzero.le) hS_nonneg
    simp [hzero, hS_zero]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hmean_nonneg,
      ENNReal.toReal_ofReal hS_nonneg, inv_mul_eq_div]

/-- For non-negative integrable $f$ with $\mathbb{E}_Z[f(\mathrm{obs}(Z))] > 0$,
`tiltedMeasure P obs f` is a probability measure on $\mathcal{Z}$. -/
theorem isProbabilityMeasure_tiltedMeasure {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) {f : O → ℝ} (hf_nonneg : ∀ o : O, 0 ≤ f o)
    (hf_int : Integrable (fun z ↦ f (obs z)) P) (hpos : 0 < ∫ z, f (obs z) ∂P) :
    IsProbabilityMeasure (tiltedMeasure P obs f) := by
  constructor
  have hae : 0 ≤ᵐ[P] fun z ↦ f (obs z) := Eventually.of_forall fun z ↦ hf_nonneg (obs z)
  rw [tiltedMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hf_int hae]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- The tilted total variation distance between score residuals $\nu_1, \nu_2 : \mathcal{Z} \to
\mathbb{R}$: $\mathrm{TV}_f(\nu_1(Z), \nu_2(Z)) = \sup_{A \in \mathcal{B}(\mathbb{R})}
|\mathbb{P}_f(\nu_1(Z) \in A) - \mathbb{P}_f(\nu_2(Z) \in A)|$. -/
noncomputable def tiltedTVDist {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (f : O → ℝ) (ν₁ ν₂ : Z → ℝ) : ℝ :=
  ⨆ (A : Set ℝ) (_ : MeasurableSet A),
    |(tiltedMeasure P obs f).real (ν₁ ⁻¹' A) - (tiltedMeasure P obs f).real (ν₂ ⁻¹' A)|

theorem tiltedTVDist_def {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (f : O → ℝ) (ν₁ ν₂ : Z → ℝ) :
    tiltedTVDist P obs f ν₁ ν₂ =
      ⨆ (A : Set ℝ) (_ : MeasurableSet A),
        |(tiltedMeasure P obs f).real (ν₁ ⁻¹' A) - (tiltedMeasure P obs f).real (ν₂ ⁻¹' A)| := by
  rw [tiltedTVDist]

/-- Eventwise bound $|\mathbb{P}_f(\nu_1(Z) \in A) - \mathbb{P}_f(\nu_2(Z) \in A)| \le
\mathrm{TV}_f(\nu_1(Z), \nu_2(Z))$ for any Borel measurable set $A \subseteq \mathbb{R}$. -/
theorem abs_tiltedMeasure_preimage_sub_le_tiltedTVDist {Z O : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) {f : O → ℝ} (hf_nonneg : ∀ o : O, 0 ≤ f o)
    (hf_int : Integrable (fun z ↦ f (obs z)) P) (hpos : 0 < ∫ z, f (obs z) ∂P)
    (ν₁ ν₂ : Z → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    |(tiltedMeasure P obs f).real (ν₁ ⁻¹' A) - (tiltedMeasure P obs f).real (ν₂ ⁻¹' A)| ≤
      tiltedTVDist P obs f ν₁ ν₂ := by
  have : IsProbabilityMeasure (tiltedMeasure P obs f) :=
    isProbabilityMeasure_tiltedMeasure P obs hf_nonneg hf_int hpos
  have hbd (E : Set Z) :
      0 ≤ (tiltedMeasure P obs f).real E ∧ (tiltedMeasure P obs f).real E ≤ 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans (by simp)⟩
  have hbdd :
      BddAbove (Set.range fun B : Set ℝ ↦
        ⨆ (_ : MeasurableSet B),
          |(tiltedMeasure P obs f).real (ν₁ ⁻¹' B) -
            (tiltedMeasure P obs f).real (ν₂ ⁻¹' B)|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨B, rfl⟩
    by_cases hB : MeasurableSet B
    · simp only [hB, ciSup_unique]
      have h1 := hbd (ν₁ ⁻¹' B)
      have h2 := hbd (ν₂ ⁻¹' B)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [hB]
  calc |(tiltedMeasure P obs f).real (ν₁ ⁻¹' A) - (tiltedMeasure P obs f).real (ν₂ ⁻¹' A)|
      = ⨆ (_ : MeasurableSet A),
          |(tiltedMeasure P obs f).real (ν₁ ⁻¹' A) -
            (tiltedMeasure P obs f).real (ν₂ ⁻¹' A)| := by simp [hA]
    _ ≤ tiltedTVDist P obs f ν₁ ν₂ := by rw [tiltedTVDist_def]; exact le_ciSup hbdd A

/-! ### Theorem E.1: Tilted TV Bound and Two-Sided Hoeffding Concentration -/

/-- Exact tilted-measure representation: $\Delta - \Delta_{\mathrm{samp}} =
\mathbb{E}_Z[f(\mathrm{obs}(Z))]
(\mathbb{P}_f(\nu_{\mathrm{samp}}(Z) > 0) - \mathbb{P}_f(\nu(Z) > 0))$. -/
theorem fullCoverageError_sub_sampledCoverageError_eq_tiltedMeasure
    {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat t_samp : Z → O → ℝ) (α : ℝ) {f : O → ℝ}
    (hf_nonneg : ∀ o : O, 0 ≤ f o) (hf_int : Integrable (fun z ↦ f (obs z)) P)
    (hpos : 0 < ∫ z, f (obs z) ∂P)
    (hfull_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hsamp_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (sampledCSymmpiSet obs V ψ t_samp) z - (1 - α))) P)
    (hν_full : MeasurableSet {z : Z | 0 < fullResidual obs V ψ t_hat z})
    (hν_samp : MeasurableSet {z : Z | 0 < sampledResidual obs V ψ t_samp z}) :
    fullCoverageError P obs V ψ t_hat α f - sampledCoverageError P obs V ψ t_samp α f =
      (∫ z, f (obs z) ∂P) *
        ((tiltedMeasure P obs f).real (sampledResidual obs V ψ t_samp ⁻¹' Set.Ioi 0) -
          (tiltedMeasure P obs f).real (fullResidual obs V ψ t_hat ⁻¹' Set.Ioi 0)) := by
  rw [fullCoverageError_def, sampledCoverageError_def, ← integral_sub hfull_int hsamp_int]
  let S_full : Set Z := {z : Z | 0 < fullResidual obs V ψ t_hat z}
  let S_samp : Set Z := {z : Z | 0 < sampledResidual obs V ψ t_samp z}
  have hpt :
      (fun z : Z ↦
        f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) -
          f (obs z) * (covIndicator obs (sampledCSymmpiSet obs V ψ t_samp) z - (1 - α))) =
        fun z : Z ↦
          S_samp.indicator (fun z' ↦ f (obs z')) z -
            S_full.indicator (fun z' ↦ f (obs z')) z := by
    ext z
    rw [show sampledCSymmpiSet obs V ψ t_samp = cSymmpiSet obs V ψ t_samp from
        funext (sampledCSymmpiSet_eq_cSymmpiSet obs V ψ t_samp),
      covIndicator_cSymmpiSet_sub_eq, covIndicator_cSymmpiSet_sub_eq]
    have h1 : (t_hat z (obs z) < ψ (V z)) ↔ z ∈ S_full := by
      simp [S_full, fullResidual_def, sub_pos]
    have h2 : (t_samp z (obs z) < ψ (V z)) ↔ z ∈ S_samp := by
      simp [S_samp, sampledResidual_def, sub_pos]
    by_cases hz1 : z ∈ S_full <;> by_cases hz2 : z ∈ S_samp <;>
      simp [h1, h2, hz1, hz2, Set.indicator_of_mem, Set.indicator_of_notMem] <;> ring
  rw [hpt,
    integral_sub (hf_int.integrableOn.integrable_indicator hν_samp)
      (hf_int.integrableOn.integrable_indicator hν_full),
    integral_indicator hν_samp, integral_indicator hν_full]
  change (∫ z in S_samp, f (obs z) ∂P) - ∫ z in S_full, f (obs z) ∂P =
    (∫ z, f (obs z) ∂P) *
      ((tiltedMeasure P obs f).real S_samp - (tiltedMeasure P obs f).real S_full)
  rw [tiltedMeasure_real_apply P obs hf_nonneg hf_int hν_samp,
    tiltedMeasure_real_apply P obs hf_nonneg hf_int hν_full,
    mul_sub, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

/-- Exact tilted TV bound $|\Delta - \Delta_{\mathrm{samp}}| \le
\mathbb{E}_Z[f(\mathrm{obs}(Z))] \mathrm{TV}_f(\nu(Z), \nu_{\mathrm{samp}}(Z))$. -/
theorem abs_fullCoverageError_sub_sampledCoverageError_le_tiltedTVDist
    {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat t_samp : Z → O → ℝ) (α : ℝ) {f : O → ℝ}
    (hf_nonneg : ∀ o : O, 0 ≤ f o) (hf_int : Integrable (fun z ↦ f (obs z)) P)
    (hpos : 0 < ∫ z, f (obs z) ∂P)
    (hfull_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hsamp_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (sampledCSymmpiSet obs V ψ t_samp) z - (1 - α))) P)
    (hν_full : MeasurableSet {z : Z | 0 < fullResidual obs V ψ t_hat z})
    (hν_samp : MeasurableSet {z : Z | 0 < sampledResidual obs V ψ t_samp z}) :
    |fullCoverageError P obs V ψ t_hat α f - sampledCoverageError P obs V ψ t_samp α f| ≤
      (∫ z, f (obs z) ∂P) *
        tiltedTVDist P obs f (fullResidual obs V ψ t_hat) (sampledResidual obs V ψ t_samp) := by
  rw [fullCoverageError_sub_sampledCoverageError_eq_tiltedMeasure P obs V ψ t_hat t_samp α
    hf_nonneg hf_int hpos hfull_int hsamp_int hν_full hν_samp,
    abs_mul, abs_of_pos hpos, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (abs_tiltedMeasure_preimage_sub_le_tiltedTVDist P obs hf_nonneg hf_int hpos
      (fullResidual obs V ψ t_hat) (sampledResidual obs V ψ t_samp) measurableSet_Ioi)
    hpos.le

/-- Deterministic Theorem E.1 approximation bound:
$|\Delta - \Delta_{\mathrm{samp}}| \le B_f \sqrt{\frac{8 \log(2 / \delta)}{N}} +
\mathbb{E}_Z[f(\mathrm{obs}(Z))] \mathrm{TV}_f(\nu(Z), \nu_{\mathrm{samp}}(Z))$. -/
theorem sampledCSymmpi_error_diff_bound
    {Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat t_samp : Z → O → ℝ) (α : ℝ) {f : O → ℝ}
    (hf_nonneg : ∀ o : O, 0 ≤ f o) (hf_int : Integrable (fun z ↦ f (obs z)) P)
    (hpos : 0 < ∫ z, f (obs z) ∂P)
    (hfull_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hsamp_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (sampledCSymmpiSet obs V ψ t_samp) z - (1 - α))) P)
    (hν_full : MeasurableSet {z : Z | 0 < fullResidual obs V ψ t_hat z})
    (hν_samp : MeasurableSet {z : Z | 0 < sampledResidual obs V ψ t_samp z})
    {Bf : ℝ} (hBf : 0 ≤ Bf) (N : ℕ) (δ : ℝ) :
    |fullCoverageError P obs V ψ t_hat α f - sampledCoverageError P obs V ψ t_samp α f| ≤
      Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) +
        (∫ z, f (obs z) ∂P) *
          tiltedTVDist P obs f (fullResidual obs V ψ t_hat) (sampledResidual obs V ψ t_samp) := by
  have h1 := abs_fullCoverageError_sub_sampledCoverageError_le_tiltedTVDist
    P obs V ψ t_hat t_samp α hf_nonneg hf_int hpos hfull_int hsamp_int hν_full hν_samp
  have h2 : 0 ≤ Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) :=
    mul_nonneg hBf (Real.sqrt_nonneg _)
  linarith

private theorem integrable_comp_invariant {G Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {ρ : G → Z → Z} (hdist : IsDistInvariant ρ P) (g : G) (hρ : AEMeasurable (ρ g) P)
    {F : Z → ℝ} (hF : Integrable F P) :
    Integrable (fun z ↦ F (ρ g z)) P := by
  have hmap : Integrable F (Measure.map (ρ g) P) := by
    rwa [(isDistInvariant_def ρ P).mp hdist g]
  exact hmap.comp_aemeasurable hρ

/-- Pointwise bound $|\varphi(g)| \le 2 B_f$ on the group-indexed expected residual for
$0 \le f \le B_f$ and $0 \le \alpha \le 1$. -/
theorem abs_group_expected_residual_le {G Z O Ztilde : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (ρ : G → Z → Z) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (t_samp : Z → O → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : O → ℝ} {Bf : ℝ} (hf_nonneg : ∀ o : O, 0 ≤ f o) (hBf : ∀ o : O, f o ≤ Bf) (g : G)
    (hint : Integrable (fun z ↦ f (obs (ρ g z)) *
      (α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0)) P) :
    |∫ z, f (obs (ρ g z)) *
        (α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0) ∂P| ≤ 2 * Bf := by
  obtain ⟨z₀⟩ : Nonempty Z := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hBf_nonneg : 0 ≤ Bf := (hf_nonneg (obs z₀)).trans (hBf (obs z₀))
  have hpt : ∀ z : Z, |f (obs (ρ g z)) *
      (α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0)| ≤ 2 * Bf := by
    intro z
    rw [abs_mul, abs_of_nonneg (hf_nonneg (obs (ρ g z)))]
    have h1 : |α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0| ≤ 2 := by
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc f (obs (ρ g z)) * |α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0|
        ≤ Bf * 2 := mul_le_mul (hBf _) h1 (abs_nonneg _) hBf_nonneg
      _ = 2 * Bf := mul_comm _ _
  calc |∫ z, f (obs (ρ g z)) *
          (α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0) ∂P|
      ≤ ∫ z, |f (obs (ρ g z)) *
          (α - if t_samp z (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0)| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Z, (2 * Bf) ∂P := integral_mono hint.norm (integrable_const _) hpt
    _ = 2 * Bf := by simp

/-- One-sided Hoeffding bound for the average of $N$ independent variables bounded in
$[-2 B_f, 2 B_f]$:
$\mathbb{P}\left(\frac{1}{N}\sum_{i=1}^N (X_i - \mathbb{E}[X_i]) \ge \varepsilon\right) \le
\exp\left(-\frac{N \varepsilon^2}{8 B_f^2}\right)$. -/
theorem hoeffding_sample_avg_one_sided_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N, AEMeasurable (X i) μ)
    {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hbdd : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-(2 * Bf)) (2 * Bf))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)} ≤
      Real.exp (-(N : ℝ) * ε ^ 2 / (8 * Bf ^ 2)) := by
  let Y : Fin N → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  let c : ℝ≥0 := (‖(2 * Bf) - -(2 * Bf)‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = 4 * Bf ^ 2 := by
    change ((‖(2 * Bf) - -(2 * Bf)‖ / 2) ^ 2 : ℝ) = 4 * Bf ^ 2
    rw [show (2 * Bf) - -(2 * Bf) = 4 * Bf by ring, Real.norm_of_nonneg (by positivity)]; ring
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasSubgaussianMGF (Y i) c μ :=
    fun i _ ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbdd i)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hset : {ω | ε ≤ (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω} =
      {ω | (N : ℝ) * ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, one_div]
    rw [← div_eq_inv_mul, le_div_iff₀' hN_pos]
  rw [hset]
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
    (mul_nonneg hN_pos.le hε)).trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, hc_coe]
  by_cases hBf0 : Bf = 0
  · subst hBf0; simp
  · have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp [hN_ne, hBf0]; ring

/-- Two-sided Hoeffding bound for the average of $N$ independent variables bounded in
$[-2 B_f, 2 B_f]$:
$\mathbb{P}\left(\left|\frac{1}{N}\sum_{i=1}^N (X_i - \mathbb{E}[X_i])\right| \ge
\varepsilon\right) \le 2 \exp\left(-\frac{N \varepsilon^2}{8 B_f^2}\right)$. -/
theorem hoeffding_sample_avg_two_sided_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N, AEMeasurable (X i) μ)
    {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hbdd : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-(2 * Bf)) (2 * Bf))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (8 * Bf ^ 2)) := by
  have hpos := hoeffding_sample_avg_one_sided_le μ hN hindep hmeas hBf hbdd hε
  have hneg_indep : iIndepFun (fun i ω ↦ -(X i ω)) μ :=
    hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hneg := hoeffding_sample_avg_one_sided_le μ hN hneg_indep (fun i ↦ (hmeas i).neg) hBf
    (fun i ↦ by filter_upwards [hbdd i] with ω hω; exact ⟨by linarith [hω.2], by linarith [hω.1]⟩)
    hε
  have hneg_set :
      {ω | ε ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (-X i ω - ∫ ω', -X i ω' ∂μ)} =
        {ω | ε ≤ -((1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, integral_neg]
    have heq : (1 / (N : ℝ)) * ∑ i : Fin N, (-X i ω - -∫ ω', X i ω' ∂μ) =
        -((1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [heq]
  rw [hneg_set] at hneg
  have hunion :
      {ω | ε ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)|} ⊆
        {ω | ε ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)} ∪
          {ω | ε ≤ -((1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ))} := by
    intro ω hω
    rcases le_abs'.mp (Set.mem_ofPred_eq.mp hω) with h | h
    · exact Or.inr (Set.mem_ofPred_eq.mpr (by linarith))
    · exact Or.inl (Set.mem_ofPred_eq.mpr h)
  calc μ.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)|}
      ≤ μ.real ({ω | ε ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)} ∪
          {ω | ε ≤ -((1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ))}) :=
        measureReal_mono hunion
    _ ≤ μ.real _ + μ.real _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hpos hneg
    _ = 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (8 * Bf ^ 2)) := (two_mul _).symm

/-- Two-sided Hoeffding tail bound for i.i.d. group-averaged observables $|\varphi(G_i)| \le
2 B_f$:
$\mathbb{P}_G\left(\left|\frac{1}{N}\sum_{i=1}^N \varphi(G_i) - \mathbb{E}_U[\varphi]\right|
> B_f \sqrt{\frac{8 \log(2 / \delta)}{N}}\right) \le \delta$. -/
theorem hoeffding_group_sample_avg_le {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (P_G : Measure Ω) [IsProbabilityMeasure P_G] (U : Measure G) {N : ℕ} (hN : 0 < N)
    (G_samp : Fin N → Ω → G) (hG_indep : iIndepFun G_samp P_G)
    (hG_meas : ∀ i : Fin N, AEMeasurable (G_samp i) P_G)
    (hG_law : ∀ i : Fin N, Measure.map (G_samp i) P_G = U)
    (φ : G → ℝ) (hφ_meas : Measurable φ) {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hφ_bdd : ∀ g : G, |φ g| ≤ 2 * Bf) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    P_G.real {ω | Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) <
        |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U|} ≤ δ := by
  let X : Fin N → Ω → ℝ := fun i ω ↦ φ (G_samp i ω)
  have hX_indep : iIndepFun X P_G := hG_indep.comp (fun _ ↦ φ) fun _ ↦ hφ_meas
  have hX_meas : ∀ i : Fin N, AEMeasurable (X i) P_G := fun i ↦
    hφ_meas.aemeasurable.comp_aemeasurable (hG_meas i)
  have hX_int : ∀ i : Fin N, ∫ ω', X i ω' ∂P_G = ∫ g, φ g ∂U := fun i ↦ by
    have hmap :=
      integral_map (hG_meas i) (hφ_meas.aestronglyMeasurable (μ := Measure.map (G_samp i) P_G))
    rw [hG_law i] at hmap; exact hmap.symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have havg_eq : ∀ ω : Ω,
      (1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂P_G) =
        (1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U := fun ω ↦ by
    simp_rw [hX_int, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    dsimp [X]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp [hN_ne]
  by_cases hBf0 : Bf = 0
  · subst hBf0
    simp only [zero_mul, mul_zero, abs_le] at hφ_bdd ⊢
    have hφ0 : ∀ g : G, φ g = 0 := fun g ↦ by linarith [hφ_bdd g]
    have hset0 : {ω : Ω | (0 : ℝ) <
        |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U|} = ∅ := by
      ext ω; simp [hφ0]
    rw [hset0, measureReal_empty]; exact hδ₀.le
  · have hBf_pos : 0 < Bf := lt_of_le_of_ne hBf (Ne.symm hBf0)
    have hX_bdd : ∀ i : Fin N, ∀ᵐ ω ∂P_G, X i ω ∈ Set.Icc (-(2 * Bf)) (2 * Bf) := fun i ↦
      Eventually.of_forall fun ω ↦ abs_le.mp (hφ_bdd (G_samp i ω))
    have hlog_nonneg : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    let ε : ℝ := Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ))
    have hε_nonneg : 0 ≤ ε := mul_nonneg hBf (Real.sqrt_nonneg _)
    have hbound := hoeffding_sample_avg_two_sided_le P_G hN hX_indep hX_meas hBf hX_bdd hε_nonneg
    simp_rw [havg_eq] at hbound
    have hsq : ε ^ 2 = Bf ^ 2 * (8 * Real.log (2 / δ) / (N : ℝ)) := by
      dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hexp_arg : -(N : ℝ) * ε ^ 2 / (8 * Bf ^ 2) = Real.log (δ / 2) := by
      rw [hsq, ← show -Real.log (2 / δ) = Real.log (δ / 2) by rw [← Real.log_inv, inv_div]]
      field_simp [hN_pos.ne', hBf_pos.ne']
    have hexp_eq : 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (8 * Bf ^ 2)) = δ := by
      rw [hexp_arg, Real.exp_log (by positivity)]; ring
    exact (measureReal_mono fun _ hω ↦ Set.mem_ofPred_eq.mpr
      (Set.mem_ofPred_eq.mp hω).le).trans (hbound.trans_eq hexp_eq)

/-- High-probability two-sided Hoeffding bound:
$1 - \delta \le \mathbb{P}_G\left(\left|\frac{1}{N}\sum_{i=1}^N \varphi(G_i) -
\mathbb{E}_U[\varphi]\right| \le B_f \sqrt{\frac{8 \log(2 / \delta)}{N}}\right)$. -/
theorem hoeffding_group_sample_avg_high_prob {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (P_G : Measure Ω) [IsProbabilityMeasure P_G] (U : Measure G) {N : ℕ} (hN : 0 < N)
    (G_samp : Fin N → Ω → G) (hG_indep : iIndepFun G_samp P_G)
    (hG_meas : ∀ i : Fin N, AEMeasurable (G_samp i) P_G)
    (hG_law : ∀ i : Fin N, Measure.map (G_samp i) P_G = U)
    (φ : G → ℝ) (hφ_meas : Measurable φ) {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hφ_bdd : ∀ g : G, |φ g| ≤ 2 * Bf) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ P_G.real {ω | |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U| ≤
        Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ))} := by
  let ε : ℝ := Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ))
  have htail := hoeffding_group_sample_avg_le P_G U hN G_samp hG_indep hG_meas hG_law φ hφ_meas hBf
    hφ_bdd hδ₀ hδ₁
  have hdiff_meas :
      AEMeasurable (fun ω ↦ |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U|) P_G :=
    continuous_abs.measurable.comp_aemeasurable
      (((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        hφ_meas.aemeasurable.comp_aemeasurable (hG_meas i)).const_mul _).sub_const _)
  have hcompl : {ω | |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U| ≤ ε} =
      {ω | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) - ∫ g, φ g ∂U|}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, measureReal_compl₀ (nullMeasurableSet_lt aemeasurable_const hdiff_meas),
    probReal_univ]
  linarith

/-- High-probability statement of Theorem E.1:
$1 - \delta \le \mathbb{P}_G\left(|\Delta - \Delta_{\mathrm{samp}}(\omega)| \le
B_f \sqrt{\frac{8\log(2/\delta)}{N}} +
\mathbb{E}_Z[f(\mathrm{obs}(Z))] \mathrm{TV}_f(\nu(Z), \nu_{\mathrm{samp}}(\omega)(Z))\right)$. -/
theorem sampledCSymmpi_high_prob_error_diff_bound
    {Ω Z O Ztilde : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P_G : Measure Ω) [IsProbabilityMeasure P_G] (P : Measure Z) [IsProbabilityMeasure P]
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (t_samp : Ω → Z → O → ℝ) (α : ℝ) {f : O → ℝ}
    (hf_nonneg : ∀ o : O, 0 ≤ f o) (hf_int : Integrable (fun z ↦ f (obs z)) P)
    (hpos : 0 < ∫ z, f (obs z) ∂P)
    (hfull_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hsamp_int : ∀ ω : Ω, Integrable
      (fun z ↦ f (obs z) *
        (covIndicator obs (sampledCSymmpiSet obs V ψ (t_samp ω)) z - (1 - α))) P)
    (hν_full : MeasurableSet {z : Z | 0 < fullResidual obs V ψ t_hat z})
    (hν_samp : ∀ ω : Ω, MeasurableSet {z : Z | 0 < sampledResidual obs V ψ (t_samp ω) z})
    {Bf : ℝ} (hBf : ∀ o : O, f o ≤ Bf) (N : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) :
    1 - δ ≤ P_G.real {ω : Ω |
      |fullCoverageError P obs V ψ t_hat α f -
          sampledCoverageError P obs V ψ (t_samp ω) α f| ≤
        Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) +
          (∫ z, f (obs z) ∂P) *
            tiltedTVDist P obs f (fullResidual obs V ψ t_hat)
              (sampledResidual obs V ψ (t_samp ω))} := by
  obtain ⟨z₀⟩ : Nonempty Z := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hBf_nonneg : 0 ≤ Bf := (hf_nonneg (obs z₀)).trans (hBf (obs z₀))
  have huniv : {ω : Ω |
      |fullCoverageError P obs V ψ t_hat α f -
          sampledCoverageError P obs V ψ (t_samp ω) α f| ≤
        Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) +
          (∫ z, f (obs z) ∂P) *
            tiltedTVDist P obs f (fullResidual obs V ψ t_hat)
              (sampledResidual obs V ψ (t_samp ω))} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦
      sampledCSymmpi_error_diff_bound P obs V ψ t_hat (t_samp ω) α hf_nonneg hf_int hpos
        hfull_int (hsamp_int ω) hν_full (hν_samp ω) hBf_nonneg N δ
  rw [huniv, probReal_univ]; linarith

/-- Hoeffding + tilted-TV high-probability decomposition matching the proof of Theorem E.1:
$1 - \delta \le \mathbb{P}_G\left(\left|\Delta - \frac{1}{N}\sum_{i=1}^N \varphi(G_i)\right|
\le B_f \sqrt{\frac{8\log(2/\delta)}{N}} +
\mathbb{E}_Z[f(\mathrm{obs}(Z))]\mathrm{TV}_f(\nu(Z), \nu_{\mathrm{samp}}(Z))\right)$. -/
theorem sampledCSymmpi_empiricalAvg_high_prob_error_diff_bound
    {Ω G Z O Ztilde : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Z]
    (P_G : Measure Ω) [IsProbabilityMeasure P_G]
    (U : Measure G) [IsProbabilityMeasure U]
    (P : Measure Z) [IsProbabilityMeasure P]
    (ρ : G → Z → Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (t_samp : O → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : O → ℝ} (hf_nonneg : ∀ o : O, 0 ≤ f o) (hf_int : Integrable (fun z ↦ f (obs z)) P)
    (hpos : 0 < ∫ z, f (obs z) ∂P) {Bf : ℝ} (hBf : ∀ o : O, f o ≤ Bf)
    (hdist : IsDistInvariant ρ P) (hρ_meas : ∀ g : G, AEMeasurable (ρ g) P)
    (hfull_int : Integrable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hsamp_int : Integrable (fun z ↦ f (obs z) *
      (covIndicator obs (sampledCSymmpiSet obs V ψ (fun _ ↦ t_samp)) z - (1 - α))) P)
    (hν_full : MeasurableSet {z : Z | 0 < fullResidual obs V ψ t_hat z})
    (hν_samp : MeasurableSet {z : Z | 0 < sampledResidual obs V ψ (fun _ ↦ t_samp) z})
    {N : ℕ} (hN : 0 < N) (G_samp : Fin N → Ω → G) (hG_indep : iIndepFun G_samp P_G)
    (hG_meas : ∀ i : Fin N, AEMeasurable (G_samp i) P_G)
    (hG_law : ∀ i : Fin N, Measure.map (G_samp i) P_G = U)
    (hφ_meas : Measurable fun g : G ↦ ∫ z, f (obs (ρ g z)) *
      (α - if t_samp (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0) ∂P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let φ : G → ℝ := fun g ↦ ∫ z, f (obs (ρ g z)) *
      (α - if t_samp (obs (ρ g z)) < ψ (V (ρ g z)) then (1 : ℝ) else 0) ∂P
    1 - δ ≤ P_G.real {ω : Ω |
      |fullCoverageError P obs V ψ t_hat α f - (1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω)| ≤
        Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) +
          (∫ z, f (obs z) ∂P) * tiltedTVDist P obs f (fullResidual obs V ψ t_hat)
            (sampledResidual obs V ψ (fun _ ↦ t_samp))} := by
  intro φ
  obtain ⟨z₀⟩ : Nonempty Z := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hBf_nonneg : 0 ≤ Bf := (hf_nonneg (obs z₀)).trans (hBf (obs z₀))
  have hsamp_res_eq :
      (fun z : Z ↦ f (obs z) * (α - if t_samp (obs z) < ψ (V z) then (1 : ℝ) else 0)) =
        fun z : Z ↦ f (obs z) *
          (covIndicator obs (sampledCSymmpiSet obs V ψ (fun _ ↦ t_samp)) z - (1 - α)) := by
    ext z
    rw [show sampledCSymmpiSet obs V ψ (fun _ ↦ t_samp) = cSymmpiSet obs V ψ (fun _ ↦ t_samp)
        from funext (sampledCSymmpiSet_eq_cSymmpiSet obs V ψ (fun _ ↦ t_samp)),
      covIndicator_cSymmpiSet_sub_eq]
  have hsamp_res_int :
      Integrable (fun z ↦ f (obs z) * (α - if t_samp (obs z) < ψ (V z) then (1 : ℝ) else 0)) P :=
    by rwa [hsamp_res_eq]
  have hφ_eq : ∀ g : G, φ g = sampledCoverageError P obs V ψ (fun _ ↦ t_samp) α f := fun g ↦ by
    dsimp [φ]
    rw [hdist.integral_comp g (hρ_meas g) hsamp_res_int.aestronglyMeasurable, hsamp_res_eq,
      sampledCoverageError_def]
  have hφ_bdd : ∀ g : G, |φ g| ≤ 2 * Bf := fun g ↦
    abs_group_expected_residual_le P ρ obs V ψ (fun _ ↦ t_samp) hα₀ hα₁ hf_nonneg hBf g
      (integrable_comp_invariant hdist g (hρ_meas g) hsamp_res_int)
  have hmean : ∫ g, φ g ∂U = sampledCoverageError P obs V ψ (fun _ ↦ t_samp) α f := by
    simp_rw [hφ_eq]; simp [integral_const]
  have hhoeff := hoeffding_group_sample_avg_high_prob P_G U hN G_samp hG_indep hG_meas hG_law
    φ hφ_meas hBf_nonneg hφ_bdd hδ₀ hδ₁
  have htv := abs_fullCoverageError_sub_sampledCoverageError_le_tiltedTVDist P obs V ψ t_hat
    (fun _ ↦ t_samp) α hf_nonneg hf_int hpos hfull_int hsamp_int hν_full hν_samp
  refine hhoeff.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [hmean] at hω
  change |(1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω) -
      sampledCoverageError P obs V ψ (fun _ ↦ t_samp) α f| ≤
    Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) at hω
  change |fullCoverageError P obs V ψ t_hat α f - (1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω)| ≤
    Bf * Real.sqrt (8 * Real.log (2 / δ) / (N : ℝ)) + (∫ z, f (obs z) ∂P) *
      tiltedTVDist P obs f (fullResidual obs V ψ t_hat)
        (sampledResidual obs V ψ (fun _ ↦ t_samp))
  have htri := abs_sub_le (fullCoverageError P obs V ψ t_hat α f)
    (sampledCoverageError P obs V ψ (fun _ ↦ t_samp) α f)
    ((1 / (N : ℝ)) * ∑ i : Fin N, φ (G_samp i ω))
  rw [abs_sub_comm (sampledCoverageError P obs V ψ (fun _ ↦ t_samp) α f)] at htri
  linarith

/-! ### Corollary E.1: In-Sample Bounds, IdentDistrib Coverage, and Identity-Augmented Repair -/

/-- Pointwise deterministic in-sample coverage error bound for Sampled C-SymmPI. -/
theorem sampledCSymmpi_pointwise_inSample_error_le {G Z O Ztilde : Type*} {N : ℕ}
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (g_samp : Fin N → G) (z : Z) (t_samp : O → ℝ) (f : O → ℝ)
    (hopt : ∀ ε : ℝ, sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z t_samp ≤
      sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z (t_samp + ε • f)) :
    |(1 / (N : ℝ)) * (∑ i : Fin N, f (obs (ρ (g_samp i) z)) *
          (α - if t_samp (obs (ρ (g_samp i) z)) < ψ (ρtilde (g_samp i) (V z)) then 1 else 0)) +
        dirDeriv R t_samp f| ≤
      (1 / (N : ℝ)) * (∑ i : Fin N,
        if ψ (ρtilde (g_samp i) (V z)) = t_samp (obs (ρ (g_samp i) z)) then
          |f (obs (ρ (g_samp i) z))| else 0) := by
  let w : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
  have hopt' : ∀ ε : ℝ,
      (∑ i : Fin N, w i *
          pinballLoss α (t_samp (obs (ρ (g_samp i) z))) (ψ (ρtilde (g_samp i) (V z)))) +
        R t_samp ≤
      (∑ i : Fin N, w i *
          pinballLoss α (t_samp (obs (ρ (g_samp i) z)) + ε * f (obs (ρ (g_samp i) z)))
            (ψ (ρtilde (g_samp i) (V z)))) + R (t_samp + ε • f) := fun ε ↦ by
    have h := hopt ε
    rw [sampledCSymmpiObj_def, sampledCSymmpiObj_def] at h
    simpa [w, Finset.mul_sum] using h
  simpa [w, Finset.mul_sum] using
    abs_sum_pinball_first_order_add_dirDeriv_le (fun _ ↦ by dsimp [w]; positivity)
      (fun i ↦ obs (ρ (g_samp i) z)) (fun i ↦ ψ (ρtilde (g_samp i) (V z)))
      (hR.hasDirectionalDeriv t_samp f) hopt'

/-- In-sample near-conditional coverage guarantee for Sampled C-SymmPI averaged over any joint
distribution $P_{\mathrm{joint}}$ of $(Z, G_{1:N})$. -/
theorem sampledCSymmpi_inSample_coverage {G Z O Ztilde : Type*} {N : ℕ}
    [MeasurableSpace Z] [MeasurableSpace G] (P_joint : Measure (Z × (Fin N → G)))
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (t_samp : Z → (Fin N → G) → O → ℝ) (f : O → ℝ)
    (hopt : ∀ z : Z, ∀ g_samp : Fin N → G, ∀ ε : ℝ,
      sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z (t_samp z g_samp) ≤
        sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z (t_samp z g_samp + ε • f))
    (hres_int : Integrable (fun p : Z × (Fin N → G) ↦
      (1 / (N : ℝ)) * ∑ i : Fin N, f (obs (ρ (p.2 i) p.1)) *
        (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
          ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0)) P_joint)
    (hdir_int : Integrable (fun p : Z × (Fin N → G) ↦ dirDeriv R (t_samp p.1 p.2) f) P_joint)
    (hitp_int : Integrable (fun p : Z × (Fin N → G) ↦
      (1 / (N : ℝ)) * ∑ i : Fin N,
        if ψ (ρtilde (p.2 i) (V p.1)) = t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) then
          |f (obs (ρ (p.2 i) p.1))| else 0) P_joint) :
    |∫ p, (1 / (N : ℝ)) * ∑ i : Fin N, f (obs (ρ (p.2 i) p.1)) *
        (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
          ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0) ∂P_joint| ≤
      |∫ p, dirDeriv R (t_samp p.1 p.2) f ∂P_joint| +
        ∫ p, (1 / (N : ℝ)) * ∑ i : Fin N,
          if ψ (ρtilde (p.2 i) (V p.1)) = t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) then
            |f (obs (ρ (p.2 i) p.1))| else 0 ∂P_joint := by
  have hsum_bound :
      |(∫ p, (1 / (N : ℝ)) * ∑ i : Fin N, f (obs (ρ (p.2 i) p.1)) *
          (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
            ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0) ∂P_joint) +
        (∫ p, dirDeriv R (t_samp p.1 p.2) f ∂P_joint)| ≤
      ∫ p, (1 / (N : ℝ)) * ∑ i : Fin N,
        if ψ (ρtilde (p.2 i) (V p.1)) = t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) then
          |f (obs (ρ (p.2 i) p.1))| else 0 ∂P_joint := by
    rw [← integral_add hres_int hdir_int]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hres_int.add hdir_int).norm hitp_int fun p ↦ ?_)
    exact sampledCSymmpi_pointwise_inSample_error_le ρ ρtilde obs V ψ α hR p.2 p.1
      (t_samp p.1 p.2) f (hopt p.1 p.2)
  have h1 := abs_add_le
    ((∫ p, (1 / (N : ℝ)) * ∑ i : Fin N, f (obs (ρ (p.2 i) p.1)) *
        (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
          ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0) ∂P_joint) +
      (∫ p, dirDeriv R (t_samp p.1 p.2) f ∂P_joint))
    (-(∫ p, dirDeriv R (t_samp p.1 p.2) f ∂P_joint))
  rw [add_neg_cancel_right, abs_neg] at h1; linarith

/-- Out-of-sample coverage guarantee for Sampled C-SymmPI under joint shift invariance
(`IdentDistrib`) of $(f(\mathrm{obs}(Z_i)), \psi(V(Z_i)),
\hat{t}_{\mathrm{samp}}(\mathrm{obs}(Z_i)))$ with
$(f(\mathrm{obs}(Z)), \psi(V(Z)), \hat{t}_{\mathrm{samp}}(\mathrm{obs}(Z)))$ for each $i$. -/
theorem sampledCSymmpi_coverage_of_identDistrib {G Z O Ztilde : Type*} {N : ℕ} (hN : 0 < N)
    [MeasurableSpace Z] [MeasurableSpace G] (P_joint : Measure (Z × (Fin N → G)))
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hequiv : IsDetEquivariant ρ ρtilde V) (t_samp : Z → (Fin N → G) → O → ℝ) (f : O → ℝ)
    (hopt : ∀ z : Z, ∀ g_samp : Fin N → G, ∀ ε : ℝ,
      sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z (t_samp z g_samp) ≤
        sampledCSymmpiObj ρ ρtilde obs V ψ α R g_samp z (t_samp z g_samp + ε • f))
    (hident : ∀ i : Fin N, IdentDistrib
      (fun p : Z × (Fin N → G) ↦
        (f (obs (ρ (p.2 i) p.1)), ψ (V (ρ (p.2 i) p.1)), t_samp p.1 p.2 (obs (ρ (p.2 i) p.1))))
      (fun p : Z × (Fin N → G) ↦
        (f (obs p.1), ψ (V p.1), t_samp p.1 p.2 (obs p.1))) P_joint P_joint)
    (hres_int : Integrable (fun p : Z × (Fin N → G) ↦ f (obs p.1) *
      (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z ↦ t_samp z p.2)) p.1 - (1 - α)))
      P_joint)
    (hdir_int : Integrable (fun p : Z × (Fin N → G) ↦ dirDeriv R (t_samp p.1 p.2) f) P_joint)
    (hitp_int : Integrable (fun p : Z × (Fin N → G) ↦
      if ψ (V p.1) = t_samp p.1 p.2 (obs p.1) then |f (obs p.1)| else 0) P_joint) :
    |∫ p, f (obs p.1) *
        (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z ↦ t_samp z p.2)) p.1 -
          (1 - α)) ∂P_joint| ≤
      |∫ p, dirDeriv R (t_samp p.1 p.2) f ∂P_joint| +
        ∫ p, (if ψ (V p.1) = t_samp p.1 p.2 (obs p.1) then |f (obs p.1)| else 0) ∂P_joint := by
  let F_res : ℝ × ℝ × ℝ → ℝ := fun x ↦ x.1 * (α - if x.2.2 < x.2.1 then 1 else 0)
  let F_itp : ℝ × ℝ × ℝ → ℝ := fun x ↦ if x.2.1 = x.2.2 then |x.1| else 0
  have hF_res_meas : Measurable F_res := measurable_fst.mul (measurable_const.sub (Measurable.ite
    (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd))
    measurable_const measurable_const))
  have hF_itp_meas : Measurable F_itp := Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
    (continuous_abs.measurable.comp measurable_fst) measurable_const
  let outRes : Z × (Fin N → G) → ℝ := fun p ↦ f (obs p.1) *
    (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z ↦ t_samp z p.2)) p.1 - (1 - α))
  let outItp : Z × (Fin N → G) → ℝ := fun p ↦
    if ψ (V p.1) = t_samp p.1 p.2 (obs p.1) then |f (obs p.1)| else 0
  have houtRes_eq : outRes =
      F_res ∘ fun p ↦ (f (obs p.1), ψ (V p.1), t_samp p.1 p.2 (obs p.1)) := by
    ext p; dsimp [outRes, F_res]
    rw [show sampledCSymmpiSet obs V ψ (fun z ↦ t_samp z p.2) =
        cSymmpiSet obs V ψ (fun z ↦ t_samp z p.2) from
        funext (sampledCSymmpiSet_eq_cSymmpiSet obs V ψ (fun z ↦ t_samp z p.2)),
      covIndicator_cSymmpiSet_sub_eq]
  have hres_ident : ∀ i : Fin N, IdentDistrib
      (fun p : Z × (Fin N → G) ↦ f (obs (ρ (p.2 i) p.1)) *
        (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
          ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0)) outRes P_joint P_joint := fun i ↦ by
    have h1 : (fun p : Z × (Fin N → G) ↦ f (obs (ρ (p.2 i) p.1)) *
          (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
            ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0)) =
        F_res ∘ fun p ↦ (f (obs (ρ (p.2 i) p.1)), ψ (V (ρ (p.2 i) p.1)),
          t_samp p.1 p.2 (obs (ρ (p.2 i) p.1))) := by
      ext p; dsimp [F_res]; rw [(isDetEquivariant_def ρ ρtilde V).mp hequiv (p.2 i) p.1]
    rw [h1, houtRes_eq]; exact (hident i).comp hF_res_meas
  have hitp_ident : ∀ i : Fin N, IdentDistrib
      (fun p : Z × (Fin N → G) ↦
        if ψ (ρtilde (p.2 i) (V p.1)) = t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) then
          |f (obs (ρ (p.2 i) p.1))| else 0) outItp P_joint P_joint := fun i ↦ by
    have h1 : (fun p : Z × (Fin N → G) ↦
          if ψ (ρtilde (p.2 i) (V p.1)) = t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) then
            |f (obs (ρ (p.2 i) p.1))| else 0) =
        F_itp ∘ fun p ↦ (f (obs (ρ (p.2 i) p.1)), ψ (V (ρ (p.2 i) p.1)),
          t_samp p.1 p.2 (obs (ρ (p.2 i) p.1))) := by
      ext p; dsimp [F_itp]; rw [(isDetEquivariant_def ρ ρtilde V).mp hequiv (p.2 i) p.1]
    rw [h1]; exact (hident i).comp hF_itp_meas
  have hres_i_int : ∀ i : Fin N, Integrable _ P_joint :=
    fun i ↦ (hres_ident i).integrable_iff.mpr hres_int
  have hitp_i_int : ∀ i : Fin N, Integrable _ P_joint :=
    fun i ↦ (hitp_ident i).integrable_iff.mpr hitp_int
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hres_eq : (∫ p, outRes p ∂P_joint) =
      ∫ p, (1 / (N : ℝ)) * ∑ i : Fin N, f (obs (ρ (p.2 i) p.1)) *
        (α - if t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) <
          ψ (ρtilde (p.2 i) (V p.1)) then 1 else 0) ∂P_joint := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hres_i_int i]
    simp [fun i ↦ (hres_ident i).integral_eq, hN_ne]
  have hitp_eq : (∫ p, (1 / (N : ℝ)) * ∑ i : Fin N,
        if ψ (ρtilde (p.2 i) (V p.1)) = t_samp p.1 p.2 (obs (ρ (p.2 i) p.1)) then
          |f (obs (ρ (p.2 i) p.1))| else 0 ∂P_joint) = ∫ p, outItp p ∂P_joint := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hitp_i_int i]
    simp [fun i ↦ (hitp_ident i).integral_eq, hN_ne]
  change |∫ p, outRes p ∂P_joint| ≤ _
  rw [hres_eq, ← hitp_eq]
  exact sampledCSymmpi_inSample_coverage P_joint ρ ρtilde obs V ψ α hR t_samp f hopt
    ((integrable_finsetSum Finset.univ fun i _ ↦ hres_i_int i).const_mul (1 / (N : ℝ)))
    hdir_int
    ((integrable_finsetSum Finset.univ fun i _ ↦ hitp_i_int i).const_mul (1 / (N : ℝ)))

/-- Prepend the identity element `1 : G` to a sample `g : Fin N → G`. -/
private def augCons {G : Type*} {N : ℕ} [One G] (g : Fin N → G) : Fin (N + 1) → G :=
  Fin.cons (α := fun _ ↦ G) 1 g

/-- Identity-augmented Sampled C-SymmPI objective over $N + 1$ group elements $(1, g_0, \dots,
g_{N-1})$. -/
noncomputable def augSampledCSymmpiObj {G Z O Ztilde : Type*} {N : ℕ} [One G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (g : Fin N → G) (z : Z)
    (t : O → ℝ) : ℝ :=
  sampledCSymmpiObj ρ ρtilde obs V ψ α R (augCons g) z t

theorem augSampledCSymmpiObj_def {G Z O Ztilde : Type*} {N : ℕ} [One G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (g : Fin N → G) (z : Z) (t : O → ℝ) :
    augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z t =
      sampledCSymmpiObj ρ ρtilde obs V ψ α R (Fin.cons (α := fun _ ↦ G) 1 g) z t := by
  rw [augSampledCSymmpiObj, augCons]

/-- The group-sample shift involution at index $k \in \mathrm{Fin}\,N$: replaces $g_k$ by
$g_k^{-1}$ and right-multiplies every other $g_j$ ($j \ne k$) by $g_k^{-1}$. -/
def augShiftSample {G : Type*} {N : ℕ} [Group G] (k : Fin N) (g : Fin N → G)
    (j : Fin N) : G :=
  if j = k then (g k)⁻¹ else g j * (g k)⁻¹

theorem augShiftSample_def {G : Type*} {N : ℕ} [Group G] (k : Fin N) (g : Fin N → G) :
    augShiftSample k g = fun j ↦ if j = k then (g k)⁻¹ else g j * (g k)⁻¹ := by
  funext j; rw [augShiftSample]

@[simp, grind =]
theorem augShiftSample_apply {G : Type*} {N : ℕ} [Group G] (k : Fin N) (g : Fin N → G)
    (j : Fin N) :
    augShiftSample k g j = if j = k then (g k)⁻¹ else g j * (g k)⁻¹ := by
  rw [augShiftSample]

theorem augShiftSample_involutive {G : Type*} {N : ℕ} [Group G] (k : Fin N) :
    Function.Involutive (augShiftSample (G := G) k) := by
  intro g; ext j
  by_cases hj : j = k
  · subst hj; simp [augShiftSample_apply]
  · simp [augShiftSample_apply, hj, mul_assoc]

private def augShiftSampleEquiv {G : Type*} {N : ℕ} [Group G] (k : Fin N) :
    (Fin N → G) ≃ (Fin N → G) :=
  (augShiftSample_involutive (G := G) k).toPerm (augShiftSample k)

private theorem augCons_augShiftSample_mul {G : Type*} {N : ℕ} [Group G] (k : Fin N)
    (g : Fin N → G) (i : Fin (N + 1)) :
    augCons (augShiftSample k g) i * g k =
      augCons g (Equiv.swap (0 : Fin (N + 1)) k.succ i) := by
  refine Fin.cases ?_ ?_ i
  · simp [augCons, Equiv.swap_apply_left]
  · intro j
    by_cases hj : j = k
    · subst hj; simp [augCons, augShiftSample_apply, Equiv.swap_apply_right]
    · simp [augCons, augShiftSample_apply, hj,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (Fin.succ_inj.ne.mpr hj), mul_assoc]

/-- Exact shift-involution invariance of `augSampledCSymmpiObj`. -/
theorem augSampledCSymmpiObj_shift_invariant {G Z O Ztilde : Type*} {N : ℕ} [Group G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V) (k : Fin N) (g : Fin N → G) (z : Z) (t : O → ℝ) :
    augSampledCSymmpiObj ρ ρtilde obs V ψ α R (augShiftSample k g) (ρ (g k) z) t =
      augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z t := by
  rw [augSampledCSymmpiObj, augSampledCSymmpiObj, sampledCSymmpiObj_def, sampledCSymmpiObj_def]
  congr 2
  have hsum :
      (∑ i : Fin (N + 1),
          pinballLoss α (t (obs (ρ (augCons (augShiftSample k g) i) (ρ (g k) z))))
            (ψ (ρtilde (augCons (augShiftSample k g) i) (V (ρ (g k) z))))) =
        ∑ i : Fin (N + 1),
          pinballLoss α (t (obs (ρ (augCons g (Equiv.swap (0 : Fin (N + 1)) k.succ i)) z)))
            (ψ (ρtilde (augCons g (Equiv.swap (0 : Fin (N + 1)) k.succ i)) (V z))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hρ_mul _ (g k) z, (isDetEquivariant_def ρ ρtilde V).mp hequiv (g k) z,
      ← hρtilde_mul _ (g k) (V z), augCons_augShiftSample_mul k g i]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.swap (0 : Fin (N + 1)) k.succ) _ _ fun _ ↦ rfl

/-- Functional shift-involution invariance of `augSampledCSymmpiObj`. -/
theorem augSampledCSymmpiObj_shift_eq {G Z O Ztilde : Type*} {N : ℕ} [Group G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V) (k : Fin N) (g : Fin N → G) (z : Z) :
    augSampledCSymmpiObj ρ ρtilde obs V ψ α R (augShiftSample k g) (ρ (g k) z) =
      augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z :=
  funext fun t ↦
    augSampledCSymmpiObj_shift_invariant ρ ρtilde obs V ψ α R hρ_mul hρtilde_mul hequiv k g z t

/-- Any minimizer selector `chooseMin` applied to `augSampledCSymmpiObj` automatically satisfies
shift-involution invariance. -/
theorem chooseMin_augSampledCSymmpiObj_shift_invariant {G Z O Ztilde : Type*} {N : ℕ} [Group G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V)
    (chooseMin : ((O → ℝ) → ℝ) → (O → ℝ)) (k : Fin N) (g : Fin N → G) (z : Z) :
    chooseMin (augSampledCSymmpiObj ρ ρtilde obs V ψ α R (augShiftSample k g) (ρ (g k) z)) =
      chooseMin (augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z) := by
  rw [augSampledCSymmpiObj_shift_eq ρ ρtilde obs V ψ α R hρ_mul hρtilde_mul hequiv k g z]

/-- Optimality and shift-invariance predicate for an identity-augmented Sampled C-SymmPI threshold
family $\hat{t}$. -/
def IsAugSampledCSymmpiThreshold {G Z O Ztilde : Type*} {N : ℕ} [Group G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (t_hat : Z → (Fin N → G) → O → ℝ) : Prop :=
  (∀ (k : Fin N) (z : Z) (g : Fin N → G), t_hat (ρ (g k) z) (augShiftSample k g) = t_hat z g) ∧
    ∀ (z : Z) (g : Fin N → G) (f : O → ℝ) (ε : ℝ),
      augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z (t_hat z g) ≤
        augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z (t_hat z g + ε • f)

theorem isAugSampledCSymmpiThreshold_def {G Z O Ztilde : Type*} {N : ℕ} [Group G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ) (t_hat : Z → (Fin N → G) → O → ℝ) :
    IsAugSampledCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat ↔
      (∀ (k : Fin N) (z : Z) (g : Fin N → G),
        t_hat (ρ (g k) z) (augShiftSample k g) = t_hat z g) ∧
      ∀ (z : Z) (g : Fin N → G) (f : O → ℝ) (ε : ℝ),
        augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z (t_hat z g) ≤
          augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z (t_hat z g + ε • f) := by
  rw [IsAugSampledCSymmpiThreshold]

/-- Any global minimizer selector `chooseMin` applied to `augSampledCSymmpiObj` yields an
`IsAugSampledCSymmpiThreshold` family. -/
theorem isAugSampledCSymmpiThreshold_of_chooseMin {G Z O Ztilde : Type*} {N : ℕ} [Group G]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) (R : (O → ℝ) → ℝ)
    (hρ_mul : ∀ g₁ g₂ z, ρ (g₁ * g₂) z = ρ g₁ (ρ g₂ z))
    (hρtilde_mul : ∀ g₁ g₂ w, ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (hequiv : IsDetEquivariant ρ ρtilde V) (chooseMin : ((O → ℝ) → ℝ) → (O → ℝ))
    (hmin : ∀ (z : Z) (g : Fin N → G) (t : O → ℝ),
      augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z
          (chooseMin (augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z)) ≤
        augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z t) :
    IsAugSampledCSymmpiThreshold (N := N) ρ ρtilde obs V ψ α R
      (fun z (g : Fin N → G) ↦ chooseMin (augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z)) :=
  (isAugSampledCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr
    ⟨fun k z g ↦ chooseMin_augSampledCSymmpiObj_shift_invariant ρ ρtilde obs V ψ α R
        hρ_mul hρtilde_mul hequiv chooseMin k g z,
      fun z g _ _ ↦ hmin z g _⟩

private theorem sum_avg_shift_integral_eq {G Z : Type*} {N : ℕ} [Group G] [Fintype G]
    [MeasurableSpace Z] (P : Measure Z) (ρ : G → Z → Z)
    (hdist : IsDistInvariant ρ P) (hρ_meas : ∀ g : G, AEMeasurable (ρ g) P)
    (F : Z → (Fin N → G) → ℝ) (hF_int : ∀ g : Fin N → G, Integrable (fun z ↦ F z g) P) :
    (∑ g : Fin N → G, ∫ z, (1 / ((N + 1 : ℕ) : ℝ)) *
        (F z g + ∑ k : Fin N, F (ρ (g k) z) (augShiftSample k g)) ∂P) =
      ∑ g : Fin N → G, ∫ z, F z g ∂P := by
  have hF_shift : ∀ (g : Fin N → G) (k : Fin N),
      Integrable (fun z ↦ F (ρ (g k) z) (augShiftSample k g)) P := fun g k ↦
    integrable_comp_invariant hdist (g k) (hρ_meas (g k)) (hF_int (augShiftSample k g))
  have hstep : ∀ g : Fin N → G,
      (∫ z, (1 / ((N + 1 : ℕ) : ℝ)) *
          (F z g + ∑ k : Fin N, F (ρ (g k) z) (augShiftSample k g)) ∂P) =
        (1 / ((N + 1 : ℕ) : ℝ)) *
          ((∫ z, F z g ∂P) + ∑ k : Fin N, ∫ z, F (ρ (g k) z) (augShiftSample k g) ∂P) := fun g ↦ by
    rw [integral_const_mul,
      integral_add (hF_int g) (integrable_finsetSum Finset.univ fun k _ ↦ hF_shift g k),
      integral_finsetSum Finset.univ fun k _ ↦ hF_shift g k]
  simp_rw [hstep, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : (∑ g : Fin N → G, ∑ k : Fin N, ∫ z, F (ρ (g k) z) (augShiftSample k g) ∂P) =
      (N : ℝ) * ∑ g : Fin N → G, ∫ z, F z g ∂P := by
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin N, (∑ g : Fin N → G, ∫ z, F (ρ (g k) z) (augShiftSample k g) ∂P) =
        ∑ g : Fin N → G, ∫ z, F z g ∂P := fun k ↦ by
      simp_rw [fun g : Fin N → G ↦ hdist.integral_comp (g k) (hρ_meas (g k))
        (hF_int (augShiftSample k g)).aestronglyMeasurable]
      exact Fintype.sum_equiv (augShiftSampleEquiv k) _ _ fun _ ↦ rfl
    simp [hterm]
  rw [hswap]
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  push_cast; field_simp [hN1_ne]; ring

/-- Sharp repaired out-of-sample Corollary E.1 for identity-augmented Sampled C-SymmPI:
without any `IdentDistrib` hypothesis, prepending $1 \in \mathcal{G}$ to $G_0, \dots, G_{N-1}
\sim_{\mathrm{iid}} \mathrm{Unif}(\mathcal{G})$ yields the exact out-of-sample near-conditional
coverage guarantee under shift-invariance of $\hat{t}$. -/
theorem sampledCSymmpi_identityAugmented_coverage {G Z O Ztilde : Type*} {N : ℕ}
    [Group G] [Fintype G] [MeasurableSpace Z] (P : Measure Z)
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (α : ℝ) {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hρ_one : ∀ z, ρ 1 z = z) (hρtilde_one : ∀ w, ρtilde 1 w = w)
    (hdist : IsDistInvariant ρ P) (hequiv : IsDetEquivariant ρ ρtilde V)
    (hρ_meas : ∀ g : G, AEMeasurable (ρ g) P) (t_hat : Z → (Fin N → G) → O → ℝ) (f : O → ℝ)
    (ht_inv : ∀ (k : Fin N) (z : Z) (g : Fin N → G),
      t_hat (ρ (g k) z) (fun j ↦ if j = k then (g k)⁻¹ else g j * (g k)⁻¹) = t_hat z g)
    (hopt : ∀ (z : Z) (g : Fin N → G) (ε : ℝ),
      augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z (t_hat z g) ≤
        augSampledCSymmpiObj ρ ρtilde obs V ψ α R g z (t_hat z g + ε • f))
    (hres_int : ∀ g : Fin N → G, Integrable (fun z ↦ f (obs z) *
      (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z' ↦ t_hat z' g)) z - (1 - α))) P)
    (hdir_int : ∀ g : Fin N → G, Integrable (fun z ↦ dirDeriv R (t_hat z g) f) P)
    (hitp_int : ∀ g : Fin N → G, Integrable
      (fun z ↦ if ψ (V z) = t_hat z g (obs z) then |f (obs z)| else 0) P) :
    |(1 / ((Fintype.card G : ℝ) ^ N)) * ∑ g : Fin N → G, ∫ z, f (obs z) *
        (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z' ↦ t_hat z' g)) z - (1 - α)) ∂P| ≤
      |(1 / ((Fintype.card G : ℝ) ^ N)) * ∑ g : Fin N → G, ∫ z, dirDeriv R (t_hat z g) f ∂P| +
        (1 / ((Fintype.card G : ℝ) ^ N)) * ∑ g : Fin N → G,
          ∫ z, (if ψ (V z) = t_hat z g (obs z) then |f (obs z)| else 0) ∂P := by
  let res : Z → (Fin N → G) → ℝ := fun z g ↦ f (obs z) *
    (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z' ↦ t_hat z' g)) z - (1 - α))
  let itp : Z → (Fin N → G) → ℝ := fun z g ↦
    if ψ (V z) = t_hat z g (obs z) then |f (obs z)| else 0
  let lhsAvg : Z → (Fin N → G) → ℝ := fun z g ↦
    (1 / ((N + 1 : ℕ) : ℝ)) * (res z g + ∑ k : Fin N, res (ρ (g k) z) (augShiftSample k g))
  let rhsAvg : Z → (Fin N → G) → ℝ := fun z g ↦
    (1 / ((N + 1 : ℕ) : ℝ)) * (itp z g + ∑ k : Fin N, itp (ρ (g k) z) (augShiftSample k g))
  have hres_formula : ∀ (z : Z) (g : Fin N → G),
      res z g = f (obs z) * (α - if t_hat z g (obs z) < ψ (V z) then 1 else 0) := fun z g ↦ by
    dsimp [res]
    rw [show sampledCSymmpiSet obs V ψ (fun z' ↦ t_hat z' g) =
        cSymmpiSet obs V ψ (fun z' ↦ t_hat z' g) from
        funext (sampledCSymmpiSet_eq_cSymmpiSet obs V ψ (fun z' ↦ t_hat z' g)),
      covIndicator_cSymmpiSet_sub_eq]
  have hpt : ∀ (z : Z) (g : Fin N → G), |lhsAvg z g + dirDeriv R (t_hat z g) f| ≤ rhsAvg z g := by
    intro z g
    have hopt_samp : ∀ ε : ℝ,
        sampledCSymmpiObj ρ ρtilde obs V ψ α R (augCons g) z (t_hat z g) ≤
          sampledCSymmpiObj ρ ρtilde obs V ψ α R (augCons g) z (t_hat z g + ε • f) := fun ε ↦ by
      simpa [augSampledCSymmpiObj_def, augCons] using hopt z g ε
    have hpw := sampledCSymmpi_pointwise_inSample_error_le ρ ρtilde obs V ψ α hR
      (augCons g) z (t_hat z g) f hopt_samp
    have hshift : ∀ k : Fin N, t_hat (ρ (g k) z) (augShiftSample k g) = t_hat z g := fun k ↦ by
      simpa [augShiftSample_def] using ht_inv k z g
    have hlhs_eq : (1 / ((N + 1 : ℕ) : ℝ)) * (∑ i : Fin (N + 1), f (obs (ρ (augCons g i) z)) *
          (α - if t_hat z g (obs (ρ (augCons g i) z)) <
            ψ (ρtilde (augCons g i) (V z)) then 1 else 0)) = lhsAvg z g := by
      dsimp [lhsAvg]; congr 1; rw [Fin.sum_univ_succ]; congr 1
      · simp only [augCons, Fin.cons_zero, hρ_one, hρtilde_one]; exact (hres_formula z g).symm
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [augCons, Fin.cons_succ]
        rw [← (isDetEquivariant_def ρ ρtilde V).mp hequiv (g k) z, ← hshift k]
        exact (hres_formula (ρ (g k) z) (augShiftSample k g)).symm
    have hrhs_eq : (1 / ((N + 1 : ℕ) : ℝ)) * (∑ i : Fin (N + 1),
          if ψ (ρtilde (augCons g i) (V z)) = t_hat z g (obs (ρ (augCons g i) z)) then
            |f (obs (ρ (augCons g i) z))| else 0) = rhsAvg z g := by
      dsimp [rhsAvg]; congr 1; rw [Fin.sum_univ_succ]; congr 1
      · simp only [augCons, Fin.cons_zero, hρ_one, hρtilde_one]; rfl
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [augCons, Fin.cons_succ]
        rw [← (isDetEquivariant_def ρ ρtilde V).mp hequiv (g k) z, ← hshift k]
    rwa [hlhs_eq, hrhs_eq] at hpw
  have hlhs_sum_eq := sum_avg_shift_integral_eq P ρ hdist hρ_meas res hres_int
  have hrhs_sum_eq := sum_avg_shift_integral_eq P ρ hdist hρ_meas itp hitp_int
  have hlhsAvg_int : ∀ g : Fin N → G, Integrable (fun z ↦ lhsAvg z g) P := fun g ↦
    ((hres_int g).add (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_comp_invariant hdist (g k) (hρ_meas (g k))
        (hres_int (augShiftSample k g)))).const_mul _
  have hrhsAvg_int : ∀ g : Fin N → G, Integrable (fun z ↦ rhsAvg z g) P := fun g ↦
    ((hitp_int g).add (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_comp_invariant hdist (g k) (hρ_meas (g k))
        (hitp_int (augShiftSample k g)))).const_mul _
  have hsum_bound :
      |(∑ g : Fin N → G, ∫ z, res z g ∂P) + ∑ g : Fin N → G, ∫ z, dirDeriv R (t_hat z g) f ∂P| ≤
        ∑ g : Fin N → G, ∫ z, itp z g ∂P := by
    rw [← hlhs_sum_eq, ← hrhs_sum_eq, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
    rw [← integral_add (hlhsAvg_int g) (hdir_int g)]
    exact abs_integral_le_integral_abs.trans
      (integral_mono ((hlhsAvg_int g).add (hdir_int g)).norm (hrhsAvg_int g) fun z ↦ hpt z g)
  have htri := abs_add_le
    ((∑ g : Fin N → G, ∫ z, res z g ∂P) + ∑ g : Fin N → G, ∫ z, dirDeriv R (t_hat z g) f ∂P)
    (-(∑ g : Fin N → G, ∫ z, dirDeriv R (t_hat z g) f ∂P))
  rw [add_neg_cancel_right, abs_neg] at htri
  have hunscaled : |∑ g : Fin N → G, ∫ z, res z g ∂P| ≤
      |∑ g : Fin N → G, ∫ z, dirDeriv R (t_hat z g) f ∂P| + ∑ g : Fin N → G, ∫ z, itp z g ∂P :=
    by linarith
  have hc_nonneg : 0 ≤ (1 / ((Fintype.card G : ℝ) ^ N)) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hunscaled hc_nonneg
  rw [mul_add, ← abs_of_nonneg hc_nonneg, ← abs_mul, ← abs_mul, abs_of_nonneg hc_nonneg] at hscaled
  exact hscaled

private theorem measure_finset_sum_apply {α : Type*} [MeasurableSpace α]
    (s : Finset α) (μ : α → Measure α) (t : Set α) :
    (∑ z ∈ s, μ z) t = ∑ z ∈ s, μ z t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem isProbabilityMeasure_unifDirac {α : Type*} [Fintype α] [MeasurableSpace α]
    {n : ℕ} (hn : Fintype.card α = n) (hn0 : n ≠ 0) :
    IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • ∑ z : α, Measure.dirac z) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn0) (ENNReal.natCast_ne_top n)

private theorem isDistInvariant_unifDirac {G α : Type*} [Fintype α] [MeasurableSpace α]
    (n : ℕ) (ρ : G → α → α) (hinv : G → α ≃ α) (happly : ∀ g z, ρ g z = hinv g z)
    (hmeas : ∀ g, Measurable (ρ g)) :
    IsDistInvariant ρ ((n : ℝ≥0∞)⁻¹ • ∑ z : α, Measure.dirac z) := by
  rw [isDistInvariant_def]; intro g; ext s hs
  rw [Measure.map_apply (hmeas g) hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_finset_sum_apply, measure_finset_sum_apply]
  congr 1; refine Fintype.sum_equiv (hinv g) _ _ fun z ↦ ?_
  rw [Measure.dirac_apply' _ (hs.preimage (hmeas g)), Measure.dirac_apply' _ hs, ← happly g z]
  by_cases hz : ρ g z ∈ s
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hz), Set.indicator_of_mem hz]; rfl
  · rw [Set.indicator_of_notMem (fun h ↦ hz (Set.mem_preimage.mp h)), Set.indicator_of_notMem hz]

private theorem pinball_half_zero_sq_nonneg (u : ℝ) : 0 ≤ pinballLoss (1 / 2) u 0 + u ^ 2 := by
  have := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) u 0; positivity

private theorem half_pinball_half_zero_sq_nonneg (u : ℝ) :
    0 ≤ (1 / 2) * pinballLoss (1 / 2) u 0 + u ^ 2 := by
  have := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) u 0; positivity

private theorem seven_sixteenths_le_pinball_one_sq (u : ℝ) :
    7 / 16 ≤ pinballLoss (1 / 2) u 1 + u ^ 2 := by
  rcases le_total u 1 with hu | hu
  · rw [pinballLoss_eq_of_le (1 / 2) u 1 hu]; nlinarith [sq_nonneg (u - 1 / 4)]
  · rw [pinballLoss_eq_of_ge (1 / 2) u 1 hu]; nlinarith [sq_nonneg (u - 1 / 4)]

private theorem fifteen_64ths_le_half_pinball_one_sq (v : ℝ) :
    15 / 64 ≤ (1 / 2) * pinballLoss (1 / 2) v 1 + v ^ 2 := by
  rcases le_total v 1 with hv | hv
  · rw [pinballLoss_eq_of_le (1 / 2) v 1 hv]; nlinarith [sq_nonneg (v - 1 / 8)]
  · rw [pinballLoss_eq_of_ge (1 / 2) v 1 hv]; nlinarith [sq_nonneg (v - 1 / 8)]

/-- Concrete non-degenerate joint non-vacuity witness for
`sampledCSymmpi_identityAugmented_coverage` on $G = S_2$ acting on $Z = \mathrm{Fin}\,2 \to
\mathrm{Bool}$ with $N = 1$, $\alpha = 1/2$, $\mathcal{R}(t) = t(\mathrm{true})^2 +
t(\mathrm{false})^2$, and non-constant $f$. -/
theorem exists_augSampledCSymmpi_s2_joint_witness :
    let G := Equiv.Perm (Fin 2)
    let P : Measure (Fin 2 → Bool) := (4 : ℝ≥0∞)⁻¹ • ∑ z : Fin 2 → Bool, Measure.dirac z
    let ρ : G → (Fin 2 → Bool) → (Fin 2 → Bool) := permAction
    let obs : (Fin 2 → Bool) → Bool := fun z ↦ z 0
    let V : (Fin 2 → Bool) → (Fin 2 → Bool) := id
    let ψ : (Fin 2 → Bool) → ℝ := fun z ↦ if z 1 then 1 else 0
    let R : (Bool → ℝ) → ℝ := fun t ↦ (t true) ^ 2 + (t false) ^ 2
    let f : Bool → ℝ := fun b ↦ if b then 2 else -1
    ∃ t_hat : (Fin 2 → Bool) → (Fin 1 → G) → Bool → ℝ,
      IsProbabilityMeasure P ∧
      (∃ (g : G) (z : Fin 2 → Bool), ρ g z ≠ z) ∧
      (∃ (g : G) (z : Fin 2 → Bool), obs (ρ g z) ≠ obs z) ∧
      (∃ (z₁ z₂ : Fin 2 → Bool) (g : Fin 1 → G), t_hat z₁ g ≠ t_hat z₂ g) ∧
      (∃ (z : Fin 2 → Bool) (g₁ g₂ : Fin 1 → G), t_hat z g₁ ≠ t_hat z g₂) ∧
      f true ≠ f false ∧ IsConvexDirDiff R ∧ IsDistInvariant ρ P ∧ IsDetEquivariant ρ ρ V ∧
      (∀ (z : Fin 2 → Bool) (g : Fin 1 → G) (t : Bool → ℝ),
        augSampledCSymmpiObj ρ ρ obs V ψ (1 / 2) R g z (t_hat z g) ≤
          augSampledCSymmpiObj ρ ρ obs V ψ (1 / 2) R g z t) ∧
      IsAugSampledCSymmpiThreshold ρ ρ obs V ψ (1 / 2) R t_hat ∧
      (∀ g : G, AEMeasurable (ρ g) P) ∧
      |(1 / ((Fintype.card G : ℝ) ^ 1)) * ∑ g : Fin 1 → G, ∫ z, f (obs z) *
          (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z' ↦ t_hat z' g)) z -
            (1 - (1 / 2 : ℝ))) ∂P| ≤
        |(1 / ((Fintype.card G : ℝ) ^ 1)) * ∑ g : Fin 1 → G, ∫ z, dirDeriv R (t_hat z g) f ∂P| +
          (1 / ((Fintype.card G : ℝ) ^ 1)) * ∑ g : Fin 1 → G,
            ∫ z, (if ψ (V z) = t_hat z g (obs z) then |f (obs z)| else 0) ∂P := by
  classical
  intro G P ρ obs V ψ R f
  let t_hat : (Fin 2 → Bool) → (Fin 1 → G) → Bool → ℝ := fun z g b ↦
    if g 0 = 1 then
      match b with
      | true => if z 0 = true ∧ z 1 = true then 1 / 4 else 0
      | false => if z 0 = false ∧ z 1 = true then 1 / 4 else 0
    else
      match b with
      | true => if z 0 = true ∧ z 1 = true then 1 / 4 else 0
      | false => if z 0 ≠ z 1 then 1 / 8 else 0
  have hunivG : (Finset.univ : Finset G) = {1, Equiv.swap 0 1} := by decide
  have hne : (Equiv.swap (0 : Fin 2) 1 : G) ≠ 1 := by decide
  have hswap_of_ne : ∀ g : Fin 1 → G, g 0 ≠ 1 → g 0 = Equiv.swap 0 1 := fun g hg ↦ by
    have h := Finset.mem_univ (g 0)
    rw [hunivG, Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left hg
  have ht_inv : ∀ (k : Fin 1) (z : Fin 2 → Bool) (g : Fin 1 → G),
      t_hat (ρ (g k) z) (augShiftSample k g) = t_hat z g := fun k z g ↦ by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    by_cases hg : g 0 = 1
    · simp [t_hat, augShiftSample_apply, hg, ρ]
    · have hswap := hswap_of_ne g hg
      ext b; cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases b <;>
        simp [t_hat, augShiftSample_apply, hswap, hne, ρ, permAction_apply, hz0, hz1]
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_unifDirac (by decide : Fintype.card (Fin 2 → Bool) = 4) (by norm_num)
  have hact_nontriv : ∃ (g : G) (z : Fin 2 → Bool), ρ g z ≠ z :=
    ⟨Equiv.swap 0 1, ![true, false], fun h ↦ by
      have h0 := congr_fun h 0; simp [ρ, permAction_apply] at h0⟩
  have hobs_nontriv : ∃ (g : G) (z : Fin 2 → Bool), obs (ρ g z) ≠ obs z :=
    ⟨Equiv.swap 0 1, ![true, false], fun h ↦ by simp [obs, ρ, permAction_apply] at h⟩
  have ht_z_nontriv : ∃ (z₁ z₂ : Fin 2 → Bool) (g : Fin 1 → G), t_hat z₁ g ≠ t_hat z₂ g :=
    ⟨![false, false], ![true, true], fun _ ↦ 1, fun h ↦ by
      have htrue := congr_fun h true; simp [t_hat] at htrue⟩
  have ht_g_nontriv : ∃ (z : Fin 2 → Bool) (g₁ g₂ : Fin 1 → G), t_hat z g₁ ≠ t_hat z g₂ :=
    ⟨![true, false], fun _ ↦ 1, fun _ ↦ Equiv.swap 0 1, fun h ↦ by
      have hfalse := congr_fun h false; simp [t_hat, hne] at hfalse⟩
  have hR : IsConvexDirDiff R := by
    rw [show R = fun g : Bool → ℝ ↦ ∑ b : Bool, (1 : ℝ) * (g (id b)) ^ 2 by ext g; simp [R]]
    exact isConvexDirDiff_weightedSqNorm (fun _ ↦ zero_le_one) id
  have hdist : IsDistInvariant ρ P := isDistInvariant_unifDirac 4 ρ
    (fun g ↦ ⟨ρ g, ρ g⁻¹, permAction_inv_self g, permAction_self_inv g⟩)
    (fun _ _ ↦ rfl) measurable_permAction
  have hequiv : IsDetEquivariant ρ ρ V := (isDetEquivariant_def ρ ρ V).mpr fun _ _ ↦ rfl
  have hmin : ∀ (z : Fin 2 → Bool) (g : Fin 1 → G) (t : Bool → ℝ),
      augSampledCSymmpiObj ρ ρ obs V ψ (1 / 2) R g z (t_hat z g) ≤
        augSampledCSymmpiObj ρ ρ obs V ψ (1 / 2) R g z t := by
    intro z g t
    have hpin0 : pinballLoss (1 / 2) 0 0 = 0 := pinballLoss_self (1 / 2) 0
    have hpin4 : pinballLoss (1 / 2) (1 / 4) 1 = 3 / 8 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 4) 1 (by norm_num)]; norm_num
    have hpin8 : pinballLoss (1 / 2) (1 / 8) 1 = 7 / 16 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 8) 1 (by norm_num)]; norm_num
    by_cases hg : g 0 = 1
    · have hobj : ∀ t' : Bool → ℝ, augSampledCSymmpiObj ρ ρ obs V ψ (1 / 2) R g z t' =
          pinballLoss (1 / 2) (t' (z 0)) (if z 1 then 1 else 0) +
            ((t' true) ^ 2 + (t' false) ^ 2) := fun t' ↦ by
        rw [augSampledCSymmpiObj_def, sampledCSymmpiObj_def, Fin.sum_univ_two]
        simp [hg, obs, ρ, V, ψ, R]; ring
      rw [hobj (t_hat z g), hobj t]
      cases hz0 : z 0 <;> cases hz1 : z 1
      · simp [t_hat, hg, hz0, hz1]
        linarith [sq_nonneg (t true), pinball_half_zero_sq_nonneg (t false)]
      · simp [t_hat, hg, hz0, hz1]
        linarith [sq_nonneg (t true), seven_sixteenths_le_pinball_one_sq (t false)]
      · simp [t_hat, hg, hz0, hz1]
        linarith [pinball_half_zero_sq_nonneg (t true), sq_nonneg (t false)]
      · simp [t_hat, hg, hz0, hz1]
        linarith [seven_sixteenths_le_pinball_one_sq (t true), sq_nonneg (t false)]
    · have hswap := hswap_of_ne g hg
      have hobj : ∀ t' : Bool → ℝ, augSampledCSymmpiObj ρ ρ obs V ψ (1 / 2) R g z t' =
          (1 / 2 : ℝ) * (pinballLoss (1 / 2) (t' (z 0)) (if z 1 then 1 else 0) +
            pinballLoss (1 / 2) (t' (z 1)) (if z 0 then 1 else 0)) +
            ((t' true) ^ 2 + (t' false) ^ 2) := fun t' ↦ by
        rw [augSampledCSymmpiObj_def, sampledCSymmpiObj_def, Fin.sum_univ_two]
        simp [hswap, obs, ρ, V, ψ, R, permAction_apply]
      rw [hobj (t_hat z g), hobj t]
      cases hz0 : z 0 <;> cases hz1 : z 1
      · simp [t_hat, hg, hz0, hz1]
        linarith [sq_nonneg (t true), pinball_half_zero_sq_nonneg (t false)]
      · simp [t_hat, hg, hz0, hz1]
        linarith [half_pinball_half_zero_sq_nonneg (t true),
          fifteen_64ths_le_half_pinball_one_sq (t false)]
      · simp [t_hat, hg, hz0, hz1]
        linarith [half_pinball_half_zero_sq_nonneg (t true),
          fifteen_64ths_le_half_pinball_one_sq (t false)]
      · simp [t_hat, hg, hz0, hz1]
        linarith [seven_sixteenths_le_pinball_one_sq (t true), sq_nonneg (t false)]
  have ht : IsAugSampledCSymmpiThreshold ρ ρ obs V ψ (1 / 2) R t_hat :=
    (isAugSampledCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr
      ⟨ht_inv, fun z g f' ε ↦ hmin z g (t_hat z g + ε • f')⟩
  have hρ_meas : ∀ g : G, AEMeasurable (ρ g) P := fun g ↦ (measurable_permAction g).aemeasurable
  have hcov := sampledCSymmpi_identityAugmented_coverage P ρ ρ obs V ψ (1 / 2) hR
    permAction_one permAction_one hdist hequiv hρ_meas t_hat f
    (fun k z g ↦ by simpa [augShiftSample_def] using ht_inv k z g)
    (fun z g ε ↦ hmin z g (t_hat z g + ε • f)) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  exact ⟨t_hat, hP_prob, hact_nontriv, hobs_nontriv, ht_z_nontriv, ht_g_nontriv,
    by simp [f]; norm_num, hR, hdist, hequiv, hmin, ht, hρ_meas, hcov⟩

/-- Concrete counterexample to the unmodified out-of-sample statement of Corollary E.1 on
$G = S_2$ with $N = 1$, $\alpha = 9/10$, $\mathcal{R} \equiv 0$, $f \equiv 1$:
$\hat{t}_{\mathrm{samp}}$ is the unique global minimizer of `sampledCSymmpiObj`, yet the
out-of-sample LHS equals $13/20$ while $\varepsilon_{\mathrm{penalty}} + \varepsilon_{\mathrm{int}}
= 1/2 < 13/20$. -/
theorem exists_sampledCSymmpi_outOfSample_counterexample :
    let G := Equiv.Perm (Fin 2)
    let mG : MeasurableSpace G := ⊤
    let P : @Measure G mG := (2 : ℝ≥0∞)⁻¹ • ∑ z : G, @Measure.dirac G mG z
    let ρ : G → G → G := (· * ·)
    let obs : G → Unit := fun _ ↦ ()
    let V : G → G := id
    let ψ : G → ℝ := fun g ↦ if g = 1 then 0 else 1
    let α : ℝ := 9 / 10
    let R : (Unit → ℝ) → ℝ := fun _ ↦ 0
    let f : Unit → ℝ := fun _ ↦ 1
    let t_samp : G → (Fin 1 → G) → Unit → ℝ := fun z g_samp _ ↦ ψ (g_samp 0 * z)
    (0 < α ∧ α < 1) ∧ @IsProbabilityMeasure G mG P ∧ @IsDistInvariant G G mG ρ P ∧
      IsDetEquivariant ρ ρ V ∧ IsConvexDirDiff R ∧
      (∀ (z : G) (g_samp : Fin 1 → G) (t : Unit → ℝ), t ≠ t_samp z g_samp →
        sampledCSymmpiObj ρ ρ obs V ψ α R g_samp z (t_samp z g_samp) <
          sampledCSymmpiObj ρ ρ obs V ψ α R g_samp z t) ∧
      (∀ (z : G) (g_samp : Fin 1 → G) (t : Unit → ℝ),
        sampledCSymmpiObj ρ ρ obs V ψ α R g_samp z (t_samp z g_samp) ≤
          sampledCSymmpiObj ρ ρ obs V ψ α R g_samp z t) ∧
      |(1 / (Fintype.card (G × (Fin 1 → G)) : ℝ)) * ∑ p : G × (Fin 1 → G), f (obs p.1) *
          (covIndicator obs (sampledCSymmpiSet obs V ψ (fun z ↦ t_samp z p.2)) p.1 - (1 - α))| >
        |(1 / (Fintype.card (G × (Fin 1 → G)) : ℝ)) *
            ∑ p : G × (Fin 1 → G), dirDeriv R (t_samp p.1 p.2) f| +
          (1 / (Fintype.card (G × (Fin 1 → G)) : ℝ)) * ∑ p : G × (Fin 1 → G),
            if ψ (V p.1) = t_samp p.1 p.2 (obs p.1) then |f (obs p.1)| else 0 := by
  intro G mG P ρ obs V ψ α R f t_samp
  have hP_prob : @IsProbabilityMeasure G mG P :=
    @isProbabilityMeasure_unifDirac G _ mG 2 (by decide : Fintype.card G = 2) (by norm_num)
  have hdist : @IsDistInvariant G G mG ρ P :=
    @isDistInvariant_unifDirac G G _ mG 2 ρ (fun g ↦ Equiv.mulLeft g) (fun _ _ ↦ rfl)
      fun g ↦ @measurable_from_top G G mG (ρ g)
  have hmin_strict : ∀ (z : G) (g_samp : Fin 1 → G) (t : Unit → ℝ), t ≠ t_samp z g_samp →
      sampledCSymmpiObj ρ ρ obs V ψ α R g_samp z (t_samp z g_samp) <
        sampledCSymmpiObj ρ ρ obs V ψ α R g_samp z t := by
    intro z g_samp t hne
    have ht_ne : t () ≠ ψ (g_samp 0 * z) := fun heq ↦ hne (funext fun u ↦ by cases u; exact heq)
    rw [sampledCSymmpiObj_def, sampledCSymmpiObj_def]
    simp only [R, add_zero, Fin.sum_univ_one, Nat.cast_one, div_one, one_mul,
      t_samp, ρ, V, id, pinballLoss_self]
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · rw [pinballLoss_eq_of_le α (t ()) _ hlt.le]; exact mul_pos (by norm_num [α]) (sub_pos.mpr hlt)
    · rw [pinballLoss_eq_of_ge α (t ()) _ hgt.le]; exact mul_pos (by norm_num [α]) (sub_pos.mpr hgt)
  refine ⟨⟨by norm_num [α], by norm_num [α]⟩, hP_prob, hdist,
    (isDetEquivariant_def ρ ρ V).mpr fun _ _ ↦ rfl, isConvexDirDiff_zero, hmin_strict, ?_, ?_⟩
  · intro z g_samp t
    by_cases h : t = t_samp z g_samp
    · subst h; exact le_rfl
    · exact (hmin_strict z g_samp t h).le
  · have hdir : ∀ p : G × (Fin 1 → G), dirDeriv R (t_samp p.1 p.2) f = 0 := fun p ↦
      (hasDirectionalDeriv_zero (t_samp p.1 p.2) f).dirDeriv_eq
    have hcov : ∀ p : G × (Fin 1 → G),
        covIndicator obs (sampledCSymmpiSet obs V ψ (fun z ↦ t_samp z p.2)) p.1 =
          if ψ p.1 ≤ ψ (p.2 0 * p.1) then 1 else 0 := fun p ↦ by
      by_cases h : ψ p.1 ≤ ψ (p.2 0 * p.1)
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot h).elim)]
        exact covIndicator_of_mem ((mem_sampledCSymmpiSet_iff obs V ψ _ (obs p.1) p.1).mpr ⟨h, rfl⟩)
      · rw [ite_eq_right_iff.mpr (fun hmem ↦ (h hmem).elim)]
        exact covIndicator_of_notMem fun hm ↦
          h ((mem_sampledCSymmpiSet_iff obs V ψ _ (obs p.1) p.1).mp hm).1
    have hsum_eval : ∀ φ : G × (Fin 1 → G) → ℝ, (∑ p : G × (Fin 1 → G), φ p) =
        φ (1, fun _ ↦ 1) + φ (1, fun _ ↦ Equiv.swap 0 1) +
          φ (Equiv.swap 0 1, fun _ ↦ 1) + φ (Equiv.swap 0 1, fun _ ↦ Equiv.swap 0 1) := by
      intro φ
      have huniv : (Finset.univ : Finset (G × (Fin 1 → G))) =
          {(1, fun _ ↦ 1), (1, fun _ ↦ Equiv.swap 0 1),
           (Equiv.swap 0 1, fun _ ↦ 1), (Equiv.swap 0 1, fun _ ↦ Equiv.swap 0 1)} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have hne : (Equiv.swap (0 : Fin 2) 1 : G) ≠ 1 := by decide
    have hmul : (Equiv.swap (0 : Fin 2) 1 : G) * Equiv.swap 0 1 = 1 := by decide
    simp only [hdir, hcov, Finset.sum_const_zero, mul_zero, abs_zero, zero_add]
    rw [show Fintype.card (G × (Fin 1 → G)) = 4 by decide, hsum_eval, hsum_eval]
    simp only [f, obs, V, id, t_samp, ψ, mul_one, one_mul, hne, hmul, ↓reduceIte]
    norm_num [α]

end Papers.arxiv_2605_17934
