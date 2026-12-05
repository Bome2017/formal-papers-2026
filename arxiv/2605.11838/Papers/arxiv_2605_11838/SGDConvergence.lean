module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_11838.SecondMoment
public import Papers.arxiv_2605_11838.SpectralClipping
public import Papers.arxiv_2605_11838.TechnicalLemmas
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Papers.arxiv_2605_11838.AppendixInequalities

/-!
# Clipping Bias and Convergence of Spectrally Clipped SGD (Theorem 1)

This module formalizes the clipping bias `Δ_k`, the Section 3 remarks on unclipped bias and
`α = 2` independence, the corrected general-stepsize bound, and Theorem 1 (`theorem:SGD_clipping`,
`eq:SGD_clipping`) from Section 3 and Appendix C.

## Main declarations

* `Papers.arxiv_2605_11838.clipBias`, `Papers.arxiv_2605_11838.clipBias_def`,
  `Papers.arxiv_2605_11838.clipBias_apply`, `Papers.arxiv_2605_11838.clipBias_nonneg`:
  expected squared conditional clipping bias `Δ_k = 𝔼[‖∇f(X_k) - 𝔼[C_τ(G_k) | X_k]‖_F^2]`.
* `Papers.arxiv_2605_11838.clipBias_eq_expected_clip_diff`,
  `Papers.arxiv_2605_11838.unclipped_bias_eq_zero`,
  `Papers.arxiv_2605_11838.clipBias_eq_zero_of_spectralNorm_le`,
  `Papers.arxiv_2605_11838.alpha_two_CAlphaD_and_tau_indep`: Section 3 remarks.
* `Papers.arxiv_2605_11838.sgd_clipping_convergence_of_stepsize`: corrected constant-stepsize
  bound for any `0 < η ≤ 1 / (4 * L)`.
* `Papers.arxiv_2605_11838.sgd_clipping_convergence`: **Theorem 1** (`theorem:SGD_clipping`,
  `eq:SGD_clipping`) for `η = 1 / (4 * L * √K)`.

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{theorem:SGD_clipping}`, `\label{eq:SGD_clipping}` (lines 355--368, 886--974):
  `clipBias`, `clipBias_eq_expected_clip_diff`, `unclipped_bias_eq_zero`,
  `clipBias_eq_zero_of_spectralNorm_le`, `alpha_two_CAlphaD_and_tau_indep`,
  `sgd_clipping_convergence_of_stepsize`, `sgd_clipping_convergence`.

## Formalization Notes

Appendix line 961: dividing `(η^2 L C_{α,d} τ^{2-α} σ^α K) / 2` by
`η K / 4` yields `2 η L C_{α,d} τ^{2-α} σ^α` rather than `(η L C_{α,d} τ^{2-α} σ^α) / 2`. We
prove the corrected general-stepsize bound (`sgd_clipping_convergence_of_stepsize`), while the
headline Theorem 1 (`sgd_clipping_convergence` at `η = 1 / (4 L √K)`) holds verbatim.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Gradient Topology

/-! ### 1. Clipping Bias and Section 3 Remarks -/

section ClippingBiasAndRemarks

/-- Conditional clipping bias `Δ_k = 𝔼[‖∇f(X_k) - 𝔼[C_τ(G_k) | X_k]‖_F^2]` (Theorem 1). -/
def clipBias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (τ : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, ‖∇ f (X k ω) -
    (μ[fun ω' ↦ spectralClip τ (G k ω') | MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 ∂μ

/-- Definitional formula for `clipBias`. -/
theorem clipBias_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (τ : ℝ) (k : ℕ) :
    clipBias μ f X G τ k = ∫ ω, ‖∇ f (X k ω) -
      (μ[fun ω' ↦ spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 ∂μ := by rfl

/-- Evaluation lemma for `clipBias` in `simp` normal form. -/
@[simp, grind =]
theorem clipBias_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (τ : ℝ) (k : ℕ) :
    clipBias μ f X G τ k = ∫ ω, ‖∇ f (X k ω) -
      (μ[fun ω' ↦ spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `clipBias`. -/
theorem clipBias_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (τ : ℝ) (k : ℕ) : 0 ≤ clipBias μ f X G τ k :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Section 3 remark (line 364): under conditional unbiasedness,
`∇f(X_k) - 𝔼[C_τ(G_k) | X_k] =ᵐ 𝔼[G_k - C_τ(G_k) | X_k]`. -/
theorem clipBias_eq_expected_clip_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ : 0 ≤ τ) (k : ℕ) :
    (fun ω ↦ ∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance]) ω) =ᵐ[μ]
      μ[fun ω' ↦ G k ω' - spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance] := by
  have hsub := condExp_sub (hbv.G_integrable k)
    (integrable_spectralClip (μ := μ) hτ (hbv.G_measurable k)).1
    (MeasurableSpace.comap (X k) inferInstance)
  filter_upwards [hbv.unbiased k, hsub] with ω hω1 hω2
  dsimp only [Pi.sub_apply] at hω2; rw [← hω1]; exact hω2.symm

/-- Section 3 remark (line 365): without clipping, conditional unbiasedness makes the bias
`𝔼[‖∇f(X_k) - 𝔼[G_k | X_k]‖_F^2]` vanish identically. -/
theorem unclipped_bias_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (k : ℕ) :
    ∫ ω, ‖∇ f (X k ω) - (μ[G k | MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 ∂μ = 0 := by
  simp [integral_congr_ae ((hbv.unbiased k).mono fun _ hω ↦ by simp [hω] :
    (fun ω ↦ ‖∇ f (X k ω) - (μ[G k | MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2) =ᵐ[μ]
      fun _ ↦ 0)]

/-- When `Matrix.spectralNorm (G k ω) ≤ τ` a.e., spectral clipping does not alter `G_k` and
`clipBias` vanishes. -/
theorem clipBias_eq_zero_of_spectralNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ : 0 ≤ τ) (k : ℕ)
    (hle : ∀ᵐ ω ∂μ, Matrix.spectralNorm (G k ω) ≤ τ) : clipBias μ f X G τ k = 0 := by
  have hce := condExp_congr_ae (m := MeasurableSpace.comap (X k) inferInstance)
    (hle.mono fun _ hω ↦ spectralClip_eq_self_of_spectralNorm_le hτ hω)
  rw [clipBias_def]
  exact (integral_congr_ae (by filter_upwards [hce, hbv.unbiased k] with ω h1 h2; simp [h1, h2] :
    (fun ω ↦ ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
      MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0)).trans (by simp)

/-- Section 3 remark (line 367): at `α = 2`, `C_{2, d} τ^(2 - 2) σ^2 = 4 σ^2`, independent of
the dimension `d` and clipping threshold `τ`. -/
theorem alpha_two_CAlphaD_and_tau_indep (m n : ℕ) (τ σ : ℝ) :
    CAlphaD 2 m n * τ ^ (2 - 2 : ℝ) * σ ^ 2 = 4 * σ ^ 2 := by
  rw [CAlphaD_def]; norm_num [Real.rpow_zero]

end ClippingBiasAndRemarks

/-! ### 2. Convergence of Spectrally Clipped SGD (`theorem:SGD_clipping`) -/

section Theorem1Convergence

private abbrev comapX {Ω : Type*} {m n : ℕ}
    (X : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X k) inferInstance

private lemma condExp_f_succ_le_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hL : 0 < L) (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ η τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ))
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (k : ℕ) :
    μ[fun ω ↦ f (X (k + 1) ω) | MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ] fun ω ↦
      f (X k ω) - (η / 2) * ‖∇ f (X k ω)‖ ^ 2 +
        (η / 2) * ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
          MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 +
        (η ^ 2 * L / 2) * (μ[fun ω' ↦ ‖spectralClip τ (G k ω')‖ ^ 2 |
          MeasurableSpace.comap (X k) inferInstance]) ω := by
  filter_upwards [condExp_f_succ_le_inner hL hf hbdd hbv hX₀ hsgd hη hτ k] with ω hω
  have hy := mul_le_mul_of_nonneg_left (inner_le_young one_pos (∇ f (X k ω))
    (∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω)) hη
  have hid : ⟪∇ f (X k ω), (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω⟫_ℝ =
      ‖∇ f (X k ω)‖ ^ 2 - ⟪∇ f (X k ω), ∇ f (X k ω) -
        (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  rw [hid] at hω; linarith

private lemma integrable_clipBias_integrand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hL : 0 < L) (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {η τ : ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hG_meas : ∀ k, Measurable (G k))
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ)) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hη : 0 ≤ η) (hτ : 0 ≤ τ) (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ f (X k ω) -
      (μ[fun ω' ↦ spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2) μ := by
  let fStar := sInf (Set.range f)
  have hgrad2 := (integrable_grad_of_clippedSGD (μ := μ) hf hL hsgd hX₀ hX_meas
    (fun _ ↦ hη) (fun _ ↦ hτ) fStar (fun Z ↦ csInf_le hbdd (Set.mem_range_self Z)) k).2
  have hclip2 := (integrable_spectralClip (μ := μ) hτ (hG_meas k)).2
  have hsm_ce : StronglyMeasurable (μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) :=
    stronglyMeasurable_condExp.mono (hX_meas k).comap_le
  have hce_sq : Integrable
      (fun ω ↦ ‖(μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω‖ ^ 2) μ :=
    (integrable_condExp (μ := μ) (m := comapX X k)
      (f := fun ω' ↦ ‖spectralClip τ (G k ω')‖ ^ 2)).mono'
      (hsm_ce.norm.pow 2).aestronglyMeasurable
      ((norm_condExp_sq_le_condExp_norm_sq hclip2).mono fun _ h1 ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le h1)
  have hsm_diff := (stronglyMeasurable_of_measurable_matrix
    ((measurable_grad_matrix f).comp (hX_meas k))).sub hsm_ce
  refine ((hgrad2.const_mul 2).add (hce_sq.const_mul 2)).mono'
    (hsm_diff.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
  simpa [norm_neg] using norm_add_sq_le_two_mul (∇ f (X k ω))
    (-(μ[fun ω' ↦ spectralClip τ (G k ω') | comapX X k]) ω)

private lemma sgd_clipping_telescoping {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hL : 0 < L) (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ} (hX₀ : X 0 = fun _ ↦ X₀)
    {η τ : ℝ} (hη_pos : 0 < η) (hτ : 0 ≤ τ)
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ)) {K : ℕ} (hK : 1 ≤ K)
    {c_grad c_err : ℝ} (hc_pos : 0 < c_grad)
    (hstep : ∀ k : ℕ, μ[fun ω ↦ f (X (k + 1) ω) | MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ]
      fun ω ↦ f (X k ω) - c_grad * η * ‖∇ f (X k ω)‖ ^ 2 +
        (η / 2) * ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
          MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 + c_err) :
    Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∫ ω, ‖∇ f (X k ω)‖ ^ 2 ∂μ) ≤
      (f X₀ - sInf (Set.range f)) / (c_grad * η * (K : ℝ)) + c_err / (c_grad * η) +
        (1 / (2 * c_grad * (K : ℝ))) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k := by
  let fStar := sInf (Set.range f)
  have hbi : ∀ k, Integrable (fun ω ↦ ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
      MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2) μ := fun k ↦
    integrable_clipBias_integrand μ hL hf hbdd hbv.X_measurable hbv.G_measurable
      hsgd hX₀ hη_pos.le hτ k
  have htel := telescoping_inf_bound_condExp μ hf hbdd hX₀ hbv.X_measurable hsgd hη_pos.le hτ hK
    (by positivity : 0 < c_grad * η) (fun k ω ↦ ‖∇ f (X k ω)‖ ^ 2)
    (fun k ω ↦ (η / 2) * ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
      MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 + c_err)
    (fun k ↦ (integrable_grad_of_clippedSGD (μ := μ) hf hL hsgd hX₀ hbv.X_measurable
      (fun _ ↦ hη_pos.le) (fun _ ↦ hτ) fStar (fun Z ↦ csInf_le hbdd (Set.mem_range_self Z)) k).2)
    (fun k ↦ ((hbi k).const_mul (η / 2)).add (integrable_const c_err))
    (fun k ↦ (hstep k).mono fun _ hω ↦ by linarith)
  have hR_int : ∀ k, ∫ ω, ((η / 2) * ‖∇ f (X k ω) - (μ[fun ω' ↦ spectralClip τ (G k ω') |
      MeasurableSpace.comap (X k) inferInstance]) ω‖ ^ 2 + c_err) ∂μ =
      (η / 2) * clipBias μ f X G τ k + c_err := fun k ↦ by
    rw [integral_add ((hbi k).const_mul (η / 2)) (integrable_const c_err), integral_const_mul,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, clipBias_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine htel.trans_eq ?_; simp_rw [hR_int]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hc_pos.ne', hη_pos.ne', hK_pos.ne']; ring

/-- General constant-stepsize version of Theorem 1 for any `0 < η ≤ 1 / (4 * L)`. -/
theorem sgd_clipping_convergence_of_stepsize {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hL : 0 < L) (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ} (hX₀ : X 0 = fun _ ↦ X₀)
    {η τ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * L)) (hτ : 0 ≤ τ)
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ)) {K : ℕ} (hK : 1 ≤ K) :
    Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∫ ω, ‖∇ f (X k ω)‖ ^ 2 ∂μ) ≤
      4 * (f X₀ - sInf (Set.range f)) / (η * (K : ℝ)) +
        2 * η * L * CAlphaD α m n * τ ^ (2 - α) * σ ^ α +
        (2 / (K : ℝ)) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k := by
  have htel := sgd_clipping_telescoping hL hf hbdd hbv hX₀ hη_pos hτ hsgd hK
    (c_grad := 1 / 4) (c_err := η ^ 2 * L * CAlphaD α m n * τ ^ (2 - α) * σ ^ α / 2)
    (by norm_num) fun k ↦ by
    filter_upwards [condExp_f_succ_le_general hL hf hbdd hbv hX₀ hsgd hη_pos.le hτ k,
      condExp_norm_sq_spectralClip_le hbv hτ k] with ω h1 h2
    have hm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le zero_le_two)
      hL.le).trans_eq (by field_simp [hL.ne']; norm_num : 2 * (1 / (4 * L)) * L = 1 / 2)
    have h12 : (1 / 4 : ℝ) * η ≤ η / 2 - η ^ 2 * L := by
      have hsub : (1 / 2 : ℝ) ≤ 1 - 2 * η * L := by linarith
      calc (1 / 4 : ℝ) * η = (η / 2) * (1 / 2) := by ring
        _ ≤ (η / 2) * (1 - 2 * η * L) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = η / 2 - η ^ 2 * L := by ring
    have hdrop : (1 / 4 : ℝ) * η * ‖∇ f (X k ω)‖ ^ 2 ≤
        (η / 2) * ‖∇ f (X k ω)‖ ^ 2 - η ^ 2 * L * ‖∇ f (X k ω)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right h12 (sq_nonneg _)).trans_eq (by ring)
    have hmul2 := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η ^ 2 * L / 2)).trans_eq
      (by ring : (η ^ 2 * L / 2) * (2 * ‖∇ f (X k ω)‖ ^ 2 + CAlphaD α m n * τ ^ (2 - α) * σ ^ α) =
        η ^ 2 * L * ‖∇ f (X k ω)‖ ^ 2 + η ^ 2 * L * CAlphaD α m n * τ ^ (2 - α) * σ ^ α / 2)
    linarith
  refine htel.trans_eq ?_; field_simp [hη_pos.ne']; ring

/-- **Theorem 1 (`theorem:SGD_clipping`, `eq:SGD_clipping`)**: for `K ≥ 1` and constant step size
`η = 1 / (4 * L * √K)`, spectrally clipped SGD satisfies the bias-explicit `O(1 / √K)` bound. -/
theorem sgd_clipping_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hL : 0 < L) (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ} (hX₀ : X 0 = fun _ ↦ X₀)
    {K : ℕ} (hK : 1 ≤ K) {η τ : ℝ} (hη : η = 1 / (4 * L * Real.sqrt K)) (hτ : 0 ≤ τ)
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ)) :
    Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∫ ω, ‖∇ f (X k ω)‖ ^ 2 ∂μ) ≤
      16 * L * (f X₀ - sInf (Set.range f)) / Real.sqrt K +
        CAlphaD α m n * τ ^ (2 - α) * σ ^ α / (8 * Real.sqrt K) +
        (2 / (K : ℝ)) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hlow_f : sInf (Set.range f) ≤ f X₀ := csInf_le hbdd (Set.mem_range_self X₀)
  have hnoise_nn : 0 ≤ CAlphaD α m n * τ ^ (2 - α) * σ ^ α := mul_nonneg
    (mul_nonneg (CAlphaD_nonneg α m n) (Real.rpow_nonneg hτ _))
    (Real.rpow_nonneg hbv.sigma_pos.le _)
  have hbias_nn : 0 ≤ ∑ k ∈ Finset.range K, clipBias μ f X G τ k :=
    Finset.sum_nonneg fun k _ ↦ clipBias_nonneg μ f X G τ k
  by_cases hK64 : K < 64
  · have hsqrt_lt : Real.sqrt K < 8 :=
      (Real.sqrt_lt_sqrt hK_pos.le (by exact_mod_cast (by omega : K < 64))).trans_eq
        (show Real.sqrt (8 ^ 2) = 8 from Real.sqrt_sq (by norm_num))
    have hinf0 : Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∫ ω, ‖∇ f (X k ω)‖ ^ 2 ∂μ) ≤ ‖∇ f X₀‖ ^ 2 :=
      (Finset.inf'_le _ (Finset.mem_range.mpr hK)).trans_eq (by simp [hX₀, integral_const])
    have hgrad0 := hf.norm_gradient_sq_le hL (fun Z ↦ csInf_le hbdd (Set.mem_range_self Z)) X₀
    have hfirst : 2 * L * (f X₀ - sInf (Set.range f)) ≤
        16 * L * (f X₀ - sInf (Set.range f)) / Real.sqrt K := by
      rw [le_div_iff₀ hsqrt_pos]; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hlow_f)]
    have h2 : 0 ≤ CAlphaD α m n * τ ^ (2 - α) * σ ^ α / (8 * Real.sqrt K) := by positivity
    have h3 : 0 ≤ (2 / (K : ℝ)) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k := by positivity
    linarith
  · have hsqrt_ge8 : 8 ≤ Real.sqrt K := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)).symm.trans_le
      (Real.sqrt_le_sqrt (by exact_mod_cast (not_lt.mp hK64 : 64 ≤ K)))
    have hη_pos : 0 < η := by rw [hη]; positivity
    have hη_le32 : η ≤ 1 / (32 * L) := by
      rw [hη]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htel := sgd_clipping_telescoping hL hf hbdd hbv hX₀ hη_pos hτ hsgd hK
      (c_grad := 3 / 8) (c_err := (η ^ 2 * L / 7) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α)
      (by norm_num) fun k ↦ by
      filter_upwards [condExp_f_succ_le_general hL hf hbdd hbv hX₀ hsgd hη_pos.le hτ k,
        condExp_norm_sq_spectralClip_young_le hbv hτ (by norm_num : (0 : ℝ) < 1 / 7) k] with ω h1 h2
      have hm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le32
        (by norm_num : (0 : ℝ) ≤ 8)) hL.le).trans_eq
        (by field_simp [hL.ne']; norm_num : 8 * (1 / (32 * L)) * L = 1 / 4)
      have h38 : (3 / 8 : ℝ) * η ≤ η / 2 - 4 * η ^ 2 * L := by
        have hsub : (3 / 4 : ℝ) ≤ 1 - 8 * η * L := by linarith
        calc (3 / 8 : ℝ) * η = (η / 2) * (3 / 4) := by ring
          _ ≤ (η / 2) * (1 - 8 * η * L) := mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = η / 2 - 4 * η ^ 2 * L := by ring
      have hdrop : (3 / 8 : ℝ) * η * ‖∇ f (X k ω)‖ ^ 2 ≤
          (η / 2) * ‖∇ f (X k ω)‖ ^ 2 - 4 * η ^ 2 * L * ‖∇ f (X k ω)‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right h38 (sq_nonneg _)).trans_eq (by ring)
      rw [show 1 + 1 / (1 / 7 : ℝ) = (8 : ℝ) by norm_num,
        show (1 + (1 / 7 : ℝ)) / 4 = (2 / 7 : ℝ) by norm_num] at h2
      have hmul2 := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η ^ 2 * L / 2)).trans_eq
        (by ring : (η ^ 2 * L / 2) * (8 * ‖∇ f (X k ω)‖ ^ 2 +
            2 / 7 * CAlphaD α m n * τ ^ (2 - α) * σ ^ α) =
          4 * η ^ 2 * L * ‖∇ f (X k ω)‖ ^ 2 +
            (η ^ 2 * L / 7) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α)
      linarith
    have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
    have hEq : (f X₀ - sInf (Set.range f)) / ((3 / 8 : ℝ) * η * (K : ℝ)) =
        (32 / 3 : ℝ) * L * (f X₀ - sInf (Set.range f)) / Real.sqrt K := by
      calc _ = (f X₀ - sInf (Set.range f)) /
              ((3 / 8 : ℝ) * (1 / (4 * L * Real.sqrt K)) * (Real.sqrt K * Real.sqrt K)) := by
            rw [hη, hsq]
        _ = _ := by field_simp [hL.ne', hsqrt_pos.ne']; ring
    have h1 := hEq.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (32 / 3 : ℝ) ≤ 16) hL.le)
      (sub_nonneg.mpr hlow_f)) hsqrt_pos.le)
    have h2 : ((η ^ 2 * L / 7) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α) / ((3 / 8 : ℝ) * η) ≤
        CAlphaD α m n * τ ^ (2 - α) * σ ^ α / (8 * Real.sqrt K) :=
      ((show _ = (2 / 21 : ℝ) * (CAlphaD α m n * τ ^ (2 - α) * σ ^ α / Real.sqrt K) from by
        rw [hη]; field_simp [hL.ne', hsqrt_pos.ne']; ring).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num : (2 / 21 : ℝ) ≤ 1 / 8)
          (div_nonneg hnoise_nn hsqrt_pos.le))).trans_eq (by ring)
    have h3 : (1 / (2 * (3 / 8 : ℝ) * (K : ℝ))) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k ≤
        (2 / (K : ℝ)) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k :=
      mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) hK_pos).mpr (by nlinarith))
        hbias_nn
    linarith

end Theorem1Convergence

end Papers.arxiv_2605_11838

end
