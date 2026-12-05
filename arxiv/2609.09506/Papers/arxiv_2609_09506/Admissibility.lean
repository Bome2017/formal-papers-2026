module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Functional
public import Papers.arxiv_2609_09506.Quadrature
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reference Weights, Admissibility Conditions, Orlicz Concentration, and Mixture Sampling

This module formalizes the reference weight $\omega_{\mathcal{L},\rho}$, the alignment factor
$\cos\gamma(x)$, the absolute amplification factor $A_{\mathcal{L},\rho}(x)$, the relative and
absolute admissibility conditions (`ass:relative-admissibility`, `rem:absolute-admissibility`),
the weighted reference magnitude $\mathsf{K}_{\mathcal{L},\rho,\mathsf{W}}$ and its
sub-exponential Orlicz concentration (`ass:reference-weight-concentration`), the sufficient
$L^2_\rho$ admissibility criteria (`eq:relative-admissibility-sufficient`), and mixture sampling
(`lemma:mixed-sampling-relative-admissibility`) from Section 2 (`ssec:weight-approximation`,
`ssec:assumption`, `ssec:reference-weight-concentration`, `ssec:assumptions-discussion`,
`sssec:mixture-sampling`) and Appendix B (`app:mixed-sampling-relative-admissibility`) of
Filip Bělík, Akil Narayan, and John Turnage, *"Constructive Tchakaloff results and well-conditioned
quadrature through randomized least squares"* (`arXiv:2609.09506`).

## Main declarations

- `refWeight`, `cosGamma`, `absAmpFactor`, `norm_refWeight_eq_absAmpFactor_mul_cosGamma`.
- `relGoodSet`, `relTailProb`, `IsRelAdmissible`, `isRelAdmissible_iff_smallBall`,
  `relTailProb_necessary_null`, `isRelAdmissible_of_memLp_inv`.
- `absGoodSet`, `absTailProb`, `IsAbsAdmissible`, `isAbsAdmissible_of_memLp`.
- `refWeightMag`, `integral_refWeightMag`, `HasRefWeightConcentration`,
  `hasRefWeightConcentration_iff_exists_exp_integral_le_two`, `hasRefWeightConcentration_of_bound`.
- `mixDensity`, `mixMeasure`, `isSamplingDensity_mixDensity`, `samplingParamQ_mixDensity_le`,
  `refWeightMag_mixDensity_le`, `mixed_sampling_relative_admissibility`
  (`lemma:mixed-sampling-relative-admissibility`).

## Source correspondence

- `preliminaries.tex`
  (`\label{eq:reference-weight}`–`\label{ass:reference-weight-concentration}`).
- `lemmas.tex`.

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

/-! ### 1. Reference Weight, Alignment Angle, and Amplification Factor -/

section ReferenceWeightAndAlignment

variable {D : Type*} [MeasurableSpace D]

private lemma measurable_rieszRep {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    Measurable (rieszRep φ Lfn) :=
  trialSubmodule_measurable hφ (rieszRep_mem φ Lfn)

/-- Limiting scaled least-squares reference weight `ω_{L,ρ}(x) = star(L x) / τ²(x)`, which equals
`0` on `{τ² = 0}` by division convention (`eq:reference-weight`, `preliminaries.tex:433-451`). -/
def refWeight {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : D) : ℂ :=
  star (rieszRep φ Lfn x) / (τsq x : ℂ)

omit [MeasurableSpace D] in
lemma refWeight_def {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : D) :
    refWeight φ Lfn τsq x = star (rieszRep φ Lfn x) / (τsq x : ℂ) := by rfl

omit [MeasurableSpace D] in
lemma refWeight_eq_zero_of_density_zero {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ} {x : D} (hx : τsq x = 0) :
    refWeight φ Lfn τsq x = 0 := by
  simp [refWeight_def, hx]

lemma measurable_refWeight {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτm : Measurable τsq) : Measurable (refWeight φ Lfn τsq) := by
  have heq : refWeight φ Lfn τsq = fun x ↦ star (rieszRep φ Lfn x) / (τsq x : ℂ) :=
    funext (refWeight_def φ Lfn τsq)
  rw [heq]
  exact (continuous_star.measurable.comp (measurable_rieszRep hφ Lfn)).div
    (Complex.continuous_ofReal.measurable.comp hτm)

omit [MeasurableSpace D] in
lemma norm_refWeight_of_nonneg {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} {x : D} (hx : 0 ≤ τsq x) :
    ‖refWeight φ Lfn τsq x‖ = ‖rieszRep φ Lfn x‖ / τsq x := by
  rw [refWeight_def, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hx]

/-- Alignment factor `cos γ(x) = |L(x)| / (‖L‖_{V*} √k(x))`, set to `1` when `k(x) = 0` (or when
`L = 0`) (`eq:alignment-angle`, `preliminaries.tex:461-478`). -/
def cosGamma (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) : ℝ :=
  if christoffel φ x = 0 ∨ funcOpNorm μ φ Lfn = 0 then 1
  else ‖rieszRep φ Lfn x‖ / (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x))

lemma cosGamma_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) :
    cosGamma μ φ Lfn x =
      if christoffel φ x = 0 ∨ funcOpNorm μ φ Lfn = 0 then 1
      else ‖rieszRep φ Lfn x‖ / (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x)) := by rfl

lemma cosGamma_eq_one_of_christoffel_eq_zero (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {x : D} (hk : christoffel φ x = 0) :
    cosGamma μ φ Lfn x = 1 := by
  simp [cosGamma_def, hk]

lemma cosGamma_eq_one_of_funcOpNorm_eq_zero (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (hL : funcOpNorm μ φ Lfn = 0) (x : D) :
    cosGamma μ φ Lfn x = 1 := by
  simp [cosGamma_def, hL]

lemma cosGamma_eq_of_pos {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {x : D} (hk : 0 < christoffel φ x) :
    cosGamma μ φ Lfn x =
      ‖rieszRep φ Lfn x‖ / (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x)) := by
  have hnorm : funcOpNorm μ φ Lfn ≠ 0 := mt (funcOpNorm_eq_zero_iff hφ Lfn).mp hL
  rw [cosGamma_def]
  split_ifs with h
  · rcases h with h1 | h2
    · exact absurd h1 hk.ne'
    · exact absurd h2 hnorm
  · rfl

lemma measurable_cosGamma {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    Measurable (cosGamma μ φ Lfn) := by
  have hset : MeasurableSet { x : D | christoffel φ x = 0 ∨ funcOpNorm μ φ Lfn = 0 } :=
    (measurable_christoffel hφ (measurableSet_singleton 0)).union
      (measurable_const (measurableSet_singleton 0))
  have hfun : cosGamma μ φ Lfn = fun x ↦
      if christoffel φ x = 0 ∨ funcOpNorm μ φ Lfn = 0 then 1
      else ‖rieszRep φ Lfn x‖ / (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x)) :=
    funext (cosGamma_def μ φ Lfn)
  rw [hfun]
  refine Measurable.ite hset measurable_const ?_
  exact (measurable_rieszRep hφ Lfn).norm.div
    (measurable_const.mul ((measurable_christoffel hφ).sqrt))

lemma cosGamma_nonneg (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) : 0 ≤ cosGamma μ φ Lfn x := by
  rw [cosGamma_def]
  split_ifs with h
  · exact zero_le_one
  · exact div_nonneg (norm_nonneg _) (mul_nonneg (by
      rw [funcOpNorm_def]
      by_cases hE : IsEmpty D
      · exfalso
        refine (not_or.mp h).2 ?_
        rw [funcOpNorm_def]
        have hS : { r : ℝ | ∃ v : trialSubmodule φ,
            v.1 ≠ 0 ∧ r = ‖Lfn v‖ / Real.sqrt (∫ y, ‖v.1 y‖ ^ 2 ∂μ) } = ∅ := by
          ext r
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨v, hv_ne, _⟩
          exact hv_ne (funext fun y ↦ hE.elim y)
        rw [hS, Real.sSup_empty]
      · refine Real.sSup_nonneg ?_
        rintro _ ⟨v, _, rfl⟩
        exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

lemma cosGamma_le_one {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) :
    cosGamma μ φ Lfn x ≤ 1 := by
  rw [cosGamma_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hk_pos : 0 < christoffel φ x :=
      lt_of_le_of_ne (christoffel_nonneg φ x) (Ne.symm h.1)
    have hn_pos : 0 < funcOpNorm μ φ Lfn :=
      lt_of_le_of_ne (funcOpNorm_nonneg hφ Lfn) (Ne.symm h.2)
    have hden_pos : 0 < funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) :=
      mul_pos hn_pos (Real.sqrt_pos.mpr hk_pos)
    exact (div_le_one hden_pos).mpr (norm_rieszRep_eval_le hφ Lfn x)

lemma norm_rieszRep_eq_funcOpNorm_mul_sqrt_christoffel_mul_cosGamma
    {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) :
    ‖rieszRep φ Lfn x‖ =
      funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) * cosGamma μ φ Lfn x := by
  rw [cosGamma_def]
  split_ifs with h
  · rw [mul_one]
    have hle := norm_rieszRep_eval_le hφ Lfn x
    rcases h with hk | hn
    · simp only [hk, Real.sqrt_zero, mul_zero] at hle ⊢
      exact le_antisymm hle (norm_nonneg _)
    · simp only [hn, zero_mul] at hle ⊢
      exact le_antisymm hle (norm_nonneg _)
  · push Not at h
    have hk_pos : 0 < christoffel φ x :=
      lt_of_le_of_ne (christoffel_nonneg φ x) (Ne.symm h.1)
    have hn_pos : 0 < funcOpNorm μ φ Lfn :=
      lt_of_le_of_ne (funcOpNorm_nonneg hφ Lfn) (Ne.symm h.2)
    have hden : funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) ≠ 0 :=
      (mul_pos hn_pos (Real.sqrt_pos.mpr hk_pos)).ne'
    exact (mul_div_cancel₀ _ hden).symm

/-- Absolute amplification factor `A_{L,ρ}(x) = ‖L‖_{V*} √k(x) / τ²(x)`
(`eq:absolute-amplification`, `rem:absolute-admissibility`). -/
def absAmpFactor (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (x : D) : ℝ :=
  funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) / τsq x

lemma absAmpFactor_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (x : D) :
    absAmpFactor μ φ Lfn τsq x =
      funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) / τsq x := by rfl

lemma absAmpFactor_nonneg {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} {x : D} (hx : 0 ≤ τsq x) :
    0 ≤ absAmpFactor μ φ Lfn τsq x := by
  rw [absAmpFactor_def]
  exact div_nonneg (mul_nonneg (funcOpNorm_nonneg hφ Lfn) (Real.sqrt_nonneg _)) hx

lemma measurable_absAmpFactor {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτm : Measurable τsq) :
    Measurable (absAmpFactor μ φ Lfn τsq) := by
  have heq : absAmpFactor μ φ Lfn τsq =
      fun x ↦ funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) / τsq x :=
    funext (absAmpFactor_def μ φ Lfn τsq)
  rw [heq]
  exact (measurable_const.mul (measurable_christoffel hφ).sqrt).div hτm

/-- Fundamental relation `|ω_{L,ρ}(x)| = A_{L,ρ}(x) cos γ(x)` whenever `τ²(x) ≥ 0`. -/
theorem norm_refWeight_eq_absAmpFactor_mul_cosGamma {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} {x : D} (hx : 0 ≤ τsq x) :
    ‖refWeight φ Lfn τsq x‖ = absAmpFactor μ φ Lfn τsq x * cosGamma μ φ Lfn x := by
  rw [norm_refWeight_of_nonneg φ Lfn hx, absAmpFactor_def, div_mul_eq_mul_div,
    norm_rieszRep_eq_funcOpNorm_mul_sqrt_christoffel_mul_cosGamma hφ Lfn x]

end ReferenceWeightAndAlignment

/-! ### 2. Tail Events, Relative/Absolute Admissibility, and L² Sufficient Criteria -/

section AdmissibilityConditions

variable {D : Type*} [MeasurableSpace D]

/-- Relative good-node set `G_J^{rel} = {x : cos γ(x) > J^{-1/2}}`
(`ls-positive-weights.tex:285`). -/
def relGoodSet (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (J : ℝ) : Set D :=
  { x : D | J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn x }

lemma relGoodSet_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (J : ℝ) :
    relGoodSet μ φ Lfn J = { x : D | J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn x } := by rfl

lemma mem_relGoodSet_iff (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (J : ℝ) (x : D) :
    x ∈ relGoodSet μ φ Lfn J ↔ J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn x := Iff.rfl

lemma compl_relGoodSet (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (J : ℝ) :
    (relGoodSet μ φ Lfn J)ᶜ = { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) } := by
  ext x; simp [mem_relGoodSet_iff]

lemma measurableSet_relGoodSet {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (J : ℝ) :
    MeasurableSet (relGoodSet μ φ Lfn J) :=
  measurableSet_lt measurable_const (measurable_cosGamma hφ Lfn)

/-- Relative amplification tail probability `p_J = ρ({x : cos γ(x) ≤ J^{-1/2}})`
(`eq:relative-amplification-tail`). -/
def relTailProb (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) : ℝ :=
  (samplingMeasure μ τsq).real (relGoodSet μ φ Lfn J)ᶜ

lemma relTailProb_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    relTailProb μ φ Lfn τsq J = (samplingMeasure μ τsq).real (relGoodSet μ φ Lfn J)ᶜ := by rfl

lemma relTailProb_nonneg (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    0 ≤ relTailProb μ φ Lfn τsq J := by
  rw [relTailProb_def]
  exact measureReal_nonneg

lemma relTailProb_le_one {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (J : ℝ) :
    relTailProb μ φ Lfn τsq J ≤ 1 := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  rw [relTailProb_def]
  exact measureReal_le_one

lemma relTailProb_eq_measureReal (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    relTailProb μ φ Lfn τsq J =
      (samplingMeasure μ τsq).real { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) } := by
  rw [relTailProb_def, compl_relGoodSet]

/-- Absolute good-node set `G_J^{abs} = {x : A_{L,ρ}(x) < √J}`
(`ls-positive-weights.tex:295`). -/
def absGoodSet (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) : Set D :=
  { x : D | absAmpFactor μ φ Lfn τsq x < Real.sqrt J }

lemma absGoodSet_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    absGoodSet μ φ Lfn τsq J = { x : D | absAmpFactor μ φ Lfn τsq x < Real.sqrt J } := by rfl

lemma mem_absGoodSet_iff (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) (x : D) :
    x ∈ absGoodSet μ φ Lfn τsq J ↔ absAmpFactor μ φ Lfn τsq x < Real.sqrt J := Iff.rfl

lemma compl_absGoodSet (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    (absGoodSet μ φ Lfn τsq J)ᶜ = { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x } := by
  ext x; simp [mem_absGoodSet_iff]

lemma measurableSet_absGoodSet {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτm : Measurable τsq) (J : ℝ) :
    MeasurableSet (absGoodSet μ φ Lfn τsq J) :=
  measurableSet_lt (measurable_absAmpFactor hφ Lfn hτm) measurable_const

/-- Absolute amplification tail probability `q_J = ρ({x : A_{L,ρ}(x) ≥ √J})`
(`rem:absolute-admissibility`). -/
def absTailProb (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) : ℝ :=
  (samplingMeasure μ τsq).real (absGoodSet μ φ Lfn τsq J)ᶜ

lemma absTailProb_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    absTailProb μ φ Lfn τsq J = (samplingMeasure μ τsq).real (absGoodSet μ φ Lfn τsq J)ᶜ := by rfl

lemma absTailProb_nonneg (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    0 ≤ absTailProb μ φ Lfn τsq J := by
  rw [absTailProb_def]
  exact measureReal_nonneg

lemma absTailProb_le_one {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (J : ℝ) :
    absTailProb μ φ Lfn τsq J ≤ 1 := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  rw [absTailProb_def]
  exact measureReal_le_one

lemma absTailProb_eq_measureReal (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    absTailProb μ φ Lfn τsq J =
      (samplingMeasure μ τsq).real { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x } := by
  rw [absTailProb_def, compl_absGoodSet]

/-- Relative admissibility condition (`ass:relative-admissibility`, `preliminaries.tex:484-517`):
`Q < ∞` and `J p_J → 0` as `J → ∞`. -/
def IsRelAdmissible (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) : Prop :=
  samplingParamQ μ φ τsq ≠ ⊤ ∧
    Tendsto (fun J : ℝ ↦ J * relTailProb μ φ Lfn τsq J) atTop (𝓝 0)

lemma isRelAdmissible_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) :
    IsRelAdmissible μ φ Lfn τsq =
      (samplingParamQ μ φ τsq ≠ ⊤ ∧
        Tendsto (fun J : ℝ ↦ J * relTailProb μ φ Lfn τsq J) atTop (𝓝 0)) := by rfl

/-- Absolute admissibility condition (`rem:absolute-admissibility`, `preliminaries.tex:520-548`):
`Q < ∞` and `J q_J → 0` as `J → ∞`. -/
def IsAbsAdmissible (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) : Prop :=
  samplingParamQ μ φ τsq ≠ ⊤ ∧
    Tendsto (fun J : ℝ ↦ J * absTailProb μ φ Lfn τsq J) atTop (𝓝 0)

lemma isAbsAdmissible_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) :
    IsAbsAdmissible μ φ Lfn τsq =
      (samplingParamQ μ φ τsq ≠ ⊤ ∧
        Tendsto (fun J : ℝ ↦ J * absTailProb μ φ Lfn τsq J) atTop (𝓝 0)) := by rfl

/-- Equivalence between the small-ball formulation `ρ({cos γ ≤ ε}) / ε² → 0` (`ε → 0⁺`) and
`J p_J → 0` (`J → ∞`) (`ass:relative-admissibility`, `eq:relative-admissibility-small-ball`). -/
theorem isRelAdmissible_iff_smallBall (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) :
    IsRelAdmissible μ φ Lfn τsq ↔
      samplingParamQ μ φ τsq ≠ ⊤ ∧
        Tendsto (fun ε : ℝ ↦
          (samplingMeasure μ τsq).real { x : D | cosGamma μ φ Lfn x ≤ ε } / ε ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
  rw [isRelAdmissible_def]
  refine and_congr_right fun _ ↦ ⟨fun hJ ↦ ?_, fun hε ↦ ?_⟩
  · have htend : Tendsto (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) (𝓝[>] 0) atTop := by
      have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have hsq : Tendsto (fun t : ℝ ↦ t ^ (2 : ℕ)) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      refine (hsq.comp hinv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [Real.rpow_neg hε.le]
    refine (hJ.comp htend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hrpow : (ε ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = ε := by
      rw [← Real.rpow_mul hε.le]
      norm_num
    have hpow2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [Real.rpow_neg hε.le, Real.rpow_two]
    dsimp only [Function.comp_apply]
    rw [relTailProb_eq_measureReal, hrpow, hpow2, inv_mul_eq_div]
  · have htend : Tendsto (fun J : ℝ ↦ J ^ (-(1 / 2 : ℝ))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop (by norm_num),
        eventually_atTop.mpr ⟨1, fun J hJ ↦ Real.rpow_pos_of_pos (by linarith) _⟩⟩
    refine (hε.comp htend).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with J (hJ : 1 ≤ J)
    have hJpos : 0 < J := by linarith
    have hsq : (J ^ (-(1 / 2 : ℝ))) ^ 2 = J⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJpos.le]
      norm_num [Real.rpow_neg hJpos.le]
    dsimp only [Function.comp_apply]
    rw [relTailProb_eq_measureReal, hsq, div_inv_eq_mul, mul_comm]

/-- Necessary condition for relative admissibility (`preliminaries.tex:941`, `subspaces.tex:26`):
`ρ({x | L(x) = 0 ∧ k(x) > 0}) = 0`. -/
theorem relTailProb_necessary_null {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hadm : IsRelAdmissible μ φ Lfn τsq) :
    samplingMeasure μ τsq { x : D | rieszRep φ Lfn x = 0 ∧ 0 < christoffel φ x } = 0 := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  set E := { x : D | rieszRep φ Lfn x = 0 ∧ 0 < christoffel φ x }
  have hsub : ∀ J : ℝ, 1 ≤ J → E ⊆ { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) } := by
    intro J hJ x hx
    change cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ))
    rw [cosGamma_eq_of_pos hφ hL hx.2, hx.1, norm_zero, zero_div]
    exact Real.rpow_nonneg (by linarith) _
  have hle : ∀ᶠ J : ℝ in atTop,
      J * (samplingMeasure μ τsq).real E ≤ J * relTailProb μ φ Lfn τsq J := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with J hJ
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [relTailProb_eq_measureReal]
    exact measureReal_mono (hsub J hJ)
  have hzero : (samplingMeasure μ τsq).real E = 0 := by
    by_contra hne
    have hpos : 0 < (samplingMeasure μ τsq).real E :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hdiv : Tendsto
        (fun J : ℝ ↦ (J * relTailProb μ φ Lfn τsq J) / (samplingMeasure μ τsq).real E)
        atTop (𝓝 0) := by
      simpa using hadm.2.div_const ((samplingMeasure μ τsq).real E)
    have hbound : ∀ᶠ J : ℝ in atTop,
        J ≤ (J * relTailProb μ φ Lfn τsq J) / (samplingMeasure μ τsq).real E := by
      filter_upwards [hle] with J hJ
      exact (le_div_iff₀ hpos).mpr hJ
    exact not_tendsto_atTop_of_tendsto_nhds hdiv
      (tendsto_atTop_mono' atTop hbound tendsto_id)
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero
  exact hzero.resolve_right (measure_ne_top _ _)

/-- Sufficient `L²_ρ` condition for relative admissibility
(`eq:relative-admissibility-sufficient`, `preliminaries.tex:900-909`): if `Q < ∞`, `cos γ > 0`
`ρ`-a.e., and `(cos γ)⁻¹ ∈ L²_ρ`, then `J p_J → 0`. -/
theorem isRelAdmissible_of_memLp_inv {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤)
    (hpos_ae : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x)
    (hL2 : MemLp (fun x ↦ (cosGamma μ φ Lfn x)⁻¹) 2 (samplingMeasure μ τsq)) :
    IsRelAdmissible μ φ Lfn τsq := by
  refine ⟨hQ, ?_⟩
  set ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  have hint : Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ 2) ρ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2.norm.integrable_sq
  have hmeas_cos : Measurable (cosGamma μ φ Lfn) := measurable_cosGamma hφ Lfn
  have hbound : ∀ J : ℝ, 1 ≤ J →
      J * relTailProb μ φ Lfn τsq J ≤
        ∫ x in { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) },
          (cosGamma μ φ Lfn x)⁻¹ ^ 2 ∂ρ := by
    intro J hJ
    set S := { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) }
    have hS_meas : MeasurableSet S := hmeas_cos measurableSet_Iic
    have hJpos : 0 < J := by linarith
    have hae_le : ∀ᵐ x ∂ρ.restrict S, J ≤ (cosGamma μ φ Lfn x)⁻¹ ^ 2 := by
      filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hpos_ae] with x hxS hcx
      have hx_le : cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) := hxS
      have hsq : (cosGamma μ φ Lfn x) ^ 2 ≤ J⁻¹ := by
        calc
          (cosGamma μ φ Lfn x) ^ 2 ≤ (J ^ (-(1 / 2 : ℝ))) ^ 2 :=
              sq_le_sq' (by linarith [Real.rpow_nonneg hJpos.le (-(1 / 2 : ℝ))]) hx_le
          _ = J⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hJpos.le]
              norm_num [Real.rpow_neg hJpos.le]
      have hcx_sq : 0 < (cosGamma μ φ Lfn x) ^ 2 := sq_pos_of_pos hcx
      rw [inv_pow]
      have hinv := (inv_le_inv₀ (inv_pos.mpr hJpos) hcx_sq).mpr hsq
      simpa using hinv
    have hint_S : IntegrableOn (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ 2) S ρ := hint.integrableOn
    have hint_c : IntegrableOn (fun _ : D ↦ J) S ρ := integrableOn_const
    have hmono := setIntegral_mono_ae_restrict hint_c hint_S hae_le
    simpa only [relTailProb_eq_measureReal, setIntegral_const, smul_eq_mul, mul_comm J] using hmono
  have htend_int : Tendsto (fun J : ℝ ↦
      ∫ x in { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) },
        (cosGamma μ φ Lfn x)⁻¹ ^ 2 ∂ρ) atTop (𝓝 0) := by
    have hdec : Tendsto (fun J : ℝ ↦
        ∫ x, { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) }.indicator
          (fun y ↦ (cosGamma μ φ Lfn y)⁻¹ ^ 2) x ∂ρ) atTop (𝓝 (∫ _ : D, (0 : ℝ) ∂ρ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ 2) ?_ ?_ hint ?_
      · refine Eventually.of_forall fun J ↦ ?_
        exact ((hmeas_cos.inv.pow_const 2).indicator
          (hmeas_cos measurableSet_Iic)).aestronglyMeasurable
      · refine Eventually.of_forall fun J ↦ ae_of_all _ fun x ↦ ?_
        by_cases hx : x ∈ { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) }
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact sq_nonneg _
      · filter_upwards [hpos_ae] with x hcx
        have ht_eps : ∀ᶠ J : ℝ in atTop, J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn x := by
          exact (tendsto_rpow_neg_atTop (by norm_num)).eventually (Iio_mem_nhds hcx)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht_eps] with J hJlt
        have hnot : x ∉ { y : D | cosGamma μ φ Lfn y ≤ J ^ (-(1 / 2 : ℝ)) } :=
          not_le.mpr hJlt
        rw [Set.indicator_of_notMem hnot]
    rw [integral_zero] at hdec
    refine hdec.congr fun J ↦ ?_
    have hS : MeasurableSet { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) } :=
      hmeas_cos measurableSet_Iic
    rw [integral_indicator hS]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_int ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with J hJ
    exact mul_nonneg (by linarith) (relTailProb_nonneg μ φ Lfn τsq J)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with J hJ
    exact hbound J hJ

/-- Sufficient `L²_ρ` condition for absolute admissibility (`preliminaries.tex:910-913`): if
`Q < ∞` and `A_{L,ρ} ∈ L²_ρ`, then `J q_J → 0`. -/
theorem isAbsAdmissible_of_memLp {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤)
    (hL2 : MemLp (absAmpFactor μ φ Lfn τsq) 2 (samplingMeasure μ τsq)) :
    IsAbsAdmissible μ φ Lfn τsq := by
  refine ⟨hQ, ?_⟩
  set ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  have hint : Integrable (fun x ↦ (absAmpFactor μ φ Lfn τsq x) ^ 2) ρ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2.norm.integrable_sq
  have hmeas_A : Measurable (absAmpFactor μ φ Lfn τsq) :=
    measurable_absAmpFactor hφ Lfn hτ.measurable
  have hbound : ∀ J : ℝ, 0 ≤ J →
      J * absTailProb μ φ Lfn τsq J ≤
        ∫ x in { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x },
          (absAmpFactor μ φ Lfn τsq x) ^ 2 ∂ρ := by
    intro J hJ
    set S := { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x }
    have hS_meas : MeasurableSet S := hmeas_A measurableSet_Ici
    have hae_le : ∀ᵐ x ∂ρ.restrict S, J ≤ (absAmpFactor μ φ Lfn τsq x) ^ 2 := by
      filter_upwards [ae_restrict_mem hS_meas] with x hxS
      have hx : Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x := hxS
      calc
        J = (Real.sqrt J) ^ 2 := (Real.sq_sqrt hJ).symm
        _ ≤ (absAmpFactor μ φ Lfn τsq x) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg J]) hx
    have hint_S : IntegrableOn (fun x ↦ (absAmpFactor μ φ Lfn τsq x) ^ 2) S ρ :=
      hint.integrableOn
    have hint_c : IntegrableOn (fun _ : D ↦ J) S ρ := integrableOn_const
    have hmono := setIntegral_mono_ae_restrict hint_c hint_S hae_le
    simpa only [absTailProb_eq_measureReal, setIntegral_const, smul_eq_mul, mul_comm J] using hmono
  have htend_int : Tendsto (fun J : ℝ ↦
      ∫ x in { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x },
        (absAmpFactor μ φ Lfn τsq x) ^ 2 ∂ρ) atTop (𝓝 0) := by
    have hdec : Tendsto (fun J : ℝ ↦
        ∫ x, { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x }.indicator
          (fun y ↦ (absAmpFactor μ φ Lfn τsq y) ^ 2) x ∂ρ) atTop (𝓝 (∫ _ : D, (0 : ℝ) ∂ρ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (absAmpFactor μ φ Lfn τsq x) ^ 2) ?_ ?_ hint ?_
      · refine Eventually.of_forall fun J ↦ ?_
        exact ((hmeas_A.pow_const 2).indicator (hmeas_A measurableSet_Ici)).aestronglyMeasurable
      · refine Eventually.of_forall fun J ↦ ae_of_all _ fun x ↦ ?_
        by_cases hx : x ∈ { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x }
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact sq_nonneg _
      · filter_upwards [ae_samplingMeasure_density_pos hτ] with x _
        have ht_big : ∀ᶠ J : ℝ in atTop, absAmpFactor μ φ Lfn τsq x < Real.sqrt J := by
          refine eventually_atTop.mpr ⟨(absAmpFactor μ φ Lfn τsq x) ^ 2 + 1, fun J hJ ↦ ?_⟩
          have hnn : 0 ≤ absAmpFactor μ φ Lfn τsq x :=
            absAmpFactor_nonneg hφ Lfn (hτ.nonneg x)
          exact Real.lt_sqrt_of_sq_lt (by linarith)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht_big] with J hJgt
        have hnot : x ∉ { y : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq y } :=
          not_le.mpr hJgt
        rw [Set.indicator_of_notMem hnot]
    rw [integral_zero] at hdec
    refine hdec.congr fun J ↦ ?_
    have hS : MeasurableSet { x : D | Real.sqrt J ≤ absAmpFactor μ φ Lfn τsq x } :=
      hmeas_A measurableSet_Ici
    rw [integral_indicator hS]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_int ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with J hJ
    exact mul_nonneg hJ (absTailProb_nonneg μ φ Lfn τsq J)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with J hJ
    exact hbound J hJ

end AdmissibilityConditions

/-! ### 3. Weighted Reference Magnitude and Sub-Exponential Concentration -/

section ReferenceWeightConcentration

variable {D : Type*} [MeasurableSpace D]

/-- Weighted reference magnitude `K_{L,ρ,W}(x) = |ω_{L,ρ}(x)| / W(x)`
(`eq:weighted-reference-magnitude`, `preliminaries.tex:569-574`). -/
def refWeightMag {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq W : D → ℝ) (x : D) : ℝ :=
  ‖refWeight φ Lfn τsq x‖ / W x

omit [MeasurableSpace D] in
lemma refWeightMag_def {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq W : D → ℝ) (x : D) :
    refWeightMag φ Lfn τsq W x = ‖refWeight φ Lfn τsq x‖ / W x := by rfl

omit [MeasurableSpace D] in
lemma refWeightMag_nonneg {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} (hW : ∀ x, 0 ≤ W x) (x : D) :
    0 ≤ refWeightMag φ Lfn τsq W x :=
  div_nonneg (norm_nonneg _) (hW x)

lemma measurable_refWeightMag {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} (hτm : Measurable τsq) (hWm : Measurable W) :
    Measurable (refWeightMag φ Lfn τsq W) := by
  have heq : refWeightMag φ Lfn τsq W = fun x ↦ ‖refWeight φ Lfn τsq x‖ / W x :=
    funext (refWeightMag_def φ Lfn τsq W)
  rw [heq]
  exact (measurable_refWeight hφ Lfn hτm).norm.div hWm

lemma refWeightMag_eq_absAmpFactor_mul_cosGamma_div {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} {x : D} (hx : 0 ≤ τsq x) :
    refWeightMag φ Lfn τsq W x =
      absAmpFactor μ φ Lfn τsq x * cosGamma μ φ Lfn x / W x := by
  rw [refWeightMag_def, norm_refWeight_eq_absAmpFactor_mul_cosGamma hφ Lfn hx]

/-- Integrability equivalence between `K_{L,ρ,W}` under `ρ` and `|L| / W` under `μ`. -/
theorem integrable_refWeightMag_iff {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) :
    Integrable (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) ↔
      Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ := by
  rw [integrable_samplingMeasure_iff hτ (refWeightMag φ Lfn τsq W)]
  refine integrable_congr ?_
  filter_upwards [hτ.ae_coverage] with x hx
  by_cases h0 : τsq x = 0
  · have hk0 : christoffel φ x = 0 := hx h0
    have hL0 : rieszRep φ Lfn x = 0 := by
      have hle := norm_rieszRep_eval_le hφ Lfn x
      rw [hk0, Real.sqrt_zero, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simp [h0, hL0]
  · rw [smul_eq_mul, refWeightMag_def, norm_refWeight_of_nonneg φ Lfn (hτ.nonneg x)]
    field_simp [h0]

/-- Expectation invariance `E_ρ[K_{L,ρ,W}] = ∫ |L| / W dμ` (`eq:reference-weight-mean`). -/
theorem integral_refWeightMag {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) :
    ∫ x, refWeightMag φ Lfn τsq W x ∂samplingMeasure μ τsq =
      ∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ := by
  rw [integral_samplingMeasure hτ (refWeightMag φ Lfn τsq W)]
  refine integral_congr_ae ?_
  filter_upwards [hτ.ae_coverage] with x hx
  by_cases h0 : τsq x = 0
  · have hk0 : christoffel φ x = 0 := hx h0
    have hL0 : rieszRep φ Lfn x = 0 := by
      have hle := norm_rieszRep_eval_le hφ Lfn x
      rw [hk0, Real.sqrt_zero, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simp [h0, hL0]
  · rw [smul_eq_mul, refWeightMag_def, norm_refWeight_of_nonneg φ Lfn (hτ.nonneg x)]
    field_simp [h0]

/-- Positivity of `∫ |L| / W dμ` whenever `L ≠ 0`, `W > 0`, and `|L| / W ∈ L¹_μ`. -/
theorem integral_norm_rieszRep_div_pos {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {W : D → ℝ} (hWp : ∀ x, 0 < W x)
    (hint : Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ) :
    0 < ∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ div_nonneg (norm_nonneg _) (hWp x).le) ?_
  intro h0
  have hae : (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ div_nonneg (norm_nonneg _) (hWp x).le) hint).mp h0.symm
  have hL0 : (fun x ↦ ‖rieszRep φ Lfn x‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae] with x hx
    have hx' : ‖rieszRep φ Lfn x‖ / W x = 0 := hx
    have hnx : ‖rieszRep φ Lfn x‖ = 0 :=
      (div_eq_zero_iff.mp hx').resolve_right (hWp x).ne'
    simp [hnx]
  have hint0 : ∫ x, ‖rieszRep φ Lfn x‖ ^ 2 ∂μ = 0 := by
    rw [integral_congr_ae hL0, integral_zero]
  have hfn0 : funcOpNorm μ φ Lfn = 0 := by
    rw [funcOpNorm_eq_l2Norm_rieszRep hφ Lfn, hint0, Real.sqrt_zero]
  exact hL ((funcOpNorm_eq_zero_iff hφ Lfn).mp hfn0)

/-- Reference-weight concentration (`ass:reference-weight-concentration`, `preliminaries.tex:595`):
sub-exponential Orlicz norm `‖K_{L,ρ,W}(X)‖_{ψ_1} < ∞`. -/
def HasRefWeightConcentration (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq W : D → ℝ) : Prop :=
  MemOrliczPsi 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq)

lemma hasRefWeightConcentration_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq W : D → ℝ) :
    HasRefWeightConcentration μ φ Lfn τsq W =
      MemOrliczPsi 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) := by rfl

/-- Equivalence between `HasRefWeightConcentration` (`MemOrliczPsi 1`) and the paper's explicit
exponential-moment condition `∃ c > 0, Integrable (exp(|K|/c)) ∧ ∫ exp(|K|/c) dρ ≤ 2`
(`eq:reference-weight-concentration`, `preliminaries.tex:603-618`). -/
theorem hasRefWeightConcentration_iff_exists_exp_integral_le_two {μ : Measure D} {N : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (hWm : Measurable W) (hWp : ∀ x, 0 ≤ W x) :
    HasRefWeightConcentration μ φ Lfn τsq W ↔
      ∃ c : ℝ, 0 < c ∧
        Integrable (fun x ↦ Real.exp (refWeightMag φ Lfn τsq W x / c)) (samplingMeasure μ τsq) ∧
        ∫ x, Real.exp (refWeightMag φ Lfn τsq W x / c) ∂samplingMeasure μ τsq ≤ 2 := by
  set ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  set K := refWeightMag φ Lfn τsq W
  have hKm : Measurable K := measurable_refWeightMag hφ Lfn hτ.measurable hWm
  have hKa : AEStronglyMeasurable K ρ := hKm.aestronglyMeasurable
  have hKnn : ∀ x, 0 ≤ K x := fun x ↦ refWeightMag_nonneg φ Lfn hWp x
  have hKabs : ∀ x, |K x| = K x := fun x ↦ abs_of_nonneg (hKnn x)
  rw [hasRefWeightConcentration_def, memOrliczPsi_iff_lt_top]
  constructor
  · intro hlt
    obtain ⟨c, hcpos, hcle⟩ : ∃ c : ℝ≥0, 0 < c ∧ eOrliczPsiNorm 1 K ρ ≤ (c : ℝ≥0∞) := by
      rcases eq_or_ne (eOrliczPsiNorm 1 K ρ) 0 with h0 | hne
      · exact ⟨1, one_pos, by rw [h0]; exact bot_le⟩
      · have h_nn : (eOrliczPsiNorm 1 K ρ).toNNReal + 1 > 0 := by positivity
        refine ⟨(eOrliczPsiNorm 1 K ρ).toNNReal + 1, h_nn, ?_⟩
        calc
          eOrliczPsiNorm 1 K ρ = ((eOrliczPsiNorm 1 K ρ).toNNReal : ℝ≥0∞) :=
              (ENNReal.coe_toNNReal hlt.ne).symm
          _ ≤ (((eOrliczPsiNorm 1 K ρ).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
              exact_mod_cast le_self_add
    have hlint_psi : ∫⁻ x, ENNReal.ofReal (psiOrlicz 1 (|K x| / (c : ℝ))) ∂ρ ≤ 1 :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_one hKa hcpos).mp hcle
    have hlint_exp : ∫⁻ x, ENNReal.ofReal (Real.exp (K x / (c : ℝ))) ∂ρ ≤ 2 := by
      have hfun : (fun x ↦ ENNReal.ofReal (Real.exp (K x / (c : ℝ)))) =
          fun x ↦ ENNReal.ofReal (psiOrlicz 1 (|K x| / (c : ℝ))) + 1 := by
        ext x
        rw [psiOrlicz_def, Real.rpow_one, hKabs x]
        have hexp_ge : (1 : ℝ) ≤ Real.exp (K x / (c : ℝ)) :=
          Real.one_le_exp (div_nonneg (hKnn x) hcpos.le)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hexp_ge) zero_le_one]
        congr 1; ring
      rw [hfun, lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
      calc
        (∫⁻ x, ENNReal.ofReal (psiOrlicz 1 (|K x| / (c : ℝ))) ∂ρ) + 1 ≤ 1 + 1 :=
            add_le_add_left hlint_psi 1
        _ = 2 := by norm_num
    have hexp_m : AEStronglyMeasurable (fun x ↦ Real.exp (K x / (c : ℝ))) ρ :=
      (Real.continuous_exp.measurable.comp (hKm.div_const (c : ℝ))).aestronglyMeasurable
    have hexp_fin : HasFiniteIntegral (fun x ↦ Real.exp (K x / (c : ℝ))) ρ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)).mpr
        (lt_of_le_of_lt hlint_exp (by norm_num))
    have hexp_int : Integrable (fun x ↦ Real.exp (K x / (c : ℝ))) ρ := ⟨hexp_m, hexp_fin⟩
    refine ⟨(c : ℝ), hcpos, hexp_int, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hexp_int
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
    exact ENNReal.ofReal_le_ofReal_iff (by norm_num) |>.mp (by rw [hof]; exact_mod_cast hlint_exp)
  · rintro ⟨c, hcpos, hexp_int, hint_le⟩
    let c0 : ℝ≥0 := ⟨c, hcpos.le⟩
    have hc0_pos : 0 < c0 := hcpos
    have hlint_exp : ∫⁻ x, ENNReal.ofReal (Real.exp (K x / c)) ∂ρ ≤ 2 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hexp_int
        (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
      rw [← hof]
      simpa using ENNReal.ofReal_le_ofReal hint_le
    have hlint_psi : ∫⁻ x, ENNReal.ofReal (psiOrlicz 1 (|K x| / (c0 : ℝ))) ∂ρ ≤ 1 := by
      have hfun : (fun x ↦ ENNReal.ofReal (Real.exp (K x / c))) =
          fun x ↦ ENNReal.ofReal (psiOrlicz 1 (|K x| / (c0 : ℝ))) + 1 := by
        ext x
        rw [psiOrlicz_def, Real.rpow_one, hKabs x]
        have hc0_eq : (c0 : ℝ) = c := rfl
        have hexp_ge : (1 : ℝ) ≤ Real.exp (K x / (c0 : ℝ)) :=
          Real.one_le_exp (div_nonneg (hKnn x) hcpos.le)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hexp_ge) zero_le_one,
          hc0_eq, sub_add_cancel]
      rw [hfun, lintegral_add_right _ measurable_const, lintegral_one, measure_univ] at hlint_exp
      exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
        (by simpa [one_add_one_eq_two] using hlint_exp)
    exact lt_of_le_of_lt ((eOrliczPsiNorm_le_coe_iff zero_lt_one hKa hc0_pos).mpr hlint_psi)
      ENNReal.coe_lt_top

/-- Any uniformly bounded `K_{L,ρ,W}` satisfies `HasRefWeightConcentration` with explicit
`ψ₁`-norm bound `C / log 2`. -/
theorem hasRefWeightConcentration_of_bound {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq W : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ᵐ x ∂samplingMeasure μ τsq, refWeightMag φ Lfn τsq W x ≤ C)
    (hWp : ∀ x, 0 ≤ W x) :
    HasRefWeightConcentration μ φ Lfn τsq W ∧
      psiOrliczNorm 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) ≤ C / Real.log 2 := by
  set ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  have hae_abs : ∀ᵐ x ∂ρ, |refWeightMag φ Lfn τsq W x| ≤ |(fun _ : D ↦ C) x| := by
    filter_upwards [hbdd] with x hx
    rw [abs_of_nonneg (refWeightMag_nonneg φ Lfn hWp x), abs_of_nonneg hC]
    exact hx
  have he_le : eOrliczPsiNorm 1 (refWeightMag φ Lfn τsq W) ρ ≤ ENNReal.ofReal (C / Real.log 2) := by
    calc
      eOrliczPsiNorm 1 (refWeightMag φ Lfn τsq W) ρ ≤ eOrliczPsiNorm 1 (fun _ : D ↦ C) ρ :=
          eOrliczPsiNorm_mono_ae zero_lt_one hae_abs
      _ = ENNReal.ofReal (|C| / (Real.log 2) ^ (1 / (1 : ℝ))) :=
          eOrliczPsiNorm_const zero_lt_one C ρ
      _ = ENNReal.ofReal (C / Real.log 2) := by simp [abs_of_nonneg hC]
  have hmem : MemOrliczPsi 1 (refWeightMag φ Lfn τsq W) ρ := by
    rw [memOrliczPsi_iff]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top he_le
  have hnorm_le : psiOrliczNorm 1 (refWeightMag φ Lfn τsq W) ρ ≤ C / Real.log 2 := by
    rw [psiOrliczNorm_def]
    exact (ENNReal.toReal_le_of_le_ofReal (div_nonneg hC (Real.log_pos one_lt_two).le) he_le)
  exact ⟨hmem, hnorm_le⟩

end ReferenceWeightConcentration

/-! ### 4. Mixture Sampling (`lemma:mixed-sampling-relative-admissibility`) -/

section MixtureSampling

variable {D : Type*} [MeasurableSpace D]

/-- Mixture sampling density `τ_θ²(x) = θ (k(x)/N) + (1 - θ) (|L(x)|/W(x)) / ‖L/W‖_{L¹_μ}`
(`eq:mixed-sampling-density`, `preliminaries.tex:980-986`). -/
def mixDensity (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (W : D → ℝ) (θ : ℝ) (x : D) : ℝ :=
  θ * inducedDensity φ x +
    (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ)

lemma mixDensity_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (W : D → ℝ) (θ : ℝ) (x : D) :
    mixDensity μ φ Lfn W θ x =
      θ * inducedDensity φ x +
        (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ) := by rfl

/-- Mixture sampling measure `ρ_θ = (τ_θ²) dμ`. -/
def mixMeasure (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (W : D → ℝ) (θ : ℝ) : Measure D :=
  samplingMeasure μ (mixDensity μ φ Lfn W θ)

lemma mixMeasure_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (W : D → ℝ) (θ : ℝ) :
    mixMeasure μ φ Lfn W θ = samplingMeasure μ (mixDensity μ φ Lfn W θ) := by rfl

/-- Cauchy–Schwarz integrability `L / W ∈ L¹_μ(D)` from `W⁻¹ ∈ L²_μ(D)`
(`lemmas.tex:123-131`). -/
theorem integrable_norm_rieszRep_div_of_memLp_inv {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {W : D → ℝ}
    (hWinv : MemLp (fun x ↦ (W x)⁻¹) 2 μ) :
    Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ := by
  have hL2 : MemLp (fun x ↦ ‖rieszRep φ Lfn x‖) 2 μ :=
    (trialSubmodule_memLp hφ (rieszRep_mem φ Lfn)).norm
  exact (hL2.integrable_mul hWinv).congr (ae_of_all _ fun x ↦ (div_eq_mul_inv _ _).symm)

private lemma l2_cauchy_schwarz_integral {μ : Measure D} {f g : D → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.norm.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.norm.integrable_sq
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, g x ^ 2 ∂μ
  set C : ℝ := ∫ x, f x * g x ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)
  rw [← Real.sqrt_mul hA_nn]
  refine Real.le_sqrt_of_sq_le ?_
  by_cases hA0 : A = 0
  · have hae : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf2).mp hA0
    have hfg0 : (fun x ↦ f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      have hfx : f x = 0 := sq_eq_zero_iff.mp hx
      simp [hfx]
    have hC0 : C = 0 := by simpa [C] using integral_congr_ae hfg0
    simp [hA0, hC0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
      have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun x ↦ (t * f x - g x) ^ 2) =
          fun x ↦ (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
        ext x; ring
      have h1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
      have h2 : Integrable (fun x ↦ 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
      have hsub : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ := h1.sub h2
      rw [hexp, integral_add hsub hg2, integral_sub h1 h2,
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hval := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hA_pos.ne']
      ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos, mul_comm B A] at hval
    exact hval

/-- For `N > 0`, `L ≠ 0`, `θ ∈ (0, 1)`, and `L/W ∈ L¹_μ`, `mixDensity` is a valid sampling
density (`IsSamplingDensity`). -/
theorem isSamplingDensity_mixDensity {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ}
    (hL : Lfn ≠ 0) {W : D → ℝ} (hWm : Measurable W) (hWp : ∀ x, 0 < W x)
    (hintLW : Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsSamplingDensity μ φ (mixDensity μ φ Lfn W θ) := by
  have hτ_ind := isSamplingDensity_inducedDensity hN hφ
  set M₁ : ℝ := ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ
  have hM₁_pos : 0 < M₁ := integral_norm_rieszRep_div_pos hφ hL hWp hintLW
  have hmeas_LW : Measurable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) :=
    (trialSubmodule_measurable hφ (rieszRep_mem φ Lfn)).norm.div hWm
  have hfn_eq : mixDensity μ φ Lfn W θ = fun x ↦
      θ * inducedDensity φ x + (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) :=
    funext (mixDensity_def μ φ Lfn W θ)
  rw [isSamplingDensity_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfn_eq]
    exact (measurable_const.mul hτ_ind.measurable).add
      (measurable_const.mul (hmeas_LW.div_const M₁))
  · intro x
    rw [mixDensity_def]
    exact add_nonneg
      (mul_nonneg hθ0.le (hτ_ind.nonneg x))
      (mul_nonneg (sub_nonneg.mpr hθ1.le)
        (div_nonneg (div_nonneg (norm_nonneg _) (hWp x).le) hM₁_pos.le))
  · rw [hfn_eq]
    exact (hτ_ind.integrable.const_mul θ).add ((hintLW.div_const M₁).const_mul (1 - θ))
  · rw [hfn_eq, integral_add (hτ_ind.integrable.const_mul θ)
        ((hintLW.div_const M₁).const_mul (1 - θ)),
      integral_const_mul, hτ_ind.integral_eq_one, integral_const_mul, integral_div,
      div_self hM₁_pos.ne']
    ring
  · filter_upwards [hτ_ind.ae_coverage] with x hx_ind hx_mix
    rw [mixDensity_def] at hx_mix
    have h1_nn : 0 ≤ θ * inducedDensity φ x := mul_nonneg hθ0.le (hτ_ind.nonneg x)
    have h2_nn : 0 ≤ (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) :=
      mul_nonneg (sub_nonneg.mpr hθ1.le)
        (div_nonneg (div_nonneg (norm_nonneg _) (hWp x).le) hM₁_pos.le)
    have h1_z : θ * inducedDensity φ x = 0 :=
      le_antisymm (by linarith) h1_nn
    have hind0 : inducedDensity φ x = 0 := (mul_eq_zero.mp h1_z).resolve_left hθ0.ne'
    exact hx_ind hind0

/-- Upper bound `Q_θ ≤ N / θ` for mixture sampling (`preliminaries.tex:991`). -/
theorem samplingParamQ_mixDensity_le {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ}
    (hL : Lfn ≠ 0) {W : D → ℝ} (hWm : Measurable W) (hWp : ∀ x, 0 < W x)
    (hintLW : Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    samplingParamQ μ φ (mixDensity μ φ Lfn W θ) ≤ ENNReal.ofReal ((N : ℝ) / θ) := by
  have hτ_mix := isSamplingDensity_mixDensity hN hφ hL hWm hWp hintLW hθ0 hθ1
  set M₁ : ℝ := ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ
  have hM₁_pos : 0 < M₁ := integral_norm_rieszRep_div_pos hφ hL hWp hintLW
  rw [samplingParamQ_def]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_samplingMeasure_density_pos hτ_mix] with x hx_pos
  rw [← ENNReal.ofReal_div_of_pos hx_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hk0 : christoffel φ x = 0
  · rw [hk0, zero_div]
    exact div_nonneg (Nat.cast_nonneg N) hθ0.le
  · have hk_pos : 0 < christoffel φ x :=
      lt_of_le_of_ne (christoffel_nonneg φ x) (Ne.symm hk0)
    have h2_nn : 0 ≤ (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) :=
      mul_nonneg (sub_nonneg.mpr hθ1.le)
        (div_nonneg (div_nonneg (norm_nonneg _) (hWp x).le) hM₁_pos.le)
    have hlow : θ * (christoffel φ x / (N : ℝ)) ≤ mixDensity μ φ Lfn W θ x := by
      rw [mixDensity_def, inducedDensity_def]
      linarith
    have hθk_pos : 0 < θ * (christoffel φ x / (N : ℝ)) :=
      mul_pos hθ0 (div_pos hk_pos (Nat.cast_pos.mpr hN))
    have hdiv : christoffel φ x / mixDensity μ φ Lfn W θ x ≤
        christoffel φ x / (θ * (christoffel φ x / (N : ℝ))) :=
      div_le_div_of_nonneg_left hk_pos.le hθk_pos hlow
    refine hdiv.trans_eq ?_
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hk_pos.ne', hθ0.ne', hN_ne]

/-- Uniform bound `K_{L,ρ_θ,W}(x) ≤ ‖L / W‖_{L¹_μ} / (1 - θ)` (`preliminaries.tex:993-996`). -/
theorem refWeightMag_mixDensity_le {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {W : D → ℝ} (hWp : ∀ x, 0 < W x)
    (hintLW : Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : D) :
    refWeightMag φ Lfn (mixDensity μ φ Lfn W θ) W x ≤
      (∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ) / (1 - θ) := by
  set M₁ : ℝ := ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ
  have hM₁_pos : 0 < M₁ := integral_norm_rieszRep_div_pos hφ hL hWp hintLW
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hmix_nn : 0 ≤ mixDensity μ φ Lfn W θ x := by
    rw [mixDensity_def, inducedDensity_def]
    exact add_nonneg (mul_nonneg hθ0.le (div_nonneg (christoffel_nonneg φ x) (Nat.cast_nonneg N)))
      (mul_nonneg h1θ_pos.le (div_nonneg (div_nonneg (norm_nonneg _) (hWp x).le) hM₁_pos.le))
  rw [refWeightMag_def, norm_refWeight_of_nonneg φ Lfn hmix_nn, div_div]
  by_cases hLx : ‖rieszRep φ Lfn x‖ = 0
  · rw [hLx, zero_div]
    exact div_nonneg hM₁_pos.le h1θ_pos.le
  · have hLx_pos : 0 < ‖rieszRep φ Lfn x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLx)
    have hlow : (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) ≤ mixDensity μ φ Lfn W θ x := by
      rw [mixDensity_def, inducedDensity_def]
      have h1_nn : 0 ≤ θ * (christoffel φ x / (N : ℝ)) :=
        mul_nonneg hθ0.le (div_nonneg (christoffel_nonneg φ x) (Nat.cast_nonneg N))
      linarith
    have hlow_pos : 0 < (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) :=
      mul_pos h1θ_pos (div_pos (div_pos hLx_pos (hWp x)) hM₁_pos)
    have hmix_pos : 0 < mixDensity μ φ Lfn W θ x := lt_of_lt_of_le hlow_pos hlow
    have hden_pos : 0 < (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) * W x :=
      mul_pos hlow_pos (hWp x)
    calc
      ‖rieszRep φ Lfn x‖ / (mixDensity μ φ Lfn W θ x * W x)
          ≤ ‖rieszRep φ Lfn x‖ / ((1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) * W x) :=
            div_le_div_of_nonneg_left hLx_pos.le hden_pos
              (mul_le_mul_of_nonneg_right hlow (hWp x).le)
      _ = M₁ / (1 - θ) := by
            field_simp [hLx_pos.ne', (hWp x).ne', hM₁_pos.ne', h1θ_pos.ne']

/-- **Mixture sampling** (`lemma:mixed-sampling-relative-admissibility`,
`preliminaries.tex:1000-1014`, `lemmas.tex:113-236`): if `W⁻¹ ∈ L²_μ` and the induced sampling
measure is relatively admissible, then for every `θ ∈ (0, 1)`, `ρ_θ` satisfies both relative
admissibility and reference-weight concentration with respect to `W` (and `L / W ∈ L¹_μ`). -/
theorem mixed_sampling_relative_admissibility {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ}
    (hL : Lfn ≠ 0) {W : D → ℝ} (hWm : Measurable W) (hWp : ∀ x, 0 < W x)
    (hWinv : MemLp (fun x ↦ (W x)⁻¹) 2 μ)
    (hInd : IsRelAdmissible μ φ Lfn (inducedDensity φ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ ∧
      IsSamplingDensity μ φ (mixDensity μ φ Lfn W θ) ∧
      samplingParamQ μ φ (mixDensity μ φ Lfn W θ) ≤ ENNReal.ofReal ((N : ℝ) / θ) ∧
      IsRelAdmissible μ φ Lfn (mixDensity μ φ Lfn W θ) ∧
      HasRefWeightConcentration μ φ Lfn (mixDensity μ φ Lfn W θ) W := by
  have hintLW : Integrable (fun x ↦ ‖rieszRep φ Lfn x‖ / W x) μ :=
    integrable_norm_rieszRep_div_of_memLp_inv hφ Lfn hWinv
  have hτ_mix := isSamplingDensity_mixDensity hN hφ hL hWm hWp hintLW hθ0 hθ1
  have hQ_le := samplingParamQ_mixDensity_le hN hφ hL hWm hWp hintLW hθ0 hθ1
  have hQ_ne_top : samplingParamQ μ φ (mixDensity μ φ Lfn W θ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ_le
  set M₁ : ℝ := ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ
  have hM₁_pos : 0 < M₁ := integral_norm_rieszRep_div_pos hφ hL hWp hintLW
  have hconc : HasRefWeightConcentration μ φ Lfn (mixDensity μ φ Lfn W θ) W :=
    (hasRefWeightConcentration_of_bound Lfn hτ_mix
      (div_nonneg hM₁_pos.le (sub_pos.mpr hθ1).le)
      (ae_of_all _ fun x ↦ refWeightMag_mixDensity_le hφ hL hWp hintLW hθ0 hθ1 x)
      (fun x ↦ (hWp x).le)).1
  have hτ_ind := isSamplingDensity_inducedDensity hN hφ
  have : IsProbabilityMeasure (samplingMeasure μ (mixDensity μ φ Lfn W θ)) :=
    isProbabilityMeasure_samplingMeasure hτ_mix
  have : IsProbabilityMeasure (samplingMeasure μ (inducedDensity φ)) :=
    isProbabilityMeasure_samplingMeasure hτ_ind
  have hWinv_sq : Integrable (fun x ↦ (W x)⁻¹ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hWinv.norm.integrable_sq
  set Cmix : ℝ :=
    (funcOpNorm μ φ Lfn * Real.sqrt N * Real.sqrt (∫ x, (W x)⁻¹ ^ 2 ∂μ)) / M₁
  have hrel_tail : Tendsto (fun J : ℝ ↦ J * relTailProb μ φ Lfn (mixDensity μ φ Lfn W θ) J)
      atTop (𝓝 0) := by
    have hsplit : ∀ J : ℝ, 1 ≤ J →
        relTailProb μ φ Lfn (mixDensity μ φ Lfn W θ) J =
          θ * relTailProb μ φ Lfn (inducedDensity φ) J +
            (1 - θ) * (M₁⁻¹ *
              ∫ x in (relGoodSet μ φ Lfn J)ᶜ, ‖rieszRep φ Lfn x‖ / W x ∂μ) := by
      intro J _
      set E := (relGoodSet μ φ Lfn J)ᶜ
      have hEm : MeasurableSet E := (measurableSet_relGoodSet hφ Lfn J).compl
      have hρ_mix : (samplingMeasure μ (mixDensity μ φ Lfn W θ)).real E =
          ∫ x, E.indicator (mixDensity μ φ Lfn W θ) x ∂μ := by
        rw [measureReal_def, samplingMeasure_def, withDensity_apply _ hEm]
        have hint_ind : Integrable (E.indicator (mixDensity μ φ Lfn W θ)) μ :=
          hτ_mix.integrable.indicator hEm
        have h_of := ofReal_integral_eq_lintegral_ofReal hint_ind
          (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦ hτ_mix.nonneg y) x)
        have h_lint : ∫⁻ a in E, ENNReal.ofReal (mixDensity μ φ Lfn W θ a) ∂μ =
            ∫⁻ a, ENNReal.ofReal (E.indicator (mixDensity μ φ Lfn W θ) a) ∂μ := by
          rw [← lintegral_indicator hEm]
          congr 1; ext a
          by_cases ha : a ∈ E <;> simp [ha]
        rw [h_lint, ← h_of, ENNReal.toReal_ofReal
          (integral_nonneg (Set.indicator_nonneg fun y _ ↦ hτ_mix.nonneg y))]
      have hρ_ind : (samplingMeasure μ (inducedDensity φ)).real E =
          ∫ x, E.indicator (inducedDensity φ) x ∂μ := by
        rw [measureReal_def, samplingMeasure_def, withDensity_apply _ hEm]
        have hint_ind : Integrable (E.indicator (inducedDensity φ)) μ :=
          hτ_ind.integrable.indicator hEm
        have h_of := ofReal_integral_eq_lintegral_ofReal hint_ind
          (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦ hτ_ind.nonneg y) x)
        have h_lint : ∫⁻ a in E, ENNReal.ofReal (inducedDensity φ a) ∂μ =
            ∫⁻ a, ENNReal.ofReal (E.indicator (inducedDensity φ) a) ∂μ := by
          rw [← lintegral_indicator hEm]
          congr 1; ext a
          by_cases ha : a ∈ E <;> simp [ha]
        rw [h_lint, ← h_of, ENNReal.toReal_ofReal
          (integral_nonneg (Set.indicator_nonneg fun y _ ↦ hτ_ind.nonneg y))]
      have hind_split : (fun x ↦ E.indicator (mixDensity μ φ Lfn W θ) x) =
          fun x ↦ θ * E.indicator (inducedDensity φ) x +
            (1 - θ) * (M₁⁻¹ * E.indicator (fun y ↦ ‖rieszRep φ Lfn y‖ / W y) x) := by
        ext x
        by_cases hx : x ∈ E
        · simp only [Set.indicator_of_mem hx, mixDensity_def]
          change θ * inducedDensity φ x +
              (1 - θ) * ((‖rieszRep φ Lfn x‖ / W x) / M₁) =
            θ * inducedDensity φ x + (1 - θ) * (M₁⁻¹ * (‖rieszRep φ Lfn x‖ / W x))
          ring
        · simp [hx]
      rw [relTailProb_def, relTailProb_def, hρ_mix, hρ_ind, hind_split,
        integral_add ((hτ_ind.integrable.indicator hEm).const_mul θ)
          (((hintLW.indicator hEm).const_mul M₁⁻¹).const_mul (1 - θ)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp_rw [integral_indicator hEm]
    have hcs_bound : ∀ J : ℝ, 1 ≤ J →
        M₁⁻¹ * ∫ x in (relGoodSet μ φ Lfn J)ᶜ, ‖rieszRep φ Lfn x‖ / W x ∂μ ≤
          Cmix * J ^ (-(1 / 2 : ℝ)) * Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J) := by
      intro J hJ
      set E := (relGoodSet μ φ Lfn J)ᶜ
      have hEm : MeasurableSet E := (measurableSet_relGoodSet hφ Lfn J).compl
      have hJ_pos : 0 < J := by linarith
      have heps_nn : 0 ≤ J ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hJ_pos.le _
      have hint_LWE : Integrable (E.indicator (fun x ↦ ‖rieszRep φ Lfn x‖ / W x)) μ :=
        hintLW.indicator hEm
      have hkE_memLp : MemLp (E.indicator (fun x ↦ Real.sqrt (christoffel φ x))) 2 μ := by
        have hkm : MemLp (fun x ↦ Real.sqrt (christoffel φ x)) 2 μ := by
          rw [memLp_two_iff_integrable_sq
            (measurable_christoffel hφ).sqrt.aestronglyMeasurable]
          exact (integrable_christoffel hφ).congr (ae_of_all _ fun x ↦ by
            simp [Real.sq_sqrt (christoffel_nonneg φ x)])
        exact hkm.indicator hEm.nullMeasurableSet
      have hmaj : Integrable (fun x ↦
          funcOpNorm μ φ Lfn * J ^ (-(1 / 2 : ℝ)) *
            (E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x * (W x)⁻¹)) μ :=
        ((hkE_memLp.integrable_mul hWinv).const_mul (funcOpNorm μ φ Lfn * J ^ (-(1 / 2 : ℝ))))
      have hpt : ∀ x, E.indicator (fun y ↦ ‖rieszRep φ Lfn y‖ / W y) x ≤
          funcOpNorm μ φ Lfn * J ^ (-(1 / 2 : ℝ)) *
            (E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x * (W x)⁻¹) := by
        intro x
        by_cases hx : x ∈ E
        · have hx_cos : cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) := by
            simpa [E, compl_relGoodSet] using hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, div_eq_mul_inv,
            norm_rieszRep_eq_funcOpNorm_mul_sqrt_christoffel_mul_cosGamma hφ Lfn x]
          have hcoef : 0 ≤ funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) * (W x)⁻¹ :=
            mul_nonneg (mul_nonneg (funcOpNorm_nonneg hφ Lfn) (Real.sqrt_nonneg _))
              (inv_nonneg.mpr (hWp x).le)
          calc
            funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) * cosGamma μ φ Lfn x * (W x)⁻¹
                = (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) * (W x)⁻¹) *
                    cosGamma μ φ Lfn x := by ring
            _ ≤ (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) * (W x)⁻¹) *
                    J ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hx_cos hcoef
            _ = funcOpNorm μ φ Lfn * J ^ (-(1 / 2 : ℝ)) *
                    (Real.sqrt (christoffel φ x) * (W x)⁻¹) := by ring
        · simp [hx]
      have hint_le : ∫ x in E, ‖rieszRep φ Lfn x‖ / W x ∂μ ≤
          funcOpNorm μ φ Lfn * J ^ (-(1 / 2 : ℝ)) *
            ∫ x, E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x * (W x)⁻¹ ∂μ := by
        rw [← integral_indicator hEm, ← integral_const_mul]
        exact integral_mono hint_LWE hmaj hpt
      have hcs := l2_cauchy_schwarz_integral hkE_memLp hWinv
        (fun x ↦ Set.indicator_nonneg (fun y _ ↦ Real.sqrt_nonneg _) x)
        (fun x ↦ inv_nonneg.mpr (hWp x).le)
      have hsq_k : ∫ x, (E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x) ^ 2 ∂μ =
          (N : ℝ) * relTailProb μ φ Lfn (inducedDensity φ) J := by
        have hfun : (fun x ↦ (E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x) ^ 2) =
            fun x ↦ (N : ℝ) * E.indicator (inducedDensity φ) x := by
          ext x
          by_cases hx : x ∈ E
          · simp only [Set.indicator_of_mem hx, Real.sq_sqrt (christoffel_nonneg φ x),
              inducedDensity_def]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            field_simp [hN_ne]
          · simp [hx]
        have hρ_ind : (samplingMeasure μ (inducedDensity φ)).real E =
            ∫ x, E.indicator (inducedDensity φ) x ∂μ := by
          rw [measureReal_def, samplingMeasure_def, withDensity_apply _ hEm]
          have h_of := ofReal_integral_eq_lintegral_ofReal (hτ_ind.integrable.indicator hEm)
            (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦ hτ_ind.nonneg y) x)
          have h_lint : ∫⁻ a in E, ENNReal.ofReal (inducedDensity φ a) ∂μ =
              ∫⁻ a, ENNReal.ofReal (E.indicator (inducedDensity φ) a) ∂μ := by
            rw [← lintegral_indicator hEm]
            congr 1; ext a
            by_cases ha : a ∈ E <;> simp [ha]
          rw [h_lint, ← h_of, ENNReal.toReal_ofReal
            (integral_nonneg (Set.indicator_nonneg fun y _ ↦ hτ_ind.nonneg y))]
        rw [hfun, integral_const_mul, relTailProb_def, hρ_ind]
      have hsq_sqrt :
          Real.sqrt (∫ x, (E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x) ^ 2 ∂μ) =
          Real.sqrt N * Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J) := by
        rw [hsq_k, Real.sqrt_mul (Nat.cast_nonneg N)]
      calc
        M₁⁻¹ * ∫ x in E, ‖rieszRep φ Lfn x‖ / W x ∂μ
            ≤ M₁⁻¹ * (funcOpNorm μ φ Lfn * J ^ (-(1 / 2 : ℝ)) *
                (Real.sqrt (∫ x, (E.indicator (fun y ↦ Real.sqrt (christoffel φ y)) x) ^ 2 ∂μ) *
                  Real.sqrt (∫ x, (W x)⁻¹ ^ 2 ∂μ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM₁_pos.le)
              exact hint_le.trans (mul_le_mul_of_nonneg_left hcs
                (mul_nonneg (funcOpNorm_nonneg hφ Lfn) heps_nn))
        _ = Cmix * J ^ (-(1 / 2 : ℝ)) * Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J) := by
              rw [hsq_sqrt]
              simp only [Cmix, div_eq_mul_inv]
              ring
    have hupper_tend : Tendsto (fun J : ℝ ↦
        θ * (J * relTailProb μ φ Lfn (inducedDensity φ) J) +
          (1 - θ) * Cmix * Real.sqrt (J * relTailProb μ φ Lfn (inducedDensity φ) J))
        atTop (𝓝 0) := by
      have ht1 : Tendsto (fun J : ℝ ↦ θ * (J * relTailProb μ φ Lfn (inducedDensity φ) J))
          atTop (𝓝 (θ * 0)) := tendsto_const_nhds.mul hInd.2
      have ht2 : Tendsto (fun J : ℝ ↦
          (1 - θ) * Cmix * Real.sqrt (J * relTailProb μ φ Lfn (inducedDensity φ) J))
          atTop (𝓝 ((1 - θ) * Cmix * Real.sqrt 0)) :=
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hInd.2)
      simpa using ht1.add ht2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with J hJ
      exact mul_nonneg (by linarith) (relTailProb_nonneg μ φ Lfn _ J)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with J hJ
      have hJ_pos : 0 < J := by linarith
      rw [hsplit J hJ, mul_add, mul_left_comm J θ]
      refine add_le_add le_rfl ?_
      have hstep := mul_le_mul_of_nonneg_left (hcs_bound J hJ) (sub_pos.mpr hθ1).le
      have hstepJ := mul_le_mul_of_nonneg_left hstep hJ_pos.le
      have hrpow_id : J * (Cmix * J ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J)) =
          Cmix * Real.sqrt (J * relTailProb μ φ Lfn (inducedDensity φ) J) := by
        have hsqrtJ : J * J ^ (-(1 / 2 : ℝ)) = Real.sqrt J := by
          rw [Real.sqrt_eq_rpow]
          calc
            J * J ^ (-(1 / 2 : ℝ)) = J ^ (1 : ℝ) * J ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = J ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hJ_pos _ _).symm
            _ = J ^ (1 / 2 : ℝ) := by norm_num
        rw [show J * (Cmix * J ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J)) =
            Cmix * ((J * J ^ (-(1 / 2 : ℝ))) *
              Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J)) by ring,
          hsqrtJ, ← Real.sqrt_mul hJ_pos.le]
      calc
        J * ((1 - θ) * (M₁⁻¹ * ∫ x in (relGoodSet μ φ Lfn J)ᶜ, ‖rieszRep φ Lfn x‖ / W x ∂μ))
            ≤ J * ((1 - θ) * (Cmix * J ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J))) := hstepJ
        _ = (1 - θ) * (J * (Cmix * J ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (relTailProb μ φ Lfn (inducedDensity φ) J))) := by ring
        _ = (1 - θ) * Cmix * Real.sqrt (J * relTailProb μ φ Lfn (inducedDensity φ) J) := by
              rw [hrpow_id]; ring
  exact ⟨hintLW, hτ_mix, hQ_le, ⟨hQ_ne_top, hrel_tail⟩, hconc⟩

end MixtureSampling

end Papers.arxiv_2609_09506

end
